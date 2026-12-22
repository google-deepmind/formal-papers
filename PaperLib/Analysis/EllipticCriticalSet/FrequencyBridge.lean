/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.AdaptedFrequency
public import PaperLib.Analysis.EllipticCriticalSet.EllipticApproximation
public import PaperLib.Analysis.EllipticCriticalSet.HarmonicPinching
public import PaperLib.Analysis.EllipticCriticalSet.PlaneTilt
public import PaperLib.Analysis.EllipticCriticalSet.SphericalExpansion

import PaperLib.Analysis.Calculus.GradientChainRule
import PaperLib.Analysis.MeanInequalities.RealInequalities

/-!
# Normal-Coordinate Rescaling and Harmonic Frequency-Bridge Estimates

This module develops normal-coordinate rescaling, orthonormal normal-frame pushforwards through
symmetric uniformly elliptic matrix square roots, local $L^2$ oscillation transfer, logarithmic
oscillation comparison with harmonic approximants, and harmonic frequency-pinching bounds:

1. **Normal-coordinate inverse map**: `PaperLib.Analysis.EllipticCriticalSet.ellipticCoordInv`,
   left-inverse identities (`ellipticCoordInv_apply_of_isSymm`, `ellipticCoordInv_apply`),
   norm bounds (`ellipticCoordInv_norm_le_of_isSymm`, `ellipticCoordInv_norm_le`), and
   self-adjointness `ellipticSqrtCLM_adjoint`.
2. **Orthonormal normal-frame pushforward**:
   `PaperLib.Analysis.EllipticCriticalSet.exists_pushforward_normalFrame` for any symmetric
   uniformly elliptic matrix $B$ and `exists_pushforward_normalFrame_at` on arbitrary domains $U$.
3. **Homogeneity defect and frequency closeness**:
   `PaperLib.Analysis.EllipticCriticalSet.shifted_homogeneity_integral_le` on general domains $U$,
   and `PaperLib.Analysis.EllipticCriticalSet.homogeneity_lambda_close_to_freq` at arbitrary
   radii $r > 0$ with $4r < R$.
4. **Oscillation transfer and frequency pinching**:
   `PaperLib.Analysis.EllipticCriticalSet.sqrt_S_le_mul_sqrt_adaptedOsc`,
   `PaperLib.Analysis.EllipticCriticalSet.harmonic_log_ratio_close_of_approx`, and
   `PaperLib.Analysis.EllipticCriticalSet.harmonic_pinching_of_freq_close`.

All results are proved unconditionally under standard Lean axioms.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace Matrix
open scoped ContDiff Gradient RealInnerProductSpace BigOperators ENNReal NNReal

namespace PaperLib.Analysis.EllipticCriticalSet

open Internal

section PrivateLocal

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private lemma volume_real_ball_eq (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_center volume x r,
    show r = r * 1 from (mul_one r).symm, Measure.addHaar_ball_mul_of_pos volume 0 hr 1,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_one]; rfl

private lemma volume_real_ball_pos (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private lemma harmonicSolidOsc_eq (h : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    harmonicSolidOsc h r = (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, (h x - h 0) ^ 2 := by rfl

private lemma harmonicSolidOsc_nonneg (h : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    0 ≤ harmonicSolidOsc h r := by
  rw [harmonicSolidOsc_eq]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma integrableOn_sub_sq_ball_local {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (ball 0 4)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2)
    {R : ℝ} (hR : R ≤ 1) :
    IntegrableOn (fun y ↦ (u y - u x) ^ 2) (ball x R) volume := by
  have hsub : closedBall x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 4 := fun y hy ↦ by
    rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hx
    have hxy : ‖y - x‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x) x
    linarith only [htri, hxy, hx, hR]
  exact ((((hu.mono hsub).sub continuousOn_const).pow 2).integrableOn_compact
    (isCompact_closedBall x R)).mono_set ball_subset_closedBall

private lemma setIntegral_ball_two_pow_mul_le_local {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {N₀ : ℝ} (hdoub : HasNormalizedBallL2DoublingOn u 0 1 N₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 2) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (hk : (2 : ℝ) ^ k * r ≤ 1) :
    (∫ y in ball x ((2 : ℝ) ^ k * r), (u y - u x) ^ 2) ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ k * ∫ y in ball x r, (u y - u x) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : (2 : ℝ) ^ k * r < 1 := by
      have hp : 0 < (2 : ℝ) ^ k * r := by positivity
      rw [pow_succ'] at hk; linarith only [hp, hk]
    have hstep := (hasNormalizedBallL2DoublingOn_iff.mp hdoub).2.2 x (by simpa using hx)
      ((2 : ℝ) ^ k * r) ⟨by positivity, hprev⟩
    rw [show 2 * ((2 : ℝ) ^ k * r) = (2 : ℝ) ^ (k + 1) * r by rw [pow_succ']; ring] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left (ih hprev.le) (by positivity)).trans_eq
      (by rw [pow_succ']; ring))

end PrivateLocal

public section

variable {d : ℕ}

/-- Inverse normal-coordinate map `y ↦ s₁⁻¹ • (√A(z))⁻¹ (y - z)` sending `B(z, s)`
into `B(0, 1)` when `s₁ = 2^(kL) * s`. -/
def ellipticCoordInv (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (s₁ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  s₁⁻¹ • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt (A z))⁻¹ (x - z)

/-- Left-inverse property of `ellipticCoordInv` with respect to `z + s₁ • √A(z) (·)` from
pointwise symmetry and uniform lower ellipticity of `A z`. -/
theorem ellipticCoordInv_apply_of_isSymm {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hsym : (A z).IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ (A z).toQuadraticForm' ξ)
    {s₁ : ℝ} (hs₁ : s₁ ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    z + s₁ • ellipticSqrtCLM (A z) (ellipticCoordInv A z s₁ y) = y := by
  have hc := ContinuousLinearMap.ext_iff.mp (ellipticSqrtCLM_comp_inv hsym hlam hlow) (y - z)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  dsimp only [ellipticCoordInv]
  rw [map_smul, smul_smul, mul_inv_cancel₀ hs₁, one_smul, hc, add_sub_cancel]

/-- Left-inverse property of `ellipticCoordInv` with respect to `z + s₁ • √A(z) (·)` on an
arbitrary domain `U` containing `z`. -/
theorem ellipticCoordInv_apply {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsUniformlyEllipticMatrixField lam A U) (hlam : 0 < lam)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) {s₁ : ℝ} (hs₁ : s₁ ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    z + s₁ • ellipticSqrtCLM (A z) (ellipticCoordInv A z s₁ y) = y :=
  let ⟨hsym, hlow, _⟩ := elliptic_quad_at hA hz
  ellipticCoordInv_apply_of_isSymm hsym hlam hlow hs₁ y

/-- Norm bound for `ellipticCoordInv` at scale `s₁ = 2^(ellipticDyadicShift lam) * s` from
pointwise symmetry and uniform lower ellipticity of `A z`. -/
theorem ellipticCoordInv_norm_le_of_isSymm {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hsym : (A z).IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ (A z).toQuadraticForm' ξ)
    {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    ‖ellipticCoordInv A z ((2 : ℝ) ^ (ellipticDyadicShift lam) * s) y‖ ≤
      s⁻¹ * ‖y - z‖ := by
  set kL := ellipticDyadicShift lam
  have hk_ge : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ kL := inv_sqrt_le_two_pow_ellipticDyadicShift
  have hs₁_pos : 0 < (2 : ℝ) ^ kL * s := mul_pos (pow_pos zero_lt_two kL) hs
  dsimp only [ellipticCoordInv]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₁_pos)]
  exact (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_ellipticSqrt_inv_apply_le hsym hlam
    hlow (y - z)) (by positivity)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    hk_ge (norm_nonneg _)) (by positivity)).trans_eq (by
      field_simp [(pow_pos (zero_lt_two (α := ℝ)) kL).ne', hs.ne']))

/-- Norm bound for `ellipticCoordInv` at scale `s₁ = 2^(ellipticDyadicShift lam) * s` on an
arbitrary domain `U` containing `z`. -/
theorem ellipticCoordInv_norm_le {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsUniformlyEllipticMatrixField lam A U) (hlam : 0 < lam)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖ellipticCoordInv A z ((2 : ℝ) ^ (ellipticDyadicShift lam) * s) y‖ ≤
      s⁻¹ * ‖y - z‖ :=
  let ⟨hsym, hlow, _⟩ := elliptic_quad_at hA hz
  ellipticCoordInv_norm_le_of_isSymm hsym hlam hlow hs y

/-- `ellipticSqrtCLM B` is self-adjoint on `EuclideanSpace ℝ (Fin d)`. -/
theorem ellipticSqrtCLM_adjoint (B : Matrix (Fin d) (Fin d) ℝ) :
    (ellipticSqrtCLM B).adjoint = ellipticSqrtCLM B := by
  rw [show ellipticSqrtCLM B = (ellipticSqrt B).toEuclideanLin.toContinuousLinearMap by
      ext v i; simp [ellipticSqrtCLM_apply],
    ← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, (ellipticSqrt_isSymm B).eq]

/-- Monotonicity and translation invariance for the homogeneity defect integral on any subset
`S ⊆ B(q, r)` with `closedBall q r ⊆ U`. -/
theorem shifted_homogeneity_integral_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {r Λ : ℝ}
    (hU : IsOpen U) (hH : HarmonicOnNhd H U)
    (hsub : closedBall q r ⊆ U) (hS_sub : S ⊆ ball q r) :
    ∫ y in S, (⟪y - q, ∇ H y⟫_ℝ - Λ * (H y - H q)) ^ 2 ≤
      ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) r,
        (⟪w, ∇ (fun t ↦ H (q + t)) w⟫_ℝ - Λ * (H (q + w) - H q)) ^ 2 := by
  have hcont : ContinuousOn (fun y ↦ (⟪y - q, ∇ H y⟫_ℝ - Λ * (H y - H q)) ^ 2)
      (closedBall q r) := by
    have hgrad_c : ContinuousOn (fun y ↦ ∇ H y) (closedBall q r) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
        (((hH.contDiffOn).continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hsub)
    exact ((((continuousOn_id.sub continuousOn_const).inner hgrad_c).sub
      (continuousOn_const.mul ((hH.mono hsub).continuousOn.sub continuousOn_const))).pow 2)
  have hint := (hcont.integrableOn_compact (μ := volume)
    (isCompact_closedBall q r)).mono_set ball_subset_closedBall
  refine (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _)
    hS_sub.eventuallySubset).trans_eq ?_
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (⟪y - q, ∇ H y⟫_ℝ - Λ * (H y - H q)) ^ 2
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (fun y ↦ (ball q r).indicator F y) q]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r
  · have hqw : q + w ∈ ball q r := by simpa [mem_ball, dist_eq_norm] using hw
    simp only [Set.indicator_of_mem hqw, Set.indicator_of_mem hw, F, add_sub_cancel_left]
    rw [PaperLib.Analysis.Calculus.gradient_comp_add_left
      ((hH (q + w) (hsub (ball_subset_closedBall hqw))).1.differentiableAt (by norm_num))]
  · have hqw : q + w ∉ ball q r := by simpa [mem_ball, dist_eq_norm] using hw
    simp only [Set.indicator_of_notMem hqw, Set.indicator_of_notMem hw]

/-- Quantitative closeness between the solid-ball frequency at scale `r > 0` and an approximate
homogeneity degree `Λ ∈ [1, Θ₀]` for a harmonic function on `closedBall 0 R` with `4 * r < R`. -/
theorem homogeneity_lambda_close_to_freq (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {r R Θ₀ Λ t Δ : ℝ}
    (hr : 0 < r) (h4r : 4 * r < R)
    (hΛ1 : 1 ≤ Λ) (hΛΘ : Λ ≤ Θ₀) (ht : 0 < t)
    (hg : HarmonicOnNhd g (closedBall 0 R))
    (hpos2r : 0 < harmonicSolidOsc g (2 * r))
    (hH4r : harmonicSolidOsc g (4 * r) / harmonicSolidOsc g (2 * r) ≤ (4 : ℝ) ^ Θ₀)
    (herr : ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r),
        (⟪y, ∇ g y⟫_ℝ - Λ * (g y - g 0)) ^ 2 ≤
      ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) (2 * r), (g y - g 0) ^ 2) * Δ) :
    |Real.log (harmonicSolidOsc g (2 * r) / harmonicSolidOsc g r) / (2 * Real.log 2) - Λ| ≤
      (4 : ℝ) ^ Θ₀ / (2 * Real.log 2) *
        (t + (4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t) * Δ) := by
  have hR : 0 < R := by linarith only [hr, h4r]
  have hrR : r < R := by linarith only [hr, h4r]
  have h2rR : 2 * r < R := by linarith only [hr, h4r]
  have h2r_pos : 0 < 2 * r := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  obtain ⟨a, ha0, hosc, hrad⟩ := harmonic_solidBall_parseval hd hR hg
  obtain ⟨hs_r, he_r⟩ := hosc r hr hrR
  obtain ⟨hs_2r, he_2r⟩ := hosc (2 * r) h2r_pos h2rR
  obtain ⟨hs_rad, he_rad⟩ := hrad (2 * r) h2r_pos h2rR Λ
  let I2r := ∫ x in ball (0 : Euc d) (2 * r), (g x - g 0) ^ 2
  have hI2r_pos : 0 < I2r := by
    rw [show I2r = volume.real (ball (0 : Euc d) (2 * r)) * harmonicSolidOsc g (2 * r) by
      dsimp only [I2r]; rw [harmonicSolidOsc_eq,
        mul_inv_cancel_left₀ (volume_real_ball_pos (0 : Euc d) h2r_pos).ne']]
    exact mul_pos (volume_real_ball_pos (0 : Euc d) h2r_pos) hpos2r
  have hrat_eq : harmonicSolidOsc g r / harmonicSolidOsc g (2 * r) =
      (2 : ℝ) ^ d * (∫ x in ball (0 : Euc d) r, (g x - g 0) ^ 2) / I2r := by
    have hV1 : volume.real (ball (0 : Euc d) 1) ≠ 0 :=
      (volume_real_ball_pos (0 : Euc d) zero_lt_one).ne'
    have hI2r_ne : (∫ x in ball (0 : Euc d) (2 * r), (g x - g 0) ^ 2) ≠ 0 := hI2r_pos.ne'
    have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    dsimp only [I2r]
    rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq,
      volume_real_ball_eq (0 : Euc d) hr, volume_real_ball_eq (0 : Euc d) h2r_pos, mul_pow]
    field_simp [hV1, hI2r_ne, hrd, h2d]
  let p : ℕ → ℝ :=
    fun k ↦ (a (k + 1) / (2 * (k + 1 : ℝ) + d) * (2 * r) ^ (2 * (k + 1) + d)) / I2r
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦
    div_nonneg (mul_nonneg (div_nonneg (ha0 _) (by positivity)) (by positivity)) hI2r_pos.le
  have hp_sum : Summable p := hs_2r.div_const I2r
  have hp_tsum : ∑' k, p k = 1 := by rw [tsum_div_const, ← he_2r, div_self hI2r_pos.ne']
  have h4p_eq : ∀ k : ℕ, (4 : ℝ) ^ (-(k + 1 : ℝ)) * p k =
      (2 : ℝ) ^ d * (a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d)) / I2r := by
    intro k; dsimp only [p]
    have hpow : (2 * r) ^ (2 * (k + 1) + d) =
        (4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ d * r ^ (2 * (k + 1) + d) := by
      rw [mul_pow, pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [hpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)).ne']
  have h4p_sum : Summable (fun k : ℕ ↦ (4 : ℝ) ^ (-(k + 1 : ℝ)) * p k) :=
    ((hs_r.mul_left ((2 : ℝ) ^ d)).div_const I2r).congr fun k ↦ (h4p_eq k).symm
  have hvar_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) - Λ) ^ 2 * p k) :=
    (hs_rad.div_const I2r).congr fun k ↦ by dsimp only [p]; ring
  have hvar_le : ∑' k : ℕ, ((k + 1 : ℝ) - Λ) ^ 2 * p k ≤
      ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) * Δ := by
    rw [show (fun k : ℕ ↦ ((k + 1 : ℝ) - Λ) ^ 2 * p k) =
      fun k : ℕ ↦ (((k + 1 : ℝ) - Λ) ^ 2 * (a (k + 1) / (2 * (k + 1 : ℝ) + d) *
        (2 * r) ^ (2 * (k + 1) + d))) / I2r by ext k; dsimp only [p]; ring,
      tsum_div_const, ← he_rad, div_le_iff₀ hI2r_pos]; exact herr.trans_eq (by ring)
  have hlip : ∀ {x y : ℝ}, 1 ≤ x → 1 ≤ y →
      |(4 : ℝ) ^ (-x) - (4 : ℝ) ^ (-y)| ≤ |x - y| := by
    have h1 : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
        (4 : ℝ) ^ (-u) - (4 : ℝ) ^ (-v) ≤ v - u := by
      intro u v hu huv
      rw [show (4 : ℝ) ^ (-u) - (4 : ℝ) ^ (-v) =
        (4 : ℝ) ^ (-u) * (1 - Real.exp (-(Real.log 4 * (v - u)))) by
          rw [mul_sub, mul_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]; congr 2; ring]
      have hexp : 1 - Real.exp (-(Real.log 4 * (v - u))) ≤ Real.log 4 * (v - u) := by
        linarith only [Real.add_one_le_exp (-(Real.log 4 * (v - u)))]
      have hlog4 : Real.log (4 : ℝ) ≤ 4 := by
        rw [hlog4_eq]; linarith only [Real.log_le_sub_one_of_pos zero_lt_two]
      calc _ ≤ (4 : ℝ) ^ (-1 : ℝ) * (Real.log 4 * (v - u)) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu]))
              hexp (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
                rw [hlog4_eq]; nlinarith only [hlog2_pos, huv]))) (by positivity)
        _ ≤ (4 : ℝ) ^ (-1 : ℝ) * (4 * (v - u)) := by gcongr
        _ = v - u := by rw [Real.rpow_neg_one]; field_simp
    intro x y hx hy
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [h]))), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact h1 hx h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [h]))), neg_sub, abs_of_nonneg (sub_nonneg.mpr h)]; exact h1 hy h
  have hmaj_eq : (fun k : ℕ ↦ (t + ((k + 1 : ℝ) - Λ) ^ 2 / (4 * t)) * p k) =
      fun k : ℕ ↦ t * p k + (4 * t)⁻¹ * (((k + 1 : ℝ) - Λ) ^ 2 * p k) := by ext k; ring
  have hmaj_sum : Summable (fun k : ℕ ↦ (t + ((k + 1 : ℝ) - Λ) ^ 2 / (4 * t)) * p k) := by
    rw [hmaj_eq]; exact (hp_sum.mul_left t).add (hvar_sum.mul_left _)
  have hmaj_val : ∑' k : ℕ, (t + ((k + 1 : ℝ) - Λ) ^ 2 / (4 * t)) * p k ≤
      t + (4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t) * Δ := by
    rw [hmaj_eq, Summable.tsum_add (hp_sum.mul_left t) (hvar_sum.mul_left _), tsum_mul_left,
      tsum_mul_left, hp_tsum, mul_one]
    have hm :=
      mul_le_mul_of_nonneg_left hvar_le (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * t))
    have h4t : (4 * t)⁻¹ * (((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) * Δ) =
        (4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t) * Δ := by field_simp [ht.ne', hlog2_pos.ne']; ring
    linarith only [hm, h4t]
  have hterm_abs : ∀ k : ℕ, |((4 : ℝ) ^ (-(k + 1 : ℝ)) - (4 : ℝ) ^ (-Λ)) * p k| ≤
      (t + ((k + 1 : ℝ) - Λ) ^ 2 / (4 * t)) * p k := fun k ↦ by
    rw [abs_mul, abs_of_nonneg (hp_nn k)]
    refine mul_le_mul_of_nonneg_right ((hlip (by exact_mod_cast Nat.succ_pos k) hΛ1).trans ?_)
      (hp_nn k)
    have hsq := sq_nonneg (|(k + 1 : ℝ) - Λ| - 2 * t); rw [sub_sq, sq_abs] at hsq
    rw [show t + ((k + 1 : ℝ) - Λ) ^ 2 / (4 * t) =
      (4 * t ^ 2 + ((k + 1 : ℝ) - Λ) ^ 2) / (4 * t) by field_simp [ht.ne'],
      le_div_iff₀ (by positivity)]; nlinarith only [hsq]
  have hdiff_le : |harmonicSolidOsc g r / harmonicSolidOsc g (2 * r) - (4 : ℝ) ^ (-Λ)| ≤
      t + (4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t) * Δ := by
    have h4t : ∑' k : ℕ, (4 : ℝ) ^ (-(k + 1 : ℝ)) * p k =
        harmonicSolidOsc g r / harmonicSolidOsc g (2 * r) := by
      rw [tsum_congr h4p_eq, tsum_div_const, tsum_mul_left, ← he_r, hrat_eq]
    rw [← h4t, show (4 : ℝ) ^ (-Λ) = ∑' k : ℕ, (4 : ℝ) ^ (-Λ) * p k by
      rw [tsum_mul_left, hp_tsum, mul_one], ← Summable.tsum_sub h4p_sum (hp_sum.mul_left _)]
    have habs_sum : Summable (fun k : ℕ ↦
        ‖(4 : ℝ) ^ (-(k + 1 : ℝ)) * p k - (4 : ℝ) ^ (-Λ) * p k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs, ← sub_mul]; exact hterm_abs k) hmaj_sum
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm habs_sum)).trans
      ((Summable.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs, ← sub_mul]; exact hterm_abs k)
        habs_sum hmaj_sum).trans hmaj_val)
  have hdoub_g := harmonic_solidBall_doubling_mono hd hr h4r hg
  have hpos_r : 0 < harmonicSolidOsc g r := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (harmonicSolidOsc_nonneg g r), zero_mul] at hdoub_g
    nlinarith only [hdoub_g, hpos2r]
  have ha1 : 1 ≤ (4 : ℝ) ^ Θ₀ * (harmonicSolidOsc g r / harmonicSolidOsc g (2 * r)) := by
    rw [show (4 : ℝ) ^ Θ₀ * (harmonicSolidOsc g r / harmonicSolidOsc g (2 * r)) =
      (4 : ℝ) ^ Θ₀ / (harmonicSolidOsc g (2 * r) / harmonicSolidOsc g r) by
        field_simp [hpos_r.ne', hpos2r.ne'], one_le_div (div_pos hpos2r hpos_r)]
    exact ((div_le_div_iff₀ hpos_r hpos2r).mpr (by linarith only [hdoub_g])).trans hH4r
  have hb1 : 1 ≤ (4 : ℝ) ^ Θ₀ * (4 : ℝ) ^ (-Λ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    exact Real.one_le_rpow (by norm_num) (by linarith only [hΛΘ])
  have hlog := PaperLib.Analysis.MeanInequalities.abs_log_sub_le_of_one_le ha1 hb1
  have h4Θ_pos : 0 < (4 : ℝ) ^ Θ₀ := Real.rpow_pos_of_pos (by norm_num) Θ₀
  rw [show Real.log ((4 : ℝ) ^ Θ₀ * (harmonicSolidOsc g r / harmonicSolidOsc g (2 * r))) -
      Real.log ((4 : ℝ) ^ Θ₀ * (4 : ℝ) ^ (-Λ)) =
      -((2 * Real.log 2) * (Real.log (harmonicSolidOsc g (2 * r) / harmonicSolidOsc g r) /
        (2 * Real.log 2) - Λ)) by
      rw [Real.log_mul h4Θ_pos.ne' (div_pos hpos_r hpos2r).ne',
        Real.log_mul h4Θ_pos.ne' (Real.rpow_pos_of_pos (by norm_num) (-Λ)).ne',
        Real.log_div hpos_r.ne' hpos2r.ne', Real.log_div hpos2r.ne' hpos_r.ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 4) (-Λ), hlog4_eq, mul_sub,
        mul_div_cancel₀ _ (by positivity : (2 * Real.log 2) ≠ 0)]; ring,
    abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.log 2),
    ← mul_sub, abs_mul, abs_of_pos h4Θ_pos] at hlog
  rw [show (4 : ℝ) ^ Θ₀ / (2 * Real.log 2) *
        (t + (4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t) * Δ) =
      (4 : ℝ) ^ Θ₀ * (t + (4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t) * Δ) /
        (2 * Real.log 2) by ring,
    le_div_iff₀' (by positivity)]
  exact hlog.trans (mul_le_mul_of_nonneg_left hdiff_le h4Θ_pos.le)

/-- Pushforward of an orthonormal `(d - k)`-frame through `ellipticSqrtCLM B` for any symmetric
uniformly elliptic matrix `B`, preserving kernels and expanding normal projections by at most
`(Real.sqrt lam)⁻¹`. -/
theorem exists_pushforward_normalFrame {lam : ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hlam : 0 < lam) (hB : B.IsSymm)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (hupp : ∀ ξ : EuclideanSpace ℝ (Fin d), B.toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖ ^ 2)
    {k : ℕ} (hk : k ≤ d)
    (w_t : Fin (d - k) → EuclideanSpace ℝ (Fin d)) (hw_t : Orthonormal ℝ w_t) :
    ∃ w : Fin (d - k) → EuclideanSpace ℝ (Fin d), Orthonormal ℝ w ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        normalProjCLM w_t v = 0 → normalProjCLM w (ellipticSqrtCLM B v) = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        ‖normalProjCLM w (ellipticSqrtCLM B v)‖ ≤
          (Real.sqrt lam)⁻¹ * ‖normalProjCLM w_t v‖ := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ellipticSqrt B).toEuclideanCLE (ellipticSqrt_det_ne_zero hB hlam hlow)
  have he_eq : ∀ v : EuclideanSpace ℝ (Fin d), e v = ellipticSqrtCLM B v := fun v ↦ by
    ext i; simp [e, ellipticSqrtCLM_apply, Matrix.toEuclideanCLE_apply]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (normalProjCLM w_t).toLinearMap
  have hdim_V : Module.finrank ℝ V = k := by
    have hV_eq : V = (Submodule.span ℝ (Set.range w_t))ᗮ := by
      ext v; simp only [V, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
      constructor
      · intro hv u hu
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
        rcases hy with ⟨a, rfl⟩
        have h1 : ⟪w_t a, normalProjCLM w_t v⟫_ℝ = ⟪w_t a, v⟫_ℝ := by
          rw [normalProjCLM_apply, inner_sum, Finset.sum_eq_single a]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_t.1 a, one_pow, mul_one]
          · intro b _ hba; rw [inner_smul_right, hw_t.2 hba.symm, mul_zero]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [hv, inner_zero_right] at h1; exact h1.symm
      · intro hv; rw [normalProjCLM_apply]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [hv _ (Submodule.subset_span ⟨a, rfl⟩), zero_smul]
    rw [hV_eq]
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range w_t))
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range w_t)) = d - k := by
      rw [finrank_span_eq_card hw_t.linearIndependent, Fintype.card_fin]
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    rw [hspan, hE] at hadd; omega
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.map e.toLinearEquiv.toLinearMap V
  have hdim_Wperp : Module.finrank ℝ Wᗮ = d - k := by
    have hdim_W : Module.finrank ℝ W = k := by rw [LinearEquiv.finrank_map_eq, hdim_V]
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    rw [hdim_W, hE] at hadd; omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let w : Fin (d - k) → EuclideanSpace ℝ (Fin d) :=
    fun a ↦ (b (finCongr hdim_Wperp.symm a) : EuclideanSpace ℝ (Fin d))
  have hw_orth : Orthonormal ℝ w :=
    ⟨fun a ↦ b.orthonormal.1 (finCongr hdim_Wperp.symm a),
     fun a c hne ↦ by
       simpa only [w, Submodule.coe_inner] using b.orthonormal.2
         (fun h ↦ hne ((finCongr hdim_Wperp.symm).injective h))⟩
  have hker : ∀ v : EuclideanSpace ℝ (Fin d), normalProjCLM w_t v = 0 →
      normalProjCLM w (ellipticSqrtCLM B v) = 0 := fun v hv ↦ by
    rw [normalProjCLM_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [real_inner_comm, (Submodule.mem_orthogonal W _).mp (b
        (finCongr hdim_Wperp.symm a)).property _
      ⟨v, hv, he_eq v⟩, zero_smul]
  refine ⟨w, hw_orth, hker, fun v ↦ ?_⟩
  have hproj : normalProjCLM w (ellipticSqrtCLM B v) =
      normalProjCLM w (ellipticSqrtCLM B (normalProjCLM w_t v)) := by
    conv_lhs => rw [show v = tangentProjCLM w_t v + normalProjCLM w_t v by
      rw [tangentProjCLM_apply, sub_add_cancel]]
    rw [map_add, map_add, hker _ (normalProjCLM_tangentProjCLM hw_t v), zero_add]
  rw [hproj]
  exact (norm_normalProjCLM_le hw_orth _).trans
    (norm_ellipticSqrtCLM_le_inv_sqrt_mul hB hlam hlow hupp _)

/-- Pushforward of an orthonormal `(d - k)`-frame through `ellipticSqrtCLM (A z)` at a point
`z ∈ U` of a uniformly elliptic matrix field on an arbitrary domain `U`. -/
theorem exists_pushforward_normalFrame_at {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsUniformlyEllipticMatrixField lam A U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U) {k : ℕ} (hk : k ≤ d)
    (w_t : Fin (d - k) → EuclideanSpace ℝ (Fin d)) (hw_t : Orthonormal ℝ w_t) :
    ∃ w : Fin (d - k) → EuclideanSpace ℝ (Fin d), Orthonormal ℝ w ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        normalProjCLM w_t v = 0 → normalProjCLM w (ellipticSqrtCLM (A z) v) = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        ‖normalProjCLM w (ellipticSqrtCLM (A z) v)‖ ≤
          (Real.sqrt lam)⁻¹ * ‖normalProjCLM w_t v‖ :=
  let ⟨hsym, hlow, hupp⟩ := elliptic_quad_at hA hz
  exists_pushforward_normalFrame hA.1 hsym hlow hupp hk w_t hw_t

/-- Transfer of adapted `L²` oscillation from `z` at scale `40 * s₁` to any `x ∈ B(z, s)` at
scale `s₁ * r'` for `r' ∈ [r'_min, 16]`, using normalized doubling and local Schauder bounds. -/
theorem sqrt_S_le_mul_sqrt_adaptedOsc {lam α M N₀ r'_min C_sch : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hr'_pos : 0 < r'_min)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsUniformlyEllipticMatrixField lam A (ball 0 4))
    (hM_hol : HasHolderMatrixBound α M A (ball 0 4))
    (hsol : IsWeakDivFormSolutionOn A u (ball 0 4))
    (hdoub : HasNormalizedBallL2DoublingOn u 0 1 N₀)
    (hnc : ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
      ∃ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u p ≠ u q)
    (hsch_loc : ∀ (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (w : EuclideanSpace ℝ (Fin d) → ℝ),
      IsUniformlyEllipticMatrixField (lam ^ 2) B (ball 0 10) →
      HasHolderMatrixBound α 1 B (ball 0 10) → IsWeakDivFormSolutionOn B w (ball 0 10) →
      IntegrableOn (fun y ↦ (w y - w 0) ^ 2) (ball 0 10) volume →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8,
        |w y - w 0| ≤ 8 * C_sch *
          Real.sqrt (∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) 10, (w t - w 0) ^ 2))
    {s r' : ℝ} (hs : 0 < s) (hr'_mem : r' ∈ Icc r'_min 16)
    {z x : EuclideanSpace ℝ (Fin d)} (hz : z ∈ ball 0 (3 / 2)) (hx_z : x ∈ ball z s)
    (hK_le1 : ((d : ℝ) * lam⁻¹ * (Real.sqrt lam)⁻¹ ^ α * M) *
      ((2 : ℝ) ^ (ellipticDyadicShift lam) * s) ^ α ≤ 1)
    (hpow_big : (2 : ℝ) ^ (max (Nat.clog 2 (Nat.ceil (16 / r'_min)) +
      3 * ellipticDyadicShift lam + 4) (7 + 3 * ellipticDyadicShift lam)) * s ≤ 1) :
    let kL := ellipticDyadicShift lam; let s₁ := (2 : ℝ) ^ kL * s
    let vol10 := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 10)
    let m_r := Nat.clog 2 (Nat.ceil (16 / r'_min))
    let D_zx := 2 * (Real.sqrt lam)⁻¹ ^ (2 * d) *
      (((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (3 + 2 * kL) + 64 * C_sch ^ 2 * vol10)
    let D_16r := (16 / 10 : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m_r + 2 * kL)
    0 < adaptedOsc A u x (s₁ * r') ∧
      vol10 * adaptedOsc A u z (40 * s₁) ≤
        vol10 * (D_zx * D_16r) * adaptedOsc A u x (s₁ * r') := by
  intro kL s₁ vol10 m_r D_zx D_16r
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_le1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr hlam1
  have hk_ge : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ kL := inv_sqrt_le_two_pow_ellipticDyadicShift
  have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ kL := one_le_two_pow_ellipticDyadicShift lam
  have hu_cont : ContinuousOn u (ball 0 4) := (isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn
  have hs₁_pos : 0 < s₁ := mul_pos (pow_pos zero_lt_two kL) hs
  have hr'_p : 0 < r' := lt_of_lt_of_le hr'_pos hr'_mem.1
  let m_big := max (m_r + 3 * kL + 4) (7 + 3 * kL)
  have hpow_le : ∀ k : ℕ, k ≤ m_big → (2 : ℝ) ^ k * s ≤ 1 := fun k hk ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hs.le).trans hpow_big
  have hx2 : x ∈ ball (0 : Euc d) 2 := by
    have h1 := hpow_le 1 (by dsimp only [m_big]; omega); rw [pow_one] at h1
    rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hz
    have hxz : ‖x - z‖ < s := by simpa [mem_ball, dist_eq_norm] using hx_z
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - z) z
    linarith only [htri, hxz, hz, h1]
  have hx4 : x ∈ ball (0 : Euc d) 4 := ball_subset_ball (by norm_num) hx2
  have hz4 : z ∈ ball (0 : Euc d) 4 := ball_subset_ball (by norm_num) hz
  have hmr_ge : 16 / r' ≤ (2 : ℝ) ^ m_r :=
    (div_le_div_of_nonneg_left (by norm_num) hr'_pos hr'_mem.1).trans
      ((Nat.le_ceil _).trans (by dsimp only [m_r]; exact_mod_cast Nat.le_pow_clog one_lt_two _))
  have hmr_sm : (2 : ℝ) ^ (m_r + 2 * kL) * (s₁ * r') ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ (m_r + 2 * kL) * ((2 : ℝ) ^ kL * s * 16) := by gcongr; exact hr'_mem.2
      _ = (2 : ℝ) ^ (m_r + 3 * kL + 4) * s := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num,
            show m_r + 3 * kL + 4 = m_r + 2 * kL + kL + 4 by omega]; simp only [pow_add]; ring
      _ ≤ 1 := hpow_le _ (le_max_left _ _)
  obtain ⟨hosc_x_pos, hdb_16⟩ := adaptedOsc_pos_and_doubling hA hu_cont hdoub hnc hx2
    (mul_pos hs₁_pos hr'_p) (by rw [one_le_div hr'_p]; exact hr'_mem.2) m_r hmr_ge hmr_sm
  rw [show 16 / r' * (s₁ * r') = 16 * s₁ by field_simp [hr'_p.ne']] at hdb_16
  have h16_le : adaptedOsc A u x (16 * s₁) ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m_r + 2 * kL) * adaptedOsc A u x (s₁ * r') :=
    hdb_16.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ((one_le_div hr'_p).mpr hr'_mem.2)))
      (by positivity)) hosc_x_pos.le).trans_eq (by ring))
  have hinv16 : (Real.sqrt lam)⁻¹ * (16 * s₁) ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ kL * (16 * ((2 : ℝ) ^ kL * s)) := by gcongr
      _ = (2 : ℝ) ^ (4 + 2 * kL) * s := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, show 4 + 2 * kL = 4 + kL + kL by omega]
          simp only [pow_add]; ring
      _ ≤ 1 := hpow_le _ (le_trans (by omega) (le_max_right _ _))
  have h10_le : adaptedOsc A u x (10 * s₁) ≤ D_16r * adaptedOsc A u x (s₁ * r') := by
    have hmono := adaptedOsc_mono_le (r₁ := 10 * s₁) (r₂ := 16 * s₁) hA hu_cont hx2
      (mul_pos (by norm_num) hs₁_pos) (by linarith only [hs₁_pos]) hinv16
    rw [show 16 * s₁ / (10 * s₁) = 16 / 10 by rw [mul_div_mul_right _ _ hs₁_pos.ne']] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left h16_le (by positivity)).trans_eq
      (by dsimp only [D_16r]; ring))
  have hosc10_nn : 0 ≤ adaptedOsc A u x (10 * s₁) := by
    change 0 ≤ harmonicSolidOsc (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) (10 * s₁)
    exact harmonicSolidOsc_nonneg _ _
  have huz_ux : (u z - u x) ^ 2 ≤ 64 * C_sch ^ 2 * vol10 * adaptedOsc A u x (10 * s₁) := by
    obtain ⟨hsym_x, hlow_x, hupp_x⟩ := elliptic_quad_at hA hx4
    have hmaps_x : MapsTo (fun y ↦ x + s₁ • ellipticSqrtCLM (A x) y)
        (closedBall 0 10) (ball 0 4) := fun y hy ↦ by
      rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hx2
      have hnn : 0 ≤ (Real.sqrt lam)⁻¹ * s₁ := by positivity
      have hstep : ‖s₁ • ellipticSqrtCLM (A x) y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₁_pos]
        calc _ ≤ s₁ * ((Real.sqrt lam)⁻¹ * 10) := mul_le_mul_of_nonneg_left
              ((norm_ellipticSqrtCLM_le_inv_sqrt_mul hsym_x hlam hlow_x hupp_x y).trans
                (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by positivity)))
              hs₁_pos.le
          _ ≤ (Real.sqrt lam)⁻¹ * (16 * s₁) := by linarith only [hnn]
          _ ≤ 1 := hinv16
      exact (norm_add_le x _).trans_lt (by linarith only [hx2, hstep])
    let wx : Euc d → ℝ := fun y ↦ u (x + s₁ • ellipticSqrtCLM (A x) y)
    have hwx_int : IntegrableOn (fun y ↦ (wx y - wx 0) ^ 2) (ball 0 10) volume :=
      ((((hu_cont.comp (continuousOn_const.add
        ((ellipticSqrtCLM (A x)).continuous.continuousOn.const_smul s₁)) hmaps_x).sub
        continuousOn_const).pow 2).integrableOn_compact (isCompact_closedBall 0 10)).mono_set
          ball_subset_closedBall
    have hmaps_x' := hmaps_x.mono_left ball_subset_closedBall
    have hbd_x := hsch_loc (adaptedMatrix A x s₁) wx
      (isUniformlyEllipticMatrixField_adaptedMatrix hA hx4 hmaps_x')
      ((hasHolderMatrixBound_adaptedMatrix hA hx4 hM_hol hs₁_pos hmaps_x').mono_const hK_le1)
      (isWeakDivFormSolutionOn_adapted hsol hA hx4 hs₁_pos isOpen_ball hmaps_x') hwx_int
    let yz : Euc d := ellipticCoordInv A x s₁ z
    have hyz_mem : yz ∈ closedBall (0 : Euc d) 8 := by
      rw [mem_closedBall_zero_iff]
      have hzx : ‖z - x‖ < s := by rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hx_z
      have hlt1 : ‖yz‖ ≤ 1 := (ellipticCoordInv_norm_le hA hlam hx4 hs z).trans
        ((mul_le_mul_of_nonneg_left hzx.le (by positivity)).trans_eq (inv_mul_cancel₀ hs.ne'))
      linarith only [hlt1]
    have hint_wx : ∫ t in ball (0 : Euc d) 10, (wx t - wx 0) ^ 2 =
        vol10 * adaptedOsc A u x (10 * s₁) := by
      have h1 : harmonicSolidOsc wx 10 = adaptedOsc A u x (10 * s₁) := by
        have hosc : adaptedOsc A u x (10 * s₁) =
            harmonicSolidOsc (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) (10 * s₁) := rfl
        rw [show wx = fun y ↦ u (x + ellipticSqrtCLM (A x) (s₁ • y)) by
            ext y; simp [wx, map_smul],
          harmonicSolidOsc_comp_smul (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) hs₁_pos
            (by norm_num), hosc, mul_comm]
      rw [← h1, harmonicSolidOsc_eq]
      exact (mul_inv_cancel_left₀ (volume_real_ball_pos 0 (by norm_num)).ne' _).symm
    have hstep := hbd_x yz hyz_mem
    rw [hint_wx,
      show wx yz = u z by
        dsimp only [wx, yz]; rw [ellipticCoordInv_apply hA hlam hx4 hs₁_pos.ne'],
      show wx 0 = u x by simp [wx]] at hstep
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hstep 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg measureReal_nonneg hosc10_nn)] at hsq
    exact hsq.trans_eq (by ring)
  obtain ⟨hJz_lo, hJz_hi, hsand_z⟩ := integral_ball_ellipticSqrtCLM_sandwich hA hz4
  obtain ⟨hJx_lo, -, hsand_x⟩ := integral_ball_ellipticSqrtCLM_sandwich hA hx4
  set Jz := |(ellipticSqrt (A z)).det|⁻¹
  set Jx := |(ellipticSqrt (A x)).det|⁻¹
  have hJz_pos : 0 < Jz := lt_of_lt_of_le (pow_pos hsq_pos d) hJz_lo
  have hJx_pos : 0 < Jx := lt_of_lt_of_le (pow_pos hsq_pos d) hJx_lo
  let r40 := (Real.sqrt lam)⁻¹ * (40 * s₁); let r41 := 41 * (Real.sqrt lam)⁻¹ * s₁
  have h40_rad_le1 : r40 ≤ 1 := by
    calc r40 ≤ (2 : ℝ) ^ kL * (64 * ((2 : ℝ) ^ kL * s)) := by
          dsimp only [r40]; gcongr; norm_num
      _ = (2 : ℝ) ^ (6 + 2 * kL) * s := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, show 6 + 2 * kL = 6 + kL + kL by omega]
          simp only [pow_add]; ring
      _ ≤ 1 := hpow_le _ (le_trans (by omega) (le_max_right _ _))
  have h41_le_m : r41 ≤ (2 : ℝ) ^ (3 + 2 * kL) * (Real.sqrt lam * (10 * s₁)) := by
    have hinv_sq : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ (2 * kL) * Real.sqrt lam := by
      have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk_ge 2) hsq_pos.le
      rw [show ((Real.sqrt lam)⁻¹) ^ 2 * Real.sqrt lam = (Real.sqrt lam)⁻¹ by
        field_simp [hsq_pos.ne'], ← pow_mul, mul_comm kL 2] at hm; exact hm
    calc r41 ≤ 80 * ((2 : ℝ) ^ (2 * kL) * Real.sqrt lam) * s₁ := by
          dsimp only [r41]; gcongr; norm_num
      _ = (2 : ℝ) ^ (3 + 2 * kL) * (Real.sqrt lam * (10 * s₁)) := by
          rw [pow_add]; norm_num; ring
  have hm_le1 : (2 : ℝ) ^ (3 + 2 * kL) * (Real.sqrt lam * (10 * s₁)) ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ (3 + 2 * kL) * (1 * (16 * ((2 : ℝ) ^ kL * s))) := by gcongr; norm_num
      _ = (2 : ℝ) ^ (7 + 3 * kL) * s := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num,
            show 7 + 3 * kL = 3 + 2 * kL + 4 + kL by omega]; simp only [pow_add]; ring
      _ ≤ 1 := hpow_le _ (le_max_right _ _)
  have hsub_zx : ball z r40 ⊆ ball x r41 := fun y hy ↦ by
    rw [mem_ball] at hy ⊢; dsimp only [r40, r41] at hy ⊢
    have h1 : (1 : ℝ) ≤ (Real.sqrt lam)⁻¹ := (one_le_inv₀ hsq_pos).mpr hsq_le1
    have h2 : s ≤ s₁ := le_mul_of_one_le_left hs.le hk1
    have hs_inv : s ≤ (Real.sqrt lam)⁻¹ * s₁ := by nlinarith only [h1, h2, hs]
    linarith only [dist_triangle y z x, dist_comm z x, hy, mem_ball.mp hx_z, hs_inv]
  have hint_z40 := integrableOn_sub_sq_ball_local hu_cont (ball_subset_ball (by norm_num) hz)
    h40_rad_le1
  have hint_x41 := integrableOn_sub_sq_ball_local hu_cont hx2 (h41_le_m.trans hm_le1)
  obtain ⟨-, hhi_z⟩ := hsand_z (fun y ↦ (u y - u z) ^ 2) (r := 40 * s₁)
    (mul_pos (by norm_num) hs₁_pos) (fun _ ↦ sq_nonneg _) hint_z40
  have hsplit_z : ∫ y in ball z r40, (u y - u z) ^ 2 ≤
      2 * (∫ y in ball x r41, (u y - u x) ^ 2) +
        2 * volume.real (ball z r40) * (u z - u x) ^ 2 := by
    have hrhs_int : IntegrableOn (fun y ↦ 2 * (u y - u x) ^ 2 + 2 * (u z - u x) ^ 2)
        (ball z r40) volume :=
      ((hint_x41.mono_set hsub_zx).const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)
    have hm := setIntegral_mono_on hint_z40 hrhs_int measurableSet_ball fun y _ ↦ by
      have : (u y - u x) + (u x - u z) = u y - u z := by ring
      nlinarith [sq_nonneg ((u y - u x) - (u x - u z)), this]
    rw [integral_add ((hint_x41.mono_set hsub_zx).const_mul 2)
      (integrableOn_const (C := 2 * (u z - u x) ^ 2) measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hm
    linarith only [hm, setIntegral_mono_set hint_x41 (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsub_zx.eventuallySubset]
  have hint_x10 : IntegrableOn (fun y ↦ (u y - u x) ^ 2)
      (ball x ((Real.sqrt lam)⁻¹ * (10 * s₁))) volume :=
    integrableOn_sub_sq_ball_local hu_cont hx2 (by
      have hnn : 0 ≤ (Real.sqrt lam)⁻¹ * s₁ := by positivity
      linarith only [hinv16, hnn])
  obtain ⟨hlo_x, -⟩ := hsand_x (fun y ↦ (u y - u x) ^ 2) (r := 10 * s₁)
    (mul_pos (by norm_num) hs₁_pos) (fun _ ↦ sq_nonneg _) hint_x10
  have hdb_m : ∫ y in ball x r41, (u y - u x) ^ 2 ≤
      ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (3 + 2 * kL) *
        ∫ y in ball x (Real.sqrt lam * (10 * s₁)), (u y - u x) ^ 2 :=
    (setIntegral_mono_set (integrableOn_sub_sq_ball_local hu_cont hx2 hm_le1)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (ball_subset_ball h41_le_m).eventuallySubset).trans
      (setIntegral_ball_two_pow_mul_le_local hdoub hx2 (by positivity) (3 + 2 * kL) hm_le1)
  let V40 := volume.real (ball (0 : Euc d) (40 * s₁))
  let V10 := volume.real (ball (0 : Euc d) (10 * s₁))
  have hV1 : volume.real (ball (0 : Euc d) 1) ≠ 0 := (volume_real_ball_pos 0 zero_lt_one).ne'
  have hvol_10 : V40⁻¹ * V10 ≤ 1 := by
    dsimp only [V40, V10]
    rw [volume_real_ball_eq 0 (mul_pos (by norm_num) hs₁_pos),
      volume_real_ball_eq 0 (mul_pos (by norm_num) hs₁_pos),
      show (40 * s₁) ^ d = (4 : ℝ) ^ d * (10 * s₁) ^ d by rw [← mul_pow]; congr 1; ring]
    have h10d : (10 * s₁) ^ d ≠ 0 := pow_ne_zero d (mul_pos (by norm_num) hs₁_pos).ne'
    rw [show ((4 : ℝ) ^ d * (10 * s₁) ^ d * volume.real (ball (0 : Euc d) 1))⁻¹ *
      ((10 * s₁) ^ d * volume.real (ball (0 : Euc d) 1)) = ((4 : ℝ) ^ d)⁻¹ by
        field_simp [hV1, h10d]]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hvol_z : V40⁻¹ * volume.real (ball z r40) = (Real.sqrt lam)⁻¹ ^ d := by
    dsimp only [V40, r40]
    rw [volume_real_ball_eq 0 (mul_pos (by norm_num) hs₁_pos),
      volume_real_ball_eq z (mul_pos (inv_pos.mpr hsq_pos) (mul_pos (by norm_num) hs₁_pos)),
      mul_pow, mul_inv]
    have h40_ne : (40 * s₁) ^ d ≠ 0 := pow_ne_zero d (mul_pos (by norm_num) hs₁_pos).ne'
    field_simp [hV1, h40_ne]; ring
  have hJx_div : ∫ y in ball x (Real.sqrt lam * (10 * s₁)), (u y - u x) ^ 2 ≤
      Jx⁻¹ * (V10 * adaptedOsc A u x (10 * s₁)) := by
    rw [show V10 * adaptedOsc A u x (10 * s₁) =
      ∫ w in ball (0 : Euc d) (10 * s₁), (u (x + ellipticSqrtCLM (A x) w) - u x) ^ 2 by
        have hosc : adaptedOsc A u x (10 * s₁) =
            harmonicSolidOsc (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) (10 * s₁) := rfl
        dsimp only [V10]; rw [hosc, harmonicSolidOsc_eq, map_zero, add_zero]
        exact mul_inv_cancel_left₀
          (volume_real_ball_pos 0 (mul_pos (by norm_num) hs₁_pos)).ne' _]
    have hm := mul_le_mul_of_nonneg_left hlo_x (inv_nonneg.mpr hJx_pos.le)
    rwa [inv_mul_cancel_left₀ hJx_pos.ne'] at hm
  have hJJ : Jz * Jx⁻¹ ≤ (Real.sqrt lam)⁻¹ ^ (2 * d) :=
    (mul_le_mul hJz_hi (show Jx⁻¹ ≤ (Real.sqrt lam)⁻¹ ^ d by
      rw [inv_pow]; exact inv_anti₀ (pow_pos hsq_pos d) hJx_lo)
      (by positivity) (by positivity)).trans_eq (by rw [← pow_add, two_mul])
  have hJz_sq : Jz * (Real.sqrt lam)⁻¹ ^ d ≤ (Real.sqrt lam)⁻¹ ^ (2 * d) :=
    (mul_le_mul_of_nonneg_right hJz_hi (by positivity)).trans_eq (by rw [← pow_add, two_mul])
  have hosc_z40 : adaptedOsc A u z (40 * s₁) ≤ D_zx * adaptedOsc A u x (10 * s₁) := by
    let P_m := ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (3 + 2 * kL)
    have ht1 : V40⁻¹ * (Jz * (2 * ∫ y in ball x r41, (u y - u x) ^ 2)) ≤
        2 * (Real.sqrt lam)⁻¹ ^ (2 * d) * P_m * adaptedOsc A u x (10 * s₁) := by
      calc _ ≤ V40⁻¹ *
            (Jz * (2 * (P_m * (Jx⁻¹ * (V10 * adaptedOsc A u x (10 * s₁)))))) := by
            gcongr; exact hdb_m.trans (mul_le_mul_of_nonneg_left hJx_div (by positivity))
        _ = 2 * (Jz * Jx⁻¹) * P_m * (V40⁻¹ * V10) * adaptedOsc A u x (10 * s₁) := by ring
        _ ≤ 2 * (Real.sqrt lam)⁻¹ ^ (2 * d) * P_m * 1 *
              adaptedOsc A u x (10 * s₁) := by gcongr
        _ = _ := by ring
    have ht2 : V40⁻¹ * (Jz * (2 * volume.real (ball z r40) * (u z - u x) ^ 2)) ≤
        2 * (Real.sqrt lam)⁻¹ ^ (2 * d) * (64 * C_sch ^ 2 * vol10) *
          adaptedOsc A u x (10 * s₁) := by
      calc _ = 2 * (Jz * (V40⁻¹ * volume.real (ball z r40))) * (u z - u x) ^ 2 := by ring
        _ = 2 * (Jz * (Real.sqrt lam)⁻¹ ^ d) * (u z - u x) ^ 2 := by rw [hvol_z]
        _ ≤ 2 * (Real.sqrt lam)⁻¹ ^ (2 * d) *
              (64 * C_sch ^ 2 * vol10 * adaptedOsc A u x (10 * s₁)) := by gcongr
        _ = _ := by ring
    have hosc : adaptedOsc A u z (40 * s₁) =
        harmonicSolidOsc (fun w ↦ u (z + ellipticSqrtCLM (A z) w)) (40 * s₁) := rfl
    rw [hosc, harmonicSolidOsc_eq, map_zero, add_zero]
    calc _ ≤ V40⁻¹ * (Jz * (2 * (∫ y in ball x r41, (u y - u x) ^ 2) +
            2 * volume.real (ball z r40) * (u z - u x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hhi_z.trans (mul_le_mul_of_nonneg_left hsplit_z hJz_pos.le))
            (by positivity)
      _ = V40⁻¹ * (Jz * (2 * ∫ y in ball x r41, (u y - u x) ^ 2)) +
          V40⁻¹ * (Jz * (2 * volume.real (ball z r40) * (u z - u x) ^ 2)) := by ring
      _ ≤ D_zx * adaptedOsc A u x (10 * s₁) := by
          have : D_zx * adaptedOsc A u x (10 * s₁) =
            2 * (Real.sqrt lam)⁻¹ ^ (2 * d) * P_m * adaptedOsc A u x (10 * s₁) +
            2 * (Real.sqrt lam)⁻¹ ^ (2 * d) * (64 * C_sch ^ 2 * vol10) *
              adaptedOsc A u x (10 * s₁) := by dsimp only [D_zx, P_m]; ring
          linarith only [ht1, ht2, this]
  exact ⟨hosc_x_pos, (mul_le_mul_of_nonneg_left (hosc_z40.trans (mul_le_mul_of_nonneg_left h10_le
    (by positivity))) measureReal_nonneg).trans_eq (by ring)⟩

/-- Logarithmic comparison between the solid-ball oscillation of the rescaled harmonic approximant
`H₀` at `Φx` and the adapted oscillation of `u` at `x`. -/
theorem harmonic_log_ratio_close_of_approx {lam α M C_sch C_up S ε₂_q K_pert η : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hM : 0 ≤ M) (hC_sch : 0 < C_sch) (hC_up : 0 < C_up)
    (hS_nn : 0 ≤ S) (hε₂_q : 0 ≤ ε₂_q) (hK_pert : 0 ≤ K_pert)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 6)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u v h H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsUniformlyEllipticMatrixField lam A (ball 0 4))
    (hM_hol : HasHolderMatrixBound α M A (ball 0 4)) (hu_cont : ContinuousOn u (ball 0 4))
    {z x Φx : EuclideanSpace ℝ (Fin d)} {s s₁ r' : ℝ} (hs : 0 < s) (hs₁ : 0 < s₁)
    (hr'_p : 0 < r') (hr'_le16 : r' ≤ 16) (hz4 : z ∈ ball 0 4) (hx2 : x ∈ ball 0 2)
    (hxz : ‖x - z‖ < s) (hΦx_b1 : Φx ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hΦx_inv : z + s₁ • ellipticSqrtCLM (A z) Φx = x)
    (hinv16 : (Real.sqrt lam)⁻¹ * (16 * s₁) ≤ 1)
    (hK_pert_eq : K_pert = 2 * (d : ℝ) * lam⁻¹ * M) (hpert_le1 : K_pert * s ^ α ≤ 1)
    (hv_eq : ∀ y, v y = u (z + (4 * s₁) • ellipticSqrtCLM (A z) y))
    (hv_sol : IsWeakDivFormSolutionOn (adaptedMatrix A z (4 * s₁)) v (ball 0 10))
    (hC1_v : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8, ‖∇ v y‖ ≤ C_sch * S)
    (hlinf6 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 6,
      |v y - h y| ≤ C_up * ε₂_q * S)
    (hH₀_eq : ∀ y, H₀ y = h ((4 : ℝ)⁻¹ • y))
    (hH₀_harm : HarmonicOnNhd H₀ U)
    (hΦx_sub : MapsTo (fun w ↦ Φx + w) (closedBall 0 r') U)
    (hosc_pos : 0 < adaptedOsc A u x (s₁ * r'))
    (herr_bd : (2 * C_up * ε₂_q + K_pert * C_sch * s ^ α) * S ≤
      η * Real.sqrt (adaptedOsc A u x (s₁ * r'))) :
    0 < harmonicSolidOsc (fun w ↦ H₀ (Φx + w)) r' ∧
      |Real.log (harmonicSolidOsc (fun w ↦ H₀ (Φx + w)) r' / adaptedOsc A u x (s₁ * r'))| ≤
        8 * η := by
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs₂_pos : 0 < 4 * s₁ := mul_pos (by norm_num) hs₁
  have hx4 : x ∈ ball (0 : Euc d) 4 := ball_subset_ball (by norm_num) hx2
  obtain ⟨hsym_z, hlow_z, hupp_z⟩ := elliptic_quad_at hA hz4
  obtain ⟨hsym_x, hlow_x, hupp_x⟩ := elliptic_quad_at hA hx4
  have hmaps_ell : ∀ (B : Matrix (Fin d) (Fin d) ℝ), B.IsSymm →
      (∀ ξ : Euc d, lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ.ofLp) →
      (∀ ξ : Euc d, B.toQuadraticForm' ξ.ofLp ≤ lam⁻¹ * ‖ξ‖ ^ 2) →
      MapsTo (fun w ↦ x + ellipticSqrtCLM B (s₁ • w)) (closedBall 0 r') (ball 0 4) := by
    intro B hB hBl hBu w hw
    rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hx2
    have hsw : ‖s₁ • w‖ ≤ 16 * s₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₁]
      exact (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hw).trans hr'_le16)
        hs₁.le).trans_eq (by ring)
    exact (norm_add_le x _).trans_lt (by
      linarith only [hx2, ((norm_ellipticSqrtCLM_le_inv_sqrt_mul hB hlam hBl hBu (s₁ • w)).trans
        (mul_le_mul_of_nonneg_left hsw (by positivity))).trans hinv16])
  let f₁ : Euc d → ℝ := fun w ↦ u (x + ellipticSqrtCLM (A x) (s₁ • w))
  let f₂ : Euc d → ℝ := fun w ↦ u (x + ellipticSqrtCLM (A z) (s₁ • w))
  let g_sh : Euc d → ℝ := fun w ↦ H₀ (Φx + w) + (u x - H₀ Φx)
  have hf₁_osc : harmonicSolidOsc f₁ r' = adaptedOsc A u x (s₁ * r') := by
    have hosc : adaptedOsc A u x (s₁ * r') =
        harmonicSolidOsc (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) (s₁ * r') := rfl
    rw [harmonicSolidOsc_comp_smul (fun w ↦ u (x + ellipticSqrtCLM (A x) w)) hs₁ hr'_p, hosc]
  have hg_osc : harmonicSolidOsc g_sh r' = harmonicSolidOsc (fun w ↦ H₀ (Φx + w)) r' := by
    rw [harmonicSolidOsc_eq, harmonicSolidOsc_eq]; congr 1
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [g_sh]; ring)
  have hf₂_eq : ∀ w, f₂ w = v ((4 : ℝ)⁻¹ • (Φx + w)) := fun w ↦ by
    rw [hv_eq]; dsimp only [f₂]; congr 1
    rw [map_smul (ellipticSqrtCLM (A z)) (4 : ℝ)⁻¹, smul_smul,
      show 4 * s₁ * 4⁻¹ = s₁ by ring, map_add, smul_add, ← add_assoc, hΦx_inv, map_smul]
  have hdiff_2g : ∀ w ∈ closedBall (0 : Euc d) r',
      |f₂ w - g_sh w| ≤ 2 * C_up * ε₂_q * S := by
    intro w hw
    have hx1 : ‖Φx‖ < 1 := mem_ball_zero_iff.mp hΦx_b1
    have hw16 : ‖w‖ ≤ 16 := (mem_closedBall_zero_iff.mp hw).trans hr'_le16
    have h1m : (4 : ℝ)⁻¹ • (Φx + w) ∈ closedBall (0 : Euc d) 6 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]; linarith only [norm_add_le Φx w, hx1, hw16]
    have h0m : (4 : ℝ)⁻¹ • Φx ∈ closedBall (0 : Euc d) 6 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]; linarith only [hx1]
    rw [show f₂ w - g_sh w =
      (v ((4 : ℝ)⁻¹ • (Φx + w)) - h ((4 : ℝ)⁻¹ • (Φx + w))) -
      (v ((4 : ℝ)⁻¹ • Φx) - h ((4 : ℝ)⁻¹ • Φx)) by
        dsimp only [g_sh]
        rw [hf₂_eq w, show u x = f₂ 0 by simp [f₂], hf₂_eq 0, add_zero, hH₀_eq, hH₀_eq]
        ring]
    exact (abs_sub _ _).trans ((add_le_add (hlinf6 _ h1m) (hlinf6 _ h0m)).trans_eq (by ring))
  have hdiff_12 : ∀ w ∈ closedBall (0 : Euc d) r',
      |f₁ w - f₂ w| ≤ K_pert * C_sch * s ^ α * S := by
    intro w hw
    let ΔA := ellipticSqrtCLM (A x) (s₁ • w) - ellipticSqrtCLM (A z) (s₁ • w)
    let y₂ : Euc d := (4 : ℝ)⁻¹ • (Φx + w)
    let y₁ : Euc d := y₂ + (4 * s₁)⁻¹ • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (ellipticSqrt (A z))⁻¹ ΔA
    have hy₂_cb : y₂ ∈ closedBall (0 : Euc d) 5 := by
      rw [mem_closedBall_zero_iff]; dsimp only [y₂]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
      linarith only [norm_add_le Φx w, mem_ball_zero_iff.mp hΦx_b1,
        (mem_closedBall_zero_iff.mp hw).trans hr'_le16]
    have hdy_le : ‖y₁ - y₂‖ ≤ K_pert * s ^ α := by
      rw [show y₁ - y₂ = (4 * s₁)⁻¹ • Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (ellipticSqrt (A z))⁻¹ ΔA by dsimp only [y₁]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₂_pos)]
      have h2 : ‖ΔA‖ ≤ (2 * Real.sqrt lam)⁻¹ * (d : ℝ) * M * s ^ α * (s₁ * 16) := by
        have hAxz : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A x - A z)‖ ≤
            (d : ℝ) * M * s ^ α :=
          (norm_toEuclideanCLM_sub_le_of_hasHolderMatrixBound hM_hol hx4 hz4).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxz.le hα0.le)
              (by positivity))
        have hsw : ‖s₁ • w‖ ≤ s₁ * 16 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₁]
          exact mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hw).trans hr'_le16) hs₁.le
        have hop := ContinuousLinearMap.le_opNorm
          (ellipticSqrtCLM (A x) - ellipticSqrtCLM (A z)) (s₁ • w)
        rw [sub_apply] at hop
        exact hop.trans ((mul_le_mul ((norm_ellipticSqrtCLM_sub_le hsym_x hsym_z hlam hlow_x
          hlow_z).trans (mul_le_mul_of_nonneg_left hAxz (by positivity))) hsw (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      calc (4 * s₁)⁻¹ * _ ≤ (4 * s₁)⁻¹ * ((Real.sqrt lam)⁻¹ *
            ((2 * Real.sqrt lam)⁻¹ * (d : ℝ) * M * s ^ α * (s₁ * 16))) :=
            mul_le_mul_of_nonneg_left ((norm_toEuclideanCLM_ellipticSqrt_inv_apply_le hsym_z hlam
              hlow_z _).trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
        _ = K_pert * s ^ α := by
            rw [hK_pert_eq]; field_simp [hs₁.ne', hsq_pos.ne', hlam.ne']
            rw [show Real.sqrt lam ^ 2 = lam from Real.sq_sqrt hlam.le]; ring
    have hy₁_cb : y₁ ∈ closedBall (0 : Euc d) 8 := by
      rw [mem_closedBall_zero_iff]
      have htri : ‖y₁‖ ≤ ‖y₁ - y₂‖ + ‖y₂‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y₁ - y₂) y₂
      linarith only [htri, hdy_le, hpert_le1, mem_closedBall_zero_iff.mp hy₂_cb]
    have hvy₁ : v y₁ = f₁ w := by
      have hc := ContinuousLinearMap.ext_iff.mp (ellipticSqrtCLM_comp_inv hsym_z hlam hlow_z) ΔA
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
      have hvy₂ : z + (4 * s₁) • ellipticSqrtCLM (A z) y₂ =
          x + ellipticSqrtCLM (A z) (s₁ • w) := by
        dsimp only [y₂]; rw [map_smul, smul_smul, show 4 * s₁ * 4⁻¹ = s₁ by ring,
          map_add, smul_add, ← add_assoc, hΦx_inv, map_smul]
      rw [hv_eq]; dsimp only [f₁, y₁]; congr 1
      rw [map_add, smul_add, ← add_assoc, hvy₂,
        map_smul (ellipticSqrtCLM (A z)) (4 * s₁)⁻¹, smul_smul,
        mul_inv_cancel₀ hs₂_pos.ne', one_smul, hc]; dsimp only [ΔA]; abel
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := v) (s := closedBall 0 8)
      (C := C_sch * S) (fun t ht ↦ ((isWeakDivFormSolutionOn_iff.mp hv_sol).2.1.contDiffAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) ht))).differentiableAt
        one_ne_zero)
      (fun t ht ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hC1_v t ht)
      (convex_closedBall 0 8) (closedBall_subset_closedBall (by norm_num) hy₂_cb) hy₁_cb
    rw [Real.norm_eq_abs, hvy₁, ← hf₂_eq w] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hdy_le (by positivity)).trans_eq (by ring))
  have hf₁_c : ContinuousOn f₁ (closedBall 0 r') :=
    hu_cont.comp (continuousOn_const.add ((ellipticSqrtCLM (A x)).continuous.continuousOn.comp
      (continuousOn_id.const_smul s₁) (mapsTo_univ _ _))) (hmaps_ell (A x) hsym_x hlow_x hupp_x)
  have hf₂_c : ContinuousOn f₂ (closedBall 0 r') :=
    hu_cont.comp (continuousOn_const.add ((ellipticSqrtCLM (A z)).continuous.continuousOn.comp
      (continuousOn_id.const_smul s₁) (mapsTo_univ _ _))) (hmaps_ell (A z) hsym_z hlow_z hupp_z)
  have hg_c : ContinuousOn g_sh (closedBall 0 r') :=
    (hH₀_harm.continuousOn.comp (continuousOn_const.add continuousOn_id)
      hΦx_sub).add continuousOn_const
  have hd12 := sqrt_harmonicSolidOsc_sub_le_of_linf hr'_p (by positivity)
    (by simp [f₁, f₂]) hf₁_c hf₂_c fun w hw ↦ hdiff_12 w (ball_subset_closedBall hw)
  have hd2g := sqrt_harmonicSolidOsc_sub_le_of_linf hr'_p (by positivity)
    (by dsimp only [f₂, g_sh]; simp) hf₂_c hg_c
    fun w hw ↦ hdiff_2g w (ball_subset_closedBall hw)
  rw [hf₁_osc] at hd12; rw [hg_osc] at hd2g
  have hbd := abs_le.mp
    (((abs_sub_le _ _ _).trans ((add_le_add hd12 hd2g).trans_eq (by ring))).trans herr_bd)
  have hH₀x_nn := harmonicSolidOsc_nonneg (fun w ↦ H₀ (Φx + w)) r'
  refine PaperLib.Analysis.MeanInequalities.abs_log_div_le_of_sq_bounds
    hosc_pos hη0 (by linarith only [hη_le]) ?_ ?_
  · have hp := pow_le_pow_left₀ (mul_nonneg (by linarith only [hη_le]) (Real.sqrt_nonneg _))
      (show (1 - η) * Real.sqrt (adaptedOsc A u x (s₁ * r')) ≤
        Real.sqrt (harmonicSolidOsc (fun w ↦ H₀ (Φx + w)) r') by linarith only [hbd.2]) 2
    rwa [mul_pow, Real.sq_sqrt hosc_pos.le, Real.sq_sqrt hH₀x_nn] at hp
  · have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show Real.sqrt (harmonicSolidOsc (fun w ↦ H₀ (Φx + w)) r') ≤
        (1 + η) * Real.sqrt (adaptedOsc A u x (s₁ * r')) by linarith only [hbd.1]) 2
    rwa [mul_pow, Real.sq_sqrt hosc_pos.le, Real.sq_sqrt hH₀x_nn] at hp

/-- Converts closeness of the harmonic solid-ball frequency to `adaptedFreq` into a homogeneity
pinching bound controlled by the modified frequency drop between `2^(kL + 2) s` and
`2^(kL + 3) s`, for any harmonic function on `closedBall 0 R` with `16 < R`. -/
theorem harmonic_pinching_of_freq_close (hd : 2 ≤ d)
    {lam α C_mod Θ₀ C_freq δ_ex r'_min s R : ℝ}
    (hα0 : 0 < α) (hs : 0 < s) (hr'_le : r'_min ≤ 4) (h16R : 16 < R)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u H : EuclideanSpace ℝ (Fin d) → ℝ} {x Φx : EuclideanSpace ℝ (Fin d)}
    (hHx_harm : HarmonicOnNhd (fun w ↦ H (Φx + w)) (closedBall 0 R))
    (hpos_r' : ∀ r' ∈ Icc r'_min 16, 0 < harmonicSolidOsc (fun w ↦ H (Φx + w)) r')
    (hfreq_8_16 : harmonicSolidOsc (fun w ↦ H (Φx + w)) 16 /
      harmonicSolidOsc (fun w ↦ H (Φx + w)) 8 ≤ (4 : ℝ) ^ Θ₀)
    (hfreq_close : ∀ r' ∈ Icc r'_min 8,
      |Real.log (harmonicSolidOsc (fun w ↦ H (Φx + w)) (2 * r') /
        harmonicSolidOsc (fun w ↦ H (Φx + w)) r') / (2 * Real.log 2) -
        adaptedFreq A u x ((2 : ℝ) ^ (ellipticDyadicShift lam) * s * r')| ≤
        C_freq * s ^ (freqErrExp d α + δ_ex))
    (habs_le : 2 * C_freq * s ^ δ_ex ≤
      C_mod * ((8 : ℝ) ^ (freqErrExp d α) - (4 : ℝ) ^ (freqErrExp d α)) *
        ((2 : ℝ) ^ (ellipticDyadicShift lam)) ^ (freqErrExp d α)) :
    ∃ N_x : ℝ, 1 ≤ N_x ∧ N_x ≤ Θ₀ ∧
      ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 8,
        (⟪w, ∇ (fun t ↦ H (Φx + t)) w⟫_ℝ - N_x * (H (Φx + w) - H Φx)) ^ 2 ≤
        ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
          (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 8, (H (Φx + w) - H Φx) ^ 2) *
          (modFreq C_mod (freqErrExp d α) A u x
              ((2 : ℝ) ^ (ellipticDyadicShift lam + 3) * s) -
            modFreq C_mod (freqErrExp d α) A u x
              ((2 : ℝ) ^ (ellipticDyadicShift lam + 2) * s)) := by
  have _ := hα0
  set kL := ellipticDyadicShift lam; set β₀ := freqErrExp d α; set s₁ := (2 : ℝ) ^ kL * s
  have hpos8' : 0 < harmonicSolidOsc (fun w ↦ H (Φx + w)) (2 * 4) := by
    simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using
      hpos_r' 8 ⟨hr'_le.trans (by norm_num), by norm_num⟩
  have h16' : harmonicSolidOsc (fun w ↦ H (Φx + w)) (4 * 4) /
      harmonicSolidOsc (fun w ↦ H (Φx + w)) (2 * 4) ≤ (4 : ℝ) ^ Θ₀ := by
    simpa only [show (4 : ℝ) * 4 = 16 by norm_num, show (2 : ℝ) * 4 = 8 by norm_num] using
      hfreq_8_16
  obtain ⟨N_x, hN1, hNΘ, hNint⟩ := harmonic_homogeneity_error_le_pinching hd
    (by norm_num : (0 : ℝ) < 4) (by linarith only [h16R] : (4 : ℝ) * 4 < R)
    hHx_harm hpos8' h16'
  rw [show (2 : ℝ) * 4 = 8 by norm_num, show (4 : ℝ) * 4 = 16 by norm_num, add_zero] at hNint
  have hcl8 := (abs_le.mp (hfreq_close 8 ⟨hr'_le.trans (by norm_num), le_rfl⟩)).2
  have hcl4 := (abs_le.mp (hfreq_close 4 ⟨hr'_le, by norm_num⟩)).1
  rw [show (2 : ℝ) * 8 = 16 by norm_num] at hcl8
  rw [show (2 : ℝ) * 4 = 8 by norm_num] at hcl4
  have h8eq : (2 : ℝ) ^ (kL + 3) * s = s₁ * 8 := by
    dsimp only [s₁]; rw [pow_add]; norm_num; ring
  have h4eq : (2 : ℝ) ^ (kL + 2) * s = s₁ * 4 := by
    dsimp only [s₁]; rw [pow_add]; norm_num; ring
  have hpow_diff : C_mod * (s₁ * 8) ^ β₀ - C_mod * (s₁ * 4) ^ β₀ =
      C_mod * ((8 : ℝ) ^ β₀ - (4 : ℝ) ^ β₀) * ((2 : ℝ) ^ kL) ^ β₀ * s ^ β₀ := by
    rw [show s₁ * 8 = (8 * (2 : ℝ) ^ kL) * s by dsimp only [s₁]; ring,
      show s₁ * 4 = (4 * (2 : ℝ) ^ kL) * s by dsimp only [s₁]; ring,
      Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) hs.le,
      Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity)]; ring
  have habs_s : 2 * C_freq * s ^ (β₀ + δ_ex) ≤
      C_mod * ((8 : ℝ) ^ β₀ - (4 : ℝ) ^ β₀) * ((2 : ℝ) ^ kL) ^ β₀ * s ^ β₀ := by
    rw [Real.rpow_add hs]
    exact (mul_le_mul_of_nonneg_right habs_le (Real.rpow_nonneg hs.le β₀)).trans_eq' (by ring)
  have hΔ_le : Real.log (harmonicSolidOsc (fun w ↦ H (Φx + w)) 16 /
      harmonicSolidOsc (fun w ↦ H (Φx + w)) 8) / (2 * Real.log 2) -
      Real.log (harmonicSolidOsc (fun w ↦ H (Φx + w)) 8 /
      harmonicSolidOsc (fun w ↦ H (Φx + w)) 4) / (2 * Real.log 2) ≤
      modFreq C_mod (freqErrExp d α) A u x ((2 : ℝ) ^ (kL + 3) * s) -
        modFreq C_mod (freqErrExp d α) A u x ((2 : ℝ) ^ (kL + 2) * s) := by
    have hm1 : modFreq C_mod (freqErrExp d α) A u x ((2 : ℝ) ^ (kL + 3) * s) =
        adaptedFreq A u x ((2 : ℝ) ^ (kL + 3) * s) +
          C_mod * ((2 : ℝ) ^ (kL + 3) * s) ^ β₀ := rfl
    have hm2 : modFreq C_mod (freqErrExp d α) A u x ((2 : ℝ) ^ (kL + 2) * s) =
        adaptedFreq A u x ((2 : ℝ) ^ (kL + 2) * s) +
          C_mod * ((2 : ℝ) ^ (kL + 2) * s) ^ β₀ := rfl
    rw [hm1, hm2, h8eq, h4eq]; linarith only [hcl8, hcl4, habs_s, hpow_diff]
  refine ⟨N_x, hN1, hNΘ, ?_⟩
  exact hNint.trans (mul_le_mul_of_nonneg_left hΔ_le (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _)))

-- Non-vacuity witness for `ellipticCoordInv_apply_of_isSymm` and `ellipticSqrtCLM_adjoint`
-- at the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`.
example (z y : EuclideanSpace ℝ (Fin 2)) :
    (ellipticSqrtCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjoint =
      ellipticSqrtCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      z + (2 : ℝ) • ellipticSqrtCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (ellipticCoordInv (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) z 2 y) = y := by
  refine ⟨ellipticSqrtCLM_adjoint 1, ?_⟩
  refine ellipticCoordInv_apply_of_isSymm (A := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Matrix.isSymm_one zero_lt_one (fun ξ ↦ ?_) two_ne_zero y
  rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct,
    EuclideanSpace.norm_sq_eq, one_mul]
  simp only [Real.norm_eq_abs, sq_abs, ← sq]
  exact le_rfl

end

end PaperLib.Analysis.EllipticCriticalSet

end
