/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelEquation
public import PaperLib.Analysis.HeisenbergHeat.WeightConvolution

/-!
# Carnot–Carathéodory Word Factorization, Strict Positivity, and Two-Sided Gaussian Bounds

This module proves the horizontal commutator word factorization on `HeisenbergGroupN n`, the
iterated Korányi ball-chaining Gaussian–Korányi lower bound, strict positivity, two-sided
Gaussian–Korányi bounds, and `MeasureTheory.HasGaussianKernelUpperBound` for the Gaveau–Hulanicki
heat kernel `HeisenbergGroupN.heisenbergHeatKernel`.

## Main declarations

- `HeisenbergGroupN.homDim`, `HeisenbergGroupN.homDim_def`, `HeisenbergGroupN.homDim_apply`,
  `HeisenbergGroupN.homDim_eq_homogeneousGroup`, `HeisenbergGroupN.homDim_pos`
- `HeisenbergGroupN.exists_horizontal_word_factorization`
- `HeisenbergGroupN.exists_heisenbergHeatKernel_lower_bound_of_conv`
- `HeisenbergGroupN.heisenbergHeatKernel_pos_of_conv`
- `HeisenbergGroupN.exists_heisenbergHeatKernel_two_sided_bounds_of_conv`
- `HeisenbergGroupN.exists_heisenbergHeatKernel_two_sided_rpow_bounds_of_conv`
- `HeisenbergGroupN.exists_hasGaussianKernelUpperBound_of_nonneg`
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace HeisenbergGroupN

/-! ### 1. Real Homogeneous Dimension Helper -/

section HomDim

/-- Real homogeneous dimension $Q = 2n + 2$ of `HeisenbergGroupN n`. -/
def homDim (n : ℕ) : ℝ := 2 * (n : ℝ) + 2

/-- Definitional unfolding of `HeisenbergGroupN.homDim`. -/
theorem homDim_def (n : ℕ) : homDim n = 2 * (n : ℝ) + 2 := rfl

@[simp, grind =]
theorem homDim_apply (n : ℕ) : homDim n = (homDimNat n : ℝ) := by
  rw [homDim_def]; push_cast; rfl

/-- Compatibility between `HeisenbergGroupN.homDim n` and
`HomogeneousGroup.homDim (HeisenbergGroupN n)`. -/
theorem homDim_eq_homogeneousGroup (n : ℕ) :
    homDim n = HomogeneousGroup.homDim (HeisenbergGroupN n) := by
  rw [homDim_eq, homDim_def]

/-- Positivity of the real homogeneous dimension $Q = 2n + 2 > 0$. -/
theorem homDim_pos (n : ℕ) : 0 < homDim n := by
  rw [homDim_def]; positivity

end HomDim

/-! ### 2. Horizontal Commutator Word Factorization -/

section HorizontalWordFactorization

private noncomputable def horizX {n : ℕ} (hn : 1 ≤ n) (b : ℝ) : HeisenbergGroupN n :=
  ⟨b • EuclideanSpace.single ⟨0, hn⟩ 1, 0, 0⟩

private noncomputable def horizY {n : ℕ} (hn : 1 ≤ n) (b : ℝ) : HeisenbergGroupN n :=
  ⟨0, b • EuclideanSpace.single ⟨0, hn⟩ 1, 0⟩

private theorem horizX_mul {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    horizX hn a * horizX hn b = horizX hn (a + b) := by
  ext <;> [simp [horizX, add_smul]; simp [horizX]; simp [horizX]]

private theorem horizY_mul {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    horizY hn a * horizY hn b = horizY hn (a + b) := by
  ext <;> [simp [horizY]; simp [horizY, add_smul]; simp [horizY]]

private theorem horizX_pow {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    ∀ m : ℕ, horizX hn b ^ m = horizX hn ((m : ℝ) * b)
  | 0 => by ext <;> simp [horizX]
  | m + 1 => by
    rw [pow_succ, horizX_pow hn b m, horizX_mul]
    congr 1; push_cast; ring

private theorem horizY_pow {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    ∀ m : ℕ, horizY hn b ^ m = horizY hn ((m : ℝ) * b)
  | 0 => by ext <;> simp [horizY]
  | m + 1 => by
    rw [pow_succ, horizY_pow hn b m, horizY_mul]
    congr 1; push_cast; ring

private theorem norm_smul_single_one {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    ‖b • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = |b| := by
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]

private theorem koranyiNorm_horizX {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    koranyiNorm (horizX hn b) = |b| := by
  rw [koranyiNorm_def, horizX]
  simp only [norm_smul_single_one hn b, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_sq (sq_nonneg |b|), Real.sqrt_sq (abs_nonneg b)]

private theorem koranyiNorm_horizY {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    koranyiNorm (horizY hn b) = |b| := by
  rw [koranyiNorm_def, horizY]
  simp only [norm_smul_single_one hn b, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, add_zero, Real.sqrt_sq (sq_nonneg |b|), Real.sqrt_sq (abs_nonneg b)]

private theorem inner_smul_single_one {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    inner ℝ (a • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))
      (a • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = a ^ 2 := by
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp only [PiLp.single_apply, ↓reduceIte, starRingEnd_apply, star_one, mul_one]
  ring

private theorem horiz_commutator_pos {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    horizX hn a * (horizY hn a * (horizX hn (-a) * horizY hn (-a))) = ⟨0, 0, 4 * a ^ 2⟩ := by
  ext
  · simp [horizX, horizY]
  · simp [horizX, horizY]
  · simp only [horizX, horizY, mul_x, mul_y, mul_τ, add_zero, zero_add, neg_smul, add_neg_cancel,
      inner_zero_left, inner_zero_right, inner_neg_left, inner_neg_right,
      inner_smul_single_one hn a]
    ring

private theorem horiz_commutator_neg {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    horizY hn a * (horizX hn a * (horizY hn (-a) * horizX hn (-a))) = ⟨0, 0, -(4 * a ^ 2)⟩ := by
  ext
  · simp [horizX, horizY]
  · simp [horizX, horizY]
  · simp only [horizX, horizY, mul_x, mul_y, mul_τ, add_zero, zero_add, neg_smul, add_neg_cancel,
      inner_zero_left, inner_zero_right, inner_neg_left, inner_neg_right,
      inner_smul_single_one hn a]
    ring

private theorem horiz_pair_pow {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, (⟨x, y, 0⟩ : HeisenbergGroupN n) ^ k = ⟨(k : ℝ) • x, (k : ℝ) • y, 0⟩
  | 0 => by ext <;> simp
  | k + 1 => by
    rw [pow_succ, horiz_pair_pow x y k]
    ext
    · simp [add_smul]
    · simp [add_smul]
    · simp only [mul_τ, zero_add, real_inner_smul_left, real_inner_smul_right, sub_self, mul_zero]

/-- **Horizontal commutator word factorization**: for every $n \ge 1$, $\eta \in \mathbf{H}_n$,
and $m \ge 1$, $\eta$ factors as the product of a list $L$ of $5m$ group elements each having
Korányi norm at most $|\eta|_{\mathbf{H}_n} / m$. -/
theorem exists_horizontal_word_factorization {n : ℕ} (hn : 1 ≤ n) (η : HeisenbergGroupN n)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : List (HeisenbergGroupN n),
      L.length = 5 * m ∧ L.prod = η ∧ ∀ g ∈ L, koranyiNorm g ≤ koranyiNorm η / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : HeisenbergGroupN n := ⟨(m : ℝ)⁻¹ • η.x, (m : ℝ)⁻¹ • η.y, 0⟩
  let b : ℝ := Real.sqrt |η.τ| / (2 * (m : ℝ))
  have hb_nonneg : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hh_pow : h ^ m = ⟨η.x, η.y, 0⟩ := by
    rw [horiz_pair_pow]
    ext <;> [simp [smul_smul, hm_pos.ne']; simp [smul_smul, hm_pos.ne']; rfl]
  have hh_norm : koranyiNorm h ≤ koranyiNorm η / (m : ℝ) := by
    have h1 : h = dilation (m : ℝ)⁻¹ ⟨η.x, η.y, 0⟩ := by ext <;> simp [h]
    rw [h1, koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    refine le_of_sq_le_sq ?_ (koranyiNorm_nonneg η)
    rw [koranyiNorm_sq_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (by positivity : 0 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)]
    exact norm_sq_add_norm_sq_le_koranyiNorm_sq η
  have hb_le : b ≤ koranyiNorm η / (m : ℝ) := by
    have hsqrt : Real.sqrt |η.τ| ≤ koranyiNorm η := by
      refine le_of_sq_le_sq ?_ (koranyiNorm_nonneg η)
      rw [Real.sq_sqrt (abs_nonneg _)]
      exact abs_τ_le_koranyiNorm_sq η
    dsimp only [b]
    calc Real.sqrt |η.τ| / (2 * (m : ℝ))
        ≤ koranyiNorm η / (2 * (m : ℝ)) := div_le_div_of_nonneg_right hsqrt (by positivity)
      _ ≤ koranyiNorm η / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]
          nlinarith [koranyiNorm_nonneg η]
  have h4mb2 : 4 * ((m : ℝ) * b) ^ 2 = |η.τ| := by
    have hmb : (m : ℝ) * b = Real.sqrt |η.τ| / 2 := by dsimp [b]; field_simp
    rw [hmb, div_pow, Real.sq_sqrt (abs_nonneg _)]
    ring
  rcases le_total 0 η.τ with hτ | hτ
  · let L : List (HeisenbergGroupN n) :=
      List.replicate m h ++ (List.replicate m (horizX hn b) ++
        (List.replicate m (horizY hn b) ++
          (List.replicate m (horizX hn (-b)) ++ List.replicate m (horizY hn (-b)))))
    refine ⟨L, ?_, ?_, ?_⟩
    · simp only [L, List.length_append, List.length_replicate]; omega
    · simp only [L, List.prod_append, List.prod_replicate, hh_pow, horizX_pow, horizY_pow]
      rw [show (m : ℝ) * -b = -((m : ℝ) * b) by ring, horiz_commutator_pos hn ((m : ℝ) * b),
        h4mb2, abs_of_nonneg hτ]
      ext <;> simp
    · intro g hg
      simp only [L, List.mem_append, List.mem_replicate] at hg
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hh_norm
      · rw [koranyiNorm_horizX, abs_of_nonneg hb_nonneg]; exact hb_le
      · rw [koranyiNorm_horizY, abs_of_nonneg hb_nonneg]; exact hb_le
      · rw [koranyiNorm_horizX, abs_neg, abs_of_nonneg hb_nonneg]; exact hb_le
      · rw [koranyiNorm_horizY, abs_neg, abs_of_nonneg hb_nonneg]; exact hb_le
  · let L : List (HeisenbergGroupN n) :=
      List.replicate m h ++ (List.replicate m (horizY hn b) ++
        (List.replicate m (horizX hn b) ++
          (List.replicate m (horizY hn (-b)) ++ List.replicate m (horizX hn (-b)))))
    refine ⟨L, ?_, ?_, ?_⟩
    · simp only [L, List.length_append, List.length_replicate]; omega
    · simp only [L, List.prod_append, List.prod_replicate, hh_pow, horizX_pow, horizY_pow]
      rw [show (m : ℝ) * -b = -((m : ℝ) * b) by ring, horiz_commutator_neg hn ((m : ℝ) * b),
        h4mb2, abs_of_nonpos hτ, neg_neg]
      ext <;> simp
    · intro g hg
      simp only [L, List.mem_append, List.mem_replicate] at hg
      rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hh_norm
      · rw [koranyiNorm_horizY, abs_of_nonneg hb_nonneg]; exact hb_le
      · rw [koranyiNorm_horizX, abs_of_nonneg hb_nonneg]; exact hb_le
      · rw [koranyiNorm_horizY, abs_neg, abs_of_nonneg hb_nonneg]; exact hb_le
      · rw [koranyiNorm_horizX, abs_neg, abs_of_nonneg hb_nonneg]; exact hb_le

end HorizontalWordFactorization

/-! ### 3. Iterated Korányi Ball-Chaining Lower Bound -/

section BallChainingLowerBound

private theorem zpow_neg_succ_eq_rpow_neg_homDim_div_two (n : ℕ) (t : ℝ) :
    t ^ (-(n + 1 : ℤ)) = t ^ (-homDim n / 2) := by
  let k : ℤ := -(n + 1 : ℤ)
  have hk : -homDim n / 2 = (k : ℝ) := by
    rw [homDim_def]; dsimp only [k]; push_cast; ring
  rw [hk, Real.rpow_intCast]

private theorem exists_unit_ball_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ δ m₀ : ℝ, 0 < δ ∧ 0 < m₀ ∧
      ∀ ξ : HeisenbergGroupN n, koranyiNorm ξ ≤ δ → m₀ ≤ heisenbergHeatKernel n 1 ξ := by
  let m₀ : ℝ := heisenbergHeatKernel n 1 1 / 2
  have hpos1 : 0 < heisenbergHeatKernel n 1 1 := heisenbergHeatKernel_one_pos hn zero_lt_one
  have hm₀ : 0 < m₀ := half_pos hpos1
  have hcont := (continuous_heisenbergHeatKernel hn zero_lt_one).continuousAt (x := 1)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont m₀ hm₀
  refine ⟨δ₁ / 2, m₀, half_pos hδ₁, hm₀, fun ξ hξ ↦ ?_⟩
  have hlt : dist ξ 1 < δ₁ := by
    rw [dist_one_right]; linarith
  have hd := abs_lt.mp (by simpa [Real.dist_eq] using hball hlt)
  dsimp only [m₀] at hd ⊢
  linarith [hd.1]

private theorem heisenbergHeatKernel_step_ge {n : ℕ} {δ m₀ : ℝ}
    (hm : ∀ ξ : HeisenbergGroupN n, koranyiNorm ξ ≤ δ → m₀ ≤ heisenbergHeatKernel n 1 ξ)
    {N : ℕ} (hN : 1 ≤ N) {ξ : HeisenbergGroupN n}
    (hξ : koranyiNorm ξ ≤ δ / Real.sqrt (N : ℝ)) :
    m₀ * (N : ℝ) ^ (n + 1) ≤ heisenbergHeatKernel n (1 / (N : ℝ)) ξ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (0 : ℝ) < 1 / (N : ℝ) := div_pos zero_lt_one hN_pos
  have hsqrt_inv : (Real.sqrt (1 / (N : ℝ)))⁻¹ = Real.sqrt (N : ℝ) := by
    rw [one_div, Real.sqrt_inv, inv_inv]
  have hdil : koranyiNorm (dilation (Real.sqrt (1 / (N : ℝ)))⁻¹ ξ) ≤ δ := by
    rw [hsqrt_inv, koranyiNorm_dilation, abs_of_pos (Real.sqrt_pos.mpr hN_pos)]
    exact (le_div_iff₀' (Real.sqrt_pos.mpr hN_pos)).mp hξ
  have hzpow : (1 / (N : ℝ)) ^ (-(n + 1 : ℤ)) = (N : ℝ) ^ (n + 1) := by
    rw [one_div, inv_zpow, show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, inv_inv, zpow_natCast]
  rw [heisenbergHeatKernel_eq_unit n ht ξ, hzpow, mul_comm m₀]
  exact mul_le_mul_of_nonneg_left (hm _ hdil) (pow_nonneg hN_pos.le (n + 1))

private theorem integrable_conv_integrand {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (w : HeisenbergGroupN n) :
    Integrable (fun ζ : HeisenbergGroupN n ↦
      heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w)) := by
  obtain ⟨C, hC, hub⟩ := abs_heisenbergHeatKernel_le hn
  let M : ℝ := C * t ^ (-(n + 1 : ℤ))
  have hM_pos : 0 < M := mul_pos hC (zpow_pos ht _)
  have hcont : Continuous (fun ζ : HeisenbergGroupN n ↦
      heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * w)) :=
    (continuous_heisenbergHeatKernel hn hs).mul
      ((continuous_heisenbergHeatKernel hn ht).comp (continuous_inv.mul continuous_const))
  refine ((integrable_heisenbergHeatKernel hn hs).norm.const_mul M).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
  have hle := hub ht (ζ⁻¹ * w)
  have hexp : Real.exp (-koranyiNorm (ζ⁻¹ * w) ^ 2 / (40 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr <| div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hle_M : |heisenbergHeatKernel n t (ζ⁻¹ * w)| ≤ M :=
    hle.trans (by dsimp only [M]; nlinarith [hM_pos])
  exact mul_le_mul_of_nonneg_left hle_M (abs_nonneg (heisenbergHeatKernel n s ζ))

private theorem koranyiNorm_step_mid_le {n : ℕ} {p g w ζ : HeisenbergGroupN n} {r : ℝ}
    (hζ : ζ ∈ Metric.closedBall p r) (hg : koranyiNorm g ≤ r)
    (hw : w ∈ Metric.closedBall (p * g) r) :
    koranyiNorm (ζ⁻¹ * w) ≤ 3 * r := by
  have hid : ζ⁻¹ * w = (p⁻¹ * ζ)⁻¹ * g * ((p * g)⁻¹ * w) := by group
  have h1 : koranyiNorm ((p⁻¹ * ζ)⁻¹) ≤ r := by
    rw [koranyiNorm_inv]; simpa [Metric.mem_closedBall, dist_eq] using hζ
  have h2 : koranyiNorm ((p * g)⁻¹ * w) ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq] using hw
  rw [hid]
  have htri := (koranyiNorm_mul_le ((p⁻¹ * ζ)⁻¹ * g) ((p * g)⁻¹ * w)).trans
    (add_le_add_left (koranyiNorm_mul_le ((p⁻¹ * ζ)⁻¹) g) _)
  linarith

private theorem real_volume_closedBall_eq {n : ℕ} (p : HeisenbergGroupN n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall p r) = (unitKoranyiBallVol n).toReal * r ^ (2 * n + 2) := by
  rw [Measure.real, volume_closedBall_eq p hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

private theorem ball_chaining_list_ge {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η)
    (h_conv : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ η : HeisenbergGroupN n,
      ∫ ζ, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
        heisenbergHeatKernel n (s + t) η)
    {δ m₀ : ℝ} (hδ : 0 < δ) (hm₀ : 0 < m₀)
    (hm : ∀ ξ : HeisenbergGroupN n, koranyiNorm ξ ≤ δ → m₀ ≤ heisenbergHeatKernel n 1 ξ)
    {N : ℕ} (hN : 1 ≤ N) :
    let r : ℝ := δ / (3 * Real.sqrt (N : ℝ))
    ∀ L : List (HeisenbergGroupN n), L ≠ [] → (∀ g ∈ L, koranyiNorm g ≤ r) →
      ∀ w ∈ Metric.closedBall L.prod r,
        (m₀ * (N : ℝ) ^ (n + 1)) ^ L.length *
          (volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r)) ^ (L.length - 1) ≤
          heisenbergHeatKernel n ((L.length : ℝ) / (N : ℝ)) w := by
  intro r L
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := div_pos hδ (by positivity)
  have h3r : 3 * r = δ / Real.sqrt (N : ℝ) := by dsimp only [r]; ring
  induction L using List.reverseRecOn with
  | nil => intro hnil; exact (hnil rfl).elim
  | append_singleton L g ih =>
    intro _ hL w hw
    by_cases hne : L = []
    · subst hne
      simp only [List.nil_append, List.length_singleton, Nat.sub_self, pow_zero, mul_one,
        pow_one, Nat.cast_one]
      have hg : koranyiNorm g ≤ r := hL g (by simp)
      have hw' : koranyiNorm (g⁻¹ * w) ≤ r := by
        simpa [List.prod_singleton, Metric.mem_closedBall, dist_eq] using hw
      have hgw : koranyiNorm w ≤ 3 * r := by
        have h1 : koranyiNorm w ≤ koranyiNorm g + koranyiNorm (g⁻¹ * w) := by
          simpa [mul_inv_cancel_left] using koranyiNorm_mul_le g (g⁻¹ * w)
        linarith [hr_pos]
      exact heisenbergHeatKernel_step_ge hm hN (hgw.trans_eq h3r)
    · have hk_pos : 1 ≤ L.length := List.length_pos_iff.mpr hne
      have hs : (0 : ℝ) < (L.length : ℝ) / (N : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hN_pos
      have ht : (0 : ℝ) < 1 / (N : ℝ) := div_pos zero_lt_one hN_pos
      have htime :
          (L.length : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((L ++ [g]).length : ℝ) / (N : ℝ) := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_div]
      rw [← htime, ← h_conv hs ht w]
      have hint := integrable_conv_integrand hn hs ht w
      have hnn : 0 ≤ᵐ[volume] fun ζ : HeisenbergGroupN n ↦
          heisenbergHeatKernel n ((L.length : ℝ) / (N : ℝ)) ζ *
            heisenbergHeatKernel n (1 / (N : ℝ)) (ζ⁻¹ * w) :=
        Eventually.of_forall fun ζ ↦ mul_nonneg (h_nonneg hs ζ) (h_nonneg ht _)
      have hset_le := setIntegral_le_integral (s := Metric.closedBall L.prod r) hint hnn
      let A : ℝ := (m₀ * (N : ℝ) ^ (n + 1)) ^ L.length *
        (volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r)) ^ (L.length - 1)
      let B : ℝ := m₀ * (N : ℝ) ^ (n + 1)
      have hpt : ∀ ζ ∈ Metric.closedBall L.prod r,
          A * B ≤ heisenbergHeatKernel n ((L.length : ℝ) / (N : ℝ)) ζ *
            heisenbergHeatKernel n (1 / (N : ℝ)) (ζ⁻¹ * w) := fun ζ hζ ↦ by
        have h1 : A ≤ heisenbergHeatKernel n ((L.length : ℝ) / (N : ℝ)) ζ :=
          ih hne (fun x hx ↦ hL x (List.mem_append_left _ hx)) ζ hζ
        have hg : koranyiNorm g ≤ r := hL g (List.mem_append_right _ (by simp))
        have hw' : w ∈ Metric.closedBall (L.prod * g) r := by simpa using hw
        have hmid := (koranyiNorm_step_mid_le hζ hg hw').trans_eq h3r
        have h2 : B ≤ heisenbergHeatKernel n (1 / (N : ℝ)) (ζ⁻¹ * w) :=
          heisenbergHeatKernel_step_ge hm hN hmid
        exact mul_le_mul h1 h2 (by dsimp only [B]; positivity) (h_nonneg hs ζ)
      have hge := setIntegral_ge_of_const_le_real isClosed_closedBall.measurableSet
        (volume_closedBall_lt_top L.prod r).ne hpt hint.integrableOn
      have hvol_eq : volume.real (Metric.closedBall L.prod r) =
          volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) := by
        rw [real_volume_closedBall_eq _ hr_pos.le, real_volume_closedBall_eq _ hr_pos.le]
      rw [hvol_eq] at hge
      have halg : A * B * volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) =
          (m₀ * (N : ℝ) ^ (n + 1)) ^ (L ++ [g]).length *
            (volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r)) ^
              ((L ++ [g]).length - 1) := by
        dsimp only [A, B]
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        have hsub : L.length - 1 + 1 = L.length := Nat.sub_add_cancel hk_pos
        calc (m₀ * (N : ℝ) ^ (n + 1)) ^ L.length *
              volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) ^ (L.length - 1) *
              (m₀ * (N : ℝ) ^ (n + 1)) *
              volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r)
            = ((m₀ * (N : ℝ) ^ (n + 1)) ^ L.length * (m₀ * (N : ℝ) ^ (n + 1))) *
                (volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) ^ (L.length - 1) *
                  volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r)) := by ring
          _ = (m₀ * (N : ℝ) ^ (n + 1)) ^ (L.length + 1) *
                volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) ^
                  (L.length - 1 + 1) := by rw [← pow_succ, ← pow_succ]
          _ = (m₀ * (N : ℝ) ^ (n + 1)) ^ (L.length + 1) *
                volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) ^ L.length := by
              rw [hsub]
      exact (halg ▸ hge).trans hset_le

private theorem exists_heisenbergHeatKernel_unit_lower_bound_of_conv {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η)
    (h_conv : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ η : HeisenbergGroupN n,
      ∫ ζ, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
        heisenbergHeatKernel n (s + t) η) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ η : HeisenbergGroupN n,
        c₁ * Real.exp (-C₁ * koranyiNorm η ^ 2) ≤ heisenbergHeatKernel n 1 η := by
  obtain ⟨δ, m₀, hδ, hm₀, hm⟩ := exists_unit_ball_lower_bound hn
  let ω : ℝ := (unitKoranyiBallVol n).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  let q₀ : ℝ := m₀ * ω * (δ / 3) ^ (2 * n + 2)
  have hq₀ : 0 < q₀ := by positivity
  let q : ℝ := min (1 / 2) q₀
  have hq_pos : 0 < q := lt_min (by norm_num) hq₀
  have hq_lt1 : q < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
  let B : ℝ := -Real.log q
  have hB_pos : 0 < B := neg_pos.mpr hlog_neg
  have hq_eq : q = Real.exp (-B) := by dsimp only [B]; rw [neg_neg, Real.exp_log hq_pos]
  let c₁ : ℝ := m₀ * Real.exp (-4 * B)
  let C₁ : ℝ := 225 * B / δ ^ 2
  refine ⟨c₁, C₁, by positivity, by positivity, fun η ↦ ?_⟩
  let m : ℕ := ⌊45 * koranyiNorm η ^ 2 / δ ^ 2⌋₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  let N : ℕ := 5 * m
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := δ / (3 * Real.sqrt (N : ℝ))
  have hr_pos : 0 < r := div_pos hδ (by positivity)
  obtain ⟨L, hlen, hprod, hnorm⟩ := exists_horizontal_word_factorization hn η hm1
  have hlen_N : L.length = N := hlen
  have hne : L ≠ [] := List.length_pos_iff.mp (by omega)
  have hstep_r : koranyiNorm η / (m : ℝ) ≤ r := by
    have hgt : 45 * koranyiNorm η ^ 2 / δ ^ 2 < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
    have hsq_le : 45 * (m : ℝ) * koranyiNorm η ^ 2 ≤ (m : ℝ) ^ 2 * δ ^ 2 := by
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hgt
      nlinarith [hm_pos]
    dsimp only [r]
    rw [div_le_div_iff₀ hm_pos (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have hN_eq : (N : ℝ) = 5 * (m : ℝ) := by dsimp only [N]; push_cast; rfl
    calc (koranyiNorm η * (3 * Real.sqrt (N : ℝ))) ^ 2
        = 9 * (N : ℝ) * koranyiNorm η ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
      _ = 45 * (m : ℝ) * koranyiNorm η ^ 2 := by rw [hN_eq]; ring
      _ ≤ (m : ℝ) ^ 2 * δ ^ 2 := hsq_le
      _ = (δ * (m : ℝ)) ^ 2 := by ring
  have hchain := ball_chaining_list_ge hn h_nonneg h_conv hδ hm₀ hm hN1 L hne
    (fun g hg ↦ (hnorm g hg).trans hstep_r) η
    (by rw [hprod]; exact Metric.mem_closedBall_self hr_pos.le)
  rw [hlen_N, div_self hN_pos.ne'] at hchain
  have hvol_r : volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r) =
      ω * r ^ (2 * n + 2) := real_volume_closedBall_eq 1 hr_pos.le
  have hcancel : (N : ℝ) ^ (n + 1) * (ω * r ^ (2 * n + 2)) =
      ω * (δ / 3) ^ (2 * n + 2) := by
    dsimp only [r]
    have h2n2 : 2 * n + 2 = 2 * (n + 1) := by ring
    have hpow : (δ / (3 * Real.sqrt (N : ℝ))) ^ (2 * n + 2) =
        (δ / 3) ^ (2 * n + 2) / (N : ℝ) ^ (n + 1) := by
      rw [show δ / (3 * Real.sqrt (N : ℝ)) = (δ / 3) / Real.sqrt (N : ℝ) by ring, div_pow,
        h2n2, pow_mul (Real.sqrt (N : ℝ)), Real.sq_sqrt hN_pos.le]
    rw [hpow]; field_simp
  have hprod_eq : (m₀ * (N : ℝ) ^ (n + 1)) ^ N *
      (volume.real (Metric.closedBall (1 : HeisenbergGroupN n) r)) ^ (N - 1) =
      m₀ * (N : ℝ) ^ (n + 1) * q₀ ^ (N - 1) := by
    rw [hvol_r]
    have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
    calc (m₀ * (N : ℝ) ^ (n + 1)) ^ N * (ω * r ^ (2 * n + 2)) ^ (N - 1)
        = (m₀ * (N : ℝ) ^ (n + 1)) ^ (N - 1 + 1) * (ω * r ^ (2 * n + 2)) ^ (N - 1) := by
          rw [hN_sub]
      _ = m₀ * (N : ℝ) ^ (n + 1) *
            ((m₀ * (N : ℝ) ^ (n + 1)) ^ (N - 1) * (ω * r ^ (2 * n + 2)) ^ (N - 1)) := by
          rw [pow_succ]; ring
      _ = m₀ * (N : ℝ) ^ (n + 1) *
            ((m₀ * ((N : ℝ) ^ (n + 1) * (ω * r ^ (2 * n + 2)))) ^ (N - 1)) := by
          rw [← mul_pow, mul_assoc m₀ ((N : ℝ) ^ (n + 1)) (ω * r ^ (2 * n + 2))]
      _ = m₀ * (N : ℝ) ^ (n + 1) * q₀ ^ (N - 1) := by
          rw [hcancel]; dsimp only [q₀]; ring_nf
  rw [hprod_eq] at hchain
  have hN_pow_ge : (1 : ℝ) ≤ (N : ℝ) ^ (n + 1) :=
    one_le_pow₀ (by exact_mod_cast hN1)
  have hq_pow_le : q ^ (N - 1) ≤ q₀ ^ (N - 1) :=
    pow_le_pow_left₀ hq_pos.le (min_le_right _ _) _
  have hm_le : (m : ℝ) ≤ 45 * koranyiNorm η ^ 2 / δ ^ 2 + 1 := by
    dsimp only [m]; push_cast
    exact add_le_add_left (Nat.floor_le (div_nonneg (by positivity) (sq_nonneg δ))) 1
  have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ 225 * koranyiNorm η ^ 2 / δ ^ 2 + 4 := by
    have hsub_cast : ((N - 1 : ℕ) : ℝ) = 5 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub hN1]; dsimp only [N]; push_cast; rfl
    have h5 := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 5)
    have h5eq : 5 * (45 * koranyiNorm η ^ 2 / δ ^ 2 + 1) - 1 =
        225 * koranyiNorm η ^ 2 / δ ^ 2 + 4 := by ring
    linarith
  have hexp_le : c₁ * Real.exp (-C₁ * koranyiNorm η ^ 2) ≤ m₀ * q ^ (N - 1) := by
    rw [hq_eq, ← Real.exp_natCast_mul]
    dsimp only [c₁, C₁]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm₀.le
    have hmulB := mul_le_mul_of_nonneg_right hNm1_le hB_pos.le
    have hBeq : (225 * koranyiNorm η ^ 2 / δ ^ 2 + 4) * B =
        225 * B / δ ^ 2 * koranyiNorm η ^ 2 + 4 * B := by ring
    linarith
  calc c₁ * Real.exp (-C₁ * koranyiNorm η ^ 2)
      ≤ m₀ * q ^ (N - 1) := hexp_le
    _ ≤ m₀ * q₀ ^ (N - 1) := mul_le_mul_of_nonneg_left hq_pow_le hm₀.le
    _ ≤ m₀ * (N : ℝ) ^ (n + 1) * q₀ ^ (N - 1) := by
        have h1 : m₀ ≤ m₀ * (N : ℝ) ^ (n + 1) := le_mul_of_one_le_right hm₀.le hN_pow_ge
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hq₀.le _)
    _ ≤ heisenbergHeatKernel n 1 η := hchain

/-- **Gaussian–Korányi lower bound** for the Gaveau–Hulanicki heat kernel (assuming pointwise
nonnegativity and semigroup convolution): for every $n \ge 1$, there exist $c, C > 0$ such that
for all $t > 0$ and $\eta \in \mathbf{H}_n$,
$$c\, t^{-(n+1)} \exp\!\left(-\frac{C |\eta|_{\mathbf{H}_n}^2}{t}\right) \le h_t(\eta).$$ -/
theorem exists_heisenbergHeatKernel_lower_bound_of_conv {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η)
    (h_conv : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ η : HeisenbergGroupN n,
      ∫ ζ, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
        heisenbergHeatKernel n (s + t) η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
        c * t ^ (-(n + 1 : ℤ)) * Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
          heisenbergHeatKernel n t η := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hunit⟩ :=
    exists_heisenbergHeatKernel_unit_lower_bound_of_conv hn h_nonneg h_conv
  refine ⟨c₁, C₁, hc₁, hC₁, fun {t} ht η ↦ ?_⟩
  rw [heisenbergHeatKernel_eq_unit n ht η]
  have hu := hunit (dilation (Real.sqrt t)⁻¹ η)
  have hkor : koranyiNorm (dilation (Real.sqrt t)⁻¹ η) ^ 2 = koranyiNorm η ^ 2 / t := by
    rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)), mul_pow, inv_pow,
      Real.sq_sqrt ht.le, inv_mul_eq_div]
  rw [hkor, show -C₁ * (koranyiNorm η ^ 2 / t) = -C₁ * koranyiNorm η ^ 2 / t by ring] at hu
  calc c₁ * t ^ (-(n + 1 : ℤ)) * Real.exp (-C₁ * koranyiNorm η ^ 2 / t)
      = t ^ (-(n + 1 : ℤ)) * (c₁ * Real.exp (-C₁ * koranyiNorm η ^ 2 / t)) := by ring
    _ ≤ t ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n 1 (dilation (Real.sqrt t)⁻¹ η) :=
        mul_le_mul_of_nonneg_left hu (zpow_pos ht _).le

/-- **Strict positivity** of the Gaveau–Hulanicki heat kernel on $(0, \infty) \times \mathbf{H}_n$
(assuming pointwise nonnegativity and semigroup convolution). -/
theorem heisenbergHeatKernel_pos_of_conv {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η)
    (h_conv : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ η : HeisenbergGroupN n,
      ∫ ζ, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
        heisenbergHeatKernel n (s + t) η)
    {t : ℝ} (ht : 0 < t) (η : HeisenbergGroupN n) :
    0 < heisenbergHeatKernel n t η := by
  obtain ⟨c, C, hc, _, hlb⟩ :=
    exists_heisenbergHeatKernel_lower_bound_of_conv hn h_nonneg h_conv
  exact (mul_pos (mul_pos hc (zpow_pos ht _)) (Real.exp_pos _)).trans_le (hlb ht η)

/-- **Two-sided Gaussian–Korányi bounds** (`t ^ (-(n + 1 : ℤ))` form) for the Gaveau–Hulanicki
heat kernel on $(0, \infty) \times \mathbf{H}_n$ (assuming pointwise nonnegativity and semigroup
convolution). -/
theorem exists_heisenbergHeatKernel_two_sided_bounds_of_conv {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η)
    (h_conv : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ η : HeisenbergGroupN n,
      ∫ ζ, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
        heisenbergHeatKernel n (s + t) η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
        c * t ^ (-(n + 1 : ℤ)) * Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
          heisenbergHeatKernel n t η ∧
        heisenbergHeatKernel n t η ≤
          C * t ^ (-(n + 1 : ℤ)) * Real.exp (-c * koranyiNorm η ^ 2 / t) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hlb⟩ :=
    exists_heisenbergHeatKernel_lower_bound_of_conv hn h_nonneg h_conv
  obtain ⟨C₂, hC₂, hub⟩ := abs_heisenbergHeatKernel_le hn
  let c : ℝ := min c₁ (1 / 40)
  let C : ℝ := max C₁ C₂
  have hc : 0 < c := lt_min hc₁ (by norm_num)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨c, C, hc, hC, fun {t} ht η ↦ ⟨?_, ?_⟩⟩
  · have hexp : Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
        Real.exp (-C₁ * koranyiNorm η ^ 2 / t) :=
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left C₁ C₂)) (sq_nonneg _)) ht.le
    calc c * t ^ (-(n + 1 : ℤ)) * Real.exp (-C * koranyiNorm η ^ 2 / t)
        ≤ c₁ * t ^ (-(n + 1 : ℤ)) * Real.exp (-C₁ * koranyiNorm η ^ 2 / t) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) (zpow_pos ht _).le)
            hexp (Real.exp_nonneg _) (mul_nonneg hc₁.le (zpow_pos ht _).le)
      _ ≤ heisenbergHeatKernel n t η := hlb ht η
  · have hle_abs := (le_abs_self _).trans (hub ht η)
    have hexp : Real.exp (-koranyiNorm η ^ 2 / (40 * t)) ≤
        Real.exp (-c * koranyiNorm η ^ 2 / t) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -koranyiNorm η ^ 2 / (40 * t) = -(1 / 40) * koranyiNorm η ^ 2 / t by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ (1 / 40))) (sq_nonneg _)) ht.le
    exact hle_abs.trans <| mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (zpow_pos ht _).le)
      hexp (Real.exp_nonneg _) (mul_nonneg hC.le (zpow_pos ht _).le)

/-- **Two-sided Gaussian–Korányi bounds** (`t ^ (-homDim n / 2)` form) for the Gaveau–Hulanicki
heat kernel on $(0, \infty) \times \mathbf{H}_n$ (assuming pointwise nonnegativity and semigroup
convolution). -/
theorem exists_heisenbergHeatKernel_two_sided_rpow_bounds_of_conv {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η)
    (h_conv : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ η : HeisenbergGroupN n,
      ∫ ζ, heisenbergHeatKernel n s ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
        heisenbergHeatKernel n (s + t) η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
        c * t ^ (-homDim n / 2) * Real.exp (-C * koranyiNorm η ^ 2 / t) ≤
          heisenbergHeatKernel n t η ∧
        heisenbergHeatKernel n t η ≤
          C * t ^ (-homDim n / 2) * Real.exp (-c * koranyiNorm η ^ 2 / t) := by
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    exists_heisenbergHeatKernel_two_sided_bounds_of_conv hn h_nonneg h_conv
  refine ⟨c, C, hc, hC, fun {t} ht η ↦ ?_⟩
  rw [← zpow_neg_succ_eq_rpow_neg_homDim_div_two n t]
  exact hbounds ht η

end BallChainingLowerBound

/-! ### 4. `HasGaussianKernelUpperBound` for the Gaveau–Hulanicki Kernel -/

section GaussianKernelUpperBound

/-- The right-convolution Gaveau–Hulanicki heat kernel
`(t, η, ζ) ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)` satisfies
`MeasureTheory.HasGaussianKernelUpperBound` on `HeisenbergGroupN n` with homogeneous dimension
`homDim n = 2 * n + 2` and exact unit mass `M₁ = 1` (assuming pointwise nonnegativity). -/
theorem exists_hasGaussianKernelUpperBound_of_nonneg {n : ℕ} (hn : 1 ≤ n)
    (h_nonneg : ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n, 0 ≤ heisenbergHeatKernel n t η) :
    ∃ C_K c_K : ℝ,
      MeasureTheory.HasGaussianKernelUpperBound (homDim n) 1 C_K c_K volume
        (fun t η ζ ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)) := by
  obtain ⟨C_K, hCK, hub⟩ := abs_heisenbergHeatKernel_le hn
  refine ⟨C_K, 1 / 40, zero_le_one, hCK, by norm_num, measurable_heisenbergHeatKernel_shift hn,
    fun t ht η ζ ↦ h_nonneg ht (ζ⁻¹ * η), fun t ht η ↦ ?_, fun t ht η ζ ↦ ?_⟩
  · have hcov : ∫ ζ : HeisenbergGroupN n, heisenbergHeatKernel n t (ζ⁻¹ * η) = 1 := by
      have h1 := integral_mul_heisenbergHeatKernel_eq_right t (fun _ ↦ 1) η
      simp only [one_mul] at h1
      rw [h1, integral_heisenbergHeatKernel hn ht]
    have hint : Integrable (fun ζ : HeisenbergGroupN n ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)) := by
      have hmp : MeasurePreserving (fun ζ : HeisenbergGroupN n ↦ ζ⁻¹ * η) volume volume :=
        (measurePreserving_mul_right volume η).comp (Measure.measurePreserving_inv volume)
      have hemb : MeasurableEmbedding (fun ζ : HeisenbergGroupN n ↦ ζ⁻¹ * η) :=
        ((Homeomorph.inv (HeisenbergGroupN n)).trans (Homeomorph.mulRight η)).measurableEmbedding
      exact (hmp.integrable_comp_emb hemb).mpr (integrable_heisenbergHeatKernel hn ht)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ζ ↦ h_nonneg ht (ζ⁻¹ * η)), hcov]
  · rw [← zpow_neg_succ_eq_rpow_neg_homDim_div_two n t, dist_eq,
      show -(1 / 40 : ℝ) * koranyiNorm (ζ⁻¹ * η) ^ 2 / t =
        -koranyiNorm (ζ⁻¹ * η) ^ 2 / (40 * t) by ring]
    exact (le_abs_self _).trans (hub ht (ζ⁻¹ * η))

end GaussianKernelUpperBound

end HeisenbergGroupN
