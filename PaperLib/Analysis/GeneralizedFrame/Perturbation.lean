module

public import PaperLib.Analysis.GeneralizedFrame.Operators

import PaperLib.Analysis.NormedSpace.CasazzaChristensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Generalized Frame Perturbation Stability and Positive Inverse Coercivity

Positive self-adjoint inverse-norm coercivity on inner product spaces, Hilding's power-sum
inequality with sharp exponent characterization, and generalized frame stability under
finite-partial-sum perturbations of frame terms and adjoint synthesis terms over an `RCLike` scalar
field `𝕜` with arbitrary index type `ι` and dependent Hilbert-space fibers `K : ι → Type*`,
building on `PaperLib.Analysis.NormedSpace.CasazzaChristensen`.

## Main declarations

- Positive operator inverse-norm coercivity (`ContinuousLinearMap`):
  `ContinuousLinearMap.IsPositive.norm_sq_apply_le_opNorm_mul_re_inner`,
  `ContinuousLinearMap.IsPositive.ringInverse`,
  `ContinuousLinearMap.IsPositive.norm_sq_le_opNorm_ringInverse_mul_re_inner`.
- Hilding power-sum inequality and sharp exponent characterization (`Real`):
  `Real.hildingPowerConst`, `Real.hildingPowerConst_def`, `Real.hildingPowerConst_of_one_le`,
  `Real.hildingPowerConst_of_lt_one`, `Real.hildingPowerConst_of_le_one`,
  `Real.hildingPowerConst_one`, `Real.hildingPowerConst_zero`,
  `Real.hildingPowerConst_pos`, `Real.hildingPowerConst_nonneg`,
  `Real.rpow_inv_hildingPowerConst_mul_lt_one`, `Real.rpow_add_rpow_le_hildingPowerConst`,
  `Real.strictConvexOn_rpow_of_neg`, `Real.hildingPowerConst_mul_three_rpow_lt_of_neg`,
  `Real.forall_pos_rpow_add_rpow_le_hildingPowerConst_iff`,
  `Real.forall_nonneg_rpow_add_rpow_le_hildingPowerConst_iff`.
- Generalized frame perturbation stability (`InnerProductSpace`):
  `InnerProductSpace.IsGBesselWithBound.norm_sum_adjoint_apply_le`,
  `InnerProductSpace.IsGBesselWithBound.norm_sum_adjoint_self_le`,
  `InnerProductSpace.IsGFrameWithBounds.of_finset_frame_sub_le`,
  `InnerProductSpace.IsGFrame.of_finset_frame_sub_le`,
  `InnerProductSpace.IsGFrameWithBounds.of_finset_synthesis_sub_le`,
  `InnerProductSpace.IsGFrame.of_finset_synthesis_sub_le`.

## References

* Jyoti, Ruchi, Lalit Kumar Vashisht, *Nagy and Pollard-Hilding-Type Stability of
  Hilbert-Schmidt Frames*, arXiv:2609.22528 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal lp

/-! ### Positive operator inverse-norm lower quadratic bound -/

namespace ContinuousLinearMap

section PositiveCoercivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Generalized Cauchy–Schwarz inequality `‖R u‖ ^ 2 ≤ ‖R‖ * RCLike.re ⟪R u, u⟫_𝕜` for a positive
symmetric continuous linear operator `R : H →L[𝕜] H`. -/
theorem IsPositive.norm_sq_apply_le_opNorm_mul_re_inner {R : H →L[𝕜] H}
    (hR : R.IsPositive) (u : H) :
    ‖R u‖ ^ 2 ≤ ‖R‖ * RCLike.re ⟪R u, u⟫_𝕜 := by
  by_cases hRu : R u = 0
  · simp [hRu]
  have hRu_pos : 0 < ‖R u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hRu)
  set a : ℝ := RCLike.re ⟪R (R u), R u⟫_𝕜
  have hquad : ∀ t : ℝ, 0 ≤ RCLike.re ⟪R u, u⟫_𝕜 - 2 * t * ‖R u‖ ^ 2 + t ^ 2 * a := by
    intro t
    have hnonneg := hR.re_inner_nonneg_left (u - (t : 𝕜) • R u)
    have hexp : RCLike.re ⟪R (u - (t : 𝕜) • R u), u - (t : 𝕜) • R u⟫_𝕜 =
        RCLike.re ⟪R u, u⟫_𝕜 - 2 * t * ‖R u‖ ^ 2 + t ^ 2 * a := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal, hR.inner_left_eq_inner_right (R u) u, inner_self_eq_norm_sq_to_K]
      simp only [a, map_sub, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
        zero_mul, sub_zero, ← RCLike.ofReal_pow]
      ring
    rwa [hexp] at hnonneg
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne (hR.re_inner_nonneg_left (R u)) fun ha0 ↦ ?_
    have hlin := hquad ((RCLike.re ⟪R u, u⟫_𝕜 + 1) / (2 * ‖R u‖ ^ 2))
    rw [← ha0, mul_zero, add_zero] at hlin
    have hcancel : 2 * ((RCLike.re ⟪R u, u⟫_𝕜 + 1) / (2 * ‖R u‖ ^ 2)) * ‖R u‖ ^ 2 =
        RCLike.re ⟪R u, u⟫_𝕜 + 1 := by field_simp [hRu_pos.ne']
    linarith
  have hopt' : (‖R u‖ ^ 2) ^ 2 ≤ a * RCLike.re ⟪R u, u⟫_𝕜 := by
    have h1 := mul_nonneg ha_pos.le (hquad (‖R u‖ ^ 2 / a))
    have h2 : a * (RCLike.re ⟪R u, u⟫_𝕜 - 2 * (‖R u‖ ^ 2 / a) * ‖R u‖ ^ 2 +
        (‖R u‖ ^ 2 / a) ^ 2 * a) = a * RCLike.re ⟪R u, u⟫_𝕜 - (‖R u‖ ^ 2) ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith
  have ha_le : a ≤ ‖R‖ * ‖R u‖ ^ 2 := by
    calc a ≤ ‖⟪R (R u), R u⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖R (R u)‖ * ‖R u‖ := norm_inner_le_norm _ _
      _ ≤ (‖R‖ * ‖R u‖) * ‖R u‖ := mul_le_mul_of_nonneg_right (R.le_opNorm (R u)) (norm_nonneg _)
      _ = ‖R‖ * ‖R u‖ ^ 2 := by ring
  have hmul : ‖R u‖ ^ 2 * ‖R u‖ ^ 2 ≤ ‖R u‖ ^ 2 * (‖R‖ * RCLike.re ⟪R u, u⟫_𝕜) := by
    calc ‖R u‖ ^ 2 * ‖R u‖ ^ 2 = (‖R u‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ a * RCLike.re ⟪R u, u⟫_𝕜 := hopt'
      _ ≤ (‖R‖ * ‖R u‖ ^ 2) * RCLike.re ⟪R u, u⟫_𝕜 :=
        mul_le_mul_of_nonneg_right ha_le (hR.re_inner_nonneg_left u)
      _ = ‖R u‖ ^ 2 * (‖R‖ * RCLike.re ⟪R u, u⟫_𝕜) := by ring
  exact le_of_mul_le_mul_left hmul hRu_pos

/-- Positivity of `Ring.inverse S` for any positive continuous linear operator `S : H →L[𝕜] H`. -/
theorem IsPositive.ringInverse {S : H →L[𝕜] H} (hS : S.IsPositive) :
    (Ring.inverse S).IsPositive := by
  by_cases hu : IsUnit S
  · refine isPositive_def.mpr ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
    · set y : H := Ring.inverse S f
      set z : H := Ring.inverse S g
      have hy : S y = f := by
        simpa using congr_arg (fun T : H →L[𝕜] H ↦ T f) (Ring.mul_inverse_cancel S hu)
      have hz : S z = g := by
        simpa using congr_arg (fun T : H →L[𝕜] H ↦ T g) (Ring.mul_inverse_cancel S hu)
      calc ⟪y, g⟫_𝕜 = ⟪y, S z⟫_𝕜 := by rw [hz]
        _ = ⟪S y, z⟫_𝕜 := (hS.inner_left_eq_inner_right y z).symm
        _ = ⟪f, z⟫_𝕜 := by rw [hy]
    · set y : H := Ring.inverse S f
      have hy : S y = f := by
        simpa using congr_arg (fun T : H →L[𝕜] H ↦ T f) (Ring.mul_inverse_cancel S hu)
      change 0 ≤ RCLike.re ⟪y, f⟫_𝕜
      rw [← hy]
      exact hS.re_inner_nonneg_right y
  · rw [Ring.inverse_non_unit S hu]
    exact isPositive_zero

/-- **Inverse-norm coercivity of positive invertible operators**: if `S : H →L[𝕜] H` is positive
and invertible, then `‖x‖ ^ 2 ≤ ‖Ring.inverse S‖ * RCLike.re ⟪S x, x⟫_𝕜` for every `x : H`. -/
theorem IsPositive.norm_sq_le_opNorm_ringInverse_mul_re_inner {S : H →L[𝕜] H}
    (hS : S.IsPositive) (hu : IsUnit S) (x : H) :
    ‖x‖ ^ 2 ≤ ‖Ring.inverse S‖ * RCLike.re ⟪S x, x⟫_𝕜 := by
  have hRSx : Ring.inverse S (S x) = x := by
    simpa using congr_arg (fun T : H →L[𝕜] H ↦ T x) (Ring.inverse_mul_cancel S hu)
  have hcs := hS.ringInverse.norm_sq_apply_le_opNorm_mul_re_inner (S x)
  rwa [hRSx, inner_re_symm] at hcs

end PositiveCoercivity

end ContinuousLinearMap

/-! ### Hilding power-sum inequality and sharp exponent characterization -/

namespace Real

/-- Hilding's universal power-sum constant `c_k = 1` for `k ≥ 1` and `c_k = 2 ^ (1 - k)` for
`k < 1`, governing the sharp inequality `x ^ k + y ^ k ≤ c_k * (x + y) ^ k` (`k ≥ 0`). -/
noncomputable def hildingPowerConst (k : ℝ) : ℝ :=
  if 1 ≤ k then 1 else (2 : ℝ) ^ (1 - k)

/-- Definitional equation for `Real.hildingPowerConst`. -/
theorem hildingPowerConst_def (k : ℝ) :
    hildingPowerConst k = if 1 ≤ k then 1 else (2 : ℝ) ^ (1 - k) := by rfl

/-- For `1 ≤ k`, `hildingPowerConst k = 1`. -/
theorem hildingPowerConst_of_one_le {k : ℝ} (hk : 1 ≤ k) :
    hildingPowerConst k = 1 := by simp [hildingPowerConst_def, hk]

/-- For `k < 1`, `hildingPowerConst k = 2 ^ (1 - k)`. -/
theorem hildingPowerConst_of_lt_one {k : ℝ} (hk : k < 1) :
    hildingPowerConst k = (2 : ℝ) ^ (1 - k) := by
  simp [hildingPowerConst_def, not_le.mpr hk]

/-- For `k ≤ 1` (including `k = 1`), `hildingPowerConst k = 2 ^ (1 - k)`. -/
theorem hildingPowerConst_of_le_one {k : ℝ} (hk : k ≤ 1) :
    hildingPowerConst k = (2 : ℝ) ^ (1 - k) := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp [hildingPowerConst_def]
  · exact hildingPowerConst_of_lt_one hlt

/-- Value of `Real.hildingPowerConst` at `1`. -/
@[simp, grind =] theorem hildingPowerConst_one : hildingPowerConst 1 = 1 := by
  simp [hildingPowerConst_def]

/-- Value of `Real.hildingPowerConst` at `0`. -/
@[simp, grind =] theorem hildingPowerConst_zero : hildingPowerConst 0 = 2 := by
  norm_num [hildingPowerConst_def]

/-- Strict positivity `0 < hildingPowerConst k` for every `k : ℝ`. -/
theorem hildingPowerConst_pos (k : ℝ) : 0 < hildingPowerConst k := by
  rw [hildingPowerConst_def]
  split_ifs
  · exact zero_lt_one
  · exact rpow_pos_of_pos zero_lt_two (1 - k)

/-- Nonnegativity `0 ≤ hildingPowerConst k` for every `k : ℝ`. -/
theorem hildingPowerConst_nonneg (k : ℝ) : 0 ≤ hildingPowerConst k :=
  (hildingPowerConst_pos k).le

/-- Threshold estimate `(hildingPowerConst k) ^ (1 / k) * μ ^ (1 / k) < 1` whenever `0 < k` and
`0 ≤ μ < min 1 (2 ^ (k - 1))`. -/
theorem rpow_inv_hildingPowerConst_mul_lt_one {k μ : ℝ} (hk : 0 < k) (hμ₀ : 0 ≤ μ)
    (hμ : μ < min 1 ((2 : ℝ) ^ (k - 1))) :
    (hildingPowerConst k) ^ (1 / k) * μ ^ (1 / k) < 1 := by
  rw [← mul_rpow (hildingPowerConst_nonneg k) hμ₀]
  refine rpow_lt_one (mul_nonneg (hildingPowerConst_nonneg k) hμ₀) ?_ (one_div_pos.mpr hk)
  by_cases hk1 : 1 ≤ k
  · rw [hildingPowerConst_of_one_le hk1, one_mul]
    exact hμ.trans_le (min_le_left _ _)
  · rw [hildingPowerConst_of_lt_one (lt_of_not_ge hk1)]
    calc (2 : ℝ) ^ (1 - k) * μ
        < (2 : ℝ) ^ (1 - k) * (2 : ℝ) ^ (k - 1) :=
          mul_lt_mul_of_pos_left (hμ.trans_le (min_le_right _ _)) (rpow_pos_of_pos zero_lt_two _)
      _ = (2 : ℝ) ^ ((1 - k) + (k - 1)) := (rpow_add zero_lt_two _ _).symm
      _ = 1 := by norm_num

/-- **Hilding's power-sum inequality**: for all `x, y ≥ 0` and `k ≥ 0`,
`x ^ k + y ^ k ≤ hildingPowerConst k * (x + y) ^ k`. -/
theorem rpow_add_rpow_le_hildingPowerConst {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) :
    x ^ k + y ^ k ≤ hildingPowerConst k * (x + y) ^ k := by
  by_cases hk1 : 1 ≤ k
  · rw [hildingPowerConst_of_one_le hk1, one_mul]
    exact add_rpow_le_rpow_add hx hy hk1
  · have hkle1 : k ≤ 1 := le_of_not_ge hk1
    rw [hildingPowerConst_of_le_one hkle1]
    have hconc : (1 / 2 : ℝ) • x ^ k + (1 / 2 : ℝ) • y ^ k ≤
        ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ^ k :=
      (concaveOn_rpow hk hkle1).2 (mem_Ici.mpr hx) (mem_Ici.mpr hy)
        (by positivity) (by positivity) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
      div_rpow (add_nonneg hx hy) zero_le_two k] at hconc
    rw [rpow_sub zero_lt_two 1 k, rpow_one, div_mul_eq_mul_div, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hconc zero_le_two]

/-- Strict convexity of `t ↦ t ^ k` on `(0, ∞)` for every negative exponent `k < 0`. -/
theorem strictConvexOn_rpow_of_neg {k : ℝ} (hk : k < 0) :
    StrictConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ t ^ k) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  have haxy : 0 < a * x + b * y := by positivity
  have hlog : a * log x + b * log y < log (a * x + b * y) := by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have hklog : log (a * x + b * y) * k < a * (log x * k) + b * (log y * k) := by
    linarith [mul_lt_mul_of_neg_right hlog hk]
  have hexp_conv : exp (a * (log x * k) + b * (log y * k)) ≤
      a * exp (log x * k) + b * exp (log y * k) := by
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  rw [rpow_def_of_pos haxy, rpow_def_of_pos hx, rpow_def_of_pos hy]
  exact (exp_strictMono hklog).trans_le hexp_conv

/-- Strict failure of Hilding's power-sum inequality at `(x, y) = (1, 2)` for every `k < 0`:
`hildingPowerConst k * (1 + 2) ^ k < 1 ^ k + 2 ^ k`. -/
theorem hildingPowerConst_mul_three_rpow_lt_of_neg {k : ℝ} (hk : k < 0) :
    hildingPowerConst k * ((1 : ℝ) + 2) ^ k < (1 : ℝ) ^ k + (2 : ℝ) ^ k := by
  have hjensen : ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)) ^ k <
      (1 / 2 : ℝ) • (1 : ℝ) ^ k + (1 / 2 : ℝ) • (2 : ℝ) ^ k :=
    (strictConvexOn_rpow_of_neg hk).2 (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr zero_lt_two)
      (by norm_num) (by positivity) (by positivity) (by norm_num)
  simp only [smul_eq_mul] at hjensen
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 2 = ((1 : ℝ) + 2) / 2 by ring,
    div_rpow (by positivity) zero_le_two k] at hjensen
  rw [hildingPowerConst_of_lt_one (hk.trans zero_lt_one), rpow_sub zero_lt_two 1 k, rpow_one,
    div_mul_eq_mul_div, mul_div_assoc]
  linarith

/-- Hilding's inequality `x ^ k + y ^ k ≤ hildingPowerConst k * (x + y) ^ k` holds for all
`x > 0` and `y > 0` if and only if `0 ≤ k`. -/
theorem forall_pos_rpow_add_rpow_le_hildingPowerConst_iff {k : ℝ} :
    (∀ x > 0, ∀ y > 0, x ^ k + y ^ k ≤ hildingPowerConst k * (x + y) ^ k) ↔ 0 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk x hx y hy ↦ rpow_add_rpow_le_hildingPowerConst hx.le hy.le hk⟩
  by_contra hk
  exact (hildingPowerConst_mul_three_rpow_lt_of_neg (lt_of_not_ge hk)).not_ge
    (h 1 zero_lt_one 2 zero_lt_two)

/-- Hilding's inequality `x ^ k + y ^ k ≤ hildingPowerConst k * (x + y) ^ k` holds for all
`x ≥ 0` and `y ≥ 0` if and only if `0 ≤ k`. -/
theorem forall_nonneg_rpow_add_rpow_le_hildingPowerConst_iff {k : ℝ} :
    (∀ x ≥ 0, ∀ y ≥ 0, x ^ k + y ^ k ≤ hildingPowerConst k * (x + y) ^ k) ↔ 0 ≤ k := by
  refine ⟨fun h ↦ forall_pos_rpow_add_rpow_le_hildingPowerConst_iff.mp
      (fun x hx y hy ↦ h x hx.le y hy.le),
    fun hk x hx y hy ↦ rpow_add_rpow_le_hildingPowerConst hx hy hk⟩

end Real

/-! ### Generalized frame stability under frame-sum and synthesis-sum perturbations -/

namespace InnerProductSpace

section GFramePerturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] [InnerProductSpace 𝕜 H] in
private lemma norm_sub_le_of_hasSum_finset_le {u v : ι → H} {su sv : H} {α β : ℝ}
    (hu : HasSum u su) (hv : HasSum v sv)
    (hfin : ∀ J : Finset ι, ‖∑ i ∈ J, (u i - v i)‖ ≤
      α * ‖∑ i ∈ J, u i‖ + β * ‖∑ i ∈ J, v i‖) :
    ‖su - sv‖ ≤ α * ‖su‖ + β * ‖sv‖ := by
  have hsub_t : Tendsto (fun J : Finset ι ↦ ‖∑ i ∈ J, (u i - v i)‖) atTop (𝓝 ‖su - sv‖) := by
    simp_rw [Finset.sum_sub_distrib]
    exact (Tendsto.sub hu hv).norm
  have hrhs_t : Tendsto (fun J : Finset ι ↦ α * ‖∑ i ∈ J, u i‖ + β * ‖∑ i ∈ J, v i‖) atTop
      (𝓝 (α * ‖su‖ + β * ‖sv‖)) :=
    (hu.norm.const_mul α).add (hv.norm.const_mul β)
  exact le_of_tendsto_of_tendsto hsub_t hrhs_t (Eventually.of_forall hfin)

/-- Finite adjoint synthesis norm bound
`‖∑ i ∈ J, (Λ i).adjoint (c i)‖ ≤ √B * √(∑ i ∈ J, ‖c i‖ ^ 2)` for a `B`-g-Bessel family `Λ`. -/
theorem IsGBesselWithBound.norm_sum_adjoint_apply_le (hΛ : IsGBesselWithBound Λ B)
    (J : Finset ι) (c : ∀ i, K i) :
    ‖∑ i ∈ J, (Λ i).adjoint (c i)‖ ≤ Real.sqrt B * Real.sqrt (∑ i ∈ J, ‖c i‖ ^ 2) := by
  set w : H := ∑ i ∈ J, (Λ i).adjoint (c i)
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsum_sq_le : ∑ i ∈ J, ‖Λ i w‖ ^ 2 ≤ B * ‖w‖ ^ 2 :=
    ((hΛ.summable w).sum_le_tsum J (fun _ _ ↦ sq_nonneg _)).trans (hΛ.tsum_le w)
  have hsqrt_le : Real.sqrt (∑ i ∈ J, ‖Λ i w‖ ^ 2) ≤ Real.sqrt B * ‖w‖ := by
    calc Real.sqrt (∑ i ∈ J, ‖Λ i w‖ ^ 2)
        ≤ Real.sqrt (B * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsum_sq_le
      _ = Real.sqrt B * ‖w‖ := by rw [Real.sqrt_mul hΛ.nonneg, Real.sqrt_sq (norm_nonneg w)]
  have hw_sq : ‖w‖ * ‖w‖ ≤ (Real.sqrt B * Real.sqrt (∑ i ∈ J, ‖c i‖ ^ 2)) * ‖w‖ := by
    calc ‖w‖ * ‖w‖ = RCLike.re ⟪w, w⟫_𝕜 := by rw [← sq, inner_self_eq_norm_sq]
      _ = ∑ i ∈ J, RCLike.re ⟪c i, Λ i w⟫_𝕜 := by
          simp only [w, sum_inner, map_sum, ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ∑ i ∈ J, ‖c i‖ * ‖Λ i w‖ :=
          Finset.sum_le_sum fun i _ ↦ (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ Real.sqrt (∑ i ∈ J, ‖c i‖ ^ 2) * Real.sqrt (∑ i ∈ J, ‖Λ i w‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J (fun i ↦ ‖c i‖) (fun i ↦ ‖Λ i w‖)
      _ ≤ Real.sqrt (∑ i ∈ J, ‖c i‖ ^ 2) * (Real.sqrt B * ‖w‖) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt B * Real.sqrt (∑ i ∈ J, ‖c i‖ ^ 2)) * ‖w‖ := by ring
  exact le_of_mul_le_mul_right hw_sq hw_pos

/-- Finite frame-sum norm bound `‖∑ i ∈ J, (Λ i).adjoint (Λ i x)‖ ≤ B * ‖x‖` for a `B`-g-Bessel
family `Λ`. -/
theorem IsGBesselWithBound.norm_sum_adjoint_self_le (hΛ : IsGBesselWithBound Λ B)
    (J : Finset ι) (x : H) :
    ‖∑ i ∈ J, (Λ i).adjoint (Λ i x)‖ ≤ B * ‖x‖ := by
  have hsum_le : ∑ i ∈ J, ‖Λ i x‖ ^ 2 ≤ B * ‖x‖ ^ 2 :=
    ((hΛ.summable x).sum_le_tsum J (fun _ _ ↦ sq_nonneg _)).trans (hΛ.tsum_le x)
  calc ‖∑ i ∈ J, (Λ i).adjoint (Λ i x)‖
      ≤ Real.sqrt B * Real.sqrt (∑ i ∈ J, ‖Λ i x‖ ^ 2) :=
        hΛ.norm_sum_adjoint_apply_le J (fun i ↦ Λ i x)
    _ ≤ Real.sqrt B * Real.sqrt (B * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (Real.sqrt_nonneg B)
    _ = B * ‖x‖ := by
        rw [Real.sqrt_mul hΛ.nonneg, Real.sqrt_sq (norm_nonneg x), ← mul_assoc,
          Real.mul_self_sqrt hΛ.nonneg]

/-- **Frame-sum perturbation stability of generalized frames**: if `Λ` is an `(A, B)`-g-frame and
`Θ` satisfies
`‖∑ i ∈ J, ((Λ i).adjoint (Λ i x) - (Θ i).adjoint (Θ i x))‖ ≤ α * ‖∑ i ∈ J, (Λ i).adjoint (Λ i x)‖`
`+ β * ‖∑ i ∈ J, (Θ i).adjoint (Θ i x)‖` for all finite `J` and `x : H` with `α, β ∈ [0, 1)`,
then `Θ` is a g-frame with lower bound `A * ((1 - α) / (1 + β))` and upper bound
`B * ((1 + α) / (1 - β))`. -/
theorem IsGFrameWithBounds.of_finset_frame_sub_le (hΛ : IsGFrameWithBounds Λ A B)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((Λ i).adjoint (Λ i x) - (Θ i).adjoint (Θ i x))‖ ≤
        α * ‖∑ i ∈ J, (Λ i).adjoint (Λ i x)‖ + β * ‖∑ i ∈ J, (Θ i).adjoint (Θ i x)‖) :
    IsGFrameWithBounds Θ (A * ((1 - α) / (1 + β))) (B * ((1 + α) / (1 - β))) := by
  set A' : ℝ := A * ((1 - α) / (1 + β))
  set B' : ℝ := B * ((1 + α) / (1 - β))
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hA'_pos : 0 < A' := mul_pos hΛ.lower_pos (div_pos (sub_pos.mpr hα₁) (by linarith))
  have hB'_nonneg : 0 ≤ B' := mul_nonneg hΛ.upper_pos.le (div_nonneg (by linarith) h1β.le)
  have hA'_le_B' : A' ≤ B' := by
    have hlow_fac : (1 - α) / (1 + β) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hupp_fac : 1 ≤ (1 + α) / (1 - β) := (one_le_div h1β).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hlow_fac hΛ.lower_pos.le).trans
      ((mul_one A).symm ▸ hΛ.le.trans
        ((mul_one B).symm ▸ mul_le_mul_of_nonneg_left hupp_fac hΛ.upper_pos.le))
  have hΘ_bess : IsGBesselWithBound Θ B' := by
    refine isGBesselWithBound_iff.mpr ⟨hB'_nonneg, fun x ↦ ?_⟩
    have hfin : ∀ J : Finset ι, ∑ i ∈ J, ‖Θ i x‖ ^ 2 ≤ B' * ‖x‖ ^ 2 := by
      intro J
      set sΛ : H := ∑ i ∈ J, (Λ i).adjoint (Λ i x)
      set sΘ : H := ∑ i ∈ J, (Θ i).adjoint (Θ i x)
      have hsub : ‖sΘ‖ - ‖sΛ‖ ≤ α * ‖sΛ‖ + β * ‖sΘ‖ :=
        (norm_sub_norm_le sΘ sΛ).trans
          (by rw [norm_sub_rev, ← Finset.sum_sub_distrib]; exact hpert J x)
      have hsΘ_le : ‖sΘ‖ ≤ B' * ‖x‖ := by
        have hsΘ_sΛ : ‖sΘ‖ ≤ ((1 + α) / (1 - β)) * ‖sΛ‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1β]; linarith
        calc ‖sΘ‖ ≤ ((1 + α) / (1 - β)) * (B * ‖x‖) :=
              hsΘ_sΛ.trans (mul_le_mul_of_nonneg_left
                (hΛ.isGBesselWithBound.norm_sum_adjoint_self_le J x)
                (div_nonneg (by linarith) h1β.le))
          _ = B' * ‖x‖ := by simp only [B']; ring
      calc ∑ i ∈ J, ‖Θ i x‖ ^ 2 = RCLike.re ⟪sΘ, x⟫_𝕜 := by
            simp only [sΘ, sum_inner, map_sum, ContinuousLinearMap.adjoint_inner_left,
              inner_self_eq_norm_sq]
        _ ≤ ‖sΘ‖ * ‖x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (B' * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hsΘ_le (norm_nonneg x)
        _ = B' * ‖x‖ ^ 2 := by ring
    have hsum : Summable (fun i ↦ ‖Θ i x‖ ^ 2) := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  have hS_pert : ∀ x : H, ‖gFrameCLM Λ x - gFrameCLM Θ x‖ ≤
      α * ‖gFrameCLM Λ x‖ + β * ‖gFrameCLM Θ x‖ := fun x ↦
    norm_sub_le_of_hasSum_finset_le (hasSum_gFrameCLM hΛ.isGBessel x)
      (hasSum_gFrameCLM hΘ_bess.isGBessel x) (fun J ↦ hpert J x)
  have huSΛ : IsUnit (gFrameCLM Λ) := isGFrame_iff_isUnit_gFrameCLM.mp hΛ.isGFrame
  set U : H →L[𝕜] H := (gFrameCLM Θ).comp (Ring.inverse (gFrameCLM Λ))
  have hU_pert : ∀ y : H, ‖U y - y‖ ≤ α * ‖y‖ + β * ‖U y‖ := by
    intro y
    set x : H := Ring.inverse (gFrameCLM Λ) y
    have hx : gFrameCLM Λ x = y := by
      rw [← ContinuousLinearMap.comp_apply, gFrameCLM_comp_ringInverse hΛ.isGFrame,
        one_apply_eq_self]
    rw [show U y = gFrameCLM Θ x from rfl, ← hx, norm_sub_rev]
    exact hS_pert x
  have huU : IsUnit U := U.isUnit_of_norm_sub_id_le hα₁ hβ₀ hβ₁ hU_pert
  have hUinv_le : ‖Ring.inverse U‖ ≤ (1 + β) / (1 - α) :=
    U.norm_inverse_le_of_norm_sub_id_le hα₁ hβ₀ hβ₁ hU_pert
  have hSΘ_eq : gFrameCLM Θ = U * gFrameCLM Λ := by
    change gFrameCLM Θ = (gFrameCLM Θ) * ((Ring.inverse (gFrameCLM Λ)).comp (gFrameCLM Λ))
    rw [ringInverse_comp_gFrameCLM hΛ.isGFrame, mul_one]
  have huSΘ : IsUnit (gFrameCLM Θ) := hSΘ_eq ▸ huU.mul huSΛ
  have hSΘ_inv_le : ‖Ring.inverse (gFrameCLM Θ)‖ ≤ A'⁻¹ := by
    have hinv_eq : Ring.inverse (gFrameCLM Θ) =
        Ring.inverse (gFrameCLM Λ) * Ring.inverse U := by
      obtain ⟨uU, huU_eq⟩ := huU
      obtain ⟨uΛ, huΛ_eq⟩ := huSΛ
      rw [hSΘ_eq, ← huU_eq, ← huΛ_eq, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit,
        Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    calc ‖Ring.inverse (gFrameCLM Θ)‖
        ≤ ‖Ring.inverse (gFrameCLM Λ)‖ * ‖Ring.inverse U‖ :=
          hinv_eq ▸ ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A⁻¹ * ((1 + β) / (1 - α)) :=
          mul_le_mul hΛ.opNorm_ringInverse_gFrameCLM_le hUinv_le
            (norm_nonneg _) (inv_nonneg.mpr hΛ.lower_pos.le)
      _ = A'⁻¹ := by simp only [A']; rw [mul_inv, inv_div]
  refine isGFrameWithBounds_iff.mpr ⟨hA'_pos, hA'_le_B', fun f ↦
    ⟨hΘ_bess.summable f, ?_, hΘ_bess.tsum_le f⟩⟩
  rw [← re_inner_gFrameCLM_self hΘ_bess.isGBessel f]
  have hcoerc := (isPositive_gFrameCLM Θ).norm_sq_le_opNorm_ringInverse_mul_re_inner huSΘ f
  exact (le_inv_mul_iff₀ hA'_pos).mp
    (hcoerc.trans (mul_le_mul_of_nonneg_right hSΘ_inv_le
      ((isPositive_gFrameCLM Θ).re_inner_nonneg_left f)))

/-- Existential `IsGFrame` version of frame-sum perturbation stability. -/
theorem IsGFrame.of_finset_frame_sub_le (hΛ : IsGFrame Λ)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((Λ i).adjoint (Λ i x) - (Θ i).adjoint (Θ i x))‖ ≤
        α * ‖∑ i ∈ J, (Λ i).adjoint (Λ i x)‖ + β * ‖∑ i ∈ J, (Θ i).adjoint (Θ i x)‖) :
    IsGFrame Θ :=
  let ⟨_, _, hAB⟩ := isGFrame_iff.mp hΛ
  (hAB.of_finset_frame_sub_le hα₀ hα₁ hβ₀ hβ₁ hpert).isGFrame

/-- **Synthesis-sum perturbation stability of generalized frames**: if `Λ` is an `(A, B)`-g-frame
and `Θ` satisfies
`‖∑ i ∈ J, ((Λ i).adjoint (c i) - (Θ i).adjoint (c i))‖ ≤ α * ‖∑ i ∈ J, (Λ i).adjoint (c i)‖`
`+ β * ‖∑ i ∈ J, (Θ i).adjoint (c i)‖` for all finite `J` and `c : ∀ i, K i` with `α, β ∈ [0, 1)`,
then `Θ` is a g-frame with lower bound `A * ((1 - α) / (1 + β)) ^ 2` and upper bound
`B * ((1 + α) / (1 - β)) ^ 2`. -/
theorem IsGFrameWithBounds.of_finset_synthesis_sub_le (hΛ : IsGFrameWithBounds Λ A B)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hpert : ∀ (J : Finset ι) (c : ∀ i, K i),
      ‖∑ i ∈ J, ((Λ i).adjoint (c i) - (Θ i).adjoint (c i))‖ ≤
        α * ‖∑ i ∈ J, (Λ i).adjoint (c i)‖ + β * ‖∑ i ∈ J, (Θ i).adjoint (c i)‖) :
    IsGFrameWithBounds Θ (A * ((1 - α) / (1 + β)) ^ 2) (B * ((1 + α) / (1 - β)) ^ 2) := by
  set rLow : ℝ := (1 - α) / (1 + β)
  set rUpp : ℝ := (1 + α) / (1 - β)
  set A' : ℝ := A * rLow ^ 2
  set B' : ℝ := B * rUpp ^ 2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hrLow_pos : 0 < rLow := div_pos (sub_pos.mpr hα₁) (by linarith)
  have hrUpp_nonneg : 0 ≤ rUpp := div_nonneg (by linarith) h1β.le
  have hA'_pos : 0 < A' := mul_pos hΛ.lower_pos (sq_pos_of_pos hrLow_pos)
  have hB'_nonneg : 0 ≤ B' := mul_nonneg hΛ.upper_pos.le (sq_nonneg rUpp)
  have hA'_le_B' : A' ≤ B' := by
    have hrLow_le_one : rLow ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hrUpp_ge_one : 1 ≤ rUpp := (one_le_div h1β).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (by nlinarith [hrLow_pos] : rLow ^ 2 ≤ 1)
      hΛ.lower_pos.le).trans ((mul_one A).symm ▸ hΛ.le.trans
        ((mul_one B).symm ▸ mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ rUpp ^ 2)
          hΛ.upper_pos.le))
  have hΘ_bess : IsGBesselWithBound Θ B' := by
    refine isGBesselWithBound_iff.mpr ⟨hB'_nonneg, fun x ↦ ?_⟩
    have hfin : ∀ J : Finset ι, ∑ i ∈ J, ‖Θ i x‖ ^ 2 ≤ B' * ‖x‖ ^ 2 := by
      intro J
      set S : ℝ := ∑ i ∈ J, ‖Θ i x‖ ^ 2
      set wΛ : H := ∑ i ∈ J, (Λ i).adjoint (Θ i x)
      set wΘ : H := ∑ i ∈ J, (Θ i).adjoint (Θ i x)
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsub : ‖wΘ‖ - ‖wΛ‖ ≤ α * ‖wΛ‖ + β * ‖wΘ‖ :=
        (norm_sub_norm_le wΘ wΛ).trans
          (by rw [norm_sub_rev, ← Finset.sum_sub_distrib]; exact hpert J (fun i ↦ Θ i x))
      have hwΘ_le : ‖wΘ‖ ≤ rUpp * Real.sqrt B * Real.sqrt S := by
        have hwΘ_wΛ : ‖wΘ‖ ≤ rUpp * ‖wΛ‖ := by
          simp only [rUpp]; rw [div_mul_eq_mul_div, le_div_iff₀ h1β]; linarith
        calc ‖wΘ‖ ≤ rUpp * (Real.sqrt B * Real.sqrt S) :=
              hwΘ_wΛ.trans (mul_le_mul_of_nonneg_left
                (hΛ.isGBesselWithBound.norm_sum_adjoint_apply_le J (fun i ↦ Θ i x)) hrUpp_nonneg)
          _ = rUpp * Real.sqrt B * Real.sqrt S := by ring
      have hS_le : S ≤ (rUpp * Real.sqrt B * Real.sqrt S) * ‖x‖ := by
        calc S = RCLike.re ⟪wΘ, x⟫_𝕜 := by
              simp only [S, wΘ, sum_inner, map_sum, ContinuousLinearMap.adjoint_inner_left,
                inner_self_eq_norm_sq]
          _ ≤ ‖wΘ‖ * ‖x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ (rUpp * Real.sqrt B * Real.sqrt S) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hwΘ_le (norm_nonneg x)
      have hS_sq : S * S ≤ S * (B' * ‖x‖ ^ 2) := by
        calc S * S = S ^ 2 := (sq S).symm
          _ ≤ ((rUpp * Real.sqrt B * Real.sqrt S) * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ hS_nonneg hS_le 2
          _ = S * ((B * rUpp ^ 2) * ‖x‖ ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hΛ.upper_pos.le,
              Real.sq_sqrt hS_nonneg]; ring
      by_cases hS0 : S = 0
      · rw [hS0]; exact mul_nonneg hB'_nonneg (sq_nonneg ‖x‖)
      · exact le_of_mul_le_mul_left hS_sq (lt_of_le_of_ne hS_nonneg (Ne.symm hS0))
    have hsum : Summable (fun i ↦ ‖Θ i x‖ ^ 2) := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  have hsyn_pert : ∀ c : lp K 2, ‖gSynthesisCLM Λ c - gSynthesisCLM Θ c‖ ≤
      α * ‖gSynthesisCLM Λ c‖ + β * ‖gSynthesisCLM Θ c‖ := fun c ↦
    norm_sub_le_of_hasSum_finset_le (hasSum_gSynthesisCLM hΛ.isGBessel c)
      (hasSum_gSynthesisCLM hΘ_bess.isGBessel c) (fun J ↦ hpert J c)
  set dualΛ := InnerProductSpace.canonicalDualGFrame Λ
  have hdual : IsGFrameWithBounds dualΛ B⁻¹ A⁻¹ := hΛ.canonicalDualGFrame
  set U : H →L[𝕜] H := gMixedFrameCLM Θ dualΛ
  have hU_pert : ∀ y : H, ‖U y - y‖ ≤ α * ‖y‖ + β * ‖U y‖ := by
    intro y
    set c : lp K 2 := gAnalysisCLM dualΛ y
    have hΛc : gSynthesisCLM Λ c = y := by
      rw [← gMixedFrameCLM_apply, gMixedFrameCLM_canonicalDualGFrame_right hΛ.isGFrame,
        one_apply_eq_self]
    have hUy : U y = gSynthesisCLM Θ c := gMixedFrameCLM_apply Θ dualΛ y
    rw [hUy, ← hΛc, norm_sub_rev]
    exact hsyn_pert c
  have huU : IsUnit U := U.isUnit_of_norm_sub_id_le hα₁ hβ₀ hβ₁ hU_pert
  have hUinv_le : ‖Ring.inverse U‖ ≤ rLow⁻¹ := by
    simpa only [rLow, inv_div] using
      U.norm_inverse_le_of_norm_sub_id_le hα₁ hβ₀ hβ₁ hU_pert
  have hadj_id : (Ring.inverse U).adjoint.comp U.adjoint = ContinuousLinearMap.id 𝕜 H := by
    have hmul : U.comp (Ring.inverse U) = ContinuousLinearMap.id 𝕜 H := by
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
        Ring.mul_inverse_cancel U huU
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using
      congr_arg ContinuousLinearMap.adjoint hmul
  refine isGFrameWithBounds_iff.mpr ⟨hA'_pos, hA'_le_B', fun f ↦
    ⟨hΘ_bess.summable f, ?_, hΘ_bess.tsum_le f⟩⟩
  have hf_eq : (Ring.inverse U).adjoint (gSynthesisCLM dualΛ (gAnalysisCLM Θ f)) = f := by
    have h1 := congr_arg (fun T : H →L[𝕜] H ↦ T f) hadj_id
    simpa only [U, adjoint_gMixedFrameCLM, gMixedFrameCLM_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
  have hf_norm : ‖f‖ ≤ rLow⁻¹ * (Real.sqrt A⁻¹ * ‖gAnalysisCLM Θ f‖) := by
    calc ‖f‖ = ‖(Ring.inverse U).adjoint (gSynthesisCLM dualΛ (gAnalysisCLM Θ f))‖ := by
          rw [hf_eq]
      _ ≤ ‖(Ring.inverse U).adjoint‖ * ‖gSynthesisCLM dualΛ (gAnalysisCLM Θ f)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Ring.inverse U‖ * ‖gSynthesisCLM dualΛ (gAnalysisCLM Θ f)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖Ring.inverse U‖ * (‖gSynthesisCLM dualΛ‖ * ‖gAnalysisCLM Θ f‖) :=
          mul_le_mul_of_nonneg_left ((gSynthesisCLM dualΛ).le_opNorm _) (norm_nonneg _)
      _ ≤ rLow⁻¹ * (Real.sqrt A⁻¹ * ‖gAnalysisCLM Θ f‖) :=
          mul_le_mul hUinv_le
            (mul_le_mul_of_nonneg_right hdual.isGBesselWithBound.opNorm_gSynthesisCLM_le
              (norm_nonneg _))
            (by positivity) (inv_nonneg.mpr hrLow_pos.le)
  have hf_sq : ‖f‖ ^ 2 ≤ A'⁻¹ * ∑' i, ‖Θ i f‖ ^ 2 := by
    calc ‖f‖ ^ 2 ≤ (rLow⁻¹ * (Real.sqrt A⁻¹ * ‖gAnalysisCLM Θ f‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg f) hf_norm 2
      _ = ((rLow⁻¹) ^ 2 * A⁻¹) * ‖gAnalysisCLM Θ f‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΛ.lower_pos.le)]; ring
      _ = A'⁻¹ * ∑' i, ‖Θ i f‖ ^ 2 := by
          rw [norm_gAnalysisCLM_apply_sq hΘ_bess.isGBessel]
          simp only [A']; rw [mul_inv, inv_pow]; ring
  exact (le_inv_mul_iff₀ hA'_pos).mp hf_sq

/-- Existential `IsGFrame` version of synthesis-sum perturbation stability. -/
theorem IsGFrame.of_finset_synthesis_sub_le (hΛ : IsGFrame Λ)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hpert : ∀ (J : Finset ι) (c : ∀ i, K i),
      ‖∑ i ∈ J, ((Λ i).adjoint (c i) - (Θ i).adjoint (c i))‖ ≤
        α * ‖∑ i ∈ J, (Λ i).adjoint (c i)‖ + β * ‖∑ i ∈ J, (Θ i).adjoint (c i)‖) :
    IsGFrame Θ :=
  let ⟨_, _, hAB⟩ := isGFrame_iff.mp hΛ
  (hAB.of_finset_synthesis_sub_le hα₀ hα₁ hβ₀ hβ₁ hpert).isGFrame

end GFramePerturbation

end InnerProductSpace
