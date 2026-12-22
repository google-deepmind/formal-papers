/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ConvexTikhonov
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Nonlinear Convex Tikhonov Regularization: Regularity, Convergence, and Differentiability

Regularity, strong Browder–Tikhonov convergence, envelope differentiability, and sharpness witnesses
for Hilbert-space nonlinear convex Tikhonov regularization:

1. **Monotonicity, local Lipschitz regularity, and uniform bounds**: monotonicity of
   `ε ↦ φ (tikhonovPoint φ ε)` and `ε ↦ tikhonovValue φ ε` and antitonicity of
   `ε ↦ ‖tikhonovPoint φ ε‖` on `Set.Ioi 0` (`ConvexTikhonov.norm_tikhonovPoint_anti`,
   `ConvexTikhonov.apply_tikhonovPoint_mono_of_le`, `ConvexTikhonov.monotoneOn_tikhonovValue`);
   the subdifferential monotonicity estimate
   `ConvexTikhonov.mul_norm_tikhonovPoint_sub_sq_le_inner` yielding local Lipschitz continuity and
   continuity on `Set.Ioi 0` (`ConvexTikhonov.norm_tikhonovPoint_sub_le`,
   `ConvexTikhonov.norm_tikhonovPoint_sub_le_min`,
   `ConvexTikhonov.lipschitzOnWith_tikhonovPoint_Icc`,
   `ConvexTikhonov.locallyLipschitzOn_tikhonovPoint`,
   `ConvexTikhonov.continuousOn_tikhonovPoint`); orthogonal norm domination by arbitrary global
   minimizers (`ConvexTikhonov.norm_tikhonovPoint_sq_add_norm_sub_sq_le`,
   `ConvexTikhonov.norm_tikhonovPoint_le_of_mem_argminSet`); and uniform `O(ε)` value convergence
   against `ConvexTikhonov.minNormArgmin φ`
   (`ConvexTikhonov.norm_tikhonovPoint_le_norm_minNormArgmin`,
   `ConvexTikhonov.toReal_tikhonovPoint_sub_le`,
   `ConvexTikhonov.tikhonovValue_sub_le_half_mul_norm_sq`).
2. **Strong Browder–Tikhonov convergence**: whenever `(argminSet φ).Nonempty`,
   `tikhonovPoint φ ε → minNormArgmin φ` strongly in `H` as `ε → 0⁺`
   (`ConvexTikhonov.tendsto_tikhonovPoint_minNormArgmin`,
   `ConvexTikhonov.tendsto_tikhonovPoint_comp`); conversely, `(argminSet φ).Nonempty` holds if and
   only if `ε ↦ ‖tikhonovPoint φ ε‖` is bounded on `Set.Ioc 0 1`, and `‖tikhonovPoint φ ε‖ → +∞`
   as `ε → 0⁺` when `argminSet φ = ∅`
   (`ConvexTikhonov.tendsto_norm_tikhonovPoint_atTop_of_empty`,
   `ConvexTikhonov.argminSet_nonempty_iff_bddAbove_norm_tikhonovPoint`).
3. **Value differentiability and curve derivative bounds**: concavity and continuous
   differentiability of `tikhonovValue φ` on `Set.Ioi 0` with exact derivative
   `(1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2` (`ConvexTikhonov.concaveOn_tikhonovValue`,
   `ConvexTikhonov.hasDerivAt_tikhonovValue`, `ConvexTikhonov.contDiffOn_one_tikhonovValue`,
   `ConvexTikhonov.hasDerivWithinAt_tikhonovValue_comp`), together with the differential inequality
   and norm bound along any differentiable reparametrization of the Tikhonov curve
   (`ConvexTikhonov.norm_deriv_tikhonovPoint_sq_le_inner`,
   `ConvexTikhonov.norm_deriv_tikhonovPoint_le`,
   `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_sq_le_inner`,
   `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_le`).
4. **Convergence and sharpness witnesses**: strong convergence on the Hilbert quadratic witness and
   the 2D non-unique minimizer witness (`ConvexTikhonov.tendsto_tikhonovPoint_half_norm_sub_sq`,
   `ConvexTikhonov.tendsto_tikhonovPoint_twoDimSumSubOneSq`), the nonsmooth corner witness
   `|x - 1|` on `ℝ` (`ConvexTikhonov.tikhonovPoint_abs_sub_one`,
   `ConvexTikhonov.not_differentiableAt_tikhonovPoint_abs_sub_one`,
   `ConvexTikhonov.tikhonovValue_abs_sub_one`,
   `ConvexTikhonov.hasDerivAt_tikhonovValue_abs_sub_one_one`,
   `ConvexTikhonov.contDiffOn_one_tikhonovValue_abs_sub_one`), and the empty-argmin blow-up witness
   `x ↦ x` on `ℝ` (`ConvexTikhonov.argminSet_id_real`, `ConvexTikhonov.tikhonovPoint_id_real`,
   `ConvexTikhonov.tendsto_norm_tikhonovPoint_id_real`).

## Main declarations

* `ConvexTikhonov.norm_tikhonovPoint_le_of_le`, `ConvexTikhonov.norm_tikhonovPoint_anti`,
  `ConvexTikhonov.toReal_apply_tikhonovPoint_mono_of_le`,
  `ConvexTikhonov.apply_tikhonovPoint_mono_of_le`, `ConvexTikhonov.tikhonovValue_le_of_le`,
  `ConvexTikhonov.monotoneOn_tikhonovValue`,
  `ConvexTikhonov.mul_norm_tikhonovPoint_sub_sq_le_inner`,
  `ConvexTikhonov.norm_tikhonovPoint_sub_le`, `ConvexTikhonov.norm_tikhonovPoint_sub_le_min`,
  `ConvexTikhonov.lipschitzOnWith_tikhonovPoint_Icc`,
  `ConvexTikhonov.locallyLipschitzOn_tikhonovPoint`, `ConvexTikhonov.continuousOn_tikhonovPoint`,
  `ConvexTikhonov.continuousAt_tikhonovPoint`,
  `ConvexTikhonov.norm_tikhonovPoint_sq_add_norm_sub_sq_le`,
  `ConvexTikhonov.norm_tikhonovPoint_le_of_mem_argminSet`,
  `ConvexTikhonov.norm_tikhonovPoint_sq_add_norm_sub_minNormArgmin_sq_le`,
  `ConvexTikhonov.norm_tikhonovPoint_le_norm_minNormArgmin`,
  `ConvexTikhonov.toReal_minNormArgmin_le_toReal_tikhonovPoint`,
  `ConvexTikhonov.toReal_tikhonovPoint_le_tikhonovValue`,
  `ConvexTikhonov.toReal_tikhonovPoint_sub_le`,
  `ConvexTikhonov.tikhonovValue_sub_le_half_mul_norm_sq`.
* `ConvexTikhonov.tendsto_tikhonovPoint_minNormArgmin`, `ConvexTikhonov.tendsto_tikhonovPoint_comp`,
  `ConvexTikhonov.tendsto_norm_tikhonovPoint_atTop_of_empty`,
  `ConvexTikhonov.argminSet_nonempty_iff_bddAbove_norm_tikhonovPoint`.
* `ConvexTikhonov.concaveOn_tikhonovValue`, `ConvexTikhonov.hasDerivAt_tikhonovValue`,
  `ConvexTikhonov.deriv_tikhonovValue`, `ConvexTikhonov.contDiffOn_one_tikhonovValue`,
  `ConvexTikhonov.hasDerivWithinAt_tikhonovValue_comp`,
  `ConvexTikhonov.hasDerivAt_tikhonovValue_comp`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_sq_le_inner`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_le`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_sq_le_inner`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_le`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_sq_le_inner_of_hasDerivAt`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_le_of_hasDerivAt`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_sq_le_inner_of_hasDerivAt`,
  `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_le_of_hasDerivAt`.
* `ConvexTikhonov.tendsto_tikhonovPoint_half_norm_sub_sq`,
  `ConvexTikhonov.tendsto_tikhonovPoint_twoDimSumSubOneSq`,
  `ConvexTikhonov.tikhonovPoint_abs_sub_one`,
  `ConvexTikhonov.not_differentiableAt_tikhonovPoint_abs_sub_one`,
  `ConvexTikhonov.tikhonovValue_abs_sub_one`,
  `ConvexTikhonov.tikhonovValue_abs_sub_one_of_le_one`,
  `ConvexTikhonov.tikhonovValue_abs_sub_one_of_one_le`,
  `ConvexTikhonov.hasDerivAt_tikhonovValue_abs_sub_one_one`,
  `ConvexTikhonov.contDiffOn_one_tikhonovValue_abs_sub_one`,
  `ConvexTikhonov.tikhonovValue_abs_sub_one_ne_min_at_half`, `ConvexTikhonov.argminSet_id_real`,
  `ConvexTikhonov.tikhonovPoint_id_real`, `ConvexTikhonov.tendsto_norm_tikhonovPoint_id_real`.

## References

* Hedy Attouch, Aicha Balhag, Zaki Chbani, Hassan Riahi, *Damped inertial dynamics with
  vanishing Tikhonov regularization: strong asymptotic convergence towards the minimum norm
  solution*, arXiv:2108.00203 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace ConvexTikhonov

/-! ### Monotonicity, Lipschitz regularity, and uniform norm bounds -/

section TikhonovRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- **Antitonicity of Tikhonov point norms**: for `0 < ε₁ ≤ ε₂`,
`‖tikhonovPoint φ ε₂‖ ≤ ‖tikhonovPoint φ ε₁‖`. -/
theorem norm_tikhonovPoint_le_of_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    ‖tikhonovPoint φ ε₂‖ ≤ ‖tikhonovPoint φ ε₁‖ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hε₂ : 0 < ε₂ := hε₁.trans hlt
  have h1 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₁
    (apply_tikhonovPoint_ne_top hφ hconv hlsc hε₂)
  have h2 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₂
    (apply_tikhonovPoint_ne_top hφ hconv hlsc hε₁)
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₁] at h1
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₂] at h2
  have hmul : (ε₂ - ε₁) / 2 * (‖tikhonovPoint φ ε₂‖ ^ 2 - ‖tikhonovPoint φ ε₁‖ ^ 2) ≤ 0 := by
    linarith
  have hdiff : 0 < (ε₂ - ε₁) / 2 := by linarith
  have hsq_nonpos : ‖tikhonovPoint φ ε₂‖ ^ 2 - ‖tikhonovPoint φ ε₁‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul hdiff
  nlinarith [norm_nonneg (tikhonovPoint φ ε₁), norm_nonneg (tikhonovPoint φ ε₂)]

/-- `ε ↦ ‖tikhonovPoint φ ε‖` is antitone on `Set.Ioi 0`. -/
theorem norm_tikhonovPoint_anti (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    AntitoneOn (fun ε ↦ ‖tikhonovPoint φ ε‖) (Set.Ioi 0) :=
  fun _ hε₁ _ _ hle ↦ norm_tikhonovPoint_le_of_le hφ hconv hlsc hε₁ hle

/-- Real-valued monotonicity of `φ` along the Tikhonov curve: for `0 < ε₁ ≤ ε₂`,
`(φ (tikhonovPoint φ ε₁)).toReal ≤ (φ (tikhonovPoint φ ε₂)).toReal`. -/
theorem toReal_apply_tikhonovPoint_mono_of_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    (φ (tikhonovPoint φ ε₁)).toReal ≤ (φ (tikhonovPoint φ ε₂)).toReal := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hle
  have h1 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₁
    (apply_tikhonovPoint_ne_top hφ hconv hlsc hε₂)
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₁] at h1
  have hnorm : ‖tikhonovPoint φ ε₂‖ ^ 2 ≤ ‖tikhonovPoint φ ε₁‖ ^ 2 := by
    have := norm_tikhonovPoint_le_of_le hφ hconv hlsc hε₁ hle
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hpen : ε₁ / 2 * ‖tikhonovPoint φ ε₂‖ ^ 2 ≤ ε₁ / 2 * ‖tikhonovPoint φ ε₁‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  linarith

/-- Extended-real monotonicity of `φ` along the Tikhonov curve: for `0 < ε₁ ≤ ε₂`,
`φ (tikhonovPoint φ ε₁) ≤ φ (tikhonovPoint φ ε₂)`. -/
theorem apply_tikhonovPoint_mono_of_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    φ (tikhonovPoint φ ε₁) ≤ φ (tikhonovPoint φ ε₂) := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hle
  have ht1 := apply_tikhonovPoint_ne_top hφ hconv hlsc hε₁
  have ht2 := apply_tikhonovPoint_ne_top hφ hconv hlsc hε₂
  rw [← EReal.coe_toReal ht1 (hφ.ne_bot _), ← EReal.coe_toReal ht2 (hφ.ne_bot _),
    EReal.coe_le_coe_iff]
  exact toReal_apply_tikhonovPoint_mono_of_le hφ hconv hlsc hε₁ hle

/-- Pointwise monotonicity of `tikhonovValue φ` on `(0, ∞)`: for `0 < ε₁ ≤ ε₂`,
`tikhonovValue φ ε₁ ≤ tikhonovValue φ ε₂`. -/
theorem tikhonovValue_le_of_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    tikhonovValue φ ε₁ ≤ tikhonovValue φ ε₂ := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hle
  have h1 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₁
    (apply_tikhonovPoint_ne_top hφ hconv hlsc hε₂)
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₂]
  have hmul : ε₁ / 2 * ‖tikhonovPoint φ ε₂‖ ^ 2 ≤ ε₂ / 2 * ‖tikhonovPoint φ ε₂‖ ^ 2 := by
    gcongr
  linarith

/-- `ε ↦ tikhonovValue φ ε` is monotone nondecreasing on `Set.Ioi 0`. -/
theorem monotoneOn_tikhonovValue (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    MonotoneOn (tikhonovValue φ) (Set.Ioi 0) :=
  fun _ hε₁ _ _ hle ↦ tikhonovValue_le_of_le hφ hconv hlsc hε₁ hle

/-- **Subdifferential monotonicity inequality for Tikhonov points**: for any `0 < ε₁` and
`0 < ε₂`,
`ε₁ * ‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖ ^ 2 ≤`
`(ε₁ - ε₂) * ⟪tikhonovPoint φ ε₂, tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁⟫`. -/
theorem mul_norm_tikhonovPoint_sub_sq_le_inner (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ε₁ * ‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖ ^ 2 ≤
      (ε₁ - ε₂) * ⟪tikhonovPoint φ ε₂, tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁⟫ := by
  have h1 := neg_smul_tikhonovPoint_mem_subdifferential hφ hconv hlsc hε₁
  have h2 := neg_smul_tikhonovPoint_mem_subdifferential hφ hconv hlsc hε₂
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H) h1 h2
  simp only [innerₗ_apply_apply, inner_neg_right, real_inner_smul_right] at hmono
  set x₁ := tikhonovPoint φ ε₁
  set x₂ := tikhonovPoint φ ε₂
  rw [real_inner_comm x₁ (x₂ - x₁), real_inner_comm x₂ (x₂ - x₁)] at hmono
  have hid : ‖x₂ - x₁‖ ^ 2 = ⟪x₂, x₂ - x₁⟫ - ⟪x₁, x₂ - x₁⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
  calc ε₁ * ‖x₂ - x₁‖ ^ 2
      = ε₁ * ⟪x₂, x₂ - x₁⟫ - ε₁ * ⟪x₁, x₂ - x₁⟫ := by rw [hid]; ring
    _ ≤ ε₁ * ⟪x₂, x₂ - x₁⟫ - ε₂ * ⟪x₂, x₂ - x₁⟫ := by linarith
    _ = (ε₁ - ε₂) * ⟪x₂, x₂ - x₁⟫ := by ring

/-- **Asymmetric Lipschitz bound between Tikhonov points**: for `0 < ε₁` and `0 < ε₂`,
`‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖ ≤ |ε₂ - ε₁| / ε₁ * ‖tikhonovPoint φ ε₂‖`. -/
theorem norm_tikhonovPoint_sub_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖ ≤
      |ε₂ - ε₁| / ε₁ * ‖tikhonovPoint φ ε₂‖ := by
  set d : H := tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁
  by_cases hd : d = 0
  · rw [hd, norm_zero]
    positivity
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hinner := mul_norm_tikhonovPoint_sub_sq_le_inner hφ hconv hlsc hε₁ hε₂
  have hcs : |⟪tikhonovPoint φ ε₂, d⟫| ≤ ‖tikhonovPoint φ ε₂‖ * ‖d‖ :=
    abs_real_inner_le_norm _ _
  have hbound : (ε₁ - ε₂) * ⟪tikhonovPoint φ ε₂, d⟫ ≤
      |ε₂ - ε₁| * (‖tikhonovPoint φ ε₂‖ * ‖d‖) := by
    calc (ε₁ - ε₂) * ⟪tikhonovPoint φ ε₂, d⟫
        ≤ |(ε₁ - ε₂) * ⟪tikhonovPoint φ ε₂, d⟫| := le_abs_self _
      _ = |ε₂ - ε₁| * |⟪tikhonovPoint φ ε₂, d⟫| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |ε₂ - ε₁| * (‖tikhonovPoint φ ε₂‖ * ‖d‖) := by gcongr
  have hsq : ε₁ * ‖d‖ * ‖d‖ ≤ |ε₂ - ε₁| * ‖tikhonovPoint φ ε₂‖ * ‖d‖ := by
    have := hinner.trans hbound
    linarith [show ‖d‖ ^ 2 = ‖d‖ * ‖d‖ by ring]
  have hmul : ε₁ * ‖d‖ ≤ |ε₂ - ε₁| * ‖tikhonovPoint φ ε₂‖ :=
    le_of_mul_le_mul_right hsq hd_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hε₁]
  linarith

/-- **Symmetric Lipschitz bound between Tikhonov points**: for `0 < ε₁` and `0 < ε₂`,
`‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖ ≤`
`|ε₂ - ε₁| / min ε₁ ε₂ * ‖tikhonovPoint φ (max ε₁ ε₂)‖`. -/
theorem norm_tikhonovPoint_sub_le_min (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖ ≤
      |ε₂ - ε₁| / min ε₁ ε₂ * ‖tikhonovPoint φ (max ε₁ ε₂)‖ := by
  rcases le_total ε₁ ε₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact norm_tikhonovPoint_sub_le hφ hconv hlsc hε₁ hε₂
  · rw [min_eq_right hle, max_eq_left hle, norm_sub_rev, abs_sub_comm]
    exact norm_tikhonovPoint_sub_le hφ hconv hlsc hε₂ hε₁

/-- On any compact interval `Set.Icc a b` with `0 < a`, `tikhonovPoint φ` is Lipschitz with
constant `‖tikhonovPoint φ a‖ / a`. -/
theorem lipschitzOnWith_tikhonovPoint_Icc (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {a b : ℝ} (ha : 0 < a) :
    LipschitzOnWith (‖tikhonovPoint φ a‖ / a).toNNReal (tikhonovPoint φ) (Set.Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun ε₂ hε₂ ε₁ hε₁ ↦ ?_
  have hε₁_pos : 0 < ε₁ := ha.trans_le hε₁.1
  have hε₂_pos : 0 < ε₂ := ha.trans_le hε₂.1
  have hmin : a ≤ min ε₁ ε₂ := le_min hε₁.1 hε₂.1
  have hmax : a ≤ max ε₁ ε₂ := hε₁.1.trans (le_max_left ε₁ ε₂)
  have hnorm : ‖tikhonovPoint φ (max ε₁ ε₂)‖ ≤ ‖tikhonovPoint φ a‖ :=
    norm_tikhonovPoint_le_of_le hφ hconv hlsc ha hmax
  have hlip := norm_tikhonovPoint_sub_le_min hφ hconv hlsc hε₁_pos hε₂_pos
  have hdiv : |ε₂ - ε₁| / min ε₁ ε₂ ≤ |ε₂ - ε₁| / a := by
    gcongr
  have hcoe : ((‖tikhonovPoint φ a‖ / a).toNNReal : ℝ) = ‖tikhonovPoint φ a‖ / a :=
    Real.coe_toNNReal _ (by positivity)
  rw [hcoe, dist_eq_norm, Real.dist_eq]
  calc ‖tikhonovPoint φ ε₂ - tikhonovPoint φ ε₁‖
      ≤ |ε₂ - ε₁| / min ε₁ ε₂ * ‖tikhonovPoint φ (max ε₁ ε₂)‖ := hlip
    _ ≤ (|ε₂ - ε₁| / a) * ‖tikhonovPoint φ a‖ := by gcongr
    _ = ‖tikhonovPoint φ a‖ / a * |ε₂ - ε₁| := by ring

/-- The Tikhonov curve `ε ↦ tikhonovPoint φ ε` is locally Lipschitz on `Set.Ioi 0`. -/
theorem locallyLipschitzOn_tikhonovPoint (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    LocallyLipschitzOn (Set.Ioi 0) (tikhonovPoint φ) := by
  intro ε (hε : 0 < ε)
  refine ⟨(‖tikhonovPoint φ (ε / 2)‖ / (ε / 2)).toNNReal, Set.Icc (ε / 2) (ε + 1), ?_,
    lipschitzOnWith_tikhonovPoint_Icc hφ hconv hlsc (half_pos hε)⟩
  refine nhdsWithin_le_nhds ?_
  exact Icc_mem_nhds (by linarith) (by linarith)

/-- The Tikhonov curve `ε ↦ tikhonovPoint φ ε` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_tikhonovPoint (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    ContinuousOn (tikhonovPoint φ) (Set.Ioi 0) :=
  (locallyLipschitzOn_tikhonovPoint hφ hconv hlsc).continuousOn

/-- At every `0 < ε`, the Tikhonov curve `η ↦ tikhonovPoint φ η` is continuous at `ε`. -/
theorem continuousAt_tikhonovPoint (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ} (hε : 0 < ε) : ContinuousAt (tikhonovPoint φ) ε :=
  (continuousOn_tikhonovPoint hφ hconv hlsc).continuousAt (Ioi_mem_nhds hε)

/-- **Orthogonal norm domination by any global minimizer**: for `y ∈ argminSet φ` and `0 < ε`,
`‖tikhonovPoint φ ε‖ ^ 2 + ‖tikhonovPoint φ ε - y‖ ^ 2 ≤ ‖y‖ ^ 2`. -/
theorem norm_tikhonovPoint_sq_add_norm_sub_sq_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ} (hε : 0 < ε) {y : H} (hy : y ∈ argminSet φ) :
    ‖tikhonovPoint φ ε‖ ^ 2 + ‖tikhonovPoint φ ε - y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have hy_top : φ y ≠ ⊤ := apply_ne_top_of_mem_argminSet hφ hy
  have hx_top : φ (tikhonovPoint φ ε) ≠ ⊤ := apply_tikhonovPoint_ne_top hφ hconv hlsc hε
  have hle_real : (φ y).toReal ≤ (φ (tikhonovPoint φ ε)).toReal :=
    EReal.toReal_le_toReal (hy (tikhonovPoint φ ε)) (hφ.ne_bot y) hx_top
  have hquad := tikhonovValue_add_half_mul_norm_sub_sq_le hφ hconv hlsc hε hy_top
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε,
    norm_sub_rev y (tikhonovPoint φ ε)] at hquad
  have hmul : ε / 2 * (‖tikhonovPoint φ ε‖ ^ 2 + ‖tikhonovPoint φ ε - y‖ ^ 2) ≤
      ε / 2 * ‖y‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left hmul (half_pos hε)

/-- For every `y ∈ argminSet φ` and `0 < ε`, `‖tikhonovPoint φ ε‖ ≤ ‖y‖`. -/
theorem norm_tikhonovPoint_le_of_mem_argminSet (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ} (hε : 0 < ε) {y : H} (hy : y ∈ argminSet φ) :
    ‖tikhonovPoint φ ε‖ ≤ ‖y‖ := by
  have h := norm_tikhonovPoint_sq_add_norm_sub_sq_le hφ hconv hlsc hε hy
  nlinarith [sq_nonneg ‖tikhonovPoint φ ε - y‖, norm_nonneg (tikhonovPoint φ ε), norm_nonneg y]

/-- When `(argminSet φ).Nonempty`, for every `0 < ε`,
`‖tikhonovPoint φ ε‖ ^ 2 + ‖tikhonovPoint φ ε - minNormArgmin φ‖ ^ 2 ≤ ‖minNormArgmin φ‖ ^ 2`. -/
theorem norm_tikhonovPoint_sq_add_norm_sub_minNormArgmin_sq_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ‖tikhonovPoint φ ε‖ ^ 2 + ‖tikhonovPoint φ ε - minNormArgmin φ‖ ^ 2 ≤
      ‖minNormArgmin φ‖ ^ 2 :=
  norm_tikhonovPoint_sq_add_norm_sub_sq_le hφ hconv hlsc hε
    (minNormArgmin_mem hne (isComplete_argminSet hlsc) (convex_argminSet hconv))

/-- Uniform norm bound against `minNormArgmin φ`: when `(argminSet φ).Nonempty` and `0 < ε`,
`‖tikhonovPoint φ ε‖ ≤ ‖minNormArgmin φ‖`. -/
theorem norm_tikhonovPoint_le_norm_minNormArgmin (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ‖tikhonovPoint φ ε‖ ≤ ‖minNormArgmin φ‖ :=
  norm_tikhonovPoint_le_of_mem_argminSet hφ hconv hlsc hε
    (minNormArgmin_mem hne (isComplete_argminSet hlsc) (convex_argminSet hconv))

/-- When `(argminSet φ).Nonempty` and `0 < ε`,
`(φ (minNormArgmin φ)).toReal ≤ (φ (tikhonovPoint φ ε)).toReal`. -/
theorem toReal_minNormArgmin_le_toReal_tikhonovPoint (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (φ (minNormArgmin φ)).toReal ≤ (φ (tikhonovPoint φ ε)).toReal :=
  EReal.toReal_le_toReal
    (minNormArgmin_mem hne (isComplete_argminSet hlsc) (convex_argminSet hconv) _)
    (hφ.ne_bot _) (apply_tikhonovPoint_ne_top hφ hconv hlsc hε)

/-- For every `0 < ε`, `(φ (tikhonovPoint φ ε)).toReal ≤ tikhonovValue φ ε`. -/
theorem toReal_tikhonovPoint_le_tikhonovValue (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ} (hε : 0 < ε) :
    (φ (tikhonovPoint φ ε)).toReal ≤ tikhonovValue φ ε := by
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε]
  exact le_add_of_nonneg_right (by positivity)

/-- Quantitative `O(ε)` value convergence for `tikhonovValue φ`: when `(argminSet φ).Nonempty`
and `0 < ε`, `tikhonovValue φ ε - (φ (minNormArgmin φ)).toReal ≤ ε / 2 * ‖minNormArgmin φ‖ ^ 2`.
-/
theorem tikhonovValue_sub_le_half_mul_norm_sq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    tikhonovValue φ ε - (φ (minNormArgmin φ)).toReal ≤ ε / 2 * ‖minNormArgmin φ‖ ^ 2 := by
  have hx_mem := minNormArgmin_mem hne (isComplete_argminSet hlsc) (convex_argminSet hconv)
  have hle := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε
    (apply_ne_top_of_mem_argminSet hφ hx_mem)
  linarith

/-- Quantitative `O(ε)` objective convergence along the Tikhonov curve: when
`(argminSet φ).Nonempty` and `0 < ε`,
`(φ (tikhonovPoint φ ε)).toReal - (φ (minNormArgmin φ)).toReal ≤ ε / 2 * ‖minNormArgmin φ‖ ^ 2`.
-/
theorem toReal_tikhonovPoint_sub_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (φ (tikhonovPoint φ ε)).toReal - (φ (minNormArgmin φ)).toReal ≤
      ε / 2 * ‖minNormArgmin φ‖ ^ 2 := by
  have h1 := toReal_tikhonovPoint_le_tikhonovValue hφ hconv hlsc hε
  have h2 := tikhonovValue_sub_le_half_mul_norm_sq hφ hconv hlsc hne hε
  linarith

end TikhonovRegularity

/-! ### Strong Browder–Tikhonov convergence and empty-argmin blow-up -/

section StrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

private lemma mem_argminSet_of_tendsto_toWeakSpace_tikhonovPoint (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {xBar : H}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (tikhonovPoint φ (ε n))) atTop
      (𝓝 (toWeakSpace ℝ H xBar))) :
    xBar ∈ argminSet φ := by
  rw [mem_argminSet_iff]
  intro z
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · exact hz ▸ le_top
  have hwslsc : SeqLowerSemicontinuous (fun w : WeakSpace ℝ H ↦ φ ((toWeakSpace ℝ H).symm w)) :=
    hlsc.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph hconv
  have hliminf : φ xBar ≤ liminf (fun n ↦ φ (tikhonovPoint φ (ε n))) atTop := by
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      hwslsc.le_liminf (toWeakSpace ℝ H xBar) hweak
  have hub : ∀ n : ℕ, φ (tikhonovPoint φ (ε n)) ≤
      (((φ z).toReal + ε n / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := fun n ↦ by
    have ht := apply_tikhonovPoint_ne_top hφ hconv hlsc (hε_pos n)
    have hreal : (φ (tikhonovPoint φ (ε n))).toReal ≤ (φ z).toReal + ε n / 2 * ‖z‖ ^ 2 := by
      have h1 := toReal_tikhonovPoint_le_tikhonovValue hφ hconv hlsc (hε_pos n)
      have h2 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc (hε_pos n) hz
      exact h1.trans h2
    rw [← EReal.coe_toReal ht (hφ.ne_bot _), EReal.coe_le_coe_iff]
    exact hreal
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (((φ z).toReal + ε n / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) atTop
      (𝓝 (φ z)) := by
    have hr : Tendsto (fun n : ℕ ↦ (φ z).toReal + ε n / 2 * ‖z‖ ^ 2) atTop
        (𝓝 ((φ z).toReal + 0 / 2 * ‖z‖ ^ 2)) :=
      tendsto_const_nhds.add ((hε_lim.div_const 2).mul_const (‖z‖ ^ 2))
    rw [zero_div, zero_mul, add_zero] at hr
    simpa only [Function.comp_def, EReal.coe_toReal hz (hφ.ne_bot z)] using
      (continuous_coe_real_ereal.tendsto (φ z).toReal).comp hr
  exact hliminf.trans ((liminf_le_liminf (Eventually.of_forall hub)).trans_eq hlim_rhs.liminf_eq)

/-- **Strong Browder–Tikhonov convergence**: when `(argminSet φ).Nonempty`, the Tikhonov curve
`tikhonovPoint φ ε` converges strongly in `H` to `minNormArgmin φ` as `ε → 0⁺`. -/
theorem tendsto_tikhonovPoint_minNormArgmin (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) :
    Tendsto (tikhonovPoint φ) (𝓝[>] 0) (𝓝 (minNormArgmin φ)) := by
  refine tendsto_of_subseq_tendsto fun η hη ↦ ?_
  have hη_lim : Tendsto η atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 hη).1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hη).2
  let η' : ℕ → ℝ := fun k ↦ η (k + N)
  have hη'_pos (k : ℕ) : 0 < η' k := hN (k + N) (Nat.le_add_left N k)
  have hη'_lim : Tendsto η' atTop (𝓝 0) := hη_lim.comp (tendsto_add_atTop_nat N)
  have hbdd (k : ℕ) : ‖tikhonovPoint φ (η' k)‖ ≤ ‖minNormArgmin φ‖ :=
    norm_tikhonovPoint_le_norm_minNormArgmin hφ hconv hlsc hne (hη'_pos k)
  obtain ⟨xBar, hxBar_norm, τ, hτ, hweak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hbdd
  have hxBar_mem : xBar ∈ argminSet φ :=
    mem_argminSet_of_tendsto_toWeakSpace_tikhonovPoint hφ hconv hlsc
      (fun j ↦ hη'_pos (τ j)) (hη'_lim.comp hτ.tendsto_atTop) hweak
  have hxBar_eq : xBar = minNormArgmin φ :=
    eq_minNormArgmin_of_norm_le (isComplete_argminSet hlsc) (convex_argminSet hconv)
      hxBar_mem hxBar_norm
  rw [hxBar_eq] at hweak
  have hliminf : ‖minNormArgmin φ‖ ≤ liminf (fun j ↦ ‖tikhonovPoint φ (η' (τ j))‖) atTop :=
    norm_le_liminf_of_tendsto_toWeakSpace hweak
  have hnorm_lim : Tendsto (fun j ↦ ‖tikhonovPoint φ (η' (τ j))‖) atTop (𝓝 ‖minNormArgmin φ‖) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlt : ‖minNormArgmin φ‖ - δ < liminf (fun j ↦ ‖tikhonovPoint φ (η' (τ j))‖) atTop :=
      (sub_lt_self _ hδ).trans_le hliminf
    have hcobdd : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖tikhonovPoint φ (η' (τ j))‖) :=
      ⟨0, eventually_map.2 (Eventually.of_forall fun j ↦ norm_nonneg _)⟩
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlt hcobdd)
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hJ j hj], by linarith [hbdd (τ j)]⟩
  have hsq_lim : Tendsto (fun j ↦ ‖minNormArgmin φ‖ ^ 2 - ‖tikhonovPoint φ (η' (τ j))‖ ^ 2)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖minNormArgmin φ‖ ^ 2)).sub (hnorm_lim.pow 2)
    rwa [sub_self] at h
  have hdiff_sq : Tendsto (fun j ↦ ‖tikhonovPoint φ (η' (τ j)) - minNormArgmin φ‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hsq_lim
    have h := norm_tikhonovPoint_sq_add_norm_sub_minNormArgmin_sq_le hφ hconv hlsc hne
      (hη'_pos (τ j))
    linarith
  have hdiff : Tendsto (fun j ↦ ‖tikhonovPoint φ (η' (τ j)) - minNormArgmin φ‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
  exact ⟨fun j ↦ τ j + N, tendsto_iff_norm_sub_tendsto_zero.2 hdiff⟩

/-- Filter-composition form of strong Browder–Tikhonov convergence: if `Tendsto ε l (𝓝[>] 0)` and
`(argminSet φ).Nonempty`, then `Tendsto (fun t ↦ tikhonovPoint φ (ε t)) l (𝓝 (minNormArgmin φ))`.
-/
theorem tendsto_tikhonovPoint_comp (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hne : (argminSet φ).Nonempty) {α : Type*} {l : Filter α} {ε : α → ℝ}
    (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun t ↦ tikhonovPoint φ (ε t)) l (𝓝 (minNormArgmin φ)) :=
  (tendsto_tikhonovPoint_minNormArgmin hφ hconv hlsc hne).comp hε

/-- **Blow-up when no minimizer exists**: if `argminSet φ = ∅`, then
`‖tikhonovPoint φ ε‖ → +∞` as `ε → 0⁺`. -/
theorem tendsto_norm_tikhonovPoint_atTop_of_empty (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hempty : argminSet φ = ∅) :
    Tendsto (fun ε ↦ ‖tikhonovPoint φ ε‖) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro R
  have hex : ∃ n : ℕ, R ≤ ‖tikhonovPoint φ (1 / ((n : ℝ) + 1))‖ := by
    by_contra! hlt
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hbdd (n : ℕ) : ‖tikhonovPoint φ (ε n)‖ ≤ R := (hlt n).le
    obtain ⟨xBar, -, τ, hτ, hweak⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded hbdd
    have hxBar_mem : xBar ∈ argminSet φ :=
      mem_argminSet_of_tendsto_toWeakSpace_tikhonovPoint hφ hconv hlsc
        (fun j ↦ hε_pos (τ j)) (hε_lim.comp hτ.tendsto_atTop) hweak
    rw [hempty] at hxBar_mem
    exact hxBar_mem
  obtain ⟨n, hn⟩ := hex
  refine eventually_of_mem (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) ?_
  intro ε hε
  exact hn.trans (norm_tikhonovPoint_le_of_le hφ hconv hlsc hε.1 hε.2)

/-- **Characterization of existence of global minimizers**: `(argminSet φ).Nonempty` holds if and
only if `ε ↦ ‖tikhonovPoint φ ε‖` is bounded above on `Set.Ioc 0 1`. -/
theorem argminSet_nonempty_iff_bddAbove_norm_tikhonovPoint (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    (argminSet φ).Nonempty ↔ BddAbove ((fun ε ↦ ‖tikhonovPoint φ ε‖) '' Set.Ioc 0 1) := by
  constructor
  · intro hne
    refine ⟨‖minNormArgmin φ‖, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact norm_tikhonovPoint_le_norm_minNormArgmin hφ hconv hlsc hne hε.1
  · intro hbdd
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    obtain ⟨M, hM⟩ := hbdd
    have hlim := tendsto_norm_tikhonovPoint_atTop_of_empty hφ hconv hlsc hnot
    have hev : ∀ᶠ ε in 𝓝[>] 0, M + 1 ≤ ‖tikhonovPoint φ ε‖ :=
      hlim.eventually (eventually_ge_atTop (M + 1))
    have hev_ioc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨ε, hε_ioc, hε_ge⟩ := (hev_ioc.and hev).exists
    have hle : ‖tikhonovPoint φ ε‖ ≤ M := hM (mem_image_of_mem _ hε_ioc)
    linarith

end StrongConvergence

/-! ### Tikhonov value differentiability and curve derivative inequalities -/

section TikhonovDifferentiability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- The Tikhonov value function `ε ↦ tikhonovValue φ ε` is concave on `Set.Ioi 0`. -/
theorem concaveOn_tikhonovValue (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    ConcaveOn ℝ (Set.Ioi 0) (tikhonovValue φ) := by
  refine ⟨convex_Ioi 0, fun ε₁ (hε₁ : 0 < ε₁) ε₂ (hε₂ : 0 < ε₂) a b ha hb hab ↦ ?_⟩
  have hε_pos : 0 < a • ε₁ + b • ε₂ := by
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      rw [hab, zero_mul, one_mul, zero_add]
      exact hε₂
    · have hb_nonneg : 0 ≤ b * ε₂ := mul_nonneg hb (le_of_lt hε₂)
      linarith [mul_pos ha_pos hε₁]
  set ε := a • ε₁ + b • ε₂
  have hx_top : φ (tikhonovPoint φ ε) ≠ ⊤ := apply_tikhonovPoint_ne_top hφ hconv hlsc hε_pos
  have h1 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₁ hx_top
  have h2 := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε₂ hx_top
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε_pos]
  simp only [smul_eq_mul] at ε ⊢
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hsum_φ : a * (φ (tikhonovPoint φ ε)).toReal + b * (φ (tikhonovPoint φ ε)).toReal =
      (φ (tikhonovPoint φ ε)).toReal := by
    linear_combination (φ (tikhonovPoint φ ε)).toReal * hab
  have hsum_ε : a * (ε₁ / 2 * ‖tikhonovPoint φ ε‖ ^ 2) +
      b * (ε₂ / 2 * ‖tikhonovPoint φ ε‖ ^ 2) = ε / 2 * ‖tikhonovPoint φ ε‖ ^ 2 := by
    dsimp [ε]; ring
  linarith

/-- **Exact differentiability of the Tikhonov value**: for every `0 < ε`, `tikhonovValue φ` has
derivative `(1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2` at `ε`. -/
theorem hasDerivAt_tikhonovValue (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (tikhonovValue φ) ((1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2) ε := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro δ hδ
  have hcont : ContinuousAt (fun η ↦ (1 / 2 : ℝ) * ‖tikhonovPoint φ η‖ ^ 2) ε :=
    continuousAt_const.mul ((continuousAt_tikhonovPoint hφ hconv hlsc hε).norm.pow 2)
  have hball : ∀ᶠ η in 𝓝 ε,
      |(1 / 2 : ℝ) * ‖tikhonovPoint φ η‖ ^ 2 - (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2| < δ := by
    simpa only [Real.dist_eq] using hcont.eventually (Metric.ball_mem_nhds _ hδ)
  have hpos : ∀ᶠ η in 𝓝[≠] ε, 0 < η :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hε)
  filter_upwards [nhdsWithin_le_nhds hball, hpos, self_mem_nhdsWithin] with η hη_ball hη_pos hη_ne
  have hη_sub : η - ε ≠ 0 := sub_ne_zero.2 hη_ne
  have hupper : tikhonovValue φ η - tikhonovValue φ ε ≤
      (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2 * (η - ε) := by
    have h := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hη_pos
      (apply_tikhonovPoint_ne_top hφ hconv hlsc hε)
    rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hε] at ⊢
    linarith
  have hlower : (1 / 2 : ℝ) * ‖tikhonovPoint φ η‖ ^ 2 * (η - ε) ≤
      tikhonovValue φ η - tikhonovValue φ ε := by
    have h := tikhonovValue_le_toReal_add_half_mul_norm_sq hφ hconv hlsc hε
      (apply_tikhonovPoint_ne_top hφ hconv hlsc hη_pos)
    rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hφ hconv hlsc hη_pos] at ⊢
    linarith
  have hslope_bound : |slope (tikhonovValue φ) ε η - (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2| ≤
      |(1 / 2 : ℝ) * ‖tikhonovPoint φ η‖ ^ 2 - (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2| := by
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hη_ne with hlt | hgt
    · have hneg : η - ε < 0 := sub_neg.2 hlt
      have hs1 : (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2 ≤
          (tikhonovValue φ η - tikhonovValue φ ε) / (η - ε) :=
        (le_div_iff_of_neg hneg).2 hupper
      have hs2 : (tikhonovValue φ η - tikhonovValue φ ε) / (η - ε) ≤
          (1 / 2 : ℝ) * ‖tikhonovPoint φ η‖ ^ 2 :=
        (div_le_iff_of_neg hneg).2 hlower
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hpos' : 0 < η - ε := sub_pos.2 hgt
      have hs1 : (1 / 2 : ℝ) * ‖tikhonovPoint φ η‖ ^ 2 ≤
          (tikhonovValue φ η - tikhonovValue φ ε) / (η - ε) :=
        (le_div_iff₀ hpos').2 hlower
      have hs2 : (tikhonovValue φ η - tikhonovValue φ ε) / (η - ε) ≤
          (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2 :=
        (div_le_iff₀ hpos').2 hupper
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  rw [Real.dist_eq]
  exact hslope_bound.trans_lt hη_ball

/-- Derivative formula `deriv (tikhonovValue φ) ε = (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2` for
`0 < ε`. -/
theorem deriv_tikhonovValue (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ} (hε : 0 < ε) :
    deriv (tikhonovValue φ) ε = (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2 :=
  (hasDerivAt_tikhonovValue hφ hconv hlsc hε).deriv

/-- `ε ↦ tikhonovValue φ ε` is continuously differentiable (`C^1`) on `Set.Ioi 0`. -/
theorem contDiffOn_one_tikhonovValue (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    ContDiffOn ℝ 1 (tikhonovValue φ) (Set.Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · exact (hasDerivAt_tikhonovValue hφ hconv hlsc hε).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fun ε : ℝ ↦ (1 / 2 : ℝ) * ‖tikhonovPoint φ ε‖ ^ 2) (Set.Ioi 0) :=
    continuousOn_const.mul ((continuousOn_tikhonovPoint hφ hconv hlsc).norm.pow 2)
  refine hcont.congr fun ε hε ↦ ?_
  rw [derivWithin_of_isOpen isOpen_Ioi hε, deriv_tikhonovValue hφ hconv hlsc hε]

/-- Chain rule within `s` for `r ↦ tikhonovValue φ (ε r)` when `0 < ε t`. -/
theorem hasDerivWithinAt_tikhonovValue_comp (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ → ℝ} {ε' : ℝ} {s : Set ℝ} {t : ℝ} (hε : HasDerivWithinAt ε ε' s t) (hpos : 0 < ε t) :
    HasDerivWithinAt (fun r ↦ tikhonovValue φ (ε r))
      ((1 / 2 : ℝ) * ε' * ‖tikhonovPoint φ (ε t)‖ ^ 2) s t := by
  have h := (hasDerivAt_tikhonovValue hφ hconv hlsc hpos).comp_hasDerivWithinAt t hε
  rwa [mul_right_comm] at h

/-- Chain rule for `r ↦ tikhonovValue φ (ε r)` when `0 < ε t`. -/
theorem hasDerivAt_tikhonovValue_comp (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ → ℝ} {ε' t : ℝ} (hε : HasDerivAt ε ε' t) (hpos : 0 < ε t) :
    HasDerivAt (fun r ↦ tikhonovValue φ (ε r))
      ((1 / 2 : ℝ) * ε' * ‖tikhonovPoint φ (ε t)‖ ^ 2) t := by
  have h := (hasDerivAt_tikhonovValue hφ hconv hlsc hpos).comp t hε
  rwa [mul_right_comm] at h

/-- **Differential inequality along reparametrized Tikhonov curves**: if `t` is an accumulation
point of `s` (`AccPt t (𝓟 s)`), `ε` has derivative `ε'` within `s` at `t` with `0 < ε t`, and
`r ↦ tikhonovPoint φ (ε r)` has derivative `w` within `s` at `t`, then
`ε t * ‖w‖ ^ 2 ≤ -ε' * ⟪tikhonovPoint φ (ε t), w⟫`.
(The `AccPt` hypothesis prevents vacuous derivatives at isolated points of `s`.) -/
theorem norm_deriv_tikhonovPoint_comp_sq_le_inner (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ → ℝ} {ε' : ℝ} {w : H} {s : Set ℝ} {t : ℝ} (hacc : AccPt t (𝓟 s))
    (hε : HasDerivWithinAt ε ε' s t) (hpos : 0 < ε t)
    (hx : HasDerivWithinAt (fun r ↦ tikhonovPoint φ (ε r)) w s t) :
    ε t * ‖w‖ ^ 2 ≤ -ε' * ⟪tikhonovPoint φ (ε t), w⟫ := by
  have hnebot : (𝓝[s \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
  have hε_slope : Tendsto (slope ε t) (𝓝[s \ {t}] t) (𝓝 ε') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hε
  have hx_slope : Tendsto (slope (fun r ↦ tikhonovPoint φ (ε r)) t) (𝓝[s \ {t}] t) (𝓝 w) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hx
  have hx_cont : Tendsto (fun r ↦ tikhonovPoint φ (ε r)) (𝓝[s \ {t}] t)
      (𝓝 (tikhonovPoint φ (ε t))) :=
    hx.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  have hε_pos_ev : ∀ᶠ r in 𝓝[s \ {t}] t, 0 < ε r :=
    (hε.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset))
      (Ioi_mem_nhds hpos)
  have hev : ∀ᶠ r in 𝓝[s \ {t}] t,
      ε t * ‖slope (fun u ↦ tikhonovPoint φ (ε u)) t r‖ ^ 2 ≤
        -(slope ε t r) * ⟪tikhonovPoint φ (ε r), slope (fun u ↦ tikhonovPoint φ (ε u)) t r⟫ := by
    filter_upwards [hε_pos_ev, self_mem_nhdsWithin] with r hr_pos hr_mem
    have hrt : r - t ≠ 0 := sub_ne_zero.2 hr_mem.2
    have hmono := mul_norm_tikhonovPoint_sub_sq_le_inner hφ hconv hlsc hpos hr_pos
    have hsq_eq : ‖slope (fun u ↦ tikhonovPoint φ (ε u)) t r‖ ^ 2 =
        ((r - t)⁻¹) ^ 2 * ‖tikhonovPoint φ (ε r) - tikhonovPoint φ (ε t)‖ ^ 2 := by
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hinner_eq : -(slope ε t r) *
          ⟪tikhonovPoint φ (ε r), slope (fun u ↦ tikhonovPoint φ (ε u)) t r⟫ =
        ((r - t)⁻¹) ^ 2 * ((ε t - ε r) *
          ⟪tikhonovPoint φ (ε r), tikhonovPoint φ (ε r) - tikhonovPoint φ (ε t)⟫) := by
      rw [slope_def_field, slope_def_module, real_inner_smul_right, div_eq_inv_mul]
      ring
    rw [hsq_eq, hinner_eq, ← mul_assoc, mul_comm (ε t) (((r - t)⁻¹) ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
  have hlhs_lim : Tendsto (fun r ↦ ε t * ‖slope (fun u ↦ tikhonovPoint φ (ε u)) t r‖ ^ 2)
      (𝓝[s \ {t}] t) (𝓝 (ε t * ‖w‖ ^ 2)) :=
    tendsto_const_nhds.mul (hx_slope.norm.pow 2)
  have hrhs_lim : Tendsto
      (fun r ↦ -(slope ε t r) * ⟪tikhonovPoint φ (ε r), slope (fun u ↦ tikhonovPoint φ (ε u)) t r⟫)
      (𝓝[s \ {t}] t) (𝓝 (-ε' * ⟪tikhonovPoint φ (ε t), w⟫)) :=
    (hε_slope.neg).mul (hx_cont.inner hx_slope)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev

/-- **Derivative norm bound along reparametrized Tikhonov curves**: under the hypotheses of
`norm_deriv_tikhonovPoint_comp_sq_le_inner`, `‖w‖ ≤ |ε'| / ε t * ‖tikhonovPoint φ (ε t)‖`. -/
theorem norm_deriv_tikhonovPoint_comp_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ → ℝ} {ε' : ℝ} {w : H} {s : Set ℝ} {t : ℝ} (hacc : AccPt t (𝓟 s))
    (hε : HasDerivWithinAt ε ε' s t) (hpos : 0 < ε t)
    (hx : HasDerivWithinAt (fun r ↦ tikhonovPoint φ (ε r)) w s t) :
    ‖w‖ ≤ |ε'| / ε t * ‖tikhonovPoint φ (ε t)‖ := by
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hineq := norm_deriv_tikhonovPoint_comp_sq_le_inner hφ hconv hlsc hacc hε hpos hx
  have hcs : |⟪tikhonovPoint φ (ε t), w⟫| ≤ ‖tikhonovPoint φ (ε t)‖ * ‖w‖ :=
    abs_real_inner_le_norm _ _
  have hbound : -ε' * ⟪tikhonovPoint φ (ε t), w⟫ ≤ |ε'| * (‖tikhonovPoint φ (ε t)‖ * ‖w‖) := by
    calc -ε' * ⟪tikhonovPoint φ (ε t), w⟫
        ≤ |-ε' * ⟪tikhonovPoint φ (ε t), w⟫| := le_abs_self _
      _ = |ε'| * |⟪tikhonovPoint φ (ε t), w⟫| := by rw [abs_mul, abs_neg]
      _ ≤ |ε'| * (‖tikhonovPoint φ (ε t)‖ * ‖w‖) := by gcongr
  have hsq : ε t * ‖w‖ * ‖w‖ ≤ |ε'| * ‖tikhonovPoint φ (ε t)‖ * ‖w‖ := by
    have := hineq.trans hbound
    linarith [show ‖w‖ ^ 2 = ‖w‖ * ‖w‖ by ring]
  have hmul : ε t * ‖w‖ ≤ |ε'| * ‖tikhonovPoint φ (ε t)‖ :=
    le_of_mul_le_mul_right hsq hw_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- **Differential inequality along the Tikhonov curve**: if `ε` is an accumulation point of `s`
(`AccPt ε (𝓟 s)`), `0 < ε`, and `HasDerivWithinAt (tikhonovPoint φ) v s ε`, then
`ε * ‖v‖ ^ 2 ≤ -⟪tikhonovPoint φ ε, v⟫`. -/
theorem norm_deriv_tikhonovPoint_sq_le_inner (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {v : H} {s : Set ℝ} {ε : ℝ} (hacc : AccPt ε (𝓟 s)) (hε : 0 < ε)
    (hx : HasDerivWithinAt (tikhonovPoint φ) v s ε) :
    ε * ‖v‖ ^ 2 ≤ -⟪tikhonovPoint φ ε, v⟫ := by
  change HasDerivWithinAt (fun r ↦ tikhonovPoint φ (id r)) v s ε at hx
  simpa only [id_eq, neg_one_mul, one_mul] using
    norm_deriv_tikhonovPoint_comp_sq_le_inner hφ hconv hlsc hacc (hasDerivWithinAt_id ε s) hε hx

/-- **Derivative norm bound along the Tikhonov curve**: under the hypotheses of
`norm_deriv_tikhonovPoint_sq_le_inner`, `‖v‖ ≤ ε⁻¹ * ‖tikhonovPoint φ ε‖`. -/
theorem norm_deriv_tikhonovPoint_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {v : H} {s : Set ℝ} {ε : ℝ} (hacc : AccPt ε (𝓟 s)) (hε : 0 < ε)
    (hx : HasDerivWithinAt (tikhonovPoint φ) v s ε) :
    ‖v‖ ≤ ε⁻¹ * ‖tikhonovPoint φ ε‖ := by
  change HasDerivWithinAt (fun r ↦ tikhonovPoint φ (id r)) v s ε at hx
  simpa only [id_eq, abs_one, one_div] using
    norm_deriv_tikhonovPoint_comp_le hφ hconv hlsc hacc (hasDerivWithinAt_id ε s) hε hx

/-- Unconstrained `HasDerivAt` version of `ConvexTikhonov.norm_deriv_tikhonovPoint_sq_le_inner`. -/
theorem norm_deriv_tikhonovPoint_sq_le_inner_of_hasDerivAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {v : H} {ε : ℝ} (hε : 0 < ε) (hx : HasDerivAt (tikhonovPoint φ) v ε) :
    ε * ‖v‖ ^ 2 ≤ -⟪tikhonovPoint φ ε, v⟫ :=
  norm_deriv_tikhonovPoint_sq_le_inner hφ hconv hlsc
    (PerfectSpace.univ_preperfect ε (mem_univ ε)) hε hx.hasDerivWithinAt

/-- Unconstrained `HasDerivAt` version of `ConvexTikhonov.norm_deriv_tikhonovPoint_le`. -/
theorem norm_deriv_tikhonovPoint_le_of_hasDerivAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {v : H} {ε : ℝ} (hε : 0 < ε) (hx : HasDerivAt (tikhonovPoint φ) v ε) :
    ‖v‖ ≤ ε⁻¹ * ‖tikhonovPoint φ ε‖ :=
  norm_deriv_tikhonovPoint_le hφ hconv hlsc
    (PerfectSpace.univ_preperfect ε (mem_univ ε)) hε hx.hasDerivWithinAt

/-- Unconstrained `HasDerivAt` version of
`ConvexTikhonov.norm_deriv_tikhonovPoint_comp_sq_le_inner`. -/
theorem norm_deriv_tikhonovPoint_comp_sq_le_inner_of_hasDerivAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ → ℝ} {ε' t : ℝ} {w : H} (hε : HasDerivAt ε ε' t) (hpos : 0 < ε t)
    (hx : HasDerivAt (fun r ↦ tikhonovPoint φ (ε r)) w t) :
    ε t * ‖w‖ ^ 2 ≤ -ε' * ⟪tikhonovPoint φ (ε t), w⟫ :=
  norm_deriv_tikhonovPoint_comp_sq_le_inner hφ hconv hlsc
    (PerfectSpace.univ_preperfect t (mem_univ t)) hε.hasDerivWithinAt hpos hx.hasDerivWithinAt

/-- Unconstrained `HasDerivAt` version of `ConvexTikhonov.norm_deriv_tikhonovPoint_comp_le`. -/
theorem norm_deriv_tikhonovPoint_comp_le_of_hasDerivAt (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {ε : ℝ → ℝ} {ε' t : ℝ} {w : H} (hε : HasDerivAt ε ε' t) (hpos : 0 < ε t)
    (hx : HasDerivAt (fun r ↦ tikhonovPoint φ (ε r)) w t) :
    ‖w‖ ≤ |ε'| / ε t * ‖tikhonovPoint φ (ε t)‖ :=
  norm_deriv_tikhonovPoint_comp_le hφ hconv hlsc
    (PerfectSpace.univ_preperfect t (mem_univ t)) hε.hasDerivWithinAt hpos hx.hasDerivWithinAt

end TikhonovDifferentiability

/-! ### Convergence and sharpness witnesses -/

section ConvergenceWitnesses

/-- **Strong convergence on the Hilbert quadratic witness**: for any `x₀` in a real Hilbert space
`H`, `tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε → x₀` as `ε → 0⁺`. -/
theorem tendsto_tikhonovPoint_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x₀ : H) :
    Tendsto (fun ε ↦ tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε)
      (𝓝[>] 0) (𝓝 x₀) := by
  have heq : EqOn (fun ε ↦ tikhonovPoint (fun x ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ε)
      (fun ε ↦ (1 + ε)⁻¹ • x₀) (Set.Ioi 0) :=
    fun ε hε ↦ tikhonovPoint_half_norm_sub_sq x₀ hε
  refine Tendsto.congr' (EventuallyEq.symm (eventually_mem_nhdsWithin.mono fun ε hε ↦ heq hε)) ?_
  have hinv : Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹) (𝓝[>] 0) (𝓝 (1 + 0)⁻¹) :=
    ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).continuousWithinAt
  simpa only [add_zero, inv_one, one_smul] using hinv.smul_const x₀

/-- **Strong convergence on the 2D non-unique minimizer witness**: on `EuclideanSpace ℝ (Fin 2)`,
the Tikhonov curve of `f(x) = (x 0 + x 1 - 1) ^ 2 / 2` converges strongly as `ε → 0⁺` to the
minimum-norm minimizer `(1 / 2, 1 / 2)` (rather than `(1, 0)`). -/
theorem tendsto_tikhonovPoint_twoDimSumSubOneSq :
    Tendsto (fun ε ↦ tikhonovPoint
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) ε)
      (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![1 / 2, 1 / 2])) := by
  have heq : EqOn
      (fun ε ↦ tikhonovPoint
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0 + x 1 - 1) ^ 2 / 2 : ℝ) : EReal)) ε)
      (fun ε ↦ (2 + ε)⁻¹ • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))) (Set.Ioi 0) := by
    intro ε hε
    dsimp only
    rw [tikhonovPoint_twoDimSumSubOneSq hε]
    ext i
    fin_cases i <;> simp
  refine Tendsto.congr' (EventuallyEq.symm (eventually_mem_nhdsWithin.mono fun ε hε ↦ heq hε)) ?_
  have hinv : Tendsto (fun ε : ℝ ↦ (2 + ε)⁻¹) (𝓝[>] 0) (𝓝 (2 + 0)⁻¹) :=
    ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).continuousWithinAt
  have hlim := hinv.smul_const (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))
  convert hlim using 2
  ext i
  fin_cases i <;> norm_num

private lemma isProper_and_epigraph_abs_sub_one :
    IsProper (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ∧
      Convex ℝ {p : ℝ × ℝ | ((|p.1 - 1| : ℝ) : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) := by
  have hcont : Continuous (fun x : ℝ ↦ |x - 1|) :=
    continuous_abs.comp (continuous_id.sub continuous_const)
  refine ⟨isProper_coe _, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hid : a * p₁.1 + b * p₂.1 - 1 = a * (p₁.1 - 1) + b * (p₂.1 - 1) := by
    calc a * p₁.1 + b * p₂.1 - 1
        = a * p₁.1 + b * p₂.1 - (a + b) := by rw [hab]
      _ = a * (p₁.1 - 1) + b * (p₂.1 - 1) := by ring
  rw [hid]
  have htri := abs_add_le (a * (p₁.1 - 1)) (b * (p₂.1 - 1))
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  nlinarith

/-- **Nonsmooth corner witness (Tikhonov point formula)**: for `φ(x) = |x - 1|` on `ℝ` and
`0 < ε`, `tikhonovPoint (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε = min 1 ε⁻¹`. -/
theorem tikhonovPoint_abs_sub_one {ε : ℝ} (hε : 0 < ε) :
    tikhonovPoint (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε = min 1 ε⁻¹ := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_abs_sub_one
  symm
  refine (eq_tikhonovPoint_iff_neg_smul_mem_subdifferential hprop hconv hlsc hε).2 ?_
  rw [mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rcases le_or_gt 1 ε⁻¹ with hle | hlt
  · rw [min_eq_left hle]
    have hε1 : ε ≤ 1 := by
      have := inv_anti₀ zero_lt_one hle
      simpa using this
    have hsub : |1 - 1| + -(ε * 1) * (z - 1) = -ε * (z - 1) := by simp
    rw [hsub]
    have habs : |ε * (z - 1)| ≤ |z - 1| := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_left (abs_nonneg _) hε1
    linarith [neg_abs_le (ε * (z - 1))]
  · rw [min_eq_right hlt.le]
    have hmul : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have habs : |ε⁻¹ - 1| = 1 - ε⁻¹ := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    have hlin : 1 - ε⁻¹ + -(ε * ε⁻¹) * (z - ε⁻¹) = 1 - z := by
      rw [hmul]
      ring
    rw [hlin]
    linarith [neg_le_abs (z - 1)]

/-- **Nonsmooth corner witness (kink at `ε = 1`)**: `tikhonovPoint` for `φ(x) = |x - 1|` on `ℝ`
fails to be differentiable at `ε = 1`. -/
theorem not_differentiableAt_tikhonovPoint_abs_sub_one :
    ¬ DifferentiableAt ℝ (tikhonovPoint (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal))) 1 := by
  intro hdiff
  set f : ℝ → ℝ := tikhonovPoint (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal))
  have hf1 : f 1 = 1 := by
    rw [show f 1 = min 1 (1 : ℝ)⁻¹ from tikhonovPoint_abs_sub_one zero_lt_one]
    norm_num
  have hleft : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 (deriv f 1)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.1 hdiff.hasDerivAt).1
  have hright : Tendsto (slope f 1) (𝓝[>] 1) (𝓝 (deriv f 1)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.1 hdiff.hasDerivAt).2
  have hslope_left : slope f 1 =ᶠ[𝓝[<] 1] fun _ ↦ (0 : ℝ) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 :=
      Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with ε hε
    have hε1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).2 hε.2.le
    have hfε : f ε = 1 := by
      simpa only [f, min_eq_left hε1] using tikhonovPoint_abs_sub_one hε.1
    rw [slope_def_field, hfε, hf1, sub_self, zero_div]
  have hslope_right : slope f 1 =ᶠ[𝓝[>] 1] fun ε ↦ -ε⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := zero_lt_one.trans hε
    have hε1 : ε⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hε)
    have hfε : f ε = ε⁻¹ := by
      simpa only [f, min_eq_right hε1] using tikhonovPoint_abs_sub_one hε_pos
    have hne : ε - 1 ≠ 0 := sub_ne_zero.2 hε.ne'
    rw [slope_def_field, hfε, hf1]
    field_simp [hε_pos.ne', hne]
    ring
  have hd0 : deriv f 1 = 0 :=
    tendsto_nhds_unique hleft (tendsto_const_nhds.congr' hslope_left.symm)
  have hd1 : deriv f 1 = -1 := by
    have hlim : Tendsto (fun ε : ℝ ↦ -ε⁻¹) (𝓝[>] 1) (𝓝 (-(1 : ℝ)⁻¹)) :=
      ((continuousAt_inv₀ one_ne_zero).neg).continuousWithinAt
    rw [inv_one] at hlim
    exact tendsto_nhds_unique hright (hlim.congr' hslope_right.symm)
  linarith

/-- Left branch of `tikhonovValue` for `φ(x) = |x - 1|` on `ℝ`: for `0 < ε ≤ 1`,
`tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε = ε / 2`. -/
theorem tikhonovValue_abs_sub_one_of_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε = ε / 2 := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_abs_sub_one
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hprop hconv hlsc hε0,
    tikhonovPoint_abs_sub_one hε0, min_eq_left ((one_le_inv₀ hε0).2 hε1), EReal.toReal_coe]
  simp

/-- Right branch of `tikhonovValue` for `φ(x) = |x - 1|` on `ℝ`: for `1 ≤ ε`,
`tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε = 1 - (2 * ε)⁻¹`. -/
theorem tikhonovValue_abs_sub_one_of_one_le {ε : ℝ} (hε1 : 1 ≤ ε) :
    tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε = 1 - (2 * ε)⁻¹ := by
  have hε0 : 0 < ε := zero_lt_one.trans_le hε1
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_abs_sub_one
  rw [tikhonovValue_eq_toReal_add_half_mul_norm_sq hprop hconv hlsc hε0,
    tikhonovPoint_abs_sub_one hε0, min_eq_right (inv_le_one_of_one_le₀ hε1), EReal.toReal_coe,
    Real.norm_eq_abs, sq_abs, abs_of_nonpos (by linarith [inv_le_one_of_one_le₀ hε1])]
  field_simp [hε0.ne']
  ring

/-- **Nonsmooth corner witness (exact Tikhonov value formula)**: for `φ(x) = |x - 1|` on `ℝ` and
`0 < ε`, `tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε` equals `ε / 2` when `ε ≤ 1` and
`1 - (2 * ε)⁻¹` when `1 < ε`. -/
theorem tikhonovValue_abs_sub_one {ε : ℝ} (hε : 0 < ε) :
    tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) ε =
      if ε ≤ 1 then ε / 2 else 1 - (2 * ε)⁻¹ := by
  by_cases hε1 : ε ≤ 1
  · simp [hε1, tikhonovValue_abs_sub_one_of_le_one hε hε1]
  · push Not at hε1
    simp [hε1.not_ge, tikhonovValue_abs_sub_one_of_one_le hε1.le]

/-- At the corner `ε = 1`, `tikhonovValue` for `φ(x) = |x - 1|` on `ℝ` remains differentiable with
derivative `1 / 2`. -/
theorem hasDerivAt_tikhonovValue_abs_sub_one_one :
    HasDerivAt (tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal))) (1 / 2) 1 := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_abs_sub_one
  have h := hasDerivAt_tikhonovValue hprop hconv hlsc (ε := 1) zero_lt_one
  rw [tikhonovPoint_abs_sub_one zero_lt_one] at h
  simpa using h

/-- For `φ(x) = |x - 1|` on `ℝ`, `tikhonovValue` is `C^1` everywhere on `Set.Ioi 0`, even across
the kink `ε = 1` of `tikhonovPoint`. -/
theorem contDiffOn_one_tikhonovValue_abs_sub_one :
    ContDiffOn ℝ 1 (tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal))) (Set.Ioi 0) := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_abs_sub_one
  exact contDiffOn_one_tikhonovValue hprop hconv hlsc

/-- Separation at `ε = 1 / 2` showing `tikhonovValue` for `φ(x) = |x - 1|` takes the upper
piecewise branch `1 / 4` rather than `min (1 / 4) (1 - 1) = 0`. -/
theorem tikhonovValue_abs_sub_one_ne_min_at_half :
    tikhonovValue (fun x : ℝ ↦ ((|x - 1| : ℝ) : EReal)) (1 / 2) = 1 / 4 ∧
      min ((1 / 2 : ℝ) / 2) (1 - (2 * (1 / 2 : ℝ))⁻¹) = 0 ∧
      (1 / 4 : ℝ) ≠ 0 := by
  rw [tikhonovValue_abs_sub_one_of_le_one (by norm_num) (by norm_num)]
  norm_num

/-- **Empty-argmin blow-up witness (empty minimizer set)**: `ψ(x) = x` on `ℝ` has
`argminSet = ∅`. -/
theorem argminSet_id_real : argminSet (fun x : ℝ ↦ (x : EReal)) = ∅ := by
  ext x
  simp only [mem_argminSet_iff, EReal.coe_le_coe_iff, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨x - 1, by linarith⟩

private lemma isProper_and_epigraph_id_real :
    IsProper (fun x : ℝ ↦ (x : EReal)) ∧
      Convex ℝ {p : ℝ × ℝ | (p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x : ℝ ↦ (x : EReal)) := by
  refine ⟨isProper_coe _, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    (continuous_coe_real_ereal.comp continuous_id).lowerSemicontinuous⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  nlinarith

/-- **Empty-argmin blow-up witness (exact Tikhonov point)**: for `ψ(x) = x` on `ℝ` and `0 < ε`,
`tikhonovPoint (fun x : ℝ ↦ (x : EReal)) ε = -ε⁻¹`. -/
theorem tikhonovPoint_id_real {ε : ℝ} (hε : 0 < ε) :
    tikhonovPoint (fun x : ℝ ↦ (x : EReal)) ε = -ε⁻¹ := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_id_real
  symm
  refine (eq_tikhonovPoint_iff_neg_smul_mem_subdifferential hprop hconv hlsc hε).2 ?_
  rw [mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_neg, neg_neg,
    mul_inv_cancel₀ hε.ne']
  linarith

/-- **Empty-argmin blow-up witness (`‖x_ε‖ → +∞`)**: for `ψ(x) = x` on `ℝ`,
`‖tikhonovPoint (fun x : ℝ ↦ (x : EReal)) ε‖ → +∞` as `ε → 0⁺`. -/
theorem tendsto_norm_tikhonovPoint_id_real :
    Tendsto (fun ε : ℝ ↦ ‖tikhonovPoint (fun x : ℝ ↦ (x : EReal)) ε‖) (𝓝[>] 0) atTop := by
  obtain ⟨hprop, hconv, hlsc⟩ := isProper_and_epigraph_id_real
  exact tendsto_norm_tikhonovPoint_atTop_of_empty hprop hconv hlsc argminSet_id_real

end ConvergenceWitnesses

end ConvexTikhonov

end
