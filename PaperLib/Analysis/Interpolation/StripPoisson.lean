module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import Mathlib.Analysis.Complex.RemovableSingularity
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Symmetry
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Density
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Bochner
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.FiniteSum
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.KMethod
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Map
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.PiLp
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Swap
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SimpleCore

/-!
# Strip Poisson Kernel and Complex-to-Real Comparison Embeddings

For Calderón's complex interpolation space `[X₀, X₁]_θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace`) and Peetre's real `K`-method space `(X₀, X₁)_{θ, q}`
(`TauCeti.CompatibleCouple.KMethodSpace`), this module proves the Poisson integral representation on
the unit vertical strip `0 ≤ Re z ≤ 1` and the Calderón–Lions complex-to-real comparison bounds:
positivity, symmetries, exponential decay, integrability, and boundary mass identities of `P₀, P₁`;
the vector-valued strip Poisson integral formula; multiplicative and `J`-functional intersection
bounds; and the contractive injective embedding `[X₀, X₁]_θ →L[ℂ] (X₀, X₁)_{θ, ∞}`.

## Main declarations

- `Complex.stripPoissonKernel₀`, `Complex.stripPoissonKernel₁`, `Complex.stripPoissonKernel₀_def`,
  `Complex.stripPoissonKernel₁_def`, `Complex.stripPoissonKernel₀_pos`,
  `Complex.stripPoissonKernel₁_pos`, `Complex.stripPoissonKernel₀_le_inv_sin_mul_exp`,
  `Complex.stripPoissonKernel₀_le_inv_one_sub_cos_mul_exp`,
  `Complex.stripPoissonKernel₀_le_two_mul_inv_one_sub_cos_mul_exp`,
  `Complex.stripPoissonKernel₁_le_inv_sin_mul_exp`,
  `Complex.stripPoissonKernel₁_le_inv_one_add_cos_mul_exp`,
  `Complex.stripPoissonKernel₁_le_two_mul_inv_one_add_cos_mul_exp`,
  `Complex.integrable_stripPoissonKernel₀`, `Complex.integrable_stripPoissonKernel₁`,
  `Complex.integral_stripPoissonKernel₀`, `Complex.integral_stripPoissonKernel₁`,
  `Complex.integral_stripPoissonKernel₀_add_stripPoissonKernel₁`,
  `Complex.integrable_stripPoissonKernel₀_smul`, `Complex.integrable_stripPoissonKernel₁_smul`,
  `Complex.strip_poisson_integral_eq`
- `ComplexMethodSpace.norm_ofInter_le_rpow_neg_mul_max`,
  `IsStripFunction.rpow_neg_mul_kFunctional_le`, `IsStripFunction.rpow_neg_mul_kFunctional_le_norm`,
  `ComplexMethodSpace.kMethodENorm_top_toSum_le`, `ComplexMethodSpace.toSum_mem_kMethod_top`,
  `ComplexMethodSpace.toKMethodSpaceTop`, `CompatibleCouple.exists_ne_zero_toKMethodSpaceTop_refl`
-/

@[expose] public noncomputable section

open Complex.HadamardThreeLines Filter intervalIntegral MeasureTheory Set
open scoped ENNReal Interval Real Topology ZeroAtInfty

namespace Complex

/-! ### 1. Poisson Kernels of the Unit Vertical Strip -/

/-- Left boundary Poisson kernel `P₀(x, τ)` of `0 ≤ Re z ≤ 1`. -/
def stripPoissonKernel₀ (x τ : ℝ) : ℝ :=
  Real.sin (Real.pi * x) / (2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x)))

/-- Right boundary Poisson kernel `P₁(x, τ)` of `0 ≤ Re z ≤ 1`. -/
def stripPoissonKernel₁ (x τ : ℝ) : ℝ :=
  Real.sin (Real.pi * x) / (2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * x)))

/-- Explicit formula for `Complex.stripPoissonKernel₀`. -/
theorem stripPoissonKernel₀_def (x τ : ℝ) : stripPoissonKernel₀ x τ =
    Real.sin (Real.pi * x) / (2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x))) := rfl

/-- Explicit formula for `Complex.stripPoissonKernel₁`. -/
theorem stripPoissonKernel₁_def (x τ : ℝ) : stripPoissonKernel₁ x τ =
    Real.sin (Real.pi * x) / (2 * (Real.cosh (Real.pi * τ) + Real.cos (Real.pi * x))) := rfl

/-- Evenness of `Complex.stripPoissonKernel₀` in the vertical variable `τ`. -/
@[simp, grind =] theorem stripPoissonKernel₀_neg (x τ : ℝ) :
    stripPoissonKernel₀ x (-τ) = stripPoissonKernel₀ x τ := by
  rw [stripPoissonKernel₀_def, stripPoissonKernel₀_def, mul_neg, Real.cosh_neg]

/-- Evenness of `Complex.stripPoissonKernel₁` in the vertical variable `τ`. -/
@[simp, grind =] theorem stripPoissonKernel₁_neg (x τ : ℝ) :
    stripPoissonKernel₁ x (-τ) = stripPoissonKernel₁ x τ := by
  rw [stripPoissonKernel₁_def, stripPoissonKernel₁_def, mul_neg, Real.cosh_neg]

/-- Horizontal reflection symmetry relating `stripPoissonKernel₁` and `stripPoissonKernel₀`. -/
theorem stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub (x τ : ℝ) :
    stripPoissonKernel₁ x τ = stripPoissonKernel₀ (1 - x) τ := by
  rw [stripPoissonKernel₁_def, stripPoissonKernel₀_def, show Real.pi * (1 - x) =
    Real.pi - Real.pi * x by ring, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add]

private lemma one_sub_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 - x ∈ Ioo 0 1 :=
  ⟨sub_pos.2 hx.2, sub_lt_self 1 hx.1⟩

private lemma two_mul_cosh_pi_mul (τ : ℝ) :
    2 * Real.cosh (Real.pi * τ) = Real.exp (Real.pi * |τ|) + Real.exp (-(Real.pi * |τ|)) := by
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ, Real.cosh_eq]; ring
  · rw [abs_of_nonpos hτ, mul_neg, neg_neg, Real.cosh_eq]; ring

private lemma one_le_cosh_real (y : ℝ) : 1 ≤ Real.cosh y := by
  rw [Real.cosh_eq]; have hexp := Real.exp_pos y
  have hp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_nonneg (sq_nonneg (Real.exp y - 1)) (inv_pos.2 hexp).le, mul_inv_cancel₀ hexp.ne']

private lemma cos_pi_mul_lt_one {x : ℝ} (hx : x ∈ Ioo 0 1) : Real.cos (Real.pi * x) < 1 :=
  Real.cos_zero ▸ Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
    ⟨(mul_pos Real.pi_pos hx.1).le, by nlinarith [Real.pi_pos, hx.2]⟩ (mul_pos Real.pi_pos hx.1)

private lemma sin_pi_mul_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])

private lemma stripPoissonKernel₀_denom_pos {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) :
    0 < 2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x)) :=
  mul_pos two_pos (sub_pos.2 ((cos_pi_mul_lt_one hx).trans_le (one_le_cosh_real _)))

/-- For `x ∈ (0, 1)`, the left strip Poisson kernel `P₀(x, τ)` is strictly positive for all `τ`. -/
theorem stripPoissonKernel₀_pos {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) :
    0 < stripPoissonKernel₀ x τ := div_pos (sin_pi_mul_pos hx) (stripPoissonKernel₀_denom_pos hx τ)

/-- For `x ∈ (0, 1)`, the right strip Poisson kernel `P₁(x, τ)` is strictly positive for all `τ`. -/
theorem stripPoissonKernel₁_pos {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) : 0 < stripPoissonKernel₁ x τ :=
  stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub x τ ▸
    stripPoissonKernel₀_pos (one_sub_mem_Ioo hx) τ

/-- Continuity of `τ ↦ P₀(x, τ)` for `x ∈ (0, 1)`. -/
theorem continuous_stripPoissonKernel₀ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Continuous (stripPoissonKernel₀ x) :=
  continuous_const.div (continuous_const.mul
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const))
    fun τ ↦ (stripPoissonKernel₀_denom_pos hx τ).ne'

/-- Continuity of `τ ↦ P₁(x, τ)` for `x ∈ (0, 1)`. -/
theorem continuous_stripPoissonKernel₁ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Continuous (stripPoissonKernel₁ x) :=
  funext (stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub x) ▸
    continuous_stripPoissonKernel₀ (one_sub_mem_Ioo hx)

/-- Sharp exponential decay bound `P₀(x, τ) ≤ (sin(π x))⁻¹ e^{-π |τ|}` for `x ∈ (0, 1)`. -/
theorem stripPoissonKernel₀_le_inv_sin_mul_exp {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) :
    stripPoissonKernel₀ x τ ≤ (Real.sin (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) := by
  have hsin := sin_pi_mul_pos hx
  have hden : Real.sin (Real.pi * x) ^ 2 * Real.exp (Real.pi * |τ|) ≤
      2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x)) := by
    have hprod : Real.exp (Real.pi * |τ|) * Real.exp (-(Real.pi * |τ|)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hge1 := Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg τ))
    have hsq : 0 ≤ (1 - Real.exp (Real.pi * |τ|) * Real.cos (Real.pi * x)) ^ 2 +
        (Real.exp (Real.pi * |τ|) ^ 2 - Real.exp (Real.pi * |τ|)) * Real.sin (Real.pi * x) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))
    nlinarith [two_mul_cosh_pi_mul τ, hprod, Real.sin_sq_add_cos_sq (Real.pi * x), hsq]
  exact (div_le_div_of_nonneg_left hsin.le (by positivity) hden).trans_eq
    (by rw [Real.exp_neg]; field_simp)

/-- Near the left boundary (`x ∈ (0, 1 / 2]`), `P₀(x, τ) ≤ (1 - cos(π x))⁻¹ e^{-π |τ|}`. -/
theorem stripPoissonKernel₀_le_inv_one_sub_cos_mul_exp {x : ℝ} (hx : x ∈ Ioc 0 (1 / 2)) (τ : ℝ) :
    stripPoissonKernel₀ x τ ≤ (1 - Real.cos (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) := by
  have hx' : x ∈ Ioo 0 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  have h1c : 0 < 1 - Real.cos (Real.pi * x) := sub_pos.2 (cos_pi_mul_lt_one hx')
  have hcos : 0 ≤ Real.cos (Real.pi * x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
  have hsub_le : 1 - Real.cos (Real.pi * x) ≤ Real.sin (Real.pi * x) := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), mul_nonneg h1c.le hcos,
      sq_nonneg (Real.sin (Real.pi * x) - (1 - Real.cos (Real.pi * x))), sin_pi_mul_pos hx']
  exact (stripPoissonKernel₀_le_inv_sin_mul_exp hx' τ).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ h1c hsub_le) (Real.exp_pos _).le)

/-- Global exponential decay bound `P₀(x, τ) ≤ 2 (1 - cos(π x))⁻¹ e^{-π |τ|}` for `x ∈ (0, 1)`. -/
theorem stripPoissonKernel₀_le_two_mul_inv_one_sub_cos_mul_exp {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) :
    stripPoissonKernel₀ x τ ≤ 2 * (1 - Real.cos (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) := by
  have h1c : 0 < 1 - Real.cos (Real.pi * x) := sub_pos.2 (cos_pi_mul_lt_one hx)
  rcases le_or_gt x (1 / 2) with hx2 | hx2
  · refine (stripPoissonKernel₀_le_inv_one_sub_cos_mul_exp ⟨hx.1, hx2⟩ τ).trans ?_
    linarith [show 0 ≤ (1 - Real.cos (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) by positivity]
  · rw [stripPoissonKernel₀_def, show 2 * (1 - Real.cos (Real.pi * x))⁻¹ *
        Real.exp (-(Real.pi * |τ|)) = 2 / ((1 - Real.cos (Real.pi * x)) *
          Real.exp (Real.pi * |τ|)) by rw [Real.exp_neg, div_eq_mul_inv, mul_inv, mul_assoc],
      div_le_div_iff₀ (stripPoissonKernel₀_denom_pos hx τ) (mul_pos h1c (Real.exp_pos _))]
    have hcos_neg : Real.cos (Real.pi * x) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hx2])
        (by nlinarith [Real.pi_pos, hx.2])
    have hprod_le : Real.sin (Real.pi * x) * (1 - Real.cos (Real.pi * x)) ≤ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x),
        sq_nonneg (1 - Real.cos (Real.pi * x) - Real.sin (Real.pi * x))]
    have hm := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos (Real.pi * |τ|)).le
    linarith [mul_assoc (Real.sin (Real.pi * x)) (1 - Real.cos (Real.pi * x))
      (Real.exp (Real.pi * |τ|)), two_mul_cosh_pi_mul τ, (Real.exp_pos (-(Real.pi * |τ|))).le]

/-- Sharp exponential decay bound `P₁(x, τ) ≤ (sin(π x))⁻¹ e^{-π |τ|}` for `x ∈ (0, 1)`. -/
theorem stripPoissonKernel₁_le_inv_sin_mul_exp {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) :
    stripPoissonKernel₁ x τ ≤ (Real.sin (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) := by
  rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub,
    ← Real.sin_pi_sub, show Real.pi - Real.pi * x = Real.pi * (1 - x) by ring]
  exact stripPoissonKernel₀_le_inv_sin_mul_exp (one_sub_mem_Ioo hx) τ

/-- Near the right boundary (`x ∈ [1 / 2, 1)`), `P₁(x, τ) ≤ (1 + cos(π x))⁻¹ e^{-π |τ|}`. -/
theorem stripPoissonKernel₁_le_inv_one_add_cos_mul_exp {x : ℝ} (hx : x ∈ Ico (1 / 2) 1) (τ : ℝ) :
    stripPoissonKernel₁ x τ ≤ (1 + Real.cos (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) := by
  rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub]
  exact (stripPoissonKernel₀_le_inv_one_sub_cos_mul_exp ⟨sub_pos.2 hx.2, by linarith [hx.1]⟩
    τ).trans_eq (by rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.cos_pi_sub, sub_neg_eq_add])

/-- Global exponential decay bound `P₁(x, τ) ≤ 2 (1 + cos(π x))⁻¹ e^{-π |τ|}` for `x ∈ (0, 1)`. -/
theorem stripPoissonKernel₁_le_two_mul_inv_one_add_cos_mul_exp {x : ℝ} (hx : x ∈ Ioo 0 1) (τ : ℝ) :
    stripPoissonKernel₁ x τ ≤ 2 * (1 + Real.cos (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * |τ|)) :=
  stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub x τ ▸
    (stripPoissonKernel₀_le_two_mul_inv_one_sub_cos_mul_exp (one_sub_mem_Ioo hx) τ).trans_eq
      (by rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
        Real.cos_pi_sub, sub_neg_eq_add])

private lemma integrable_exp_neg_pi_abs :
    Integrable (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) := by
  have hi : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) 0).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [abs_of_pos hτ, neg_mul]) measurableSet_Ioi
  have hd : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(Real.pi * |τ|))) (Iic 0) :=
    (integrableOn_exp_mul_Iic Real.pi_pos 0).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [abs_of_nonpos hτ, mul_neg, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ici]; exact hd.union hi

/-- Integrability of the left strip Poisson kernel `τ ↦ P₀(x, τ)` on `ℝ` for `x ∈ (0, 1)`. -/
theorem integrable_stripPoissonKernel₀ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Integrable (stripPoissonKernel₀ x) := by
  refine (integrable_exp_neg_pi_abs.const_mul (Real.sin (Real.pi * x))⁻¹).mono'
    (continuous_stripPoissonKernel₀ hx).aestronglyMeasurable (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (stripPoissonKernel₀_pos hx τ).le]
  exact stripPoissonKernel₀_le_inv_sin_mul_exp hx τ

/-- Integrability of the right strip Poisson kernel `τ ↦ P₁(x, τ)` on `ℝ` for `x ∈ (0, 1)`. -/
theorem integrable_stripPoissonKernel₁ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Integrable (stripPoissonKernel₁ x) :=
  funext (stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub x) ▸
    integrable_stripPoissonKernel₀ (one_sub_mem_Ioo hx)

/-- Exact boundary mass identity `∫_{-∞}^∞ P₀(x, τ) dτ = 1 - x` for `x ∈ (0, 1)`. -/
theorem integral_stripPoissonKernel₀ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∫ τ : ℝ, stripPoissonKernel₀ x τ = 1 - x := by
  have hsin := sin_pi_mul_pos hx
  set A : ℝ → ℝ := fun τ ↦
    Real.pi⁻¹ * Real.arctan ((Real.exp (Real.pi * τ) - Real.cos (Real.pi * x)) /
      Real.sin (Real.pi * x))
  have hderiv (τ : ℝ) : HasDerivAt A (stripPoissonKernel₀ x τ) τ := by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (Real.pi * τ))
        (Real.exp (Real.pi * τ) * Real.pi) τ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul Real.pi).exp
    refine ((((hd1.sub_const _).div_const _).arctan).const_mul Real.pi⁻¹).congr_deriv ?_
    have hexp : Real.exp (Real.pi * τ) * Real.exp (-(Real.pi * τ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hkey : Real.sin (Real.pi * x) ^ 2 + (Real.exp (Real.pi * τ) - Real.cos (Real.pi * x)) ^ 2 =
        Real.exp (Real.pi * τ) * (2 * (Real.cosh (Real.pi * τ) - Real.cos (Real.pi * x))) := by
      rw [Real.cosh_eq]; linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    have hsub0 := (sub_pos.2 ((cos_pi_mul_lt_one hx).trans_le (one_le_cosh_real (Real.pi * τ)))).ne'
    rw [div_pow, one_add_div (sq_pos_of_pos hsin).ne', one_div_div, hkey, stripPoissonKernel₀]
    have := Real.pi_ne_zero; have := hsin.ne'; have := (Real.exp_pos (Real.pi * τ)).ne'; field_simp
  have htop : Tendsto A atTop (𝓝 (2⁻¹ : ℝ)) := by
    have h2 := (tendsto_atTop_add_const_right atTop (-Real.cos (Real.pi * x))
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos))).atTop_div_const hsin
    have h3 : Tendsto A atTop (𝓝 (Real.pi⁻¹ * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2).const_mul Real.pi⁻¹
    rwa [div_eq_mul_inv, inv_mul_cancel_left₀ Real.pi_ne_zero] at h3
  have hbot : Tendsto A atBot (𝓝 (x - 2⁻¹)) := by
    have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
    have h2 : Tendsto A atBot
        (𝓝 (Real.pi⁻¹ * Real.arctan ((0 - Real.cos (Real.pi * x)) / Real.sin (Real.pi * x)))) :=
      ((Real.continuous_arctan.tendsto _).comp ((h1.sub_const _).div_const _)).const_mul Real.pi⁻¹
    have htan : (0 - Real.cos (Real.pi * x)) / Real.sin (Real.pi * x) =
        Real.tan (Real.pi * x - Real.pi / 2) := by
      rw [Real.tan_eq_sin_div_cos]
      conv_lhs => rw [show Real.pi * x = (Real.pi * x - Real.pi / 2) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      ring
    rwa [htan, Real.arctan_tan (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2]), show Real.pi⁻¹ * (Real.pi * x - Real.pi / 2) =
        x - 2⁻¹ by have := Real.pi_ne_zero; field_simp] at h2
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_stripPoissonKernel₀ hx)
    hbot htop]; ring

/-- Exact boundary mass identity `∫_{-∞}^∞ P₁(x, τ) dτ = x` for `x ∈ (0, 1)`. -/
theorem integral_stripPoissonKernel₁ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∫ τ : ℝ, stripPoissonKernel₁ x τ = x := by
  simp_rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub]
  rw [integral_stripPoissonKernel₀ (one_sub_mem_Ioo hx)]; ring

/-- Exact total boundary mass identity `∫_{-∞}^∞ (P₀(x, τ) + P₁(x, τ)) dτ = 1` for `x ∈ (0, 1)`. -/
theorem integral_stripPoissonKernel₀_add_stripPoissonKernel₁ {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ∫ τ : ℝ, (stripPoissonKernel₀ x τ + stripPoissonKernel₁ x τ) = 1 := by
  rw [integral_add (integrable_stripPoissonKernel₀ hx) (integrable_stripPoissonKernel₁ hx),
    integral_stripPoissonKernel₀ hx, integral_stripPoissonKernel₁ hx, sub_add_cancel]

/-! ### 2. Vector-Valued Strip Poisson Integral Formula -/

private lemma closure_verticalStrip_zero_one :
    closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
  rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]; rfl

private def stripMeromorphicKernel (x : ℝ) (z : ℂ) : ℂ :=
  2⁻¹ * (exp (I * Real.pi * z) / (exp (I * Real.pi * z) - exp (I * Real.pi * x)) -
    exp (I * Real.pi * z) / (exp (I * Real.pi * z) - exp (-(I * Real.pi * x))))

private lemma exp_I_pi_ne_exp_neg {x : ℝ} {z : ℂ} (hz0 : -x < z.re) (hz1 : z.re < 2 - x) :
    exp (I * Real.pi * z) ≠ exp (-(I * Real.pi * x)) := fun h ↦ by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have him : Real.pi * z.re = -(Real.pi * x) + (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have h1 : 0 < k := Int.cast_pos.1 (by nlinarith [Real.pi_pos] : 0 < (k : ℝ))
  have h2 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
  omega

private lemma exp_I_pi_eq_iff {x : ℝ} {z : ℂ} (hlo : x - 2 < z.re) (hhi : z.re < x + 2) :
    exp (I * Real.pi * z) = exp (I * Real.pi * x) ↔ z = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have him : Real.pi * z.re = Real.pi * x + (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have hre : -(Real.pi * z.im) = 0 := by
    simpa [mul_assoc, Complex.mul_im, Complex.mul_re] using congrArg Complex.re hk
  have hk0 : k = 0 := by
    have h1 : -1 < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
    have h2 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    omega
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact Complex.ext (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos])

private def stripExpSlope (x : ℝ) : ℂ → ℂ := dslope (fun z : ℂ ↦ exp (I * Real.pi * z)) (x : ℂ)

private lemma stripExpSlope_same (x : ℝ) :
    stripExpSlope x (x : ℂ) = I * Real.pi * exp (I * Real.pi * x) := by
  rw [stripExpSlope, dslope_same]
  have hd : HasDerivAt (fun z : ℂ ↦ exp ((I * Real.pi) * z))
      (exp ((I * Real.pi) * (x : ℂ)) * ((I * Real.pi) * 1)) (x : ℂ) :=
    (Complex.hasDerivAt_exp _).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul _)
  rw [hd.deriv]; ring

private lemma stripExpSlope_ne_zero {x : ℝ} {z : ℂ} (hlo : x - 2 < z.re) (hhi : z.re < x + 2) :
    stripExpSlope x z ≠ 0 := by
  rcases eq_or_ne z (x : ℂ) with rfl | hzx
  · rw [stripExpSlope_same]
    exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) (exp_ne_zero _)
  · rw [stripExpSlope, dslope_of_ne _ hzx, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 ((exp_I_pi_eq_iff hlo hhi).not.2 hzx)) (sub_ne_zero.2 hzx)

private def stripKernelReg (x : ℝ) (z : ℂ) : ℂ :=
  2⁻¹ * (dslope (fun w : ℂ ↦ exp (I * Real.pi * w) / stripExpSlope x w) (x : ℂ) z -
    exp (I * Real.pi * z) / (exp (I * Real.pi * z) - exp (-(I * Real.pi * x))))

private lemma differentiableOn_stripKernelReg {x : ℝ} (hx : x ∈ Ioo 0 1) :
    DifferentiableOn ℂ (stripKernelReg x) (re ⁻¹' Ioo (-x) (2 - x)) := by
  set U : Set ℂ := re ⁻¹' Ioo (-x) (2 - x)
  have hexp : Differentiable ℂ (fun w : ℂ ↦ exp (I * Real.pi * w)) :=
    differentiable_exp.comp (differentiable_id.const_mul _)
  have hsl : Differentiable ℂ (stripExpSlope x) := by
    rw [← differentiableOn_univ, stripExpSlope, differentiableOn_dslope univ_mem]
    exact hexp.differentiableOn
  have hd1 := hexp.differentiableOn.div hsl.differentiableOn fun w (hw : w ∈ U) ↦
    stripExpSlope_ne_zero (by linarith [hw.1, hx.1, hx.2]) (by linarith [hw.2, hx.1, hx.2])
  have hxU : (x : ℂ) ∈ U := ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩
  have hd1' := (differentiableOn_dslope ((isOpen_Ioo.preimage continuous_re).mem_nhds hxU)).2 hd1
  exact (hd1'.sub (hexp.differentiableOn.div (hexp.differentiableOn.sub (differentiableOn_const _))
    fun z hz ↦ sub_ne_zero.2 (exp_I_pi_ne_exp_neg hz.1 hz.2))).const_mul _

private lemma stripMeromorphicKernel_eq_div {x : ℝ} {z : ℂ}
    (ha0 : exp (I * Real.pi * z) - exp (I * Real.pi * x) ≠ 0)
    (hb0 : exp (I * Real.pi * z) - exp (-(I * Real.pi * x)) ≠ 0) :
    stripMeromorphicKernel x z =
      2⁻¹ * (exp (I * Real.pi * z) * (exp (I * Real.pi * x) - exp (-(I * Real.pi * x))) /
        ((exp (I * Real.pi * z) - exp (I * Real.pi * x)) *
          (exp (I * Real.pi * z) - exp (-(I * Real.pi * x))))) := by
  rw [stripMeromorphicKernel, div_sub_div _ _ ha0 hb0]; congr 1; ring

private lemma stripMeromorphicKernel_eq_add_reg {x : ℝ} (hx : x ∈ Ioo 0 1) {z : ℂ}
    (hz : z.re ∈ Icc 0 1) (hzx : z ≠ x) :
    stripMeromorphicKernel x z = (2 * Real.pi * I * (z - x))⁻¹ + stripKernelReg x z := by
  have hzx0 := sub_ne_zero.2 hzx; have hpi0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI0 := I_ne_zero
  have hsl : stripExpSlope x z = (exp (I * Real.pi * z) - exp (I * Real.pi * x)) / (z - x) := by
    rw [stripExpSlope, dslope_of_ne _ hzx, slope_def_field]
  have hslx : exp (I * Real.pi * x) / stripExpSlope x x = (I * Real.pi)⁻¹ := by
    rw [stripExpSlope_same, div_mul_eq_div_div_swap, div_self (exp_ne_zero _), one_div]
  have hdsl : dslope (fun w : ℂ ↦ exp (I * Real.pi * w) / stripExpSlope x w) (x : ℂ) z =
      exp (I * Real.pi * z) / (exp (I * Real.pi * z) - exp (I * Real.pi * x)) -
        (I * Real.pi * (z - x))⁻¹ := by
    rw [dslope_of_ne _ hzx, slope_def_field, hslx, hsl]
    have := sub_ne_zero.2 ((exp_I_pi_eq_iff (by linarith [hz.1, hx.2])
      (by linarith [hz.2, hx.1])).not.2 hzx)
    field_simp
  rw [stripMeromorphicKernel, stripKernelReg, hdsl]; field_simp; ring

private lemma neg_I_mul_stripMeromorphicKernel_mul_I {x : ℝ} (hx : x ∈ Ioo 0 1) (t : ℝ) :
    -I * stripMeromorphicKernel x (t * I) = stripPoissonKernel₀ x t := by
  have ht : exp (I * Real.pi * (t * I)) = (Real.exp (-(Real.pi * t)) : ℂ) := by
    rw [show I * (Real.pi : ℂ) * (t * I) = ((-(Real.pi * t) : ℝ) : ℂ) by
      rw [ofReal_neg, ofReal_mul]; linear_combination (Real.pi : ℂ) * t * I_sq, ofReal_exp]
  have hx1 : exp (I * Real.pi * x) = Real.cos (Real.pi * x) + Real.sin (Real.pi * x) * I := by
    rw [show I * (Real.pi : ℂ) * x = ((Real.pi * x : ℝ) : ℂ) * I by rw [ofReal_mul]; ring,
      exp_mul_I, ofReal_cos, ofReal_sin]
  have hx2 : exp (-(I * Real.pi * x)) = Real.cos (Real.pi * x) - Real.sin (Real.pi * x) * I := by
    rw [show -(I * (Real.pi : ℂ) * x) = ((-(Real.pi * x) : ℝ) : ℂ) * I by
      rw [ofReal_neg, ofReal_mul]; ring, exp_mul_I, ofReal_neg, cos_neg, sin_neg, ofReal_cos,
      ofReal_sin]; ring
  have ha0 : exp (I * Real.pi * (t * I)) - exp (I * Real.pi * x) ≠ 0 :=
    sub_ne_zero.2 ((exp_I_pi_eq_iff (by simp; linarith [hx.2]) (by simp; linarith [hx.1])).not.2
      fun h ↦ hx.1.ne (by simpa using congrArg Complex.re h))
  have hb0 : exp (I * Real.pi * (t * I)) - exp (-(I * Real.pi * x)) ≠ 0 :=
    sub_ne_zero.2 (exp_I_pi_ne_exp_neg (by simp; linarith [hx.1]) (by simp; linarith [hx.2]))
  have hprod : ((Real.exp (-(Real.pi * t)) : ℂ) - (Real.cos (Real.pi * x) +
      Real.sin (Real.pi * x) * I)) * ((Real.exp (-(Real.pi * t)) : ℂ) -
      (Real.cos (Real.pi * x) - Real.sin (Real.pi * x) * I)) =
      ((Real.exp (-(Real.pi * t)) *
        (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * x))) : ℝ) : ℂ) := by
    rw [Real.cosh_eq]; simp only [ofReal_mul, ofReal_ofNat, ofReal_sub, ofReal_div, ofReal_add]
    linear_combination (-((Real.sin (Real.pi * x) : ℂ) ^ 2)) * I_sq +
      (by exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * x) :
        (Real.sin (Real.pi * x) : ℂ) ^ 2 + (Real.cos (Real.pi * x) : ℂ) ^ 2 = 1) -
      (by exact_mod_cast (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]) :
        (Real.exp (-(Real.pi * t)) : ℂ) * (Real.exp (Real.pi * t) : ℂ) = 1)
  rw [stripMeromorphicKernel_eq_div ha0 hb0, stripPoissonKernel₀, ht, hx1, hx2, hprod, ofReal_div,
    ofReal_mul]
  have := ofReal_ne_zero.2 (stripPoissonKernel₀_denom_pos hx t).ne'
  have := ofReal_ne_zero.2 (Real.exp_pos (-(Real.pi * t))).ne'
  field_simp; linear_combination (-(2 : ℂ) * Real.sin (Real.pi * x)) * I_sq

private lemma I_mul_stripMeromorphicKernel_one_add_mul_I {x : ℝ} (hx : x ∈ Ioo 0 1) (t : ℝ) :
    I * stripMeromorphicKernel x (1 + t * I) = stripPoissonKernel₁ x t := by
  have hpi (w : ℂ) : exp (w + Real.pi * I) = -exp w := by
    rw [exp_add, exp_pi_mul_I, mul_neg_one]
  have hz : exp (I * Real.pi * (1 + t * I)) = -exp (I * Real.pi * (t * I)) := by
    simpa only [show I * (Real.pi : ℂ) * (1 + t * I) = I * Real.pi * (t * I) + Real.pi * I by ring]
      using hpi (I * Real.pi * (t * I))
  have hx1 : exp (I * Real.pi * ((1 - x : ℝ) : ℂ)) = -exp (-(I * Real.pi * x)) := by
    simpa only [ofReal_sub, ofReal_one,
      show I * (Real.pi : ℂ) * (1 - x) = -(I * Real.pi * x) + Real.pi * I by ring] using
      hpi (-(I * Real.pi * x))
  have hx2 : exp (-(I * Real.pi * ((1 - x : ℝ) : ℂ))) = -exp (I * Real.pi * x) := by
    rw [ofReal_sub, ofReal_one, show -(I * (Real.pi : ℂ) * (1 - x)) =
      I * Real.pi * x - Real.pi * I by ring, sub_eq_add_neg, exp_add, exp_neg, exp_pi_mul_I,
      inv_neg, inv_one, mul_neg_one]
  have h1 (a b : ℂ) : -a / (-a - b) = a / (a - -b) := by
    rw [show -a - b = -(a - -b) by ring, neg_div_neg_eq]
  have hsym : stripMeromorphicKernel x (1 + t * I) = -stripMeromorphicKernel (1 - x) (t * I) := by
    rw [stripMeromorphicKernel, stripMeromorphicKernel, hz, hx1, hx2, h1, h1]; ring
  rw [hsym, stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub, mul_neg, ← neg_mul,
    neg_I_mul_stripMeromorphicKernel_mul_I (one_sub_mem_Ioo hx) t]

private lemma norm_stripMeromorphicKernel_caps_le {x u R : ℝ} (hR : 1 ≤ R) :
    ‖stripMeromorphicKernel x (u + R * I)‖ ≤ 4 * Real.exp (-(Real.pi * R)) ∧
      ‖stripMeromorphicKernel x (u - R * I)‖ ≤ 4 * Real.exp (-(Real.pi * R)) := by
  have he2 : (2 : ℝ) ≤ Real.exp (Real.pi * R) :=
    (by linarith [Real.add_one_le_exp Real.pi, Real.two_le_pi] : (2 : ℝ) ≤ Real.exp Real.pi).trans
      (Real.exp_le_exp.2 (le_mul_of_one_le_right Real.pi_pos.le hR))
  have ha : ‖exp (I * Real.pi * x)‖ = 1 := by
    simpa [show I * (Real.pi : ℂ) * x = ((Real.pi * x : ℝ) : ℂ) * I by push_cast; ring] using
      norm_exp_ofReal_mul_I (Real.pi * x)
  have hb : ‖exp (-(I * Real.pi * x))‖ = 1 := by
    simpa [show -(I * (Real.pi : ℂ) * x) = ((-(Real.pi * x) : ℝ) : ℂ) * I by push_cast; ring] using
      norm_exp_ofReal_mul_I (-(Real.pi * x))
  have hcomb (z : ℂ) {d : ℝ} (hd : 0 < d)
      (hda : d ≤ ‖exp (I * Real.pi * z) - exp (I * Real.pi * x)‖)
      (hdb : d ≤ ‖exp (I * Real.pi * z) - exp (-(I * Real.pi * x))‖) :
      ‖stripMeromorphicKernel x z‖ ≤ ‖exp (I * Real.pi * z)‖ / (d * d) := by
    rw [stripMeromorphicKernel_eq_div (fun h ↦ by rw [h, norm_zero] at hda; linarith)
      (fun h ↦ by rw [h, norm_zero] at hdb; linarith), norm_mul, norm_inv, Complex.norm_ofNat,
      norm_div, norm_mul, norm_mul]
    have hdiff : ‖exp (I * Real.pi * x) - exp (-(I * Real.pi * x))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [ha, hb]; norm_num)
    exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)) (mul_pos hd hd)
      (mul_le_mul hda hdb hd.le (hd.le.trans hda))) (by positivity)).trans_eq (by ring)
  constructor
  · set z : ℂ := u + R * I
    have hn : ‖exp (I * Real.pi * z)‖ = Real.exp (-(Real.pi * R)) := by
      rw [norm_exp]; congr 1; simp [z, mul_assoc, Complex.mul_re, Complex.mul_im]
    have hle : ‖exp (I * Real.pi * z)‖ ≤ 2⁻¹ := by
      rw [hn, Real.exp_neg]; exact inv_anti₀ two_pos he2
    refine (hcomb z (by positivity : (0 : ℝ) < 2⁻¹) ?_ ?_).trans_eq (by rw [hn]; ring)
    · rw [norm_sub_rev]; linarith [norm_sub_norm_le (exp (I * Real.pi * x)) (exp (I * Real.pi * z))]
    · rw [norm_sub_rev]
      linarith [norm_sub_norm_le (exp (-(I * Real.pi * x))) (exp (I * Real.pi * z))]
  · set z : ℂ := u - R * I
    have hn : ‖exp (I * Real.pi * z)‖ = Real.exp (Real.pi * R) := by
      rw [norm_exp]; congr 1; simp [z, sub_eq_add_neg, mul_assoc, Complex.mul_re, Complex.mul_im]
    refine (hcomb z (half_pos (Real.exp_pos (Real.pi * R)))
      (by linarith [norm_sub_norm_le (exp (I * Real.pi * z)) (exp (I * Real.pi * x)), ha, hn])
      (by linarith [norm_sub_norm_le (exp (I * Real.pi * z)) (exp (-(I * Real.pi * x))), hb,
        hn])).trans_eq ?_
    rw [hn, Real.exp_neg]; have := (Real.exp_pos (Real.pi * R)).ne'; field_simp; ring

section StripPoissonIntegral
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Bochner integrability of `t ↦ P₀(x, y - t) • F(i t)` on `ℝ` for any bounded continuous function
`F` on the closed unit strip and `x ∈ (0, 1)`. -/
theorem integrable_stripPoissonKernel₀_smul {F : ℂ → Y} (hF : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hB : Bornology.IsBounded (F '' verticalClosedStrip 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    Integrable (fun t : ℝ ↦ stripPoissonKernel₀ x (y - t) • F (t * I)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hB
  have hcontF : Continuous fun t : ℝ ↦ F (t * I) :=
    (closure_verticalStrip_zero_one ▸ hF.continuousOn).comp_continuous (by fun_prop) fun t ↦ by
      simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
  have hcontK : Continuous fun t : ℝ ↦ stripPoissonKernel₀ x (y - t) :=
    (continuous_stripPoissonKernel₀ hx).comp (continuous_const.sub continuous_id)
  refine (((integrable_stripPoissonKernel₀ hx).comp_sub_left y).const_mul (max M 0)).mono'
    (hcontK.smul hcontF).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (stripPoissonKernel₀_pos hx _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hM _ ⟨t * I, by simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff],
      rfl⟩).trans (le_max_left M 0)) (stripPoissonKernel₀_pos hx _).le

/-- Bochner integrability of `t ↦ P₁(x, y - t) • F(1 + i t)` on `ℝ` for any bounded continuous
function `F` on the closed unit strip and `x ∈ (0, 1)`. -/
theorem integrable_stripPoissonKernel₁_smul {F : ℂ → Y} (hF : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hB : Bornology.IsBounded (F '' verticalClosedStrip 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    Integrable (fun t : ℝ ↦ stripPoissonKernel₁ x (y - t) • F (1 + t * I)) := by
  have h1m : MapsTo (1 - ·) (verticalStrip 0 1) (verticalStrip 0 1) := fun z hz ↦
    ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
  have h1mc : MapsTo (1 - ·) (verticalClosedStrip 0 1) (verticalClosedStrip 0 1) := fun z hz ↦
    ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
  have hF' : DiffContOnCl ℂ (fun z ↦ F (1 - z)) (verticalStrip 0 1) :=
    ⟨hF.differentiableOn.comp (differentiableOn_const 1 |>.sub differentiableOn_id) h1m,
      closure_verticalStrip_zero_one.symm ▸ (closure_verticalStrip_zero_one ▸ hF.continuousOn).comp
        (continuousOn_const.sub continuousOn_id) h1mc⟩
  have hB' : Bornology.IsBounded ((fun z ↦ F (1 - z)) '' verticalClosedStrip 0 1) :=
    hB.subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨1 - z, h1mc hz, rfl⟩)
  refine ((integrable_stripPoissonKernel₀_smul hF' hB' (one_sub_mem_Ioo hx) (-y)).comp_neg).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub, ← stripPoissonKernel₀_neg,
    show -(-y - -t) = y - t by ring, show (1 : ℂ) - (-t : ℝ) * I = 1 + t * I by push_cast; ring]

variable [CompleteSpace Y]

private lemma strip_poisson_integral_eq_zero_of_eq_zero {F : ℂ → Y}
    (hF : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hB : Bornology.IsBounded (F '' verticalClosedStrip 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hFx : F x = 0) :
    (∫ t : ℝ, stripPoissonKernel₀ x t • F (t * I)) +
      ∫ t : ℝ, stripPoissonKernel₁ x t • F (1 + t * I) = 0 := by
  let H : ℂ → Y := fun z ↦ (2 * Real.pi * I)⁻¹ • dslope F (x : ℂ) z + stripKernelReg x z • F z
  have hFcont : ContinuousOn F (verticalClosedStrip 0 1) :=
    closure_verticalStrip_zero_one ▸ hF.continuousOn
  have hmem_op : verticalStrip 0 1 ∈ 𝓝 (x : ℂ) := (isOpen_Ioo.preimage continuous_re).mem_nhds hx
  have hmem_cl := Filter.mem_of_superset hmem_op (closure_verticalStrip_zero_one ▸ subset_closure)
  have hsubU : verticalClosedStrip 0 1 ⊆ re ⁻¹' Ioo (-x) (2 - x) := fun z hz ↦
    ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hx.2]⟩
  have hcH : ContinuousOn H (verticalClosedStrip 0 1) :=
    (((continuousOn_dslope hmem_cl).2 ⟨hFcont, hF.differentiableOn.differentiableAt hmem_op⟩
      ).const_smul _).add (((differentiableOn_stripKernelReg hx).continuousOn.mono hsubU).smul
        hFcont)
  have hdH : DifferentiableOn ℂ H (verticalStrip 0 1) :=
    (((differentiableOn_dslope hmem_op).2 hF.differentiableOn).const_smul _).add
      (((differentiableOn_stripKernelReg hx).mono fun z (hz : z ∈ verticalStrip 0 1) ↦
        hsubU ⟨hz.1.le, hz.2.le⟩).smul hF.differentiableOn)
  have hH_eq {z : ℂ} (hz : z.re ∈ Icc 0 1) (hzx : z ≠ x) :
      H z = stripMeromorphicKernel x z • F z := by
    rw [stripMeromorphicKernel_eq_add_reg hx hz hzx, add_smul]
    simp only [H, dslope_of_ne _ hzx, slope_def_module, hFx, sub_zero, smul_smul, mul_inv_rev]
    rw [show (I⁻¹ * ((Real.pi : ℂ)⁻¹ * 2⁻¹)) * (z - x)⁻¹ =
      (z - x)⁻¹ * (I⁻¹ * ((Real.pi : ℂ)⁻¹ * 2⁻¹)) by ring]
  have hrect (R : ℝ) :
      (∫ u : ℝ in (0 : ℝ)..1, H (u + (-R : ℝ) * I)) - (∫ u : ℝ in (0 : ℝ)..1, H (u + R * I)) +
        I • (∫ t : ℝ in (-R)..R, H ((1 : ℝ) + t * I)) -
        I • (∫ t : ℝ in (-R)..R, H ((0 : ℝ) + t * I)) = 0 := by
    simpa using Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      H ((0 : ℝ) + (-R : ℝ) * I) ((1 : ℝ) + R * I)
      (hcH.mono fun z hz ↦ by simpa [uIcc_of_le zero_le_one] using hz.1)
      (hdH.mono fun z hz ↦ by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hz.1)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hB
  have hcap_decay : Tendsto (fun R : ℝ ↦ 4 * Real.exp (-(Real.pi * R)) * max M 0) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))).const_mul 4).mul_const (max M 0)
  have hcap (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Tendsto (fun R : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..1, H (u + (s * R : ℝ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_) hcap_decay
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 4 * Real.exp (-(Real.pi * R)) * max M 0) fun u hu ↦ ?_).trans_eq (by ring)
    rw [uIoc_of_le zero_le_one] at hu
    have hzx : (u : ℂ) + (s * R : ℝ) * I ≠ x := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im] at him
      rcases hs with rfl | rfl <;> linarith
    rw [hH_eq ⟨by simpa using hu.1.le, by simpa using hu.2⟩ hzx, norm_smul]
    refine mul_le_mul ?_
      ((hM _ ⟨_, ⟨by simpa using hu.1.le, by simpa using hu.2⟩, rfl⟩).trans (le_max_left M 0))
      (norm_nonneg _) (by positivity)
    rcases hs with rfl | rfl
    · simpa using (norm_stripMeromorphicKernel_caps_le hR).1
    · rw [show (u : ℂ) + (-1 * R : ℝ) * I = u - R * I by push_cast; ring]
      exact (norm_stripMeromorphicKernel_caps_le hR).2
  have hvert0 : Tendsto (fun R : ℝ ↦ (-I) • ∫ t : ℝ in (-R)..R, H ((0 : ℝ) + t * I)) atTop
      (𝓝 (∫ t : ℝ, stripPoissonKernel₀ x t • F (t * I))) := by
    refine (MeasureTheory.intervalIntegral_tendsto_integral
      (by simpa [stripPoissonKernel₀_neg] using integrable_stripPoissonKernel₀_smul hF hB hx 0)
      tendsto_neg_atTop_atBot tendsto_id).congr fun R ↦ ?_
    rw [← intervalIntegral.integral_smul]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).symm
    rw [hH_eq ⟨by simp, by simp⟩ (fun h ↦ hx.1.ne (by simpa using congrArg Complex.re h)),
      ofReal_zero, zero_add, smul_smul, neg_I_mul_stripMeromorphicKernel_mul_I hx t, coe_smul]
  have hvert1 : Tendsto (fun R : ℝ ↦ I • ∫ t : ℝ in (-R)..R, H ((1 : ℝ) + t * I)) atTop
      (𝓝 (∫ t : ℝ, stripPoissonKernel₁ x t • F (1 + t * I))) := by
    refine (MeasureTheory.intervalIntegral_tendsto_integral
      (by simpa [stripPoissonKernel₁_neg] using integrable_stripPoissonKernel₁_smul hF hB hx 0)
      tendsto_neg_atTop_atBot tendsto_id).congr fun R ↦ ?_
    rw [← intervalIntegral.integral_smul]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).symm
    rw [hH_eq ⟨by simp, by simp⟩ (fun h ↦ hx.2.ne' (by simpa using congrArg Complex.re h)),
      ofReal_one, smul_smul, I_mul_stripMeromorphicKernel_one_add_mul_I hx t, coe_smul]
  have hsum := ((((by simpa [neg_one_mul] using hcap (-1) (Or.inr rfl) :
      Tendsto (fun R : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..1, H (u + (-R : ℝ) * I)) atTop (𝓝 0)).sub
      (by simpa [one_mul] using hcap 1 (Or.inl rfl))).add hvert1).add hvert0)
  simp only [sub_zero, zero_add] at hsum
  rw [add_comm]
  exact tendsto_nhds_unique hsum
    (tendsto_const_nhds.congr fun R ↦ by simpa [sub_eq_add_neg, neg_smul] using (hrect R).symm)

private lemma strip_poisson_integral_zero_im {F : ℂ → Y}
    (hF : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hB : Bornology.IsBounded (F '' verticalClosedStrip 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    F x = (∫ t : ℝ, stripPoissonKernel₀ x t • F (t * I)) +
      ∫ t : ℝ, stripPoissonKernel₁ x t • F (1 + t * I) := by
  let F₀ : ℂ → Y := fun z ↦ F z - F x
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hB
  have hB₀ : Bornology.IsBounded (F₀ '' verticalClosedStrip 0 1) :=
    isBounded_iff_forall_norm_le.2 ⟨M + ‖F x‖, by
      rintro _ ⟨z, hz, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hM _ ⟨z, hz, rfl⟩) le_rfl)⟩
  have hF₀ : DiffContOnCl ℂ F₀ (verticalStrip 0 1) := hF.sub (diffContOnCl_const (c := F x))
  have h0 := strip_poisson_integral_eq_zero_of_eq_zero hF₀ hB₀ hx (sub_self _)
  have hi₀ : Integrable (fun t : ℝ ↦ stripPoissonKernel₀ x t • F (t * I)) := by
    simpa [stripPoissonKernel₀_neg] using integrable_stripPoissonKernel₀_smul hF hB hx 0
  have hi₁ : Integrable (fun t : ℝ ↦ stripPoissonKernel₁ x t • F (1 + t * I)) := by
    simpa [stripPoissonKernel₁_neg] using integrable_stripPoissonKernel₁_smul hF hB hx 0
  simp_rw [F₀, smul_sub] at h0
  rw [integral_sub hi₀ ((integrable_stripPoissonKernel₀ hx).smul_const (F x)),
    integral_sub hi₁ ((integrable_stripPoissonKernel₁ hx).smul_const (F x)),
    _root_.integral_smul_const, _root_.integral_smul_const,
    integral_stripPoissonKernel₀ hx, integral_stripPoissonKernel₁ hx] at h0
  have hmass : (1 - x) • F x + x • F x = F x := by rw [← add_smul, sub_add_cancel, one_smul]
  have hsub : (∫ t : ℝ, stripPoissonKernel₀ x t • F (t * I)) +
      (∫ t : ℝ, stripPoissonKernel₁ x t • F (1 + t * I)) - ((1 - x) • F x + x • F x) = 0 := by
    rw [← h0]; abel
  rw [hmass] at hsub
  exact (sub_eq_zero.1 hsub).symm

/-- **Vector-valued strip Poisson integral formula** for bounded `DiffContOnCl` functions on the
unit vertical strip `0 ≤ Re z ≤ 1`. -/
theorem strip_poisson_integral_eq {F : ℂ → Y} (hF : DiffContOnCl ℂ F (verticalStrip 0 1))
    (hB : Bornology.IsBounded (F '' verticalClosedStrip 0 1)) {x : ℝ} (hx : x ∈ Ioo 0 1) (y : ℝ) :
    F (x + y * I) = (∫ t : ℝ, stripPoissonKernel₀ x (y - t) • F (t * I)) +
      ∫ t : ℝ, stripPoissonKernel₁ x (y - t) • F (1 + t * I) := by
  let F_shift : ℂ → Y := fun z ↦ F (z + y * I)
  have hm_op : MapsTo (· + (y : ℂ) * I) (verticalStrip 0 1) (verticalStrip 0 1) :=
    fun _ hz ↦ by simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] using hz
  have hm_cl : MapsTo (· + (y : ℂ) * I) (verticalClosedStrip 0 1) (verticalClosedStrip 0 1) :=
    fun _ hz ↦ by simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] using hz
  have hFs : DiffContOnCl ℂ F_shift (verticalStrip 0 1) :=
    ⟨hF.differentiableOn.comp (differentiable_id.add (differentiable_const _)).differentiableOn
      hm_op, closure_verticalStrip_zero_one.symm ▸ (closure_verticalStrip_zero_one ▸
        hF.continuousOn).comp (continuous_id.add continuous_const).continuousOn hm_cl⟩
  have hBs : Bornology.IsBounded (F_shift '' verticalClosedStrip 0 1) :=
    hB.subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z + y * I, hm_cl hz, rfl⟩)
  have hcov (K : ℝ → ℝ → ℝ) (hK : ∀ τ, K x (-τ) = K x τ) (a : ℂ) :
      (∫ t : ℝ, K x t • F_shift (a + t * I)) = ∫ t : ℝ, K x (y - t) • F (a + t * I) := by
    rw [← MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ K x t • F_shift (a + t * I)) y]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp only [F_shift, ← hK (t - y), neg_sub,
        show a + ((t - y : ℝ) : ℂ) * I + y * I = a + (t : ℂ) * I by push_cast; ring])
  have h0 := strip_poisson_integral_zero_im hFs hBs hx
  simpa only [F_shift, zero_add] using h0.trans (congrArg₂ (· + ·)
    (by simpa only [zero_add] using hcov stripPoissonKernel₀ (stripPoissonKernel₀_neg x) 0)
    (hcov stripPoissonKernel₁ (stripPoissonKernel₁_neg x) 1))

end StripPoissonIntegral
end Complex

namespace TauCeti.CompatibleCouple

/-! ### 3. Calderón–Lions Complex-to-Real Comparison Bounds -/

section Couple
variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V}

namespace ComplexMethodSpace

/-- **Scaled intersection inequality (`J`-functional bound).** For `0 ≤ θ ≤ 1`, `t > 0`, and
`x ∈ X₀ ∩ X₁`, `‖x‖_{[X₀, X₁]_θ} ≤ t ^ (-θ) * max ‖x‖_{X₀} (t * ‖x‖_{X₁})`. -/
theorem norm_ofInter_le_rpow_neg_mul_max {θ : ℝ} (hθ : θ ∈ Icc 0 1) {t : ℝ} (ht : 0 < t)
    (x : C.inter) :
    ‖ofInter θ x‖ ≤ t ^ (-θ) * max ‖C.interFst x‖ (t * ‖C.interSnd x‖) := by
  set J := max ‖C.interFst x‖ (t * ‖C.interSnd x‖)
  have key (δ : ℝ) (hδ : 0 < δ) :
      ‖ofInter θ x‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (t ^ (-θ) * J) := by
    let c : ℂ → ℂ := fun z ↦ Complex.exp (δ * (z - θ) ^ 2 + (z - θ) * Real.log t)
    have hc_diff : Differentiable ℂ c := by dsimp only [c]; fun_prop
    have hc_norm (z : ℂ) : ‖c z‖ =
        Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2) + (z.re - θ) * Real.log t) := by
      simp only [c, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sq]; congr 1; ring
    have hc_bound : ∀ z ∈ verticalClosedStrip 0 1,
        ‖c z‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2 + (|θ| + 1) * |Real.log t|) := fun z hz ↦ by
      rw [hc_norm]; refine Real.exp_le_exp.2 ?_
      have hre : |z.re - θ| ≤ |θ| + 1 :=
        abs_le.2 ⟨by linarith [hz.1, le_abs_self θ], by linarith [hz.2, neg_abs_le θ]⟩
      have hlin : (z.re - θ) * Real.log t ≤ (|θ| + 1) * |Real.log t| :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      have hsq : (z.re - θ) ^ 2 ≤ (|θ| + 1) ^ 2 := by
        nlinarith [sq_abs (z.re - θ), abs_nonneg (z.re - θ), hre]
      nlinarith [sq_nonneg z.im]
    have hc_tendsto (a : ℝ) :
        Tendsto (fun y : ℝ ↦ ‖c (a + y * Complex.I)‖) (cocompact ℝ) (𝓝 0) := by
      have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) (cocompact ℝ) atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
          fun y ↦ by simp
      have hbot : Tendsto (fun y : ℝ ↦ δ * ((a - θ) ^ 2 - y ^ 2) + (a - θ) * Real.log t)
          (cocompact ℝ) atBot :=
        (tendsto_atBot_add_const_right _ ((a - θ) * Real.log t)
          ((tendsto_atBot_add_const_left _ ((a - θ) ^ 2)
            (tendsto_neg_atTop_atBot.comp hsq)).const_mul_atBot hδ)).congr
          fun y ↦ by simp [sub_eq_add_neg]
      exact (Real.tendsto_exp_atBot.comp hbot).congr fun y ↦ by simp [hc_norm]
    let g₀ : C₀(ℝ, X₀) := ⟨⟨fun y ↦ c (y * Complex.I) • C.interFst x,
      (hc_diff.continuous.comp (by fun_prop)).smul continuous_const⟩,
      squeeze_zero_norm (fun _ ↦ (norm_smul _ _).le)
        (by simpa using (hc_tendsto 0).mul_const ‖C.interFst x‖)⟩
    let g₁ : C₀(ℝ, X₁) := ⟨⟨fun y ↦ c (1 + y * Complex.I) • C.interSnd x,
      (hc_diff.continuous.comp (by fun_prop)).smul continuous_const⟩,
      squeeze_zero_norm (fun _ ↦ (norm_smul _ _).le)
        (by simpa using (hc_tendsto 1).mul_const ‖C.interSnd x‖)⟩
    have hF : C.IsStripFunction (fun z ↦ c z • C.fstToSum (C.interFst x)) (g₀, g₁) :=
      ⟨(hc_diff.smul_const _).diffContOnCl, isBounded_iff_forall_norm_le.2
        ⟨Real.exp (δ * (|θ| + 1) ^ 2 + (|θ| + 1) * |Real.log t|) * ‖C.fstToSum (C.interFst x)‖,
          by rintro _ ⟨z, hz, rfl⟩; rw [norm_smul]
             exact mul_le_mul_of_nonneg_right (hc_bound z hz) (norm_nonneg _)⟩,
        fun y ↦ by simp [g₀], fun y ↦ by
          simpa [g₁] using congrArg (c (1 + y * Complex.I) • ·) (C.fstToSum_interFst x)⟩
    refine (norm_le_of_toSum_eq hθ hF (by rw [toSum_ofInter hθ]; simp [c])).trans
      (norm_prod_le_iff.2 ⟨(ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun y ↦ ?_,
        (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun y ↦ ?_⟩)
    · change ‖c (y * Complex.I) • C.interFst x‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (t ^ (-θ) * J)
      rw [norm_smul, hc_norm, show (y * Complex.I).re = 0 by simp,
        show (y * Complex.I).im = y by simp, zero_sub, Real.exp_add,
        show -θ * Real.log t = Real.log t * -θ by ring, ← Real.rpow_def_of_pos ht, mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs θ, abs_nonneg θ, sq_nonneg y]) hδ.le))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg ht.le _))
        (by positivity) (by positivity)
    · change ‖c (1 + y * Complex.I) • C.interSnd x‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * (t ^ (-θ) * J)
      have ht_eq : Real.exp ((1 - θ) * Real.log t) * ‖C.interSnd x‖ =
          t ^ (-θ) * (t * ‖C.interSnd x‖) := by
        rw [show (1 - θ) * Real.log t = Real.log t * (-θ + 1) by ring,
          ← Real.rpow_def_of_pos ht, Real.rpow_add ht, Real.rpow_one, mul_assoc]
      rw [norm_smul, hc_norm, show (1 + y * Complex.I).re = 1 by simp,
        show (1 + y * Complex.I).im = y by simp, Real.exp_add, mul_assoc, ht_eq]
      have h1 : |1 - θ| ≤ |θ| + 1 :=
        abs_le.2 ⟨by linarith [le_abs_self θ], by linarith [neg_abs_le θ]⟩
      exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs (1 - θ), abs_nonneg (1 - θ), sq_nonneg y]) hδ.le))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg ht.le _))
        (by positivity) (by positivity)
  have hlim : Tendsto (fun δ : ℝ ↦ Real.exp (δ * (|θ| + 1) ^ 2) * (t ^ (-θ) * J))
      (𝓝[>] 0) (𝓝 (t ^ (-θ) * J)) := by
    simpa using ((by fun_prop : Continuous fun δ : ℝ ↦
      Real.exp (δ * (|θ| + 1) ^ 2) * (t ^ (-θ) * J)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end ComplexMethodSpace

section Complete
variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- **Strip Poisson `K`-functional estimate.** For a compatible couple of complex Banach spaces,
any admissible strip function `F` with boundary traces `g = (g₀, g₁)`, any `θ ∈ (0, 1)`, and any
`s > 0`, one has `s ^ (-θ) * K(s, F θ) ≤ (1 - θ) * ‖g₀‖ + θ * ‖g₁‖`. -/
theorem IsStripFunction.rpow_neg_mul_kFunctional_le {F : ℂ → C.SumSpace}
    {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} (hF : C.IsStripFunction F g) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {s : ℝ} (hs : 0 < s) :
    s ^ (-θ) * C.kFunctional s (F θ) ≤ (1 - θ) * ‖g.1‖ + θ * ‖g.2‖ := by
  let sc : ℂ → ℂ := fun z ↦ Complex.exp ((θ - z) * Real.log s)
  have hsc_diff : Differentiable ℂ sc := by dsimp only [sc]; fun_prop
  have hsc_norm (z : ℂ) : ‖sc z‖ = s ^ (θ - z.re) := by
    rw [Real.rpow_def_of_pos hs, Complex.norm_exp]
    congr 1; simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
  have hsc_bdd : ∀ z ∈ verticalClosedStrip 0 1, ‖sc z‖ ≤ max (s ^ θ) (s ^ (θ - 1)) := fun z hz ↦ by
    rw [hsc_norm]; rcases le_or_gt 1 s with hs1 | hs1
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hz.1]))
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by linarith [hz.2]))
  obtain ⟨M, hM⟩ := hF.exists_norm_le
  have hG_bdd : Bornology.IsBounded ((fun z ↦ sc z • F z) '' verticalClosedStrip 0 1) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max (s ^ θ) (s ^ (θ - 1)) * max M 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; rw [norm_smul]
    exact mul_le_mul (hsc_bdd z hz) ((hM z hz).trans (le_max_left M 0)) (norm_nonneg _)
      (lt_max_of_lt_left (Real.rpow_pos_of_pos hs θ)).le
  have hpoiss := Complex.strip_poisson_integral_eq
    (hsc_diff.diffContOnCl.smul hF.diffContOnCl) hG_bdd hθ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub, Complex.stripPoissonKernel₀_neg,
    Complex.stripPoissonKernel₁_neg] at hpoiss
  have hGθ : sc θ • F θ = F θ := by simp [sc]
  rw [hGθ] at hpoiss
  let φ₀ : ℝ → X₀ := fun t ↦ Complex.stripPoissonKernel₀ θ t • (sc (t * Complex.I) • g.1 t)
  let φ₁ : ℝ → X₁ := fun t ↦ Complex.stripPoissonKernel₁ θ t • (sc (1 + t * Complex.I) • g.2 t)
  have hφ₀_le (t : ℝ) : ‖φ₀ t‖ ≤ s ^ θ * ‖g.1‖ * Complex.stripPoissonKernel₀ θ t := by
    have hkp := (Complex.stripPoissonKernel₀_pos hθ t).le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hkp, hsc_norm,
      show (t * Complex.I).re = 0 by simp, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ZeroAtInftyContinuousMap.norm_coe_le_norm g.1 t) (Real.rpow_nonneg hs.le _)) hkp
  have hφ₁_le (t : ℝ) : ‖φ₁ t‖ ≤ s ^ (θ - 1) * ‖g.2‖ * Complex.stripPoissonKernel₁ θ t := by
    have hkp := (Complex.stripPoissonKernel₁_pos hθ t).le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hkp, hsc_norm,
      show (1 + t * Complex.I).re = 1 by simp, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ZeroAtInftyContinuousMap.norm_coe_le_norm g.2 t) (Real.rpow_nonneg hs.le _)) hkp
  have hφ₀_int : Integrable φ₀ := ((Complex.integrable_stripPoissonKernel₀ hθ).const_mul _).mono'
    ((Complex.continuous_stripPoissonKernel₀ hθ).smul
      ((hsc_diff.continuous.comp (by fun_prop)).smul (map_continuous g.1))).aestronglyMeasurable
    (Eventually.of_forall hφ₀_le)
  have hφ₁_int : Integrable φ₁ := ((Complex.integrable_stripPoissonKernel₁ hθ).const_mul _).mono'
    ((Complex.continuous_stripPoissonKernel₁ hθ).smul
      ((hsc_diff.continuous.comp (by fun_prop)).smul (map_continuous g.2))).aestronglyMeasurable
    (Eventually.of_forall hφ₁_le)
  have hdecomp : C.fstToSum (∫ t : ℝ, φ₀ t) + C.sndToSum (∫ t : ℝ, φ₁ t) = F θ := by
    rw [← C.fstToSum.integral_comp_comm hφ₀_int, ← C.sndToSum.integral_comp_comm hφ₁_int, hpoiss]
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    · simp only [φ₀, ContinuousLinearMap.map_smul_of_tower, map_smul, hF.apply_mul_I]
    · simp only [φ₁, ContinuousLinearMap.map_smul_of_tower, map_smul, hF.apply_one_add_mul_I]
  have hn₀ : ‖∫ t : ℝ, φ₀ t‖ ≤ (1 - θ) * s ^ θ * ‖g.1‖ :=
    (norm_integral_le_of_norm_le ((Complex.integrable_stripPoissonKernel₀ hθ).const_mul _)
      (Eventually.of_forall hφ₀_le)).trans_eq
      (by rw [MeasureTheory.integral_const_mul, Complex.integral_stripPoissonKernel₀ hθ]; ring)
  have hs_pow : s * s ^ (θ - 1) = s ^ θ := by
    rw [← Real.rpow_one_add' hs.le (by linarith [hθ.1]), add_sub_cancel]
  have hn₁ : s * ‖∫ t : ℝ, φ₁ t‖ ≤ θ * s ^ θ * ‖g.2‖ :=
    (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
      ((Complex.integrable_stripPoissonKernel₁ hθ).const_mul _) (Eventually.of_forall hφ₁_le))
      hs.le).trans_eq (by rw [MeasureTheory.integral_const_mul,
        Complex.integral_stripPoissonKernel₁ hθ]; linear_combination θ * ‖g.2‖ * hs_pow)
  refine (mul_le_mul_of_nonneg_left ((kFunctional_le hs.le hdecomp).trans (add_le_add hn₀ hn₁))
    (Real.rpow_nonneg hs.le _)).trans_eq ?_
  rw [show (1 - θ) * s ^ θ * ‖g.1‖ + θ * s ^ θ * ‖g.2‖ =
    s ^ θ * ((1 - θ) * ‖g.1‖ + θ * ‖g.2‖) by ring, ← mul_assoc, ← Real.rpow_add hs,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Trace-norm bound `s ^ (-θ) * K(s, F θ) ≤ ‖g‖` from `rpow_neg_mul_kFunctional_le`. -/
theorem IsStripFunction.rpow_neg_mul_kFunctional_le_norm {F : ℂ → C.SumSpace}
    {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} (hF : C.IsStripFunction F g) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {s : ℝ} (hs : 0 < s) : s ^ (-θ) * C.kFunctional s (F θ) ≤ ‖g‖ :=
  (hF.rpow_neg_mul_kFunctional_le hθ hs).trans
    (by nlinarith [norm_fst_le g, norm_snd_le g, hθ.1, hθ.2])

namespace ComplexMethodSpace

/-- For a compatible couple of complex Banach spaces and `θ ∈ (0, 1)`, the `(θ, ∞)` real-method
extended norm of any `u ∈ [X₀, X₁]_θ` is at most `‖u‖_{[X₀, X₁]_θ}`. -/
theorem kMethodENorm_top_toSum_le {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (u : C.ComplexMethodSpace θ) :
    C.kMethodENorm θ ∞ (toSum u) ≤ ENNReal.ofReal ‖u‖ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨g, rfl, hg⟩ := norm_lt_iff.1
    (lt_add_of_pos_right ‖u‖ (by exact_mod_cast hε : (0 : ℝ) < ε))
  rw [kMethodENorm_def, eLpNorm_exponent_top
    (aestronglyMeasurable_rpow_neg_mul_kFunctional θ _)]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound
    (C := ENNReal.ofReal ‖(g : C₀(ℝ, X₀) × C₀(ℝ, X₁))‖) ?_).trans ?_
  · filter_upwards [ae_pos_multHaar] with s hs
    rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (kFunctional_nonneg hs.le)),
      toSum_mk, stripEval_apply]
    exact ENNReal.ofReal_le_ofReal
      ((C.isStripFunction_stripFunction g).rpow_neg_mul_kFunctional_le_norm hθ hs)
  · exact (ENNReal.ofReal_le_ofReal hg.le).trans_eq
      (by rw [ENNReal.ofReal_add (norm_nonneg (mk θ g)) (by positivity : (0 : ℝ) ≤ ε),
        ENNReal.ofReal_coe_nnreal])

/-- Every element of `[X₀, X₁]_θ` (`θ ∈ (0, 1)`) belongs to `(X₀, X₁)_{θ, ∞}`. -/
theorem toSum_mem_kMethod_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (u : C.ComplexMethodSpace θ) :
    toSum u ∈ C.kMethod θ ∞ :=
  mem_kMethod_iff.2 ((kMethodENorm_top_toSum_le hθ u).trans_lt ENNReal.ofReal_lt_top)

/-- **Calderón–Lions contractive embedding `[X₀, X₁]_θ →L[ℂ] (X₀, X₁)_{θ, ∞}`.** -/
def toKMethodSpaceTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    C.ComplexMethodSpace θ →L[ℂ] C.KMethodSpace θ ∞ :=
  LinearMap.mkContinuous
    { toFun u := KMethodSpace.mk (toSum u) (toSum_mem_kMethod_top hθ u)
      map_add' u v := by ext; simp
      map_smul' c u := by ext; simp } 1 fun u ↦ by
    simpa [KMethodSpace.norm_mk] using
      ENNReal.toReal_le_of_le_ofReal (norm_nonneg u) (kMethodENorm_top_toSum_le hθ u)

@[simp, grind =] theorem toSumₗ_toKMethodSpaceTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : C.ComplexMethodSpace θ) : KMethodSpace.toSumₗ (toKMethodSpaceTop hθ u) = toSum u := by
  simp [toKMethodSpaceTop]

/-- Injectivity of `[X₀, X₁]_θ →L[ℂ] (X₀, X₁)_{θ, ∞}`. -/
theorem toKMethodSpaceTop_injective {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Function.Injective (toKMethodSpaceTop (C := C) hθ) := fun _ _ h ↦
  toSum_injective (by simpa using congrArg KMethodSpace.toSumₗ h)

/-- Pointwise norm contractivity `‖toKMethodSpaceTop hθ u‖ ≤ ‖u‖`. -/
theorem norm_toKMethodSpaceTop_le {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (u : C.ComplexMethodSpace θ) :
    ‖toKMethodSpaceTop hθ u‖ ≤ ‖u‖ := by
  rw [KMethodSpace.norm_def, toSumₗ_toKMethodSpaceTop]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u) (kMethodENorm_top_toSum_le hθ u)

/-- Operator-norm contractivity `‖toKMethodSpaceTop hθ‖ ≤ 1`. -/
theorem opNorm_toKMethodSpaceTop_le {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ‖(toKMethodSpaceTop hθ : C.ComplexMethodSpace θ →L[ℂ] C.KMethodSpace θ ∞)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_toKMethodSpaceTop_le hθ u

end ComplexMethodSpace

/-- Non-vacuity witness on a nontrivial complex Banach space `X`: at `θ = 1 / 2`, `[X, X]_{1/2}`
is nontrivial and `toKMethodSpaceTop` maps a nonzero element to a nonzero element. -/
theorem exists_ne_zero_toKMethodSpaceTop_refl (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] :
    ∃ u : (refl ℂ X).ComplexMethodSpace (1 / 2), u ≠ 0 ∧
      ComplexMethodSpace.toKMethodSpaceTop (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) u ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hmem : (x, x) ∈ (refl ℂ X).inter := by simp
  let u := ComplexMethodSpace.ofInter (1 / 2) ⟨(x, x), hmem⟩
  have hu0 : u ≠ 0 := fun h ↦ hx (by
    have hs := congrArg (refl ℂ X).sumSpaceEmbed (congrArg ComplexMethodSpace.toSum h)
    simpa [u, ComplexMethodSpace.toSum_ofInter (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)] using hs)
  exact ⟨u, hu0, fun h ↦ hu0 (ComplexMethodSpace.toKMethodSpaceTop_injective _ (by simpa using h))⟩

end Complete
end Couple
end TauCeti.CompatibleCouple
