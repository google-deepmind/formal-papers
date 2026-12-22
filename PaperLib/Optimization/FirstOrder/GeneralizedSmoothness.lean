module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Smoothness, the $q$-Transform, and Integral Descent Estimates

Hilbert-space theory of generalized $\ell$-smoothness for $C^2$ objectives `f : H → ℝ` controlled
by a continuous, nondecreasing, positive-on-`(0, ∞)` smoothness modulus `ℓ : ℝ → ℝ`, including the
sublinear power-law family `ℓ(g) = L₀ + L_p g ^ p` for `p ∈ [0, 1)` (without local Lipschitz
continuity at `0`), the $q$-transform and its convex inverse $q^{-1}$, integral gradient-difference
and function-increment estimates, directional and projected descent guarantees, and two-stage
telescoping complexity splits.

## Main declarations

- Moduli & smoothness: `Optimization.IsSmoothnessModulus`, `Optimization.powerModulus`,
  `Optimization.isSmoothnessModulus_powerModulus`, `Optimization.IsGeneralizedSmooth`,
  `Optimization.IsPowerSmooth`.
- $q$-transform & inverse: `Optimization.qTransform`, `Optimization.qInv`, monotonicity,
  continuity, derivatives, concavity/convexity, `Optimization.integral_le_half_mul_of_convexOn`,
  `Optimization.integral_qInv_qTransform`, `Optimization.mul_qTransform_sub_integral_qInv`.
- Core descent inequalities: `Optimization.chebyshev_integral_ge_of_antitoneOn`,
  `Optimization.norm_gradient_sub_le_qInv`, `Optimization.le_add_inner_add_integral_qInv`,
  `Optimization.descent_along_unit_dir`, `Optimization.half_mul_qTransform_le_integral_descent`,
  `Optimization.sq_div_two_mul_le_integral_descent_of_le`,
  `Optimization.sq_div_two_mul_le_integral_descent`,
  `Optimization.angle_certified_le_integral_descent`, `Optimization.projected_descent`.
- Two-stage split & witnesses: `Optimization.smoothPhi`, `Optimization.two_stage_small_sum`,
  `Optimization.two_stage_large_sum`, `Optimization.two_stage_small_inf'`,
  `Optimization.two_stage_small_exists`, `Optimization.two_stage_large_inf'`,
  `Optimization.two_stage_large_exists`, `Optimization.two_stage_additive_complexity`,
  `Optimization.two_stage_no_max_rate` (plus `p = 2 / 3`), and non-vacuity/sharpness witnesses.

## References

* Qi Zhang, Peiyao Xiao, Shaofeng Zou, Kaiyi Ji, *MGDA Converges under Generalized Smoothness,
  Provably*, arXiv:2405.19440 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Smoothness moduli and generalized smoothness predicates -/
section ModulusAndSmoothness
/-- A real function `ℓ : ℝ → ℝ` is a *smoothness modulus* if it is continuous, nondecreasing, and
nonnegative on `[0, ∞)`, strictly positive on `(0, ∞)`, and satisfies local integrability and
infinite total integral of `v ↦ (ℓ (a + v))⁻¹` on `[0, ∞)` for every `a ≥ 0`. -/
def IsSmoothnessModulus (ℓ : ℝ → ℝ) : Prop :=
  ContinuousOn ℓ (Ici 0) ∧ MonotoneOn ℓ (Ici 0) ∧ (∀ g, 0 ≤ g → 0 ≤ ℓ g) ∧
  (∀ g, 0 < g → 0 < ℓ g) ∧
  (∀ a, 0 ≤ a → ∀ s, 0 ≤ s → IntervalIntegrable (fun v ↦ (ℓ (a + v))⁻¹) volume 0 s) ∧
  (∀ a, 0 ≤ a → Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, (ℓ (a + v))⁻¹) atTop atTop)

/-- Definitional unfolding of `Optimization.IsSmoothnessModulus`. -/
theorem isSmoothnessModulus_def (ℓ : ℝ → ℝ) :
    IsSmoothnessModulus ℓ =
      (ContinuousOn ℓ (Ici 0) ∧ MonotoneOn ℓ (Ici 0) ∧ (∀ g, 0 ≤ g → 0 ≤ ℓ g) ∧
      (∀ g, 0 < g → 0 < ℓ g) ∧
      (∀ a, 0 ≤ a → ∀ s, 0 ≤ s → IntervalIntegrable (fun v ↦ (ℓ (a + v))⁻¹) volume 0 s) ∧
      (∀ a, 0 ≤ a → Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, (ℓ (a + v))⁻¹) atTop atTop)) := rfl

@[simp, grind =]
theorem isSmoothnessModulus_iff (ℓ : ℝ → ℝ) :
    IsSmoothnessModulus ℓ ↔
      ContinuousOn ℓ (Ici 0) ∧ MonotoneOn ℓ (Ici 0) ∧ (∀ g, 0 ≤ g → 0 ≤ ℓ g) ∧
      (∀ g, 0 < g → 0 < ℓ g) ∧
      (∀ a, 0 ≤ a → ∀ s, 0 ≤ s → IntervalIntegrable (fun v ↦ (ℓ (a + v))⁻¹) volume 0 s) ∧
      (∀ a, 0 ≤ a → Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, (ℓ (a + v))⁻¹) atTop atTop) := Iff.rfl

variable {ℓ : ℝ → ℝ}
theorem IsSmoothnessModulus.continuousOn (h : IsSmoothnessModulus ℓ) : ContinuousOn ℓ (Ici 0) := h.1

theorem IsSmoothnessModulus.monotoneOn (h : IsSmoothnessModulus ℓ) : MonotoneOn ℓ (Ici 0) := h.2.1

theorem IsSmoothnessModulus.nonneg (h : IsSmoothnessModulus ℓ) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ ℓ g := h.2.2.1 g hg

theorem IsSmoothnessModulus.pos (h : IsSmoothnessModulus ℓ) {g : ℝ} (hg : 0 < g) :
    0 < ℓ g := h.2.2.2.1 g hg

theorem IsSmoothnessModulus.intervalIntegrable (h : IsSmoothnessModulus ℓ) {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) :
    IntervalIntegrable (fun v ↦ (ℓ (a + v))⁻¹) volume 0 s := h.2.2.2.2.1 a ha s hs

theorem IsSmoothnessModulus.tendsto_atTop (h : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, (ℓ (a + v))⁻¹) atTop atTop := h.2.2.2.2.2 a ha

theorem IsSmoothnessModulus.intervalIntegrable_of_nonneg (h : IsSmoothnessModulus ℓ) {a s₁ s₂ : ℝ}
    (ha : 0 ≤ a) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    IntervalIntegrable (fun v ↦ (ℓ (a + v))⁻¹) volume s₁ s₂ :=
  (h.intervalIntegrable ha hs₁).symm.trans (h.intervalIntegrable ha hs₂)

/-- The power-law smoothness modulus `g ↦ L₀ + Lp * g ^ p`. -/
noncomputable def powerModulus (p L₀ Lp : ℝ) (g : ℝ) : ℝ := L₀ + Lp * g ^ p

/-- Definitional unfolding of `Optimization.powerModulus`. -/
theorem powerModulus_def (p L₀ Lp g : ℝ) : powerModulus p L₀ Lp g = L₀ + Lp * g ^ p := rfl

@[simp, grind =]
theorem powerModulus_apply (p L₀ Lp g : ℝ) : powerModulus p L₀ Lp g = L₀ + Lp * g ^ p := rfl

/-- Evaluation of `powerModulus` at `2 * g` for `0 ≤ g`. -/
theorem powerModulus_two_mul {p L₀ Lp g : ℝ} (hg : 0 ≤ g) :
    powerModulus p L₀ Lp (2 * g) = L₀ + 2 ^ p * Lp * g ^ p := by
  rw [powerModulus_apply, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hg]; ring

/-- Every sublinear power-law modulus `g ↦ L₀ + Lp * g ^ p` with `p ∈ [0, 1)`, `L₀, Lp ≥ 0`, and
`L₀ + Lp > 0` is a smoothness modulus. -/
theorem isSmoothnessModulus_powerModulus {p L₀ Lp : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (hpos : 0 < L₀ + Lp) :
    IsSmoothnessModulus (powerModulus p L₀ Lp) := by
  have hcont : ContinuousOn (powerModulus p L₀ Lp) (Ici 0) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hp0))).continuousOn
  have hmono : MonotoneOn (powerModulus p L₀ Lp) (Ici 0) := fun x hx _ _ hxy ↦
    add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hp0) hLp) L₀
  have hnonneg : ∀ g, 0 ≤ g → 0 ≤ powerModulus p L₀ Lp g := fun g hg ↦
    add_nonneg hL0 (mul_nonneg hLp (Real.rpow_nonneg hg p))
  have hstrict : ∀ g, 0 < g → 0 < powerModulus p L₀ Lp g := fun g hg ↦ by
    rcases eq_or_lt_of_le hL0 with rfl | hL0'
    · rw [powerModulus_apply, zero_add]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hg p)
    · exact add_pos_of_pos_of_nonneg hL0' (mul_nonneg hLp (Real.rpow_nonneg hg.le p))
  have hint : ∀ a, 0 ≤ a → ∀ s, 0 ≤ s →
      IntervalIntegrable (fun v ↦ (powerModulus p L₀ Lp (a + v))⁻¹) volume 0 s := fun a ha s hs ↦ by
    by_cases h0 : 0 < L₀ ∨ 0 < a
    · refine (ContinuousOn.inv₀
        (hcont.comp (continuous_const_add a).continuousOn fun _ hv ↦ by
          rw [uIcc_of_le hs] at hv; exact mem_Ici.mpr (by linarith [hv.1]))
        fun v hv ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hs] at hv
      rcases h0 with hL0' | ha'
      · exact (add_pos_of_pos_of_nonneg hL0'
          (mul_nonneg hLp (Real.rpow_nonneg (by linarith [hv.1]) p))).ne'
      · exact (hstrict (a + v) (by linarith [hv.1])).ne'
    · push Not at h0
      refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p)).const_mul
        Lp⁻¹).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun v hv ↦ ?_))
      rw [uIoc_of_le hs] at hv
      simp only [powerModulus_apply, le_antisymm h0.1 hL0, le_antisymm h0.2 ha, zero_add,
        mul_inv_rev, Real.rpow_neg hv.1.le, mul_comm]
  have htend : ∀ a, 0 ≤ a →
      Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, (powerModulus p L₀ Lp (a + v))⁻¹) atTop atTop :=
    fun a ha ↦ by
    have hlow : ∀ s ≥ 0, (L₀ + Lp)⁻¹ * Real.log ((a + s + 1) / (a + 1)) ≤
        ∫ v in (0 : ℝ)..s, (powerModulus p L₀ Lp (a + v))⁻¹ := fun s hs ↦ by
      have hlog : ∫ v in (0 : ℝ)..s, (a + v + 1)⁻¹ = Real.log ((a + s + 1) / (a + 1)) := by
        have hcomp : ∫ v in (0 : ℝ)..s, (a + v + 1)⁻¹ = ∫ u in (a + 1)..(a + 1 + s), u⁻¹ := by
          simpa [add_assoc, add_comm, add_left_comm] using
            intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u⁻¹) (a + 1) (a := 0) (b := s)
        rw [hcomp, integral_inv_of_pos (by linarith) (by linarith)]; ring_nf
      rw [← hlog, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
      have hcont_l : ContinuousOn (fun v : ℝ ↦ (L₀ + Lp)⁻¹ * (a + v + 1)⁻¹) (Icc 0 s) :=
        continuousOn_const.mul (((continuous_const_add a).add continuous_const).continuousOn.inv₀
          fun _ hv ↦ by dsimp; linarith [hv.1])
      refine setIntegral_mono_on (hcont_l.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hint a ha s hs).1 measurableSet_Ioc fun v hv ↦ ?_
      have hrp : (a + v) ^ p ≤ a + v + 1 := by
        rcases le_total (a + v) 1 with h1 | h1
        · calc (a + v) ^ p ≤ 1 ^ p := Real.rpow_le_rpow (by linarith [hv.1]) h1 hp0
            _ ≤ a + v + 1 := by rw [Real.one_rpow]; linarith [hv.1]
        · calc (a + v) ^ p ≤ (a + v) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hp1.le
            _ ≤ a + v + 1 := by rw [Real.rpow_one]; linarith
      rw [← mul_inv]
      refine inv_anti₀ (hstrict (a + v) (by linarith [hv.1])) ?_
      rw [powerModulus_apply]; nlinarith [mul_le_mul_of_nonneg_left hrp hLp, hv.1]
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hlow) ?_
    have hdiv : Tendsto (fun s : ℝ ↦ (a + s + 1) / (a + 1)) atTop atTop := by
      have : (fun s : ℝ ↦ (a + s + 1) / (a + 1)) = fun s ↦ (a + 1)⁻¹ * s + 1 := by
        ext s; field_simp [show a + 1 ≠ 0 by linarith]; ring
      exact this ▸ (tendsto_id.const_mul_atTop (inv_pos.mpr (by linarith))).atTop_add
        tendsto_const_nhds
    exact (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop (inv_pos.mpr hpos)
  exact ⟨hcont, hmono, hnonneg, hstrict, hint, htend⟩

section HilbertSmoothness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A `C²` function `f : H → ℝ` on a real Hilbert space `H` is *generalized `ℓ`-smooth* if the
operator norm of its Hessian satisfies `‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖` everywhere. -/
def IsGeneralizedSmooth (ℓ : ℝ → ℝ) (f : H → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖

/-- Definitional unfolding of `Optimization.IsGeneralizedSmooth`. -/
theorem isGeneralizedSmooth_def (ℓ : ℝ → ℝ) (f : H → ℝ) :
    IsGeneralizedSmooth ℓ f =
      (ContDiff ℝ 2 f ∧ ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖) := rfl

@[simp, grind =]
theorem isGeneralizedSmooth_iff (ℓ : ℝ → ℝ) (f : H → ℝ) :
    IsGeneralizedSmooth ℓ f ↔
      ContDiff ℝ 2 f ∧ ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖ := Iff.rfl

theorem IsGeneralizedSmooth.contDiff {ℓ : ℝ → ℝ} {f : H → ℝ} (h : IsGeneralizedSmooth ℓ f) :
    ContDiff ℝ 2 f := h.1

theorem IsGeneralizedSmooth.norm_fderiv_gradient_le {ℓ : ℝ → ℝ} {f : H → ℝ}
    (h : IsGeneralizedSmooth ℓ f) (x : H) : ‖fderiv ℝ (gradient f) x‖ ≤ ℓ ‖gradient f x‖ := h.2 x

/-- Monotonicity of `IsGeneralizedSmooth` in the modulus `ℓ`. -/
theorem IsGeneralizedSmooth.mono {ℓ₁ ℓ₂ : ℝ → ℝ} {f : H → ℝ} (h : IsGeneralizedSmooth ℓ₁ f)
    (hle : ∀ g, 0 ≤ g → ℓ₁ g ≤ ℓ₂ g) : IsGeneralizedSmooth ℓ₂ f :=
  ⟨h.1, fun x ↦ (h.2 x).trans (hle _ (norm_nonneg _))⟩

/-- A `C²` function `f : H → ℝ` is *`(p, L₀, Lp)`-smooth* if `p ∈ [0, 1)`, `L₀, Lp ≥ 0`, and `f` is
generalized smooth with respect to `powerModulus p L₀ Lp`. -/
def IsPowerSmooth (p L₀ Lp : ℝ) (f : H → ℝ) : Prop :=
  0 ≤ p ∧ p < 1 ∧ 0 ≤ L₀ ∧ 0 ≤ Lp ∧ IsGeneralizedSmooth (powerModulus p L₀ Lp) f

/-- Definitional unfolding of `Optimization.IsPowerSmooth`. -/
theorem isPowerSmooth_def (p L₀ Lp : ℝ) (f : H → ℝ) :
    IsPowerSmooth p L₀ Lp f =
      (0 ≤ p ∧ p < 1 ∧ 0 ≤ L₀ ∧ 0 ≤ Lp ∧ IsGeneralizedSmooth (powerModulus p L₀ Lp) f) := rfl

@[simp, grind =]
theorem isPowerSmooth_iff (p L₀ Lp : ℝ) (f : H → ℝ) :
    IsPowerSmooth p L₀ Lp f ↔
      0 ≤ p ∧ p < 1 ∧ 0 ≤ L₀ ∧ 0 ≤ Lp ∧ IsGeneralizedSmooth (powerModulus p L₀ Lp) f := Iff.rfl

theorem IsPowerSmooth.isGeneralizedSmooth {p L₀ Lp : ℝ} {f : H → ℝ}
    (h : IsPowerSmooth p L₀ Lp f) : IsGeneralizedSmooth (powerModulus p L₀ Lp) f := h.2.2.2.2
end HilbertSmoothness
end ModulusAndSmoothness

/-! ### The $q$-transform and its convex inverse $q^{-1}$ -/

section QTransformAndInverse

/-- The $q$-transform of a smoothness modulus `ℓ`:
`qTransform ℓ a s = ∫ v in 0..s, (ℓ (a + v))⁻¹`. -/
noncomputable def qTransform (ℓ : ℝ → ℝ) (a s : ℝ) : ℝ := ∫ v in (0 : ℝ)..s, (ℓ (a + v))⁻¹

/-- Definitional unfolding of `Optimization.qTransform`. -/
theorem qTransform_def (ℓ : ℝ → ℝ) (a s : ℝ) :
    qTransform ℓ a s = ∫ v in (0 : ℝ)..s, (ℓ (a + v))⁻¹ := rfl

@[simp, grind =]
theorem qTransform_zero (ℓ : ℝ → ℝ) (a : ℝ) : qTransform ℓ a 0 = 0 := intervalIntegral.integral_same

variable {ℓ : ℝ → ℝ}
/-- Nonnegativity of `qTransform ℓ a s` for `a, s ≥ 0`. -/
theorem qTransform_nonneg (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    0 ≤ qTransform ℓ a s :=
  intervalIntegral.integral_nonneg hs fun _ hv ↦ inv_nonneg.mpr (hℓ.nonneg (by linarith [hv.1]))

private lemma sub_div_le_qTransform_sub (hℓ : IsSmoothnessModulus ℓ) {a s t : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s < t) :
    (t - s) / ℓ (a + t) ≤ qTransform ℓ a t - qTransform ℓ a s := by
  have ht : 0 ≤ t := hs.trans hst.le
  have hsub : qTransform ℓ a t - qTransform ℓ a s = ∫ v in s..t, (ℓ (a + v))⁻¹ := by
    rw [qTransform_def, qTransform_def, sub_eq_iff_eq_add',
      intervalIntegral.integral_add_adjacent_intervals (hℓ.intervalIntegrable ha hs)
        (hℓ.intervalIntegrable_of_nonneg ha hs ht)]
  rw [hsub, intervalIntegral.integral_of_le hst.le,
    show (t - s) / ℓ (a + t) = ∫ _ in Ioc s t, (ℓ (a + t))⁻¹ by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst.le, div_eq_mul_inv]]
  exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hℓ.intervalIntegrable_of_nonneg ha hs ht).1 measurableSet_Ioc fun _ hv ↦
    inv_anti₀ (hℓ.pos (by linarith [hv.1]))
      (hℓ.monotoneOn (mem_Ici.mpr (by linarith [hv.1])) (mem_Ici.mpr (by linarith))
        (by linarith [hv.2]))

/-- Strict monotonicity of `s ↦ qTransform ℓ a s` on `[0, ∞)`. -/
theorem strictMonoOn_qTransform (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (qTransform ℓ a) (Ici 0) := fun s hs t _ hst ↦ by
  linarith [sub_div_le_qTransform_sub hℓ ha (mem_Ici.mp hs) hst,
    div_pos (sub_pos.mpr hst) (hℓ.pos (by linarith [mem_Ici.mp hs] : 0 < a + t))]

/-- Positivity of `qTransform ℓ a s` for `a ≥ 0` and `s > 0`. -/
theorem qTransform_pos (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    0 < qTransform ℓ a s := by
  simpa [qTransform_zero] using strictMonoOn_qTransform hℓ ha (le_refl 0) hs.le hs

/-- Monotonicity lower bound `s / ℓ (a + s) ≤ qTransform ℓ a s` for `a, s ≥ 0`. -/
theorem div_le_qTransform (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    s / ℓ (a + s) ≤ qTransform ℓ a s := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp
  · simpa [qTransform_zero] using sub_div_le_qTransform_sub hℓ ha (le_refl 0) hs'

/-- Lower bound `(ℓ (2 * a))⁻¹ ≤ qTransform ℓ a a / a` for `a > 0`. -/
theorem inv_le_qTransform_div (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 < a) :
    (ℓ (2 * a))⁻¹ ≤ qTransform ℓ a a / a := by
  have h := div_le_qTransform hℓ ha.le ha.le
  rw [show a + a = 2 * a by ring] at h; rwa [le_div_iff₀ ha, inv_mul_eq_div]

/-- Continuity of `s ↦ qTransform ℓ a s` on `[0, ∞)`. -/
theorem continuousOn_qTransform (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (qTransform ℓ a) (Ici 0) := fun s hs ↦ by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (hℓ.intervalIntegrable ha (by linarith [mem_Ici.mp hs] : 0 ≤ s + 1)) left_mem_uIcc
  rw [uIcc_of_le (by linarith [mem_Ici.mp hs] : (0 : ℝ) ≤ s + 1)] at hprim
  exact (hprim s ⟨mem_Ici.mp hs, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (s + 1), Iio_mem_nhds (by linarith), fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)

private lemma hasDerivAt_qTransform_of_Ioi (hℓ : IsSmoothnessModulus ℓ) {a s c : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hac : 0 ≤ a + c) (hcs : c < s) :
    HasDerivAt (qTransform ℓ a) (ℓ (a + s))⁻¹ s := by
  have hcont_Ioi : ContinuousOn (fun v ↦ (ℓ (a + v))⁻¹) (Ioi c) :=
    (hℓ.continuousOn.comp (continuous_const_add a).continuousOn
      fun _ hv ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hv])).inv₀
      fun _ hv ↦ (hℓ.pos (by linarith [mem_Ioi.mp hv])).ne'
  have hmeas : StronglyMeasurableAtFilter (fun v ↦ (ℓ (a + v))⁻¹) (𝓝 s) volume := by
    rw [← nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hcs)]
    exact hcont_Ioi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi s
  exact intervalIntegral.integral_hasDerivAt_right (hℓ.intervalIntegrable ha hs) hmeas
    (hcont_Ioi.continuousAt (Ioi_mem_nhds hcs))

/-- Derivative of `qTransform ℓ a` at any `s > 0`. -/
theorem hasDerivAt_qTransform (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    HasDerivAt (qTransform ℓ a) (ℓ (a + s))⁻¹ s :=
  hasDerivAt_qTransform_of_Ioi hℓ ha hs.le (by linarith) hs

/-- Derivative of `qTransform ℓ a` at any `s ≥ 0` when `a > 0`. -/
theorem hasDerivAt_qTransform_of_pos (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) : HasDerivAt (qTransform ℓ a) (ℓ (a + s))⁻¹ s :=
  hasDerivAt_qTransform_of_Ioi hℓ ha.le hs (c := -a) (by linarith) (by linarith)

/-- Right-hand derivative of `qTransform ℓ a` within `[0, ∞)` at any `s ≥ 0` with
`ℓ (a + s) > 0`. -/
theorem hasDerivWithinAt_qTransform (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hpos : 0 < ℓ (a + s)) :
    HasDerivWithinAt (qTransform ℓ a) (ℓ (a + s))⁻¹ (Ici 0) s := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hcont_Ici : ContinuousOn (fun v ↦ (ℓ (0 + v))⁻¹) (Ici 0) :=
        (hℓ.continuousOn.comp (continuous_const_add 0).continuousOn
          fun _ hv ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hv])).inv₀ fun _ hv ↦ by
            rcases eq_or_lt_of_le (mem_Ici.mp hv) with rfl | hv'
            · exact hpos.ne'
            · exact (hℓ.pos (by linarith)).ne'
      exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
        (hℓ.intervalIntegrable (le_refl 0) (le_refl 0))
        ((hcont_Ici.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((hcont_Ici 0 (le_refl 0)).mono Ioi_subset_Ici_self)
    · exact (hasDerivAt_qTransform_of_pos hℓ ha' (le_refl 0)).hasDerivWithinAt
  · exact (hasDerivAt_qTransform hℓ ha hs').hasDerivWithinAt

/-- Concavity of `s ↦ qTransform ℓ a s` on `[0, ∞)`. -/
theorem concaveOn_qTransform (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ (Ici 0) (qTransform ℓ a) := by
  have hanti : AntitoneOn (deriv (qTransform ℓ a)) (interior (Ici 0)) := by
    rw [interior_Ici]
    intro s hs t ht hst
    rw [(hasDerivAt_qTransform hℓ ha (mem_Ioi.mp hs)).deriv,
      (hasDerivAt_qTransform hℓ ha (mem_Ioi.mp ht)).deriv]
    exact inv_anti₀ (hℓ.pos (by linarith [mem_Ioi.mp hs]))
      (hℓ.monotoneOn (mem_Ici.mpr (by linarith [mem_Ioi.mp hs]))
        (mem_Ici.mpr (by linarith [mem_Ioi.mp ht])) (by linarith))
  exact hanti.concaveOn_of_deriv (convex_Ici 0) (continuousOn_qTransform hℓ ha) (by
    rw [interior_Ici]
    exact fun s hs ↦
      (hasDerivAt_qTransform hℓ ha (mem_Ioi.mp hs)).differentiableAt.differentiableWithinAt)

/-- Divergence of `qTransform ℓ a s` to `+∞` as `s → +∞`. -/
theorem tendsto_qTransform_atTop (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (qTransform ℓ a) atTop atTop := hℓ.tendsto_atTop ha

/-- Surjectivity of `qTransform ℓ a` from `[0, ∞)` onto `[0, ∞)`. -/
theorem surjOn_qTransform (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    SurjOn (qTransform ℓ a) (Ici 0) (Ici 0) := fun τ hτ ↦ by
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp (tendsto_qTransform_atTop hℓ ha) τ).exists_forall_of_atTop
  obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc (le_max_right M 0)
    ((continuousOn_qTransform hℓ ha).mono Icc_subset_Ici_self)
    (by rw [qTransform_zero]; exact ⟨hτ, hM _ (le_max_left M 0)⟩)
  exact ⟨s, hs.1, hqs⟩

/-- Average-slope antitonicity: `qTransform ℓ a s / s ≤ qTransform ℓ a r / r` for `0 < r ≤ s`. -/
theorem qTransform_div_antitone (hℓ : IsSmoothnessModulus ℓ) {a r s : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hrs : r ≤ s) :
    qTransform ℓ a s / s ≤ qTransform ℓ a r / r := by
  have hs : 0 < s := hr.trans_le hrs
  have hconc := (concaveOn_qTransform hℓ ha).2 (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hs.le)
    (sub_nonneg.mpr ((div_le_one hs).mpr hrs)) (div_nonneg hr.le hs.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, qTransform_zero, div_mul_cancel₀ _ hs.ne'] at hconc
  rw [div_le_div_iff₀ hs hr]
  have hmul := mul_le_mul_of_nonneg_right hconc hs.le
  rw [mul_assoc, mul_comm (qTransform ℓ a s) s, ← mul_assoc, div_mul_cancel₀ _ hs.ne'] at hmul
  linarith

/-- Inverse of `s ↦ qTransform ℓ a s` on `[0, ∞)`, extended by `0` on `(-∞, 0]`. -/
noncomputable def qInv (ℓ : ℝ → ℝ) (a τ : ℝ) : ℝ :=
  if 0 < τ then Function.invFunOn (qTransform ℓ a) (Ici 0) τ else 0

/-- Definitional unfolding of `Optimization.qInv`. -/
theorem qInv_def (ℓ : ℝ → ℝ) (a τ : ℝ) :
    qInv ℓ a τ = if 0 < τ then Function.invFunOn (qTransform ℓ a) (Ici 0) τ else 0 := rfl

/-- On `(-∞, 0]`, `qInv ℓ a τ = 0`. -/
theorem qInv_of_nonpos (ℓ : ℝ → ℝ) (a : ℝ) {τ : ℝ} (hτ : τ ≤ 0) : qInv ℓ a τ = 0 := by
  rw [qInv_def, ite_eq_right (not_lt.mpr hτ)]

@[simp, grind =]
theorem qInv_zero (ℓ : ℝ → ℝ) (a : ℝ) : qInv ℓ a 0 = 0 := qInv_of_nonpos ℓ a (le_refl 0)

/-- Nonnegativity of `qInv ℓ a τ` for `a ≥ 0` and all `τ : ℝ`. -/
theorem qInv_nonneg (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) (τ : ℝ) :
    0 ≤ qInv ℓ a τ := by
  rw [qInv_def]; split_ifs with hτ
  · exact Function.invFunOn_mem (surjOn_qTransform hℓ ha hτ.le)
  · exact le_refl 0

/-- Right-inverse identity `qTransform ℓ a (qInv ℓ a τ) = τ` for `a, τ ≥ 0`. -/
theorem qTransform_qInv (hℓ : IsSmoothnessModulus ℓ) {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    qTransform ℓ a (qInv ℓ a τ) = τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ'
  · simp
  · rw [qInv_def, ite_eq_left hτ']; exact Function.invFunOn_eq (surjOn_qTransform hℓ ha hτ)

/-- Left-inverse identity `qInv ℓ a (qTransform ℓ a s) = s` for `a, s ≥ 0`. -/
theorem qInv_qTransform (hℓ : IsSmoothnessModulus ℓ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    qInv ℓ a (qTransform ℓ a s) = s := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp
  · exact (strictMonoOn_qTransform hℓ ha).injOn (qInv_nonneg hℓ ha _) hs
      (qTransform_qInv hℓ ha (qTransform_pos hℓ ha hs').le)

/-- Order equivalence `qInv ℓ a τ ≤ s ↔ τ ≤ qTransform ℓ a s` for `a, τ, s ≥ 0`. -/
theorem qInv_le_iff (hℓ : IsSmoothnessModulus ℓ) {a τ s : ℝ}
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hs : 0 ≤ s) : qInv ℓ a τ ≤ s ↔ τ ≤ qTransform ℓ a s := by
  rw [← (strictMonoOn_qTransform hℓ ha).le_iff_le (qInv_nonneg hℓ ha τ) hs,
    qTransform_qInv hℓ ha hτ]

/-- Order equivalence `s ≤ qInv ℓ a τ ↔ qTransform ℓ a s ≤ τ` for `a, τ, s ≥ 0`. -/
theorem le_qInv_iff (hℓ : IsSmoothnessModulus ℓ) {a τ s : ℝ}
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hs : 0 ≤ s) : s ≤ qInv ℓ a τ ↔ qTransform ℓ a s ≤ τ := by
  rw [← (strictMonoOn_qTransform hℓ ha).le_iff_le hs (qInv_nonneg hℓ ha τ),
    qTransform_qInv hℓ ha hτ]

/-- Strict monotonicity of `τ ↦ qInv ℓ a τ` on `[0, ∞)`. -/
theorem strictMonoOn_qInv (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (qInv ℓ a) (Ici 0) := fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
  rw [← (strictMonoOn_qTransform hℓ ha).lt_iff_lt (qInv_nonneg hℓ ha τ₁) (qInv_nonneg hℓ ha τ₂),
    qTransform_qInv hℓ ha hτ₁, qTransform_qInv hℓ ha hτ₂]
  exact hlt

/-- Continuity of `τ ↦ qInv ℓ a τ` on `[0, ∞)`. -/
theorem continuousOn_qInv (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (qInv ℓ a) (Ici 0) := by
  rw [Metric.continuousOn_iff]; intro τ₀ hτ₀ ε hε
  set s₀ := qInv ℓ a τ₀; have hs₀ : 0 ≤ s₀ := qInv_nonneg hℓ ha τ₀
  have hsm := strictMonoOn_qTransform hℓ ha; have hsm_inv := strictMonoOn_qInv hℓ ha
  set τ_hi := qTransform ℓ a (s₀ + ε)
  have hτ_hi : τ₀ < τ_hi :=
    qTransform_qInv hℓ ha hτ₀ ▸ hsm hs₀ (mem_Ici.mpr (by linarith)) (by linarith)
  have hhi_of : ∀ {τ}, τ ∈ Ici (0 : ℝ) → τ < τ_hi → qInv ℓ a τ < s₀ + ε := fun hτ hlt ↦ by
    simpa [τ_hi, qInv_qTransform hℓ ha (by linarith : 0 ≤ s₀ + ε)] using
      hsm_inv hτ (mem_Ici.mpr (by linarith [mem_Ici.mp hτ₀])) hlt
  by_cases h0 : τ₀ = 0
  · refine ⟨τ_hi, by linarith, fun τ hτ hdist ↦ ?_⟩
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.mp hτ)] at hdist
    have hs₀_eq : s₀ = 0 := by simp [s₀, h0]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [qInv_nonneg hℓ ha τ], by linarith [hhi_of hτ hdist]⟩
  · have hs₀_pos : 0 < s₀ := by
      simpa [qInv_zero] using hsm_inv (le_refl 0) hτ₀ (lt_of_le_of_ne hτ₀ (Ne.symm h0))
    set s_lo := max 0 (s₀ - ε); have hs_lo : 0 ≤ s_lo := le_max_left _ _
    have hτ_lo : qTransform ℓ a s_lo < τ₀ :=
      qTransform_qInv hℓ ha hτ₀ ▸ hsm hs_lo hs₀ (max_lt hs₀_pos (by linarith))
    refine ⟨min (τ_hi - τ₀) (τ₀ - qTransform ℓ a s_lo), lt_min (by linarith) (by linarith),
      fun τ hτ hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hlo : s₀ - ε < qInv ℓ a τ := by
      have h1 := hsm_inv (qTransform_nonneg hℓ ha hs_lo) hτ
        (by linarith [min_le_right (τ_hi - τ₀) (τ₀ - qTransform ℓ a s_lo)])
      rw [qInv_qTransform hℓ ha hs_lo] at h1; exact (le_max_right 0 (s₀ - ε)).trans_lt h1
    have hhi : qInv ℓ a τ < s₀ + ε :=
      hhi_of hτ (by linarith [min_le_left (τ_hi - τ₀) (τ₀ - qTransform ℓ a s_lo)])
    exact ⟨by linarith, by linarith⟩

/-- Convexity of `τ ↦ qInv ℓ a τ` on `[0, ∞)`. -/
theorem convexOn_qInv (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Ici 0) (qInv ℓ a) := by
  refine ⟨convex_Ici 0, fun u hu v hv α β hα hβ hαβ ↦ ?_⟩
  have hsu := qInv_nonneg hℓ ha u; have hsv := qInv_nonneg hℓ ha v
  simp only [smul_eq_mul]
  rw [qInv_le_iff hℓ ha (add_nonneg (mul_nonneg hα hu) (mul_nonneg hβ hv))
    (add_nonneg (mul_nonneg hα hsu) (mul_nonneg hβ hsv))]
  simpa only [smul_eq_mul, qTransform_qInv hℓ ha hu, qTransform_qInv hℓ ha hv] using
    (concaveOn_qTransform hℓ ha).2 hsu hsv hα hβ hαβ

/-- Trapezoidal secant upper bound for a continuous convex function `φ` on `[0, ∞)` with `φ 0 = 0`:
`∫ τ in 0..z, φ τ ≤ z * φ z / 2` for every `z ≥ 0`. -/
theorem integral_le_half_mul_of_convexOn {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) φ)
    (h0 : φ 0 = 0) (hcont : ContinuousOn φ (Ici 0)) {z : ℝ} (hz : 0 ≤ z) :
    ∫ τ in (0 : ℝ)..z, φ τ ≤ z * φ z / 2 := by
  rcases eq_or_lt_of_le hz with rfl | hz'
  · simp
  · have hmono : ∫ τ in (0 : ℝ)..z, φ τ ≤ ∫ τ in (0 : ℝ)..z, (φ z / z) * τ := by
      refine intervalIntegral.integral_mono_on hz
        ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hz)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun τ hτ ↦ ?_
      have hsec := hconv.2 (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hz)
        (sub_nonneg.mpr ((div_le_one hz').mpr hτ.2)) (div_nonneg hτ.1 hz) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, h0, div_mul_cancel₀ _ hz'.ne'] at hsec
      linarith [show (τ / z) * φ z = (φ z / z) * τ by ring]
    rw [intervalIntegral.integral_const_mul, integral_id] at hmono
    linarith [show (φ z / z) * ((z ^ 2 - 0 ^ 2) / 2) = z * φ z / 2 by field_simp [hz'.ne']; ring]

private lemma continuousWithinAt_integral_left {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg : IntervalIntegrable g volume 0 b) :
    ContinuousWithinAt (fun t ↦ ∫ s in t..b, g s) (Ici 0) 0 := by
  have hc := (intervalIntegral.continuousOn_primitive_interval' hg right_mem_uIcc).neg
  rw [uIcc_of_le hb.le] at hc
  have hc' : ContinuousOn (fun t ↦ ∫ s in t..b, g s) (Icc 0 b) :=
    hc.congr fun x _ ↦ by simp only [Pi.neg_apply, intervalIntegral.integral_symm b x]
  exact (hc' 0 ⟨le_refl 0, hb.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio b, Iio_mem_nhds hb, fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)

/-- Change-of-variables identity
`∫ τ in 0..qTransform ℓ a b, qInv ℓ a τ = ∫ s in 0..b, s / ℓ (a + s)`
for every `a, b ≥ 0` (including the singular case `a = 0, ℓ 0 = 0`). -/
theorem integral_qInv_qTransform (hℓ : IsSmoothnessModulus ℓ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ τ in (0 : ℝ)..(qTransform ℓ a b), qInv ℓ a τ = ∫ s in (0 : ℝ)..b, s / ℓ (a + s) := by
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp
  · have heq : ∀ ε ∈ Ioo (0 : ℝ) b,
        ∫ τ in (qTransform ℓ a ε)..(qTransform ℓ a b), qInv ℓ a τ =
          ∫ s in ε..b, s / ℓ (a + s) := fun ε hε ↦ by
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := b)
        (f := qTransform ℓ a) (f' := fun s ↦ (ℓ (a + s))⁻¹) (g := qInv ℓ a)
        (fun s hs ↦ by
          rw [uIcc_of_le hε.2.le] at hs; exact hasDerivAt_qTransform hℓ ha (hε.1.trans_le hs.1))
        (by
          rw [uIcc_of_le hε.2.le]
          exact (hℓ.continuousOn.comp (continuous_const_add a).continuousOn
            fun _ hs ↦ mem_Ici.mpr (by linarith [hε.1, hs.1])).inv₀
            fun _ hs ↦ (hℓ.pos (by linarith [hε.1, hs.1])).ne')
        ((continuousOn_qInv hℓ ha).mono fun _ ⟨s, hs, hsq⟩ ↦ by
          rw [uIcc_of_le hε.2.le] at hs
          exact hsq ▸ qTransform_nonneg hℓ ha (hε.1.le.trans hs.1))
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hε.2.le] at hs
      simp only [Function.comp_apply, qInv_qTransform hℓ ha (hε.1.le.trans hs.1), div_eq_mul_inv]
    have hq0 : Tendsto (qTransform ℓ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [qTransform_zero] using
        ((continuousOn_qTransform hℓ ha) 0 (le_refl 0)).mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hq_tend : Tendsto (qTransform ℓ a) (𝓝[>] (0 : ℝ)) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hq0, eventually_nhdsWithin_of_forall fun _ hε ↦ qTransform_nonneg hℓ ha hε.le⟩
    have hlhs := (continuousWithinAt_integral_left (qTransform_pos hℓ ha hb')
      (((continuousOn_qInv hℓ ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        (qTransform_nonneg hℓ ha hb))).tendsto.comp hq_tend
    have hrhs := (continuousWithinAt_integral_left hb' (by
      simpa [div_eq_mul_inv, mul_comm] using
        (hℓ.intervalIntegrable ha hb).mul_continuousOn continuousOn_id)).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique
      (hlhs.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb') heq)) hrhs

/-- Integral descent identity
`b * qTransform ℓ a b - ∫ τ in 0..qTransform ℓ a b, qInv ℓ a τ = ∫ s in 0..b, (b - s) / ℓ (a + s)`
for `a, b ≥ 0`. -/
theorem mul_qTransform_sub_integral_qInv (hℓ : IsSmoothnessModulus ℓ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b * qTransform ℓ a b - ∫ τ in (0 : ℝ)..(qTransform ℓ a b), qInv ℓ a τ =
      ∫ s in (0 : ℝ)..b, (b - s) / ℓ (a + s) := by
  rw [integral_qInv_qTransform hℓ ha hb, qTransform_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hℓ.intervalIntegrable ha hb).const_mul b) (by
      simpa [div_eq_mul_inv, mul_comm] using
        (hℓ.intervalIntegrable ha hb).mul_continuousOn continuousOn_id)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
end QTransformAndInverse

/-! ### Chebyshev synchronous integral inequality and core descent estimates -/

section AnalyticInequalities
private lemma integral_sub_id (b : ℝ) : ∫ s in (0 : ℝ)..b, (b - s) = b ^ 2 / 2 := by
  have hid : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 b := continuous_id.intervalIntegrable 0 b
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_id]; ring

/-- **Chebyshev synchronous integral inequality** for antitone integrable functions on `[0, L]`. -/
theorem chebyshev_integral_ge_of_antitoneOn {φ h : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hφ : AntitoneOn φ (Icc 0 L)) (hh : AntitoneOn h (Icc 0 L))
    (hφ_int : IntervalIntegrable φ volume 0 L) (hh_int : IntervalIntegrable h volume 0 L)
    (hφh_int : IntervalIntegrable (fun u ↦ φ u * h u) volume 0 L) :
    (1 / L) * (∫ u in (0 : ℝ)..L, φ u) * (∫ u in (0 : ℝ)..L, h u) ≤
      ∫ u in (0 : ℝ)..L, φ u * h u := by
  set Iφh := ∫ u in (0 : ℝ)..L, φ u * h u; set Iφ := ∫ u in (0 : ℝ)..L, φ u
  set Ih := ∫ u in (0 : ℝ)..L, h u
  have hinner : ∀ v ∈ Icc (0 : ℝ) L,
      0 ≤ Iφh - h v * Iφ - φ v * Ih + L * (φ v * h v) := fun v hv ↦ by
    have hge := intervalIntegral.integral_nonneg (μ := volume)
      (f := fun u ↦ φ u * h u - h v * φ u - φ v * h u + φ v * h v) hL.le fun u hu ↦ by
      rw [show φ u * h u - h v * φ u - φ v * h u + φ v * h v = (φ u - φ v) * (h u - h v) by ring]
      rcases le_total u v with huv | hvu
      · exact mul_nonneg (sub_nonneg.mpr (hφ hu hv huv)) (sub_nonneg.mpr (hh hu hv huv))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hφ hv hu hvu)) (sub_nonpos.mpr (hh hv hu hvu))
    have hint1 := hφh_int.sub (hφ_int.const_mul (h v))
    rw [intervalIntegral.integral_add (hint1.sub (hh_int.const_mul (φ v))) intervalIntegrable_const,
      intervalIntegral.integral_sub hint1 (hh_int.const_mul (φ v)),
      intervalIntegral.integral_sub hφh_int (hφ_int.const_mul (h v)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge
    exact hge
  have houter := intervalIntegral.integral_nonneg (μ := volume) hL.le hinner
  have hintA := (intervalIntegrable_const (c := Iφh)).sub (hh_int.mul_const Iφ)
  rw [intervalIntegral.integral_add (hintA.sub (hφ_int.mul_const Ih)) (hφh_int.const_mul L),
    intervalIntegral.integral_sub hintA (hφ_int.mul_const Ih),
    intervalIntegral.integral_sub intervalIntegrable_const (hh_int.mul_const Iφ),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at houter
  calc (1 / L) * Iφ * Ih = (Iφ * Ih) / L := by ring
    _ ≤ (L * Iφh) / L := div_le_div_of_nonneg_right (by linarith) hL.le
    _ = Iφh := mul_div_cancel_left₀ Iφh hL.ne'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma contDiff_one_gradient {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hf.fderiv_right (by norm_num))

/-- **Gradient-difference estimate** under generalized smoothness: for every smoothness modulus `ℓ`,
generalized `ℓ`-smooth function `f : H → ℝ`, and `x, y : H`,
`‖gradient f y - gradient f x‖ ≤ qInv ℓ ‖gradient f x‖ ‖y - x‖`. -/
theorem norm_gradient_sub_le_qInv {ℓ : ℝ → ℝ} {f : H → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) (hf : IsGeneralizedSmooth ℓ f) (x y : H) :
    ‖gradient f y - gradient f x‖ ≤ qInv ℓ ‖gradient f x‖ ‖y - x‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  set R := ‖y - x‖; have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  set a := ‖gradient f x‖; have ha : 0 ≤ a := norm_nonneg _
  set u := R⁻¹ • (y - x); set γ : ℝ → H := fun t ↦ x + t • u
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ hR.ne']
  have hγR : γ R = y := by
    simp only [γ, u, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  set v : ℝ → ℝ := fun t ↦ ‖gradient f (γ t) - gradient f x‖
  have hgrad_c1 := contDiff_one_gradient hf.contDiff
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_c1.differentiable (by norm_num)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ u t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hv_cont : Continuous v := ((hgrad_diff.continuous.comp hγ_cont).sub continuous_const).norm
  have hhess_cont : Continuous (fun s ↦ fderiv ℝ (gradient f) (γ s) u) :=
    ((hgrad_c1.continuous_fderiv (by norm_num)).comp hγ_cont).clm_apply continuous_const
  have hreg : ∀ ε : ℝ, 0 < ε → qTransform ℓ a (v R + ε) - qTransform ℓ a ε ≤ R := fun ε hε ↦ by
    have hℓ_cont : Continuous (fun s ↦ ℓ (a + v s + ε)) :=
      hℓ.continuousOn.comp_continuous ((continuous_const.add hv_cont).add continuous_const)
        fun s ↦ mem_Ici.mpr (by linarith [norm_nonneg (gradient f (γ s) - gradient f x)])
    set φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ℓ (a + v s + ε)
    have hφ_nonneg : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht ↦
      intervalIntegral.integral_nonneg ht fun s _ ↦
        hℓ.nonneg (by linarith [norm_nonneg (gradient f (γ s) - gradient f x)])
    have hv_le_φ : ∀ t, 0 ≤ t → v t ≤ φ t := fun t ht ↦ by
      have hftc : gradient f (γ t) - gradient f x =
          ∫ s in (0 : ℝ)..t, fderiv ℝ (gradient f) (γ s) u := by
        simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hgrad_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s))
          (hhess_cont.intervalIntegrable 0 t)).symm
      calc v t = ‖∫ s in (0 : ℝ)..t, fderiv ℝ (gradient f) (γ s) u‖ := by rw [← hftc]
        _ ≤ ∫ s in (0 : ℝ)..t, ‖fderiv ℝ (gradient f) (γ s) u‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t, ℓ (a + v s + ε) :=
          intervalIntegral.integral_mono_on ht (hhess_cont.norm.intervalIntegrable 0 t)
            (hℓ_cont.intervalIntegrable 0 t) fun s _ ↦ by
            have htri : ‖gradient f (γ s)‖ ≤ a + v s := by
              have := norm_add_le (gradient f (γ s) - gradient f x) (gradient f x)
              rw [sub_add_cancel] at this; linarith
            calc ‖fderiv ℝ (gradient f) (γ s) u‖
                ≤ ‖fderiv ℝ (gradient f) (γ s)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
              _ ≤ ℓ ‖gradient f (γ s)‖ := by rw [hu, mul_one]; exact hf.norm_fderiv_gradient_le _
              _ ≤ ℓ (a + v s + ε) := hℓ.monotoneOn (mem_Ici.mpr (norm_nonneg _))
                  (mem_Ici.mpr (by linarith [norm_nonneg (gradient f (γ s) - gradient f x)]))
                  (by linarith)
    set Ψ : ℝ → ℝ := fun t ↦ qTransform ℓ a (φ t + ε) - qTransform ℓ a ε - t
    have hΨ_deriv : ∀ t ≥ 0,
        HasDerivAt Ψ ((ℓ (a + (φ t + ε)))⁻¹ * ℓ (a + v t + ε) - 1) t := fun t ht ↦
      (((hasDerivAt_qTransform hℓ ha (by linarith [hφ_nonneg t ht])).comp t
        ((hℓ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const ε)).sub_const _).sub
        (hasDerivAt_id t)
    have hΨ_anti : AntitoneOn Ψ (Icc 0 R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
        (fun t ht ↦ (hΨ_deriv t ht.1).continuousAt.continuousWithinAt)
        (by rw [interior_Icc]
            exact fun t ht ↦ (hΨ_deriv t ht.1.le).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hΨ_deriv t ht.1.le).deriv]
      have hratio : (ℓ (a + (φ t + ε)))⁻¹ * ℓ (a + v t + ε) ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one (hℓ.pos (by linarith [hφ_nonneg t ht.1.le]))]
        exact hℓ.monotoneOn
          (mem_Ici.mpr (by linarith [norm_nonneg (gradient f (γ t) - gradient f x)]))
          (mem_Ici.mpr (by linarith [hφ_nonneg t ht.1.le])) (by linarith [hv_le_φ t ht.1.le])
      linarith
    have hq_le : qTransform ℓ a (v R + ε) ≤ qTransform ℓ a (φ R + ε) :=
      (strictMonoOn_qTransform hℓ ha).monotoneOn
        (mem_Ici.mpr (by linarith [norm_nonneg (gradient f (γ R) - gradient f x)]))
        (mem_Ici.mpr (by linarith [hφ_nonneg R hR.le])) (by linarith [hv_le_φ R hR.le])
    linarith [hΨ_anti ⟨le_refl 0, hR.le⟩ ⟨hR.le, le_refl R⟩ hR.le,
      show Ψ 0 = 0 by simp [Ψ, φ]]
  have hvR : 0 ≤ v R := norm_nonneg _; have hcont_q := continuousOn_qTransform hℓ ha
  have hlim1 : Tendsto (fun ε ↦ qTransform ℓ a (v R + ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (qTransform ℓ a (v R))) :=
    (hcont_q (v R) hvR).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by have ht : Tendsto (fun ε : ℝ ↦ v R + ε) (𝓝[>] (0 : ℝ)) (𝓝 (v R + 0)) :=
            tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          rwa [add_zero] at ht,
       eventually_nhdsWithin_of_forall fun _ hε ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hε])⟩
  have hlim2 : Tendsto (fun ε ↦ qTransform ℓ a ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [qTransform_zero] using
      (hcont_q 0 (le_refl 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hle_R : qTransform ℓ a (v R) ≤ R :=
    le_of_tendsto (by simpa using hlim1.sub hlim2) (eventually_nhdsWithin_of_forall hreg)
  simpa [v, hγR] using (le_qInv_iff hℓ ha hR.le hvR).mpr hle_R

/-- **Integral function-increment estimate** under generalized smoothness: for every smoothness
modulus `ℓ`, generalized `ℓ`-smooth function `f : H → ℝ`, and `x, y : H`,
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + ∫ τ in 0..‖y - x‖, qInv ℓ ‖gradient f x‖ τ`. -/
theorem le_add_inner_add_integral_qInv {ℓ : ℝ → ℝ} {f : H → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) (hf : IsGeneralizedSmooth ℓ f) (x y : H) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + ∫ τ in (0 : ℝ)..‖y - x‖, qInv ℓ ‖gradient f x‖ τ := by
  by_cases hxy : x = y
  · subst hxy; simp
  set R := ‖y - x‖; have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  set a := ‖gradient f x‖; have ha : 0 ≤ a := norm_nonneg _
  set h : ℝ → H := fun t ↦ x + t • (y - x)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f (h t)) ⟪gradient f (h t), y - x⟫_ℝ t := fun t _ ↦ by
    have hf' := (hf.contDiff.differentiable (by norm_num) (h t)).hasGradientAt.hasFDerivAt
    have hc := hf'.comp_hasDerivAt t
      (by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x)
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hint_l : Continuous (fun t ↦ ⟪gradient f (h t), y - x⟫_ℝ) :=
    ((contDiff_one_gradient hf.contDiff).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc : f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradient f (h t), y - x⟫_ℝ := by
    simpa [h] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_l.intervalIntegrable 0 1)).symm
  have hq_cont_on : ContinuousOn (fun t ↦ qInv ℓ a (t * R) * R) (Icc 0 1) :=
    ((continuousOn_qInv hℓ ha).comp (continuous_id.mul continuous_const).continuousOn
      fun _ ht ↦ mem_Ici.mpr (by dsimp; exact mul_nonneg ht.1 hR.le)).mul continuousOn_const
  have hbound : f y - f x ≤
      ∫ t in (0 : ℝ)..1, (⟪gradient f x, y - x⟫_ℝ + qInv ℓ a (t * R) * R) := by
    rw [hftc]
    refine intervalIntegral.integral_mono_on (by norm_num) (hint_l.intervalIntegrable 0 1)
      ((continuousOn_const.add hq_cont_on).intervalIntegrable_of_Icc (by norm_num)) fun t ht ↦ ?_
    have hgd := norm_gradient_sub_le_qInv hℓ hf x (h t)
    rw [show ‖h t - x‖ = t * R by
      simp only [h, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, R]] at hgd
    have hsplit : ⟪gradient f (h t), y - x⟫_ℝ =
        ⟪gradient f x, y - x⟫_ℝ + ⟪gradient f (h t) - gradient f x, y - x⟫_ℝ := by
      rw [inner_sub_left]; ring
    linarith [real_inner_le_norm (gradient f (h t) - gradient f x) (y - x),
      mul_le_mul_of_nonneg_right hgd hR.le]
  have heval : ∫ t in (0 : ℝ)..1, (⟪gradient f x, y - x⟫_ℝ + qInv ℓ a (t * R) * R) =
      ⟪gradient f x, y - x⟫_ℝ + ∫ τ in (0 : ℝ)..R, qInv ℓ a τ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (hq_cont_on.intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_mul_const]
    have hchg := intervalIntegral.integral_comp_mul_right (fun τ ↦ qInv ℓ a τ) hR.ne'
      (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hchg; rw [hchg]; field_simp [hR.ne']
  linarith

/-- **Descent along a unit direction**: for `‖d‖ = 1`, `b = ⟪gradient f x, d⟫_ℝ ≥ 0`, and
`η = qTransform ℓ ‖gradient f x‖ b`, stepping `x - η • d` achieves
`f (x - η • d) ≤ f x - ∫ s in 0..b, (b - s) / ℓ (‖gradient f x‖ + s)`. -/
theorem descent_along_unit_dir {ℓ : ℝ → ℝ} {f : H → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) (hf : IsGeneralizedSmooth ℓ f)
    (x d : H) (hd : ‖d‖ = 1) (hb : 0 ≤ ⟪gradient f x, d⟫_ℝ) :
    let b := ⟪gradient f x, d⟫_ℝ
    let η := qTransform ℓ ‖gradient f x‖ b
    f (x - η • d) ≤ f x - ∫ s in (0 : ℝ)..b, (b - s) / ℓ (‖gradient f x‖ + s) := by
  intro b η
  have hη : 0 ≤ η := qTransform_nonneg hℓ (norm_nonneg _) hb
  have hinc := le_add_inner_add_integral_qInv hℓ hf x (x - η • d)
  have hdiff : x - η • d - x = -(η • d) := by abel
  rw [show ‖x - η • d - x‖ = η by
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, hd, mul_one],
      show ⟪gradient f x, x - η • d - x⟫_ℝ = -(b * η) by
        rw [hdiff, inner_neg_right, real_inner_smul_right]; ring] at hinc
  linarith [mul_qTransform_sub_integral_qInv hℓ (norm_nonneg (gradient f x)) hb]

/-- **Chebyshev steepest-descent lower bound**:
`(a / 2) * qTransform ℓ a a ≤ ∫ s in 0..a, (a - s) / ℓ (a + s)` for every `a > 0`. -/
theorem half_mul_qTransform_le_integral_descent {ℓ : ℝ → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 < a) :
    (a / 2) * qTransform ℓ a a ≤ ∫ s in (0 : ℝ)..a, (a - s) / ℓ (a + s) := by
  have hh_int := hℓ.intervalIntegrable ha.le ha.le
  have hcheb := chebyshev_integral_ge_of_antitoneOn ha (fun _ _ _ _ hst ↦ by linarith)
    (fun _ hs _ ht hst ↦ inv_anti₀ (hℓ.pos (by linarith [hs.1]))
      (hℓ.monotoneOn (mem_Ici.mpr (by linarith [hs.1])) (mem_Ici.mpr (by linarith [ht.1]))
        (by linarith)))
    ((continuous_sub_left a).intervalIntegrable 0 a) hh_int
    (by simpa [mul_comm] using hh_int.mul_continuousOn (continuous_sub_left a).continuousOn)
  rw [integral_sub_id a, ← qTransform_def,
    show ∫ s in (0 : ℝ)..a, (a - s) * (ℓ (a + s))⁻¹ = ∫ s in (0 : ℝ)..a, (a - s) / ℓ (a + s) from
      intervalIntegral.integral_congr fun _ _ ↦ (div_eq_mul_inv _ _).symm] at hcheb
  linarith [show (1 / a) * (a ^ 2 / 2) * qTransform ℓ a a = (a / 2) * qTransform ℓ a a by
    field_simp [ha.ne']]

/-- **Monotonicity descent lower bound** for any `0 ≤ b ≤ a` with `a > 0`:
`b ^ 2 / (2 * ℓ (2 * a)) ≤ ∫ s in 0..b, (b - s) / ℓ (a + s)`. -/
theorem sq_div_two_mul_le_integral_descent_of_le {ℓ : ℝ → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    b ^ 2 / (2 * ℓ (2 * a)) ≤ ∫ s in (0 : ℝ)..b, (b - s) / ℓ (a + s) := by
  have hmono : ∫ s in (0 : ℝ)..b, (b - s) / ℓ (2 * a) ≤
      ∫ s in (0 : ℝ)..b, (b - s) / ℓ (a + s) :=
    intervalIntegral.integral_mono_on hb0
      (((continuous_sub_left b).div_const _).intervalIntegrable 0 b)
      (by simpa [div_eq_mul_inv, mul_comm] using
        (hℓ.intervalIntegrable ha.le hb0).mul_continuousOn (continuous_sub_left b).continuousOn)
      fun _ hs ↦ div_le_div_of_nonneg_left (sub_nonneg.mpr hs.2) (hℓ.pos (by linarith [hs.1]))
        (hℓ.monotoneOn (mem_Ici.mpr (by linarith [hs.1])) (mem_Ici.mpr (by linarith))
          (by linarith [hs.2]))
  rw [intervalIntegral.integral_div, integral_sub_id b] at hmono
  linarith [show b ^ 2 / 2 / ℓ (2 * a) = b ^ 2 / (2 * ℓ (2 * a)) by ring]

/-- **Monotonicity steepest-descent lower bound**:
`a ^ 2 / (2 * ℓ (2 * a)) ≤ ∫ s in 0..a, (a - s) / ℓ (a + s)` for `a > 0`. -/
theorem sq_div_two_mul_le_integral_descent {ℓ : ℝ → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 < a) :
    a ^ 2 / (2 * ℓ (2 * a)) ≤ ∫ s in (0 : ℝ)..a, (a - s) / ℓ (a + s) :=
  sq_div_two_mul_le_integral_descent_of_le hℓ ha ha.le (le_refl a)

/-- **Angle-certified directional descent lower bound**: for `a > 0`, `c ≥ 0`, `c * a ≤ b ≤ a`,
`c ^ 2 * a ^ 2 / (4 * ℓ (2 * a)) ≤ ∫ s in 0..b, (b - s) / ℓ (a + s)`. -/
theorem angle_certified_le_integral_descent {ℓ : ℝ → ℝ}
    (hℓ : IsSmoothnessModulus ℓ) {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hcb : c * a ≤ b) (hba : b ≤ a) :
    c ^ 2 * a ^ 2 / (4 * ℓ (2 * a)) ≤ ∫ s in (0 : ℝ)..b, (b - s) / ℓ (a + s) := by
  have hℓpos : 0 < ℓ (2 * a) := hℓ.pos (by linarith)
  calc c ^ 2 * a ^ 2 / (4 * ℓ (2 * a))
      ≤ b ^ 2 / (4 * ℓ (2 * a)) :=
        div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hc ha.le]) (by positivity)
    _ ≤ b ^ 2 / (2 * ℓ (2 * a)) := by
        have : 0 ≤ b ^ 2 / (4 * ℓ (2 * a)) := by positivity
        linarith [show b ^ 2 / (2 * ℓ (2 * a)) = 2 * (b ^ 2 / (4 * ℓ (2 * a))) by ring]
    _ ≤ ∫ s in (0 : ℝ)..b, (b - s) / ℓ (a + s) :=
        sq_div_two_mul_le_integral_descent_of_le hℓ ha ((mul_nonneg hc ha.le).trans hcb) hba

/-- **Projected descent lemma** under generalized smoothness: for closed convex `Ω : Set H`,
`x ∈ Ω`, `g = gradient f x`, `a = ‖g‖`, step `γ = if a = 0 then 0 else qTransform ℓ a a / a`,
projected iterate `x⁺ = metricProj Ω (x - γ • g)`, and gradient mapping
`G = if γ = 0 then 0 else γ⁻¹ • (x - x⁺)`, one has `f x⁺ ≤ f x - (γ / 2) * ‖G‖ ^ 2`. -/
theorem projected_descent {ℓ : ℝ → ℝ} {f : H → ℝ} {Ω : Set H}
    (hℓ : IsSmoothnessModulus ℓ) (hf : IsGeneralizedSmooth ℓ f)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) :
    let g := gradient f x
    let a := ‖g‖
    let γ := if a = 0 then 0 else qTransform ℓ a a / a
    let x' := metricProj Ω (x - γ • g)
    let G := if γ = 0 then 0 else γ⁻¹ • (x - x')
    f x' ≤ f x - (γ / 2) * ‖G‖ ^ 2 := by
  intro g a γ x' G
  by_cases ha0 : a = 0
  · simp [x', G, show γ = 0 from ite_eq_left ha0, metricProj_eq_self hx]
  · have ha : 0 < a := lt_of_le_of_ne (norm_nonneg g) (Ne.symm ha0)
    have hγ_eq : γ = qTransform ℓ a a / a := ite_eq_right ha0
    have hγ : 0 < γ := hγ_eq ▸ div_pos (qTransform_pos hℓ ha.le ha) ha
    have hstep : x' - x = -(γ • G) := by
      rw [show G = γ⁻¹ • (x - x') from ite_eq_right hγ.ne', smul_smul,
        mul_inv_cancel₀ hγ.ne', one_smul]; abel
    set r := ‖G‖
    by_cases hr0 : r = 0
    · simp [sub_eq_zero.mp (by rw [hstep, norm_eq_zero.mp hr0, smul_zero, neg_zero]), hr0]
    · have hr : 0 < r := lt_of_le_of_ne (norm_nonneg G) (Ne.symm hr0)
      have hnorm_step : ‖x' - x‖ = γ * r := by
        rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      have hinner : ⟪g, x' - x⟫_ℝ ≤ -(γ * r ^ 2) :=
        (inner_neg_smul_metricProj_le hclosed hconv hx g hγ).trans_eq
          (by rw [hnorm_step]; field_simp [hγ.ne'])
      have hlip : γ * r ≤ γ * a := by
        have h1 := (lipschitzWith_one_metricProj Ω).dist_le_mul (x - γ • g) x
        rw [metricProj_eq_self hx, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          show x - γ • g - x = -(γ • g) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hγ] at h1
        rwa [← hnorm_step]
      have hqinv_le : qInv ℓ a (γ * r) ≤ r :=
        (qInv_le_iff hℓ ha.le (mul_nonneg hγ.le hr.le) hr.le).mpr
          ((le_div_iff₀ hr).mp (hγ_eq ▸ qTransform_div_antitone hℓ ha.le hr
            (le_of_mul_le_mul_left hlip hγ)))
      have hint_le : ∫ τ in (0 : ℝ)..(γ * r), qInv ℓ a τ ≤ (γ / 2) * r ^ 2 :=
        (integral_le_half_mul_of_convexOn (convexOn_qInv hℓ ha.le) (qInv_zero ℓ a)
          (continuousOn_qInv hℓ ha.le) (mul_nonneg hγ.le hr.le)).trans
          (by nlinarith [mul_nonneg hγ.le hr.le])
      have hinc := le_add_inner_add_integral_qInv hℓ hf x x'
      rw [hnorm_step] at hinc; linarith
end AnalyticInequalities

/-! ### Stationarity potential and two-stage telescoping complexity splits -/
section TwoStageTelescoping
/-- Stationarity potential `Φ_ℓ(a) = a² / ℓ(2 a)` for `a ≠ 0`, with explicit zero convention
`Φ_ℓ(0) = 0`. -/
noncomputable def smoothPhi (ℓ : ℝ → ℝ) (a : ℝ) : ℝ := if a = 0 then 0 else a ^ 2 / ℓ (2 * a)

/-- Definitional unfolding of `Optimization.smoothPhi`. -/
theorem smoothPhi_def (ℓ : ℝ → ℝ) (a : ℝ) :
    smoothPhi ℓ a = if a = 0 then 0 else a ^ 2 / ℓ (2 * a) := rfl

@[simp, grind =]
theorem smoothPhi_zero (ℓ : ℝ → ℝ) : smoothPhi ℓ 0 = 0 := ite_eq_left rfl

/-- Evaluation of `smoothPhi` at a nonzero argument. -/
theorem smoothPhi_of_ne_zero (ℓ : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    smoothPhi ℓ a = a ^ 2 / ℓ (2 * a) := ite_eq_right ha

/-- Nonnegativity of `smoothPhi ℓ a` for a smoothness modulus `ℓ` and `a ≥ 0`. -/
theorem smoothPhi_nonneg {ℓ : ℝ → ℝ} (hℓ : IsSmoothnessModulus ℓ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ smoothPhi ℓ a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · rw [smoothPhi_of_ne_zero ℓ ha0]; exact div_nonneg (sq_nonneg a) (hℓ.nonneg (by linarith))

/-- Evaluation of `smoothPhi (powerModulus p L₀ Lp) a` for `a > 0`. -/
theorem smoothPhi_powerModulus_of_pos {p L₀ Lp a : ℝ} (ha : 0 < a) :
    smoothPhi (powerModulus p L₀ Lp) a = a ^ 2 / (L₀ + 2 ^ p * Lp * a ^ p) := by
  rw [smoothPhi_of_ne_zero _ ha.ne', powerModulus_two_mul ha.le]

section SplitBounds
variable {p L₀ Lp C : ℝ} {a : ℕ → ℝ} {T : ℕ}
private lemma sum_smoothPhi_filter_le (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ t ∈ (Finset.range T).filter P, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ ↦ by
    rcases eq_or_lt_of_le (ha t) with h | h
    · simp [← h]
    · rw [smoothPhi_powerModulus_of_pos h]; positivity).trans hsum

private lemma powerDen_pos (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (hpos : 0 < L₀ + Lp) {g : ℝ}
    (hg : 0 < g) : 0 < L₀ + 2 ^ p * Lp * g ^ p := by
  rcases eq_or_lt_of_le hL0 with rfl | hL0'
  · have : 0 < Lp := by linarith
    positivity
  · positivity

/-- **Two-stage telescoping split (small-gradient regime)**: summing `a t ^ 2` over the
small-gradient iterations `2 ^ p * Lp * (a t) ^ p ≤ L₀` is bounded by `2 * L₀ * C`. -/
theorem two_stage_small_sum (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (hpos : 0 < L₀ + Lp)
    (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C) :
    ∑ t ∈ (Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀), (a t) ^ 2 ≤
      2 * L₀ * C := by
  classical
  set S := (Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)
  calc ∑ t ∈ S, (a t) ^ 2
      ≤ ∑ t ∈ S, 2 * L₀ * smoothPhi (powerModulus p L₀ Lp) (a t) :=
        Finset.sum_le_sum fun t ht ↦ by
          have hcond : 2 ^ p * Lp * (a t) ^ p ≤ L₀ := (Finset.mem_filter.mp ht).2
          rcases eq_or_lt_of_le (ha t) with hat0 | hat
          · simp [← hat0]
          · rw [smoothPhi_powerModulus_of_pos hat, mul_div_assoc',
              le_div_iff₀ (powerDen_pos hL0 hLp hpos hat)]; nlinarith [sq_nonneg (a t)]
    _ = 2 * L₀ * ∑ t ∈ S, smoothPhi (powerModulus p L₀ Lp) (a t) := (Finset.mul_sum ..).symm
    _ ≤ 2 * L₀ * C := mul_le_mul_of_nonneg_left
        (sum_smoothPhi_filter_le hL0 hLp ha hsum _) (by linarith)

/-- **Two-stage telescoping split (large-gradient regime)**: summing `(a t) ^ (2 - p)` over the
large-gradient iterations `L₀ < 2 ^ p * Lp * (a t) ^ p` is bounded by `2 ^ (1 + p) * Lp * C`. -/
theorem two_stage_large_sum (hp1 : p < 1) (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C) :
    ∑ t ∈ (Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p), (a t) ^ (2 - p) ≤
      2 ^ (1 + p) * Lp * C := by
  classical
  set Lset := (Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)
  have h2pow : (2 : ℝ) ^ (1 + p) = 2 * 2 ^ p := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  calc ∑ t ∈ Lset, (a t) ^ (2 - p)
      ≤ ∑ t ∈ Lset, 2 ^ (1 + p) * Lp * smoothPhi (powerModulus p L₀ Lp) (a t) :=
        Finset.sum_le_sum fun t ht ↦ by
          have hcond : L₀ < 2 ^ p * Lp * (a t) ^ p := (Finset.mem_filter.mp ht).2
          rcases eq_or_lt_of_le (ha t) with hat0 | hat
          · rw [← hat0, Real.zero_rpow (by linarith : (2 : ℝ) - p ≠ 0), smoothPhi_zero, mul_zero]
          · rw [smoothPhi_powerModulus_of_pos hat, mul_div_assoc', le_div_iff₀ (by linarith)]
            have hpow : (a t) ^ (2 - p) * (a t) ^ p = (a t) ^ 2 := by
              rw [← Real.rpow_add hat, sub_add_cancel, Real.rpow_two]
            calc (a t) ^ (2 - p) * (L₀ + 2 ^ p * Lp * (a t) ^ p)
                ≤ (a t) ^ (2 - p) * (2 ^ (1 + p) * Lp * (a t) ^ p) :=
                  mul_le_mul_of_nonneg_left (by rw [h2pow]; linarith) (Real.rpow_nonneg hat.le _)
              _ = 2 ^ (1 + p) * Lp * (a t) ^ 2 := by rw [← hpow]; ring
    _ = 2 ^ (1 + p) * Lp * ∑ t ∈ Lset, smoothPhi (powerModulus p L₀ Lp) (a t) :=
        (Finset.mul_sum ..).symm
    _ ≤ 2 ^ (1 + p) * Lp * C := mul_le_mul_of_nonneg_left
        (sum_smoothPhi_filter_le hL0 hLp ha hsum _) (by positivity)

/-- Regime-specific minimum bound on the small-gradient set `S_T` (when nonempty). -/
theorem two_stage_small_inf' (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (hpos : 0 < L₀ + Lp)
    (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C)
    (hne : ((Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)).Nonempty) :
    ((Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)).inf' hne a ≤
      Real.sqrt (2 * L₀ * C /
        ((Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)).card) := by
  set S := (Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀); set m := S.inf' hne a
  have hm : 0 ≤ m := (Finset.le_inf'_iff hne a).mpr fun t _ ↦ ha t
  have hsq : (S.card : ℝ) * m ^ 2 ≤ 2 * L₀ * C := by
    calc (S.card : ℝ) * m ^ 2 = ∑ _t ∈ S, m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, (a t) ^ 2 := Finset.sum_le_sum fun t ht ↦
          pow_le_pow_left₀ hm (Finset.inf'_le a ht) 2
      _ ≤ 2 * L₀ * C := two_stage_small_sum hL0 hLp hpos ha hsum
  have hdiv : m ^ 2 ≤ 2 * L₀ * C / S.card :=
    (le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)).mpr (by linarith)
  simpa [Real.sqrt_sq hm] using Real.sqrt_le_sqrt hdiv

/-- Existential witness on the small-gradient set `S_T` (when nonempty). -/
theorem two_stage_small_exists (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (hpos : 0 < L₀ + Lp)
    (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C)
    (hne : ((Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)).Nonempty) :
    ∃ t ∈ (Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀),
      a t ≤ Real.sqrt (2 * L₀ * C /
        ((Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)).card) := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' hne a
  exact ⟨t, ht, hmin ▸ two_stage_small_inf' hL0 hLp hpos ha hsum hne⟩

/-- Regime-specific minimum bound on the large-gradient set `L_T` (when nonempty). -/
theorem two_stage_large_inf' (hp1 : p < 1) (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C)
    (hne : ((Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)).Nonempty) :
    ((Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)).inf' hne a ≤
      (2 ^ (1 + p) * Lp * C /
        ((Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)).card) ^
          (1 / (2 - p)) := by
  set Lset := (Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)
  set m := Lset.inf' hne a
  have hm : 0 ≤ m := (Finset.le_inf'_iff hne a).mpr fun t _ ↦ ha t
  have h2mp : 0 < 2 - p := by linarith
  have hpow : (Lset.card : ℝ) * m ^ (2 - p) ≤ 2 ^ (1 + p) * Lp * C := by
    calc (Lset.card : ℝ) * m ^ (2 - p)
        = ∑ _t ∈ Lset, m ^ (2 - p) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Lset, (a t) ^ (2 - p) := Finset.sum_le_sum fun t ht ↦
          Real.rpow_le_rpow hm (Finset.inf'_le a ht) h2mp.le
      _ ≤ 2 ^ (1 + p) * Lp * C := two_stage_large_sum hp1 hL0 hLp ha hsum
  have hdiv : m ^ (2 - p) ≤ 2 ^ (1 + p) * Lp * C / Lset.card :=
    (le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)).mpr (by linarith)
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hm _) hdiv (div_nonneg zero_le_one h2mp.le)
  rwa [← Real.rpow_mul hm, mul_one_div_cancel h2mp.ne', Real.rpow_one] at hinv

/-- Existential witness on the large-gradient set `L_T` (when nonempty). -/
theorem two_stage_large_exists (hp1 : p < 1) (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C)
    (hne : ((Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)).Nonempty) :
    ∃ t ∈ (Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p),
      a t ≤ (2 ^ (1 + p) * Lp * C /
        ((Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)).card) ^
          (1 / (2 - p)) := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' hne a
  exact ⟨t, ht, hmin ▸ two_stage_large_inf' hp1 hL0 hLp ha hsum hne⟩

/-- **Additive complexity bound** from the two-stage telescoping split: if `T ≥ 1` and
`2 * L₀ * C / ε ^ 2 + 2 ^ (1 + p) * Lp * C / ε ^ (2 - p) ≤ T`, then `∃ t < T, a t ≤ ε`. -/
theorem two_stage_additive_complexity {ε : ℝ} (hp1 : p < 1) (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp)
    (hpos : 0 < L₀ + Lp) (hC : 0 ≤ C) (hε : 0 < ε) (hT : 1 ≤ T) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C)
    (hcomp : 2 * L₀ * C / ε ^ 2 + 2 ^ (1 + p) * Lp * C / ε ^ (2 - p) ≤ T) :
    ∃ t < T, a t ≤ ε := by
  classical
  by_contra h; push Not at h
  set S := (Finset.range T).filter (fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)
  set Lset := (Finset.range T).filter (fun t ↦ L₀ < 2 ^ p * Lp * (a t) ^ p)
  have hpart : S.card + Lset.card = T := by
    simpa only [Finset.card_range, not_le] using Finset.card_filter_add_card_filter_not
      (s := Finset.range T) (p := fun t ↦ 2 ^ p * Lp * (a t) ^ p ≤ L₀)
  have hS_lt : S.Nonempty → (S.card : ℝ) < 2 * L₀ * C / ε ^ 2 := fun hSne ↦
    (lt_div_iff₀ (sq_pos_of_pos hε)).mpr ((by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hSne fun t ht ↦
        pow_lt_pow_left₀ (h t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)) hε.le (by norm_num)
      : (S.card : ℝ) * ε ^ 2 < ∑ t ∈ S, (a t) ^ 2).trans_le
      (two_stage_small_sum hL0 hLp hpos ha hsum))
  have hL_lt : Lset.Nonempty → (Lset.card : ℝ) < 2 ^ (1 + p) * Lp * C / ε ^ (2 - p) :=
    fun hLne ↦ (lt_div_iff₀ (Real.rpow_pos_of_pos hε _)).mpr ((by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hLne fun t ht ↦
        Real.rpow_lt_rpow hε.le (h t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))
          (by linarith)
      : (Lset.card : ℝ) * ε ^ (2 - p) < ∑ t ∈ Lset, (a t) ^ (2 - p)).trans_le
      (two_stage_large_sum hp1 hL0 hLp ha hsum))
  have hT_eq : (T : ℝ) = (S.card : ℝ) + (Lset.card : ℝ) := by exact_mod_cast hpart.symm
  by_cases hSne : S.Nonempty
  · by_cases hLne : Lset.Nonempty
    · linarith [hS_lt hSne, hL_lt hLne]
    · have hL0' : (Lset.card : ℝ) = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hLne]
      linarith [hS_lt hSne, show 0 ≤ 2 ^ (1 + p) * Lp * C / ε ^ (2 - p) by positivity]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hLne : Lset.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hLe ↦ by
      rw [hSe, hLe, Finset.card_empty] at hpart; omega
    have hS0' : (S.card : ℝ) = 0 := by simp [hSe]
    linarith [hL_lt hLne, show 0 ≤ 2 * L₀ * C / ε ^ 2 by positivity]

/-- **Explicit no-max convergence rate** from the two-stage telescoping split for `T ≥ 1`:
`∃ t < T, a t ≤ √(4 L₀ C / T) + (2 ^ (2 + p) Lp C / T) ^ (1 / (2 - p))`. -/
theorem two_stage_no_max_rate (hp0 : 0 ≤ p) (hp1 : p < 1) (hL0 : 0 ≤ L₀) (hLp : 0 ≤ Lp)
    (hpos : 0 < L₀ + Lp) (hC : 0 ≤ C) (hT : 1 ≤ T) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus p L₀ Lp) (a t) ≤ C) :
    ∃ t < T, a t ≤ Real.sqrt (4 * L₀ * C / T) +
      (2 ^ (2 + p) * Lp * C / T) ^ (1 / (2 - p)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have h2mp : 0 < 2 - p := by linarith
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · refine ⟨0, by omega, ?_⟩
    have hnonneg : ∀ t ∈ Finset.range T, 0 ≤ smoothPhi (powerModulus p L₀ Lp) (a t) := fun t _ ↦
      smoothPhi_nonneg (isSmoothnessModulus_powerModulus hp0 hp1 hL0 hLp hpos) (ha t)
    have hphi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
      (le_antisymm hsum (Finset.sum_nonneg hnonneg)) 0 (Finset.mem_range.mpr (by omega))
    have ha0 : a 0 = 0 := by
      by_contra hne
      have hgt : 0 < a 0 := lt_of_le_of_ne (ha 0) (Ne.symm hne)
      rw [smoothPhi_powerModulus_of_pos hgt] at hphi0
      exact (div_pos (sq_pos_of_pos hgt) (powerDen_pos hL0 hLp hpos hgt)).ne' hphi0
    rw [ha0]; positivity
  · set ε₁ := Real.sqrt (4 * L₀ * C / T)
    set ε₂ := (2 ^ (2 + p) * Lp * C / T) ^ (1 / (2 - p)); set ε := ε₁ + ε₂
    have hε₁ : 0 ≤ ε₁ := Real.sqrt_nonneg _; have hε₂ : 0 ≤ ε₂ := Real.rpow_nonneg (by positivity) _
    have hε_pos : 0 < ε := by
      rcases eq_or_lt_of_le hL0 with rfl | hL0'
      · have : 0 < Lp := by linarith
        linarith [Real.rpow_pos_of_pos (by positivity : 0 < 2 ^ (2 + p) * Lp * C / T) (1 / (2 - p))]
      · linarith [Real.sqrt_pos.mpr (by positivity : 0 < 4 * L₀ * C / T)]
    have h1 : 2 * L₀ * C / ε ^ 2 ≤ (T : ℝ) / 2 := by
      rcases eq_or_lt_of_le hL0 with rfl | hL0'
      · simp only [mul_zero, zero_mul, zero_div]; positivity
      · have hsq : 4 * L₀ * C / T ≤ ε ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ hε₁ (by linarith) 2)
        rw [div_le_iff₀ (sq_pos_of_pos hε_pos)]; linarith [(div_le_iff₀ hT_pos).mp hsq]
    have h2 : 2 ^ (1 + p) * Lp * C / ε ^ (2 - p) ≤ (T : ℝ) / 2 := by
      rcases eq_or_lt_of_le hLp with rfl | hLp'
      · simp only [mul_zero, zero_mul, zero_div]; positivity
      · have hpow : 2 ^ (2 + p) * Lp * C / T ≤ ε ^ (2 - p) :=
          (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2mp.ne', Real.rpow_one] :
            2 ^ (2 + p) * Lp * C / T = ε₂ ^ (2 - p)).trans_le
            (Real.rpow_le_rpow hε₂ (by linarith) h2mp.le)
        have h2p : (2 : ℝ) ^ (2 + p) = 2 * 2 ^ (1 + p) := by
          rw [show (2 : ℝ) + p = 1 + (1 + p) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hε_pos _)]
        have := (div_le_iff₀ hT_pos).mp hpow; rw [h2p] at this; linarith
    exact two_stage_additive_complexity hp1 hL0 hLp hpos hC hε_pos hT ha hsum (by linarith)

end SplitBounds
/-- Exact `p = 2 / 3` specialization of `two_stage_large_sum`. -/
theorem two_stage_large_sum_two_thirds {L₀ L23 C : ℝ} {a : ℕ → ℝ} {T : ℕ}
    (hL0 : 0 ≤ L₀) (hL23 : 0 ≤ L23) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus (2 / 3) L₀ L23) (a t) ≤ C) :
    ∑ t ∈ (Finset.range T).filter (fun t ↦ L₀ < 2 ^ ((2 : ℝ) / 3) * L23 * (a t) ^ ((2 : ℝ) / 3)),
      (a t) ^ ((4 : ℝ) / 3) ≤ 2 ^ ((5 : ℝ) / 3) * L23 * C := by
  simpa only [show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num,
    show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] using
    two_stage_large_sum (p := (2 : ℝ) / 3) (by norm_num) hL0 hL23 ha hsum

/-- Exact `p = 2 / 3` specialization of `two_stage_additive_complexity`. -/
theorem two_stage_additive_complexity_two_thirds {L₀ L23 C ε : ℝ} {a : ℕ → ℝ} {T : ℕ}
    (hL0 : 0 ≤ L₀) (hL23 : 0 ≤ L23) (hpos : 0 < L₀ + L23) (hC : 0 ≤ C) (hε : 0 < ε)
    (hT : 1 ≤ T) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus (2 / 3) L₀ L23) (a t) ≤ C)
    (hcomp : 2 * L₀ * C / ε ^ 2 + 2 ^ ((5 : ℝ) / 3) * L23 * C / ε ^ ((4 : ℝ) / 3) ≤ T) :
    ∃ t < T, a t ≤ ε :=
  two_stage_additive_complexity (p := (2 : ℝ) / 3) (by norm_num) hL0 hL23 hpos hC hε hT ha hsum
    (by simpa only [show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num,
      show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num] using hcomp)

/-- Exact `p = 2 / 3` specialization of `two_stage_no_max_rate`. -/
theorem two_stage_no_max_rate_two_thirds {L₀ L23 C : ℝ} {a : ℕ → ℝ} {T : ℕ}
    (hL0 : 0 ≤ L₀) (hL23 : 0 ≤ L23) (hpos : 0 < L₀ + L23) (hC : 0 ≤ C)
    (hT : 1 ≤ T) (ha : ∀ t, 0 ≤ a t)
    (hsum : ∑ t ∈ Finset.range T, smoothPhi (powerModulus (2 / 3) L₀ L23) (a t) ≤ C) :
    ∃ t < T, a t ≤ Real.sqrt (4 * L₀ * C / T) +
      (2 ^ ((8 : ℝ) / 3) * L23 * C / T) ^ ((3 : ℝ) / 4) := by
  simpa only [show (2 : ℝ) + 2 / 3 = 8 / 3 by norm_num,
    show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num] using
    two_stage_no_max_rate (p := (2 : ℝ) / 3) (by norm_num) (by norm_num) hL0 hL23 hpos hC hT ha
      hsum
end TwoStageTelescoping

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Positive smoothness-modulus witness: `powerModulus (2 / 3) 0 1` satisfies `IsSmoothnessModulus`
even though `L₀ = 0` and local Lipschitz continuity fails at `0`. -/
theorem isSmoothnessModulus_powerModulus_two_thirds :
    IsSmoothnessModulus (powerModulus (2 / 3) 0 1) :=
  isSmoothnessModulus_powerModulus (by norm_num) (by norm_num) (le_refl 0) (by norm_num)
    (by norm_num)

/-- Negative smoothness-modulus witness: the linear modulus `g ↦ g` fails `IsSmoothnessModulus`
because `v ↦ v⁻¹` is not integrable near `0`. -/
theorem not_isSmoothnessModulus_id : ¬ IsSmoothnessModulus (fun g : ℝ ↦ g) := fun h ↦ by
  have hint := h.intervalIntegrable (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [zero_add] at hint
  rcases intervalIntegrable_inv_iff.mp hint with h01 | h0
  · norm_num at h01
  · exact h0 (by simp)

private lemma gradient_quartic : gradient (fun x : ℝ ↦ x ^ 4 / 4) = fun x : ℝ ↦ x ^ 3 := by
  ext x; rw [gradient_eq_deriv']
  exact (by convert (hasDerivAt_pow 4 x).div_const (4 : ℝ) using 1; ring :
    HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (x ^ 3) x).deriv

private lemma norm_fderiv_gradient_quartic (x : ℝ) :
    ‖fderiv ℝ (gradient (fun t : ℝ ↦ t ^ 4 / 4)) x‖ = 3 * x ^ 2 := by
  rw [gradient_quartic, (show HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x by
    simpa using hasDerivAt_pow 3 x).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Positive generalized-smoothness witness on `ℝ`: the quartic `x ↦ x ^ 4 / 4` satisfies
`IsPowerSmooth (2 / 3) 0 3` with exact Hessian-gradient equality `3 x² = 3 |x³|^(2/3)`. -/
theorem isPowerSmooth_quartic : IsPowerSmooth (2 / 3) 0 3 (fun x : ℝ ↦ x ^ 4 / 4) := by
  refine ⟨by norm_num, by norm_num, le_refl 0, by norm_num,
    (contDiff_id.pow 4).div_const 4, fun x ↦ ?_⟩
  rw [norm_fderiv_gradient_quartic, gradient_quartic, powerModulus_apply, zero_add,
    Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast |x| 3, ← Real.rpow_mul (abs_nonneg x)]
  norm_num

/-- Sharpness witness: the quartic `x ↦ x ^ 4 / 4` does not satisfy classical `L`-smoothness
`IsPowerSmooth 0 L 0` for any `L : ℝ`. -/
theorem not_isPowerSmooth_zero_quartic (L : ℝ) :
    ¬ IsPowerSmooth 0 L 0 (fun x : ℝ ↦ x ^ 4 / 4) := fun h ↦ by
  have hle := h.isGeneralizedSmooth.norm_fderiv_gradient_le (max L 0 + 1)
  rw [norm_fderiv_gradient_quartic, powerModulus_apply, zero_mul, add_zero] at hle
  nlinarith [le_max_right L 0, le_max_left L 0]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic `x ↦ (1 / 2) * ‖x‖ ^ 2` satisfies
classical `1`-smoothness `IsPowerSmooth 0 1 0`. -/
theorem isPowerSmooth_half_norm_sq :
    IsPowerSmooth 0 1 0 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have hgrad : gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = id := by
    refine funext fun x ↦ ?_
    have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    have hclm : (1 / 2 : ℝ) • (fderivInnerCLM ℝ (id x, id x) ∘L
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v x]
      ring
    rw [hclm] at h1; dsimp only [id_eq] at h1; rw [← heq] at h1
    simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient
  refine ⟨le_refl 0, by norm_num, by norm_num, le_refl 0,
    heq ▸ contDiff_const.mul (contDiff_id.inner ℝ contDiff_id), fun x ↦ ?_⟩
  rw [hgrad, fderiv_id, ContinuousLinearMap.norm_id, powerModulus_apply, zero_mul, add_zero]
end Witnesses
end Optimization
