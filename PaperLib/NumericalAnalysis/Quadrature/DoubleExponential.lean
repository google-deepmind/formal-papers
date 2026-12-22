module

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Takahasi–Mori Double Exponential (`tanh-sinh`) Quadrature

Takahasi–Mori double-exponential (`tanh-sinh`) map $\psi(t) = \tanh(\frac{\pi}{2}\sinh t)$ on
$(-1, 1)$ and $(a, b)$, cancellation-free endpoint distance $\delta(t)$ and overflow-free weight
identities, improper Lebesgue change-of-variables without endpoint boundedness or continuity,
double-exponential tail bounds for algebraic endpoint singularities, complex strip holomorphicity
for $d < \frac{\pi}{2}$, Takahasi–Mori error bounds via `Quadrature.sincQuadInf` and
`Quadrature.sincQuadTrunc`, and regularity witnesses.

## Main declarations

- `Quadrature.deUnitMap`, `Quadrature.deUnitDeriv`, `Quadrature.deUnitDist`,
  `Quadrature.deAbscissa`, `Quadrature.deWeight`, `Quadrature.contDiff_deWeight`,
  `Quadrature.deUnitOrderIso`, `Quadrature.range_deAbscissa`.
- `Quadrature.one_add_deUnitMap_eq_deUnitDist_of_nonpos`,
  `Quadrature.one_sub_deUnitMap_eq_deUnitDist_of_nonneg`,
  `Quadrature.deAbscissa_eq_left_add_of_nonpos`, `Quadrature.deAbscissa_eq_right_sub_of_nonneg`,
  `Quadrature.deAbscissa_eq_piecewise_deUnitDist`, `Quadrature.inv_cosh_sq_eq_deUnitDist_mul`.
- `Quadrature.integrable_deUnitDeriv`, `Quadrature.integral_deUnitDeriv`,
  `Quadrature.integral_deWeight`, `Quadrature.integrable_dePullback_iff`,
  `Quadrature.integral_dePullback_eq_intervalIntegral`.
- `Quadrature.deQuadTrunc`, `Quadrature.deQuadInf`, `Quadrature.deUnitDist_le_two_mul_exp`,
  `Quadrature.deUnitDeriv_le_two_pi_cosh_mul_exp`,
  `Quadrature.abs_dePullback_le_of_algSingularity`,
  `Quadrature.summable_dePullback_of_algSingularity`,
  `Quadrature.abs_deQuadInf_sub_deQuadTrunc_le_of_algSingularity`.
- `Quadrature.deComplexUnitMap`, `Quadrature.deComplexAbscissa`, `Quadrature.deComplexWeight`,
  `Quadrature.cosh_pi_div_two_mul_sinh_ne_zero`, `Quadrature.differentiableOn_deComplexUnitMap`,
  `Quadrature.continuousOn_deComplexUnitMap`,
  `Quadrature.abs_intervalIntegral_sub_deQuadInf_le_of_hasBiExpStripDecay`,
  `Quadrature.abs_intervalIntegral_sub_deQuadTrunc_le_of_hasBiExpStripDecay`,
  `Quadrature.abs_intervalIntegral_sub_deQuadTrunc_le_takahasiMori`.
- `Quadrature.exists_hasBiExpStripDecay_deComplexWeight`,
  `Quadrature.abs_sub_deQuadTrunc_const_one_le`, `Quadrature.tendsto_deQuadTrunc_const_one`,
  `Quadrature.integral_dePullback_inv_sqrt_zero_one`, `Quadrature.not_continuous_dePullback_step`.

## References

* Tomonori Kouya, *Performance Evaluation of an Adaptive Quadrature and a Double Exponential
  Formula Using Arbitrary-Precision Floating-Point Arithmetic*, arXiv:2608.13187 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Quadrature

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Real

/-! ### Real double-exponential (`tanh-sinh`) change of variables -/

/-- Unit-interval Takahasi–Mori map $\psi(t) = \tanh(\frac{\pi}{2} \sinh t)$. -/
def deUnitMap (t : ℝ) : ℝ := Real.tanh (Real.pi / 2 * Real.sinh t)

/-- Derivative $\psi'(t) = \frac{\frac{\pi}{2} \cosh t}{\cosh^2(\frac{\pi}{2} \sinh t)}$. -/
def deUnitDeriv (t : ℝ) : ℝ :=
  (Real.pi / 2 * Real.cosh t) / (Real.cosh (Real.pi / 2 * Real.sinh t)) ^ 2

/-- Cancellation-free endpoint distance
$\delta(t) = \frac{2}{1 + \exp(2 |\frac{\pi}{2}\sinh t|)}$. -/
def deUnitDist (t : ℝ) : ℝ := 2 / (1 + Real.exp (2 * |Real.pi / 2 * Real.sinh t|))

/-- Double-exponential abscissa $x_{a, b}(t) = \frac{a + b}{2} + \frac{b - a}{2}\psi(t)$. -/
def deAbscissa (a b t : ℝ) : ℝ := (a + b) / 2 + (b - a) / 2 * deUnitMap t

/-- Double-exponential quadrature weight $w_{a, b}(t) = \frac{b - a}{2}\psi'(t)$. -/
def deWeight (a b t : ℝ) : ℝ := (b - a) / 2 * deUnitDeriv t

theorem deUnitMap_def (t : ℝ) : deUnitMap t = Real.tanh (Real.pi / 2 * Real.sinh t) := rfl

theorem deUnitDeriv_def (t : ℝ) : deUnitDeriv t =
    (Real.pi / 2 * Real.cosh t) / (Real.cosh (Real.pi / 2 * Real.sinh t)) ^ 2 := rfl

theorem deUnitDist_def (t : ℝ) :
    deUnitDist t = 2 / (1 + Real.exp (2 * |Real.pi / 2 * Real.sinh t|)) := rfl

theorem deAbscissa_def (a b t : ℝ) :
    deAbscissa a b t = (a + b) / 2 + (b - a) / 2 * deUnitMap t := rfl

theorem deWeight_def (a b t : ℝ) : deWeight a b t = (b - a) / 2 * deUnitDeriv t := rfl

@[simp, grind =] theorem deUnitMap_zero : deUnitMap 0 = 0 := by simp [deUnitMap]

@[simp, grind =] theorem deUnitMap_neg (t : ℝ) : deUnitMap (-t) = -deUnitMap t := by
  simp [deUnitMap]

@[simp, grind =] theorem deUnitDeriv_neg (t : ℝ) : deUnitDeriv (-t) = deUnitDeriv t := by
  simp [deUnitDeriv]

@[simp, grind =] theorem deUnitDist_zero : deUnitDist 0 = 1 := by norm_num [deUnitDist]

@[simp, grind =] theorem deUnitDist_neg (t : ℝ) : deUnitDist (-t) = deUnitDist t := by
  simp [deUnitDist]

@[simp, grind =] theorem deAbscissa_zero (a b : ℝ) : deAbscissa a b 0 = (a + b) / 2 := by
  simp [deAbscissa]

@[simp, grind =] theorem deWeight_neg (a b t : ℝ) : deWeight a b (-t) = deWeight a b t := by
  simp [deWeight]

/-- `deUnitMap t` lies strictly inside $(-1, 1)$ for every $t \in \mathbb{R}$. -/
theorem deUnitMap_mem_Ioo (t : ℝ) : deUnitMap t ∈ Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- `deUnitDeriv t` is strictly positive for every $t \in \mathbb{R}$. -/
theorem deUnitDeriv_pos (t : ℝ) : 0 < deUnitDeriv t :=
  div_pos (mul_pos (div_pos Real.pi_pos zero_lt_two) (Real.cosh_pos t))
    (pow_pos (Real.cosh_pos _) 2)

/-- `deUnitDist t` is strictly positive for every $t \in \mathbb{R}$. -/
theorem deUnitDist_pos (t : ℝ) : 0 < deUnitDist t := by rw [deUnitDist_def]; positivity

/-- `deUnitDist t` is at most $1$ for every $t \in \mathbb{R}$. -/
theorem deUnitDist_le_one (t : ℝ) : deUnitDist t ≤ 1 := by
  rw [deUnitDist_def, div_le_one (by positivity)]
  linarith [Real.one_le_exp (show 0 ≤ 2 * |Real.pi / 2 * Real.sinh t| by positivity)]

/-- For $a < b$, `deAbscissa a b t` lies strictly in $(a, b)$ for all $t \in \mathbb{R}$. -/
theorem deAbscissa_mem_Ioo {a b : ℝ} (hab : a < b) (t : ℝ) : deAbscissa a b t ∈ Ioo a b := by
  have h := deUnitMap_mem_Ioo t
  rw [deAbscissa_def, mem_Ioo] at *; exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

/-- For $a < b$, `deWeight a b t` is strictly positive for all $t \in \mathbb{R}$. -/
theorem deWeight_pos {a b : ℝ} (hab : a < b) (t : ℝ) : 0 < deWeight a b t :=
  mul_pos (div_pos (sub_pos.mpr hab) zero_lt_two) (deUnitDeriv_pos t)

/-- `deUnitMap` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_deUnitMap : StrictMono deUnitMap :=
  Real.tanh_strictMono.comp
    ((strictMono_mul_left_of_pos (div_pos Real.pi_pos zero_lt_two)).comp Real.sinh_strictMono)

/-- For $a < b$, `deAbscissa a b` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_deAbscissa {a b : ℝ} (hab : a < b) : StrictMono (deAbscissa a b) :=
  fun _ _ h ↦ by
    rw [deAbscissa_def, deAbscissa_def]
    linarith [mul_lt_mul_of_pos_left (strictMono_deUnitMap h)
      (div_pos (sub_pos.mpr hab) zero_lt_two)]

/-- `deUnitMap t` tends to $1$ as $t \to +\infty$. -/
theorem tendsto_deUnitMap_atTop : Tendsto deUnitMap atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp
    (Real.sinhOrderIso.tendsto_atTop.const_mul_atTop' (div_pos Real.pi_pos zero_lt_two))

/-- `deUnitMap t` tends to $-1$ as $t \to -\infty$. -/
theorem tendsto_deUnitMap_atBot : Tendsto deUnitMap atBot (𝓝 (-1)) := by
  simpa [deUnitMap_neg, Function.comp_def] using
    (tendsto_deUnitMap_atTop.comp tendsto_neg_atBot_atTop).neg

/-- `deUnitMap` has derivative `deUnitDeriv t` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_deUnitMap (t : ℝ) : HasDerivAt deUnitMap (deUnitDeriv t) t :=
  ((Real.hasDerivAt_tanh (Real.pi / 2 * Real.sinh t)).comp t
    ((Real.hasDerivAt_sinh t).const_mul (Real.pi / 2))).congr_deriv (by rw [deUnitDeriv_def]; ring)

/-- `deAbscissa a b` has derivative `deWeight a b t` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_deAbscissa (a b t : ℝ) : HasDerivAt (deAbscissa a b) (deWeight a b t) t := by
  rw [funext (deAbscissa_def a b), deWeight_def]
  exact ((hasDerivAt_deUnitMap t).const_mul ((b - a) / 2)).const_add ((a + b) / 2)

/-- `deUnitMap` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_deUnitMap {n : WithTop ℕ∞} : ContDiff ℝ n deUnitMap :=
  Real.contDiff_tanh.comp (contDiff_const.mul Real.contDiff_sinh)

/-- `deAbscissa a b` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_deAbscissa {n : WithTop ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (deAbscissa a b) :=
  contDiff_const.add (contDiff_const.mul contDiff_deUnitMap)

/-- `deWeight a b` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_deWeight {n : WithTop ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (deWeight a b) := by
  rw [funext (deWeight_def a b), funext deUnitDeriv_def]
  exact contDiff_const.mul ((contDiff_const.mul Real.contDiff_cosh).div
    ((Real.contDiff_cosh.comp (contDiff_const.mul Real.contDiff_sinh)).pow 2)
    fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')

private lemma continuous_deWeight (a b : ℝ) : Continuous (deWeight a b) :=
  (contDiff_deWeight (n := 1) a b).continuous

/-- Order isomorphism $\mathbb{R} \simeq_o (-1, 1)$ induced by `deUnitMap`, with explicit inverse
$y \mapsto \mathrm{arsinh}\!\left(\frac{2}{\pi} \cdot \frac{1}{2} \ln\frac{1 + y}{1 - y}\right)$. -/
def deUnitOrderIso : ℝ ≃o Ioo (-1 : ℝ) 1 where
  toFun t := ⟨deUnitMap t, deUnitMap_mem_Ioo t⟩
  invFun y := Real.arsinh (2 / Real.pi * (Real.log ((1 + (y : ℝ)) / (1 - (y : ℝ))) / 2))
  left_inv t := by
    dsimp only
    have hlog : Real.log ((1 + deUnitMap t) / (1 - deUnitMap t)) / 2 =
        Real.artanh (deUnitMap t) := by
      rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self (deUnitMap_mem_Ioo t))]; ring
    rw [hlog, deUnitMap_def, Real.artanh_tanh,
      show 2 / Real.pi * (Real.pi / 2 * Real.sinh t) = Real.sinh t by
        field_simp [Real.pi_ne_zero], Real.arsinh_sinh]
  right_inv y := by
    ext; dsimp only
    have hlog : Real.log ((1 + (y : ℝ)) / (1 - (y : ℝ))) / 2 = Real.artanh (y : ℝ) := by
      rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self y.property)]; ring
    rw [hlog, deUnitMap_def, Real.sinh_arsinh,
      show Real.pi / 2 * (2 / Real.pi * Real.artanh (y : ℝ)) = Real.artanh (y : ℝ) by
        field_simp [Real.pi_ne_zero], Real.tanh_artanh y.property]
  map_rel_iff' := strictMono_deUnitMap.le_iff_le

@[simp, grind =] theorem coe_deUnitOrderIso_apply (t : ℝ) :
    (deUnitOrderIso t : ℝ) = deUnitMap t := rfl

theorem deUnitOrderIso_apply (t : ℝ) : deUnitOrderIso t = ⟨deUnitMap t, deUnitMap_mem_Ioo t⟩ := rfl

@[simp, grind =] theorem deUnitOrderIso_symm_apply (y : Ioo (-1 : ℝ) 1) :
    deUnitOrderIso.symm y =
      Real.arsinh (2 / Real.pi * (Real.log ((1 + (y : ℝ)) / (1 - (y : ℝ))) / 2)) := rfl

/-- For $a < b$, the range of `deAbscissa a b` on $\mathbb{R}$ equals $(a, b)$. -/
theorem range_deAbscissa {a b : ℝ} (hab : a < b) : range (deAbscissa a b) = Ioo a b := by
  ext x; refine ⟨by rintro ⟨t, rfl⟩; exact deAbscissa_mem_Ioo hab t, fun hx ↦ ?_⟩
  have hy : (2 * x - (a + b)) / (b - a) ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ (sub_pos.mpr hab), div_lt_iff₀ (sub_pos.mpr hab)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨deUnitOrderIso.symm ⟨_, hy⟩, ?_⟩
  have hval : deUnitMap (deUnitOrderIso.symm ⟨_, hy⟩) = (2 * x - (a + b)) / (b - a) :=
    congr_arg Subtype.val (deUnitOrderIso.apply_symm_apply ⟨_, hy⟩)
  rw [deAbscissa_def, hval]; field_simp [(sub_pos.mpr hab).ne']; ring

/-! ### Cancellation-free endpoint distance and hyperbolic weight identities -/

/-- Cancellation-free left-endpoint distance identity: for $t \le 0$, $1 + \psi(t) = \delta(t)$. -/
theorem one_add_deUnitMap_eq_deUnitDist_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    1 + deUnitMap t = deUnitDist t := by
  set u : ℝ := Real.pi / 2 * Real.sinh t
  have hu : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_pos Real.pi_pos zero_lt_two).le
    (Real.sinh_nonpos_iff.mpr ht)
  rw [deUnitMap_def, deUnitDist_def, show Real.pi / 2 * Real.sinh t = u from rfl,
    abs_of_nonpos hu, Real.tanh_eq, show 2 * -u = -u + -u by ring, Real.exp_add]
  have hden1 : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [eq_div_iff (by positivity)]; field_simp [hden1]; linear_combination 2 * Real.exp (-u) * hexp

/-- Cancellation-free right-endpoint distance identity: for $0 \le t$, $1 - \psi(t) = \delta(t)$. -/
theorem one_sub_deUnitMap_eq_deUnitDist_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 - deUnitMap t = deUnitDist t := by
  simpa [sub_eq_add_neg] using one_add_deUnitMap_eq_deUnitDist_of_nonpos (neg_nonpos.mpr ht)

/-- For $t \le 0$, $x_{a, b}(t) = a + \frac{b - a}{2} \delta(t)$ without cancellation near $a$. -/
theorem deAbscissa_eq_left_add_of_nonpos {a b t : ℝ} (ht : t ≤ 0) :
    deAbscissa a b t = a + (b - a) / 2 * deUnitDist t := by
  rw [deAbscissa_def, ← one_add_deUnitMap_eq_deUnitDist_of_nonpos ht]; ring

/-- For $0 \le t$, $x_{a, b}(t) = b - \frac{b - a}{2} \delta(t)$ without cancellation near $b$. -/
theorem deAbscissa_eq_right_sub_of_nonneg {a b t : ℝ} (ht : 0 ≤ t) :
    deAbscissa a b t = b - (b - a) / 2 * deUnitDist t := by
  rw [deAbscissa_def, ← one_sub_deUnitMap_eq_deUnitDist_of_nonneg ht]; ring

/-- Piecewise cancellation-free formula for `deAbscissa a b t` valid for all $t \in \mathbb{R}$. -/
theorem deAbscissa_eq_piecewise_deUnitDist (a b t : ℝ) :
    (if t < 0 then a + (b - a) / 2 * deUnitDist t else b - (b - a) / 2 * deUnitDist t) =
      deAbscissa a b t := by
  split_ifs with ht
  · exact (deAbscissa_eq_left_add_of_nonpos ht.le).symm
  · exact (deAbscissa_eq_right_sub_of_nonneg (not_lt.mp ht)).symm

/-- Overflow-free hyperbolic secant identity:
$\frac{1}{\cosh^2(\frac{\pi}{2} \sinh t)} = \delta(t)(2 - \delta(t))$. -/
theorem inv_cosh_sq_eq_deUnitDist_mul (t : ℝ) :
    1 / (Real.cosh (Real.pi / 2 * Real.sinh t)) ^ 2 = deUnitDist t * (2 - deUnitDist t) := by
  rw [← Real.one_sub_tanh_sq, ← deUnitMap_def,
    show 1 - deUnitMap t ^ 2 = (1 + deUnitMap t) * (1 - deUnitMap t) by ring]
  rcases le_total t 0 with ht | ht
  · have h1 := one_add_deUnitMap_eq_deUnitDist_of_nonpos ht
    rw [h1, show 1 - deUnitMap t = 2 - deUnitDist t by linarith]
  · have h1 := one_sub_deUnitMap_eq_deUnitDist_of_nonneg ht
    rw [h1, show 1 + deUnitMap t = 2 - deUnitDist t by linarith, mul_comm]

/-- Overflow-free formula for `deUnitDeriv` in terms of `deUnitDist`. -/
theorem deUnitDeriv_eq_mul_deUnitDist (t : ℝ) :
    deUnitDeriv t = Real.pi / 2 * Real.cosh t * (deUnitDist t * (2 - deUnitDist t)) := by
  rw [deUnitDeriv_def, div_eq_mul_one_div, inv_cosh_sq_eq_deUnitDist_mul]

/-- Overflow-free formula for `deWeight` in terms of `deUnitDist`. -/
theorem deWeight_eq_mul_deUnitDist (a b t : ℝ) : deWeight a b t =
    (b - a) / 2 * (Real.pi / 2 * Real.cosh t * (deUnitDist t * (2 - deUnitDist t))) := by
  rw [deWeight_def, deUnitDeriv_eq_mul_deUnitDist]

/-! ### Improper change-of-variables and weight normalization -/

/-- **Double-exponential integrability pullback equivalence** on $(a, b)$ ($a < b$), requiring
neither continuity nor endpoint boundedness. -/
theorem integrable_dePullback_iff {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    Integrable (fun t : ℝ ↦ f (deAbscissa a b t) * deWeight a b t) ↔ IntegrableOn f (Ioo a b) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun t _ ↦ (hasDerivAt_deAbscissa a b t).hasDerivWithinAt)
    ((strictMono_deAbscissa hab).monotone.monotoneOn univ) f
  rw [image_univ, range_deAbscissa hab, integrableOn_univ] at h
  simpa only [smul_eq_mul, mul_comm (deWeight a b _)] using h.symm

/-- **Improper double-exponential change-of-variables formula**: for $a < b$ and any
$f : \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} f(x_{a, b}(t)) w_{a, b}(t)\,\mathrm{d}t = \int_a^b f(x)\,\mathrm{d}x$. -/
theorem integral_dePullback_eq_intervalIntegral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ t : ℝ, f (deAbscissa a b t) * deWeight a b t) = ∫ x in a..b, f x := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun t _ ↦ (hasDerivAt_deAbscissa a b t).hasDerivWithinAt)
    ((strictMono_deAbscissa hab).monotone.monotoneOn univ) f
  rw [image_univ, range_deAbscissa hab, setIntegral_univ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le] at h
  simpa only [smul_eq_mul, mul_comm (deWeight a b _)] using h.symm

/-- `deUnitDeriv` is Lebesgue-integrable over $\mathbb{R}$. -/
theorem integrable_deUnitDeriv : Integrable deUnitDeriv := by
  simpa [deWeight_def] using (integrable_dePullback_iff (by norm_num : (-1 : ℝ) < 1)
    (fun _ ↦ (1 : ℝ))).mpr (integrableOn_const (hs := by simp) (C := (1 : ℝ)))

/-- Total mass of `deUnitDeriv` over $\mathbb{R}$ equals $2$. -/
@[simp] theorem integral_deUnitDeriv : (∫ t : ℝ, deUnitDeriv t) = 2 := by
  have h := integral_dePullback_eq_intervalIntegral (by norm_num : (-1 : ℝ) < 1) (fun _ ↦ (1 : ℝ))
  simpa [deWeight_def] using h.trans (by norm_num)

/-- Total mass of `deWeight a b` over $\mathbb{R}$ equals $b - a$. -/
@[simp] theorem integral_deWeight (a b : ℝ) : (∫ t : ℝ, deWeight a b t) = b - a := by
  simp_rw [deWeight_def, MeasureTheory.integral_const_mul, integral_deUnitDeriv]; ring

/-! ### Double-exponential decay, infinite/truncated rules, and algebraic singularity tails -/

/-- Truncated $(2N + 1)$-node Takahasi–Mori double-exponential quadrature rule on $[a, b]$. -/
def deQuadTrunc (f : ℝ → ℝ) (a b h : ℝ) (N : ℕ) : ℝ :=
  h * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (deAbscissa a b (k * h)) * deWeight a b (k * h)

/-- Infinite Takahasi–Mori double-exponential quadrature rule on $[a, b]$. -/
def deQuadInf (f : ℝ → ℝ) (a b h : ℝ) : ℝ :=
  ∑' k : ℤ, h * (f (deAbscissa a b (k * h)) * deWeight a b (k * h))

theorem deQuadTrunc_def (f : ℝ → ℝ) (a b h : ℝ) (N : ℕ) : deQuadTrunc f a b h N =
    h * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      f (deAbscissa a b (k * h)) * deWeight a b (k * h) := rfl

theorem deQuadInf_def (f : ℝ → ℝ) (a b h : ℝ) :
    deQuadInf f a b h = ∑' k : ℤ, h * (f (deAbscissa a b (k * h)) * deWeight a b (k * h)) := rfl

@[simp, grind =] theorem deQuadTrunc_zero_left (a b h : ℝ) (N : ℕ) :
    deQuadTrunc (fun _ ↦ 0) a b h N = 0 := by simp [deQuadTrunc]

@[simp, grind =] theorem deQuadTrunc_zero_step (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    deQuadTrunc f a b 0 N = 0 := by simp [deQuadTrunc]

@[simp, grind =] theorem deQuadInf_zero_left (a b h : ℝ) :
    deQuadInf (fun _ ↦ 0) a b h = 0 := by simp [deQuadInf]

@[simp, grind =] theorem deQuadInf_zero_step (f : ℝ → ℝ) (a b : ℝ) :
    deQuadInf f a b 0 = 0 := by simp [deQuadInf]

/-- Bridge expressing `deQuadTrunc` as a symmetric `sincQuadTrunc` sum of the pullback. -/
theorem deQuadTrunc_eq_sincQuadTrunc (f : ℝ → ℝ) (a b h : ℝ) (N : ℕ) : deQuadTrunc f a b h N =
    sincQuadTrunc (fun t ↦ f (deAbscissa a b t) * deWeight a b t) h N N := by
  rw [deQuadTrunc_def, sincQuadTrunc_def]

/-- Bridge expressing `deQuadInf` as `sincQuadInf` of the pullback. -/
theorem deQuadInf_eq_sincQuadInf (f : ℝ → ℝ) (a b h : ℝ) :
    deQuadInf f a b h = sincQuadInf (fun t ↦ f (deAbscissa a b t) * deWeight a b t) h := by
  rw [deQuadInf_def, sincQuadInf_def, tsum_mul_left]

/-- Double-exponential endpoint decay $\delta(t) \le 2 \exp(-\pi |\sinh t|)$. -/
theorem deUnitDist_le_two_mul_exp (t : ℝ) :
    deUnitDist t ≤ 2 * Real.exp (-Real.pi * |Real.sinh t|) := by
  rw [deUnitDist_def, abs_mul, abs_of_pos (div_pos Real.pi_pos zero_lt_two),
    show 2 * (Real.pi / 2 * |Real.sinh t|) = Real.pi * |Real.sinh t| by ring,
    neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) (by linarith)

/-- Double-exponential derivative decay $\psi'(t) \le 2 \pi \cosh t \exp(-\pi |\sinh t|)$. -/
theorem deUnitDeriv_le_two_pi_cosh_mul_exp (t : ℝ) :
    deUnitDeriv t ≤ 2 * Real.pi * Real.cosh t * Real.exp (-Real.pi * |Real.sinh t|) := by
  rw [deUnitDeriv_eq_mul_deUnitDist]
  have h2 : 2 - deUnitDist t ≤ 2 := by linarith [deUnitDist_pos t]
  have hprod : deUnitDist t * (2 - deUnitDist t) ≤ 4 * Real.exp (-Real.pi * |Real.sinh t|) :=
    (mul_le_mul (deUnitDist_le_two_mul_exp t) h2
      (by linarith [deUnitDist_le_one t]) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ Real.pi / 2 * Real.cosh t by positivity)).trans_eq (by ring)

private lemma alg_singularity_branch {L p q M : ℝ} (hL : 0 < L) (hp : 0 < p) (hq : 0 < q)
    (hM : 0 ≤ M) (t : ℝ) :
    M * (L / 2 * deUnitDist t) ^ (p - 1) * (L / 2 * (2 - deUnitDist t)) ^ (q - 1) *
        (L / 2 * (Real.pi / 2 * Real.cosh t * (deUnitDist t * (2 - deUnitDist t)))) ≤
      M * Real.pi * L ^ (p + q - 1) * Real.cosh t *
        Real.exp (-Real.pi * min p q * |Real.sinh t|) := by
  set δ : ℝ := deUnitDist t
  have hL2 : 0 < L / 2 := div_pos hL zero_lt_two
  have hδ0 : 0 < δ := deUnitDist_pos t
  have hδ2 : 0 < 2 - δ := by linarith [deUnitDist_le_one t]
  have hp_pow : δ ^ (p - 1) * δ = δ ^ p := by
    simpa [sub_add_cancel] using (Real.rpow_add_one hδ0.ne' (p - 1)).symm
  have hq_pow : (2 - δ) ^ (q - 1) * (2 - δ) = (2 - δ) ^ q := by
    simpa [sub_add_cancel] using (Real.rpow_add_one hδ2.ne' (q - 1)).symm
  have hlen : (L / 2) ^ (p - 1) * (L / 2) ^ (q - 1) * (L / 2) * (2 ^ p * 2 ^ q) =
      2 * L ^ (p + q - 1) := by
    rw [← Real.rpow_add hL2, ← Real.rpow_add_one hL2.ne', show p - 1 + (q - 1) + 1 = p + q - 1 by
      ring, ← Real.rpow_add zero_lt_two p q, Real.div_rpow hL.le zero_le_two, div_eq_mul_inv,
      mul_assoc, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
      show -(p + q - 1) + (p + q) = 1 by ring, Real.rpow_one]; ring
  rw [Real.mul_rpow hL2.le hδ0.le, Real.mul_rpow hL2.le hδ2.le,
    show M * ((L / 2) ^ (p - 1) * δ ^ (p - 1)) * ((L / 2) ^ (q - 1) * (2 - δ) ^ (q - 1)) *
      (L / 2 * (Real.pi / 2 * Real.cosh t * (δ * (2 - δ)))) =
      M * (Real.pi / 2) * Real.cosh t * ((L / 2) ^ (p - 1) * (L / 2) ^ (q - 1) * (L / 2)) *
        ((δ ^ (p - 1) * δ) * ((2 - δ) ^ (q - 1) * (2 - δ))) by ring, hp_pow, hq_pow]
  have hexp_le : -Real.pi * |Real.sinh t| * p ≤ -Real.pi * min p q * |Real.sinh t| := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left p q) Real.pi_pos.le) (abs_nonneg (Real.sinh t))
    linarith
  have hb1 : δ ^ p ≤ 2 ^ p * Real.exp (-Real.pi * min p q * |Real.sinh t|) := by
    refine (Real.rpow_le_rpow hδ0.le (deUnitDist_le_two_mul_exp t) hp.le).trans ?_
    rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  have hb12 : δ ^ p * (2 - δ) ^ q ≤
      (2 ^ p * 2 ^ q) * Real.exp (-Real.pi * min p q * |Real.sinh t|) :=
    (mul_le_mul hb1 (Real.rpow_le_rpow hδ2.le (show 2 - δ ≤ 2 by linarith) hq.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hb12 (by positivity)).trans_eq ?_
  rw [show M * (Real.pi / 2) * Real.cosh t * ((L / 2) ^ (p - 1) * (L / 2) ^ (q - 1) * (L / 2)) *
      (2 ^ p * 2 ^ q * Real.exp (-Real.pi * min p q * |Real.sinh t|)) =
    M * (Real.pi / 2) * ((L / 2) ^ (p - 1) * (L / 2) ^ (q - 1) * (L / 2) * (2 ^ p * 2 ^ q)) *
      Real.cosh t * Real.exp (-Real.pi * min p q * |Real.sinh t|) by ring, hlen]; ring

/-- **Pointwise double-exponential decay for algebraic endpoint singularities** on $(a, b)$. -/
theorem abs_dePullback_le_of_algSingularity {f : ℝ → ℝ} {a b α β M : ℝ}
    (hab : a < b) (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Ioo a b, |f x| ≤ M * (x - a) ^ (α - 1) * (b - x) ^ (β - 1)) (t : ℝ) :
    |f (deAbscissa a b t) * deWeight a b t| ≤
      M * Real.pi * (b - a) ^ (α + β - 1) * Real.cosh t *
        Real.exp (-Real.pi * min α β * |Real.sinh t|) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [abs_mul, abs_of_pos (deWeight_pos hab t)]
  refine (mul_le_mul_of_nonneg_right
    (hf (deAbscissa a b t) (deAbscissa_mem_Ioo hab t)) (deWeight_pos hab t).le).trans ?_
  rw [deWeight_eq_mul_deUnitDist]
  rcases le_total t 0 with ht | ht
  · rw [show deAbscissa a b t - a = (b - a) / 2 * deUnitDist t by
      rw [deAbscissa_eq_left_add_of_nonpos ht]; ring,
      show b - deAbscissa a b t = (b - a) / 2 * (2 - deUnitDist t) by
      rw [deAbscissa_eq_left_add_of_nonpos ht]; ring]
    exact alg_singularity_branch hL hα hβ hM t
  · rw [show deAbscissa a b t - a = (b - a) / 2 * (2 - deUnitDist t) by
      rw [deAbscissa_eq_right_sub_of_nonneg ht]; ring,
      show b - deAbscissa a b t = (b - a) / 2 * deUnitDist t by
      rw [deAbscissa_eq_right_sub_of_nonneg ht]; ring,
      show M * ((b - a) / 2 * (2 - deUnitDist t)) ^ (α - 1) *
          ((b - a) / 2 * deUnitDist t) ^ (β - 1) =
        M * ((b - a) / 2 * deUnitDist t) ^ (β - 1) *
          ((b - a) / 2 * (2 - deUnitDist t)) ^ (α - 1) by ring]
    exact (alg_singularity_branch hL hβ hα hM t).trans_eq (by rw [min_comm β α, add_comm β α])

private lemma sum_range_cosh_exp_neg_sinh_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (N n : ℕ) :
    ∑ j ∈ Finset.range n, h * (Real.cosh (((j + N + 1 : ℕ) : ℝ) * h) *
        Real.exp (-γ * Real.sinh (((j + N + 1 : ℕ) : ℝ) * h))) ≤
      Real.exp h / γ * Real.exp (-γ * Real.sinh ((N : ℝ) * h)) := by
  have hstep (j : ℕ) : h * (Real.cosh (((j + N + 1 : ℕ) : ℝ) * h) *
      Real.exp (-γ * Real.sinh (((j + N + 1 : ℕ) : ℝ) * h))) ≤
      Real.exp h / γ * (Real.exp (-γ * Real.sinh (((j + N : ℕ) : ℝ) * h)) -
        Real.exp (-γ * Real.sinh (((j + N + 1 : ℕ) : ℝ) * h))) := by
    set t₀ : ℝ := ((j + N : ℕ) : ℝ) * h
    have hmono : ∫ _ in t₀..(t₀ + h), Real.cosh (t₀ + h) * Real.exp (-γ * Real.sinh (t₀ + h)) ≤
        ∫ t in t₀..(t₀ + h), Real.exp h * (Real.cosh t * Real.exp (-γ * Real.sinh t)) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦
          Real.exp h * (Real.cosh t * Real.exp (-γ * Real.sinh t))).intervalIntegrable _ _)
        fun t ht ↦ ?_
      set u : ℝ := t₀ + h - t
      have hcu : Real.cosh (t + u) ≤ Real.exp u * Real.cosh t := by
        rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, show -(t + u) = -u + -t by ring, Real.exp_add]
        linarith [mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (show -u ≤ u by dsimp [u]; linarith [ht.2])) (Real.exp_pos (-t)).le]
      rw [show t + u = t₀ + h by dsimp [u]; ring] at hcu
      have hc := hcu.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (show u ≤ h by dsimp [u]; linarith [ht.1])) (Real.cosh_pos t).le)
      have hs : Real.exp (-γ * Real.sinh (t₀ + h)) ≤ Real.exp (-γ * Real.sinh t) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sinh_strictMono.monotone ht.2])
      simpa only [mul_assoc] using mul_le_mul hc hs (Real.exp_pos _).le (by positivity)
    have hderiv : ∀ t ∈ uIcc t₀ (t₀ + h), HasDerivAt (fun s : ℝ ↦ -Real.exp (-γ * Real.sinh s) / γ)
        (Real.cosh t * Real.exp (-γ * Real.sinh t)) t := fun t _ ↦
      ((((Real.hasDerivAt_sinh t).const_mul (-γ)).exp.neg).div_const γ).congr_deriv
        (by field_simp [hγ.ne'])
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦
          Real.cosh t * Real.exp (-γ * Real.sinh t)).intervalIntegrable _ _)] at hmono
    have heq : t₀ + h = ((j + N + 1 : ℕ) : ℝ) * h := by dsimp [t₀]; push_cast; ring
    exact (heq ▸ hmono).trans_eq (by ring)
  refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans ?_
  have htel : ∑ j ∈ Finset.range n,
      Real.exp h / γ * (Real.exp (-γ * Real.sinh (((j + N : ℕ) : ℝ) * h)) -
        Real.exp (-γ * Real.sinh (((j + N + 1 : ℕ) : ℝ) * h))) =
      Real.exp h / γ * (Real.exp (-γ * Real.sinh ((N : ℝ) * h)) -
        Real.exp (-γ * Real.sinh (((n + N : ℕ) : ℝ) * h))) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show ((m + 1 + N : ℕ) : ℝ) = ((m + N + 1 : ℕ) : ℝ) by
        push_cast; ring]; ring
  rw [htel]; exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)

private lemma summable_cosh_exp_neg_sinh_nat {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (N : ℕ) :
    Summable (fun j : ℕ ↦ h * (Real.cosh (((j + N + 1 : ℕ) : ℝ) * h) *
      Real.exp (-γ * Real.sinh (((j + N + 1 : ℕ) : ℝ) * h)))) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_cosh_exp_neg_sinh_le hγ hh N)

private lemma de_tail_term_le {g : ℝ → ℝ} {C γ h : ℝ} (hh : 0 < h)
    (hg : ∀ t : ℝ, |g t| ≤ C * Real.cosh t * Real.exp (-γ * |Real.sinh t|))
    {k : ℤ} {m : ℕ} (hkm : |(k : ℝ)| = (m : ℝ)) :
    ‖h * g (k * h)‖ ≤
      C * (h * (Real.cosh ((m : ℝ) * h) * Real.exp (-γ * Real.sinh ((m : ℝ) * h)))) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  have hpos : 0 ≤ Real.sinh ((m : ℝ) * h) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hc : Real.cosh ((k : ℝ) * h) = Real.cosh ((m : ℝ) * h) := by
    rw [← Real.cosh_abs, abs_mul, hkm, abs_of_pos hh]
  have hs : |Real.sinh ((k : ℝ) * h)| = Real.sinh ((m : ℝ) * h) := by
    rcases le_total 0 ((k : ℝ) * h) with hk0 | hk0
    · rw [show (k : ℝ) * h = (m : ℝ) * h by rw [← abs_of_nonneg hk0, abs_mul, hkm, abs_of_pos hh],
        abs_of_nonneg hpos]
    · have hk : (k : ℝ) * h = -((m : ℝ) * h) := by
        have := abs_of_nonpos hk0; rw [abs_mul, hkm, abs_of_pos hh] at this; linarith
      rw [hk, Real.sinh_neg, abs_neg, abs_of_nonneg hpos]
  exact (mul_le_mul_of_nonneg_left (hg ((k : ℝ) * h)) hh.le).trans_eq (by rw [hc, hs]; ring)

private lemma summable_of_deDecay {g : ℝ → ℝ} {C γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (hg : ∀ t : ℝ, |g t| ≤ C * Real.cosh t * Real.exp (-γ * |Real.sinh t|)) :
    Summable (fun k : ℤ ↦ h * g (k * h)) := by
  refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
  · rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ de_tail_term_le hh hg (m := j + 1)
        (by push_cast; exact abs_of_nonneg (by positivity)))
      ((summable_cosh_exp_neg_sinh_nat hγ hh 0).mul_left C)
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ de_tail_term_le hh hg (m := j + 1)
        (by rw [Int.cast_neg, abs_neg]; push_cast; exact abs_of_nonneg (by positivity)))
      ((summable_cosh_exp_neg_sinh_nat hγ hh 0).mul_left C)

private lemma sum_Icc_symm_int {α : Type*} [AddCommGroup α] (a : ℤ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k =
      (∑ j ∈ Finset.range N, a (-((j : ℤ) + 1))) + ∑ j ∈ Finset.range (N + 1), a (j : ℤ) := by
  let s_neg : Finset ℤ := (Finset.range N).image (fun j : ℕ ↦ -((j : ℤ) + 1))
  let s_pos : Finset ℤ := (Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ))
  have hdisj : Disjoint s_neg s_pos := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, hj⟩; omega
  have hunion : Finset.Icc (-(N : ℤ)) (N : ℤ) = s_neg ∪ s_pos := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, s_neg, s_pos, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hx ↦ if hx0 : x < 0 then Or.inl ⟨(-x - 1).toNat, by omega, by omega⟩
      else Or.inr ⟨x.toNat, by omega, by omega⟩, by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> omega⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ hij ↦ by omega),
    Finset.sum_image (fun _ _ _ _ hij ↦ Nat.cast_injective hij)]

private lemma abs_tsum_sub_sum_Icc_le_of_deDecay {g : ℝ → ℝ} {C γ h : ℝ}
    (hC : 0 ≤ C) (hγ : 0 < γ) (hh : 0 < h)
    (hg : ∀ t : ℝ, |g t| ≤ C * Real.cosh t * Real.exp (-γ * |Real.sinh t|)) (N : ℕ) :
    |(∑' k : ℤ, h * g (k * h)) - h * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (k * h)| ≤
      (2 * C * Real.exp h / γ) * Real.exp (-γ * Real.sinh ((N : ℝ) * h)) := by
  let a : ℤ → ℝ := fun k ↦ h * g (k * h)
  have ha : Summable a := summable_of_deDecay hγ hh hg
  have ha_pos : Summable (fun j : ℕ ↦ a (j : ℤ)) := ha.comp_injective Nat.cast_injective
  have ha_neg : Summable (fun j : ℕ ↦ a (-((j : ℤ) + 1))) :=
    ha.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  have hsplit : (∑' k : ℤ, a k) - h * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (k * h) =
      (∑' j : ℕ, a (-(((j + N : ℕ) : ℤ) + 1))) + ∑' j : ℕ, a ((j + (N + 1) : ℕ) : ℤ) := by
    rw [Finset.mul_sum, show (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), h * g (k * h)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k from rfl,
      tsum_of_nat_of_neg_add_one ha_pos ha_neg, sum_Icc_symm_int]
    linear_combination -(ha_pos.sum_add_tsum_nat_add (N + 1)) - ha_neg.sum_add_tsum_nat_add N
  rw [show (∑' k : ℤ, h * g (k * h)) = ∑' k : ℤ, a k from rfl, hsplit]
  let maj : ℕ → ℝ := fun j ↦ C * (h * (Real.cosh (((j + N + 1 : ℕ) : ℝ) * h) *
    Real.exp (-γ * Real.sinh (((j + N + 1 : ℕ) : ℝ) * h))))
  have hmaj_sum : Summable maj := (summable_cosh_exp_neg_sinh_nat hγ hh N).mul_left C
  have hmaj_tsum : ∑' j : ℕ, maj j ≤
      C * (Real.exp h / γ * Real.exp (-γ * Real.sinh ((N : ℝ) * h))) := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity)
      (sum_range_cosh_exp_neg_sinh_le hγ hh N)) hC
  have htail (idx : ℕ → ℤ) (hinj : Function.Injective idx)
      (hidx : ∀ j, |(idx j : ℝ)| = ((j + N + 1 : ℕ) : ℝ)) :
      |∑' j : ℕ, a (idx j)| ≤ C * (Real.exp h / γ * Real.exp (-γ * Real.sinh ((N : ℝ) * h))) := by
    have hs : Summable (fun j : ℕ ↦ a (idx j)) := ha.comp_injective hinj
    exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs.norm).trans
      ((Summable.tsum_le_tsum (fun j ↦ de_tail_term_le hh hg (hidx j)) hs.norm hmaj_sum).trans
        hmaj_tsum)
  have h_neg := htail (fun j ↦ -(((j + N : ℕ) : ℤ) + 1))
      (fun i j hij ↦ by dsimp only at hij; omega) fun j ↦ by
    rw [Int.cast_neg, abs_neg]; push_cast; exact abs_of_nonneg (by positivity)
  have h_pos := htail (fun j ↦ ((j + (N + 1) : ℕ) : ℤ))
      (fun i j hij ↦ by dsimp only at hij; omega) fun j ↦ by
    push_cast; rw [abs_of_nonneg (by positivity)]; ring
  exact (abs_add_le _ _).trans ((add_le_add h_neg h_pos).trans_eq (by ring))

/-- **Summability of `deQuadInf` for algebraic endpoint singularities** on $(a, b)$. -/
theorem summable_dePullback_of_algSingularity {f : ℝ → ℝ} {a b α β M h : ℝ}
    (hab : a < b) (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M) (hh : 0 < h)
    (hf : ∀ x ∈ Ioo a b, |f x| ≤ M * (x - a) ^ (α - 1) * (b - x) ^ (β - 1)) :
    Summable (fun k : ℤ ↦ h * (f (deAbscissa a b (k * h)) * deWeight a b (k * h))) :=
  summable_of_deDecay (g := fun t ↦ f (deAbscissa a b t) * deWeight a b t)
    (mul_pos Real.pi_pos (lt_min hα hβ)) hh fun t ↦ by
      simpa only [neg_mul] using abs_dePullback_le_of_algSingularity hab hα hβ hM hf t

/-- **Explicit double-exponential truncation tail bound** for algebraic endpoint singularities. -/
theorem abs_deQuadInf_sub_deQuadTrunc_le_of_algSingularity {f : ℝ → ℝ} {a b α β M h : ℝ}
    (hab : a < b) (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M) (hh : 0 < h)
    (hf : ∀ x ∈ Ioo a b, |f x| ≤ M * (x - a) ^ (α - 1) * (b - x) ^ (β - 1)) (N : ℕ) :
    |deQuadInf f a b h - deQuadTrunc f a b h N| ≤
      (2 * M * (b - a) ^ (α + β - 1) * Real.exp h / min α β) *
        Real.exp (-Real.pi * min α β * Real.sinh ((N : ℝ) * h)) := by
  have hC : 0 ≤ M * Real.pi * (b - a) ^ (α + β - 1) :=
    mul_nonneg (mul_nonneg hM Real.pi_pos.le) (Real.rpow_nonneg (sub_pos.mpr hab).le _)
  have hmin : 0 < min α β := lt_min hα hβ
  rw [deQuadInf_def, deQuadTrunc_def]
  refine (abs_tsum_sub_sum_Icc_le_of_deDecay (g := fun t ↦ f (deAbscissa a b t) * deWeight a b t)
    hC (mul_pos Real.pi_pos hmin) hh
    (fun t ↦ by simpa only [neg_mul] using abs_dePullback_le_of_algSingularity hab hα hβ hM hf t)
    N).trans_eq ?_
  congr 1; · field_simp [Real.pi_ne_zero, hmin.ne']
  · congr 1; ring

/-! ### Complex strip holomorphicity and Takahasi–Mori convergence theorem -/

/-- Complex double-exponential unit map $\psi_{\mathbb{C}}(z) = \tanh(\frac{\pi}{2} \sinh z)$. -/
def deComplexUnitMap (z : ℂ) : ℂ := Complex.tanh ((Real.pi / 2 : ℂ) * Complex.sinh z)

/-- Complex double-exponential abscissa on $[a, b]$. -/
def deComplexAbscissa (a b : ℝ) (z : ℂ) : ℂ :=
  (((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * deComplexUnitMap z

/-- Complex double-exponential weight on $[a, b]$. -/
def deComplexWeight (a b : ℝ) (z : ℂ) : ℂ :=
  (((b - a) / 2 : ℝ) : ℂ) *
    (((Real.pi / 2 : ℂ) * Complex.cosh z) / (Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh z)) ^ 2)

theorem deComplexUnitMap_def (z : ℂ) :
    deComplexUnitMap z = Complex.tanh ((Real.pi / 2 : ℂ) * Complex.sinh z) := rfl

theorem deComplexAbscissa_def (a b : ℝ) (z : ℂ) : deComplexAbscissa a b z =
    (((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * deComplexUnitMap z := rfl

theorem deComplexWeight_def (a b : ℝ) (z : ℂ) : deComplexWeight a b z =
    (((b - a) / 2 : ℝ) : ℂ) * (((Real.pi / 2 : ℂ) * Complex.cosh z) /
      (Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh z)) ^ 2) := rfl

@[simp, grind =] theorem deComplexUnitMap_ofReal (t : ℝ) :
    deComplexUnitMap t = (deUnitMap t : ℂ) := by
  rw [deComplexUnitMap_def, deUnitMap_def]; push_cast; rfl

@[simp, grind =] theorem deComplexAbscissa_ofReal (a b t : ℝ) :
    deComplexAbscissa a b t = (deAbscissa a b t : ℂ) := by
  rw [deComplexAbscissa_def, deAbscissa_def, deComplexUnitMap_ofReal]; push_cast; rfl

@[simp, grind =] theorem deComplexWeight_ofReal (a b t : ℝ) :
    deComplexWeight a b t = (deWeight a b t : ℂ) := by
  rw [deComplexWeight_def, deWeight_def, deUnitDeriv_def]; push_cast; rfl

private lemma complex_sinh_re_im (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
      (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have hz : Complex.sinh z = (Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ) +
      (Real.cosh z.re : ℂ) * (Real.sin z.im : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← mul_assoc]
  simp_rw [hz]; simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  exact ⟨by ring, by ring⟩

private lemma sq_norm_complex_cosh (w : ℂ) :
    ‖Complex.cosh w‖ ^ 2 = (Real.cos w.im) ^ 2 + (Real.sinh w.re) ^ 2 := by
  have hw : Complex.cosh w = (Real.cosh w.re : ℂ) * (Real.cos w.im : ℂ) +
      (Real.sinh w.re : ℂ) * (Real.sin w.im : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← mul_assoc]
  rw [Complex.sq_norm, hw, Complex.normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination (Real.cosh_sq' w.re) * (Real.cos w.im) ^ 2 +
    (Real.sinh w.re) ^ 2 * (Real.sin_sq_add_cos_sq w.im)

/-- **Non-vanishing of $\cosh(\frac{\pi}{2} \sinh z)$ on $\overline{\mathcal{D}_d}$**: for every
$d < \frac{\pi}{2}$ and $z \in \overline{\mathcal{D}_d}$, $\cosh(\frac{\pi}{2}\sinh z) \ne 0$. -/
theorem cosh_pi_div_two_mul_sinh_ne_zero {d : ℝ} (hd : d < Real.pi / 2) {z : ℂ}
    (hz : z ∈ closedStrip d) :
    Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh z) ≠ 0 := fun h0 ↦ by
  set w : ℂ := (Real.pi / 2 : ℂ) * Complex.sinh z
  obtain ⟨hs_re, hs_im⟩ := complex_sinh_re_im z
  have hw_re : w.re = Real.pi / 2 * (Real.sinh z.re * Real.cos z.im) := by simp [w, hs_re]
  have hw_im : w.im = Real.pi / 2 * (Real.cosh z.re * Real.sin z.im) := by simp [w, hs_im]
  have hsq : (Real.cos w.im) ^ 2 + (Real.sinh w.re) ^ 2 = 0 := by
    rw [← sq_norm_complex_cosh w, h0, norm_zero, zero_pow two_ne_zero]
  have hcos_w : Real.cos w.im = 0 := by
    nlinarith [sq_nonneg (Real.cos w.im), sq_nonneg (Real.sinh w.re)]
  have hw_re0 : w.re = 0 := Real.sinh_injective
    (by simpa using (by nlinarith [sq_nonneg (Real.cos w.im), sq_nonneg (Real.sinh w.re)] :
      Real.sinh w.re = 0))
  have hy_lt : |z.im| < Real.pi / 2 := (mem_closedStrip_iff.mp hz).trans_lt hd
  have hcos_y : 0 < Real.cos z.im := Real.cos_abs z.im ▸
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.im], hy_lt⟩
  have hsinh_x : Real.sinh z.re = 0 := by
    rcases mul_eq_zero.mp (hw_re.symm.trans hw_re0) with hpi | hsc
    · linarith [Real.pi_pos]
    · exact (mul_eq_zero.mp hsc).resolve_right hcos_y.ne'
  have hx0 : z.re = 0 := Real.sinh_injective (by simpa using hsinh_x)
  have hsin_lt : |Real.sin z.im| < 1 := by
    have hpi : |z.im| ≤ Real.pi := by linarith [Real.pi_pos]
    have h_abs : |Real.sin z.im| = Real.sin |z.im| := by
      rcases le_total 0 z.im with hy0 | hy0
      · rw [abs_of_nonneg hy0,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (abs_of_nonneg hy0 ▸ hpi))]
      · rw [abs_of_nonpos hy0, ← abs_neg (Real.sin z.im), ← Real.sin_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hy0) (abs_of_nonpos hy0 ▸ hpi))]
    rw [h_abs, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, abs_nonneg z.im]) le_rfl hy_lt
  have habs_im : |w.im| < Real.pi / 2 := by
    rw [hw_im, hx0, Real.cosh_zero, one_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos zero_lt_two)]
    nlinarith [Real.pi_pos]
  linarith [Real.cos_abs w.im ▸
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg w.im], habs_im⟩]

/-- For $d < \frac{\pi}{2}$, `deComplexUnitMap` is complex-differentiable on `openStrip d`. -/
theorem differentiableOn_deComplexUnitMap {d : ℝ} (hd : d < Real.pi / 2) :
    DifferentiableOn ℂ deComplexUnitMap (openStrip d) := by
  rw [show deComplexUnitMap = fun z : ℂ ↦ Complex.sinh ((Real.pi / 2 : ℂ) * Complex.sinh z) /
    Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh z) from
    funext fun _ ↦ Complex.tanh_eq_sinh_div_cosh _]
  exact DifferentiableOn.div
    ((Complex.differentiable_sinh.comp ((differentiable_const _).mul
      Complex.differentiable_sinh)).differentiableOn)
    ((Complex.differentiable_cosh.comp ((differentiable_const _).mul
      Complex.differentiable_sinh)).differentiableOn)
    fun _ hz ↦ cosh_pi_div_two_mul_sinh_ne_zero hd (openStrip_subset_closedStrip d hz)

/-- For $d < \frac{\pi}{2}$, `deComplexUnitMap` is continuous on `closedStrip d`. -/
theorem continuousOn_deComplexUnitMap {d : ℝ} (hd : d < Real.pi / 2) :
    ContinuousOn deComplexUnitMap (closedStrip d) := by
  rw [show deComplexUnitMap = fun z : ℂ ↦ Complex.sinh ((Real.pi / 2 : ℂ) * Complex.sinh z) /
    Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh z) from
    funext fun _ ↦ Complex.tanh_eq_sinh_div_cosh _]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦
    cosh_pi_div_two_mul_sinh_ne_zero hd hz

/-- **Infinite Takahasi–Mori aliasing bound** combining `abs_integral_re_sub_sincQuadInf_le` with
`integral_dePullback_eq_intervalIntegral`. -/
theorem abs_intervalIntegral_sub_deQuadInf_le_of_hasBiExpStripDecay
    {f : ℝ → ℝ} {g : ℂ → ℂ} {a b d α_neg α_pos C h : ℝ}
    (hab : a < b) (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hre : ∀ t : ℝ, (g t).re = f (deAbscissa a b t) * deWeight a b t) :
    |(∫ x in a..b, f x) - deQuadInf f a b h| ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) *
        stripBoundaryL1 g d := by
  rw [← integral_dePullback_eq_intervalIntegral hab f, deQuadInf_eq_sincQuadInf, ← funext hre]
  exact abs_integral_re_sub_sincQuadInf_le hg hd hα_neg hα_pos hC hh

/-- **Truncated strip-decay bound** combining `abs_integral_re_sub_sincQuadTrunc_le` with
`integral_dePullback_eq_intervalIntegral`. -/
theorem abs_intervalIntegral_sub_deQuadTrunc_le_of_hasBiExpStripDecay
    {f : ℝ → ℝ} {g : ℂ → ℂ} {a b d α_neg α_pos C h : ℝ}
    (hab : a < b) (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hre : ∀ t : ℝ, (g t).re = f (deAbscissa a b t) * deWeight a b t) (N : ℕ) :
    |(∫ x in a..b, f x) - deQuadTrunc f a b h N| ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * stripBoundaryL1 g d +
        (C / α_pos) * Real.exp (-α_pos * N * h) + (C / α_neg) * Real.exp (-α_neg * N * h) := by
  rw [← integral_dePullback_eq_intervalIntegral hab f, deQuadTrunc_eq_sincQuadTrunc, ← funext hre]
  exact abs_integral_re_sub_sincQuadTrunc_le hg hd hα_neg hα_pos hC hh N N

/-- **Takahasi–Mori Double-Exponential Quadrature Error Theorem**: combining complex-strip
aliasing with the algebraic endpoint-singularity double-exponential tail bound. -/
theorem abs_intervalIntegral_sub_deQuadTrunc_le_takahasiMori
    {f : ℝ → ℝ} {g : ℂ → ℂ} {a b d α_neg α_pos C α β M h : ℝ}
    (hab : a < b) (hg : HasBiExpStripDecay g d α_neg α_pos C) (hd : 0 < d)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M) (hh : 0 < h)
    (hre : ∀ t : ℝ, (g t).re = f (deAbscissa a b t) * deWeight a b t)
    (hf : ∀ x ∈ Ioo a b, |f x| ≤ M * (x - a) ^ (α - 1) * (b - x) ^ (β - 1)) (N : ℕ) :
    |(∫ x in a..b, f x) - deQuadTrunc f a b h N| ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * stripBoundaryL1 g d +
        (2 * M * (b - a) ^ (α + β - 1) * Real.exp h / min α β) *
          Real.exp (-Real.pi * min α β * Real.sinh ((N : ℝ) * h)) := by
  have h1 := abs_intervalIntegral_sub_deQuadInf_le_of_hasBiExpStripDecay
    hab hg hd hα_neg hα_pos hC hh hre
  have h2 := abs_deQuadInf_sub_deQuadTrunc_le_of_algSingularity hab hα hβ hM hh hf N
  have htri : |(∫ x in a..b, f x) - deQuadTrunc f a b h N| ≤
      |(∫ x in a..b, f x) - deQuadInf f a b h| + |deQuadInf f a b h - deQuadTrunc f a b h N| := by
    simpa [sub_add_sub_cancel] using abs_add_le ((∫ x in a..b, f x) - deQuadInf f a b h)
      (deQuadInf f a b h - deQuadTrunc f a b h N)
  linarith

/-! ### Positive and negative witnesses -/

private lemma abs_sinh_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), Real.sinh_neg]

private lemma exp_div_four_le_sinh {s : ℝ} (hs : 1 ≤ s) : Real.exp s / 4 ≤ Real.sinh s := by
  rw [Real.sinh_eq]
  have he1 : (2 : ℝ) ≤ Real.exp s :=
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]).trans (Real.exp_le_exp.mpr hs)
  linarith [Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)]

/-- **Positive witness (constant function)**: for every $a \le b$ and $0 < d < \frac{\pi}{2}$, the
complex double-exponential pullback `deComplexWeight a b` of `fun _ ↦ (1 : ℝ)` satisfies
`HasBiExpStripDecay` on `closedStrip d`. -/
theorem exists_hasBiExpStripDecay_deComplexWeight {a b d : ℝ}
    (hab : a ≤ b) (hd0 : 0 < d) (hd : d < Real.pi / 2) :
    ∃ C ≥ 0, HasBiExpStripDecay (deComplexWeight a b) d 1 1 C := by
  let ψ' : ℂ → ℂ := fun z ↦
    ((Real.pi / 2 : ℂ) * Complex.cosh z) / (Complex.cosh ((Real.pi / 2 : ℂ) * Complex.sinh z)) ^ 2
  have hdiff : DifferentiableOn ℂ ψ' (openStrip d) := DifferentiableOn.div
    ((differentiableOn_const _).mul Complex.differentiable_cosh.differentiableOn)
    ((Complex.differentiable_cosh.comp
      ((differentiable_const _).mul Complex.differentiable_sinh)).differentiableOn.pow 2)
    fun _ hz ↦ pow_ne_zero 2
      (cosh_pi_div_two_mul_sinh_ne_zero hd (openStrip_subset_closedStrip d hz))
  have hcont : ContinuousOn ψ' (closedStrip d) := ContinuousOn.div (by fun_prop) (by fun_prop)
    fun _ hz ↦ pow_ne_zero 2 (cosh_pi_div_two_mul_sinh_ne_zero hd hz)
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  set c_d : ℝ := Real.pi / 2 * Real.cos d
  have hc_pos : 0 < c_d := mul_pos (div_pos Real.pi_pos zero_lt_two) hcos_d
  set s₀ : ℝ := max 1 (16 / c_d)
  let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc (-s₀) s₀ ×ˢ Icc (-d) d)
  have hK_sub : K ⊆ closedStrip d := by
    rintro _ ⟨⟨_, y⟩, ⟨_, hy⟩, rfl⟩; rw [mem_closedStrip_iff]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
      zero_add]
    exact abs_le.mpr hy
  have hK_cpt : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := (hK_cpt.image_of_continuousOn
    ((hcont.mono hK_sub).mul (by fun_prop : ContinuousOn (fun z : ℂ ↦ (Real.exp |z.re| : ℂ)) K))
    ).isBounded.subset_closedBall (0 : ℂ)
  set C₀ : ℝ := max (max M 0) (8 * Real.pi)
  have hbound : ∀ z ∈ closedStrip d, ‖ψ' z‖ ≤ C₀ * Real.exp (-|z.re|) := fun z hz ↦ by
    by_cases hs : |z.re| ≤ s₀
    · have hzK : z ∈ K := ⟨⟨z.re, z.im⟩, ⟨abs_le.mp hs, abs_le.mp (mem_closedStrip_iff.mp hz)⟩,
        Complex.re_add_im z⟩
      have h1 : ‖ψ' z * (Real.exp |z.re| : ℂ)‖ ≤ M := by
        simpa [dist_zero_right] using Metric.mem_closedBall.mp (hM (mem_image_of_mem _ hzK))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact ((le_div_iff₀ (Real.exp_pos _)).mpr
        (h1.trans ((le_max_left M 0).trans (le_max_left _ _)))).trans_eq
        (by rw [div_eq_mul_inv, ← Real.exp_neg])
    · push Not at hs
      have hs1 : 1 ≤ |z.re| := (le_max_left _ _).trans hs.le
      have hs_A : 16 ≤ |z.re| * c_d := (div_le_iff₀ hc_pos).mp ((le_max_right _ _).trans hs.le)
      have hexp_sq : |z.re| ^ 2 / 4 ≤ Real.exp |z.re| :=
        (le_of_eq (by ring)).trans ((pow_le_pow_left₀ (by positivity)
          (show |z.re| / 2 ≤ Real.exp (|z.re| / 2) by
            linarith [Real.add_one_le_exp (|z.re| / 2)]) 2).trans_eq
          (by rw [← Real.exp_natCast_mul]; congr 1; ring))
      have hsinh_x : |z.re| ^ 2 / 16 ≤ |Real.sinh z.re| := by
        have := exp_div_four_le_sinh hs1; rw [← abs_sinh_eq] at this; linarith
      set w : ℂ := (Real.pi / 2 : ℂ) * Complex.sinh z
      obtain ⟨hs_re, _⟩ := complex_sinh_re_im z
      have hcos_y : Real.cos d ≤ Real.cos z.im := Real.cos_abs z.im ▸
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (mem_closedStrip_iff.mp hz)
      set A : ℝ := c_d * |Real.sinh z.re|
      have hA_le : A ≤ |w.re| := by
        have hw_re : w.re = Real.pi / 2 * (Real.sinh z.re * Real.cos z.im) := by simp [w, hs_re]
        rw [hw_re, abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos zero_lt_two),
          abs_of_pos (hcos_d.trans_le hcos_y)]
        have := mul_le_mul_of_nonneg_left hcos_y (abs_nonneg (Real.sinh z.re))
        dsimp [A, c_d]; nlinarith [Real.pi_pos]
      have hA1 : 1 ≤ A := (show 1 ≤ c_d * (|z.re| ^ 2 / 16) by nlinarith).trans
        (mul_le_mul_of_nonneg_left hsinh_x hc_pos.le)
      have h2A : 2 * |z.re| ≤ 2 * A := (show 2 * |z.re| ≤ 2 * (c_d * (|z.re| ^ 2 / 16)) by
        nlinarith).trans (by nlinarith [mul_le_mul_of_nonneg_left hsinh_x hc_pos.le])
      have hden_ge : Real.exp (2 * |z.re|) / 16 ≤ ‖Complex.cosh w‖ ^ 2 := by
        have h1 : Real.exp A / 4 ≤ |Real.sinh w.re| := by
          rw [abs_sinh_eq]
          exact (exp_div_four_le_sinh hA1).trans (Real.sinh_strictMono.monotone hA_le)
        have h2 : Real.exp (2 * A) / 16 ≤ (Real.sinh w.re) ^ 2 := by
          rw [← sq_abs (Real.sinh w.re)]
          refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) h1 2)
          rw [div_pow, ← Real.exp_natCast_mul]; norm_num
        rw [sq_norm_complex_cosh]
        exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h2A) (by norm_num)).trans
          (h2.trans (le_add_of_nonneg_left (sq_nonneg _)))
      have hcosh_le : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
        have h1 : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
          rw [← sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le, sq_norm_complex_cosh, Real.cosh_sq']
          nlinarith [Real.cos_sq_le_one z.im]
        refine h1.trans ?_; rw [← Real.cosh_abs, Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (show -|z.re| ≤ |z.re| by linarith [abs_nonneg z.re])]
      dsimp only [ψ']
      rw [norm_div, norm_mul, Complex.norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, norm_pow]
      refine (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hcosh_le (div_pos Real.pi_pos zero_lt_two).le)
        (by positivity) hden_ge).trans ?_
      have heq : (Real.pi / 2 * Real.exp |z.re|) / (Real.exp (2 * |z.re|) / 16) =
          8 * Real.pi * Real.exp (-|z.re|) := by
        rw [div_eq_iff (by positivity),
          show 8 * Real.pi * Real.exp (-|z.re|) * (Real.exp (2 * |z.re|) / 16) =
            Real.pi / 2 * (Real.exp (-|z.re|) * Real.exp (2 * |z.re|)) by ring, ← Real.exp_add]
        congr 2; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hL : 0 ≤ (b - a) / 2 := div_nonneg (sub_nonneg.mpr hab) zero_le_two
  have hC₀ : 0 ≤ C₀ := (le_max_right M 0).trans (le_max_left _ _)
  refine ⟨(b - a) / 2 * C₀, mul_nonneg hL hC₀, ?_⟩
  rw [hasBiExpStripDecay_iff,
    show deComplexWeight a b = fun z : ℂ ↦ (((b - a) / 2 : ℝ) : ℂ) * ψ' z from rfl]
  refine ⟨(differentiableOn_const _).mul hdiff, continuousOn_const.mul hcont, ?_, ?_⟩ <;>
    intro z hz hre <;>
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL, mul_assoc]
  · exact (mul_le_mul_of_nonneg_left (hbound z hz) hL).trans_eq
      (by rw [abs_of_nonpos hre, neg_neg, one_mul])
  · exact (mul_le_mul_of_nonneg_left (hbound z hz) hL).trans_eq
      (by rw [abs_of_nonneg hre, neg_one_mul])

/-- **Exponential + double-exponential convergence of `deQuadTrunc` on $1$**. -/
theorem abs_sub_deQuadTrunc_const_one_le {a b d h : ℝ}
    (hab : a < b) (hd0 : 0 < d) (hd : d < Real.pi / 2) (hh : 0 < h) (N : ℕ) :
    |(b - a) - deQuadTrunc (fun _ ↦ 1) a b h N| ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) *
          stripBoundaryL1 (deComplexWeight a b) d +
        2 * (b - a) * Real.exp h * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) := by
  obtain ⟨C, hC, hg⟩ := exists_hasBiExpStripDecay_deComplexWeight hab.le hd0 hd
  have hmain := abs_intervalIntegral_sub_deQuadTrunc_le_takahasiMori
    (f := fun _ ↦ (1 : ℝ)) (α := 1) (β := 1) (M := 1)
    hab hg hd0 zero_lt_one zero_lt_one hC zero_lt_one zero_lt_one zero_le_one hh
    (fun _ ↦ by simp) (fun _ _ ↦ by simp) N
  rw [show (∫ x in a..b, (1 : ℝ)) = b - a by simp] at hmain
  exact hmain.trans_eq
    (by simp only [min_self, mul_one, add_sub_cancel_right, Real.rpow_one, div_one])

/-- **Convergence of `deQuadTrunc (fun _ ↦ 1) a b (h N) N` to $b - a$** whenever $h(N) > 0$,
$h(N) \to 0$, and $N h(N) \to +\infty$. -/
theorem tendsto_deQuadTrunc_const_one {a b : ℝ} (hab : a < b) {h : ℕ → ℝ}
    (hh_pos : ∀ N, 0 < h N) (hh_zero : Tendsto h atTop (𝓝 0))
    (hNh_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N) atTop atTop) :
    Tendsto (fun N : ℕ ↦ deQuadTrunc (fun _ ↦ 1) a b (h N) N) atTop (𝓝 (b - a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set d : ℝ := Real.pi / 4
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd : d < Real.pi / 2 := by dsimp [d]; linarith [Real.pi_pos]
  let B₁ : ℝ := stripBoundaryL1 (deComplexWeight a b) d
  have h_inv_top : Tendsto (fun N : ℕ ↦ (Real.pi * d) / h N) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos Real.pi_pos hd0)
      (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hh_zero, Eventually.of_forall hh_pos⟩))
  have h_term1 : Tendsto (fun N : ℕ ↦
      (Real.exp (-Real.pi * d / h N) / (2 * Real.sinh (Real.pi * d / h N))) * B₁)
      atTop (𝓝 0) := by
    have hprod : Tendsto (fun u : ℝ ↦ (Real.exp (-u) / (2 * Real.sinh u)) * B₁) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul
        (tendsto_inv_atTop_zero.comp
          (Real.sinhOrderIso.tendsto_atTop.const_mul_atTop' zero_lt_two))).mul_const B₁
    exact (hprod.comp h_inv_top).congr fun N ↦ by dsimp [Function.comp_def]; rw [neg_mul, neg_div]
  have h_term2 : Tendsto (fun N : ℕ ↦
      2 * (b - a) * Real.exp (h N) * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h N)))
      atTop (𝓝 0) := by
    have h1 := ((Real.continuous_exp.tendsto 0).comp hh_zero).const_mul (2 * (b - a))
    have hs : Tendsto (fun N : ℕ ↦ -Real.pi * Real.sinh ((N : ℝ) * h N)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos
        (Real.sinhOrderIso.tendsto_atTop.comp hNh_top))).congr fun N ↦ by
          change -(Real.pi * Real.sinh ((N : ℝ) * h N)) = -Real.pi * Real.sinh ((N : ℝ) * h N)
          ring
    simpa using h1.mul (Real.tendsto_exp_atBot.comp hs)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa only [add_zero] using h_term1.add h_term2)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_sub_deQuadTrunc_const_one_le hab hd0 hd (hh_pos N) N

/-- **Positive witness (unbounded endpoint singularity)**: for $f(x) = x^{-1/2}$ on $(0, 1)$, the
improper double-exponential pullback is integrable on $\mathbb{R}$ and evaluates to $2$. -/
theorem integral_dePullback_inv_sqrt_zero_one :
    Integrable (fun t : ℝ ↦ (deAbscissa 0 1 t) ^ (-1 / 2 : ℝ) * deWeight 0 1 t) ∧
      (∫ t : ℝ, (deAbscissa 0 1 t) ^ (-1 / 2 : ℝ) * deWeight 0 1 t) = 2 := by
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))
  refine ⟨(integrable_dePullback_iff zero_lt_one _).mpr hint_Ioo, ?_⟩
  rw [integral_dePullback_eq_intervalIntegral zero_lt_one (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num

/-- **Negative witness (interior jump discontinuity)**: for $a < c_0 < b$, the interior step
function $f(x) = \mathbf{1}_{(c_0, \infty)}(x)$ produces a discontinuous double-exponential
pullback $t \mapsto f(x_{a, b}(t)) w_{a, b}(t)$ on $\mathbb{R}$. -/
theorem not_continuous_dePullback_step {a b c₀ : ℝ} (ha : a < c₀) (hb : c₀ < b) :
    ¬ Continuous (fun t : ℝ ↦
      (if c₀ < deAbscissa a b t then (1 : ℝ) else 0) * deWeight a b t) := by
  intro hcont
  have hab : a < b := ha.trans hb
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, deAbscissa a b t₀ = c₀ := by
    rw [← mem_range, range_deAbscissa hab]; exact ⟨ha, hb⟩
  let g : ℝ → ℝ := fun t ↦ (if c₀ < deAbscissa a b t then (1 : ℝ) else 0) * deWeight a b t
  have hg_zero : g t₀ = 0 := by simp [g, ht₀]
  have hlim_zero : Tendsto g (𝓝[>] t₀) (𝓝 0) :=
    hg_zero ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_pos : Tendsto g (𝓝[>] t₀) (𝓝 (deWeight a b t₀)) := by
    refine (((continuous_deWeight a b).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
    simp [g, ht₀ ▸ strictMono_deAbscissa hab ht]
  linarith [tendsto_nhds_unique hlim_pos hlim_zero, deWeight_pos hab t₀]

end Quadrature

end
