module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

/-!
# Soft-Edge Airy Limit of the GUE Hermite Correlation Kernel

Pure-proof under standard Lean axioms that the finite-`N` GUE Hermite correlation kernel converges
pointwise at the soft
edge `λ = 2 + u N^{-2/3}` to the Airy kernel `K_Ai(u, v) = ∫_{0}^{∞} Ai(u + w) Ai(v + w) dw`,
with uniform exponential right-tail bounds for the rescaled Hermite functions and diagonal kernels.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped Polynomial
namespace ProbabilityTheory
/-! ### Core definitions -/
/-- The finite-`N` Hermite correlation kernel `K_N(x, y) = ∑_{j < N} ψ_j(x) ψ_j(y)`. -/
def hermiteKernel (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j y

/-- Definitional expansion of `ProbabilityTheory.hermiteKernel`. -/
theorem hermiteKernel_def (N : ℕ) (x y : ℝ) :
    hermiteKernel N x y =
      ∑ j ∈ Finset.range N, TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j y := by
  rfl

/-- The GUE soft-edge coordinate map `x_N(u) = √(2 N) + u / (√2 N^{1/6})`. -/
def gueEdgeScale (N : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (2 * N) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))

/-- The edge-rescaled Hermite correlation kernel at the GUE soft edge. -/
def rescaledHermiteKernel (N : ℕ) (u v : ℝ) : ℝ :=
  (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
    hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v)

/-- The edge-rescaled `n`-th Hermite function `2^{-1/4} N^{1/12} ψ_n(x_N(u))`. -/
def rescaledHermiteFunc (N n : ℕ) (u : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
    TauCeti.hermiteFunction n (gueEdgeScale N u)

/-- The Airy function via the shifted contour `t = w + i`:
`Ai(u) = (2 π)⁻¹ Re ∫ exp(i ((w + i)^3 / 3 + u (w + i))) dw`. -/
def airyEdgeFunc (u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ w : ℝ, Complex.exp
      (Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (u : ℂ) * ((w : ℂ) + Complex.I)))).re

/-- The Airy correlation kernel `K_Ai(u, v) = ∫_{0}^{∞} Ai(u + w) Ai(v + w) dw`. -/
def airyEdgeKernel (u v : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), airyEdgeFunc (u + w) * airyEdgeFunc (v + w)

@[simp] theorem hermiteKernel_zero (x y : ℝ) : hermiteKernel 0 x y = 0 := by simp [hermiteKernel]

theorem hermiteKernel_symm (N : ℕ) (x y : ℝ) : hermiteKernel N x y = hermiteKernel N y x := by
  simp only [hermiteKernel, mul_comm]

@[simp] theorem gueEdgeScale_zero_arg (N : ℕ) : gueEdgeScale N 0 = Real.sqrt (2 * N) := by
  simp [gueEdgeScale]

@[simp] theorem rescaledHermiteKernel_zero (u v : ℝ) : rescaledHermiteKernel 0 u v = 0 := by
  simp [rescaledHermiteKernel]

theorem rescaledHermiteKernel_symm (N : ℕ) (u v : ℝ) :
    rescaledHermiteKernel N u v = rescaledHermiteKernel N v u := by
  simp only [rescaledHermiteKernel, hermiteKernel_symm]

theorem airyEdgeKernel_symm (u v : ℝ) : airyEdgeKernel u v = airyEdgeKernel v u := by
  simp only [airyEdgeKernel, mul_comm]

/-! ### Elementary real and complex analytic helpers -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f' x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  hf0.trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx))
    (by simp) ht ht

private lemma hasDerivAt_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
  simpa using ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith)

private lemma hasDerivAt_pow_div_const (k : ℕ) (c : ℝ) (hc : c = (k + 1 : ℝ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / c) (x ^ k) x := by
  have hne : c ≠ 0 := by rw [hc]; positivity
  convert (hasDerivAt_pow (k + 1) x).div_const c using 1; rw [hc]; push_cast; field_simp [hne]

private lemma quad_le_log_one_add {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2))
    (f' := fun x ↦ x ^ 2 / (1 + x)) (by simp) (fun x hx ↦ by
      have hpos : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
      convert (hasDerivAt_log_one_add (mem_Ici.mp hx)).fun_sub
        ((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)) using 1
      field_simp [hpos]; ring) (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
    (f' := fun x ↦ x ^ 3 / (1 + x)) (by simp) (fun x hx ↦ by
      have hpos : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
      convert (((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)).fun_add
        (hasDerivAt_pow_div_const 2 3 (by norm_num) x)).fun_sub
        (hasDerivAt_log_one_add (mem_Ici.mp hx)) using 1
      field_simp [hpos]; ring) (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma quartic_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4))
    (f' := fun x ↦ x ^ 4 / (1 + x)) (by simp) (fun x hx ↦ by
      have hpos : (1 + x : ℝ) ≠ 0 := by linarith [mem_Ici.mp hx]
      convert (hasDerivAt_log_one_add (mem_Ici.mp hx)).fun_sub
        ((((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)).fun_add
          (hasDerivAt_pow_div_const 2 3 (by norm_num) x)).fun_sub
          (hasDerivAt_pow_div_const 3 4 (by norm_num) x)) using 1
      field_simp [hpos]; ring) (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma abs_arctan_sub_cubic_le (θ : ℝ) :
    |Real.arctan θ - (θ - θ ^ 3 / 3)| ≤ |θ| ^ 5 / 5 := by
  have hpos_case : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.arctan x - (x - x ^ 3 / 3) ∧ Real.arctan x - (x - x ^ 3 / 3) ≤ x ^ 5 / 5 := by
    intro x hx
    have hfd : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.arctan z - (z - z ^ 3 / 3))
        (y ^ 4 / (1 + y ^ 2)) y := fun y ↦ by
      have hne : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
      convert (Real.hasDerivAt_arctan y).fun_sub
        ((hasDerivAt_id' y).fun_sub (hasDerivAt_pow_div_const 2 3 (by norm_num) y)) using 1
      field_simp [hne]; ring
    exact ⟨nonneg_of_hasDerivAt_nonneg (by simp) (fun y _ ↦ hfd y) (fun _ _ ↦ by positivity) hx, by
      have h2 := nonneg_of_hasDerivAt_nonneg
        (f := fun z ↦ z ^ 5 / 5 - (Real.arctan z - (z - z ^ 3 / 3)))
        (f' := fun y ↦ y ^ 6 / (1 + y ^ 2)) (by simp) (fun y _ ↦ by
          have hne : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
          convert (hasDerivAt_pow_div_const 4 5 (by norm_num) y).fun_sub (hfd y) using 1
          field_simp [hne]; ring) (fun _ _ ↦ by positivity) hx
      linarith⟩
  rcases le_total 0 θ with hθ | hθ
  · obtain ⟨h1, h2⟩ := hpos_case θ hθ; rw [abs_of_nonneg h1, abs_of_nonneg hθ]; exact h2
  · obtain ⟨h1, h2⟩ := hpos_case (-θ) (neg_nonneg.mpr hθ)
    rw [show Real.arctan (-θ) - (-θ - (-θ) ^ 3 / 3) = -(Real.arctan θ - (θ - θ ^ 3 / 3)) by
      rw [Real.arctan_neg]; ring] at h1 h2
    rw [← abs_neg, abs_of_nonneg h1, ← abs_neg, abs_of_nonneg (neg_nonneg.mpr hθ)]; exact h2

private lemma one_sub_I_mul_pow (n : ℕ) (θ : ℝ) :
    (1 - Complex.I * (θ : ℂ)) ^ n =
      Complex.exp ((((n : ℝ) / 2 * Real.log (1 + θ ^ 2) : ℝ) : ℂ) -
        Complex.I * (((n : ℝ) * Real.arctan θ : ℝ) : ℂ)) := by
  have h1 : Complex.exp (((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) -
      Complex.I * ((Real.arctan θ : ℝ) : ℂ)) = 1 - Complex.I * (θ : ℂ) := by
    have hpos : 0 < 1 + θ ^ 2 := by positivity
    have hsp : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.mpr hpos
    rw [show (((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) - Complex.I * ((Real.arctan θ : ℝ) : ℂ)) =
        ((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) + ((-Real.arctan θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show Real.exp (Real.log (1 + θ ^ 2) / 2) = Real.sqrt (1 + θ ^ 2) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, div_eq_mul_inv]; ring_nf,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext <;> simp [mul_inv_cancel₀ hsp.ne', mul_div_cancel₀ _ hsp.ne']
  rw [← h1, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-b * t ^ 2)) :=
  ((integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])).norm).congr
    (ae_of_all _ fun t ↦ by simp [Real.rpow_natCast, abs_of_pos (Real.exp_pos _)])

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have h1 := (pow_le_pow_left₀ (by linarith)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) m).trans_eq
    (mul_pow 2 _ m)
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha m]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb m]
  exact h1.trans (by gcongr)

private lemma mul_exp_mul_exp (C c u v w : ℝ) :
    (C * Real.exp (-c * (u + w))) * (C * Real.exp (-c * (v + w))) =
      C ^ 2 * Real.exp (-c * (u + v)) * Real.exp (-(2 * c) * w) := by
  rw [show (C * Real.exp (-c * (u + w))) * (C * Real.exp (-c * (v + w))) =
      C ^ 2 * (Real.exp (-c * (u + w)) * Real.exp (-c * (v + w))) by ring,
    ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma re_neg_sq_div_two_add (y x v : ℝ) :
    (-(((x : ℂ) + Complex.I * (v : ℂ)) ^ 2 / 2) +
      Complex.I * (y : ℂ) * ((x : ℂ) + Complex.I * (v : ℂ))).re =
      v ^ 2 / 2 - y * v - (1 / 2 : ℝ) * x ^ 2 := by
  rw [show -(((x : ℂ) + Complex.I * (v : ℂ)) ^ 2 / 2) +
      Complex.I * (y : ℂ) * ((x : ℂ) + Complex.I * (v : ℂ)) =
      ((v ^ 2 / 2 - y * v - (1 / 2 : ℝ) * x ^ 2 : ℝ) : ℂ) +
        Complex.I * ((x * (y - v) : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

/-! ### Properties of `airyEdgeFunc` and `airyEdgeKernel` -/

private def airyEdgeIntegrand (u w : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (u : ℂ) * ((w : ℂ) + Complex.I)))

private lemma airyEdgeExponent_eq (u w : ℝ) :
    Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (u : ℂ) * ((w : ℂ) + Complex.I)) =
      ((-w ^ 2 + 1 / 3 - u : ℝ) : ℂ) + Complex.I * ((w ^ 3 / 3 + (u - 1) * w : ℝ) : ℂ) := by
  push_cast; ring_nf
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
    show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring

private lemma norm_airyEdgeIntegrand (u w : ℝ) :
    ‖airyEdgeIntegrand u w‖ = Real.exp (-w ^ 2 + 1 / 3 - u) := by
  simp only [airyEdgeIntegrand, airyEdgeExponent_eq, Complex.norm_exp, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, add_zero]

private lemma abs_airyEdgeFunc_le (u : ℝ) :
    |airyEdgeFunc u| ≤ (Real.exp (1 / 3) / (2 * Real.sqrt Real.pi)) * Real.exp (-u) := by
  have hint : ∫ w : ℝ, ‖airyEdgeIntegrand u w‖ =
      Real.exp (1 / 3) * Real.exp (-u) * Real.sqrt Real.pi := by
    rw [show (fun w : ℝ ↦ ‖airyEdgeIntegrand u w‖) =
        fun w : ℝ ↦ (Real.exp (1 / 3) * Real.exp (-u)) * Real.exp (-(1 : ℝ) * w ^ 2) by
      funext w; rw [norm_airyEdgeIntegrand, ← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      integral_const_mul, integral_gaussian (1 : ℝ), div_one]
  have hpi := Real.pi_pos; have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  rw [airyEdgeFunc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * |(∫ w : ℝ, airyEdgeIntegrand u w).re|
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (1 / 3) * Real.exp (-u) * Real.sqrt Real.pi) := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq hint)
    _ = _ := by field_simp [hpi.ne', hsp.ne']; nlinarith [Real.mul_self_sqrt hpi.le]

/-- The contour-integral Airy function `airyEdgeFunc` is continuous on `ℝ`. -/
theorem continuous_airyEdgeFunc : Continuous airyEdgeFunc := by
  unfold airyEdgeFunc; refine continuous_const.mul (Complex.continuous_re.comp ?_)
  rw [continuous_iff_continuousAt]; intro u₀
  refine continuousAt_of_dominated
    (bound := fun w : ℝ ↦ Real.exp (1 / 3 - u₀ + 1) * Real.exp (-(1 : ℝ) * w ^ 2))
    (Eventually.of_forall fun u ↦ (by unfold airyEdgeIntegrand; fun_prop :
      Continuous (fun w : ℝ ↦ airyEdgeIntegrand u w)).aestronglyMeasurable)
    ?_ ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _)
    (ae_of_all _ fun w ↦ (by unfold airyEdgeIntegrand; fun_prop :
      Continuous (fun u : ℝ ↦ airyEdgeIntegrand u w)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
  refine ae_of_all _ fun w ↦ ?_
  change ‖airyEdgeIntegrand u w‖ ≤ Real.exp (1 / 3 - u₀ + 1) * Real.exp (-(1 : ℝ) * w ^ 2)
  rw [norm_airyEdgeIntegrand, ← Real.exp_add]
  have hdist : |u - u₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu
  exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hdist).1])

/-- The diagonal Airy kernel `airyEdgeKernel u u` is nonnegative and decays exponentially on
every half-line `[a, ∞)`. -/
theorem exists_exp_bound_airyEdgeKernel_diag (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ u ≥ a,
      0 ≤ airyEdgeKernel u u ∧ airyEdgeKernel u u ≤ C * Real.exp (-c * u) := by
  set C₀ : ℝ := Real.exp (1 / 3) / (2 * Real.sqrt Real.pi)
  refine ⟨C₀ ^ 2 / 2, by positivity, 2, by norm_num, fun u _ ↦ ⟨integral_nonneg fun _ ↦
    mul_self_nonneg _, ?_⟩⟩
  have hbound : ∀ w : ℝ, airyEdgeFunc (u + w) * airyEdgeFunc (u + w) ≤
      (C₀ ^ 2 * Real.exp (-2 * u)) * Real.exp (-2 * w) := fun w ↦ by
    have h1 := mul_le_mul (abs_airyEdgeFunc_le (u + w)) (abs_airyEdgeFunc_le (u + w))
      (abs_nonneg _) (by positivity)
    change _ ≤ (C₀ * Real.exp (-(u + w))) * (C₀ * Real.exp (-(u + w))) at h1
    rw [show airyEdgeFunc (u + w) * airyEdgeFunc (u + w) =
      |airyEdgeFunc (u + w)| * |airyEdgeFunc (u + w)| by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]]
    exact h1.trans_eq (by
      simpa [one_mul, neg_one_mul, show -(u + u) = -2 * u by ring] using mul_exp_mul_exp C₀ 1 u u w)
  have hint_rhs : IntegrableOn (fun w : ℝ ↦ (C₀ ^ 2 * Real.exp (-2 * u)) * Real.exp (-2 * w))
      (Ioi 0) := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  have hint_lhs : IntegrableOn (fun w : ℝ ↦ airyEdgeFunc (u + w) * airyEdgeFunc (u + w)) (Ioi 0) :=
    Integrable.mono' hint_rhs
      ((continuous_airyEdgeFunc.comp (continuous_const.add continuous_id)).mul
        (continuous_airyEdgeFunc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]; exact hbound w)
  calc airyEdgeKernel u u
      ≤ ∫ w in Ioi (0 : ℝ), (C₀ ^ 2 * Real.exp (-2 * u)) * Real.exp (-2 * w) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun w _ ↦ hbound w
    _ = (C₀ ^ 2 * Real.exp (-2 * u)) * ∫ w in Ioi (0 : ℝ), Real.exp (-2 * w) :=
        integral_const_mul _ _
    _ = (C₀ ^ 2 / 2) * Real.exp (-2 * u) := by
        rw [integral_exp_mul_Ioi (a := -2) (by norm_num) 0]; simp; ring

/-- The Airy correlation kernel `airyEdgeKernel` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_airyEdgeKernel : Continuous (Function.uncurry airyEdgeKernel) := by
  rw [continuous_iff_continuousAt]; intro p₀
  set C₀ : ℝ := Real.exp (1 / 3) / (2 * Real.sqrt Real.pi)
  refine continuousAt_of_dominated
    (bound := fun w : ℝ ↦ C₀ ^ 2 * Real.exp (2 - p₀.1 - p₀.2) * Real.exp (-2 * w))
    (Eventually.of_forall fun _ ↦
      ((continuous_airyEdgeFunc.comp (continuous_const.add continuous_id)).mul
        (continuous_airyEdgeFunc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    ?_ ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
    (ae_of_all _ fun _ ↦
      ((continuous_airyEdgeFunc.comp (continuous_fst.add continuous_const)).mul
        (continuous_airyEdgeFunc.comp (continuous_snd.add continuous_const))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
  refine ae_of_all _ fun w ↦ ?_
  have hd : max (dist p.1 p₀.1) (dist p.2 p₀.2) < 1 := by
    simpa [Prod.dist_eq] using Metric.mem_ball.mp hp
  have h1 : |p.1 - p₀.1| < 1 := by simpa [Real.dist_eq] using (max_lt_iff.mp hd).1
  have h2 : |p.2 - p₀.2| < 1 := by simpa [Real.dist_eq] using (max_lt_iff.mp hd).2
  rw [Real.norm_eq_abs, abs_mul]
  calc |airyEdgeFunc (p.1 + w)| * |airyEdgeFunc (p.2 + w)|
      ≤ (C₀ * Real.exp (-(p.1 + w))) * (C₀ * Real.exp (-(p.2 + w))) :=
        mul_le_mul (abs_airyEdgeFunc_le _) (abs_airyEdgeFunc_le _) (abs_nonneg _) (by positivity)
    _ = C₀ ^ 2 * Real.exp (-(p.1 + p.2)) * Real.exp (-2 * w) := by
        simpa [one_mul, neg_one_mul] using mul_exp_mul_exp C₀ 1 p.1 p.2 w
    _ ≤ C₀ ^ 2 * Real.exp (2 - p₀.1 - p₀.2) * Real.exp (-2 * w) := by
        gcongr; linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).1]

/-! ### Positivity, Cauchy--Schwarz, and telescoping integral formula for `hermiteKernel` -/

/-- The diagonal of the edge-rescaled Hermite kernel is nonnegative. -/
theorem rescaledHermiteKernel_nonneg_diag (N : ℕ) (u : ℝ) : 0 ≤ rescaledHermiteKernel N u u := by
  unfold rescaledHermiteKernel hermiteKernel
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Cauchy--Schwarz bound `|K̃_N(u, v)| ≤ √(K̃_N(u, u) K̃_N(v, v))` for `rescaledHermiteKernel`. -/
theorem abs_rescaledHermiteKernel_le_sqrt (N : ℕ) (u v : ℝ) :
    |rescaledHermiteKernel N u v| ≤
      Real.sqrt (rescaledHermiteKernel N u u * rescaledHermiteKernel N v v) := by
  set s : ℝ := 1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))
  have hcs : (hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v)) ^ 2 ≤
      hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N u) *
        hermiteKernel N (gueEdgeScale N v) (gueEdgeScale N v) := by
    simpa only [hermiteKernel, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j ↦ TauCeti.hermiteFunction j (gueEdgeScale N u))
      (fun j ↦ TauCeti.hermiteFunction j (gueEdgeScale N v))
  rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
  change (s * hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v)) ^ 2 ≤
    (s * hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N u)) *
      (s * hermiteKernel N (gueEdgeScale N v) (gueEdgeScale N v))
  linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg s),
    mul_pow s (hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v)) 2]

private lemma tendsto_hermiteFunction_atTop (n : ℕ) :
    Tendsto (TauCeti.hermiteFunction n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (TauCeti.hermiteSchwartzMap n).decay' 1 0
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 1 ((|C| + 1) / ε), fun x hx ↦ ?_⟩
  have hxpos : 0 < x := by linarith [(le_max_left 1 _).trans hx]
  have hdec := hC x
  simp only [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero, abs_of_pos hxpos] at hdec
  change x * |TauCeti.hermiteSchwartzMap n x| ≤ C at hdec
  rw [TauCeti.hermiteSchwartzMap_apply] at hdec; rw [Real.dist_eq, sub_zero]
  refine ((le_div_iff₀' hxpos).mpr hdec).trans_lt ?_; rw [div_lt_iff₀ hxpos]
  linarith [(div_le_iff₀ hε).mp ((le_max_right 1 _).trans hx), le_abs_self C]

/-- **Telescoping integral formula for `hermiteKernel`**: differentiating `t ↦ K_N(x + t, y + t)`
telescopes via `TauCeti.hasDerivAt_hermiteFunction`, so FTC on `(0, ∞)` yields the exact integral
representation. -/
theorem hermiteKernel_eq_integral_Ioi {N : ℕ} (_hN : 1 ≤ N) (x y : ℝ) :
    hermiteKernel N x y =
      Real.sqrt ((N : ℝ) / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          (TauCeti.hermiteFunction N (x + t) * TauCeti.hermiteFunction (N - 1) (y + t) +
            TauCeti.hermiteFunction (N - 1) (x + t) * TauCeti.hermiteFunction N (y + t)) := by
  let F : ℝ → ℝ := fun t ↦ hermiteKernel N (x + t) (y + t)
  let G : ℝ → ℝ := fun t ↦ -(Real.sqrt ((N : ℝ) / 2) *
    (TauCeti.hermiteFunction N (x + t) * TauCeti.hermiteFunction (N - 1) (y + t) +
      TauCeti.hermiteFunction (N - 1) (x + t) * TauCeti.hermiteFunction N (y + t)))
  have hderiv : ∀ t : ℝ, HasDerivAt F (G t) t := fun t ↦ by
    let T : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) / 2) *
      (TauCeti.hermiteFunction k (x + t) * TauCeti.hermiteFunction (k - 1) (y + t) +
        TauCeti.hermiteFunction (k - 1) (x + t) * TauCeti.hermiteFunction k (y + t))
    have hshift : ∀ (j : ℕ) (z : ℝ), HasDerivAt (fun s : ℝ ↦ TauCeti.hermiteFunction j (z + s))
        (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) (z + t) -
          Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) (z + t)) t := fun j z ↦ by
      simpa only [Function.comp_def, mul_one] using
        (TauCeti.hasDerivAt_hermiteFunction j (z + t)).comp t ((hasDerivAt_id' t).const_add z)
    have hsum := HasDerivAt.fun_sum (u := Finset.range N) fun j _ ↦ show
      HasDerivAt (fun s ↦ TauCeti.hermiteFunction j (x + s) * TauCeti.hermiteFunction j (y + s))
        (T j - T (j + 1)) t from by
      convert (hshift j x).fun_mul (hshift j y) using 1
      simp only [T, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring
    rwa [Finset.sum_range_sub' T N, show T 0 - T N = G t by simp [T, G]] at hsum
  have hint_prod : ∀ m k (a b : ℝ), Integrable (fun t : ℝ ↦
      TauCeti.hermiteFunction m (a + t) * TauCeti.hermiteFunction k (b + t)) := fun m k a b ↦ by
    refine Integrable.mono'
      (((TauCeti.memLp_two_hermiteFunction m).integrable_sq.comp_add_left a).add
        ((TauCeti.memLp_two_hermiteFunction k).integrable_sq.comp_add_left b))
      (((TauCeti.continuous_hermiteFunction m).comp (continuous_const.add continuous_id)).mul
        ((TauCeti.continuous_hermiteFunction k).comp
          (continuous_const.add continuous_id))).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    set u₁ := TauCeti.hermiteFunction m (a + t); set u₂ := TauCeti.hermiteFunction k (b + t)
    nlinarith [sq_nonneg (|u₁| - |u₂|), sq_abs u₁, sq_abs u₂]
  have hintG : IntegrableOn G (Ioi 0) :=
    (((hint_prod N (N - 1) x y).add (hint_prod (N - 1) N x y)).const_mul _).neg.integrableOn
  have htop : Tendsto F atTop (𝓝 0) := by
    have hlim : ∀ (j : ℕ) (z : ℝ),
        Tendsto (fun t : ℝ ↦ TauCeti.hermiteFunction j (z + t)) atTop (𝓝 0) := fun j z ↦
      (tendsto_hermiteFunction_atTop j).comp (tendsto_atTop_add_const_left atTop z tendsto_id)
    simpa [F, hermiteKernel] using tendsto_finsetSum (Finset.range N) fun j _ ↦
      (hlim j x).mul (hlim j y)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hintG htop
  rw [show F 0 = hermiteKernel N x y by simp [F], zero_sub,
    show ∫ t in Ioi (0 : ℝ), G t = -(Real.sqrt ((N : ℝ) / 2) * ∫ t in Ioi (0 : ℝ),
        (TauCeti.hermiteFunction N (x + t) * TauCeti.hermiteFunction (N - 1) (y + t) +
          TauCeti.hermiteFunction (N - 1) (x + t) * TauCeti.hermiteFunction N (y + t))) by
      simp only [G, integral_neg, integral_const_mul]] at hftc
  linarith

private lemma rescaledHermiteKernel_eq_integral_Ioi {N : ℕ} (hN : 1 ≤ N) (u v : ℝ) :
    rescaledHermiteKernel N u v =
      (1 / 2) * ∫ w in Set.Ioi (0 : ℝ),
        (rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (v + w) +
          rescaledHermiteFunc N (N - 1) (u + w) * rescaledHermiteFunc N N (v + w)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [rescaledHermiteKernel, hermiteKernel_eq_integral_Ioi hN]
  set σ : ℝ := 1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))
  have hchg := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ TauCeti.hermiteFunction N (gueEdgeScale N u + t) *
        TauCeti.hermiteFunction (N - 1) (gueEdgeScale N v + t) +
      TauCeti.hermiteFunction (N - 1) (gueEdgeScale N u + t) *
        TauCeti.hermiteFunction N (gueEdgeScale N v + t)) (0 : ℝ) (by positivity : 0 < σ)
  rw [mul_zero, smul_eq_mul] at hchg; rw [← hchg]
  simp_rw [show ∀ z w : ℝ, gueEdgeScale N z + σ * w = gueEdgeScale N (z + w) from
    fun z w ↦ by simp only [gueEdgeScale, σ]; ring]
  have hconst : σ * Real.sqrt ((N : ℝ) / 2) * σ =
      (1 / 2) * (((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12))) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
    have hN6ne : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
    simp only [σ, Real.sqrt_div hNpos.le, Real.sqrt_eq_rpow]
    rw [show 1 / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 6)) *
        ((N : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2)) *
        (1 / ((2 : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 6))) =
        ((N : ℝ) ^ ((1 : ℝ) / 2) / ((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6))) /
          (((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ ((1 : ℝ) / 2)) by
      field_simp [h2ne, hN6ne],
      show (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6) = (N : ℝ) ^ ((1 : ℝ) / 3) by
        rw [← Real.rpow_add hNpos]; norm_num,
      show (N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 6) by
        rw [← Real.rpow_sub hNpos]; norm_num,
      show (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
        rw [← Real.rpow_add h2pos]; norm_num,
      show ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) =
        ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (N : ℝ) ^ ((1 : ℝ) / 6) by
      rw [show (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) =
          ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
            ((N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12)) by ring,
        ← Real.rpow_add h2pos, ← Real.rpow_add hNpos, ← Real.rpow_neg h2pos.le]; norm_num]
    field_simp [h2ne]
  rw [show ∫ w in Ioi (0 : ℝ),
        (rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (v + w) +
          rescaledHermiteFunc N (N - 1) (u + w) * rescaledHermiteFunc N N (v + w)) =
      (((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) *
        ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12))) * ∫ w in Ioi (0 : ℝ),
          (TauCeti.hermiteFunction N (gueEdgeScale N (u + w)) *
              TauCeti.hermiteFunction (N - 1) (gueEdgeScale N (v + w)) +
            TauCeti.hermiteFunction (N - 1) (gueEdgeScale N (u + w)) *
              TauCeti.hermiteFunction N (gueEdgeScale N (v + w))) by
    rw [← integral_const_mul]; congr 1; funext w; simp only [rescaledHermiteFunc]; ring]
  linear_combination (∫ w in Ioi (0 : ℝ),
    (TauCeti.hermiteFunction N (gueEdgeScale N (u + w)) *
        TauCeti.hermiteFunction (N - 1) (gueEdgeScale N (v + w)) +
      TauCeti.hermiteFunction (N - 1) (gueEdgeScale N (u + w)) *
        TauCeti.hermiteFunction N (gueEdgeScale N (v + w)))) * hconst

/-! ### Fourier integral representation and horizontal contour shift -/

private def hermiteFourierIntegrand (n : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I * z) ^ n * Complex.exp (-(z ^ 2 / 2) + Complex.I * (y : ℂ) * z)

private lemma hermiteFourier_norm_le (n : ℕ) (y x v c : ℝ) (hv : |v| ≤ |c|) :
    ‖hermiteFourierIntegrand n y ((x : ℂ) + Complex.I * (v : ℂ))‖ ≤
    Real.exp (c ^ 2 / 2 + |y| * |c|) * (2 : ℝ) ^ n *
      (|x| ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2) + |c| ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
  simp only [hermiteFourierIntegrand, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_exp, re_neg_sq_div_two_add]
  have hpow := (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (by simp; linarith) : ‖(x : ℂ) + Complex.I * (v : ℂ)‖ ≤ |x| + |c|)
    n).trans (pow_add_le_two_pow_mul (abs_nonneg x) (abs_nonneg c) n)
  have hv2 : v ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs v, ← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hyv : -y * v ≤ |y| * |c| := by
    linarith [(neg_le_abs (y * v)).trans_eq (abs_mul y v),
      mul_le_mul_of_nonneg_left hv (abs_nonneg y)]
  have hexp : Real.exp (v ^ 2 / 2 - y * v - (1 / 2 : ℝ) * x ^ 2) ≤
      Real.exp (c ^ 2 / 2 + |y| * |c|) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

private lemma integrable_hermiteFourier (n : ℕ) (y c : ℝ) :
    Integrable (fun s : ℝ ↦ hermiteFourierIntegrand n y ((s : ℂ) + Complex.I * (c : ℂ))) :=
  Integrable.mono'
    (((integrable_abs_pow_mul_exp_neg_mul_sq n (by norm_num)).add
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)).const_mul _)
    (by unfold hermiteFourierIntegrand; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun s ↦ hermiteFourier_norm_le n y s c c le_rfl)

private lemma hermite_fourier_integral_complex (n : ℕ) (y : ℝ) :
    ∫ t : ℝ, hermiteFourierIntegrand n y (t : ℂ) =
      ((Real.sqrt (2 * Real.pi) * Polynomial.aeval y (Polynomial.hermite n) *
        Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
  induction n generalizing y with
  | zero =>
    simp only [hermiteFourierIntegrand, pow_zero, one_mul, Polynomial.hermite_zero, map_one,
      mul_one]
    rw [show (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 / 2) + Complex.I * (y : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * (y : ℂ)) * (t : ℂ) + 0)
        by funext t; congr 1; ring,
      integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num) (Complex.I * (y : ℂ)) 0,
      show ((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) by
        rw [show (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity)],
      show Complex.exp (0 - (Complex.I * (y : ℂ)) ^ 2 / (4 * -(1 / 2 : ℂ))) =
          (Real.exp (-(y ^ 2 / 2)) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1
        calc _ = -(Complex.I ^ 2 * (y : ℂ) ^ 2) / (-2 : ℂ) := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring]; push_cast; ring
  | succ n ih =>
    let F : ℝ → ℝ → ℂ := fun z t ↦ hermiteFourierIntegrand n z (t : ℂ)
    let F' : ℝ → ℝ → ℂ := fun z t ↦ -hermiteFourierIntegrand (n + 1) z (t : ℂ)
    have hdiff_F : ∀ t z : ℝ, HasDerivAt (fun w : ℝ ↦ F w t) (F' z t) z := fun t z ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ Complex.I * (w : ℂ) * (t : ℂ)) (Complex.I * (t : ℂ)) z := by
        simpa using ((hasDerivAt_id' z).ofReal_comp.const_mul Complex.I).mul_const (t : ℂ)
      dsimp only [F, F', hermiteFourierIntegrand]
      convert (h1.const_add (-((t : ℂ) ^ 2 / 2))).cexp.const_mul ((-Complex.I * (t : ℂ)) ^ n)
        using 1; rw [pow_succ]; ring
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (bound := fun t : ℝ ↦ |t| ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) univ_mem
      (Eventually.of_forall fun z ↦ (by dsimp only [F]; unfold hermiteFourierIntegrand; fun_prop :
        Continuous (F z)).aestronglyMeasurable)
      (by simpa [F] using integrable_hermiteFourier n y 0)
      (by dsimp only [F']; unfold hermiteFourierIntegrand; fun_prop :
        Continuous (F' y)).aestronglyMeasurable
      (ae_of_all _ fun t z _ ↦ by
        simp only [F', hermiteFourierIntegrand, norm_neg, norm_mul, norm_pow, Complex.norm_I,
          one_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre := re_neg_sq_div_two_add z t 0
        simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_div, sub_zero, zero_sub] at hre
        rw [hre]; exact le_of_eq (by congr 2; ring))
      (integrable_abs_pow_mul_exp_neg_mul_sq (n + 1) (by norm_num))
      (ae_of_all _ fun t z _ ↦ hdiff_F t z)).2
    have hderiv_rhs : HasDerivAt
        (fun z : ℝ ↦ ((Real.sqrt (2 * Real.pi) * Polynomial.aeval z (Polynomial.hermite n) *
          Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ))
        (-((Real.sqrt (2 * Real.pi) * Polynomial.aeval y (Polynomial.hermite (n + 1)) *
          Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ)) y := by
      have hE : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)))
          (-y * Real.exp (-(y ^ 2 / 2))) y := by
        simpa [mul_comm] using (hasDerivAt_pow_div_const 1 2 (by norm_num) y).neg.exp
      have hreal : HasDerivAt
          (fun z : ℝ ↦ Real.sqrt (2 * Real.pi) * Polynomial.aeval z (Polynomial.hermite n) *
            Real.exp (-(z ^ 2 / 2)))
          (-(Real.sqrt (2 * Real.pi) * Polynomial.aeval y (Polynomial.hermite (n + 1)) *
            Real.exp (-(y ^ 2 / 2)))) y := by
        convert ((Polynomial.hasDerivAt_aeval (Polynomial.hermite n) y).const_mul
          (Real.sqrt (2 * Real.pi))).fun_mul hE using 1
        rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]; ring
      simpa using hreal.ofReal_comp
    rw [show (fun z : ℝ ↦ ∫ t : ℝ, F z t) = _ from funext ih] at hderiv_int
    have huniq := hderiv_int.unique hderiv_rhs
    simp only [F', integral_neg] at huniq; exact neg_inj.mp huniq

/-- Fourier integral representation of the Hermite polynomial times the Gaussian envelope. -/
theorem hermite_mul_exp_eq_fourier_re (n : ℕ) (x : ℝ) :
    Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2)) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (x ^ 2 / 2) *
        (∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ n *
          Complex.exp (-((t : ℂ) ^ 2 / 2) +
            Complex.I * ((x * Real.sqrt 2 : ℝ) : ℂ) * (t : ℂ))).re := by
  change _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (x ^ 2 / 2) *
    (∫ t : ℝ, hermiteFourierIntegrand n (x * Real.sqrt 2) (t : ℂ)).re
  rw [hermite_fourier_integral_complex n (x * Real.sqrt 2), Complex.ofReal_re,
    show (x * Real.sqrt 2) ^ 2 / 2 = x ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring,
    show Real.exp (-(x ^ 2 / 2)) = Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [(by positivity : Real.sqrt (2 * Real.pi) ≠ 0)]

/-- Horizontal contour shift of the Hermite Fourier integral by any height `c : ℝ`. -/
theorem hermite_fourier_integral_shift (n : ℕ) (y c : ℝ) :
    ∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ n *
        Complex.exp (-((t : ℂ) ^ 2 / 2) + Complex.I * (y : ℂ) * (t : ℂ)) =
      ∫ s : ℝ, (-Complex.I * ((s : ℂ) + Complex.I * (c : ℂ))) ^ n *
        Complex.exp (-(((s : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
          Complex.I * (y : ℂ) * ((s : ℂ) + Complex.I * (c : ℂ))) := by
  let f : ℂ → ℂ := hermiteFourierIntegrand n y
  have hrect : ∀ R : ℝ,
      (∫ x : ℝ in -R..R, f (x : ℂ)) - (∫ x : ℝ in -R..R, f ((x : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I * (∫ v : ℝ in (0 : ℝ)..c, f ((R : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I * (∫ v : ℝ in (0 : ℝ)..c, f ((-R : ℂ) + (v : ℂ) * Complex.I)) = 0 := fun R ↦ by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-(R : ℂ))
      ((R : ℂ) + (c : ℂ) * Complex.I)
      (by unfold f hermiteFourierIntegrand; fun_prop : Differentiable ℂ f).differentiableOn
    simpa only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.I_im, sub_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add,
      smul_eq_mul, Complex.ofReal_neg] using h
  have h_vert : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..c,
        f (((sgn * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn; rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := |c| * Real.exp (c ^ 2 / 2 + |y| * |c|) * (2 : ℝ) ^ n
    have hpow_lim : ∀ k : ℕ,
        Tendsto (fun R : ℝ ↦ |R| ^ k * Real.exp (-(1 / 2 : ℝ) * R ^ 2)) atTop (𝓝 0) := fun k ↦
      ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ)) (by norm_num)
        (s := (k : ℝ))).comp atTop_le_cocompact).congr fun _ ↦ by
        simp only [Function.comp_def, Real.rpow_natCast]
    have hdom : Tendsto (fun R : ℝ ↦
        M * (|R| ^ n * Real.exp (-(1 / 2 : ℝ) * R ^ 2) +
          |c| ^ n * Real.exp (-(1 / 2 : ℝ) * R ^ 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * R ^ 2)) atTop (𝓝 0) := by
        simpa only [pow_zero, one_mul] using hpow_lim 0
      simpa using ((hpow_lim n).add (h0.const_mul (|c| ^ n))).const_mul M
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hdom
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := c)
      (C := Real.exp (c ^ 2 / 2 + |y| * |c|) * (2 : ℝ) ^ n *
        (|R| ^ n * Real.exp (-(1 / 2 : ℝ) * R ^ 2) + |c| ^ n * Real.exp (-(1 / 2 : ℝ) * R ^ 2)))
      (f := fun v : ℝ ↦ f (((sgn * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) fun v hv ↦ by
        have hv_le : |v| ≤ |c| := by
          rcases le_total 0 c with hc | hc
          · rw [Set.uIoc_of_le hc] at hv; rw [abs_of_nonneg hv.1.le, abs_of_nonneg hc]; exact hv.2
          · rw [Set.uIoc_of_ge hc] at hv; rw [abs_of_nonpos hv.2, abs_of_nonpos hc]; linarith [hv.1]
        have hbd := hermiteFourier_norm_le n y (sgn * R) v c hv_le
        rw [show |sgn * R| = |R| by rw [abs_mul, hsgn, one_mul],
          show (sgn * R) ^ 2 = R ^ 2 by rw [mul_pow, ← sq_abs sgn, hsgn]; ring] at hbd
        simpa only [f, mul_comm Complex.I (v : ℂ)] using hbd
    refine hle.trans_eq ?_; rw [sub_zero]; simp only [M]; ring
  have hleft : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, f (x : ℂ)) atTop (𝓝 (∫ t : ℝ, f (t : ℂ))) :=
    intervalIntegral_tendsto_integral (by simpa [f] using integrable_hermiteFourier n y 0)
      tendsto_neg_atTop_atBot tendsto_id
  have hright : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, f ((x : ℂ) + (c : ℂ) * Complex.I)) atTop
      (𝓝 (∫ s : ℝ, f ((s : ℂ) + (c : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral
      ((integrable_hermiteFourier n y c).congr (ae_of_all _ fun s ↦ by
        simp only [f, mul_comm Complex.I (c : ℂ)])) tendsto_neg_atTop_atBot tendsto_id
  have hv_pos : Tendsto (fun R : ℝ ↦ Complex.I *
      ∫ v : ℝ in (0 : ℝ)..c, f ((R : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using (h_vert 1 (by norm_num)).const_mul Complex.I
  have hv_neg : Tendsto (fun R : ℝ ↦ Complex.I *
      ∫ v : ℝ in (0 : ℝ)..c, f ((-R : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [neg_mul, one_mul] using (h_vert (-1) (by norm_num)).const_mul Complex.I
  have hzero := tendsto_nhds_unique (((hleft.sub hright).add hv_pos).sub hv_neg)
    (by simp_rw [hrect]; exact tendsto_const_nhds)
  have heq : ∫ t : ℝ, f (t : ℂ) = ∫ s : ℝ, f ((s : ℂ) + (c : ℂ) * Complex.I) :=
    sub_eq_zero.mp (by simpa using hzero)
  exact heq.trans (by
    congr 1; funext s; simp only [f, hermiteFourierIntegrand, mul_comm Complex.I (c : ℂ)])

/-! ### Saddle-point representation, uniform exponential tail, and pointwise Airy limit -/

private def rSixth (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 6)

private lemma rSixth_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rSixth N := by unfold rSixth; positivity

private lemma one_le_rSixth {N : ℕ} (hN : 1 ≤ N) : 1 ≤ rSixth N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

private lemma rSixth_cube {N : ℕ} (hN : 1 ≤ N) : (rSixth N) ^ 3 = Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [rSixth, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num

private lemma rSixth_six {N : ℕ} (hN : 1 ≤ N) : (rSixth N) ^ 6 = (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [rSixth, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num

private lemma gueEdgeScale_mul_sqrt_two {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    gueEdgeScale N u * Real.sqrt 2 = 2 * (rSixth N) ^ 3 + u / rSixth N := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [gueEdgeScale, add_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (Real.sqrt 2) (Real.sqrt (N : ℝ)), mul_assoc,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt (N : ℝ)) 2,
    ← rSixth_cube hN, rSixth]; congr 1; field_simp [hs2]

private lemma log_rSixth_le {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (1 + 1 / (rSixth N) ^ 2) ≤ (rSixth N) ^ 4 - (rSixth N) ^ 2 / 2 + 1 / 3 := by
  have hr_pos := rSixth_pos hN; rw [← rSixth_six hN]
  calc _ ≤ (rSixth N) ^ 6 * (1 / (rSixth N) ^ 2 - (1 / (rSixth N) ^ 2) ^ 2 / 2 +
        (1 / (rSixth N) ^ 2) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left (log_one_add_le_cubic (by positivity)) (by positivity)
    _ = _ := by field_simp [hr_pos.ne']

private lemma stirling_prefactor_eq {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
      (1 / (Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi))) =
      (1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N))) *
        (rSixth N)⁻¹ * Real.exp ((N : ℝ) / 2) / ((Real.sqrt (N : ℝ)) ^ N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hst_pos : 0 < Stirling.stirlingSeq N :=
    (Real.sqrt_pos.mpr Real.pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hfac : (N.factorial : ℝ) =
      Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N := by
    rw [Stirling.stirlingSeq]
    field_simp [(by positivity : Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N ≠ 0)]
  have hsqrt_fac : Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt (Stirling.stirlingSeq N) * (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) *
        Real.pi ^ ((1 : ℝ) / 4) * (Real.sqrt (N : ℝ)) ^ N / Real.exp ((N : ℝ) / 2) := by
    rw [hfac, div_pow, show Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) *
        ((N : ℝ) ^ N / Real.exp 1 ^ N) * Real.sqrt Real.pi =
        (Stirling.stirlingSeq N * (Real.sqrt (2 * (N : ℝ)) * Real.sqrt Real.pi) * (N : ℝ) ^ N) /
          Real.exp 1 ^ N by ring,
      Real.sqrt_div (by positivity),
      show Real.sqrt ((Real.exp 1) ^ N) = Real.exp ((N : ℝ) / 2) by
        rw [← Real.exp_natCast_mul, mul_one, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.sqrt ((N : ℝ) ^ N) = (Real.sqrt (N : ℝ)) ^ N by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, mul_comm],
      show Real.sqrt (Real.sqrt (2 * (N : ℝ))) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)
        by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (Real.sqrt_nonneg 2),
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul h2pos.le, ← Real.rpow_mul hNpos.le]; norm_num,
      show Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((1 : ℝ) / 4) by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num]; ring
  rw [hsqrt_fac, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow 2,
    Real.sqrt_eq_rpow Real.pi, neg_div]
  field_simp [(by positivity : Real.sqrt (Stirling.stirlingSeq N) ≠ 0),
    (by positivity : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0), (by positivity : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0),
    (by positivity : (N : ℝ) ^ ((1 : ℝ) / 4) ≠ 0), (rSixth_pos hN).ne',
    (by positivity : Real.pi ^ ((1 : ℝ) / 4) ≠ 0), (by positivity : Real.pi ^ ((1 : ℝ) / 2) ≠ 0),
    (by positivity : Real.pi ^ ((3 : ℝ) / 4) ≠ 0), (by positivity : (Real.sqrt (N : ℝ)) ^ N ≠ 0),
    (Real.exp_pos ((N : ℝ) / 2)).ne']
  calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 12) * 2 * Real.pi ^ ((3 : ℝ) / 4) * rSixth N
      = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2) * ((N : ℝ) ^ ((1 : ℝ) / 12) * rSixth N) *
          Real.pi ^ ((3 : ℝ) / 4) := by ring
    _ = ((2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 4) *
          (Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 2)) := by
        rw [show (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 = (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 2)
            by rw [show (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 : ℝ)
              by rw [Real.rpow_one], ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]; norm_num,
          show (N : ℝ) ^ ((1 : ℝ) / 12) * rSixth N = (N : ℝ) ^ ((1 : ℝ) / 4) by
            rw [rSixth, ← Real.rpow_add hNpos]; norm_num,
          ← show Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 2) = Real.pi ^ ((3 : ℝ) / 4) by
            rw [← Real.rpow_add Real.pi_pos]; norm_num]
    _ = _ := by ring

private def shiftExponent (N : ℕ) (u c : ℝ) : ℝ :=
  let y : ℝ := gueEdgeScale N u * Real.sqrt 2
  y ^ 2 / 4 + c ^ 2 / 2 - c * y + (N : ℝ) / 2 + (N : ℝ) * Real.log (c / Real.sqrt (N : ℝ))

private def shiftedIntegrand (N n : ℕ) (u c s : ℝ) : ℂ :=
  let y : ℝ := gueEdgeScale N u * Real.sqrt 2
  ((Real.sqrt (N : ℝ) : ℂ) / ((c : ℂ) - Complex.I * (s : ℂ))) ^ (N - n) *
    (1 - Complex.I * ((s / c : ℝ) : ℂ)) ^ N *
    Complex.exp (-((s : ℂ) ^ 2 / 2) + Complex.I * ((y - c : ℝ) : ℂ) * (s : ℂ))

private lemma rescaledHermiteFunc_shifted_eq {N n : ℕ} (hN : 1 ≤ N) (hn : n = N ∨ n = N - 1)
    (u c : ℝ) (hc : 0 < c) :
    rescaledHermiteFunc N n u =
      (1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N))) *
        (rSixth N)⁻¹ * Real.exp (shiftExponent N u c) *
        (∫ s : ℝ, shiftedIntegrand N n u c s).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  set y : ℝ := gueEdgeScale N u * Real.sqrt 2
  have hshift_eq : ∀ s : ℝ,
      hermiteFourierIntegrand n y ((s : ℂ) + Complex.I * (c : ℂ)) =
      (((Real.exp (c ^ 2 / 2 - c * y) * c ^ N / (Real.sqrt (N : ℝ)) ^ (N - n) : ℝ) : ℂ)) *
        shiftedIntegrand N n u c s := fun s ↦ by
    have hdenom : (c : ℂ) - Complex.I * (s : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
    have hfactor : (c : ℂ) - Complex.I * (s : ℂ) =
        (c : ℂ) * (1 - Complex.I * ((s / c : ℝ) : ℂ)) := by push_cast; field_simp [hc_ne]
    simp only [hermiteFourierIntegrand, shiftedIntegrand]
    rw [show -Complex.I * ((s : ℂ) + Complex.I * (c : ℂ)) = (c : ℂ) - Complex.I * (s : ℂ) by
        linear_combination -(c : ℂ) * Complex.I_sq,
      show ((c : ℂ) - Complex.I * (s : ℂ)) ^ n =
          ((c : ℂ) - Complex.I * (s : ℂ)) ^ N / ((c : ℂ) - Complex.I * (s : ℂ)) ^ (N - n) by
        rw [eq_div_iff (pow_ne_zero _ hdenom), ← pow_add,
          Nat.add_sub_of_le (by rcases hn with rfl | rfl <;> omega)],
      show Complex.exp (-(((s : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
          Complex.I * (y : ℂ) * ((s : ℂ) + Complex.I * (c : ℂ))) =
          (Real.exp (c ^ 2 / 2 - c * y) : ℂ) *
            Complex.exp (-((s : ℂ) ^ 2 / 2) + Complex.I * ((y - c : ℝ) : ℂ) * (s : ℂ)) by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast
        linear_combination (-(c : ℂ) ^ 2 / 2 + (y : ℂ) * (c : ℂ)) * Complex.I_sq,
      hfactor, mul_pow, ← hfactor, div_pow]; simp only [y]; push_cast
    field_simp [pow_ne_zero (N - n) (Complex.ofReal_ne_zero.mpr hsqrtN_pos.ne'),
      pow_ne_zero (N - n) hdenom]
  have hfac_ratio : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) / (Real.sqrt (N : ℝ)) ^ (N - n) := by
    rcases hn with rfl | rfl
    · simp
    · rw [show N - (N - 1) = 1 by omega, pow_one,
        show (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) by
          cases N with | zero => omega | succ m => simp [Nat.factorial_succ],
        mul_assoc, Real.sqrt_mul hNpos.le]; field_simp [hsqrtN_pos.ne']
  simp only [hermiteFourierIntegrand] at hshift_eq
  rw [rescaledHermiteFunc, TauCeti.hermiteFunction_def, hermite_mul_exp_eq_fourier_re,
    hermite_fourier_integral_shift n y c, integral_congr_ae (ae_of_all _ hshift_eq),
    integral_const_mul, Complex.re_ofReal_mul, hfac_ratio,
    show (gueEdgeScale N u) ^ 2 / 2 = y ^ 2 / 4 by
      simp only [y, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  have hlog : Real.exp (shiftExponent N u c) =
      Real.exp (y ^ 2 / 4) * Real.exp (c ^ 2 / 2 - c * y) * Real.exp ((N : ℝ) / 2) *
        (c ^ N / (Real.sqrt (N : ℝ)) ^ N) := by
    rw [show shiftExponent N u c = y ^ 2 / 4 + (c ^ 2 / 2 - c * y) + (N : ℝ) / 2 +
        (N : ℝ) * Real.log (c / Real.sqrt (N : ℝ)) by simp only [shiftExponent, y]; ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_natCast_mul,
      Real.exp_log (div_pos hc hsqrtN_pos), div_pow]
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  calc _ = ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
            (1 / (Real.sqrt ((N.factorial : ℝ) * Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi)))) *
          (Real.exp (y ^ 2 / 4) * Real.exp (c ^ 2 / 2 - c * y) * c ^ N) *
          (∫ s : ℝ, shiftedIntegrand N n u c s).re := by
        field_simp [pow_ne_zero (N - n) hsqrtN_pos.ne',
          TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero N, hpi_ne]
    _ = _ := by rw [stirling_prefactor_eq hN, hlog]; ring

private lemma abs_rescaledHermiteFunc_le_master {N n : ℕ} (hN : 1 ≤ N) (hn : n = N ∨ n = N - 1)
    (u c : ℝ) (hc : Real.sqrt (N : ℝ) < c) :
    |rescaledHermiteFunc N n u| ≤
      (1 / (2 * Real.pi)) * ((rSixth N)⁻¹ * Real.sqrt (2 * Real.pi / (1 - (N : ℝ) / c ^ 2))) *
        Real.exp (shiftExponent N u c) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hc_pos : 0 < c := hsqrtN_pos.trans hc
  have hα_pos : 0 < 1 - (N : ℝ) / c ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    have := pow_lt_pow_left₀ hc hsqrtN_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hNpos.le] at this
  have hpre : 1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N)) ≤
      1 / (2 * Real.pi) := by
    have hpi := Real.pi_pos
    have hsqrt_st : Real.pi ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Stirling.stirlingSeq N) := by
      rw [show Real.pi ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt Real.pi) by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le]; norm_num]
      exact Real.sqrt_le_sqrt (Stirling.sqrt_pi_le_stirlingSeq (by omega))
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 2 * Real.pi = 2 * Real.pi ^ ((3 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) := by
          rw [mul_assoc, ← Real.rpow_add hpi]; norm_num
      _ ≤ _ := by gcongr
  have hg_norm : ∀ s : ℝ,
      ‖shiftedIntegrand N n u c s‖ ≤ Real.exp (-((1 - (N : ℝ) / c ^ 2) / 2) * s ^ 2) := fun s ↦ by
    have hratio : ‖((Real.sqrt (N : ℝ) : ℂ) / ((c : ℂ) - Complex.I * (s : ℂ))) ^ (N - n)‖ ≤ 1 := by
      rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrtN_pos]
      have hden : c ≤ ‖(c : ℂ) - Complex.I * (s : ℂ)‖ := by
        simpa using Complex.re_le_norm ((c : ℂ) - Complex.I * (s : ℂ))
      exact (div_le_one (hc_pos.trans_le hden)).mpr (hc.le.trans hden)
    have hexp : ‖Complex.exp (-((s : ℂ) ^ 2 / 2) +
        Complex.I * ((gueEdgeScale N u * Real.sqrt 2 - c : ℝ) : ℂ) * (s : ℂ))‖ =
        Real.exp (-(s ^ 2 / 2)) := by
      rw [Complex.norm_exp]; congr 1
      have hre := re_neg_sq_div_two_add (gueEdgeScale N u * Real.sqrt 2 - c) s 0
      simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, sub_zero, zero_sub] at hre
      rw [hre]; ring
    calc ‖shiftedIntegrand N n u c s‖
        = ‖((Real.sqrt (N : ℝ) : ℂ) / ((c : ℂ) - Complex.I * (s : ℂ))) ^ (N - n)‖ *
            (‖(1 - Complex.I * ((s / c : ℝ) : ℂ)) ^ N‖ *
              ‖Complex.exp (-((s : ℂ) ^ 2 / 2) +
                Complex.I * ((gueEdgeScale N u * Real.sqrt 2 - c : ℝ) : ℂ) * (s : ℂ))‖) := by
          simp only [shiftedIntegrand, norm_mul, mul_assoc]
      _ ≤ 1 * (Real.exp ((N : ℝ) / 2 * Real.log (1 + (s / c) ^ 2)) * Real.exp (-(s ^ 2 / 2))) := by
          rw [show ‖(1 - Complex.I * ((s / c : ℝ) : ℂ)) ^ N‖ =
            Real.exp ((N : ℝ) / 2 * Real.log (1 + (s / c) ^ 2)) by
              rw [one_sub_I_mul_pow, Complex.norm_exp]; simp, hexp]
          exact mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = Real.exp ((N : ℝ) / 2 * Real.log (1 + (s / c) ^ 2) - s ^ 2 / 2) := by
          rw [one_mul, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-((1 - (N : ℝ) / c ^ 2) / 2) * s ^ 2) := by
          apply Real.exp_le_exp.mpr
          have h1 := mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (s / c) ^ 2)] :
              Real.log (1 + (s / c) ^ 2) ≤ (s / c) ^ 2) (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
          have h2 : (N : ℝ) / 2 * (s / c) ^ 2 - s ^ 2 / 2 =
              -((1 - (N : ℝ) / c ^ 2) / 2) * s ^ 2 := by field_simp [hc_pos.ne']; ring
          linarith only [h1, h2]
  have hg_cont : Continuous (shiftedIntegrand N n u c) := by
    have hden_ne : ∀ s : ℝ, (c : ℂ) - Complex.I * (s : ℂ) ≠ 0 := fun s h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    unfold shiftedIntegrand
    refine (((continuous_const.div (by fun_prop) hden_ne).pow _).mul ?_).mul ?_ <;> fun_prop
  have hint_rhs := integrable_exp_neg_mul_sq (b := (1 - (N : ℝ) / c ^ 2) / 2) (by positivity)
  have hint_g : Integrable (fun s : ℝ ↦ ‖shiftedIntegrand N n u c s‖) :=
    Integrable.mono' hint_rhs hg_cont.norm.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hg_norm s)
  have hint_le : |(∫ s : ℝ, shiftedIntegrand N n u c s).re| ≤
      Real.sqrt (2 * Real.pi / (1 - (N : ℝ) / c ^ 2)) :=
    (Complex.abs_re_le_norm _).trans <| (norm_integral_le_integral_norm _).trans <|
      (integral_mono hint_g hint_rhs hg_norm).trans_eq <| by
        rw [integral_gaussian]; congr 1; field_simp [hα_pos.ne']
  have hr_pos := rSixth_pos hN
  rw [rescaledHermiteFunc_shifted_eq hN hn u c hc_pos, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N))) *
      (rSixth N)⁻¹ * Real.exp (shiftExponent N u c))]
  calc _ ≤ (1 / (2 * Real.pi)) * (rSixth N)⁻¹ * Real.exp (shiftExponent N u c) *
          Real.sqrt (2 * Real.pi / (1 - (N : ℝ) / c ^ 2)) := by gcongr
    _ = _ := by ring

private lemma rSixth_inv_sqrt_div_le {N : ℕ} (hN : 1 ≤ N) {m α : ℝ} (hm : 0 < m)
    (hα : 1 / (m * (rSixth N) ^ 2) ≤ α) :
    (rSixth N)⁻¹ * Real.sqrt (2 * Real.pi / α) ≤ Real.sqrt (2 * m * Real.pi) := by
  have hr := rSixth_pos hN
  have hdiv : 2 * Real.pi / α ≤ 2 * m * Real.pi * (rSixth N) ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hα).trans_eq
      (by field_simp [hr.ne'])
  calc _ ≤ (rSixth N)⁻¹ * Real.sqrt (2 * m * Real.pi * (rSixth N) ^ 2) := by gcongr
    _ = (rSixth N)⁻¹ * (Real.sqrt (2 * m * Real.pi) * rSixth N) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
    _ = _ := by field_simp [hr.ne']

/-- **Uniform exponential right-tail bound** for `rescaledHermiteFunc N n u` (`n ∈ {N, N - 1}`),
valid uniformly for all `N ≥ 1` and `u ≥ a`. -/
theorem exists_exp_bound_rescaledHermiteFunc (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n, (n = N ∨ n = N - 1) → ∀ u ≥ a,
      |rescaledHermiteFunc N n u| ≤ C * Real.exp (-c * u) := by
  set C : ℝ := Real.sqrt (2 / Real.pi) * Real.exp (1 / 3 + a ^ 2 / 4 + 7 / 8 * |a|)
  refine ⟨C, by positivity, 1 / 8, by norm_num, 1, fun N hN n hn u hu ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hr_pos := rSixth_pos hN; have hr2_ge : 1 ≤ (rSixth N) ^ 2 := one_le_pow₀ (one_le_rSixth hN)
  have hr3 := rSixth_cube hN; have hr6 := rSixth_six hN
  have hy_eq := gueEdgeScale_mul_sqrt_two hN u
  have hpi_eq : (1 / (2 * Real.pi)) * Real.sqrt (2 * 4 * Real.pi) = Real.sqrt (2 / Real.pi) := by
    rw [show (2 : ℝ) * 4 * Real.pi = 4 * (2 * Real.pi) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  rcases le_total u ((rSixth N) ^ 2) with hu_mod | hu_big
  · set c : ℝ := (rSixth N) ^ 3 + rSixth N
    have hm := abs_rescaledHermiteFunc_le_master hN hn u c (by rw [← hr3]; linarith)
    have hsqrt_le : (rSixth N)⁻¹ * Real.sqrt (2 * Real.pi / (1 - (N : ℝ) / c ^ 2)) ≤
        Real.sqrt (2 * 4 * Real.pi) := by
      refine (rSixth_inv_sqrt_div_le hN (m := 2) (by norm_num) ?_).trans
        (Real.sqrt_le_sqrt (by linarith [Real.pi_pos]))
      rw [show 1 - (N : ℝ) / c ^ 2 = (2 * (rSixth N) ^ 2 + 1) / ((rSixth N) ^ 2 + 1) ^ 2 by
        rw [← hr6]; simp only [c]
        field_simp [hr_pos.ne', (by positivity : (rSixth N) ^ 2 + 1 ≠ 0)]; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hE_le : shiftExponent N u c ≤ 1 / 3 + a ^ 2 / 4 + 7 / 8 * |a| - (1 / 8) * u := by
      have hcr : c / Real.sqrt (N : ℝ) = 1 + 1 / (rSixth N) ^ 2 := by
        rw [← hr3]; simp only [c]; field_simp [hr_pos.ne']
      have halg : (gueEdgeScale N u * Real.sqrt 2) ^ 2 / 4 + c ^ 2 / 2 -
          c * (gueEdgeScale N u * Real.sqrt 2) + (N : ℝ) / 2 =
          -(rSixth N) ^ 4 + (rSixth N) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth N) ^ 2) := by
        rw [hy_eq, ← hr6]; simp only [c]; field_simp [hr_pos.ne']; ring
      have hu2 : u ^ 2 / (4 * (rSixth N) ^ 2) - u ≤ a ^ 2 / 4 + 7 / 8 * |a| - (1 / 8) * u := by
        rcases le_total 0 u with hu0 | hu0
        · have h1 : u ^ 2 / (4 * (rSixth N) ^ 2) ≤ u / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith only [h1, hu0, show 0 ≤ a ^ 2 / 4 + 7 / 8 * |a| by positivity]
        · have hu_abs : u ^ 2 ≤ a ^ 2 := by
            rw [← sq_abs u, ← sq_abs a]
            exact pow_le_pow_left₀ (abs_nonneg u)
              (by rw [abs_of_nonpos hu0, abs_of_nonpos (hu.trans hu0)]; linarith) 2
          have h2 : u ^ 2 / (4 * (rSixth N) ^ 2) ≤ a ^ 2 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg a]
          linarith only [h2, hu, hu0, neg_le_abs a]
      dsimp only [shiftExponent]; rw [halg, hcr]; linarith only [log_rSixth_le hN, hu2]
    calc |rescaledHermiteFunc N n u|
        ≤ (1 / (2 * Real.pi)) * Real.sqrt (2 * 4 * Real.pi) *
            Real.exp (1 / 3 + a ^ 2 / 4 + 7 / 8 * |a| - (1 / 8) * u) := hm.trans (by gcongr)
      _ = C * Real.exp (-(1 / 8) * u) := by
          rw [hpi_eq]; simp only [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · set c : ℝ := (gueEdgeScale N u * Real.sqrt 2) / 2; set t : ℝ := u / (2 * (rSixth N) ^ 4)
    have ht_ge : 1 / (2 * (rSixth N) ^ 2) ≤ t := by
      simp only [t]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
    have hc_eq : c = (rSixth N) ^ 3 * (1 + t) := by
      simp only [c, t, hy_eq]; field_simp [hr_pos.ne']
    have hm := abs_rescaledHermiteFunc_le_master hN hn u c
      (by rw [← hr3, hc_eq]; nlinarith [pow_pos hr_pos 3])
    have hsqrt_le : (rSixth N)⁻¹ * Real.sqrt (2 * Real.pi / (1 - (N : ℝ) / c ^ 2)) ≤
        Real.sqrt (2 * 4 * Real.pi) := by
      refine rSixth_inv_sqrt_div_le hN (m := 4) (by norm_num) ?_
      have h1 : 1 - (N : ℝ) / c ^ 2 = 1 - 1 / (1 + t) ^ 2 := by
        rw [hc_eq, ← hr6]; field_simp [hr_pos.ne', (by positivity : 1 + t ≠ 0)]
      have h2 : 1 - 1 / (1 + 1 / (2 * (rSixth N) ^ 2)) ^ 2 ≤ 1 - 1 / (1 + t) ^ 2 := by gcongr
      refine (le_trans ?_ h2).trans_eq h1.symm
      have hpos1 : 0 < 1 + 1 / (2 * (rSixth N) ^ 2) := by positivity
      rw [show 1 - 1 / (1 + 1 / (2 * (rSixth N) ^ 2)) ^ 2 =
          (1 / (rSixth N) ^ 2 + 1 / (4 * (rSixth N) ^ 4)) /
            (1 + 1 / (2 * (rSixth N) ^ 2)) ^ 2 by field_simp [hpos1.ne', hr_pos.ne']; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hhalf : 1 / (2 * (rSixth N) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsq : (1 + 1 / (2 * (rSixth N) ^ 2)) ^ 2 ≤ 9 / 4 := by nlinarith
      have hmul : (4 * (rSixth N) ^ 2) * (1 / (rSixth N) ^ 2) = 4 := by field_simp [hr_pos.ne']
      have hpos_r : (1 / (rSixth N) ^ 2 : ℝ) ≤ 1 / (rSixth N) ^ 2 + 1 / (4 * (rSixth N) ^ 4) := by
        linarith [show (0 : ℝ) ≤ 1 / (4 * (rSixth N) ^ 4) by positivity]
      nlinarith only [hsq, hmul, hpos_r, hr2_ge]
    have hE_le : shiftExponent N u c ≤ -(1 / 8) * u := by
      have hcr : c / Real.sqrt (N : ℝ) = 1 + t := by rw [hc_eq, ← hr3]; field_simp [hr_pos.ne']
      have halg : (gueEdgeScale N u * Real.sqrt 2) ^ 2 / 4 + c ^ 2 / 2 -
          c * (gueEdgeScale N u * Real.sqrt 2) + (N : ℝ) / 2 = -(N : ℝ) * (t + t ^ 2 / 2) := by
        rw [show gueEdgeScale N u * Real.sqrt 2 = 2 * c by simp only [c]; ring, hc_eq, ← hr6]; ring
      have hstep := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)] : Real.log (1 + t) ≤ t)
        hNpos.le
      have ht2 : (N : ℝ) * t ^ 2 / 2 = u ^ 2 / (8 * (rSixth N) ^ 2) := by
        rw [← hr6]; simp only [t]; field_simp [hr_pos.ne']; ring
      have hu2 : (1 / 8) * u ≤ u ^ 2 / (8 * (rSixth N) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [pow_pos hr_pos 2]
      dsimp only [shiftExponent]; rw [halg, hcr]; linarith only [hstep, ht2, hu2]
    have hC_ge : Real.sqrt (2 / Real.pi) ≤ C :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp (by positivity))
    calc |rescaledHermiteFunc N n u|
        ≤ (1 / (2 * Real.pi)) * Real.sqrt (2 * 4 * Real.pi) * Real.exp (-(1 / 8) * u) :=
          hm.trans (by gcongr)
      _ = Real.sqrt (2 / Real.pi) * Real.exp (-(1 / 8) * u) := by rw [hpi_eq]
      _ ≤ C * Real.exp (-(1 / 8) * u) := by gcongr

private def saddleIntegrand (N k : ℕ) (u w : ℝ) : ℂ :=
  let r : ℝ := rSixth N; let c : ℝ := r ^ 3 + r; let y : ℝ := 2 * r ^ 3 + u / r
  let E : ℝ := -r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) + (N : ℝ) * Real.log (1 + 1 / r ^ 2)
  let θ : ℝ := w / (r ^ 2 + 1)
  ((r ^ 3 : ℝ) / ((c : ℂ) - Complex.I * ((w * r : ℝ) : ℂ))) ^ k *
    Complex.exp ((E : ℂ) + (((N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * r) ^ 2 / 2 : ℝ) : ℂ) +
      Complex.I * ((-(N : ℝ) * Real.arctan θ + (w * r) * (y - c) : ℝ) : ℂ))

private lemma rescaledHermiteFunc_eq_saddleIntegral {N n : ℕ} (hN : 1 ≤ N)
    (hn : n = N ∨ n = N - 1) (u : ℝ) :
    rescaledHermiteFunc N n u =
      (1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N))) *
        (∫ w : ℝ, saddleIntegrand N (N - n) u w).re := by
  have hr_pos := rSixth_pos hN; have hr3 := rSixth_cube hN; have hr6 := rSixth_six hN
  have hy_eq := gueEdgeScale_mul_sqrt_two hN u
  set c : ℝ := (rSixth N) ^ 3 + rSixth N
  set E : ℝ := -(rSixth N) ^ 4 + (rSixth N) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth N) ^ 2) +
    (N : ℝ) * Real.log (1 + 1 / (rSixth N) ^ 2)
  have hE_eq : shiftExponent N u c = E := by
    have hcr : c / Real.sqrt (N : ℝ) = 1 + 1 / (rSixth N) ^ 2 := by
      rw [← hr3]; simp only [c]; field_simp [hr_pos.ne']
    rw [shiftExponent, hy_eq, hcr, ← hr6]; simp only [E, c, ← hr6]; field_simp [hr_pos.ne']; ring
  have hchg := Measure.integral_comp_mul_right (shiftedIntegrand N n u c) (rSixth N)
  rw [abs_of_pos (inv_pos.mpr hr_pos), Complex.real_smul] at hchg
  have hint_eq : (rSixth N)⁻¹ * (∫ s : ℝ, shiftedIntegrand N n u c s).re * Real.exp E =
      (∫ w : ℝ, saddleIntegrand N (N - n) u w).re := by
    have hre := congrArg Complex.re hchg; simp only [Complex.re_ofReal_mul] at hre
    rw [← hre, mul_comm _ (Real.exp E), ← Complex.re_ofReal_mul, ← integral_const_mul]
    congr 1; congr 1; funext w
    have hθ : w * rSixth N / c = w / ((rSixth N) ^ 2 + 1) := by
      simp only [c]; field_simp [hr_pos.ne', (by positivity : (rSixth N) ^ 2 + 1 ≠ 0)]
    simp only [shiftedIntegrand, saddleIntegrand]
    rw [hθ, one_sub_I_mul_pow, ← hr3, hy_eq, Complex.ofReal_exp,
      mul_left_comm (Complex.exp (E : ℂ)), mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; simp only [E, c]; push_cast; ring
  rw [rescaledHermiteFunc_shifted_eq hN hn u c (by positivity), hE_eq]
  linear_combination (1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq N))) *
    hint_eq

private lemma norm_saddleIntegrand_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (u w : ℝ) :
    ‖saddleIntegrand N k u w‖ ≤
      Real.exp (1 / 3 - u + u ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
  have hr_pos := rSixth_pos hN; have hr2_ge : 1 ≤ (rSixth N) ^ 2 := one_le_pow₀ (one_le_rSixth hN)
  have hr6 := rSixth_six hN; set c : ℝ := (rSixth N) ^ 3 + rSixth N
  set E : ℝ := -(rSixth N) ^ 4 + (rSixth N) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth N) ^ 2) +
    (N : ℝ) * Real.log (1 + 1 / (rSixth N) ^ 2)
  set θ : ℝ := w / ((rSixth N) ^ 2 + 1)
  have hratio : ‖((((rSixth N) ^ 3 : ℝ) : ℂ) /
      ((c : ℂ) - Complex.I * ((w * rSixth N : ℝ) : ℂ))) ^ k‖ ≤ 1 := by
    rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr_pos 3)]
    have hre : c ≤ ‖(c : ℂ) - Complex.I * ((w * rSixth N : ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero] using
        Complex.re_le_norm ((c : ℂ) - Complex.I * ((w * rSixth N : ℝ) : ℂ))
    rw [div_le_one (lt_of_lt_of_le (by positivity : 0 < c) hre)]
    exact (by simp only [c]; linarith : (rSixth N) ^ 3 ≤ c).trans hre
  have hE_le : E ≤ 1 / 3 - u + u ^ 2 / 4 := by
    have hu2 : u ^ 2 / (4 * (rSixth N) ^ 2) ≤ u ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg u]
    simp only [E]; linarith only [log_rSixth_le hN, hu2]
  have hw_le : (N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * rSixth N) ^ 2 / 2 ≤
      -(1 / 4 : ℝ) * w ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ ^ 2)] :
        Real.log (1 + θ ^ 2) ≤ θ ^ 2) (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
    have h2 : (N : ℝ) / 2 * θ ^ 2 - (w * rSixth N) ^ 2 / 2 =
        -w ^ 2 * ((2 * (rSixth N) ^ 4 + (rSixth N) ^ 2) / (2 * ((rSixth N) ^ 2 + 1) ^ 2)) := by
      rw [← hr6]; simp only [θ]; field_simp [(by positivity : (rSixth N) ^ 2 + 1 ≠ 0)]; ring
    have h3 : 1 / 4 ≤ (2 * (rSixth N) ^ 4 + (rSixth N) ^ 2) / (2 * ((rSixth N) ^ 2 + 1) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    nlinarith [sq_nonneg w]
  calc ‖saddleIntegrand N k u w‖
      = ‖((((rSixth N) ^ 3 : ℝ) : ℂ) / ((c : ℂ) - Complex.I * ((w * rSixth N : ℝ) : ℂ))) ^ k‖ *
          Real.exp (E + ((N : ℝ) / 2 * Real.log (1 + θ ^ 2) - (w * rSixth N) ^ 2 / 2)) := by
        simp only [saddleIntegrand, norm_mul, Complex.norm_exp, c, E, θ]; congr 2
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    _ ≤ 1 * Real.exp ((1 / 3 - u + u ^ 2 / 4) + (-(1 / 4 : ℝ) * w ^ 2)) :=
        mul_le_mul hratio (Real.exp_le_exp.mpr (add_le_add hE_le hw_le))
          (Real.exp_pos _).le zero_le_one
    _ = _ := by rw [one_mul, Real.exp_add]

private def invR2 (N : ℕ) : ℝ := 1 / (rSixth (N + 1)) ^ 2

private lemma tendsto_invR2 : Tendsto invR2 atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp <|
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp <|
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_one_add_invR2 : Tendsto (fun N : ℕ ↦ 1 + invR2 N) atTop (𝓝 1) := by
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_invR2

private lemma tendsto_saddle_re (u w : ℝ) :
    Tendsto (fun N : ℕ ↦
      (-(rSixth (N + 1)) ^ 4 + (rSixth (N + 1)) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth (N + 1)) ^ 2) +
        ((N + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (rSixth (N + 1)) ^ 2)) +
      (((N + 1 : ℕ) : ℝ) / 2 * Real.log (1 + (w / ((rSixth (N + 1)) ^ 2 + 1)) ^ 2) -
        (w * rSixth (N + 1)) ^ 2 / 2)) atTop (𝓝 (-w ^ 2 + 1 / 3 - u)) := by
  have hE_lim : Tendsto (fun N : ℕ ↦
      -(rSixth (N + 1)) ^ 4 + (rSixth (N + 1)) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth (N + 1)) ^ 2) +
        ((N + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (rSixth (N + 1)) ^ 2)) atTop (𝓝 (1 / 3 - u)) := by
    have hlu : Tendsto (fun N : ℕ ↦ u ^ 2 / 4 * invR2 N) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_invR2.const_mul (u ^ 2 / 4)
    have hl1 : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) * invR2 N) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_invR2.const_mul (1 / 4 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [add_zero, sub_zero] using
        ((tendsto_const_nhds (x := 1 / 3 - u)).add hlu).sub hl1)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := 1 / 3 - u)).add hlu)
      (fun N ↦ ?_) (fun N ↦ ?_)
    · have hrpos := rSixth_pos (Nat.succ_pos N)
      have hq := mul_le_mul_of_nonneg_left
        (quartic_le_log_one_add (t := 1 / (rSixth (N + 1)) ^ 2) (by positivity))
        (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
      have h1 : ((N + 1 : ℕ) : ℝ) * (1 / (rSixth (N + 1)) ^ 2 - (1 / (rSixth (N + 1)) ^ 2) ^ 2 / 2 +
          (1 / (rSixth (N + 1)) ^ 2) ^ 3 / 3 - (1 / (rSixth (N + 1)) ^ 2) ^ 4 / 4) =
          (rSixth (N + 1)) ^ 4 - (rSixth (N + 1)) ^ 2 / 2 + 1 / 3 - (1 / 4 : ℝ) * invR2 N := by
        rw [← rSixth_six (Nat.succ_pos N)]; simp only [invR2]; field_simp [hrpos.ne']
      have h2 : u ^ 2 / (4 * (rSixth (N + 1)) ^ 2) = u ^ 2 / 4 * invR2 N := by
        simp only [invR2]; ring
      linarith only [hq, h1, h2]
    · have h2 : u ^ 2 / (4 * (rSixth (N + 1)) ^ 2) = u ^ 2 / 4 * invR2 N := by
        simp only [invR2]; ring
      linarith only [log_rSixth_le (Nat.succ_pos N), h2]
  have hre_w_lim : Tendsto (fun N : ℕ ↦
      ((N + 1 : ℕ) : ℝ) / 2 * Real.log (1 + (w / ((rSixth (N + 1)) ^ 2 + 1)) ^ 2) -
        (w * rSixth (N + 1)) ^ 2 / 2) atTop (𝓝 (-w ^ 2)) := by
    have hmain : Tendsto (fun N : ℕ ↦
        -w ^ 2 * ((1 + invR2 N / 2) / (1 + invR2 N) ^ 2)) atTop (𝓝 (-w ^ 2)) := by
      have hnum : Tendsto (fun N : ℕ ↦ 1 + invR2 N / 2) atTop (𝓝 1) := by
        simpa only [zero_div, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_invR2.div_const 2)
      have hden : Tendsto (fun N : ℕ ↦ (1 + invR2 N) ^ 2) atTop (𝓝 1) := by
        simpa only [one_pow] using tendsto_one_add_invR2.pow 2
      simpa only [Pi.div_apply, div_one, mul_one] using
        (hnum.div hden one_ne_zero).const_mul (-w ^ 2)
    have herr : Tendsto (fun N : ℕ ↦ w ^ 4 / 4 * invR2 N) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_invR2.const_mul (w ^ 4 / 4)
    have halg_eq : ∀ N : ℕ,
        ((N + 1 : ℕ) : ℝ) / 2 * (w / ((rSixth (N + 1)) ^ 2 + 1)) ^ 2 -
          (w * rSixth (N + 1)) ^ 2 / 2 =
        -w ^ 2 * ((1 + invR2 N / 2) / (1 + invR2 N) ^ 2) := fun N ↦ by
      rw [← rSixth_six (Nat.succ_pos N)]; simp only [invR2]
      field_simp [(rSixth_pos (Nat.succ_pos N)).ne',
        (by positivity : (rSixth (N + 1)) ^ 2 + 1 ≠ 0)]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hmain.sub herr)
      hmain (fun N ↦ ?_) (fun N ↦ ?_)
    · have hrpos := rSixth_pos (Nat.succ_pos N); have hr6 := rSixth_six (Nat.succ_pos N)
      set θ := w / ((rSixth (N + 1)) ^ 2 + 1)
      have hq := mul_le_mul_of_nonneg_left (quad_le_log_one_add (t := θ ^ 2) (by positivity))
        (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2)
      have herr_le : ((N + 1 : ℕ) : ℝ) / 2 * ((θ ^ 2) ^ 2 / 2) ≤ w ^ 4 / 4 * invR2 N := by
        rw [← hr6]; simp only [θ, invR2]
        rw [show (rSixth (N + 1)) ^ 6 / 2 * (((w / ((rSixth (N + 1)) ^ 2 + 1)) ^ 2) ^ 2 / 2) =
            w ^ 4 / 4 * ((rSixth (N + 1)) ^ 6 / ((rSixth (N + 1)) ^ 2 + 1) ^ 4) by
          field_simp [(by positivity : (rSixth (N + 1)) ^ 2 + 1 ≠ 0)]; ring]
        have hden : (rSixth (N + 1)) ^ 8 ≤ ((rSixth (N + 1)) ^ 2 + 1) ^ 4 :=
          (show (rSixth (N + 1)) ^ 8 = ((rSixth (N + 1)) ^ 2) ^ 4 by ring).trans_le
            (pow_le_pow_left₀ (by positivity) (by linarith) 4)
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) (by positivity)
      linarith only [hq, halg_eq N, herr_le]
    · set θ := w / ((rSixth (N + 1)) ^ 2 + 1)
      have hle := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ ^ 2)] :
          Real.log (1 + θ ^ 2) ≤ θ ^ 2) (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2)
      linarith only [hle, halg_eq N]
  have hsum := hE_lim.add hre_w_lim
  rwa [show (1 / 3 - u) + -w ^ 2 = -w ^ 2 + 1 / 3 - u by ring] at hsum

private lemma tendsto_saddle_im (u w : ℝ) :
    Tendsto (fun N : ℕ ↦
      -((N + 1 : ℕ) : ℝ) * Real.arctan (w / ((rSixth (N + 1)) ^ 2 + 1)) +
        (w * rSixth (N + 1)) * (2 * (rSixth (N + 1)) ^ 3 + u / rSixth (N + 1) -
          ((rSixth (N + 1)) ^ 3 + rSixth (N + 1)))) atTop (𝓝 (w ^ 3 / 3 + (u - 1) * w)) := by
  have hmain : Tendsto (fun N : ℕ ↦
      (w ^ 3 / 3) * ((1 + invR2 N) ^ 3)⁻¹ + u * w - w * (1 + invR2 N)⁻¹)
      atTop (𝓝 (w ^ 3 / 3 + (u - 1) * w)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (w ^ 3 / 3) * ((1 + invR2 N) ^ 3)⁻¹) atTop (𝓝 (w ^ 3 / 3)) := by
      simpa only [one_pow, inv_one, mul_one] using
        ((tendsto_one_add_invR2.pow 3).inv₀ (by norm_num)).const_mul (w ^ 3 / 3)
    have h2 : Tendsto (fun N : ℕ ↦ w * (1 + invR2 N)⁻¹) atTop (𝓝 w) := by
      simpa only [inv_one, mul_one] using (tendsto_one_add_invR2.inv₀ one_ne_zero).const_mul w
    have hcomb := (h1.add (tendsto_const_nhds (x := u * w))).sub h2
    rwa [show w ^ 3 / 3 + u * w - w = w ^ 3 / 3 + (u - 1) * w by ring] at hcomb
  have herr : Tendsto (fun N : ℕ ↦ (|w| ^ 5 / 5) * (invR2 N) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (tendsto_invR2.pow 2).const_mul (|w| ^ 5 / 5)
  have hdiff : ∀ N : ℕ,
      |(-((N + 1 : ℕ) : ℝ) * Real.arctan (w / ((rSixth (N + 1)) ^ 2 + 1)) +
        (w * rSixth (N + 1)) * (2 * (rSixth (N + 1)) ^ 3 + u / rSixth (N + 1) -
          ((rSixth (N + 1)) ^ 3 + rSixth (N + 1)))) -
        ((w ^ 3 / 3) * ((1 + invR2 N) ^ 3)⁻¹ + u * w - w * (1 + invR2 N)⁻¹)| ≤
        (|w| ^ 5 / 5) * (invR2 N) ^ 2 := fun N ↦ by
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hrpos := rSixth_pos (Nat.succ_pos N); have hr6 := rSixth_six (Nat.succ_pos N)
    set θ := w / ((rSixth (N + 1)) ^ 2 + 1)
    have halg : -((N + 1 : ℕ) : ℝ) * (θ - θ ^ 3 / 3) +
        (w * rSixth (N + 1)) * (2 * (rSixth (N + 1)) ^ 3 + u / rSixth (N + 1) -
          ((rSixth (N + 1)) ^ 3 + rSixth (N + 1))) =
        (w ^ 3 / 3) * ((1 + invR2 N) ^ 3)⁻¹ + u * w - w * (1 + invR2 N)⁻¹ := by
      rw [← hr6]; simp only [θ, invR2]
      field_simp [hrpos.ne', (by positivity : (rSixth (N + 1)) ^ 2 + 1 ≠ 0)]; ring
    rw [show (-((N + 1 : ℕ) : ℝ) * Real.arctan θ +
          (w * rSixth (N + 1)) * (2 * (rSixth (N + 1)) ^ 3 + u / rSixth (N + 1) -
            ((rSixth (N + 1)) ^ 3 + rSixth (N + 1)))) -
        ((w ^ 3 / 3) * ((1 + invR2 N) ^ 3)⁻¹ + u * w - w * (1 + invR2 N)⁻¹) =
        -((N + 1 : ℕ) : ℝ) * (Real.arctan θ - (θ - θ ^ 3 / 3)) by linarith only [halg],
      abs_mul, abs_neg, abs_of_pos hNpos]
    refine (mul_le_mul_of_nonneg_left (abs_arctan_sub_cubic_le θ) hNpos.le).trans ?_
    rw [show |θ| = |w| / ((rSixth (N + 1)) ^ 2 + 1) by
        simp only [θ, abs_div, abs_of_pos (by positivity : 0 < (rSixth (N + 1)) ^ 2 + 1)],
      div_pow, ← hr6, show (rSixth (N + 1)) ^ 6 * (|w| ^ 5 / ((rSixth (N + 1)) ^ 2 + 1) ^ 5 / 5) =
        (|w| ^ 5 / 5) * ((rSixth (N + 1)) ^ 6 / ((rSixth (N + 1)) ^ 2 + 1) ^ 5) by ring]
    have hden : (rSixth (N + 1)) ^ 10 ≤ ((rSixth (N + 1)) ^ 2 + 1) ^ 5 :=
      (show (rSixth (N + 1)) ^ 10 = ((rSixth (N + 1)) ^ 2) ^ 5 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) (by linarith) 5)
    exact mul_le_mul_of_nonneg_left (by
      simp only [invR2, div_pow, one_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hmain.sub herr)
    (by simpa only [add_zero] using hmain.add herr)
    (fun N ↦ by linarith only [(abs_le.mp (hdiff N)).1])
    (fun N ↦ by linarith only [(abs_le.mp (hdiff N)).2])

private lemma tendsto_saddleIntegrand (k : ℕ) (u w : ℝ) :
    Tendsto (fun N : ℕ ↦ saddleIntegrand (N + 1) k u w) atTop (𝓝 (airyEdgeIntegrand u w)) := by
  have hratio : Tendsto (fun N : ℕ ↦
      (((rSixth (N + 1) ^ 3 : ℝ) : ℂ) /
        (((rSixth (N + 1) ^ 3 + rSixth (N + 1) : ℝ) : ℂ) -
          Complex.I * ((w * rSixth (N + 1) : ℝ) : ℂ))) ^ k) atTop (𝓝 1) := by
    have hden : Tendsto (fun N : ℕ ↦
        (1 : ℂ) + ((invR2 N : ℝ) : ℂ) - Complex.I * ((w * invR2 N : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, add_zero, mul_zero, sub_zero] using
        ((tendsto_const_nhds (x := (1 : ℂ))).add
          ((Complex.continuous_ofReal.tendsto 0).comp tendsto_invR2)).sub
          (((Complex.continuous_ofReal.tendsto 0).comp
            (by simpa only [mul_zero] using tendsto_invR2.const_mul w)).const_mul Complex.I)
    have hinv_den : Tendsto (fun N : ℕ ↦
        ((1 : ℂ) + ((invR2 N : ℝ) : ℂ) - Complex.I * ((w * invR2 N : ℝ) : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hden.inv₀ one_ne_zero
    have hbase : Tendsto (fun N : ℕ ↦ ((rSixth (N + 1) ^ 3 : ℝ) : ℂ) /
        (((rSixth (N + 1) ^ 3 + rSixth (N + 1) : ℝ) : ℂ) -
          Complex.I * ((w * rSixth (N + 1) : ℝ) : ℂ))) atTop (𝓝 1) := by
      refine hinv_den.congr fun N ↦ ?_
      have hrC : (rSixth (N + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (rSixth_pos (Nat.succ_pos N)).ne'
      simp only [invR2]; push_cast; field_simp [hrC]
    simpa only [one_pow] using hbase.pow k
  have hcexp : Tendsto (fun N : ℕ ↦
      Complex.exp (((-(rSixth (N + 1)) ^ 4 + (rSixth (N + 1)) ^ 2 / 2 - u +
          u ^ 2 / (4 * (rSixth (N + 1)) ^ 2) +
          ((N + 1 : ℕ) : ℝ) * Real.log (1 + 1 / (rSixth (N + 1)) ^ 2) : ℝ) : ℂ) +
        ((((N + 1 : ℕ) : ℝ) / 2 * Real.log (1 + (w / ((rSixth (N + 1)) ^ 2 + 1)) ^ 2) -
          (w * rSixth (N + 1)) ^ 2 / 2 : ℝ) : ℂ) +
        Complex.I * ((-((N + 1 : ℕ) : ℝ) * Real.arctan (w / ((rSixth (N + 1)) ^ 2 + 1)) +
          (w * rSixth (N + 1)) * (2 * (rSixth (N + 1)) ^ 3 + u / rSixth (N + 1) -
            ((rSixth (N + 1)) ^ 3 + rSixth (N + 1))) : ℝ) : ℂ)))
      atTop (𝓝 (airyEdgeIntegrand u w)) := by
    have hlim := (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_saddle_re u w)).add
        (((Complex.continuous_ofReal.tendsto _).comp (tendsto_saddle_im u w)).const_mul Complex.I))
    rw [show Complex.exp (((-w ^ 2 + 1 / 3 - u : ℝ) : ℂ) +
        Complex.I * ((w ^ 3 / 3 + (u - 1) * w : ℝ) : ℂ)) = airyEdgeIntegrand u w by
      rw [airyEdgeIntegrand, airyEdgeExponent_eq]] at hlim
    refine hlim.congr fun N ↦ ?_; simp only [Function.comp_def]; congr 1; push_cast; ring
  simpa only [one_mul, saddleIntegrand] using hratio.mul hcexp

private lemma tendsto_stirling_prefactor :
    Tendsto (fun N : ℕ ↦
      1 / (2 * Real.pi ^ ((3 : ℝ) / 4) * Real.sqrt (Stirling.stirlingSeq (N + 1))))
      atTop (𝓝 ((2 * Real.pi)⁻¹)) := by
  have hsq : Tendsto (fun N : ℕ ↦ Real.sqrt (Stirling.stirlingSeq (N + 1)))
      atTop (𝓝 (Real.pi ^ ((1 : ℝ) / 4))) := by
    rw [show Real.pi ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt Real.pi) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num]
    exact (Real.continuous_sqrt.tendsto _).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hden := hsq.const_mul (2 * Real.pi ^ ((3 : ℝ) / 4))
  rw [mul_assoc, show Real.pi ^ ((3 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) = Real.pi by
    rw [← Real.rpow_add Real.pi_pos]; norm_num] at hden
  simpa only [one_div] using hden.inv₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)

private lemma tendsto_saddleIntegral (k : ℕ) (u : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ w : ℝ, saddleIntegrand (N + 1) k u w)
      atTop (𝓝 (∫ w : ℝ, airyEdgeIntegrand u w)) := by
  refine tendsto_integral_of_dominated_convergence
    (bound := fun w : ℝ ↦ Real.exp (1 / 3 - u + u ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * w ^ 2))
    ?_ ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
    (fun N ↦ ae_of_all _ fun w ↦ norm_saddleIntegrand_le (Nat.succ_pos N) k u w)
    (ae_of_all _ fun w ↦ tendsto_saddleIntegrand k u w)
  intro N
  have hden_ne : ∀ w : ℝ, (((rSixth (N + 1)) ^ 3 + rSixth (N + 1) : ℝ) : ℂ) -
      Complex.I * ((w * rSixth (N + 1) : ℝ) : ℂ) ≠ 0 := fun w h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith [rSixth_pos (Nat.succ_pos N), pow_pos (rSixth_pos (Nat.succ_pos N)) 3]
  refine Continuous.aestronglyMeasurable ?_; unfold saddleIntegrand
  refine ((continuous_const.div (by fun_prop) hden_ne).pow k).mul
    (Complex.continuous_exp.comp ((continuous_const.add ?_).add ?_))
  · exact Complex.continuous_ofReal.comp
      ((continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦ by positivity)).sub
        (by fun_prop))
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))).add (by fun_prop)))

/-- Pointwise convergence of the `N`-th edge-rescaled Hermite function to `airyEdgeFunc u`. -/
theorem tendsto_rescaledHermiteFunc_self (u : ℝ) :
    Tendsto (fun N ↦ rescaledHermiteFunc N N u) atTop (𝓝 (airyEdgeFunc u)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (tendsto_stirling_prefactor.mul
    ((Complex.continuous_re.tendsto _).comp (tendsto_saddleIntegral 0 u))).congr fun N ↦ ?_
  simpa [Nat.sub_self] using (rescaledHermiteFunc_eq_saddleIntegral (N := N + 1) (n := N + 1)
    (Nat.succ_pos N) (Or.inl rfl) u).symm

/-- Pointwise convergence of the `(N - 1)`-st edge-rescaled Hermite function to `airyEdgeFunc u`. -/
theorem tendsto_rescaledHermiteFunc_pred (u : ℝ) :
    Tendsto (fun N ↦ rescaledHermiteFunc N (N - 1) u) atTop (𝓝 (airyEdgeFunc u)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (tendsto_stirling_prefactor.mul
    ((Complex.continuous_re.tendsto _).comp (tendsto_saddleIntegral 1 u))).congr fun N ↦ ?_
  have hsub : (N + 1) - N = 1 := by omega
  simpa [Nat.add_sub_cancel, hsub] using (rescaledHermiteFunc_eq_saddleIntegral (N := N + 1)
    (n := N) (Nat.succ_pos N) (Or.inr rfl) u).symm

/-! ### Edge limit and uniform exponential diagonal bound for `rescaledHermiteKernel` -/

private lemma continuous_rescaledHermiteFunc (N n : ℕ) : Continuous (rescaledHermiteFunc N n) := by
  unfold rescaledHermiteFunc gueEdgeScale
  exact continuous_const.mul ((TauCeti.continuous_hermiteFunction n).comp (by fun_prop))

/-- **Soft-edge GUE Airy limit**: for all `u, v : ℝ`, `rescaledHermiteKernel N u v` converges to
`airyEdgeKernel u v` as `N → ∞`. -/
theorem tendsto_rescaledHermiteKernel (u v : ℝ) :
    Tendsto (fun N ↦ rescaledHermiteKernel N u v) atTop (𝓝 (airyEdgeKernel u v)) := by
  obtain ⟨C, hC, c, hc, N₀, hbound⟩ := exists_exp_bound_rescaledHermiteFunc (min u v)
  let M : ℕ := max N₀ 1; rw [← tendsto_add_atTop_iff_nat M]
  have hdom : Tendsto (fun k : ℕ ↦ ∫ w in Set.Ioi (0 : ℝ),
      (1 / 2) * (rescaledHermiteFunc (k + M) (k + M) (u + w) *
          rescaledHermiteFunc (k + M) (k + M - 1) (v + w) +
        rescaledHermiteFunc (k + M) (k + M - 1) (u + w) *
          rescaledHermiteFunc (k + M) (k + M) (v + w))) atTop (𝓝 (airyEdgeKernel u v)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun w : ℝ ↦ C ^ 2 * Real.exp (-c * (u + v)) * Real.exp (-(2 * c) * w))
      ?_ ((integrableOn_exp_mul_Ioi (a := -(2 * c)) (by linarith) 0).const_mul _) ?_ ?_
    · intro k
      have hcont : ∀ (z : ℝ) (n : ℕ),
          Continuous (fun w : ℝ ↦ rescaledHermiteFunc (k + M) n (z + w)) := fun z n ↦
        (continuous_rescaledHermiteFunc (k + M) n).comp (continuous_const.add continuous_id)
      exact (continuous_const.mul (((hcont u _).mul (hcont v _)).add
        ((hcont u _).mul (hcont v _)))).aestronglyMeasurable
    · intro k
      have hkM : N₀ ≤ k + M := (le_max_left N₀ 1).trans (Nat.le_add_left M k)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have huw : min u v ≤ u + w := by linarith [min_le_left u v, mem_Ioi.mp hw]
      have hvw : min u v ≤ v + w := by linarith [min_le_right u v, mem_Ioi.mp hw]
      have hprod : ∀ n₁ n₂, (n₁ = k + M ∨ n₁ = k + M - 1) → (n₂ = k + M ∨ n₂ = k + M - 1) →
          |rescaledHermiteFunc (k + M) n₁ (u + w) * rescaledHermiteFunc (k + M) n₂ (v + w)| ≤
            C ^ 2 * Real.exp (-c * (u + v)) * Real.exp (-(2 * c) * w) := fun n₁ n₂ hn₁ hn₂ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hbound (k + M) hkM n₁ hn₁ (u + w) huw)
          (hbound (k + M) hkM n₂ hn₂ (v + w) hvw) (abs_nonneg _) (by positivity)).trans_eq
            (mul_exp_mul_exp C c u v w)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le
        (rescaledHermiteFunc (k + M) (k + M) (u + w) *
          rescaledHermiteFunc (k + M) (k + M - 1) (v + w))
        (rescaledHermiteFunc (k + M) (k + M - 1) (u + w) *
          rescaledHermiteFunc (k + M) (k + M) (v + w)),
        hprod _ _ (Or.inl rfl) (Or.inr rfl), hprod _ _ (Or.inr rfl) (Or.inl rfl)]
    · refine ae_of_all _ fun w ↦ ?_
      have h1 := (tendsto_rescaledHermiteFunc_self (u + w)).comp (tendsto_add_atTop_nat M)
      have h2 := (tendsto_rescaledHermiteFunc_pred (v + w)).comp (tendsto_add_atTop_nat M)
      have h3 := (tendsto_rescaledHermiteFunc_pred (u + w)).comp (tendsto_add_atTop_nat M)
      have h4 := (tendsto_rescaledHermiteFunc_self (v + w)).comp (tendsto_add_atTop_nat M)
      have hcomb := ((h1.mul h2).add (h3.mul h4)).const_mul (1 / 2 : ℝ)
      rwa [show 1 / 2 * (airyEdgeFunc (u + w) * airyEdgeFunc (v + w) +
          airyEdgeFunc (u + w) * airyEdgeFunc (v + w)) =
          airyEdgeFunc (u + w) * airyEdgeFunc (v + w) by ring] at hcomb
  refine hdom.congr fun k ↦ ?_
  rw [rescaledHermiteKernel_eq_integral_Ioi ((le_max_right N₀ 1).trans (Nat.le_add_left M k)),
    ← integral_const_mul]

/-- Uniform exponential right-tail bound for the diagonal of `rescaledHermiteKernel`. -/
theorem exists_exp_bound_rescaledHermiteKernel_diag (a : ℝ) :
    ∃ C > 0, ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ≥ a,
      0 ≤ rescaledHermiteKernel N u u ∧ rescaledHermiteKernel N u u ≤ C * Real.exp (-c * u) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, N₁, hbound⟩ := exists_exp_bound_rescaledHermiteFunc a
  refine ⟨C₁ ^ 2 / (2 * c₁), by positivity, 2 * c₁, by positivity, max N₁ 1, fun N hN u hu ↦
    ⟨rescaledHermiteKernel_nonneg_diag N u, ?_⟩⟩
  have hNN1 : N₁ ≤ N := (le_max_left N₁ 1).trans hN
  rw [rescaledHermiteKernel_eq_integral_Ioi ((le_max_right N₁ 1).trans hN),
    show (fun w : ℝ ↦
        rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (u + w) +
          rescaledHermiteFunc N (N - 1) (u + w) * rescaledHermiteFunc N N (u + w)) =
        fun w : ℝ ↦ (2 : ℝ) * (rescaledHermiteFunc N N (u + w) *
          rescaledHermiteFunc N (N - 1) (u + w)) by funext w; ring,
    integral_const_mul, show (1 / 2 : ℝ) * (2 * ∫ w in Set.Ioi (0 : ℝ),
      rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (u + w)) =
      ∫ w in Set.Ioi (0 : ℝ),
        rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (u + w) by ring]
  have habs_pt : ∀ w ∈ Set.Ioi (0 : ℝ),
      |rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (u + w)| ≤
        (C₁ ^ 2 * Real.exp (-(2 * c₁) * u)) * Real.exp (-(2 * c₁) * w) := fun w hw ↦ by
    have huw : a ≤ u + w := by linarith [mem_Ioi.mp hw]
    rw [abs_mul]
    exact (mul_le_mul (hbound N hNN1 N (Or.inl rfl) (u + w) huw)
      (hbound N hNN1 (N - 1) (Or.inr rfl) (u + w) huw) (abs_nonneg _) (by positivity)).trans_eq
      (by simpa [show -c₁ * (u + u) = -(2 * c₁) * u by ring] using mul_exp_mul_exp C₁ c₁ u u w)
  have hint_rhs : IntegrableOn
      (fun w : ℝ ↦ (C₁ ^ 2 * Real.exp (-(2 * c₁) * u)) * Real.exp (-(2 * c₁) * w)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * c₁)) (by linarith) 0).const_mul _
  have hint_lhs : IntegrableOn
      (fun w : ℝ ↦ rescaledHermiteFunc N N (u + w) * rescaledHermiteFunc N (N - 1) (u + w))
      (Ioi 0) :=
    Integrable.mono' hint_rhs
      (((continuous_rescaledHermiteFunc N N).comp (continuous_const.add continuous_id)).mul
        ((continuous_rescaledHermiteFunc N (N - 1)).comp
          (continuous_const.add continuous_id))).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
          simpa only [Real.norm_eq_abs] using habs_pt w hw)
  calc _ ≤ ∫ w in Ioi (0 : ℝ), (C₁ ^ 2 * Real.exp (-(2 * c₁) * u)) * Real.exp (-(2 * c₁) * w) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi
          fun w hw ↦ (le_abs_self _).trans (habs_pt w hw)
    _ = (C₁ ^ 2 * Real.exp (-(2 * c₁) * u)) * ∫ w in Ioi (0 : ℝ), Real.exp (-(2 * c₁) * w) :=
        integral_const_mul _ _
    _ = (C₁ ^ 2 / (2 * c₁)) * Real.exp (-(2 * c₁) * u) := by
        rw [integral_exp_mul_Ioi (a := -(2 * c₁)) (by linarith) 0]; simp; field_simp [hc₁.ne']
end ProbabilityTheory
