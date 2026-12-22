module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Incomplete Elliptic Integral of the Second Kind

This module defines Legendre's incomplete elliptic integral of the second kind
$$E(\varphi \mid m) = \int_0^\varphi \sqrt{1 - m \sin^2 \theta}\,d\theta$$
for real amplitude $\varphi \in \mathbb{R}$ and real parameter $m \in \mathbb{R}$, together with
its fundamental evaluation identities, monotonicity bounds, amplitude derivative, small-angle
asymptotic expansion as $\varphi \to 0$, and parameter derivative at $m = 1$ for
$|\varphi| < \pi / 2$.

Note that `Real.sqrt` evaluates to `0` on negative arguments, so the integrand agrees with the
classical real-valued square root on the domain $m \sin^2 \theta \le 1$ (in particular, for all
$\theta \in \mathbb{R}$ whenever $m \le 1$), and vanishes wherever $m \sin^2 \theta > 1$.

## Main declarations

* `Real.incompleteEllipticE`, `Real.incompleteEllipticE_def`: definition and definitional
  unfolding of $E(\varphi \mid m)$.
* `Real.incompleteEllipticE_zero_left`, `Real.incompleteEllipticE_zero_right`,
  `Real.incompleteEllipticE_one_right_of_abs_le`, `Real.incompleteEllipticE_one_right`,
  `Real.incompleteEllipticE_neg_left`: endpoint values $E(0 \mid m) = 0$,
  $E(\varphi \mid 0) = \varphi$, $E(\varphi \mid 1) = \sin \varphi$ on $[-\pi / 2, \pi / 2]$,
  and oddness $E(-\varphi \mid m) = -E(\varphi \mid m)$.
* `Real.incompleteEllipticE_nonneg`, `Real.incompleteEllipticE_le_self`,
  `Real.incompleteEllipticE_anti_param`: positivity, the upper bound $E(\varphi \mid m) \le \varphi$
  for $\varphi \ge 0$ and $m \ge 0$, and antitonicity in the parameter $m$ for $\varphi \ge 0$.
* `Real.hasDerivAt_incompleteEllipticE`: amplitude differentiation
  $\frac{\partial}{\partial \varphi} E(\varphi \mid m) = \sqrt{1 - m \sin^2 \varphi}$.
* `Real.incompleteEllipticE_sub_cubic_isBigO`: small-angle asymptotic expansion
  $E(\varphi \mid m) = \varphi - \frac{m}{6}\varphi^3 + O(\varphi^5)$ as $\varphi \to 0$.
* `Real.incompleteEllipticE_hasDerivAt_param_one`: parameter derivative at $m = 1$ for
  $|\varphi| < \pi / 2$, giving
  $\left.\frac{\partial}{\partial m}\right|_{m=1} E(\varphi \mid m)
  = -\mathrm{artanh}(\tan(\varphi / 2)) + \frac{1}{2}\sin \varphi$.

## References

* Damian R Sowinski, Jonathan Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo
  Gleiser, et al., *Semantic Information in a model of Resource Gathering Agents*,
  arXiv:2304.03286 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Real

/-- Legendre's incomplete elliptic integral of the second kind
$$E(\varphi \mid m) = \int_0^\varphi \sqrt{1 - m \sin^2 \theta}\,d\theta$$
for real amplitude `φ` and real parameter `m`.

Because `Real.sqrt` evaluates to `0` on negative arguments, the integrand agrees with the
classical real-valued square root wherever `m * Real.sin θ ^ 2 ≤ 1` (in particular, for all `θ`
whenever `m ≤ 1`) and vanishes where `m * Real.sin θ ^ 2 > 1`. -/
def incompleteEllipticE (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, Real.sqrt (1 - m * Real.sin θ ^ 2)

/-- Definitional unfolding of `Real.incompleteEllipticE`. -/
theorem incompleteEllipticE_def (φ m : ℝ) :
    incompleteEllipticE φ m = ∫ θ in (0 : ℝ)..φ, Real.sqrt (1 - m * Real.sin θ ^ 2) := by
  unfold incompleteEllipticE
  rfl

/-- At zero amplitude, `incompleteEllipticE 0 m = 0`. -/
@[simp]
theorem incompleteEllipticE_zero_left (m : ℝ) : incompleteEllipticE 0 m = 0 := by
  simp [incompleteEllipticE]

/-- At zero parameter, `incompleteEllipticE φ 0 = φ`. -/
@[simp]
theorem incompleteEllipticE_zero_right (φ : ℝ) : incompleteEllipticE φ 0 = φ := by
  simp [incompleteEllipticE]

/-- Oddness in the amplitude: `incompleteEllipticE (-φ) m = -incompleteEllipticE φ m`. -/
theorem incompleteEllipticE_neg_left (φ m : ℝ) :
    incompleteEllipticE (-φ) m = -incompleteEllipticE φ m := by
  simp only [incompleteEllipticE]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun θ ↦ Real.sqrt (1 - m * Real.sin θ ^ 2)) (a := (0 : ℝ)) (b := φ)
  simp only [neg_zero, Real.sin_neg, neg_sq] at hcomp
  rw [hcomp, intervalIntegral.integral_symm (-φ) 0]

/-- At unit parameter `m = 1` and `|φ| ≤ π / 2`, `incompleteEllipticE φ 1 = sin φ`. -/
theorem incompleteEllipticE_one_right_of_abs_le {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    incompleteEllipticE φ 1 = Real.sin φ := by
  rw [incompleteEllipticE]
  have hcongr : EqOn (fun θ ↦ Real.sqrt (1 - 1 * Real.sin θ ^ 2)) Real.cos (uIcc 0 φ) := by
    intro θ hθ
    have hθ_mem : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      obtain ⟨hφ1, hφ2⟩ := abs_le.mp hφ
      rcases le_total 0 φ with h0 | h0
      · rw [uIcc_of_le h0] at hθ
        exact ⟨by linarith [Real.pi_pos, hθ.1], le_trans hθ.2 hφ2⟩
      · rw [uIcc_of_ge h0] at hθ
        exact ⟨le_trans hφ1 hθ.1, by linarith [Real.pi_pos, hθ.2]⟩
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ_mem
    have hid : 1 - 1 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only
    rw [hid, Real.sqrt_sq hcos]
  rw [intervalIntegral.integral_congr hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 φ)
  simpa using hftc

/-- At unit parameter `m = 1` and `0 ≤ φ ≤ π / 2`, `incompleteEllipticE φ 1 = sin φ`. -/
theorem incompleteEllipticE_one_right {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi / 2) :
    incompleteEllipticE φ 1 = Real.sin φ :=
  incompleteEllipticE_one_right_of_abs_le (abs_le.mpr ⟨by linarith [Real.pi_pos, h0], hπ⟩)

/-- For `0 ≤ φ`, `incompleteEllipticE φ m` is nonnegative. -/
theorem incompleteEllipticE_nonneg {φ m : ℝ} (hφ : 0 ≤ φ) :
    0 ≤ incompleteEllipticE φ m := by
  rw [incompleteEllipticE]
  exact intervalIntegral.integral_nonneg hφ (fun _ _ ↦ Real.sqrt_nonneg _)

/-- For `0 ≤ φ` and `0 ≤ m`, `incompleteEllipticE φ m ≤ φ`. -/
theorem incompleteEllipticE_le_self {φ m : ℝ} (hφ : 0 ≤ φ) (hm : 0 ≤ m) :
    incompleteEllipticE φ m ≤ φ := by
  rw [incompleteEllipticE]
  have hcont : Continuous (fun θ ↦ Real.sqrt (1 - m * Real.sin θ ^ 2)) := by fun_prop
  have hle : ∫ θ in (0 : ℝ)..φ, Real.sqrt (1 - m * Real.sin θ ^ 2) ≤
      ∫ _ in (0 : ℝ)..φ, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hφ (hcont.intervalIntegrable 0 φ)
      (continuous_const.intervalIntegrable 0 φ) (fun θ _ ↦ ?_)
    have h1 : 1 - m * Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin θ)]
    calc
      Real.sqrt (1 - m * Real.sin θ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  simpa using hle

/-- For `0 ≤ φ`, `incompleteEllipticE φ m` is antitone in the parameter `m`. -/
theorem incompleteEllipticE_anti_param {φ m₁ m₂ : ℝ} (hφ : 0 ≤ φ) (hm : m₁ ≤ m₂) :
    incompleteEllipticE φ m₂ ≤ incompleteEllipticE φ m₁ := by
  rw [incompleteEllipticE, incompleteEllipticE]
  have hcont₁ : Continuous (fun θ ↦ Real.sqrt (1 - m₁ * Real.sin θ ^ 2)) := by fun_prop
  have hcont₂ : Continuous (fun θ ↦ Real.sqrt (1 - m₂ * Real.sin θ ^ 2)) := by fun_prop
  refine intervalIntegral.integral_mono_on hφ (hcont₂.intervalIntegrable 0 φ)
    (hcont₁.intervalIntegrable 0 φ) (fun θ _ ↦ Real.sqrt_le_sqrt ?_)
  nlinarith [sq_nonneg (Real.sin θ)]

/-- Amplitude derivative of `incompleteEllipticE`:
`∂/∂φ E(φ | m) = √(1 - m sin² φ)`. -/
theorem hasDerivAt_incompleteEllipticE (φ m : ℝ) :
    HasDerivAt (fun t ↦ incompleteEllipticE t m) (Real.sqrt (1 - m * Real.sin φ ^ 2)) φ := by
  have hcont : Continuous (fun θ ↦ Real.sqrt (1 - m * Real.sin θ ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 φ) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma sqrt_one_sub_linear_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 - u) - (1 - u / 2)| ≤ (1 / 3) * u ^ 2 := by
  have hu1 : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  have h1u : 0 ≤ 1 - u := by linarith
  have hlin : 3 / 4 ≤ 1 - u / 2 := by linarith
  have hdenom : 3 / 4 ≤ 1 - u / 2 + Real.sqrt (1 - u) := by
    linarith [Real.sqrt_nonneg (1 - u)]
  have hdiff : (1 - u / 2) - Real.sqrt (1 - u) = (u ^ 2 / 4) / (1 - u / 2 + Real.sqrt (1 - u)) := by
    have hne : 1 - u / 2 + Real.sqrt (1 - u) ≠ 0 := by linarith
    rw [eq_div_iff hne]
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u
    calc
      ((1 - u / 2) - Real.sqrt (1 - u)) * (1 - u / 2 + Real.sqrt (1 - u))
          = (1 - u / 2) ^ 2 - Real.sqrt (1 - u) ^ 2 := by ring
      _ = (1 - u / 2) ^ 2 - (1 - u) := by rw [hsq]
      _ = u ^ 2 / 4 := by ring
  have hnonneg : 0 ≤ (1 - u / 2) - Real.sqrt (1 - u) := by
    rw [hdiff]
    exact div_nonneg (by positivity) (by linarith)
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff]
  calc
    (u ^ 2 / 4) / (1 - u / 2 + Real.sqrt (1 - u)) ≤ (u ^ 2 / 4) / (3 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenom
    _ = (1 / 3) * u ^ 2 := by ring

private lemma sin_sq_sub_sq_bound (θ : ℝ) : |Real.sin θ ^ 2 - θ ^ 2| ≤ (1 / 3) * θ ^ 4 := by
  rcases le_total 0 θ with hθ | hθ
  · have h1 : Real.sin θ ≤ θ := Real.sin_le hθ
    have h2 : θ - θ ^ 3 / 6 ≤ Real.sin θ := by
      rcases eq_or_lt_of_le hθ with rfl | hpos
      · simp
      · linarith [Real.sin_gt_sub_cube hpos]
    have h3 : -θ ≤ Real.sin θ := by
      have := Real.abs_sin_le_abs (x := θ)
      rw [abs_of_nonneg hθ] at this
      linarith [(abs_le.mp this).1]
    have hdiff_nonneg : 0 ≤ θ ^ 2 - Real.sin θ ^ 2 := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    have hprod : θ ^ 2 - Real.sin θ ^ 2 = (θ - Real.sin θ) * (θ + Real.sin θ) := by ring
    rw [hprod]
    nlinarith [sq_nonneg θ]
  · have hpos : 0 ≤ -θ := neg_nonneg.mpr hθ
    have h1 : Real.sin (-θ) ≤ -θ := Real.sin_le hpos
    have h2 : -θ - (-θ) ^ 3 / 6 ≤ Real.sin (-θ) := by
      rcases eq_or_lt_of_le hpos with h0 | hgt
      · have : θ = 0 := by linarith
        subst this; simp
      · linarith [Real.sin_gt_sub_cube hgt]
    rw [Real.sin_neg] at h1 h2
    have h3 : Real.sin θ ≤ -θ := by
      have := Real.abs_sin_le_abs (x := θ)
      rw [abs_of_nonpos hθ] at this
      exact (abs_le.mp this).2
    have hdiff_nonneg : 0 ≤ θ ^ 2 - Real.sin θ ^ 2 := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    have hprod : θ ^ 2 - Real.sin θ ^ 2 = (θ + Real.sin θ) * (θ - Real.sin θ) := by ring
    rw [hprod]
    nlinarith [sq_nonneg θ]

private lemma integrand_sub_quad_bound {m θ : ℝ} (hmθ : |m| * θ ^ 2 ≤ 1 / 2) :
    |Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - (m / 2) * θ ^ 2)| ≤
      (m ^ 2 / 3 + |m| / 6) * θ ^ 4 := by
  have hsin_le : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hsin_sq_le : Real.sin θ ^ 2 ≤ θ ^ 2 := by
    have : |Real.sin θ| ^ 2 ≤ |θ| ^ 2 := sq_le_sq.mpr (by simpa using hsin_le)
    simpa [sq_abs] using this
  have hu : |m * Real.sin θ ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
    exact le_trans (mul_le_mul_of_nonneg_left hsin_sq_le (abs_nonneg m)) hmθ
  have h1 := sqrt_one_sub_linear_bound hu
  have h2 : |(1 - m * Real.sin θ ^ 2 / 2) - (1 - (m / 2) * θ ^ 2)| ≤ (|m| / 6) * θ ^ 4 := by
    have hrew : (1 - m * Real.sin θ ^ 2 / 2) - (1 - (m / 2) * θ ^ 2) =
        -(m / 2) * (Real.sin θ ^ 2 - θ ^ 2) := by ring
    rw [hrew, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |m| / 2 * |Real.sin θ ^ 2 - θ ^ 2| ≤ |m| / 2 * ((1 / 3) * θ ^ 4) :=
        mul_le_mul_of_nonneg_left (sin_sq_sub_sq_bound θ) (by positivity)
      _ = (|m| / 6) * θ ^ 4 := by ring
  have hsq_u : (m * Real.sin θ ^ 2) ^ 2 ≤ m ^ 2 * θ ^ 4 := by
    have : (Real.sin θ ^ 2) ^ 2 ≤ (θ ^ 2) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (sq_nonneg (Real.sin θ)), abs_of_nonneg (sq_nonneg θ)]
      exact hsin_sq_le)
    calc
      (m * Real.sin θ ^ 2) ^ 2 = m ^ 2 * (Real.sin θ ^ 2) ^ 2 := by ring
      _ ≤ m ^ 2 * (θ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg m)
      _ = m ^ 2 * θ ^ 4 := by ring
  calc
    |Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - (m / 2) * θ ^ 2)|
        ≤ |Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - m * Real.sin θ ^ 2 / 2)| +
          |(1 - m * Real.sin θ ^ 2 / 2) - (1 - (m / 2) * θ ^ 2)| := abs_sub_le _ _ _
    _ ≤ (1 / 3) * (m * Real.sin θ ^ 2) ^ 2 + (|m| / 6) * θ ^ 4 := add_le_add h1 h2
    _ ≤ (1 / 3) * (m ^ 2 * θ ^ 4) + (|m| / 6) * θ ^ 4 := by nlinarith
    _ = (m ^ 2 / 3 + |m| / 6) * θ ^ 4 := by ring

/-- Small-angle asymptotic expansion of `incompleteEllipticE`:
$$E(\varphi \mid m) = \varphi - \frac{m}{6}\varphi^3 + O(\varphi^5) \quad (\varphi \to 0).$$ -/
theorem incompleteEllipticE_sub_cubic_isBigO (m : ℝ) :
    (fun φ ↦ incompleteEllipticE φ m - (φ - (m / 6) * φ ^ 3)) =O[𝓝 0] fun φ ↦ φ ^ 5 := by
  let C : ℝ := m ^ 2 / 3 + |m| / 6
  have hC : 0 ≤ C := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hδ : 0 < Real.sqrt (1 / (2 * (|m| + 1))) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with φ hφ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hφ
  have hφ_sq : |m| * φ ^ 2 ≤ 1 / 2 := by
    have hlt : φ ^ 2 < 1 / (2 * (|m| + 1)) := by
      have hsq1 : |φ| ^ 2 < (Real.sqrt (1 / (2 * (|m| + 1)))) ^ 2 := by
        exact pow_lt_pow_left₀ hφ (abs_nonneg φ) (by norm_num)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq1
    have h1 : |m| * φ ^ 2 ≤ (|m| + 1) * (1 / (2 * (|m| + 1))) := by
      nlinarith [abs_nonneg m, sq_nonneg φ]
    have hne : |m| + 1 ≠ 0 := by positivity
    have h2 : (|m| + 1) * (1 / (2 * (|m| + 1))) = 1 / 2 := by field_simp
    linarith
  have hpoly_int : ∫ θ in (0 : ℝ)..φ, (1 - (m / 2) * θ ^ 2) = φ - (m / 6) * φ ^ 3 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) φ,
        HasDerivAt (fun t : ℝ ↦ t - (m / 6) * t ^ 3) (1 - (m / 2) * x ^ 2) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ t - (m / 6) * t ^ 3)
          (1 - m / 6 * ((3 : ℕ) * x ^ (3 - 1))) x :=
        (hasDerivAt_id x).sub (((hasDerivAt_pow 3 x).const_mul (m / 6)))
      convert hd using 1
      norm_num
      ring
    have hcont_p : Continuous (fun θ : ℝ ↦ 1 - (m / 2) * θ ^ 2) := by fun_prop
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_p.intervalIntegrable 0 φ)
    simpa using hftc
  have hcont_f : Continuous (fun θ ↦ Real.sqrt (1 - m * Real.sin θ ^ 2)) := by fun_prop
  have hcont_p : Continuous (fun θ : ℝ ↦ 1 - (m / 2) * θ ^ 2) := by fun_prop
  have hdiff_int : incompleteEllipticE φ m - (φ - (m / 6) * φ ^ 3) =
      ∫ θ in (0 : ℝ)..φ, (Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - (m / 2) * θ ^ 2)) := by
    rw [incompleteEllipticE, ← hpoly_int, ← intervalIntegral.integral_sub
      (hcont_f.intervalIntegrable 0 φ) (hcont_p.intervalIntegrable 0 φ)]
  rw [hdiff_int, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hbound : ‖∫ θ in (0 : ℝ)..φ,
      (Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - (m / 2) * θ ^ 2))‖ ≤
      (C * |φ| ^ 4) * |φ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hθ_abs : |θ| ≤ |φ| := by
      rcases le_total 0 φ with h0 | h0
      · rw [uIoc_of_le h0] at hθ
        rw [abs_of_pos hθ.1, abs_of_nonneg h0]
        exact hθ.2
      · rw [uIoc_of_ge h0] at hθ
        rw [abs_of_nonpos hθ.2, abs_of_nonpos h0]
        linarith [hθ.1]
    have hθ_sq : θ ^ 2 ≤ φ ^ 2 := by
      have : |θ| ^ 2 ≤ |φ| ^ 2 := sq_le_sq.mpr (by simpa using hθ_abs)
      simpa [sq_abs] using this
    have hmθ' : |m| * θ ^ 2 ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hθ_sq (abs_nonneg m)) hφ_sq
    have hθ4 : θ ^ 4 ≤ |φ| ^ 4 := by
      have : (θ ^ 2) ^ 2 ≤ (|φ| ^ 2) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (sq_nonneg θ), abs_of_nonneg (sq_nonneg |φ|)]
        simpa [sq_abs] using hθ_sq)
      linarith
    calc
      |Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - (m / 2) * θ ^ 2)|
          ≤ C * θ ^ 4 := integrand_sub_quad_bound hmθ'
      _ ≤ C * |φ| ^ 4 := mul_le_mul_of_nonneg_left hθ4 hC
  simpa [Real.norm_eq_abs, sub_zero, mul_assoc, pow_succ] using hbound

private lemma hasDerivAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh ((1 - x ^ 2)⁻¹) x := by
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have hquot_pos : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  have hquot_ne : (1 + x) / (1 - x) ≠ 0 := ne_of_gt hquot_pos
  have hd_num : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hd_quot := hd_num.div hd_den h1x
  have hd_sqrt := hd_quot.sqrt hquot_ne
  have hd_log := (Real.hasDerivAt_log (ne_of_gt (Real.sqrt_pos.mpr hquot_pos))).comp x hd_sqrt
  have hfn : (Real.log ∘ fun y : ℝ ↦ Real.sqrt (((fun t : ℝ ↦ 1 + t) / fun t : ℝ ↦ 1 - t) y)) =
      Real.artanh := by
    ext t
    simp [Real.artanh, div_eq_mul_inv]
  rw [hfn] at hd_log
  convert hd_log using 1
  symm
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hsq : Real.sqrt ((1 + x) / (1 - x)) ^ 2 = (1 + x) / (1 - x) :=
    Real.sq_sqrt (le_of_lt hquot_pos)
  calc
    (Real.sqrt ((1 + x) / (1 - x)))⁻¹ * (((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2) /
        (2 * Real.sqrt ((1 + x) / (1 - x))))
        = ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2) /
            (2 * Real.sqrt ((1 + x) / (1 - x)) ^ 2) := by ring
    _ = ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2) / (2 * ((1 + x) / (1 - x))) := by
        rw [hsq]
    _ = (1 - x ^ 2)⁻¹ := by
        field_simp [h1x, h1x2, h1px.ne', h1mx.ne']
        ring

private lemma hasDerivAt_artanh_tan_half {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    HasDerivAt (fun t ↦ Real.artanh (Real.tan (t / 2))) (1 / (2 * Real.cos θ)) θ := by
  have hθ2 : |θ / 2| < Real.pi / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hθ2_Ioo : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [abs_lt] at hθ2
    constructor <;> linarith [Real.pi_pos]
  have hcos_half_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hθ2_Ioo
  have htan_lt : |Real.tan (θ / 2)| < 1 := by
    rw [abs_lt] at hθ2
    rw [abs_lt]
    constructor
    · calc
        -(1 : ℝ) = Real.tan (-(Real.pi / 4)) := by simp
        _ < Real.tan (θ / 2) := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ2.1
    · calc
        Real.tan (θ / 2) < Real.tan (Real.pi / 4) := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ2.2
        _ = 1 := by simp
  have htan_mem : Real.tan (θ / 2) ∈ Ioo (-1) 1 := abs_lt.mp htan_lt
  have hd1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hd2 : HasDerivAt Real.tan (1 / Real.cos (θ / 2) ^ 2) (θ / 2) :=
    Real.hasDerivAt_tan (ne_of_gt hcos_half_pos)
  have hd3 : HasDerivAt Real.artanh ((1 - Real.tan (θ / 2) ^ 2)⁻¹) (Real.tan (θ / 2)) :=
    hasDerivAt_artanh_of_mem_Ioo htan_mem
  have hcomp := hd3.comp θ (hd2.comp θ hd1)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hfn : (Real.artanh ∘ Real.tan ∘ fun t : ℝ ↦ t / 2) =
      fun t ↦ Real.artanh (Real.tan (t / 2)) := rfl
  rw [hfn] at hcomp
  convert hcomp using 1
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt hcos_half_pos
  have hcos_ne : Real.cos θ ≠ 0 := ne_of_gt hcos_pos
  have hdouble : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    have hcos2 := Real.cos_two_mul (θ / 2)
    rw [← h2] at hcos2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [Real.tan_eq_sin_div_cos, hdouble]
  field_simp [hcos_half_ne, hcos_ne]

/-- Parameter derivative of `incompleteEllipticE` at `m = 1` for `|φ| < π / 2`:
$$\left.\frac{\partial}{\partial m}\right|_{m=1} E(\varphi \mid m)
  = -\mathrm{artanh}\!\left(\tan\frac{\varphi}{2}\right) + \frac{1}{2}\sin \varphi.$$ -/
theorem incompleteEllipticE_hasDerivAt_param_one {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    HasDerivAt (fun m ↦ incompleteEllipticE φ m)
      (-Real.artanh (Real.tan (φ / 2)) + (1 / 2) * Real.sin φ) 1 := by
  have hcos_φ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
  set c : ℝ := Real.cos φ
  have hc_pos : 0 < c := hcos_φ_pos
  have hball : Metric.ball (1 : ℝ) (c ^ 2 / 2) ∈ 𝓝 (1 : ℝ) :=
    Metric.ball_mem_nhds 1 (by positivity)
  have h_pos_on : ∀ m ∈ Metric.ball (1 : ℝ) (c ^ 2 / 2),
      ∀ θ ∈ uIoc 0 φ, c ^ 2 / 2 < 1 - m * Real.sin θ ^ 2 := by
    intro m hm θ hθ
    rw [Metric.mem_ball, Real.dist_eq] at hm
    have hm1 : |1 - m| < c ^ 2 / 2 := by rwa [abs_sub_comm]
    have hθ_abs : |θ| ≤ |φ| := by
      rcases le_total 0 φ with h0 | h0
      · rw [uIoc_of_le h0] at hθ
        rw [abs_of_pos hθ.1, abs_of_nonneg h0]
        exact hθ.2
      · rw [uIoc_of_ge h0] at hθ
        rw [abs_of_nonpos hθ.2, abs_of_nonpos h0]
        linarith [hθ.1]
    have hcos_ge : c ≤ Real.cos θ := by
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
        (le_trans (le_of_lt hφ) (by linarith [Real.pi_pos])) hθ_abs
      rwa [Real.cos_abs, Real.cos_abs] at hle
    have hcos_sq_ge : c ^ 2 ≤ Real.cos θ ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_pos hc_pos, abs_of_nonneg (le_trans (le_of_lt hc_pos) hcos_ge)]
        exact hcos_ge)
    have hrew : 1 - m * Real.sin θ ^ 2 = Real.cos θ ^ 2 + (1 - m) * Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hterm : -(c ^ 2 / 2) < (1 - m) * Real.sin θ ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg (Real.sin θ)) with hs0 | hspos
      · rw [← hs0, mul_zero]; linarith [sq_pos_of_pos hc_pos]
      · have h1m_gt : -(c ^ 2 / 2) < 1 - m := (abs_lt.mp hm1).1
        have hsin_le1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
        nlinarith
    linarith
  let F : ℝ → ℝ → ℝ := fun m θ ↦ Real.sqrt (1 - m * Real.sin θ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun m θ ↦ -Real.sin θ ^ 2 / (2 * Real.sqrt (1 - m * Real.sin θ ^ 2))
  let bound : ℝ → ℝ := fun _ ↦ 1 / (2 * Real.sqrt (c ^ 2 / 2))
  have hF_meas : ∀ m : ℝ, Measurable (F m) := fun m ↦ by dsimp [F]; fun_prop
  have hF'_meas : Measurable (F' 1) := by dsimp [F']; fun_prop
  have hparam_set : HasDerivAt (fun m ↦ ∫ θ in uIoc 0 φ, F m θ)
      (∫ θ in uIoc 0 φ, F' 1 θ) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (uIoc 0 φ))
      (x₀ := 1) (F := F) (F' := F') (bound := bound) hball
      (Eventually.of_forall fun m ↦ (hF_meas m).aestronglyMeasurable)
      ((by fun_prop : Continuous (F 1)).integrableOn_uIoc)
      hF'_meas.aestronglyMeasurable
      ?_ (continuous_const.integrableOn_uIoc) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ m hm
      have hpos := h_pos_on m hm θ hθ
      have hsqrt_gt : Real.sqrt (c ^ 2 / 2) ≤ Real.sqrt (1 - m * Real.sin θ ^ 2) :=
        Real.sqrt_le_sqrt (le_of_lt hpos)
      have hsqrt_pos : 0 < Real.sqrt (c ^ 2 / 2) := Real.sqrt_pos.mpr (by positivity)
      have hden_pos : 0 < 2 * Real.sqrt (1 - m * Real.sin θ ^ 2) := by linarith
      dsimp [F', bound]
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (Real.sin θ)), abs_of_pos hden_pos]
      calc
        Real.sin θ ^ 2 / (2 * Real.sqrt (1 - m * Real.sin θ ^ 2))
            ≤ 1 / (2 * Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
          div_le_div_of_nonneg_right (Real.sin_sq_le_one θ) (le_of_lt hden_pos)
        _ ≤ 1 / (2 * Real.sqrt (c ^ 2 / 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun θ hθ m hm ↦ ?_
      have hpos : 0 < 1 - m * Real.sin θ ^ 2 := lt_trans (by positivity) (h_pos_on m hm θ hθ)
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * Real.sin θ ^ 2) (-Real.sin θ ^ 2) m := by
        simpa using ((hasDerivAt_id m).mul_const (Real.sin θ ^ 2)).const_sub 1
      have hsq := hlin.sqrt (ne_of_gt hpos)
      convert hsq using 1
  have hint_eval : ∫ θ in (0 : ℝ)..φ, F' 1 θ =
      -Real.artanh (Real.tan (φ / 2)) + (1 / 2) * Real.sin φ := by
    have hcongr : EqOn (F' 1)
        (fun θ ↦ -(1 / (2 * Real.cos θ) - (1 / 2) * Real.cos θ)) (uIcc 0 φ) := by
      intro θ hθ
      have hθ_abs : |θ| ≤ |φ| := by
        rcases le_total 0 φ with h0 | h0
        · rw [uIcc_of_le h0] at hθ
          rw [abs_of_nonneg hθ.1, abs_of_nonneg h0]
          exact hθ.2
        · rw [uIcc_of_ge h0] at hθ
          rw [abs_of_nonpos hθ.2, abs_of_nonpos h0]
          linarith [hθ.1]
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt hθ_abs hφ))
      have hid : 1 - 1 * Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      dsimp [F']
      rw [hid, Real.sqrt_sq (le_of_lt hcos_pos)]
      have hcos_ne : Real.cos θ ≠ 0 := ne_of_gt hcos_pos
      have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsin_sq]
      field_simp [hcos_ne]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv_prim : ∀ θ ∈ uIcc 0 φ,
        HasDerivAt (fun t ↦ -(Real.artanh (Real.tan (t / 2)) - (1 / 2) * Real.sin t))
          (-(1 / (2 * Real.cos θ) - (1 / 2) * Real.cos θ)) θ := by
      intro θ hθ
      have hθ_abs : |θ| ≤ |φ| := by
        rcases le_total 0 φ with h0 | h0
        · rw [uIcc_of_le h0] at hθ
          rw [abs_of_nonneg hθ.1, abs_of_nonneg h0]
          exact hθ.2
        · rw [uIcc_of_ge h0] at hθ
          rw [abs_of_nonpos hθ.2, abs_of_nonpos h0]
          linarith [hθ.1]
      exact ((hasDerivAt_artanh_tan_half (lt_of_le_of_lt hθ_abs hφ)).sub
        ((Real.hasDerivAt_sin θ).const_mul (1 / 2))).neg
    have hcont_g : ContinuousOn
        (fun θ ↦ -(1 / (2 * Real.cos θ) - (1 / 2) * Real.cos θ)) (uIcc 0 φ) := by
      refine ContinuousOn.neg
        (ContinuousOn.sub ?_ (Real.continuous_cos.continuousOn.const_mul (1 / 2)))
      refine continuousOn_const.div
        (continuousOn_const.mul Real.continuous_cos.continuousOn) fun θ hθ ↦ ?_
      have hθ_abs : |θ| ≤ |φ| := by
        rcases le_total 0 φ with h0 | h0
        · rw [uIcc_of_le h0] at hθ
          rw [abs_of_nonneg hθ.1, abs_of_nonneg h0]
          exact hθ.2
        · rw [uIcc_of_ge h0] at hθ
          rw [abs_of_nonpos hθ.2, abs_of_nonpos h0]
          linarith [hθ.1]
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt hθ_abs hφ))
      linarith
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prim hcont_g.intervalIntegrable
    simpa [sub_eq_add_neg, add_comm] using hftc
  rcases le_total 0 φ with hφ0 | hφ0
  · have hfn_eq : (fun m ↦ incompleteEllipticE φ m) =
        fun m ↦ ∫ θ in uIoc 0 φ, F m θ := by
      ext m
      rw [incompleteEllipticE, intervalIntegral.integral_of_le hφ0, uIoc_of_le hφ0]
    have hint_eq : ∫ θ in uIoc 0 φ, F' 1 θ = ∫ θ in (0 : ℝ)..φ, F' 1 θ := by
      rw [intervalIntegral.integral_of_le hφ0, uIoc_of_le hφ0]
    rw [hfn_eq, ← hint_eval, ← hint_eq]
    exact hparam_set
  · have hfn_eq : (fun m ↦ incompleteEllipticE φ m) = fun m ↦ -(∫ θ in uIoc φ 0, F m θ) := by
      ext m
      rw [incompleteEllipticE, intervalIntegral.integral_of_ge hφ0, uIoc_of_le hφ0]
    have h_uIoc : uIoc 0 φ = uIoc φ 0 := uIoc_comm 0 φ
    have hparam_neg : HasDerivAt (fun m ↦ -(∫ θ in uIoc φ 0, F m θ))
        (-(∫ θ in uIoc φ 0, F' 1 θ)) 1 := by
      rw [← h_uIoc]
      exact hparam_set.neg
    have hint_eq : -(∫ θ in uIoc φ 0, F' 1 θ) = ∫ θ in (0 : ℝ)..φ, F' 1 θ := by
      rw [intervalIntegral.integral_of_ge hφ0, uIoc_of_le hφ0]
    rw [hfn_eq, ← hint_eval, ← hint_eq]
    exact hparam_neg

end Real
