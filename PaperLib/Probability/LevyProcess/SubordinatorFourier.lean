module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Probability.LevyProcess.Basic

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Fourier Exponents, Power-Law Integral Bounds, and Independent Sums of Subordinators

Characteristic exponents for pure-jump subordinators on $\mathbb{R}$ and
`EuclideanSpace ℝ (Fin 1)`, power-law trigonometric integral bounds on $(0, 1]$, and product-space
independent superposition of càdlàg subordinators and PRM realizations.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Elementary trigonometric, exponential, and power helpers -/

private lemma sq_div_four_le_one_sub_cos_aux {u : ℝ} (hu : |u| ≤ 1) :
    u ^ 2 / 4 ≤ 1 - Real.cos u := by
  have h1 : Real.cos u = Real.cos (2 * (|u| / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_abs]
  have h0 : 0 ≤ |u| / 2 := div_nonneg (abs_nonneg u) zero_le_two
  have h2 : (3 / 4 : ℝ) * (|u| / 2) ≤ Real.sin (|u| / 2) := by
    nlinarith [Real.sin_ge_sub_cube h0, mul_nonneg h0 (by nlinarith : 0 ≤ 1 - (|u| / 2) ^ 2)]
  nlinarith [Real.sin_sq_eq_half_sub (|u| / 2), pow_le_pow_left₀ (by positivity) h2 2, sq_abs u, h1]

private lemma re_one_sub_exp_I_mul (z x : ℝ) :
    (1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))).re = 1 - Real.cos (z * x) := by
  rw [Complex.sub_re, Complex.one_re,
    show Complex.I * (z : ℂ) * (x : ℂ) = ((z * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma im_one_sub_exp_I_mul (z x : ℝ) :
    (1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))).im = -Real.sin (z * x) := by
  rw [Complex.sub_im, Complex.one_im,
    show Complex.I * (z : ℂ) * (x : ℂ) = ((z * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, zero_sub]

private lemma norm_one_sub_exp_neg_mul_le_two {w : ℂ} (hw : 0 ≤ w.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - Complex.exp (-w * (x : ℂ))‖ ≤ 2 := (norm_sub_le _ _).trans (by
  rw [norm_one, Complex.norm_exp]
  linarith [Real.exp_le_one_iff.mpr (show (-w * (x : ℂ)).re ≤ 0 by simp; nlinarith)])

private lemma norm_one_sub_exp_neg_mul_le_mul {w : ℂ} (hw : 0 ≤ w.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - Complex.exp (-w * (x : ℂ))‖ ≤ ‖w‖ * x := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * w * (x : ℂ)))
    (f' := fun s : ℝ ↦ -(w * (x : ℂ)) * Complex.exp (-(s : ℂ) * w * (x : ℂ))) (C := ‖w‖ * x)
    (fun s _ ↦ by simpa [mul_comm, neg_mul] using ((((Complex.ofRealCLM.hasDerivAt
      (x := s)).neg).mul_const w).mul_const (x : ℂ)).cexp.hasDerivWithinAt)
    (fun s hs ↦ by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by simp [neg_mul]; nlinarith [mul_nonneg hs.1 hw]))
        (mul_nonneg (norm_nonneg w) hx)).trans_eq (mul_one _))
    (convex_Icc 0 1) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

private lemma norm_one_sub_exp_neg_mul_le {w : ℂ} (hw : 0 ≤ w.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - Complex.exp (-w * (x : ℂ))‖ ≤ max 2 ‖w‖ * min 1 x := by
  rcases le_total 1 x with hx1 | hx1
  · simpa [min_eq_left hx1] using (norm_one_sub_exp_neg_mul_le_two hw hx).trans (le_max_left 2 ‖w‖)
  · rw [min_eq_right hx1]
    exact (norm_one_sub_exp_neg_mul_le_mul hw hx).trans (by gcongr; exact le_max_right 2 ‖w‖)

private lemma norm_one_sub_exp_I_mul_le (z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖ ≤ max 2 |z| * min 1 x := by
  simpa [neg_neg, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using
    norm_one_sub_exp_neg_mul_le (w := -(Complex.I * (z : ℂ))) (by simp) hx

private lemma mul_exp_neg_mul_le_inv {r x : ℝ} (hr : 0 < r) : x * Real.exp (-r * x) ≤ r⁻¹ := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    le_div_iff₀ hr, mul_comm x r]; linarith [Real.add_one_le_exp (r * x)]

private lemma div_rpow_add_one {x α : ℝ} (hx : 0 < x) : x / x ^ (1 + α) = x ^ (-α) := by
  simpa [Real.rpow_one, sub_add_cancel_left] using (Real.rpow_sub hx 1 (1 + α)).symm

private lemma sq_div_rpow_add_one {x α : ℝ} (hx : 0 < x) : x ^ 2 / x ^ (1 + α) = x ^ (1 - α) := by
  simpa [Real.rpow_two, show (2 : ℝ) - (1 + α) = 1 - α by ring] using
    (Real.rpow_sub hx 2 (1 + α)).symm

private lemma rpow_mul_one_div_rpow {a k p : ℝ} (ha : 0 < a) :
    a ^ k * (1 / a) ^ (k - p) = a ^ p := by
  rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]; ring_nf

private lemma integrableOn_Ioc_zero_const_mul_rpow {c p b : ℝ} (hb : 0 ≤ b) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ c * x ^ p) (Ioc (0 : ℝ) b) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)).const_mul c

/-! ### Part 1: Fourier / characteristic exponent of pure-jump subordinators -/

namespace ProbabilityTheory

variable {Q Q₁ Q₂ : Measure ℝ}

/-- The zero measure is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_zero : IsSubordinatorLevyMeasure (0 : Measure ℝ) :=
  isSubordinatorLevyMeasure_iff.mpr ⟨⟨⟨by simp, by simp⟩, by simp⟩, by simp⟩

/-- The sum of two subordinator Lévy measures is a subordinator Lévy measure. -/
theorem IsSubordinatorLevyMeasure.add (hQ₁ : IsSubordinatorLevyMeasure Q₁)
    (hQ₂ : IsSubordinatorLevyMeasure Q₂) : IsSubordinatorLevyMeasure (Q₁ + Q₂) := by
  have h1 := isSubordinatorLevyMeasure_iff.mp hQ₁; have h2 := isSubordinatorLevyMeasure_iff.mp hQ₂
  exact isSubordinatorLevyMeasure_iff.mpr ⟨⟨⟨by simp [h1.1.1.1, h2.1.1.1], by
    rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨h1.1.1.2, h2.1.1.2⟩⟩,
    by simp [h1.1.2, h2.1.2]⟩, by
    rw [Measure.restrict_add, lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨h1.2, h2.2⟩⟩

/-- A subordinator Lévy measure integrates `x ↦ min 1 x` on `(0, ∞)`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_min_one (hQ : IsSubordinatorLevyMeasure Q) :
    IntegrableOn (fun x : ℝ ↦ min (1 : ℝ) x) (Ioi (0 : ℝ)) Q :=
  ⟨by fun_prop, (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal (le_min zero_le_one hx.le), Real.norm_eq_abs, abs_of_pos hx,
        min_comm]).trans_lt ((setLIntegral_le_lintegral _ _).trans_lt
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2.2)⟩

/-- A subordinator Lévy measure integrates `x ↦ 1 - exp (I * z * x)` on `(0, ∞)`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_one_sub_exp (hQ : IsSubordinatorLevyMeasure Q)
    (z : ℝ) :
    IntegrableOn (fun x : ℝ ↦ 1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))) (Ioi (0 : ℝ)) Q :=
  ((hQ.integrableOn_min_one).const_mul (max 2 |z|)).mono' (by fun_prop)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact norm_one_sub_exp_I_mul_le z hx.le)

/-- A subordinator Lévy measure integrates `x ↦ 1 - cos (z * x)` on `(0, ∞)`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_one_sub_cos (hQ : IsSubordinatorLevyMeasure Q)
    (z : ℝ) : IntegrableOn (fun x : ℝ ↦ 1 - Real.cos (z * x)) (Ioi (0 : ℝ)) Q :=
  ((hQ.integrableOn_one_sub_exp z).re).congr (ae_of_all _ fun x ↦ re_one_sub_exp_I_mul z x)

/-- A subordinator Lévy measure integrates `x ↦ sin (z * x)` on `(0, ∞)`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_sin (hQ : IsSubordinatorLevyMeasure Q) (z : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.sin (z * x)) (Ioi (0 : ℝ)) Q :=
  ((hQ.integrableOn_one_sub_exp z).im.neg).congr (ae_of_all _ fun x ↦ by
    change -(1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))).im = Real.sin (z * x)
    rw [im_one_sub_exp_I_mul, neg_neg])

/-- A subordinator Lévy measure integrates `x ↦ |sin (z * x)|` on `(0, ∞)`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_abs_sin (hQ : IsSubordinatorLevyMeasure Q) (z : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |Real.sin (z * x)|) (Ioi (0 : ℝ)) Q := (hQ.integrableOn_sin z).abs

private lemma integrableOn_one_sub_exp_neg_mul_real (hQ : IsSubordinatorLevyMeasure Q)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Ioi (0 : ℝ)) Q :=
  ((hQ.integrableOn_min_one).const_mul (max 1 lam)).mono' (by fun_prop) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
    rcases le_total 1 x with hx1 | hx1
    · rw [min_eq_left hx1, mul_one]; linarith [Real.exp_pos (-lam * x), le_max_left (1 : ℝ) lam]
    · rw [min_eq_right hx1]; nlinarith [Real.add_one_le_exp (-lam * x), le_max_right (1 : ℝ) lam,
        hx.le])

/-- Fourier / characteristic exponent $\psi_Q(z) = \int_{(0, \infty)} (1 - e^{i z x})\,Q(dx)$. -/
def subordinatorCharExponent (Q : Measure ℝ) (z : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))) ∂Q

/-- Defining equation for `ProbabilityTheory.subordinatorCharExponent`. -/
theorem subordinatorCharExponent_def (Q : Measure ℝ) (z : ℝ) : subordinatorCharExponent Q z =
    ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))) ∂Q := rfl

@[simp, grind =] theorem subordinatorCharExponent_zero (Q : Measure ℝ) :
    subordinatorCharExponent Q 0 = 0 := by simp [subordinatorCharExponent_def]

/-- One-dimensional Euclidean wrapper for `subordinatorCharExponent`. -/
def subordinatorCharExponentFinOne (Q : Measure ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  subordinatorCharExponent Q (EuclideanSpace.finOneEquivReal z)

@[simp, grind =] theorem subordinatorCharExponentFinOne_apply (Q : Measure ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    subordinatorCharExponentFinOne Q z =
      subordinatorCharExponent Q (EuclideanSpace.finOneEquivReal z) := rfl

@[grind =] theorem subordinatorCharExponentFinOne_zero (Q : Measure ℝ) :
    subordinatorCharExponentFinOne Q 0 = 0 := by simp

/-- Real part: $\mathrm{Re}\,\psi_Q(z) = \int_{(0, \infty)} (1 - \cos(z x))\,Q(dx)$. -/
theorem re_subordinatorCharExponent (hQ : IsSubordinatorLevyMeasure Q) (z : ℝ) :
    (subordinatorCharExponent Q z).re = ∫ x in Ioi (0 : ℝ), (1 - Real.cos (z * x)) ∂Q := by
  rw [subordinatorCharExponent_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (hQ.integrableOn_one_sub_exp z)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ re_one_sub_exp_I_mul z x

/-- Nonnegativity of $\mathrm{Re}\,\psi_Q(z)$. -/
theorem re_subordinatorCharExponent_nonneg (hQ : IsSubordinatorLevyMeasure Q) (z : ℝ) :
    0 ≤ (subordinatorCharExponent Q z).re :=
  (re_subordinatorCharExponent hQ z).symm ▸
    integral_nonneg fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _)

/-- Imaginary part: $\mathrm{Im}\,\psi_Q(z) = -\int_{(0, \infty)} \sin(z x)\,Q(dx)$. -/
theorem im_subordinatorCharExponent (hQ : IsSubordinatorLevyMeasure Q) (z : ℝ) :
    (subordinatorCharExponent Q z).im = -∫ x in Ioi (0 : ℝ), Real.sin (z * x) ∂Q := by
  rw [subordinatorCharExponent_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (hQ.integrableOn_one_sub_exp z), ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ im_one_sub_exp_I_mul z x

/-- Bound $|\mathrm{Im}\,\psi_Q(z)| \le \int_{(0, \infty)} |\sin(z x)|\,Q(dx)$. -/
theorem abs_im_subordinatorCharExponent_le (hQ : IsSubordinatorLevyMeasure Q) (z : ℝ) :
    |(subordinatorCharExponent Q z).im| ≤ ∫ x in Ioi (0 : ℝ), |Real.sin (z * x)| ∂Q := by
  rw [im_subordinatorCharExponent hQ z, abs_neg]; exact abs_integral_le_integral_abs

/-- Global continuity of `subordinatorCharExponent Q` on $\mathbb{R}$. -/
theorem continuous_subordinatorCharExponent (hQ : IsSubordinatorLevyMeasure Q) :
    Continuous (subordinatorCharExponent Q) :=
  continuous_iff_continuousAt.mpr fun z₀ ↦ MeasureTheory.continuousAt_of_dominated
    (bound := fun x : ℝ ↦ max 2 (|z₀| + 1) * min (1 : ℝ) x) (.of_forall fun _ ↦ by fun_prop) (by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
      rw [Metric.mem_ball, Real.dist_eq] at hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (norm_one_sub_exp_I_mul_le z hx.le).trans (mul_le_mul_of_nonneg_right
        (max_le_max_left 2 (by linarith [abs_sub_abs_le_abs_sub z z₀])) (le_min zero_le_one hx.le)))
    ((hQ.integrableOn_min_one).const_mul (max 2 (|z₀| + 1))) (ae_of_all _ fun _ ↦ by fun_prop)

/-- Measurability of `subordinatorCharExponent Q` on $\mathbb{R}$. -/
theorem measurable_subordinatorCharExponent (hQ : IsSubordinatorLevyMeasure Q) :
    Measurable (subordinatorCharExponent Q) := (continuous_subordinatorCharExponent hQ).measurable

/-- Continuity of `subordinatorCharExponentFinOne Q` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_subordinatorCharExponentFinOne (hQ : IsSubordinatorLevyMeasure Q) :
    Continuous (subordinatorCharExponentFinOne Q) :=
  (continuous_subordinatorCharExponent hQ).comp EuclideanSpace.finOneEquivReal.continuous

/-- Measurability of `subordinatorCharExponentFinOne Q` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem measurable_subordinatorCharExponentFinOne (hQ : IsSubordinatorLevyMeasure Q) :
    Measurable (subordinatorCharExponentFinOne Q) :=
  (continuous_subordinatorCharExponentFinOne hQ).measurable

/-- Additivity of `subordinatorCharExponent` in the Lévy measure. -/
theorem subordinatorCharExponent_add (hQ₁ : IsSubordinatorLevyMeasure Q₁)
    (hQ₂ : IsSubordinatorLevyMeasure Q₂) (z : ℝ) :
    subordinatorCharExponent (Q₁ + Q₂) z =
      subordinatorCharExponent Q₁ z + subordinatorCharExponent Q₂ z := by
  simpa [subordinatorCharExponent_def, Measure.restrict_add] using
    integral_add_measure (hQ₁.integrableOn_one_sub_exp z) (hQ₂.integrableOn_one_sub_exp z)

/-- Nontrivial witness: the characteristic exponent of `Measure.dirac 1` at `π` equals `2`. -/
theorem subordinatorCharExponent_dirac_one_pi :
    subordinatorCharExponent (Measure.dirac (1 : ℝ)) Real.pi = 2 := by
  rw [subordinatorCharExponent_def, ← integral_indicator measurableSet_Ioi, integral_dirac,
    indicator_of_mem (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one),
    show Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]; norm_num

/-! ### Characteristic function of zero-drift subordinators via analytic continuation -/

/-- Characteristic function of a zero-drift subordinator: $\mathbb{E}[e^{izX_t}]=e^{-t\psi(z)}$. -/
theorem HasZeroDriftSubordinatorLaw.charFun_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Q : Measure ℝ} (h : HasZeroDriftSubordinatorLaw P X Q) {t : ℝ} (ht : 0 ≤ t)
    (z : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (z : ℂ) * (X t ω : ℂ)) ∂P =
      Complex.exp (-(t : ℂ) * subordinatorCharExponent Q z) := by
  have := h.1.1.isProbabilityMeasure; have hX_meas : Measurable (X t) := h.1.1.measurable_eval ht
  have hX_nn : ∀ ω, 0 ≤ X t ω := fun ω ↦ h.1.nonneg ω ht; have hQ := h.2.1
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F (w : ℂ) : ℂ := ∫ ω, Complex.exp (-w * (X t ω : ℂ)) ∂P
  let H (w : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-w * (x : ℂ))) ∂Q
  let G (w : ℂ) : ℂ := Complex.exp (-(t : ℂ) * H w)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hre_ball {w₀ w : ℂ} (hw : w ∈ Metric.ball w₀ (w₀.re / 2)) : w₀.re / 2 ≤ w.re := by
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm (w - w₀)).trans_lt hw)).1, Complex.sub_re w w₀]
  have hd_exp (c w : ℂ) : HasDerivAt (fun u ↦ Complex.exp (-u * c))
      (-c * Complex.exp (-w * c)) w := by
    simpa [mul_comm] using (show HasDerivAt (fun u : ℂ ↦ -u * c) (-c) w by
      simpa using (hasDerivAt_id w).neg.mul_const c).cexp
  have hF_diff : DifferentiableOn ℂ F U := fun w₀ (hw₀ : 0 < w₀.re) ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ (half_pos hw₀))
      (.of_forall fun _ ↦ by fun_prop) (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
        rw [Complex.norm_exp, Real.exp_le_one_iff]; simp; nlinarith [hX_nn ω, hw₀.le]))
      (by fun_prop) (ae_of_all _ fun ω w hw ↦ by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hX_nn ω), Complex.norm_exp,
          show (-w * (X t ω : ℂ)).re = -w.re * X t ω by simp]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [hre_ball hw, hX_nn ω])) (hX_nn ω)).trans
          (mul_exp_neg_mul_le_inv (half_pos hw₀)))
      (integrable_const _) (ae_of_all _ fun ω w _ ↦ hd_exp (X t ω : ℂ) w))
      |>.2.differentiableAt.differentiableWithinAt
  have hH_diff : DifferentiableOn ℂ H U := fun w₀ (hw₀ : 0 < w₀.re) ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q.restrict (Ioi (0 : ℝ)))
      (F' := fun w (x : ℝ) ↦ (x : ℂ) * Complex.exp (-w * (x : ℂ)))
      (Metric.ball_mem_nhds w₀ (half_pos hw₀)) (.of_forall fun _ ↦ by fun_prop)
      (((hQ.integrableOn_min_one).const_mul (max 2 ‖w₀‖)).mono' (by fun_prop)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact norm_one_sub_exp_neg_mul_le hw₀.le hx.le)) (by fun_prop) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
          show (-w * (x : ℂ)).re = -w.re * x by simp]
        rcases le_total 1 x with hx1 | hx1
        · simpa [min_eq_left hx1] using ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by nlinarith [hre_ball hw, hx.le])) hx.le).trans
            (mul_exp_neg_mul_le_inv (half_pos hw₀))).trans (le_max_right 1 _)
        · rw [min_eq_right hx1]
          exact ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
            (by nlinarith [hre_ball hw, hx.le])) hx.le).trans_eq (mul_one x)).trans
            (by simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) hx.le))
      ((hQ.integrableOn_min_one).const_mul (max 1 (w₀.re / 2)⁻¹)) (ae_of_all _ fun x w _ ↦ by
        convert (hasDerivAt_const w (1 : ℂ)).sub (hd_exp (x : ℂ) w) using 1; ring))
      |>.2.differentiableAt.differentiableWithinAt
  have hreal_eq (lam : ℝ) (hlam : 0 < lam) : F (lam : ℂ) = G (lam : ℂ) := by
    simp only [G, show F (lam : ℂ) = ((∫ ω, Real.exp (-lam * X t ω) ∂P : ℝ) : ℂ) from
        (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Complex.ofReal_exp])).trans
          (integral_ofReal (𝕜 := ℂ)),
      show H (lam : ℂ) = ((∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Q : ℝ) : ℂ) from
        (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Complex.ofReal_exp]).trans
          (integral_ofReal (𝕜 := ℂ)),
      h.2.2 ht hlam.le, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹; have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heqU : EqOn F G U := (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (((differentiableOn_const _).mul hH_diff).cexp.analyticOnNhd hU_open)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U])
    ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ha_zero))
      (.of_forall fun n h1 ↦ by linarith [Complex.ofReal_eq_one.mp h1, ha_pos n])).frequently
      (Eventually.of_forall fun n ↦ hreal_eq (1 + a n) (by linarith [ha_pos n])).frequently)
  let wseq (n : ℕ) : ℂ := (a n : ℂ) - Complex.I * (z : ℂ)
  have hwseq_mem (n : ℕ) : wseq n ∈ U := by simpa [U, wseq] using ha_pos n
  have hwseq_tendsto : Tendsto wseq atTop (𝓝 (-(Complex.I * (z : ℂ)))) := by
    simpa [wseq, zero_sub] using ((Complex.continuous_ofReal.tendsto 0).comp ha_zero).sub
      tendsto_const_nhds
  simpa [F, G, H, subordinatorCharExponent_def] using tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun _ ↦ by fun_prop)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply]; rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : 0 ≤ (wseq n).re := (hwseq_mem n).le; simp; nlinarith [hX_nn ω])
      (ae_of_all _ fun ω ↦ ((by fun_prop : Continuous fun w : ℂ ↦
        Complex.exp (-w * (X t ω : ℂ))).tendsto _).comp hwseq_tendsto))
    ((Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ max 2 (1 + |z|) * min (1 : ℝ) x)
        (fun _ ↦ by fun_prop) ((hQ.integrableOn_min_one).const_mul (max 2 (1 + |z|))) (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hwn : ‖wseq n‖ ≤ 1 + |z| := (norm_sub_le _ _).trans (by
            rw [Complex.norm_real, Real.norm_of_nonneg (ha_pos n).le, norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
            gcongr; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          exact (norm_one_sub_exp_neg_mul_le (hwseq_mem n).le hx.le).trans
            (by gcongr; exact le_min zero_le_one hx.le))
        (ae_of_all _ fun x ↦ ((by fun_prop : Continuous fun w : ℂ ↦
          1 - Complex.exp (-w * (x : ℂ))).tendsto _).comp hwseq_tendsto)).const_mul (-(t : ℂ))))
      |>.congr fun n ↦ (heqU (hwseq_mem n)).symm)

/-- Characteristic function of the canonical PRM subordinator `prmSubordinator Q`. -/
theorem charFun_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q] (hQ : IsSubordinatorLevyMeasure Q)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (z : ℂ) * (prmSubordinator Q t ω : ℂ))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw =
      Complex.exp (-(t : ℂ) * subordinatorCharExponent Q z) :=
  (hasZeroDriftSubordinatorLaw_prmSubordinator hQ).charFun_eq ht z

/-! ### Jump-density subordinator Lévy measures on `(0, 1]` -/

/-- Jump-density measure $\mu_\rho(dx) = \rho(x)\,\mathbf{1}_{(0, 1]}(x)\,dx$ on $\mathbb{R}$. -/
def subordinatorDensityMeasure (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Defining equation for `ProbabilityTheory.subordinatorDensityMeasure`. -/
theorem subordinatorDensityMeasure_def (ρ : ℝ → ℝ) : subordinatorDensityMeasure ρ =
    (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := rfl

@[simp, grind =] theorem subordinatorDensityMeasure_zero :
    subordinatorDensityMeasure (fun _ ↦ 0) = 0 := by simp [subordinatorDensityMeasure_def]

/-- Every `subordinatorDensityMeasure ρ` is `σ`-finite. -/
instance instSigmaFiniteSubordinatorDensityMeasure (ρ : ℝ → ℝ) :
    SigmaFinite (subordinatorDensityMeasure ρ) := SigmaFinite.withDensity_ofReal ρ

/-- Additivity of `subordinatorDensityMeasure` for densities nonnegative on `(0, 1]`. -/
theorem subordinatorDensityMeasure_add {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : Measurable ρ₁)
    (hnn₁ : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ₁ x) (hnn₂ : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ₂ x) :
    subordinatorDensityMeasure (fun x ↦ ρ₁ x + ρ₂ x) =
      subordinatorDensityMeasure ρ₁ + subordinatorDensityMeasure ρ₂ :=
  (withDensity_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                            exact ENNReal.ofReal_add (hnn₁ x hx) (hnn₂ x hx))).trans
    (withDensity_add_left (f := fun x ↦ ENNReal.ofReal (ρ₁ x)) (by fun_prop) _)

/-- Restricting `subordinatorDensityMeasure ρ` to `(0, ∞)` leaves it unchanged. -/
@[simp, grind =] theorem restrict_Ioi_subordinatorDensityMeasure (ρ : ℝ → ℝ) :
    (subordinatorDensityMeasure ρ).restrict (Ioi (0 : ℝ)) = subordinatorDensityMeasure ρ := by
  rw [subordinatorDensityMeasure_def, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- Bochner integration over `(0, ∞)` against `subordinatorDensityMeasure ρ`. -/
theorem integral_subordinatorDensityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (f : ℝ → E) :
    ∫ x in Ioi (0 : ℝ), f x ∂(subordinatorDensityMeasure ρ) = ∫ x in Ioc (0 : ℝ) 1, ρ x • f x := by
  rw [restrict_Ioi_subordinatorDensityMeasure, subordinatorDensityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (ρ x)) (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
    congrArg (· • f x) (ENNReal.toReal_ofReal (hρ_nn x hx))

/-- A measurable density $\rho(x) \le c / x^{1+\alpha}$ on `(0, 1]` ($\alpha < 1$) is Lévy. -/
theorem isSubordinatorLevyMeasure_subordinatorDensityMeasure {ρ : ℝ → ℝ} {c α : ℝ}
    (hρ_meas : Measurable ρ) (hc : 0 ≤ c) (hα₁ : α < 1)
    (hρ_le : ∀ x ∈ Ioc (0 : ℝ) 1, ρ x ≤ c / x ^ (1 + α)) :
    IsSubordinatorLevyMeasure (subordinatorDensityMeasure ρ) := by
  have hzero (s : Set ℝ) (hs : MeasurableSet s) (hd : s ∩ Ioc (0 : ℝ) 1 = ∅) :
      subordinatorDensityMeasure ρ s = 0 := by
    rw [subordinatorDensityMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs, hd,
      Measure.restrict_empty, lintegral_zero_measure]
  have hIic := hzero (Iic 0) measurableSet_Iic
    (eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_lt_of_ge h.1 h.2.1)
  have hlint_x : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal x ∂(subordinatorDensityMeasure ρ) < ∞ := by
    rw [subordinatorDensityMeasure_def, restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Subset.rfl, lintegral_withDensity_eq_lintegral_mul _
        (f := fun x ↦ ENNReal.ofReal (ρ x)) (by fun_prop) (g := fun x ↦ ENNReal.ofReal x)
        (by fun_prop)]
    exact (setLIntegral_mono' (g := fun x ↦ ENNReal.ofReal (c * x ^ (-α))) measurableSet_Ioc
      fun x hx ↦ by
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul' hx.1.le]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hρ_le x hx) hx.1.le).trans_eq
          (by rw [div_mul_eq_mul_div, mul_div_assoc, div_rpow_add_one hx.1]))).trans_lt
      ((setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦
          (Real.eNorm_eq_ofReal (mul_nonneg hc (Real.rpow_nonneg hx.1.le (-α)))).symm).trans_lt
        (integrableOn_Ioc_zero_const_mul_rpow (c := c) (p := -α) zero_le_one
          (by linarith)).hasFiniteIntegral)
  refine isSubordinatorLevyMeasure_iff.mpr
    ⟨⟨⟨measure_mono_null (singleton_subset_iff.mpr le_rfl) hIic, ?_⟩, hIic⟩,
      (lintegral_mono_set Ioo_subset_Ioc_self).trans_lt hlint_x⟩
  rw [← Measure.restrict_univ (μ := subordinatorDensityMeasure ρ), ← union_compl_self (Ioc 0 1)]
  refine (lintegral_union_le _ _ _).trans_lt ?_
  rw [Measure.restrict_eq_zero.mpr (hzero _ measurableSet_Ioc.compl (compl_inter_self _)),
    lintegral_zero_measure, add_zero]
  exact (setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal
    ((min_le_left _ _).trans (by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1, hx.2]))).trans_lt
    hlint_x

/-- Positive witness: `x ↦ 1 / x ^ (1 + 1 / 2)` yields a subordinator Lévy measure on `(0, 1]`. -/
theorem isSubordinatorLevyMeasure_subordinatorDensityMeasure_half :
    IsSubordinatorLevyMeasure (subordinatorDensityMeasure fun x ↦ 1 / x ^ (1 + (1 / 2 : ℝ))) :=
  isSubordinatorLevyMeasure_subordinatorDensityMeasure (c := 1) (α := 1 / 2)
    (by fun_prop) zero_le_one (by norm_num) (fun _ _ ↦ le_rfl)

end ProbabilityTheory

/-! ### Part 2: Power-law trigonometric subordinator integral bounds -/

namespace Real

/-- Exact integral $\int_0^b x^p\,dx = \frac{b^{p+1}}{p+1}$ for $p > -1$ and $b \ge 0$. -/
theorem setIntegral_Ioc_zero_rpow {p b : ℝ} (hp : -1 < p) (hb : 0 ≤ b) :
    ∫ x in Ioc (0 : ℝ) b, x ^ p = b ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

/-- Exact integral $\int_a^b x^p\,dx = (b^{p+1}-a^{p+1})/(p+1)$ for $p \ne -1$, $0 < a \le b$. -/
theorem setIntegral_Ioc_rpow {p a b : ℝ} (hp : p ≠ -1) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioc a b, x ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨hp, notMem_uIcc_of_lt ha (ha.trans_le hab)⟩)]

/-- Exact small-cutoff linear-over-power integral for $\varepsilon \ge 0$ and $\alpha < 1$. -/
theorem setIntegral_Ioc_zero_abs_mul_div_rpow (z : ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (hα : α < 1) :
    ∫ x in Ioc (0 : ℝ) ε, |z * x| / x ^ (1 + α) = |z| * ε ^ (1 - α) / (1 - α) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ ↦ |z| * x ^ (-α)) (fun x hx ↦ by
      dsimp only; rw [abs_mul, abs_of_pos hx.1, mul_div_assoc, div_rpow_add_one hx.1]),
    integral_const_mul, setIntegral_Ioc_zero_rpow (by linarith) hε, mul_div_assoc]; ring_nf

/-- Exact tail power integral for $|z| \ge 1$ and $\alpha > 0$. -/
theorem setIntegral_Ioc_inv_abs_one_div_rpow {z α : ℝ} (hz : 1 ≤ |z|) (hα : 0 < α) :
    ∫ x in Ioc (1 / |z|) 1, 1 / x ^ (1 + α) = (|z| ^ α - 1) / α := by
  have hz_pos : 0 < |z| := zero_lt_one.trans_le hz; have hinv : 0 < 1 / |z| := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ ↦ x ^ (-(1 + α)))
      (fun x hx ↦ by dsimp only; rw [one_div, ← Real.rpow_neg (hinv.trans hx.1).le]),
    setIntegral_Ioc_rpow (by linarith) hinv ((div_le_one hz_pos).mpr hz),
    show -(1 + α) + 1 = -α by ring, Real.one_rpow, one_div, Real.inv_rpow hz_pos.le,
    Real.rpow_neg hz_pos.le, inv_inv]; field_simp [hα.ne']; ring

private lemma integrableOn_Ioc_one_sub_cos_div_rpow {z α a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hα : α < 2) :
    IntegrableOn (fun x : ℝ ↦ (1 - Real.cos (z * x)) / x ^ (1 + α)) (Ioc a b) volume :=
  ((integrableOn_Ioc_zero_const_mul_rpow (c := z ^ 2 / 2) (p := 1 - α) (ha.trans hab)
      (by linarith)).mono_set (Ioc_subset_Ioc_left ha)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_pos : 0 < x := ha.trans_lt hx.1
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
        (Real.rpow_nonneg hx_pos.le _))]
      exact (div_le_div_of_nonneg_right (show 1 - Real.cos (z * x) ≤ (z * x) ^ 2 / 2 by
          linarith [Real.one_sub_sq_div_two_le_cos (x := z * x)])
        (Real.rpow_nonneg hx_pos.le _)).trans_eq
          (by rw [mul_pow, ← sq_div_rpow_add_one hx_pos]; ring))

private lemma setIntegral_Ioc_one_sub_cos_div_rpow_ge_aux {z α a b : ℝ} (hz : z ≠ 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / |z|) (hα : α < 2) :
    (|z| ^ 2 / 4) * ∫ x in Ioc a b, x ^ (1 - α) ≤
      ∫ x in Ioc a b, (1 - Real.cos (z * x)) / x ^ (1 + α) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz; rw [← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_Ioc_zero_const_mul_rpow (c := |z| ^ 2 / 4) (p := 1 - α)
      (ha.trans hab) (by linarith)).mono_set (Ioc_subset_Ioc_left ha))
    (integrableOn_Ioc_one_sub_cos_div_rpow ha hab hα) measurableSet_Ioc fun x hx ↦ ?_
  have hx_pos : 0 < x := ha.trans_lt hx.1
  have hzx : |z * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx_pos]
    exact (mul_le_mul_of_nonneg_left (hx.2.trans hb) hz_pos.le).trans_eq
      (mul_one_div_cancel hz_pos.ne')
  exact (show (|z| ^ 2 / 4) * x ^ (1 - α) = ((z * x) ^ 2 / 4) / x ^ (1 + α) by
      rw [mul_pow, sq_abs, ← sq_div_rpow_add_one hx_pos]; ring).le.trans
    (div_le_div_of_nonneg_right (sq_div_four_le_one_sub_cos_aux hzx)
      (Real.rpow_nonneg hx_pos.le _))

/-- Lower bound on `(0, 1 / |z|]` for $z \ne 0$ and $\alpha < 2$. -/
theorem setIntegral_Ioc_zero_inv_abs_one_sub_cos_div_rpow_ge {z α : ℝ} (hz : z ≠ 0) (hα : α < 2) :
    1 / (4 * (2 - α)) * |z| ^ α ≤
      ∫ x in Ioc (0 : ℝ) (1 / |z|), (1 - Real.cos (z * x)) / x ^ (1 + α) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  refine le_trans ?_
    (setIntegral_Ioc_one_sub_cos_div_rpow_ge_aux hz le_rfl (by positivity) le_rfl hα)
  rw [setIntegral_Ioc_zero_rpow (by linarith) (by positivity), show 1 - α + 1 = 2 - α by ring,
    ← rpow_mul_one_div_rpow (k := 2) (p := α) hz_pos, Real.rpow_two]
  exact (by field_simp [show (2 - α : ℝ) ≠ 0 by linarith] : _ = _).ge

/-- Simplified lower bound on `(0, 1 / |z|]` for $z \ne 0$ and $0 \le \alpha < 2$. -/
theorem one_div_eight_mul_rpow_le_setIntegral_Ioc_zero_inv_abs {z α : ℝ} (hz : z ≠ 0)
    (hα₀ : 0 ≤ α) (hα₂ : α < 2) :
    (1 / 8 : ℝ) * |z| ^ α ≤ ∫ x in Ioc (0 : ℝ) (1 / |z|), (1 - Real.cos (z * x)) / x ^ (1 + α) :=
  (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) (by linarith))
    (Real.rpow_nonneg (abs_nonneg z) _)).trans
    (setIntegral_Ioc_zero_inv_abs_one_sub_cos_div_rpow_ge hz hα₂)

/-- Lower bound on `(1 / (2 |z|), 1 / |z|]` for $z \ne 0$ and $\alpha < 2$. -/
theorem setIntegral_Ioc_half_inv_abs_one_sub_cos_div_rpow_ge {z α : ℝ} (hz : z ≠ 0) (hα : α < 2) :
    (1 - (2 : ℝ) ^ (-(2 - α))) / (4 * (2 - α)) * |z| ^ α ≤
      ∫ x in Ioc (1 / (2 * |z|)) (1 / |z|), (1 - Real.cos (z * x)) / x ^ (1 + α) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz; have ha_pos : 0 < 1 / (2 * |z|) := by positivity
  have hab : 1 / (2 * |z|) ≤ 1 / |z| := one_div_le_one_div_of_le hz_pos (by linarith)
  refine le_trans ?_ (setIntegral_Ioc_one_sub_cos_div_rpow_ge_aux hz ha_pos.le hab le_rfl hα)
  rw [setIntegral_Ioc_rpow (by linarith) ha_pos hab, show 1 - α + 1 = 2 - α by ring,
    show 1 / (2 * |z|) = (1 / 2) * (1 / |z|) by ring, Real.mul_rpow (by positivity) (by positivity),
    show (1 / 2 : ℝ) ^ (2 - α) = (2 : ℝ) ^ (-(2 - α)) by
      rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le],
    ← rpow_mul_one_div_rpow (k := 2) (p := α) hz_pos, Real.rpow_two]
  exact (by field_simp [show (2 - α : ℝ) ≠ 0 by linarith] : _ = _).ge

/-- Simplified shell lower bound on `(1 / (2 |z|), 1 / |z|]` for $z \ne 0$, $0 \le \alpha \le 1$. -/
theorem one_div_sixteen_mul_rpow_le_setIntegral_Ioc_half_inv_abs {z α : ℝ} (hz : z ≠ 0)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : (1 / 16 : ℝ) * |z| ^ α ≤
      ∫ x in Ioc (1 / (2 * |z|)) (1 / |z|), (1 - Real.cos (z * x)) / x ^ (1 + α) := by
  have h2pow : (2 : ℝ) ^ (-(2 - α)) ≤ 1 / 2 := by
    simpa [Real.rpow_neg_one, one_div] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -(2 - α) ≤ -1)
  exact (mul_le_mul_of_nonneg_right ((by norm_num : (1 / 16 : ℝ) = (1 / 2) / 8).le.trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)))
    (Real.rpow_nonneg (abs_nonneg z) _)).trans
    (setIntegral_Ioc_half_inv_abs_one_sub_cos_div_rpow_ge hz (by linarith))

/-- Exact small-jump quadratic-plus-linear integral on `(0, 1 / |z|]` ($z \ne 0$, $\alpha < 1$). -/
theorem setIntegral_Ioc_zero_inv_abs_quad_add_lin_div_rpow {z α : ℝ} (hz : z ≠ 0) (hα : α < 1) :
    ∫ x in Ioc (0 : ℝ) (1 / |z|), ((z * x) ^ 2 / 2 + |z * x|) / x ^ (1 + α) =
      (1 / (2 * (2 - α)) + 1 / (1 - α)) * |z| ^ α := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz; have hinv : 0 < 1 / |z| := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun x : ℝ ↦ (|z| ^ 2 / 2) * x ^ (1 - α) + |z| * x ^ (-α)) (fun x hx ↦ by
        dsimp only; rw [← sq_div_rpow_add_one hx.1, ← div_rpow_add_one hx.1, mul_pow, ← sq_abs z,
          abs_mul, abs_of_pos hx.1]; ring),
    integral_add (integrableOn_Ioc_zero_const_mul_rpow (p := 1 - α) hinv.le (by linarith))
      (integrableOn_Ioc_zero_const_mul_rpow (p := -α) hinv.le (by linarith)),
    integral_const_mul, integral_const_mul, setIntegral_Ioc_zero_rpow (by linarith) hinv.le,
    setIntegral_Ioc_zero_rpow (by linarith) hinv.le, show 1 - α + 1 = 2 - α by ring,
    show -α + 1 = 1 - α by ring,
    show (1 / |z|) ^ (2 - α) = |z| ^ α / |z| ^ 2 from eq_div_of_mul_eq (by positivity)
      (by simpa [Real.rpow_two, mul_comm] using rpow_mul_one_div_rpow (k := 2) (p := α) hz_pos),
    show (1 / |z|) ^ (1 - α) = |z| ^ α / |z| from eq_div_of_mul_eq hz_pos.ne'
      (by simpa [Real.rpow_one, mul_comm] using rpow_mul_one_div_rpow (k := 1) (p := α) hz_pos)]
  field_simp [hz_pos.ne', show (2 - α : ℝ) ≠ 0 by linarith, show (1 - α : ℝ) ≠ 0 by linarith]

/-- Combined upper bound on `(0, 1]` for $|z| \ge 1$, $c \ge 1$, and $0 < \alpha < 1$. -/
theorem one_add_setIntegral_quad_add_lin_add_two_mul_le {z c α : ℝ} (hz : 1 ≤ |z|) (hc : 1 ≤ c)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    1 + c * (∫ x in Ioc (0 : ℝ) (1 / |z|), ((z * x) ^ 2 / 2 + |z * x|) / x ^ (1 + α)) +
        2 * c * (∫ x in Ioc (1 / |z|) 1, 1 / x ^ (1 + α)) ≤
      c * (2 / α + 1 / (1 - α) + 1 / 2) * |z| ^ α := by
  rw [setIntegral_Ioc_zero_inv_abs_quad_add_lin_div_rpow (abs_pos.mp (zero_lt_one.trans_le hz)) hα₁,
    setIntegral_Ioc_inv_abs_one_div_rpow hz hα₀,
    show 1 + c * ((1 / (2 * (2 - α)) + 1 / (1 - α)) * |z| ^ α) + 2 * c * ((|z| ^ α - 1) / α) =
      (1 - 2 * c / α) + c * (2 / α + 1 / (1 - α) + 1 / (2 * (2 - α))) * |z| ^ α by ring]
  have hhalf : 1 / (2 * (2 - α)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le two_pos (by linarith)
  have h1le : (1 : ℝ) ≤ 2 * c / α := by rw [one_le_div hα₀]; linarith
  nlinarith [mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg (abs_nonneg z) α)]

end Real

namespace ProbabilityTheory

section DensityBounds

variable {ρ : ℝ → ℝ}

private lemma integrableOn_mul_of_integrableOn_density {g : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x)
    (hg : IntegrableOn g (Ioi (0 : ℝ)) (subordinatorDensityMeasure ρ)) :
    IntegrableOn (fun x : ℝ ↦ ρ x * g x) (Ioc (0 : ℝ) 1) volume := by
  rw [IntegrableOn, restrict_Ioi_subordinatorDensityMeasure, subordinatorDensityMeasure_def,
    integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (ρ x)) (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hg
  exact hg.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                     rw [ENNReal.toReal_ofReal (hρ_nn x hx), mul_comm])

/-- Upper bound on `‖1 + ψ(z)‖` for $\rho(x) \le c / x^{1+\alpha}$ on `(0, 1]`. -/
theorem norm_one_add_subordinatorCharExponent_le_of_density_le {c α z : ℝ}
    (hρ_meas : Measurable ρ) (hc : 1 ≤ c) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x)
    (hρ_le : ∀ x ∈ Ioc (0 : ℝ) 1, ρ x ≤ c / x ^ (1 + α)) (hz : 1 ≤ |z|) :
    ‖1 + subordinatorCharExponent (subordinatorDensityMeasure ρ) z‖ ≤
      c * (2 / α + 1 / (1 - α) + 1 / 2) * |z| ^ α := by
  have hQ := isSubordinatorLevyMeasure_subordinatorDensityMeasure hρ_meas
    (zero_le_one.trans hc) hα₁ hρ_le
  have hz_pos : 0 < |z| := zero_lt_one.trans_le hz; have hinv_pos : 0 < 1 / |z| := by positivity
  have hinv_le : 1 / |z| ≤ 1 := (div_le_one hz_pos).mpr hz
  have hint := integrableOn_mul_of_integrableOn_density hρ_meas hρ_nn
    (hQ.integrableOn_one_sub_exp z).norm
  have htri : ‖1 + subordinatorCharExponent (subordinatorDensityMeasure ρ) z‖ ≤
      1 + (∫ x in Ioc (0 : ℝ) (1 / |z|), ρ x * ‖1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖) +
        ∫ x in Ioc (1 / |z|) 1, ρ x * ‖1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖ := by
    rw [add_assoc, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hinv_le))
      (hint.mono_set (Ioc_subset_Ioc_left hinv_pos.le)), Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le]
    refine (norm_add_le (1 : ℂ) _).trans ?_
    rw [norm_one, subordinatorCharExponent_def, integral_subordinatorDensityMeasure hρ_meas hρ_nn]
    gcongr
    exact (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioc
      fun x hx ↦ by rw [norm_smul, Real.norm_of_nonneg (hρ_nn x hx)])
  have hsmall : ∫ x in Ioc (0 : ℝ) (1 / |z|),
        ρ x * ‖1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖ ≤ c * (|z| ^ α / (1 - α)) := by
    refine (setIntegral_mono_on (hint.mono_set (Ioc_subset_Ioc_right hinv_le))
      (integrableOn_Ioc_zero_const_mul_rpow (c := c * |z|) (p := -α) hinv_pos.le (by linarith))
      measurableSet_Ioc fun x hx ↦ (mul_le_mul (hρ_le x ⟨hx.1, hx.2.trans hinv_le⟩)
        (by simpa [neg_neg, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
            using norm_one_sub_exp_neg_mul_le_mul (w := -(Complex.I * (z : ℂ))) (by simp) hx.1.le)
        (norm_nonneg _) (div_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg hx.1.le _))).trans_eq
        (by rw [← div_rpow_add_one hx.1]; ring)).trans_eq ?_
    rw [integral_const_mul, Real.setIntegral_Ioc_zero_rpow (by linarith) hinv_pos.le,
      show -α + 1 = 1 - α by ring, ← mul_div_assoc, mul_assoc,
      show |z| * (1 / |z|) ^ (1 - α) = |z| ^ α by
        simpa [Real.rpow_one] using rpow_mul_one_div_rpow (k := 1) (p := α) hz_pos, mul_div_assoc]
  have hlarge : ∫ x in Ioc (1 / |z|) 1,
        ρ x * ‖1 - Complex.exp (Complex.I * (z : ℂ) * (x : ℂ))‖ ≤ 2 * c * ((|z| ^ α - 1) / α) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (2 * c) * x ^ (-(1 + α))) (Ioc (1 / |z|) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_le).mp
        (intervalIntegral.intervalIntegrable_rpow
          (Or.inr (notMem_uIcc_of_lt hinv_pos (hinv_pos.trans_le hinv_le))))).const_mul (2 * c)
    rw [← Real.setIntegral_Ioc_inv_abs_one_div_rpow hz hα₀, ← integral_const_mul]
    refine setIntegral_mono_on (hint.mono_set (Ioc_subset_Ioc_left hinv_pos.le))
      (h1.congr_fun (fun x hx ↦ by
        dsimp only; rw [one_div, Real.rpow_neg (hinv_pos.trans hx.1).le]) measurableSet_Ioc)
      measurableSet_Ioc fun x hx ↦ (mul_le_mul (hρ_le x ⟨hinv_pos.trans hx.1, hx.2⟩)
        (by
          simpa [neg_neg] using norm_one_sub_exp_neg_mul_le_two (w := -(Complex.I * (z : ℂ)))
            (by simp) (hinv_pos.trans hx.1).le)
        (norm_nonneg _) (div_nonneg (zero_le_one.trans hc)
          (Real.rpow_nonneg (hinv_pos.trans hx.1).le _))).trans_eq (by ring)
  have h1le : (1 : ℝ) ≤ 2 * c / α := by rw [one_le_div hα₀]; linarith
  nlinarith [htri, hsmall, hlarge, h1le, Real.rpow_nonneg (abs_nonneg z) α,
    show 1 + c * (|z| ^ α / (1 - α)) + 2 * c * ((|z| ^ α - 1) / α) =
      (1 - 2 * c / α) + c * (2 / α + 1 / (1 - α)) * |z| ^ α by ring]

private lemma re_subordinatorCharExponent_ge_on_subinterval {κ α a b : ℝ} (z : ℝ)
    (hQ : IsSubordinatorLevyMeasure (subordinatorDensityMeasure ρ))
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x)
    (hα₂ : α < 2) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hρ_ge : ∀ x ∈ Ioc a b, κ / x ^ (1 + α) ≤ ρ x) :
    κ * ∫ x in Ioc a b, (1 - Real.cos (z * x)) / x ^ (1 + α) ≤
      (subordinatorCharExponent (subordinatorDensityMeasure ρ) z).re := by
  have hint :=
    integrableOn_mul_of_integrableOn_density hρ_meas hρ_nn (hQ.integrableOn_one_sub_cos z)
  rw [re_subordinatorCharExponent hQ z, integral_subordinatorDensityMeasure hρ_meas hρ_nn,
    ← integral_const_mul]
  exact (setIntegral_mono_on ((Real.integrableOn_Ioc_one_sub_cos_div_rpow ha hab hα₂).const_mul κ)
    (hint.mono_set (Ioc_subset_Ioc ha hb1)) measurableSet_Ioc fun x hx ↦
    (show κ * ((1 - Real.cos (z * x)) / x ^ (1 + α)) =
        (κ / x ^ (1 + α)) * (1 - Real.cos (z * x)) by ring).le.trans
      (mul_le_mul_of_nonneg_right (hρ_ge x hx) (sub_nonneg.mpr (Real.cos_le_one _)))).trans
    (setIntegral_mono_set hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact mul_nonneg (hρ_nn x hx) (sub_nonneg.mpr (Real.cos_le_one _)))
      (.of_forall (Ioc_subset_Ioc ha hb1)))

/-- Lower bound on `Re ψ(z)` when $\rho(x) \ge \kappa / x^{1+\alpha}$ on $(0, 1 / |z|]$. -/
theorem re_subordinatorCharExponent_ge_of_density_ge {κ α z : ℝ}
    (hQ : IsSubordinatorLevyMeasure (subordinatorDensityMeasure ρ)) (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hκ : 0 ≤ κ) (hα₀ : 0 ≤ α) (hα₂ : α < 2)
    (hz : 1 ≤ |z|) (hρ_ge : ∀ x ∈ Ioc (0 : ℝ) (1 / |z|), κ / x ^ (1 + α) ≤ ρ x) :
    (κ / 8) * |z| ^ α ≤ (subordinatorCharExponent (subordinatorDensityMeasure ρ) z).re := by
  have hz_pos : 0 < |z| := zero_lt_one.trans_le hz
  linarith [re_subordinatorCharExponent_ge_on_subinterval z hQ hρ_meas hρ_nn hα₂ le_rfl
      (by positivity) ((div_le_one hz_pos).mpr hz) hρ_ge, mul_le_mul_of_nonneg_left
      (Real.one_div_eight_mul_rpow_le_setIntegral_Ioc_zero_inv_abs (abs_pos.mp hz_pos) hα₀ hα₂) hκ]

/-- Shell lower bound on `Re ψ(z)` when $\rho \ge \kappa / x^{1+\alpha}$ on $(1/(2|z|), 1/|z|]$. -/
theorem re_subordinatorCharExponent_ge_of_density_ge_on_half {κ α z : ℝ}
    (hQ : IsSubordinatorLevyMeasure (subordinatorDensityMeasure ρ)) (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hκ : 0 ≤ κ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hz : 1 ≤ |z|) (hρ_ge : ∀ x ∈ Ioc (1 / (2 * |z|)) (1 / |z|), κ / x ^ (1 + α) ≤ ρ x) :
    (κ / 16) * |z| ^ α ≤ (subordinatorCharExponent (subordinatorDensityMeasure ρ) z).re := by
  have hz_pos : 0 < |z| := zero_lt_one.trans_le hz
  linarith [re_subordinatorCharExponent_ge_on_subinterval z hQ hρ_meas hρ_nn (by linarith)
      (by positivity) (one_div_le_one_div_of_le hz_pos (by linarith)) ((div_le_one hz_pos).mpr hz)
      hρ_ge, mul_le_mul_of_nonneg_left
      (Real.one_div_sixteen_mul_rpow_le_setIntegral_Ioc_half_inv_abs (abs_pos.mp hz_pos) hα₀ hα₁)
      hκ]

end DensityBounds

/-! ### Part 3: Independent superposition of càdlàg subordinators and PRM realization -/

section ProductProcesses

variable {Ω Ω' Ω₁ Ω₂ E E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E] [MeasurableSpace E₁]
  [MeasurableSpace E₂] {P : Measure Ω} {P' : Measure Ω'} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

/-- Pulling back a càdlàg Lévy process along a measure-preserving map yields a Lévy process. -/
theorem IsLevyProcess.comp_measurePreserving [NormedAddCommGroup E] [OpensMeasurableSpace E]
    [MeasurableSub₂ E] {X : ℝ → Ω' → E} {f : Ω → Ω'} [IsProbabilityMeasure P]
    (h : IsLevyProcess P' X) (hf : MeasurePreserving f P P') :
    IsLevyProcess P (fun t ω ↦ X t (f ω)) := by
  refine isLevyProcess_iff.mpr ⟨isLevyProcessInProb_iff.mpr ⟨inferInstance,
    fun t ht ↦ (h.measurable_eval ht).comp hf.measurable,
    ae_of_all _ fun ω ↦ h.zero_apply (f ω), ?_, ?_, ?_⟩,
    fun ω ↦ h.isCadlag (f ω), fun ω ↦ h.zero_apply (f ω)⟩
  · intro n t ht; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
    have hm (i : Fin n) : Measurable (fun ω' ↦ X (t i.succ : ℝ) ω' - X (t i.castSucc : ℝ) ω') :=
      (h.measurable_eval (t i.succ).val_nonneg).sub (h.measurable_eval (t i.castSucc).val_nonneg)
    have hmi : MeasurableSet (⋂ i ∈ S,
        (fun ω' ↦ X (t i.succ : ℝ) ω' - X (t i.castSucc : ℝ) ω') ⁻¹' s i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ hm i (hs i hi)
    rw [show (⋂ i ∈ S, (fun ω ↦ X (t i.succ : ℝ) (f ω) - X (t i.castSucc : ℝ) (f ω)) ⁻¹' s i) =
        f ⁻¹' (⋂ i ∈ S, (fun ω' ↦ X (t i.succ : ℝ) ω' - X (t i.castSucc : ℝ) ω') ⁻¹' s i) by
          ext; simp,
      hf.measure_preimage hmi.nullMeasurableSet,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h.hasIndepIncrements n t ht)) S hs]
    exact Finset.prod_congr rfl fun i hi ↦
      (hf.measure_preimage (hm i (hs i hi)).nullMeasurableSet).symm
  · intro s t hs hst
    have hm := (h.measurable_eval (hs.trans hst)).sub (h.measurable_eval hs)
    rw [show (fun ω ↦ X t (f ω) - X s (f ω)) = (X t - X s) ∘ f from rfl,
      ← Measure.map_map hm hf.measurable, hf.map_eq,
      show Measure.map (X t - X s) P' = Measure.map (X (t - s)) P' from h.map_sub_eq hs hst,
      ← hf.map_eq, Measure.map_map (h.measurable_eval (sub_nonneg.mpr hst)) hf.measurable]; rfl
  · intro t ht ε hε; refine (h.tendsto_measure_norm_sub_gt ht hε).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    exact (hf.measure_preimage (measurableSet_lt measurable_const (continuous_norm.measurable.comp
      ((h.measurable_eval hs).sub (h.measurable_eval ht)))).nullMeasurableSet).symm

/-- Pulling back a càdlàg subordinator along a measure-preserving map yields a subordinator. -/
theorem IsSubordinator.comp_measurePreserving {X : ℝ → Ω' → ℝ} {f : Ω → Ω'} [IsProbabilityMeasure P]
    (h : IsSubordinator P' X) (hf : MeasurePreserving f P P') :
    IsSubordinator P (fun t ω ↦ X t (f ω)) :=
  isSubordinator_iff.mpr ⟨h.isLevyProcess.comp_measurePreserving hf, fun ω ↦ h.monotoneOn (f ω)⟩

/-- Pulling back a zero-drift subordinator along a measure-preserving map preserves its law. -/
theorem HasZeroDriftSubordinatorLaw.comp_measurePreserving {X : ℝ → Ω' → ℝ} {Q : Measure ℝ}
    {f : Ω → Ω'} [IsProbabilityMeasure P] (h : HasZeroDriftSubordinatorLaw P' X Q)
    (hf : MeasurePreserving f P P') : HasZeroDriftSubordinatorLaw P (fun t ω ↦ X t (f ω)) Q :=
  hasZeroDriftSubordinatorLaw_iff.mpr ⟨h.1.comp_measurePreserving hf, h.2.1, fun t ht lam hlam ↦ by
    rw [← integral_map hf.measurable.aemeasurable (f := fun ω' ↦ Real.exp (-lam * X t ω'))
      (by have := h.1.isLevyProcess.measurable_eval ht; fun_prop), hf.map_eq, h.2.2 ht hlam]⟩

/-- Lifting a subordinator `X₁` onto `(Ω₁ × Ω₂, P₁.prod P₂)` via the first coordinate. -/
theorem isSubordinator_prod_fst [IsProbabilityMeasure P₂] {X₁ : ℝ → Ω₁ → ℝ}
    (h₁ : IsSubordinator P₁ X₁) : IsSubordinator (P₁.prod P₂) (fun t p ↦ X₁ t p.1) :=
  have := h₁.isLevyProcess.isProbabilityMeasure
  h₁.comp_measurePreserving MeasureTheory.measurePreserving_fst

/-- Lifting a subordinator `X₂` onto `(Ω₁ × Ω₂, P₁.prod P₂)` via the second coordinate. -/
theorem isSubordinator_prod_snd [IsProbabilityMeasure P₁] {X₂ : ℝ → Ω₂ → ℝ}
    (h₂ : IsSubordinator P₂ X₂) : IsSubordinator (P₁.prod P₂) (fun t p ↦ X₂ t p.2) :=
  have := h₂.isLevyProcess.isProbabilityMeasure
  h₂.comp_measurePreserving MeasureTheory.measurePreserving_snd

/-- Process-level independence on `(Ω₁ × Ω₂, P₁.prod P₂)` of two lifted processes. -/
theorem indepFun_prod_fst_snd_process [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : ℝ → Ω₁ → E₁} {X₂ : ℝ → Ω₂ → E₂} (h₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X₁ t))
    (h₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X₂ t)) :
    IndepFun (fun (p : Ω₁ × Ω₂) (t : ℝ≥0) ↦ X₁ (t : ℝ) p.1)
      (fun (p : Ω₁ × Ω₂) (t : ℝ≥0) ↦ X₂ (t : ℝ) p.2) (P₁.prod P₂) :=
  indepFun_prod (Measurable.of_eval fun t ↦ h₁ t.val_nonneg)
      (Measurable.of_eval fun t ↦ h₂ t.val_nonneg)

/-- Pairwise marginal independence on `(Ω₁ × Ω₂, P₁.prod P₂)` for any two times $s, t \ge 0$. -/
theorem indepFun_prod_eval [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {X₁ : ℝ → Ω₁ → E₁}
    {X₂ : ℝ → Ω₂ → E₂} (h₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X₁ t))
    (h₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X₂ t)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ X₁ s p.1) (fun p : Ω₁ × Ω₂ ↦ X₂ t p.2) (P₁.prod P₂) :=
  indepFun_prod (h₁ hs) (h₂ ht)

private lemma iIndepFun_prod_pair [IsProbabilityMeasure P₂] {n : ℕ}
    {Y₁ : Fin n → Ω₁ → E} {Y₂ : Fin n → Ω₂ → E} (hY₁m : ∀ i, Measurable (Y₁ i))
    (hY₂m : ∀ i, Measurable (Y₂ i)) (hY₁ : iIndepFun Y₁ P₁) (hY₂ : iIndepFun Y₂ P₂) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (Y₁ i p.1, Y₂ i p.2)) (P₁.prod P₂) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let g (i : Fin n) (x : E) : ℝ≥0∞ := (P₂.map (Y₂ i)) (Prod.mk x ⁻¹' if i ∈ S then s i else univ)
  have hm (i : Fin n) : Measurable (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) :=
    ((hY₁m i).comp measurable_fst).prodMk ((hY₂m i).comp measurable_snd)
  have hgm (i : Fin n) : Measurable (g i) :=
    measurable_measure_prodMk_left (by by_cases hi : i ∈ S <;> simp [hi, hs])
  have hg_eq {i} (hi : i ∈ S) (x : E) : g i x = P₂ ((Y₂ i) ⁻¹' (Prod.mk x ⁻¹' s i)) := by
    simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      Measure.map_apply (hY₂m i) (measurable_prodMk_left (hs i hi))]
  have hmi : MeasurableSet (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hm i (hs i hi)
  rw [Measure.prod_apply hmi, show (fun ω₁ ↦ P₂ (Prod.mk ω₁ ⁻¹'
      ⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) ⁻¹' s i)) =
      fun ω₁ ↦ ∏ i ∈ S, g i (Y₁ i ω₁) from funext fun ω₁ ↦ by
    rw [show Prod.mk ω₁ ⁻¹' (⋂ i ∈ S, (fun p : Ω₁ × Ω₂ ↦ (Y₁ i p.1, Y₂ i p.2)) ⁻¹' s i) =
        ⋂ i ∈ S, (Y₂ i) ⁻¹' (Prod.mk (Y₁ i ω₁) ⁻¹' s i) by ext; simp,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY₂) S
        (fun i hi ↦ measurable_prodMk_left (hs i hi))]
    exact Finset.prod_congr rfl fun i hi ↦ (hg_eq hi _).symm,
    lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω₁ ↦ g i (Y₁ i ω₁))
      (hY₁.comp g hgm) (fun i ↦ (hgm i).comp (hY₁m i))]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Measure.prod_apply (hm i (hs i hi))]; exact lintegral_congr fun ω₁ ↦ hg_eq hi (Y₁ i ω₁)

/-- The pointwise sum of two independent càdlàg Lévy processes on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem isLevyProcess_prod_add [NormedAddCommGroup E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] {X₁ : ℝ → Ω₁ → E} {X₂ : ℝ → Ω₂ → E} (h₁ : IsLevyProcess P₁ X₁)
    (h₂ : IsLevyProcess P₂ X₂) : IsLevyProcess (P₁.prod P₂) (fun t p ↦ X₁ t p.1 + X₂ t p.2) := by
  have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
  refine isLevyProcess_iff.mpr ⟨isLevyProcessInProb_iff.mpr ⟨inferInstance,
    fun t ht ↦ ((h₁.measurable_eval ht).comp measurable_fst).add
      ((h₂.measurable_eval ht).comp measurable_snd),
    ae_of_all _ fun p ↦ by simp [h₁.zero_apply p.1, h₂.zero_apply p.2], ?_, ?_, ?_⟩,
    fun p ↦ (h₁.isCadlag p.1).add (h₂.isCadlag p.2),
    fun p ↦ by simp [h₁.zero_apply p.1, h₂.zero_apply p.2]⟩
  · intro n t ht
    convert (iIndepFun_prod_pair
      (fun i ↦ (h₁.measurable_eval (t i.succ).val_nonneg).sub (h₁.measurable_eval
          (t i.castSucc).val_nonneg))
      (fun i ↦ (h₂.measurable_eval (t i.succ).val_nonneg).sub (h₂.measurable_eval
          (t i.castSucc).val_nonneg))
      (h₁.hasIndepIncrements n t ht) (h₂.hasIndepIncrements n t ht)).comp
      (fun (_ : Fin n) (q : E × E) ↦ q.1 + q.2) (fun _ ↦ measurable_add) using 2 with i
    ext; exact add_sub_add_comm _ _ _ _
  · intro s t hs hst
    have hm₁ := (h₁.measurable_eval (hs.trans hst)).sub (h₁.measurable_eval hs)
    have hm₂ := (h₂.measurable_eval (hs.trans hst)).sub (h₂.measurable_eval hs)
    have ht₁ := h₁.measurable_eval (sub_nonneg.mpr hst)
    have ht₂ := h₂.measurable_eval (sub_nonneg.mpr hst)
    rw [show (fun p : Ω₁ × Ω₂ ↦ X₁ t p.1 + X₂ t p.2 - (X₁ s p.1 + X₂ s p.2)) =
        (fun q : E × E ↦ q.1 + q.2) ∘ Prod.map (X₁ t - X₁ s) (X₂ t - X₂ s) from
          funext fun _ ↦ add_sub_add_comm _ _ _ _,
      ← Measure.map_map measurable_add (hm₁.prodMap hm₂), ← Measure.map_prod_map P₁ P₂ hm₁ hm₂,
      show Measure.map (X₁ t - X₁ s) P₁ = Measure.map (X₁ (t - s)) P₁ from h₁.map_sub_eq hs hst,
      show Measure.map (X₂ t - X₂ s) P₂ = Measure.map (X₂ (t - s)) P₂ from h₂.map_sub_eq hs hst,
      Measure.map_prod_map P₁ P₂ ht₁ ht₂, Measure.map_map measurable_add (ht₁.prodMap ht₂)]; rfl
  · intro t ht ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        simpa only [add_zero] using (h₁.tendsto_measure_norm_sub_gt ht (half_pos hε)).add
          (h₂.tendsto_measure_norm_sub_gt ht (half_pos hε))) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    have hsub : {p : Ω₁ × Ω₂ | ε < ‖X₁ s p.1 + X₂ s p.2 - (X₁ t p.1 + X₂ t p.2)‖} ⊆
        (Prod.fst ⁻¹' {ω₁ | ε / 2 < ‖X₁ s ω₁ - X₁ t ω₁‖}) ∪
          (Prod.snd ⁻¹' {ω₂ | ε / 2 < ‖X₂ s ω₂ - X₂ t ω₂‖}) := fun p (hp : ε < _) ↦ by
      have htri : ‖X₁ s p.1 + X₂ s p.2 - (X₁ t p.1 + X₂ t p.2)‖ ≤
          ‖X₁ s p.1 - X₁ t p.1‖ + ‖X₂ s p.2 - X₂ t p.2‖ := by
        simpa only [add_sub_add_comm] using norm_add_le (X₁ s p.1 - X₁ t p.1) (X₂ s p.2 - X₂ t p.2)
      by_contra hnot
      simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_lt] at hnot; linarith
    have hms₁ : MeasurableSet {ω₁ : Ω₁ | ε / 2 < ‖X₁ s ω₁ - X₁ t ω₁‖} := measurableSet_lt
      measurable_const (continuous_norm.measurable.comp
        ((h₁.measurable_eval hs).sub (h₁.measurable_eval ht)))
    have hms₂ : MeasurableSet {ω₂ : Ω₂ | ε / 2 < ‖X₂ s ω₂ - X₂ t ω₂‖} := measurableSet_lt
      measurable_const (continuous_norm.measurable.comp
        ((h₂.measurable_eval hs).sub (h₂.measurable_eval ht)))
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by
      rw [MeasureTheory.measurePreserving_fst.measure_preimage hms₁.nullMeasurableSet,
        MeasureTheory.measurePreserving_snd.measure_preimage hms₂.nullMeasurableSet])

/-- The pointwise sum of two independent càdlàg subordinators on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem isSubordinator_prod_add {X₁ : ℝ → Ω₁ → ℝ} {X₂ : ℝ → Ω₂ → ℝ} (h₁ : IsSubordinator P₁ X₁)
    (h₂ : IsSubordinator P₂ X₂) : IsSubordinator (P₁.prod P₂) (fun t p ↦ X₁ t p.1 + X₂ t p.2) :=
  isSubordinator_iff.mpr ⟨isLevyProcess_prod_add h₁.isLevyProcess h₂.isLevyProcess,
    fun p ↦ (h₁.monotoneOn p.1).add (h₂.monotoneOn p.2)⟩

/-- Zero-drift subordinator law of the independent sum on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem hasZeroDriftSubordinatorLaw_prod_add {X₁ : ℝ → Ω₁ → ℝ} {X₂ : ℝ → Ω₂ → ℝ}
    {Q₁ Q₂ : Measure ℝ} (h₁ : HasZeroDriftSubordinatorLaw P₁ X₁ Q₁)
    (h₂ : HasZeroDriftSubordinatorLaw P₂ X₂ Q₂) :
    HasZeroDriftSubordinatorLaw (P₁.prod P₂) (fun t p ↦ X₁ t p.1 + X₂ t p.2) (Q₁ + Q₂) := by
  have := h₁.1.isLevyProcess.isProbabilityMeasure; have := h₂.1.isLevyProcess.isProbabilityMeasure
  refine hasZeroDriftSubordinatorLaw_iff.mpr ⟨isSubordinator_prod_add h₁.1 h₂.1, h₁.2.1.add h₂.2.1,
    fun t ht lam hlam ↦ ?_⟩
  rw [show (fun p : Ω₁ × Ω₂ ↦ Real.exp (-lam * (X₁ t p.1 + X₂ t p.2))) =
        fun p ↦ Real.exp (-lam * X₁ t p.1) * Real.exp (-lam * X₂ t p.2) from
      funext fun _ ↦ by rw [mul_add, Real.exp_add],
    MeasureTheory.integral_prod_mul (f := fun ω₁ ↦ Real.exp (-lam * X₁ t ω₁))
      (g := fun ω₂ ↦ Real.exp (-lam * X₂ t ω₂)), h₁.2.2 ht hlam, h₂.2.2 ht hlam, ← Real.exp_add,
    Measure.restrict_add, integral_add_measure (integrableOn_one_sub_exp_neg_mul_real h₁.2.1 hlam)
      (integrableOn_one_sub_exp_neg_mul_real h₂.2.1 hlam)]; congr 1; ring

end ProductProcesses

/-- Explicit PRM realization of two independent càdlàg zero-drift subordinators $X^1, X^2$ with
Lévy measures $Q_1, Q_2$ and sum $X = X^1 + X^2$ having Lévy measure $Q_1 + Q_2$. -/
theorem exists_independent_prmSubordinator_sum {Q₁ Q₂ : Measure ℝ} [SigmaFinite Q₁]
    [SigmaFinite Q₂] (hQ₁ : IsSubordinatorLevyMeasure Q₁) (hQ₂ : IsSubordinatorLevyMeasure Q₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₁ X₂ : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasZeroDriftSubordinatorLaw P X₁ Q₁ ∧
      HasZeroDriftSubordinatorLaw P X₂ Q₂ ∧
      IndepFun (fun (ω : Ω) (t : ℝ≥0) ↦ X₁ (t : ℝ) ω)
        (fun (ω : Ω) (t : ℝ≥0) ↦ X₂ (t : ℝ) ω) P ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → IndepFun (X₁ s) (X₂ t) P) ∧
      HasZeroDriftSubordinatorLaw P (fun t ω ↦ X₁ t ω + X₂ t ω) (Q₁ + Q₂) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z : ℝ, ∫ ω, Complex.exp (Complex.I * (z : ℂ) * (X₁ t ω : ℂ)) ∂P =
        Complex.exp (-(t : ℂ) * subordinatorCharExponent Q₁ z)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z : ℝ, ∫ ω, Complex.exp (Complex.I * (z : ℂ) * (X₂ t ω : ℂ)) ∂P =
        Complex.exp (-(t : ℂ) * subordinatorCharExponent Q₂ z)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z : ℝ,
        ∫ ω, Complex.exp (Complex.I * (z : ℂ) * ((X₁ t ω + X₂ t ω : ℝ) : ℂ)) ∂P =
          Complex.exp (-(t : ℂ) * subordinatorCharExponent (Q₁ + Q₂) z)) := by
  let P₁ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₁).poissonLaw
  let P₂ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₂).poissonLaw
  have hL₁ := hasZeroDriftSubordinatorLaw_prmSubordinator hQ₁
  have hL₂ := hasZeroDriftSubordinatorLaw_prmSubordinator hQ₂
  have hL₁' := hL₁.comp_measurePreserving (P := P₁.prod P₂) MeasureTheory.measurePreserving_fst
  have hL₂' := hL₂.comp_measurePreserving (P := P₁.prod P₂) MeasureTheory.measurePreserving_snd
  have hLsum := hasZeroDriftSubordinatorLaw_prod_add hL₁ hL₂
  exact ⟨_, inferInstance, P₁.prod P₂, fun t p ↦ prmSubordinator Q₁ t p.1,
    fun t p ↦ prmSubordinator Q₂ t p.2, inferInstance, hL₁', hL₂',
    indepFun_prod_fst_snd_process (fun _ ht ↦ hL₁.1.isLevyProcess.measurable_eval ht)
      (fun _ ht ↦ hL₂.1.isLevyProcess.measurable_eval ht),
    fun _ _ hs ht ↦ indepFun_prod_eval (fun _ hr ↦ hL₁.1.isLevyProcess.measurable_eval hr)
      (fun _ hr ↦ hL₂.1.isLevyProcess.measurable_eval hr) hs ht, hLsum,
    fun _ ht z ↦ hL₁'.charFun_eq ht z, fun _ ht z ↦ hL₂'.charFun_eq ht z,
    fun _ ht z ↦ hLsum.charFun_eq ht z⟩

end ProbabilityTheory
