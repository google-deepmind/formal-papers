module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Sector.Bounds

/-!
# Sectorial Decay and Hankel Contour Representations of Mittag-Leffler Functions

Develops the Hankel contour integral representations and uniform sectorial decay bounds for the
two-parameter Mittag-Leffler function $E_{\alpha, \beta}(z)$, building directly on
`PaperLib.Analysis.SpecialFunctions.MittagLeffler`.

Working in log-polar coordinates $w = u + \mathrm{i}\theta$ ($\zeta = \mathrm{e}^w$,
$\mathrm{d}\zeta = \mathrm{e}^w\,\mathrm{d}w$), the classical Hankel contour
$H(a, \varphi)$ ($\mathrm{e}^a > 0$, $\pi / 2 < \varphi < \pi$) transforms into the lower ray
$u - \mathrm{i}\varphi$ ($u : \infty \to a$), the vertical segment $a + \mathrm{i}\theta$
($\theta : -\varphi \to \varphi$), and the upper ray $u + \mathrm{i}\varphi$ ($u : a \to \infty$).
Since $w \mapsto \exp(\exp(w) + (1 - s) w)$ is entire on $\mathbb{C}$, Cauchy's rectangle theorem
deforms the contour directly onto the horizontal lines $\mathrm{Im}(w) = \pm \pi$, yielding
Hankel's reciprocal Gamma representation via Euler's reflection formula and analytic continuation.
Summing the Mittag-Leffler series inside the unit disc, continuing analytically across the
star-shaped exterior region $\{z \in \mathbb{C} : \|z\| < 1 \text{ or } \alpha \varphi <
|\arg z|\}$, and applying a uniform angular separation lower bound on $\exp(\alpha w) - z$ yields
the $O((1 + \|z\|)^{-1})$ sectorial decay for $0 < \alpha < 2$ and $\beta \in \mathbb{C}$, together
with its real negative-axis specializations and explicit witnesses.

## Main declarations

- `Complex.mittagLeffler_sub_inv_Gamma`, `Real.mittagLeffler_sub_inv_Gamma`: subtracted
  parameter-shift identities
  $E_{\alpha, \beta}(z) - \Gamma(\beta)^{-1} = z E_{\alpha, \alpha + \beta}(z)$.
- `Real.integrableOn_sub_rpow_Ioo`, `Real.integral_sub_rpow_Ioo`: open-interval integrability and
  evaluation $\int_{(0, t)} (t - s)^{\alpha - 1}\,\mathrm{d}s = t^\alpha / \alpha$.
- `Complex.hankelLogPolarIntegral`, `Complex.hankelLogPolarIntegral_def`: log-polar Hankel contour
  integral operator.
- `Complex.inv_Gamma_eq_hankelLogPolarIntegral`: Hankel's reciprocal Gamma contour integral on all
  of $\mathbb{C}$.
- `Complex.mittagLeffler_eq_hankelLogPolarIntegral`: Hankel contour integral representation of
  $E_{\alpha, \beta}(z)$ on the exterior sectorial region.
- `Complex.exists_norm_mittagLeffler_le_div_one_add_norm`: uniform sectorial decay
  $\|E_{\alpha, \beta}(z)\| \le C / (1 + \|z\|)$ for $0 < \alpha < 2$, $\beta \in \mathbb{C}$, and
  $r \le |\arg z|$ with $\pi \alpha / 2 < r < \min(\pi, \pi \alpha)$.
- `Real.exists_abs_mittagLeffler_neg_le_div_one_add`,
  `Real.exists_abs_mittagLeffler_add_one_neg_le_div_one_add`: uniform negative-axis decay bounds
  $|E_{\alpha, \beta}(-\xi)| \le C / (1 + \xi)$ and
  $|E_{\alpha, \alpha + 1}(-\xi)| \le C / (1 + \xi)$ for $\xi \ge 0$ and $0 < \alpha < 2$.
- `Real.abs_mittagLeffler_one_one_neg_le`, `Real.abs_mittagLeffler_one_two_neg_le`,
  `Real.not_exists_abs_mittagLeffler_two_one_neg_le_div_one_add`: explicit $\alpha = 1$ witnesses
  and sharpness of the upper threshold $\alpha < 2$.

## References

* Anjali Jaiswal, D. Bahuguna, *Study of fractional evolution equations involving Hilfer
  fractional derivative of order $1<\gamma<2$ and type $0 \leq \delta \leq 1$*, arXiv:1907.11470
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Subtracted Parameter-Shift Identity -/

/-- Subtracted parameter-shift recurrence
$E_{\alpha, \beta}(z) - \Gamma(\beta)^{-1} = z E_{\alpha, \alpha + \beta}(z)$ for
$\mathrm{Re}(\alpha) > 0$. -/
theorem mittagLeffler_sub_inv_Gamma {α : ℂ} (hα : 0 < α.re) (β z : ℂ) :
    mittagLeffler α β z - (Complex.Gamma β)⁻¹ = z * mittagLeffler α (α + β) z :=
  (mul_mittagLeffler_add_left hα β z).symm

end Complex

namespace Real

/-! ### Real Subtracted Shift Identity and Open-Interval Power-Kernel Integrals -/

/-- Real subtracted parameter-shift recurrence
$E_{\alpha, \beta}(x) - \Gamma(\beta)^{-1} = x E_{\alpha, \alpha + \beta}(x)$ for $\alpha > 0$. -/
theorem mittagLeffler_sub_inv_Gamma {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    mittagLeffler α β x - (Real.Gamma β)⁻¹ = x * mittagLeffler α (α + β) x :=
  (mul_mittagLeffler_add_left hα β x).symm

/-- Integrability of the fractional power kernel $s \mapsto (t - s)^{\alpha - 1}$ on $(0, t)$ for
every $\alpha > 0$ and $t \in \mathbb{R}$. -/
theorem integrableOn_sub_rpow_Ioo {α : ℝ} (hα : 0 < α) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Set.Ioo 0 t) := by
  by_cases ht : 0 ≤ t
  · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1)) volume 0 t := by
      simpa [sub_zero, sub_self] using (h0.comp_sub_left t).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp h1
  · rw [Set.Ioo_eq_empty (by linarith)]
    exact integrableOn_empty

/-- Evaluation of the open-interval fractional power kernel integral
$\int_{(0, t)} (t - s)^{\alpha - 1}\,\mathrm{d}s = t^\alpha / \alpha$ for $\alpha > 0$ and
$t \ge 0$. -/
theorem integral_sub_rpow_Ioo {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    ∫ s in Set.Ioo 0 t, (t - s) ^ (α - 1) = t ^ α / α := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) t, sub_zero, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

end Real

namespace Complex

/-! ### Log-Polar Hankel Contour Integral and Reciprocal Gamma Representation -/

/-- Log-polar Hankel contour integral operator along the three-piece contour
$H(a, \varphi)$ in the $w$-plane ($\zeta = \mathrm{e}^w$): lower ray $u - \mathrm{i}\varphi$
($u : \infty \to a$), vertical segment $a + \mathrm{i}\theta$ ($\theta : -\varphi \to \varphi$),
and upper ray $u + \mathrm{i}\varphi$ ($u : a \to \infty$). -/
noncomputable def hankelLogPolarIntegral (a φ : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ u in Set.Ioi a, F (u + φ * I)) - (∫ u in Set.Ioi a, F (u - φ * I)) +
    I * ∫ θ in -φ..φ, F (a + θ * I)

/-- Definitional unfolding of `Complex.hankelLogPolarIntegral`. -/
lemma hankelLogPolarIntegral_def (a φ : ℝ) (F : ℂ → ℂ) :
    hankelLogPolarIntegral a φ F =
      (∫ u in Set.Ioi a, F (u + φ * I)) - (∫ u in Set.Ioi a, F (u - φ * I)) +
        I * ∫ θ in -φ..φ, F (a + θ * I) := rfl

private lemma re_exp_add_mul_I (u θ : ℝ) :
    (Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re = Real.exp u * Real.cos θ := by
  rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

private lemma norm_exp_exp_add_mul (c : ℂ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * I) + c * ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (Real.exp u * Real.cos θ + c.re * u - c.im * θ) := by
  rw [Complex.norm_exp, Complex.add_re, re_exp_add_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring_nf

private lemma tendsto_mul_exp_add_mul_atBot {κ : ℝ} (hκ : κ < 0) (M : ℝ) :
    Tendsto (fun u : ℝ ↦ κ * Real.exp u + M * u) atTop atBot := by
  have hzero : Tendsto (fun u : ℝ ↦ M * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hfac : Tendsto (fun u : ℝ ↦ κ + M * (u / Real.exp u)) atTop (𝓝 κ) := by
    simpa using tendsto_const_nhds.add hzero
  refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun u ↦ ?_
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hexp]

private lemma integrableOn_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) := by
  have hdom : ∀ᶠ u : ℝ in atTop, Real.exp (κ * Real.exp u + M * u) ≤ Real.exp (-u) := by
    filter_upwards [(tendsto_mul_exp_add_mul_atBot hκ (M + 1)).eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a R
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + M * u)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hR u (le_trans (le_max_right a R) (le_of_lt hu))
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a R)).symm]
  exact h1.union h2

private lemma integrableOn_mul_exp_superexp_Ioi {κ : ℝ} (hκ : κ < 0) (M C a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (|u| + C) * Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) := by
  have hsum : IntegrableOn (fun u : ℝ ↦
      Real.exp (κ * Real.exp u + (M + 1) * u) + Real.exp (κ * Real.exp u + (M - 1) * u) +
        |C| * Real.exp (κ * Real.exp u + M * u)) (Set.Ioi a) :=
    ((integrableOn_exp_superexp_Ioi hκ (M + 1) a).add
      (integrableOn_exp_superexp_Ioi hκ (M - 1) a)).add
      ((integrableOn_exp_superexp_Ioi hκ M a).const_mul |C|)
  refine hsum.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle : |(|u| + C)| ≤ Real.exp u + Real.exp (-u) + |C| := by
    have h1 : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
    have h2 : -u ≤ Real.exp (-u) := le_trans (by linarith) (Real.add_one_le_exp (-u))
    have h3 : |u| ≤ Real.exp u + Real.exp (-u) := by
      rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
    exact (abs_add_le |u| C).trans (by rw [abs_abs]; linarith)
  calc |(|u| + C)| * Real.exp (κ * Real.exp u + M * u)
      ≤ (Real.exp u + Real.exp (-u) + |C|) * Real.exp (κ * Real.exp u + M * u) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = _ := by
        rw [add_mul, add_mul, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring

private lemma cos_neg_of_Ioo_pi_div_two_pi {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) :
    Real.cos φ < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)

private lemma integrableOn_hankelGamma_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + c * ((u : ℂ) + (σ : ℂ) * I)))
      (Set.Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := cos_neg_of_Ioo_pi_div_two_pi hφ₁ hφ₂
  have hdom := (integrableOn_exp_superexp_Ioi hκ c.re a).const_mul (Real.exp (-c.im * σ))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_exp_exp_add_mul, hcos, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private lemma integrableOn_hankelGamma_neg_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c * ((u : ℂ) - (φ : ℂ) * I)))
      (Set.Ioi a) := by
  have h := integrableOn_hankelGamma_ray hφ₁ hφ₂ a c (-φ) (Or.inr rfl)
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [sub_eq_add_neg]

private lemma hasDerivAt_hankelKernel (w s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.exp w + (1 - z) * w))
      (-w * Complex.exp (Complex.exp w + (1 - s) * w)) s := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp w + (1 - z) * w) (-w) s := by
    have h1 := (((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).mul_const w).const_add
      (Complex.exp w)
    exact h1.congr_deriv (by ring)
  simpa [mul_comm] using hd.cexp

private lemma norm_one_sub_le_of_mem_ball {s s₀ : ℂ} (hs : s ∈ Metric.ball s₀ 1) :
    ‖1 - s‖ ≤ 2 + ‖s₀‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have htri : ‖1 - s‖ ≤ 1 + ‖s - s₀‖ + ‖s₀‖ := by
    calc ‖1 - s‖ = ‖(1 : ℂ) + -(s - s₀) + -s₀‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) + -(s - s₀)‖ + ‖-s₀‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖-(s - s₀)‖ + ‖-s₀‖ := by linarith [norm_add_le (1 : ℂ) (-(s - s₀))]
      _ = 1 + ‖s - s₀‖ + ‖s₀‖ := by simp [norm_sub_rev]
  linarith

private lemma differentiable_hankelGamma_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    Differentiable ℂ fun s : ℂ ↦ ∫ u in Set.Ioi a,
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + (1 - s) * ((u : ℂ) + (σ : ℂ) * I)) := by
  intro s₀
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := cos_neg_of_Ioo_pi_div_two_pi hφ₁ hφ₂
  let M : ℝ := 2 + ‖s₀‖
  let K : ℝ := Real.exp (M * |σ|)
  let bound : ℝ → ℝ := fun u ↦ K * ((|u| + |σ|) *
    (Real.exp (Real.cos φ * Real.exp u + M * u) + Real.exp (Real.cos φ * Real.exp u + (-M) * u)))
  have hbound_int : IntegrableOn bound (Set.Ioi a) := by
    have h12 : IntegrableOn (fun u ↦ K * ((|u| + |σ|) * Real.exp (Real.cos φ * Real.exp u + M * u) +
        (|u| + |σ|) * Real.exp (Real.cos φ * Real.exp u + (-M) * u))) (Set.Ioi a) :=
      ((integrableOn_mul_exp_superexp_Ioi hκ M |σ| a).add
        (integrableOn_mul_exp_superexp_Ioi hκ (-M) |σ| a)).const_mul K
    exact IntegrableOn.congr_fun h12 (fun u _ ↦ by dsimp only [bound]; ring) measurableSet_Ioi
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u ↦ Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
      (1 - s) * ((u : ℂ) + (σ : ℂ) * I)))
    (F' := fun s u ↦ -((u : ℂ) + (σ : ℂ) * I) *
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + (1 - s) * ((u : ℂ) + (σ : ℂ) * I)))
    (bound := bound) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (integrableOn_hankelGamma_ray hφ₁ hφ₂ a (1 - s₀) σ hσ)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s hs
      have hsM : ‖1 - s‖ ≤ M := norm_one_sub_le_of_mem_ball hs
      have hw : ‖-((u : ℂ) + (σ : ℂ) * I)‖ ≤ |u| + |σ| := by
        rw [norm_neg]
        calc ‖(u : ℂ) + (σ : ℂ) * I‖ ≤ ‖(u : ℂ)‖ + ‖(σ : ℂ) * I‖ := norm_add_le _ _
          _ = |u| + |σ| := by simp
      have hre_le : (1 - s).re * u ≤ max (M * u) ((-M) * u) := by
        have h1 : |(1 - s).re| ≤ M := (Complex.abs_re_le_norm (1 - s)).trans hsM
        rcases le_total 0 u with hu | hu
        · exact le_trans (mul_le_mul_of_nonneg_right (le_of_abs_le h1) hu) (le_max_left _ _)
        · exact le_trans (mul_le_mul_of_nonpos_right (neg_le_of_abs_le h1) hu) (le_max_right _ _)
      have him_le : -((1 - s).im * σ) ≤ M * |σ| := by
        have h1 : |(1 - s).im| ≤ M := (Complex.abs_im_le_norm (1 - s)).trans hsM
        calc -((1 - s).im * σ) ≤ |(1 - s).im * σ| := neg_le_abs _
          _ = |(1 - s).im| * |σ| := abs_mul _ _
          _ ≤ M * |σ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg σ)
      have hF_le : ‖Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
            (1 - s) * ((u : ℂ) + (σ : ℂ) * I))‖ ≤
          K * (Real.exp (Real.cos φ * Real.exp u + M * u) +
            Real.exp (Real.cos φ * Real.exp u + (-M) * u)) := by
        rw [norm_exp_exp_add_mul, hcos]
        have hexp_le : Real.exp (Real.exp u * Real.cos φ + (1 - s).re * u - (1 - s).im * σ) ≤
            K * Real.exp (Real.cos φ * Real.exp u + max (M * u) ((-M) * u)) := by
          dsimp only [K]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hmax_le : Real.exp (Real.cos φ * Real.exp u + max (M * u) ((-M) * u)) ≤
            Real.exp (Real.cos φ * Real.exp u + M * u) +
              Real.exp (Real.cos φ * Real.exp u + (-M) * u) := by
          rcases le_total (M * u) ((-M) * u) with h | h
          · rw [max_eq_right h]; linarith [Real.exp_pos (Real.cos φ * Real.exp u + M * u)]
          · rw [max_eq_left h]; linarith [Real.exp_pos (Real.cos φ * Real.exp u + (-M) * u)]
        exact hexp_le.trans (mul_le_mul_of_nonneg_left hmax_le (Real.exp_pos _).le)
      dsimp only [bound]
      rw [norm_mul]
      calc ‖-((u : ℂ) + (σ : ℂ) * I)‖ * _
          ≤ (|u| + |σ|) * (K * (Real.exp (Real.cos φ * Real.exp u + M * u) +
              Real.exp (Real.cos φ * Real.exp u + (-M) * u))) :=
            mul_le_mul hw hF_le (norm_nonneg _) (by positivity)
        _ = _ := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
      exact hasDerivAt_hankelKernel ((u : ℂ) + (σ : ℂ) * I) s)
  exact hdiff.2.differentiableAt

private lemma differentiable_hankelGamma_arc {φ : ℝ} (hφ : 0 ≤ φ) (a : ℝ) :
    Differentiable ℂ fun s : ℂ ↦ ∫ θ in -φ..φ,
      Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) + (1 - s) * ((a : ℂ) + (θ : ℂ) * I)) := by
  have hle : -φ ≤ φ := by linarith
  have hfun : (fun s : ℂ ↦ ∫ θ in -φ..φ,
      Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) + (1 - s) * ((a : ℂ) + (θ : ℂ) * I))) =
      fun s : ℂ ↦ ∫ θ in Set.Ioc (-φ) φ,
        Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) + (1 - s) * ((a : ℂ) + (θ : ℂ) * I)) := by
    ext s; exact intervalIntegral.integral_of_le hle
  rw [hfun]
  intro s₀
  let M : ℝ := 2 + ‖s₀‖
  let B : ℝ := (|a| + φ) * Real.exp (Real.exp a + M * (|a| + φ))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc (-φ) φ))
    (F := fun s θ ↦ Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) +
      (1 - s) * ((a : ℂ) + (θ : ℂ) * I)))
    (F' := fun s θ ↦ -((a : ℂ) + (θ : ℂ) * I) *
      Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) + (1 - s) * ((a : ℂ) + (θ : ℂ) * I)))
    (bound := fun _ ↦ B) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ s hs
      have hθ_abs : |θ| ≤ φ := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have hsM : ‖1 - s‖ ≤ M := norm_one_sub_le_of_mem_ball hs
      have hw : ‖-((a : ℂ) + (θ : ℂ) * I)‖ ≤ |a| + φ := by
        rw [norm_neg]
        calc ‖(a : ℂ) + (θ : ℂ) * I‖ ≤ ‖(a : ℂ)‖ + ‖(θ : ℂ) * I‖ := norm_add_le _ _
          _ = |a| + |θ| := by simp
          _ ≤ |a| + φ := by linarith
      have hF : ‖Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * I) +
            (1 - s) * ((a : ℂ) + (θ : ℂ) * I))‖ ≤ Real.exp (Real.exp a + M * (|a| + φ)) := by
        rw [norm_exp_exp_add_mul]
        have hcos : Real.exp a * Real.cos θ ≤ Real.exp a :=
          mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)
        have hre : (1 - s).re * a ≤ M * |a| := by
          calc (1 - s).re * a ≤ |(1 - s).re * a| := le_abs_self _
            _ = |(1 - s).re| * |a| := abs_mul _ _
            _ ≤ M * |a| := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hsM)
                (abs_nonneg a)
        have him : -((1 - s).im * θ) ≤ M * φ := by
          calc -((1 - s).im * θ) ≤ |(1 - s).im * θ| := neg_le_abs _
            _ = |(1 - s).im| * |θ| := abs_mul _ _
            _ ≤ M * φ := mul_le_mul ((Complex.abs_im_le_norm _).trans hsM) hθ_abs
                (abs_nonneg θ) (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)
      dsimp only [B]; rw [norm_mul]
      exact mul_le_mul hw hF (norm_nonneg _) (by positivity))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _ s _
      exact hasDerivAt_hankelKernel ((a : ℂ) + (θ : ℂ) * I) s)
  exact hdiff.2.differentiableAt

private lemma hankelGamma_shift {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (a a' : ℝ) (s : ℂ) :
    hankelLogPolarIntegral a φ (fun w ↦ Complex.exp (Complex.exp w + (1 - s) * w)) =
      hankelLogPolarIntegral a' φ (fun w ↦ Complex.exp (Complex.exp w + (1 - s) * w)) := by
  let F : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 - s) * w)
  have hF_diff : Differentiable ℂ F := fun _ ↦ by dsimp only [F]; fun_prop
  have hmid : (∫ u in a'..a, F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) -
      (∫ u in a'..a, F ((u : ℂ) + (φ : ℂ) * I)) +
      I * (∫ y in -φ..φ, F ((a : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in -φ..φ, F ((a' : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F ⟨a', -φ⟩ ⟨a, φ⟩ hF_diff.differentiableOn
  have hneg_eq : (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
      fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I) := by
    ext u; simp [sub_eq_add_neg]
  have hray_pos : (∫ u in Set.Ioi a', F ((u : ℂ) + (φ : ℂ) * I)) =
      (∫ u in a'..a, F ((u : ℂ) + (φ : ℂ) * I)) +
        (∫ u in Set.Ioi a, F ((u : ℂ) + (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_hankelGamma_ray hφ₁ hφ₂ a' (1 - s) φ (Or.inl rfl))
      (integrableOn_hankelGamma_ray hφ₁ hφ₂ a (1 - s) φ (Or.inl rfl))).symm
  have hray_neg : (∫ u in Set.Ioi a', F ((u : ℂ) - (φ : ℂ) * I)) =
      (∫ u in a'..a, F ((u : ℂ) - (φ : ℂ) * I)) +
        (∫ u in Set.Ioi a, F ((u : ℂ) - (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi
      (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ a' (1 - s))
      (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ a (1 - s))).symm
  rw [hneg_eq] at hmid
  rw [hankelLogPolarIntegral_def, hankelLogPolarIntegral_def, hray_pos, hray_neg]
  linear_combination hmid

private lemma hankelGamma_pi_ray_sub_eq (a' b s : ℝ) :
    (∫ u in a'..b, Complex.exp (Complex.exp ((u : ℂ) + (π : ℂ) * I) +
        (1 - (s : ℂ)) * ((u : ℂ) + (π : ℂ) * I))) -
      (∫ u in a'..b, Complex.exp (Complex.exp ((u : ℂ) + ((-π : ℝ) : ℂ) * I) +
        (1 - (s : ℂ)) * ((u : ℂ) + ((-π : ℝ) : ℂ) * I))) =
    2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
      ((∫ r in Real.exp a'..Real.exp b, Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) := by
  let F : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 - (s : ℂ)) * w)
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hdiff_pi : ∀ u : ℝ,
      F ((u : ℂ) + (π : ℂ) * I) - F ((u : ℂ) + ((-π : ℝ) : ℂ) * I) =
        2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
          ((Real.exp (-Real.exp u) * (Real.exp u) ^ (-s) * Real.exp u : ℝ) : ℂ) := by
    intro u
    have hexp_pos : Complex.exp ((u : ℂ) + (π : ℂ) * I) = -((Real.exp u : ℝ) : ℂ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
    have hexp_neg : Complex.exp ((u : ℂ) + ((-π : ℝ) : ℂ) * I) = -((Real.exp u : ℝ) : ℂ) := by
      rw [Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
        inv_neg, inv_one, Complex.ofReal_exp]; ring
    have hrpow : ((Real.exp (-Real.exp u) * (Real.exp u) ^ (-s) * Real.exp u : ℝ) : ℂ) =
        Complex.exp (-((Real.exp u : ℝ) : ℂ) + (1 - (s : ℂ)) * (u : ℂ)) := by
      have hr1 : (Real.exp u) ^ (-s) = Real.exp (-s * u) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]; ring_nf
      rw [hr1, ← Real.exp_add, ← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hpi_neg : Complex.exp (-((π : ℂ) * I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hsin : Complex.exp ((1 - (s : ℂ)) * ((π : ℂ) * I)) -
        Complex.exp ((1 - (s : ℂ)) * (((-π : ℝ) : ℂ) * I)) =
        2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) := by
      have h1 : (1 - (s : ℂ)) * ((π : ℂ) * I) = (π : ℂ) * I + -(((π : ℂ) * (s : ℂ)) * I) := by ring
      have h2 : (1 - (s : ℂ)) * (((-π : ℝ) : ℂ) * I) =
          -((π : ℂ) * I) + ((π : ℂ) * (s : ℂ)) * I := by push_cast; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, hpi_neg, Complex.sin]
      ring_nf; rw [Complex.I_sq]; ring
    have hsplit : ∀ z : ℂ,
        Complex.exp (-((Real.exp u : ℝ) : ℂ) + (1 - (s : ℂ)) * ((u : ℂ) + z)) =
          Complex.exp (-((Real.exp u : ℝ) : ℂ) + (1 - (s : ℂ)) * (u : ℂ)) *
            Complex.exp ((1 - (s : ℂ)) * z) := fun z ↦ by
      rw [← Complex.exp_add]; congr 1; ring
    dsimp only [F]
    rw [hexp_pos, hexp_neg, hsplit, hsplit, ← mul_sub, hsin, hrpow, mul_comm]
  have h1 : IntervalIntegrable (fun u : ℝ ↦ F ((u : ℂ) + (π : ℂ) * I)) volume a' b :=
    (hF_cont.comp (by fun_prop)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ ↦ F ((u : ℂ) + ((-π : ℝ) : ℂ) * I)) volume a' b :=
    (hF_cont.comp (by fun_prop)).intervalIntegrable _ _
  change (∫ u in a'..b, F ((u : ℂ) + (π : ℂ) * I)) -
      (∫ u in a'..b, F ((u : ℂ) + ((-π : ℝ) : ℂ) * I)) = _
  rw [← intervalIntegral.integral_sub h1 h2]
  have hcongr : (∫ u in a'..b, (F ((u : ℂ) + (π : ℂ) * I) -
      F ((u : ℂ) + ((-π : ℝ) : ℂ) * I))) =
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ u in a'..b, Real.exp (-Real.exp u) * (Real.exp u) ^ (-s) * Real.exp u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ hdiff_pi u
  rw [hcongr]; congr 2
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.exp) (f' := Real.exp) (g := fun r : ℝ ↦ Real.exp (-r) * r ^ (-s))
    (a := a') (b := b)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
    (by
      refine ContinuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn ?_
      rintro r ⟨u, _, rfl⟩
      exact (Real.continuousAt_rpow_const (Real.exp u) (-s)
        (Or.inl (Real.exp_pos u).ne')).continuousWithinAt)
  simpa [Function.comp_apply] using hcov

private lemma hankelGamma_collapse_real {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a' : ℝ) {s : ℝ} (hs₁ : s < 1) :
    hankelLogPolarIntegral a' φ (fun w ↦ Complex.exp (Complex.exp w + (1 - (s : ℂ)) * w)) =
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ r in Set.Ioi (Real.exp a'), Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) +
      I * ∫ y in -π..π,
        Complex.exp (Complex.exp ((a' : ℂ) + (y : ℂ) * I) +
          (1 - (s : ℂ)) * ((a' : ℂ) + (y : ℂ) * I)) := by
  let F : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 - (s : ℂ)) * w)
  have hF_diff : Differentiable ℂ F := fun _ ↦ by dsimp only [F]; fun_prop
  have hF_cont : Continuous F := hF_diff.continuous
  have hsub_int : ∀ b : ℝ,
      (∫ u in a'..b, F ((u : ℂ) + (π : ℂ) * I)) -
        (∫ u in a'..b, F ((u : ℂ) + ((-π : ℝ) : ℂ) * I)) =
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ r in Real.exp a'..Real.exp b, Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) :=
    fun b ↦ hankelGamma_pi_ray_sub_eq a' b s
  have htrunc : ∀ b : ℝ,
      (∫ u in a'..b, F ((u : ℂ) + (φ : ℂ) * I)) - (∫ u in a'..b, F ((u : ℂ) - (φ : ℂ) * I)) +
        I * (∫ y in -φ..φ, F ((a' : ℂ) + (y : ℂ) * I)) =
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ r in Real.exp a'..Real.exp b, Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) +
      I * (∫ y in -π..π, F ((a' : ℂ) + (y : ℂ) * I)) -
      I * ((∫ y in -π..-φ, F ((b : ℂ) + (y : ℂ) * I)) +
        (∫ y in φ..π, F ((b : ℂ) + (y : ℂ) * I))) := by
    intro b
    have hup := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F ⟨a', φ⟩ ⟨b, π⟩ hF_diff.differentiableOn
    have hlo := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F ⟨a', -π⟩ ⟨b, -φ⟩ hF_diff.differentiableOn
    simp only [smul_eq_mul] at hup hlo
    have hneg_eq : (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
        fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I) := by ext u; simp [sub_eq_add_neg]
    rw [hneg_eq] at hlo
    have harc_int : ∀ c d : ℝ, IntervalIntegrable (fun y : ℝ ↦ F ((a' : ℂ) + (y : ℂ) * I))
        volume c d := fun c d ↦ (hF_cont.comp (by fun_prop)).intervalIntegrable _ _
    have harc_split : (∫ y in -π..-φ, F ((a' : ℂ) + (y : ℂ) * I)) +
        (∫ y in -φ..φ, F ((a' : ℂ) + (y : ℂ) * I)) +
        (∫ y in φ..π, F ((a' : ℂ) + (y : ℂ) * I)) =
        ∫ y in -π..π, F ((a' : ℂ) + (y : ℂ) * I) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (harc_int _ _) (harc_int _ _),
        intervalIntegral.integral_add_adjacent_intervals (harc_int _ _) (harc_int _ _)]
    linear_combination hup + hlo + hsub_int b + I * harc_split
  have hL : Tendsto (fun b : ℝ ↦
      (∫ u in a'..b, F ((u : ℂ) + (φ : ℂ) * I)) - (∫ u in a'..b, F ((u : ℂ) - (φ : ℂ) * I)) +
        I * (∫ y in -φ..φ, F ((a' : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (hankelLogPolarIntegral a' φ F)) := by
    rw [hankelLogPolarIntegral_def]
    have hneg_eq : (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
        fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I) := by ext u; simp [sub_eq_add_neg]
    have hi_neg : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I)) (Set.Ioi a') := by
      have hi := integrableOn_hankelGamma_ray hφ₁ hφ₂ a' (1 - (s : ℂ)) (-φ) (Or.inr rfl)
      change IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) (Set.Ioi a') at hi
      rwa [hneg_eq] at hi
    exact ((intervalIntegral_tendsto_integral_Ioi a'
      (integrableOn_hankelGamma_ray hφ₁ hφ₂ a' (1 - (s : ℂ)) φ (Or.inl rfl)) tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi a' hi_neg tendsto_id)).add tendsto_const_nhds
  have hG_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ (-s)) (Set.Ioi (Real.exp a')) := by
    have hgam := Real.GammaIntegral_convergent (s := 1 - s) (by linarith)
    have heq : (fun r : ℝ ↦ Real.exp (-r) * r ^ ((1 - s) - 1)) =
        fun r : ℝ ↦ Real.exp (-r) * r ^ (-s) := by ext r; congr 2; ring
    rw [heq] at hgam
    exact hgam.mono_set (Set.Ioi_subset_Ioi (Real.exp_pos a').le)
  have hG_lim : Tendsto (fun b : ℝ ↦
      ((∫ r in Real.exp a'..Real.exp b, Real.exp (-r) * r ^ (-s) : ℝ) : ℂ))
      atTop (𝓝 ((∫ r in Set.Ioi (Real.exp a'), Real.exp (-r) * r ^ (-s) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Ioi (Real.exp a') hG_int Real.tendsto_exp_atTop)
  have hedge_zero : ∀ c d : ℝ, c ≤ d → (∀ y ∈ Set.Icc c d, Real.cos y ≤ Real.cos φ) →
      Tendsto (fun b : ℝ ↦ ∫ y in c..d, F ((b : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro c d hcd hcos_le
    have hlim_exp : Tendsto (fun b : ℝ ↦
        (d - c) * Real.exp (Real.cos φ * Real.exp b + (1 - s) * b)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := d - c)).mul
        (Real.tendsto_exp_atBot.comp
          (tendsto_mul_exp_add_mul_atBot (cos_neg_of_Ioo_pi_div_two_pi hφ₁ hφ₂) (1 - s)))
    refine squeeze_zero_norm (fun b ↦ ?_) hlim_exp
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
      (C := Real.exp (Real.cos φ * Real.exp b + (1 - s) * b))
      (f := fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * I)) (fun y hy ↦ ?_)
    · rwa [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm] at hbd
    · rw [Set.uIoc_of_le hcd] at hy
      dsimp only [F]; rw [norm_exp_exp_add_mul]
      have hre1 : (1 - (s : ℂ)).re = 1 - s := by simp
      have him1 : (1 - (s : ℂ)).im = 0 := by simp
      rw [hre1, him1, zero_mul, sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos b, hcos_le y ⟨hy.1.le, hy.2⟩])
  have htail_hi := hedge_zero φ π hφ₂.le fun y hy ↦
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hy.2 hy.1
  have htail_lo := hedge_zero (-π) (-φ) (by linarith) fun y hy ↦ by
    rw [← Real.cos_neg y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [hy.1])
      (by linarith [hy.2])
  have hR : Tendsto (fun b : ℝ ↦
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ r in Real.exp a'..Real.exp b, Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) +
      I * (∫ y in -π..π, F ((a' : ℂ) + (y : ℂ) * I)) -
      I * ((∫ y in -π..-φ, F ((b : ℂ) + (y : ℂ) * I)) +
        (∫ y in φ..π, F ((b : ℂ) + (y : ℂ) * I))))
      atTop (𝓝 (2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ r in Set.Ioi (Real.exp a'), Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) +
      I * (∫ y in -π..π, F ((a' : ℂ) + (y : ℂ) * I)))) := by
    simpa using ((tendsto_const_nhds.mul hG_lim).add tendsto_const_nhds).sub
      (tendsto_const_nhds.mul (htail_lo.add htail_hi))
  exact tendsto_nhds_unique (hL.congr htrunc) hR

private lemma hankelGamma_eq_of_real_Ioo {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    hankelLogPolarIntegral a φ (fun w ↦ Complex.exp (Complex.exp w + (1 - (s : ℂ)) * w)) =
      2 * (π : ℂ) * I * (Complex.Gamma (s : ℂ))⁻¹ := by
  let F : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 - (s : ℂ)) * w)
  have hcircle_zero : Tendsto (fun a' : ℝ ↦ ∫ y in -π..π, F ((a' : ℂ) + (y : ℂ) * I))
      atBot (𝓝 0) := by
    have hlim : Tendsto (fun a' : ℝ ↦ (2 * π) * Real.exp (Real.exp a' + (1 - s) * a'))
        atBot (𝓝 0) := by
      have hbot : Tendsto (fun a' : ℝ ↦ Real.exp a' + (1 - s) * a') atBot atBot :=
        Real.tendsto_exp_atBot.add_atBot (Tendsto.const_mul_atBot (by linarith) tendsto_id)
      simpa using (tendsto_const_nhds (x := 2 * π)).mul (Real.tendsto_exp_atBot.comp hbot)
    refine squeeze_zero_norm (fun a' ↦ ?_) hlim
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
      (C := Real.exp (Real.exp a' + (1 - s) * a'))
      (f := fun y : ℝ ↦ F ((a' : ℂ) + (y : ℂ) * I)) (fun y _ ↦ ?_)
    · have hsub : |π - -π| = 2 * π := by rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
      rwa [hsub, mul_comm] at hbd
    · dsimp only [F]; rw [norm_exp_exp_add_mul]
      have hre1 : (1 - (s : ℂ)).re = 1 - s := by simp
      have him1 : (1 - (s : ℂ)).im = 0 := by simp
      rw [hre1, him1, zero_mul, sub_zero]
      have hcos := mul_le_of_le_one_right (Real.exp_pos a').le (Real.cos_le_one y)
      exact Real.exp_le_exp.mpr (by linarith)
  have hGamma_lim : Tendsto (fun a' : ℝ ↦
      ((∫ r in Set.Ioi (Real.exp a'), Real.exp (-r) * r ^ (-s) : ℝ) : ℂ))
      atBot (𝓝 ((Real.Gamma (1 - s) : ℝ) : ℂ)) := by
    have hgam : IntegrableOn (fun r : ℝ ↦ Real.exp (-r) * r ^ (-s)) (Set.Ioi 0) := by
      have h0 := Real.GammaIntegral_convergent (s := 1 - s) (by linarith)
      have heq : (fun r : ℝ ↦ Real.exp (-r) * r ^ ((1 - s) - 1)) =
          fun r : ℝ ↦ Real.exp (-r) * r ^ (-s) := by ext r; congr 2; ring
      rwa [heq] at h0
    have hge : Real.Gamma (1 - s) = ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * r ^ (-s) := by
      rw [Real.Gamma_eq_integral (by linarith)]; congr 1; ext r; congr 2; ring
    rw [hge]
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hdom : Tendsto (fun a' : ℝ ↦
        ∫ r in Set.Ioi (0 : ℝ), (Set.Ioi (Real.exp a')).indicator
          (fun r : ℝ ↦ Real.exp (-r) * r ^ (-s)) r)
        atBot (𝓝 (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * r ^ (-s))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun r : ℝ ↦ ‖Real.exp (-r) * r ^ (-s)‖)
        (Eventually.of_forall fun _ ↦ hgam.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hgam.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hev : ∀ᶠ a' : ℝ in atBot,
          (Set.Ioi (Real.exp a')).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ (-s)) r =
            Real.exp (-r) * r ^ (-s) := by
        filter_upwards [Real.tendsto_exp_atBot.eventually (gt_mem_nhds hr)] with a' ha'
        exact Set.indicator_of_mem ha' _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    refine hdom.congr fun a' ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (Real.exp_pos a').le)]
  have hRHS_lim : Tendsto (fun a' : ℝ ↦
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) *
        ((∫ r in Set.Ioi (Real.exp a'), Real.exp (-r) * r ^ (-s) : ℝ) : ℂ) +
      I * ∫ y in -π..π, F ((a' : ℂ) + (y : ℂ) * I))
      atBot (𝓝 (2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) * ((Real.Gamma (1 - s) : ℝ) : ℂ))) := by
    simpa using (tendsto_const_nhds.mul hGamma_lim).add (tendsto_const_nhds.mul hcircle_zero)
  have hval : hankelLogPolarIntegral a φ F =
      2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) * ((Real.Gamma (1 - s) : ℝ) : ℂ) :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr fun a' ↦
        (hankelGamma_shift hφ₁ hφ₂ a a' (s : ℂ)).trans (hankelGamma_collapse_real hφ₁ hφ₂ a' hs₁))
      hRHS_lim
  rw [hval]
  have hsin_pos : 0 < Real.sin (π * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs₀
  have hreal : Real.sin (π * s) * Real.Gamma (1 - s) = π * (Real.Gamma s)⁻¹ := by
    have h1 : Real.Gamma s * (Real.sin (π * s) * Real.Gamma (1 - s)) = π := by
      calc Real.Gamma s * (Real.sin (π * s) * Real.Gamma (1 - s))
          = Real.sin (π * s) * (Real.Gamma s * Real.Gamma (1 - s)) := by ring
        _ = Real.sin (π * s) * (π / Real.sin (π * s)) := by rw [Real.Gamma_mul_Gamma_one_sub s]
        _ = π := mul_div_cancel₀ _ hsin_pos.ne'
    field_simp [hG_pos.ne']; linarith
  have hcast : Complex.sin ((π : ℂ) * (s : ℂ)) * ((Real.Gamma (1 - s) : ℝ) : ℂ) =
      (π : ℂ) * (Complex.Gamma (s : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_mul, hreal,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.Gamma_ofReal]
  calc 2 * I * Complex.sin ((π : ℂ) * (s : ℂ)) * ((Real.Gamma (1 - s) : ℝ) : ℂ)
      = 2 * I * (Complex.sin ((π : ℂ) * (s : ℂ)) * ((Real.Gamma (1 - s) : ℝ) : ℂ)) := by ring
    _ = 2 * I * ((π : ℂ) * (Complex.Gamma (s : ℂ))⁻¹) := by rw [hcast]
    _ = 2 * (π : ℂ) * I * (Complex.Gamma (s : ℂ))⁻¹ := by ring

/-- **Hankel's reciprocal Gamma contour integral** in log-polar coordinates: for every $a \in
\mathbb{R}$, $\varphi \in (\pi / 2, \pi)$, and $s \in \mathbb{C}$,
$$\frac{1}{\Gamma(s)} = \frac{1}{2\pi\mathrm{i}} \int_{H(a, \varphi)}
  \exp\!\bigl(\mathrm{e}^w + (1 - s) w\bigr)\,\mathrm{d}w.$$ -/
theorem inv_Gamma_eq_hankelLogPolarIntegral (a : ℝ) {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (s : ℂ) :
    (Complex.Gamma s)⁻¹ = (2 * (π : ℂ) * I)⁻¹ *
      hankelLogPolarIntegral a φ (fun w ↦ Complex.exp (Complex.exp w + (1 - s) * w)) := by
  let f : ℂ → ℂ := fun z ↦ (Complex.Gamma z)⁻¹
  let g : ℂ → ℂ := fun z ↦ (2 * (π : ℂ) * I)⁻¹ *
    hankelLogPolarIntegral a φ (fun w ↦ Complex.exp (Complex.exp w + (1 - z) * w))
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      Complex.differentiable_one_div_Gamma.differentiableOn
  have hg_diff : Differentiable ℂ g := by
    dsimp only [g]
    have h1 := differentiable_hankelGamma_ray hφ₁ hφ₂ a φ (Or.inl rfl)
    have h2 : Differentiable ℂ fun z : ℂ ↦ ∫ u in Set.Ioi a,
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + (1 - z) * ((u : ℂ) - (φ : ℂ) * I)) := by
      simpa [sub_eq_add_neg, neg_mul] using
        differentiable_hankelGamma_ray hφ₁ hφ₂ a (-φ) (Or.inr rfl)
    have h3 := differentiable_hankelGamma_arc (by linarith [Real.pi_pos]) a
    exact ((h1.sub h2).add (h3.const_mul I)).const_mul _
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hg_diff.differentiableOn
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
    have ht_pos : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
    refine ⟨(t : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show t - 1 / 2 = min (δ / 2) (1 / 4) by dsimp only [t]; ring,
        abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro heq
      have := Complex.ofReal_injective (Set.mem_singleton_iff.mp heq)
      dsimp only [t] at this; linarith
    · dsimp only [f, g]
      rw [hankelGamma_eq_of_real_Ioo hφ₁ hφ₂ a (by dsimp only [t]; linarith)
        (by dsimp only [t]; linarith [min_le_right (δ / 2) (1 / 4)])]
      have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  exact congrFun (hf.eq_of_frequently_eq hg hfreq) s

/-! ### Angular Separation Bounds and Exterior Sectorial Domain -/

private lemma cos_sub_le_cos_of_abs_ge_of_abs_le {ψ r γ θ : ℝ}
    (hψr : ψ < r) (hr : r ≤ π) (hγ_lo : r ≤ |γ|) (hγ_hi : |γ| ≤ π) (hθ : |θ| ≤ ψ) :
    Real.cos (γ - θ) ≤ Real.cos (r - ψ) := by
  rw [← Real.cos_abs (γ - θ)]
  rcases le_or_gt |γ - θ| π with hle | hgt
  · refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle ?_
    linarith [abs_sub_abs_le_abs_sub γ θ]
  · have hsum : |γ - θ| ≤ π + ψ := (abs_sub γ θ).trans (add_le_add hγ_hi hθ)
    rw [← Real.cos_two_pi_sub |γ - θ|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma mul_add_le_norm_exp_mul_I_sub {ψ r θ : ℝ} {z : ℂ} (t : ℝ)
    (hψr : ψ < r) (hr : r ≤ π) (hθ : |θ| ≤ ψ) (hz : r ≤ |z.arg|) :
    ((1 - Real.cos (r - ψ)) / 2) * (‖z‖ + t) ≤ ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ := by
  let c : ℝ := (1 - Real.cos (r - ψ)) / 2
  let s : ℂ := -z * Complex.exp (-(θ : ℂ) * I)
  have hnorm_s : ‖s‖ = ‖z‖ := by
    dsimp only [s]
    rw [norm_mul, norm_neg, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ = ‖s + (t : ℂ)‖ := by
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by
      dsimp only [s]
      have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z
          = (t : ℂ) * Complex.exp ((θ : ℂ) * I) -
              z * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by rw [hmul, mul_one]
        _ = _ := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
    rw [hnorm_s]
    have hre_s : s.re = -‖z‖ * Real.cos (z.arg - θ) := by
      dsimp only [s]
      rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
        Real.cos_sub]
      ring
    rw [hre_s, show 2 * c - 1 = -Real.cos (r - ψ) by dsimp only [c]; ring]
    have hcos := cos_sub_le_cos_of_abs_ge_of_abs_le hψr hr hz (Complex.abs_arg_le_pi z) hθ
    nlinarith [norm_nonneg z]
  rw [hnorm_eq, ← hnorm_s]
  exact Complex.mul_norm_add_le_norm_add_ofReal
    (by linarith [Real.cos_le_one (r - ψ)])
    (by linarith [Real.neg_one_le_cos (r - ψ)]) hs_re

private lemma abs_arg_gt_iff_re_lt_cos_mul_norm {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < π) (z : ℂ) :
    ψ < |z.arg| ↔ z.re < Real.cos ψ * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp only [Complex.arg_zero, abs_zero, Complex.zero_re, norm_zero, mul_zero, lt_self_iff_false,
      iff_false, not_lt]
    exact hψ₀.le
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← Complex.norm_mul_cos_arg z, mul_comm (Real.cos ψ),
      mul_lt_mul_iff_right₀ hpos, ← Real.cos_abs z.arg]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
      ⟨hψ₀.le, hψπ.le⟩).symm

private lemma isOpen_abs_arg_gt {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < π) :
    IsOpen {z : ℂ | ψ < |z.arg|} := by
  have heq : {z : ℂ | ψ < |z.arg|} = {z : ℂ | z.re < Real.cos ψ * ‖z‖} :=
    Set.ext (abs_arg_gt_iff_re_lt_cos_mul_norm hψ₀ hψπ)
  rw [heq]
  exact isOpen_lt Complex.continuous_re (continuous_const.mul continuous_norm)

private lemma isOpen_sectorialExterior {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < π) :
    IsOpen {z : ℂ | ‖z‖ < 1 ∨ ψ < |z.arg|} :=
  (isOpen_lt continuous_norm continuous_const).union (isOpen_abs_arg_gt hψ₀ hψπ)

private lemma isPreconnected_sectorialExterior {ψ : ℝ} (hψ₀ : 0 < ψ) (hψπ : ψ < π) :
    IsPreconnected {z : ℂ | ‖z‖ < 1 ∨ ψ < |z.arg|} := by
  have hstar : StarConvex ℝ (0 : ℂ) {z : ℂ | ‖z‖ < 1 ∨ ψ < |z.arg|} := by
    intro z hz a b ha hb hab
    simp only [smul_zero, zero_add, Set.mem_ofPred_eq]
    rcases hz with hball | hsec
    · left
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
      nlinarith [norm_nonneg z]
    · rcases hb.eq_or_lt with rfl | hbpos
      · left; simp
      · right
        rw [abs_arg_gt_iff_re_lt_cos_mul_norm hψ₀ hψπ] at hsec ⊢
        rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
        nlinarith
  exact (hstar.isPathConnected (Or.inl (by simp))).isConnected.isPreconnected

/-! ### Generic Parametric Integral Helpers and Hankel Representation of $E_{\alpha, \beta}$ -/

private lemma norm_exp_alpha_sub_ge {α φ r : ℝ} {z : ℂ}
    (hα : 0 < α) (hαφ_r : α * φ < r) (hr : r ≤ π) (hz : r ≤ |z.arg|)
    {w : ℂ} (hw_re : 0 ≤ w.re) (hw_im : |w.im| ≤ φ) :
    ((1 - Real.cos (r - α * φ)) / 2) * (1 + ‖z‖) ≤ ‖Complex.exp ((α : ℂ) * w) - z‖ := by
  have hexp : Complex.exp ((α : ℂ) * w) =
      ((Real.exp (α * w.re) : ℝ) : ℂ) * Complex.exp (((α * w.im : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hexp]
  have hθ : |α * w.im| ≤ α * φ := by
    rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hw_im hα.le
  have hbd := mul_add_le_norm_exp_mul_I_sub (Real.exp (α * w.re)) hαφ_r hr hθ hz
  have hexp_ge : 1 ≤ Real.exp (α * w.re) := Real.one_le_exp (mul_nonneg hα.le hw_re)
  have hc_nn : 0 ≤ (1 - Real.cos (r - α * φ)) / 2 := by linarith [Real.cos_le_one (r - α * φ)]
  calc ((1 - Real.cos (r - α * φ)) / 2) * (1 + ‖z‖)
      ≤ ((1 - Real.cos (r - α * φ)) / 2) * (‖z‖ + Real.exp (α * w.re)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nn
    _ ≤ _ := hbd

private lemma exists_local_denom_lb {α φ : ℝ} (hα : 0 < α) (hφ₁ : π / 2 < φ)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1 ∨ α * φ < |z₀.arg|) :
    ∃ δ > 0, ∃ m > 0, ∀ z ∈ Metric.ball z₀ δ, ∀ w : ℂ, 0 ≤ w.re → |w.im| ≤ φ →
      m ≤ ‖Complex.exp ((α : ℂ) * w) - z‖ := by
  rcases hz₀ with hball | hsec
  · let δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    refine ⟨δ, hδ, δ, hδ, fun z hz w hw_re _ ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ ‖z₀‖ + δ := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by congr 1; ring
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ δ + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + δ := add_comm _ _
    have hexp_n : ‖Complex.exp ((α : ℂ) * w)‖ = Real.exp (α * w.re) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hrev := norm_sub_norm_le (Complex.exp ((α : ℂ) * w)) z
    have h1 : 1 ≤ Real.exp (α * w.re) := Real.one_le_exp (mul_nonneg hα.le hw_re)
    dsimp only [δ] at hzn ⊢
    linarith [hexp_n ▸ hrev]
  · let r' : ℝ := (α * φ + |z₀.arg|) / 2
    have hψ : 0 < α * φ := mul_pos hα (by linarith [Real.pi_pos])
    have hr'_lo : α * φ < r' := by dsimp only [r']; linarith
    have hr'_hi : r' < |z₀.arg| := by dsimp only [r']; linarith
    have hr'_pi : r' < π := lt_of_lt_of_le hr'_hi (Complex.abs_arg_le_pi z₀)
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.isOpen_iff.mp (isOpen_abs_arg_gt (lt_trans hψ hr'_lo) hr'_pi) z₀ hr'_hi
    have hcos_lt : Real.cos (r' - α * φ) < 1 := by
      have hpos : 0 < r' - α * φ := sub_pos.mpr hr'_lo
      have hlt : r' - α * φ < π := by linarith
      calc Real.cos (r' - α * φ) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
        _ = 1 := Real.cos_zero
    let m : ℝ := (1 - Real.cos (r' - α * φ)) / 2
    have hm : 0 < m := by dsimp only [m]; linarith
    refine ⟨δ, hδ, m, hm, fun z hz w hw_re hw_im ↦ ?_⟩
    have hbd := norm_exp_alpha_sub_ge hα hr'_lo hr'_pi.le (hsub hz).le hw_re hw_im
    exact le_trans (by dsimp only [m]; nlinarith [norm_nonneg z]) hbd

private lemma differentiableOn_integral_div_sub {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α φ : ℝ} (hα : 0 < α) (hφ₁ : π / 2 < φ)
    (hγ_re : ∀ t ∈ s, 0 ≤ (γ t).re) (hγ_im : ∀ t ∈ s, |(γ t).im| ≤ φ) (β : ℂ)
    (hnum_int : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) s) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z))
      {z : ℂ | ‖z‖ < 1 ∨ α * φ < |z.arg|} := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, m, hm, hlb⟩ := exists_local_denom_lb hα hφ₁ hz₀
  let num : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)
  let den : ℝ → ℂ := fun t ↦ Complex.exp ((α : ℂ) * γ t)
  have hnum_cont : Continuous num := by
    dsimp only [num]; fun_prop
  have hden_cont : Continuous den := by
    dsimp only [den]; fun_prop
  have hF_meas : ∀ z ∈ Metric.ball z₀ δ,
      AEStronglyMeasurable (fun t ↦ num t / (den t - z)) (volume.restrict s) := by
    intro z hz
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) hs
    have hne : den t - z ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hm (hlb z hz (γ t) (hγ_re t ht) (hγ_im t ht)))
    exact ((hnum_cont.continuousAt).div
      ((hden_cont.continuousAt).sub continuousAt_const) hne).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (fun t ↦ num t / (den t - z₀) ^ 2) (volume.restrict s) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) hs
    have hne : den t - z₀ ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le hm (hlb z₀ (Metric.mem_ball_self hδ) (γ t) (hγ_re t ht) (hγ_im t ht)))
    exact ((hnum_cont.continuousAt).div
      (((hden_cont.continuousAt).sub continuousAt_const).pow 2)
      (pow_ne_zero 2 hne)).continuousWithinAt
  have hF0_int : IntegrableOn (fun t ↦ num t / (den t - z₀)) s := by
    refine (hnum_int.div_const m).mono' (hF_meas z₀ (Metric.mem_ball_self hδ)) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm
      (hlb z₀ (Metric.mem_ball_self hδ) (γ t) (hγ_re t ht) (hγ_im t ht))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ num t / (den t - z)) (F' := fun z t ↦ num t / (den t - z) ^ 2)
    (bound := fun t ↦ ‖num t‖ / m ^ 2) (Metric.ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hF_meas)
    hF0_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem hs] with t ht z hz
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hm)
        (pow_le_pow_left₀ hm.le (hlb z hz (γ t) (hγ_re t ht) (hγ_im t ht)) 2))
    (hnum_int.div_const (m ^ 2))
    (by
      filter_upwards [ae_restrict_mem hs] with t ht z hz
      have hne : den t - z ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hm (hlb z hz (γ t) (hγ_re t ht) (hγ_im t ht)))
      have hd := (((hasDerivAt_const z (den t)).sub (hasDerivAt_id z)).inv hne).const_mul (num t)
      exact hd.congr_deriv (by simp [div_eq_mul_inv]))
  exact hdiff.2.differentiableAt.differentiableWithinAt

private lemma norm_integral_div_sub_le {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α : ℝ} (β z : ℂ) {m : ℝ} (hm : 0 < m)
    (hlb : ∀ t ∈ s, m ≤ ‖Complex.exp ((α : ℂ) * γ t) - z‖)
    (hnum_int : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) s) :
    ‖∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z)‖ ≤
      (∫ t in s, ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) / m := by
  let num : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)
  let den : ℝ → ℂ := fun t ↦ Complex.exp ((α : ℂ) * γ t)
  have hnum_cont : Continuous num := by dsimp only [num]; fun_prop
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hcont : ContinuousOn (fun t ↦ num t / (den t - z)) s := fun t ht ↦
    ((hnum_cont.continuousAt).div ((hden_cont.continuousAt).sub continuousAt_const)
      (norm_pos_iff.mp (lt_of_lt_of_le hm (hlb t ht)))).continuousWithinAt
  have hint : IntegrableOn (fun t ↦ num t / (den t - z)) s := by
    refine (hnum_int.div_const m).mono' (hcont.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
  calc ‖∫ t in s, num t / (den t - z)‖
      ≤ ∫ t in s, ‖num t / (den t - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in s, ‖num t‖ / m := by
        refine setIntegral_mono_on hint.norm (hnum_int.div_const m) hs fun t ht ↦ ?_
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
    _ = (∫ t in s, ‖num t‖) / m := integral_div _ _

private lemma ml_term_tsum_eq {α : ℝ} (hα : 0 < α) (β z w : ℂ)
    (hw : 0 ≤ w.re) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
        (Complex.exp ((α : ℂ) * w) - z) := by
  let q : ℂ := z * Complex.exp (-((α : ℂ) * w))
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w)).re = -(α * w.re) := by simp [Complex.mul_re]
    rw [hre]
    nlinarith [norm_nonneg z, Real.exp_le_one_iff.mpr (show -(α * w.re) ≤ 0 by nlinarith)]
  have hterm : ∀ n : ℕ,
      z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w) =
        Complex.exp (Complex.exp w + (1 - β) * w) * q ^ n := by
    intro n; dsimp only [q]
    rw [mul_pow, ← exp_natCast_mul]
    have hr : Complex.exp (Complex.exp w + (1 - β) * w) *
        (z ^ n * Complex.exp (n * -((α : ℂ) * w))) =
        z ^ n * (Complex.exp (Complex.exp w + (1 - β) * w) *
          Complex.exp (n * -((α : ℂ) * w))) := by ring
    rw [hr, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have h1q : 1 - q = (Complex.exp ((α : ℂ) * w) - z) * Complex.exp (-((α : ℂ) * w)) := by
    dsimp only [q]; rw [sub_mul, ← Complex.exp_add]; simp
  have hnum : Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) =
      Complex.exp (Complex.exp w + (1 - β) * w) * Complex.exp ((α : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1q, hnum, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_neg]
  ring

private lemma tsum_integral_ml_piece {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α : ℝ} (hα : 0 < α)
    (hγ_re : ∀ t ∈ s, 0 ≤ (γ t).re) (β z : ℂ) (hz : ‖z‖ < 1)
    (hbase : IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)) s) :
    (Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) ∧
    (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z) := by
  let base : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)
  let g : ℕ → ℝ → ℂ := fun n t ↦ z ^ n *
    Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)
  have hterm_norm : ∀ n : ℕ, ∀ t ∈ s,
      ‖Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖ ≤ ‖base t‖ := by
    intro n t ht
    have hfac : Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
        base t * Complex.exp (-((α : ℂ) * n * γ t)) := by
      dsimp only [base]; rw [← Complex.exp_add]; congr 1; ring
    rw [hfac, norm_mul, Complex.norm_exp (-((α : ℂ) * n * γ t))]
    have hre : (-((α : ℂ) * (n : ℂ) * γ t)).re = -(α * (n : ℝ) * (γ t).re) := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg n)) (hγ_re t ht))))
  have hpiece_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) s := by
    intro n
    refine hbase.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    exact hterm_norm n t ht
  have hsum : Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖z‖ ^ n * ∫ t in s, ‖base t‖)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hpiece_int n).norm hbase.norm hs fun t ht ↦ hterm_norm n t ht)
  refine ⟨hsum, ?_⟩
  have hsum_nn : Summable fun n : ℕ ↦ ‖z‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  have hlintegral_sum : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≠ ⊤ := by
    have hle : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, ‖z‖ ^ n) * ∫⁻ t in s, ‖base t‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g]; rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hterm_norm n t ht) (by positivity)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.2.ne) hle
  have htsum := MeasureTheory.integral_tsum (μ := volume.restrict s) (f := g)
    (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)) hlintegral_sum
  have hlhs : (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∑' n : ℕ, ∫ t in s, g n t := by
    congr 1; ext n; rw [← integral_const_mul]
  rw [hlhs, ← htsum]
  exact setIntegral_congr_fun hs fun t ht ↦ ml_term_tsum_eq hα β z (γ t) (hγ_re t ht) hz

private lemma mittagLeffler_eq_hankel_of_norm_lt_one {α φ : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β z : ℂ) (hz : ‖z‖ < 1) :
    mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * I)⁻¹ *
      hankelLogPolarIntegral 0 φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  have hml : mittagLeffler (α : ℂ) β z =
      (2 * (π : ℂ) * I)⁻¹ * ∑' n : ℕ,
        z ^ n * hankelLogPolarIntegral 0 φ
          (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) := by
    rw [mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [div_eq_mul_inv, inv_Gamma_eq_hankelLogPolarIntegral 0 hφ₁ hφ₂ ((α : ℂ) * n + β)]
    ring
  rw [hml]; congr 1
  have hpos := tsum_integral_ml_piece (s := Set.Ioi 0) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelGamma_ray hφ₁ hφ₂ 0 (1 - β) φ (Or.inl rfl))
  have hneg := tsum_integral_ml_piece (s := Set.Ioi 0) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ 0 (1 - β))
  have harc := tsum_integral_ml_piece (s := Set.Ioc (-φ) φ) measurableSet_Ioc
    (γ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * I) (by fun_prop) hα
    (fun _ _ ↦ by simp) β z hz
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hterm_split : ∀ n : ℕ,
      z ^ n * hankelLogPolarIntegral 0 φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      (z ^ n * ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) + (φ : ℂ) * I))) -
      (z ^ n * ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) - (φ : ℂ) * I))) +
      I * (z ^ n * ∫ θ in Set.Ioc (-φ) φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((0 : ℝ) + (θ : ℂ) * I))) := by
    intro n; rw [hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]; ring
  simp_rw [hterm_split]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left I), hpos.1.tsum_sub hneg.1, tsum_mul_left,
    hpos.2, hneg.2, harc.2, hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

/-- **Hankel contour integral representation of $E_{\alpha, \beta}(z)$**: for $\alpha > 0$,
$\varphi \in (\pi / 2, \pi)$ with $\alpha \varphi < \pi$, $\beta \in \mathbb{C}$, and every $z$ in
the star-shaped exterior region $\{z \in \mathbb{C} : \|z\| < 1 \text{ or } \alpha \varphi <
|\arg z|\}$,
$$E_{\alpha, \beta}(z) = \frac{1}{2\pi\mathrm{i}} \int_{H(0, \varphi)}
  \frac{\exp\!\bigl(\mathrm{e}^w + (1 + \alpha - \beta) w\bigr)}{\mathrm{e}^{\alpha w} - z}\,
  \mathrm{d}w.$$ -/
theorem mittagLeffler_eq_hankelLogPolarIntegral {α φ : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hαφ : α * φ < π) (β : ℂ)
    {z : ℂ} (hz : ‖z‖ < 1 ∨ α * φ < |z.arg|) :
    mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * I)⁻¹ *
      hankelLogPolarIntegral 0 φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  let Ω : Set ℂ := {w : ℂ | ‖w‖ < 1 ∨ α * φ < |w.arg|}
  have hψ : 0 < α * φ := mul_pos hα (by linarith [Real.pi_pos])
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  let f : ℂ → ℂ := mittagLeffler (α : ℂ) β
  let g : ℂ → ℂ := fun w ↦ (2 * (π : ℂ) * I)⁻¹ *
    hankelLogPolarIntegral 0 φ (fun ζ ↦
      Complex.exp (Complex.exp ζ + (1 + (α : ℂ) - β) * ζ) /
        (Complex.exp ((α : ℂ) * ζ) - w))
  have hf : AnalyticOnNhd ℂ f Ω :=
    (analyticOnNhd_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β).mono (subset_univ _)
  have hg_diff : DifferentiableOn ℂ g Ω := by
    have h1 := differentiableOn_integral_div_sub measurableSet_Ioi
      (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) hα hφ₁
      (fun u hu ↦ by simpa using hu.le) (fun _ _ ↦ by simp [abs_of_pos hφ_pos]) β
      (integrableOn_hankelGamma_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β) φ (Or.inl rfl)).norm
    have h2 := differentiableOn_integral_div_sub measurableSet_Ioi
      (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) hα hφ₁
      (fun u hu ↦ by simpa using hu.le) (fun _ _ ↦ by simp [abs_of_pos hφ_pos]) β
      (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β)).norm
    have hle : -φ ≤ φ := by linarith
    have h3 : DifferentiableOn ℂ (fun w : ℂ ↦ ∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - w)) Ω := by
      simp_rw [intervalIntegral.integral_of_le hle]
      exact differentiableOn_integral_div_sub measurableSet_Ioc
        (γ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * I) (by fun_prop) hα hφ₁
        (fun _ _ ↦ by simp) (fun θ hθ ↦ by simpa using abs_le.mpr ⟨hθ.1.le, hθ.2⟩) β
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
    exact ((h1.sub h2).add (h3.const_mul I)).const_mul _
  have hg : AnalyticOnNhd ℂ g Ω :=
    (Complex.analyticOnNhd_iff_differentiableOn (isOpen_sectorialExterior hψ hαφ)).mpr hg_diff
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact mittagLeffler_eq_hankel_of_norm_lt_one hα hφ₁ hφ₂ β w hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (isPreconnected_sectorialExterior hψ hαφ)
    (Or.inl (by simp)) hev hz

/-! ### Uniform Sectorial Decay of `Complex.mittagLeffler` -/

/-- **Uniform sectorial decay of $E_{\alpha, \beta}(z)$**: for $\alpha > 0$, $\beta \in
\mathbb{C}$, and any angle $r$ satisfying $\pi \alpha / 2 < r < \min(\pi, \pi \alpha)$ (which
automatically entails $\alpha < 2$), there exists $C > 0$ such that
$\|E_{\alpha, \beta}(z)\| \le C / (1 + \|z\|)$ for all $z \in \mathbb{C}$ with $r \le |\arg z|$. -/
theorem exists_norm_mittagLeffler_le_div_one_add_norm {α : ℝ} (hα : 0 < α)
    (β : ℂ) {r : ℝ} (hr₁ : π * α / 2 < r) (hr₂ : r < min π (π * α)) :
    ∃ C > 0, ∀ z : ℂ, r ≤ |Complex.arg z| → ‖mittagLeffler (α : ℂ) β z‖ ≤ C / (1 + ‖z‖) := by
  have hr_pi : r < π := lt_of_lt_of_le hr₂ (min_le_left _ _)
  let φ : ℝ := (π / 2 + min π (r / α)) / 2
  have hpi2_lt : π / 2 < min π (r / α) :=
    lt_min (by linarith [Real.pi_pos]) ((lt_div_iff₀ hα).mpr (by linarith))
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [min_le_left π (r / α)]
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hαφ_r : α * φ < r := by
    have h1 : φ < r / α := by dsimp only [φ]; linarith [min_le_right π (r / α)]
    rwa [lt_div_iff₀ hα, mul_comm] at h1
  have hαφ_pi : α * φ < π := lt_trans hαφ_r hr_pi
  have hcos_lt : Real.cos (r - α * φ) < 1 := by
    have hpos : 0 < r - α * φ := sub_pos.mpr hαφ_r
    have hlt : r - α * φ < π := by linarith [mul_pos hα hφ_pos]
    calc Real.cos (r - α * φ) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
      _ = 1 := Real.cos_zero
  let c : ℝ := (1 - Real.cos (r - α * φ)) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  let Ipos : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I))‖
  let Ineg : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I))‖
  let Iarc : ℝ := ∫ θ in Set.Ioc (-φ) φ,
    ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I))‖
  let C : ℝ := max 1 ((2 * π * c)⁻¹ * (Ipos + Ineg + Iarc))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  have hzΩ : ‖z‖ < 1 ∨ α * φ < |z.arg| := Or.inr (lt_of_lt_of_le hαφ_r hz)
  rw [mittagLeffler_eq_hankelLogPolarIntegral hα hφ₁ hφ₂ hαφ_pi β hzΩ,
    hankelLogPolarIntegral_def, norm_mul, norm_inv]
  have h2pi_norm : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2pi_norm]
  have hcz_pos : 0 < c * (1 + ‖z‖) := mul_pos hc (by positivity)
  have hbd_pos := norm_integral_div_sub_le measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
    (fun u hu ↦ norm_exp_alpha_sub_ge hα hαφ_r hr_pi.le hz (by simpa using hu.le)
      (by simp [abs_of_pos hφ_pos]))
    (integrableOn_hankelGamma_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β) φ (Or.inl rfl)).norm
  have hbd_neg := norm_integral_div_sub_le measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
    (fun u hu ↦ norm_exp_alpha_sub_ge hα hαφ_r hr_pi.le hz (by simpa using hu.le)
      (by simp [abs_of_pos hφ_pos]))
    (integrableOn_hankelGamma_neg_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β)).norm
  have hle : -φ ≤ φ := by linarith
  have hbd_arc : ‖I * ∫ θ in -φ..φ,
      Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)‖ ≤ Iarc / (c * (1 + ‖z‖)) := by
    rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle]
    exact norm_integral_div_sub_le measurableSet_Ioc
      (γ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
      (fun θ hθ ↦ norm_exp_alpha_sub_ge hα hαφ_r hr_pi.le hz (by simp)
        (by simpa using abs_le.mpr ⟨hθ.1.le, hθ.2⟩))
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
  have htri : ‖(∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z)) -
      (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z)) +
      I * ∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)‖ ≤
      (Ipos + Ineg + Iarc) / (c * (1 + ‖z‖)) := by
    have h1 := norm_add_le
      ((∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z)) -
       (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z)))
      (I * ∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z))
    have h2 := norm_sub_le
      (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) - z))
      (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) - z))
    linarith [add_div Ipos Ineg (c * (1 + ‖z‖)), add_div (Ipos + Ineg) Iarc (c * (1 + ‖z‖))]
  have hfinal : (2 * π)⁻¹ * ((Ipos + Ineg + Iarc) / (c * (1 + ‖z‖))) =
      ((2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)) / (1 + ‖z‖) := by
    have h1 : 2 * π ≠ 0 := by positivity
    have h2 : c ≠ 0 := hc.ne'
    have h3 : 1 + ‖z‖ ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  have hstep1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (2 * π)⁻¹)
  have hstep2 : ((2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)) / (1 + ‖z‖) ≤ C / (1 + ‖z‖) :=
    div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith [hfinal ▸ hstep1]

end Complex

namespace Real

/-! ### Negative-Axis Decay Bounds and Concrete Witnesses -/

/-- Uniform negative-axis decay of $E_{\alpha, \beta}(-\xi)$: for $0 < \alpha < 2$ and $\beta \in
\mathbb{R}$, there exists $C > 0$ such that $|E_{\alpha, \beta}(-\xi)| \le C / (1 + \xi)$ for all
$\xi \ge 0$. -/
theorem exists_abs_mittagLeffler_neg_le_div_one_add {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (β : ℝ) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |mittagLeffler α β (-ξ)| ≤ C / (1 + ξ) := by
  let r : ℝ := (π * α / 2 + min π (π * α)) / 2
  have hlt : π * α / 2 < min π (π * α) :=
    lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hr₁ : π * α / 2 < r := by dsimp only [r]; linarith
  have hr₂ : r < min π (π * α) := by dsimp only [r]; linarith
  obtain ⟨C₀, hC₀, hbd⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα (β : ℂ) hr₁ hr₂
  refine ⟨max C₀ (|(Real.Gamma β)⁻¹| + 1), lt_of_lt_of_le hC₀ (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  rcases hξ.eq_or_lt with rfl | hpos
  · simp only [neg_zero, mittagLeffler_zero, add_zero, div_one]
    exact le_trans (by linarith) (le_max_right C₀ (|(Real.Gamma β)⁻¹| + 1))
  · have harg : |(((-ξ : ℝ) : ℂ)).arg| = π := by
      rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hpos), abs_of_pos Real.pi_pos]
    have hge : r ≤ |(((-ξ : ℝ) : ℂ)).arg| := by
      rw [harg]; exact (lt_of_lt_of_le hr₂ (min_le_left _ _)).le
    have hnorm := hbd ((-ξ : ℝ) : ℂ) hge
    have hml : ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) ((-ξ : ℝ) : ℂ)‖ =
        |mittagLeffler α β (-ξ)| := by
      rw [← Complex.ofReal_mittagLeffler, Complex.norm_real, Real.norm_eq_abs]
    have hξn : ‖((-ξ : ℝ) : ℂ)‖ = ξ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
    rw [hml, hξn] at hnorm
    exact hnorm.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))

/-- Uniform negative-axis decay of $E_{\alpha, \alpha + 1}(-\xi)$: for $0 < \alpha < 2$, there
exists $C > 0$ such that $|E_{\alpha, \alpha + 1}(-\xi)| \le C / (1 + \xi)$ for all $\xi \ge 0$. -/
theorem exists_abs_mittagLeffler_add_one_neg_le_div_one_add {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |mittagLeffler α (α + 1) (-ξ)| ≤ C / (1 + ξ) :=
  exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 (α + 1)

/-- Concrete $\alpha = 1, \beta = 1$ decay witness: $|E_{1, 1}(-\xi)| \le 1 / (1 + \xi)$ for all
$\xi \ge 0$. -/
theorem abs_mittagLeffler_one_one_neg_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |mittagLeffler 1 1 (-ξ)| ≤ 1 / (1 + ξ) := by
  rw [mittagLeffler_one_one, abs_of_pos (Real.exp_pos (-ξ)), Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp ξ])

/-- Concrete $\alpha = 1, \beta = 2$ decay witness: $|E_{1, 2}(-\xi)| \le 2 / (1 + \xi)$ for all
$\xi \ge 0$. -/
theorem abs_mittagLeffler_one_two_neg_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |mittagLeffler 1 2 (-ξ)| ≤ 2 / (1 + ξ) := by
  rcases hξ.eq_or_lt with rfl | hpos
  · simp
  · have hmul := mul_mittagLeffler_one_two (-ξ)
    have hval : mittagLeffler 1 2 (-ξ) = (1 - Real.exp (-ξ)) / ξ := by
      field_simp [hpos.ne']
      linarith
    rw [hval]
    have h0 : 0 ≤ 1 - Real.exp (-ξ) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos.le)]
    rw [abs_of_nonneg (div_nonneg h0 hpos.le), div_le_div_iff₀ hpos (by linarith)]
    have h1 : 1 - Real.exp (-ξ) ≤ 1 := by linarith [Real.exp_pos (-ξ)]
    have h2 : 1 - Real.exp (-ξ) ≤ ξ := by linarith [Real.add_one_le_exp (-ξ)]
    nlinarith

/-- Sharpness witness at the critical upper threshold $\alpha = 2$: $E_{2, 1}(-\xi)$ does not admit
any $C / (1 + \xi)$ decay bound on $[0, \infty)$, since
$E_{2, 1}(-(2\pi n)^2) = \cos(2\pi n) = 1$. -/
theorem not_exists_abs_mittagLeffler_two_one_neg_le_div_one_add :
    ¬ ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |mittagLeffler 2 1 (-ξ)| ≤ C / (1 + ξ) := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let x : ℝ := 2 * π * ((n : ℝ) + 1)
  have hx_ge : (n : ℝ) + 1 ≤ x ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ x := by
      dsimp only [x]; nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hcos : mittagLeffler 2 1 (-x ^ 2) = 1 := by
    rw [mittagLeffler_two_one_neg_sq]
    have hx_eq : x = ((n + 1 : ℕ) : ℝ) * (2 * π) := by dsimp only [x]; push_cast; ring
    rw [hx_eq, Real.cos_nat_mul_two_pi]
  have hspec := hbd (x ^ 2) (sq_nonneg x)
  rw [hcos, abs_one, le_div_iff₀ (by positivity)] at hspec
  linarith

end Real
