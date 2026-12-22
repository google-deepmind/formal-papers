module

public import PaperLib.NumericalAnalysis.Approximation.Sinc.Transform
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Double-Exponential Conformal Strip Transformation

This module develops the double-exponential ($\mathrm{DE}$) conformal strip transformation pulling a
finite interval $(a, b) \subset \mathbb{R}$ ($a < b$) back to $\mathbb{R}$, together with real-line
diffeomorphism and double-exponential decay bounds, uniform grid step-sum and tail-sum bounds,
complex strip nonvanishing and strip decay, the closure identity
$\overline{\psi^{\mathrm{DE}}(\mathcal{D}_d)} = \psi^{\mathrm{DE}}(\overline{\mathcal{D}_d}) \cup
\{a, b\}$, the planar hyperbola characterization of $\psi^{\mathrm{DE}}(\mathcal{D}_d)$, punctured
disks around $a$ and $b$ (refuting global endpoint star-shapedness), and half-plane and
vertical-midpoint segment inclusions on both $\psi^{\mathrm{DE}}(\mathcal{D}_d)$ and its closure.

## Main declarations

- `Sinc.deReal`, `Sinc.deTransform`, `Sinc.deInv`, `Sinc.deDeriv`, `Sinc.deComplexDeriv`,
  `Sinc.deDomain`, `Sinc.dePuncturedRadius`.
- `Sinc.deDeriv_step_sum_le`, `Sinc.summable_cosh_exp_neg_sinh`,
  `Sinc.sum_tail_cosh_exp_neg_sinh_le`.
- `Sinc.exists_cosh_pi_half_sinh_lower_bound`, `Sinc.closure_deDomain_eq`, `Sinc.mem_deDomain_iff`.
- `Sinc.puncturedBall_left_subset_deDomain`, `Sinc.puncturedBall_right_subset_deDomain`,
  `Sinc.not_starConvex_left_deDomain`, `Sinc.not_starConvex_right_deDomain`.
- `Sinc.deDomain_segment_left_of_re_le`, `Sinc.deDomain_segment_right_of_re_ge`,
  `Sinc.deDomain_vertical_midpoint`, `Sinc.deDomain_closure_segment_left`,
  `Sinc.deDomain_closure_segment_right`, `Sinc.deDomain_closure_vertical_midpoint`.
- `Sinc.exists_deTransform_strip_decay`, `Sinc.deComplexDeriv_eq_endpoint_prod`,
  `Sinc.exists_norm_mul_deComplexDeriv_le_of_endpoint_rpow`.

## References

* Tomoaki Okayama, *Improvement of Sinc-collocation methods for Volterra-Fredholm integral
  equations of the second kind and their theoretical analysis*, arXiv:2503.11569 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace Sinc

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Definitions and Single-Exponential Composition Bridges -/

/-- Real double-exponential ($\mathrm{DE}$) map on $\mathbb{R}$. -/
@[expose] def deReal (a b x : ℝ) : ℝ :=
  (b - a) / 2 * Real.tanh (Real.pi / 2 * Real.sinh x) + (b + a) / 2

/-- Complex double-exponential ($\mathrm{DE}$) transformation on $\mathbb{C}$. -/
@[expose] def deTransform (a b : ℝ) (ζ : ℂ) : ℂ :=
  ((b - a : ℝ) : ℂ) / 2 * Complex.tanh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) +
    ((b + a : ℝ) : ℂ) / 2

/-- Real inverse $(\psi^{\mathrm{DE}})^{-1}(t) = \mathrm{arsinh}(\log((t - a)/(b - t))/\pi)$. -/
@[expose] def deInv (a b t : ℝ) : ℝ := Real.arsinh (Real.log ((t - a) / (b - t)) / Real.pi)

/-- Real derivative $(\psi^{\mathrm{DE}})'(x)$ on $\mathbb{R}$. -/
@[expose] def deDeriv (a b x : ℝ) : ℝ :=
  Real.pi * (b - a) * Real.cosh x / (4 * Real.cosh (Real.pi / 2 * Real.sinh x) ^ 2)

/-- Complex derivative $(\psi^{\mathrm{DE}})'(\zeta)$ on $\mathbb{C}$. -/
@[expose] def deComplexDeriv (a b : ℝ) (ζ : ℂ) : ℂ :=
  ((Real.pi * (b - a) : ℝ) : ℂ) * Complex.cosh ζ /
    (4 * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2)

/-- Planar $\mathrm{DE}$ strip-image domain $\psi^{\mathrm{DE}}(\mathcal{D}_d)$. -/
@[expose] def deDomain (a b d : ℝ) : Set ℂ := deTransform a b '' Quadrature.openStrip d

/-- Punctured-disk radius $\delta_d = \frac{r_d}{1 + r_d}(b - a)$,
$r_d = e^{-\pi\cos^2 d / \sin d}$. -/
@[expose] def dePuncturedRadius (a b d : ℝ) : ℝ :=
  let r := Real.exp (-Real.pi * Real.cos d ^ 2 / Real.sin d); r / (1 + r) * (b - a)

theorem deReal_def (a b x : ℝ) :
    deReal a b x = (b - a) / 2 * Real.tanh (Real.pi / 2 * Real.sinh x) + (b + a) / 2 := rfl

theorem deTransform_def (a b : ℝ) (ζ : ℂ) : deTransform a b ζ = ((b - a : ℝ) : ℂ) / 2 *
    Complex.tanh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) + ((b + a : ℝ) : ℂ) / 2 := rfl

theorem deInv_def (a b t : ℝ) :
    deInv a b t = Real.arsinh (Real.log ((t - a) / (b - t)) / Real.pi) := rfl

theorem deDeriv_def (a b x : ℝ) : deDeriv a b x =
    Real.pi * (b - a) * Real.cosh x / (4 * Real.cosh (Real.pi / 2 * Real.sinh x) ^ 2) := rfl

theorem deComplexDeriv_def (a b : ℝ) (ζ : ℂ) : deComplexDeriv a b ζ =
    ((Real.pi * (b - a) : ℝ) : ℂ) * Complex.cosh ζ /
      (4 * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2) := rfl

theorem deDomain_def (a b d : ℝ) : deDomain a b d = deTransform a b '' Quadrature.openStrip d := rfl

theorem dePuncturedRadius_def (a b d : ℝ) : dePuncturedRadius a b d =
    (let r := Real.exp (-Real.pi * Real.cos d ^ 2 / Real.sin d); r / (1 + r) * (b - a)) := rfl

@[simp, grind =] theorem deTransform_ofReal (a b x : ℝ) : deTransform a b x = deReal a b x := by
  simp [deTransform, deReal, Complex.ofReal_sinh, Complex.ofReal_tanh]

@[simp, grind =] theorem deComplexDeriv_ofReal (a b x : ℝ) :
    deComplexDeriv a b x = deDeriv a b x := by
  simp [deComplexDeriv, deDeriv, Complex.ofReal_sinh, Complex.ofReal_cosh]

/-- Composition identity $\psi^{\mathrm{DE}}(x) = \psi^{\mathrm{SE}}(\pi\sinh x)$. -/
theorem deReal_eq_seReal (a b x : ℝ) : deReal a b x = seReal a b (Real.pi * Real.sinh x) := by
  rw [deReal_def, seReal_def, show Real.pi * Real.sinh x / 2 = Real.pi / 2 * Real.sinh x by ring]

/-- Composition identity $\psi^{\mathrm{DE}}(\zeta) = \psi^{\mathrm{SE}}(\pi\sinh\zeta)$. -/
theorem deTransform_eq_seTransform (a b : ℝ) (ζ : ℂ) :
    deTransform a b ζ = seTransform a b ((Real.pi : ℂ) * Complex.sinh ζ) := by
  rw [deTransform_def, seTransform_def]; congr 3; push_cast; ring

/-- Composition identity
$(\psi^{\mathrm{DE}})^{-1}(t) = \mathrm{arsinh}((\psi^{\mathrm{SE}})^{-1}(t)/\pi)$. -/
theorem deInv_eq_arsinh_seInv (a b t : ℝ) :
    deInv a b t = Real.arsinh (seInv a b t / Real.pi) := by rw [deInv_def, seInv_def]

/-- Real chain-rule identity
$(\psi^{\mathrm{DE}})'(x) = \pi\cosh x \cdot (\psi^{\mathrm{SE}})'(\pi\sinh x)$. -/
theorem deDeriv_eq_seDeriv (a b x : ℝ) :
    deDeriv a b x = Real.pi * Real.cosh x * seDeriv a b (Real.pi * Real.sinh x) := by
  rw [deDeriv_def, seDeriv_def, show Real.pi * Real.sinh x / 2 = Real.pi / 2 * Real.sinh x by ring]
  ring

/-- Complex chain-rule identity
$(\psi^{\mathrm{DE}})'(\zeta) = \pi\cosh\zeta \cdot (\psi^{\mathrm{SE}})'(\pi\sinh\zeta)$. -/
theorem deComplexDeriv_eq_seComplexDeriv (a b : ℝ) (ζ : ℂ) : deComplexDeriv a b ζ =
    (Real.pi : ℂ) * Complex.cosh ζ * seComplexDeriv a b ((Real.pi : ℂ) * Complex.sinh ζ) := by
  rw [deComplexDeriv_def, seComplexDeriv_def, show ((Real.pi : ℂ) * Complex.sinh ζ) / 2 =
    ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ by push_cast; ring]; push_cast; ring

/-- Left affine weight $\omega_a(\psi^{\mathrm{DE}}(x)) = (1 + e^{\pi\sinh x})^{-1}$. -/
theorem endptWeightLeft_deReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    endptWeightLeft a b (deReal a b x) = (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ := by
  rw [deReal_eq_seReal, endptWeightLeft_seReal hab]

/-- Right affine weight $\omega_b(\psi^{\mathrm{DE}}(x)) = e^{\pi\sinh x}/(1 + e^{\pi\sinh x})$. -/
theorem endptWeightRight_deReal {a b : ℝ} (hab : a < b) (x : ℝ) : endptWeightRight a b
    (deReal a b x) = Real.exp (Real.pi * Real.sinh x) / (1 + Real.exp (Real.pi * Real.sinh x)) := by
  rw [deReal_eq_seReal, endptWeightRight_seReal hab]

private lemma deReal_reflect (a b x : ℝ) : deReal (-b) (-a) (-x) = -deReal a b x := by
  rw [deReal_def, deReal_def, Real.sinh_neg, mul_neg, Real.tanh_neg]; ring

private lemma deTransform_reflect (a b : ℝ) (ζ : ℂ) :
    deTransform (-b) (-a) (-ζ) = -deTransform a b ζ := by
  rw [deTransform_def, deTransform_def, Complex.sinh_neg, mul_neg, Complex.tanh_neg]
  push_cast; ring

private lemma neg_mem_deDomain_reflect {a b d : ℝ} {z : ℂ} :
    -z ∈ deDomain (-b) (-a) d ↔ z ∈ deDomain a b d :=
  ⟨fun ⟨ζ, hζ, hEq⟩ ↦ ⟨-ζ, by simpa [Quadrature.mem_openStrip_iff] using hζ, by
    have h := deTransform_reflect (-b) (-a) ζ; simp only [neg_neg] at h; rw [h, hEq, neg_neg]⟩,
   fun ⟨ζ, hζ, hEq⟩ ↦ ⟨-ζ, by simpa [Quadrature.mem_openStrip_iff] using hζ,
     hEq ▸ deTransform_reflect a b ζ⟩⟩

private lemma self_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hs : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh x - 1) x := fun x ↦
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  simpa using (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
    (fun x _ ↦ (hs x).differentiableAt.differentiableWithinAt) fun x _ ↦ by
      rw [(hs x).deriv]; linarith [Real.one_le_cosh x]) (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu

private lemma abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := (le_total 0 u).elim
  (fun h ↦ by simpa [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)] using
    self_le_sinh_of_nonneg h)
  (fun h ↦ by
    have hs := self_le_sinh_of_nonneg (neg_nonneg.mpr h); rw [Real.sinh_neg] at hs
    rwa [abs_of_nonpos h, abs_of_nonpos (by linarith : Real.sinh u ≤ 0)])

/-! ### 2. Real Diffeomorphism, Decay, Step-Sum, and Tail-Sum Bounds -/

/-- Real derivative of `deReal`. -/
theorem hasDerivAt_deReal (a b x : ℝ) : HasDerivAt (deReal a b) (deDeriv a b x) x := by
  have hc : HasDerivAt (seReal a b ∘ fun y : ℝ ↦ Real.pi * Real.sinh y) (deDeriv a b x) x :=
    ((hasDerivAt_seReal a b (Real.pi * Real.sinh x)).comp x
      ((Real.hasDerivAt_sinh x).const_mul Real.pi)).congr_deriv
      (by rw [deDeriv_eq_seDeriv]; ring)
  rwa [show seReal a b ∘ (fun y : ℝ ↦ Real.pi * Real.sinh y) = deReal a b from
    funext fun y ↦ (deReal_eq_seReal a b y).symm] at hc

/-- Continuity of `deReal`. -/
theorem continuous_deReal (a b : ℝ) : Continuous (deReal a b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_deReal a b x).continuousAt

/-- Continuity of `deInv` on $(a, b)$. -/
theorem continuousOn_deInv (a b : ℝ) : ContinuousOn (deInv a b) (Ioo a b) :=
  (Real.continuous_arsinh.comp_continuousOn ((continuousOn_seInv a b).div_const Real.pi)).congr
    fun t _ ↦ deInv_eq_arsinh_seInv a b t

/-- For $a < b$, `deReal a b` maps $\mathbb{R}$ into $(a, b)$. -/
theorem deReal_mem_Ioo {a b : ℝ} (hab : a < b) (x : ℝ) : deReal a b x ∈ Ioo a b :=
  (deReal_eq_seReal a b x).symm ▸ seReal_mem_Ioo hab _

/-- Right-inverse identity $\psi^{\mathrm{DE}}((\psi^{\mathrm{DE}})^{-1}(t)) = t$ on $(a, b)$. -/
theorem deReal_deInv {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Ioo a b) :
    deReal a b (deInv a b t) = t := by
  rw [deReal_eq_seReal, deInv_eq_arsinh_seInv, Real.sinh_arsinh,
    mul_div_cancel₀ _ Real.pi_ne_zero, seReal_seInv hab ht]

/-- Left-inverse identity $(\psi^{\mathrm{DE}})^{-1}(\psi^{\mathrm{DE}}(x)) = x$ on $\mathbb{R}$. -/
theorem deInv_deReal {a b : ℝ} (hab : a < b) (x : ℝ) : deInv a b (deReal a b x) = x := by
  rw [deReal_eq_seReal, deInv_eq_arsinh_seInv, seInv_seReal hab,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.arsinh_sinh]

/-- Strict monotonicity of `deReal a b` for $a < b$. -/
theorem strictMono_deReal {a b : ℝ} (hab : a < b) : StrictMono (deReal a b) := fun _ _ hx ↦ by
  rw [deReal_eq_seReal, deReal_eq_seReal]
  exact strictMono_seReal hab (mul_lt_mul_of_pos_left (Real.sinh_strictMono hx) Real.pi_pos)

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop :=
  Real.sinh_strictMono.monotone.tendsto_atTop_atTop fun M ↦ ⟨Real.arsinh M, (Real.sinh_arsinh M).ge⟩

private lemma tendsto_arsinh_atTop : Tendsto Real.arsinh atTop atTop :=
  Real.arsinh_strictMono.monotone.tendsto_atTop_atTop fun M ↦ ⟨Real.sinh M, (Real.arsinh_sinh M).ge⟩

/-- Left limit $\lim_{x \to -\infty} \psi^{\mathrm{DE}}(x) = a$. -/
theorem tendsto_deReal_atBot (a b : ℝ) : Tendsto (deReal a b) atBot (𝓝 a) :=
  ((tendsto_seReal_atBot a b).comp (Tendsto.const_mul_atBot Real.pi_pos
    ((tendsto_neg_atTop_atBot.comp (tendsto_sinh_atTop.comp tendsto_neg_atBot_atTop)).congr
      fun _ ↦ by simp [Real.sinh_neg]))).congr fun x ↦ (deReal_eq_seReal a b x).symm

/-- Right limit $\lim_{x \to +\infty} \psi^{\mathrm{DE}}(x) = b$. -/
theorem tendsto_deReal_atTop (a b : ℝ) : Tendsto (deReal a b) atTop (𝓝 b) :=
  ((tendsto_seReal_atTop a b).comp (Tendsto.const_mul_atTop Real.pi_pos tendsto_sinh_atTop)).congr
    fun x ↦ (deReal_eq_seReal a b x).symm

/-- Right-hand endpoint divergence $\lim_{t \to a^+} (\psi^{\mathrm{DE}})^{-1}(t) = -\infty$. -/
theorem tendsto_deInv_nhdsGT {a b : ℝ} (hab : a < b) : Tendsto (deInv a b) (𝓝[>] a) atBot :=
  (((tendsto_neg_atTop_atBot.comp (tendsto_arsinh_atTop.comp tendsto_neg_atBot_atTop)).congr
    fun x ↦ by simp [Real.arsinh_neg] : Tendsto Real.arsinh atBot atBot).comp
      ((tendsto_seInv_nhdsGT hab).atBot_div_const Real.pi_pos)).congr
    fun t ↦ (deInv_eq_arsinh_seInv a b t).symm

/-- Left-hand endpoint divergence $\lim_{t \to b^-} (\psi^{\mathrm{DE}})^{-1}(t) = +\infty$. -/
theorem tendsto_deInv_nhdsLT {a b : ℝ} (hab : a < b) : Tendsto (deInv a b) (𝓝[<] b) atTop :=
  (tendsto_arsinh_atTop.comp ((tendsto_seInv_nhdsLT hab).atTop_div_const Real.pi_pos)).congr
    fun t ↦ (deInv_eq_arsinh_seInv a b t).symm

/-- Strict positivity of `deDeriv a b x` for $a < b$. -/
theorem deDeriv_pos {a b : ℝ} (hab : a < b) (x : ℝ) : 0 < deDeriv a b x := by
  rw [deDeriv_eq_seDeriv]; exact mul_pos (mul_pos Real.pi_pos (Real.cosh_pos x)) (seDeriv_pos hab _)

/-- Endpoint-product factorization of `deDeriv`. -/
theorem deDeriv_eq_endpoint_prod {a b : ℝ} (hab : a < b) (x : ℝ) : deDeriv a b x =
    Real.pi * Real.cosh x * (deReal a b x - a) * (b - deReal a b x) / (b - a) := by
  rw [deDeriv_eq_seDeriv, seDeriv_eq_endpoint_prod hab, ← deReal_eq_seReal]; ring

/-- Integrability of `deDeriv a b` on $\mathbb{R}$ for $a < b$. -/
theorem integrable_deDeriv {a b : ℝ} (hab : a < b) : Integrable (deDeriv a b) := by
  have hp : IntegrableOn (deDeriv a b) (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ ↦ hasDerivAt_deReal a b x) (fun x _ ↦ (deDeriv_pos hab x).le)
    (tendsto_deReal_atTop a b)
  have hn : IntegrableOn (deDeriv a b) (Iic 0) := (integrableOn_Iic_iff_integrableOn_Iio'
    (by simp)).mpr <| (MeasurePreserving.integrableOn_comp_preimage
      (Measure.measurePreserving_neg volume) (Homeomorph.neg ℝ).measurableEmbedding).mp <| by
    rw [show (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext x; simp]
    exact hp.congr_fun (fun x _ ↦ by simp [deDeriv, Real.sinh_neg, mul_neg]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hn.union hp

/-- Total integral $\int_{-\infty}^{\infty} (\psi^{\mathrm{DE}})'(x)\,\mathrm{d}x = b - a$. -/
theorem integral_deDeriv {a b : ℝ} (hab : a < b) : ∫ x : ℝ, deDeriv a b x = b - a :=
  integral_of_hasDerivAt_of_tendsto (hasDerivAt_deReal a b) (integrable_deDeriv hab)
    (tendsto_deReal_atBot a b) (tendsto_deReal_atTop a b)

/-- Real-line left-endpoint bound $\psi^{\mathrm{DE}}(x) - a \le (b - a)\min(1, e^{\pi\sinh x})$. -/
theorem deReal_sub_left_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    deReal a b x - a ≤ (b - a) * min 1 (Real.exp (Real.pi * Real.sinh x)) := by
  have hba := sub_pos.mpr hab; have hexp := Real.exp_pos (Real.pi * Real.sinh x)
  rw [show deReal a b x - a = (b - a) * endptWeightRight a b (deReal a b x) by
    rw [endptWeightRight_def]; field_simp [hba.ne'],
    endptWeightRight_deReal hab, mul_le_mul_iff_right₀ hba, le_min_iff]
  exact ⟨(div_le_one (by positivity)).mpr (by linarith), div_le_self hexp.le (by linarith)⟩

/-- Real-line right-endpoint bound
$b - \psi^{\mathrm{DE}}(x) \le (b - a)\min(1, e^{-\pi\sinh x})$. -/
theorem right_sub_deReal_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    b - deReal a b x ≤ (b - a) * min 1 (Real.exp (-Real.pi * Real.sinh x)) := by
  have h := deReal_sub_left_le (neg_lt_neg hab) (-x)
  rwa [deReal_reflect, Real.sinh_neg, show Real.pi * -Real.sinh x = -Real.pi * Real.sinh x by ring,
    show -deReal a b x - -b = b - deReal a b x by ring, show -a - -b = b - a by ring] at h

/-- Left half-line decay $\psi^{\mathrm{DE}}(x) - a \le (b - a)e^{-\pi|\sinh x|}$ ($x \le 0$). -/
theorem deReal_sub_left_le_of_nonpos {a b x : ℝ} (hab : a < b) (hx : x ≤ 0) :
    deReal a b x - a ≤ (b - a) * Real.exp (-Real.pi * |Real.sinh x|) := by
  rw [abs_of_nonpos (by simpa using Real.sinh_le_sinh.mpr hx),
    show -Real.pi * -Real.sinh x = Real.pi * Real.sinh x by ring]
  exact (deReal_sub_left_le hab x).trans (by gcongr; exact min_le_right _ _)

/-- Right half-line decay $b - \psi^{\mathrm{DE}}(x) \le (b - a)e^{-\pi|\sinh x|}$ ($0 \le x$). -/
theorem right_sub_deReal_le_of_nonneg {a b x : ℝ} (hab : a < b) (hx : 0 ≤ x) :
    b - deReal a b x ≤ (b - a) * Real.exp (-Real.pi * |Real.sinh x|) := by
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
  exact (right_sub_deReal_le hab x).trans (by gcongr; exact min_le_right _ _)

/-- Real-line endpoint-product decay
$(\psi^{\mathrm{DE}}(x) - a)(b - \psi^{\mathrm{DE}}(x)) \le (b - a)^2 e^{-\pi|\sinh x|}$. -/
theorem deReal_endpt_prod_le {a b : ℝ} (hab : a < b) (x : ℝ) : (deReal a b x - a) *
    (b - deReal a b x) ≤ (b - a) ^ 2 * Real.exp (-Real.pi * |Real.sinh x|) := by
  have hmem := deReal_mem_Ioo hab x; have hba := sub_pos.mpr hab
  refine (le_total x 0).elim (fun hx ↦ ?_) (fun hx ↦ ?_)
  · exact (mul_le_mul (deReal_sub_left_le_of_nonpos hab hx) ((right_sub_deReal_le hab x).trans
      (mul_le_of_le_one_right hba.le (min_le_left _ _)))
      (sub_nonneg.mpr hmem.2.le) (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul ((deReal_sub_left_le hab x).trans (mul_le_of_le_one_right hba.le
      (min_le_left _ _))) (right_sub_deReal_le_of_nonneg hab hx)
      (sub_nonneg.mpr hmem.2.le) hba.le).trans_eq (by ring)

/-- Real-line derivative decay
$(\psi^{\mathrm{DE}})'(x) \le \pi(b - a)\cosh x\, e^{-\pi|\sinh x|}$. -/
theorem deDeriv_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    deDeriv a b x ≤ Real.pi * (b - a) * Real.cosh x * Real.exp (-Real.pi * |Real.sinh x|) := by
  have hba := sub_pos.mpr hab
  rw [deDeriv_eq_endpoint_prod hab x, mul_assoc (Real.pi * Real.cosh x), mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (deReal_endpt_prod_le hab x)
    hba.le) (by positivity)).trans_eq (by field_simp [hba.ne'])

private lemma rpow_endpoint_pullback_step {L u v C w α k : ℝ} (hL : 0 ≤ L) (hu : 0 < u)
    (hv : 0 < v) (hC : 0 ≤ C) (hw : 0 < w) (hα : 0 < α) (hk : 0 ≤ k)
    (hprod : u * v ≤ C ^ 2 * w ^ 2 * k) : (L * u ^ (α - 1) * v ^ (α - 1)) * (u * v / w) ≤
      L * C ^ (2 * α) * w ^ (2 * α - 1) * k ^ α := by
  have id₁ : ∀ r : ℝ, 0 < r → r ^ (α - 1) * r = r ^ α := fun r hr ↦ by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  calc (L * u ^ (α - 1) * v ^ (α - 1)) * (u * v / w)
    _ = L / w * (u * v) ^ α := by rw [Real.mul_rpow hu.le hv.le, ← id₁ u hu, ← id₁ v hv]; ring
    _ ≤ L / w * (C ^ 2 * w ^ 2 * k) ^ α := by gcongr
    _ = L * C ^ (2 * α) * w ^ (2 * α - 1) * k ^ α := by
        rw [Real.mul_rpow (by positivity) hk, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast C 2, ← Real.rpow_mul hC, ← Real.rpow_natCast w 2,
          ← Real.rpow_mul hw.le, show ((2 : ℕ) : ℝ) * α = 2 * α by norm_num, Real.rpow_sub hw,
          Real.rpow_one]; ring_nf

/-- Weighted real-line pullback decay under endpoint algebraic singularities. -/
theorem norm_mul_deDeriv_le_of_endpoint_rpow {a b α L : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hα : 0 < α) (hL : 0 ≤ L)
    (hf : ∀ t ∈ Ioo a b, ‖f t‖ ≤ L * (t - a) ^ (α - 1) * (b - t) ^ (α - 1)) (x : ℝ) :
    ‖f (deReal a b x) * deDeriv a b x‖ ≤ Real.pi * L * (b - a) ^ (2 * α - 1) *
      Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|) := by
  set t := deReal a b x; have ht := deReal_mem_Ioo hab x; have hba := sub_pos.mpr hab
  have hcore := rpow_endpoint_pullback_step hL (sub_pos.mpr ht.1) (sub_pos.mpr ht.2) zero_le_one
    hba hα (Real.exp_pos _).le (by simpa using deReal_endpt_prod_le hab x)
  rw [Real.one_rpow, mul_one, ← Real.exp_mul,
    show -(Real.pi * |Real.sinh x|) * α = -Real.pi * α * |Real.sinh x| by ring] at hcore
  rw [norm_mul, Real.norm_of_nonneg (deDeriv_pos hab x).le, deDeriv_eq_endpoint_prod hab x,
    show Real.pi * Real.cosh x * (t - a) * (b - t) / (b - a) = Real.pi * Real.cosh x *
      ((t - a) * (b - t) / (b - a)) by ring, ← mul_assoc, mul_comm ‖f t‖, mul_assoc]
  have hfrac : 0 ≤ (t - a) * (b - t) / (b - a) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)) hba.le
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hf t ht) hfrac).trans
    hcore) (by positivity)).trans_eq (by ring)

private lemma antitoneOn_deDeriv_Ici {a b : ℝ} (hab : a < b) :
    AntitoneOn (deDeriv a b) (Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.cosh x / Real.cosh (Real.pi / 2 * Real.sinh x) ^ 2
  have hgd : ∀ x : ℝ, HasDerivAt g ((Real.sinh x - Real.pi * Real.cosh x ^ 2 *
      Real.tanh (Real.pi / 2 * Real.sinh x)) / Real.cosh (Real.pi / 2 * Real.sinh x) ^ 2) x :=
    fun x ↦ ((Real.hasDerivAt_cosh x).div (((Real.hasDerivAt_cosh _).comp x
      ((Real.hasDerivAt_sinh x).const_mul (Real.pi / 2))).pow 2)
        (pow_ne_zero 2 (Real.cosh_pos _).ne')).congr_deriv (by
          set u := Real.pi / 2 * Real.sinh x
          change (Real.sinh x * Real.cosh u ^ 2 - Real.cosh x * (2 * Real.cosh u ^ 1 *
            (Real.sinh u * (Real.pi / 2 * Real.cosh x)))) / (Real.cosh u ^ 2) ^ 2 = _
          rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos u).ne'])
  have hg : AntitoneOn g (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun x ↦ (hgd x).continuousAt).continuousOn
    (fun x _ ↦ (hgd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hgd x).deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      set s := Real.sinh x; set u := Real.pi / 2 * s
      have hs0 : 0 ≤ s := Real.sinh_nonneg_iff.mpr (mem_Ici.mp (interior_subset hx))
      have hu0 : 0 ≤ u := mul_nonneg (half_pos Real.pi_pos).le hs0
      rcases le_or_gt s 1 with hs1 | hs1
      · have hexp2 : Real.exp 2 < 8 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
        have hcu : Real.cosh u < 9 / 2 := (Real.cosh_le_cosh.mpr (show |u| ≤ |(2 : ℝ)| by
          rw [abs_of_nonneg hu0, abs_of_pos two_pos]; dsimp [u]; nlinarith [Real.pi_lt_d2]))
            |>.trans_lt (by
              rw [Real.cosh_eq]; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)])
        have h1 : Real.pi * (u / Real.cosh u) ≤ Real.pi * Real.cosh x ^ 2 * Real.tanh u := by
          rw [mul_assoc Real.pi, Real.tanh_eq_sinh_div_cosh]
          exact mul_le_mul_of_nonneg_left ((one_mul _).symm.trans_le (mul_le_mul
            (by nlinarith [Real.one_le_cosh x]) (div_le_div_of_nonneg_right
              (self_le_sinh_of_nonneg hu0) (Real.cosh_pos u).le) (by positivity) (by positivity)))
            Real.pi_pos.le
        have h2 : s ≤ Real.pi * (u / Real.cosh u) := by
          rw [show Real.pi * (u / Real.cosh u) = Real.pi ^ 2 / (2 * Real.cosh u) * s by
            dsimp [u]; ring]
          exact le_mul_of_one_le_left hs0
            ((one_le_div (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
        linarith
      · have hinv : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
        have ht1 : 3 / 5 ≤ Real.tanh 1 := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, le_div_iff₀ (by positivity)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have hc2 : s ≤ Real.cosh x ^ 2 := by
          have : s ≤ Real.cosh x := by
            dsimp [s]; rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
          nlinarith [Real.one_le_cosh x]
        have hpt : 1 ≤ Real.pi * Real.tanh u := by
          nlinarith [ht1.trans (Real.tanh_strictMono.monotone
            (show 1 ≤ u by dsimp [u]; nlinarith [Real.pi_gt_three])), Real.pi_gt_three]
        nlinarith [mul_le_mul hpt hc2 hs0 (by positivity)]
  intro x hx y hy hxy
  simpa only [deDeriv_def, show ∀ t, Real.pi * (b - a) * Real.cosh t /
    (4 * Real.cosh (Real.pi / 2 * Real.sinh t) ^ 2) = Real.pi * (b - a) / 4 * g t by
      intro t; dsimp [g]; ring] using
    mul_le_mul_of_nonneg_left (hg hx hy hxy) (by have := sub_pos.mpr hab; positivity)

/-- Uniform grid step-sum bound
$h \sum_{j=-N}^N (\psi^{\mathrm{DE}})'(j h) \le (b - a) + \pi h(b - a)/4$. -/
theorem deDeriv_step_sum_le {a b : ℝ} (hab : a < b) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    h * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), deDeriv a b (j * h) ≤
      (b - a) + Real.pi * h * (b - a) / 4 := by
  have hcont : Continuous (deDeriv a b) := by
    unfold deDeriv; exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hsplit : ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), deDeriv a b (j * h) =
      deDeriv a b 0 + 2 * ∑ m ∈ Finset.range N, deDeriv a b (((m + 1 : ℕ) : ℝ) * h) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert (-((n + 1 : ℕ) : ℤ))
          (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, Finset.sum_range_succ,
        show (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * h) = -(((n + 1 : ℕ) : ℝ) * h) by push_cast; ring,
        show ((((n + 1 : ℕ) : ℤ) : ℝ) * h) = ((n + 1 : ℕ) : ℝ) * h by push_cast; rfl,
        show deDeriv a b (-(((n + 1 : ℕ) : ℝ) * h)) = deDeriv a b (((n + 1 : ℕ) : ℝ) * h) by
          simp [deDeriv, Real.sinh_neg, mul_neg]]; ring
  have hstep : ∀ m : ℕ, h * deDeriv a b (((m + 1 : ℕ) : ℝ) * h) ≤
      deReal a b (((m + 1 : ℕ) : ℝ) * h) - deReal a b ((m : ℝ) * h) := fun m ↦ by
    have hint := intervalIntegral.integral_mono_on (μ := volume)
      (show (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h by push_cast; linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun x hx ↦ (antitoneOn_deDeriv_Ici hab)
        (mem_Ici.mpr (le_trans (by positivity) hx.1)) (mem_Ici.mpr (by positivity)) hx.2
    rwa [intervalIntegral.integral_const, smul_eq_mul,
      show ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h by push_cast; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_deReal a b x)
        (hcont.intervalIntegrable _ _)] at hint
  have hsum_le : h * ∑ m ∈ Finset.range N, deDeriv a b (((m + 1 : ℕ) : ℝ) * h) ≤
      deReal a b ((N : ℝ) * h) - (a + b) / 2 := by
    rw [Finset.mul_sum]; simpa [show deReal a b 0 = (a + b) / 2 by rw [deReal_def]; simp; ring]
      using (Finset.sum_le_sum fun m _ ↦ hstep m).trans_eq
        (Finset.sum_range_sub (fun m : ℕ ↦ deReal a b ((m : ℝ) * h)) N)
  rw [hsplit, show deDeriv a b 0 = Real.pi * (b - a) / 4 by rw [deDeriv_def]; simp]
  linarith [(deReal_mem_Ioo hab ((N : ℝ) * h)).2]

private lemma sum_range_cosh_exp_neg_sinh_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (N M : ℕ) :
    ∑ k ∈ Finset.range M, Real.cosh (((k + N + 1 : ℕ) : ℝ) * h) *
        Real.exp (-Real.pi * α * Real.sinh (((k + N + 1 : ℕ) : ℝ) * h)) ≤
      (Real.exp h / (Real.pi * α * h)) * Real.exp (-Real.pi * α * Real.sinh ((N : ℝ) * h)) := by
  set c := Real.pi * α; have hc : 0 < c := mul_pos Real.pi_pos hα
  let g : ℝ → ℝ := fun x ↦ Real.cosh x * Real.exp (-c * Real.sinh x)
  let F : ℝ → ℝ := fun x ↦ -(c⁻¹ * Real.exp (-c * Real.sinh x))
  have hF : ∀ x : ℝ, HasDerivAt F (g x) x := fun x ↦ ((((Real.hasDerivAt_exp _).comp x
    ((Real.hasDerivAt_sinh x).const_mul (-c))).const_mul c⁻¹).neg).congr_deriv
    (by dsimp [g]; field_simp [hc.ne'])
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hterm : ∀ m : ℕ, h * g (((m + 1 : ℕ) : ℝ) * h) ≤
      Real.exp h * (F (((m + 1 : ℕ) : ℝ) * h) - F ((m : ℝ) * h)) := fun m ↦ by
    have hint := intervalIntegral.integral_mono_on (μ := volume)
      (show (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h by push_cast; linarith) intervalIntegrable_const
      ((hg.const_mul (Real.exp h)).intervalIntegrable _ _) fun x hx ↦ by
        set δ := ((m + 1 : ℕ) : ℝ) * h - x
        have hch : Real.cosh (((m + 1 : ℕ) : ℝ) * h) ≤ Real.exp h * Real.cosh x := by
          rw [show ((m + 1 : ℕ) : ℝ) * h = x + δ by dsimp [δ]; ring, Real.cosh_eq, Real.cosh_eq,
            Real.exp_add, neg_add, Real.exp_add]
          nlinarith [Real.exp_le_exp.mpr (show δ ≤ h by dsimp [δ]; push_cast; linarith [hx.1]),
            Real.exp_le_exp.mpr (show -δ ≤ h by linarith [sub_nonneg.mpr hx.2]),
            Real.exp_pos x, Real.exp_pos (-x)]
        exact (mul_le_mul hch (Real.exp_le_exp.mpr (show -c * Real.sinh (((m + 1 : ℕ) : ℝ) * h) ≤
          -c * Real.sinh x by nlinarith [Real.sinh_le_sinh.mpr hx.2])) (by positivity)
          (by positivity)).trans_eq (by dsimp [g]; ring)
    rwa [intervalIntegral.integral_const, smul_eq_mul, show ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h =
      h by push_cast; ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hg.intervalIntegrable _ _)]
      at hint
  have hle : h * ∑ k ∈ Finset.range M, g (((k + N + 1 : ℕ) : ℝ) * h) ≤ Real.exp h *
      (F (((M + N : ℕ) : ℝ) * h) - F ((N : ℝ) * h)) := by
    rw [Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range M, h * g (((k + N + 1 : ℕ) : ℝ) * h) ≤
        ∑ k ∈ Finset.range M,
          Real.exp h * (F (((k + N + 1 : ℕ) : ℝ) * h) - F (((k + N : ℕ) : ℝ) * h)) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [show k + N + 1 = (k + N) + 1 by omega]; exact hterm (k + N)
    refine hsum.trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ F (((k + N : ℕ) : ℝ) * h)) M
    rw [Nat.zero_add] at htel
    simpa [Nat.add_right_comm] using htel
  have hbound : h * ∑ k ∈ Finset.range M, g (((k + N + 1 : ℕ) : ℝ) * h) ≤
      Real.exp h * (c⁻¹ * Real.exp (-c * Real.sinh ((N : ℝ) * h))) := hle.trans (by
    have hFM : F (((M + N : ℕ) : ℝ) * h) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (inv_pos.mpr hc).le (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left (by dsimp [F] at *; linarith) (Real.exp_pos h).le)
  rw [← le_div_iff₀' hh] at hbound
  exact (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by dsimp [g, c]; ring_nf)).trans
    (hbound.trans_eq (by dsimp [c]; field_simp [hc.ne', hh.ne']))

/-- Summability of the double-exponential real-line tail series ($\alpha > 0$, $h > 0$). -/
theorem summable_cosh_exp_neg_sinh {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (N : ℕ) :
    Summable fun k : ℕ ↦ Real.cosh (((k + N + 1 : ℕ) : ℝ) * h) *
      Real.exp (-Real.pi * α * Real.sinh (((k + N + 1 : ℕ) : ℝ) * h)) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_cosh_exp_neg_sinh_le hα hh N)

/-- Double-exponential real-line tail-sum bound ($\alpha > 0$, $h > 0$). -/
theorem sum_tail_cosh_exp_neg_sinh_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (N : ℕ) :
    ∑' k : ℕ, Real.cosh (((k + N + 1 : ℕ) : ℝ) * h) *
        Real.exp (-Real.pi * α * Real.sinh (((k + N + 1 : ℕ) : ℝ) * h)) ≤
      (Real.exp h / (Real.pi * α * h)) * Real.exp (-Real.pi * α * Real.sinh ((N : ℝ) * h)) :=
  (summable_cosh_exp_neg_sinh hα hh N).tsum_le_of_sum_le fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (s.sup id + 1))
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
      fun _ _ _ ↦ by positivity).trans (sum_range_cosh_exp_neg_sinh_le hα hh N _)

/-! ### 3. Complex Strip Lower Bounds, Holomorphicity, and Strip Decay -/

private lemma complex_sinh_parts' (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
      (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have h : Complex.sinh z = ((Real.sinh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.cosh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [h]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, and_self]

private lemma norm_sq_complex_cosh' (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  have h : Complex.cosh z = ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp [Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [← Complex.normSq_eq_norm_sq, h, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  nlinarith [Real.cosh_sq' z.re, Real.sin_sq_add_cos_sq z.im]

private lemma norm_complex_cosh_le_cosh_re' (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re :=
  (abs_le_of_sq_le_sq'
    (by rw [norm_sq_complex_cosh', Real.cosh_sq']; linarith [Real.cos_sq_le_one z.im])
    (Real.cosh_pos _).le).2

private lemma cos_ge_of_abs_le' {v d : ℝ} (hv : |v| ≤ d) (hd : d ≤ Real.pi) :
    Real.cos d ≤ Real.cos v := (Real.cos_abs v).symm ▸
  Real.antitoneOn_cos ⟨abs_nonneg v, hv.trans hd⟩ ⟨(abs_nonneg v).trans hv, hd⟩ hv

private lemma abs_sin_of_abs_le {v : ℝ} (hv : |v| ≤ Real.pi / 2) : |Real.sin v| = Real.sin |v| := by
  rcases le_total 0 v with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by rw [abs_of_nonneg h0] at hv; linarith))]
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
      (by rw [abs_of_nonpos h0] at hv; linarith)
    rw [Real.sin_neg] at hs
    rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos (by linarith : Real.sin v ≤ 0)]

/-- Uniform hyperbolic-cosine lower bound on $\overline{\mathcal{D}_d}$ ($0 < d < \pi / 2$). -/
theorem exists_cosh_pi_half_sinh_lower_bound {d : ℝ} (_hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ c_d > 0, ∀ ζ ∈ Quadrature.closedStrip d,
      c_d * Real.cosh (Real.pi / 2 * Real.cos d * Real.sinh ζ.re) ≤
        ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖ := by
  have hpi := Real.pi_pos; set c₀ := Real.cos d
  have hc₀ : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hdπ⟩
  have hc₀_sq : c₀ ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one d, hc₀]
  set θ₀ := Real.pi / 2 * (1 - c₀ ^ 2 / 3); set α₀ := Real.pi / 4 * c₀ ^ 2
  have hα₀ : 0 < α₀ := by dsimp [α₀]; positivity
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; nlinarith [hc₀_sq]
  have hθ₀_lt : θ₀ < Real.pi / 2 := by dsimp [θ₀]; nlinarith [sq_pos_of_pos hc₀]
  have hcos_θ₀ : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₀_lt⟩
  have htanh_α₀ : 0 < Real.tanh α₀ := Real.tanh_eq_sinh_div_cosh α₀ ▸
    div_pos (Real.sinh_pos_iff.mpr hα₀) (Real.cosh_pos α₀)
  refine ⟨min (Real.cos θ₀ / Real.cosh α₀) (Real.tanh α₀),
    lt_min (div_pos hcos_θ₀ (Real.cosh_pos α₀)) htanh_α₀, fun ζ hζ ↦ ?_⟩
  rw [Quadrature.mem_closedStrip_iff] at hζ
  set u := ζ.re; set v := ζ.im; set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hη_re : η.re = Real.pi / 2 * (Real.sinh u * Real.cos v) := by
    simp [η, (complex_sinh_parts' ζ).1, u, v]
  have hη_im : η.im = Real.pi / 2 * (Real.cosh u * Real.sin v) := by
    simp [η, (complex_sinh_parts' ζ).2, u, v]
  have hcos_v : c₀ ≤ Real.cos v := cos_ge_of_abs_le' hζ (by linarith)
  rcases le_or_gt |Real.sinh u| (c₀ / 2) with hsmall | hlarge
  · have hcu : (Real.cosh u * Real.sin v) ^ 2 ≤ (1 - c₀ ^ 2 / 3) ^ 2 := by
      have hsh : Real.sinh u ^ 2 ≤ (c₀ / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsmall 2
      have hsin_sq : Real.sin v ^ 2 ≤ 1 - c₀ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq v, pow_le_pow_left₀ hc₀.le hcos_v 2]
      rw [mul_pow, Real.cosh_sq']; nlinarith [sq_nonneg (Real.sin v), sq_pos_of_pos hc₀]
    have hβ_le : |η.im| ≤ θ₀ := by
      rw [hη_im, abs_mul, abs_of_pos (half_pos hpi)]
      exact mul_le_mul_of_nonneg_left
        ((abs_le_of_sq_le_sq' (by rwa [← sq_abs] at hcu) (by nlinarith [hc₀_sq])).2) (by positivity)
    have harg : |Real.pi / 2 * c₀ * Real.sinh u| ≤ α₀ := by
      rw [abs_mul, abs_mul, abs_of_pos (half_pos hpi), abs_of_pos hc₀]
      have := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ Real.pi / 2 * c₀ by positivity)
      dsimp [α₀]; linarith
    exact ((mul_le_mul (min_le_left _ _) (Real.cosh_le_cosh.mpr (by rwa [abs_of_pos hα₀]))
      (Real.cosh_pos _).le (by positivity)).trans_eq
      (div_mul_cancel₀ _ (Real.cosh_pos α₀).ne')).trans (abs_le_of_sq_le_sq' (by
        rw [norm_sq_complex_cosh']
        nlinarith [pow_le_pow_left₀ hcos_θ₀.le (cos_ge_of_abs_le' hβ_le
          (by linarith [hθ₀_lt, Real.pi_pos])) 2, sq_nonneg (Real.sinh η.re)]) (norm_nonneg _)).2
  · have hα1 : α₀ ≤ |η.re| := by
      rw [hη_re, abs_mul, abs_mul, abs_of_pos (half_pos hpi), abs_of_pos (hc₀.trans_le hcos_v)]
      have := mul_le_mul hlarge.le hcos_v hc₀.le (abs_nonneg _)
      dsimp [α₀]; linarith [mul_le_mul_of_nonneg_left this (half_pos hpi).le]
    have hα2 : |Real.pi / 2 * c₀ * Real.sinh u| ≤ |η.re| := by
      rw [hη_re, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (half_pos hpi),
        abs_of_pos hc₀, abs_of_pos (hc₀.trans_le hcos_v), mul_assoc (Real.pi / 2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (Real.sinh u)]) (by positivity)
    have hsinh : Real.tanh α₀ * Real.cosh |η.re| ≤ Real.sinh |η.re| := by
      rw [← le_div_iff₀ (Real.cosh_pos |η.re|), ← Real.tanh_eq_sinh_div_cosh]
      exact Real.tanh_strictMono.monotone hα1
    exact (mul_le_mul (min_le_right _ _) (Real.cosh_le_cosh.mpr (by rwa [abs_abs]))
      (Real.cosh_pos _).le htanh_α₀.le).trans (hsinh.trans (abs_le_of_sq_le_sq' (by
        rw [norm_sq_complex_cosh', ← sq_abs (Real.sinh η.re), Real.abs_sinh]
        linarith [sq_nonneg (Real.cos η.im)]) (norm_nonneg _)).2)

/-- Nonvanishing of $\cosh(\frac{\pi}{2}\sinh\zeta)$ on $\overline{\mathcal{D}_d}$
($0 < d < \pi / 2$). -/
theorem cosh_pi_half_sinh_ne_zero {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) :
    Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ≠ 0 := fun h0 ↦ by
  obtain ⟨c_d, hc_d, hbound⟩ := exists_cosh_pi_half_sinh_lower_bound hd0 hdπ
  have hge := hbound ζ hζ; rw [h0, norm_zero] at hge
  linarith [mul_pos hc_d (Real.cosh_pos (Real.pi / 2 * Real.cos d * Real.sinh ζ.re))]

private lemma hasStrictDerivAt_deTransform_of_cosh_ne_zero (a b : ℝ) {ζ : ℂ}
    (hcosh : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ≠ 0) :
    HasStrictDerivAt (deTransform a b) (deComplexDeriv a b ζ) ζ := by
  set ηf : ℂ → ℂ := fun w ↦ ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh w
  have hη := (Complex.hasStrictDerivAt_sinh ζ).const_mul ((Real.pi / 2 : ℝ) : ℂ)
  have htanh : HasStrictDerivAt (fun w : ℂ ↦ Complex.tanh (ηf w))
      ((((Real.pi / 2 : ℝ) : ℂ) * Complex.cosh ζ) / Complex.cosh (ηf ζ) ^ 2) ζ := by
    have hdiv := (HasStrictDerivAt.csinh hη).div (HasStrictDerivAt.ccosh hη) hcosh
    rw [show ((fun w : ℂ ↦ Complex.sinh (ηf w)) / fun w : ℂ ↦ Complex.cosh (ηf w)) =
      fun w : ℂ ↦ Complex.tanh (ηf w) by ext w; exact (Complex.tanh_eq_sinh_div_cosh _).symm]
      at hdiv
    refine hdiv.congr_deriv ?_; congr 1
    linear_combination (((Real.pi / 2 : ℝ) : ℂ) * Complex.cosh ζ) *
      Complex.cosh_sq_sub_sinh_sq (ηf ζ)
  refine ((htanh.const_mul (((b - a : ℝ) : ℂ) / 2)).add_const (((b + a : ℝ) : ℂ) / 2)).congr_deriv
    (by rw [deComplexDeriv_def]; dsimp only [ηf]; push_cast; field_simp [hcosh]; ring)

/-- Complex derivative of `deTransform` on $\overline{\mathcal{D}_d}$ ($0 < d < \pi / 2$). -/
theorem hasDerivAt_deTransform {a b d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) :
    HasDerivAt (deTransform a b) (deComplexDeriv a b ζ) ζ :=
  (hasStrictDerivAt_deTransform_of_cosh_ne_zero a b
    (cosh_pi_half_sinh_ne_zero hd0 hdπ hζ)).hasDerivAt

/-- Holomorphicity of `deTransform` on $\mathcal{D}_d$ ($0 < d < \pi / 2$). -/
theorem differentiableOn_deTransform (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    DifferentiableOn ℂ (deTransform a b) (Quadrature.openStrip d) := fun _ hζ ↦
  (hasDerivAt_deTransform hd0 hdπ
    (Quadrature.openStrip_subset_closedStrip d hζ)).differentiableAt.differentiableWithinAt

/-- Continuity of `deTransform` on $\overline{\mathcal{D}_d}$ ($0 < d < \pi / 2$). -/
theorem continuousOn_deTransform_closedStrip (a b : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : ContinuousOn (deTransform a b) (Quadrature.closedStrip d) :=
  fun _ hζ ↦ (hasDerivAt_deTransform hd0 hdπ hζ).continuousAt.continuousWithinAt

/-- Nonvanishing of `deComplexDeriv` on $\overline{\mathcal{D}_d}$ ($a < b$, $0 < d < \pi / 2$). -/
theorem deComplexDeriv_ne_zero {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) : deComplexDeriv a b ζ ≠ 0 := by
  have h2ζ : 2 * ζ ∈ Quadrature.closedStrip (2 * d) := by
    rw [Quadrature.mem_closedStrip_iff] at hζ ⊢
    rw [show (2 * ζ).im = 2 * ζ.im by simp, abs_mul, abs_of_pos two_pos]; linarith
  rw [deComplexDeriv_def]
  exact div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero
    (sub_ne_zero.mpr hab.ne'))) (by simpa using cosh_half_ne_zero (by linarith) (by linarith) h2ζ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (cosh_pi_half_sinh_ne_zero hd0 hdπ hζ)))

private lemma deTransform_sub_left_of_cosh_ne_zero (a b : ℝ) {ζ : ℂ}
    (hcosh : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ≠ 0) : deTransform a b ζ - a =
      ((b - a : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) /
        (2 * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)) := by
  set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  rw [deTransform_def, Complex.tanh_eq_sinh_div_cosh]
  have hexp : Complex.cosh η + Complex.sinh η = Complex.exp η := by
    rw [Complex.cosh, Complex.sinh]; ring
  change ((b - a : ℝ) : ℂ) / 2 * (Complex.sinh η / Complex.cosh η) + ((b + a : ℝ) : ℂ) / 2 - a =
    ((b - a : ℝ) : ℂ) * Complex.exp η / (2 * Complex.cosh η)
  push_cast; field_simp [hcosh]; linear_combination ((b : ℂ) - a) * hexp

private lemma right_sub_deTransform_of_cosh_ne_zero (a b : ℝ) {ζ : ℂ}
    (hcosh : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ≠ 0) :
    (b : ℂ) - deTransform a b ζ =
      ((b - a : ℝ) : ℂ) * Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)) /
        (2 * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)) := by
  have h := deTransform_sub_left_of_cosh_ne_zero (-b) (-a) (ζ := -ζ)
    (by simpa [Complex.sinh_neg, mul_neg] using hcosh)
  rwa [deTransform_reflect, show -deTransform a b ζ - ((-b : ℝ) : ℂ) =
    (b : ℂ) - deTransform a b ζ by push_cast; ring, show -a - -b = b - a by ring,
    Complex.sinh_neg, mul_neg, Complex.cosh_neg] at h

private lemma ratio_deTransform_of_cosh_ne_zero {a b : ℝ} (hab : a < b) {ζ : ℂ}
    (hcosh : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ≠ 0) :
    deTransform a b ζ ≠ a ∧ deTransform a b ζ ≠ b ∧
      (deTransform a b ζ - a) / ((b : ℂ) - deTransform a b ζ) =
        Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) := by
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hl := deTransform_sub_left_of_cosh_ne_zero a b hcosh
  have hr := right_sub_deTransform_of_cosh_ne_zero a b hcosh
  have hd := mul_ne_zero (two_ne_zero' ℂ) hcosh
  refine ⟨sub_ne_zero.mp (hl ▸ div_ne_zero (mul_ne_zero hba (Complex.exp_ne_zero _)) hd),
    fun heq ↦ div_ne_zero (mul_ne_zero hba (Complex.exp_ne_zero _)) hd
      (by rw [← hr, heq, sub_self]), ?_⟩
  rw [hl, hr]; set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hexp : Complex.exp η = Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) * Complex.exp (-η) := by
    rw [← Complex.exp_add]; congr 1; dsimp [η]; push_cast; ring
  field_simp [hba, hcosh, Complex.exp_ne_zero (-η)]; linear_combination hexp

/-- Complex endpoint-product identity for `deComplexDeriv` on $\overline{\mathcal{D}_d}$
($a < b$, $0 < d < \pi / 2$). -/
theorem deComplexDeriv_eq_endpoint_prod {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) : deComplexDeriv a b ζ =
      (Real.pi : ℂ) * Complex.cosh ζ *
        (deTransform a b ζ - a) * ((b : ℂ) - deTransform a b ζ) / ((b : ℂ) - a) := by
  have hcosh := cosh_pi_half_sinh_ne_zero hd0 hdπ hζ
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hexp : Complex.exp η * Complex.exp (-η) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [deTransform_sub_left_of_cosh_ne_zero a b hcosh,
    right_sub_deTransform_of_cosh_ne_zero a b hcosh, deComplexDeriv_def]
  change ((Real.pi * (b - a) : ℝ) : ℂ) * Complex.cosh ζ / (4 * Complex.cosh η ^ 2) =
    (Real.pi : ℂ) * Complex.cosh ζ * (((b - a : ℝ) : ℂ) * Complex.exp η / (2 * Complex.cosh η)) *
      (((b - a : ℝ) : ℂ) * Complex.exp (-η) / (2 * Complex.cosh η)) / ((b : ℂ) - a)
  push_cast; field_simp [hcosh, hba]; linear_combination -4 * Complex.cosh ζ * hexp

private lemma norm_deComplexDeriv_prod_step {a b d C : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) (hC : 0 ≤ C) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d)
    (hlu : ‖deTransform a b ζ - a‖ ≤ C * (b - a))
    (hru : ‖(b : ℂ) - deTransform a b ζ‖ ≤ C * (b - a))
    (hld : ζ.re ≤ 0 → ‖deTransform a b ζ - a‖ ≤
      C * (b - a) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|))
    (hrd : 0 ≤ ζ.re → ‖(b : ℂ) - deTransform a b ζ‖ ≤
      C * (b - a) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|)) :
    ‖deTransform a b ζ - a‖ * ‖(b : ℂ) - deTransform a b ζ‖ ≤
      C ^ 2 * (b - a) ^ 2 * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) ∧
    ‖deComplexDeriv a b ζ‖ = Real.pi * ‖Complex.cosh ζ‖ *
      (‖deTransform a b ζ - a‖ * ‖(b : ℂ) - deTransform a b ζ‖ / (b - a)) := by
  have hba := sub_pos.mpr hab
  refine ⟨(le_total ζ.re 0).elim
    (fun h ↦ (mul_le_mul (hld h) hru (norm_nonneg _) (by positivity)).trans_eq (by ring))
    (fun h ↦ (mul_le_mul hlu (hrd h) (norm_nonneg _) (by positivity)).trans_eq (by ring)), ?_⟩
  rw [deComplexDeriv_eq_endpoint_prod hab hd0 hdπ hζ, mul_assoc ((Real.pi : ℂ) * Complex.cosh ζ),
    mul_div_assoc, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,
    show ‖(b : ℂ) - a‖ = b - a by rw [← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le]]

/-- Double-exponential strip decay of `deTransform` and `deComplexDeriv` on
$\overline{\mathcal{D}_d}$ ($0 < d < \pi / 2$), with constant $C_d > 0$ depending only on $d$. -/
theorem exists_deTransform_strip_decay {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C_d > 0, ∀ {a b : ℝ}, a < b → ∀ {ζ : ℂ}, ζ ∈ Quadrature.closedStrip d →
      ‖deTransform a b ζ - a‖ ≤ C_d * (b - a) ∧ ‖(b : ℂ) - deTransform a b ζ‖ ≤ C_d * (b - a) ∧
      (ζ.re ≤ 0 → ‖deTransform a b ζ - a‖ ≤
        C_d * (b - a) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|)) ∧
      (0 ≤ ζ.re → ‖(b : ℂ) - deTransform a b ζ‖ ≤
        C_d * (b - a) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|)) ∧
      ‖deComplexDeriv a b ζ‖ ≤ Real.pi * C_d ^ 2 * (b - a) * Real.cosh ζ.re *
        Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) := by
  obtain ⟨c_d, hc_d, hcosh_lb⟩ := exists_cosh_pi_half_sinh_lower_bound hd0 hdπ
  set C_d := 1 + c_d⁻¹
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hl : ∀ {a' b' : ℝ}, a' < b' → ∀ {w : ℂ}, w ∈ Quadrature.closedStrip d → w.re ≤ 0 →
      ‖deTransform a' b' w - a'‖ ≤
        c_d⁻¹ * (b' - a') * Real.exp (-Real.pi * Real.cos d * |Real.sinh w.re|) := by
    intro a' b' hab' w hw hw_re; have hba' := sub_pos.mpr hab'
    have hη_re : (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh w).re ≤
        -(Real.pi / 2 * Real.cos d * |Real.sinh w.re|) := by
      have hre : (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh w).re =
          Real.pi / 2 * (Real.sinh w.re * Real.cos w.im) := by simp [(complex_sinh_parts' w).1]
      rw [hre, abs_of_nonpos (by simpa using Real.sinh_le_sinh.mpr hw_re)]
      nlinarith [mul_le_mul_of_nonneg_right (cos_ge_of_abs_le' (Quadrature.mem_closedStrip_iff.mp
        hw) (by linarith [Real.pi_pos])) (show 0 ≤ -Real.sinh w.re by
          linarith [Real.sinh_le_sinh.mpr hw_re, Real.sinh_zero]), Real.pi_pos]
    have h2c : Real.exp (Real.pi / 2 * Real.cos d * |Real.sinh w.re|) ≤
        2 * Real.cosh (Real.pi / 2 * Real.cos d * Real.sinh w.re) := by
      rw [← Real.cosh_abs, abs_mul, abs_mul, abs_of_pos (half_pos Real.pi_pos),
        abs_of_pos hcos_d, Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi / 2 * Real.cos d * |Real.sinh w.re|))]
    rw [deTransform_sub_left_of_cosh_ne_zero a' b' (cosh_pi_half_sinh_ne_zero hd0 hdπ hw),
      norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hba'.le,
      Complex.norm_exp, Complex.norm_ofNat]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hη_re)
      hba'.le) (by positivity) ((mul_le_mul_of_nonneg_left h2c hc_d.le).trans
        (by linarith [mul_le_mul_of_nonneg_left (hcosh_lb w hw) zero_le_two]))).trans_eq ?_
    rw [show -Real.pi * Real.cos d * |Real.sinh w.re| = -(Real.pi / 2 * Real.cos d *
      |Real.sinh w.re|) - (Real.pi / 2 * Real.cos d * |Real.sinh w.re|) by ring, Real.exp_sub]
    field_simp [hc_d.ne', (Real.exp_pos _).ne']
  have hr : ∀ {a' b' : ℝ}, a' < b' → ∀ {w : ℂ}, w ∈ Quadrature.closedStrip d → 0 ≤ w.re →
      ‖(b' : ℂ) - deTransform a' b' w‖ ≤
        c_d⁻¹ * (b' - a') * Real.exp (-Real.pi * Real.cos d * |Real.sinh w.re|) := by
    intro a' b' hab' w hw hr0
    have h := hl (neg_lt_neg hab') (w := -w) (by simpa [Quadrature.mem_closedStrip_iff] using hw)
      (by simp; linarith)
    rwa [deTransform_reflect, show -deTransform a' b' w - ((-b' : ℝ) : ℂ) =
      (b' : ℂ) - deTransform a' b' w by push_cast; ring, show -a' - -b' = b' - a' by ring,
      neg_re, Real.sinh_neg, abs_neg] at h
  have hlu : ∀ {a' b' : ℝ}, a' < b' → ∀ {w : ℂ}, w ∈ Quadrature.closedStrip d →
      ‖deTransform a' b' w - a'‖ ≤ C_d * (b' - a') := fun {a' b'} hab' {w} hw ↦ by
    have hba' := sub_pos.mpr hab'
    have he1 : Real.exp (-Real.pi * Real.cos d * |Real.sinh w.re|) ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith [show 0 ≤ Real.pi * Real.cos d * |Real.sinh w.re| by positivity])
    rcases le_total w.re 0 with hre | hre
    · exact (hl hab' hw hre).trans
        ((mul_le_mul_of_nonneg_left he1 (by positivity)).trans (by dsimp [C_d]; nlinarith))
    · have htri := norm_sub_le ((b' : ℂ) - a') ((b' : ℂ) - deTransform a' b' w)
      rw [show ((b' : ℂ) - a') - ((b' : ℂ) - deTransform a' b' w) =
          deTransform a' b' w - a' by ring, ← ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hba'.le] at htri
      have hrb := (hr hab' hw hre).trans (mul_le_of_le_one_right (by positivity) he1)
      dsimp [C_d]; linarith
  refine ⟨C_d, by dsimp [C_d]; positivity, fun {a b} hab {ζ} hζ ↦ ?_⟩
  have hba := sub_pos.mpr hab; have hCd_ge : c_d⁻¹ ≤ C_d := by dsimp [C_d]; linarith
  have hl_u := hlu hab hζ
  have hr_u : ‖(b : ℂ) - deTransform a b ζ‖ ≤ C_d * (b - a) := by
    have h := hlu (neg_lt_neg hab) (w := -ζ) (by simpa [Quadrature.mem_closedStrip_iff] using hζ)
    rwa [deTransform_reflect, show -deTransform a b ζ - ((-b : ℝ) : ℂ) =
      (b : ℂ) - deTransform a b ζ by push_cast; ring, show -a - -b = b - a by ring] at h
  have hl_d : ζ.re ≤ 0 → ‖deTransform a b ζ - a‖ ≤
      C_d * (b - a) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) := fun h ↦
    (hl hab hζ h).trans (by gcongr)
  have hr_d : 0 ≤ ζ.re → ‖(b : ℂ) - deTransform a b ζ‖ ≤
      C_d * (b - a) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) := fun h ↦
    (hr hab hζ h).trans (by gcongr)
  obtain ⟨hprod, hnorm⟩ :=
    norm_deComplexDeriv_prod_step hab hd0 hdπ (by dsimp [C_d]; positivity) hζ hl_u hr_u hl_d hr_d
  refine ⟨hl_u, hr_u, hl_d, hr_d, hnorm ▸ (mul_le_mul (mul_le_mul_of_nonneg_left
    (norm_complex_cosh_le_cosh_re' ζ) Real.pi_pos.le) (div_le_div_of_nonneg_right hprod hba.le)
    (by positivity) (by positivity)).trans_eq (by field_simp [hba.ne'])⟩

/-- Weighted pullback decay on $\mathcal{D}_d$ under endpoint algebraic singularities. -/
theorem exists_norm_mul_deComplexDeriv_le_of_endpoint_rpow {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : ∃ C_d > 0, ∀ {a b α L : ℝ} {f : ℂ → ℂ},
      a < b → 0 < α → 0 ≤ L →
      (∀ z ∈ deDomain a b d, ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1)) →
      ∀ {ζ : ℂ}, ζ ∈ Quadrature.openStrip d → ‖f (deTransform a b ζ) * deComplexDeriv a b ζ‖ ≤
        Real.pi * C_d ^ (2 * α) * L * (b - a) ^ (2 * α - 1) * Real.cosh ζ.re *
          Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|) := by
  obtain ⟨C_d, hCd, hdecay⟩ := exists_deTransform_strip_decay hd0 hdπ
  refine ⟨C_d, hCd, fun {a b α L f} hab hα hL hf {ζ} hζ ↦ ?_⟩
  have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
  obtain ⟨hl_u, hr_u, hl_d, hr_d, _⟩ := hdecay hab hζ_cl
  obtain ⟨hne_a, hne_b, _⟩ :=
    ratio_deTransform_of_cosh_ne_zero hab (cosh_pi_half_sinh_ne_zero hd0 hdπ hζ_cl)
  obtain ⟨hprod, hnorm⟩ :=
    norm_deComplexDeriv_prod_step hab hd0 hdπ hCd.le hζ_cl hl_u hr_u hl_d hr_d
  have hba := sub_pos.mpr hab; set z := deTransform a b ζ
  have hcore := rpow_endpoint_pullback_step hL (norm_pos_iff.mpr (sub_ne_zero.mpr hne_a))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne_b.symm)) hCd.le hba hα (Real.exp_pos _).le hprod
  rw [← Real.exp_mul, show -Real.pi * Real.cos d * |Real.sinh ζ.re| * α =
    -Real.pi * α * Real.cos d * |Real.sinh ζ.re| by ring] at hcore
  rw [norm_mul, hnorm, show ‖f z‖ * (Real.pi * ‖Complex.cosh ζ‖ *
      (‖z - a‖ * ‖(b : ℂ) - z‖ / (b - a))) =
    Real.pi * ‖Complex.cosh ζ‖ * (‖f z‖ * (‖z - a‖ * ‖(b : ℂ) - z‖ / (b - a))) by ring]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_complex_cosh_le_cosh_re' ζ) Real.pi_pos.le)
    ((mul_le_mul_of_nonneg_right (hf z ⟨ζ, hζ, rfl⟩) (by positivity)).trans hcore)
    (by positivity) (by positivity)).trans_eq (by ring)

/-! ### 4. Planar Domain Topology, Closure Formula, and Hyperbola Characterization -/

/-- Openness of `deDomain a b d` ($a < b$, $0 < d < \pi / 2$). -/
theorem isOpen_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsOpen (deDomain a b d) := by
  rw [deDomain_def, isOpen_iff_mem_nhds]; rintro _ ⟨ζ, hζ, rfl⟩
  have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
  rw [← (hasStrictDerivAt_deTransform_of_cosh_ne_zero a b
    (cosh_pi_half_sinh_ne_zero hd0 hdπ hζ_cl)).map_nhds_eq
      (deComplexDeriv_ne_zero hab hd0 hdπ hζ_cl)]
  exact Filter.image_mem_map ((Quadrature.isOpen_openStrip d).mem_nhds hζ)

/-- Connectedness of `deDomain a b d` ($0 < d < \pi / 2$). -/
theorem isConnected_deDomain (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsConnected (deDomain a b d) := by
  have hconv : Convex ℝ (Quadrature.openStrip d) := fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
    rw [Quadrature.mem_openStrip_iff] at hz₁ hz₂ ⊢
    simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have htri : |c₁ * z₁.im + c₂ * z₂.im| ≤ c₁ * |z₁.im| + c₂ * |z₂.im| := by
      simpa [abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using
        abs_add_le (c₁ * z₁.im) (c₂ * z₂.im)
    rcases hc₁.eq_or_lt with rfl | hc₁'
    · simpa [show c₂ = 1 by linarith] using hz₂
    · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ hc₁')
        (mul_le_mul_of_nonneg_left hz₂.le hc₂),
        show c₁ * d + c₂ * d = d by rw [← add_mul, hsum, one_mul]]
  exact (hconv.isConnected ⟨0, by simpa using hd0⟩).image _
    ((continuousOn_deTransform_closedStrip a b hd0 hdπ).mono
      (Quadrature.openStrip_subset_closedStrip d))

/-- Boundedness of `deDomain a b d` ($a < b$, $0 < d < \pi / 2$). -/
theorem isBounded_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    Bornology.IsBounded (deDomain a b d) := by
  obtain ⟨C_d, _, hdecay⟩ := exists_deTransform_strip_decay hd0 hdπ
  refine (Metric.isBounded_closedBall (x := (a : ℂ)) (r := C_d * (b - a))).subset ?_
  rintro _ ⟨ζ, hζ, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]
  exact (hdecay hab (Quadrature.openStrip_subset_closedStrip d hζ)).1

/-- Inclusion $(a, b) \subseteq \psi^{\mathrm{DE}}(\mathcal{D}_d)$ ($a < b$, $0 < d$). -/
theorem Ioo_subset_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) :
    ((↑) : ℝ → ℂ) '' Ioo a b ⊆ deDomain a b d := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(deInv a b t : ℂ), by simpa [Quadrature.mem_openStrip_iff] using hd0,
    by rw [deTransform_ofReal, deReal_deInv hab ht]⟩

/-- `deTransform a b` maps $\overline{\mathcal{D}_d}$ into
$\overline{\psi^{\mathrm{DE}}(\mathcal{D}_d)}$ ($0 < d < \pi / 2$). -/
theorem deTransform_mapsTo_closure (a b : ℝ) {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    MapsTo (deTransform a b) (Quadrature.closedStrip d) (closure (deDomain a b d)) := by
  intro ζ hζ; rw [Quadrature.mem_closedStrip_iff] at hζ
  let u : ℕ → ℂ := fun n ↦ (ζ.re : ℂ) + (((1 - 1 / ((n : ℝ) + 1)) * ζ.im : ℝ) : ℂ) * I
  have hu_mem : ∀ n : ℕ, u n ∈ Quadrature.openStrip d := fun n ↦ by
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 1) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hlt : 1 - 1 / ((n : ℝ) + 1) < 1 := sub_lt_self _ (by positivity)
    have him : (u n).im = (1 - 1 / ((n : ℝ) + 1)) * ζ.im := by
      simp only [u, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
        add_zero, zero_add]
    rw [Quadrature.mem_openStrip_iff, him, abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left hζ h0).trans_lt (by nlinarith)
  have hu_lim : Tendsto u atTop (𝓝 ζ) := by
    have h : Tendsto (fun n : ℕ ↦ (((1 - 1 / ((n : ℝ) + 1)) * ζ.im : ℝ) : ℂ) * I) atTop
        (𝓝 ((((1 - 0) * ζ.im : ℝ) : ℂ) * I)) :=
      ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const ζ.im)).mul
        tendsto_const_nhds
    have hadd : Tendsto u atTop (𝓝 ((ζ.re : ℂ) + (((1 - 0) * ζ.im : ℝ) : ℂ) * I)) :=
      tendsto_const_nhds.add h
    simpa [Complex.re_add_im] using hadd
  exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ deTransform a b (u n), fun n ↦ ⟨u n, hu_mem n, rfl⟩,
    (continuousOn_deTransform_closedStrip a b hd0 hdπ ζ hζ).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun n ↦
        Quadrature.openStrip_subset_closedStrip d (hu_mem n)⟩)⟩

/-- Exact closure identity
$\overline{\psi^{\mathrm{DE}}(\mathcal{D}_d)} =
\psi^{\mathrm{DE}}(\overline{\mathcal{D}_d}) \cup \{a, b\}$ ($a < b$, $0 < d < \pi / 2$). -/
theorem closure_deDomain_eq {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    closure (deDomain a b d) =
      deTransform a b '' Quadrature.closedStrip d ∪ {(a : ℂ), (b : ℂ)} := by
  apply Subset.antisymm
  · intro z hz
    rcases eq_or_ne z a with rfl | hza; · exact Or.inr (by simp)
    rcases eq_or_ne z b with rfl | hzb; · exact Or.inr (by simp)
    left; obtain ⟨C_d, _, hdecay⟩ := exists_deTransform_strip_decay hd0 hdπ
    have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
    set ε := min ‖z - a‖ ‖(b : ℂ) - z‖ / 2
    have hε : 0 < ε := half_pos (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hzb.symm)))
    obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hz
    choose ζ hζ_mem hζ_eq using hw_mem; obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hw_lim ε hε
    set M := max 0 (Real.log (C_d * (b - a) / ε) / (Real.pi * Real.cos d))
    have hseq_K : ∀ k : ℕ, ζ (k + N₀) ∈ Quadrature.closedStrip d ∩
        Metric.closedBall (0 : ℂ) (M + d) := fun k ↦ by
      set n := k + N₀; have hζ_cl := Quadrature.openStrip_subset_closedStrip d (hζ_mem n)
      have hdist : ‖deTransform a b (ζ n) - z‖ < ε := by
        simpa [dist_eq_norm, hζ_eq n] using hN₀ n (Nat.le_add_left N₀ k)
      have hza_ge : ε ≤ ‖deTransform a b (ζ n) - a‖ := by
        have := norm_add_le (z - deTransform a b (ζ n)) (deTransform a b (ζ n) - a)
        rw [sub_add_sub_cancel, norm_sub_rev z (deTransform a b (ζ n))] at this
        linarith [show 2 * ε ≤ ‖z - a‖ by dsimp [ε]; linarith [min_le_left ‖z - a‖ ‖(b : ℂ) - z‖]]
      have hbz_ge : ε ≤ ‖(b : ℂ) - deTransform a b (ζ n)‖ := by
        have := norm_add_le ((b : ℂ) - deTransform a b (ζ n)) (deTransform a b (ζ n) - z)
        rw [sub_add_sub_cancel] at this
        linarith [show 2 * ε ≤ ‖(b : ℂ) - z‖ by
          dsimp [ε]; linarith [min_le_right ‖z - a‖ ‖(b : ℂ) - z‖]]
      obtain ⟨_, _, hl_d, hr_d, _⟩ := hdecay hab hζ_cl
      have hsh : |Real.sinh (ζ n).re| ≤ M := by
        have hm' := mul_le_mul_of_nonneg_right ((le_total (ζ n).re 0).elim
          (fun h ↦ hza_ge.trans (hl_d h)) (fun h ↦ hbz_ge.trans (hr_d h)))
          (Real.exp_pos (Real.pi * Real.cos d * |Real.sinh (ζ n).re|)).le
        rw [mul_assoc (C_d * (b - a)), ← Real.exp_add, show -Real.pi * Real.cos d *
          |Real.sinh (ζ n).re| + Real.pi * Real.cos d * |Real.sinh (ζ n).re| = 0 by ring,
          Real.exp_zero, mul_one, mul_comm ε] at hm'
        have hlog := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hε).mpr hm')
        rw [Real.log_exp] at hlog
        exact ((le_div_iff₀' (mul_pos Real.pi_pos hcos_d)).mpr hlog).trans (le_max_right 0 _)
      refine ⟨hζ_cl, ?_⟩; rw [Metric.mem_closedBall, dist_zero_right, ← Complex.re_add_im (ζ n)]
      exact (norm_add_le _ _).trans (add_le_add
        (by simpa [Complex.norm_real] using (abs_le_abs_sinh (ζ n).re).trans hsh)
        (by simpa [norm_mul] using Quadrature.mem_closedStrip_iff.mp hζ_cl))
    obtain ⟨ζ_star, hζ_star, φ, hφ_mono, hφ_lim⟩ := ((isCompact_closedBall (0 : ℂ)
      (M + d)).inter_left (Quadrature.isClosed_closedStrip d)).tendsto_subseq hseq_K
    refine ⟨ζ_star, hζ_star.1, tendsto_nhds_unique
      ((continuousOn_deTransform_closedStrip a b hd0 hdπ ζ_star hζ_star.1).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun k ↦ (hseq_K (φ k)).1⟩))
      ((hw_lim.comp (StrictMono.tendsto_atTop fun i j hij ↦
        Nat.add_lt_add_right (hφ_mono hij) N₀)).congr fun k ↦ (hζ_eq (φ k + N₀)).symm)⟩
  · rintro z (⟨ζ, hζ, rfl⟩ | hpair)
    · exact deTransform_mapsTo_closure a b hd0 hdπ hζ
    · rcases hpair with rfl | rfl
      · exact mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ (deReal a b (-(n : ℝ)) : ℂ),
          fun _ ↦ Ioo_subset_deDomain hab hd0 ⟨_, deReal_mem_Ioo hab _, rfl⟩,
          (Complex.continuous_ofReal.tendsto a).comp ((tendsto_deReal_atBot a b).comp
            (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))⟩
      · exact mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ (deReal a b (n : ℝ) : ℂ),
          fun _ ↦ Ioo_subset_deDomain hab hd0 ⟨_, deReal_mem_Ioo hab _, rfl⟩,
          (Complex.continuous_ofReal.tendsto b).comp
            ((tendsto_deReal_atTop a b).comp tendsto_natCast_atTop_atTop)⟩

private lemma abs_arg_exp_le_abs_im (η : ℂ) : |Complex.arg (Complex.exp η)| ≤ |η.im| := by
  rcases lt_or_ge Real.pi |η.im| with hgt | hle
  · exact (Complex.abs_arg_le_pi _).trans hgt.le
  · obtain ⟨hlow, hhigh⟩ := abs_le.mp hle
    rcases eq_or_lt_of_le hlow with heq | hlt
    · rw [← heq, abs_neg, abs_of_pos Real.pi_pos]; exact Complex.abs_arg_le_pi _
    · rw [show Complex.arg (Complex.exp η) = η.im by
        simpa [Complex.log_im] using congr_arg Complex.im (Complex.log_exp hlt hhigh)]

private lemma hyperbola_bound_of_mem_closedStrip {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    let z := deTransform a b ζ
    z ≠ a ∧ z ≠ b ∧ Complex.arg ((z - a) / ((b : ℂ) - z)) ^ 2 / Real.sin d ^ 2 -
      Real.log ‖(z - a) / ((b : ℂ) - z)‖ ^ 2 / Real.cos d ^ 2 ≤
        Real.pi ^ 2 * Real.cosh ζ.re ^ 2 * (Real.sin ζ.im ^ 2 / Real.sin d ^ 2 - 1) +
          Real.pi ^ 2 := by
  intro z; obtain ⟨hne_a, hne_b, hrat⟩ :=
    ratio_deTransform_of_cosh_ne_zero hab (cosh_pi_half_sinh_ne_zero hd0 hdπ hζ)
  refine ⟨hne_a, hne_b, ?_⟩; rw [Quadrature.mem_closedStrip_iff] at hζ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hlog : Real.log ‖(z - a) / ((b : ℂ) - z)‖ = Real.pi * (Real.sinh ζ.re * Real.cos ζ.im) := by
    rw [hrat, Complex.norm_exp, Real.log_exp]; simp [(complex_sinh_parts' ζ).1]
  have harg_sq : Complex.arg ((z - a) / ((b : ℂ) - z)) ^ 2 ≤
      (Real.pi * (Real.cosh ζ.re * Real.sin ζ.im)) ^ 2 := by
    rw [hrat]; have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_arg_exp_le_abs_im ((Real.pi : ℂ) * Complex.sinh ζ)) 2
    rw [sq_abs, sq_abs] at h1; simpa [(complex_sinh_parts' ζ).2] using h1
  have ht1 : Complex.arg ((z - a) / ((b : ℂ) - z)) ^ 2 / Real.sin d ^ 2 ≤
      Real.pi ^ 2 * Real.cosh ζ.re ^ 2 * (Real.sin ζ.im ^ 2 / Real.sin d ^ 2) :=
    (div_le_div_of_nonneg_right harg_sq (sq_nonneg _)).trans_eq (by ring)
  have ht2 : Real.pi ^ 2 * Real.sinh ζ.re ^ 2 ≤
      Real.log ‖(z - a) / ((b : ℂ) - z)‖ ^ 2 / Real.cos d ^ 2 := by
    rw [hlog, le_div_iff₀ (sq_pos_of_pos hcos_d)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcos_d.le
      (cos_ge_of_abs_le' hζ (by linarith [Real.pi_pos])) 2)
      (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (Real.sinh ζ.re)))]
  linarith [show Real.pi ^ 2 * Real.cosh ζ.re ^ 2 - Real.pi ^ 2 * Real.sinh ζ.re ^ 2 = Real.pi ^ 2
    by linear_combination Real.pi ^ 2 * Real.cosh_sq_sub_sinh_sq ζ.re]

private lemma eq_of_mobius_ratio_eq' {a b : ℝ} (hab : a < b) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ b) (hz₂ : z₂ ≠ b)
    (hratio : (z₁ - a) / ((b : ℂ) - z₁) = (z₂ - a) / ((b : ℂ) - z₂)) : z₁ = z₂ := by
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [div_eq_div_iff (sub_ne_zero.mpr hz₁.symm) (sub_ne_zero.mpr hz₂.symm)] at hratio
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((b : ℂ) - a) * (z₁ - z₂) = 0 by
    linear_combination hratio)).resolve_left hba)

/-- Explicit planar hyperbola characterization of `deDomain a b d` ($a < b$, $0 < d < \pi / 2$). -/
theorem mem_deDomain_iff {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {z : ℂ} : z ∈ deDomain a b d ↔ z ≠ a ∧ z ≠ b ∧
      Complex.arg ((z - a) / ((b : ℂ) - z)) ^ 2 / Real.sin d ^ 2 -
        Real.log ‖(z - a) / ((b : ℂ) - z)‖ ^ 2 / Real.cos d ^ 2 < Real.pi ^ 2 := by
  have hsin_d : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨hne_a, hne_b, hbd⟩ :=
      hyperbola_bound_of_mem_closedStrip hab hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)
    have hζ_im := Quadrature.mem_openStrip_iff.mp hζ
    have h1 : |Real.sin ζ.im| < Real.sin d := by
      rw [abs_sin_of_abs_le (hζ_im.le.trans hdπ.le)]
      exact Real.strictMonoOn_sin ⟨by linarith [abs_nonneg ζ.im, Real.pi_pos], hζ_im.le.trans
        hdπ.le⟩ ⟨by linarith [Real.pi_pos], hdπ.le⟩ hζ_im
    have hdiv := (div_lt_one (sq_pos_of_pos hsin_d)).mpr
      (by simpa [sq_abs] using pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero)
    exact ⟨hne_a, hne_b, hbd.trans_lt (by
      linarith [mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos Real.pi_pos)
        (sq_pos_of_pos (Real.cosh_pos ζ.re))) (sub_neg.mpr hdiv)])⟩
  · rintro ⟨hza, hzb, hhyp⟩; set w := (z - a) / ((b : ℂ) - z)
    have hw0 : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb.symm)
    set X := Real.log ‖w‖; set Y := Complex.arg w
    have hw_exp : Complex.exp ((X : ℂ) + (Y : ℂ) * I) = w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw0),
        Complex.norm_mul_exp_arg_mul_I]
    suffices ∃ u v : ℝ, |v| < d ∧ Real.pi * (Real.sinh u * Real.cos v) = X ∧
        Real.pi * (Real.cosh u * Real.sin v) = Y by
      obtain ⟨u, v, hv, huX, hvY⟩ := this; set ζ : ℂ := (u : ℂ) + (v : ℂ) * I
      have hζ_mem : ζ ∈ Quadrature.openStrip d := by
        simpa [Quadrature.mem_openStrip_iff, ζ] using hv
      obtain ⟨_, hne_b, hrat⟩ := ratio_deTransform_of_cosh_ne_zero hab
        (cosh_pi_half_sinh_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ_mem))
      refine ⟨ζ, hζ_mem, eq_of_mobius_ratio_eq' hab hne_b hzb ?_⟩
      rw [hrat, show (Real.pi : ℂ) * Complex.sinh ζ = (X : ℂ) + (Y : ℂ) * I by
        apply Complex.ext <;> simp [(complex_sinh_parts' ζ).1, (complex_sinh_parts' ζ).2, ζ,
          huX, hvY], hw_exp]
    rcases eq_or_ne Y 0 with hY0 | hY0
    · exact ⟨Real.arsinh (X / Real.pi), 0, by simpa using hd0,
        by rw [Real.cos_zero, mul_one, Real.sinh_arsinh, mul_div_cancel₀ _ Real.pi_ne_zero],
        by rw [Real.sin_zero, mul_zero, mul_zero, hY0]⟩
    · let P : ℝ → ℝ := fun s ↦ Real.pi ^ 2 * s ^ 2 - (Real.pi ^ 2 + X ^ 2 + Y ^ 2) * s + Y ^ 2
      have hPd : P (Real.sin d ^ 2) < 0 := by
        have hid : P (Real.sin d ^ 2) = Real.sin d ^ 2 * Real.cos d ^ 2 *
            (Y ^ 2 / Real.sin d ^ 2 - X ^ 2 / Real.cos d ^ 2 - Real.pi ^ 2) := by
          dsimp [P]; field_simp [(sq_pos_of_pos hsin_d).ne', (sq_pos_of_pos hcos_d).ne']
          linear_combination (Real.pi ^ 2 * Real.sin d ^ 2 - Y ^ 2) * Real.sin_sq_add_cos_sq d
        rw [hid]; exact mul_neg_of_pos_of_neg
          (mul_pos (sq_pos_of_pos hsin_d) (sq_pos_of_pos hcos_d)) (by linarith)
      obtain ⟨s, hs_mem, hPs⟩ := intermediate_value_Icc' (sq_nonneg (Real.sin d))
        (by dsimp [P]; fun_prop) ⟨hPd.le, by dsimp [P]; nlinarith [sq_pos_of_ne_zero hY0]⟩
      have hs0 : 0 < s := hs_mem.1.lt_of_ne' fun h0 ↦ by
        rw [h0] at hPs; dsimp [P] at hPs; nlinarith [sq_pos_of_ne_zero hY0]
      have hs_lt : s < Real.sin d ^ 2 := hs_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hPs; linarith
      set r := Real.sqrt s; have hr0 : 0 < r := Real.sqrt_pos.mpr hs0
      have harcsin : Real.arcsin r < d := (Real.arcsin_sin (by linarith [Real.pi_pos]) hdπ.le) ▸
        Real.arcsin_lt_arcsin (by linarith)
          ((Real.sqrt_sq hsin_d.le) ▸ Real.sqrt_lt_sqrt hs0.le hs_lt) (Real.sin_le_one d)
      set v := if 0 < Y then Real.arcsin r else -Real.arcsin r
      have hv_abs : |v| < d := by
        dsimp [v]; split_ifs <;> simp [abs_of_pos (Real.arcsin_pos.mpr hr0), harcsin]
      have hsin_v : Real.sin v = if 0 < Y then r else -r := by
        dsimp [v]
        have hsr := Real.sin_arcsin (by linarith)
          (((Real.sqrt_sq hsin_d.le) ▸ Real.sqrt_lt_sqrt hs0.le hs_lt).le.trans (Real.sin_le_one d))
        split_ifs
        · exact hsr
        · rw [Real.sin_neg, hsr]
      have hsin_v_sq : Real.sin v ^ 2 = s := by
        rw [hsin_v]; split_ifs <;> simp [r, Real.sq_sqrt hs0.le]
      have hcos_v : 0 < Real.cos v :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hv_abs], by linarith [abs_lt.mp hv_abs]⟩
      set u := Real.arsinh (X / (Real.pi * Real.cos v))
      refine ⟨u, v, hv_abs,
        by rw [Real.sinh_arsinh]; field_simp [Real.pi_ne_zero, hcos_v.ne'], ?_⟩
      have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (hs_lt.trans_le (Real.sin_sq_le_one d)).ne'
      have hsq : (Real.pi * (Real.cosh u * Real.sin v)) ^ 2 = Y ^ 2 := by
        calc (Real.pi * (Real.cosh u * Real.sin v)) ^ 2
          _ = Real.pi ^ 2 * (1 + X ^ 2 / (Real.pi ^ 2 * (1 - s))) * s := by
              rw [show (Real.pi * (Real.cosh u * Real.sin v)) ^ 2 =
                Real.pi ^ 2 * Real.cosh u ^ 2 * Real.sin v ^ 2 by ring, Real.cosh_sq',
                Real.sinh_arsinh, hsin_v_sq, div_pow, mul_pow,
                show Real.cos v ^ 2 = 1 - s by linarith [Real.sin_sq_add_cos_sq v, hsin_v_sq]]
          _ = (Real.pi ^ 2 * (1 - s) + X ^ 2) * s / (1 - s) := by field_simp [Real.pi_ne_zero, h1s]
          _ = Y ^ 2 := by rw [div_eq_iff h1s]; dsimp [P] at hPs; linarith
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun hneg ↦ ?_
      have hsinY : 0 < Real.sin v * Y := by
        rw [hsin_v]; split_ifs with hYp
        · exact mul_pos hr0 hYp
        · have hYn : Y < 0 := (le_of_not_gt hYp).lt_of_ne hY0; nlinarith
      have hsame : 0 < (Real.pi * (Real.cosh u * Real.sin v)) * Y := by
        linarith [mul_pos (mul_pos Real.pi_pos (Real.cosh_pos u)) hsinY]
      rw [hneg] at hsame; nlinarith [sq_pos_of_ne_zero hY0]

/-! ### 5. Punctured Disks and Refutation of Global Star-Shapedness -/

/-- Left endpoint exclusion $a \notin \psi^{\mathrm{DE}}(\mathcal{D}_d)$. -/
theorem left_notMem_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    (a : ℂ) ∉ deDomain a b d := fun h ↦ ((mem_deDomain_iff hab hd0 hdπ).mp h).1 rfl

/-- Right endpoint exclusion $b \notin \psi^{\mathrm{DE}}(\mathcal{D}_d)$. -/
theorem right_notMem_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    (b : ℂ) ∉ deDomain a b d := fun h ↦ ((mem_deDomain_iff hab hd0 hdπ).mp h).2.1 rfl

/-- Strict positivity of `dePuncturedRadius a b d` for $a < b$. -/
theorem dePuncturedRadius_pos {a b : ℝ} (hab : a < b) (d : ℝ) : 0 < dePuncturedRadius a b d := by
  rw [dePuncturedRadius_def]; dsimp only; have := sub_pos.mpr hab; positivity

/-- Inclusion $B(a, \delta_d) \setminus \{a\} \subseteq \psi^{\mathrm{DE}}(\mathcal{D}_d)$
($a < b$, $0 < d < \pi / 2$). -/
theorem puncturedBall_left_subset_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    Metric.ball (a : ℂ) (dePuncturedRadius a b d) \ {(a : ℂ)} ⊆ deDomain a b d := by
  intro z ⟨hz_ball, hza_set⟩; have hza : z ≠ a := mem_singleton_iff.mp.mt hza_set
  rw [Metric.mem_ball, dist_eq_norm, dePuncturedRadius_def] at hz_ball; dsimp only at hz_ball
  set r := Real.exp (-Real.pi * Real.cos d ^ 2 / Real.sin d)
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbz : (b - a) / (1 + r) < ‖(b : ℂ) - z‖ := by
    have htri := norm_add_le ((b : ℂ) - z) (z - a)
    rw [show ((b : ℂ) - z) + (z - a) = ((b - a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hba.le] at htri
    linarith [show b - a - r / (1 + r) * (b - a) = (b - a) / (1 + r) by
      field_simp [show 1 + r ≠ 0 by positivity]; ring]
  have hzb : z ≠ b := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hbz; linarith [div_pos hba (show 0 < 1 + r by positivity)]
  set w := (z - a) / ((b : ℂ) - z)
  have hw_lt : ‖w‖ < r := (norm_div (z - a) ((b : ℂ) - z) ▸ div_lt_div₀ hz_ball hbz.le
    (by positivity) (div_pos hba (by positivity))).trans_eq
    (by field_simp [hba.ne', show 1 + r ≠ 0 by positivity])
  have hdiv :
      Real.pi ^ 2 * Real.cos d ^ 2 / Real.sin d ^ 2 < Real.log ‖w‖ ^ 2 / Real.cos d ^ 2 := by
    have hlog := Real.log_lt_log (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hza)
      (sub_ne_zero.mpr hzb.symm))) hw_lt
    rw [Real.log_exp] at hlog
    have hneg : Real.pi * Real.cos d ^ 2 / Real.sin d < -Real.log ‖w‖ := by
      linarith [show -Real.pi * Real.cos d ^ 2 / Real.sin d =
        -(Real.pi * Real.cos d ^ 2 / Real.sin d) by ring]
    have hpow := pow_lt_pow_left₀ hneg (by positivity) two_ne_zero; rw [neg_sq] at hpow
    exact (show Real.pi ^ 2 * Real.cos d ^ 2 / Real.sin d ^ 2 = (Real.pi * Real.cos d ^ 2 /
      Real.sin d) ^ 2 / Real.cos d ^ 2 by field_simp [hsin.ne', hcos.ne']) ▸
      div_lt_div_of_pos_right hpow (sq_pos_of_pos hcos)
  have hid : Real.pi ^ 2 / Real.sin d ^ 2 - Real.pi ^ 2 * Real.cos d ^ 2 / Real.sin d ^ 2 =
      Real.pi ^ 2 := by
    rw [← sub_div, div_eq_iff (sq_pos_of_pos hsin).ne']
    linear_combination -Real.pi ^ 2 * Real.sin_sq_add_cos_sq d
  have harg : Complex.arg w ^ 2 / Real.sin d ^ 2 ≤ Real.pi ^ 2 / Real.sin d ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg (Real.sin d))
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi w) 2
  exact (mem_deDomain_iff hab hd0 hdπ).mpr ⟨hza, hzb, by linarith⟩

/-- Inclusion $B(b, \delta_d) \setminus \{b\} \subseteq \psi^{\mathrm{DE}}(\mathcal{D}_d)$
($a < b$, $0 < d < \pi / 2$). -/
theorem puncturedBall_right_subset_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    Metric.ball (b : ℂ) (dePuncturedRadius a b d) \ {(b : ℂ)} ⊆ deDomain a b d := by
  intro z ⟨hz_ball, hzb_set⟩; rw [← neg_mem_deDomain_reflect]
  refine puncturedBall_left_subset_deDomain (neg_lt_neg hab) hd0 hdπ
    ⟨?_, fun h ↦ hzb_set (mem_singleton_iff.mpr (neg_inj.mp (by simpa using h)))⟩
  rw [Metric.mem_ball, dist_eq_norm, show dePuncturedRadius (-b) (-a) d = dePuncturedRadius a b d
    by simp only [dePuncturedRadius_def]; ring,
    show -z - ((-b : ℝ) : ℂ) = -(z - b) by push_cast; ring, norm_neg]
  simpa [Metric.mem_ball, dist_eq_norm] using hz_ball

/-- Existence of $x < a$ in $\psi^{\mathrm{DE}}(\mathcal{D}_d)$ ($a < b$, $0 < d < \pi / 2$). -/
theorem exists_mem_deDomain_lt_left {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : ∃ x : ℝ, x < a ∧ (x : ℂ) ∈ deDomain a b d := by
  have hδ := dePuncturedRadius_pos hab d
  refine ⟨a - dePuncturedRadius a b d / 2, by linarith,
    puncturedBall_left_subset_deDomain hab hd0 hdπ ⟨?_, by simp [hδ.ne']⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, show ((a - dePuncturedRadius a b d / 2 : ℝ) : ℂ) - a =
    (-(dePuncturedRadius a b d / 2) : ℝ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]; linarith

/-- Existence of $x > b$ in $\psi^{\mathrm{DE}}(\mathcal{D}_d)$ ($a < b$, $0 < d < \pi / 2$). -/
theorem exists_mem_deDomain_gt_right {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : ∃ x : ℝ, b < x ∧ (x : ℂ) ∈ deDomain a b d := by
  obtain ⟨y, hy, hymem⟩ := exists_mem_deDomain_lt_left (neg_lt_neg hab) hd0 hdπ
  exact ⟨-y, by linarith, neg_mem_deDomain_reflect.mp (by simpa using hymem)⟩

/-- Refutation of global star-shapedness of `deDomain a b d` with respect to $a$. -/
theorem not_starConvex_left_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : ¬ StarConvex ℝ (a : ℂ) (deDomain a b d) := fun hstar ↦ by
  obtain ⟨x, hbx, hx_mem⟩ := exists_mem_deDomain_gt_right hab hd0 hdπ
  have hxa : 0 < x - a := by linarith
  set s := (b - a) / (x - a)
  have hcomb : (1 - s) • (a : ℂ) + s • (x : ℂ) = (b : ℂ) := by
    simp only [Complex.real_smul]; dsimp [s]
    have hxa_c : (x : ℂ) - a ≠ 0 := by exact_mod_cast hxa.ne'
    push_cast; field_simp [hxa_c]; ring
  exact right_notMem_deDomain hab hd0 hdπ <| hcomb ▸ hstar hx_mem
    (sub_nonneg.mpr ((div_le_one hxa).mpr (by linarith)))
    (div_nonneg (sub_pos.mpr hab).le hxa.le) (sub_add_cancel 1 s)

/-- Refutation of global star-shapedness of `deDomain a b d` with respect to $b$. -/
theorem not_starConvex_right_deDomain {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) : ¬ StarConvex ℝ (b : ℂ) (deDomain a b d) := fun hstar ↦
  not_starConvex_left_deDomain (neg_lt_neg hab) hd0 hdπ fun w hw c₁ c₂ hc₁ hc₂ hcs ↦ by
    rw [← neg_neg (c₁ • ((-b : ℝ) : ℂ) + c₂ • w), neg_mem_deDomain_reflect]
    have hw' : -w ∈ deDomain a b d := neg_mem_deDomain_reflect.mp (by simpa [neg_neg] using hw)
    convert hstar hw' hc₁ hc₂ hcs using 1; simp only [Complex.real_smul]; push_cast; ring

/-! ### 6. Half-Plane and Vertical-Midpoint Segment Inclusions -/

private lemma deDomain_hyperbola_of_closure {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {z : ℂ} (hz : z ∈ closure (deDomain a b d)) (hza : z ≠ a)
    (hzb : z ≠ b) : Complex.arg ((z - a) / ((b : ℂ) - z)) ^ 2 / Real.sin d ^ 2 -
      Real.log ‖(z - a) / ((b : ℂ) - z)‖ ^ 2 / Real.cos d ^ 2 ≤ Real.pi ^ 2 := by
  rw [closure_deDomain_eq hab hd0 hdπ] at hz
  rcases hz with ⟨ζ, hζ, rfl⟩ | hpair
  · obtain ⟨_, _, hbd⟩ := hyperbola_bound_of_mem_closedStrip hab hd0 hdπ hζ
    have hm := Quadrature.mem_closedStrip_iff.mp hζ
    have h1 : |Real.sin ζ.im| ≤ Real.sin d := (abs_sin_of_abs_le (hm.trans hdπ.le)) ▸
      Real.monotoneOn_sin ⟨by linarith [abs_nonneg ζ.im, Real.pi_pos], hm.trans hdπ.le⟩
        ⟨by linarith [Real.pi_pos], hdπ.le⟩ hm
    have hnonpos : Real.pi ^ 2 * Real.cosh ζ.re ^ 2 * (Real.sin ζ.im ^ 2 / Real.sin d ^ 2 - 1) ≤
        0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (Real.cosh ζ.re)))
      (sub_nonpos.mpr ((div_le_one (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hd0
        (by linarith [Real.pi_pos])))).mpr
        (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)))
    linarith
  · simp only [mem_insert_iff, mem_singleton_iff] at hpair; exact False.elim (hpair.elim hza hzb)

/-- Open-segment inclusion toward $a$ from boundary points of
$\overline{\psi^{\mathrm{DE}}(\mathcal{D}_d)} \setminus \{a\}$ with $\mathrm{Re}\, z \le (a + b)/2$
($a < b$, $0 < d < \pi / 2$). -/
theorem deDomain_closure_segment_left {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {z : ℂ} (hz : z ∈ closure (deDomain a b d)) (hne : z ≠ a)
    (hre : z.re ≤ (a + b) / 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z ∈ deDomain a b d := by
  have hzb : z ≠ b := fun heq ↦ by rw [heq, ofReal_re] at hre; linarith
  have hhyp := deDomain_hyperbola_of_closure hab hd0 hdπ hz hne hzb
  set w := (z - a) / ((b : ℂ) - z); have hbz_ne : (b : ℂ) - z ≠ 0 := sub_ne_zero.mpr hzb.symm
  have hw0 : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hbz_ne
  have hw_sq : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 :=
    (Complex.normSq_apply w).symm.trans (Complex.normSq_eq_norm_sq w)
  have hw_le1 : ‖w‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hbz_ne)]
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, zero_sub]; nlinarith
  have h1ms : 0 < 1 - s := sub_pos.mpr hs.2; set D := (1 : ℂ) + ((1 - s : ℝ) : ℂ) * w
  have hD_sq : ‖D‖ ^ 2 = 1 + 2 * (1 - s) * w.re + (1 - s) ^ 2 * ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [D, add_re, add_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_zero, zero_add]; linear_combination (1 - s) ^ 2 * hw_sq
  have hden_s : s < ‖D‖ := by
    rcases lt_or_eq_of_le hw_le1 with hlt | heq
    · have hrev := norm_sub_norm_le (1 : ℂ) (-((1 - s : ℝ) : ℂ) * w)
      rw [norm_one, neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ms.le,
        show (1 : ℂ) - -(((1 - s : ℝ) : ℂ) * w) = D by dsimp [D]; ring] at hrev; nlinarith
    · have hw_neg1 : w ≠ -1 := fun h1 ↦ hab.ne <| Complex.ofReal_injective <| by
        have := (div_eq_iff hbz_ne).mp h1; linear_combination -this
      have hw_gt : -1 < w.re := (show -1 ≤ w.re by
          rw [heq] at hw_sq; nlinarith [mul_self_nonneg w.im]).lt_of_ne' fun hre_eq ↦ hw_neg1 (by
        have him0 : w.im = 0 := by rw [heq, hre_eq] at hw_sq; nlinarith [mul_self_nonneg w.im]
        apply Complex.ext <;> simp [hre_eq, him0])
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hD_sq, heq]; nlinarith)
  have hD0 : 0 < ‖D‖ := hs.1.trans hden_s; have hden_ne : D ≠ 0 := norm_ne_zero_iff.mp hD0.ne'
  set z_s := ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z
  have hzs_a : z_s ≠ a := sub_ne_zero.mp <|
    (show z_s - a = (s : ℂ) * (z - a) by dsimp [z_s]; push_cast; ring) ▸
      mul_ne_zero (ofReal_ne_zero.mpr hs.1.ne') (sub_ne_zero.mpr hne)
  have hbz_s : (b : ℂ) - z_s = ((b : ℂ) - z) * D := by
    dsimp [z_s, D, w]; push_cast; field_simp [hbz_ne]; ring
  have hzs_b : z_s ≠ b := fun heq ↦ mul_ne_zero hbz_ne hden_ne (by rw [← hbz_s, heq, sub_self])
  set w_s := (z_s - a) / ((b : ℂ) - z_s)
  have hws_eq : w_s = (s : ℂ) * w / D := by
    dsimp [w_s]; rw [show z_s - a = (s : ℂ) * (z - a) by dsimp [z_s]; push_cast; ring, hbz_s]
    dsimp [w]; field_simp [hbz_ne, hden_ne]
  have hws_pos : 0 < ‖w_s‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hzs_a)
    (sub_ne_zero.mpr hzs_b.symm))
  have hR : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hws_n : ‖w_s‖ = s * ‖w‖ / ‖D‖ := by
    rw [hws_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
  have hlog_gt : Real.log ‖w‖ ^ 2 < Real.log ‖w_s‖ ^ 2 := by
    have hlt : ‖w_s‖ < ‖w‖ := by
      rw [hws_n, div_lt_iff₀ hD0]; linarith [mul_lt_mul_of_pos_right hden_s hR]
    nlinarith [Real.log_lt_log hws_pos hlt, Real.log_nonpos (norm_nonneg w) hw_le1]
  have hcos : Real.cos |Complex.arg w| ≤ Real.cos |Complex.arg w_s| := by
    have hws_re : w_s.re = s * (w.re + (1 - s) * ‖w‖ ^ 2) / ‖D‖ ^ 2 := by
      rw [hws_eq, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]; congr 1
      simp only [D, mul_re, mul_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero, zero_add]; linear_combination s * (1 - s) * hw_sq
    rw [Real.cos_abs, Real.cos_abs, Complex.cos_arg hw0, Complex.cos_arg (norm_pos_iff.mp hws_pos),
      hws_re, hws_n, show (s * (w.re + (1 - s) * ‖w‖ ^ 2) / ‖D‖ ^ 2) / (s * ‖w‖ / ‖D‖) =
        (w.re + (1 - s) * ‖w‖ ^ 2) / (‖w‖ * ‖D‖) by field_simp [hs.1.ne', hR.ne', hD0.ne'],
      div_le_div_iff₀ hR (mul_pos hR hD0), show w.re * (‖w‖ * ‖D‖) = (w.re * ‖D‖) * ‖w‖ by ring]
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    have hR2 : 0 ≤ ‖w‖ ^ 2 - w.re ^ 2 := by nlinarith [mul_self_nonneg w.im]
    have hpoly : (w.re + (1 - s) * ‖w‖ ^ 2) ^ 2 - (w.re * ‖D‖) ^ 2 =
        (1 - s) * (‖w‖ ^ 2 - w.re ^ 2) * (2 * w.re + (1 - s) * ‖w‖ ^ 2) := by
      rw [mul_pow, hD_sq]; ring
    rcases lt_or_ge (w.re + (1 - s) * ‖w‖ ^ 2) 0 with hneg | hnn
    · have hx : w.re < 0 := by nlinarith
      have hle0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1ms.le hR2)
        (show 2 * w.re + (1 - s) * ‖w‖ ^ 2 ≤ 0 by linarith)
      linarith [(abs_le_of_sq_le_sq' (show (-(w.re + (1 - s) * ‖w‖ ^ 2)) ^ 2 ≤
        (-w.re * ‖D‖) ^ 2 by linarith) (mul_nonneg (neg_nonneg.mpr hx.le) hD0.le)).2]
    · rcases lt_or_ge w.re 0 with hx | hx
      · exact (mul_nonpos_of_nonpos_of_nonneg hx.le hD0.le).trans hnn
      · have hge0 := mul_nonneg (mul_nonneg h1ms.le hR2)
          (show 0 ≤ 2 * w.re + (1 - s) * ‖w‖ ^ 2 by positivity)
        exact (abs_le_of_sq_le_sq' (by linarith) hnn).2
  have harg : |Complex.arg w_s| ≤ |Complex.arg w| := by
    by_contra! hlt
    linarith [Real.strictAntiOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hlt]
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have harg_sq : Complex.arg w_s ^ 2 ≤ Complex.arg w ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) harg 2
  exact (mem_deDomain_iff hab hd0 hdπ).mpr ⟨hzs_a, hzs_b, by
    linarith [div_le_div_of_nonneg_right harg_sq (sq_nonneg (Real.sin d)),
      div_lt_div_of_pos_right hlog_gt (sq_pos_of_pos hcos_d)]⟩

/-- Open-segment inclusion toward $b$ from boundary points of
$\overline{\psi^{\mathrm{DE}}(\mathcal{D}_d)} \setminus \{b\}$ with $\mathrm{Re}\, z \ge (a + b)/2$
($a < b$, $0 < d < \pi / 2$). -/
theorem deDomain_closure_segment_right {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {z : ℂ} (hz : z ∈ closure (deDomain a b d)) (hne : z ≠ b)
    (hre : (a + b) / 2 ≤ z.re) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z ∈ deDomain a b d := by
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  have h := deDomain_closure_segment_left (neg_lt_neg hab) hd0 hdπ
    (mem_closure_iff_seq_limit.mpr ⟨fun n ↦ -u n,
      fun n ↦ neg_mem_deDomain_reflect.mpr (hu_mem n), hu_lim.neg⟩)
    (fun heq ↦ hne (neg_inj.mp (by simpa using heq))) (by simp; linarith) hs
  rw [← neg_mem_deDomain_reflect]; convert h using 1; push_cast; ring

/-- Half-open vertical-midpoint segment inclusion from boundary points of
$\overline{\psi^{\mathrm{DE}}(\mathcal{D}_d)}$ ($a < b$, $0 < d < \pi / 2$). -/
theorem deDomain_closure_vertical_midpoint {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {z : ℂ} (hz : z ∈ closure (deDomain a b d))
    (hre : z.re = (a + b) / 2) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * I ∈ deDomain a b d := by
  rcases eq_or_ne z.im 0 with hy0 | hy0
  · simp only [hy0, mul_zero, ofReal_zero, zero_mul, add_zero]
    exact Ioo_subset_deDomain hab hd0 ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · have hza : z ≠ a := fun heq ↦ by rw [heq, ofReal_re] at hre; linarith
    have hzb : z ≠ b := fun heq ↦ by rw [heq, ofReal_re] at hre; linarith
    have hhyp := deDomain_hyperbola_of_closure hab hd0 hdπ hz hza hzb
    let h₀ := (b - a) / 2; let m : ℝ → ℂ := fun u ↦ (((a + b) / 2 : ℝ) : ℂ) + (u : ℂ) * I
    have hne : ∀ u : ℝ, (h₀ : ℂ) + (u : ℂ) * I ≠ 0 := fun u heq ↦ by
      have := congr_arg Complex.re heq; simp at this; dsimp [h₀] at this; linarith
    have hnorm : ∀ u : ℝ, ‖(m u - a) / ((b : ℂ) - m u)‖ = 1 := fun u ↦ by
      rw [show m u - a = (h₀ : ℂ) + (u : ℂ) * I by dsimp [m, h₀]; push_cast; ring,
        show (b : ℂ) - m u = starRingEnd ℂ ((h₀ : ℂ) + (u : ℂ) * I) by
          dsimp [m, h₀]; simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I,
            mul_neg]; push_cast; ring,
        norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hne u))]
    have hre_u : ∀ u : ℝ, ((m u - a) / ((b : ℂ) - m u)).re =
        (h₀ ^ 2 - u ^ 2) / (h₀ ^ 2 + u ^ 2) := fun u ↦ by
      rw [show m u - a = (h₀ : ℂ) + (u : ℂ) * I by dsimp [m, h₀]; push_cast; ring,
        show (b : ℂ) - m u = (h₀ : ℂ) - (u : ℂ) * I by dsimp [m, h₀]; push_cast; ring,
        Complex.div_re, Complex.normSq_apply]
      simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, sub_im, mul_im, zero_add, sub_zero]; ring
    have hz_eq : m z.im = z := by dsimp [m]; rw [← hre, Complex.re_add_im]
    have hzt_a : m (t * z.im) ≠ a := sub_ne_zero.mp
      (by rw [show m (t * z.im) - a = (h₀ : ℂ) + ((t * z.im : ℝ) : ℂ) * I by
        dsimp [m, h₀]; push_cast; ring]; exact hne _)
    have hzt_b : m (t * z.im) ≠ b := fun heq ↦ hne (-(t * z.im)) <| by
      have hsub : (b : ℂ) - m (t * z.im) = (h₀ : ℂ) - ((t * z.im : ℝ) : ℂ) * I := by
        dsimp [m, h₀]; push_cast; ring
      rw [heq, sub_self] at hsub; push_cast at hsub ⊢; linear_combination -hsub
    set w := (z - a) / ((b : ℂ) - z); set w_t := (m (t * z.im) - a) / ((b : ℂ) - m (t * z.im))
    have hwn : ‖w‖ = 1 := by have h := hnorm z.im; rwa [hz_eq] at h
    have hwtn : ‖w_t‖ = 1 := hnorm (t * z.im)
    have hcos_lt : Real.cos |Complex.arg w| < Real.cos |Complex.arg w_t| := by
      have hw_re : w.re = (h₀ ^ 2 - z.im ^ 2) / (h₀ ^ 2 + z.im ^ 2) := by
        have h := hre_u z.im; rwa [hz_eq] at h
      rw [Real.cos_abs, Real.cos_abs, Complex.cos_arg (div_ne_zero (sub_ne_zero.mpr hza)
        (sub_ne_zero.mpr hzb.symm)), Complex.cos_arg (div_ne_zero (sub_ne_zero.mpr hzt_a)
        (sub_ne_zero.mpr hzt_b.symm)), hwn, hwtn, div_one, div_one, hw_re, hre_u (t * z.im),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have ht_sq : (t * z.im) ^ 2 < z.im ^ 2 :=
        (mul_pow t z.im 2).symm ▸ mul_lt_of_lt_one_left (sq_pos_of_ne_zero hy0)
          (by nlinarith [ht.1, ht.2])
      nlinarith [sq_pos_of_pos (show 0 < h₀ by dsimp [h₀]; linarith)]
    have harg_lt : |Complex.arg w_t| < |Complex.arg w| := by
      by_contra! hge
      linarith [Real.antitoneOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
        ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hge]
    refine (mem_deDomain_iff hab hd0 hdπ).mpr ⟨hzt_a, hzt_b, ?_⟩
    change Complex.arg w_t ^ 2 / Real.sin d ^ 2 - Real.log ‖w_t‖ ^ 2 / Real.cos d ^ 2 < Real.pi ^ 2
    rw [hwtn, Real.log_one, zero_pow two_ne_zero, zero_div, sub_zero]
    rw [hwn, Real.log_one, zero_pow two_ne_zero, zero_div, sub_zero] at hhyp
    have harg_sq : Complex.arg w_t ^ 2 < Complex.arg w ^ 2 := by
      simpa [sq_abs] using pow_lt_pow_left₀ harg_lt (abs_nonneg _) two_ne_zero
    exact (div_lt_div_of_pos_right harg_sq (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hd0
      (by linarith [Real.pi_pos])))).trans_le hhyp

/-- Half-open segment inclusion $(a, z] \subseteq \psi^{\mathrm{DE}}(\mathcal{D}_d)$ on
$\mathrm{Re}\, z \le (a + b)/2$ ($a < b$, $0 < d < \pi / 2$). -/
theorem deDomain_segment_left_of_re_le {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {z : ℂ} (hz : z ∈ deDomain a b d) (hre : z.re ≤ (a + b) / 2)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z ∈ deDomain a b d := by
  rcases hs.2.eq_or_lt with rfl | hs_lt
  · simpa using hz
  · exact deDomain_closure_segment_left hab hd0 hdπ (subset_closure hz)
      ((mem_deDomain_iff hab hd0 hdπ).mp hz).1 hre ⟨hs.1, hs_lt⟩

/-- Half-open segment inclusion $(b, z] \subseteq \psi^{\mathrm{DE}}(\mathcal{D}_d)$ on
$\mathrm{Re}\, z \ge (a + b)/2$ ($a < b$, $0 < d < \pi / 2$). -/
theorem deDomain_segment_right_of_re_ge {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {z : ℂ} (hz : z ∈ deDomain a b d) (hre : (a + b) / 2 ≤ z.re)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : ((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z ∈ deDomain a b d := by
  rcases hs.2.eq_or_lt with rfl | hs_lt
  · simpa using hz
  · exact deDomain_closure_segment_right hab hd0 hdπ (subset_closure hz)
      ((mem_deDomain_iff hab hd0 hdπ).mp hz).2.1 hre ⟨hs.1, hs_lt⟩

/-- Vertical-midpoint segment inclusion in `deDomain a b d` ($a < b$, $0 < d < \pi / 2$). -/
theorem deDomain_vertical_midpoint {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {z : ℂ} (hz : z ∈ deDomain a b d) (hre : z.re = (a + b) / 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (((a + b) / 2 : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * I ∈ deDomain a b d := by
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · simpa [← hre, Complex.re_add_im] using hz
  · exact deDomain_closure_vertical_midpoint hab hd0 hdπ (subset_closure hz) hre ⟨ht.1, ht_lt⟩

end Sinc
