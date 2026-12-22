module

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Complex Sine Integral, Sinc Cardinal Basis, and Indefinite Integration Basis

This module develops the analytic and quantitative foundation for Sinc approximation, Sinc
quadrature, and Sinc indefinite integration on real lines and complex horizontal strips:

1. **Complex sine integral and horizontal-strip bounds** (`Complex.sineIntegral`): entire extension
   $\mathrm{Si}(z) = \int_0^1 \mathrm{sinc}(z t)\, z\,\mathrm{d}t$ of `Real.sineIntegral`, complex
   derivative $\mathrm{Si}'(z) = \mathrm{sinc}(z)$, rectangular splitting
   $\mathrm{Si}(x + i y) = \mathrm{Si}(x) + i \int_0^y \mathrm{sinc}(x + i s)\,\mathrm{d}s$,
   cosine-integral formula $\mathrm{sinc}(z) = \int_0^1 \cos(z t)\,\mathrm{d}t$, strip bound
   $\|\mathrm{sinc}(z)\| \le \sinh|\mathrm{Im}\, z| / |\mathrm{Im}\, z|$, sharp real sine-integral
   bound $|\mathrm{Si}(x)| \le 3\pi / 5$ (with Wilbraham--Gibbs overshoot $\mathrm{Si}(\pi) > \pi/2$
   and $|1/2 + \mathrm{Si}(x)/\pi| \le 11/10$), and the Stenger--Okayama complex strip bound
   $\|1/2 + \mathrm{Si}(z)/\pi\| \le (5/\pi)\,(\sinh|\mathrm{Im}\, z| / |\mathrm{Im}\, z|)$.
2. **Shifted Sinc cardinal and indefinite integration bases** (`Sinc.basis`, `Sinc.complexBasis`,
   `Sinc.indefBasis`, `Sinc.complexIndefBasis`): real-coercion compatibility, shift invariance,
   holomorphicity, derivative $J(j, h)'(x) = S(j, h)(x)$, nodal Kronecker delta
   $S(j, h)(i h) = \delta_{i j}$, spatial limits at $\pm\infty$, real and strip bounds, the
   $\Theta(\log(N + 1))$ discrete Lebesgue constant bounds, and off-axis small-step exponential
   divergence $\|S_{\mathbb{C}}(j, h)(x + i y)\| \to +\infty$ as $h \to 0^+$.

## Main declarations

* `Complex.sinc_eq_integral_cos`, `Complex.norm_sinc_ofReal_le_one`,
  `Complex.norm_sinc_le_sinh_abs_im_div_abs_im`: cosine-integral formula and real and strip upper
  bounds for `PaperLib.Complex.sinc`.
* `Complex.sineIntegral`, `Complex.sineIntegral_def`, `Complex.sineIntegral_zero`,
  `Complex.sineIntegral_neg`, `Complex.sineIntegral_ofReal`, `Complex.hasDerivAt_sineIntegral`,
  `Complex.differentiable_sineIntegral`, `Complex.continuous_sineIntegral`,
  `Complex.sineIntegral_add_mul_I`: complex sine integral, parity, real compatibility, entireness,
  derivative, and rectangular path splitting.
* `Real.pi_div_two_lt_sineIntegral_pi`, `Real.abs_sineIntegral_le_three_pi_div_five`,
  `Real.abs_half_add_sineIntegral_div_pi_le`,
  `Complex.norm_half_add_sineIntegral_div_pi_le`: Wilbraham--Gibbs overshoot at $\pi$, sharp real
  bound $|\mathrm{Si}(x)| \le 3\pi / 5$, and Stenger--Okayama complex strip bound.
* `Sinc.basis`, `Sinc.complexBasis`, `Sinc.indefBasis`, `Sinc.complexIndefBasis`: shifted Sinc
  cardinal and indefinite integration bases and their complex extensions, together with `_def`,
  `Sinc.complexBasis_ofReal`, `Sinc.complexIndefBasis_ofReal`, shift-invariance identities,
  smoothness/holomorphicity, `Sinc.hasDerivAt_indefBasis`, `Sinc.integral_basis`,
  `Sinc.basis_node`, `Sinc.abs_basis_le_one`, and spatial `Tendsto` theorems at `atTop` / `atBot`.
* `Sinc.abs_indefBasis_le`, `Sinc.norm_complexBasis_add_mul_I_le`,
  `Sinc.norm_complexIndefBasis_add_mul_I_le`: real and horizontal-strip modulus bounds for
  $S(j, h)$ and $J(j, h)$.
* `Sinc.sum_abs_basis_le`, `Sinc.exists_sum_abs_basis_le_log`,
  `Sinc.log_le_sum_abs_basis_half`: explicit and asymptotic $O(\log(N + 1))$ discrete Lebesgue
  constant upper bounds and matching $\Omega(\log(N + 1))$ midpoint lower bound.
* `Sinc.one_lt_indefBasis_zero_one_one`, `Sinc.indefBasis_zero_one_neg_one_neg`,
  `Sinc.tendsto_norm_complexBasis_nhdsGT_zero_atTop`,
  `Sinc.tendsto_norm_complexBasis_zero_nhdsGT_zero_atTop`: overshoot and small-step off-axis
  divergence sharpness witnesses.

## References

* Tomoaki Okayama, *Improvement of Sinc-collocation methods for Volterra-Fredholm integral
  equations of the second kind and their theoretical analysis*, arXiv:2503.11569 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

/-! ### Cosine-integral formula, strip bounds, and complex sine integral -/

namespace Complex

/-- Cosine-integral representation $\mathrm{sinc}(z) = \int_0^1 \cos(z t)\,\mathrm{d}t$ for all
$z \in \mathbb{C}$. -/
theorem sinc_eq_integral_cos (z : ℂ) :
    PaperLib.Complex.sinc z = ∫ t in (0 : ℝ)..1, cos (z * t) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [PaperLib.Complex.sinc_of_ne_zero hz]
    let F : ℝ → ℂ := fun t ↦ sin (z * t) / z
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (cos (z * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).congr_deriv (mul_one z)
      have hsin : HasDerivAt (fun s : ℝ ↦ sin (z * (s : ℂ))) (z * cos (z * t)) t := by
        have h := (Complex.hasDerivAt_sin (z * t)).scomp t hlin
        exact h.congr_deriv (smul_eq_mul _ _)
      exact (hsin.div_const z).congr_deriv (mul_div_cancel_left₀ _ hz)
    have hint : IntervalIntegrable (fun t : ℝ ↦ cos (z * t)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ cos (z * t)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F]

/-- On the real axis, $\|\mathrm{sinc}(x)\| \le 1$. -/
theorem norm_sinc_ofReal_le_one (x : ℝ) : ‖PaperLib.Complex.sinc (x : ℂ)‖ ≤ 1 := by
  rw [PaperLib.Complex.sinc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sinc_le_one x

private lemma integral_cosh_mul_zero_one {v : ℝ} (hv : v ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cosh (v * t) = Real.sinh v / v := by
  let F : ℝ → ℝ := fun t ↦ Real.sinh (v * t) / v
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.cosh (v * t)) t := fun t _ ↦
    ((((hasDerivAt_id' t).const_mul v).sinh).div_const v).congr_deriv
      (by simp [mul_div_cancel_right₀ _ hv])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cosh (v * t)).intervalIntegrable 0 1)]
  simp [F]

private lemma norm_sinc_le_sinh_div_of_abs_im_le {z : ℂ} {v : ℝ} (hv : 0 < v)
    (him : |z.im| ≤ v) : ‖PaperLib.Complex.sinc z‖ ≤ Real.sinh v / v := by
  rw [sinc_eq_integral_cos]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦ ‖cos (z * t)‖).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cosh (v * t)).intervalIntegrable 0 1)
      fun t ht ↦ ?_).trans_eq (integral_cosh_mul_zero_one hv.ne')
  have h1 : ‖cos (z * t)‖ ≤ Real.cosh ((z * (t : ℂ)).im) := PaperLib.Complex.norm_cos_le_cosh_im _
  have h2 : (z * (t : ℂ)).im = z.im * t := by simp
  rw [h2] at h1
  exact h1.trans (Real.cosh_le_cosh.mpr <| by
    rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (mul_nonneg hv.le ht.1)]
    exact mul_le_mul_of_nonneg_right him ht.1)

/-- Horizontal strip bound $\|\mathrm{sinc}(z)\| \le \sinh|\mathrm{Im}\, z| / |\mathrm{Im}\, z|$
for every $z \in \mathbb{C}$ with $\mathrm{Im}\, z \neq 0$. -/
theorem norm_sinc_le_sinh_abs_im_div_abs_im {z : ℂ} (hz : z.im ≠ 0) :
    ‖PaperLib.Complex.sinc z‖ ≤ Real.sinh |z.im| / |z.im| :=
  norm_sinc_le_sinh_div_of_abs_im_le (abs_pos.mpr hz) le_rfl

/-- The complex sine integral $\mathrm{Si}(z) = \int_0^1 \mathrm{sinc}(z t)\, z\,\mathrm{d}t$. -/
noncomputable def sineIntegral (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, PaperLib.Complex.sinc (z * t) * z

/-- Definitional unfolding of `Complex.sineIntegral`. -/
theorem sineIntegral_def (z : ℂ) :
    sineIntegral z = ∫ t in (0 : ℝ)..1, PaperLib.Complex.sinc (z * t) * z := rfl

/-- `Complex.sineIntegral` vanishes at `0`. -/
@[simp, grind =]
theorem sineIntegral_zero : sineIntegral 0 = 0 := by
  simp [sineIntegral_def]

/-- `Complex.sineIntegral` is an odd function on `ℂ`: $\mathrm{Si}(-z) = -\mathrm{Si}(z)$. -/
@[simp]
theorem sineIntegral_neg (z : ℂ) : sineIntegral (-z) = -sineIntegral z := by
  simp only [sineIntegral_def, neg_mul, PaperLib.Complex.sinc_neg, mul_neg,
    intervalIntegral.integral_neg]

private lemma sinc_mul_eq_sin_div {t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    PaperLib.Complex.sinc (w * t) * w = sin (w * t) / (t : ℂ) := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  by_cases hw : w = 0
  · subst hw; simp
  · rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hw htC)]
    field_simp [hw, htC]

/-- On the real axis, `Complex.sineIntegral` agrees with `Real.sineIntegral`. -/
@[simp]
theorem sineIntegral_ofReal (x : ℝ) :
    sineIntegral (x : ℂ) = (Real.sineIntegral x : ℂ) := by
  rw [sineIntegral_def, Real.sineIntegral_eq_integral_unit, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [uIoc_of_le zero_le_one] at ht
  rw [sinc_mul_eq_sin_div ht.1.ne' (x : ℂ), ← ofReal_mul, ← ofReal_sin, ← ofReal_div]

/-- Complex derivative of `Complex.sineIntegral` at every $z \in \mathbb{C}$:
$\mathrm{Si}'(z) = \mathrm{sinc}(z)$. -/
theorem hasDerivAt_sineIntegral (z : ℂ) : HasDerivAt sineIntegral (PaperLib.Complex.sinc z) z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦ PaperLib.Complex.sinc (w * t) * w
  let F' : ℂ → ℝ → ℂ := fun w t ↦ cos (w * t)
  let B : ℝ := Real.cosh (‖z‖ + 1)
  have hB_nn : 0 ≤ ‖z‖ + 1 := add_nonneg (norm_nonneg z) zero_le_one
  have hs : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Ι (0 : ℝ) 1)) :=
    Eventually.of_forall fun w ↦ (by fun_prop : Continuous (F w)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 1 :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ Metric.ball z 1, ‖F' w t‖ ≤ B := by
    refine ae_of_all _ fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hnorm_w : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      linarith [norm_sub_norm_le w z]
    have him : |(w * (t : ℂ)).im| ≤ ‖z‖ + 1 := by
      calc |(w * (t : ℂ)).im|
          ≤ ‖w * (t : ℂ)‖ := abs_im_le_norm _
        _ = ‖w‖ * |t| := by rw [norm_mul, norm_real, Real.norm_eq_abs]
        _ ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left (by rw [abs_of_pos ht.1]; exact ht.2) (norm_nonneg _)
        _ ≤ ‖z‖ + 1 := by linarith
    exact (PaperLib.Complex.norm_cos_le_cosh_im _).trans <| Real.cosh_le_cosh.mpr <| by
      rwa [abs_of_nonneg hB_nn]
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun u ↦ F u t) (F' w t) w := by
    refine ae_of_all _ fun t ht w _ ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    rw [funext (sinc_mul_eq_sin_div ht.1.ne')]
    have hlin : HasDerivAt (fun u : ℂ ↦ u * (t : ℂ)) (t : ℂ) w :=
      ((hasDerivAt_id' w).mul_const (t : ℂ)).congr_deriv (one_mul _)
    exact (((Complex.hasDerivAt_sin (w * t)).comp w hlin).div_const (t : ℂ)).congr_deriv
      (mul_div_cancel_right₀ _ htC)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  rw [hasDerivAt_iff_tendsto] at hmain ⊢
  refine hmain.congr fun w ↦ ?_
  rw [sinc_eq_integral_cos]
  rfl

/-- `Complex.sineIntegral` is complex differentiable (entire) on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_sineIntegral : Differentiable ℂ sineIntegral :=
  fun z ↦ (hasDerivAt_sineIntegral z).differentiableAt

/-- `Complex.sineIntegral` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_sineIntegral : Continuous sineIntegral :=
  differentiable_sineIntegral.continuous

/-- Rectangular path splitting of `Complex.sineIntegral`:
$\mathrm{Si}(x + i y) = \mathrm{Si}(x) + i \int_0^y \mathrm{sinc}(x + i s)\,\mathrm{d}s$ for all
$x, y \in \mathbb{R}$. -/
theorem sineIntegral_add_mul_I (x y : ℝ) :
    sineIntegral ((x : ℂ) + (y : ℂ) * I) =
      (Real.sineIntegral x : ℂ) +
        I * ∫ s in (0 : ℝ)..y, PaperLib.Complex.sinc ((x : ℂ) + (s : ℂ) * I) := by
  let L : ℝ → ℂ := fun t ↦ sineIntegral ((x : ℂ) + (t : ℂ) * I)
  let R : ℝ → ℂ := fun t ↦
    (Real.sineIntegral x : ℂ) + I * ∫ s in (0 : ℝ)..t, PaperLib.Complex.sinc ((x : ℂ) + (s : ℂ) * I)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ L u - R u) 0 t := fun t ↦ by
    have hpath : HasDerivAt (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) I t :=
      (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)).congr_deriv
        (by simp)
    have hL : HasDerivAt L (I * PaperLib.Complex.sinc ((x : ℂ) + (t : ℂ) * I)) t := by
      have h := (hasDerivAt_sineIntegral ((x : ℂ) + (t : ℂ) * I)).scomp t hpath
      rw [hasDerivAt_iff_tendsto] at h ⊢
      exact h.congr fun u ↦ rfl
    have hcont : Continuous fun s : ℝ ↦ PaperLib.Complex.sinc ((x : ℂ) + (s : ℂ) * I) := by fun_prop
    have hInt :
        HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, PaperLib.Complex.sinc ((x : ℂ) + (s : ℂ) * I))
          (PaperLib.Complex.sinc ((x : ℂ) + (t : ℂ) * I)) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hR : HasDerivAt R (I * PaperLib.Complex.sinc ((x : ℂ) + (t : ℂ) * I)) t :=
      (hInt.const_mul I).const_add (Real.sineIntegral x : ℂ)
    exact (hL.sub hR).congr_deriv (sub_self _)
  have hdiff : Differentiable ℝ (fun u ↦ L u - R u) := fun t ↦ (hderiv t).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff fun t ↦ (hderiv t).deriv
  have h0 : L 0 - R 0 = 0 := by simp [L, R]
  exact sub_eq_zero.mp ((hconst y 0).trans h0)

end Complex

/-! ### Sharp real sine-integral bound and Stenger--Okayama complex strip bound -/

namespace Real

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hd x).deriv]; exact hf' x (interior_Ici (a := (0 : ℝ)) ▸ hx).le
  exact hf0.trans (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)

private lemma maclaurin_sin_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ sin t ∧
      sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - cos s := fun s _ ↦ sub_nonneg.mpr (cos_le_one s)
  have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - sin s := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ (hasDerivAt_id u).sub (hasDerivAt_sin u))
      h0 hs
  have h2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ cos s - (1 - s ^ 2 / 2) := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((hasDerivAt_cos u).sub
      ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by ring)) h1 hs
  have h3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ sin s - (s - s ^ 3 / 6) := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((hasDerivAt_sin u).sub
      ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by ring)) h2 hs
  have h4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 - cos s := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((((hasDerivAt_const u 1).sub
      ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
      (hasDerivAt_cos u)).congr_deriv (by ring)) h3 hs
  have h5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - s ^ 3 / 6 + s ^ 5 / 120 - sin s := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((((hasDerivAt_id u).sub
      ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub
      (hasDerivAt_sin u)).congr_deriv (by ring)) h4 hs
  have h6 : ∀ s : ℝ, 0 ≤ s → 0 ≤ cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) :=
    fun s hs ↦ nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((hasDerivAt_cos u).sub
      ((((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))).congr_deriv
      (by ring)) h5 hs
  have h7 : ∀ s : ℝ, 0 ≤ s → 0 ≤ sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) :=
    fun s hs ↦ nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((hasDerivAt_sin u).sub
      ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub
        ((hasDerivAt_pow 7 u).div_const 5040))).congr_deriv (by ring)) h6 hs
  have h8 : ∀ s : ℝ, 0 ≤ s →
      0 ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - cos s :=
    fun s hs ↦ nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((((((hasDerivAt_const u 1).sub
      ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
      ((hasDerivAt_pow 6 u).div_const 720)).add ((hasDerivAt_pow 8 u).div_const 40320)).sub
      (hasDerivAt_cos u)).congr_deriv (by ring)) h7 hs
  have h9 : 0 ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - sin t :=
    nonneg_of_hasDerivAt_nonneg (by norm_num) (fun u ↦ ((((((hasDerivAt_id u).sub
      ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub
      ((hasDerivAt_pow 7 u).div_const 5040)).add ((hasDerivAt_pow 9 u).div_const 362880)).sub
      (hasDerivAt_sin u)).congr_deriv (by ring)) h8 ht
  exact ⟨sub_nonneg.mp (h7 t ht), sub_nonneg.mp h9⟩

private lemma maclaurin_sinc_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 ≤ sinc t ∧
      sinc t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 + t ^ 8 / 362880 := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [sinc_of_ne_zero hpos.ne']
    obtain ⟨hlo, hhi⟩ := maclaurin_sin_bounds_of_nonneg hpos.le
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Wilbraham--Gibbs overshoot of `Real.sineIntegral` at $\pi$:
$\frac{\pi}{2} < \mathrm{Si}(\pi)$. -/
theorem pi_div_two_lt_sineIntegral_pi : π / 2 < sineIntegral π := by
  let P : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040
  let Q : ℝ → ℝ := fun t ↦ t - t ^ 3 / 18 + t ^ 5 / 600 - t ^ 7 / 35280
  have hd : ∀ t ∈ uIcc (0 : ℝ) π, HasDerivAt Q (P t) t := fun t _ ↦
    ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 18)).add
      ((hasDerivAt_pow 5 t).div_const 600)).sub
      ((hasDerivAt_pow 7 t).div_const 35280)).congr_deriv (by dsimp [P]; ring)
  have hintP : IntervalIntegrable P volume 0 π :=
    (by fun_prop : Continuous P).intervalIntegrable 0 π
  have hle : Q π ≤ sineIntegral π := by
    have hQ : ∫ t in (0 : ℝ)..π, P t = Q π := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintP]; simp [Q]
    rw [sineIntegral_def, ← hQ]
    exact intervalIntegral.integral_mono_on pi_pos.le hintP
      (continuous_sinc.intervalIntegrable 0 π) fun t ht ↦ (maclaurin_sinc_bounds_of_nonneg ht.1).1
  have hp2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  have hp4 : (3.1415 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 4
  have hp6 : π ^ 6 ≤ (3.1416 : ℝ) ^ 6 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 6
  have hratio : (1 / 2 : ℝ) < 1 - π ^ 2 / 18 + π ^ 4 / 600 - π ^ 6 / 35280 := by linarith
  calc π / 2 = π * (1 / 2) := by ring
    _ < π * (1 - π ^ 2 / 18 + π ^ 4 / 600 - π ^ 6 / 35280) :=
        mul_lt_mul_of_pos_left hratio pi_pos
    _ = Q π := by dsimp [Q]; ring
    _ ≤ sineIntegral π := hle

private lemma sineIntegral_pi_le_three_pi_div_five : sineIntegral π ≤ 3 * π / 5 := by
  let P : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 + t ^ 8 / 362880
  let Q : ℝ → ℝ := fun t ↦ t - t ^ 3 / 18 + t ^ 5 / 600 - t ^ 7 / 35280 + t ^ 9 / 3265920
  have hd : ∀ t ∈ uIcc (0 : ℝ) π, HasDerivAt Q (P t) t := fun t _ ↦
    (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 18)).add
      ((hasDerivAt_pow 5 t).div_const 600)).sub ((hasDerivAt_pow 7 t).div_const 35280)).add
      ((hasDerivAt_pow 9 t).div_const 3265920)).congr_deriv (by dsimp [P]; ring)
  have hintP : IntervalIntegrable P volume 0 π :=
    (by fun_prop : Continuous P).intervalIntegrable 0 π
  have hle : sineIntegral π ≤ Q π := by
    have hQ : ∫ t in (0 : ℝ)..π, P t = Q π := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintP]; simp [Q]
    rw [sineIntegral_def, ← hQ]
    exact intervalIntegral.integral_mono_on pi_pos.le
      (continuous_sinc.intervalIntegrable 0 π) hintP
      fun t ht ↦ (maclaurin_sinc_bounds_of_nonneg ht.1).2
  have hp2 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  have hp4 : π ^ 4 ≤ (3.1416 : ℝ) ^ 4 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4
  have hp6 : (3.1415 : ℝ) ^ 6 ≤ π ^ 6 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 6
  have hp8 : π ^ 8 ≤ (3.1416 : ℝ) ^ 8 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 8
  have hratio : 1 - π ^ 2 / 18 + π ^ 4 / 600 - π ^ 6 / 35280 + π ^ 8 / 3265920 ≤ 3 / 5 := by
    linarith
  exact hle.trans <| by
    calc Q π = π * (1 - π ^ 2 / 18 + π ^ 4 / 600 - π ^ 6 / 35280 + π ^ 8 / 3265920) := by
          dsimp [Q]; ring
      _ ≤ π * (3 / 5) := mul_le_mul_of_nonneg_left hratio pi_pos.le
      _ = 3 * π / 5 := by ring

private lemma sineIntegral_sub_sineIntegral (a b : ℝ) :
    sineIntegral b - sineIntegral a = ∫ t in a..b, sinc t := by
  rw [sineIntegral_def, sineIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.intervalIntegrable 0 a) (continuous_sinc.intervalIntegrable a b)]
  ring

private lemma sineIntegral_two_pi_nonneg : 0 ≤ sineIntegral (2 * π) := by
  have hsplit : sineIntegral (2 * π) =
      (∫ u in (0 : ℝ)..π, sinc u) + ∫ t in π..(2 * π), sinc t := by
    rw [← sineIntegral_sub_sineIntegral π (2 * π), ← sineIntegral_def]; ring
  have hshift : ∫ t in π..(2 * π), sinc t = ∫ u in (0 : ℝ)..π, (-sin u / (u + π)) := by
    have hc := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := π) sinc π
    rw [zero_add, show π + π = 2 * π by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le pi_pos.le] at hu
    rw [sinc_of_ne_zero (by linarith [hu.1, pi_pos] : 0 < u + π).ne', sin_add_pi]
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ -sin u / (u + π)) volume 0 π :=
    (continuousOn_sin.neg.div (by fun_prop) fun u hu ↦ by
      rw [uIcc_of_le pi_pos.le] at hu
      exact (by linarith [hu.1, pi_pos] : 0 < u + π).ne').intervalIntegrable
  rw [hsplit, hshift, ← intervalIntegral.integral_add (f := sinc)
    (g := fun u : ℝ ↦ -sin u / (u + π)) (continuous_sinc.intervalIntegrable 0 π) hint2]
  refine intervalIntegral.integral_nonneg pi_pos.le fun u hu ↦ ?_
  rcases hu.1.eq_or_lt with rfl | hupos
  · simp
  · rw [sinc_of_ne_zero hupos.ne']
    have hdiv : sin u / (u + π) ≤ sin u / u :=
      div_le_div_of_nonneg_left (sin_nonneg_of_nonneg_of_le_pi hupos.le hu.2) hupos
        (by linarith [pi_pos])
    rw [neg_div]; linarith

private lemma abs_sineIntegral_le_of_three_pi_le {x : ℝ} (hx : 3 * π ≤ x) :
    |sineIntegral x| ≤ 3 * π / 5 := by
  have hpos : 0 < x := by linarith [pi_pos]
  have htail := abs_sineIntegral_sub_pi_div_two_le hpos
  have h2x : 2 / x ≤ 2 / (3 * π) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity [pi_pos]) hx
  have hnum : π / 2 + 2 / (3 * π) ≤ 3 * π / 5 := by
    have hpi3 : (3 : ℝ) < π := pi_gt_three
    have hpos30 : (0 : ℝ) < 30 * π := by positivity [pi_pos]
    rw [← mul_le_mul_iff_left₀ hpos30]
    have h1 : (π / 2 + 2 / (3 * π)) * (30 * π) = 15 * π ^ 2 + 20 := by
      field_simp [pi_ne_zero]; ring
    have h2 : (3 * π / 5) * (30 * π) = 18 * π ^ 2 := by ring
    rw [h1, h2]; nlinarith
  calc |sineIntegral x|
      = |(sineIntegral x - π / 2) + π / 2| := by ring_nf
    _ ≤ |sineIntegral x - π / 2| + |π / 2| := abs_add_le _ _
    _ ≤ 2 / x + π / 2 := by rw [abs_of_pos pi_div_two_pos]; linarith
    _ ≤ 3 * π / 5 := by linarith

/-- Sharp global bound $|\mathrm{Si}(x)| \le \frac{3\pi}{5}$ for all $x \in \mathbb{R}$. -/
theorem abs_sineIntegral_le_three_pi_div_five (x : ℝ) :
    |sineIntegral x| ≤ 3 * π / 5 := by
  wlog hx0 : 0 ≤ x generalizing x
  · rw [← abs_neg, ← sineIntegral_neg]
    exact this (-x) (neg_nonneg.mpr (le_of_not_ge hx0))
  rcases le_or_gt x π with hx1 | hx1
  · have hnn : 0 ≤ sineIntegral x := by
      rw [sineIntegral_def]
      exact intervalIntegral.integral_nonneg hx0 fun t ht ↦
        sinc_nonneg (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hx1)
    have hle : sineIntegral x ≤ sineIntegral π := by
      have := intervalIntegral.integral_nonneg (μ := volume) hx1 fun t ht ↦
        sinc_nonneg (by rw [abs_of_nonneg (hx0.trans ht.1)]; exact ht.2)
      linarith [sineIntegral_sub_sineIntegral x π]
    rw [abs_of_nonneg hnn]
    exact hle.trans sineIntegral_pi_le_three_pi_div_five
  rcases le_or_gt x (2 * π) with hx2 | hx2
  · have hsin_np : ∀ t ∈ Icc π (2 * π), sinc t ≤ 0 := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le pi_pos ht.1
      have hst : sin t = -sin (t - π) := by rw [← sin_add_pi (t - π), sub_add_cancel]
      rw [sinc_of_ne_zero ht0.ne', hst]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr <| sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))
        ht0.le
    have hle_pi : sineIntegral x ≤ sineIntegral π := by
      have := intervalIntegral.integral_nonneg (μ := volume) hx1.le fun t ht ↦
        neg_nonneg.mpr (hsin_np t ⟨ht.1, ht.2.trans hx2⟩)
      rw [intervalIntegral.integral_neg] at this
      linarith [sineIntegral_sub_sineIntegral π x]
    have hge_2pi : sineIntegral (2 * π) ≤ sineIntegral x := by
      have := intervalIntegral.integral_nonneg (μ := volume) hx2 fun t ht ↦
        neg_nonneg.mpr (hsin_np t ⟨hx1.le.trans ht.1, ht.2⟩)
      rw [intervalIntegral.integral_neg] at this
      linarith [sineIntegral_sub_sineIntegral x (2 * π)]
    rw [abs_of_nonneg (sineIntegral_two_pi_nonneg.trans hge_2pi)]
    exact hle_pi.trans sineIntegral_pi_le_three_pi_div_five
  rcases le_or_gt x (3 * π) with hx3 | hx3
  · have hsinc_nn : ∀ t ∈ Icc (2 * π) (3 * π), 0 ≤ sinc t := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le two_pi_pos ht.1
      have hst : sin t = sin (t - 2 * π) := by rw [← sin_add_two_pi (t - 2 * π), sub_add_cancel]
      rw [sinc_of_ne_zero ht0.ne', hst]
      exact div_nonneg
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])) ht0.le
    have hge_2pi : sineIntegral (2 * π) ≤ sineIntegral x := by
      have := intervalIntegral.integral_nonneg (μ := volume) hx2.le fun t ht ↦
        hsinc_nn t ⟨ht.1, ht.2.trans hx3⟩
      linarith [sineIntegral_sub_sineIntegral (2 * π) x]
    have hle_3pi : sineIntegral x ≤ sineIntegral (3 * π) := by
      have := intervalIntegral.integral_nonneg (μ := volume) hx3 fun t ht ↦
        hsinc_nn t ⟨hx2.le.trans ht.1, ht.2⟩
      linarith [sineIntegral_sub_sineIntegral x (3 * π)]
    rw [abs_of_nonneg (sineIntegral_two_pi_nonneg.trans hge_2pi)]
    exact hle_3pi.trans ((le_abs_self _).trans (abs_sineIntegral_le_of_three_pi_le le_rfl))
  · exact abs_sineIntegral_le_of_three_pi_le hx3.le

/-- Global uniform bound $\bigl|\frac{1}{2} + \frac{\mathrm{Si}(x)}{\pi}\bigr| \le \frac{11}{10}$
for all $x \in \mathbb{R}$. -/
theorem abs_half_add_sineIntegral_div_pi_le (x : ℝ) :
    |1 / 2 + sineIntegral x / π| ≤ 11 / 10 := by
  have hsi : |sineIntegral x / π| ≤ 3 / 5 := by
    rw [abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos]
    linarith [abs_sineIntegral_le_three_pi_div_five x]
  calc |1 / 2 + sineIntegral x / π|
      ≤ |1 / 2| + |sineIntegral x / π| := abs_add_le _ _
    _ ≤ 11 / 10 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

end Real

namespace Complex

private lemma integral_norm_sinc_line_le {x v : ℝ} (hv : 0 < v) (σ : ℝ) (hσ : |σ| = 1) :
    (11 / 10 : ℝ) + (1 / Real.pi) * ∫ u in (0 : ℝ)..v,
        ‖PaperLib.Complex.sinc ((x : ℂ) + ((σ * u : ℝ) : ℂ) * I)‖ ≤
      (5 / Real.pi) * (Real.sinh v / v) := by
  let g : ℝ → ℝ := fun u ↦ ‖PaperLib.Complex.sinc ((x : ℂ) + ((σ * u : ℝ) : ℂ) * I)‖
  have hg_cont : Continuous g := by fun_prop
  have hsmall : ∀ w : ℝ, 0 < w → w ≤ 5 / 4 →
      (11 / 10 : ℝ) + (1 / Real.pi) * (∫ u in (0 : ℝ)..w, g u) ≤
        (5 / Real.pi) * (Real.sinh w / w) := fun w hw0 hw54 ↦ by
    have hg_le : ∀ u ∈ Icc (0 : ℝ) w, g u ≤ Real.sinh w / w := fun u hu ↦
      norm_sinc_le_sinh_div_of_abs_im_le hw0 (by simp [abs_mul, hσ, abs_of_nonneg hu.1, hu.2])
    have hint_le : ∫ u in (0 : ℝ)..w, g u ≤ w * (Real.sinh w / w) :=
      (intervalIntegral.integral_mono_on hw0.le (hg_cont.intervalIntegrable 0 w)
        intervalIntegrable_const hg_le).trans_eq (by simp [mul_div_assoc])
    have h1 : 1 ≤ Real.sinh w / w := Real.one_le_sinh_div_self hw0.ne'
    have hcoeff : (11 / 10 : ℝ) + w / Real.pi ≤ 5 / Real.pi := by
      have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
      rw [← mul_le_mul_iff_left₀ Real.pi_pos]
      have hrew1 : ((11 / 10 : ℝ) + w / Real.pi) * Real.pi = (11 / 10) * Real.pi + w := by
        field_simp [Real.pi_ne_zero]
      rw [hrew1, div_mul_cancel₀ 5 Real.pi_ne_zero]; linarith
    have hsinh_nn : 0 ≤ Real.sinh w / w := by positivity [Real.sinh_pos_iff.mpr hw0]
    calc (11 / 10 : ℝ) + (1 / Real.pi) * ∫ u in (0 : ℝ)..w, g u
        ≤ (11 / 10) * (Real.sinh w / w) + (1 / Real.pi) * (w * (Real.sinh w / w)) := by
          gcongr; linarith
      _ = ((11 / 10) + w / Real.pi) * (Real.sinh w / w) := by ring
      _ ≤ (5 / Real.pi) * (Real.sinh w / w) := mul_le_mul_of_nonneg_right hcoeff hsinh_nn
  rcases le_or_gt v (5 / 4) with hv54 | hv54
  · exact hsmall v hv hv54
  · have hsplit : ∫ u in (0 : ℝ)..v, g u =
        (∫ u in (0 : ℝ)..(5 / 4), g u) + ∫ u in (5 / 4 : ℝ)..v, g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (5 / 4)) (hg_cont.intervalIntegrable (5 / 4) v)).symm
    have hbase := hsmall (5 / 4) (by norm_num) le_rfl
    let H : ℝ → ℝ := fun u ↦ 5 * (Real.sinh u / u)
    let H' : ℝ → ℝ := fun u ↦ (5 * u * Real.cosh u - 5 * Real.sinh u) / u ^ 2
    have hH_deriv : ∀ u ∈ uIcc (5 / 4 : ℝ) v, HasDerivAt H (H' u) u := fun u hu ↦ by
      rw [uIcc_of_le hv54.le] at hu
      have hu0 : u ≠ 0 := (by linarith [hu.1] : (0 : ℝ) < u).ne'
      exact (((Real.hasDerivAt_sinh u).div (hasDerivAt_id u) hu0).const_mul 5).congr_deriv
        (by dsimp [H']; ring)
    have hH'_int : IntervalIntegrable H' volume (5 / 4) v :=
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by
        rw [uIcc_of_le hv54.le] at hu
        exact pow_ne_zero 2 (by linarith [hu.1] : (0 : ℝ) < u).ne').intervalIntegrable
    have hpt : ∀ u ∈ Icc (5 / 4 : ℝ) v, g u ≤ H' u := fun u hu ↦ by
      have hu_pos : 0 < u := by linarith [hu.1]
      let w : ℂ := (x : ℂ) + ((σ * u : ℝ) : ℂ) * I
      have hw_im : |w.im| = u := by simp [w, abs_mul, hσ, abs_of_pos hu_pos]
      have hw_norm : u ≤ ‖w‖ := hw_im ▸ abs_im_le_norm w
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm; linarith
      have hg_cosh : g u ≤ Real.cosh u / u := by
        change ‖PaperLib.Complex.sinc w‖ ≤ Real.cosh u / u
        rw [PaperLib.Complex.sinc_of_ne_zero hw0, norm_div]
        exact div_le_div₀ (Real.cosh_pos u).le
          ((PaperLib.Complex.norm_sin_le_cosh_im w).trans_eq (by rw [← Real.cosh_abs, hw_im]))
            hu_pos hw_norm
      have hsinh_le_cosh : Real.sinh u ≤ Real.cosh u := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-u)]
      refine hg_cosh.trans ?_
      dsimp [H']
      rw [div_le_div_iff₀ hu_pos (sq_pos_of_pos hu_pos)]
      have h3 : 5 * u * Real.sinh u ≤ 5 * u * Real.cosh u :=
        mul_le_mul_of_nonneg_left hsinh_le_cosh (by positivity)
      have h4 : 5 * u * Real.cosh u ≤ 4 * u ^ 2 * Real.cosh u :=
        mul_le_mul_of_nonneg_right (by nlinarith [hu.1] : 5 * u ≤ 4 * u ^ 2) (Real.cosh_pos u).le
      nlinarith
    have htail : ∫ u in (5 / 4 : ℝ)..v, g u ≤ H v - H (5 / 4) := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_int]
      exact intervalIntegral.integral_mono_on hv54.le (hg_cont.intervalIntegrable (5 / 4) v)
        hH'_int hpt
    have hmul_tail :=
      mul_le_mul_of_nonneg_left htail (by positivity [Real.pi_pos] : 0 ≤ (1 : ℝ) / Real.pi)
    have hH_rew : (1 / Real.pi) * (H v - H (5 / 4)) =
        (5 / Real.pi) * (Real.sinh v / v) - (5 / Real.pi) * (Real.sinh (5 / 4) / (5 / 4)) := by
      dsimp [H]; ring
    rw [hsplit, mul_add]
    linarith

/-- Stenger--Okayama complex strip bound: for every $z \in \mathbb{C}$ with
$\mathrm{Im}\, z \neq 0$, $\bigl\|\frac{1}{2} + \frac{\mathrm{Si}(z)}{\pi}\bigr\| \le
\frac{5}{\pi}\,\frac{\sinh|\mathrm{Im}\, z|}{|\mathrm{Im}\, z|}$. -/
theorem norm_half_add_sineIntegral_div_pi_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 / 2 : ℂ) + sineIntegral z / (Real.pi : ℂ)‖ ≤
      (5 / Real.pi) * (Real.sinh |z.im| / |z.im|) := by
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (re_add_im z).symm
  let v : ℝ := |z.im|
  have hv : 0 < v := abs_pos.mpr hz
  let σ : ℝ := if 0 ≤ z.im then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hint_norm : ‖∫ s in (0 : ℝ)..z.im, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I)‖ ≤
      ∫ u in (0 : ℝ)..v, ‖PaperLib.Complex.sinc ((z.re : ℂ) + ((σ * u : ℝ) : ℂ) * I)‖ := by
    rcases le_or_gt 0 z.im with h | h
    · have hv_eq : z.im = v := (abs_of_nonneg h).symm
      have hσ1 : σ = 1 := by simp [σ, h]
      rw [hv_eq, hσ1]
      simpa only [one_mul] using intervalIntegral.norm_integral_le_integral_norm hv.le
    · have hv_eq : z.im = -v := by simp [v, abs_of_neg h]
      have hσ1 : σ = -1 := by simp [σ, not_le.mpr h]
      rw [hv_eq, hσ1]
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v)
        (fun s : ℝ ↦ PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I))
      rw [neg_zero, intervalIntegral.integral_symm 0 (-v)] at hneg
      have h1 : ∫ s in (0 : ℝ)..-v, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I) =
          -∫ u in (0 : ℝ)..v, PaperLib.Complex.sinc ((z.re : ℂ) + ((-1 * u : ℝ) : ℂ) * I) := by
        rw [← neg_eq_iff_eq_neg.mpr hneg, neg_inj]
        exact intervalIntegral.integral_congr fun u _ ↦ by simp
      rw [h1, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm hv.le
  conv_lhs => rw [hz_eq]
  rw [sineIntegral_add_mul_I]
  have hdecomp : (1 / 2 : ℂ) + ((Real.sineIntegral z.re : ℂ) +
      I * ∫ s in (0 : ℝ)..z.im, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I)) / (Real.pi : ℂ) =
      ((1 / 2 + Real.sineIntegral z.re / Real.pi : ℝ) : ℂ) +
        (I / (Real.pi : ℂ)) *
          ∫ s in (0 : ℝ)..z.im, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I) := by
    push_cast; ring
  rw [hdecomp]
  calc ‖((1 / 2 + Real.sineIntegral z.re / Real.pi : ℝ) : ℂ) +
          (I / (Real.pi : ℂ)) *
            ∫ s in (0 : ℝ)..z.im, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I)‖
      ≤ ‖((1 / 2 + Real.sineIntegral z.re / Real.pi : ℝ) : ℂ)‖ +
          ‖(I / (Real.pi : ℂ)) *
            ∫ s in (0 : ℝ)..z.im, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I)‖ :=
        norm_add_le _ _
    _ = |1 / 2 + Real.sineIntegral z.re / Real.pi| +
          (1 / Real.pi) *
            ‖∫ s in (0 : ℝ)..z.im, PaperLib.Complex.sinc ((z.re : ℂ) + (s : ℂ) * I)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_I,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ (11 / 10 : ℝ) + (1 / Real.pi) *
          ∫ u in (0 : ℝ)..v, ‖PaperLib.Complex.sinc ((z.re : ℂ) + ((σ * u : ℝ) : ℂ) * I)‖ :=
        add_le_add (Real.abs_half_add_sineIntegral_div_pi_le z.re)
          (mul_le_mul_of_nonneg_left hint_norm (by positivity [Real.pi_pos]))
    _ ≤ (5 / Real.pi) * (Real.sinh v / v) := integral_norm_sinc_line_le hv σ hσ_abs

end Complex

/-! ### Sinc cardinal basis and indefinite integration basis -/

namespace Sinc

open Complex (I)

/-- The $j$-th shifted Sinc cardinal basis function
$S(j, h)(x) = \mathrm{sinc}(\pi(x - j h) / h)$ on $\mathbb{R}$. -/
noncomputable def basis (j : ℤ) (h x : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x - j * h) / h)

/-- Definitional unfolding of `Sinc.basis`. -/
theorem basis_def (j : ℤ) (h x : ℝ) :
    basis j h x = Real.sinc (Real.pi * (x - j * h) / h) := rfl

/-- Complex extension $S_{\mathbb{C}}(j, h)(z) = \mathrm{sinc}(\pi(z - j h) / h)$ of the $j$-th
Sinc cardinal basis function to $\mathbb{C}$. -/
noncomputable def complexBasis (j : ℤ) (h : ℝ) (z : ℂ) : ℂ :=
  PaperLib.Complex.sinc ((Real.pi : ℂ) * (z - (j : ℂ) * h) / h)

/-- Definitional unfolding of `Sinc.complexBasis`. -/
theorem complexBasis_def (j : ℤ) (h : ℝ) (z : ℂ) :
    complexBasis j h z = PaperLib.Complex.sinc ((Real.pi : ℂ) * (z - (j : ℂ) * h) / h) := rfl

/-- The $j$-th Sinc indefinite integration basis function
$J(j, h)(x) = h(1 / 2 + \mathrm{Si}(\pi(x - j h) / h) / \pi)$ on $\mathbb{R}$. -/
noncomputable def indefBasis (j : ℤ) (h x : ℝ) : ℝ :=
  h * (1 / 2 + Real.sineIntegral (Real.pi * (x - j * h) / h) / Real.pi)

/-- Definitional unfolding of `Sinc.indefBasis`. -/
theorem indefBasis_def (j : ℤ) (h x : ℝ) :
    indefBasis j h x = h * (1 / 2 + Real.sineIntegral (Real.pi * (x - j * h) / h) / Real.pi) :=
  rfl

/-- Complex extension $J_{\mathbb{C}}(j, h)(z) = h(1 / 2 + \mathrm{Si}(\pi(z - j h) / h) / \pi)$
of the $j$-th Sinc indefinite integration basis function to $\mathbb{C}$. -/
noncomputable def complexIndefBasis (j : ℤ) (h : ℝ) (z : ℂ) : ℂ :=
  (h : ℂ) * (1 / 2 + Complex.sineIntegral ((Real.pi : ℂ) * (z - (j : ℂ) * h) / h) / (Real.pi : ℂ))

/-- Definitional unfolding of `Sinc.complexIndefBasis`. -/
theorem complexIndefBasis_def (j : ℤ) (h : ℝ) (z : ℂ) :
    complexIndefBasis j h z =
      (h : ℂ) *
        (1 / 2 + Complex.sineIntegral ((Real.pi : ℂ) * (z - (j : ℂ) * h) / h) / (Real.pi : ℂ)) :=
  rfl

/-- On the real axis, `Sinc.complexBasis` agrees with `Sinc.basis`. -/
@[simp, grind =]
theorem complexBasis_ofReal (j : ℤ) (h x : ℝ) :
    complexBasis j h (x : ℂ) = (basis j h x : ℂ) := by
  rw [complexBasis_def, basis_def]
  have harg : (Real.pi : ℂ) * ((x : ℂ) - (j : ℂ) * (h : ℂ)) / (h : ℂ) =
      ((Real.pi * (x - j * h) / h : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, PaperLib.Complex.sinc_ofReal]

/-- On the real axis, `Sinc.complexIndefBasis` agrees with `Sinc.indefBasis`. -/
@[simp, grind =]
theorem complexIndefBasis_ofReal (j : ℤ) (h x : ℝ) :
    complexIndefBasis j h (x : ℂ) = (indefBasis j h x : ℂ) := by
  rw [complexIndefBasis_def, indefBasis_def]
  have harg : (Real.pi : ℂ) * ((x : ℂ) - (j : ℂ) * (h : ℂ)) / (h : ℂ) =
      ((Real.pi * (x - j * h) / h : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, Complex.sineIntegral_ofReal]
  push_cast; rfl

/-- Shift invariance of `Sinc.basis`: $S(j, h)(x) = S(0, h)(x - j h)$. -/
theorem basis_eq_basis_zero_sub (j : ℤ) (h x : ℝ) :
    basis j h x = basis 0 h (x - j * h) := by simp [basis_def]

/-- Shift invariance of `Sinc.complexBasis`:
$S_{\mathbb{C}}(j, h)(z) = S_{\mathbb{C}}(0, h)(z - j h)$. -/
theorem complexBasis_eq_complexBasis_zero_sub (j : ℤ) (h : ℝ) (z : ℂ) :
    complexBasis j h z = complexBasis 0 h (z - (j : ℂ) * h) := by simp [complexBasis_def]

/-- Shift invariance of `Sinc.indefBasis`: $J(j, h)(x) = J(0, h)(x - j h)$. -/
theorem indefBasis_eq_indefBasis_zero_sub (j : ℤ) (h x : ℝ) :
    indefBasis j h x = indefBasis 0 h (x - j * h) := by simp [indefBasis_def]

/-- Shift invariance of `Sinc.complexIndefBasis`:
$J_{\mathbb{C}}(j, h)(z) = J_{\mathbb{C}}(0, h)(z - j h)$. -/
theorem complexIndefBasis_eq_complexIndefBasis_zero_sub (j : ℤ) (h : ℝ) (z : ℂ) :
    complexIndefBasis j h z = complexIndefBasis 0 h (z - (j : ℂ) * h) := by
  simp [complexIndefBasis_def]

/-- Center-node evaluation $S(j, h)(j h) = 1$. -/
@[simp, grind =]
theorem basis_self (j : ℤ) (h : ℝ) : basis j h (j * h) = 1 := by simp [basis_def]

/-- Center-node evaluation $S_{\mathbb{C}}(j, h)(j h) = 1$. -/
@[simp, grind =]
theorem complexBasis_self (j : ℤ) (h : ℝ) : complexBasis j h ((j : ℂ) * h) = 1 := by
  simp [complexBasis_def]

/-- Center-node evaluation $J(j, h)(j h) = h / 2$. -/
theorem indefBasis_self (j : ℤ) (h : ℝ) : indefBasis j h (j * h) = h / 2 := by
  rw [indefBasis_def]; simp; ring

/-- Degenerate step evaluation $J(j, 0)(x) = 0$. -/
@[simp, grind =]
theorem indefBasis_zero_step (j : ℤ) (x : ℝ) : indefBasis j 0 x = 0 := by simp [indefBasis_def]

/-! ### Regularity and calculus of `basis` and `indefBasis` -/

/-- `Sinc.basis j h` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_basis (j : ℤ) (h : ℝ) : Continuous (basis j h) := by
  rw [funext (basis_def j h)]; fun_prop

/-- `Sinc.basis j h` is $C^\infty$-smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_basis (j : ℤ) (h : ℝ) : ContDiff ℝ ⊤ (basis j h) := by
  rw [funext (basis_def j h)]; exact Real.contDiff_sinc.comp (by fun_prop)

/-- `Sinc.complexBasis j h` is entire (complex differentiable on all of `ℂ`). -/
@[fun_prop]
theorem differentiable_complexBasis (j : ℤ) (h : ℝ) :
    Differentiable ℂ (complexBasis j h) := by
  rw [funext (complexBasis_def j h)]; exact PaperLib.Complex.differentiable_sinc.comp (by fun_prop)

/-- `Sinc.complexBasis j h` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_complexBasis (j : ℤ) (h : ℝ) : Continuous (complexBasis j h) :=
  (differentiable_complexBasis j h).continuous

/-- `Sinc.indefBasis j h` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_indefBasis (j : ℤ) (h : ℝ) : Continuous (indefBasis j h) := by
  rw [funext (indefBasis_def j h)]
  exact continuous_const.mul (continuous_const.add
    ((Real.continuous_sineIntegral.comp (by fun_prop)).div_const _))

/-- `Sinc.indefBasis j h` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_indefBasis (j : ℤ) (h : ℝ) : Differentiable ℝ (indefBasis j h) := by
  rw [funext (indefBasis_def j h)]
  exact (differentiable_const _).mul ((differentiable_const _).add
    ((Real.differentiable_sineIntegral.comp (by fun_prop)).div_const _))

/-- `Sinc.complexIndefBasis j h` is entire (complex differentiable on all of `ℂ`). -/
@[fun_prop]
theorem differentiable_complexIndefBasis (j : ℤ) (h : ℝ) :
    Differentiable ℂ (complexIndefBasis j h) := by
  rw [funext (complexIndefBasis_def j h)]
  exact (differentiable_const _).mul ((differentiable_const _).add
    ((Complex.differentiable_sineIntegral.comp (by fun_prop)).div_const _))

/-- `Sinc.complexIndefBasis j h` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_complexIndefBasis (j : ℤ) (h : ℝ) : Continuous (complexIndefBasis j h) :=
  (differentiable_complexIndefBasis j h).continuous

/-- For every $h \neq 0$, `Sinc.complexIndefBasis j h` has complex derivative
`Sinc.complexBasis j h z` at $z \in \mathbb{C}$. -/
theorem hasDerivAt_complexIndefBasis {h : ℝ} (hh : h ≠ 0) (j : ℤ) (z : ℂ) :
    HasDerivAt (complexIndefBasis j h) (complexBasis j h z) z := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlin : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * (w - (j : ℂ) * h) / h)
      ((Real.pi : ℂ) / h) z :=
    ((((hasDerivAt_id' z).sub_const ((j : ℂ) * h)).const_mul (Real.pi : ℂ)).div_const
      (h : ℂ)).congr_deriv (by ring)
  have hsi := (Complex.hasDerivAt_sineIntegral _).comp z hlin
  have hd := (((hsi.div_const (Real.pi : ℂ)).const_add (1 / 2 : ℂ)).const_mul (h : ℂ))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    (complexIndefBasis_def j h w).symm)).congr_deriv ?_
  rw [complexBasis_def]; field_simp [hhC, hpiC]

/-- For every $h > 0$, the derivative of `Sinc.indefBasis j h` at $x \in \mathbb{R}$ is
`Sinc.basis j h x`. -/
theorem hasDerivAt_indefBasis {h : ℝ} (hh : 0 < h) (j : ℤ) (x : ℝ) :
    HasDerivAt (indefBasis j h) (basis j h x) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * (u - j * h) / h) (Real.pi / h) x :=
    ((((hasDerivAt_id' x).sub_const (j * h : ℝ)).const_mul Real.pi).div_const h).congr_deriv
      (by ring)
  have hsi := (Real.hasDerivAt_sineIntegral _).comp x hlin
  have hd := (((hsi.div_const Real.pi).const_add (1 / 2 : ℝ)).const_mul h)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    (indefBasis_def j h u).symm)).congr_deriv ?_
  rw [basis_def]; field_simp [hh.ne', Real.pi_ne_zero]

/-- Derivative identity `deriv (indefBasis j h) x = basis j h x` for $h > 0$. -/
theorem deriv_indefBasis {h : ℝ} (hh : 0 < h) (j : ℤ) (x : ℝ) :
    deriv (indefBasis j h) x = basis j h x :=
  (hasDerivAt_indefBasis hh j x).deriv

/-- Definite integral of `Sinc.basis j h` on $[a, b]$ in terms of `Sinc.indefBasis` ($h > 0$). -/
theorem integral_basis {h : ℝ} (hh : 0 < h) (j : ℤ) (a b : ℝ) :
    ∫ x in a..b, basis j h x = indefBasis j h b - indefBasis j h a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_indefBasis hh j x) ((continuous_basis j h).intervalIntegrable a b)

/-! ### Nodal Kronecker delta, uniform bound, and spatial limits -/

/-- Nodal Kronecker delta property: for $h \neq 0$ and $i, j \in \mathbb{Z}$,
$S(j, h)(i h) = \delta_{i j}$. -/
theorem basis_node {h : ℝ} (hh : h ≠ 0) (i j : ℤ) :
    basis j h (i * h) = if i = j then 1 else 0 := by
  rw [basis_def]
  have harg : Real.pi * ((i : ℝ) * h - (j : ℝ) * h) / h = ((i - j : ℤ) : ℝ) * Real.pi := by
    push_cast; field_simp [hh]
  rw [harg]
  split_ifs with hij
  · subst hij; simp
  · have hne : ((i - j : ℤ) : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hij)) Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div]

/-- Complex nodal Kronecker delta property: for $h \neq 0$ and $i, j \in \mathbb{Z}$,
$S_{\mathbb{C}}(j, h)(i h) = \delta_{i j}$. -/
theorem complexBasis_node {h : ℝ} (hh : h ≠ 0) (i j : ℤ) :
    complexBasis j h ((i : ℂ) * h) = if i = j then 1 else 0 := by
  have hcast : ((i : ℂ) * (h : ℂ)) = (((i : ℝ) * h : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, complexBasis_ofReal, basis_node hh]
  split_ifs <;> simp

/-- Uniform real bound $|S(j, h)(x)| \le 1$ for all $j \in \mathbb{Z}$ and $h, x \in \mathbb{R}$. -/
theorem abs_basis_le_one (j : ℤ) (h x : ℝ) : |basis j h x| ≤ 1 :=
  Real.abs_sinc_le_one _

private lemma tendsto_real_sinc_atTop : Tendsto Real.sinc atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun u : ℝ ↦ (1 : ℝ) / u) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Real.norm_eq_abs, Real.sinc_of_ne_zero hu.ne', abs_div, abs_of_pos hu]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) hu.le

private lemma tendsto_real_sinc_atBot : Tendsto Real.sinc atBot (𝓝 0) :=
  (tendsto_real_sinc_atTop.comp tendsto_neg_atBot_atTop).congr Real.sinc_neg

/-- Spatial decay $\lim_{x \to +\infty} S(j, h)(x) = 0$ for $h \neq 0$. -/
theorem tendsto_basis_atTop {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    Tendsto (basis j h) atTop (𝓝 0) := by
  have hrew : basis j h = fun x : ℝ ↦ Real.sinc ((Real.pi / h) * x - Real.pi * j) := by
    ext x; rw [basis_def]; congr 1; field_simp [hh]
  rw [hrew]
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · exact tendsto_real_sinc_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (div_neg_of_pos_of_neg Real.pi_pos hneg)).atBot_add
        tendsto_const_nhds)
  · exact tendsto_real_sinc_atTop.comp
      ((tendsto_id.const_mul_atTop (div_pos Real.pi_pos hpos)).atTop_add tendsto_const_nhds)

/-- Spatial decay $\lim_{x \to -\infty} S(j, h)(x) = 0$ for $h \neq 0$. -/
theorem tendsto_basis_atBot {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    Tendsto (basis j h) atBot (𝓝 0) := by
  have hrew : basis j h = fun x : ℝ ↦ Real.sinc ((Real.pi / h) * x - Real.pi * j) := by
    ext x; rw [basis_def]; congr 1; field_simp [hh]
  rw [hrew]
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · exact tendsto_real_sinc_atTop.comp
      ((tendsto_id.const_mul_atBot_of_neg (div_neg_of_pos_of_neg Real.pi_pos hneg)).atTop_add
        tendsto_const_nhds)
  · exact tendsto_real_sinc_atBot.comp
      ((tendsto_id.const_mul_atBot (div_pos Real.pi_pos hpos)).atBot_add tendsto_const_nhds)

/-- Left asymptotic limit $\lim_{x \to -\infty} J(j, h)(x) = 0$ for $h > 0$. -/
theorem tendsto_indefBasis_atBot {h : ℝ} (hh : 0 < h) (j : ℤ) :
    Tendsto (indefBasis j h) atBot (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ Real.pi * (x - j * h) / h) atBot atBot :=
    ((tendsto_id.const_mul_atBot (div_pos Real.pi_pos hh)).atBot_add
      (tendsto_const_nhds (x := -(Real.pi * j)))).congr fun x ↦ by
        simp only [id_eq]; field_simp [hh.ne']; ring
  have hlim :=
    ((((Real.tendsto_sineIntegral_atBot.comp hlin).div_const Real.pi).const_add
      (1 / 2 : ℝ)).const_mul h)
  have hval : h * (1 / 2 + -(Real.pi / 2) / Real.pi) = 0 := by field_simp [Real.pi_ne_zero]; ring
  rw [hval] at hlim
  exact hlim.congr fun x ↦ (indefBasis_def j h x).symm

/-- Right asymptotic limit $\lim_{x \to +\infty} J(j, h)(x) = h$ for $h > 0$. -/
theorem tendsto_indefBasis_atTop {h : ℝ} (hh : 0 < h) (j : ℤ) :
    Tendsto (indefBasis j h) atTop (𝓝 h) := by
  have hlin : Tendsto (fun x : ℝ ↦ Real.pi * (x - j * h) / h) atTop atTop :=
    ((tendsto_id.const_mul_atTop (div_pos Real.pi_pos hh)).atTop_add
      (tendsto_const_nhds (x := -(Real.pi * j)))).congr fun x ↦ by
        simp only [id_eq]; field_simp [hh.ne']; ring
  have hlim :=
    ((((Real.tendsto_sineIntegral_atTop.comp hlin).div_const Real.pi).const_add
      (1 / 2 : ℝ)).const_mul h)
  have hval : h * (1 / 2 + (Real.pi / 2) / Real.pi) = h := by field_simp [Real.pi_ne_zero]; ring
  rw [hval] at hlim
  exact hlim.congr fun x ↦ (indefBasis_def j h x).symm

/-- Improper indefinite-integral representation of `Sinc.indefBasis`: for $h > 0$,
$\lim_{R \to -\infty} \int_R^x S(j, h)(t)\,\mathrm{d}t = J(j, h)(x)$. -/
theorem tendsto_integral_basis_atBot {h : ℝ} (hh : 0 < h) (j : ℤ) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in R..x, basis j h t) atBot (𝓝 (indefBasis j h x)) := by
  have h := (tendsto_const_nhds (x := indefBasis j h x)).sub (tendsto_indefBasis_atBot hh j)
  rw [sub_zero] at h
  exact h.congr fun R ↦ (integral_basis hh j R x).symm

/-! ### Real and horizontal-strip bounds for `basis` and `indefBasis` -/

/-- Uniform real bound $|J(j, h)(x)| \le \frac{11}{10} h$ for all $h \ge 0$, $j \in \mathbb{Z}$,
and $x \in \mathbb{R}$. -/
theorem abs_indefBasis_le {h : ℝ} (hh : 0 ≤ h) (j : ℤ) (x : ℝ) :
    |indefBasis j h x| ≤ (11 / 10) * h := by
  rw [indefBasis_def, abs_mul, abs_of_nonneg hh, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.abs_half_add_sineIntegral_div_pi_le _) hh

private lemma im_scaled_shift {h : ℝ} (hh : 0 < h) (j : ℤ) (x y : ℝ) :
    ((Real.pi : ℂ) * (((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h) / h).im = Real.pi * y / h := by
  have hrew : (Real.pi : ℂ) * (((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h) / h =
      ((Real.pi * (x - j * h) / h : ℝ) : ℂ) + ((Real.pi * y / h : ℝ) : ℂ) * I := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']; ring
  rw [hrew]; simp

private lemma abs_im_scaled_shift {h : ℝ} (hh : 0 < h) (j : ℤ) (x y : ℝ) :
    |((Real.pi : ℂ) * (((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h) / h).im| =
      Real.pi * |y| / h := by
  rw [im_scaled_shift hh j x y, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]

private lemma im_scaled_shift_ne_zero {h y : ℝ} (hh : 0 < h) (hy : y ≠ 0) (j : ℤ) (x : ℝ) :
    ((Real.pi : ℂ) * (((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h) / h).im ≠ 0 := by
  rw [im_scaled_shift hh j x y]
  exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) hh.ne'

/-- Horizontal-strip bound for `Sinc.complexBasis`: for $h > 0$ and $y \neq 0$,
$\|S_{\mathbb{C}}(j, h)(x + i y)\| \le \frac{\sinh(\pi |y| / h)}{\pi |y| / h}$. -/
theorem norm_complexBasis_add_mul_I_le {h y : ℝ} (hh : 0 < h) (hy : y ≠ 0) (j : ℤ) (x : ℝ) :
    ‖complexBasis j h ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.sinh (Real.pi * |y| / h) / (Real.pi * |y| / h) := by
  rw [complexBasis_def]
  have h := Complex.norm_sinc_le_sinh_abs_im_div_abs_im (im_scaled_shift_ne_zero hh hy j x)
  rwa [abs_im_scaled_shift hh j x y] at h

/-- Horizontal-strip bound for `Sinc.complexIndefBasis`: for $h > 0$ and $y \neq 0$,
$\|J_{\mathbb{C}}(j, h)(x + i y)\| \le \frac{5 h}{\pi}\,\frac{\sinh(\pi |y| / h)}{\pi |y| / h}$. -/
theorem norm_complexIndefBasis_add_mul_I_le {h y : ℝ} (hh : 0 < h) (hy : y ≠ 0) (j : ℤ)
    (x : ℝ) :
    ‖complexIndefBasis j h ((x : ℂ) + (y : ℂ) * I)‖ ≤
      (5 * h / Real.pi) * (Real.sinh (Real.pi * |y| / h) / (Real.pi * |y| / h)) := by
  rw [complexIndefBasis_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hsi := Complex.norm_half_add_sineIntegral_div_pi_le (im_scaled_shift_ne_zero hh hy j x)
  rw [abs_im_scaled_shift hh j x y] at hsi
  exact (mul_le_mul_of_nonneg_left hsi hh.le).trans_eq (by ring)

/-! ### Discrete Lebesgue constant $\Theta(\log(N + 1))$ bounds -/

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / k ≤ 1 + Real.log M := by
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, div_one, add_le_add_iff_left]
  have hterm : ∀ k ∈ Finset.Icc 2 M,
      (1 : ℝ) / k ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', hcast] at hlog
    have hsub : ((k : ℝ) - 1) / k - 1 = -(1 / (k : ℝ)) := by field_simp [hk_pos.ne']; ring
    rw [hcast]; linarith
  calc ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / k
      ≤ ∑ k ∈ Finset.Icc 2 M, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ∑ i ∈ Finset.range (M - 1),
          (Real.log ((i + 2 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ k - 2)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
          (fun i hi ↦ ⟨i + 2, by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega,
            by omega⟩)
          fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have h1 : k - 2 + 2 = k := by omega
        have h2 : k - 2 + 1 = k - 1 := by omega
        rw [h1, h2]
    _ = Real.log (((M - 1) + 1 : ℕ) : ℝ) - Real.log ((0 + 1 : ℕ) : ℝ) :=
        Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ)) (M - 1)
    _ = Real.log M := by
        rw [Nat.sub_add_cancel hM, zero_add, Nat.cast_one, Real.log_one, sub_zero]

/-- Explicit discrete Lebesgue constant bound for the Sinc cardinal basis: for every $N \ge 1$,
$h > 0$, and $x \in \mathbb{R}$,
$\sum_{j=-N}^N |S(j, h)(x)| \le 2 + \frac{2}{\pi}\bigl(1 + \log(2 N)\bigr)$. -/
theorem sum_abs_basis_le {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h x| ≤
      2 + (2 / Real.pi) * (1 + Real.log (2 * N)) := by
  let u : ℝ := x / h
  have hbasis_u : ∀ j : ℤ, basis j h x = Real.sinc (Real.pi * (u - j)) := fun j ↦ by
    rw [basis_def]; congr 1; dsimp [u]; field_simp [hh.ne']
  let c : ℤ := max (-(N : ℤ)) (min ((N : ℤ) - 1) ⌊u⌋)
  have hc_lo : -(N : ℤ) ≤ c := le_max_left _ _
  have hc_hi : c ≤ (N : ℤ) - 1 := max_le (by omega) (min_le_left _ _)
  let S_all : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let S_mid : Finset ℤ := {c, c + 1}
  let S_lt : Finset ℤ := Finset.Ico (-(N : ℤ)) c
  let S_gt : Finset ℤ := Finset.Ioc (c + 1) N
  have hpart : S_all = (S_lt ∪ S_mid) ∪ S_gt := by
    ext j
    simp only [S_all, S_mid, S_lt, S_gt, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have hdisj1 : Disjoint S_lt S_mid := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [S_lt, S_mid, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
    omega
  have hdisj2 : Disjoint (S_lt ∪ S_mid) S_gt := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [S_lt, S_mid, S_gt, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Ioc] at hj1 hj2
    omega
  have hmid_le : ∑ j ∈ S_mid, |basis j h x| ≤ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ abs_basis_le_one j h x).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_insert_le c {c + 1}
  let φ_lt : ℤ → ℕ := fun j ↦ (c - j).toNat
  have hlt_le : ∑ j ∈ S_lt, |basis j h x| ≤
      (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / k := by
    have hinj : Set.InjOn φ_lt S_lt := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      simp only [S_lt, Finset.mem_coe, Finset.mem_Ico, φ_lt] at hj₁ hj₂ heq; omega
    have hsub : S_lt.image φ_lt ⊆ Finset.Icc 1 (2 * N) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [S_lt, Finset.mem_Ico, Finset.mem_Icc, φ_lt] at hj ⊢; omega
    have hpt : ∀ j ∈ S_lt, |basis j h x| ≤ (1 / Real.pi) * ((1 : ℝ) / φ_lt j) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hgt : -(N : ℤ) < min ((N : ℤ) - 1) ⌊u⌋ := by
        by_contra hle; push Not at hle; have : c = -(N : ℤ) := max_eq_left hle; omega
      have hc_eq : c = min ((N : ℤ) - 1) ⌊u⌋ := max_eq_right hgt.le
      have hc_fl : c ≤ ⌊u⌋ := hc_eq.trans_le (min_le_right _ _)
      have hc_le_u : (c : ℝ) ≤ u := (Int.cast_le.mpr hc_fl).trans (Int.floor_le u)
      have hk_cast : (φ_lt j : ℝ) = (c : ℝ) - j := by
        have h1 : (φ_lt j : ℤ) = c - j := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hcj_pos : (0 : ℝ) < (c : ℝ) - j := by exact_mod_cast (by omega : (0 : ℤ) < c - j)
      have harg_pos : 0 < Real.pi * (u - j) := mul_pos Real.pi_pos (by linarith)
      rw [hbasis_u j, Real.sinc_of_ne_zero harg_pos.ne', abs_div, abs_of_pos harg_pos, hk_cast]
      calc |Real.sin (Real.pi * (u - j))| / (Real.pi * (u - j))
          ≤ 1 / (Real.pi * (u - j)) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) harg_pos.le
        _ ≤ 1 / (Real.pi * ((c : ℝ) - j)) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos Real.pi_pos hcj_pos)
              (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
        _ = (1 / Real.pi) * (1 / ((c : ℝ) - j)) := by field_simp [Real.pi_ne_zero, hcj_pos.ne']
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 / Real.pi) * ((1 : ℝ) / k)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity [Real.pi_pos]
  let φ_gt : ℤ → ℕ := fun j ↦ (j - (c + 1)).toNat
  have hgt_le : ∑ j ∈ S_gt, |basis j h x| ≤
      (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / k := by
    have hinj : Set.InjOn φ_gt S_gt := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      simp only [S_gt, Finset.mem_coe, Finset.mem_Ioc, φ_gt] at hj₁ hj₂ heq; omega
    have hsub : S_gt.image φ_gt ⊆ Finset.Icc 1 (2 * N) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [S_gt, Finset.mem_Ioc, Finset.mem_Icc, φ_gt] at hj ⊢; omega
    have hpt : ∀ j ∈ S_gt, |basis j h x| ≤ (1 / Real.pi) * ((1 : ℝ) / φ_gt j) := fun j hj ↦ by
      rw [Finset.mem_Ioc] at hj
      have hfl_lt : ⌊u⌋ < (N : ℤ) - 1 := by
        by_contra hge; push Not at hge
        have : c = (N : ℤ) - 1 := by dsimp [c]; rw [min_eq_left hge]; omega
        omega
      have hc_ge_fl : ⌊u⌋ ≤ c := by
        dsimp [c]; rw [min_eq_right hfl_lt.le]; exact le_max_right _ _
      have hu_lt_c1 : u < (c : ℝ) + 1 :=
        (Int.lt_floor_add_one u).trans_le (by exact_mod_cast Int.add_le_add_right hc_ge_fl 1)
      have hk_cast : (φ_gt j : ℝ) = (j : ℝ) - ((c : ℝ) + 1) := by
        have h1 : (φ_gt j : ℤ) = j - (c + 1) := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hjc_pos : (0 : ℝ) < (j : ℝ) - ((c : ℝ) + 1) := by
        exact_mod_cast (by omega : (0 : ℤ) < j - (c + 1))
      have harg_neg : Real.pi * (u - j) < 0 := mul_neg_of_pos_of_neg Real.pi_pos (by linarith)
      rw [hbasis_u j, Real.sinc_of_ne_zero harg_neg.ne, abs_div, abs_of_neg harg_neg, hk_cast,
        show -(Real.pi * (u - j)) = Real.pi * ((j : ℝ) - u) by ring]
      calc |Real.sin (Real.pi * (u - j))| / (Real.pi * ((j : ℝ) - u))
          ≤ 1 / (Real.pi * ((j : ℝ) - u)) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
              (mul_pos Real.pi_pos (by linarith : (0 : ℝ) < j - u)).le
        _ ≤ 1 / (Real.pi * ((j : ℝ) - ((c : ℝ) + 1))) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos Real.pi_pos hjc_pos)
              (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
        _ = (1 / Real.pi) * (1 / ((j : ℝ) - ((c : ℝ) + 1))) := by
            field_simp [Real.pi_ne_zero, hjc_pos.ne']
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 / Real.pi) * ((1 : ℝ) / k)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity [Real.pi_pos]
  have hharm : ∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / k ≤ 1 + Real.log (2 * N) := by
    simpa [Nat.cast_mul] using sum_Icc_inv_le_one_add_log (M := 2 * N) (by omega)
  have hsum_eq : ∑ j ∈ S_all, |basis j h x| =
      (∑ j ∈ S_lt, |basis j h x| + ∑ j ∈ S_mid, |basis j h x|) + ∑ j ∈ S_gt, |basis j h x| := by
    rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  calc ∑ j ∈ S_all, |basis j h x|
      ≤ (1 / Real.pi) * (∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / k) + 2 +
          (1 / Real.pi) * (∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / k) := by
        linarith [hsum_eq, hlt_le, hmid_le, hgt_le]
    _ = 2 + (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / k := by ring
    _ ≤ 2 + (2 / Real.pi) * (1 + Real.log (2 * N)) := by gcongr

/-- Uniform discrete Lebesgue constant $O(\log(N + 1))$ bound: there exists an absolute constant
$C > 0$ such that $\sum_{j=-N}^N |S(j, h)(x)| \le C \log(N + 1)$ for all $N \ge 1$, $h > 0$, and
$x \in \mathbb{R}$. -/
theorem exists_sum_abs_basis_le_log :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∀ h > 0, ∀ x : ℝ,
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h x| ≤ C * Real.log (N + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(2 + 2 / Real.pi) / Real.log 2 + 4 / Real.pi, by positivity [Real.pi_pos],
    fun N hN h hh x ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_ge2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log zero_lt_two hN1_ge2
  have hlog_2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log ((N : ℝ) + 1) := by
    calc Real.log (2 * (N : ℝ))
        ≤ Real.log (((N : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log ((N : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hconst_le : 2 + 2 / Real.pi ≤
      ((2 + 2 / Real.pi) / Real.log 2) * Real.log ((N : ℝ) + 1) := by
    calc 2 + 2 / Real.pi
        = ((2 + 2 / Real.pi) / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ ((2 + 2 / Real.pi) / Real.log 2) * Real.log ((N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity [Real.pi_pos])
  calc ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h x|
      ≤ 2 + (2 / Real.pi) * (1 + Real.log (2 * N)) := sum_abs_basis_le hN hh x
    _ = (2 + 2 / Real.pi) + (2 / Real.pi) * Real.log (2 * N) := by ring
    _ ≤ ((2 + 2 / Real.pi) / Real.log 2) * Real.log ((N : ℝ) + 1) +
          (2 / Real.pi) * (2 * Real.log ((N : ℝ) + 1)) := by gcongr
    _ = ((2 + 2 / Real.pi) / Real.log 2 + 4 / Real.pi) * Real.log ((N : ℝ) + 1) := by ring

/-- Matching $\Omega(\log(N + 1))$ lower bound for the discrete Lebesgue sum at the half-grid
midpoint $x = h / 2$: for every $N \in \mathbb{N}$ and $h > 0$,
$\frac{1}{2\pi}\log(N + 1) \le \sum_{j=-N}^N |S(j, h)(h / 2)|$. -/
theorem log_le_sum_abs_basis_half (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (1 / (2 * Real.pi)) * Real.log (N + 1) ≤
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h (h / 2)| := by
  let ψ : ℕ → ℤ := fun k ↦ -(k : ℤ)
  have hinj : Set.InjOn ψ (Finset.Icc 1 N) := fun k₁ _ k₂ _ heq ↦ by dsimp [ψ] at heq; omega
  have hsub : (Finset.Icc 1 N).image ψ ⊆ Finset.Icc (-(N : ℤ)) N := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc, ψ] at hk ⊢; omega
  have hsub_sum : ∑ k ∈ Finset.Icc 1 N, |basis (ψ k) h (h / 2)| ≤
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h (h / 2)| := by
    rw [← Finset.sum_image (f := fun j : ℤ ↦ |basis j h (h / 2)|) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      (1 / (2 * Real.pi)) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤
        |basis (ψ k) h (h / 2)| := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have harg : Real.pi * (h / 2 - (ψ k : ℝ) * h) / h = (k : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [ψ]; push_cast; field_simp [hh.ne']; ring
    have harg_pos : 0 < (k : ℝ) * Real.pi + Real.pi / 2 := by positivity [Real.pi_pos]
    have hsin_abs : |Real.sin ((k : ℝ) * Real.pi + Real.pi / 2)| = 1 := by
      rw [show ((k : ℝ) * Real.pi + Real.pi / 2) = Real.pi / 2 + (k : ℤ) * Real.pi by
        push_cast; ring, Real.sin_add_int_mul_pi, Real.sin_pi_div_two]
      simp
    rw [basis_def, harg, Real.sinc_of_ne_zero harg_pos.ne', abs_div, hsin_abs,
      abs_of_pos harg_pos]
    have hlog_step : Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos)
      rw [Real.log_div (by positivity) hk_pos.ne'] at h1
      have h2 : ((k : ℝ) + 1) / k - 1 = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
      linarith
    have hk_denom : (k : ℝ) * Real.pi + Real.pi / 2 ≤ 2 * Real.pi * k := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      nlinarith [Real.pi_pos]
    calc (1 / (2 * Real.pi)) * (Real.log ((k : ℝ) + 1) - Real.log k)
        ≤ (1 / (2 * Real.pi)) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_step (by positivity [Real.pi_pos])
      _ = 1 / (2 * Real.pi * k) := by ring
      _ ≤ 1 / ((k : ℝ) * Real.pi + Real.pi / 2) :=
          div_le_div_of_nonneg_left zero_le_one harg_pos hk_denom
  have htelesc : ∑ k ∈ Finset.Icc 1 N, (Real.log ((k : ℝ) + 1) - Real.log k) =
      Real.log ((N : ℝ) + 1) := by
    calc ∑ k ∈ Finset.Icc 1 N, (Real.log ((k : ℝ) + 1) - Real.log k)
        = ∑ i ∈ Finset.range N,
            (Real.log ((i + 2 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
            (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
            (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega,
              by omega⟩)
            fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have h1 : ((k - 1 + 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by
            have : k - 1 + 2 = k + 1 := by omega
            exact_mod_cast this
          have h2 : (k - 1 + 1 : ℕ) = k := by omega
          rw [h1, h2]
      _ = Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((0 + 1 : ℕ) : ℝ) :=
          Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ)) N
      _ = Real.log ((N : ℝ) + 1) := by push_cast; simp
  calc (1 / (2 * Real.pi)) * Real.log (N + 1)
      = ∑ k ∈ Finset.Icc 1 N,
          (1 / (2 * Real.pi)) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
        rw [← Finset.mul_sum, htelesc]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, |basis (ψ k) h (h / 2)| := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |basis j h (h / 2)| := hsub_sum

/-! ### Overshoot and small-step off-axis divergence witnesses -/

/-- Wilbraham--Gibbs overshoot witness for `Sinc.indefBasis`: $J(0, 1)(1) > 1$, showing that
$|J(j, h)(x)| \le h$ fails and a constant strictly larger than $1$ (such as $11 / 10$) is
necessary in `Sinc.abs_indefBasis_le`. -/
theorem one_lt_indefBasis_zero_one_one : 1 < indefBasis 0 1 1 := by
  rw [indefBasis_def]
  simp only [Int.cast_zero, sub_zero, mul_one, div_one, one_mul]
  have hgt : (1 / 2 : ℝ) < Real.sineIntegral Real.pi / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_div_two_lt_sineIntegral_pi])
  linarith

/-- Sign-undershoot witness for `Sinc.indefBasis`: $J(0, 1)(-1) < 0$, showing that $J(j, h)$
takes strictly negative values despite $\lim_{x \to -\infty} J(j, h)(x) = 0$ and
$\lim_{x \to +\infty} J(j, h)(x) = h$. -/
theorem indefBasis_zero_one_neg_one_neg : indefBasis 0 1 (-1) < 0 := by
  rw [indefBasis_def]
  simp only [Int.cast_zero, sub_zero, mul_neg, mul_one, div_one, one_mul,
    Real.sineIntegral_neg, neg_div]
  have hgt : (1 / 2 : ℝ) < Real.sineIntegral Real.pi / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_div_two_lt_sineIntegral_pi])
  linarith

/-- Off-axis small-step divergence: for every $j \in \mathbb{Z}$, $x \in \mathbb{R}$, and
$y \in \mathbb{R} \setminus \{0\}$, $\|S_{\mathbb{C}}(j, h)(x + i y)\| \to +\infty$ as
$h \to 0^+$. -/
theorem tendsto_norm_complexBasis_nhdsGT_zero_atTop {y : ℝ} (hy : y ≠ 0) (j : ℤ) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ ‖complexBasis j h ((x : ℂ) + (y : ℂ) * I)‖) (𝓝[>] 0) atTop := by
  let M : ℝ := (|x| + |(j : ℝ)| + |y|) / |y|
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hM_pos : 0 < M := div_pos (by positivity) hy_pos
  have hc_pos : 0 < Real.pi * |y| / (4 * M) := by positivity [Real.pi_pos]
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2
  let w : ℂ := (Real.pi : ℂ) * (((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h) / h
  have hw_im : |w.im| = Real.pi * |y| / h := abs_im_scaled_shift hh0 j x y
  have hu_pos : 0 < Real.pi * |y| / h := by positivity [Real.pi_pos]
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_im; linarith
  have hw_norm_le : ‖w‖ ≤ M * (Real.pi * |y| / h) := by
    have htri : ‖((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h‖ ≤ |x| + |(j : ℝ)| + |y| := by
      calc ‖((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h‖
          ≤ ‖(x : ℂ) + (y : ℂ) * I‖ + ‖(j : ℂ) * (h : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖(x : ℂ)‖ + ‖(y : ℂ) * I‖) + ‖(j : ℂ) * (h : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
        _ = |x| + |y| + |(j : ℝ)| * h := by
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
        _ ≤ |x| + |(j : ℝ)| + |y| := by nlinarith [abs_nonneg (j : ℝ)]
    calc ‖w‖
        = Real.pi * ‖((x : ℂ) + (y : ℂ) * I) - (j : ℂ) * h‖ / h := by
            dsimp [w]
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
              Complex.norm_real, Real.norm_of_nonneg hh0.le]
      _ ≤ Real.pi * (|x| + |(j : ℝ)| + |y|) / h := by gcongr
      _ = M * (Real.pi * |y| / h) := by dsimp [M]; field_simp [hy_pos.ne', hh0.ne']
  have hsinh_quad : (Real.pi * |y| / h) ^ 2 / 4 ≤ Real.sinh (Real.pi * |y| / h) := by
    set u : ℝ := Real.pi * |y| / h
    have hexp_lo : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      simpa [Finset.sum_range_succ] using Real.sum_le_exp_of_nonneg hu_pos.le 3
    have hexp_neg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.sinh_eq]; linarith
  rw [complexBasis_def, PaperLib.Complex.sinc_of_ne_zero hw_ne, norm_div]
  have hsin_lo : Real.sinh (Real.pi * |y| / h) ≤ ‖Complex.sin w‖ := by
    rw [← hw_im, ← Real.abs_sinh]
    exact Complex.abs_sinh_im_le_norm_sin w
  calc (Real.pi * |y| / (4 * M)) * h⁻¹
      = ((Real.pi * |y| / h) ^ 2 / 4) / (M * (Real.pi * |y| / h)) := by
          field_simp [hh0.ne', hy_pos.ne', hM_pos.ne', Real.pi_ne_zero]
    _ ≤ Real.sinh (Real.pi * |y| / h) / (M * (Real.pi * |y| / h)) :=
          div_le_div_of_nonneg_right hsinh_quad (by positivity)
    _ ≤ ‖Complex.sin w‖ / ‖w‖ :=
          div_le_div₀ (norm_nonneg _) hsin_lo (norm_pos_iff.mpr hw_ne) hw_norm_le

/-- Origin-index specialization of `Sinc.tendsto_norm_complexBasis_nhdsGT_zero_atTop` for $y > 0$:
$\lim_{h \to 0^+} \|S_{\mathbb{C}}(0, h)(x + i y)\| = +\infty$. -/
theorem tendsto_norm_complexBasis_zero_nhdsGT_zero_atTop {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ ‖complexBasis 0 h ((x : ℂ) + (y : ℂ) * I)‖) (𝓝[>] 0) atTop :=
  tendsto_norm_complexBasis_nhdsGT_zero_atTop hy.ne' 0 x

end Sinc
