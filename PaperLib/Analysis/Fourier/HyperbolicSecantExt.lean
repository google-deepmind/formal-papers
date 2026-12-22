module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier Transforms of the Hyperbolic Secant

This module establishes the $L^1$ integrability and exact complex, cosine, and Mathlib Fourier
transforms of the scaled hyperbolic secant $x \mapsto \cosh(a x)^{-1}$ ($a > 0$), together with
unit-scale ($a = 1$) special cases:

1. **Hyperbolic secant Fourier transform**: for $a > 0$, $x \mapsto \cosh(a x)^{-1}$ and
   $x \mapsto e^{-i \omega x} / \cosh(a x)$ are Lebesgue integrable on $\mathbb{R}$. Rectangular
   contour integration around $[-R, R] \times [0, 1]$ enclosing the unique simple pole at $i / 2$
   yields $\int_{\mathbb{R}} e^{-i \omega v} / \cosh(\pi v)\,\mathrm{d}v = \cosh(\omega / 2)^{-1}$,
   which rescales to $\int_{\mathbb{R}} e^{-i \omega x} / \cosh(a x)\,\mathrm{d}x =
   \pi / (a \cosh(\pi \omega / (2 a)))$, the cosine integral $\int_{\mathbb{R}} \cos(\omega x) /
   \cosh(a x)\,\mathrm{d}x$, and the Euclidean Fourier transform
   `𝓕 (fun x ↦ ((cosh (a * x))⁻¹ : ℂ)) ξ = ((π / (a * cosh (π ^ 2 * ξ / a)) : ℝ) : ℂ)`.
2. **Unit-scale special cases**: the $a = 1$ specialization of the hyperbolic secant integral and
   the zero-frequency value `𝓕 (fun x ↦ ((cosh x)⁻¹ : ℂ)) 0 = π`.

## Main declarations

* `Real.integrable_inv_cosh_mul`, `Real.integrable_cexp_neg_I_mul_div_cosh`: $L^1$ integrability
  of scaled hyperbolic secant profiles.
* `Real.integral_cexp_neg_I_mul_div_cosh_pi`, `Real.integral_cexp_neg_I_mul_div_cosh`,
  `Real.integral_cos_mul_div_cosh`, `Real.fourier_inv_cosh`: exact hyperbolic secant integrals and
  Fourier transforms.
* `Real.integral_cexp_neg_I_mul_div_cosh_one`, `Real.fourier_inv_cosh_one_zero`: unit-scale
  special cases.

## References

* J. Douglas Wright, *A simple model of radiating solitary waves*, arXiv:2202.06339 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

namespace Real

/-! ### 1. Hyperbolic secant integrability and contour evaluation -/

private lemma sq_norm_cosh_add_mul_I (a b : ℝ) :
    ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 = sinh a ^ 2 + cos b ^ 2 := by
  have hcosh : Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((cosh a * cos b : ℝ) : ℂ) + ((sinh a * sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp only [Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_sin, Complex.ofReal_cos,
      Complex.ofReal_mul]
    ring
  rw [hcosh, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have h1 : cosh a ^ 2 = 1 + sinh a ^ 2 := by nlinarith [cosh_sq_sub_sinh_sq a]
  have h2 : sin b ^ 2 = 1 - cos b ^ 2 := by nlinarith [sin_sq_add_cos_sq b]
  nlinarith

private lemma abs_sinh_le_norm_cosh_add_mul_I (a b : ℝ) :
    |sinh a| ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hsq : |sinh a| ^ 2 ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    rw [sq_abs, sq_norm_cosh_add_mul_I]
    nlinarith [sq_nonneg (cos b)]
  nlinarith [abs_nonneg (sinh a), norm_nonneg (Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I))]

private lemma tendsto_sinh_atTop : Tendsto sinh atTop atTop := by
  have hlin : Tendsto (fun x : ℝ ↦ exp x / 2 - 1) atTop atTop :=
    (tendsto_exp_atTop.atTop_div_const two_pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [sinh_eq]
  have he : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

private lemma cosh_pi_mul_ne_zero_of_strip {u : ℂ} (hu0 : 0 ≤ u.im) (hu1 : u.im ≤ 1)
    (hup : u ≠ (1 / 2 : ℂ) * Complex.I) : Complex.cosh ((π : ℂ) * u) ≠ 0 := by
  intro h0
  have hsplit : (π : ℂ) * u = ((π * u.re : ℝ) : ℂ) + ((π * u.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hnorm : ‖Complex.cosh ((π : ℂ) * u)‖ ^ 2 = 0 := by simp [h0]
  rw [hsplit, sq_norm_cosh_add_mul_I] at hnorm
  have hsh : sinh (π * u.re) = 0 := by
    nlinarith [sq_nonneg (sinh (π * u.re)), sq_nonneg (cos (π * u.im))]
  have hcos : cos (π * u.im) = 0 := by
    nlinarith [sq_nonneg (sinh (π * u.re)), sq_nonneg (cos (π * u.im))]
  have hre0 : u.re = 0 := (mul_eq_zero.mp (sinh_eq_zero.mp hsh)).resolve_left pi_pos.ne'
  rw [cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hk_eq : u.im = (2 * (k : ℝ) + 1) / 2 := by
    have hpi : π ≠ 0 := pi_pos.ne'
    field_simp [hpi] at hk ⊢
    linarith
  have hk0 : k = 0 := by
    have hlt1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hk_eq ▸ hu0] : (-1 : ℝ) < k)
    have hlt2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hk_eq ▸ hu1] : (k : ℝ) < 1)
    omega
  apply hup
  apply Complex.ext <;> simp [hre0, hk_eq, hk0]

private lemma integral_boundary_rect_inv_sub {z w p : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I - p)⁻¹) -
      (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I - p)⁻¹) +
      Complex.I * (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) -
      Complex.I * (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) =
      2 * (π : ℂ) * Complex.I := by
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle hre_le him_le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have hcont : ContinuousOn (Complex.rectBoundary z w) (uIcc 0 4) := hpc1.continuousOn
  have havoid : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ p := fun t _ h ↦
    hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hf_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
    hpc1.intervalIntegrable_deriv
  have hwind := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hf_int] at hwind
  have h2pi_ne : 2 * (π : ℂ) * Complex.I ≠ 0 := by simp [pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t =
      2 * (π : ℂ) * Complex.I := by
    have hmul := congrArg (fun c : ℂ ↦ 2 * (π : ℂ) * Complex.I * c) hwind
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, mul_one] at hmul
  have hcont_f : ContinuousOn (fun u : ℂ ↦ (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by rwa [sub_eq_zero.mp (show u - p = 0 from h0)] at hu)
  have hrect := Complex.integral_rectBoundary hcont_f
  have hcomm : (∫ t in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z w) t • (Complex.rectBoundary z w t - p)⁻¹) =
      ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t - p)⁻¹ * deriv (Complex.rectBoundary z w) t := by
    congr 1; ext t; simp [smul_eq_mul, mul_comm]
  rw [hcomm, hint_eq] at hrect
  simpa [smul_eq_mul] using hrect.symm

private lemma rect_horiz_sub_pole {f : ℂ → ℂ} {z w p r L : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hf_cont : ContinuousOn f (frontier (Complex.Rectangle z w)))
    (hinv_cont : ContinuousOn (fun u : ℂ ↦ r * (u - p)⁻¹) (frontier (Complex.Rectangle z w)))
    {y₀ : ℝ} (hy : y₀ = z.im ∨ y₀ = w.im) :
    (∫ x : ℝ in z.re..w.re, if (x : ℂ) + (y₀ : ℂ) * Complex.I = p then L
        else f ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          r * ((x : ℂ) + (y₀ : ℂ) * Complex.I - p)⁻¹) =
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (y₀ : ℂ) * Complex.I)) -
        r * (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (y₀ : ℂ) * Complex.I - p)⁻¹) := by
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have hne : ∀ x ∈ uIcc z.re w.re, (x : ℂ) + (y₀ : ℂ) * Complex.I ≠ p := fun x _ h ↦ by
    have him : p.im = y₀ := by simpa using congrArg Complex.im h.symm
    rcases hy with rfl | rfl <;> linarith [hp.2.1, hp.2.2]
  have hmap : MapsTo (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I) (uIcc z.re w.re)
      (frontier (Complex.Rectangle z w)) := fun x hx ↦ by
    rw [uIcc_of_le hre_le] at hx
    rw [Complex.frontier_rectangle]
    rcases hy with rfl | rfl
    · exact Or.inl ⟨by simpa [uIcc_of_le hre_le] using hx, Or.inl (by simp)⟩
    · exact Or.inl ⟨by simpa [uIcc_of_le hre_le] using hx, Or.inr (by simp)⟩
  have hf_int : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      volume z.re w.re :=
    (hf_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmap)
      |>.intervalIntegrable
  have hp_int : IntervalIntegrable (fun x : ℝ ↦ r * ((x : ℂ) + (y₀ : ℂ) * Complex.I - p)⁻¹)
      volume z.re w.re :=
    (hinv_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmap)
      |>.intervalIntegrable
  have hcongr : EqOn
      (fun x : ℝ ↦ if (x : ℂ) + (y₀ : ℂ) * Complex.I = p then L
        else f ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          r * ((x : ℂ) + (y₀ : ℂ) * Complex.I - p)⁻¹)
      (fun x : ℝ ↦ f ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
        r * ((x : ℂ) + (y₀ : ℂ) * Complex.I - p)⁻¹) (uIcc z.re w.re) :=
    fun x hx ↦ ite_eq_right (hne x hx)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hf_int hp_int,
    intervalIntegral.integral_const_mul]

private lemma rect_vert_sub_pole {f : ℂ → ℂ} {z w p r L : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hf_cont : ContinuousOn f (frontier (Complex.Rectangle z w)))
    (hinv_cont : ContinuousOn (fun u : ℂ ↦ r * (u - p)⁻¹) (frontier (Complex.Rectangle z w)))
    {x₀ : ℝ} (hx : x₀ = z.re ∨ x₀ = w.re) :
    (∫ y : ℝ in z.im..w.im, if (x₀ : ℂ) + (y : ℂ) * Complex.I = p then L
        else f ((x₀ : ℂ) + (y : ℂ) * Complex.I) -
          r * ((x₀ : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) =
      (∫ y : ℝ in z.im..w.im, f ((x₀ : ℂ) + (y : ℂ) * Complex.I)) -
        r * (∫ y : ℝ in z.im..w.im, ((x₀ : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) := by
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  have hne : ∀ y ∈ uIcc z.im w.im, (x₀ : ℂ) + (y : ℂ) * Complex.I ≠ p := fun y _ h ↦ by
    have hre : p.re = x₀ := by simpa using congrArg Complex.re h.symm
    rcases hx with rfl | rfl <;> linarith [hp.1.1, hp.1.2]
  have hmap : MapsTo (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * Complex.I) (uIcc z.im w.im)
      (frontier (Complex.Rectangle z w)) := fun y hy ↦ by
    rw [uIcc_of_le him_le] at hy
    rw [Complex.frontier_rectangle]
    rcases hx with rfl | rfl
    · exact Or.inr ⟨Or.inl (by simp), by simpa [uIcc_of_le him_le] using hy⟩
    · exact Or.inr ⟨Or.inr (by simp), by simpa [uIcc_of_le him_le] using hy⟩
  have hf_int : IntervalIntegrable (fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      volume z.im w.im :=
    (hf_cont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn hmap).intervalIntegrable
  have hp_int : IntervalIntegrable (fun y : ℝ ↦ r * ((x₀ : ℂ) + (y : ℂ) * Complex.I - p)⁻¹)
      volume z.im w.im :=
    (hinv_cont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn hmap).intervalIntegrable
  have hcongr : EqOn
      (fun y : ℝ ↦ if (x₀ : ℂ) + (y : ℂ) * Complex.I = p then L
        else f ((x₀ : ℂ) + (y : ℂ) * Complex.I) -
          r * ((x₀ : ℂ) + (y : ℂ) * Complex.I - p)⁻¹)
      (fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I) -
        r * ((x₀ : ℂ) + (y : ℂ) * Complex.I - p)⁻¹) (uIcc z.im w.im) :=
    fun y hy ↦ ite_eq_right (hne y hy)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hf_int hp_int,
    intervalIntegral.integral_const_mul]

private lemma integral_boundary_rect_eq_of_simple_pole {f : ℂ → ℂ} {z w p r L : ℂ}
    (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u)
    (htend : Tendsto (fun u ↦ f u - r * (u - p)⁻¹) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (π : ℂ) * Complex.I * r := by
  have hre_le : z.re ≤ w.re := (hp.1.1.trans hp.1.2).le
  have him_le : z.im ≤ w.im := (hp.2.1.trans hp.2.2).le
  have hfr : p ∉ frontier (Complex.Rectangle z w) := by
    have hint := hp
    rw [← Complex.interior_rectangle hre_le him_le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint
  set g : ℂ → ℂ := fun u ↦ if u = p then L else f u - r * (u - p)⁻¹
  have hg_cont : ContinuousOn g (Complex.Rectangle z w) := fun u hu ↦ by
    by_cases hup : u = p
    · subst hup
      have hcont_at : ContinuousAt g u := by
        have hgu : g u = L := by simp [g]
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hgu]
        exact htend.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
          simp [g, Set.mem_compl_singleton_iff.mp hv])
      exact hcont_at.continuousWithinAt
    · have hne_ev : ∀ᶠ v in 𝓝 u, v ≠ p := isOpen_ne.mem_nhds hup
      have hdiff_u : DifferentiableAt ℂ (fun v ↦ f v - r * (v - p)⁻¹) u :=
        (hdiff u hu hup).sub ((differentiableAt_const r).mul
          ((differentiableAt_id.sub (differentiableAt_const p)).inv (sub_ne_zero.mpr hup)))
      exact (hdiff_u.continuousAt.congr (hne_ev.mono fun v hv ↦ by simp [g, hv])).continuousWithinAt
  have hg_diff : ∀ u ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im \ {p}, DifferentiableAt ℂ g u := by
    intro u ⟨hu_in, hup⟩
    have hu_rect : u ∈ Complex.Rectangle z w := by
      rw [← Complex.interior_rectangle hre_le him_le] at hu_in
      exact interior_subset hu_in
    have hne_ev : ∀ᶠ v in 𝓝 u, v ≠ p := isOpen_ne.mem_nhds hup
    have hdiff_u : DifferentiableAt ℂ (fun v ↦ f v - r * (v - p)⁻¹) u :=
      (hdiff u hu_rect hup).sub ((differentiableAt_const r).mul
        ((differentiableAt_id.sub (differentiableAt_const p)).inv (sub_ne_zero.mpr hup)))
    exact hdiff_u.congr_of_eventuallyEq (hne_ev.mono fun v hv ↦ by simp [g, hv])
  have hrect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g z w ({p} : Set ℂ) (countable_singleton p)
    (by simpa [Complex.Rectangle, uIcc_of_le hre_le, uIcc_of_le him_le] using hg_cont)
    (fun u hu ↦ hg_diff u (by
      simpa [uIoo, min_eq_left hre_le, max_eq_right hre_le,
        min_eq_left him_le, max_eq_right him_le] using hu))
  have hcont_f_edge : ContinuousOn f (frontier (Complex.Rectangle z w)) := fun u hu ↦
    (hdiff u (frontier_subset_closure.trans (Complex.isClosed_rectangle z w).closure_eq.subset hu)
      (fun h ↦ hfr (h ▸ hu))).continuousAt.continuousWithinAt
  have hcont_inv_edge :
      ContinuousOn (fun u : ℂ ↦ r * (u - p)⁻¹) (frontier (Complex.Rectangle z w)) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦
      hfr (by rwa [sub_eq_zero.mp (show u - p = 0 from h0)] at hu))
  have hb := rect_horiz_sub_pole (L := L) hp hcont_f_edge hcont_inv_edge (Or.inl rfl)
  have ht := rect_horiz_sub_pole (L := L) hp hcont_f_edge hcont_inv_edge (Or.inr rfl)
  have hr := rect_vert_sub_pole (L := L) hp hcont_f_edge hcont_inv_edge (Or.inr rfl)
  have hl := rect_vert_sub_pole (L := L) hp hcont_f_edge hcont_inv_edge (Or.inl rfl)
  change (∫ x in z.re..w.re, g _) - (∫ x in z.re..w.re, g _) +
      Complex.I • (∫ y in z.im..w.im, g _) - Complex.I • (∫ y in z.im..w.im, g _) = 0 at hrect_zero
  rw [hb, ht, hr, hl] at hrect_zero
  have hinv := integral_boundary_rect_inv_sub hp
  simp only [smul_eq_mul] at hrect_zero
  linear_combination hrect_zero + r * hinv

private lemma tendsto_sech_pole_sub (ω : ℝ) :
    ∃ L : ℂ, Tendsto
      (fun u : ℂ ↦ Complex.exp (-Complex.I * (ω : ℂ) * u) / Complex.cosh ((π : ℂ) * u) -
        (Complex.exp ((ω / 2 : ℝ) : ℂ) / ((π : ℂ) * Complex.I)) *
          (u - (1 / 2 : ℂ) * Complex.I)⁻¹)
      (𝓝[≠] ((1 / 2 : ℂ) * Complex.I)) (𝓝 L) := by
  set p : ℂ := (1 / 2 : ℂ) * Complex.I
  set r : ℂ := Complex.exp ((ω / 2 : ℝ) : ℂ) / ((π : ℂ) * Complex.I)
  set num : ℂ → ℂ := fun u ↦ Complex.exp (-Complex.I * (ω : ℂ) * u)
  set den : ℂ → ℂ := fun u ↦ Complex.cosh ((π : ℂ) * u)
  have hp_mul : (π : ℂ) * p = ((π / 2 : ℝ) : ℂ) * Complex.I := by simp [p]; ring
  have hden0 : den p = 0 := by
    rw [show den p = Complex.cosh ((π : ℂ) * p) from rfl, hp_mul, Complex.cosh_mul_I,
      ← Complex.ofReal_cos, cos_pi_div_two, Complex.ofReal_zero]
  have hderiv_cosh : HasDerivAt den ((π : ℂ) * Complex.I) p := by
    have h1 := (Complex.hasDerivAt_cosh ((π : ℂ) * p)).comp p
      ((hasDerivAt_id p).const_mul (π : ℂ))
    have hval : Complex.sinh ((π : ℂ) * p) = Complex.I := by
      rw [hp_mul, Complex.sinh_mul_I, ← Complex.ofReal_sin, sin_pi_div_two]; simp
    rw [hval, mul_one, mul_comm] at h1
    exact h1
  have hnum_p : num p = Complex.exp ((ω / 2 : ℝ) : ℂ) := by
    simp only [num, p]
    congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hnum_diff : DifferentiableAt ℂ num p :=
    ((differentiableAt_const (-Complex.I * (ω : ℂ))).mul differentiableAt_id).cexp
  have hden_entire : DifferentiableOn ℂ den univ := fun u _ ↦
    ((Complex.differentiable_cosh _).comp u
      ((differentiableAt_const (π : ℂ)).mul differentiableAt_id)).differentiableWithinAt
  have hq_diff : DifferentiableAt ℂ (dslope den p) p :=
    ((Complex.differentiableOn_dslope univ_mem).mpr hden_entire).differentiableAt univ_mem
  have hdslope_val : dslope den p p = (π : ℂ) * Complex.I := by
    rw [dslope_same, hderiv_cosh.deriv]
  have hpi_ne : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') Complex.I_ne_zero
  have hdslope_ne : dslope den p p ≠ 0 := hdslope_val ▸ hpi_ne
  have hnum_slope : Tendsto (fun u ↦ (u - p)⁻¹ * (num u - num p)) (𝓝[≠] p) (𝓝 (deriv num p)) :=
    (hasDerivAt_iff_tendsto_slope.mp hnum_diff.hasDerivAt).congr fun u ↦ by
      rw [slope_def_field, div_eq_inv_mul]
  have hden_slope : Tendsto (fun u ↦ (u - p)⁻¹ * (dslope den p u - (π : ℂ) * Complex.I))
      (𝓝[≠] p) (𝓝 (deriv (dslope den p) p)) := by
    rw [← hdslope_val]
    exact (hasDerivAt_iff_tendsto_slope.mp hq_diff.hasDerivAt).congr fun u ↦ by
      rw [slope_def_field, div_eq_inv_mul]
  have hden_lim : Tendsto (dslope den p) (𝓝[≠] p) (𝓝 ((π : ℂ) * Complex.I)) :=
    hdslope_val ▸ hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨(deriv num p - r * deriv (dslope den p) p) / ((π : ℂ) * Complex.I), ?_⟩
  have hcomb : Tendsto (fun u ↦
      ((u - p)⁻¹ * (num u - num p) -
        r * ((u - p)⁻¹ * (dslope den p u - (π : ℂ) * Complex.I))) / dslope den p u)
      (𝓝[≠] p) (𝓝 ((deriv num p - r * deriv (dslope den p) p) / ((π : ℂ) * Complex.I))) :=
    (hnum_slope.sub (hden_slope.const_mul r)).div hden_lim hpi_ne
  refine hcomb.congr' ?_
  have hev_ne : ∀ᶠ u in 𝓝[≠] p, dslope den p u ≠ 0 :=
    (hq_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hdslope_ne
  filter_upwards [self_mem_nhdsWithin, hev_ne] with u hup hqne
  have hup' : u - p ≠ 0 := sub_ne_zero.mpr hup
  have hdu : den u = (u - p) * dslope den p u := by
    have := sub_smul_dslope den p u
    rw [hden0, sub_zero, smul_eq_mul] at this
    exact this.symm
  simp only [r] at *
  change _ = num u / den u -
    Complex.exp ((ω / 2 : ℝ) : ℂ) / ((π : ℂ) * Complex.I) * (u - p)⁻¹
  rw [hdu, ← hnum_p]
  field_simp [hup', hqne, hpi_ne]
  ring

private lemma tendsto_sech_vertical_edge (ω σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1,
        Complex.exp (-Complex.I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.cosh ((π : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ exp |ω| / sinh (π * R)) ?_
    (tendsto_const_nhds.div_atTop
      (tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop pi_pos)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hbd : ∀ y ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp (-Complex.I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
        Complex.cosh ((π : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        exp |ω| / sinh (π * R) := by
    intro y hy
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    rw [norm_div]
    have hnum : ‖Complex.exp (-Complex.I * (ω : ℂ) *
        (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤ exp |ω| := by
      rw [Complex.norm_exp]
      have hre : (-Complex.I * (ω : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re =
          ω * y := by simp
      rw [hre]
      exact exp_le_exp.mpr (by nlinarith [le_abs_self ω, abs_nonneg ω, hy.1, hy.2])
    have hden : sinh (π * R) ≤
        ‖Complex.cosh ((π : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by
      have hsplit : (π : ℂ) * (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          ((π * (σ * R) : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsplit]
      have h1 := abs_sinh_le_norm_cosh_add_mul_I (π * (σ * R)) (π * y)
      have h2 : |sinh (π * (σ * R))| = sinh (π * R) := by
        rw [abs_sinh, abs_mul, abs_mul, abs_of_pos pi_pos, hσ, one_mul,
          abs_of_pos (by linarith : 0 < R)]
      rwa [h2] at h1
    exact div_le_div₀ (exp_pos _).le hnum (sinh_pos_iff.mpr (by positivity)) hden
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1)] using hnorm

/-- For every `a > 0`, the scaled hyperbolic secant `x ↦ (cosh (a * x))⁻¹` is integrable on `ℝ`. -/
private theorem integrable_inv_cosh_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (cosh (a * x))⁻¹) volume := by
  have hcont : Continuous (fun x : ℝ ↦ (cosh (a * x))⁻¹) :=
    (continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀ fun x ↦ (cosh_pos _).ne'
  refine ((TauCeti.integrable_exp_neg_mul_abs ha).const_mul 2).mono' hcont.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [norm_of_nonneg (inv_nonneg.mpr (cosh_pos _).le)]
  have hcosh : exp (a * |x|) / 2 ≤ cosh (a * x) := by
    rw [← cosh_abs, abs_mul, abs_of_pos ha, cosh_eq]
    linarith [exp_pos (-(a * |x|))]
  calc (cosh (a * x))⁻¹
      ≤ (exp (a * |x|) / 2)⁻¹ := inv_anti₀ (by positivity) hcosh
    _ = 2 * exp (-(a * |x|)) := by rw [inv_div, exp_neg]; ring

/-- For every `a > 0` and `ω : ℝ`, the oscillatory hyperbolic secant
`x ↦ exp (-I * ω * x) / cosh (a * x)` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_I_mul_div_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ))) volume := by
  have hne : ∀ x : ℝ, Complex.cosh ((a : ℂ) * (x : ℂ)) ≠ 0 := fun x ↦ by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.ofReal_ne_zero]
    exact (cosh_pos _).ne'
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ))) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
      (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)) hne
  refine (integrable_inv_cosh_mul ha).mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_div]
  have hnum : ‖Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hden : ‖Complex.cosh ((a : ℂ) * (x : ℂ))‖ = cosh (a * x) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real,
      norm_of_nonneg (cosh_pos _).le]
  rw [hnum, hden, one_div]

/-- Canonical unit-strip hyperbolic secant Fourier integral:
`∫ v, exp (-I * ω * v) / cosh (π * v) = 1 / cosh (ω / 2)`. -/
theorem integral_cexp_neg_I_mul_div_cosh_pi (ω : ℝ) :
    ∫ v : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (v : ℂ)) / Complex.cosh ((π : ℂ) * (v : ℂ)) =
      ((1 / cosh (ω / 2) : ℝ) : ℂ) := by
  set f : ℂ → ℂ := fun u ↦ Complex.exp (-Complex.I * (ω : ℂ) * u) / Complex.cosh ((π : ℂ) * u)
  set p : ℂ := (1 / 2 : ℂ) * Complex.I
  set r : ℂ := Complex.exp ((ω / 2 : ℝ) : ℂ) / ((π : ℂ) * Complex.I)
  obtain ⟨L, hL⟩ := tendsto_sech_pole_sub ω
  have hrect : ∀ R : ℝ, 1 ≤ R →
      ((1 : ℂ) + Complex.exp (ω : ℂ)) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * Complex.I)) =
        2 * (π : ℂ) * Complex.I * r := by
    intro R hR
    set z : ℂ := (-R : ℂ) + (0 : ℂ) * Complex.I
    set w : ℂ := (R : ℂ) + (1 : ℂ) * Complex.I
    have hp_in : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, w, p] <;> linarith
    have hdiff_rect : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u := by
      intro u hu hup
      have him : u.im ∈ Icc (0 : ℝ) 1 := by
        have hu2 := hu.2
        simpa [z, w, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu2
      exact (((differentiableAt_const (-Complex.I * (ω : ℂ))).mul differentiableAt_id).cexp).div
        ((Complex.differentiable_cosh _).comp u
          ((differentiableAt_const (π : ℂ)).mul differentiableAt_id))
        (cosh_pi_mul_ne_zero_of_strip him.1 him.2 hup)
    have hres := integral_boundary_rect_eq_of_simple_pole hp_in hdiff_rect hL
    have hzre : z.re = -R := by simp [z]
    have hzim : z.im = 0 := by simp [z]
    have hwre : w.re = R := by simp [w]
    have hwim : w.im = 1 := by simp [w]
    rw [hzre, hzim, hwre, hwim] at hres
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at hres
    have hbot : (∫ v : ℝ in (-R)..R, f ((v : ℂ) + (0 : ℂ) * Complex.I)) =
        ∫ v : ℝ in (-R)..R, f (v : ℂ) := by congr 1; ext v; simp
    have htop : (∫ v : ℝ in (-R)..R, f ((v : ℂ) + (1 : ℂ) * Complex.I)) =
        -Complex.exp (ω : ℂ) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext v
      have h1 : Complex.exp (-Complex.I * (ω : ℂ) * ((v : ℂ) + (1 : ℂ) * Complex.I)) =
          Complex.exp (ω : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        calc -Complex.I * (ω : ℂ) * ((v : ℂ) + 1 * Complex.I)
            = -Complex.I ^ 2 * (ω : ℂ) + -Complex.I * (ω : ℂ) * (v : ℂ) := by ring
          _ = (ω : ℂ) + -Complex.I * (ω : ℂ) * (v : ℂ) := by rw [Complex.I_sq]; ring
      have h2 : Complex.cosh ((π : ℂ) * ((v : ℂ) + (1 : ℂ) * Complex.I)) =
          -Complex.cosh ((π : ℂ) * (v : ℂ)) := by
        have heq : (π : ℂ) * ((v : ℂ) + (1 : ℂ) * Complex.I) =
            (π : ℂ) * (v : ℂ) + (π : ℂ) * Complex.I := by ring
        rw [heq, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi, sin_pi]
        simp
      simp only [f, h1, h2]; ring
    rw [hbot, htop] at hres
    simp only [Complex.ofReal_neg] at hres
    linear_combination hres
  have hf_int : Integrable (fun v : ℝ ↦ f (v : ℂ)) volume :=
    integrable_cexp_neg_I_mul_div_cosh pi_pos ω
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (ω : ℂ)) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (((1 : ℂ) + Complex.exp (ω : ℂ)) * (∫ v : ℝ, f (v : ℂ)))) := by
    have hmain := intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
    have hr1 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have ht := tendsto_sech_vertical_edge ω 1 (by norm_num)
      refine ht.congr fun R ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [f]
    have hr2 : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have ht := tendsto_sech_vertical_edge ω (-1) (by norm_num)
      refine ht.congr fun R ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [f]
    simpa using ((hmain.const_mul _).add (hr1.const_mul Complex.I)).sub (hr2.const_mul Complex.I)
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((1 : ℂ) + Complex.exp (ω : ℂ)) * (∫ v : ℝ in (-R)..R, f (v : ℂ)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..1, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..1, f ((-R : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (2 * (π : ℂ) * Complex.I * r)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ (hrect R hR).symm)
  have heq := tendsto_nhds_unique hlim_rhs hlim_const
  have h2pi_r : 2 * (π : ℂ) * Complex.I * r = 2 * Complex.exp ((ω / 2 : ℝ) : ℂ) := by
    have hpi_ne : (π : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne') Complex.I_ne_zero
    simp only [r]; field_simp [hpi_ne]
  have h1e_ne : (1 : ℂ) + Complex.exp (ω : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith [exp_pos ω]
  rw [h2pi_r] at heq
  apply mul_left_cancel₀ h1e_ne
  rw [heq]
  have hrhs_real : ((1 : ℂ) + Complex.exp (ω : ℂ)) * ((1 / cosh (ω / 2) : ℝ) : ℂ) =
      2 * Complex.exp ((ω / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    rw [cosh_eq]
    have he1 : exp (ω / 2) * exp (-(ω / 2)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have he2 : exp (ω / 2) * exp (ω / 2) = exp ω := by
      rw [← exp_add]; congr 1; ring
    have hpos : 0 < (exp (ω / 2) + exp (-(ω / 2))) / 2 := by positivity
    field_simp [hpos.ne']
    nlinarith [he1, he2]
  exact hrhs_real.symm

/-- Scaled hyperbolic secant Fourier integral: for `a > 0` and `ω : ℝ`,
`∫ x, exp (-I * ω * x) / cosh (a * x) = π / (a * cosh (π * ω / (2 * a)))`. -/
theorem integral_cexp_neg_I_mul_div_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
        Complex.cosh ((a : ℂ) * (x : ℂ)) =
      ((π / (a * cosh (π * ω / (2 * a))) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun v ↦
    Complex.exp (-Complex.I * ((π * ω / a : ℝ) : ℂ) * (v : ℂ)) / Complex.cosh ((π : ℂ) * (v : ℂ))
  have hcongr : (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ))) = fun x : ℝ ↦ g ((a / π) * x) := by
    ext x
    simp only [g]
    have h1 : -Complex.I * (ω : ℂ) * (x : ℂ) =
        -Complex.I * ((π * ω / a : ℝ) : ℂ) * (((a / π) * x : ℝ) : ℂ) := by
      push_cast; field_simp [ha.ne', pi_ne_zero]
    have h2 : (a : ℂ) * (x : ℂ) = (π : ℂ) * (((a / π) * x : ℝ) : ℂ) := by
      push_cast; field_simp [pi_ne_zero]
    rw [h1, h2]
  have hcov := Measure.integral_comp_mul_left g (a / π)
  rw [inv_div, abs_of_pos (div_pos pi_pos ha)] at hcov
  rw [hcongr, hcov, Complex.real_smul, integral_cexp_neg_I_mul_div_cosh_pi (π * ω / a)]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [show π * ω / a / 2 = π * ω / (2 * a) by ring]
  field_simp [ha.ne', (cosh_pos (π * ω / (2 * a))).ne']

/-- Real cosine transform of the scaled hyperbolic secant: for `a > 0` and `ω : ℝ`,
`∫ x, cos (ω * x) / cosh (a * x) = π / (a * cosh (π * ω / (2 * a)))`. -/
theorem integral_cos_mul_div_cosh {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, cos (ω * x) / cosh (a * x) = π / (a * cosh (π * ω / (2 * a))) := by
  have hint := integrable_cexp_neg_I_mul_div_cosh ha ω
  have hre := congrArg Complex.re (integral_cexp_neg_I_mul_div_cosh ha ω)
  have hcomm : Complex.re (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ))) =
      ∫ x : ℝ, Complex.re (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
        Complex.cosh ((a : ℂ) * (x : ℂ))) := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hcomm, Complex.ofReal_re] at hre
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hre
  have hcosh : Complex.cosh ((a : ℂ) * (x : ℂ)) = ((cosh (a * x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
      ((cos (ω * x) : ℝ) : ℂ) - ((sin (ω * x) : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * (ω : ℂ) * (x : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_neg, sin_neg]
    push_cast; ring
  rw [hcosh, hexp, Complex.div_ofReal_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- Mathlib Fourier transform of the scaled hyperbolic secant: for `a > 0` and `ξ : ℝ`,
`𝓕 (fun x : ℝ ↦ ((cosh (a * x))⁻¹ : ℂ)) ξ = ((π / (a * cosh (π ^ 2 * ξ / a)) : ℝ) : ℂ)`. -/
theorem fourier_inv_cosh {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((cosh (a * x))⁻¹ : ℂ)) ξ = ((π / (a * cosh (π ^ 2 * ξ / a)) : ℝ) : ℂ) := by
  rw [fourier_eq']
  have hcongr : (fun x : ℝ ↦ Complex.exp (↑(-2 * π * (inner ℝ x ξ : ℝ)) * Complex.I) •
        ((cosh (a * x))⁻¹ : ℂ)) =
      fun x : ℝ ↦ Complex.exp (-Complex.I * ((2 * π * ξ : ℝ) : ℂ) * (x : ℂ)) /
        Complex.cosh ((a : ℂ) * (x : ℂ)) := by
    ext x
    rw [smul_eq_mul, div_eq_mul_inv, Complex.ofReal_cosh,
      show Complex.cosh ((a * x : ℝ) : ℂ) = Complex.cosh ((a : ℂ) * (x : ℂ)) by push_cast; rfl]
    congr 2
    push_cast [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  rw [hcongr, integral_cexp_neg_I_mul_div_cosh ha (2 * π * ξ)]
  rw [show π * (2 * π * ξ) / (2 * a) = π ^ 2 * ξ / a by ring]

/-! ### 2. Unit-scale special cases -/

/-- Unit-scale hyperbolic secant integral (`a = 1`):
`∫ x, exp (-I * ω * x) / cosh x = π / cosh (π * ω / 2)`. -/
theorem integral_cexp_neg_I_mul_div_cosh_one (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) / Complex.cosh (x : ℂ) =
      ((π / cosh (π * ω / 2) : ℝ) : ℂ) := by
  simpa using integral_cexp_neg_I_mul_div_cosh one_pos ω

/-- Zero-frequency value of the Fourier transform of the unit-scale hyperbolic secant:
`𝓕 (fun x : ℝ ↦ ((cosh x)⁻¹ : ℂ)) 0 = π`. -/
theorem fourier_inv_cosh_one_zero :
    𝓕 (fun x : ℝ ↦ ((cosh x)⁻¹ : ℂ)) 0 = (π : ℂ) := by
  simpa using fourier_inv_cosh one_pos 0

end Real
