module

public import PaperLib.NumericalAnalysis.Approximation.Sinc.Basis
public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Fourier–Poisson Strip Sinc Interpolation and Indefinite Integration

This module develops exponential error bounds for cardinal Sinc interpolation and Sinc indefinite
integration on closed and open horizontal analytic strips:

1. **Fourier–Poisson strip cardinal Sinc interpolation** (`Sinc.summable_sinc_cardinal`,
   `Sinc.norm_sub_tsum_sinc_cardinal_le`, `Sinc.norm_tsum_int_sub_sum_Icc_le`,
   `Sinc.norm_sub_sum_sinc_cardinal_le`): combines Fourier inversion on $\mathbb{R}$, spectral
   representation of `Sinc.basis`, horizontal Cauchy contour shifting, and Poisson–Cauchy strip
   quadrature (`Quadrature.norm_integral_sub_sincQuadInf_le`) to prove the infinite aliasing bound
   $(e^{-\pi y / h} / (\pi y)) N_1(g, y)$ and its truncated counterpart.
2. **Strip Sinc indefinite integration** (`Sinc.summable_sinc_indef`,
   `Sinc.norm_integral_Iic_sub_tsum_sinc_indef_le`,
   `Sinc.norm_integral_Iic_sub_sum_sinc_indef_le`): splits the error into the high-frequency
   Fourier tail (identified via parametric differentiation and the Riemann–Lebesgue lemma) and the
   strip trapezoidal aliasing error of $g(z)(\frac{1}{2} + \frac{1}{\pi}\mathrm{Si}(\pi(x - z)/h))$
   controlled by `Complex.norm_half_add_sineIntegral_div_pi_le`, yielding
   $(3 h e^{-\pi y / h} / (\pi^2 y)) N_1(g, y)$ and its truncated counterpart.
3. **Open-strip limiting bounds as $y \uparrow d$** (`Sinc.hasBiExpStripDecay_of_openStrip`,
   `Sinc.norm_sub_tsum_sinc_cardinal_openStrip_le`,
   `Sinc.norm_integral_sub_tsum_sincQuad_openStrip_le`,
   `Sinc.norm_integral_Iic_sub_tsum_sinc_indef_openStrip_le`,
   `Sinc.norm_sub_sum_sinc_cardinal_openStrip_le`,
   `Sinc.norm_integral_sub_sincQuadTruncComplex_openStrip_le`,
   `Sinc.norm_integral_Iic_sub_sum_sinc_indef_openStrip_le`): transfers infinite aliasing and
   truncated bounds to functions holomorphic only on $\mathcal{D}_d$ with bounded boundary $L^1$
   norms on $(0, d)$.
4. **Concrete non-vacuity witness** (`Sinc.inv_cosh_strip_cardinal_and_indef_bounds`): verifies the
   strip cardinal interpolation and indefinite integration theorems unconditionally on
   $g(z) = (\cosh z)^{-1}$ over `Quadrature.closedStrip (π / 4)`.

## Main declarations

* `Sinc.norm_tsum_int_sub_sum_Icc_le`: symmetric integer tail-splitting bound for absolutely
  summable two-sided series in a complete normed additive commutative group.
* `Sinc.summable_sinc_cardinal`, `Sinc.norm_sub_tsum_sinc_cardinal_le`,
  `Sinc.norm_sub_sum_sinc_cardinal_le`: closed-strip cardinal Sinc interpolation bounds.
* `Sinc.summable_sinc_indef`, `Sinc.norm_integral_Iic_sub_tsum_sinc_indef_le`,
  `Sinc.norm_integral_Iic_sub_sum_sinc_indef_le`: closed-strip Sinc indefinite integration bounds.
* `Sinc.hasBiExpStripDecay_of_openStrip`, `Sinc.norm_sub_tsum_sinc_cardinal_openStrip_le`,
  `Sinc.norm_integral_sub_tsum_sincQuad_openStrip_le`,
  `Sinc.norm_integral_Iic_sub_tsum_sinc_indef_openStrip_le`,
  `Sinc.norm_sub_sum_sinc_cardinal_openStrip_le`,
  `Sinc.norm_integral_sub_sincQuadTruncComplex_openStrip_le`,
  `Sinc.norm_integral_Iic_sub_sum_sinc_indef_openStrip_le`: open-strip limiting bounds.
* `Sinc.inv_cosh_strip_cardinal_and_indef_bounds`: non-vacuity witness on $g(z) = (\cosh z)^{-1}$.

## References

* Tomoaki Okayama, *Improvement of Sinc-collocation methods for Volterra-Fredholm integral
  equations of the second kind and their theoretical analysis*, arXiv:2503.11569 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sinc

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Real FourierTransform

/-! ### Section 1: Symmetric integer tail splitting and Fourier–Cauchy strip helpers -/

private lemma sum_Icc_int_symm_eq {E : Type*} [AddCommGroup E] (a : ℤ → E) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j =
      (∑ k ∈ Finset.range N, a (-((k : ℤ) + 1))) + ∑ k ∈ Finset.range (N + 1), a (k : ℤ) := by
  let s_neg : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ -((k : ℤ) + 1))
  let s_pos : Finset ℤ := (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ))
  have hdisj : Disjoint s_neg s_pos := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩; omega
  have hunion : Finset.Icc (-(N : ℤ)) N = s_neg ∪ s_pos := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, s_neg, s_pos, Finset.mem_image, Finset.mem_range]
    refine ⟨fun hx ↦ ?_, by rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega⟩
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact Or.inl ⟨(-x - 1).toNat, by omega, by omega⟩
    · exact Or.inr ⟨x.toNat, by omega, by omega⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ hij ↦ by omega),
    Finset.sum_image (fun _ _ _ _ hij ↦ Nat.cast_injective hij)]

/-- Symmetric integer tail splitting: for any absolutely summable two-sided sequence
`a : ℤ → E` in a complete normed additive commutative group `E` and any `N : ℕ`,
`‖(∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j‖ ≤
∑' k : ℕ, (‖a ((k + N + 1 : ℕ) : ℤ)‖ + ‖a (-((k + N + 1 : ℕ) : ℤ))‖)`. -/
theorem norm_tsum_int_sub_sum_Icc_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {a : ℤ → E} (ha : Summable (fun j : ℤ ↦ ‖a j‖)) (N : ℕ) :
    ‖(∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j‖ ≤
      ∑' k : ℕ, (‖a ((k + N + 1 : ℕ) : ℤ)‖ + ‖a (-((k + N + 1 : ℕ) : ℤ))‖) := by
  have haE : Summable a := Summable.of_norm ha
  have hposE : Summable (fun k : ℕ ↦ a (k : ℤ)) := haE.comp_injective Nat.cast_injective
  have hnegE : Summable (fun k : ℕ ↦ a (-((k : ℤ) + 1))) :=
    haE.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  have hposN : Summable (fun k : ℕ ↦ ‖a ((k + N + 1 : ℕ) : ℤ)‖) :=
    ha.comp_injective (fun _ _ h ↦ by omega)
  have hnegN : Summable (fun k : ℕ ↦ ‖a (-((k + N + 1 : ℕ) : ℤ))‖) :=
    ha.comp_injective (fun _ _ h ↦ by omega)
  have hsub : (∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, a j =
      (∑' k : ℕ, a ((k + N + 1 : ℕ) : ℤ)) + ∑' k : ℕ, a (-((k + N + 1 : ℕ) : ℤ)) := by
    rw [tsum_of_nat_of_neg_add_one hposE hnegE, sum_Icc_int_symm_eq]
    have h1 := hposE.sum_add_tsum_nat_add (N + 1)
    have h2 := hnegE.sum_add_tsum_nat_add N
    have h1' : (∑' k : ℕ, a (k : ℤ)) - ∑ k ∈ Finset.range (N + 1), a (k : ℤ) =
        ∑' k : ℕ, a ((k + N + 1 : ℕ) : ℤ) := by
      have hp : (∑' k : ℕ, a ((k + (N + 1) : ℕ) : ℤ)) = ∑' k : ℕ, a ((k + N + 1 : ℕ) : ℤ) :=
        tsum_congr fun k ↦ congrArg a (by omega)
      rw [hp] at h1; exact sub_eq_of_eq_add' h1.symm
    have h2' : (∑' k : ℕ, a (-((k : ℤ) + 1))) - ∑ k ∈ Finset.range N, a (-((k : ℤ) + 1)) =
        ∑' k : ℕ, a (-((k + N + 1 : ℕ) : ℤ)) := by
      have hn : (∑' k : ℕ, a (-(((k + N : ℕ) : ℤ) + 1))) = ∑' k : ℕ, a (-((k + N + 1 : ℕ) : ℤ)) :=
        tsum_congr fun k ↦ congrArg a (by push_cast; ring)
      rw [hn] at h2; exact sub_eq_of_eq_add' h2.symm
    calc ((∑' k : ℕ, a (k : ℤ)) + ∑' k : ℕ, a (-((k : ℤ) + 1))) -
            ((∑ k ∈ Finset.range N, a (-((k : ℤ) + 1))) + ∑ k ∈ Finset.range (N + 1), a (k : ℤ))
        = ((∑' k : ℕ, a (k : ℤ)) - ∑ k ∈ Finset.range (N + 1), a (k : ℤ)) +
            ((∑' k : ℕ, a (-((k : ℤ) + 1))) - ∑ k ∈ Finset.range N, a (-((k : ℤ) + 1))) := by abel
      _ = (∑' k : ℕ, a ((k + N + 1 : ℕ) : ℤ)) + ∑' k : ℕ, a (-((k + N + 1 : ℕ) : ℤ)) := by
            rw [h1', h2']
  rw [hsub, Summable.tsum_add hposN hnegN]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_tsum_le_tsum_norm hposN) (norm_tsum_le_tsum_norm hnegN))

private lemma tsum_exp_tail_le_div {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (N : ℕ) :
    ∑' k : ℕ, Real.exp (-α * ((k + N + 1 : ℕ) : ℝ) * h) ≤
      Real.exp (-α * (N : ℝ) * h) / (α * h) := by
  let r : ℝ := Real.exp (-α * h)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hterm : (fun k : ℕ ↦ Real.exp (-α * ((k + N + 1 : ℕ) : ℝ) * h)) =
      fun k ↦ (Real.exp (-α * (N : ℝ) * h) * r) * r ^ k := by
    ext k; dsimp [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, mul_assoc, ← div_eq_mul_inv]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hge : α * h * r ≤ 1 - r := by
    have hmul : Real.exp (α * h) * r = 1 := by
      dsimp [r]; rw [← Real.exp_add, show α * h + -α * h = 0 by ring, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (α * h)) hr_pos.le]
  have hfrac : r / (1 - r) ≤ 1 / (α * h) := by rw [div_le_div_iff₀ h1mr (mul_pos hα hh)]; linarith
  exact (mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le).trans_eq (by ring)

private lemma biExp_norm_le_abs {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hC : 0 ≤ C) {z : ℂ}
    (hz : z ∈ Quadrature.closedStrip y) :
    ‖g z‖ ≤ C * Real.exp (-min α_neg α_pos * |z.re|) := by
  rcases le_total z.re 0 with hx | hx
  · exact (hg.2.2.1 z hz hx).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [abs_of_nonpos hx]; nlinarith [min_le_left α_neg α_pos])) hC)
  · exact (hg.2.2.2 z hz hx).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [abs_of_nonneg hx]; nlinarith [min_le_right α_neg α_pos])) hC)

private lemma abs_le_of_mem_uIcc_zero {c s : ℝ} (hs : s ∈ uIcc 0 c) : |s| ≤ |c| := by
  rcases le_total 0 c with hc0 | hc0
  · rw [uIcc_of_le hc0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hc0]; exact hs.2
  · rw [uIcc_of_ge hc0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hc0]; linarith [hs.1]

private lemma mul_nonneg_of_mem_uIcc_zero {ω c s : ℝ} (hωc : 0 ≤ ω * c) (hs : s ∈ uIcc 0 c) :
    0 ≤ ω * s := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [uIcc_of_ge hc.le] at hs; nlinarith [hs.1, hs.2]
  · simp_all
  · rw [uIcc_of_le hc.le] at hs; nlinarith [hs.1, hs.2]

private lemma norm_exp_neg_I_mul_add_mul_I (ξ t c : ℝ) :
    ‖Complex.exp (-I * (ξ : ℂ) * ((t : ℂ) + (c : ℂ) * I))‖ = Real.exp (ξ * c) := by
  rw [Complex.norm_exp]; congr 1
  simp only [neg_mul, mul_re, neg_re, I_re, zero_mul, I_im, mul_im, ofReal_re, ofReal_im,
    add_re, add_im, one_mul, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
  ring

private lemma fourier_ang_eq_shifted {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C)
    {ξ c : ℝ} (hc : |c| < y) (hξc : ξ * c ≤ 0) :
    (∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) =
      ∫ t : ℝ, g ((t : ℂ) + (c : ℂ) * I) *
        Complex.exp (-I * (ξ : ℂ) * ((t : ℂ) + (c : ℂ) * I)) := by
  rcases eq_or_ne c 0 with rfl | _
  · simp
  let F : ℂ → ℂ := fun z ↦ g z * Complex.exp (-I * (ξ : ℂ) * z)
  have hy0 : 0 ≤ y := (abs_nonneg c).trans hc.le
  have hF_norm : ∀ (t s : ℝ), ‖F ((t : ℂ) + (s : ℂ) * I)‖ =
      ‖g ((t : ℂ) + (s : ℂ) * I)‖ * Real.exp (ξ * s) := fun t s ↦ by
    dsimp [F]; rw [norm_mul, norm_exp_neg_I_mul_add_mul_I]
  have h_int_s : ∀ s : ℝ, |s| ≤ y → Integrable (fun t : ℝ ↦ F ((t : ℂ) + (s : ℂ) * I)) :=
    fun s hs ↦ ((hg.integrable_horiz hα_neg hα_pos hs).norm.mul_const (Real.exp (ξ * s))).mono'
      ((hg.2.1.comp_continuous (by fun_prop) fun _ ↦ by simpa using hs).mul
        (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun t ↦ by rw [hF_norm])
  have h_lhs : Tendsto (fun R : ℝ ↦ ∫ t : ℝ in -R..R, F t) atTop (𝓝 (∫ t : ℝ, F t)) := by
    simpa using intervalIntegral_tendsto_integral (h_int_s 0 (by simpa using hy0))
      tendsto_neg_atTop_atBot tendsto_id
  have h_rhs : Tendsto (fun R : ℝ ↦ ∫ t : ℝ in -R..R, F ((t : ℂ) + (c : ℂ) * I)) atTop
      (𝓝 (∫ t : ℝ, F ((t : ℂ) + (c : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (h_int_s c hc.le) tendsto_neg_atTop_atBot tendsto_id
  set α := min α_neg α_pos
  have hα : 0 < α := lt_min hα_neg hα_pos
  have hv_zero : Tendsto (fun R : ℝ ↦
      I * (∫ s : ℝ in (0 : ℝ)..c, F ((R : ℂ) + (s : ℂ) * I)) -
        I * (∫ s : ℝ in (0 : ℝ)..c, F (-(R : ℂ) + (s : ℂ) * I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ 2 * C * |c| * Real.exp (-α * R)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hside : ∀ x : ℝ, |x| = R →
          ‖∫ s : ℝ in (0 : ℝ)..c, F ((x : ℂ) + (s : ℂ) * I)‖ ≤
            C * Real.exp (-α * R) * |c| := fun x hxR ↦ by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := C * Real.exp (-α * R)) fun s hs ↦ ?_).trans_eq (by simp)
        have hs_mem : s ∈ uIcc 0 c := uIoc_subset_uIcc hs
        have hs_strip : (x : ℂ) + (s : ℂ) * I ∈ Quadrature.closedStrip y := by
          simpa [Quadrature.mem_closedStrip_iff] using (abs_le_of_mem_uIcc_zero hs_mem).trans hc.le
        rw [hF_norm]
        have hξs : ξ * s ≤ 0 := by
          have := mul_nonneg_of_mem_uIcc_zero (ω := -ξ) (by linarith) hs_mem; linarith
        refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hξs)).trans
          ((biExp_norm_le_abs hg hC hs_strip).trans_eq ?_)
        have hre : ((x : ℂ) + (s : ℂ) * I).re = x := by simp
        rw [hre, hxR]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_I, one_mul]
      have hposR := hside R (abs_of_nonneg hR)
      have hnegR := hside (-R) (by rw [abs_neg, abs_of_nonneg hR])
      simp only [ofReal_neg] at hnegR; linarith
    · simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hα))).congr fun R ↦ by simp).const_mul (2 * C * |c|)
  have hsub_lim : Tendsto (fun R : ℝ ↦ (∫ t : ℝ in -R..R, F ((t : ℂ) + (c : ℂ) * I)) -
      (I * (∫ s : ℝ in (0 : ℝ)..c, F ((R : ℂ) + (s : ℂ) * I)) -
        I * (∫ s : ℝ in (0 : ℝ)..c, F (-(R : ℂ) + (s : ℂ) * I))))
      atTop (𝓝 (∫ t : ℝ, F ((t : ℂ) + (c : ℂ) * I))) := by
    simpa only [sub_zero] using h_rhs.sub hv_zero
  change ∫ t : ℝ, F t = ∫ t : ℝ, F ((t : ℂ) + (c : ℂ) * I)
  refine tendsto_nhds_unique (h_lhs.congr' ?_) hsub_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    F (-(R : ℂ)) ((R : ℂ) + (c : ℂ) * I)
    ((hg.1.mono fun _ hw ↦
      (abs_le_of_mem_uIcc_zero (by simpa using hw.2)).trans_lt hc).mul (by fun_prop))
  simp only [neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, neg_im, neg_zero, add_im, mul_im, zero_add, smul_eq_mul,
    ofReal_zero, ofReal_neg, zero_mul] at hcauchy
  linear_combination hcauchy

private lemma tendsto_horiz_norm_integral_nhdsLT {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun c : ℝ ↦ ∫ t : ℝ, ‖g ((t : ℂ) + ((σ * c : ℝ) : ℂ) * I)‖)
      (𝓝[<] y) (𝓝 (∫ t : ℝ, ‖g ((t : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖)) := by
  let α : ℝ := min α_neg α_pos
  have hα : 0 < α := lt_min hα_neg hα_pos
  have hbound_int : Integrable (fun t : ℝ ↦ C * Real.exp (-α * |t|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hα 0).const_mul C)
      (fun t (ht : t ≤ 0) ↦ by simp [abs_of_nonpos ht]) measurableSet_Iic).union
      (IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C)
      (fun t (ht : 0 < t) ↦ by simp [abs_of_pos ht]) measurableSet_Ioi)
  have hmem_c : ∀ {c : ℝ}, c ∈ Ioo 0 y → ∀ t : ℝ,
      (t : ℂ) + ((σ * c : ℝ) : ℂ) * I ∈ Quadrature.closedStrip y := fun hc t ↦ by
    rw [Quadrature.mem_closedStrip_iff]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
      zero_add]
    rw [abs_mul, hσ, one_mul, abs_of_pos hc.1]; exact hc.2.le
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ C * Real.exp (-α * |t|)) ?_ ?_ hbound_int (Eventually.of_forall fun t ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsLT hy] with c hc
    exact ((hg.2.1.comp_continuous (by fun_prop) (hmem_c hc)).norm).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT hy] with c hc
    exact Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; simpa using biExp_norm_le_abs hg hC (hmem_c hc t)
  · have hmem_y : (t : ℂ) + ((σ * y : ℝ) : ℂ) * I ∈ Quadrature.closedStrip y := by
      rw [Quadrature.mem_closedStrip_iff]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
        zero_add]
      rw [abs_mul, hσ, one_mul, abs_of_pos hy]
    refine ((hg.2.1 _ hmem_y).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)).norm
    · exact ((by fun_prop : Continuous fun c : ℝ ↦
        (t : ℂ) + ((σ * c : ℝ) : ℂ) * I).tendsto y).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hy] with c hc using hmem_c hc t

private lemma norm_fourier_ang_le_side {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C)
    {ξ σ : ℝ} (hσ : |σ| = 1) (hξσ : ξ * σ ≤ 0) :
    ‖∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)‖ ≤
      Real.exp (ξ * (σ * y)) * ∫ t : ℝ, ‖g ((t : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖ := by
  have hlim_exp : Tendsto (fun c : ℝ ↦ Real.exp (ξ * (σ * c))) (𝓝[<] y)
      (𝓝 (Real.exp (ξ * (σ * y)))) :=
    ((by fun_prop : Continuous fun c : ℝ ↦ Real.exp (ξ * (σ * c))).tendsto y).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto (hlim_exp.mul (tendsto_horiz_norm_integral_nhdsLT hg hy hα_neg hα_pos hC
    σ hσ)) ?_
  filter_upwards [Ioo_mem_nhdsLT hy] with c hc
  rw [fourier_ang_eq_shifted hg hα_neg hα_pos hC (c := σ * c)
    (by rw [abs_mul, hσ, one_mul, abs_of_pos hc.1]; exact hc.2)
    (by rw [← mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hξσ hc.1.le)]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hrew : (fun t : ℝ ↦ ‖g ((t : ℂ) + ((σ * c : ℝ) : ℂ) * I) *
      Complex.exp (-I * (ξ : ℂ) * ((t : ℂ) + ((σ * c : ℝ) : ℂ) * I))‖) =
      fun t : ℝ ↦ ‖g ((t : ℂ) + ((σ * c : ℝ) : ℂ) * I)‖ * Real.exp (ξ * (σ * c)) := by
    ext t; rw [norm_mul, norm_exp_neg_I_mul_add_mul_I]
  rw [hrew, MeasureTheory.integral_mul_const, mul_comm]

private lemma fourier_real_eq_fourier_ang (g : ℂ → ℂ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ g t) ξ =
      ∫ t : ℝ, g t * Complex.exp (-I * ((2 * Real.pi * ξ : ℝ) : ℂ) * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1 with t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

private lemma continuous_fourier_ang {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 ≤ y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) :
    Continuous (fun ξ : ℝ ↦ ∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) := by
  have hF : Continuous (𝓕 (fun t : ℝ ↦ g t)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hg.integrable_real hy hα_neg hα_pos)
  have hrew : (fun ξ : ℝ ↦ ∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) =
      fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ g t) (ξ / (2 * Real.pi)) := by
    ext ξ; rw [fourier_real_eq_fourier_ang, mul_div_cancel₀ ξ (by positivity)]
  rw [hrew]; exact hF.comp (by fun_prop)

private lemma integrable_fourier_ang {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) :
    Integrable (fun ξ : ℝ ↦ ∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) := by
  have hbound_int :
      Integrable (fun ξ : ℝ ↦ Real.exp (-|ξ| * y) * Quadrature.stripBoundaryL1 g y) := by
    refine Integrable.mul_const ?_ _
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (IntegrableOn.congr_fun (integrableOn_exp_mul_Iic hy 0)
      (fun ξ (hξ : ξ ≤ 0) ↦ by simp [abs_of_nonpos hξ, mul_comm]) measurableSet_Iic).union
      (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0)
      (fun ξ (hξ : 0 < ξ) ↦ by simp [abs_of_pos hξ, mul_comm]) measurableSet_Ioi)
  refine hbound_int.mono' (continuous_fourier_ang hg hy.le hα_neg hα_pos).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Quadrature.stripBoundaryL1_def]
  have hnn1 : 0 ≤ ∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * I)‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hnn2 : 0 ≤ ∫ t : ℝ, ‖g ((t : ℂ) - (y : ℂ) * I)‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rcases le_total 0 ξ with hξ | hξ
  · have h := norm_fourier_ang_le_side hg hy hα_neg hα_pos hC (σ := -1) (by norm_num) (by linarith)
    simp_rw [show ∀ t : ℝ, (t : ℂ) + (((-1 : ℝ) * y : ℝ) : ℂ) * I = (t : ℂ) - (y : ℂ) * I from
      fun _ ↦ by push_cast; ring, show (-1 : ℝ) * y = -y by ring] at h
    refine h.trans ?_
    rw [abs_of_nonneg hξ, show ξ * -y = -ξ * y by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn1) (Real.exp_pos _).le
  · have h := norm_fourier_ang_le_side hg hy hα_neg hα_pos hC (σ := 1) (by norm_num) (by linarith)
    simp only [one_mul] at h
    refine h.trans ?_
    rw [abs_of_nonpos hξ, neg_neg]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn2) (Real.exp_pos _).le

private lemma fourier_ang_inversion {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (x : ℝ) :
    g x = (1 / (2 * Real.pi : ℂ)) *
      ∫ ξ : ℝ, (∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) *
        Complex.exp (I * (ξ : ℂ) * x) := by
  have hg_int : Integrable (fun t : ℝ ↦ g t) := hg.integrable_real hy.le hα_neg hα_pos
  have hg_cont : Continuous (fun t : ℝ ↦ g t) :=
    hg.2.1.comp_continuous (by fun_prop) fun _ ↦ by simpa using hy.le
  have hF_int : Integrable (𝓕 (fun t : ℝ ↦ g t)) :=
    ((integrable_fourier_ang hg hy hα_neg hα_pos hC).comp_mul_left'
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)).congr
      (Eventually.of_forall fun ξ ↦ (fourier_real_eq_fourier_ang g ξ).symm)
  have hinv := hg_int.fourierInv_fourier_eq hF_int hg_cont.continuousAt (v := x)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ (∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) *
      Complex.exp (I * (ξ : ℂ) * x)) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)), Complex.real_smul,
    ofReal_inv, ofReal_mul, ofReal_ofNat] at hsub
  rw [← hinv, one_div, ← hsub]
  congr 1 with ξ
  rw [fourier_real_eq_fourier_ang, smul_eq_mul, mul_comm]; congr 2; push_cast; ring

private lemma integral_highFreq_fourier_ang_le {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) :
    ∫ ξ in (Icc (-(Real.pi / h)) (Real.pi / h))ᶜ,
        ‖∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)‖ ≤
      (Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y := by
  set W : ℝ := Real.pi / h
  have hW : 0 < W := div_pos Real.pi_pos hh
  have hcompl : (Icc (-W) W)ᶜ = Iio (-W) ∪ Ioi W := by
    ext ξ; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]; push Not
    exact ⟨fun h' ↦ (lt_or_ge ξ (-W)).imp_right h', fun h12 h3 ↦ h12.elim (fun _ ↦ by linarith) id⟩
  have hdisj : Disjoint (Iio (-W)) (Ioi W) := Set.disjoint_left.mpr fun ξ h1 h2 ↦ by
    simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
  have hint_norm := (integrable_fourier_ang hg hy hα_neg hα_pos hC).norm
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_norm.integrableOn
    hint_norm.integrableOn]
  have h_pos : ∫ ξ in Ioi W, ‖∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)‖ ≤
      (Real.exp (-Real.pi * y / h) / y) * ∫ t : ℝ, ‖g ((t : ℂ) - (y : ℂ) * I)‖ := by
    refine (MeasureTheory.setIntegral_mono_on hint_norm.integrableOn
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) W).mul_const
        (∫ t : ℝ, ‖g ((t : ℂ) - (y : ℂ) * I)‖)) measurableSet_Ioi
      fun ξ (hξ : W < ξ) ↦ ?_).trans_eq ?_
    · have h1 := norm_fourier_ang_le_side hg hy hα_neg hα_pos hC (σ := -1) (by norm_num)
        (by linarith)
      simp_rw [show ∀ t : ℝ, (t : ℂ) + (((-1 : ℝ) * y : ℝ) : ℂ) * I = (t : ℂ) - (y : ℂ) * I from
        fun _ ↦ by push_cast; ring, show (-1 : ℝ) * y = -y by ring] at h1
      rwa [show ξ * -y = -y * ξ by ring] at h1
    · rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hy) W,
        neg_div_neg_eq, show -y * W = -Real.pi * y / h by dsimp [W]; ring]
  have h_neg : ∫ ξ in Iio (-W), ‖∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)‖ ≤
      (Real.exp (-Real.pi * y / h) / y) * ∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * I)‖ := by
    refine (MeasureTheory.setIntegral_mono_on hint_norm.integrableOn
      (((integrableOn_exp_mul_Iic hy (-W)).mono_set Iio_subset_Iic_self).mul_const
        (∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * I)‖))
      measurableSet_Iio fun ξ (hξ : ξ < -W) ↦ ?_).trans_eq ?_
    · have h1 := norm_fourier_ang_le_side hg hy hα_neg hα_pos hC (σ := 1) (by norm_num)
        (by linarith)
      simp only [one_mul] at h1
      rwa [mul_comm ξ y] at h1
    · rw [MeasureTheory.integral_mul_const,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic,
        integral_exp_mul_Iic hy (-W), show y * (-W) = -Real.pi * y / h by dsimp [W]; ring]
  rw [Quadrature.stripBoundaryL1_def, mul_add]; linarith

/-! ### Section 2: Fourier–Poisson strip cardinal Sinc interpolation -/

/-- Under `Quadrature.HasBiExpStripDecay g y α_neg α_pos C` with `0 ≤ y`, `0 < α_neg`, `0 < α_pos`,
and `0 < h`, the cardinal Sinc series `j ↦ g (j * h) * (Sinc.basis j h x : ℂ)` is summable. -/
theorem summable_sinc_cardinal {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 ≤ y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hh : 0 < h) (x : ℝ) :
    Summable (fun j : ℤ ↦ g (j * h) * (basis j h x : ℂ)) := by
  refine Summable.of_norm_bounded (hg.summable_sample hy hα_neg hα_pos hh).norm fun j ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_basis_le_one j h x)

private lemma basis_eq_spectral_integral {h : ℝ} (hh : 0 < h) (j : ℤ) (x : ℝ) :
    (basis j h x : ℂ) = ((h : ℂ) / (2 * Real.pi : ℂ)) *
      ∫ ω in (-(Real.pi / h))..(Real.pi / h),
        Complex.exp (I * (ω : ℂ) * ((x - j * h : ℝ) : ℂ)) := by
  set u : ℝ := x - j * h
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  by_cases hu : u = 0
  · have hxj : x = j * h := sub_eq_zero.mp hu
    rw [hxj, basis_self, hu]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast; field_simp [hpi, hhC]; ring
  · have huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
    have hIu : I * (u : ℂ) ≠ 0 := mul_ne_zero I_ne_zero huC
    let F : ℝ → ℂ := fun ω ↦ Complex.exp (I * (ω : ℂ) * (u : ℂ)) / (I * (u : ℂ))
    have hderiv : ∀ ω ∈ uIcc (-(Real.pi / h)) (Real.pi / h),
        HasDerivAt F (Complex.exp (I * (ω : ℂ) * (u : ℂ))) ω := fun ω _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ) * (u : ℂ)) (I * (u : ℂ)) ω :=
        (((Complex.ofRealCLM.hasDerivAt (x := ω)).const_mul I).mul_const (u : ℂ)).congr_deriv
          (by simp)
      exact (hlin.cexp.div_const (I * (u : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hIu)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp [F]
    have harg : (Real.pi * u / h : ℝ) ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hu) hh.ne'
    rw [basis_def, show Real.pi * (x - j * h) / h = Real.pi * u / h by rfl,
      Real.sinc_of_ne_zero harg, ofReal_div, ofReal_sin, Complex.sin]
    have he1 : I * ((Real.pi / h : ℝ) : ℂ) * (u : ℂ) = ((Real.pi * u / h : ℝ) : ℂ) * I := by
      push_cast; ring
    have he2 : I * ((-(Real.pi / h) : ℝ) : ℂ) * (u : ℂ) = -(((Real.pi * u / h : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [he1, he2]
    push_cast; field_simp [hpi, hhC, huC, I_ne_zero]
    linear_combination (Complex.exp (-((Real.pi : ℂ) * (u : ℂ) * I / (h : ℂ))) -
      Complex.exp ((Real.pi : ℂ) * (u : ℂ) * I / (h : ℂ))) * Complex.I_sq

private lemma tsum_sinc_cardinal_eq_integral {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 ≤ y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hh : 0 < h) (x : ℝ) :
    (∑' j : ℤ, g (j * h) * (basis j h x : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ω in (-(Real.pi / h))..(Real.pi / h),
          Complex.exp (I * (ω : ℂ) * x) *
            ((h : ℂ) * ∑' j : ℤ, g (j * h) * Complex.exp (-I * (ω : ℂ) * (j * h))) := by
  set W : ℝ := Real.pi / h
  let f : ℤ → C(ℝ, ℂ) := fun j ↦
    ⟨fun ω ↦ g (j * h) * Complex.exp (I * (ω : ℂ) * ((x - j * h : ℝ) : ℂ)), by fun_prop⟩
  have hf_sum : Summable fun j : ℤ ↦
      ‖(f j).restrict (⟨uIcc (-W) W, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hg.summable_sample hy hα_neg hα_pos hh).norm
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    rintro ⟨ω, _⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, norm_mul, Complex.norm_exp]
    simp
  have hlhs : (∑' j : ℤ, g (j * h) * (basis j h x : ℂ)) =
      ((h : ℂ) / (2 * Real.pi : ℂ)) * ∑' j : ℤ, ∫ ω in (-W)..W, f j ω := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [basis_eq_spectral_integral hh j x, ← mul_assoc, mul_comm (g _), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    rfl
  rw [hlhs, intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum,
    show ((h : ℂ) / (2 * Real.pi : ℂ)) = (1 / (2 * Real.pi : ℂ)) * (h : ℂ) by ring,
    mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  rw [← mul_assoc, mul_comm (Complex.exp _) (h : ℂ), mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp [f]
  rw [show I * (ω : ℂ) * ((x - j * h : ℝ) : ℂ) =
      I * (ω : ℂ) * (x : ℂ) + (-I * (ω : ℂ) * ((j : ℂ) * h)) by push_cast; ring, Complex.exp_add]
  ring

private lemma hasBiExpStripDecay_mul_exp_neg_I {g : ℂ → ℂ} {y α_neg α_pos C : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hC : 0 ≤ C) (ω : ℝ) :
    Quadrature.HasBiExpStripDecay (fun z : ℂ ↦ g z * Complex.exp (-I * (ω : ℂ) * z))
      y α_neg α_pos (C * Real.exp (|ω| * y)) := by
  have hexp_le : ∀ z ∈ Quadrature.closedStrip y,
      ‖Complex.exp (-I * (ω : ℂ) * z)‖ ≤ Real.exp (|ω| * y) := fun z hz ↦ by
    rw [Complex.norm_exp, show (-I * (ω : ℂ) * z).re = ω * z.im by simp [mul_re, mul_im]]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Quadrature.mem_closedStrip_iff.mp hz)
        (abs_nonneg ω))
  refine ⟨hg.1.mul (by fun_prop), hg.2.1.mul (by fun_prop), fun z hz hzre ↦ ?_, fun z hz hzre ↦ ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hg.2.2.1 z hz hzre) (hexp_le z hz) (norm_nonneg _)
      (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)
  · rw [norm_mul]
    exact (mul_le_mul (hg.2.2.2 z hz hzre) (hexp_le z hz) (norm_nonneg _)
      (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)

/-- **Fourier–Poisson strip cardinal Sinc interpolation aliasing bound**: for $y > 0$,
$\alpha_-, \alpha_+ > 0$, $C \ge 0$, `Quadrature.HasBiExpStripDecay g y α_neg α_pos C`, $h > 0$,
and $x \in \mathbb{R}$,
`‖g x - ∑' j : ℤ, g (j * h) * (Sinc.basis j h x : ℂ)‖ ≤
(Real.exp (-Real.pi * y / h) / (Real.pi * y)) * Quadrature.stripBoundaryL1 g y`. -/
theorem norm_sub_tsum_sinc_cardinal_le {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) (x : ℝ) :
    ‖g x - ∑' j : ℤ, g (j * h) * (basis j h x : ℂ)‖ ≤
      (Real.exp (-Real.pi * y / h) / (Real.pi * y)) * Quadrature.stripBoundaryL1 g y := by
  set W : ℝ := Real.pi / h
  have hW : 0 < W := div_pos Real.pi_pos hh
  let gHat : ℝ → ℂ := fun ξ ↦ ∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)
  have hgHat_int : Integrable (fun ξ : ℝ ↦ gHat ξ * Complex.exp (I * (ξ : ℂ) * x)) :=
    (integrable_fourier_ang hg hy hα_neg hα_pos hC).norm.mono'
      ((continuous_fourier_ang hg hy.le hα_neg hα_pos).aestronglyMeasurable.mul
        (by fun_prop : Continuous _).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_exp]; simp [gHat])
  have hsplit : (∫ ξ : ℝ, gHat ξ * Complex.exp (I * (ξ : ℂ) * x)) =
      (∫ ω in (-W)..W, gHat ω * Complex.exp (I * (ω : ℂ) * x)) +
        ∫ ξ in (Icc (-W) W)ᶜ, gHat ξ * Complex.exp (I * (ξ : ℂ) * x) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hgHat_int,
      intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  let S : ℝ → ℂ := fun ω ↦ (h : ℂ) * ∑' j : ℤ, g (j * h) * Complex.exp (-I * (ω : ℂ) * (j * h))
  have hS_int : IntervalIntegrable (fun ω : ℝ ↦ Complex.exp (I * (ω : ℂ) * x) * S ω)
      volume (-W) W := by
    have hcont_S : Continuous S := continuous_const.mul (continuous_tsum
      (u := fun j : ℤ ↦ ‖g (j * h)‖) (fun j ↦ by fun_prop)
      (hg.summable_sample hy.le hα_neg hα_pos hh).norm fun j ω ↦ by
        rw [norm_mul, Complex.norm_exp]; simp)
    exact ((by fun_prop : Continuous _).mul hcont_S).intervalIntegrable _ _
  have hdiff : g x - ∑' j : ℤ, g (j * h) * (basis j h x : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ((∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * x) * (gHat ω - S ω)) +
          ∫ ξ in (Icc (-W) W)ᶜ, gHat ξ * Complex.exp (I * (ξ : ℂ) * x)) := by
    rw [fourier_ang_inversion hg hy hα_neg hα_pos hC x,
      tsum_sinc_cardinal_eq_integral hg hy.le hα_neg hα_pos hh x]
    change (1 / (2 * Real.pi : ℂ)) * (∫ ξ : ℝ, gHat ξ * Complex.exp (I * (ξ : ℂ) * x)) -
        (1 / (2 * Real.pi : ℂ)) * (∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * x) * S ω) = _
    rw [hsplit, ← mul_sub]; congr 1
    have hsub_ivl : (∫ ω in (-W)..W, gHat ω * Complex.exp (I * (ω : ℂ) * x)) -
        (∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * x) * S ω) =
        ∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * x) * (gHat ω - S ω) := by
      rw [← intervalIntegral.integral_sub hgHat_int.intervalIntegrable hS_int]
      exact intervalIntegral.integral_congr fun ω _ ↦ by ring
    linear_combination hsub_ivl
  have hlow : ‖∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * x) * (gHat ω - S ω)‖ ≤
      (Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y := by
    let N_up : ℝ := ∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * I)‖
    let N_dn : ℝ := ∫ t : ℝ, ‖g ((t : ℂ) - (y : ℂ) * I)‖
    set κ : ℝ := Real.exp (-Real.pi * y / h) / (2 * Real.sinh (Real.pi * y / h))
    have hpt : ∀ ω ∈ Icc (-W) W,
        ‖Complex.exp (I * (ω : ℂ) * x) * (gHat ω - S ω)‖ ≤
          κ * (Real.exp (ω * y) * N_up + Real.exp (-ω * y) * N_dn) := fun ω _ ↦ by
      have hunit : ‖Complex.exp (I * (ω : ℂ) * x)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, hunit, one_mul]
      have hq := Quadrature.norm_integral_sub_sincQuadInf_le
        (hasBiExpStripDecay_mul_exp_neg_I hg hC ω) hy hα_neg hα_pos
        (mul_nonneg hC (Real.exp_pos _).le) hh
      refine hq.trans_eq ?_; congr 1; rw [Quadrature.stripBoundaryL1_def]
      have hup : (∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * I) *
          Complex.exp (-I * (ω : ℂ) * ((t : ℂ) + (y : ℂ) * I))‖) = Real.exp (ω * y) * N_up := by
        have hrew : (fun t : ℝ ↦ ‖g ((t : ℂ) + (y : ℂ) * I) *
            Complex.exp (-I * (ω : ℂ) * ((t : ℂ) + (y : ℂ) * I))‖) =
            fun t : ℝ ↦ ‖g ((t : ℂ) + (y : ℂ) * I)‖ * Real.exp (ω * y) := by
          ext t; rw [norm_mul, norm_exp_neg_I_mul_add_mul_I]
        rw [hrew, MeasureTheory.integral_mul_const, mul_comm]
      have hdn : (∫ t : ℝ, ‖g ((t : ℂ) - (y : ℂ) * I) *
          Complex.exp (-I * (ω : ℂ) * ((t : ℂ) - (y : ℂ) * I))‖) = Real.exp (-ω * y) * N_dn := by
        have hrew : (fun t : ℝ ↦ ‖g ((t : ℂ) - (y : ℂ) * I) *
            Complex.exp (-I * (ω : ℂ) * ((t : ℂ) - (y : ℂ) * I))‖) =
            fun t : ℝ ↦ ‖g ((t : ℂ) - (y : ℂ) * I)‖ * Real.exp (-ω * y) := by
          ext t
          have h1 := norm_exp_neg_I_mul_add_mul_I ω t (-y)
          have hsub_y : (t : ℂ) + ((-y : ℝ) : ℂ) * I = (t : ℂ) - (y : ℂ) * I := by
            push_cast; ring
          rw [hsub_y, show ω * (-y) = -ω * y by ring] at h1
          rw [norm_mul, h1]
        rw [hrew, MeasureTheory.integral_mul_const, mul_comm]
      rw [hup, hdn]
    have h_int_exp : ∀ σ : ℝ, |σ| = 1 →
        ∫ ω in (-W)..W, Real.exp ((σ * y) * ω) = 2 * Real.sinh (Real.pi * y / h) / y :=
      fun σ hσ ↦ by
        have hσy : σ * y ≠ 0 := mul_ne_zero (by intro h0; simp [h0] at hσ) hy.ne'
        have hd : ∀ ω ∈ uIcc (-W) W,
            HasDerivAt (fun s : ℝ ↦ Real.exp ((σ * y) * s) / (σ * y))
              (Real.exp ((σ * y) * ω)) ω := fun ω _ ↦
          (((hasDerivAt_id' ω).const_mul (σ * y)).exp.div_const (σ * y)).congr_deriv
            (by simp [mul_div_cancel_right₀ _ hσy])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          show (σ * y) * W = σ * (Real.pi * y / h) by dsimp [W]; ring,
          show (σ * y) * (-W) = -(σ * (Real.pi * y / h)) by dsimp [W]; ring,
          ← sub_div, show Real.exp (σ * (Real.pi * y / h)) -
            Real.exp (-(σ * (Real.pi * y / h))) = 2 * Real.sinh (σ * (Real.pi * y / h)) by
          rw [Real.sinh_eq]; ring]
        rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
        · simp [mul_div_assoc]
        · rw [neg_mul, one_mul, Real.sinh_neg]; field_simp [hy.ne']
    have hint_lhs : IntervalIntegrable
        (fun ω : ℝ ↦ ‖Complex.exp (I * (ω : ℂ) * x) * (gHat ω - S ω)‖) volume (-W) W :=
      ((hgHat_int.intervalIntegrable.sub hS_int).congr fun ω _ ↦ by ring).norm
    have hcalc : ∫ ω in (-W)..W, κ * (Real.exp (ω * y) * N_up + Real.exp (-ω * y) * N_dn) =
        (Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        show ∫ ω in (-W)..W, Real.exp (ω * y) = 2 * Real.sinh (Real.pi * y / h) / y by
          simpa [mul_comm] using h_int_exp 1 (by norm_num),
        show ∫ ω in (-W)..W, Real.exp (-ω * y) = 2 * Real.sinh (Real.pi * y / h) / y by
          simpa [neg_mul, mul_comm] using h_int_exp (-1) (by norm_num),
        Quadrature.stripBoundaryL1_def]
      have hsinh_ne : Real.sinh (Real.pi * y / h) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
      dsimp [κ, N_up, N_dn]; field_simp [hsinh_ne, hy.ne']
    exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      ((intervalIntegral.integral_mono_on (by linarith) hint_lhs
        ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt).trans_eq hcalc)
  have hhigh : ‖∫ ξ in (Icc (-W) W)ᶜ, gHat ξ * Complex.exp (I * (ξ : ℂ) * x)‖ ≤
      (Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hrew : (fun ξ : ℝ ↦ ‖gHat ξ * Complex.exp (I * (ξ : ℂ) * x)‖) = fun ξ : ℝ ↦ ‖gHat ξ‖ := by
      ext ξ; rw [norm_mul, Complex.norm_exp]; simp
    rw [hrew]; exact integral_highFreq_fourier_ang_le hg hy hα_neg hα_pos hC hh
  rw [hdiff, norm_mul, norm_div, norm_one, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
    rw [← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]]
  have htri := (norm_add_le _ _).trans (add_le_add hlow hhigh)
  calc (1 / (2 * Real.pi)) *
        ‖(∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * x) * (gHat ω - S ω)) +
          ∫ ξ in (Icc (-W) W)ᶜ, gHat ξ * Complex.exp (I * (ξ : ℂ) * x)‖
      ≤ (1 / (2 * Real.pi)) * ((Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y +
          (Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (Real.exp (-Real.pi * y / h) / (Real.pi * y)) * Quadrature.stripBoundaryL1 g y := by ring

private lemma norm_tsum_sub_sum_biExp_weighted_le {g : ℂ → ℂ} {y α_neg α_pos C h B : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 ≤ y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) (hB : 0 ≤ B)
    {w : ℤ → ℂ} (hw : ∀ j : ℤ, ‖w j‖ ≤ B) (N : ℕ) :
    ‖(∑' j : ℤ, g (j * h) * w j) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * w j‖ ≤
      (B * C / h) *
        (Real.exp (-α_neg * N * h) / α_neg + Real.exp (-α_pos * N * h) / α_pos) := by
  have hsum : Summable (fun j : ℤ ↦ ‖g (j * h) * w j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _))
      ((hg.summable_sample hy hα_neg hα_pos hh).norm.mul_right B)
  refine (norm_tsum_int_sub_sum_Icc_le hsum N).trans ?_
  have hmem : ∀ r : ℝ, (r : ℂ) ∈ Quadrature.closedStrip y := fun _ ↦ by simpa using hy
  have hpos_pt : ∀ k : ℕ, ‖g (((k + N + 1 : ℕ) : ℤ) * h) * w ((k + N + 1 : ℕ) : ℤ)‖ ≤
      (B * C) * Real.exp (-α_pos * ((k + N + 1 : ℕ) : ℝ) * h) := fun k ↦ by
    have hre : 0 ≤ ((((k + N + 1 : ℕ) : ℝ) * h : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
    have hg_le : ‖g (((k + N + 1 : ℕ) : ℤ) * h)‖ ≤
        C * Real.exp (-α_pos * ((k + N + 1 : ℕ) : ℝ) * h) := by
      simpa [ofReal_mul, ofReal_natCast, mul_assoc] using hg.2.2.2 _ (hmem _) hre
    rw [norm_mul]
    exact (mul_le_mul hg_le (hw _) (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans_eq
      (by ring)
  have hneg_pt : ∀ k : ℕ, ‖g ((-((k + N + 1 : ℕ) : ℤ)) * h) * w (-((k + N + 1 : ℕ) : ℤ))‖ ≤
      (B * C) * Real.exp (-α_neg * ((k + N + 1 : ℕ) : ℝ) * h) := fun k ↦ by
    have hre : ((-((k + N + 1 : ℕ) : ℝ) * h : ℝ) : ℂ).re ≤ 0 := by
      rw [ofReal_re]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hh.le
    have hg_le : ‖g ((-((k + N + 1 : ℕ) : ℤ)) * h)‖ ≤
        C * Real.exp (-α_neg * ((k + N + 1 : ℕ) : ℝ) * h) := by
      have h1 := hg.2.2.1 _ (hmem _) hre
      have hcast : (((-((k + N + 1 : ℕ) : ℝ) * h : ℝ) : ℂ)) =
          ((-((k + N + 1 : ℕ) : ℤ) : ℂ) * (h : ℂ)) := by push_cast; ring
      rw [ofReal_re, hcast] at h1
      exact h1.trans_eq (by congr 2; ring)
    rw [norm_mul]
    exact (mul_le_mul hg_le (hw _) (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).trans_eq
      (by ring)
  have hs_exp : ∀ {α : ℝ}, 0 < α →
      Summable (fun k : ℕ ↦ (B * C) * Real.exp (-α * ((k + N + 1 : ℕ) : ℝ) * h)) := fun {α} hα ↦
    ((summable_geometric_of_lt_one (Real.exp_pos (-α * h)).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left
      ((B * C) * Real.exp (-α * ((N + 1 : ℕ) : ℝ) * h))).congr fun k ↦ by
        rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; push_cast; ring
  have hsum_pos : Summable (fun k : ℕ ↦
      ‖g (((k + N + 1 : ℕ) : ℤ) * h) * w ((k + N + 1 : ℕ) : ℤ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpos_pt (hs_exp hα_pos)
  have hsum_neg : Summable (fun k : ℕ ↦
      ‖g ((-((k + N + 1 : ℕ) : ℤ)) * h) * w (-((k + N + 1 : ℕ) : ℤ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hneg_pt (hs_exp hα_neg)
  simp only [Int.cast_neg]
  rw [Summable.tsum_add hsum_pos hsum_neg]
  have h1 : (∑' k : ℕ, ‖g (((k + N + 1 : ℕ) : ℤ) * h) * w ((k + N + 1 : ℕ) : ℤ)‖) ≤
      (B * C) * (Real.exp (-α_pos * (N : ℝ) * h) / (α_pos * h)) := by
    refine (Summable.tsum_le_tsum hpos_pt hsum_pos (hs_exp hα_pos)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_exp_tail_le_div hα_pos hh N) (mul_nonneg hB hC)
  have h2 : (∑' k : ℕ, ‖g ((-((k + N + 1 : ℕ) : ℤ)) * h) * w (-((k + N + 1 : ℕ) : ℤ))‖) ≤
      (B * C) * (Real.exp (-α_neg * (N : ℝ) * h) / (α_neg * h)) := by
    refine (Summable.tsum_le_tsum hneg_pt hsum_neg (hs_exp hα_neg)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_exp_tail_le_div hα_neg hh N) (mul_nonneg hB hC)
  exact (add_le_add h1 h2).trans_eq (by field_simp [hh.ne', hα_neg.ne', hα_pos.ne']; ring)

/-- **Truncated strip cardinal Sinc interpolation error bound**: for $y > 0$,
$\alpha_-, \alpha_+ > 0$, $C \ge 0$, `Quadrature.HasBiExpStripDecay g y α_neg α_pos C`, $h > 0$,
$N \in \mathbb{N}$, and $x \in \mathbb{R}$,
`‖g x - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (Sinc.basis j h x : ℂ)‖ ≤
(Real.exp (-Real.pi * y / h) / (Real.pi * y)) * Quadrature.stripBoundaryL1 g y +
(C / h) * (Real.exp (-α_neg * N * h) / α_neg + Real.exp (-α_pos * N * h) / α_pos)`. -/
theorem norm_sub_sum_sinc_cardinal_le {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) (N : ℕ) (x : ℝ) :
    ‖g x - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (basis j h x : ℂ)‖ ≤
      (Real.exp (-Real.pi * y / h) / (Real.pi * y)) * Quadrature.stripBoundaryL1 g y +
        (C / h) * (Real.exp (-α_neg * N * h) / α_neg + Real.exp (-α_pos * N * h) / α_pos) := by
  have h1 := norm_sub_tsum_sinc_cardinal_le hg hy hα_neg hα_pos hC hh x
  have h2 := norm_tsum_sub_sum_biExp_weighted_le hg hy.le hα_neg hα_pos hC hh zero_le_one
    (w := fun j ↦ (basis j h x : ℂ)) (fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_basis_le_one j h x) N
  rw [one_mul] at h2
  have htri := norm_sub_le_norm_sub_add_norm_sub (g x)
    (∑' j : ℤ, g (j * h) * (basis j h x : ℂ))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (basis j h x : ℂ))
  linarith

/-! ### Section 3: Strip Sinc indefinite integration -/

/-- Under `Quadrature.HasBiExpStripDecay g y α_neg α_pos C` with `0 ≤ y`, `0 < α_neg`, `0 < α_pos`,
and `0 < h`, the Sinc indefinite integration series `j ↦ g (j * h) * (Sinc.indefBasis j h x : ℂ)`
is summable. -/
theorem summable_sinc_indef {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 ≤ y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hh : 0 < h) (x : ℝ) :
    Summable (fun j : ℤ ↦ g (j * h) * (indefBasis j h x : ℂ)) := by
  refine Summable.of_norm_bounded ((hg.summable_sample hy hα_neg hα_pos hh).norm.mul_right
    ((11 / 10 : ℝ) * h)) fun j ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_indefBasis_le hh.le j x) (norm_nonneg _)

private lemma sinh_div_eq_integral_cosh {a : ℝ} (ha : a ≠ 0) :
    Real.sinh a / a = ∫ t in (0 : ℝ)..1, Real.cosh (a * t) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sinh (a * s) / a) (Real.cosh (a * t)) t := fun t _ ↦
    ((((hasDerivAt_id' t).const_mul a).sinh).div_const a).congr_deriv
      (by simp [mul_div_cancel_right₀ _ ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]; simp

private lemma sinh_div_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.sinh u / u ≤ Real.sinh v / v := by
  rw [sinh_div_eq_integral_cosh hu.ne', sinh_div_eq_integral_cosh (hu.trans_le huv).ne']
  exact intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht ↦
      Real.cosh_le_cosh.mpr <| by
        rw [abs_of_nonneg (mul_nonneg hu.le ht.1),
          abs_of_nonneg (mul_nonneg (hu.trans_le huv).le ht.1)]
        exact mul_le_mul_of_nonneg_right huv ht.1

private lemma one_le_sinh_div {v : ℝ} (hv : 0 < v) : 1 ≤ Real.sinh v / v := by
  rw [sinh_div_eq_integral_cosh hv.ne']
  exact (show (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) by simp).trans_le <|
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ ↦ Real.one_le_cosh (v * t)

private lemma hasDerivAt_integral_Iic_of_integrable {f : ℝ → ℂ} (hf_int : Integrable f)
    (hf_cont : Continuous f) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in Iic u, f t) (f x) x := by
  have hfin : HasDerivAt (fun u : ℝ ↦ ∫ t in x..u, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hf_int.intervalIntegrable
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
  have heq : (fun u : ℝ ↦ (∫ t in Iic x, f t) + ∫ t in x..u, f t) =
      fun u : ℝ ↦ ∫ t in Iic u, f t := by
    ext u
    rcases le_total x u with hxu | hux
    · rw [intervalIntegral.integral_of_le hxu, ← MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun t h1 h2 ↦ by simp only [mem_Iic, mem_Ioc] at h1 h2; linarith)
        measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioc_eq_Iic hxu]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hux]
      have hU := MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun t h1 h2 ↦ by simp only [mem_Iic, mem_Ioc] at h1 h2; linarith)
        measurableSet_Ioc (hf_int.integrableOn (s := Iic u)) (hf_int.integrableOn (s := Ioc u x))
      rw [Iic_union_Ioc_eq_Iic hux] at hU; linear_combination hU
  rw [← heq]; exact hfin.const_add (∫ t in Iic x, f t)

private lemma tendsto_integral_Iic_atBot {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun x : ℝ ↦ ∫ t in Iic x, f t) atBot (𝓝 0) := by
  have hrew : (fun x : ℝ ↦ ∫ t in Iic x, f t) = fun x : ℝ ↦ ∫ t : ℝ, (Iic x).indicator f t := by
    ext x; rw [MeasureTheory.integral_indicator measurableSet_Iic]
  rw [hrew, show (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) by simp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun x ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun x ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Iic x <;> simp [ht])
    hf.norm (Eventually.of_forall fun t ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot t] with x hx
  simp [Set.indicator_of_notMem (show t ∉ Iic x from not_le.mpr hx)]

private lemma indef_E1_eq_highFreq {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) (x : ℝ) :
    (∫ t in Iic x, g t) -
        (∫ t : ℝ, g t * ((1 / 2 : ℂ) +
          Complex.sineIntegral ((Real.pi : ℂ) * ((x : ℂ) - t) / h) / (Real.pi : ℂ))) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ξ in (Icc (-(Real.pi / h)) (Real.pi / h))ᶜ,
          ((∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) / (I * (ξ : ℂ))) *
            Complex.exp (I * (ξ : ℂ) * x) := by
  set W : ℝ := Real.pi / h
  have hW : 0 < W := div_pos Real.pi_pos hh
  have hg_int : Integrable (fun t : ℝ ↦ g t) := hg.integrable_real hy.le hα_neg hα_pos
  have hg_cont : Continuous (fun t : ℝ ↦ g t) :=
    hg.2.1.comp_continuous (by fun_prop) fun _ ↦ by simpa using hy.le
  let gHat : ℝ → ℂ := fun ξ ↦ ∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)
  have hgHat_cont : Continuous gHat := continuous_fourier_ang hg hy.le hα_neg hα_pos
  have hgHat_int : Integrable gHat := integrable_fourier_ang hg hy hα_neg hα_pos hC
  let ψ : ℝ → ℝ → ℂ := fun u t ↦
    g t * ((1 / 2 : ℂ) + Complex.sineIntegral ((Real.pi : ℂ) * ((u : ℂ) - t) / h) / (Real.pi : ℂ))
  have hψ_real : ∀ u t : ℝ, ψ u t = g t *
      ((1 / 2 + Real.sineIntegral (Real.pi * (u - t) / h) / Real.pi : ℝ) : ℂ) := fun u t ↦ by
    dsimp [ψ]
    rw [show (Real.pi : ℂ) * ((u : ℂ) - (t : ℂ)) / (h : ℂ) = ((Real.pi * (u - t) / h : ℝ) : ℂ) by
      push_cast; rfl, Complex.sineIntegral_ofReal]; push_cast; rfl
  have hψ_bound : ∀ u t : ℝ, ‖ψ u t‖ ≤ (11 / 10 : ℝ) * ‖g t‖ := fun u t ↦ by
    rw [hψ_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.abs_half_add_sineIntegral_div_pi_le _) (norm_nonneg _)
  let E1 : ℝ → ℂ := fun u ↦ (∫ t in Iic u, g t) - ∫ t : ℝ, ψ u t
  let K_hf : ℝ → ℂ := (Icc (-W) W)ᶜ.indicator (fun ξ ↦ gHat ξ / (I * (ξ : ℂ)))
  let E1t : ℝ → ℂ :=
    fun u ↦ (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ, K_hf ξ * Complex.exp (I * (ξ : ℂ) * u)
  have hK_meas : AEStronglyMeasurable K_hf volume :=
    (hgHat_cont.aestronglyMeasurable.mul
      (Measurable.inv
        (by fun_prop : Continuous fun ξ : ℝ ↦ I * (ξ : ℂ)).measurable).aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.indicator measurableSet_Icc.compl
  have hK_int : Integrable K_hf := by
    refine (hgHat_int.norm.const_mul (h / Real.pi)).mono' hK_meas (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [K_hf]
    by_cases hξ : ξ ∈ (Icc (-W) W)ᶜ
    · rw [Set.indicator_of_mem hξ, norm_div, norm_mul, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have habs : W ≤ |ξ| := by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
        rcases hξ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hW habs).trans_eq
        (by dsimp [W]; field_simp [Real.pi_ne_zero, hh.ne'])
    · rw [Set.indicator_of_notMem hξ, norm_zero]; positivity
  have hderiv_ψ : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ ∫ t : ℝ, ψ v t)
      ((1 / (2 * Real.pi : ℂ)) * ∫ ω in (-W)..W, gHat ω * Complex.exp (I * (ω : ℂ) * u)) u := by
    intro u
    let F' : ℝ → ℝ → ℂ := fun v t ↦
      g t * ((1 / h : ℝ) : ℂ) * PaperLib.Complex.sinc ((Real.pi : ℂ) * ((v : ℂ) - t) / h)
    have hψ_int_u : Integrable (ψ u) :=
      (hg_int.norm.const_mul (11 / 10 : ℝ)).mono'
        (hg_cont.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall (hψ_bound u))
    have h_hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := ψ) (F' := F')
      (bound := fun t : ℝ ↦ (1 / h) * ‖g t‖) (s := univ) (x₀ := u) univ_mem
      (Eventually.of_forall fun v ↦ (hg_cont.mul (by fun_prop)).aestronglyMeasurable) hψ_int_u
      ((hg_cont.mul continuous_const).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun t v _ ↦ by
        dsimp [F']
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          show (Real.pi : ℂ) * ((v : ℂ) - (t : ℂ)) / (h : ℂ) = ((Real.pi * (v - t) / h : ℝ) : ℂ) by
            push_cast; rfl]
        exact (mul_le_mul_of_nonneg_left
          (Complex.norm_sinc_ofReal_le_one _) (by positivity)).trans_eq (by ring))
      (hg_int.norm.const_mul (1 / h))
      (ae_of_all _ fun t v _ ↦ by
        have hlin : HasDerivAt (fun w : ℝ ↦ (Real.pi : ℂ) * ((w : ℂ) - (t : ℂ)) / h)
            ((Real.pi : ℂ) / h) v :=
          ((((Complex.ofRealCLM.hasDerivAt (x := v)).sub_const (t : ℂ)).const_mul
            (Real.pi : ℂ)).div_const (h : ℂ)).congr_deriv (by simp)
        have h1 := ((((Complex.hasDerivAt_sineIntegral _).scomp v hlin).div_const
          (Real.pi : ℂ)).const_add (1 / 2 : ℂ)).const_mul (g t)
        refine h1.congr_deriv ?_
        dsimp [F']; push_cast
        field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, ofReal_ne_zero.mpr hh.ne'])
    refine h_hd.2.congr_deriv ?_
    have hspec : ∀ t : ℝ, F' u t = (1 / (2 * Real.pi : ℂ)) *
        ∫ ω in (-W)..W, (g t * Complex.exp (-I * (ω : ℂ) * t)) *
          Complex.exp (I * (ω : ℂ) * u) := fun t ↦ by
      have hb := basis_eq_spectral_integral hh 0 (u - t)
      rw [basis_def] at hb; simp only [Int.cast_zero, zero_mul, sub_zero] at hb
      dsimp [F']
      rw [show (Real.pi : ℂ) * ((u : ℂ) - (t : ℂ)) / (h : ℂ) = ((Real.pi * (u - t) / h : ℝ) : ℂ) by
        push_cast; rfl, PaperLib.Complex.sinc_ofReal, hb]
      change g t * ((1 / h : ℝ) : ℂ) * (((h : ℂ) / (2 * Real.pi : ℂ)) *
        ∫ ω in (-W)..W, Complex.exp (I * (ω : ℂ) * ((u - t : ℝ) : ℂ))) = _
      rw [← mul_assoc, show g t * ((1 / h : ℝ) : ℂ) * ((h : ℂ) / (2 * Real.pi : ℂ)) =
          (1 / (2 * Real.pi : ℂ)) * g t by push_cast; field_simp [ofReal_ne_zero.mpr hh.ne'],
        mul_assoc, ← intervalIntegral.integral_const_mul (g t)]
      congr 1; refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      rw [show Complex.exp (I * (ω : ℂ) * ((u - t : ℝ) : ℂ)) =
          Complex.exp (-I * (ω : ℂ) * (t : ℂ)) * Complex.exp (I * (ω : ℂ) * (u : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring, ← mul_assoc]
    simp_rw [hspec, MeasureTheory.integral_const_mul]; congr 1
    have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ ‖g p.1‖ * (1 : ℝ))
        (volume.prod (volume.restrict (Ioc (-W) W))) :=
      hg_int.norm.mul_prod (integrable_const (1 : ℝ))
    have hprod_int : Integrable (Function.uncurry fun (t ω : ℝ) ↦
        (g t * Complex.exp (-I * (ω : ℂ) * t)) * Complex.exp (I * (ω : ℂ) * u))
        (volume.prod (volume.restrict (Ioc (-W) W))) :=
      hdom_prod.mono'
        (((hg_cont.comp continuous_fst).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ⟨t, ω⟩ ↦ by
          have h1 : ‖Complex.exp (-I * (ω : ℂ) * t)‖ = 1 := by
            rw [show -I * (ω : ℂ) * t = ((-ω * t : ℝ) : ℂ) * I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          have h2 : ‖Complex.exp (I * (ω : ℂ) * u)‖ = 1 := by
            rw [show I * (ω : ℂ) * u = ((ω * u : ℝ) : ℂ) * I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, h1, h2, mul_one])
    have hrew_l : (∫ t : ℝ, ∫ ω in (-W)..W,
        (g t * Complex.exp (-I * (ω : ℂ) * t)) * Complex.exp (I * (ω : ℂ) * u)) =
        ∫ t : ℝ, ∫ ω in Ioc (-W) W,
          (g t * Complex.exp (-I * (ω : ℂ) * t)) * Complex.exp (I * (ω : ℂ) * u) := by
      congr 1 with t; exact intervalIntegral.integral_of_le (by linarith)
    rw [hrew_l, MeasureTheory.integral_integral_swap hprod_int,
      intervalIntegral.integral_of_le (by linarith)]
    congr 1 with ω; rw [MeasureTheory.integral_mul_const]
  have hderiv_E1t : ∀ u : ℝ, HasDerivAt E1t
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ ξ in (Icc (-W) W)ᶜ, gHat ξ * Complex.exp (I * (ξ : ℂ) * u)) u := fun u ↦ by
    let F : ℝ → ℝ → ℂ := fun v ξ ↦ K_hf ξ * Complex.exp (I * (ξ : ℂ) * v)
    let F' : ℝ → ℝ → ℂ := fun v ξ ↦
      (Icc (-W) W)ᶜ.indicator gHat ξ * Complex.exp (I * (ξ : ℂ) * v)
    have h_hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun ξ : ℝ ↦ ‖gHat ξ‖) (s := univ) (x₀ := u) univ_mem
      (Eventually.of_forall fun v ↦ hK_meas.mul (by fun_prop : Continuous _).aestronglyMeasurable)
      (hK_int.norm.mono' (hK_meas.mul (by fun_prop : Continuous _).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ by rw [norm_mul, Complex.norm_exp]; simp))
      ((hgHat_int.aestronglyMeasurable.indicator measurableSet_Icc.compl).mul
        (by fun_prop : Continuous _).aestronglyMeasurable)
      (ae_of_all _ fun ξ v _ ↦ by
        dsimp [F']; rw [norm_mul, Complex.norm_exp]
        have hre : (I * (ξ : ℂ) * (v : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one]
        by_cases hξ : ξ ∈ (Icc (-W) W)ᶜ <;> simp [hξ])
      hgHat_int.norm
      (ae_of_all _ fun ξ v _ ↦ by
        dsimp [F, F', K_hf]
        by_cases hξ : ξ ∈ (Icc (-W) W)ᶜ
        · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
          have hξne : (ξ : ℂ) ≠ 0 := by
            simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
            exact ofReal_ne_zero.mpr (by rcases hξ with h1 | h2 <;> linarith)
          have hlin : HasDerivAt (fun w : ℝ ↦ I * (ξ : ℂ) * (w : ℂ)) (I * (ξ : ℂ)) v :=
            ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (I * (ξ : ℂ))).congr_deriv (by simp)
          exact (hlin.cexp.const_mul (gHat ξ / (I * (ξ : ℂ)))).congr_deriv
            (by field_simp [mul_ne_zero I_ne_zero hξne])
        · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ]
          simpa using hasDerivAt_const v (0 : ℂ))
    refine (h_hd.2.const_mul (1 / (2 * Real.pi : ℂ))).congr_deriv ?_
    congr 1; rw [← MeasureTheory.integral_indicator measurableSet_Icc.compl]
    congr 1 with ξ; dsimp [F']; by_cases hξ : ξ ∈ (Icc (-W) W)ᶜ <;> simp [hξ]
  have hderiv_diff : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ E1 v - E1t v) 0 u := fun u ↦ by
    refine (((hasDerivAt_integral_Iic_of_integrable hg_int hg_cont u).sub (hderiv_ψ u)).sub
      (hderiv_E1t u)).congr_deriv ?_
    have hgHat_u : Integrable (fun ξ : ℝ ↦ gHat ξ * Complex.exp (I * (ξ : ℂ) * u)) :=
      hgHat_int.norm.mono'
        (hgHat_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ by rw [norm_mul, Complex.norm_exp]; simp)
    have hsplit_u : (∫ ξ : ℝ, gHat ξ * Complex.exp (I * (ξ : ℂ) * u)) =
        (∫ ω in (-W)..W, gHat ω * Complex.exp (I * (ω : ℂ) * u)) +
          ∫ ξ in (Icc (-W) W)ᶜ, gHat ξ * Complex.exp (I * (ξ : ℂ) * u) := by
      rw [← MeasureTheory.integral_add_compl measurableSet_Icc hgHat_u,
        intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
    have hinv := fourier_ang_inversion hg hy hα_neg hα_pos hC u
    change g u = (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ, gHat ξ * Complex.exp (I * (ξ : ℂ) * u) at hinv
    rw [hinv, hsplit_u]; ring
  have hconst : ∀ u v : ℝ, E1 u - E1t u = E1 v - E1t v :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv_diff u).differentiableAt)
      fun u ↦ (hderiv_diff u).deriv
  have hE1_lim : Tendsto E1 atBot (𝓝 0) := by
    have hψ_lim : Tendsto (fun u : ℝ ↦ ∫ t : ℝ, ψ u t) atBot (𝓝 0) := by
      rw [show (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) by simp]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ (11 / 10 : ℝ) * ‖g t‖)
        (Eventually.of_forall fun u ↦ (hg_cont.mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ Eventually.of_forall (hψ_bound u))
        (hg_int.norm.const_mul (11 / 10 : ℝ)) (Eventually.of_forall fun t ↦ ?_)
      have harg_lim : Tendsto (fun u : ℝ ↦ Real.pi * (u - t) / h) atBot atBot :=
        ((tendsto_id.atBot_add (tendsto_const_nhds (x := -t))).const_mul_atBot
          (div_pos Real.pi_pos hh)).congr fun u ↦ by simp only [id_eq]; ring
      have hR : Tendsto (fun u : ℝ ↦ 1 / 2 + Real.sineIntegral (Real.pi * (u - t) / h) / Real.pi)
          atBot (𝓝 0) := by
        have h1 := ((Real.tendsto_sineIntegral_atBot.comp harg_lim).div_const Real.pi).const_add
          (1 / 2 : ℝ)
        have h0 : 1 / 2 + -(Real.pi / 2) / Real.pi = 0 := by field_simp [Real.pi_ne_zero]; ring
        rwa [h0] at h1
      have hsi_lim : Tendsto (fun u : ℝ ↦
          ((1 / 2 + Real.sineIntegral (Real.pi * (u - t) / h) / Real.pi : ℝ) : ℂ))
          atBot (𝓝 (0 : ℂ)) :=
        ((Complex.continuous_ofReal.tendsto 0).comp hR).congr fun _ ↦ rfl
      simpa only [hψ_real, mul_zero] using hsi_lim.const_mul (g t)
    simpa only [sub_self] using (tendsto_integral_Iic_atBot hg_int).sub hψ_lim
  have hE1t_lim : Tendsto E1t atBot (𝓝 0) := by
    have hrl := (Real.zero_at_infty_fourier K_hf).comp
      ((tendsto_neg_atBot_atTop.const_mul_atTop
        (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))).mono_right atTop_le_cocompact)
    have hrl_congr : Tendsto (fun u : ℝ ↦ ∫ ξ : ℝ, K_hf ξ * Complex.exp (I * (ξ : ℂ) * u))
        atBot (𝓝 0) := hrl.congr fun u ↦ by
      simp only [Function.comp_apply]; rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1 with ξ; rw [smul_eq_mul, mul_comm]; congr 2
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        rw [← ofReal_ofNat, ← ofReal_mul]; exact ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hpi]
    simpa only [E1t, mul_zero] using hrl_congr.const_mul (1 / (2 * Real.pi : ℂ))
  have hzero : E1 x - E1t x = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun u ↦ (hconst u x).symm)
      (by simpa only [sub_self] using hE1_lim.sub hE1t_lim)
  refine (sub_eq_zero.mp hzero).trans ?_
  dsimp [E1t, K_hf, gHat]; rw [← MeasureTheory.integral_indicator measurableSet_Icc.compl]
  congr 2; ext ξ
  by_cases hξ : ξ ∈ (Icc (-W) W)ᶜ <;>
    simp only [hξ, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, zero_mul]

/-- **Strip Sinc indefinite integration infinite aliasing bound**: for $y > 0$,
$\alpha_-, \alpha_+ > 0$, $C \ge 0$, `Quadrature.HasBiExpStripDecay g y α_neg α_pos C`, $h > 0$,
and $x \in \mathbb{R}$,
`‖(∫ t in Set.Iic x, g t) - ∑' j : ℤ, g (j * h) * (Sinc.indefBasis j h x : ℂ)‖ ≤
(3 * h * Real.exp (-Real.pi * y / h) / (Real.pi ^ 2 * y)) * Quadrature.stripBoundaryL1 g y`. -/
theorem norm_integral_Iic_sub_tsum_sinc_indef_le {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) (x : ℝ) :
    ‖(∫ t in Iic x, g t) - ∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ)‖ ≤
      (3 * h * Real.exp (-Real.pi * y / h) / (Real.pi ^ 2 * y)) *
        Quadrature.stripBoundaryL1 g y := by
  set W : ℝ := Real.pi / h
  have hW : 0 < W := div_pos Real.pi_pos hh
  let Φ : ℂ → ℂ := fun z ↦
    g z * ((1 / 2 : ℂ) + Complex.sineIntegral ((Real.pi : ℂ) * ((x : ℂ) - z) / h) / (Real.pi : ℂ))
  have hΦ_grid : (h : ℂ) * ∑' j : ℤ, Φ ((j : ℂ) * h) =
      ∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ) := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp [Φ]
    rw [show (Real.pi : ℂ) * ((x : ℂ) - (j : ℂ) * (h : ℂ)) / (h : ℂ) =
      ((Real.pi * (x - j * h) / h : ℝ) : ℂ) by push_cast; rfl,
      Complex.sineIntegral_ofReal, indefBasis_def]; push_cast; ring
  have hE1 : ‖(∫ t in Iic x, g t) - ∫ t : ℝ, Φ t‖ ≤
      (h * Real.exp (-Real.pi * y / h) / (2 * Real.pi ^ 2 * y)) *
        Quadrature.stripBoundaryL1 g y := by
    rw [indef_E1_eq_highFreq hg hy hα_neg hα_pos hC hh x, norm_mul, norm_div, norm_one,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]]
    have hpt_hf : ∀ ξ ∈ (Icc (-W) W)ᶜ,
        ‖((∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) / (I * (ξ : ℂ))) *
          Complex.exp (I * (ξ : ℂ) * x)‖ ≤
          (h / Real.pi) * ‖∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)‖ := fun ξ hξ ↦ by
      rw [norm_mul, Complex.norm_exp, show (I * (ξ : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero,
        mul_one, norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : W ≤ |ξ| := by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
        rcases hξ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hW habs).trans_eq
        (by dsimp [W]; field_simp [Real.pi_ne_zero, hh.ne'])
    have hint_dom := (integrable_fourier_ang hg hy hα_neg hα_pos hC).norm.const_mul (h / Real.pi)
    have hmeas_div : AEStronglyMeasurable (fun ξ : ℝ ↦
        ((∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) / (I * (ξ : ℂ))) *
          Complex.exp (I * (ξ : ℂ) * x)) (volume.restrict (Icc (-W) W)ᶜ) :=
      ((((continuous_fourier_ang hg hy.le hα_neg hα_pos).aestronglyMeasurable.mul
        (Measurable.inv
          (by fun_prop : Continuous fun ξ : ℝ ↦ I * (ξ : ℂ)).measurable).aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).mul
        (by fun_prop : Continuous _).aestronglyMeasurable).restrict
    have hnorm_int : ‖∫ ξ in (Icc (-W) W)ᶜ,
        ((∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) / (I * (ξ : ℂ))) *
          Complex.exp (I * (ξ : ℂ) * x)‖ ≤
        (h / Real.pi) * (Real.exp (-Real.pi * y / h) / y) * Quadrature.stripBoundaryL1 g y := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hint_lhs : IntegrableOn (fun ξ : ℝ ↦
          ‖((∫ t : ℝ, g t * Complex.exp (-I * (ξ : ℂ) * t)) / (I * (ξ : ℂ))) *
            Complex.exp (I * (ξ : ℂ) * x)‖) (Icc (-W) W)ᶜ :=
        hint_dom.integrableOn.mono' hmeas_div.norm
          (ae_restrict_of_forall_mem measurableSet_Icc.compl fun ξ hξ ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_hf ξ hξ)
      refine (MeasureTheory.setIntegral_mono_on hint_lhs hint_dom.integrableOn
        measurableSet_Icc.compl hpt_hf).trans ?_
      rw [MeasureTheory.integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (integral_highFreq_fourier_ang_le hg hy hα_neg hα_pos hC hh) (by positivity)
    exact (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq (by ring)
  set v : ℝ := Real.pi * y / h
  have hv : 0 < v := by positivity
  set M_si : ℝ := (5 / Real.pi) * (Real.sinh v / v)
  have hM_si_nn : 0 ≤ M_si := by positivity [Real.sinh_pos_iff.mpr hv]
  have hsi_strip : ∀ z ∈ Quadrature.closedStrip y,
      ‖(1 / 2 : ℂ) + Complex.sineIntegral ((Real.pi : ℂ) * ((x : ℂ) - z) / h) / (Real.pi : ℂ)‖ ≤
        M_si := fun z hz ↦ by
    have him : ((Real.pi : ℂ) * ((x : ℂ) - z) / h).im = -(Real.pi * z.im / h) := by
      have hrew : (Real.pi : ℂ) * ((x : ℂ) - z) / (h : ℂ) =
          ((Real.pi * (x - z.re) / h : ℝ) : ℂ) + ((-(Real.pi * z.im / h) : ℝ) : ℂ) * I := by
        conv_lhs => rw [(Complex.re_add_im z).symm]
        push_cast; field_simp [ofReal_ne_zero.mpr hh.ne']; ring
      rw [hrew]; simp
    by_cases hzim : z.im = 0
    · have hreal : (Real.pi : ℂ) * ((x : ℂ) - z) / (h : ℂ) =
          ((Real.pi * (x - z.re) / h : ℝ) : ℂ) := by
        rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hzim])]; push_cast; rfl
      rw [hreal, Complex.sineIntegral_ofReal,
        show (1 / 2 : ℂ) + (Real.sineIntegral (Real.pi * (x - z.re) / h) : ℂ) / (Real.pi : ℂ) =
          ((1 / 2 + Real.sineIntegral (Real.pi * (x - z.re) / h) / Real.pi : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      have h11 : (11 / 10 : ℝ) ≤ 5 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d4]
      exact (Real.abs_half_add_sineIntegral_div_pi_le _).trans <| h11.trans <|
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_sinh_div hv) (by positivity))
    · have hwim_ne : ((Real.pi : ℂ) * ((x : ℂ) - z) / h).im ≠ 0 := by
        rw [him]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hzim) hh.ne')
      have hwim_abs : |((Real.pi : ℂ) * ((x : ℂ) - z) / h).im| = Real.pi * |z.im| / h := by
        rw [him, abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]
      refine (Complex.norm_half_add_sineIntegral_div_pi_le hwim_ne).trans ?_
      rw [hwim_abs]
      exact mul_le_mul_of_nonneg_left (sinh_div_mono (by positivity [abs_pos.mpr hzim])
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Quadrature.mem_closedStrip_iff.mp hz) Real.pi_pos.le) hh.le))
        (by positivity)
  have hΦ_decay : Quadrature.HasBiExpStripDecay Φ y α_neg α_pos (M_si * C) := by
    refine ⟨hg.1.mul ((differentiable_const _).add
        ((Complex.differentiable_sineIntegral.comp (by fun_prop)).div_const _)).differentiableOn,
      hg.2.1.mul (continuous_const.add
        ((Complex.continuous_sineIntegral.comp (by fun_prop)).div_const _)).continuousOn,
      fun z hz hzre ↦ ?_, fun z hz hzre ↦ ?_⟩
    · dsimp [Φ]; rw [norm_mul]
      exact (mul_le_mul (hg.2.2.1 z hz hzre) (hsi_strip z hz) (norm_nonneg _)
        (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)
    · dsimp [Φ]; rw [norm_mul]
      exact (mul_le_mul (hg.2.2.2 z hz hzre) (hsi_strip z hz) (norm_nonneg _)
        (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)
  have hN1_Φ : Quadrature.stripBoundaryL1 Φ y ≤ M_si * Quadrature.stripBoundaryL1 g y := by
    rw [Quadrature.stripBoundaryL1_def, Quadrature.stripBoundaryL1_def, mul_add]
    have hline : ∀ σ : ℝ, |σ| = 1 →
        ∫ t : ℝ, ‖Φ ((t : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖ ≤
          M_si * ∫ t : ℝ, ‖g ((t : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖ := fun σ hσ ↦ by
      have hhy : |σ * y| ≤ y := by rw [abs_mul, hσ, one_mul, abs_of_pos hy]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono (hΦ_decay.integrable_horiz hα_neg hα_pos hhy).norm
        ((hg.integrable_horiz hα_neg hα_pos hhy).norm.const_mul M_si) fun t ↦ ?_
      dsimp [Φ]; rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hsi_strip _ (by simpa [Quadrature.mem_closedStrip_iff] using hhy)) (norm_nonneg _)
    exact add_le_add (by simpa using hline 1 (by norm_num))
      (by simpa [sub_eq_add_neg] using hline (-1) (by norm_num))
  have hE2 : ‖(∫ t : ℝ, Φ t) - ∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ)‖ ≤
      (5 * h * Real.exp (-Real.pi * y / h) / (2 * Real.pi ^ 2 * y)) *
        Quadrature.stripBoundaryL1 g y := by
    rw [← hΦ_grid]
    have hq := Quadrature.norm_integral_sub_sincQuadInf_le hΦ_decay hy hα_neg hα_pos
      (mul_nonneg hM_si_nn hC) hh
    refine hq.trans ((mul_le_mul_of_nonneg_left hN1_Φ
      (div_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two
        (Real.sinh_pos_iff.mpr hv).le))).trans_eq ?_)
    dsimp [M_si, v]
    field_simp [(Real.sinh_pos_iff.mpr hv).ne', Real.pi_ne_zero, hy.ne', hh.ne']
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ t in Iic x, g t) (∫ t : ℝ, Φ t)
    (∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ))
  have hsum_const :
      (h * Real.exp (-Real.pi * y / h) / (2 * Real.pi ^ 2 * y)) * Quadrature.stripBoundaryL1 g y +
      (5 * h * Real.exp (-Real.pi * y / h) / (2 * Real.pi ^ 2 * y)) *
        Quadrature.stripBoundaryL1 g y =
      (3 * h * Real.exp (-Real.pi * y / h) / (Real.pi ^ 2 * y)) *
        Quadrature.stripBoundaryL1 g y := by ring
  linarith

/-- **Truncated strip Sinc indefinite integration error bound**: for $y > 0$,
$\alpha_-, \alpha_+ > 0$, $C \ge 0$, `Quadrature.HasBiExpStripDecay g y α_neg α_pos C`, $h > 0$,
$N \in \mathbb{N}$, and $x \in \mathbb{R}$,
`‖(∫ t in Set.Iic x, g t) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (Sinc.indefBasis j h x : ℂ)‖`
is at most `(3 * h * Real.exp (-Real.pi * y / h) / (Real.pi ^ 2 * y)) *
Quadrature.stripBoundaryL1 g y + (11 / 10) * C * (Real.exp (-α_neg * N * h) / α_neg +
Real.exp (-α_pos * N * h) / α_pos)`. -/
theorem norm_integral_Iic_sub_sum_sinc_indef_le {g : ℂ → ℂ} {y α_neg α_pos C h : ℝ}
    (hg : Quadrature.HasBiExpStripDecay g y α_neg α_pos C) (hy : 0 < y)
    (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h) (N : ℕ) (x : ℝ) :
    ‖(∫ t in Iic x, g t) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (indefBasis j h x : ℂ)‖ ≤
      (3 * h * Real.exp (-Real.pi * y / h) / (Real.pi ^ 2 * y)) *
          Quadrature.stripBoundaryL1 g y +
        (11 / 10) * C *
          (Real.exp (-α_neg * N * h) / α_neg + Real.exp (-α_pos * N * h) / α_pos) := by
  have h1 := norm_integral_Iic_sub_tsum_sinc_indef_le hg hy hα_neg hα_pos hC hh x
  have h2 := norm_tsum_sub_sum_biExp_weighted_le hg hy.le hα_neg hα_pos hC hh
    (B := (11 / 10 : ℝ) * h) (by positivity) (w := fun j ↦ (indefBasis j h x : ℂ)) (fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_indefBasis_le hh.le j x) N
  rw [show (11 / 10 : ℝ) * h * C / h = (11 / 10) * C by field_simp [hh.ne']] at h2
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ t in Iic x, g t)
    (∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (indefBasis j h x : ℂ))
  linarith

/-! ### Section 4: Open-strip limiting bounds as $y \uparrow d$ -/

/-- Any function holomorphic on `Quadrature.openStrip d` with bi-exponential decay across
`Quadrature.openStrip d` satisfies `Quadrature.HasBiExpStripDecay` on every closed substrip
`Quadrature.closedStrip y` with `y < d`. -/
theorem hasBiExpStripDecay_of_openStrip {g : ℂ → ℂ} {d α_neg α_pos C y : ℝ}
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hyd : y < d) :
    Quadrature.HasBiExpStripDecay g y α_neg α_pos C := by
  have hsub : Quadrature.closedStrip y ⊆ Quadrature.openStrip d :=
    fun z hz ↦ (Quadrature.mem_closedStrip_iff.mp hz).trans_lt hyd
  exact ⟨hdiff.mono ((Quadrature.openStrip_subset_closedStrip y).trans hsub),
    hdiff.continuousOn.mono hsub, fun z hz ↦ hneg z (hsub hz), fun z hz ↦ hpos z (hsub hz)⟩

/-- **Open-strip infinite cardinal Sinc interpolation aliasing bound** ($y \uparrow d$). -/
theorem norm_sub_tsum_sinc_cardinal_openStrip_le {g : ℂ → ℂ} {d α_neg α_pos C M h : ℝ}
    (hd : 0 < d) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hM : ∀ y ∈ Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M) (x : ℝ) :
    ‖g x - ∑' j : ℤ, g (j * h) * (basis j h x : ℂ)‖ ≤
      (Real.exp (-Real.pi * d / h) / (Real.pi * d)) * M := by
  have hlim : Tendsto (fun y : ℝ ↦ (Real.exp (-Real.pi * y / h) / (Real.pi * y)) * M)
      (𝓝[<] d) (𝓝 ((Real.exp (-Real.pi * d / h) / (Real.pi * d)) * M)) :=
    ((((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-Real.pi * y / h)).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ ↦ Real.pi * y).continuousAt
      (mul_ne_zero Real.pi_ne_zero hd.ne')).mul continuousAt_const).tendsto).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with y hy
  exact (norm_sub_tsum_sinc_cardinal_le
    (hasBiExpStripDecay_of_openStrip hdiff hneg hpos hy.2) hy.1 hα_neg hα_pos hC hh x).trans
    (mul_le_mul_of_nonneg_left (hM y hy) (by positivity [hy.1]))

/-- **Open-strip infinite trapezoidal (Sinc) quadrature aliasing bound** ($y \uparrow d$). -/
theorem norm_integral_sub_tsum_sincQuad_openStrip_le {g : ℂ → ℂ} {d α_neg α_pos C M h : ℝ}
    (hd : 0 < d) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hM : ∀ y ∈ Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M) :
    ‖(∫ t : ℝ, g t) - (h : ℂ) * ∑' j : ℤ, g (j * h)‖ ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * M := by
  have hlim : Tendsto (fun y : ℝ ↦
      (Real.exp (-Real.pi * y / h) / (2 * Real.sinh (Real.pi * y / h))) * M)
      (𝓝[<] d) (𝓝 ((Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * M)) :=
    ((((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-Real.pi * y / h)).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ ↦ 2 * Real.sinh (Real.pi * y / h)).continuousAt
      (mul_ne_zero two_ne_zero (Real.sinh_pos_iff.mpr (by positivity)).ne')).mul
      continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with y hy
  exact (Quadrature.norm_integral_sub_sincQuadInf_le
    (hasBiExpStripDecay_of_openStrip hdiff hneg hpos hy.2) hy.1 hα_neg hα_pos hC hh).trans
    (mul_le_mul_of_nonneg_left (hM y hy)
      (div_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two
        (Real.sinh_pos_iff.mpr (by positivity [hy.1])).le)))

/-- **Open-strip infinite Sinc indefinite integration aliasing bound** ($y \uparrow d$). -/
theorem norm_integral_Iic_sub_tsum_sinc_indef_openStrip_le {g : ℂ → ℂ} {d α_neg α_pos C M h : ℝ}
    (hd : 0 < d) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hM : ∀ y ∈ Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M) (x : ℝ) :
    ‖(∫ t in Iic x, g t) - ∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ)‖ ≤
      (3 * h * Real.exp (-Real.pi * d / h) / (Real.pi ^ 2 * d)) * M := by
  have hlim : Tendsto (fun y : ℝ ↦ (3 * h * Real.exp (-Real.pi * y / h) / (Real.pi ^ 2 * y)) * M)
      (𝓝[<] d) (𝓝 ((3 * h * Real.exp (-Real.pi * d / h) / (Real.pi ^ 2 * d)) * M)) :=
    ((((by fun_prop : Continuous fun y : ℝ ↦ 3 * h * Real.exp (-Real.pi * y / h)).continuousAt.div
      (by fun_prop : Continuous fun y : ℝ ↦ Real.pi ^ 2 * y).continuousAt
      (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) hd.ne')).mul
      continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with y hy
  exact (norm_integral_Iic_sub_tsum_sinc_indef_le
    (hasBiExpStripDecay_of_openStrip hdiff hneg hpos hy.2) hy.1 hα_neg hα_pos hC hh x).trans
    (mul_le_mul_of_nonneg_left (hM y hy) (by positivity [hy.1]))

/-- **Open-strip truncated cardinal Sinc interpolation error bound** ($y \uparrow d$). -/
theorem norm_sub_sum_sinc_cardinal_openStrip_le {g : ℂ → ℂ} {d α_neg α_pos C M h : ℝ}
    (hd : 0 < d) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hM : ∀ y ∈ Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M) (N : ℕ) (x : ℝ) :
    ‖g x - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (basis j h x : ℂ)‖ ≤
      (Real.exp (-Real.pi * d / h) / (Real.pi * d)) * M +
        (C / h) * (Real.exp (-α_neg * N * h) / α_neg + Real.exp (-α_pos * N * h) / α_pos) := by
  have h1 := norm_sub_tsum_sinc_cardinal_openStrip_le hd hα_neg hα_pos hC hh hdiff hneg hpos hM x
  have h2 := norm_tsum_sub_sum_biExp_weighted_le
    (hasBiExpStripDecay_of_openStrip hdiff hneg hpos hd) le_rfl hα_neg hα_pos hC hh zero_le_one
    (w := fun j ↦ (basis j h x : ℂ)) (fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_basis_le_one j h x) N
  rw [one_mul] at h2
  have htri := norm_sub_le_norm_sub_add_norm_sub (g x)
    (∑' j : ℤ, g (j * h) * (basis j h x : ℂ))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (basis j h x : ℂ))
  linarith

/-- **Open-strip truncated complex Sinc quadrature error bound** ($y \uparrow d$). -/
theorem norm_integral_sub_sincQuadTruncComplex_openStrip_le {g : ℂ → ℂ} {d α_neg α_pos C M h : ℝ}
    (hd : 0 < d) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hM : ∀ y ∈ Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M) (N_neg N_pos : ℕ) :
    ‖(∫ t : ℝ, g t) - Quadrature.sincQuadTruncComplex g h N_neg N_pos‖ ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) * M +
        (C / α_pos) * Real.exp (-α_pos * N_pos * h) +
        (C / α_neg) * Real.exp (-α_neg * N_neg * h) := by
  have h1 := norm_integral_sub_tsum_sincQuad_openStrip_le hd hα_neg hα_pos hC hh hdiff hneg hpos hM
  have h2 := Quadrature.norm_sincQuadInf_sub_sincQuadTrunc_le
    (hasBiExpStripDecay_of_openStrip hdiff hneg hpos hd) le_rfl hα_neg hα_pos hC hh N_neg N_pos
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ t : ℝ, g t)
    ((h : ℂ) * ∑' j : ℤ, g (j * h)) (Quadrature.sincQuadTruncComplex g h N_neg N_pos)
  rw [Quadrature.sincQuadTruncComplex_def] at htri ⊢; linarith

/-- **Open-strip truncated Sinc indefinite integration error bound** ($y \uparrow d$). -/
theorem norm_integral_Iic_sub_sum_sinc_indef_openStrip_le {g : ℂ → ℂ} {d α_neg α_pos C M h : ℝ}
    (hd : 0 < d) (hα_neg : 0 < α_neg) (hα_pos : 0 < α_pos) (hC : 0 ≤ C) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ g (Quadrature.openStrip d))
    (hneg : ∀ z ∈ Quadrature.openStrip d, z.re ≤ 0 → ‖g z‖ ≤ C * Real.exp (α_neg * z.re))
    (hpos : ∀ z ∈ Quadrature.openStrip d, 0 ≤ z.re → ‖g z‖ ≤ C * Real.exp (-α_pos * z.re))
    (hM : ∀ y ∈ Ioo 0 d, Quadrature.stripBoundaryL1 g y ≤ M) (N : ℕ) (x : ℝ) :
    ‖(∫ t in Iic x, g t) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (indefBasis j h x : ℂ)‖ ≤
      (3 * h * Real.exp (-Real.pi * d / h) / (Real.pi ^ 2 * d)) * M +
        (11 / 10) * C *
          (Real.exp (-α_neg * N * h) / α_neg + Real.exp (-α_pos * N * h) / α_pos) := by
  have h1 := norm_integral_Iic_sub_tsum_sinc_indef_openStrip_le
    hd hα_neg hα_pos hC hh hdiff hneg hpos hM x
  have h2 := norm_tsum_sub_sum_biExp_weighted_le
    (hasBiExpStripDecay_of_openStrip hdiff hneg hpos hd) le_rfl hα_neg hα_pos hC hh
    (B := (11 / 10 : ℝ) * h) (by positivity) (w := fun j ↦ (indefBasis j h x : ℂ)) (fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_indefBasis_le hh.le j x) N
  rw [show (11 / 10 : ℝ) * h * C / h = (11 / 10) * C by field_simp [hh.ne']] at h2
  have htri := norm_sub_le_norm_sub_add_norm_sub (∫ t in Iic x, g t)
    (∑' j : ℤ, g (j * h) * (indefBasis j h x : ℂ))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (indefBasis j h x : ℂ))
  linarith

/-! ### Section 5: Concrete non-vacuity witness -/

/-- Non-vacuity witness for strip cardinal Sinc interpolation and Sinc indefinite integration on
$g(z) = (\cosh z)^{-1}$ over `closedStrip (π / 4)`. -/
theorem inv_cosh_strip_cardinal_and_indef_bounds {h : ℝ} (hh : 0 < h) (N : ℕ) (x : ℝ) :
    let g : ℂ → ℂ := fun z ↦ (Complex.cosh z)⁻¹
    ‖g x - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (basis j h x : ℂ)‖ ≤
        (Real.exp (-Real.pi * (Real.pi / 4) / h) / (Real.pi * (Real.pi / 4))) *
          Quadrature.stripBoundaryL1 g (Real.pi / 4) +
        (2 * Real.sqrt 2 / h) * (Real.exp (-1 * N * h) / 1 + Real.exp (-1 * N * h) / 1) ∧
      ‖(∫ t in Iic x, g t) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j * h) * (indefBasis j h x : ℂ)‖ ≤
        (3 * h * Real.exp (-Real.pi * (Real.pi / 4) / h) / (Real.pi ^ 2 * (Real.pi / 4))) *
          Quadrature.stripBoundaryL1 g (Real.pi / 4) +
        (11 / 10) * (2 * Real.sqrt 2) *
          (Real.exp (-1 * N * h) / 1 + Real.exp (-1 * N * h) / 1) :=
  ⟨norm_sub_sum_sinc_cardinal_le Quadrature.hasBiExpStripDecay_inv_cosh (by positivity) zero_lt_one
      zero_lt_one (by positivity) hh N x,
    norm_integral_Iic_sub_sum_sinc_indef_le Quadrature.hasBiExpStripDecay_inv_cosh (by positivity)
      zero_lt_one zero_lt_one (by positivity) hh N x⟩

end Sinc

end
