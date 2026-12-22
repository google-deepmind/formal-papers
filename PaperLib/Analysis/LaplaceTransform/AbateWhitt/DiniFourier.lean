module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Unilateral Function Laplace Transform, Dirichlet Kernel, and Symmetric Dini Convergence

Develops the unilateral complex and real Laplace transforms of real-valued functions on
$(0, \infty)$ together with the causal vertical-line Bromwich cosine inversion identity, and
establishes the 1D symmetric Dirichlet-kernel representation and symmetric Dini pointwise
convergence theorem for unit-periodic Fourier partial sums via the Riemann–Lebesgue lemma.

## Main declarations

- `LaplaceTransform.laplaceTransform`, `LaplaceTransform.realLaplaceTransform`: unilateral complex
  and real Laplace transforms on $(0, \infty)$.
- `LaplaceTransform.laplaceTransform_ofReal`,
  `LaplaceTransform.re_laplaceTransform_eq_integral_cos`: real-axis specialization and damped
  cosine integral representation of the real part.
- `LaplaceTransform.bromwichReIntegrand`,
  `LaplaceTransform.bromwichInversion_eq_cosineIntegral_of_causal`: real Bromwich contour integrand
  and causal Bromwich half-line cosine inversion formula.
- `FourierSeries.IsZPeriodic`, `FourierSeries.symmFreqBox`, `FourierSeries.fourierPartialSum`,
  `FourierSeries.SatisfiesSymmetricDini`: unit-periodicity, symmetric frequency boxes, Fourier
  partial sums, and the symmetric Dini condition on $\mathbb{R}^1$.
- `FourierSeries.realDirichletKernel`, `FourierSeries.dirichletKernel`,
  `FourierSeries.fourierPartialSum_symmFreqBox_eq_integral_zero_one`,
  `FourierSeries.tendsto_fourierPartialSum_symmFreqBox_of_satisfiesSymmetricDini`: symmetric
  Dirichlet kernel identities and symmetric Dini Fourier convergence.

## References

* Shehu Maitama, Weidong Zhao, *New Laplace-type integral transform for solving steady
  heat-transfer problem*, arXiv:1905.06157 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LaplaceTransform

open MeasureTheory Set

/-- Unilateral complex Laplace transform
$\mathcal{L}\{f\}(s) = \int_{(0, \infty)} e^{-s t} f(t)\,dt$ of $f : \mathbb{R} \to \mathbb{R}$ at
$s \in \mathbb{C}$. -/
noncomputable def laplaceTransform (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ)

/-- Unfolding lemma for `LaplaceTransform.laplaceTransform`. -/
lemma laplaceTransform_def (f : ℝ → ℝ) (s : ℂ) :
    laplaceTransform f s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t : ℂ) := rfl

/-- The complex unilateral Laplace transform of the zero function vanishes. -/
@[simp, grind =] lemma laplaceTransform_zero (s : ℂ) :
    laplaceTransform 0 s = 0 := by simp [laplaceTransform_def]

/-- Unilateral real Laplace transform
$\mathcal{L}_{\mathbb{R}}\{f\}(\sigma) = \int_{(0, \infty)} e^{-\sigma t} f(t)\,dt$ of
$f : \mathbb{R} \to \mathbb{R}$ at $\sigma \in \mathbb{R}$. -/
noncomputable def realLaplaceTransform (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * f t

/-- Unfolding lemma for `LaplaceTransform.realLaplaceTransform`. -/
lemma realLaplaceTransform_def (f : ℝ → ℝ) (σ : ℝ) :
    realLaplaceTransform f σ = ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * f t := rfl

/-- The real unilateral Laplace transform of the zero function vanishes. -/
@[simp, grind =] lemma realLaplaceTransform_zero (σ : ℝ) :
    realLaplaceTransform 0 σ = 0 := by simp [realLaplaceTransform_def]

/-- At a real argument $\sigma \in \mathbb{R}$, `LaplaceTransform.laplaceTransform` coincides with
the coercion of `LaplaceTransform.realLaplaceTransform`. -/
theorem laplaceTransform_ofReal (f : ℝ → ℝ) (σ : ℝ) :
    laplaceTransform f (σ : ℂ) = (realLaplaceTransform f σ : ℂ) := by
  rw [laplaceTransform_def, realLaplaceTransform_def, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; rfl

/-- Complex conjugation symmetry $\mathcal{L}\{f\}(\bar{s}) = \overline{\mathcal{L}\{f\}(s)}$ for a
real-valued profile $f : \mathbb{R} \to \mathbb{R}$. -/
theorem laplaceTransform_conj (f : ℝ → ℝ) (s : ℂ) :
    laplaceTransform f (starRingEnd ℂ s) = starRingEnd ℂ (laplaceTransform f s) := by
  rw [laplaceTransform_def, laplaceTransform_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, map_neg, Complex.conj_ofReal]

/-- The real part of `LaplaceTransform.laplaceTransform` is even in the imaginary frequency. -/
@[simp] theorem re_laplaceTransform_sub_I (f : ℝ → ℝ) (σ u : ℝ) :
    (laplaceTransform f ((σ : ℂ) - Complex.I * (u : ℂ))).re =
      (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re := by
  have hconj : ((σ : ℂ) - Complex.I * (u : ℂ)) = starRingEnd ℂ ((σ : ℂ) + Complex.I * (u : ℂ)) := by
    simp [Complex.conj_I, sub_eq_add_neg]
  rw [hconj, laplaceTransform_conj, Complex.conj_re]

/-- The imaginary part of `LaplaceTransform.laplaceTransform` is odd in the imaginary frequency. -/
@[simp] theorem im_laplaceTransform_sub_I (f : ℝ → ℝ) (σ u : ℝ) :
    (laplaceTransform f ((σ : ℂ) - Complex.I * (u : ℂ))).im =
      -(laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).im := by
  have hconj : ((σ : ℂ) - Complex.I * (u : ℂ)) = starRingEnd ℂ ((σ : ℂ) + Complex.I * (u : ℂ)) := by
    simp [Complex.conj_I, sub_eq_add_neg]
  rw [hconj, laplaceTransform_conj, Complex.conj_im]

/-- Half-line damped cosine integral representation of
$\mathrm{Re}\bigl(\mathcal{L}\{f\}(\sigma + i \omega)\bigr)$ when $t \mapsto e^{-\sigma t} f(t)$ is
integrable on $(0, \infty)$. -/
theorem re_laplaceTransform_eq_integral_cos {f : ℝ → ℝ} {σ : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-σ * t) * f t) (Ioi 0)) (ω : ℝ) :
    (laplaceTransform f ((σ : ℂ) + Complex.I * (ω : ℂ))).re =
      ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * f t * Real.cos (ω * t) := by
  have hfactor : ∀ t : ℝ,
      Complex.exp (-((σ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * (f t : ℂ) =
        ((Real.exp (-σ * t) * f t : ℝ) : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) := by
    intro t
    have hexp : -((σ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ) =
        ((-σ * t : ℝ) : ℂ) + -(Complex.I * (ω : ℂ) * (t : ℂ)) := by push_cast; ring
    rw [hexp, Complex.exp_add]; push_cast; ring
  have hint : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((σ : ℂ) + Complex.I * (ω : ℂ)) * (t : ℂ)) * (f t : ℂ))
      (Ioi 0) := by
    simp_rw [hfactor]
    refine hf.norm.mono'
      (hf.ofReal.1.mul ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable
        measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hre : (-(Complex.I * (ω : ℂ) * (t : ℂ))).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  rw [laplaceTransform_def, ← RCLike.re_eq_complex_re, ← integral_re hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [RCLike.re_eq_complex_re, hfactor]
  have hrot : -(Complex.I * (ω : ℂ) * (t : ℂ)) = ((-(ω * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, Real.cos_neg]
  ring

/-- Real part $e^{\sigma y}\bigl(\mathrm{Re}(\mathcal{L}\{f\}(\sigma + i u))\cos(u y) -
\mathrm{Im}(\mathcal{L}\{f\}(\sigma + i u))\sin(u y)\bigr)$ of the complex Bromwich integrand along
$\mathrm{Re}(s) = \sigma$ evaluated at $y \in \mathbb{R}$. -/
noncomputable def bromwichReIntegrand (f : ℝ → ℝ) (σ y u : ℝ) : ℝ :=
  Real.exp (σ * y) *
    ((laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * y) -
      (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * y))

/-- Unfolding lemma for `LaplaceTransform.bromwichReIntegrand`. -/
lemma bromwichReIntegrand_def (f : ℝ → ℝ) (σ y u : ℝ) :
    bromwichReIntegrand f σ y u = Real.exp (σ * y) *
      ((laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * y) -
        (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * y)) := rfl

/-- The real Bromwich contour integrand vanishes identically for the zero profile. -/
@[simp, grind =] lemma bromwichReIntegrand_zero (σ y u : ℝ) :
    bromwichReIntegrand 0 σ y u = 0 := by simp [bromwichReIntegrand_def]

/-- Causal Bromwich cosine inversion formula: when complex Bromwich inversion holds at $x$ along
$\mathrm{Re}(s) = \sigma$ and the reflected real Bromwich integral at $-x$ vanishes, $f(x)$ reduces
to $\frac{2 e^{\sigma x}}{\pi} \int_{(0, \infty)} \mathrm{Re}(\mathcal{L}\{f\}(\sigma + i u))
\cos(u x)\,du$. -/
theorem bromwichInversion_eq_cosineIntegral_of_causal {f : ℝ → ℝ} {σ x : ℝ}
    (h_int : Integrable (fun u : ℝ ↦
      Complex.exp (((σ : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
        laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))))
    (h_re_int : Integrable (bromwichReIntegrand f σ x))
    (h_neg_int : Integrable (bromwichReIntegrand f σ (-x)))
    (h_cos_int : IntegrableOn (fun u : ℝ ↦
      (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x)) (Ioi 0))
    (h_sin_int : IntegrableOn (fun u : ℝ ↦
      (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * x)) (Ioi 0))
    (h_inv : (f x : ℂ) = (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      Complex.exp (((σ : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
        laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ)))
    (h_causal_univ : (∫ u : ℝ,
      ((laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x) +
        (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * x))) = 0) :
    f x = 2 * Real.exp (σ * x) / Real.pi * ∫ u in Ioi (0 : ℝ),
      (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x) := by
  let gRe : ℝ → ℝ := fun u ↦
    (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re * Real.cos (u * x)
  let gIm : ℝ → ℝ := fun u ↦
    (laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).im * Real.sin (u * x)
  have hre_pt : ∀ u : ℝ,
      (Complex.exp (((σ : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
        laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re = bromwichReIntegrand f σ x u := by
    intro u
    have hexp : (((σ : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) =
        ((σ * x : ℝ) : ℂ) + ((u * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, mul_assoc, Complex.re_ofReal_mul, bromwichReIntegrand_def]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
      zero_add]
    ring
  have hre_inv : f x = (1 / (2 * Real.pi)) * ∫ u : ℝ, bromwichReIntegrand f σ x u := by
    have h1 := congrArg Complex.re h_inv
    have h1c : ((1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        Complex.exp (((σ : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
          laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re =
        (1 / (2 * Real.pi)) * (∫ u : ℝ,
          Complex.exp (((σ : ℂ) + Complex.I * (u : ℂ)) * (x : ℂ)) *
            laplaceTransform f ((σ : ℂ) + Complex.I * (u : ℂ))).re := by
      rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [Complex.ofReal_re, h1c, ← RCLike.re_eq_complex_re, ← integral_re h_int] at h1
    simpa only [RCLike.re_eq_complex_re, hre_pt] using h1
  have hplus_int : Integrable (fun u : ℝ ↦ gRe u + gIm u) :=
    (h_neg_int.const_mul (Real.exp (-(σ * (-x))))).congr <| Filter.Eventually.of_forall fun u ↦ by
      dsimp [bromwichReIntegrand, gRe, gIm]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_neg,
        Real.cos_neg, Real.sin_neg]
      ring
  have hminus_int : Integrable (fun u : ℝ ↦ gRe u - gIm u) :=
    (h_re_int.const_mul (Real.exp (-(σ * x)))).congr <| Filter.Eventually.of_forall fun u ↦ by
      dsimp [bromwichReIntegrand, gRe, gIm]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hint_minus : (∫ u : ℝ, bromwichReIntegrand f σ x u) =
      Real.exp (σ * x) * ∫ u : ℝ, (gRe u - gIm u) := by
    have heq : bromwichReIntegrand f σ x = fun u ↦ Real.exp (σ * x) * (gRe u - gIm u) := by
      ext u; dsimp [bromwichReIntegrand, gRe, gIm]
    rw [heq, integral_const_mul]
  have hminus_half : (∫ u : ℝ, (gRe u - gIm u)) =
      (∫ u in Ioi (0 : ℝ), gRe u) - (∫ u in Ioi (0 : ℝ), gIm u) +
        ∫ u in Iic (0 : ℝ), (gRe u - gIm u) := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hminus_int
    rw [compl_Ioi, integral_sub h_cos_int h_sin_int] at hsplit; exact hsplit.symm
  have hplus_half : (∫ u : ℝ, (gRe u + gIm u)) =
      (∫ u in Ioi (0 : ℝ), gRe u) + (∫ u in Ioi (0 : ℝ), gIm u) +
        ∫ u in Iic (0 : ℝ), (gRe u + gIm u) := by
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hplus_int
    rw [compl_Ioi, integral_add h_cos_int h_sin_int] at hsplit; exact hsplit.symm
  have hneg_gRe : ∀ u : ℝ, gRe (-u) = gRe u := fun u ↦ by
    dsimp [gRe]
    have harg : (σ : ℂ) + Complex.I * ((-u : ℝ) : ℂ) = (σ : ℂ) - Complex.I * (u : ℂ) := by
      push_cast; ring
    rw [harg, re_laplaceTransform_sub_I, neg_mul, Real.cos_neg]
  have hneg_gIm : ∀ u : ℝ, gIm (-u) = gIm u := fun u ↦ by
    dsimp [gIm]
    have harg : (σ : ℂ) + Complex.I * ((-u : ℝ) : ℂ) = (σ : ℂ) - Complex.I * (u : ℂ) := by
      push_cast; ring
    rw [harg, im_laplaceTransform_sub_I, show -u * x = -(u * x) by ring, Real.sin_neg]; ring
  have hreflect : (∫ u in Iic (0 : ℝ), (gRe u - gIm u)) =
      (∫ u in Ioi (0 : ℝ), gRe u) - ∫ u in Ioi (0 : ℝ), gIm u := by
    have hneg_ioi : (∫ u in Iic (0 : ℝ), (gRe u - gIm u)) =
        ∫ u in Ioi (0 : ℝ), (gRe (-u) - gIm (-u)) := by
      simpa using (integral_comp_neg_Ioi (c := (0 : ℝ)) (fun u ↦ gRe u - gIm u)).symm
    have hpt : (fun u : ℝ ↦ gRe (-u) - gIm (-u)) = fun u ↦ gRe u - gIm u := by
      ext u; rw [hneg_gRe, hneg_gIm]
    rw [hneg_ioi, hpt, integral_sub h_cos_int h_sin_int]
  have hreflect_plus : (∫ u in Iic (0 : ℝ), (gRe u + gIm u)) =
      (∫ u in Ioi (0 : ℝ), gRe u) + ∫ u in Ioi (0 : ℝ), gIm u := by
    have hneg_ioi : (∫ u in Iic (0 : ℝ), (gRe u + gIm u)) =
        ∫ u in Ioi (0 : ℝ), (gRe (-u) + gIm (-u)) := by
      simpa using (integral_comp_neg_Ioi (c := (0 : ℝ)) (fun u ↦ gRe u + gIm u)).symm
    have hpt : (fun u : ℝ ↦ gRe (-u) + gIm (-u)) = fun u ↦ gRe u + gIm u := by
      ext u; rw [hneg_gRe, hneg_gIm]
    rw [hneg_ioi, hpt, integral_add h_cos_int h_sin_int]
  have hminus_val : (∫ u : ℝ, (gRe u - gIm u)) = 4 * ∫ u in Ioi (0 : ℝ), gRe u := by
    dsimp [gRe, gIm] at hplus_half hreflect_plus hminus_half hreflect ⊢
    linarith [h_causal_univ]
  rw [hre_inv, hint_minus, hminus_val]; dsimp [gRe]; ring

end LaplaceTransform

namespace FourierSeries

open Filter Function intervalIntegral MeasureTheory Real Set
open scoped FourierTransform

/-- Integer lattice vector coercion `Fin 1 → ℤ` into `Fin 1 → ℝ`. -/
def intCastVec (k : Fin 1 → ℤ) : Fin 1 → ℝ := fun i ↦ (k i : ℝ)

/-- Coordinate evaluation of `FourierSeries.intCastVec`. -/
@[simp, grind =] lemma intCastVec_apply (k : Fin 1 → ℤ) (i : Fin 1) :
    intCastVec k i = (k i : ℝ) := rfl

/-- Unit-lattice periodicity $F(y + k) = F(y)$ for $F : (\mathrm{Fin}\,1 \to \mathbb{R}) \to
\mathbb{C}$ and $k \in \mathbb{Z}^1$. -/
def IsZPeriodic (F : (Fin 1 → ℝ) → ℂ) : Prop :=
  ∀ (y : Fin 1 → ℝ) (k : Fin 1 → ℤ), F (y + intCastVec k) = F y

/-- Unfolding equivalence for `FourierSeries.IsZPeriodic`. -/
@[simp, grind =] lemma isZPeriodic_iff (F : (Fin 1 → ℝ) → ℂ) :
    IsZPeriodic F ↔ ∀ (y : Fin 1 → ℝ) (k : Fin 1 → ℤ), F (y + intCastVec k) = F y := Iff.rfl

/-- Constant functions on `Fin 1 → ℝ` satisfy `FourierSeries.IsZPeriodic`. -/
theorem isZPeriodic_const (c : ℂ) : IsZPeriodic (fun _ ↦ c) := fun _ _ ↦ rfl

/-- The linear coordinate function $y \mapsto y_0$ does not satisfy `FourierSeries.IsZPeriodic`. -/
theorem not_isZPeriodic_coord : ¬ IsZPeriodic (fun y ↦ (y 0 : ℂ)) := by
  rw [isZPeriodic_iff]; push Not
  refine ⟨0, fun _ ↦ 1, ?_⟩; simp

/-- Symmetric 1D integer frequency box $\{-\ell, \dots, \ell\} \subseteq \mathrm{Fin}\,1 \to
\mathbb{Z}$ of order $\ell \in \mathbb{N}$. -/
def symmFreqBox (ℓ : ℕ) : Finset (Fin 1 → ℤ) :=
  (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).image (fun k _ ↦ k)

/-- Unfolding lemma for `FourierSeries.symmFreqBox`. -/
lemma symmFreqBox_def (ℓ : ℕ) :
    symmFreqBox ℓ = (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).image (fun k _ ↦ k) := rfl

/-- Finite Fourier partial sum
$\sum_{k \in S} \bigl(\int_0^1 F(y) e^{-2\pi i k_0 y}\,dy\bigr) e^{2\pi i k_0 x_0}$ of
$F : (\mathrm{Fin}\,1 \to \mathbb{R}) \to \mathbb{C}$ over $S \subseteq \mathbb{Z}^1$. -/
noncomputable def fourierPartialSum (F : (Fin 1 → ℝ) → ℂ) (S : Finset (Fin 1 → ℤ))
    (x : Fin 1 → ℝ) : ℂ :=
  ∑ k ∈ S,
    (∫ y in (0 : ℝ)..1,
      F (fun _ ↦ y) * Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (y : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k 0 : ℂ) * (x 0 : ℂ))

/-- Unfolding lemma for `FourierSeries.fourierPartialSum`. -/
lemma fourierPartialSum_def (F : (Fin 1 → ℝ) → ℂ) (S : Finset (Fin 1 → ℤ)) (x : Fin 1 → ℝ) :
    fourierPartialSum F S x =
      ∑ k ∈ S,
        (∫ y in (0 : ℝ)..1,
          F (fun _ ↦ y) * Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (y : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k 0 : ℂ) * (x 0 : ℂ)) := rfl

/-- Every finite Fourier partial sum of the zero function vanishes. -/
@[simp, grind =] lemma fourierPartialSum_zero_fun (S : Finset (Fin 1 → ℤ)) (x : Fin 1 → ℝ) :
    fourierPartialSum 0 S x = 0 := by simp [fourierPartialSum_def]

/-- Symmetric Dini integrability condition at $x \in \mathbb{R}^1$ with target value $L \in
\mathbb{C}$: there exists $\delta > 0$ such that
$t \mapsto \bigl(F(x_0 + t) + F(x_0 - t) - 2 L\bigr) / t$ is interval-integrable on
$[0, \delta]$. -/
def SatisfiesSymmetricDini (F : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℝ) (L : ℂ) : Prop :=
  ∃ δ > 0, IntervalIntegrable
    (fun t : ℝ ↦ (F (fun _ ↦ x 0 + t) + F (fun _ ↦ x 0 - t) - 2 * L) / (t : ℂ))
    volume 0 δ

/-- Unfolding equivalence for `FourierSeries.SatisfiesSymmetricDini`. -/
@[simp, grind =] lemma satisfiesSymmetricDini_iff (F : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℝ)
    (L : ℂ) :
    SatisfiesSymmetricDini F x L ↔
      ∃ δ > 0, IntervalIntegrable
        (fun t : ℝ ↦ (F (fun _ ↦ x 0 + t) + F (fun _ ↦ x 0 - t) - 2 * L) / (t : ℂ))
        volume 0 δ := Iff.rfl

/-- Every constant function satisfies `FourierSeries.SatisfiesSymmetricDini` with its value. -/
theorem satisfiesSymmetricDini_const (x : Fin 1 → ℝ) (L : ℂ) :
    SatisfiesSymmetricDini (fun _ ↦ L) x L := by
  refine ⟨1, one_pos, ?_⟩
  have hzero : (fun t : ℝ ↦ ((L + L - 2 * L) / (t : ℂ))) = 0 := by
    ext t; ring_nf; simp
  rw [hzero]; exact intervalIntegrable_const

/-- A constant function does not satisfy `FourierSeries.SatisfiesSymmetricDini` with any distinct
target value $L_2 \neq L_1$. -/
theorem not_satisfiesSymmetricDini_const_of_ne (x : Fin 1 → ℝ) {L₁ L₂ : ℂ} (hne : L₁ ≠ L₂) :
    ¬ SatisfiesSymmetricDini (fun _ ↦ L₁) x L₂ := by
  rintro ⟨δ, hδ_pos, hint⟩
  have hc_ne : (2 : ℂ) * (L₁ - L₂) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
  have hpt : ∀ t : ℝ, ((L₁ + L₁ - 2 * L₂) / (t : ℂ)) * ((2 : ℂ) * (L₁ - L₂))⁻¹ =
      ((t⁻¹ : ℝ) : ℂ) := fun t ↦ by
    have hnum : L₁ + L₁ - 2 * L₂ = (2 : ℂ) * (L₁ - L₂) := by ring
    rw [hnum, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hc_ne, one_mul, Complex.ofReal_inv]
  have hint_inv_c : IntervalIntegrable (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) volume 0 δ :=
    (hint.mul_const ((2 : ℂ) * (L₁ - L₂))⁻¹).congr fun t _ ↦ hpt t
  have hint_inv_r : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le] at hint_inv_c ⊢
    simpa using hint_inv_c.re
  exact (intervalIntegrable_inv_iff.mp hint_inv_r).resolve_left hδ_pos.ne
    (by rw [uIcc_of_le hδ_pos.le]; exact ⟨le_rfl, hδ_pos.le⟩)

/-- Real symmetric Dirichlet kernel
$D_\ell^{\mathbb{R}}(y) = 1 + 2 \sum_{k=1}^\ell \cos(2 \pi k y)$ of order $\ell \in \mathbb{N}$. -/
noncomputable def realDirichletKernel (ℓ : ℕ) (y : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 ℓ, cos (2 * Real.pi * (k : ℝ) * y)

/-- Unfolding lemma for `FourierSeries.realDirichletKernel`. -/
lemma realDirichletKernel_def (ℓ : ℕ) (y : ℝ) :
    realDirichletKernel ℓ y =
      1 + 2 * ∑ k ∈ Finset.Icc 1 ℓ, cos (2 * Real.pi * (k : ℝ) * y) := rfl

/-- The order-zero real symmetric Dirichlet kernel equals $1$. -/
@[simp, grind =] theorem realDirichletKernel_zero (y : ℝ) :
    realDirichletKernel 0 y = 1 := by simp [realDirichletKernel_def]

/-- Step-up recurrence for `FourierSeries.realDirichletKernel` from $\ell$ to $\ell + 1$. -/
@[simp, grind =] theorem realDirichletKernel_succ (ℓ : ℕ) (y : ℝ) :
    realDirichletKernel (ℓ + 1) y =
      realDirichletKernel ℓ y + 2 * cos (2 * Real.pi * ((ℓ : ℝ) + 1) * y) := by
  rw [realDirichletKernel_def, realDirichletKernel_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ), Nat.cast_add, Nat.cast_one]
  ring

/-- `FourierSeries.realDirichletKernel` is continuous on $\mathbb{R}$. -/
theorem continuous_realDirichletKernel (ℓ : ℕ) : Continuous (realDirichletKernel ℓ) := by
  have hfun : realDirichletKernel ℓ = fun y : ℝ ↦
      1 + 2 * ∑ k ∈ Finset.Icc 1 ℓ, cos (2 * Real.pi * (k : ℝ) * y) :=
    funext (realDirichletKernel_def ℓ)
  rw [hfun]
  exact continuous_const.add
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ by fun_prop))

/-- `FourierSeries.realDirichletKernel` is an even function of $y$. -/
@[simp] theorem realDirichletKernel_neg (ℓ : ℕ) (y : ℝ) :
    realDirichletKernel ℓ (-y) = realDirichletKernel ℓ y := by
  simp only [realDirichletKernel_def, mul_neg, cos_neg]

/-- `FourierSeries.realDirichletKernel` has period $1$. -/
theorem periodic_realDirichletKernel (ℓ : ℕ) : Periodic (realDirichletKernel ℓ) 1 := by
  intro y
  simp only [realDirichletKernel_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hper : 2 * Real.pi * (k : ℝ) * (y + 1) =
      2 * Real.pi * (k : ℝ) * y + (k : ℝ) * (2 * Real.pi) := by ring
  rw [hper, cos_add_nat_mul_two_pi]

/-- Complex symmetric Dirichlet kernel
$D_\ell(y) = \sum_{k=-\ell}^\ell e^{2 \pi i k y}$ of order $\ell \in \mathbb{N}$. -/
noncomputable def dirichletKernel (ℓ : ℕ) (y : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))

/-- Unfolding lemma for `FourierSeries.dirichletKernel`. -/
lemma dirichletKernel_def (ℓ : ℕ) (y : ℝ) :
    dirichletKernel ℓ y =
      ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) := rfl

/-- The order-zero complex symmetric Dirichlet kernel equals $1$. -/
@[simp, grind =] theorem dirichletKernel_zero (y : ℝ) :
    dirichletKernel 0 y = 1 := by simp [dirichletKernel_def]

/-- Equivalence between `FourierSeries.dirichletKernel` and the complex coercion of
`FourierSeries.realDirichletKernel`. -/
theorem dirichletKernel_eq_ofReal_realDirichletKernel (ℓ : ℕ) (y : ℝ) :
    dirichletKernel ℓ y = (realDirichletKernel ℓ y : ℂ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hsplit : Finset.Icc (-(((ℓ + 1 : ℕ) : ℤ))) ((ℓ + 1 : ℕ) : ℤ) =
        insert (-(((ℓ + 1 : ℕ) : ℤ)))
          (insert (((ℓ + 1 : ℕ) : ℤ)) (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : -(((ℓ + 1 : ℕ) : ℤ)) ∉
        insert (((ℓ + 1 : ℕ) : ℤ)) (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : (((ℓ + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [dirichletKernel_def, hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
      ← dirichletKernel_def, ih, realDirichletKernel_succ]
    have hcos : Complex.exp (2 * Real.pi * Complex.I * (-(((ℓ + 1 : ℕ) : ℤ) : ℂ)) * (y : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (((ℓ + 1 : ℕ) : ℤ) : ℂ) * (y : ℂ)) =
        ((2 * cos (2 * Real.pi * ((ℓ : ℝ) + 1) * y) : ℝ) : ℂ) := by
      set θ : ℝ := 2 * Real.pi * ((ℓ : ℝ) + 1) * y
      have hpos : 2 * Real.pi * Complex.I * (((ℓ + 1 : ℕ) : ℤ) : ℂ) * (y : ℂ) =
          (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
      have hneg : 2 * Real.pi * Complex.I * (-(((ℓ + 1 : ℕ) : ℤ) : ℂ)) * (y : ℂ) =
          ((-θ : ℝ) : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
      rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    push_cast at hcos ⊢; linear_combination hcos

/-- Convolution integral representation of `FourierSeries.fourierPartialSum` over
`FourierSeries.symmFreqBox` against `FourierSeries.dirichletKernel` on $[0, 1]$. -/
theorem fourierPartialSum_symmFreqBox_eq_integral_zero_one {F : (Fin 1 → ℝ) → ℂ}
    (hF : IntervalIntegrable (fun y : ℝ ↦ F (fun _ ↦ y)) volume 0 1) (ℓ : ℕ)
    (x : Fin 1 → ℝ) :
    fourierPartialSum F (symmFreqBox ℓ) x =
      ∫ y in (0 : ℝ)..1, F (fun _ ↦ y) * dirichletKernel ℓ (x 0 - y) := by
  have hinj : Set.InjOn (fun (k : ℤ) (_ : Fin 1) ↦ k)
      (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) : Set ℤ) := fun _ _ _ _ h ↦ congrFun h 0
  rw [fourierPartialSum_def, symmFreqBox_def, Finset.sum_image hinj]
  have hterm : ∀ k : ℤ,
      (∫ y in (0 : ℝ)..1,
        F (fun _ ↦ y) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x 0 : ℂ)) =
      ∫ y in (0 : ℝ)..1,
        F (fun _ ↦ y) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x 0 - y : ℝ) : ℂ)) := by
    intro k
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum
    (fun _ _ ↦ hF.mul_continuousOn (Continuous.continuousOn (by fun_prop)))]
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [← Finset.mul_sum, ← dirichletKernel_def]

/-- Trigonometric telescoping identity
$\sin(\pi t) D_\ell^{\mathbb{R}}(t) = \sin((2 \ell + 1) \pi t)$. -/
theorem sin_mul_realDirichletKernel (ℓ : ℕ) (t : ℝ) :
    sin (Real.pi * t) * realDirichletKernel ℓ t =
      sin ((2 * (ℓ : ℝ) + 1) * Real.pi * t) := by
  induction ℓ with
  | zero => simp [realDirichletKernel_zero]
  | succ ℓ ih =>
    rw [realDirichletKernel_succ, mul_add, ih]
    have h1 := two_mul_sin_mul_cos (Real.pi * t) (2 * Real.pi * ((ℓ : ℝ) + 1) * t)
    have ha : Real.pi * t - 2 * Real.pi * ((ℓ : ℝ) + 1) * t =
        -((2 * (ℓ : ℝ) + 1) * Real.pi * t) := by ring
    have hb : Real.pi * t + 2 * Real.pi * ((ℓ : ℝ) + 1) * t =
        (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * Real.pi * t := by push_cast; ring
    rw [ha, hb, sin_neg] at h1
    linarith

/-- Unit-mass normalization $\int_0^1 D_\ell^{\mathbb{R}}(y)\,dy = 1$ of
`FourierSeries.realDirichletKernel`. -/
theorem integral_zero_one_realDirichletKernel (ℓ : ℕ) :
    (∫ y in (0 : ℝ)..1, realDirichletKernel ℓ y) = 1 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    simp_rw [realDirichletKernel_succ]
    rw [intervalIntegral.integral_add ((continuous_realDirichletKernel ℓ).intervalIntegrable 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), ih]
    have hcos : (∫ y in (0 : ℝ)..1, 2 * cos (2 * Real.pi * ((ℓ : ℝ) + 1) * y)) = 0 := by
      set c : ℝ := 2 * Real.pi * ((ℓ : ℝ) + 1)
      have hc : c ≠ 0 := by dsimp [c]; positivity
      have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun z : ℝ ↦ 2 * sin (c * z) / c) (2 * cos (c * y)) y := fun y _ ↦ by
        have hin : HasDerivAt (fun z : ℝ ↦ c * z) c y := by
          simpa using (hasDerivAt_id y).const_mul c
        exact ((((hasDerivAt_sin (c * y)).comp y hin).const_mul 2).div_const c).congr_deriv
          (by field_simp [hc])
      rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have hc1 : sin (c * 1) = 0 := by
        rw [show c * 1 = ((2 * (ℓ + 1) : ℕ) : ℝ) * Real.pi by dsimp [c]; push_cast; ring,
          sin_nat_mul_pi]
      rw [hc1, mul_zero, mul_zero, sin_zero, mul_zero, zero_div, sub_self]
    linarith

/-- Half-period normalization $\int_0^{1/2} D_\ell^{\mathbb{R}}(t)\,dt = 1 / 2$ of
`FourierSeries.realDirichletKernel`. -/
theorem integral_zero_half_realDirichletKernel (ℓ : ℕ) :
    (∫ t in (0 : ℝ)..(1 / 2), realDirichletKernel ℓ t) = 1 / 2 := by
  have h1 := integral_zero_one_realDirichletKernel ℓ
  have hper := (periodic_realDirichletKernel ℓ).intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, zero_add] at hper
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_realDirichletKernel ℓ).intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) 0)
    ((continuous_realDirichletKernel ℓ).intervalIntegrable (μ := volume) 0 (1 / 2))).symm
  have heven : (∫ t in (-(1 / 2 : ℝ))..0, realDirichletKernel ℓ t) =
      ∫ t in (0 : ℝ)..(1 / 2), realDirichletKernel ℓ t := by
    have hc :=
      intervalIntegral.integral_comp_neg (realDirichletKernel ℓ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [neg_zero] at hc; simp_rw [realDirichletKernel_neg] at hc; exact hc.symm
  linarith

private lemma periodic_scalar_of_isZPeriodic {F : (Fin 1 → ℝ) → ℂ} (hper : IsZPeriodic F) :
    Periodic (fun y : ℝ ↦ F (fun _ ↦ y)) 1 := fun y ↦ by
  have h := hper (fun _ ↦ y) (fun _ ↦ 1)
  have heq : ((fun _ : Fin 1 ↦ y) + intCastVec (fun _ ↦ 1)) = fun _ ↦ y + 1 := by ext _; simp
  rwa [heq] at h

private lemma fourierPartialSum_sub_eq_half_integral {F : (Fin 1 → ℝ) → ℂ} {x : Fin 1 → ℝ}
    {L : ℂ} (hper : IsZPeriodic F)
    (hF : IntervalIntegrable (fun y : ℝ ↦ F (fun _ ↦ y)) volume 0 1) (ℓ : ℕ) :
    fourierPartialSum F (symmFreqBox ℓ) x - L =
      ∫ t in (0 : ℝ)..(1 / 2),
        (F (fun _ ↦ x 0 + t) + F (fun _ ↦ x 0 - t) - 2 * L) *
          (realDirichletKernel ℓ t : ℂ) := by
  let f : ℝ → ℂ := fun y ↦ F (fun _ ↦ y)
  have hf_per : Periodic f 1 := periodic_scalar_of_isZPeriodic hper
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_per.intervalIntegrable₀ one_ne_zero hF a b
  let g : ℝ → ℂ := fun y ↦ f y * (realDirichletKernel ℓ (x 0 - y) : ℂ)
  have hg_per : Periodic g 1 := fun y ↦ by
    dsimp [g]
    have h1 := (periodic_realDirichletKernel ℓ) (x 0 - (y + 1))
    rw [show x 0 - (y + 1) + 1 = x 0 - y by ring] at h1
    rw [hf_per y, h1.symm]
  have hg_shift := hg_per.intervalIntegral_add_eq (x 0 - 1 / 2) 0
  rw [show x 0 - 1 / 2 + 1 = x 0 + 1 / 2 by ring, zero_add] at hg_shift
  have hconv : fourierPartialSum F (symmFreqBox ℓ) x =
      ∫ y in (x 0 - 1 / 2)..(x 0 + 1 / 2), g y := by
    rw [fourierPartialSum_symmFreqBox_eq_integral_zero_one hF ℓ x,
      show (∫ y in (0 : ℝ)..1, F (fun _ ↦ y) * dirichletKernel ℓ (x 0 - y)) =
        ∫ y in (0 : ℝ)..1, g y from intervalIntegral.integral_congr fun y _ ↦ by
          dsimp [g, f]; rw [dirichletKernel_eq_ofReal_realDirichletKernel],
      ← hg_shift]
  have hsub_var : (∫ y in (x 0 - 1 / 2)..(x 0 + 1 / 2), g y) =
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2), f (x 0 - t) * (realDirichletKernel ℓ t : ℂ) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun t ↦ f (x 0 - t) * (realDirichletKernel ℓ t : ℂ)) (x 0)
      (a := x 0 - 1 / 2) (b := x 0 + 1 / 2)
    rw [show x 0 - (x 0 + 1 / 2) = -(1 / 2 : ℝ) by ring,
      show x 0 - (x 0 - 1 / 2) = 1 / 2 by ring] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp [g]; rw [show x 0 - (x 0 - y) = y by ring]
  have hcontD : ContinuousOn (fun t : ℝ ↦ (realDirichletKernel ℓ t : ℂ)) (uIcc 0 (1 / 2)) :=
    (Complex.continuous_ofReal.comp (continuous_realDirichletKernel ℓ)).continuousOn
  have h_even_split :
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2), f (x 0 - t) * (realDirichletKernel ℓ t : ℂ)) =
        ∫ t in (0 : ℝ)..(1 / 2), (f (x 0 + t) + f (x 0 - t)) * (realDirichletKernel ℓ t : ℂ) := by
    have hint_t : ∀ a b : ℝ, IntervalIntegrable
        (fun t ↦ f (x 0 - t) * (realDirichletKernel ℓ t : ℂ)) volume a b := fun a b ↦ by
      have hft : IntervalIntegrable (fun t ↦ f (x 0 - t)) volume a b := by
        simpa using ((hf_int (x 0 - b) (x 0 - a)).comp_sub_left (x 0)).symm
      exact hft.mul_continuousOn
        (Complex.continuous_ofReal.comp (continuous_realDirichletKernel ℓ)).continuousOn
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hint_t (-(1 / 2 : ℝ)) 0) (hint_t 0 (1 / 2))).symm
    have hneg_part : (∫ t in (-(1 / 2 : ℝ))..0, f (x 0 - t) * (realDirichletKernel ℓ t : ℂ)) =
        ∫ t in (0 : ℝ)..(1 / 2), f (x 0 + t) * (realDirichletKernel ℓ t : ℂ) := by
      have hc := intervalIntegral.integral_comp_neg
        (fun t ↦ f (x 0 - t) * (realDirichletKernel ℓ t : ℂ)) (a := (0 : ℝ)) (b := 1 / 2)
      rw [neg_zero] at hc; rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sub_neg_eq_add, realDirichletKernel_neg]
    have hfp : IntervalIntegrable (fun t ↦ f (x 0 + t) * (realDirichletKernel ℓ t : ℂ))
        volume 0 (1 / 2) := by
      have hft : IntervalIntegrable (fun t ↦ f (x 0 + t)) volume 0 (1 / 2) := by
        simpa using (hf_int (x 0 + 0) (x 0 + 1 / 2)).comp_add_left (x 0)
      exact hft.mul_continuousOn hcontD
    rw [hadj, hneg_part, ← intervalIntegral.integral_add hfp (hint_t 0 (1 / 2))]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hL_eq : L = ∫ t in (0 : ℝ)..(1 / 2), (2 * L) * (realDirichletKernel ℓ t : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_zero_half_realDirichletKernel]
    push_cast; ring
  have hsum_int : IntervalIntegrable
      (fun t ↦ (f (x 0 + t) + f (x 0 - t)) * (realDirichletKernel ℓ t : ℂ)) volume 0 (1 / 2) := by
    have hfp : IntervalIntegrable (fun t ↦ f (x 0 + t)) volume 0 (1 / 2) := by
      simpa using (hf_int (x 0 + 0) (x 0 + 1 / 2)).comp_add_left (x 0)
    have hfm : IntervalIntegrable (fun t ↦ f (x 0 - t)) volume 0 (1 / 2) := by
      simpa using ((hf_int (x 0 - 1 / 2) (x 0 - 0)).comp_sub_left (x 0)).symm
    exact (hfp.add hfm).mul_continuousOn hcontD
  have hconst_int : IntervalIntegrable
      (fun t ↦ (2 * L) * (realDirichletKernel ℓ t : ℂ)) volume 0 (1 / 2) :=
    (Complex.continuous_ofReal.comp (continuous_realDirichletKernel ℓ)).intervalIntegrable
      0 (1 / 2) |>.const_mul (2 * L)
  rw [hconv, hsub_var, h_even_split]
  conv_lhs => rhs; rw [hL_eq]
  rw [← intervalIntegral.integral_sub hsum_int hconst_int]
  exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [f]; ring

/-- Symmetric Dini pointwise convergence theorem: if $F$ is $\mathbb{Z}^1$-periodic, interval
integrable on $[0, 1]$, and satisfies `FourierSeries.SatisfiesSymmetricDini` at $x$ with value $L$,
then the symmetric Fourier partial sums $S_\ell F(x)$ converge to $L$ as $\ell \to \infty$. -/
theorem tendsto_fourierPartialSum_symmFreqBox_of_satisfiesSymmetricDini
    {F : (Fin 1 → ℝ) → ℂ} {x : Fin 1 → ℝ} {L : ℂ}
    (hper : IsZPeriodic F)
    (hF : IntervalIntegrable (fun y : ℝ ↦ F (fun _ ↦ y)) volume 0 1)
    (hdini : SatisfiesSymmetricDini F x L) :
    Tendsto (fun ℓ : ℕ ↦ fourierPartialSum F (symmFreqBox ℓ) x) atTop (nhds L) := by
  rcases hdini with ⟨δ, hδ_pos, hdini_int⟩
  let f : ℝ → ℂ := fun y ↦ F (fun _ ↦ y)
  let Δ : ℝ → ℂ := fun t ↦ f (x 0 + t) + f (x 0 - t) - 2 * L
  let η : ℝ := min δ (1 / 4)
  have hη_pos : 0 < η := lt_min hδ_pos (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_q : η ≤ 1 / 4 := min_le_right _ _
  have hη_le_h : η ≤ 1 / 2 := hη_le_q.trans (by norm_num)
  have hf_per : Periodic f 1 := periodic_scalar_of_isZPeriodic hper
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_per.intervalIntegrable₀ one_ne_zero hF a b
  have hΔ_int : ∀ a b : ℝ, IntervalIntegrable Δ volume a b := fun a b ↦ by
    have hfp : IntervalIntegrable (fun t ↦ f (x 0 + t)) volume a b := by
      simpa using (hf_int (x 0 + a) (x 0 + b)).comp_add_left (x 0)
    have hfm : IntervalIntegrable (fun t ↦ f (x 0 - t)) volume a b := by
      simpa using ((hf_int (x 0 - b) (x 0 - a)).comp_sub_left (x 0)).symm
    exact (hfp.add hfm).sub intervalIntegrable_const
  have h_near : IntegrableOn (fun t : ℝ ↦ Δ t / (sin (Real.pi * t) : ℂ)) (Ioc 0 η) := by
    have hd_η : IntegrableOn (fun t : ℝ ↦ Δ t / (t : ℂ)) (Ioc 0 η) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le]
      exact hdini_int.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le hδ_pos.le]; exact ⟨hη_pos.le, hη_le_δ⟩))
    have hsin_inv_meas : AEStronglyMeasurable (fun t : ℝ ↦ ((sin (Real.pi * t) : ℂ))⁻¹)
        (volume.restrict (Ioc 0 η)) := by
      simp_rw [← Complex.ofReal_inv]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((by fun_prop : Continuous fun t ↦ sin (Real.pi * t)).measurable).inv.aestronglyMeasurable)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Δ t / (sin (Real.pi * t) : ℂ))
        (volume.restrict (Ioc 0 η)) := by
      simp_rw [div_eq_mul_inv]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le).mp (hΔ_int 0 η)).1.mul
        hsin_inv_meas
    refine (hd_η.norm.const_mul (1 / 2 : ℝ)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht_pi : Real.pi * t ≤ Real.pi / 2 := by
      nlinarith [Real.pi_pos, ht.2.trans hη_le_q]
    have hsin_ge : 2 * t ≤ sin (Real.pi * t) := by
      have hmul := mul_le_sin (by positivity : 0 ≤ Real.pi * t) ht_pi
      rwa [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp [Real.pi_ne_zero]] at hmul
    have hsin_pos : 0 < sin (Real.pi * t) := lt_of_lt_of_le (by positivity) hsin_ge
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos,
      show (1 / 2 : ℝ) * ‖Δ t / (t : ℂ)‖ = ‖Δ t‖ / (2 * t) by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; ring]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsin_ge
  have h_far : IntegrableOn (fun t : ℝ ↦ Δ t / (sin (Real.pi * t) : ℂ)) (Ioc η (1 / 2)) := by
    have hcont_inv : ContinuousOn (fun t : ℝ ↦ ((sin (Real.pi * t) : ℂ))⁻¹) (uIcc η (1 / 2)) := by
      rw [uIcc_of_le hη_le_h]
      refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
      rw [Complex.ofReal_ne_zero]
      exact (sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2])).ne'
    simpa only [div_eq_mul_inv] using (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_le_h).mp
      ((hΔ_int η (1 / 2)).mul_continuousOn hcont_inv)
  let g : ℝ → ℂ := Set.indicator (Ioc 0 (1 / 2)) (fun t ↦ Δ t / (sin (Real.pi * t) : ℂ))
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_Ioc, ← Ioc_union_Ioc_eq_Ioc hη_pos.le hη_le_h]
    exact h_near.union h_far
  have h_eq_fourier : ∀ ℓ : ℕ,
      fourierPartialSum F (symmFreqBox ℓ) x - L =
        (2 * Complex.I)⁻¹ *
          (𝓕 g (-(2 * (ℓ : ℝ) + 1) / 2) - 𝓕 g ((2 * (ℓ : ℝ) + 1) / 2)) := by
    intro ℓ
    rw [fourierPartialSum_sub_eq_half_integral hper hF ℓ,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hset : (∫ t in Ioc (0 : ℝ) (1 / 2), Δ t * (realDirichletKernel ℓ t : ℂ)) =
        ∫ t : ℝ, g t * (sin ((2 * (ℓ : ℝ) + 1) * Real.pi * t) : ℂ) := by
      have hind : (∫ t : ℝ, g t * (sin ((2 * (ℓ : ℝ) + 1) * Real.pi * t) : ℂ)) =
          ∫ t in Ioc (0 : ℝ) (1 / 2),
            (Δ t / (sin (Real.pi * t) : ℂ)) * (sin ((2 * (ℓ : ℝ) + 1) * Real.pi * t) : ℂ) := by
        have hpt_ind : (fun t : ℝ ↦ g t * (sin ((2 * (ℓ : ℝ) + 1) * Real.pi * t) : ℂ)) =
            Set.indicator (Ioc 0 (1 / 2)) (fun t ↦
              (Δ t / (sin (Real.pi * t) : ℂ)) *
                (sin ((2 * (ℓ : ℝ) + 1) * Real.pi * t) : ℂ)) := by
          ext t
          by_cases ht : t ∈ Ioc (0 : ℝ) (1 / 2)
          · simp only [g, indicator_of_mem ht]
          · simp only [g, indicator_of_notMem ht, zero_mul]
        rw [hpt_ind, MeasureTheory.integral_indicator measurableSet_Ioc]
      rw [hind, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsin_ne : (sin (Real.pi * t) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact (sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
          (by nlinarith [Real.pi_pos, ht.2])).ne'
      rw [← sin_mul_realDirichletKernel ℓ t, Complex.ofReal_mul]; field_simp [hsin_ne]
    change (∫ t in Ioc (0 : ℝ) (1 / 2), Δ t * (realDirichletKernel ℓ t : ℂ)) = _
    rw [hset, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    have hf_exp : ∀ w : ℝ, Integrable (fun v : ℝ ↦
        Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I) * g v) volume := fun w ↦
      hg_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_int.1) <| by
        filter_upwards with v; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← integral_sub (hf_exp _) (hf_exp _), ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    set θ : ℝ := (2 * (ℓ : ℝ) + 1) * Real.pi * t
    have he1 : ((-2 * Real.pi * t * (-(2 * (ℓ : ℝ) + 1) / 2) : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
    have he2 : ((-2 * Real.pi * t * ((2 * (ℓ : ℝ) + 1) / 2) : ℝ) : ℂ) * Complex.I =
        ((-θ : ℝ) : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
    rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring
  have hrl := Real.zero_at_infty_fourier g
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hrl
  have hpos_atTop : Tendsto (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by positivity)
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hneg_atBot : Tendsto (fun ℓ : ℕ ↦ -(2 * (ℓ : ℝ) + 1) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hpos_atTop).congr fun ℓ ↦ by dsimp [Function.comp]; ring
  have hsub0 : Tendsto (fun ℓ : ℕ ↦ fourierPartialSum F (symmFreqBox ℓ) x - L) atTop (nhds 0) := by
    have hcomb := ((hrl.1.comp hneg_atBot).sub (hrl.2.comp hpos_atTop)).const_mul (2 * Complex.I)⁻¹
    simp only [sub_self, mul_zero] at hcomb
    exact hcomb.congr fun ℓ ↦ (h_eq_fourier ℓ).symm
  simpa using hsub0.add (tendsto_const_nhds (x := L))

end FourierSeries
