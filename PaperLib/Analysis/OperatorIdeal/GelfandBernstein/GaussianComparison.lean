/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Integration by Parts and Kahane–Gordon Interpolation

This module defines the product standard Gaussian probability measure `stdGaussianPi` on `α → ℝ`,
proves one-dimensional and multivariate Gaussian integration by parts (Stein's lemma), and
establishes the Kahane–Gordon Gaussian interpolation inequality for `C²` observables with uniformly
bounded first and second partial derivatives, all under standard Lean axioms.

## Main definitions

* `PaperLib.NormedSpace.stdGaussianPi`: product standard Gaussian probability measure
  $\mathcal{N}(0, 1)^{\otimes \alpha}$ on `α → ℝ`.

## Main results

* `PaperLib.NormedSpace.integral_mul_gaussianReal_eq_integral_deriv`: 1D Stein's lemma.
* `PaperLib.NormedSpace.integral_coord_mul_stdGaussianPi`: multivariate Gaussian integration by
  parts on `α → ℝ`.
* `PaperLib.NormedSpace.gaussian_interpolation_le`: Kahane–Gordon Gaussian interpolation
  inequality.

*:
  * `integral_mul_gaussianReal_eq_integral_deriv`,
    `integral_coord_mul_stdGaussianPi`.
  * `gaussian_interpolation_le`.

## References

* C. Stein, *A bound for the error in the normal approximation to the distribution of a sum of
  dependent random variables* (1972), Proc. Sixth Berkeley Symp. Math. Stat. Probab., Vol. II,
  583–602, Lemma 2.
* Y. Gordon, *Some inequalities for Gaussian processes and applications* (1985), Israel J. Math.
  50(4), 265–289, Theorem 1.1, doi:10.1007/BF02759761.
* J.-P. Kahane, *Une inégalité du type de Slepian et Gordon sur les processus gaussiens* (1986),
  Israel J. Math. 55(1), 109–110, doi:10.1007/BF02772698.
* R. Vershynin, *High-Dimensional Probability* (2018), Cambridge University Press, Chapter 7,
  Theorem 7.2.1, ISBN 9781108415194, doi:10.1017/9781108231596.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.NormedSpace

/-- Product standard Gaussian probability measure `𝒩(0, 1)^α` on `α → ℝ`. -/
def stdGaussianPi (α : Type*) [Fintype α] : Measure (α → ℝ) :=
  Measure.pi fun _ : α ↦ gaussianReal 0 1

/-- Definitional unfolding of `PaperLib.NormedSpace.stdGaussianPi`. -/
theorem stdGaussianPi_def (α : Type*) [Fintype α] :
    stdGaussianPi α = Measure.pi fun _ : α ↦ gaussianReal 0 1 := (rfl)

instance instIsProbabilityMeasureStdGaussianPi (α : Type*) [Fintype α] :
    IsProbabilityMeasure (stdGaussianPi α) := by
  rw [stdGaussianPi_def]
  infer_instance

section SteinIBP

private lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hdef : gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (√(2 * π * (1 : ℝ≥0)))⁻¹ * exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
    funext t
    simp [gaussianPDFReal]
  rw [hdef]
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ -(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) (-(2 * x) / 2) x := by
      simpa [sub_zero, mul_one] using hsq.neg.div_const 2
    convert h2 using 1
    ring
  have h2 := (h1.exp).const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
  convert h2 using 1
  ring

private lemma integrable_id_mul_gaussianPDFReal_std :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume := by
  have hmem : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hmem
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), mul_comm] using hmem

private lemma integrable_sq_mul_gaussianPDFReal_std :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) volume := by
  have hmem : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hmem
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), mul_comm] using hmem

private lemma integrable_gaussianReal_of_linear_bound {f : ℝ → ℝ} (hf : AEStronglyMeasurable f
    (gaussianReal 0 1)) {A B : ℝ} (hbound : ∀ x, |f x| ≤ A + B * |x|) :
    Integrable f (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ A + B * |x|) (gaussianReal 0 1) :=
    (integrable_const A).add
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs.const_mul B)
  refine hdom.mono' hf (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hbound x

/-- **One-dimensional Stein's lemma (Gaussian integration by parts)**: if `f : ℝ → ℝ` has
derivative `f'` everywhere with `|f' x| ≤ C`, then `𝔼[g · f(g)] = 𝔼[f'(g)]` for `g ~ 𝒩(0, 1)`. -/
theorem integral_mul_gaussianReal_eq_integral_deriv {f f' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hbound : ∀ x, |f' x| ≤ C) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1) := by
  have hC : 0 ≤ C := (abs_nonneg (f' 0)).trans (hbound 0)
  have hf_lip : ∀ x, |f x| ≤ |f 0| + C * |x| := by
    intro x
    have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Set.univ) (fun y _ ↦ (hderiv y).hasDerivWithinAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hbound y) convex_univ
      (Set.mem_univ 0) (Set.mem_univ x)
    simp only [Real.norm_eq_abs, sub_zero] at hdiff
    have htri := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hf'_meas : Measurable f' := by
    have heq : f' = deriv f := funext fun x ↦ (hderiv x).deriv.symm
    rw [heq]
    exact measurable_deriv f
  have hpdf_int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hpdf_id : Integrable (fun x : ℝ ↦ |x| * gaussianPDFReal 0 1 x) volume := by
    simpa [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)] using
      integrable_id_mul_gaussianPDFReal_std.norm
  have hpdf_sq : Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) volume :=
    integrable_sq_mul_gaussianPDFReal_std
  have h_uv : Integrable (fun x : ℝ ↦ f x * gaussianPDFReal 0 1 x) volume := by
    refine ((hpdf_int.const_mul |f 0|).add (hpdf_id.const_mul C)).mono'
      (hf_cont.aestronglyMeasurable.mul
        (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    calc |f x| * gaussianPDFReal 0 1 x
        ≤ (|f 0| + C * |x|) * gaussianPDFReal 0 1 x :=
          mul_le_mul_of_nonneg_right (hf_lip x) (gaussianPDFReal_nonneg 0 1 x)
      _ = |f 0| * gaussianPDFReal 0 1 x + C * (|x| * gaussianPDFReal 0 1 x) := by ring
  have h_uv' : Integrable (fun x : ℝ ↦ f x * (-x * gaussianPDFReal 0 1 x)) volume := by
    refine ((hpdf_id.const_mul |f 0|).add (hpdf_sq.const_mul C)).mono'
      (hf_cont.aestronglyMeasurable.mul
        ((continuous_neg.aestronglyMeasurable).mul
          (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    have hsq : |x| * |x| = x ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
    calc |f x| * (|x| * gaussianPDFReal 0 1 x)
        ≤ (|f 0| + C * |x|) * (|x| * gaussianPDFReal 0 1 x) :=
          mul_le_mul_of_nonneg_right (hf_lip x)
            (mul_nonneg (abs_nonneg x) (gaussianPDFReal_nonneg 0 1 x))
      _ = |f 0| * (|x| * gaussianPDFReal 0 1 x) + C * (x ^ 2 * gaussianPDFReal 0 1 x) := by
          rw [← hsq]; ring
  have h_u'v : Integrable (fun x : ℝ ↦ f' x * gaussianPDFReal 0 1 x) volume := by
    refine (hpdf_int.const_mul C).mono'
      (hf'_meas.aestronglyMeasurable.mul
        (stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_mul_of_nonneg_right (hbound x) (gaussianPDFReal_nonneg 0 1 x)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := gaussianPDFReal 0 1) (v' := fun x ↦ -x * gaussianPDFReal 0 1 x)
    (fun x _ ↦ hderiv x) (fun x _ ↦ hasDerivAt_gaussianPDFReal_std x) h_uv' h_u'v h_uv
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∫ x, gaussianPDFReal 0 1 x • (x * f x) =
      -(∫ x, f x * (-x * gaussianPDFReal 0 1 x)) := by
    rw [← integral_neg]
    congr 1; funext x; simp [smul_eq_mul]; ring
  have h2 : ∫ x, gaussianPDFReal 0 1 x • f' x = ∫ x, f' x * gaussianPDFReal 0 1 x := by
    congr 1; funext x; simp [smul_eq_mul, mul_comm]
  rw [h1, h2, hibp, neg_neg]

/-- Absolute value of a coordinate is integrable under `stdGaussianPi α`. -/
theorem integrable_coord_stdGaussianPi {α : Type*} [Fintype α] (a : α) :
    Integrable (fun x : α → ℝ ↦ |x a|) (stdGaussianPi α) := by
  have hmp : MeasurePreserving (Function.eval a) (stdGaussianPi α) (gaussianReal 0 1) := by
    rw [stdGaussianPi_def]
    exact measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) a
  have hint : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  exact hmp.integrable_comp_of_integrable hint

/-- Square of a coordinate is integrable under `stdGaussianPi α`. -/
theorem integrable_sq_coord_stdGaussianPi {α : Type*} [Fintype α] (a : α) :
    Integrable (fun x : α → ℝ ↦ (x a) ^ 2) (stdGaussianPi α) := by
  have hmp : MeasurePreserving (Function.eval a) (stdGaussianPi α) (gaussianReal 0 1) := by
    rw [stdGaussianPi_def]
    exact measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) a
  have hint : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  exact hmp.integrable_comp_of_integrable hint

/-- Sum of absolute coordinates is integrable under `stdGaussianPi α`. -/
theorem integrable_sum_abs_stdGaussianPi (α : Type*) [Fintype α] :
    Integrable (fun x : α → ℝ ↦ ∑ a : α, |x a|) (stdGaussianPi α) :=
  integrable_finsetSum _ fun a _ ↦ integrable_coord_stdGaussianPi a

/-- Sum of squared coordinates is integrable under `stdGaussianPi α`. -/
theorem integrable_sum_sq_stdGaussianPi (α : Type*) [Fintype α] :
    Integrable (fun x : α → ℝ ↦ ∑ a : α, (x a) ^ 2) (stdGaussianPi α) :=
  integrable_finsetSum _ fun a _ ↦ integrable_sq_coord_stdGaussianPi a

private lemma integrable_abs_mul_sum_abs_stdGaussianPi {α : Type*} [Fintype α] (a : α) :
    Integrable (fun x : α → ℝ ↦ |x a| * ∑ b : α, |x b|) (stdGaussianPi α) := by
  have hdom : Integrable (fun x : α → ℝ ↦
      ∑ b : α, ((x a) ^ 2 + (x b) ^ 2)) (stdGaussianPi α) :=
    integrable_finsetSum _ fun b _ ↦
      (integrable_sq_coord_stdGaussianPi a).add (integrable_sq_coord_stdGaussianPi b)
  refine hdom.mono'
    (((continuous_apply a).abs.mul
      (continuous_finsetSum _ fun b _ ↦ (continuous_apply b).abs)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]

/-- **Multivariate Gaussian integration by parts**: for `F : (α → ℝ) → ℝ` with continuous linear
growth and uniformly bounded partial derivative `dF` along coordinate `a`,
`∫ x_a * F x dγ_α = ∫ dF x dγ_α`. -/
theorem integral_coord_mul_stdGaussianPi {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) {F dF : (α → ℝ) → ℝ} {A B C : ℝ}
    (hF_cont : Continuous F) (hdF_cont : Continuous dF)
    (hF_bound : ∀ x, |F x| ≤ A + B * ∑ b : α, |x b|)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ ↦ F (Function.update x a t)) (dF x) (x a))
    (hdF_bound : ∀ x, |dF x| ≤ C) :
    ∫ x, x a * F x ∂(stdGaussianPi α) = ∫ x, dF x ∂(stdGaussianPi α) := by
  let e1 : (α → ℝ) ≃ᵐ (({b : α // b = a} → ℝ) × ({b : α // b ≠ a} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ↦ ℝ) (fun b ↦ b = a)
  let e2 : ({b : α // b = a} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.funUnique {b : α // b = a} ℝ
  let e : (α → ℝ) ≃ᵐ (ℝ × ({b : α // b ≠ a} → ℝ)) :=
    e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
  let μ_rest : Measure ({b : α // b ≠ a} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp1 : MeasurePreserving e1 (stdGaussianPi α)
      ((Measure.pi fun _ : {b : α // b = a} ↦ gaussianReal 0 1).prod μ_rest) := by
    rw [stdGaussianPi_def]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : α ↦ gaussianReal 0 1) (fun b ↦ b = a)
  have hmp2 : MeasurePreserving e2
      (Measure.pi fun _ : {b : α // b = a} ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_piUnique (fun _ : {b : α // b = a} ↦ gaussianReal 0 1)
  have hmp : MeasurePreserving e (stdGaussianPi α) ((gaussianReal 0 1).prod μ_rest) :=
    (hmp2.prod (MeasurePreserving.id μ_rest)).comp hmp1
  have he_symm_apply : ∀ (t : ℝ) (y : {b : α // b ≠ a} → ℝ) (b : α),
      e.symm (t, y) b = if h : b = a then t else y ⟨b, h⟩ := by
    intro t y b
    change (e1.symm (e2.symm t, y)) b = _
    by_cases h : b = a
    · subst h; simp [e1, e2]
    · simp [e1, h]
  have he_symm_update : ∀ (t s : ℝ) (y : {b : α // b ≠ a} → ℝ),
      Function.update (e.symm (t, y)) a s = e.symm (s, y) := by
    intro t s y; ext b
    by_cases h : b = a
    · subst h; simp [he_symm_apply]
    · simp [Function.update, h, he_symm_apply]
  have hint_lhs : Integrable (fun x : α → ℝ ↦ x a * F x) (stdGaussianPi α) := by
    have hdom : Integrable (fun x : α → ℝ ↦
        |A| * |x a| + |B| * (|x a| * ∑ b : α, |x b|)) (stdGaussianPi α) :=
      ((integrable_coord_stdGaussianPi a).const_mul |A|).add
        ((integrable_abs_mul_sum_abs_stdGaussianPi a).const_mul |B|)
    refine hdom.mono' (((continuous_apply a).mul hF_cont).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hF_bound x
    have h2 : |F x| ≤ |A| + |B| * ∑ b : α, |x b| :=
      h1.trans (add_le_add (le_abs_self A)
        (mul_le_mul_of_nonneg_right (le_abs_self B)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    calc |x a| * |F x|
        ≤ |x a| * (|A| + |B| * ∑ b : α, |x b|) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |A| * |x a| + |B| * (|x a| * ∑ b : α, |x b|) := by ring
  have hint_rhs : Integrable dF (stdGaussianPi α) :=
    (integrable_const C).mono' hdF_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hdF_bound x)
  rw [← hmp.symm.integral_comp' (g := fun x ↦ x a * F x),
    ← hmp.symm.integral_comp' (g := dF)]
  have hint_lhs' : Integrable (fun p : ℝ × ({b : α // b ≠ a} → ℝ) ↦
      e.symm p a * F (e.symm p)) ((gaussianReal 0 1).prod μ_rest) :=
    hmp.symm.integrable_comp_of_integrable hint_lhs
  have hint_rhs' : Integrable (fun p : ℝ × ({b : α // b ≠ a} → ℝ) ↦ dF (e.symm p))
      ((gaussianReal 0 1).prod μ_rest) :=
    hmp.symm.integrable_comp_of_integrable hint_rhs
  rw [integral_prod_symm _ hint_lhs', integral_prod_symm _ hint_rhs']
  congr 1; funext y
  have h1d := integral_mul_gaussianReal_eq_integral_deriv
    (f := fun t ↦ F (e.symm (t, y))) (f' := fun t ↦ dF (e.symm (t, y))) (C := C)
    (fun t ↦ by
      have hd := hderiv (e.symm (t, y))
      have hta : e.symm (t, y) a = t := by simp [he_symm_apply]
      rw [hta] at hd
      convert hd using 1
      funext s; exact congrArg F (he_symm_update t s y).symm)
    (fun t ↦ hdF_bound (e.symm (t, y)))
  simpa [he_symm_apply] using h1d

end SteinIBP

section GaussianInterpolation

/-- **Kahane–Gordon Gaussian interpolation inequality**: given linear Gaussian vectors
`X_k(x) = ∑ a, A k a * x a` and `Y_k(y) = ∑ b, B k b * y b` and a `C²` observable `F : (ι → ℝ) → ℝ`
with uniformly bounded first and second partial derivatives `dF` and `d2F` satisfying
`∑ k, ∑ l, (Σ_X(k, l) - Σ_Y(k, l)) * d2F k l z ≥ 0` everywhere, we have `𝔼[F(Y)] ≤ 𝔼[F(X)]`. -/
theorem gaussian_interpolation_le {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (A : ι → α → ℝ) (B : ι → β → ℝ)
    (F : (ι → ℝ) → ℝ) (dF : ι → (ι → ℝ) → ℝ) (d2F : ι → ι → (ι → ℝ) → ℝ)
    {C₁ C₂ : ℝ}
    (hF_cont : Continuous F)
    (hdF_cont : ∀ k, Continuous (dF k))
    (hd2F_cont : ∀ k l, Continuous (d2F k l))
    (hF_deriv : ∀ z, HasFDerivAt F
      (∑ k : ι, (dF k z) • ContinuousLinearMap.proj (R := ℝ) k) z)
    (hdF_deriv : ∀ k z, HasFDerivAt (dF k)
      (∑ l : ι, (d2F k l z) • ContinuousLinearMap.proj (R := ℝ) l) z)
    (hC₁ : ∀ k z, |dF k z| ≤ C₁)
    (hC₂ : ∀ k l z, |d2F k l z| ≤ C₂)
    (hpos : ∀ z : ι → ℝ,
      0 ≤ ∑ k : ι, ∑ l : ι,
        ((∑ a : α, A k a * A l a) - (∑ b : β, B k b * B l b)) * d2F k l z) :
    ∫ y, F (fun k ↦ ∑ b, B k b * y b) ∂(stdGaussianPi β) ≤
      ∫ x, F (fun k ↦ ∑ a, A k a * x a) ∂(stdGaussianPi α) := by
  classical
  by_cases hι : Nonempty ι
  swap
  · have hX : (fun x : α → ℝ ↦ F (fun k ↦ ∑ a, A k a * x a)) = fun _ ↦ F 0 := by
      funext x; congr 1; funext k; exact (hι ⟨k⟩).elim
    have hY : (fun y : β → ℝ ↦ F (fun k ↦ ∑ b, B k b * y b)) = fun _ ↦ F 0 := by
      funext y; congr 1; funext k; exact (hι ⟨k⟩).elim
    simp [hX, hY]
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ hι.some 0)
  let X : (α → ℝ) → (ι → ℝ) := fun x k ↦ ∑ a : α, A k a * x a
  let Y : (β → ℝ) → (ι → ℝ) := fun y k ↦ ∑ b : β, B k b * y b
  let Z : ℝ → (α → ℝ) × (β → ℝ) → (ι → ℝ) := fun t p k ↦
    √t * X p.1 k + √(1 - t) * Y p.2 k
  let μ := (stdGaussianPi α).prod (stdGaussianPi β)
  -- Global Lipschitz bound on F from bounded partial derivatives
  have hF_lip : ∀ z w : ι → ℝ, |F z - F w| ≤ C₁ * ∑ k : ι, |z k - w k| := by
    intro z w
    let g : ℝ → ℝ := fun s ↦ F (w + s • (z - w))
    let g' : ℝ → ℝ := fun s ↦ ∑ k : ι, dF k (w + s • (z - w)) * (z k - w k)
    have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ ↦ w + r • (z - w)) (z - w) s := by
        simpa using ((hasDerivAt_id s).smul_const (z - w)).const_add w
      have hcomp := (hF_deriv (w + s • (z - w))).comp_hasDerivAt s hlin
      exact hcomp.congr_deriv (by
        simp [g', sum_apply, smul_apply])
    have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g' s‖ ≤ C₁ * ∑ k : ι, |z k - w k| := by
      intro s _
      rw [Real.norm_eq_abs]
      calc |∑ k : ι, dF k (w + s • (z - w)) * (z k - w k)|
          ≤ ∑ k : ι, |dF k (w + s • (z - w)) * (z k - w k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : ι, |dF k (w + s • (z - w))| * |z k - w k| := by
            simp_rw [abs_mul]
        _ ≤ ∑ k : ι, C₁ * |z k - w k| :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hC₁ k _) (abs_nonneg _)
        _ = C₁ * ∑ k : ι, |z k - w k| := (Finset.mul_sum ..).symm
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg s).hasDerivWithinAt) hg_bound (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa [g, Real.norm_eq_abs] using hmv
  -- Linear growth bound on X and Y
  let MA : ℝ := ∑ k : ι, ∑ a : α, |A k a|
  let MB : ℝ := ∑ k : ι, ∑ b : β, |B k b|
  have hX_sum : ∀ x : α → ℝ, ∑ k : ι, |X x k| ≤ MA * ∑ a : α, |x a| := by
    intro x
    calc ∑ k : ι, |∑ a : α, A k a * x a|
        ≤ ∑ k : ι, ∑ a : α, |A k a| * |x a| :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun a ↦ A k a * x a) _
      _ ≤ ∑ k : ι, ∑ a : α, |A k a| * (∑ a' : α, |x a'|) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun a' ↦ |x a'|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ a)) (abs_nonneg _)
      _ = MA * ∑ a : α, |x a| := by simp [MA, Finset.sum_mul]
  have hY_sum : ∀ y : β → ℝ, ∑ k : ι, |Y y k| ≤ MB * ∑ b : β, |y b| := by
    intro y
    calc ∑ k : ι, |∑ b : β, B k b * y b|
        ≤ ∑ k : ι, ∑ b : β, |B k b| * |y b| :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun b ↦ B k b * y b) _
      _ ≤ ∑ k : ι, ∑ b : β, |B k b| * (∑ b' : β, |y b'|) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun b' ↦ |y b'|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ b)) (abs_nonneg _)
      _ = MB * ∑ b : β, |y b| := by simp [MB, Finset.sum_mul]
  let φ : ℝ → ℝ := fun t ↦ ∫ p, F (Z t p) ∂μ
  -- Uniform integrable dominating bound on F(Z t p) for t ∈ [0, 1]
  let boundF : (α → ℝ) × (β → ℝ) → ℝ := fun p ↦
    |F 0| + C₁ * (MA * ∑ a : α, |p.1 a| + MB * ∑ b : β, |p.2 b|)
  have hboundF_int : Integrable boundF μ := by
    have h1 : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ ∑ a : α, |p.1 a|) μ :=
      (integrable_sum_abs_stdGaussianPi α).comp_fst (stdGaussianPi β)
    have h2 : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ ∑ b : β, |p.2 b|) μ :=
      (integrable_sum_abs_stdGaussianPi β).comp_snd (stdGaussianPi α)
    exact (integrable_const |F 0|).add (((h1.const_mul MA).add (h2.const_mul MB)).const_mul C₁)
  have hZ_cont_p : ∀ t : ℝ, Continuous (Z t) := fun t ↦
    continuous_pi fun k ↦
      (continuous_const.mul ((continuous_finsetSum _ fun a _ ↦
        continuous_const.mul (continuous_apply a)).comp continuous_fst)).add
      (continuous_const.mul ((continuous_finsetSum _ fun b _ ↦
        continuous_const.mul (continuous_apply b)).comp continuous_snd))
  have hZ_cont_t : ∀ p, Continuous (fun t ↦ Z t p) := fun p ↦
    continuous_pi fun k ↦
      (Real.continuous_sqrt.mul continuous_const).add
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have hF_Z_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, ‖F (Z t p)‖ ≤ boundF p := by
    intro t ht p
    rw [Real.norm_eq_abs]
    have hst : √t ≤ 1 := Real.sqrt_le_one.mpr ht.2
    have hs1t : √(1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
    have htri := abs_sub_abs_le_abs_sub (F (Z t p)) (F 0)
    have hlip := hF_lip (Z t p) 0
    simp only [Pi.zero_apply, sub_zero] at hlip
    have hZsum : ∑ k : ι, |Z t p k| ≤ MA * ∑ a : α, |p.1 a| + MB * ∑ b : β, |p.2 b| := by
      calc ∑ k : ι, |√t * X p.1 k + √(1 - t) * Y p.2 k|
          ≤ ∑ k : ι, (|√t * X p.1 k| + |√(1 - t) * Y p.2 k|) :=
            Finset.sum_le_sum fun k _ ↦ abs_add_le _ _
        _ = √t * ∑ k : ι, |X p.1 k| + √(1 - t) * ∑ k : ι, |Y p.2 k| := by
            rw [Finset.sum_add_distrib]
            simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.mul_sum]
        _ ≤ 1 * (MA * ∑ a : α, |p.1 a|) + 1 * (MB * ∑ b : β, |p.2 b|) :=
            add_le_add
              (mul_le_mul hst (hX_sum p.1) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one)
              (mul_le_mul hs1t (hY_sum p.2) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one)
        _ = MA * ∑ a : α, |p.1 a| + MB * ∑ b : β, |p.2 b| := by ring
    have hC1Z : C₁ * ∑ k : ι, |Z t p k| ≤
        C₁ * (MA * ∑ a : α, |p.1 a| + MB * ∑ b : β, |p.2 b|) :=
      mul_le_mul_of_nonneg_left hZsum hC₁_nn
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    refine continuousOn_of_dominated
      (fun t _ ↦ (hF_cont.comp (hZ_cont_p t)).aestronglyMeasurable)
      (fun t ht ↦ ae_of_all _ (hF_Z_le t ht))
      hboundF_int
      (ae_of_all _ fun p ↦ (hF_cont.comp (hZ_cont_t p)).continuousOn)
  -- Derivative of φ on (0, 1) via parametric differentiation + Gaussian IBP
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ
        ((1 / 2 : ℝ) * ∫ p, ∑ k : ι, ∑ l : ι,
          ((∑ a : α, A k a * A l a) - (∑ b : β, B k b * B l b)) * d2F k l (Z t p) ∂μ) t := by
    intro t ht
    let δ : ℝ := min t (1 - t) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]; linarith [lt_min ht.1 (sub_pos.mpr ht.2)]
    let s := Set.Ioo (t - δ) (t + δ)
    have hs_nhds : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_sub : ∀ r ∈ s, δ ≤ r ∧ δ ≤ 1 - r := by
      intro r hr
      have h1 : δ ≤ t / 2 := by dsimp [δ]; linarith [min_le_left t (1 - t)]
      have h2 : δ ≤ (1 - t) / 2 := by dsimp [δ]; linarith [min_le_right t (1 - t)]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let F' : ℝ → (α → ℝ) × (β → ℝ) → ℝ := fun r p ↦
      ∑ k : ι, dF k (Z r p) * (X p.1 k / (2 * √r) - Y p.2 k / (2 * √(1 - r)))
    have hdiff : ∀ p, ∀ r ∈ s, HasDerivAt (fun u ↦ F (Z u p)) (F' r p) r := by
      intro p r hr
      have hr0 : 0 < r := hδ_pos.trans_le (hs_sub r hr).1
      have h1r0 : 0 < 1 - r := hδ_pos.trans_le (hs_sub r hr).2
      have hZ_d : HasDerivAt (fun u ↦ Z u p)
          (fun k ↦ X p.1 k / (2 * √r) - Y p.2 k / (2 * √(1 - r))) r := by
        rw [hasDerivAt_pi]
        intro k
        have hd1 : HasDerivAt (fun u ↦ √u * X p.1 k) (1 / (2 * √r) * X p.1 k) r :=
          (Real.hasDerivAt_sqrt hr0.ne').mul_const _
        have hd2 : HasDerivAt (fun u ↦ √(1 - u) * Y p.2 k)
            (1 / (2 * √(1 - r)) * (-1) * Y p.2 k) r := by
          have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) r := (hasDerivAt_id' r).const_sub 1
          exact ((Real.hasDerivAt_sqrt h1r0.ne').comp r hsub).mul_const _
        exact (hd1.add hd2).congr_deriv (by ring)
      have hcomp := (hF_deriv (Z r p)).comp_hasDerivAt r hZ_d
      exact hcomp.congr_deriv (by
        simp [F', sum_apply, smul_apply])
    let bound' : (α → ℝ) × (β → ℝ) → ℝ := fun p ↦
      (C₁ / (2 * √δ)) * (MA * ∑ a : α, |p.1 a| + MB * ∑ b : β, |p.2 b|)
    have hbound'_int : Integrable bound' μ := by
      have h1 : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ ∑ a : α, |p.1 a|) μ :=
        (integrable_sum_abs_stdGaussianPi α).comp_fst (stdGaussianPi β)
      have h2 : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ ∑ b : β, |p.2 b|) μ :=
        (integrable_sum_abs_stdGaussianPi β).comp_snd (stdGaussianPi α)
      exact ((h1.const_mul MA).add (h2.const_mul MB)).const_mul _
    have hF'_bound : ∀ p, ∀ r ∈ s, ‖F' r p‖ ≤ bound' p := by
      intro p r hr
      have hr0 : 0 < r := hδ_pos.trans_le (hs_sub r hr).1
      have h1r0 : 0 < 1 - r := hδ_pos.trans_le (hs_sub r hr).2
      have hsqrt_r : √δ ≤ √r := Real.sqrt_le_sqrt (hs_sub r hr).1
      have hsqrt_1r : √δ ≤ √(1 - r) := Real.sqrt_le_sqrt (hs_sub r hr).2
      have hsqrt_δ : 0 < √δ := Real.sqrt_pos.mpr hδ_pos
      have hinv1 : (2 * √r)⁻¹ ≤ (2 * √δ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hinv2 : (2 * √(1 - r))⁻¹ ≤ (2 * √δ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      rw [Real.norm_eq_abs]
      calc |∑ k : ι, dF k (Z r p) * (X p.1 k / (2 * √r) - Y p.2 k / (2 * √(1 - r)))|
          ≤ ∑ k : ι, |dF k (Z r p)| *
              (|X p.1 k| / (2 * √r) + |Y p.2 k| / (2 * √(1 - r))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hr0))]
            · rw [abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr h1r0))]
        _ ≤ ∑ k : ι, C₁ * ((2 * √δ)⁻¹ * |X p.1 k| + (2 * √δ)⁻¹ * |Y p.2 k|) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (hC₁ k _) ?_ (by positivity) hC₁_nn
            refine add_le_add ?_ ?_
            · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hinv1 (abs_nonneg _)
            · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hinv2 (abs_nonneg _)
        _ = (C₁ / (2 * √δ)) * ((∑ k : ι, |X p.1 k|) + (∑ k : ι, |Y p.2 k|)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ ≤ bound' p := by
            dsimp [bound']
            exact mul_le_mul_of_nonneg_left (add_le_add (hX_sum p.1) (hY_sum p.2)) (by positivity)
    have hF_int_t : Integrable (fun p ↦ F (Z t p)) μ :=
      hboundF_int.mono' (hF_cont.comp (hZ_cont_p t)).aestronglyMeasurable
        (ae_of_all _ (hF_Z_le t ⟨ht.1.le, ht.2.le⟩))
    have hF'_meas : AEStronglyMeasurable (F' t) μ := by
      refine (continuous_finsetSum _ fun k _ ↦ ?_).aestronglyMeasurable
      exact ((hdF_cont k).comp (hZ_cont_p t)).mul
        ((((continuous_finsetSum _ fun a _ ↦
          continuous_const.mul (continuous_apply a)).comp continuous_fst).div_const _).sub
         (((continuous_finsetSum _ fun b _ ↦
          continuous_const.mul (continuous_apply b)).comp continuous_snd).div_const _))
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun r ↦ (hF_cont.comp (hZ_cont_p r)).aestronglyMeasurable)
      hF_int_t hF'_meas (ae_of_all _ hF'_bound) hbound'_int (ae_of_all _ hdiff)).2
    -- Rewrite ∫ F' t p ∂μ using coordinatewise Gaussian IBP
    have hst_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
    have hs1t_ne : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
    have hI_eq : ∫ p, F' t p ∂μ =
        (1 / 2 : ℝ) * ∫ p, ∑ k : ι, ∑ l : ι,
          ((∑ a : α, A k a * A l a) - (∑ b : β, B k b * B l b)) * d2F k l (Z t p) ∂μ := by
      -- Integrability of each summand
      have hint_termX : ∀ (k : ι) (a : α),
          Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ dF k (Z t p) * (A k a * p.1 a)) μ := by
        intro k a
        have hdom : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦
            C₁ * |A k a| * |p.1 a|) μ :=
          ((integrable_coord_stdGaussianPi a).comp_fst (stdGaussianPi β)).const_mul _
        refine hdom.mono'
          ((((hdF_cont k).comp (hZ_cont_p t)).mul
            (continuous_const.mul ((continuous_apply a).comp continuous_fst))).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |dF k (Z t p)| * (|A k a| * |p.1 a|)
            ≤ C₁ * (|A k a| * |p.1 a|) :=
              mul_le_mul_of_nonneg_right (hC₁ k _) (by positivity)
          _ = C₁ * |A k a| * |p.1 a| := by ring
      have hint_termY : ∀ (k : ι) (b : β),
          Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ dF k (Z t p) * (B k b * p.2 b)) μ := by
        intro k b
        have hdom : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦
            C₁ * |B k b| * |p.2 b|) μ :=
          ((integrable_coord_stdGaussianPi b).comp_snd (stdGaussianPi α)).const_mul _
        refine hdom.mono'
          ((((hdF_cont k).comp (hZ_cont_p t)).mul
            (continuous_const.mul ((continuous_apply b).comp continuous_snd))).aestronglyMeasurable)
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |dF k (Z t p)| * (|B k b| * |p.2 b|)
            ≤ C₁ * (|B k b| * |p.2 b|) :=
              mul_le_mul_of_nonneg_right (hC₁ k _) (by positivity)
          _ = C₁ * |B k b| * |p.2 b| := by ring
      have hint_d2 : ∀ k l : ι, Integrable (fun p ↦ d2F k l (Z t p)) μ := fun k l ↦
        (integrable_const C₂).mono' ((hd2F_cont k l).comp (hZ_cont_p t)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hC₂ k l (Z t p))
      -- IBP for a single (k, a) term
      have hibpX : ∀ (k : ι) (a : α),
          ∫ p, dF k (Z t p) * (A k a * p.1 a) ∂μ =
            √t * ∑ l : ι, A k a * A l a * ∫ p, d2F k l (Z t p) ∂μ := by
        intro k a
        have heq1 : ∫ p, dF k (Z t p) * (A k a * p.1 a) ∂μ =
            A k a * ∫ y, (∫ x, x a * dF k (Z t (x, y)) ∂(stdGaussianPi α))
              ∂(stdGaussianPi β) := by
          have h1 : (fun p : (α → ℝ) × (β → ℝ) ↦ dF k (Z t p) * (A k a * p.1 a)) =
              fun p ↦ A k a * (p.1 a * dF k (Z t p)) := by funext p; ring
          rw [h1, integral_const_mul]
          congr 1
          have hint' : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ p.1 a * dF k (Z t p)) μ := by
            have hdom : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ C₁ * |p.1 a|) μ :=
              ((integrable_coord_stdGaussianPi a).comp_fst (stdGaussianPi β)).const_mul C₁
            refine hdom.mono'
              ((((continuous_apply a).comp continuous_fst).mul
                ((hdF_cont k).comp (hZ_cont_p t))).aestronglyMeasurable)
              (ae_of_all _ fun p ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hC₁ k _) (abs_nonneg _)
          exact integral_prod_symm _ hint'
        rw [heq1]
        have hinner : ∀ y : β → ℝ,
            ∫ x, x a * dF k (Z t (x, y)) ∂(stdGaussianPi α) =
              ∫ x, √t * ∑ l : ι, A l a * d2F k l (Z t (x, y)) ∂(stdGaussianPi α) := by
          intro y
          let G : (α → ℝ) → ℝ := fun x ↦ dF k (Z t (x, y))
          let dG : (α → ℝ) → ℝ := fun x ↦ √t * ∑ l : ι, A l a * d2F k l (Z t (x, y))
          refine integral_coord_mul_stdGaussianPi a (F := G) (dF := dG)
            (A := C₁) (B := 0) (C := √t * ∑ l : ι, |A l a| * C₂)
            ((hdF_cont k).comp ((hZ_cont_p t).comp (continuous_id.prodMk continuous_const)))
            (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
              continuous_const.mul ((hd2F_cont k l).comp
                ((hZ_cont_p t).comp (continuous_id.prodMk continuous_const)))))
            (fun x ↦ by simpa using hC₁ k (Z t (x, y)))
            (fun x ↦ ?_)
            (fun x ↦ ?_)
          · have hupd : HasDerivAt (fun s : ℝ ↦ Z t (Function.update x a s, y))
                (fun l ↦ √t * A l a) (x a) := by
              rw [hasDerivAt_pi]
              intro l
              have hsum : HasDerivAt (fun s : ℝ ↦ ∑ a' : α, A l a' * Function.update x a s a')
                  (A l a) (x a) := by
                have hpt : (fun s : ℝ ↦ ∑ a' : α, A l a' * Function.update x a s a') =
                    fun s ↦ A l a * s + ∑ a' ∈ Finset.univ.erase a, A l a' * x a' := by
                  funext s
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
                  simp only [Function.update_self]
                  congr 1
                  exact Finset.sum_congr rfl fun a' ha' ↦ by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')]
                rw [hpt]
                simpa using ((hasDerivAt_id (x a)).const_mul (A l a)).add_const
                  (∑ a' ∈ Finset.univ.erase a, A l a' * x a')
              simpa [Z, X] using (hsum.const_mul √t).add_const (√(1 - t) * Y y l)
            have hcomp := (show HasFDerivAt (dF k)
                (∑ l : ι, (d2F k l (Z t (x, y))) • ContinuousLinearMap.proj (R := ℝ) l)
                (Z t (Function.update x a (x a), y)) by
                simpa [Function.update_eq_self] using hdF_deriv k (Z t (x, y))).comp_hasDerivAt
              (x a) hupd
            exact hcomp.congr_deriv (by
              simp only [dG, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
                smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring)
          · dsimp [dG]
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg t)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hC₂ k l _) (abs_nonneg _)
        simp_rw [hinner]
        have hint_sum : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦
            √t * ∑ l : ι, A l a * d2F k l (Z t p)) μ :=
          (integrable_finsetSum _ fun l _ ↦ (hint_d2 k l).const_mul (A l a)).const_mul √t
        rw [← integral_prod_symm _ hint_sum, integral_const_mul,
          integral_finsetSum _ fun l _ ↦ (hint_d2 k l).const_mul (A l a)]
        simp_rw [integral_const_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      -- IBP for a single (k, b) term
      have hibpY : ∀ (k : ι) (b : β),
          ∫ p, dF k (Z t p) * (B k b * p.2 b) ∂μ =
            √(1 - t) * ∑ l : ι, B k b * B l b * ∫ p, d2F k l (Z t p) ∂μ := by
        intro k b
        have heq1 : ∫ p, dF k (Z t p) * (B k b * p.2 b) ∂μ =
            B k b * ∫ x, (∫ y, y b * dF k (Z t (x, y)) ∂(stdGaussianPi β))
              ∂(stdGaussianPi α) := by
          have h1 : (fun p : (α → ℝ) × (β → ℝ) ↦ dF k (Z t p) * (B k b * p.2 b)) =
              fun p ↦ B k b * (p.2 b * dF k (Z t p)) := by funext p; ring
          rw [h1, integral_const_mul]
          congr 1
          have hint' : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ p.2 b * dF k (Z t p)) μ := by
            have hdom : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦ C₁ * |p.2 b|) μ :=
              ((integrable_coord_stdGaussianPi b).comp_snd (stdGaussianPi α)).const_mul C₁
            refine hdom.mono'
              ((((continuous_apply b).comp continuous_snd).mul
                ((hdF_cont k).comp (hZ_cont_p t))).aestronglyMeasurable)
              (ae_of_all _ fun p ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hC₁ k _) (abs_nonneg _)
          exact integral_prod _ hint'
        rw [heq1]
        have hinner : ∀ x : α → ℝ,
            ∫ y, y b * dF k (Z t (x, y)) ∂(stdGaussianPi β) =
              ∫ y, √(1 - t) * ∑ l : ι, B l b * d2F k l (Z t (x, y)) ∂(stdGaussianPi β) := by
          intro x
          let G : (β → ℝ) → ℝ := fun y ↦ dF k (Z t (x, y))
          let dG : (β → ℝ) → ℝ := fun y ↦ √(1 - t) * ∑ l : ι, B l b * d2F k l (Z t (x, y))
          refine integral_coord_mul_stdGaussianPi b (F := G) (dF := dG)
            (A := C₁) (B := 0) (C := √(1 - t) * ∑ l : ι, |B l b| * C₂)
            ((hdF_cont k).comp ((hZ_cont_p t).comp (continuous_const.prodMk continuous_id)))
            (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
              continuous_const.mul ((hd2F_cont k l).comp
                ((hZ_cont_p t).comp (continuous_const.prodMk continuous_id)))))
            (fun y ↦ by simpa using hC₁ k (Z t (x, y)))
            (fun y ↦ ?_)
            (fun y ↦ ?_)
          · have hupd : HasDerivAt (fun s : ℝ ↦ Z t (x, Function.update y b s))
                (fun l ↦ √(1 - t) * B l b) (y b) := by
              rw [hasDerivAt_pi]
              intro l
              have hsum : HasDerivAt (fun s : ℝ ↦ ∑ b' : β, B l b' * Function.update y b s b')
                  (B l b) (y b) := by
                have hpt : (fun s : ℝ ↦ ∑ b' : β, B l b' * Function.update y b s b') =
                    fun s ↦ B l b * s + ∑ b' ∈ Finset.univ.erase b, B l b' * y b' := by
                  funext s
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
                  simp only [Function.update_self]
                  congr 1
                  exact Finset.sum_congr rfl fun b' hb' ↦ by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb')]
                rw [hpt]
                simpa using ((hasDerivAt_id (y b)).const_mul (B l b)).add_const
                  (∑ b' ∈ Finset.univ.erase b, B l b' * y b')
              simpa [Z, Y] using (hsum.const_mul √(1 - t)).const_add (√t * X x l)
            have hcomp := (show HasFDerivAt (dF k)
                (∑ l : ι, (d2F k l (Z t (x, y))) • ContinuousLinearMap.proj (R := ℝ) l)
                (Z t (x, Function.update y b (y b))) by
                simpa [Function.update_eq_self] using hdF_deriv k (Z t (x, y))).comp_hasDerivAt
              (y b) hupd
            exact hcomp.congr_deriv (by
              simp only [dG, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
                smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring)
          · dsimp [dG]
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hC₂ k l _) (abs_nonneg _)
        simp_rw [hinner]
        have hint_sum : Integrable (fun p : (α → ℝ) × (β → ℝ) ↦
            √(1 - t) * ∑ l : ι, B l b * d2F k l (Z t p)) μ :=
          (integrable_finsetSum _ fun l _ ↦ (hint_d2 k l).const_mul (B l b)).const_mul _
        rw [← integral_prod _ hint_sum, integral_const_mul,
          integral_finsetSum _ fun l _ ↦ (hint_d2 k l).const_mul (B l b)]
        simp_rw [integral_const_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      -- Assemble all terms
      have hF'_expand : (fun p ↦ F' t p) = fun p ↦
          ∑ k : ι,
            ((2 * √t)⁻¹ * ∑ a : α, dF k (Z t p) * (A k a * p.1 a) -
             (2 * √(1 - t))⁻¹ * ∑ b : β, dF k (Z t p) * (B k b * p.2 b)) := by
        funext p; dsimp [F', X, Y]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [hF'_expand, integral_finsetSum]
      · have hterm_eq : ∀ k : ι,
            ∫ p, ((2 * √t)⁻¹ * ∑ a : α, dF k (Z t p) * (A k a * p.1 a) -
                  (2 * √(1 - t))⁻¹ * ∑ b : β, dF k (Z t p) * (B k b * p.2 b)) ∂μ =
            (1 / 2 : ℝ) * ∑ l : ι,
              ((∑ a : α, A k a * A l a) - (∑ b : β, B k b * B l b)) *
                ∫ p, d2F k l (Z t p) ∂μ := by
          intro k
          have h1 : Integrable (fun p ↦ (2 * √t)⁻¹ * ∑ a : α, dF k (Z t p) * (A k a * p.1 a)) μ :=
            (integrable_finsetSum _ fun a _ ↦ hint_termX k a).const_mul _
          have h2 : Integrable (fun p ↦
              (2 * √(1 - t))⁻¹ * ∑ b : β, dF k (Z t p) * (B k b * p.2 b)) μ :=
            (integrable_finsetSum _ fun b _ ↦ hint_termY k b).const_mul _
          rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun a _ ↦ hint_termX k a,
            integral_finsetSum _ fun b _ ↦ hint_termY k b]
          simp_rw [hibpX k, hibpY k, ← Finset.mul_sum]
          rw [← mul_assoc, ← mul_assoc]
          have hcan1 : (2 * √t)⁻¹ * √t = 1 / 2 := by field_simp [hst_ne]
          have hcan2 : (2 * √(1 - t))⁻¹ * √(1 - t) = 1 / 2 := by field_simp [hs1t_ne]
          rw [hcan1, hcan2, ← mul_sub]
          have hA_swap : (∑ a : α, ∑ l : ι, A k a * A l a * ∫ p, d2F k l (Z t p) ∂μ) =
              ∑ l : ι, (∑ a : α, A k a * A l a) * ∫ p, d2F k l (Z t p) ∂μ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul ..).symm
          have hB_swap : (∑ b : β, ∑ l : ι, B k b * B l b * ∫ p, d2F k l (Z t p) ∂μ) =
              ∑ l : ι, (∑ b : β, B k b * B l b) * ∫ p, d2F k l (Z t p) ∂μ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul ..).symm
          rw [hA_swap, hB_swap, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ ↦ (sub_mul ..).symm
        simp_rw [hterm_eq, ← Finset.mul_sum]
        congr 1
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]
          · exact fun l _ ↦ (hint_d2 k l).const_mul _
        · exact fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hint_d2 k l).const_mul _
      · intro k _
        exact ((integrable_finsetSum _ fun a _ ↦ hint_termX k a).const_mul _).sub
          ((integrable_finsetSum _ fun b _ ↦ hint_termY k b).const_mul _)
    exact hI_eq ▸ hderiv_int
  -- Apply monotonicity on [0, 1]
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hφ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(hφ_deriv t ht).deriv]
    exact mul_nonneg (by positivity) (integral_nonneg fun p ↦ hpos (Z t p))
  have h01 : φ 0 ≤ φ 1 := hmono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = ∫ y, F (Y y) ∂(stdGaussianPi β) := by
    have hZ0 : (fun p : (α → ℝ) × (β → ℝ) ↦ F (Z 0 p)) = fun p ↦ F (Y p.2) := by
      funext p; congr 1; funext k; simp [Z]
    dsimp [φ]; rw [hZ0, integral_prod_symm]
    · simp [integral_const, probReal_univ]
    · exact (hboundF_int.mono' ((hF_cont.comp (hZ_cont_p 0)).aestronglyMeasurable)
        (ae_of_all _ (hF_Z_le 0 ⟨le_rfl, zero_le_one⟩))).congr (ae_of_all _ fun p ↦ congrFun hZ0 p)
  have hφ1 : φ 1 = ∫ x, F (X x) ∂(stdGaussianPi α) := by
    have hZ1 : (fun p : (α → ℝ) × (β → ℝ) ↦ F (Z 1 p)) = fun p ↦ F (X p.1) := by
      funext p; congr 1; funext k; simp [Z]
    dsimp [φ]; rw [hZ1, integral_prod]
    · simp [integral_const, probReal_univ]
    · exact (hboundF_int.mono' ((hF_cont.comp (hZ_cont_p 1)).aestronglyMeasurable)
        (ae_of_all _ (hF_Z_le 1 ⟨zero_le_one, le_rfl⟩))).congr (ae_of_all _ fun p ↦ congrFun hZ1 p)
  linarith

end GaussianInterpolation

end PaperLib.NormedSpace
