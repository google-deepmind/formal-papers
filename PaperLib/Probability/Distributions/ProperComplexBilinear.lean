module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.ProperComplexQuartic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Shifted, Slice-Marginal, and Bilinear Moments for Proper Complex Gaussian Vectors

Shifted linear-form and squared-norm second/fourth moments, coordinate-slice marginals,
general bilinear expectations, and orthogonal-slice factorizations for standard proper complex
Gaussian vectors $z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$
(`TauCeti.Probability.properComplexGaussianMeasure 0 1`).

## Main declarations

- **Shifted moments**:
  `ProbabilityTheory.integral_norm_sq_shifted_star_dotProduct_mul_sum_properComplexGaussian`,
  `ProbabilityTheory.integral_sum_norm_sq_add_real_smul_properComplexGaussian`,
  `ProbabilityTheory.integral_sum_norm_sq_add_real_smul_sq_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_shifted_star_dotProduct_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_pow_four_shifted_star_dotProduct_properComplexGaussian`.
- **Slice marginals, bilinear expectations, and orthogonal factorization**:
  `ProbabilityTheory.map_slice_properComplexGaussian`,
  `ProbabilityTheory.integral_slice_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_bilinear_properComplexGaussian`,
  `ProbabilityTheory.integral_shifted_star_dotProduct_four_of_ortho`,
  `ProbabilityTheory.integral_norm_sq_add_star_dotProduct_mul_of_ortho`.

## Source correspondence

-:
  `ProbabilityTheory.integral_norm_sq_shifted_star_dotProduct_mul_sum_properComplexGaussian`,
  `ProbabilityTheory.integral_sum_norm_sq_add_real_smul_properComplexGaussian`,
  `ProbabilityTheory.integral_sum_norm_sq_add_real_smul_sq_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_shifted_star_dotProduct_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_pow_four_shifted_star_dotProduct_properComplexGaussian`.
-:
  `ProbabilityTheory.map_slice_properComplexGaussian`,
  `ProbabilityTheory.integral_slice_properComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_bilinear_properComplexGaussian`,
  `ProbabilityTheory.integral_shifted_star_dotProduct_four_of_ortho`,
  `ProbabilityTheory.integral_norm_sq_add_star_dotProduct_mul_of_ortho`.

## References

* Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi Wang, *Statistical CSI-based Design for Reconfigurable
  Intelligent Surface-aided Massive MIMO Systems with Direct Links*, arXiv:2012.07030 (2020)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Matrix TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

private lemma integral_re_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) : (∫ ω, (f ω).re ∂μ) = (∫ ω, f ω ∂μ).re :=
  Complex.reCLM.integral_comp_comm hf

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma norm_sq_add_complex (w₁ w₂ : ℂ) :
    ‖w₁ + w₂‖ ^ 2 = (‖w₁‖ ^ 2 + ‖w₂‖ ^ 2) + 2 * (star w₁ * w₂).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma star_dotProduct_apply {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star u ⬝ᵥ v = ∑ a : ι, star (u a) * v a := rfl

private lemma star_dotProduct_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [star_dotProduct_apply, star_sum, star_mul, star_star, mul_comm]

private lemma star_dotProduct_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ a : ι, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [star_dotProduct_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma star_dotProduct_neg_right {ι : Type*} [Fintype ι] (u z : ι → ℂ) :
    star u ⬝ᵥ (-z) = -(star u ⬝ᵥ z) := by
  simp only [star_dotProduct_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma star_dotProduct_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (u z : ι → ℂ) :
    star (c • u) ⬝ᵥ z = star c * (star u ⬝ᵥ z) := by
  simp only [star_dotProduct_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_dotProduct_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (u z : ι → ℂ) :
    star u ⬝ᵥ (c • z) = c * (star u ⬝ᵥ z) := by
  simp only [star_dotProduct_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-! ### 1. Shifted Linear Forms and Squared Norms -/

section ShiftedMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma sum_norm_sq_add (u v : ι → ℂ) :
    (∑ a : ι, ‖(u + v) a‖ ^ 2) =
      (∑ a : ι, ‖u a‖ ^ 2) + 2 * (star v ⬝ᵥ u).re + ∑ a : ι, ‖v a‖ ^ 2 := by
  have h : star (u + v) ⬝ᵥ (u + v) =
      ((∑ a : ι, ‖u a‖ ^ 2 : ℝ) : ℂ) + (star u ⬝ᵥ v + star v ⬝ᵥ u) +
        ((∑ a : ι, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      star_dotProduct_self, star_dotProduct_self]
    ring
  have hre := congrArg Complex.re h
  rw [star_dotProduct_self, Complex.ofReal_re] at hre
  have hcomm : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
    rw [← star_dotProduct_comm u v, Complex.star_def, Complex.conj_re]
  rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
    hcomm] at hre
  linarith

omit [DecidableEq ι] in
private lemma sum_norm_sq_real_smul (σ : ℝ) (z : ι → ℂ) :
    (∑ a : ι, ‖((σ : ℂ) • z) a‖ ^ 2) = σ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.mul_sum]

omit [DecidableEq ι] in
private lemma star_real_smul_dotProduct (σ : ℝ) (z μ₀ : ι → ℂ) :
    star ((σ : ℂ) • z) ⬝ᵥ μ₀ = (σ : ℂ) * (star z ⬝ᵥ μ₀) := by
  rw [star_dotProduct_smul_left, star_ofReal_eq]

/-- Shifted Euclidean squared-norm second moment
$\mathbb{E}[\sum_a \lVert \mu_{0,a} + \sigma z_a \rVert^2] =
\sum_a \lVert \mu_{0,a} \rVert^2 + \sigma^2 \lvert \iota \rvert$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_sum_norm_sq_add_real_smul_properComplexGaussian (μ₀ : ι → ℂ) (σ : ℝ) :
    ∫ z : ι → ℂ, ∑ a : ι, ‖(μ₀ + (σ : ℂ) • z) a‖ ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (∑ a : ι, ‖μ₀ a‖ ^ 2) + σ ^ 2 * (Fintype.card ι : ℝ) := by
  have hexp (z : ι → ℂ) : (∑ a : ι, ‖(μ₀ + (σ : ℂ) • z) a‖ ^ 2) =
      ((∑ a : ι, ‖μ₀ a‖ ^ 2) + σ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2) + 2 * σ * (star z ⬝ᵥ μ₀).re := by
    rw [sum_norm_sq_add, sum_norm_sq_real_smul, star_real_smul_dotProduct, Complex.re_ofReal_mul]
    ring
  simp_rw [hexp]
  have hz := hasAllLp_sum_norm_sq_properComplexGaussian (0 : ι → ℂ) 1
  have h1 := (hasAllLp_const (∑ a : ι, ‖μ₀ a‖ ^ 2)).add ((hasAllLp_const (σ ^ 2)).mul hz)
  have hre_dot : HasAllLp (fun z : ι → ℂ ↦ (star z ⬝ᵥ μ₀).re)
      (properComplexGaussianMeasure (0 : ι → ℂ) 1) := by
    have hrew : (fun z : ι → ℂ ↦ (star z ⬝ᵥ μ₀).re) = fun z ↦ (star μ₀ ⬝ᵥ z).re := by
      ext z; rw [← star_dotProduct_comm, Complex.star_def, Complex.conj_re]
    rw [hrew]; exact (hasAllLp_star_dotProduct_properComplexGaussian 0 μ₀ 1).re
  have h2 := (hasAllLp_const (2 * σ)).mul hre_dot
  rw [integral_add h1.integrable h2.integrable,
    integral_add (hasAllLp_const _).integrable ((hasAllLp_const _).mul hz).integrable,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sum_norm_sq_properComplexGaussian,
    integral_eq_zero_of_neg_properComplexGaussian 1
      (f := fun z : ι → ℂ ↦ 2 * σ * (star z ⬝ᵥ μ₀).re) (fun z ↦ by
        rw [star_neg, neg_dotProduct, Complex.neg_re, mul_neg]),
    add_zero]

/-- Shifted Euclidean squared-norm fourth moment
$\mathbb{E}[(\sum_a \lVert \mu_{0,a} + \sigma z_a \rVert^2)^2]$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_sum_norm_sq_add_real_smul_sq_properComplexGaussian (μ₀ : ι → ℂ) (σ : ℝ) :
    ∫ z : ι → ℂ, (∑ a : ι, ‖(μ₀ + (σ : ℂ) • z) a‖ ^ 2) ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (∑ a : ι, ‖μ₀ a‖ ^ 2) ^ 2 +
        2 * ((Fintype.card ι : ℝ) + 1) * σ ^ 2 * ∑ a : ι, ‖μ₀ a‖ ^ 2 +
        ((Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ)) * σ ^ 4 := by
  let B : ℝ := ∑ a : ι, ‖μ₀ a‖ ^ 2
  let evenPart (z : ι → ℂ) : ℝ :=
    B ^ 2 + 4 * σ ^ 2 * (star μ₀ ⬝ᵥ z).re ^ 2 +
      σ ^ 4 * (∑ a : ι, ‖z a‖ ^ 2) ^ 2 + 2 * B * σ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2
  let oddPart (z : ι → ℂ) : ℝ := 4 * (B + σ ^ 2 * ∑ a : ι, ‖z a‖ ^ 2) * σ * (star μ₀ ⬝ᵥ z).re
  have hexp (z : ι → ℂ) : (∑ a : ι, ‖(μ₀ + (σ : ℂ) • z) a‖ ^ 2) ^ 2 = evenPart z + oddPart z := by
    rw [sum_norm_sq_add, sum_norm_sq_real_smul, star_real_smul_dotProduct, Complex.re_ofReal_mul,
      show (star z ⬝ᵥ μ₀).re = (star μ₀ ⬝ᵥ z).re by
        rw [← star_dotProduct_comm, Complex.star_def, Complex.conj_re]]
    dsimp only [evenPart, oddPart, B]; ring
  simp_rw [hexp]
  have hz := hasAllLp_sum_norm_sq_properComplexGaussian (0 : ι → ℂ) 1
  have hr := (hasAllLp_star_dotProduct_properComplexGaussian 0 μ₀ 1).re
  have hA : HasAllLp (fun _ : ι → ℂ ↦ B ^ 2) (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    hasAllLp_const _
  have hB := (hasAllLp_const (4 * σ ^ 2)).mul (hr.pow 2)
  have hC := (hasAllLp_const (σ ^ 4)).mul (hz.pow 2)
  have hD := (hasAllLp_const (2 * B * σ ^ 2)).mul hz
  have hEven : HasAllLp evenPart (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    ((hA.add hB).add hC).add hD
  have hOdd : HasAllLp oddPart (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    (((hasAllLp_const 4).mul ((hasAllLp_const B).add
      ((hasAllLp_const (σ ^ 2)).mul hz))).mul (hasAllLp_const σ)).mul hr
  rw [integral_add hEven.integrable hOdd.integrable,
    integral_eq_zero_of_neg_properComplexGaussian 1 (f := oddPart) (fun z ↦ by
      dsimp only [oddPart]
      rw [show (∑ a : ι, ‖(-z) a‖ ^ 2) = ∑ a : ι, ‖z a‖ ^ 2 by simp,
        star_dotProduct_neg_right, Complex.neg_re]; ring),
    add_zero]
  dsimp only [evenPart]
  rw [integral_add ((hA.add hB).add hC).integrable hD.integrable,
    integral_add (hA.add hB).integrable hC.integrable,
    integral_add hA.integrable hB.integrable,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    show ∫ z : ι → ℂ, (star μ₀ ⬝ᵥ z).re ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
        (1 / 2 : ℝ) * ∑ a : ι, ‖μ₀ a‖ ^ 2 by
      simpa only [sq, star_dotProduct_self, Complex.ofReal_re] using
        integral_re_star_dotProduct_mul_re_properComplexGaussian μ₀ μ₀,
    integral_const_mul, integral_sum_norm_sq_sq_properComplexGaussian,
    integral_const_mul, integral_sum_norm_sq_properComplexGaussian]
  dsimp only [B]; ring

/-- Shifted linear-form second moment
$\mathbb{E}[\lvert c + a^H z \rvert^2] = \lvert c \rvert^2 + \sum_i \lVert a_i \rVert^2$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_sq_shifted_star_dotProduct_properComplexGaussian (c : ℂ) (a : ι → ℂ) :
    ∫ z : ι → ℂ, ‖c + star a ⬝ᵥ z‖ ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ‖c‖ ^ 2 + ∑ i : ι, ‖a i‖ ^ 2 := by
  have hexp (z : ι → ℂ) : ‖c + star a ⬝ᵥ z‖ ^ 2 =
      (‖c‖ ^ 2 + ‖star a ⬝ᵥ z‖ ^ 2) + 2 * (star (c • a) ⬝ᵥ z).re := by
    rw [norm_sq_add_complex, star_dotProduct_smul_left]
  simp_rw [hexp]
  have haz2 := (hasAllLp_star_dotProduct_properComplexGaussian 0 a 1).norm.pow 2
  have hcaz := (hasAllLp_star_dotProduct_properComplexGaussian 0 (c • a) 1).re
  rw [integral_add ((hasAllLp_const (‖c‖ ^ 2)).add haz2).integrable
      ((hasAllLp_const 2).mul hcaz).integrable,
    integral_add (hasAllLp_const _).integrable haz2.integrable,
    integral_const, probReal_univ, one_smul, integral_norm_sq_star_dotProduct_properComplexGaussian,
    integral_eq_zero_of_neg_properComplexGaussian 1
      (f := fun z : ι → ℂ ↦ 2 * (star (c • a) ⬝ᵥ z).re)
      (fun z ↦ by rw [star_dotProduct_neg_right, Complex.neg_re, mul_neg]),
    add_zero]

/-- Shifted linear-form fourth moment
$\mathbb{E}[\lvert c + a^H z \rvert^4] =
\lvert c \rvert^4 + 4\lvert c \rvert^2 \sum_i \lVert a_i \rVert^2 +
2(\sum_i \lVert a_i \rVert^2)^2$ under $z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_pow_four_shifted_star_dotProduct_properComplexGaussian (c : ℂ) (a : ι → ℂ) :
    ∫ z : ι → ℂ, ‖c + star a ⬝ᵥ z‖ ^ 4 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ‖c‖ ^ 4 + 4 * ‖c‖ ^ 2 * (∑ i : ι, ‖a i‖ ^ 2) + 2 * (∑ i : ι, ‖a i‖ ^ 2) ^ 2 := by
  let evenPart (z : ι → ℂ) : ℝ :=
    ‖c‖ ^ 4 + 4 * (star (c • a) ⬝ᵥ z).re ^ 2 + ‖star a ⬝ᵥ z‖ ^ 4 +
      2 * ‖c‖ ^ 2 * ‖star a ⬝ᵥ z‖ ^ 2
  let oddPart (z : ι → ℂ) : ℝ :=
    4 * (‖c‖ ^ 2 + ‖star a ⬝ᵥ z‖ ^ 2) * (star (c • a) ⬝ᵥ z).re
  have hexp (z : ι → ℂ) : ‖c + star a ⬝ᵥ z‖ ^ 4 = evenPart z + oddPart z := by
    have hnorm : ‖c + star a ⬝ᵥ z‖ ^ 2 =
        ‖c‖ ^ 2 + 2 * (star (c • a) ⬝ᵥ z).re + ‖star a ⬝ᵥ z‖ ^ 2 := by
      rw [norm_sq_add_complex, star_dotProduct_smul_left]; ring
    rw [show ‖c + star a ⬝ᵥ z‖ ^ 4 = (‖c + star a ⬝ᵥ z‖ ^ 2) ^ 2 by ring, hnorm]
    dsimp only [evenPart, oddPart]; ring
  simp_rw [hexp]
  have haz2 := (hasAllLp_star_dotProduct_properComplexGaussian 0 a 1).norm.pow 2
  have haz4 := (hasAllLp_star_dotProduct_properComplexGaussian 0 a 1).norm.pow 4
  have hcaz := (hasAllLp_star_dotProduct_properComplexGaussian 0 (c • a) 1).re
  have hA : HasAllLp (fun _ : ι → ℂ ↦ ‖c‖ ^ 4) (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    hasAllLp_const _
  have hB := (hasAllLp_const 4).mul (hcaz.pow 2)
  have hD := (hasAllLp_const (2 * ‖c‖ ^ 2)).mul haz2
  have hEven : HasAllLp evenPart (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    ((hA.add hB).add haz4).add hD
  have hOdd : HasAllLp oddPart (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    ((hasAllLp_const 4).mul ((hasAllLp_const (‖c‖ ^ 2)).add haz2)).mul hcaz
  rw [integral_add hEven.integrable hOdd.integrable,
    integral_eq_zero_of_neg_properComplexGaussian 1 (f := oddPart) (fun z ↦ by
      dsimp only [oddPart]
      rw [star_dotProduct_neg_right, star_dotProduct_neg_right, norm_neg, Complex.neg_re]; ring),
    add_zero]
  dsimp only [evenPart]
  rw [integral_add ((hA.add hB).add haz4).integrable hD.integrable,
    integral_add (hA.add hB).integrable haz4.integrable,
    integral_add hA.integrable hB.integrable,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    show ∫ z : ι → ℂ, (star (c • a) ⬝ᵥ z).re ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
        (1 / 2 : ℝ) * ∑ i : ι, ‖(c • a) i‖ ^ 2 by
      simpa only [sq, star_dotProduct_self, Complex.ofReal_re] using
        integral_re_star_dotProduct_mul_re_properComplexGaussian (c • a) (c • a),
    integral_norm_pow_four_star_dotProduct_properComplexGaussian,
    integral_const_mul, integral_norm_sq_star_dotProduct_properComplexGaussian]
  have hca : (∑ i : ι, ‖(c • a) i‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : ι, ‖a i‖ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hca]; ring

/-- Mixed shifted quartic moment
$\mathbb{E}[\lvert a^H (b + z) \rvert^2 \sum_i \lVert (b + z)_i \rVert^2]$ under
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_sq_shifted_star_dotProduct_mul_sum_properComplexGaussian
    (a b : ι → ℂ) :
    ∫ z : ι → ℂ, ‖star a ⬝ᵥ (b + z)‖ ^ 2 * ∑ i : ι, ‖(b + z) i‖ ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ‖star a ⬝ᵥ b‖ ^ 2 * ((∑ i : ι, ‖b i‖ ^ 2) + (Fintype.card ι : ℝ) + 2) +
        (∑ i : ι, ‖a i‖ ^ 2) * ((∑ i : ι, ‖b i‖ ^ 2) + (Fintype.card ι : ℝ) + 1) := by
  let f : ℂ := star a ⬝ᵥ b
  let B : ℝ := ∑ i : ι, ‖b i‖ ^ 2
  let evenPart (z : ι → ℂ) : ℝ :=
    (‖f‖ ^ 2 * B + ‖f‖ ^ 2 * ∑ i : ι, ‖z i‖ ^ 2) +
      (4 * ((star (f • a) ⬝ᵥ z).re * (star b ⬝ᵥ z).re) + B * ‖star a ⬝ᵥ z‖ ^ 2) +
      ‖star a ⬝ᵥ z‖ ^ 2 * ∑ i : ι, ‖z i‖ ^ 2
  let oddPart (z : ι → ℂ) : ℝ :=
    2 * (‖f‖ ^ 2 + ‖star a ⬝ᵥ z‖ ^ 2) * (star b ⬝ᵥ z).re +
      2 * (B + ∑ i : ι, ‖z i‖ ^ 2) * (star (f • a) ⬝ᵥ z).re
  have h1 (z : ι → ℂ) : ‖star a ⬝ᵥ (b + z)‖ ^ 2 =
      ‖f‖ ^ 2 + 2 * (star (f • a) ⬝ᵥ z).re + ‖star a ⬝ᵥ z‖ ^ 2 := by
    rw [dotProduct_add, norm_sq_add_complex, star_dotProduct_smul_left]; dsimp only [f]; ring
  have h2 (z : ι → ℂ) : (∑ i : ι, ‖(b + z) i‖ ^ 2) =
      B + 2 * (star b ⬝ᵥ z).re + ∑ i : ι, ‖z i‖ ^ 2 := by
    rw [sum_norm_sq_add, show (star z ⬝ᵥ b).re = (star b ⬝ᵥ z).re by
      rw [← star_dotProduct_comm, Complex.star_def, Complex.conj_re]]
  have hexp (z : ι → ℂ) :
      ‖star a ⬝ᵥ (b + z)‖ ^ 2 * ∑ i : ι, ‖(b + z) i‖ ^ 2 = evenPart z + oddPart z := by
    rw [h1 z, h2 z]; dsimp only [evenPart, oddPart]; ring
  simp_rw [hexp]
  have hz := hasAllLp_sum_norm_sq_properComplexGaussian (0 : ι → ℂ) 1
  have haz := (hasAllLp_star_dotProduct_properComplexGaussian 0 a 1).norm.pow 2
  have hfaz := (hasAllLp_star_dotProduct_properComplexGaussian 0 (f • a) 1).re
  have hbz := (hasAllLp_star_dotProduct_properComplexGaussian 0 b 1).re
  have hE1 := (hasAllLp_const (‖f‖ ^ 2 * B)).add ((hasAllLp_const (‖f‖ ^ 2)).mul hz)
  have hE2 := ((hasAllLp_const 4).mul (hfaz.mul hbz)).add ((hasAllLp_const B).mul haz)
  have hE3 := haz.mul hz
  have hEven : HasAllLp evenPart (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    (hE1.add hE2).add hE3
  have hOdd : HasAllLp oddPart (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    (((hasAllLp_const 2).mul ((hasAllLp_const (‖f‖ ^ 2)).add haz)).mul hbz).add
      (((hasAllLp_const 2).mul ((hasAllLp_const B).add hz)).mul hfaz)
  rw [integral_add hEven.integrable hOdd.integrable,
    integral_eq_zero_of_neg_properComplexGaussian 1 (f := oddPart) (fun z ↦ by
      dsimp only [oddPart]
      rw [star_dotProduct_neg_right, star_dotProduct_neg_right, star_dotProduct_neg_right,
        norm_neg, Complex.neg_re, Complex.neg_re, show ∑ i : ι, ‖(-z) i‖ ^ 2 =
          ∑ i : ι, ‖z i‖ ^ 2 by simp]
      ring),
    add_zero]
  dsimp only [evenPart]
  rw [integral_add (hE1.add hE2).integrable hE3.integrable,
    integral_add hE1.integrable hE2.integrable,
    integral_add (hasAllLp_const _).integrable ((hasAllLp_const _).mul hz).integrable,
    integral_add ((hasAllLp_const 4).mul (hfaz.mul hbz)).integrable
      ((hasAllLp_const B).mul haz).integrable,
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sum_norm_sq_properComplexGaussian,
    integral_const_mul, integral_re_star_dotProduct_mul_re_properComplexGaussian,
    integral_const_mul, integral_norm_sq_star_dotProduct_properComplexGaussian,
    integral_norm_sq_star_dotProduct_mul_sum_norm_sq_properComplexGaussian]
  have hfab : (star (f • a) ⬝ᵥ b).re = ‖f‖ ^ 2 := by
    rw [star_dotProduct_smul_left]
    change (star f * f).re = ‖f‖ ^ 2
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hfab]; dsimp only [f, B]; ring

end ShiftedMoments

/-! ### 2. Coordinate-Slice Marginals, Bilinear Forms, and Orthogonal Factorization -/

section SliceMarginals

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Coordinate-slice marginal pushforward of $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{\iota_1 \times
\iota_2})$ onto the `k`-th slice is $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{\iota_2})$. -/
theorem map_slice_properComplexGaussian (k : ι₁) :
    (properComplexGaussianMeasure (0 : ι₁ × ι₂ → ℂ) 1).map
        (fun ω : ι₁ × ι₂ → ℂ ↦ fun m : ι₂ ↦ ω (k, m)) =
      properComplexGaussianMeasure (0 : ι₂ → ℂ) 1 := by
  have h := map_comp_properComplexGaussianMeasure
    (0 : ι₁ × ι₂ → ℂ) Matrix.PosSemidef.one (fun m : ι₂ ↦ (k, m))
  have h0 : ((0 : ι₁ × ι₂ → ℂ) ∘ fun m : ι₂ ↦ (k, m)) = 0 := rfl
  have hsub : (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ).submatrix
      (fun m : ι₂ ↦ (k, m)) (fun m : ι₂ ↦ (k, m)) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [h0, hsub] at h
  exact h

/-- Bochner integration of any measurable function of the `k`-th coordinate slice under
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_{\iota_1 \times \iota_2})$ reduces to integration under
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_{\iota_2})$. -/
theorem integral_slice_properComplexGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ι₁) {f : (ι₂ → ℂ) → E}
    (hf : AEStronglyMeasurable f (properComplexGaussianMeasure (0 : ι₂ → ℂ) 1)) :
    ∫ ω : ι₁ × ι₂ → ℂ, f (fun m ↦ ω (k, m)) ∂(properComplexGaussianMeasure (0 : ι₁ × ι₂ → ℂ) 1) =
      ∫ z : ι₂ → ℂ, f z ∂(properComplexGaussianMeasure (0 : ι₂ → ℂ) 1) := by
  have hmap := map_slice_properComplexGaussian (ι₁ := ι₁) (ι₂ := ι₂) k
  have hmeas : AEMeasurable (fun ω : ι₁ × ι₂ → ℂ ↦ fun m : ι₂ ↦ ω (k, m))
      (properComplexGaussianMeasure (0 : ι₁ × ι₂ → ℂ) 1) :=
    (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (k, m)).aemeasurable
  rw [← hmap]; exact (integral_map hmeas (hmap.symm ▸ hf)).symm

end SliceMarginals

section BilinearAndOrthogonal

/-- **Master Bilinear Complex Gaussian Fourth-Order Expectation Identity** on
$z \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$. -/
theorem integral_norm_sq_bilinear_properComplexGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : ℂ) (u₁ v₁ : ι → ℂ) (u₂ v₂ : κ → ι → ℂ) :
    ∫ z : ι → ℂ,
        ‖A + star u₁ ⬝ᵥ z + star (star v₁ ⬝ᵥ z) +
          ∑ m : κ, star (star (u₂ m) ⬝ᵥ z) * (star (v₂ m) ⬝ᵥ z)‖ ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ‖A‖ ^ 2 + 2 * (star A * ∑ m : κ, star (v₂ m) ⬝ᵥ u₂ m).re +
        (∑ a : ι, ‖u₁ a‖ ^ 2) + (∑ a : ι, ‖v₁ a‖ ^ 2) +
        ∑ m₁ : κ, ∑ m₂ : κ,
          ((star (u₂ m₁) ⬝ᵥ v₂ m₁) * (star (v₂ m₂) ⬝ᵥ u₂ m₂) +
            (star (u₂ m₁) ⬝ᵥ u₂ m₂) * (star (v₂ m₂) ⬝ᵥ v₂ m₁)).re := by
  let B₁ (z : ι → ℂ) : ℂ := star u₁ ⬝ᵥ z
  let B₂ (z : ι → ℂ) : ℂ := star (star v₁ ⬝ᵥ z)
  let C (z : ι → ℂ) : ℂ := ∑ m : κ, star (star (u₂ m) ⬝ᵥ z) * (star (v₂ m) ⬝ᵥ z)
  have hB₁ := hasAllLp_star_dotProduct_properComplexGaussian 0 u₁ 1
  have hB₂ := (hasAllLp_star_dotProduct_properComplexGaussian 0 v₁ 1).star
  have hC : HasAllLp C (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    hasAllLp_finset_sum Finset.univ fun m _ ↦
      (hasAllLp_star_dotProduct_properComplexGaussian 0 (u₂ m) 1).star.mul
        (hasAllLp_star_dotProduct_properComplexGaussian 0 (v₂ m) 1)
  have hAC := (hasAllLp_const A).add hC
  have hB := hB₁.add hB₂
  have hsplit (z : ι → ℂ) : ‖A + B₁ z + B₂ z + C z‖ ^ 2 =
      (‖A + C z‖ ^ 2 + ‖B₁ z + B₂ z‖ ^ 2) + 2 * (star (A + C z) * (B₁ z + B₂ z)).re := by
    rw [show A + B₁ z + B₂ z + C z = (A + C z) + (B₁ z + B₂ z) by ring, norm_sq_add_complex]
  change ∫ z : ι → ℂ, ‖A + B₁ z + B₂ z + C z‖ ^ 2
      ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) = _
  simp_rw [hsplit]
  have hCn (z : ι → ℂ) : C (-z) = C z := by
    simp only [C, star_dotProduct_neg_right, star_neg, neg_mul_neg]
  rw [integral_add ((hAC.norm.pow 2).add (hB.norm.pow 2)).integrable
      ((hasAllLp_const 2).mul (hAC.star.mul hB).re).integrable,
    integral_eq_zero_of_neg_properComplexGaussian 1
      (f := fun z ↦ 2 * (star (A + C z) * (B₁ z + B₂ z)).re) (fun z ↦ by
        simp only [B₁, B₂, hCn, star_dotProduct_neg_right, star_neg, ← neg_add, mul_neg,
          Complex.neg_re]),
    add_zero, integral_add (hAC.norm.pow 2).integrable (hB.norm.pow 2).integrable]
  have hBexp : ∫ z, ‖B₁ z + B₂ z‖ ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (∑ a : ι, ‖u₁ a‖ ^ 2) + ∑ a : ι, ‖v₁ a‖ ^ 2 := by
    have hBsplit (z : ι → ℂ) : ‖B₁ z + B₂ z‖ ^ 2 =
        (‖star u₁ ⬝ᵥ z‖ ^ 2 + ‖star v₁ ⬝ᵥ z‖ ^ 2) + 2 * (star (B₁ z) * B₂ z).re := by
      rw [norm_sq_add_complex, norm_star]
    simp_rw [hBsplit]
    rw [integral_add ((hB₁.norm.pow 2).add
        ((hasAllLp_star_dotProduct_properComplexGaussian 0 v₁ 1).norm.pow 2)).integrable
        ((hasAllLp_const 2).mul (hB₁.star.mul hB₂).re).integrable,
      integral_add (hB₁.norm.pow 2).integrable
        ((hasAllLp_star_dotProduct_properComplexGaussian 0 v₁ 1).norm.pow 2).integrable,
      integral_norm_sq_star_dotProduct_properComplexGaussian,
      integral_norm_sq_star_dotProduct_properComplexGaussian,
      integral_eq_zero_of_smul_neg_properComplexGaussian 1 (u := Complex.I) Complex.norm_I
        (f := fun z ↦ 2 * (star (B₁ z) * B₂ z).re) (fun z ↦ by
          dsimp only [B₁, B₂]
          rw [star_dotProduct_smul_right, star_dotProduct_smul_right, star_mul, star_mul,
            show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]]
          have hprod : (star (star u₁ ⬝ᵥ z) * -Complex.I) * (star (star v₁ ⬝ᵥ z) * -Complex.I) =
              -(star (star u₁ ⬝ᵥ z) * star (star v₁ ⬝ᵥ z)) := by
            calc (star (star u₁ ⬝ᵥ z) * -Complex.I) * (star (star v₁ ⬝ᵥ z) * -Complex.I)
                = (Complex.I * Complex.I) *
                    (star (star u₁ ⬝ᵥ z) * star (star v₁ ⬝ᵥ z)) := by ring
              _ = -(star (star u₁ ⬝ᵥ z) * star (star v₁ ⬝ᵥ z)) := by
                rw [Complex.I_mul_I, neg_one_mul]
          rw [hprod, Complex.neg_re, mul_neg]), add_zero]
  have hACexp : ∫ z, ‖A + C z‖ ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ‖A‖ ^ 2 + 2 * (star A * ∑ m : κ, star (v₂ m) ⬝ᵥ u₂ m).re +
        ∑ m₁ : κ, ∑ m₂ : κ,
          ((star (u₂ m₁) ⬝ᵥ v₂ m₁) * (star (v₂ m₂) ⬝ᵥ u₂ m₂) +
            (star (u₂ m₁) ⬝ᵥ u₂ m₂) * (star (v₂ m₂) ⬝ᵥ v₂ m₁)).re := by
    have hACsplit (z : ι → ℂ) : ‖A + C z‖ ^ 2 =
        (‖A‖ ^ 2 + 2 * (star A * C z).re) + ‖C z‖ ^ 2 := by rw [norm_sq_add_complex]; ring
    simp_rw [hACsplit]
    have hA1 : HasAllLp (fun _ : ι → ℂ ↦ ‖A‖ ^ 2) (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
      hasAllLp_const _
    have hA2 := (hasAllLp_const 2).mul ((hasAllLp_const (star A)).mul hC).re
    rw [integral_add (hA1.add hA2).integrable (hC.norm.pow 2).integrable,
      integral_add hA1.integrable hA2.integrable, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_re_eq ((hasAllLp_const (star A)).mul hC).integrable,
      integral_const_mul]
    have hCint : ∫ z, C z ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
        ∑ m : κ, star (v₂ m) ⬝ᵥ u₂ m := by
      dsimp only [C]
      rw [integral_finsetSum _ fun m _ ↦
        ((hasAllLp_star_dotProduct_properComplexGaussian 0 (u₂ m) 1).star.mul
          (hasAllLp_star_dotProduct_properComplexGaussian 0 (v₂ m) 1)).integrable]
      simp_rw [integral_star_dotProduct_mul_dotProduct]
    have hCsq : ∫ z, ‖C z‖ ^ 2 ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
        ∑ m₁ : κ, ∑ m₂ : κ,
          ((star (u₂ m₁) ⬝ᵥ v₂ m₁) * (star (v₂ m₂) ⬝ᵥ u₂ m₂) +
            (star (u₂ m₁) ⬝ᵥ u₂ m₂) * (star (v₂ m₂) ⬝ᵥ v₂ m₁)).re := by
      have hCre : (fun z : ι → ℂ ↦ ‖C z‖ ^ 2) = fun z ↦ ∑ m₁ : κ, ∑ m₂ : κ,
          ((star (star (v₂ m₁) ⬝ᵥ z) * (star (u₂ m₁) ⬝ᵥ z)) *
            (star (star (u₂ m₂) ⬝ᵥ z) * (star (v₂ m₂) ⬝ᵥ z))).re := by
        ext z
        rw [show ‖C z‖ ^ 2 = (star (C z) * C z).re by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]]
        dsimp only [C]; rw [star_sum, Finset.sum_mul]
        simp only [star_mul, star_star, Finset.mul_sum, Complex.re_sum]
      have hterm (m₁ m₂ : κ) : HasAllLp (fun z : ι → ℂ ↦
          ((star (star (v₂ m₁) ⬝ᵥ z) * (star (u₂ m₁) ⬝ᵥ z)) *
            (star (star (u₂ m₂) ⬝ᵥ z) * (star (v₂ m₂) ⬝ᵥ z))))
          (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
        ((hasAllLp_star_dotProduct_properComplexGaussian 0 (v₂ m₁) 1).star.mul
          (hasAllLp_star_dotProduct_properComplexGaussian 0 (u₂ m₁) 1)).mul
          ((hasAllLp_star_dotProduct_properComplexGaussian 0 (u₂ m₂) 1).star.mul
            (hasAllLp_star_dotProduct_properComplexGaussian 0 (v₂ m₂) 1))
      rw [hCre, integral_finsetSum _ fun m₁ _ ↦
        (hasAllLp_finset_sum _ fun m₂ _ ↦ (hterm m₁ m₂).re).integrable]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [integral_finsetSum _ fun m₂ _ ↦ (hterm m₁ m₂).re.integrable]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [integral_re_eq (hterm m₁ m₂).integrable, integral_four_star_dotProduct]
    rw [hCint, hCsq]
  rw [hACexp, hBexp]; ring

/-- **Orthogonal-Slice Shifted Sesquilinear Fourth-Moment Factorization**. -/
theorem integral_shifted_star_dotProduct_four_of_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ c₃ c₄ : ℂ) (u₁ v₁ u₂ v₂ : ι → ℂ)
    (hv₁u₂ : star v₁ ⬝ᵥ u₂ = 0) (hv₂u₁ : star v₂ ⬝ᵥ u₁ = 0) :
    ∫ z : ι → ℂ,
        (star (c₁ + star u₁ ⬝ᵥ z) * (c₂ + star v₁ ⬝ᵥ z)) *
          (star (c₃ + star u₂ ⬝ᵥ z) * (c₄ + star v₂ ⬝ᵥ z))
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (star c₁ * c₂ + star v₁ ⬝ᵥ u₁) * (star c₃ * c₄ + star v₂ ⬝ᵥ u₂) := by
  let E₀ (z : ι → ℂ) : ℂ :=
    (star c₁ * c₂ * star c₃ * c₄ +
      star c₃ * c₄ * (star (star u₁ ⬝ᵥ z) * (star v₁ ⬝ᵥ z)) +
      star c₁ * c₂ * (star (star u₂ ⬝ᵥ z) * (star v₂ ⬝ᵥ z)) +
      star c₁ * c₄ * (star (star u₂ ⬝ᵥ z) * (star v₁ ⬝ᵥ z)) +
      c₂ * star c₃ * (star (star u₁ ⬝ᵥ z) * (star v₂ ⬝ᵥ z))) +
    (star (star u₁ ⬝ᵥ z) * (star v₁ ⬝ᵥ z)) * (star (star u₂ ⬝ᵥ z) * (star v₂ ⬝ᵥ z))
  let Erot (z : ι → ℂ) : ℂ :=
    star c₁ * star c₃ * ((star v₁ ⬝ᵥ z) * (star v₂ ⬝ᵥ z)) +
      c₂ * c₄ * star ((star u₁ ⬝ᵥ z) * (star u₂ ⬝ᵥ z))
  let Eodd (z : ι → ℂ) : ℂ :=
    (star c₁ * c₂ * star c₃ + star c₃ * (star (star u₁ ⬝ᵥ z) * (star v₁ ⬝ᵥ z))) *
        (star v₂ ⬝ᵥ z) +
      (star c₁ * c₂ * c₄ + c₄ * (star (star u₁ ⬝ᵥ z) * (star v₁ ⬝ᵥ z))) *
        star (star u₂ ⬝ᵥ z) +
      (star c₃ * c₄ * star c₁ + star c₁ * (star (star u₂ ⬝ᵥ z) * (star v₂ ⬝ᵥ z))) *
        (star v₁ ⬝ᵥ z) +
      (star c₃ * c₄ * c₂ + c₂ * (star (star u₂ ⬝ᵥ z) * (star v₂ ⬝ᵥ z))) *
        star (star u₁ ⬝ᵥ z)
  have hexp (z : ι → ℂ) :
      (star (c₁ + star u₁ ⬝ᵥ z) * (c₂ + star v₁ ⬝ᵥ z)) *
        (star (c₃ + star u₂ ⬝ᵥ z) * (c₄ + star v₂ ⬝ᵥ z)) = (E₀ z + Erot z) + Eodd z := by
    dsimp only [E₀, Erot, Eodd]; simp only [star_add, star_mul]; ring
  simp_rw [hexp]
  have hu₁ := hasAllLp_star_dotProduct_properComplexGaussian 0 u₁ 1
  have hv₁ := hasAllLp_star_dotProduct_properComplexGaussian 0 v₁ 1
  have hu₂ := hasAllLp_star_dotProduct_properComplexGaussian 0 u₂ 1
  have hv₂ := hasAllLp_star_dotProduct_properComplexGaussian 0 v₂ 1
  have h11 := hu₁.star.mul hv₁
  have h22 := hu₂.star.mul hv₂
  have hE0_a : HasAllLp (fun _ : ι → ℂ ↦ star c₁ * c₂ * star c₃ * c₄)
      (properComplexGaussianMeasure (0 : ι → ℂ) 1) := hasAllLp_const _
  have hE0_b := (hasAllLp_const (star c₃ * c₄)).mul h11
  have hE0_c := (hasAllLp_const (star c₁ * c₂)).mul h22
  have hE0_d := (hasAllLp_const (star c₁ * c₄)).mul (hu₂.star.mul hv₁)
  have hE0_e := (hasAllLp_const (c₂ * star c₃)).mul (hu₁.star.mul hv₂)
  have hE0_f := h11.mul h22
  have hE0 : HasAllLp E₀ (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    ((((hE0_a.add hE0_b).add hE0_c).add hE0_d).add hE0_e).add hE0_f
  have hErot : HasAllLp Erot (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    ((hasAllLp_const _).mul (hv₁.mul hv₂)).add
      ((hasAllLp_const _).mul (hu₁.mul hu₂).star)
  have hEodd : HasAllLp Eodd (properComplexGaussianMeasure (0 : ι → ℂ) 1) :=
    (((((hasAllLp_const _).add ((hasAllLp_const _).mul h11)).mul hv₂).add
      (((hasAllLp_const _).add ((hasAllLp_const _).mul h11)).mul hu₂.star)).add
      (((hasAllLp_const _).add ((hasAllLp_const _).mul h22)).mul hv₁)).add
      (((hasAllLp_const _).add ((hasAllLp_const _).mul h22)).mul hu₁.star)
  rw [integral_add (hE0.add hErot).integrable hEodd.integrable,
    integral_eq_zero_of_neg_properComplexGaussian 1 (f := Eodd) (fun z ↦ by
      dsimp only [Eodd]; simp only [star_dotProduct_neg_right, star_neg, neg_mul_neg]; ring),
    add_zero, integral_add hE0.integrable hErot.integrable,
    integral_eq_zero_of_smul_neg_properComplexGaussian 1 (u := Complex.I) Complex.norm_I
      (f := Erot) (fun z ↦ by
        dsimp only [Erot]
        simp only [star_dotProduct_smul_right]
        have h1 : (Complex.I * (star v₁ ⬝ᵥ z)) * (Complex.I * (star v₂ ⬝ᵥ z)) =
            -((star v₁ ⬝ᵥ z) * (star v₂ ⬝ᵥ z)) := by
          calc (Complex.I * (star v₁ ⬝ᵥ z)) * (Complex.I * (star v₂ ⬝ᵥ z))
              = (Complex.I * Complex.I) * ((star v₁ ⬝ᵥ z) * (star v₂ ⬝ᵥ z)) := by ring
            _ = -((star v₁ ⬝ᵥ z) * (star v₂ ⬝ᵥ z)) := by rw [Complex.I_mul_I, neg_one_mul]
        have h2 : (Complex.I * (star u₁ ⬝ᵥ z)) * (Complex.I * (star u₂ ⬝ᵥ z)) =
            -((star u₁ ⬝ᵥ z) * (star u₂ ⬝ᵥ z)) := by
          calc (Complex.I * (star u₁ ⬝ᵥ z)) * (Complex.I * (star u₂ ⬝ᵥ z))
              = (Complex.I * Complex.I) * ((star u₁ ⬝ᵥ z) * (star u₂ ⬝ᵥ z)) := by ring
            _ = -((star u₁ ⬝ᵥ z) * (star u₂ ⬝ᵥ z)) := by rw [Complex.I_mul_I, neg_one_mul]
        rw [h1, h2, star_neg]; ring),
    add_zero]
  dsimp only [E₀]
  rw [integral_add ((((hE0_a.add hE0_b).add hE0_c).add hE0_d).add hE0_e).integrable
      hE0_f.integrable,
    integral_add (((hE0_a.add hE0_b).add hE0_c).add hE0_d).integrable hE0_e.integrable,
    integral_add ((hE0_a.add hE0_b).add hE0_c).integrable hE0_d.integrable,
    integral_add (hE0_a.add hE0_b).integrable hE0_c.integrable,
    integral_add hE0_a.integrable hE0_b.integrable,
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_star_dotProduct_mul_dotProduct,
    integral_const_mul, integral_star_dotProduct_mul_dotProduct,
    integral_const_mul, integral_star_dotProduct_mul_dotProduct,
    integral_const_mul, integral_star_dotProduct_mul_dotProduct,
    integral_four_star_dotProduct, hv₁u₂, hv₂u₁]
  ring

/-- Orthogonal-slice shifted squared-norm product factorization: when $u_1^H u_2 = 0$,
$\mathbb{E}[\lvert c_1 + u_1^H z \rvert^2 \lvert c_2 + u_2^H z \rvert^2]$ factors as
$(\lvert c_1 \rvert^2 + \sum_a \lVert u_{1,a} \rVert^2)
(\lvert c_2 \rvert^2 + \sum_a \lVert u_{2,a} \rVert^2)$. -/
theorem integral_norm_sq_add_star_dotProduct_mul_of_ortho {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ : ℂ) (u₁ u₂ : ι → ℂ) (hu : star u₁ ⬝ᵥ u₂ = 0) :
    ∫ z : ι → ℂ, ‖c₁ + star u₁ ⬝ᵥ z‖ ^ 2 * ‖c₂ + star u₂ ⬝ᵥ z‖ ^ 2
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      (‖c₁‖ ^ 2 + ∑ a : ι, ‖u₁ a‖ ^ 2) * (‖c₂‖ ^ 2 + ∑ a : ι, ‖u₂ a‖ ^ 2) := by
  have hu' : star u₂ ⬝ᵥ u₁ = 0 := by rw [← star_dotProduct_comm, hu, star_zero]
  have hre : (fun z : ι → ℂ ↦ ‖c₁ + star u₁ ⬝ᵥ z‖ ^ 2 * ‖c₂ + star u₂ ⬝ᵥ z‖ ^ 2) =
      fun z ↦ ((star (c₁ + star u₁ ⬝ᵥ z) * (c₁ + star u₁ ⬝ᵥ z)) *
        (star (c₂ + star u₂ ⬝ᵥ z) * (c₂ + star u₂ ⬝ᵥ z))).re := by
    ext z
    rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 := (hasAllLp_const c₁).add (hasAllLp_star_dotProduct_properComplexGaussian 0 u₁ 1)
  have h2 := (hasAllLp_const c₂).add (hasAllLp_star_dotProduct_properComplexGaussian 0 u₂ 1)
  rw [hre, integral_re_eq ((h1.star.mul h1).mul (h2.star.mul h2)).integrable,
    integral_shifted_star_dotProduct_four_of_ortho c₁ c₁ c₂ c₂ u₁ u₁ u₂ u₂ hu hu',
    star_dotProduct_self, star_dotProduct_self,
    Complex.star_def, Complex.conj_mul', Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end BilinearAndOrthogonal

end ProbabilityTheory
