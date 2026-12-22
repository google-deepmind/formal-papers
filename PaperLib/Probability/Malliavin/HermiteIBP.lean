module

public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Iterated Univariate and Multivariate Gaussian–Hermite Integration by Parts

This module develops exponential-growth integrability under univariate and finite-product standard
Gaussian measures, iterated one-dimensional Gaussian–Hermite integration by parts against the
probabilists' Hermite polynomials `Polynomial.hermite`, iterated coordinate partial derivatives
with Schwarz symmetry and multi-index indexing, multivariate Gaussian–Hermite integration by parts,
the resulting explicit formula for `TauCeti.gaussianHermitePiBasis` coefficients, and positive and
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.integrable_exp_mul_abs_gaussianReal`,
  `ProbabilityTheory.integrable_pow_mul_exp_mul_abs_gaussianReal`,
  `ProbabilityTheory.integrable_poly_mul_exp_mul_abs_gaussianReal`,
  `ProbabilityTheory.integrable_exp_mul_sum_abs_pi_gaussianReal`,
  `ProbabilityTheory.integrable_exp_mul_euclideanNorm_pi_gaussianReal`,
  `ProbabilityTheory.memLp_two_pi_gaussianReal_of_exp_sum_abs`,
  `ProbabilityTheory.memLp_two_pi_gaussianReal_of_exp_euclideanNorm`: exponential-growth
  integrability and $L^2(\gamma^\iota)$ membership under 1D and multivariate standard Gaussian
  measures.
- `ProbabilityTheory.integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal`: one-dimensional
  iterated Gaussian–Hermite integration by parts
  $\int H_k(x) f(x)\,d\gamma(x) = \int f^{(k)}(x)\,d\gamma(x)$ for $f \in C^k(\mathbb{R})$ with
  exponential-growth derivatives.
- `ProbabilityTheory.listCoordPartial`, `ProbabilityTheory.coordPartial_comm`,
  `ProbabilityTheory.listCoordPartial_perm`, `ProbabilityTheory.listCoordPartial_eq_iteratedFDeriv`,
  `ProbabilityTheory.multiIndexList`, `ProbabilityTheory.multiCoordPartial`,
  `ProbabilityTheory.multiCoordPartial_eq_listCoordPartial`,
  `ProbabilityTheory.multiCoordPartial_update_succ`,
  `ProbabilityTheory.multiCoordPartial_eq_iteratedFDeriv`: iterated coordinate partial derivatives,
  Schwarz symmetry, permutation invariance, and multi-index partial derivative operators.
- `ProbabilityTheory.hermiteProd`,
  `ProbabilityTheory.hermitePiFun_eq_hermiteProd_div_sqrt_factorial`,
  `ProbabilityTheory.integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal_sum`,
  `ProbabilityTheory.integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_toLp_eq_integral_multiCoordPartial`: multivariate
  probabilists' Hermite products, multivariate iterated Gaussian–Hermite integration by parts, and
  coordinate coefficient formula for `TauCeti.gaussianHermitePiBasis`.
- `ProbabilityTheory.integral_hermite_mul_exp_mul_gaussianReal`,
  `ProbabilityTheory.integral_hermiteProd_mul_exp_linear_fin2`,
  `ProbabilityTheory.not_integrable_exp_half_sq_gaussianReal`: positive non-vacuity witnesses for
  exponential functions and sharpness counterexample showing quadratic-exponential growth
  $e^{x^2/2}$ is not integrable under $\mathcal{N}(0, 1)$.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal ContDiff

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### Exponential-growth integrability under univariate and multivariate Gaussian measures -/

section ExponentialGrowthIntegrability

/-- For every real constant $C$, $x \mapsto e^{C |x|}$ is integrable under the standard Gaussian
measure $\mathcal{N}(0, 1)$. -/
theorem integrable_exp_mul_abs_gaussianReal (C : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (C * |x|)) (gaussianReal 0 1) :=
  integrable_exp_mul_abs (X := fun x : ℝ ↦ x) (t := C)
    (integrable_exp_mul_gaussianReal C) (integrable_exp_mul_gaussianReal (-C))

/-- For every $m \in \mathbb{N}$ and $C \in \mathbb{R}$, $x \mapsto |x|^m e^{C |x|}$ is integrable
under $\mathcal{N}(0, 1)$. -/
theorem integrable_pow_mul_exp_mul_abs_gaussianReal (m : ℕ) (C : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ m * Real.exp (C * |x|)) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ (m.factorial : ℝ) * Real.exp ((C + 1) * |x|))
      (gaussianReal 0 1) := (integrable_exp_mul_abs_gaussianReal (C + 1)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
    have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) m) (Real.exp_nonneg _))]
  calc |x| ^ m * Real.exp (C * |x|)
      ≤ ((m.factorial : ℝ) * Real.exp |x|) * Real.exp (C * |x|) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = (m.factorial : ℝ) * Real.exp ((C + 1) * |x|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- For every real polynomial $p \in \mathbb{R}[X]$ and $C \in \mathbb{R}$,
$x \mapsto |p(x)| e^{C |x|}$ is integrable under $\mathcal{N}(0, 1)$. -/
theorem integrable_poly_mul_exp_mul_abs_gaussianReal (p : Polynomial ℝ) (C : ℝ) :
    Integrable (fun x : ℝ ↦ |p.eval x| * Real.exp (C * |x|)) (gaussianReal 0 1) := by
  have hsum : Integrable (fun x : ℝ ↦
      ∑ k ∈ p.support, |p.coeff k| * (|x| ^ k * Real.exp (C * |x|))) (gaussianReal 0 1) :=
    integrable_finsetSum p.support fun k _ ↦
      (integrable_pow_mul_exp_mul_abs_gaussianReal k C).const_mul |p.coeff k|
  refine hsum.mono' ((p.continuous.abs.mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)),
    Polynomial.eval_eq_sum]
  calc |p.sum fun e a ↦ a * x ^ e| * Real.exp (C * |x|)
      ≤ (∑ k ∈ p.support, |p.coeff k * x ^ k|) * Real.exp (C * |x|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        simpa only [Polynomial.sum_def] using Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ p.support, |p.coeff k| * (|x| ^ k * Real.exp (C * |x|)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_pow, mul_assoc]

section MultivariateExponentialIntegrability

variable {ι : Type*} [Fintype ι]

/-- Pointwise $\ell^2 \le \ell^1$ inequality $\sqrt{\sum_i x_i^2} \le \sum_i |x_i|$ on
$\iota \to \mathbb{R}$. -/
private lemma sqrt_sum_sq_le_sum_abs (x : ι → ℝ) :
    Real.sqrt (∑ i : ι, (x i) ^ 2) ≤ ∑ i : ι, |x i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i), ?_⟩
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i ↦ |x i|) fun i _ ↦ abs_nonneg (x i)

/-- For every $C \in \mathbb{R}$, $x \mapsto \exp\bigl(C \sum_{i \in \iota} |x_i|\bigr)$ is
integrable under the standard product Gaussian measure $\gamma^\iota$. -/
theorem integrable_exp_mul_sum_abs_pi_gaussianReal (C : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (C * ∑ i : ι, |x i|)) γ^[ι] := by
  have hprod : (fun x : ι → ℝ ↦ Real.exp (C * ∑ i : ι, |x i|)) =
      fun x ↦ ∏ i : ι, Real.exp (C * |x i|) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_abs_gaussianReal C

/-- For every $C \in \mathbb{R}$, $x \mapsto \exp\bigl(C \sqrt{\sum_{i \in \iota} x_i^2}\bigr)$ is
integrable under $\gamma^\iota$. -/
theorem integrable_exp_mul_euclideanNorm_pi_gaussianReal (C : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (C * Real.sqrt (∑ i : ι, (x i) ^ 2))) γ^[ι] := by
  have hcont : Continuous (fun x : ι → ℝ ↦ Real.exp (C * Real.sqrt (∑ i : ι, (x i) ^ 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2)))
  refine (integrable_exp_mul_sum_abs_pi_gaussianReal (ι := ι) (max C 0)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; refine Real.exp_le_exp.mpr ?_
  calc C * Real.sqrt (∑ i : ι, (x i) ^ 2)
      ≤ max C 0 * Real.sqrt (∑ i : ι, (x i) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
    _ ≤ max C 0 * ∑ i : ι, |x i| :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs x) (le_max_right C 0)

/-- Any a.e.-strongly measurable function $f : (\iota \to \mathbb{R}) \to \mathbb{R}$ satisfying
$|f(x)| \le C \exp\bigl(C \sum_i |x_i|\bigr)$ belongs to $L^2(\gamma^\iota)$. -/
theorem memLp_two_pi_gaussianReal_of_exp_sum_abs {f : (ι → ℝ) → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f γ^[ι])
    (hf_bound : ∀ x, |f x| ≤ C * Real.exp (C * ∑ i : ι, |x i|)) :
    MemLp f 2 γ^[ι] := by
  rw [memLp_two_iff_integrable_sq hf_meas]
  refine ((integrable_exp_mul_sum_abs_pi_gaussianReal (ι := ι) (2 * C)).const_mul (C ^ 2)).mono'
    (hf_meas.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |f x| ^ 2 ≤ (C * Real.exp (C * ∑ i : ι, |x i|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hf_bound x) 2
    _ = C ^ 2 * Real.exp (2 * C * ∑ i : ι, |x i|) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

/-- Any a.e.-strongly measurable function $f : (\iota \to \mathbb{R}) \to \mathbb{R}$ satisfying
$|f(x)| \le C \exp\bigl(C \sqrt{\sum_i x_i^2}\bigr)$ belongs to $L^2(\gamma^\iota)$. -/
theorem memLp_two_pi_gaussianReal_of_exp_euclideanNorm {f : (ι → ℝ) → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f γ^[ι])
    (hf_bound : ∀ x, |f x| ≤ C * Real.exp (C * Real.sqrt (∑ i : ι, (x i) ^ 2))) :
    MemLp f 2 γ^[ι] := by
  have hC : 0 ≤ C := by
    have h0 := hf_bound 0
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  refine memLp_two_pi_gaussianReal_of_exp_sum_abs (C := C) hf_meas fun x ↦
    (hf_bound x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs x) hC)) hC)

end MultivariateExponentialIntegrability

end ExponentialGrowthIntegrability

/-! ### One-dimensional iterated Gaussian–Hermite integration by parts -/

section UnivariateHermiteIBP

private lemma integrable_poly_mul_of_exp_bound (p : Polynomial ℝ) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (gaussianReal 0 1))
    {C : ℝ} (hg : ∀ x, |g x| ≤ C * Real.exp (C * |x|)) :
    Integrable (fun x : ℝ ↦ p.eval x * g x) (gaussianReal 0 1) := by
  refine ((integrable_poly_mul_exp_mul_abs_gaussianReal p C).const_mul C).mono'
    (p.continuous.aestronglyMeasurable.mul hg_meas) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |p.eval x| * |g x| ≤ |p.eval x| * (C * Real.exp (C * |x|)) :=
        mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
    _ = C * (|p.eval x| * Real.exp (C * |x|)) := by ring

private lemma integrable_hermite_mul_of_exp_bound (k : ℕ) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (gaussianReal 0 1))
    {C : ℝ} (hg : ∀ x, |g x| ≤ C * Real.exp (C * |x|)) :
    Integrable (fun x : ℝ ↦ aeval x (hermite k) * g x) (gaussianReal 0 1) := by
  have heq : (fun x : ℝ ↦ aeval x (hermite k) * g x) =
      fun x : ℝ ↦ ((hermite k).map (algebraMap ℤ ℝ)).eval x * g x := by
    ext x; rw [Polynomial.eval_map_algebraMap]
  rw [heq]; exact integrable_poly_mul_of_exp_bound _ hg_meas hg

private lemma integral_hermite_succ_mul_eq_integral_hermite_mul_deriv (k : ℕ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hfc : Continuous (deriv f)) {C₀ C₁ : ℝ}
    (hf0 : ∀ x, |f x| ≤ C₀ * Real.exp (C₀ * |x|))
    (hf1 : ∀ x, |deriv f x| ≤ C₁ * Real.exp (C₁ * |x|)) :
    ∫ x, aeval x (hermite (k + 1)) * f x ∂(gaussianReal 0 1) =
      ∫ x, aeval x (hermite k) * deriv f x ∂(gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun x ↦ aeval x (hermite k) * f x
  have hg_diff : Differentiable ℝ g := fun x ↦ ((hermite k).differentiableAt_aeval).mul (hf x)
  have hg_deriv : deriv g =
      fun x ↦ aeval x (derivative (hermite k)) * f x + aeval x (hermite k) * deriv f x := by
    ext x; exact (((hermite k).hasDerivAt_aeval x).mul (hf x).hasDerivAt).deriv
  have h1_int : Integrable (fun x ↦ aeval x (derivative (hermite k)) * f x) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ aeval x (derivative (hermite k)) * f x) =
        fun x : ℝ ↦ ((derivative (hermite k)).map (algebraMap ℤ ℝ)).eval x * f x := by
      ext x; rw [Polynomial.eval_map_algebraMap]
    rw [heq]; exact integrable_poly_mul_of_exp_bound _ hf.continuous.aestronglyMeasurable hf0
  have h2_int : Integrable (fun x ↦ aeval x (hermite k) * deriv f x) (gaussianReal 0 1) :=
    integrable_hermite_mul_of_exp_bound k hfc.aestronglyMeasurable hf1
  have hxg_int : Integrable (fun x ↦ x * g x) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ x * g x) =
        fun x : ℝ ↦ ((Polynomial.X * hermite k).map (algebraMap ℤ ℝ)).eval x * f x := by
      ext x; rw [Polynomial.eval_map_algebraMap, map_mul, aeval_X]; simp only [g, mul_assoc]
    rw [heq]; exact integrable_poly_mul_of_exp_bound _ hf.continuous.aestronglyMeasurable hf0
  have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
    rw [hg_deriv]; exact h1_int.add h2_int
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g
    hg_diff hxg_int hdg_int
  have hrec : (fun x : ℝ ↦ aeval x (hermite (k + 1)) * f x) =
      fun x : ℝ ↦ x * g x - aeval x (derivative (hermite k)) * f x := by
    ext x; simp only [g, hermite_succ, map_sub, map_mul, aeval_X]; ring
  rw [hrec, integral_sub hxg_int h1_int, hstein, hg_deriv, integral_add h1_int h2_int]; ring

/-- **One-dimensional iterated Gaussian–Hermite integration by parts.** For $k \in \mathbb{N}$ and
$f \in C^k(\mathbb{R})$ whose derivatives $f^{(j)}$ ($0 \le j \le k$) satisfy exponential growth
$|f^{(j)}(x)| \le C_j e^{C_j |x|}$,
$$\int_{\mathbb{R}} H_k(x)\,f(x)\,d\gamma(x) = \int_{\mathbb{R}} f^{(k)}(x)\,d\gamma(x).$$ -/
theorem integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f)
    (hgrow : ∀ j ≤ k, ∃ C ≥ 0, ∀ x, |iteratedDeriv j f x| ≤ C * Real.exp (C * |x|)) :
    ∫ x, aeval x (hermite k) * f x ∂(gaussianReal 0 1) =
      ∫ x, iteratedDeriv k f x ∂(gaussianReal 0 1) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hdiff : Differentiable ℝ f := hf1.differentiable one_ne_zero
    have hcd_deriv : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    obtain ⟨C₀, _, hf0⟩ := hgrow 0 (Nat.zero_le _)
    obtain ⟨C₁, _, hf1b⟩ := hgrow 1 (Nat.succ_le_succ (Nat.zero_le k))
    simp only [iteratedDeriv_zero] at hf0; simp only [iteratedDeriv_one] at hf1b
    have hstep := integral_hermite_succ_mul_eq_integral_hermite_mul_deriv k hdiff
      hcd_deriv.continuous hf0 hf1b
    have hih := ih hcd_deriv fun j hj ↦ by
      obtain ⟨C, hC, hjb⟩ := hgrow (j + 1) (Nat.succ_le_succ hj)
      exact ⟨C, hC, fun x ↦ by simpa only [← iteratedDeriv_succ'] using hjb x⟩
    simpa only [iteratedDeriv_succ'] using hstep.trans hih

end UnivariateHermiteIBP

/-! ### Iterated coordinate partial derivatives and Schwarz symmetry -/

section IteratedCoordPartials

section DecidableCoord

variable {ι : Type*} [DecidableEq ι]

/-- Iterated coordinate partial derivative along an ordered list of coordinates:
`listCoordPartial [i₁, ..., iₖ] f = ∂_{i₁} ⋯ ∂_{iₖ} f`. -/
noncomputable def listCoordPartial (l : List ι) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  l.foldr coordPartial f

/-- Definitional equation for `listCoordPartial`. -/
lemma listCoordPartial_def (l : List ι) (f : (ι → ℝ) → ℝ) :
    listCoordPartial l f = l.foldr coordPartial f := rfl

/-- Iterated coordinate partial derivative along the empty list is the identity. -/
@[simp, grind =] lemma listCoordPartial_nil (f : (ι → ℝ) → ℝ) :
    listCoordPartial ([] : List ι) f = f := rfl

/-- Recursive step for `listCoordPartial` on a cons list. -/
@[simp, grind =] lemma listCoordPartial_cons (i : ι) (l : List ι) (f : (ι → ℝ) → ℝ) :
    listCoordPartial (i :: l) f = coordPartial i (listCoordPartial l f) := rfl

/-- Composition of `listCoordPartial` under list concatenation. -/
lemma listCoordPartial_append (l₁ l₂ : List ι) (f : (ι → ℝ) → ℝ) :
    listCoordPartial (l₁ ++ l₂) f = listCoordPartial l₁ (listCoordPartial l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons i t ih => simp [listCoordPartial_cons, ih]

private lemma coordPartial_eq_fderiv_single [Finite ι] (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (x : ι → ℝ) :
    coordPartial i f x = fderiv ℝ f x (Pi.single i 1) := by
  cases nonempty_fintype ι; exact (hf x).lineDeriv_eq_fderiv

/-- `coordPartial i` preserves $C^m$ regularity with a drop of one derivative order. -/
theorem contDiff_coordPartial_of_succ [Fintype ι] (i : ι) {m : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : ContDiff ℝ m (coordPartial i f) := by
  have hdiff : Differentiable ℝ f :=
    (hf.of_le (by exact_mod_cast Nat.succ_pos m)).differentiable one_ne_zero
  have hcp : coordPartial i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) :=
    funext fun x ↦ coordPartial_eq_fderiv_single i hdiff x
  rw [hcp]; exact (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const

/-- `listCoordPartial l` reduces regularity from $C^{m + |l|}$ to $C^m$. -/
theorem contDiff_listCoordPartial [Fintype ι] (l : List ι) {m : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (m + l.length : ℕ) f) : ContDiff ℝ m (listCoordPartial l f) := by
  induction l generalizing m with
  | nil => simpa using hf
  | cons i t ih =>
    rw [listCoordPartial_cons]; refine contDiff_coordPartial_of_succ i (ih (m := m + 1) ?_)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 t.length] using hf

/-- **Identification of `listCoordPartial` with `iteratedFDeriv`.** For
$f \in C^{|l|}(\mathbb{R}^\iota)$ and $x \in \mathbb{R}^\iota$, `listCoordPartial l f x` equals the
$|l|$-th Fréchet derivative of $f$ at $x$ evaluated on the tuple of standard basis vectors
`fun r ↦ Pi.single (l.get r) 1`. -/
theorem listCoordPartial_eq_iteratedFDeriv [Fintype ι] (l : List ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ l.length f) (x : ι → ℝ) :
    listCoordPartial l f x =
      iteratedFDeriv ℝ l.length f x (fun r : Fin l.length ↦ Pi.single (l.get r) (1 : ℝ)) := by
  induction l generalizing x with
  | nil => simp
  | cons i t ih =>
    rw [listCoordPartial_cons]
    have hft : ContDiff ℝ (1 + t.length : ℕ) f := by
      simpa only [List.length_cons, Nat.add_comm 1 t.length] using hf
    have hdt : Differentiable ℝ (listCoordPartial t f) :=
      (contDiff_listCoordPartial t hft).differentiable one_ne_zero
    have hfun : listCoordPartial t f =
        fun y ↦ iteratedFDeriv ℝ t.length f y
          (fun r : Fin t.length ↦ Pi.single (t.get r) (1 : ℝ)) :=
      funext fun y ↦ ih (hf.of_le (by exact_mod_cast Nat.le_succ t.length)) y
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ t.length f) x := by
      have hcd : ContDiffAt ℝ (t.length + 1 : ℕ) f x := by
        simpa only [List.length_cons] using hf.contDiffAt
      exact hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self t.length)
    rw [coordPartial_eq_fderiv_single i hdt x, hfun]
    let m : Fin (t.length + 1) → (ι → ℝ) := fun r ↦ Pi.single ((i :: t).get r) (1 : ℝ)
    have htail : Fin.tail m = fun r : Fin t.length ↦ Pi.single (t.get r) (1 : ℝ) := by
      ext r j; rfl
    have hhead : m 0 = Pi.single i (1 : ℝ) := rfl
    have hsucc := hdiff_iter.iteratedFDeriv_succ_apply_left' (m := m)
    rw [htail, hhead] at hsucc; exact hsucc.symm

/-- **Schwarz symmetry for `coordPartial`.** For any $f \in C^2(\mathbb{R}^\iota)$ and coordinates
$i, j \in \iota$, $\partial_i \partial_j f = \partial_j \partial_i f$. -/
theorem coordPartial_comm [Fintype ι] (i j : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    coordPartial i (coordPartial j f) = coordPartial j (coordPartial i f) := by
  have hf1 : Differentiable ℝ f := (hf.of_le (by norm_num)).differentiable one_ne_zero
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h2 : ∀ (a b : ι) (x : ι → ℝ),
      coordPartial a (coordPartial b f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b x ↦ by
    have hcb : coordPartial b f = fun y ↦ fderiv ℝ f y (Pi.single b 1) :=
      funext fun y ↦ coordPartial_eq_fderiv_single b hf1 y
    have hdb : Differentiable ℝ (coordPartial b f) :=
      (contDiff_coordPartial_of_succ b (m := 1) (by simpa using hf)).differentiable one_ne_zero
    rw [coordPartial_eq_fderiv_single a hdb x, hcb]
    let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have hfd : HasFDerivAt (fun y ↦ ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x (hf' x).hasFDerivAt
    change fderiv ℝ (fun y ↦ ev (fderiv ℝ f y)) x (Pi.single a 1) = _
    rw [hfd.fderiv]; rfl
  ext x; rw [h2 i j x, h2 j i x]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- **Permutation invariance of `listCoordPartial`.** If $l_1$ is a permutation of $l_2$ and
$f \in C^{|l_1|}(\mathbb{R}^\iota)$, then `listCoordPartial l₁ f = listCoordPartial l₂ f`. -/
theorem listCoordPartial_perm [Fintype ι] {l₁ l₂ : List ι} (hperm : l₁.Perm l₂)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ l₁.length f) :
    listCoordPartial l₁ f = listCoordPartial l₂ f := by
  induction hperm generalizing f with
  | nil => rfl
  | @cons a l₁ l₂ hp ih =>
    simp only [listCoordPartial_cons]
    have hle : (l₁.length : WithTop ℕ∞) ≤ ((a :: l₁).length : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ l₁.length
    rw [ih (hf.of_le hle)]
  | @swap a b l =>
    simp only [listCoordPartial_cons]
    have h2 : ContDiff ℝ (2 + l.length : ℕ) f := by
      simpa only [List.length_cons, Nat.add_comm 2 l.length, Nat.add_assoc] using hf
    exact coordPartial_comm b a (contDiff_listCoordPartial l h2)
  | @trans l₁ l₂ l₃ h12 h23 ih1 ih2 =>
    have hlen : l₁.length = l₂.length := h12.length_eq
    exact (ih1 hf).trans (ih2 (hlen ▸ hf))

end DecidableCoord

section MultiIndexPartial

/-- Canonical coordinate list realizing a multi-index $\alpha : \iota \to \mathbb{N}$ by repeating
each coordinate $i$ exactly $\alpha(i)$ times. -/
noncomputable def multiIndexList {ι : Type*} [Fintype ι] (α : ι → ℕ) : List ι :=
  (List.ofFn (Fintype.equivFin ι).symm).flatMap fun i ↦ List.replicate (α i) i

/-- Definitional equation for `multiIndexList`. -/
lemma multiIndexList_def {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    multiIndexList α =
      (List.ofFn (Fintype.equivFin ι).symm).flatMap fun i ↦ List.replicate (α i) i := rfl

/-- The length of `multiIndexList α` equals the total order $\sum_{i \in \iota} \alpha_i$. -/
@[simp] lemma length_multiIndexList {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    (multiIndexList α).length = ∑ i : ι, α i := by
  rw [multiIndexList_def, List.length_flatMap]
  simp only [List.length_replicate, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each coordinate $i \in \iota$ occurs exactly $\alpha_i$ times in `multiIndexList α`. -/
@[simp] lemma count_multiIndexList (α : ι → ℕ) (i : ι) :
    (multiIndexList α).count i = α i := by
  rw [multiIndexList_def]
  have hnodup : (List.ofFn (Fintype.equivFin ι).symm).Nodup :=
    List.nodup_ofFn.mpr (Fintype.equivFin ι).symm.injective
  have hmem : i ∈ List.ofFn (Fintype.equivFin ι).symm := by
    rw [List.mem_ofFn]; exact ⟨Fintype.equivFin ι i, (Fintype.equivFin ι).symm_apply_apply i⟩
  have hcount : ∀ l : List ι, l.Nodup → i ∈ l →
      (l.flatMap fun j ↦ List.replicate (α j) j).count i = α i := by
    intro l; induction l with
    | nil => intro _ hi; cases hi
    | cons a t ih =>
      intro hnd hi; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.count_append]
      rcases List.mem_cons.mp hi with rfl | ht
      · have hzero : (t.flatMap fun j ↦ List.replicate (α j) j).count i = 0 := by
          rw [List.count_eq_zero]; intro hm; rw [List.mem_flatMap] at hm
          rcases hm with ⟨j, hj, hij⟩; exact hnd.1 ((List.eq_of_mem_replicate hij) ▸ hj)
        rw [List.count_replicate_self, hzero, add_zero]
      · have hne : a ≠ i := fun h ↦ hnd.1 (h ▸ ht)
        have hzero : (List.replicate (α a) a).count i = 0 := by simp [List.count_replicate, hne]
        rw [hzero, zero_add]; exact ih hnd.2 ht
  exact hcount _ hnodup hmem

private lemma perm_multiIndexList_of_count {α : ι → ℕ} {l : List ι}
    (hl : ∀ i, l.count i = α i) : l.Perm (multiIndexList α) :=
  List.perm_iff_count.mpr fun i ↦ (hl i).trans (count_multiIndexList α i).symm

/-- Multi-index partial derivative $\partial^\alpha f = \prod_{i \in \iota} \partial_i^{\alpha_i} f$
on $\iota \to \mathbb{R}$, defined via `listCoordPartial` along a canonical coordinate list for
$\alpha$. -/
noncomputable def multiCoordPartial (α : ι → ℕ) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  listCoordPartial (multiIndexList α) f

/-- Definitional equation for `multiCoordPartial`. -/
lemma multiCoordPartial_def (α : ι → ℕ) (f : (ι → ℝ) → ℝ) :
    multiCoordPartial α f = listCoordPartial (multiIndexList α) f := rfl

/-- For any list $l$ with multiplicity function $\alpha$ and any
$f \in C^{|\alpha|}(\mathbb{R}^\iota)$, `multiCoordPartial α f` agrees with
`listCoordPartial l f`. -/
theorem multiCoordPartial_eq_listCoordPartial (α : ι → ℕ) {l : List ι}
    (hl : ∀ i, l.count i = α i) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ((∑ i : ι, α i : ℕ)) f) :
    multiCoordPartial α f = listCoordPartial l f := by
  rw [multiCoordPartial_def]
  have hperm : (multiIndexList α).Perm l := (perm_multiIndexList_of_count hl).symm
  have hlen : (multiIndexList α).length = ∑ i : ι, α i := length_multiIndexList α
  exact listCoordPartial_perm hperm (by rwa [hlen])

/-- The zero multi-index partial derivative is the identity. -/
@[simp, grind =] lemma multiCoordPartial_zero (f : (ι → ℝ) → ℝ) :
    multiCoordPartial (0 : ι → ℕ) f = f := by
  have hlen : (multiIndexList (0 : ι → ℕ)).length = 0 := by simp
  rw [multiCoordPartial_def, List.eq_nil_of_length_eq_zero hlen, listCoordPartial_nil]

/-- Single-coordinate multi-index partial derivative $\partial^{e_i} f = \partial_i f$. -/
@[simp] theorem multiCoordPartial_single (i : ι) (f : (ι → ℝ) → ℝ) :
    multiCoordPartial (Pi.single i (1 : ℕ)) f = coordPartial i f := by
  have hperm : (multiIndexList (Pi.single i (1 : ℕ))).Perm [i] := by
    rw [List.perm_iff_count]; intro j; rw [count_multiIndexList]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h, List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  rw [multiCoordPartial_def, List.perm_singleton.mp hperm, listCoordPartial_cons,
    listCoordPartial_nil]

/-- Regularity preservation for `multiCoordPartial`: if $f \in C^{m + |\alpha|}(\mathbb{R}^\iota)$,
then $\partial^\alpha f \in C^m(\mathbb{R}^\iota)$. -/
theorem contDiff_multiCoordPartial (α : ι → ℕ) {m : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (m + ∑ i : ι, α i : ℕ) f) : ContDiff ℝ m (multiCoordPartial α f) := by
  rw [multiCoordPartial_def]
  exact contDiff_listCoordPartial (multiIndexList α) (by rwa [length_multiIndexList])

private lemma sum_update_eq_add (α : ι → ℕ) (i : ι) (v : ℕ) :
    ∑ j : ι, Function.update α i v j + α i = ∑ j : ι, α j + v := by
  have h1 : ∑ j : ι, Function.update α i v j =
      v + ∑ j ∈ Finset.univ.erase i, α j := by
    rw [← Finset.add_sum_erase Finset.univ (Function.update α i v) (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v α
  have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
  omega

/-- Step recursion for `multiCoordPartial`: incrementing multi-index $\alpha$ at coordinate $i$
applies `coordPartial i` whenever $f \in C^{|\alpha| + 1}(\mathbb{R}^\iota)$. -/
theorem multiCoordPartial_update_succ (α : ι → ℕ) (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (∑ j : ι, α j + 1 : ℕ) f) :
    multiCoordPartial (Function.update α i (α i + 1)) f =
      coordPartial i (multiCoordPartial α f) := by
  have hsum : ∑ j : ι, Function.update α i (α i + 1) j = ∑ j : ι, α j + 1 := by
    have h := sum_update_eq_add α i (α i + 1); omega
  have hcount : ∀ j : ι, (i :: multiIndexList α).count j = Function.update α i (α i + 1) j := by
    intro j
    rw [List.count_cons, count_multiIndexList]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, beq_eq_false_iff_ne.mpr (Ne.symm hji)]
  rw [multiCoordPartial_eq_listCoordPartial _ hcount (by rwa [hsum]), listCoordPartial_cons,
    multiCoordPartial_def]

private lemma iteratedFDeriv_congr_order {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ} (h : n = m) (f : E → F) (x : E)
    (v : Fin n → E) :
    iteratedFDeriv ℝ n f x v = iteratedFDeriv ℝ m f x (fun r ↦ v (finCongr h.symm r)) := by
  subst h; rfl

/-- **Identification of `multiCoordPartial` with `iteratedFDeriv`.** For
$f \in C^{|\alpha|}(\mathbb{R}^\iota)$, there exists a canonical basis-vector tuple
$v : \mathrm{Fin}\,|\alpha| \to (\iota \to \mathbb{R})$ containing each `Pi.single i 1` with
multiplicity $\alpha(i)$ such that
$\partial^\alpha f(x) = D^{|\alpha|} f(x)(v)$. -/
theorem multiCoordPartial_eq_iteratedFDeriv (α : ι → ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ((∑ i : ι, α i : ℕ)) f) (x : ι → ℝ) :
    ∃ v : Fin (∑ i : ι, α i) → (ι → ℝ),
      (∀ i : ι, (Finset.univ.filter fun r ↦ v r = Pi.single i (1 : ℝ)).card = α i) ∧
      multiCoordPartial α f x = iteratedFDeriv ℝ (∑ i : ι, α i) f x v := by
  let l := multiIndexList α
  have hlen : l.length = ∑ i : ι, α i := length_multiIndexList α
  let e : Fin (∑ i : ι, α i) ≃ Fin l.length := finCongr hlen.symm
  refine ⟨fun r ↦ Pi.single (l.get (e r)) (1 : ℝ), ?_, ?_⟩
  · intro i
    have hcard : (Finset.univ.filter fun r : Fin (∑ j : ι, α j) ↦
          (Pi.single (l.get (e r)) (1 : ℝ) : ι → ℝ) = Pi.single i (1 : ℝ)).card =
        (Finset.univ.filter fun r : Fin l.length ↦ l.get r = i).card := by
      refine Finset.card_bij (fun r _ ↦ e r) (fun r hr ↦ ?_)
        (fun r₁ _ r₂ _ h ↦ e.injective h) (fun r hr ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hval := congrFun hr (l.get (e r))
        simp only [Pi.single_eq_same] at hval
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hval
        exact one_ne_zero hval
      · refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [e.apply_symm_apply, hr]
    rw [hcard, ← count_multiIndexList α i]
    change (Finset.univ.filter fun r : Fin l.length ↦ l.get r = i).card = l.count i
    rw [List.count_eq_length_filter]
    have hl_fin : l = List.ofFn l.get := (List.ofFn_get l).symm
    conv_rhs => rw [hl_fin]
    have hfilt : (List.ofFn l.get).filter (· == i) =
        ((List.finRange l.length).filter (fun r ↦ l.get r == i)).map l.get := by
      rw [List.ofFn_eq_map, List.filter_map]; rfl
    rw [hfilt, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange l.length).filter _)]
    congr 1
    ext r
    simp
  · rw [multiCoordPartial_def, listCoordPartial_eq_iteratedFDeriv l (by rwa [hlen]) x,
      iteratedFDeriv_congr_order hlen f x]

end MultiIndexPartial

end IteratedCoordPartials

/-! ### Multivariate Hermite products and multivariate Gaussian–Hermite integration by parts -/

section MultivariateHermiteIBP

/-- Unnormalized multivariate probabilists' Hermite product
$\mathbf{H}_\alpha(x) = \prod_{i \in \iota} H_{\alpha_i}(x_i)$. -/
noncomputable def hermiteProd {ι : Type*} [Fintype ι] (α : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i : ι, aeval (x i) (hermite (α i))

/-- Definitional expansion of `hermiteProd α`. -/
lemma hermiteProd_def {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    hermiteProd α = fun x ↦ ∏ i : ι, aeval (x i) (hermite (α i)) := rfl

/-- Pointwise evaluation of `hermiteProd`. -/
@[grind =] lemma hermiteProd_apply {ι : Type*} [Fintype ι] (α : ι → ℕ) (x : ι → ℝ) :
    hermiteProd α x = ∏ i : ι, aeval (x i) (hermite (α i)) := rfl

/-- `hermiteProd` at the zero multi-index is identically $1$. -/
@[simp] lemma hermiteProd_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    hermiteProd (0 : ι → ℕ) x = 1 := by
  simp [hermiteProd_apply]

/-- `hermiteProd` at a single-coordinate multi-index `Pi.single i k` equals $H_k(x_i)$. -/
@[simp] lemma hermiteProd_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (k : ℕ)
    (x : ι → ℝ) : hermiteProd (Pi.single i k) x = aeval (x i) (hermite k) := by
  rw [hermiteProd_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Normalization relation connecting `hermitePiFun` and `hermiteProd`:
$\Psi_\alpha(x) = \mathbf{H}_\alpha(x) / \sqrt{\prod_i \alpha_i!}$. -/
theorem hermitePiFun_eq_hermiteProd_div_sqrt_factorial {ι : Type*} [Fintype ι] (α : ι → ℕ)
    (x : ι → ℝ) :
    hermitePiFun α x = hermiteProd α x / Real.sqrt (∏ i : ι, ((α i).factorial : ℝ)) := by
  rw [hermitePiFun_apply, hermiteProd_apply, Finset.prod_div_distrib,
    Real.sqrt_prod _ fun i _ ↦ Nat.cast_nonneg _]

/-- Continuity of `hermiteProd α`. -/
lemma continuous_hermiteProd {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    Continuous (hermiteProd α) := by
  rw [hermiteProd_def]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have heq : (fun x : ι → ℝ ↦ aeval (x i) (hermite (α i))) =
      fun x : ι → ℝ ↦ ((hermite (α i)).map (algebraMap ℤ ℝ)).eval (x i) := by
    ext x; rw [Polynomial.eval_map_algebraMap]
  rw [heq]
  exact (Polynomial.continuous _).comp (continuous_apply i)

/-- Integrability of `x ↦ hermiteProd α x * g x` under $\gamma^\iota$ whenever $|g(x)|$ has
exponential $\ell^1$ growth. -/
private lemma integrable_hermiteProd_mul_of_exp_sum_abs {ι : Type*} [Fintype ι] (α : ι → ℕ)
    {g : (ι → ℝ) → ℝ} (hg_meas : AEStronglyMeasurable g γ^[ι])
    {C : ℝ} (hg : ∀ x, |g x| ≤ C * Real.exp (C * ∑ i : ι, |x i|)) :
    Integrable (fun x : ι → ℝ ↦ hermiteProd α x * g x) γ^[ι] := by
  have hprod : Integrable (fun x : ι → ℝ ↦
      ∏ i : ι, |((hermite (α i)).map (algebraMap ℤ ℝ)).eval (x i)| * Real.exp (C * |x i|))
      γ^[ι] :=
    Integrable.fintype_prod fun i ↦ integrable_poly_mul_exp_mul_abs_gaussianReal _ C
  refine (hprod.const_mul C).mono' ((continuous_hermiteProd α).aestronglyMeasurable.mul hg_meas)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, hermiteProd_apply, Finset.abs_prod]
  have hprod_eq : (∏ i : ι, |((hermite (α i)).map (algebraMap ℤ ℝ)).eval (x i)| *
        Real.exp (C * |x i|)) =
      (∏ i : ι, |aeval (x i) (hermite (α i))|) * Real.exp (C * ∑ i : ι, |x i|) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_map_algebraMap]
  rw [hprod_eq]
  calc (∏ i : ι, |aeval (x i) (hermite (α i))|) * |g x|
      ≤ (∏ i : ι, |aeval (x i) (hermite (α i))|) * (C * Real.exp (C * ∑ i : ι, |x i|)) :=
        mul_le_mul_of_nonneg_left (hg x) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = C * ((∏ i : ι, |aeval (x i) (hermite (α i))|) * Real.exp (C * ∑ i : ι, |x i|)) := by ring

/-- One-coordinate multivariate Gaussian–Hermite step: increasing $\alpha$ at coordinate $i$ by $1$
shifts one factor $H_{\alpha_i + 1}(x_i)$ to $\partial_i f$. -/
private lemma integral_hermiteProd_update_succ_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hdf_cont : Continuous (coordPartial i f))
    {C₀ C₁ : ℝ}
    (hf0 : ∀ x, |f x| ≤ C₀ * Real.exp (C₀ * ∑ j : ι, |x j|))
    (hf1 : ∀ x, |coordPartial i f x| ≤ C₁ * Real.exp (C₁ * ∑ j : ι, |x j|)) :
    ∫ x, hermiteProd (Function.update α i (α i + 1)) x * f x ∂γ^[ι] =
      ∫ x, hermiteProd α x * coordPartial i f x ∂γ^[ι] := by
  let rest : (ι → ℝ) → ℝ := fun x ↦
    ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (α j))
  let F : (ι → ℝ) → ℝ := fun x ↦ hermiteProd α x * f x
  have hprod_split : ∀ (β : ι → ℕ) (x : ι → ℝ),
      hermiteProd β x = aeval (x i) (hermite (β i)) *
        ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (β j)) := fun β x ↦ by
    rw [hermiteProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest_upd : ∀ (x : ι → ℝ) (t : ℝ),
      ∏ j ∈ Finset.univ.erase i, aeval (Function.update x i t j) (hermite (α j)) = rest x :=
    fun x t ↦ Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hFeq : ∀ x : ι → ℝ, (fun t : ℝ ↦ F (Function.update x i t)) =
      fun t : ℝ ↦ (aeval t (hermite (α i)) * rest x) * f (Function.update x i t) := fun x ↦ by
    ext t
    simp only [F, hprod_split α, Function.update_self, hrest_upd]
  have hF_diff_upd : ∀ x : ι → ℝ, Differentiable ℝ (fun t : ℝ ↦ F (Function.update x i t)) := by
    intro x
    rw [hFeq x]
    exact ((((hermite (α i)).differentiable_aeval).mul (differentiable_const (rest x))).mul
      (hf.comp (differentiable_update_coord x i)))
  have hcp_F : ∀ x : ι → ℝ, coordPartial i F x =
      (aeval (x i) (derivative (hermite (α i))) * rest x) * f x +
        hermiteProd α x * coordPartial i f x := fun x ↦ by
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, hFeq x]
    have h1 : HasDerivAt (fun t : ℝ ↦ aeval t (hermite (α i)) * rest x)
        (aeval (x i) (derivative (hermite (α i))) * rest x) (x i) :=
      ((hermite (α i)).hasDerivAt_aeval (x i)).mul_const (rest x)
    have h2 : HasDerivAt (fun t : ℝ ↦ f (Function.update x i t))
        (deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)) (x i) :=
      ((hf.comp (differentiable_update_coord x i)) (x i)).hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ ↦ (aeval t (hermite (α i)) * rest x) *
          f (Function.update x i t))
        ((aeval (x i) (derivative (hermite (α i))) * rest x) * f (Function.update x i (x i)) +
          (aeval (x i) (hermite (α i)) * rest x) *
            deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)) (x i) :=
      h1.mul h2
    rw [hmul.deriv, Function.update_eq_self, hprod_split α x]
  have hder_int : Integrable (fun x : ι → ℝ ↦
      (aeval (x i) (derivative (hermite (α i))) * rest x) * f x) γ^[ι] := by
    rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
    · have hzero : (fun x : ι → ℝ ↦ (aeval (x i) (derivative (hermite (α i))) * rest x) * f x) =
          0 := by
        ext x; simp [h0]
      rw [hzero]; exact integrable_zero _ _ _
    · have hα_eq : derivative (hermite (α i)) = (α i : Polynomial ℤ) * hermite (α i - 1) :=
        derivative_hermite (α i)
      let β := Function.update α i (α i - 1)
      have hfun : (fun x : ι → ℝ ↦ (aeval (x i) (derivative (hermite (α i))) * rest x) * f x) =
          fun x : ι → ℝ ↦ (α i : ℝ) * (hermiteProd β x * f x) := by
        ext x
        rw [hα_eq, map_mul, map_natCast, hprod_split β x]
        have hrest_β : ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (β j)) = rest x :=
          Finset.prod_congr rfl fun j hj ↦ by
            simp [β, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest_β]; simp only [β, Function.update_self]; ring
      rw [hfun]
      exact (integrable_hermiteProd_mul_of_exp_sum_abs β hf.continuous.aestronglyMeasurable
        hf0).const_mul _
  have hcp_int : Integrable (fun x : ι → ℝ ↦ hermiteProd α x * coordPartial i f x) γ^[ι] :=
    integrable_hermiteProd_mul_of_exp_sum_abs α hdf_cont.aestronglyMeasurable hf1
  have hxF_int : Integrable (fun x : ι → ℝ ↦ x i * F x) γ^[ι] := by
    have hfun : (fun x : ι → ℝ ↦ x i * F x) = fun x : ι → ℝ ↦
        hermiteProd (Function.update α i (α i + 1)) x * f x +
          (aeval (x i) (derivative (hermite (α i))) * rest x) * f x := by
      ext x
      have hrest_upd' : ∏ j ∈ Finset.univ.erase i,
          aeval (x j) (hermite (Function.update α i (α i + 1) j)) = rest x :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod_split (Function.update α i (α i + 1)) x, hrest_upd', Function.update_self,
        hermite_succ, map_sub, map_mul, aeval_X]
      simp only [F, hprod_split α x]; ring
    rw [hfun]
    exact (integrable_hermiteProd_mul_of_exp_sum_abs _ hf.continuous.aestronglyMeasurable
      hf0).add hder_int
  have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
    (F := F) hF_diff_upd
    (by
      rw [gaussianRefMeasure_def, show coordPartial i F = _ from funext hcp_F]
      exact hder_int.add hcp_int)
    (by simpa only [gaussianRefMeasure_def] using hxF_int)
  simp only [gaussianRefMeasure_def, NNReal.coe_one, one_mul] at hstein
  have hrec : (fun x : ι → ℝ ↦ hermiteProd (Function.update α i (α i + 1)) x * f x) =
      fun x : ι → ℝ ↦ x i * F x - (aeval (x i) (derivative (hermite (α i))) * rest x) * f x := by
    ext x
    have hrest_upd' : ∏ j ∈ Finset.univ.erase i,
        aeval (x j) (hermite (Function.update α i (α i + 1) j)) = rest x :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod_split (Function.update α i (α i + 1)) x, hrest_upd', Function.update_self,
      hermite_succ, map_sub, map_mul, aeval_X]
    simp only [F, hprod_split α x]; ring
  rw [hrec, integral_sub hxF_int hder_int, hstein, show coordPartial i F = _ from funext hcp_F,
    integral_add hder_int hcp_int]
  ring

/-- **Multivariate iterated Gaussian–Hermite integration by parts ($\ell^1$ exponential growth).**
For any finite index type $\iota$, multi-index $\alpha : \iota \to \mathbb{N}$, and
$f \in C^{|\alpha|}(\mathbb{R}^\iota)$ whose partial derivatives $\partial^\eta f$
($\eta \le \alpha$) satisfy $|\partial^\eta f(x)| \le C_\eta \exp\bigl(C_\eta \sum_i |x_i|\bigr)$,
$$\int_{\mathbb{R}^\iota} \mathbf{H}_\alpha(x)\,f(x)\,d\gamma^\iota(x)
  = \int_{\mathbb{R}^\iota} \partial^\alpha f(x)\,d\gamma^\iota(x).$$ -/
theorem integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ((∑ i : ι, α i : ℕ)) f)
    (hgrow : ∀ η : ι → ℕ, (∀ i, η i ≤ α i) →
      ∃ C ≥ 0, ∀ x, |multiCoordPartial η f x| ≤ C * Real.exp (C * ∑ i : ι, |x i|)) :
    ∫ x, hermiteProd α x * f x ∂γ^[ι] = ∫ x, multiCoordPartial α f x ∂γ^[ι] := by
  suffices hmain : ∀ (n : ℕ) (α : ι → ℕ), ∑ i : ι, α i = n →
      ∀ {f : (ι → ℝ) → ℝ}, ContDiff ℝ n f →
      (∀ η : ι → ℕ, (∀ i, η i ≤ α i) →
        ∃ C ≥ 0, ∀ x, |multiCoordPartial η f x| ≤ C * Real.exp (C * ∑ i : ι, |x i|)) →
      ∫ x, hermiteProd α x * f x ∂γ^[ι] = ∫ x, multiCoordPartial α f x ∂γ^[ι] by
    exact hmain (∑ i : ι, α i) α rfl hf hgrow
  intro n
  induction n with
  | zero =>
    intro α hα f _ _
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
      hα ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    subst hα0; simp
  | succ n ih =>
    intro α hα f hf hgrow
    have hne : ∃ i : ι, 0 < α i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : ι, α i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i, hi⟩ := hne
    let β : ι → ℕ := Function.update α i (α i - 1)
    have hα_eq : α = Function.update β i (β i + 1) := by
      ext j; by_cases hji : j = i
      · subst hji; simp only [β, Function.update_self]; omega
      · simp [β, Function.update_of_ne hji]
    have hβ_sum : ∑ j : ι, β j = n := by
      have h := sum_update_eq_add α i (α i - 1)
      change ∑ j : ι, Function.update α i (α i - 1) j = n; omega
    have hdiff : Differentiable ℝ f :=
      (hf.of_le (by exact_mod_cast Nat.succ_pos n)).differentiable one_ne_zero
    have hcp_cd : ContDiff ℝ n (coordPartial i f) := contDiff_coordPartial_of_succ i hf
    obtain ⟨C₀, _, hf0⟩ := hgrow 0 (fun _ ↦ Nat.zero_le _)
    simp only [multiCoordPartial_zero] at hf0
    have hsingle_le : ∀ j, (Pi.single i (1 : ℕ) : ι → ℕ) j ≤ α j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hji]
    obtain ⟨C₁, _, hf1⟩ := hgrow (Pi.single i (1 : ℕ)) hsingle_le
    simp only [multiCoordPartial_single] at hf1
    have hstep := integral_hermiteProd_update_succ_mul β i hdiff hcp_cd.continuous hf0 hf1
    rw [← hα_eq] at hstep
    have hcomm_part : ∀ η : ι → ℕ, (∀ j, η j ≤ β j) →
        multiCoordPartial η (coordPartial i f) =
          multiCoordPartial (Function.update η i (η i + 1)) f := fun η hη ↦ by
      have hη_sum : ∑ j : ι, η j ≤ n := hβ_sum ▸ Finset.sum_le_sum fun j _ ↦ hη j
      have hsum_upd : ∑ j : ι, Function.update η i (η i + 1) j = ∑ j : ι, η j + 1 := by
        have h := sum_update_eq_add η i (η i + 1); omega
      have hfη : ContDiff ℝ ((∑ j : ι, Function.update η i (η i + 1) j : ℕ)) f :=
        hf.of_le (by exact_mod_cast hsum_upd.le.trans (Nat.succ_le_succ hη_sum))
      have hcount : ∀ j : ι, (multiIndexList η ++ [i]).count j =
          Function.update η i (η i + 1) j := fun j ↦ by
        rw [List.count_append, count_multiIndexList]
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hji)]
      rw [multiCoordPartial_eq_listCoordPartial _ hcount hfη, listCoordPartial_append,
        listCoordPartial_cons, listCoordPartial_nil, multiCoordPartial_def]
    have hih := ih β hβ_sum hcp_cd fun η hη ↦ by
      have hη' : ∀ j, Function.update η i (η i + 1) j ≤ α j := fun j ↦ by
        by_cases hji : j = i
        · subst j; have := hη i; simp only [β, Function.update_self] at this ⊢; omega
        · have := hη j; simp only [β, Function.update_of_ne hji] at this ⊢; exact this
      obtain ⟨C, hC, hηb⟩ := hgrow (Function.update η i (η i + 1)) hη'
      exact ⟨C, hC, fun x ↦ by rw [hcomm_part η hη]; exact hηb x⟩
    have hβ_end : multiCoordPartial β (coordPartial i f) = multiCoordPartial α f := by
      rw [hcomm_part β fun _ ↦ le_rfl, ← hα_eq]
    rw [hstep, hih, hβ_end]

/-- **Multivariate iterated Gaussian–Hermite integration by parts (Euclidean exponential growth).**
For any finite index type $\iota$, multi-index $\alpha : \iota \to \mathbb{N}$, and
$f \in C^{|\alpha|}(\mathbb{R}^\iota)$ whose partial derivatives $\partial^\eta f$
($\eta \le \alpha$) satisfy $|\partial^\eta f(x)| \le C_\eta \exp(C_\eta \sqrt{\sum_i x_i^2})$,
$$\int_{\mathbb{R}^\iota} \mathbf{H}_\alpha(x)\,f(x)\,d\gamma^\iota(x)
  = \int_{\mathbb{R}^\iota} \partial^\alpha f(x)\,d\gamma^\iota(x).$$ -/
theorem integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ((∑ i : ι, α i : ℕ)) f)
    (hgrow : ∀ η : ι → ℕ, (∀ i, η i ≤ α i) →
      ∃ C ≥ 0, ∀ x, |multiCoordPartial η f x| ≤
        C * Real.exp (C * Real.sqrt (∑ i : ι, (x i) ^ 2))) :
    ∫ x, hermiteProd α x * f x ∂γ^[ι] = ∫ x, multiCoordPartial α f x ∂γ^[ι] := by
  refine integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal_sum α hf
    fun η hη ↦ ?_
  obtain ⟨C, hC, hb⟩ := hgrow η hη
  exact ⟨C, hC, fun x ↦ (hb x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs x) hC)) hC)⟩

/-- **Explicit Hermite–Chaos coefficient formula for `TauCeti.gaussianHermitePiBasis`.** For any
$f \in C^{|\alpha|}(\mathbb{R}^\iota)$ with exponentially bounded partial derivatives
$\partial^\eta f$ ($\eta \le \alpha$), its $\alpha$-th coordinate in the multivariate Gaussian
Hermite Hilbert basis is
$$\langle \Psi_\alpha, f \rangle_{L^2(\gamma^\iota)}
  = \frac{1}{\sqrt{\prod_{i \in \iota} \alpha_i!}}
    \int_{\mathbb{R}^\iota} \partial^\alpha f\,d\gamma^\iota.$$ -/
theorem gaussianHermitePiBasis_repr_toLp_eq_integral_multiCoordPartial
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℕ) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ((∑ i : ι, α i : ℕ)) f)
    (hgrow : ∀ η : ι → ℕ, (∀ i, η i ≤ α i) →
      ∃ C ≥ 0, ∀ x, |multiCoordPartial η f x| ≤
        C * Real.exp (C * Real.sqrt (∑ i : ι, (x i) ^ 2)))
    (hf_lp : MemLp f 2 γ^[ι]) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (hf_lp.toLp f) α =
      (∫ x, multiCoordPartial α f x ∂γ^[ι]) / Real.sqrt (∏ i : ι, ((α i).factorial : ℝ)) := by
  rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  have h1 : ∫ x, hermitePiFun α x * (hf_lp.toLp f) x ∂γ^[ι] =
      ∫ x, hermitePiFun α x * f x ∂γ^[ι] :=
    integral_congr_ae <| hf_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [h1]
  have h2 : (fun x : ι → ℝ ↦ hermitePiFun α x * f x) =
      fun x : ι → ℝ ↦ (hermiteProd α x * f x) / Real.sqrt (∏ i : ι, ((α i).factorial : ℝ)) := by
    ext x; rw [hermitePiFun_eq_hermiteProd_div_sqrt_factorial, div_mul_eq_mul_div]
  rw [h2, integral_div,
    integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal α hf hgrow]

end MultivariateHermiteIBP

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma iteratedDeriv_exp_mul (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.exp (a * x)) = fun x : ℝ ↦ a ^ k * Real.exp (a * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext x
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
    rw [(h1.exp.const_mul (a ^ k)).deriv, pow_succ]; ring

/-- **Univariate positive witness.** For every $k \in \mathbb{N}$ and $a \in \mathbb{R}$,
$\int_{\mathbb{R}} H_k(x)\,e^{a x}\,d\gamma(x) = a^k e^{a^2 / 2}$. -/
theorem integral_hermite_mul_exp_mul_gaussianReal (k : ℕ) (a : ℝ) :
    ∫ x, aeval x (hermite k) * Real.exp (a * x) ∂(gaussianReal 0 1) =
      a ^ k * Real.exp (a ^ 2 / 2) := by
  have hcd : ContDiff ℝ k (fun x : ℝ ↦ Real.exp (a * x)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le (by exact_mod_cast le_top)
  have hgrow : ∀ j ≤ k, ∃ C ≥ 0, ∀ x,
      |iteratedDeriv j (fun t : ℝ ↦ Real.exp (a * t)) x| ≤ C * Real.exp (C * |x|) := fun j _ ↦ by
    refine ⟨max (|a| ^ j) |a|, le_trans (abs_nonneg a) (le_max_right _ _), fun x ↦ ?_⟩
    rw [iteratedDeriv_exp_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (le_trans (abs_nonneg a) (le_max_right _ _))
    calc a * x ≤ |a * x| := le_abs_self _
      _ = |a| * |x| := abs_mul a x
      _ ≤ max (|a| ^ j) |a| * |x| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg x)
  rw [integral_hermite_mul_eq_integral_iteratedDeriv_gaussianReal k hcd hgrow,
    iteratedDeriv_exp_mul, integral_const_mul]
  have hmgf := mgf_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (X := fun x : ℝ ↦ x)
    (p := gaussianReal 0 1) (by simp) a
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
  rw [hmgf]

private lemma coordPartial_exp_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    coordPartial i (fun x : ι → ℝ ↦ Real.exp (∑ j : ι, a j * x j)) =
      fun x : ι → ℝ ↦ a i * Real.exp (∑ j : ι, a j * x j) := by
  ext x; rw [coordPartial_eq_deriv_update]
  let c : ℝ := ∑ j ∈ Finset.univ.erase i, a j * x j
  have hfun : (fun t : ℝ ↦ Real.exp (∑ j : ι, a j * Function.update x i t j)) =
      fun t : ℝ ↦ Real.exp (a i * t + c) := by
    ext t; congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j * Function.update x i t j)
      (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ a i * t + c) (a i) (x i) := by
    simpa using ((hasDerivAt_id (x i)).const_mul (a i)).add_const c
  have hsum_eq : a i * x i + c = ∑ j : ι, a j * x j :=
    Finset.add_sum_erase Finset.univ (fun j ↦ a j * x j) (Finset.mem_univ i)
  rw [h1.exp.deriv, hsum_eq, mul_comm]

private lemma contDiff_exp_linear {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ContDiff ℝ ∞ (fun x : ι → ℝ ↦ Real.exp (∑ j : ι, a j * x j)) :=
  Real.contDiff_exp.comp (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) j))

private lemma list_prod_flatMap {α β : Type*} [CommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma multiCoordPartial_exp_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (α : ι → ℕ) :
    multiCoordPartial α (fun x : ι → ℝ ↦ Real.exp (∑ j : ι, a j * x j)) =
      fun x : ι → ℝ ↦ (∏ j : ι, a j ^ α j) * Real.exp (∑ j : ι, a j * x j) := by
  have hlist : ∀ l : List ι,
      listCoordPartial l (fun x : ι → ℝ ↦ Real.exp (∑ j : ι, a j * x j)) =
        fun x : ι → ℝ ↦ (l.map a).prod * Real.exp (∑ j : ι, a j * x j) := by
    intro l; induction l with
    | nil => simp
    | cons i t ih =>
      rw [listCoordPartial_cons, ih]; ext x
      have hcd : Differentiable ℝ (fun y : ι → ℝ ↦ Real.exp (∑ j : ι, a j * y j)) :=
        (contDiff_exp_linear a).differentiable (by simp)
      rw [coordPartial_mul_of_differentiableAt i (differentiableAt_const _) (hcd x),
        coordPartial_const, zero_mul, zero_add, coordPartial_exp_linear, List.map_cons,
        List.prod_cons]
      ring
  rw [multiCoordPartial_def, hlist]; ext x; congr 1
  rw [multiIndexList_def, List.map_flatMap, list_prod_flatMap]
  simp only [List.map_replicate, List.prod_replicate, List.map_ofFn, Function.comp_def,
    List.prod_ofFn]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl

/-- **Multivariate positive witness on `Fin 2 → ℝ`.** For every multi-index
$\alpha : \mathrm{Fin}\,2 \to \mathbb{N}$ and $a : \mathrm{Fin}\,2 \to \mathbb{R}$,
$$\int_{\mathbb{R}^2} \mathbf{H}_\alpha(x)\,\exp\Bigl(\sum_{i} a_i x_i\Bigr)\,d\gamma^2(x)
  = \Bigl(\prod_{i} a_i^{\alpha_i}\Bigr) \exp\Bigl(\frac{1}{2}\sum_{i} a_i^2\Bigr).$$ -/
theorem integral_hermiteProd_mul_exp_linear_fin2 (α : Fin 2 → ℕ) (a : Fin 2 → ℝ) :
    ∫ x : Fin 2 → ℝ, hermiteProd α x * Real.exp (∑ i : Fin 2, a i * x i) ∂γ^[Fin 2] =
      (∏ i : Fin 2, a i ^ α i) * Real.exp ((1 / 2 : ℝ) * ∑ i : Fin 2, (a i) ^ 2) := by
  have hcd : ContDiff ℝ ((∑ i : Fin 2, α i : ℕ))
      (fun x : Fin 2 → ℝ ↦ Real.exp (∑ i : Fin 2, a i * x i)) :=
    (contDiff_exp_linear a).of_le (by exact_mod_cast le_top)
  have hgrow : ∀ η : Fin 2 → ℕ, (∀ i, η i ≤ α i) →
      ∃ C ≥ 0, ∀ x : Fin 2 → ℝ,
        |multiCoordPartial η (fun y ↦ Real.exp (∑ i : Fin 2, a i * y i)) x| ≤
          C * Real.exp (C * ∑ i : Fin 2, |x i|) := fun η _ ↦ by
    let M : ℝ := max (|∏ i : Fin 2, a i ^ η i|) (∑ i : Fin 2, |a i|)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨M, hM0, fun x ↦ ?_⟩
    rw [multiCoordPartial_exp_linear, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hM0
    calc ∑ i : Fin 2, a i * x i
        ≤ ∑ i : Fin 2, |a i * x i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin 2, |a i| * |x i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin 2, (∑ j : Fin 2, |a j|) * |x i| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)) (abs_nonneg _)
      _ = (∑ j : Fin 2, |a j|) * ∑ i : Fin 2, |x i| := (Finset.mul_sum _ _ _).symm
      _ ≤ M * ∑ i : Fin 2, |x i| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [integral_hermiteProd_mul_eq_integral_multiCoordPartial_pi_gaussianReal_sum α hcd hgrow,
    multiCoordPartial_exp_linear, integral_const_mul]
  congr 1
  have hprod : (fun x : Fin 2 → ℝ ↦ Real.exp (∑ i : Fin 2, a i * x i)) =
      fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, Real.exp (a i * x i) := by
    ext x; rw [Real.exp_sum]
  rw [hprod, integral_fintype_prod_eq_prod (f := fun (i : Fin 2) (t : ℝ) ↦ Real.exp (a i * t))]
  have h1d : ∀ i : Fin 2, ∫ t : ℝ, Real.exp (a i * t) ∂(gaussianReal 0 1) =
      Real.exp ((a i) ^ 2 / 2) := fun i ↦ by
    have hmgf := mgf_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (X := fun t : ℝ ↦ t)
      (p := gaussianReal 0 1) (by simp) (a i)
    simpa only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] using hmgf
  simp_rw [h1d, ← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Growth sharpness counterexample.** The smooth function $f(x) = \exp(x^2 / 2)$ belongs to
$C^\infty(\mathbb{R})$, yet is not integrable with respect to the standard Gaussian measure
$\mathcal{N}(0, 1)$, showing that the exponential-growth assumption cannot be weakened to
quadratic-exponential growth $\exp(x^2 / 2)$. -/
theorem not_integrable_exp_half_sq_gaussianReal :
    ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) ∧
      ¬ Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) (gaussianReal 0 1) := by
  refine ⟨Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2), fun hint ↦ ?_⟩
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    at hint
  have hconst : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 2)) =
      fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ := by
    ext x
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
      ← Real.exp_add]
    have hsum : -(x ^ 2) / 2 + x ^ 2 / 2 = 0 := by ring
    rw [hsum, Real.exp_zero, mul_one]
  rw [hconst, integrable_const_iff] at hint
  have hpos : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  rcases hint with hzero | hfin
  · exact hpos hzero
  · exact absurd hfin.measure_univ_lt_top (by simp)

end Witnesses

end ProbabilityTheory
