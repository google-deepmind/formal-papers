module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Topology.Algebra.Module.Matrix

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Coordinate and Matrix Conjugate Wirtinger Gradient Calculus

This module develops coordinate Wirtinger and conjugate Wirtinger gradients for real-valued
functions on finite complex coordinate spaces `ι → ℂ`, real Fréchet derivatives for complex
matrix operations in the `ℓ²` operator norm (`Matrix.Norms.L2Operator` and
`Matrix.l2OpNormedAlgebraReal`), and closed-form conjugate Wirtinger gradients for Hermitian
quadratic-trace and regularized resolvent-trace matrix functionals.

## Main definitions

* `Matrix.conjWirtingerGrad`: coordinate conjugate Wirtinger gradient
  `i ↦ \bar{∂}(↑f)(θ)(e_i)` for `f : (ι → ℂ) → ℝ`.
* `Matrix.wirtingerGrad`: coordinate Wirtinger gradient
  `i ↦ ∂(↑f)(θ)(e_i)` for `f : (ι → ℂ) → ℝ`.
* `Matrix.diagonalCLM`, `Matrix.conjTransposeCLM`, `Matrix.traceCLM`: bounded `ℝ`-linear maps on
  finite complex matrices under the `ℓ²` operator norm.

## Main results

* `Matrix.wirtingerGrad_eq_star_conjWirtingerGrad`,
  `Matrix.conjWirtingerGrad_of_hasFDerivAt`,
  `Matrix.fderiv_ofReal_apply_eq_two_re_sum_conjWirtingerGrad`,
  `Matrix.fderiv_ofReal_apply_neg_conjWirtingerGrad`: conjugation symmetry, chain rule from
  Fréchet derivatives, directional recovery `Df(θ)(h) = 2 \mathrm{Re} ∑_i \bar{∂}_i f(θ) \bar{h}_i`,
  and steepest-descent property of `-conjWirtingerGrad f θ`.
* `Matrix.conjWirtingerGrad_const`, `Matrix.conjWirtingerGrad_add`,
  `Matrix.conjWirtingerGrad_sub`, `Matrix.conjWirtingerGrad_neg`,
  `Matrix.conjWirtingerGrad_const_smul`, `Matrix.conjWirtingerGrad_sum`,
  `Matrix.conjWirtingerGrad_mul`, `Matrix.conjWirtingerGrad_div`: coordinate conjugate
  Wirtinger gradient calculus rules for real-valued functions.
* `Matrix.hasFDerivAt_diagonal`, `Matrix.hasFDerivAt_conjTranspose`, `Matrix.hasFDerivAt_trace`,
  `Matrix.hasFDerivAt_matrix_inv`, `Matrix.hasFDerivAt_hermitian_quad_form`: real Fréchet
  derivatives of complex matrix operations.
* `Matrix.differentiableAt_re_trace_hermitian_quad`,
  `Matrix.conjWirtingerGrad_re_trace_hermitian_quad`: differentiability and conjugate Wirtinger
  gradient `Matrix.diag (Aᴴ * R * G θ * W * Wᴴ * Cᴴ)` for Hermitian quadratic-trace functionals.
* `Matrix.isUnit_smul_quad_add_smul_one`, `Matrix.differentiableAt_re_trace_quad_inv_quad`,
  `Matrix.conjWirtingerGrad_re_trace_quad_inv_quad`: invertibility, differentiability, and
  conjugate Wirtinger gradient for regularized resolvent-trace functionals.
* `Matrix.exists_conjWirtingerGrad_quad_ne_swapped_fin_two`,
  `Matrix.exists_conjWirtingerGrad_zero_at_zero_fin_two`,
  `Matrix.exists_conjWirtingerGrad_resolvent_zero_at_zero_fin_two`: concrete `Fin 2`
  factor-ordering sharpness and critical-point witnesses.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Channel Estimation for Stacked Intelligent Metasurfaces in Rician Fading Channels*,
  arXiv:2502.12692 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex ComplexConjugate TauCeti

namespace Matrix

section CoordinateWirtinger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate conjugate Wirtinger gradient `∇_{\bar z} f(θ)` of a real-valued function on
`ι → ℂ`, whose `i`-th coordinate is `\bar{∂}(↑f)(θ)(e_i)`. -/
@[expose] def conjWirtingerGrad (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) (i : ι) : ℂ :=
  conjWirtingerDeriv (fun z ↦ (f z : ℂ)) θ (Pi.single i 1)

/-- Coordinate Wirtinger gradient `∇_z f(θ)` of a real-valued function on `ι → ℂ`, whose `i`-th
coordinate is `∂(↑f)(θ)(e_i)`. -/
@[expose] def wirtingerGrad (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) (i : ι) : ℂ :=
  wirtingerDeriv (fun z ↦ (f z : ℂ)) θ (Pi.single i 1)

/-- Definitional expansion of `Matrix.conjWirtingerGrad`. -/
theorem conjWirtingerGrad_def (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) :
    conjWirtingerGrad f θ =
      fun i ↦ conjWirtingerDeriv (fun z ↦ (f z : ℂ)) θ (Pi.single i 1) :=
  rfl

/-- Coordinate evaluation of `Matrix.conjWirtingerGrad`. -/
@[simp, grind =]
theorem conjWirtingerGrad_apply (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) (i : ι) :
    conjWirtingerGrad f θ i = conjWirtingerDeriv (fun z ↦ (f z : ℂ)) θ (Pi.single i 1) :=
  rfl

/-- Definitional expansion of `Matrix.wirtingerGrad`. -/
theorem wirtingerGrad_def (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) :
    wirtingerGrad f θ =
      fun i ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) θ (Pi.single i 1) :=
  rfl

/-- Coordinate evaluation of `Matrix.wirtingerGrad`. -/
@[simp, grind =]
theorem wirtingerGrad_apply (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) (i : ι) :
    wirtingerGrad f θ i = wirtingerDeriv (fun z ↦ (f z : ℂ)) θ (Pi.single i 1) :=
  rfl

/-- For a real-valued function `f`, the coordinate Wirtinger gradient is the complex conjugate of
the coordinate conjugate Wirtinger gradient. -/
theorem wirtingerGrad_eq_star_conjWirtingerGrad (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) (i : ι) :
    wirtingerGrad f θ i = star (conjWirtingerGrad f θ i) := by
  rw [wirtingerGrad_apply, conjWirtingerGrad_apply, conjWirtingerDeriv_ofReal_comp_apply,
    ← Complex.star_def, star_star]

/-- For a real-valued function `f`, the coordinate conjugate Wirtinger gradient is the complex
conjugate of the coordinate Wirtinger gradient. -/
theorem conjWirtingerGrad_eq_star_wirtingerGrad (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) (i : ι) :
    conjWirtingerGrad f θ i = star (wirtingerGrad f θ i) := by
  rw [wirtingerGrad_eq_star_conjWirtingerGrad, star_star]

/-- General chain rule computing `Matrix.conjWirtingerGrad` from a real Fréchet derivative of
`z ↦ (f z : ℂ)`. -/
theorem conjWirtingerGrad_of_hasFDerivAt {f : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    {L : (ι → ℂ) →L[ℝ] ℂ} (hL : HasFDerivAt (fun z ↦ (f z : ℂ)) L θ) (i : ι) :
    conjWirtingerGrad f θ i =
      (2 : ℂ)⁻¹ * (L (Pi.single i 1) + Complex.I * L (Complex.I • Pi.single i 1)) := by
  rw [conjWirtingerGrad_apply, conjWirtingerDeriv_apply, hL.fderiv]
  simp [smul_eq_mul]

/-- General chain rule computing `Matrix.conjWirtingerGrad` from a real Fréchet derivative of
`f : (ι → ℂ) → ℝ`. -/
theorem conjWirtingerGrad_of_hasFDerivAt_real {f : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    {L : (ι → ℂ) →L[ℝ] ℝ} (hL : HasFDerivAt f L θ) (i : ι) :
    conjWirtingerGrad f θ i =
      (2 : ℂ)⁻¹ * ((L (Pi.single i 1) : ℂ) +
        Complex.I * (L (Complex.I • Pi.single i 1) : ℂ)) :=
  conjWirtingerGrad_of_hasFDerivAt (Complex.ofRealCLM.hasFDerivAt.comp θ hL) i

/-- Chain rule computing `Matrix.conjWirtingerGrad` of `z ↦ (Φ z).re` from a real Fréchet
derivative of `Φ : (ι → ℂ) → ℂ`. -/
theorem conjWirtingerGrad_re_of_hasFDerivAt {Φ : (ι → ℂ) → ℂ} {θ : ι → ℂ}
    {Φ' : (ι → ℂ) →L[ℝ] ℂ} (hΦ : HasFDerivAt Φ Φ' θ) (i : ι) :
    conjWirtingerGrad (fun z ↦ (Φ z).re) θ i =
      (2 : ℂ)⁻¹ * (((Φ' (Pi.single i 1)).re : ℂ) +
        Complex.I * ((Φ' (Complex.I • Pi.single i 1)).re : ℂ)) :=
  conjWirtingerGrad_of_hasFDerivAt_real (Complex.reCLM.hasFDerivAt.comp θ hΦ) i

/-- **Real Fréchet derivative recovery identity**: for real-differentiable `f : (ι → ℂ) → ℝ`,
`fderiv ℝ f θ h = 2 * (∑ i : ι, conjWirtingerGrad f θ i * star (h i)).re`. -/
theorem fderiv_ofReal_apply_eq_two_re_sum_conjWirtingerGrad {f : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) (h : ι → ℂ) :
    fderiv ℝ f θ h = 2 * (∑ i : ι, conjWirtingerGrad f θ i * star (h i)).re := by
  let g : (ι → ℂ) → ℂ := fun z ↦ (f z : ℂ)
  have hg : HasFDerivAt g (Complex.ofRealCLM.comp (fderiv ℝ f θ)) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp θ hf.hasFDerivAt
  have hh : h = ∑ i : ι, h i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  have hw : wirtingerDeriv g θ h = ∑ i : ι, h i * star (conjWirtingerGrad f θ i) := by
    conv_lhs => rw [hh]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(wirtingerDeriv g θ).map_smul, smul_eq_mul, ← wirtingerGrad_apply,
      wirtingerGrad_eq_star_conjWirtingerGrad]
  have hcw : conjWirtingerDeriv g θ h = ∑ i : ι, star (h i) * conjWirtingerGrad f θ i := by
    conv_lhs => rw [hh]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(conjWirtingerDeriv g θ).map_smulₛₗ, ← Complex.star_def, smul_eq_mul,
      ← conjWirtingerGrad_apply]
  have hsum : (fderiv ℝ f θ h : ℂ) =
      ∑ i : ι, (h i * star (conjWirtingerGrad f θ i) + conjWirtingerGrad f θ i * star (h i)) := by
    have hfd : (fderiv ℝ f θ h : ℂ) = fderiv ℝ g θ h := by
      simpa using (DFunLike.congr_fun hg.fderiv h).symm
    rw [hfd, ← wirtingerDeriv_add_conjWirtingerDeriv g θ h, hw, hcw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hre := congrArg Complex.re hsum
  simp only [Complex.ofReal_re] at hre
  rw [hre, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Evaluating the real Fréchet differential in the direction `-conjWirtingerGrad f θ` gives
`-2 * ∑ i, ‖conjWirtingerGrad f θ i‖ ^ 2`. -/
theorem fderiv_ofReal_apply_neg_conjWirtingerGrad {f : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) :
    fderiv ℝ f θ (-conjWirtingerGrad f θ) = -2 * ∑ i : ι, ‖conjWirtingerGrad f θ i‖ ^ 2 := by
  rw [fderiv_ofReal_apply_eq_two_re_sum_conjWirtingerGrad hf]
  have hterm : ∀ i : ι, (conjWirtingerGrad f θ i * star (-conjWirtingerGrad f θ i)).re =
      -(‖conjWirtingerGrad f θ i‖ ^ 2) := by
    intro i
    rw [star_neg, mul_neg, Complex.neg_re, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Pi.neg_apply, Complex.re_sum, hterm, Finset.sum_neg_distrib]
  ring

/-- The negative conjugate Wirtinger gradient `-conjWirtingerGrad f θ` is a descent direction
(`fderiv ℝ f θ (-conjWirtingerGrad f θ) ≤ 0`). -/
theorem fderiv_ofReal_apply_neg_conjWirtingerGrad_nonpos {f : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) :
    fderiv ℝ f θ (-conjWirtingerGrad f θ) ≤ 0 := by
  rw [fderiv_ofReal_apply_neg_conjWirtingerGrad hf]
  have hnonneg : 0 ≤ ∑ i : ι, ‖conjWirtingerGrad f θ i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

/-- The conjugate Wirtinger gradient of a real constant function vanishes. -/
theorem conjWirtingerGrad_const (c : ℝ) (θ : ι → ℂ) :
    conjWirtingerGrad (fun _ ↦ c) θ = 0 := by
  ext i
  rw [conjWirtingerGrad_apply, conjWirtingerDeriv_apply]
  simp

/-- Additivity of `Matrix.conjWirtingerGrad` on real-differentiable functions. -/
theorem conjWirtingerGrad_add {f g : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    conjWirtingerGrad (fun z ↦ f z + g z) θ =
      conjWirtingerGrad f θ + conjWirtingerGrad g θ := by
  ext i
  have hfun : (fun z : ι → ℂ ↦ ((f z + g z : ℝ) : ℂ)) =
      (fun z ↦ (f z : ℂ)) + (fun z ↦ (g z : ℂ)) := by
    ext z
    simp
  have h := DFunLike.congr_fun
    (conjWirtingerDeriv_add hf.ofReal_comp hg.ofReal_comp) (Pi.single i 1)
  rw [Pi.add_apply, conjWirtingerGrad_apply, conjWirtingerGrad_apply, conjWirtingerGrad_apply,
    hfun, h]
  rfl

/-- Subtractivity of `Matrix.conjWirtingerGrad` on real-differentiable functions. -/
theorem conjWirtingerGrad_sub {f g : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    conjWirtingerGrad (fun z ↦ f z - g z) θ =
      conjWirtingerGrad f θ - conjWirtingerGrad g θ := by
  ext i
  have hfun : (fun z : ι → ℂ ↦ ((f z - g z : ℝ) : ℂ)) =
      (fun z ↦ (f z : ℂ)) - (fun z ↦ (g z : ℂ)) := by
    ext z
    simp
  have h := DFunLike.congr_fun
    (conjWirtingerDeriv_sub hf.ofReal_comp hg.ofReal_comp) (Pi.single i 1)
  rw [Pi.sub_apply, conjWirtingerGrad_apply, conjWirtingerGrad_apply, conjWirtingerGrad_apply,
    hfun, h]
  rfl

/-- Negation commutes with `Matrix.conjWirtingerGrad`. -/
theorem conjWirtingerGrad_neg (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) :
    conjWirtingerGrad (fun z ↦ -f z) θ = -conjWirtingerGrad f θ := by
  ext i
  have hfun : (fun z : ι → ℂ ↦ ((-f z : ℝ) : ℂ)) = -(fun z : ι → ℂ ↦ (f z : ℂ)) := by
    ext z
    simp
  rw [Pi.neg_apply, conjWirtingerGrad_apply, conjWirtingerGrad_apply, hfun,
    conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, fderiv_neg]
  simp only [neg_apply, smul_eq_mul]
  ring

/-- Real scalar multiplication commutes with `Matrix.conjWirtingerGrad`. -/
theorem conjWirtingerGrad_const_smul (c : ℝ) (f : (ι → ℂ) → ℝ) (θ : ι → ℂ) :
    conjWirtingerGrad (fun z ↦ c * f z) θ = c • conjWirtingerGrad f θ := by
  ext i
  have hfun : (fun z : ι → ℂ ↦ ((c * f z : ℝ) : ℂ)) = (c : ℂ) • (fun z : ι → ℂ ↦ (f z : ℂ)) := by
    ext z
    simp
  rw [Pi.smul_apply, conjWirtingerGrad_apply, conjWirtingerGrad_apply, hfun,
    conjWirtingerDeriv_const_smul]
  simp [Complex.real_smul]

/-- Finite sums commute with `Matrix.conjWirtingerGrad` on real-differentiable functions. -/
theorem conjWirtingerGrad_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → ℂ) → ℝ) {θ : ι → ℂ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) θ) :
    conjWirtingerGrad (fun z ↦ ∑ k ∈ s, f k z) θ = ∑ k ∈ s, conjWirtingerGrad (f k) θ := by
  ext i
  have hfun : (fun z : ι → ℂ ↦ ((∑ k ∈ s, f k z : ℝ) : ℂ)) =
      fun z : ι → ℂ ↦ ∑ k ∈ s, (f k z : ℂ) := by
    ext z
    simp
  have h := DFunLike.congr_fun
    (conjWirtingerDeriv_fun_sum fun k hk ↦ (hf k hk).ofReal_comp) (Pi.single i 1)
  have hsum : ∀ (t : Finset κ) (L : κ → (ι → ℂ) →L⋆[ℂ] ℂ),
      (∑ k ∈ t, L k) (Pi.single i 1) = ∑ k ∈ t, L k (Pi.single i 1) := by
    intro t L
    induction t using Finset.cons_induction_on with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  rw [conjWirtingerGrad_apply, hfun, h, hsum, Finset.sum_apply]
  rfl

/-- Product rule for `Matrix.conjWirtingerGrad` on real-differentiable functions. -/
theorem conjWirtingerGrad_mul {f g : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    conjWirtingerGrad (fun z ↦ f z * g z) θ =
      f θ • conjWirtingerGrad g θ + g θ • conjWirtingerGrad f θ := by
  ext i
  have hfun : (fun z : ι → ℂ ↦ ((f z * g z : ℝ) : ℂ)) =
      fun z : ι → ℂ ↦ (f z : ℂ) * (g z : ℂ) := by
    ext z
    simp
  have h := DFunLike.congr_fun
    (conjWirtingerDeriv_fun_mul hf.ofReal_comp hg.ofReal_comp) (Pi.single i 1)
  rw [conjWirtingerGrad_apply, hfun, h]
  simp [Complex.real_smul]

/-- Coordinatewise quotient rule for `Matrix.conjWirtingerGrad` on real-differentiable
functions. -/
theorem conjWirtingerGrad_div_apply {f g : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (hg0 : g θ ≠ 0) (i : ι) :
    conjWirtingerGrad (fun z ↦ f z / g z) θ i =
      (g θ • conjWirtingerGrad f θ i - f θ • conjWirtingerGrad g θ i) / ((g θ : ℂ) ^ 2) := by
  let fc : (ι → ℂ) → ℂ := fun z ↦ (f z : ℂ)
  let gc : (ι → ℂ) → ℂ := fun z ↦ (g z : ℂ)
  have hfc : HasFDerivAt fc (fderiv ℝ fc θ) θ := hf.ofReal_comp.hasFDerivAt
  have hgc : HasFDerivAt gc (fderiv ℝ gc θ) θ := hg.ofReal_comp.hasFDerivAt
  have hgc0 : gc θ ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have hinv : HasFDerivAt (fun z ↦ (gc z)⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(gc θ ^ 2)⁻¹)).restrictScalars ℝ).comp
        (fderiv ℝ gc θ)) θ :=
    ((hasFDerivAt_inv hgc0).restrictScalars ℝ).comp θ hgc
  have hdiv : HasFDerivAt (fun z ↦ ((f z / g z : ℝ) : ℂ))
      (fc θ • (((ContinuousLinearMap.toSpanSingleton ℂ (-(gc θ ^ 2)⁻¹)).restrictScalars ℝ).comp
        (fderiv ℝ gc θ)) + (gc θ)⁻¹ • fderiv ℝ fc θ) θ := by
    have hmul := hfc.mul hinv
    have hfun : (fun z : ι → ℂ ↦ ((f z / g z : ℝ) : ℂ)) = fc * (fun z ↦ (gc z)⁻¹) := by
      ext z
      simp [fc, gc, div_eq_mul_inv]
    simpa only [hfun] using hmul
  rw [conjWirtingerGrad_of_hasFDerivAt hdiv i, conjWirtingerGrad_apply, conjWirtingerGrad_apply,
    conjWirtingerDeriv_apply, conjWirtingerDeriv_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Complex.real_smul, fc, gc]
  have hg0' : (g θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  field_simp [hg0']
  ring

/-- Quotient rule for `Matrix.conjWirtingerGrad` on real-differentiable functions. -/
theorem conjWirtingerGrad_div {f g : (ι → ℂ) → ℝ} {θ : ι → ℂ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (hg0 : g θ ≠ 0) :
    conjWirtingerGrad (fun z ↦ f z / g z) θ =
      ((g θ : ℂ) ^ 2)⁻¹ • (g θ • conjWirtingerGrad f θ - f θ • conjWirtingerGrad g θ) := by
  ext i
  rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    conjWirtingerGrad_div_apply hf hg hg0 i, div_eq_inv_mul, smul_eq_mul]

end CoordinateWirtinger

end Matrix

namespace Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance matrixComplexNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

section MatrixFDeriv

/-- The diagonal embedding `θ ↦ Matrix.diagonal θ` as a continuous `ℝ`-linear map under the
`ℓ²` operator norm. -/
@[expose] def diagonalCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ℂ) →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.diagonal
      map_add' := fun u v ↦ (Matrix.diagonal_add u v).symm
      map_smul' := fun r u ↦ by
        ext i j
        simp [Matrix.diagonal_apply, Complex.real_smul] }
    1
    (fun v ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_diagonal v).le)

/-- Evaluation of `Matrix.diagonalCLM`. -/
@[simp, grind =]
theorem diagonalCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    diagonalCLM ι v = Matrix.diagonal v :=
  rfl

/-- Real Fréchet derivative of `θ ↦ Matrix.diagonal θ`. -/
theorem hasFDerivAt_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℂ) :
    HasFDerivAt (Matrix.diagonal : (ι → ℂ) → Matrix ι ι ℂ) (diagonalCLM ι) θ :=
  (diagonalCLM ι).hasFDerivAt

/-- Conjugate transposition `M ↦ Mᴴ` as a continuous `ℝ`-linear map under the `ℓ²` operator
norm. -/
@[expose] def conjTransposeCLM (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    Matrix m n ℂ →L[ℝ] Matrix n m ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose
      map_add' := fun A B ↦ Matrix.conjTranspose_add A B
      map_smul' := fun r A ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.real_smul] }
    1
    (fun A ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_conjTranspose A).le)

/-- Evaluation of `Matrix.conjTransposeCLM`. -/
@[simp, grind =]
theorem conjTransposeCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) : conjTransposeCLM m n M = Mᴴ :=
  rfl

/-- Real Fréchet derivative of `M ↦ Mᴴ`. -/
theorem hasFDerivAt_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) :
    HasFDerivAt (Matrix.conjTranspose : Matrix m n ℂ → Matrix n m ℂ) (conjTransposeCLM m n) M :=
  (conjTransposeCLM m n).hasFDerivAt

/-- Composing a real-differentiable matrix-valued function with conjugate transposition. -/
theorem _root_.HasFDerivAt.conjTranspose {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : E → Matrix m n ℂ} {f' : E →L[ℝ] Matrix m n ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun z ↦ (f z)ᴴ) ((conjTransposeCLM m n).comp f') x :=
  (hasFDerivAt_conjTranspose (f x)).comp x hf

/-- Matrix trace `M ↦ M.trace` as a continuous `ℝ`-linear map under the `ℓ²` operator norm. -/
@[expose] def traceCLM (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := fun A B ↦ Matrix.trace_add A B
      map_smul' := fun r A ↦ by simp [Matrix.trace_smul] }
    (Fintype.card n : ℝ)
    (fun A ↦ Matrix.norm_trace_le_card_mul_l2_opNorm A)

/-- Evaluation of `Matrix.traceCLM`. -/
@[simp, grind =]
theorem traceCLM_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    traceCLM n M = M.trace :=
  rfl

/-- Real Fréchet derivative of `M ↦ M.trace`. -/
theorem hasFDerivAt_trace {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    HasFDerivAt (Matrix.trace : Matrix n n ℂ → ℂ) (traceCLM n) M :=
  (traceCLM n).hasFDerivAt

/-- Composing a real-differentiable square-matrix-valued function with `Matrix.trace`. -/
theorem _root_.HasFDerivAt.trace {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    {f : E → Matrix n n ℂ} {f' : E →L[ℝ] Matrix n n ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun z ↦ (f z).trace) ((traceCLM n).comp f') x :=
  (hasFDerivAt_trace (f x)).comp x hf

/-- Rectangular complex matrix multiplication is a bounded `ℝ`-bilinear map under the `ℓ²`
operator norm. -/
theorem isBoundedBilinearMap_matrix_mul {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] :
    IsBoundedBilinearMap ℝ (fun p : Matrix m n ℂ × Matrix n k ℂ ↦ p.1 * p.2) where
  add_left _ _ _ := Matrix.add_mul _ _ _
  smul_left _ _ _ := Matrix.smul_mul _ _ _
  add_right _ _ _ := Matrix.mul_add _ _ _
  smul_right _ _ _ := Matrix.mul_smul _ _ _
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using Matrix.l2_opNorm_mul A B⟩

/-- Real Fréchet derivative of a product of two real-differentiable matrix-valued maps. -/
theorem _root_.HasFDerivAt.matrix_mul {E m n k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Fintype n] [Finite k]
    {f : E → Matrix m n ℂ} {g : E → Matrix n k ℂ}
    {f' : E →L[ℝ] Matrix m n ℂ} {g' : E →L[ℝ] Matrix n k ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun z ↦ f z * g z)
      ((mulLeftLinearMap k ℝ (f x)).toContinuousLinearMap.comp g' +
        (mulRightLinearMap m ℝ (g x)).toContinuousLinearMap.comp f') x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite k
  classical
  refine ((isBoundedBilinearMap_matrix_mul.hasFDerivAt (f x, g x)).comp x
    (hf.prodMk hg)).congr_fderiv ?_
  ext h
  simp [IsBoundedBilinearMap.deriv_apply]

/-- Real Fréchet derivative of complex matrix inversion `X ↦ X⁻¹` at an invertible matrix `X`,
with differential `H ↦ -X⁻¹ * H * X⁻¹`. -/
theorem hasFDerivAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : IsUnit X) :
    HasFDerivAt (fun Y : Matrix n n ℂ ↦ Y⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) X⁻¹ X⁻¹) X := by
  obtain ⟨u, rfl⟩ := hX
  have hfun : (fun Y : Matrix n n ℂ ↦ Y⁻¹) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  have hinv : (↑u⁻¹ : Matrix n n ℂ) = (↑u : Matrix n n ℂ)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  simpa only [hfun, hinv] using hasFDerivAt_ringInverse (𝕜 := ℝ) u

/-- Real Fréchet derivative of `(f z)⁻¹` for a matrix-valued map `f` invertible at `x`. -/
theorem _root_.HasFDerivAt.matrix_inv {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    {f : E → Matrix n n ℂ} {f' : E →L[ℝ] Matrix n n ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hx : IsUnit (f x)) :
    HasFDerivAt (fun z ↦ (f z)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (f x)⁻¹ (f x)⁻¹).comp f') x :=
  (hasFDerivAt_matrix_inv hx).comp x hf

/-- Real Fréchet derivative of the Hermitian-type quadratic form `z ↦ (B z)ᴴ * R * B z`. -/
theorem hasFDerivAt_hermitian_quad_form {E m k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B : E → Matrix m k ℂ} {B' : E →L[ℝ] Matrix m k ℂ} {θ : E}
    (hB : HasFDerivAt B B' θ) (R : Matrix m m ℂ) :
    HasFDerivAt (fun z ↦ (B z)ᴴ * R * B z)
      ((mulRightLinearMap k ℝ (R * B θ)).toContinuousLinearMap.comp
          ((conjTransposeCLM m k).comp B') +
        (mulLeftLinearMap k ℝ ((B θ)ᴴ * R)).toContinuousLinearMap.comp B') θ := by
  have h1 : HasFDerivAt (fun z ↦ (B z)ᴴ * R)
      ((mulRightLinearMap k ℝ R).toContinuousLinearMap.comp ((conjTransposeCLM m k).comp B')) θ :=
    (mulRightLinearMap k ℝ R).toContinuousLinearMap.hasFDerivAt.comp θ hB.conjTranspose
  refine (h1.matrix_mul hB).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    mulRightLinearMap_apply, mulLeftLinearMap_apply, conjTransposeCLM_apply, Matrix.mul_assoc]
  exact add_comm _ _

end MatrixFDeriv

section WirtingerFormulas

private theorem trace_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (T : Matrix ι ι ℂ) :
    (Matrix.diagonal d * T).trace = ∑ j : ι, d j * T j j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [hlj.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private theorem hasFDerivAt_affine_diagonal_mul {m ι k : Type*} [Finite m] [Fintype ι]
    [Finite k] [DecidableEq ι]
    (A : Matrix m ι ℂ) (C : Matrix ι k ℂ) (θ : ι → ℂ) :
    HasFDerivAt (fun z : ι → ℂ ↦ A * Matrix.diagonal z * C)
      ((mulRightLinearMap m ℝ C).toContinuousLinearMap.comp
        ((mulLeftLinearMap ι ℝ A).toContinuousLinearMap.comp (diagonalCLM ι))) θ := by
  have h1 : HasFDerivAt (fun z : ι → ℂ ↦ A * Matrix.diagonal z)
      ((mulLeftLinearMap ι ℝ A).toContinuousLinearMap.comp (diagonalCLM ι)) θ :=
    (mulLeftLinearMap ι ℝ A).toContinuousLinearMap.hasFDerivAt.comp θ (hasFDerivAt_diagonal θ)
  exact (mulRightLinearMap m ℝ C).toContinuousLinearMap.hasFDerivAt.comp θ h1

private theorem conjWirtingerGrad_re_trace_weighted_hermitian_quad
    {m n ι k : Type*} [Fintype m] [Fintype n] [Fintype ι] [Fintype k] [DecidableEq ι]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.IsHermitian) {K : Matrix k k ℂ} (hK : K.IsHermitian)
    {f : (ι → ℂ) → ℝ} {θ : ι → ℂ} {L : (ι → ℂ) →L[ℝ] ℝ}
    (hL : HasFDerivAt f L θ)
    (hL_eq : ∀ H : ι → ℂ, L H =
      ((K * (((A * Matrix.diagonal H * C * W)ᴴ * R * (A * Matrix.diagonal θ * C * W)) +
        ((A * Matrix.diagonal θ * C * W)ᴴ * R * (A * Matrix.diagonal H * C * W)))).trace).re) :
    Matrix.conjWirtingerGrad f θ =
      Matrix.diag (Aᴴ * R * (A * Matrix.diagonal θ * C) * W * K * Wᴴ * Cᴴ) := by
  classical
  let G : (ι → ℂ) → Matrix m n ℂ := fun z ↦ A * Matrix.diagonal z * C
  let T : Matrix ι ι ℂ := Aᴴ * R * G θ * W * K * Wᴴ * Cᴴ
  have hL_eval : ∀ H : ι → ℂ, L H = 2 * (∑ j : ι, star (H j) * T j j).re := by
    intro H
    rw [hL_eq H]
    let dB : Matrix m k ℂ := A * Matrix.diagonal H * C * W
    let B₀ : Matrix m k ℂ := G θ * W
    let M : Matrix k k ℂ := K * (dBᴴ * R * B₀)
    have hconj : (K * (B₀ᴴ * R * dB)).trace = star (M.trace) := by
      have hadj : (dBᴴ * R * B₀ * K)ᴴ = K * (B₀ᴴ * R * dB) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hK.eq, hR.eq, Matrix.mul_assoc]
      rw [← hadj, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
    have htr : (K * (dBᴴ * R * B₀ + B₀ᴴ * R * dB)).trace = M.trace + star (M.trace) := by
      rw [Matrix.mul_add, Matrix.trace_add, hconj]
    have hM : M.trace = ∑ j : ι, star (H j) * T j j := by
      have hdB : dBᴴ = Wᴴ * Cᴴ * Matrix.diagonal (star H) * Aᴴ := by
        simp only [dB, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
          Matrix.mul_assoc]
      have hcyc : M.trace = (Matrix.diagonal (star H) * T).trace := by
        have h1 : M = (K * Wᴴ * Cᴴ) * (Matrix.diagonal (star H) * (Aᴴ * R * G θ * W)) := by
          simp only [M, hdB, B₀, Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
        simp only [T, Matrix.mul_assoc]
      rw [hcyc, trace_diagonal_mul]
      simp only [Pi.star_apply]
    change ((K * (dBᴴ * R * B₀ + B₀ᴴ * R * dB)).trace).re = _
    rw [htr, hM]
    generalize ∑ j : ι, star (H j) * T j j = z
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  ext i
  rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hL i, Matrix.diag_apply]
  have he1 : L (Pi.single i 1) = 2 * (T i i).re := by
    rw [hL_eval (Pi.single i 1)]
    congr 2
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have heI : L (Complex.I • Pi.single i 1) = 2 * (T i i).im := by
    rw [hL_eval (Complex.I • Pi.single i 1)]
    have hsum : ∑ j : ι, star ((Complex.I • Pi.single i (1 : ℂ)) j) * T j j =
        -Complex.I * T i i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum]
    simp [Complex.mul_re]
  rw [he1, heI]
  dsimp only [T, G]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Real Fréchet derivative of the Hermitian quadratic-trace functional
`z ↦ ((Wᴴ * (G z)ᴴ * R * G z * W).trace).re` where `G z = A * Matrix.diagonal z * C`. -/
theorem hasFDerivAt_re_trace_hermitian_quad {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq m] [DecidableEq ι] [DecidableEq k]
    (A : Matrix m ι ℂ) (C : Matrix ι n ℂ) (W : Matrix n k ℂ) (R : Matrix m m ℂ) (θ : ι → ℂ) :
    HasFDerivAt
      (fun z : ι → ℂ ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
        (A * Matrix.diagonal z * C) * W).trace).re)
      (Complex.reCLM.comp ((traceCLM k).comp
        ((mulRightLinearMap k ℝ (R * (A * Matrix.diagonal θ * C * W))).toContinuousLinearMap.comp
          ((conjTransposeCLM m k).comp
            ((mulRightLinearMap m ℝ (C * W)).toContinuousLinearMap.comp
              ((mulLeftLinearMap ι ℝ A).toContinuousLinearMap.comp (diagonalCLM ι)))) +
          (mulLeftLinearMap k ℝ ((A * Matrix.diagonal θ * C * W)ᴴ * R)).toContinuousLinearMap.comp
            ((mulRightLinearMap m ℝ (C * W)).toContinuousLinearMap.comp
              ((mulLeftLinearMap ι ℝ A).toContinuousLinearMap.comp (diagonalCLM ι)))))) θ := by
  have hB : HasFDerivAt (fun z : ι → ℂ ↦ A * Matrix.diagonal z * C * W)
      ((mulRightLinearMap m ℝ (C * W)).toContinuousLinearMap.comp
        ((mulLeftLinearMap ι ℝ A).toContinuousLinearMap.comp (diagonalCLM ι))) θ := by
    simpa only [Matrix.mul_assoc] using hasFDerivAt_affine_diagonal_mul A (C * W) θ
  have hquad := hasFDerivAt_hermitian_quad_form hB R
  have hfun : (fun z : ι → ℂ ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
      (A * Matrix.diagonal z * C) * W).trace).re) =
      fun z : ι → ℂ ↦ (((A * Matrix.diagonal z * C * W)ᴴ * R *
        (A * Matrix.diagonal z * C * W)).trace).re := by
    ext z
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hfun]
  exact Complex.reCLM.hasFDerivAt.comp θ hquad.trace

/-- Differentiability of `z ↦ ((Wᴴ * (G z)ᴴ * R * G z * W).trace).re` over `ℝ`. -/
theorem differentiableAt_re_trace_hermitian_quad {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι]
    (A : Matrix m ι ℂ) (C : Matrix ι n ℂ) (W : Matrix n k ℂ) (R : Matrix m m ℂ) (θ : ι → ℂ) :
    DifferentiableAt ℝ
      (fun z : ι → ℂ ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
        (A * Matrix.diagonal z * C) * W).trace).re) θ := by
  classical
  exact (hasFDerivAt_re_trace_hermitian_quad A C W R θ).differentiableAt

/-- **Master Hermitian quadratic-trace Wirtinger gradient (Theorem A)**:
for `hR : R.IsHermitian` and `G θ := A * Matrix.diagonal θ * C`, the conjugate Wirtinger
gradient of `f θ := ((Wᴴ * (G θ)ᴴ * R * G θ * W).trace).re` is
`Matrix.diag (Aᴴ * R * G θ * W * Wᴴ * Cᴴ)`. -/
theorem conjWirtingerGrad_re_trace_hermitian_quad {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.IsHermitian) (θ : ι → ℂ) :
    Matrix.conjWirtingerGrad
      (fun z : ι → ℂ ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
        (A * Matrix.diagonal z * C) * W).trace).re) θ =
      Matrix.diag (Aᴴ * R * (A * Matrix.diagonal θ * C) * W * Wᴴ * Cᴴ) := by
  classical
  have h := conjWirtingerGrad_re_trace_weighted_hermitian_quad (A := A) (C := C) (W := W) hR
    (isHermitian_one : (1 : Matrix k k ℂ).IsHermitian)
    (hasFDerivAt_re_trace_hermitian_quad A C W R θ) (fun H ↦ by
      simp [Matrix.mul_assoc])
  simpa only [Matrix.mul_one] using h

/-- At `θ = 0`, the conjugate Wirtinger gradient of the Hermitian quadratic-trace functional
vanishes identically. -/
theorem conjWirtingerGrad_re_trace_hermitian_quad_zero {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.IsHermitian) :
    Matrix.conjWirtingerGrad
      (fun z : ι → ℂ ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
        (A * Matrix.diagonal z * C) * W).trace).re) 0 = 0 := by
  rw [conjWirtingerGrad_re_trace_hermitian_quad hR 0]
  simp

/-- Positivity of `q • Ψ + c • 1` when `R` is positive semidefinite, `0 ≤ q`, and `0 < c`, where
`Ψ = Wᴴ * Gᴴ * R * G * W`. -/
theorem posDef_smul_quad_add_smul_one {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Finite k] [DecidableEq ι] [DecidableEq k]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (θ : ι → ℂ) :
    (q • (Wᴴ * (A * Matrix.diagonal θ * C)ᴴ * R * (A * Matrix.diagonal θ * C) * W) +
      c • (1 : Matrix k k ℂ)).PosDef := by
  have hΨ :
      (Wᴴ * (A * Matrix.diagonal θ * C)ᴴ * R * (A * Matrix.diagonal θ * C) * W).PosSemidef := by
    have heq : Wᴴ * (A * Matrix.diagonal θ * C)ᴴ * R * (A * Matrix.diagonal θ * C) * W =
        (A * Matrix.diagonal θ * C * W)ᴴ * R * (A * Matrix.diagonal θ * C * W) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]
    exact hR.conjTranspose_mul_mul_same (A * Matrix.diagonal θ * C * W)
  have hqΨ : (q • (Wᴴ * (A * Matrix.diagonal θ * C)ᴴ * R *
      (A * Matrix.diagonal θ * C) * W)).PosSemidef := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hΨ.smul (RCLike.ofReal_nonneg.mpr hq)
  have hc1 : (c • (1 : Matrix k k ℂ)).PosDef := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hc)
  exact Matrix.PosDef.posSemidef_add hqΨ hc1

/-- Invertibility (`IsUnit`) of `q • Ψ + c • 1` for `R.PosSemidef`, `0 ≤ q`, and `0 < c`. -/
theorem isUnit_smul_quad_add_smul_one {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι] [DecidableEq k]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (θ : ι → ℂ) :
    IsUnit (q • (Wᴴ * (A * Matrix.diagonal θ * C)ᴴ * R * (A * Matrix.diagonal θ * C) * W) +
      c • (1 : Matrix k k ℂ)) :=
  (posDef_smul_quad_add_smul_one hR hq hc θ).isUnit

/-- Real Fréchet derivative of the regularized resolvent-trace functional
`g z := ((Ψ z * Q z * Ψ z).trace).re`, where `Ψ z = Wᴴ * (G z)ᴴ * R * G z * W` and
`Q z = (q • Ψ z + c • 1)⁻¹`. -/
theorem hasFDerivAt_re_trace_quad_inv_quad {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq m] [DecidableEq ι] [DecidableEq k]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (θ : ι → ℂ) :
    let G : (ι → ℂ) → Matrix m n ℂ := fun z ↦ A * Matrix.diagonal z * C
    let Ψ : (ι → ℂ) → Matrix k k ℂ := fun z ↦ Wᴴ * (G z)ᴴ * R * G z * W
    let Q : (ι → ℂ) → Matrix k k ℂ := fun z ↦ (q • Ψ z + c • (1 : Matrix k k ℂ))⁻¹
    let B' : (ι → ℂ) →L[ℝ] Matrix m k ℂ :=
      (mulRightLinearMap m ℝ (C * W)).toContinuousLinearMap.comp
        ((mulLeftLinearMap ι ℝ A).toContinuousLinearMap.comp (diagonalCLM ι))
    let Ψ' : (ι → ℂ) →L[ℝ] Matrix k k ℂ :=
      (mulRightLinearMap k ℝ (R * (G θ * W))).toContinuousLinearMap.comp
          ((conjTransposeCLM m k).comp B') +
        (mulLeftLinearMap k ℝ ((G θ * W)ᴴ * R)).toContinuousLinearMap.comp B'
    let Q' : (ι → ℂ) →L[ℝ] Matrix k k ℂ :=
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix k k ℂ) (Q θ) (Q θ)).comp (q • Ψ')
    HasFDerivAt (fun z : ι → ℂ ↦ ((Ψ z * Q z * Ψ z).trace).re)
      (Complex.reCLM.comp ((traceCLM k).comp
        ((mulLeftLinearMap k ℝ (Ψ θ * Q θ)).toContinuousLinearMap.comp Ψ' +
          (mulRightLinearMap k ℝ (Ψ θ)).toContinuousLinearMap.comp
            ((mulLeftLinearMap k ℝ (Ψ θ)).toContinuousLinearMap.comp Q' +
              (mulRightLinearMap k ℝ (Q θ)).toContinuousLinearMap.comp Ψ')))) θ := by
  intro G Ψ Q B' Ψ' Q'
  have hB : HasFDerivAt (fun z : ι → ℂ ↦ G z * W) B' θ := by
    simpa only [G, B', Matrix.mul_assoc] using hasFDerivAt_affine_diagonal_mul A (C * W) θ
  have hΨ : HasFDerivAt Ψ Ψ' θ := by
    have hfun : Ψ = fun z ↦ (G z * W)ᴴ * R * (G z * W) := by
      ext z
      simp only [Ψ, G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hfun]
    exact hasFDerivAt_hermitian_quad_form hB R
  have hM : HasFDerivAt (fun z : ι → ℂ ↦ q • Ψ z + c • (1 : Matrix k k ℂ)) (q • Ψ') θ :=
    (hΨ.const_smul q).add_const (c • (1 : Matrix k k ℂ))
  have hQ : HasFDerivAt Q Q' θ :=
    hM.matrix_inv (isUnit_smul_quad_add_smul_one hR hq hc θ)
  have hΨQ : HasFDerivAt (fun z : ι → ℂ ↦ Ψ z * Q z)
      ((mulLeftLinearMap k ℝ (Ψ θ)).toContinuousLinearMap.comp Q' +
        (mulRightLinearMap k ℝ (Q θ)).toContinuousLinearMap.comp Ψ') θ :=
    hΨ.matrix_mul hQ
  have hΨQΨ : HasFDerivAt (fun z : ι → ℂ ↦ Ψ z * Q z * Ψ z)
      ((mulLeftLinearMap k ℝ (Ψ θ * Q θ)).toContinuousLinearMap.comp Ψ' +
        (mulRightLinearMap k ℝ (Ψ θ)).toContinuousLinearMap.comp
          ((mulLeftLinearMap k ℝ (Ψ θ)).toContinuousLinearMap.comp Q' +
            (mulRightLinearMap k ℝ (Q θ)).toContinuousLinearMap.comp Ψ')) θ :=
    hΨQ.matrix_mul hΨ
  exact Complex.reCLM.hasFDerivAt.comp θ hΨQΨ.trace

/-- Differentiability of `g θ := ((Ψ θ * Q θ * Ψ θ).trace).re` over `ℝ`. -/
theorem differentiableAt_re_trace_quad_inv_quad {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι] [DecidableEq k]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (θ : ι → ℂ) :
    let G : (ι → ℂ) → Matrix m n ℂ := fun z ↦ A * Matrix.diagonal z * C
    let Ψ : (ι → ℂ) → Matrix k k ℂ := fun z ↦ Wᴴ * (G z)ᴴ * R * G z * W
    let Q : (ι → ℂ) → Matrix k k ℂ := fun z ↦ (q • Ψ z + c • (1 : Matrix k k ℂ))⁻¹
    DifferentiableAt ℝ (fun z : ι → ℂ ↦ ((Ψ z * Q z * Ψ z).trace).re) θ := by
  classical
  exact (hasFDerivAt_re_trace_quad_inv_quad (A := A) (C := C) hR hq hc θ).differentiableAt

/-- **Master regularized resolvent-trace Wirtinger gradient (Theorem B)**:
for `hR : R.PosSemidef`, `hq : 0 ≤ q`, `hc : 0 < c`, `G θ := A * Matrix.diagonal θ * C`,
`Ψ θ := Wᴴ * (G θ)ᴴ * R * G θ * W`, and `Q θ := (q • Ψ θ + c • 1)⁻¹`, the conjugate
Wirtinger gradient of `g θ := ((Ψ θ * Q θ * Ψ θ).trace).re` is
`Matrix.diag (Aᴴ * R * G θ * W * Q θ * Ψ θ * Wᴴ * Cᴴ) -`
`(q : ℂ) • Matrix.diag (Aᴴ * R * G θ * W * Q θ * Ψ θ * Ψ θ * Q θ * Wᴴ * Cᴴ) +`
`Matrix.diag (Aᴴ * R * G θ * W * Ψ θ * Q θ * Wᴴ * Cᴴ)`. -/
theorem conjWirtingerGrad_re_trace_quad_inv_quad {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι] [DecidableEq k]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) (θ : ι → ℂ) :
    let G : (ι → ℂ) → Matrix m n ℂ := fun z ↦ A * Matrix.diagonal z * C
    let Ψ : (ι → ℂ) → Matrix k k ℂ := fun z ↦ Wᴴ * (G z)ᴴ * R * G z * W
    let Q : (ι → ℂ) → Matrix k k ℂ := fun z ↦ (q • Ψ z + c • (1 : Matrix k k ℂ))⁻¹
    Matrix.conjWirtingerGrad (fun z : ι → ℂ ↦ ((Ψ z * Q z * Ψ z).trace).re) θ =
      Matrix.diag (Aᴴ * R * G θ * W * Q θ * Ψ θ * Wᴴ * Cᴴ) -
        (q : ℂ) • Matrix.diag (Aᴴ * R * G θ * W * Q θ * Ψ θ * Ψ θ * Q θ * Wᴴ * Cᴴ) +
        Matrix.diag (Aᴴ * R * G θ * W * Ψ θ * Q θ * Wᴴ * Cᴴ) := by
  classical
  intro G Ψ Q
  have hPD := posDef_smul_quad_add_smul_one (A := A) (C := C) (W := W) hR hq hc θ
  have hQ_herm : (Q θ).IsHermitian := hPD.inv.isHermitian
  have hΨ_herm : (Ψ θ).IsHermitian := by
    have heq : Ψ θ = (G θ * W)ᴴ * R * (G θ * W) := by
      simp only [Ψ, G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]
    exact (hR.conjTranspose_mul_mul_same (G θ * W)).isHermitian
  let K : Matrix k k ℂ :=
    Q θ * Ψ θ - (q : ℂ) • (Q θ * Ψ θ * Ψ θ * Q θ) + Ψ θ * Q θ
  have hK_herm : K.IsHermitian := by
    simp only [K, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, hQ_herm.eq, hΨ_herm.eq, Matrix.mul_assoc]
    abel
  have hfd := hasFDerivAt_re_trace_quad_inv_quad (A := A) (C := C) (W := W) hR hq hc θ
  have hgrad := conjWirtingerGrad_re_trace_weighted_hermitian_quad (A := A) (C := C) (W := W)
    hR.isHermitian hK_herm hfd (fun H ↦ by
      let dΨ : Matrix k k ℂ :=
        (A * Matrix.diagonal H * C * W)ᴴ * R * (A * Matrix.diagonal θ * C * W) +
          (A * Matrix.diagonal θ * C * W)ᴴ * R * (A * Matrix.diagonal H * C * W)
      have ht1 : (Ψ θ * Q θ * dΨ).trace = ((Ψ θ * Q θ) * dΨ).trace := rfl
      have ht2 : (Ψ θ * (-(Q θ * (q • dΨ) * Q θ)) * Ψ θ).trace =
          -((q : ℂ) • (Q θ * Ψ θ * Ψ θ * Q θ) * dΨ).trace := by
        have hsm : Ψ θ * (-(Q θ * (q • dΨ) * Q θ)) * Ψ θ =
            -((q : ℂ) • (Ψ θ * Q θ * dΨ * Q θ * Ψ θ)) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          simp only [Matrix.mul_neg, Matrix.neg_mul, mul_smul_comm, smul_mul_assoc,
            Matrix.mul_assoc]
          ext i j
          simp
        rw [hsm, Matrix.trace_neg, Matrix.trace_smul]
        congr 1
        have hcyc : (Ψ θ * Q θ * dΨ * Q θ * Ψ θ).trace =
            ((Q θ * Ψ θ * Ψ θ * Q θ) * dΨ).trace := by
          calc (Ψ θ * Q θ * dΨ * Q θ * Ψ θ).trace
              = ((Ψ θ * Q θ * dΨ) * (Q θ * Ψ θ)).trace := by simp only [Matrix.mul_assoc]
            _ = ((Q θ * Ψ θ) * (Ψ θ * Q θ * dΨ)).trace := Matrix.trace_mul_comm _ _
            _ = ((Q θ * Ψ θ * Ψ θ * Q θ) * dΨ).trace := by simp only [Matrix.mul_assoc]
        rw [hcyc, smul_mul_assoc, Matrix.trace_smul]
      have ht3 : (dΨ * Q θ * Ψ θ).trace = ((Q θ * Ψ θ) * dΨ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      trans ((Ψ θ * Q θ * dΨ + Ψ θ * (-(Q θ * (q • dΨ) * Q θ)) * Ψ θ +
          dΨ * Q θ * Ψ θ).trace).re
      · simp only [dΨ, G, Ψ, Q, ContinuousLinearMap.comp_apply, add_apply,
          LinearMap.coe_toContinuousLinearMap', mulLeftLinearMap_apply,
          mulRightLinearMap_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
          smul_apply, conjTransposeCLM_apply, diagonalCLM_apply, Complex.reCLM_apply,
          traceCLM_apply, smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
          Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, Complex.add_re,
          Complex.neg_re, Matrix.mul_assoc]
        ring
      · congr 1
        rw [Matrix.trace_add, Matrix.trace_add, ht1, ht2, ht3]
        have hK_mul : K * dΨ =
            (Q θ * Ψ θ) * dΨ - ((q : ℂ) • (Q θ * Ψ θ * Ψ θ * Q θ)) * dΨ +
              (Ψ θ * Q θ) * dΨ := by
          simp only [K, Matrix.add_mul, Matrix.sub_mul]
        rw [hK_mul, Matrix.trace_add, Matrix.trace_sub]
        abel)
  rw [hgrad]
  change Matrix.diag (Aᴴ * R * G θ * W * K * Wᴴ * Cᴴ) = _
  simp only [K, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.diag_add, Matrix.diag_sub, Matrix.diag_smul,
    Matrix.mul_assoc]

/-- At `θ = 0`, the conjugate Wirtinger gradient of the regularized resolvent-trace functional
vanishes identically. -/
theorem conjWirtingerGrad_re_trace_quad_inv_quad_zero {m n ι k : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Fintype k] [DecidableEq ι] [DecidableEq k]
    {A : Matrix m ι ℂ} {C : Matrix ι n ℂ} {W : Matrix n k ℂ} {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) :
    let G : (ι → ℂ) → Matrix m n ℂ := fun z ↦ A * Matrix.diagonal z * C
    let Ψ : (ι → ℂ) → Matrix k k ℂ := fun z ↦ Wᴴ * (G z)ᴴ * R * G z * W
    let Q : (ι → ℂ) → Matrix k k ℂ := fun z ↦ (q • Ψ z + c • (1 : Matrix k k ℂ))⁻¹
    Matrix.conjWirtingerGrad (fun z : ι → ℂ ↦ ((Ψ z * Q z * Ψ z).trace).re) 0 = 0 := by
  intro G Ψ Q
  rw [conjWirtingerGrad_re_trace_quad_inv_quad hR hq hc 0]
  simp

/-- **Factor-ordering sharpness witness (`Fin 2`)**: when `R` and `G θ` do not commute, the
conjugate Wirtinger gradient of `f θ = ((Wᴴ * (G θ)ᴴ * R * G θ * W).trace).re` is strictly
distinct from the swapped-factor expression `Matrix.diag (Aᴴ * G θ * R * W * Wᴴ * Cᴴ)`. -/
theorem exists_conjWirtingerGrad_quad_ne_swapped_fin_two :
    ∃ (A C W R : Matrix (Fin 2) (Fin 2) ℂ) (θ : Fin 2 → ℂ),
      R.IsHermitian ∧
      R * (A * Matrix.diagonal θ * C) ≠ (A * Matrix.diagonal θ * C) * R ∧
      Matrix.conjWirtingerGrad
        (fun z ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
          (A * Matrix.diagonal z * C) * W).trace).re) θ ≠
        Matrix.diag (Aᴴ * (A * Matrix.diagonal θ * C) * R * W * Wᴴ * Cᴴ) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℂ := 1
  let W : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  let θ : Fin 2 → ℂ := ![1, 2]
  have hR : R.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  have hnoncomm : R * (A * Matrix.diagonal θ * C) ≠ (A * Matrix.diagonal θ * C) * R := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [A, C, R, θ, Matrix.mul_one, Matrix.mul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue] at h01
    norm_num at h01
  have hgrad :
      Matrix.conjWirtingerGrad
        (fun z ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
          (A * Matrix.diagonal z * C) * W).trace).re) θ ≠
        Matrix.diag (Aᴴ * (A * Matrix.diagonal θ * C) * R * W * Wᴴ * Cᴴ) := by
    rw [conjWirtingerGrad_re_trace_hermitian_quad hR θ]
    intro h
    have h1 := congrFun h 1
    simp only [A, C, W, R, θ, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue] at h1
    norm_num at h1
  exact ⟨A, C, W, R, θ, hR, hnoncomm, hgrad⟩

/-- **Critical-point witness at `θ = 0` (`Fin 2`)**: on non-degenerate `2 × 2` complex
matrices (`A ≠ 0`, `C ≠ 0`, `W ≠ 0`, `R.PosDef`), the conjugate Wirtinger gradient of the
Hermitian quadratic-trace functional vanishes at `θ = 0`. -/
theorem exists_conjWirtingerGrad_zero_at_zero_fin_two :
    ∃ (A C W R : Matrix (Fin 2) (Fin 2) ℂ),
      A ≠ 0 ∧ C ≠ 0 ∧ W ≠ 0 ∧ R.PosDef ∧
      Matrix.conjWirtingerGrad
        (fun z ↦ ((Wᴴ * (A * Matrix.diagonal z * C)ᴴ * R *
          (A * Matrix.diagonal z * C) * W).trace).re) 0 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
  let W : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  have hA : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hC : C ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [C] at h00
  have hW : W ≠ 0 := one_ne_zero
  have hR : R.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  exact ⟨A, C, W, R, hA, hC, hW, hR, conjWirtingerGrad_re_trace_hermitian_quad_zero hR.isHermitian⟩

/-- **Resolvent critical-point witness at `θ = 0` (`Fin 2`)**: on non-degenerate `2 × 2`
complex matrices (`A ≠ 0`, `C ≠ 0`, `W ≠ 0`, `R.PosDef`) with `q = 1` and `c = 1`, the conjugate
Wirtinger gradient of the regularized resolvent-trace functional vanishes at `θ = 0`. -/
theorem exists_conjWirtingerGrad_resolvent_zero_at_zero_fin_two :
    ∃ (A C W R : Matrix (Fin 2) (Fin 2) ℂ),
      A ≠ 0 ∧ C ≠ 0 ∧ W ≠ 0 ∧ R.PosDef ∧
      let G : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ A * Matrix.diagonal z * C
      let Ψ : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ Wᴴ * (G z)ᴴ * R * G z * W
      let Q : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
        fun z ↦ ((1 : ℝ) • Ψ z + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹
      Matrix.conjWirtingerGrad (fun z ↦ ((Ψ z * Q z * Ψ z).trace).re) 0 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
  let W : Matrix (Fin 2) (Fin 2) ℂ := 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  have hA : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hC : C ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [C] at h00
  have hW : W ≠ 0 := one_ne_zero
  have hR : R.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  exact ⟨A, C, W, R, hA, hC, hW, hR,
    conjWirtingerGrad_re_trace_quad_inv_quad_zero hR.posSemidef zero_le_one zero_lt_one⟩

end WirtingerFormulas

end Matrix
