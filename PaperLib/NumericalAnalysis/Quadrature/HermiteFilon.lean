/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.FilonQuadrature
public import PaperLib.NumericalAnalysis.Quadrature.TwoPointHermite

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.NumericalAnalysis.Quadrature.BirkhoffRemainder

/-!
# Complex-Exponential Two-Point Hermite–Filon Quadrature

Complex-exponential Filon quadrature $\int_a^b f(t) e^{i \omega t}\,\mathrm{d}t$ based on
two-point Hermite polynomial interpolation of order `s` on `[a, b]` (`a < b`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Oscillatory integrals and Filon weights**: defines `Quadrature.oscExpIntegral`, reference
   weights on `[-1, 1]` (`Quadrature.filonRefWeightLeft`, `Quadrature.filonRefWeightRight`) and
   `[0, 1]` (`Quadrature.filonUnitWeightLeft`, `Quadrature.filonUnitWeightRight`), rescaled weights
   $\tilde{b}_{\mathrm{E},j}^s(\omega; a, b)$ and $\tilde{b}_{\mathrm{I},j}^s(\omega; a, b)$, and
   the two-point Filon quadrature rules `Quadrature.filonQuad` and `Quadrature.filonQuadContDiff`.
2. **Structural identities**: establishes affine rescaling invariance on `[a, b]`, conjugate
   reflection symmetry on `[0, 1]`, equivalence with `oscExpIntegral` of `twoPointHermite`,
   closed-form trigonometric antiderivative evaluation on `[-1, 1]` via
   `Quadrature.filonCosAntideriv` and `Quadrature.filonSinAntideriv`, and exactness on complex
   polynomials of degree at most `2 * s + 1`.
3. **Asymptotic error bounds**: proves both the $\mathcal{O}((b - a)^{2s + 3})$ timestep-order bound
   and the $\bigl(1 + \frac{2}{(s+1)!}\bigr) M (b - a)^{s + 1}
   \min\bigl((b - a)^{s + 2}, |\omega|^{-s - 2}\bigr)$ combined error bound via $(s + 2)$-fold
   integration by parts and Birkhoff remainder bounds.

## Main definitions

* `Quadrature.oscExpIntegral`: complex-exponential oscillatory integral
  $\int_a^b f(t) e^{i\omega t}\,\mathrm{d}t$.
* `Quadrature.filonRefWeightLeft`, `Quadrature.filonRefWeightRight`: reference Filon weights on
  `[-1, 1]`.
* `Quadrature.filonUnitWeightLeft`, `Quadrature.filonUnitWeightRight`: reference Filon weights on
  `[0, 1]`.
* `Quadrature.filonRescaledWeightLeft`, `Quadrature.filonRescaledWeightRight`: affinely rescaled
  Filon weights on `[a, b]`.
* `Quadrature.filonQuad`, `Quadrature.filonQuadContDiff`: two-point Hermite–Filon quadrature rules
  on `[a, b]` using `iteratedDerivWithin` and global `iteratedDeriv`, respectively.

## Main results

* `Quadrature.filonRescaledWeightLeft_eq_integral`,
  `Quadrature.filonRescaledWeightRight_eq_integral`: affine rescaling integral representations on
  `[a, b]`.
* `Quadrature.filonUnitWeightRight_eq_conj_filonUnitWeightLeft`: conjugate reflection symmetry on
  `[0, 1]`.
* `Quadrature.filonQuad_eq_oscExpIntegral_twoPointHermite`: exact identification of `filonQuad`
  with the oscillatory integral of `twoPointHermite`.
* `Quadrature.filonRefWeightLeft_eq_antideriv`: closed-form trigonometric antiderivative formula
  for `filonRefWeightLeft` when `ωhat ≠ 0`.
* `Quadrature.filonQuad_poly_eq`: exactness on complex polynomials of degree at most `2 * s + 1`.
* `Quadrature.norm_oscExpIntegral_sub_filonQuad_le_timestep`,
  `Quadrature.norm_oscExpIntegral_sub_filonQuad_le_freq`,
  `Quadrature.norm_oscExpIntegral_sub_filonQuad_le`,
  `Quadrature.norm_oscExpIntegral_sub_filonQuadContDiff_le_timestep`,
  `Quadrature.norm_oscExpIntegral_sub_filonQuadContDiff_le`: timestep-order, high-frequency, and
  combined Hermite–Filon quadrature error bounds.

## References

* A. Iserles and S. P. Nørsett, *Efficient quadrature of highly oscillatory integrals using
  derivatives*, Proc. R. Soc. A **461** (2005), no. 2057, 1383–1399,
  `doi:10.1098/rspa.2004.1401`.
* A. Deaño, D. Huybrechs, and A. Iserles, *Computing Highly Oscillatory Integrals*, Society for
  Industrial and Applied Mathematics, 2017, `doi:10.1137/1.9781611975123`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press, 1984,
  `doi:10.1016/c2013-0-10566-1`.
* Spencer Lee, Daniel Appelö, *Filon Methods for Highly Oscillatory Controlled Quantum Systems*,
  arXiv:2607.13580 (2026) (source licensed under CC BY 4.0).

## Tags

Filon quadrature, Hermite interpolation, oscillatory integrals, numerical integration
-/

public section

open scoped Polynomial
open MeasureTheory

namespace Quadrature

section ComplexFilon

/-! ### 1. Private Analytic Helpers -/

private lemma poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  (poly_eval_contDiff p 0).continuous

private lemma continuous_cexp_I_mul (ω : ℝ) :
    Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
  fun_prop

private lemma hasDerivAt_cexp_I_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (ω : ℂ) * (t : ℂ))
      (Complex.I * (ω : ℂ)) x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).const_mul (Complex.I * (ω : ℂ))
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma norm_cexp_I_mul (ω t : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (ω * t)

private lemma norm_one_div_I_mul_ofReal (ω : ℝ) :
    ‖(1 : ℂ) / (Complex.I * (ω : ℂ))‖ = |ω|⁻¹ := by
  rw [one_div, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private noncomputable def mapRealLinearPoly (L : ℂ →ₗ[ℝ] ℝ) (p : ℂ[X]) : ℝ[X] :=
  p.sum fun n c ↦ Polynomial.monomial n (L c)

private lemma natDegree_mapRealLinearPoly_le (L : ℂ →ₗ[ℝ] ℝ) (p : ℂ[X]) :
    (mapRealLinearPoly L p).natDegree ≤ p.natDegree := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun n hn ↦ ?_)
  exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp n hn)

private lemma eval_mapRealLinearPoly (L : ℂ →ₗ[ℝ] ℝ) (p : ℂ[X]) (x : ℝ) :
    (mapRealLinearPoly L p).eval x = L (p.eval (x : ℂ)) := by
  have hdef : mapRealLinearPoly L p = ∑ n ∈ p.support, Polynomial.monomial n (L (p.coeff n)) := rfl
  rw [hdef, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.eval_monomial, ← Complex.ofReal_pow, mul_comm (p.coeff n),
    ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

/-! ### 2. Oscillatory Integral, Filon Weights, and Quadrature Rules -/

/-- Complex-exponential oscillatory integral
$I_\omega[f; a, b] = \int_a^b f(t) e^{i \omega t}\,\mathrm{d}t$. -/
@[expose] noncomputable def oscExpIntegral (a b : ℝ) (ω : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ t in a..b, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

/-- Definitional unfolding of `oscExpIntegral`. -/
theorem oscExpIntegral_def (a b : ℝ) (ω : ℝ) (f : ℝ → ℂ) :
    oscExpIntegral a b ω f =
      ∫ t in a..b, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) :=
  rfl

/-- Reference `[-1, 1]` left Filon weight
$b_{\mathrm{E},j}^{[-1,1],s}(\hat\omega) =
\int_{-1}^1 \ell_{\mathrm{E},j}^s(u; -1, 1) e^{i \hat\omega u}\,\mathrm{d}u$. -/
@[expose] noncomputable def filonRefWeightLeft (s j : ℕ) (ωhat : ℝ) : ℂ :=
  ∫ u in (-1 : ℝ)..1,
    Complex.ofReal (Polynomial.eval u (hermiteCardinalLeft (-1) 1 s j)) *
      Complex.exp (Complex.I * (ωhat : ℂ) * (u : ℂ))

/-- Definitional unfolding of `filonRefWeightLeft`. -/
theorem filonRefWeightLeft_def (s j : ℕ) (ωhat : ℝ) :
    filonRefWeightLeft s j ωhat =
      ∫ u in (-1 : ℝ)..1,
        Complex.ofReal (Polynomial.eval u (hermiteCardinalLeft (-1) 1 s j)) *
          Complex.exp (Complex.I * (ωhat : ℂ) * (u : ℂ)) :=
  rfl

/-- Reference `[-1, 1]` right Filon weight
$b_{\mathrm{I},j}^{[-1,1],s}(\hat\omega) =
\int_{-1}^1 \ell_{\mathrm{I},j}^s(u; -1, 1) e^{i \hat\omega u}\,\mathrm{d}u$. -/
@[expose] noncomputable def filonRefWeightRight (s j : ℕ) (ωhat : ℝ) : ℂ :=
  ∫ u in (-1 : ℝ)..1,
    Complex.ofReal (Polynomial.eval u (hermiteCardinalRight (-1) 1 s j)) *
      Complex.exp (Complex.I * (ωhat : ℂ) * (u : ℂ))

/-- Definitional unfolding of `filonRefWeightRight`. -/
theorem filonRefWeightRight_def (s j : ℕ) (ωhat : ℝ) :
    filonRefWeightRight s j ωhat =
      ∫ u in (-1 : ℝ)..1,
        Complex.ofReal (Polynomial.eval u (hermiteCardinalRight (-1) 1 s j)) *
          Complex.exp (Complex.I * (ωhat : ℂ) * (u : ℂ)) :=
  rfl

/-- Reference `[0, 1]` left Filon weight
$\gamma_j(\varphi) =
\int_0^1 \hat\ell_{\mathrm{E},j}^s(\sigma) e^{i \varphi \sigma}\,\mathrm{d}\sigma$. -/
@[expose] noncomputable def filonUnitWeightLeft (s j : ℕ) (φ : ℝ) : ℂ :=
  ∫ σ in (0 : ℝ)..1,
    Complex.ofReal (Polynomial.eval σ (hermiteCardinalLeft 0 1 s j)) *
      Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))

/-- Definitional unfolding of `filonUnitWeightLeft`. -/
theorem filonUnitWeightLeft_def (s j : ℕ) (φ : ℝ) :
    filonUnitWeightLeft s j φ =
      ∫ σ in (0 : ℝ)..1,
        Complex.ofReal (Polynomial.eval σ (hermiteCardinalLeft 0 1 s j)) *
          Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ)) :=
  rfl

/-- Reference `[0, 1]` right Filon weight
$\int_0^1 \hat\ell_{\mathrm{I},j}^s(\sigma) e^{i \varphi (\sigma - 1)}\,\mathrm{d}\sigma$. -/
@[expose] noncomputable def filonUnitWeightRight (s j : ℕ) (φ : ℝ) : ℂ :=
  ∫ σ in (0 : ℝ)..1,
    Complex.ofReal (Polynomial.eval σ (hermiteCardinalRight 0 1 s j)) *
      Complex.exp (Complex.I * (φ : ℂ) * ((σ - 1 : ℝ) : ℂ))

/-- Definitional unfolding of `filonUnitWeightRight`. -/
theorem filonUnitWeightRight_def (s j : ℕ) (φ : ℝ) :
    filonUnitWeightRight s j φ =
      ∫ σ in (0 : ℝ)..1,
        Complex.ofReal (Polynomial.eval σ (hermiteCardinalRight 0 1 s j)) *
          Complex.exp (Complex.I * (φ : ℂ) * ((σ - 1 : ℝ) : ℂ)) :=
  rfl

/-- Rescaled left Filon quadrature weight $\tilde{b}_{\mathrm{E},j}^s(\omega; a, b)$ on `[a, b]`. -/
@[expose] noncomputable def filonRescaledWeightLeft (a b : ℝ) (s j : ℕ) (ω : ℝ) : ℂ :=
  (((b - a) / 2 : ℝ) : ℂ) ^ (j + 1) *
    Complex.exp (Complex.I * (ω : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) *
    filonRefWeightLeft s j (ω * ((b - a) / 2))

/-- Definitional unfolding of `filonRescaledWeightLeft`. -/
theorem filonRescaledWeightLeft_def (a b : ℝ) (s j : ℕ) (ω : ℝ) :
    filonRescaledWeightLeft a b s j ω =
      (((b - a) / 2 : ℝ) : ℂ) ^ (j + 1) *
        Complex.exp (Complex.I * (ω : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) *
        filonRefWeightLeft s j (ω * ((b - a) / 2)) :=
  rfl

/-- Rescaled right Filon quadrature weight
$\tilde{b}_{\mathrm{I},j}^s(\omega; a, b)$ on `[a, b]`. -/
@[expose] noncomputable def filonRescaledWeightRight (a b : ℝ) (s j : ℕ) (ω : ℝ) : ℂ :=
  (((b - a) / 2 : ℝ) : ℂ) ^ (j + 1) *
    Complex.exp (Complex.I * (ω : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) *
    filonRefWeightRight s j (ω * ((b - a) / 2))

/-- Definitional unfolding of `filonRescaledWeightRight`. -/
theorem filonRescaledWeightRight_def (a b : ℝ) (s j : ℕ) (ω : ℝ) :
    filonRescaledWeightRight a b s j ω =
      (((b - a) / 2 : ℝ) : ℂ) ^ (j + 1) *
        Complex.exp (Complex.I * (ω : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) *
        filonRefWeightRight s j (ω * ((b - a) / 2)) :=
  rfl

/-- Two-point Hermite–Filon quadrature rule $\mathcal{Q}_\omega^s[f]$ on `[a, b]` using
`iteratedDerivWithin` on `Set.Icc a b`. -/
@[expose] noncomputable def filonQuad (a b : ℝ) (s : ℕ) (ω : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (s + 1),
    (filonRescaledWeightLeft a b s j ω * iteratedDerivWithin j f (Set.Icc a b) a +
      filonRescaledWeightRight a b s j ω * iteratedDerivWithin j f (Set.Icc a b) b)

/-- Definitional unfolding of `filonQuad`. -/
theorem filonQuad_def (a b : ℝ) (s : ℕ) (ω : ℝ) (f : ℝ → ℂ) :
    filonQuad a b s ω f =
      ∑ j ∈ Finset.range (s + 1),
        (filonRescaledWeightLeft a b s j ω * iteratedDerivWithin j f (Set.Icc a b) a +
          filonRescaledWeightRight a b s j ω * iteratedDerivWithin j f (Set.Icc a b) b) :=
  rfl

/-- Two-point Hermite–Filon quadrature rule $\mathcal{Q}_\omega^s[f]$ on `[a, b]` using global
`iteratedDeriv` for globally smooth functions `f : ℝ → ℂ`. -/
@[expose] noncomputable def filonQuadContDiff (a b : ℝ) (s : ℕ) (ω : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (s + 1),
    (filonRescaledWeightLeft a b s j ω * iteratedDeriv j f a +
      filonRescaledWeightRight a b s j ω * iteratedDeriv j f b)

/-- Definitional unfolding of `filonQuadContDiff`. -/
theorem filonQuadContDiff_def (a b : ℝ) (s : ℕ) (ω : ℝ) (f : ℝ → ℂ) :
    filonQuadContDiff a b s ω f =
      ∑ j ∈ Finset.range (s + 1),
        (filonRescaledWeightLeft a b s j ω * iteratedDeriv j f a +
          filonRescaledWeightRight a b s j ω * iteratedDeriv j f b) :=
  rfl

/-- The oscillatory integral of the zero function vanishes. -/
@[simp]
theorem oscExpIntegral_zero (a b : ℝ) (ω : ℝ) :
    oscExpIntegral a b ω (fun _ ↦ 0) = 0 := by
  simp [oscExpIntegral_def]

/-- The two-point Hermite–Filon quadrature of the zero function vanishes. -/
@[simp]
theorem filonQuad_zero (a b : ℝ) (s : ℕ) (ω : ℝ) :
    filonQuad a b s ω (fun _ ↦ 0) = 0 := by
  simp [filonQuad_def]

/-- The globally smooth Hermite–Filon quadrature of the zero function vanishes. -/
@[simp]
theorem filonQuadContDiff_zero (a b : ℝ) (s : ℕ) (ω : ℝ) :
    filonQuadContDiff a b s ω (fun _ ↦ 0) = 0 := by
  simp [filonQuadContDiff_def]

/-- Agreement of `filonQuadContDiff` and `filonQuad` for globally `C^s` functions on `[a, b]`. -/
lemma filonQuadContDiff_eq_filonQuad {a b : ℝ} (hab : a < b) (s : ℕ) (ω : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ s f) : filonQuadContDiff a b s ω f = filonQuad a b s ω f := by
  rw [filonQuadContDiff_def, filonQuad_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : (j : WithTop ℕ∞) ≤ s := Nat.cast_le.mpr (by have := Finset.mem_range.mp hj; omega)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.of_le hj_le).contDiffAt (Set.left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.of_le hj_le).contDiffAt (Set.right_mem_Icc.mpr hab.le)]

/-! ### 3. Affine Rescaling, Conjugate Symmetry, and Polynomial Exactness -/

private lemma integral_poly_mul_cexp_affine {a b : ℝ} (hab : a < b) (ω : ℝ) (p q : ℝ[X]) (j : ℕ)
    (haff : ∀ u, p.eval ((a + b) / 2 + ((b - a) / 2) * u) = ((b - a) / 2) ^ j * q.eval u) :
    (∫ t in a..b,
        Complex.ofReal (p.eval t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      (((b - a) / 2 : ℝ) : ℂ) ^ (j + 1) *
        Complex.exp (Complex.I * (ω : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) *
        ∫ u in (-1 : ℝ)..1,
          Complex.ofReal (q.eval u) *
            Complex.exp (Complex.I * ((ω * ((b - a) / 2) : ℝ) : ℂ) * (u : ℂ)) := by
  -- Step 1: Change variables `t = m + h * u` from `[a, b]` to `[-1, 1]`.
  set m : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hcomp := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1)
    (fun t : ℝ ↦
      Complex.ofReal (p.eval t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    hh_pos.ne' m
  have hlo : h * (-1) + m = a := by dsimp only [m, h]; ring
  have hhi : h * 1 + m = b := by dsimp only [m, h]; ring
  rw [hlo, hhi] at hcomp
  have hsub :
      (∫ t in a..b, Complex.ofReal (p.eval t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      (h : ℂ) * ∫ u in (-1 : ℝ)..1,
        Complex.ofReal (p.eval (m + h * u)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((m + h * u : ℝ) : ℂ)) := by
    have hcomp' :
        (h : ℂ) * (h⁻¹ • ∫ t in a..b,
          Complex.ofReal (p.eval t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
        (h : ℂ) * ∫ u in (-1 : ℝ)..1,
          Complex.ofReal (p.eval (h * u + m)) *
            Complex.exp (Complex.I * (ω : ℂ) * ((h * u + m : ℝ) : ℂ)) := by
      rw [hcomp]
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh_pos.ne'), one_mul] at hcomp'
    simpa [add_comm, mul_comm] using hcomp'
  -- Step 2: Factor out `h ^ j` and the midpoint phase `exp(i * ω * m)`.
  rw [hsub]
  have hint :
      (∫ u in (-1 : ℝ)..1,
        Complex.ofReal (p.eval (m + h * u)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((m + h * u : ℝ) : ℂ))) =
      (((h : ℂ) ^ j * Complex.exp (Complex.I * (ω : ℂ) * (m : ℂ))) *
        ∫ u in (-1 : ℝ)..1,
          Complex.ofReal (q.eval u) * Complex.exp (Complex.I * ((ω * h : ℝ) : ℂ) * (u : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [haff u]
    push_cast
    rw [show Complex.I * (ω : ℂ) * ((m : ℂ) + (h : ℂ) * (u : ℂ)) =
        Complex.I * (ω : ℂ) * (m : ℂ) + Complex.I * ((ω : ℂ) * (h : ℂ)) * (u : ℂ) by ring,
      Complex.exp_add]
    ring
  rw [hint, pow_succ]
  ring

/-- Integral representation of `filonRescaledWeightLeft` on `[a, b]` (`a < b`). -/
theorem filonRescaledWeightLeft_eq_integral {a b : ℝ} (hab : a < b) (s j : ℕ) (ω : ℝ) :
    filonRescaledWeightLeft a b s j ω =
      ∫ t in a..b,
        Complex.ofReal ((hermiteCardinalLeft a b s j).eval t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [filonRescaledWeightLeft_def, filonRefWeightLeft_def]
  refine (integral_poly_mul_cexp_affine hab ω _ _ j fun u ↦ ?_).symm
  have hh_ne : (b - a) / 2 ≠ 0 := by linarith
  have hspec := hermiteCardinalLeft_affine_symm ((a + b) / 2) hh_ne s j u
  rwa [show (a + b) / 2 - (b - a) / 2 = a by ring,
    show (a + b) / 2 + (b - a) / 2 = b by ring] at hspec

/-- Integral representation of `filonRescaledWeightRight` on `[a, b]` (`a < b`). -/
theorem filonRescaledWeightRight_eq_integral {a b : ℝ} (hab : a < b) (s j : ℕ) (ω : ℝ) :
    filonRescaledWeightRight a b s j ω =
      ∫ t in a..b,
        Complex.ofReal ((hermiteCardinalRight a b s j).eval t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [filonRescaledWeightRight_def, filonRefWeightRight_def]
  refine (integral_poly_mul_cexp_affine hab ω _ _ j fun u ↦ ?_).symm
  have hh_ne : (b - a) / 2 ≠ 0 := by linarith
  have hspec := hermiteCardinalRight_affine_symm ((a + b) / 2) hh_ne s j u
  rwa [show (a + b) / 2 - (b - a) / 2 = a by ring,
    show (a + b) / 2 + (b - a) / 2 = b by ring] at hspec

/-- Symmetry between implicit and explicit `[0, 1]` Filon stability weights:
`filonUnitWeightRight s j φ = (-1) ^ j * star (filonUnitWeightLeft s j φ)`. -/
theorem filonUnitWeightRight_eq_conj_filonUnitWeightLeft (s j : ℕ) (φ : ℝ) :
    filonUnitWeightRight s j φ = (-1 : ℂ) ^ j * star (filonUnitWeightLeft s j φ) := by
  rw [filonUnitWeightRight_def, filonUnitWeightLeft_def]
  have hsub :
      (∫ σ in (0 : ℝ)..1,
        Complex.ofReal ((hermiteCardinalRight 0 1 s j).eval σ) *
          Complex.exp (Complex.I * (φ : ℂ) * ((σ - 1 : ℝ) : ℂ))) =
      ∫ u in (0 : ℝ)..1,
        Complex.ofReal ((hermiteCardinalRight 0 1 s j).eval (1 - u)) *
          Complex.exp (Complex.I * (φ : ℂ) * (((1 - u) - 1 : ℝ) : ℂ)) := by
    simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun σ : ℝ ↦
        Complex.ofReal ((hermiteCardinalRight 0 1 s j).eval σ) *
          Complex.exp (Complex.I * (φ : ℂ) * ((σ - 1 : ℝ) : ℂ))) 1).symm
  rw [hsub]
  have hcongr :
      (∫ u in (0 : ℝ)..1,
        Complex.ofReal ((hermiteCardinalRight 0 1 s j).eval (1 - u)) *
          Complex.exp (Complex.I * (φ : ℂ) * (((1 - u) - 1 : ℝ) : ℂ))) =
      (-1 : ℂ) ^ j *
        ∫ u in (0 : ℝ)..1,
          star (Complex.ofReal ((hermiteCardinalLeft 0 1 s j).eval u) *
            Complex.exp (Complex.I * (φ : ℂ) * (u : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hermiteCardinalRight_unit_symm s j (1 - u), sub_sub_self, sub_sub_cancel_left]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I]
    push_cast
    rw [show Complex.I * (φ : ℂ) * -(u : ℂ) = -Complex.I * (φ : ℂ) * (u : ℂ) by ring]
    ring
  rw [hcongr, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hstar : ∀ z : ℂ, star z = starRingEnd ℂ z := fun _ ↦ rfl
  simp_rw [hstar]
  rw [integral_conj]

/-- Exact representation of `filonQuad` as `oscExpIntegral` of the two-point Hermite interpolant. -/
theorem filonQuad_eq_oscExpIntegral_twoPointHermite {a b : ℝ} (hab : a < b) (s : ℕ) (ω : ℝ)
    (f : ℝ → ℂ) :
    filonQuad a b s ω f = oscExpIntegral a b ω (twoPointHermite a b s f) := by
  rw [filonQuad_def, oscExpIntegral_def]
  have hint_term : ∀ j ∈ Finset.range (s + 1),
      filonRescaledWeightLeft a b s j ω * iteratedDerivWithin j f (Set.Icc a b) a +
        filonRescaledWeightRight a b s j ω * iteratedDerivWithin j f (Set.Icc a b) b =
      ∫ t in a..b,
        ((hermiteCardinalLeft a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) a +
          (hermiteCardinalRight a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) b) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := fun j _ ↦ by
    have hL_cont : Continuous (fun t : ℝ ↦
        Complex.ofReal ((hermiteCardinalLeft a b s j).eval t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          iteratedDerivWithin j f (Set.Icc a b) a) :=
      ((Complex.continuous_ofReal.comp (continuous_poly_eval _)).mul
        (continuous_cexp_I_mul ω)).mul continuous_const
    have hR_cont : Continuous (fun t : ℝ ↦
        Complex.ofReal ((hermiteCardinalRight a b s j).eval t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          iteratedDerivWithin j f (Set.Icc a b) b) :=
      ((Complex.continuous_ofReal.comp (continuous_poly_eval _)).mul
        (continuous_cexp_I_mul ω)).mul continuous_const
    rw [filonRescaledWeightLeft_eq_integral hab s j ω,
      filonRescaledWeightRight_eq_integral hab s j ω,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (hL_cont.intervalIntegrable a b)
        (hR_cont.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.real_smul, Complex.real_smul]
    ring
  rw [Finset.sum_congr rfl hint_term, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [twoPointHermite_def, Finset.sum_mul]
  · intro j _
    have hcont : Continuous (fun t : ℝ ↦
        ((hermiteCardinalLeft a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) a +
          (hermiteCardinalRight a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) b) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
      (((continuous_poly_eval _).smul continuous_const).add
        ((continuous_poly_eval _).smul continuous_const)).mul (continuous_cexp_I_mul ω)
    exact hcont.intervalIntegrable a b

/-- Closed-form trigonometric antiderivative evaluation of `filonRefWeightLeft` for `ωhat ≠ 0`. -/
theorem filonRefWeightLeft_eq_antideriv (s j : ℕ) {ωhat : ℝ} (hω : ωhat ≠ 0) :
    let p := hermiteCardinalLeft (-1) 1 s j
    filonRefWeightLeft s j ωhat =
      ((filonCosAntideriv ωhat p 1 - filonCosAntideriv ωhat p (-1) : ℝ) : ℂ) +
        Complex.I * ((filonSinAntideriv ωhat p 1 - filonSinAntideriv ωhat p (-1) : ℝ) : ℂ) := by
  intro p
  rw [filonRefWeightLeft_def, ← integral_poly_mul_cos_eq hω p (-1) 1,
    ← integral_poly_mul_sin_eq hω p (-1) 1]
  have hc1 : Continuous (fun u : ℝ ↦ Complex.ofReal (p.eval u * Real.cos (ωhat * u))) :=
    Complex.continuous_ofReal.comp ((continuous_poly_eval p).mul (by fun_prop))
  have hc2 : Continuous (fun u : ℝ ↦ Complex.I * Complex.ofReal (p.eval u * Real.sin (ωhat * u))) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_poly_eval p).mul (by fun_prop)))
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show Complex.I * (ωhat : ℂ) * (u : ℂ) = ((ωhat * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  ring

private lemma twoPointHermite_complex_poly_eq {a b : ℝ} (hab : a < b) (s : ℕ) {p : ℂ[X]}
    (hdeg : p.natDegree ≤ 2 * s + 1) (t : ℝ) :
    twoPointHermite a b s (fun x : ℝ ↦ p.eval (x : ℂ)) t = p.eval (t : ℂ) := by
  set pRe : ℝ[X] := mapRealLinearPoly Complex.reCLM.toLinearMap p
  set pIm : ℝ[X] := mapRealLinearPoly Complex.imCLM.toLinearMap p
  have hdegRe : pRe.natDegree ≤ 2 * s + 1 := (natDegree_mapRealLinearPoly_le _ p).trans hdeg
  have hdegIm : pIm.natDegree ≤ 2 * s + 1 := (natDegree_mapRealLinearPoly_le _ p).trans hdeg
  have hp_re : ∀ x : ℝ, (p.eval (x : ℂ)).re = pRe.eval x := fun x ↦
    (eval_mapRealLinearPoly Complex.reCLM.toLinearMap p x).symm
  have hp_im : ∀ x : ℝ, (p.eval (x : ℂ)).im = pIm.eval x := fun x ↦
    (eval_mapRealLinearPoly Complex.imCLM.toLinearMap p x).symm
  have hRe_fn : (fun x : ℝ ↦ Complex.reCLM (p.eval (x : ℂ))) = fun x : ℝ ↦ pRe.eval x :=
    funext hp_re
  have hIm_fn : (fun x : ℝ ↦ Complex.imCLM (p.eval (x : ℂ))) = fun x : ℝ ↦ pIm.eval x :=
    funext hp_im
  have hcd : ContDiffOn ℝ s (fun x : ℝ ↦ p.eval (x : ℂ)) (Set.Icc a b) := by
    have h1 : ContDiff ℝ s (fun x : ℝ ↦ Complex.ofRealCLM (pRe.eval x)) :=
      Complex.ofRealCLM.contDiff.comp (poly_eval_contDiff pRe s)
    have h2 : ContDiff ℝ s (fun x : ℝ ↦ Complex.I * Complex.ofRealCLM (pIm.eval x)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (poly_eval_contDiff pIm s))
    have hsum : (fun x : ℝ ↦ p.eval (x : ℂ)) = fun x : ℝ ↦
        Complex.ofRealCLM (pRe.eval x) + Complex.I * Complex.ofRealCLM (pIm.eval x) := by
      ext x
      apply Complex.ext <;> simp [hp_re x, hp_im x]
    rw [hsum]
    exact (h1.add h2).contDiffOn
  have hnatRe := continuousLinearMap_comp_twoPointHermite Complex.reCLM hab s hcd t
  have hnatIm := continuousLinearMap_comp_twoPointHermite Complex.imCLM hab s hcd t
  rw [hRe_fn, twoPointHermite_poly_eq hab s hdegRe t] at hnatRe
  rw [hIm_fn, twoPointHermite_poly_eq hab s hdegIm t] at hnatIm
  apply Complex.ext
  · simpa [Complex.reCLM_apply, hp_re t] using hnatRe
  · simpa [Complex.imCLM_apply, hp_im t] using hnatIm

/-- Exactness of `filonQuad` for all complex polynomials of degree at most `2 * s + 1`. -/
theorem filonQuad_poly_eq {a b : ℝ} (hab : a < b) (s : ℕ) (ω : ℝ) {p : ℂ[X]}
    (hdeg : p.natDegree ≤ 2 * s + 1) :
    filonQuad a b s ω (fun x : ℝ ↦ p.eval (x : ℂ)) =
      oscExpIntegral a b ω (fun x : ℝ ↦ p.eval (x : ℂ)) := by
  rw [filonQuad_eq_oscExpIntegral_twoPointHermite hab s ω, oscExpIntegral_def, oscExpIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [twoPointHermite_complex_poly_eq hab s hdeg t]

/-! ### 4. Timestep-Order, High-Frequency, and Combined Error Bounds -/

private lemma oscExpIntegral_sub_filonQuad_eq {a b : ℝ} (hab : a < b) (s : ℕ) (ω : ℝ)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b)) :
    oscExpIntegral a b ω f - filonQuad a b s ω f =
      oscExpIntegral a b ω (fun t ↦ f t - twoPointHermite a b s f t) := by
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) volume a b :=
    (hf.continuousOn.mul (continuous_cexp_I_mul ω).continuousOn).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ twoPointHermite a b s f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      volume a b :=
    ((twoPointHermite_contDiff a b s f (n := 0)).continuous.mul
      (continuous_cexp_I_mul ω)).intervalIntegrable a b
  rw [filonQuad_eq_oscExpIntegral_twoPointHermite hab s ω f, oscExpIntegral_def,
    oscExpIntegral_def, oscExpIntegral_def, ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Timestep-order error bound for complex Filon quadrature on `[a, b]` (`a < b`):
$\|I_\omega[f] - \mathcal{Q}_\omega^s[f]\| \le \frac{M}{(2s+2)!} (b - a)^{2s + 3}$. -/
theorem norm_oscExpIntegral_sub_filonQuad_le_timestep {a b M : ℝ} (hab : a < b) (s : ℕ) (ω : ℝ)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M) :
    ‖oscExpIntegral a b ω f - filonQuad a b s ω f‖ ≤
      M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 3) := by
  rw [oscExpIntegral_sub_filonQuad_eq hab s ω hf, oscExpIntegral_def]
  have hnorm_le : ∀ t ∈ Set.Icc a b,
      ‖(f t - twoPointHermite a b s f t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
        M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 2) := fun t ht ↦ by
    rw [norm_mul, norm_cexp_I_mul, mul_one]
    exact norm_sub_twoPointHermite_le_pow hab s hf hM ht
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    fun t ht ↦ hnorm_le t (Set.Ioc_subset_Icc_self ((Set.uIoc_of_le hab.le) ▸ ht))
  calc ‖∫ t in a..b, (f t - twoPointHermite a b s f t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖
      ≤ M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 2) * |b - a| := hle
    _ = M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 3) := by
        rw [abs_of_pos (sub_pos.mpr hab), show 2 * s + 3 = (2 * s + 2) + 1 by omega, pow_succ]
        ring

private lemma ibp_oscExpIntegral {a b : ℝ} (hab : a < b) {ω : ℝ} (hω : ω ≠ 0)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    oscExpIntegral a b ω g =
      (1 / (Complex.I * (ω : ℂ))) *
        ((g b * Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ)) -
          g a * Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ))) -
          oscExpIntegral a b ω (derivWithin g (Set.Icc a b))) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hiω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hu_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt g (derivWithin g (Set.Icc a b) x) (Set.uIcc a b) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab.le] at hx ⊢
    exact (hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hv_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt
        (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ)))
        (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) (Set.uIcc a b) x := fun x _ ↦ by
    have hdiv := (hasDerivAt_cexp_I_mul ω x).div_const (Complex.I * (ω : ℂ))
    rw [mul_div_cancel_left₀ _ hiω] at hdiv
    exact hdiv.hasDerivWithinAt
  have hu'_cont : ContinuousOn (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
    (hg.derivWithin hu (m := 0) le_rfl).continuousOn
  have hu'_int : IntervalIntegrable (derivWithin g (Set.Icc a b)) volume a b :=
    hu'_cont.intervalIntegrable_of_Icc hab.le
  have hv'_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) volume a b :=
    (continuous_cexp_I_mul ω).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hu_deriv hv_deriv hu'_int hv'_int
  have hint_div :
      (∫ x in a..b, derivWithin g (Set.Icc a b) x *
        (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) / (Complex.I * (ω : ℂ)))) =
      (1 / (Complex.I * (ω : ℂ))) * oscExpIntegral a b ω (derivWithin g (Set.Icc a b)) := by
    rw [oscExpIntegral_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [oscExpIntegral_def, hibp, hint_div]
  ring

private lemma norm_oscExpIntegral_eq_of_endpoint_vanish {a b : ℝ} (hab : a < b)
    {ω : ℝ} (hω : ω ≠ 0) :
    ∀ {k : ℕ} {g : ℝ → ℂ}, ContDiffOn ℝ k g (Set.Icc a b) →
      (∀ j < k, iteratedDerivWithin j g (Set.Icc a b) a = 0 ∧
        iteratedDerivWithin j g (Set.Icc a b) b = 0) →
      ‖oscExpIntegral a b ω g‖ =
        |ω|⁻¹ ^ k * ‖oscExpIntegral a b ω (iteratedDerivWithin k g (Set.Icc a b))‖
  | 0, g, _, _ => by simp [oscExpIntegral_def]
  | k + 1, g, hg, hvan => by
    have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
    have hibp := ibp_oscExpIntegral hab hω (hg.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1)))
    have hga : g a = 0 := by simpa using (hvan 0 (Nat.zero_lt_succ k)).1
    have hgb : g b = 0 := by simpa using (hvan 0 (Nat.zero_lt_succ k)).2
    have hstep : oscExpIntegral a b ω g =
        -(1 / (Complex.I * (ω : ℂ))) *
          oscExpIntegral a b ω (derivWithin g (Set.Icc a b)) := by
      rw [hibp, hga, hgb]; ring
    have hg'_cd : ContDiffOn ℝ k (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
      hg.derivWithin hu le_rfl
    have hg'_van : ∀ j < k,
        iteratedDerivWithin j (derivWithin g (Set.Icc a b)) (Set.Icc a b) a = 0 ∧
        iteratedDerivWithin j (derivWithin g (Set.Icc a b)) (Set.Icc a b) b = 0 := fun j hj ↦ by
      have hs1 := congrFun (iteratedDerivWithin_succ' (f := g) (s := Set.Icc a b) (n := j)) a
      have hs2 := congrFun (iteratedDerivWithin_succ' (f := g) (s := Set.Icc a b) (n := j)) b
      rw [← hs1, ← hs2]
      exact hvan (j + 1) (by omega)
    have ih := norm_oscExpIntegral_eq_of_endpoint_vanish hab hω hg'_cd hg'_van
    rw [hstep, norm_mul, norm_neg, norm_one_div_I_mul_ofReal, ih, iteratedDerivWithin_succ',
      pow_succ', mul_assoc]

private lemma complex_sub_twoPointHermite_endpoint_vanish {a b : ℝ} (hab : a < b) (s : ℕ)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b)) :
    ∀ j ≤ s,
      iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) a = 0 ∧
      iteratedDerivWithin j (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) b = 0 := by
  intro j hj
  have hs_le : (s : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
    exact_mod_cast (by omega : s ≤ 2 * s + 2)
  have he_cd : ContDiffOn ℝ s (fun x ↦ f x - twoPointHermite a b s f x) (Set.Icc a b) :=
    (ContDiffOn.sub hf (twoPointHermite_contDiff a b s f).contDiffOn).of_le hs_le
  have hf_cd : ContDiffOn ℝ s f (Set.Icc a b) := hf.of_le hs_le
  have hu := uniqueDiffOn_Icc hab
  have hj_le : (j : WithTop ℕ∞) ≤ s := Nat.cast_le.mpr hj
  have hcoord : ∀ (L : ℂ →L[ℝ] ℝ) {x : ℝ}, x ∈ Set.Icc a b →
      iteratedDerivWithin j (twoPointHermite a b s (fun u ↦ L (f u))) (Set.Icc a b) x =
        iteratedDerivWithin j (fun u ↦ L (f u)) (Set.Icc a b) x →
      L (iteratedDerivWithin j (fun u ↦ f u - twoPointHermite a b s f u) (Set.Icc a b) x) = 0 :=
    fun L {x} hx hinterp ↦ by
      have hL_fn : (fun u ↦ L (f u - twoPointHermite a b s f u)) =
          (fun u ↦ L (f u)) - twoPointHermite a b s (fun u ↦ L (f u)) := by
        ext u
        simp [map_sub, continuousLinearMap_comp_twoPointHermite L hab s hf_cd u]
      have hL_cd : ContDiffOn ℝ j (fun u ↦ L (f u)) (Set.Icc a b) :=
        L.contDiff.comp_contDiffOn (hf_cd.of_le hj_le)
      rw [← iteratedDerivWithin_clm_comp hab L (he_cd.of_le hj_le) hx, hL_fn,
        iteratedDerivWithin_sub hx hu (hL_cd x hx)
          ((twoPointHermite_contDiff a b s (fun u ↦ L (f u))).contDiffOn.of_le hj_le x hx),
        hinterp, sub_self]
  obtain ⟨haRe, hbRe, _⟩ :=
    iteratedDerivWithin_twoPointHermite_real hab s (fun u ↦ Complex.reCLM (f u))
  obtain ⟨haIm, hbIm, _⟩ :=
    iteratedDerivWithin_twoPointHermite_real hab s (fun u ↦ Complex.imCLM (f u))
  constructor
  · apply Complex.ext
    · exact hcoord Complex.reCLM (Set.left_mem_Icc.mpr hab.le) (haRe j hj)
    · exact hcoord Complex.imCLM (Set.left_mem_Icc.mpr hab.le) (haIm j hj)
  · apply Complex.ext
    · exact hcoord Complex.reCLM (Set.right_mem_Icc.mpr hab.le) (hbRe j hj)
    · exact hcoord Complex.imCLM (Set.right_mem_Icc.mpr hab.le) (hbIm j hj)

/-- High-frequency error bound for complex Filon quadrature on `[a, b]` (`a < b`, `ω ≠ 0`):
$\|I_\omega[f] - \mathcal{Q}_\omega^s[f]\| \le
\bigl(1 + \frac{2}{(s+1)!}\bigr) M (b - a)^{s+1} |\omega|^{-s-2}$. -/
theorem norm_oscExpIntegral_sub_filonQuad_le_freq {a b M : ℝ} (hab : a < b) (s : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M) :
    ‖oscExpIntegral a b ω f - filonQuad a b s ω f‖ ≤
      (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) * |ω|⁻¹ ^ (s + 2) := by
  -- Step 1: Reduce the error integral by `(s + 1)`-fold integration by parts.
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  let e : ℝ → ℂ := fun t ↦ f t - twoPointHermite a b s f t
  have he_cd : ContDiffOn ℝ (2 * s + 2) e (Set.Icc a b) :=
    ContDiffOn.sub hf (twoPointHermite_contDiff a b s f).contDiffOn
  rw [oscExpIntegral_sub_filonQuad_eq hab s ω hf]
  have hvan : ∀ j < s + 1,
      iteratedDerivWithin j e (Set.Icc a b) a = 0 ∧
      iteratedDerivWithin j e (Set.Icc a b) b = 0 := fun j hj ↦
    complex_sub_twoPointHermite_endpoint_vanish hab s hf j (by omega)
  have hs1_le : ((s + 1 : ℕ) : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
    exact_mod_cast (by omega : s + 1 ≤ 2 * s + 2)
  have hred := norm_oscExpIntegral_eq_of_endpoint_vanish hab hω (he_cd.of_le hs1_le) hvan
  -- Step 2: Bound the `(s + 2)`-nd derivative oscillatory integral via the Birkhoff–Rolle bound.
  let g₁ : ℝ → ℂ := iteratedDerivWithin (s + 1) e (Set.Icc a b)
  have hs2_le : (((s + 1) + 1 : ℕ) : WithTop ℕ∞) ≤ 2 * (s : WithTop ℕ∞) + 2 := by
    exact_mod_cast (by omega : s + 2 ≤ 2 * s + 2)
  have hg₁_cd : ContDiffOn ℝ 1 g₁ (Set.Icc a b) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp
      (he_cd.of_le hs2_le)).2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hg₁'_bound : ∀ t ∈ Set.Icc a b,
      ‖derivWithin g₁ (Set.Icc a b) t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
        M * (b - a) ^ s := fun t ht ↦ by
    rw [norm_mul, norm_cexp_I_mul, mul_one,
      show derivWithin g₁ (Set.Icc a b) t =
        iteratedDerivWithin (s + 2) e (Set.Icc a b) t by
        dsimp only [g₁]; rw [← iteratedDerivWithin_succ]]
    have hrol := norm_iteratedDerivWithin_sub_twoPointHermite_le hab s hf hM (j := s + 2)
      (by omega) ht
    rwa [show 2 * s + 2 - (s + 2) = s by omega] at hrol
  have hint_bound : ‖oscExpIntegral a b ω (derivWithin g₁ (Set.Icc a b))‖ ≤
      M * (b - a) ^ (s + 1) := by
    rw [oscExpIntegral_def]
    calc ‖∫ t in a..b, derivWithin g₁ (Set.Icc a b) t *
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖
        ≤ (M * (b - a) ^ s) * |b - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
              fun t ht ↦ hg₁'_bound t (Set.Ioc_subset_Icc_self ((Set.uIoc_of_le hab.le) ▸ ht))
      _ = M * (b - a) ^ (s + 1) := by
            rw [abs_of_pos hba_pos, pow_succ]; ring
  -- Step 3: Apply one final integration by parts and combine endpoint and interior bounds.
  obtain ⟨ha_end, hb_end⟩ :=
    norm_iteratedDerivWithin_sub_twoPointHermite_endpoints_le hab s hf hM
  have hg₁_bound : ‖oscExpIntegral a b ω g₁‖ ≤
      |ω|⁻¹ * ((1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1)) := by
    rw [ibp_oscExpIntegral hab hω hg₁_cd, norm_mul, norm_one_div_I_mul_ofReal]
    gcongr
    calc ‖g₁ b * Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ)) -
            g₁ a * Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) -
            oscExpIntegral a b ω (derivWithin g₁ (Set.Icc a b))‖
        ≤ ‖g₁ b * Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ)) -
            g₁ a * Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ))‖ +
            ‖oscExpIntegral a b ω (derivWithin g₁ (Set.Icc a b))‖ := norm_sub_le _ _
      _ ≤ (‖g₁ b * Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ))‖ +
            ‖g₁ a * Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ))‖) +
            M * (b - a) ^ (s + 1) := add_le_add (norm_sub_le _ _) hint_bound
      _ = (‖g₁ b‖ + ‖g₁ a‖) + M * (b - a) ^ (s + 1) := by
            rw [norm_mul, norm_cexp_I_mul, mul_one, norm_mul, norm_cexp_I_mul, mul_one]
      _ ≤ (M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1) +
            M / ((s + 1).factorial : ℝ) * (b - a) ^ (s + 1)) +
            M * (b - a) ^ (s + 1) := by
            gcongr
      _ = (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) := by ring
  calc ‖oscExpIntegral a b ω e‖
      = |ω|⁻¹ ^ (s + 1) * ‖oscExpIntegral a b ω g₁‖ := hred
    _ ≤ |ω|⁻¹ ^ (s + 1) *
          (|ω|⁻¹ * ((1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1))) := by
          gcongr
    _ = (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) * |ω|⁻¹ ^ (s + 2) := by
          rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]; ring

/-- **Combined error bound for complex Filon quadrature on `[a, b]` (`a < b`, `ω ≠ 0`)**:
$\|I_\omega[f] - \mathcal{Q}_\omega^s[f]\| \le
\bigl(1 + \frac{2}{(s+1)!}\bigr) M (b - a)^{s+1}
\min\bigl((b - a)^{s+2}, |\omega|^{-s-2}\bigr)$. -/
theorem norm_oscExpIntegral_sub_filonQuad_le {a b M : ℝ} (hab : a < b) (s : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) {f : ℝ → ℂ} (hf : ContDiffOn ℝ (2 * s + 2) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * s + 2) f (Set.Icc a b) x‖ ≤ M) :
    ‖oscExpIntegral a b ω f - filonQuad a b s ω f‖ ≤
      (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) *
        min ((b - a) ^ (s + 2)) (|ω|⁻¹ ^ (s + 2)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  have : 0 < b - a := sub_pos.mpr hab
  have hCs_ge_one : (1 : ℝ) ≤ 1 + 2 / ((s + 1).factorial : ℝ) := by
    have : (0 : ℝ) ≤ 2 / ((s + 1).factorial : ℝ) := by positivity
    linarith
  have hinv_fac_le_one : (1 : ℝ) / ((2 * s + 2).factorial : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    exact_mod_cast Nat.factorial_pos (2 * s + 2)
  have hdt : ‖oscExpIntegral a b ω f - filonQuad a b s ω f‖ ≤
      (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) * (b - a) ^ (s + 2) := by
    calc ‖oscExpIntegral a b ω f - filonQuad a b s ω f‖
        ≤ M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 3) :=
            norm_oscExpIntegral_sub_filonQuad_le_timestep hab s ω hf hM
      _ = (1 / ((2 * s + 2).factorial : ℝ)) * M * (b - a) ^ (s + 1) * (b - a) ^ (s + 2) := by
            rw [show 2 * s + 3 = (s + 1) + (s + 2) by omega, pow_add]; ring
      _ ≤ (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) * (b - a) ^ (s + 2) := by
            gcongr
            exact hinv_fac_le_one.trans hCs_ge_one
  have hom : ‖oscExpIntegral a b ω f - filonQuad a b s ω f‖ ≤
      (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) * |ω|⁻¹ ^ (s + 2) :=
    norm_oscExpIntegral_sub_filonQuad_le_freq hab s hω hf hM
  rcases le_total ((b - a) ^ (s + 2)) (|ω|⁻¹ ^ (s + 2)) with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- Global `ContDiff` version of `norm_oscExpIntegral_sub_filonQuad_le_timestep` using
`filonQuadContDiff`. -/
theorem norm_oscExpIntegral_sub_filonQuadContDiff_le_timestep {a b M : ℝ} (hab : a < b) (s : ℕ)
    (ω : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ (2 * s + 2) f)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * s + 2) f x‖ ≤ M) :
    ‖oscExpIntegral a b ω f - filonQuadContDiff a b s ω f‖ ≤
      M / ((2 * s + 2).factorial : ℝ) * (b - a) ^ (2 * s + 3) := by
  rw [filonQuadContDiff_eq_filonQuad hab s ω (hf.of_le (by norm_cast; omega))]
  refine norm_oscExpIntegral_sub_filonQuad_le_timestep hab s ω hf.contDiffOn fun x hx ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt hx]
  exact hM x hx

/-- Global `ContDiff` version of `norm_oscExpIntegral_sub_filonQuad_le` using
`filonQuadContDiff`. -/
theorem norm_oscExpIntegral_sub_filonQuadContDiff_le {a b M : ℝ} (hab : a < b) (s : ℕ)
    {ω : ℝ} (hω : ω ≠ 0) {f : ℝ → ℂ} (hf : ContDiff ℝ (2 * s + 2) f)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (2 * s + 2) f x‖ ≤ M) :
    ‖oscExpIntegral a b ω f - filonQuadContDiff a b s ω f‖ ≤
      (1 + 2 / ((s + 1).factorial : ℝ)) * M * (b - a) ^ (s + 1) *
        min ((b - a) ^ (s + 2)) (|ω|⁻¹ ^ (s + 2)) := by
  rw [filonQuadContDiff_eq_filonQuad hab s ω (hf.of_le (by norm_cast; omega))]
  refine norm_oscExpIntegral_sub_filonQuad_le hab s hω hf.contDiffOn fun x hx ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt hx]
  exact hM x hx

end ComplexFilon

end Quadrature
