module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Edgeworth Polynomials, Hermite–Gaussian Fourier Identities, and Exponential Jets

Reusable algebraic and analytic core for Edgeworth expansions:

1. **Hermite–Gaussian Fourier identities**: parity of `Polynomial.hermite`, Appell derivative
   `derivative (hermite r) = r * hermite (r - 1)`, exact Fourier and inverse Fourier transforms of
   `hermite j * gaussianPDFReal 0 1` and `x ^ r * gaussianPDFReal 0 1`, and `iteratedDeriv` of
   the standard Gaussian characteristic function.
2. **Edgeworth polynomials `edgeworthCharPoly` and `edgeworthPoly`**: formal-power-series
   definition via `PowerSeries.subst` into `PowerSeries.exp`, explicit partition expansion over
   `Nat.Partition ℓ`, degree bounds `≤ 3 * ℓ`, parity under negation, and truncated exponential
   congruence modulo `Y ^ (K + 1)`.
3. **Edgeworth density, characteristic function, and exponential-derivative comparison**:
   `edgeworthDensity`, `edgeworthCharFun`, Fourier / inverse-Fourier identities, `m`-fold
   integration by parts on `ℝ`, and the Bell-polynomial jet operator `expDerivPoly` for
   `iteratedDeriv m (Complex.exp ∘ g)` with its Lipschitz/growth difference bound.

## Main declarations

* Hermite–Gaussian Fourier identities: `ProbabilityTheory.hermite_comp_neg_X`,
  `ProbabilityTheory.aeval_neg_hermite`, `ProbabilityTheory.derivative_hermite`,
  `ProbabilityTheory.integral_hermite_mul_gaussianPDFReal_cexp`,
  `ProbabilityTheory.integral_hermite_mul_gaussianPDFReal_cexp_neg`,
  `ProbabilityTheory.integral_pow_mul_gaussianPDFReal_cexp`,
  `ProbabilityTheory.integral_pow_mul_gaussianPDFReal_cexp_neg`,
  `ProbabilityTheory.iteratedDeriv_gaussianCF`.
* Edgeworth characteristic and Hermite polynomials: `ProbabilityTheory.edgeworthCharPoly`,
  `ProbabilityTheory.edgeworthCharPoly_def`, `ProbabilityTheory.edgeworthCharPoly_zero`,
  `ProbabilityTheory.edgeworthCharPoly_one`, `ProbabilityTheory.edgeworthCharPoly_eq_sum_partition`,
  `ProbabilityTheory.natDegree_edgeworthCharPoly_le`,
  `ProbabilityTheory.coeff_edgeworthCharPoly_of_odd_add`,
  `ProbabilityTheory.comp_neg_X_edgeworthCharPoly`, `ProbabilityTheory.aeval_neg_edgeworthCharPoly`,
  `ProbabilityTheory.aeval_neg_edgeworthCharPoly_complex`,
  `ProbabilityTheory.eval_zero_edgeworthCharPoly`,
  `ProbabilityTheory.coeff_trunc_exp_eq_edgeworthCharPoly`,
  `ProbabilityTheory.edgeworthCharPoly_trunc_exp_eq`,
  `ProbabilityTheory.dvd_sub_edgeworthCharPoly_trunc_exp`, `ProbabilityTheory.edgeworthPoly`,
  `ProbabilityTheory.edgeworthPoly_def`, `ProbabilityTheory.edgeworthPoly_zero`,
  `ProbabilityTheory.edgeworthPoly_one`, `ProbabilityTheory.eval_edgeworthPoly_one`,
  `ProbabilityTheory.edgeworthPoly_eq_sum_partition`,
  `ProbabilityTheory.natDegree_edgeworthPoly_le`, `ProbabilityTheory.aeval_neg_edgeworthPoly`.
* Density, characteristic function, and Bell jets: `ProbabilityTheory.edgeworthDensity`,
  `ProbabilityTheory.edgeworthDensity_def`, `ProbabilityTheory.edgeworthDensity_of_le`,
  `ProbabilityTheory.edgeworthDensity_zero_n`, `ProbabilityTheory.continuous_edgeworthDensity`,
  `ProbabilityTheory.integrable_pow_mul_edgeworthDensity`,
  `ProbabilityTheory.integrable_edgeworthDensity`, `ProbabilityTheory.edgeworthCharFun`,
  `ProbabilityTheory.edgeworthCharFun_def`, `ProbabilityTheory.edgeworthCharFun_of_le`,
  `ProbabilityTheory.edgeworthCharFun_zero_n`, `ProbabilityTheory.edgeworthCharFun_zero`,
  `ProbabilityTheory.contDiff_edgeworthCharFun`,
  `ProbabilityTheory.integrable_iteratedDeriv_edgeworthCharFun`,
  `ProbabilityTheory.edgeworthCharFun_eq_fourierIntegral`,
  `ProbabilityTheory.ofReal_edgeworthDensity_eq_inv_two_pi_mul_integral_cexp`,
  `ProbabilityTheory.integral_iteratedDeriv_edgeworthCharFun`,
  `ProbabilityTheory.edgeworthDensity_mul_pow_eq_intervalIntegral`,
  `ProbabilityTheory.expDerivMvPoly`, `ProbabilityTheory.expDerivMvPoly_zero`,
  `ProbabilityTheory.expDerivMvPoly_succ`, `ProbabilityTheory.expDerivPoly`,
  `ProbabilityTheory.expDerivPoly_def`, `ProbabilityTheory.expDerivPoly_zero`,
  `ProbabilityTheory.expDerivPoly_succ`, `ProbabilityTheory.expDerivPoly_one`,
  `ProbabilityTheory.expDerivPoly_two`, `ProbabilityTheory.expDerivPoly_congr`,
  `ProbabilityTheory.iteratedDeriv_comp_exp`, `ProbabilityTheory.norm_expDerivPoly_le`,
  `ProbabilityTheory.norm_expDerivPoly_sub_le`,
  `ProbabilityTheory.norm_iteratedDeriv_comp_exp_sub_le`,
  `ProbabilityTheory.exists_edgeworthPoly_nontrivial_and_hermite_fourier`.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Nat Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Hermite–Gaussian Fourier Identities -/

/-- Negating the indeterminate in `Polynomial.hermite j` multiplies it by `(-1) ^ j`. -/
theorem hermite_comp_neg_X (j : ℕ) :
    (Polynomial.hermite j).comp (-Polynomial.X) =
      (-1 : Polynomial ℤ) ^ j * Polynomial.hermite j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hC : (-1 : Polynomial ℤ) ^ j = Polynomial.C ((-1 : ℤ) ^ j) := by simp
    have hc := Polynomial.derivative_comp (Polynomial.hermite j) (-Polynomial.X)
    rw [ih, hC, Polynomial.derivative_C_mul] at hc
    simp only [Polynomial.derivative_neg, Polynomial.derivative_X, ← hC] at hc
    have hd : (Polynomial.derivative (Polynomial.hermite j)).comp (-Polynomial.X) =
        -((-1 : Polynomial ℤ) ^ j * Polynomial.derivative (Polynomial.hermite j)) := by
      linear_combination hc
    rw [Polynomial.hermite_succ, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ih,
      hd, pow_succ]; ring

/-- Parity of `Polynomial.hermite`: `aeval (-x) (hermite j) = (-1) ^ j * aeval x (hermite j)`. -/
theorem aeval_neg_hermite {R : Type*} [CommRing R] (j : ℕ) (x : R) :
    Polynomial.aeval (-x) (Polynomial.hermite j) =
      (-1 : R) ^ j * Polynomial.aeval x (Polynomial.hermite j) := by
  simpa [Polynomial.aeval_comp] using congrArg (Polynomial.aeval x) (hermite_comp_neg_X j)

/-- Appell derivative identity: `derivative (hermite r) = r * hermite (r - 1)`. -/
theorem derivative_hermite (r : ℕ) :
    Polynomial.derivative (Polynomial.hermite r) =
      (r : Polynomial ℤ) * Polynomial.hermite (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ m =>
      rw [Polynomial.hermite_succ (m + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, ih, Nat.add_sub_cancel]
      have hdm : Polynomial.derivative (((m + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite m) =
          ((m + 1 : ℕ) : Polynomial ℤ) * Polynomial.derivative (Polynomial.hermite m) := by
        simp [Polynomial.derivative_mul]
      rw [hdm, show Polynomial.hermite (m + 1) + Polynomial.X * (((m + 1 : ℕ) : Polynomial ℤ) *
            Polynomial.hermite m) - ((m + 1 : ℕ) : Polynomial ℤ) *
            Polynomial.derivative (Polynomial.hermite m) =
          Polynomial.hermite (m + 1) + ((m + 1 : ℕ) : Polynomial ℤ) * (Polynomial.X *
            Polynomial.hermite m - Polynomial.derivative (Polynomial.hermite m)) by ring,
        ← Polynomial.hermite_succ m]; push_cast; ring

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

private lemma integrable_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal 0 1 x) := by
  have hr := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hp : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ici 0) :=
    hr.integrableOn.congr_fun (fun x (hx : 0 ≤ x) ↦ by
      dsimp only; rw [Real.rpow_natCast, abs_of_nonneg hx]) measurableSet_Ici
  have hn : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Iic 0) := by
    have hc := hp.comp_neg; rw [show -(Ici (0 : ℝ)) = Iic (0 : ℝ) by ext y; simp] at hc
    exact hc.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iic
  have hu := hn.union hp; rw [Iic_union_Ici, integrableOn_univ] at hu
  refine (hu.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [gaussianPDFReal_zero_one_eq, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
  exact le_of_eq (by rw [show -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 by ring]; ring)

private lemma integrable_aeval_mul_gaussianPDFReal (p : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ Polynomial.eval x p * gaussianPDFReal 0 1 x) := by
  rw [show (fun x : ℝ ↦ Polynomial.eval x p * gaussianPDFReal 0 1 x) = fun x ↦
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x ^ k * gaussianPDFReal 0 1 x) from
    funext fun x ↦ by rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]; exact
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_mul_gaussianPDFReal k).const_mul _

private lemma integrable_aeval_mul_gaussianPDFReal_cexp (p : Polynomial ℝ) (u : ℝ) :
    Integrable (fun x : ℝ ↦ ((Polynomial.eval x p * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
      Complex.exp (Complex.I * u * x)) := by
  refine (integrable_aeval_mul_gaussianPDFReal p).norm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real,
    show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integrable_hermite_mul_gaussianPDFReal_cexp (j : ℕ) (u : ℝ) :
    Integrable (fun x : ℝ ↦
      ((Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
        Complex.exp (Complex.I * u * x)) :=
  (integrable_aeval_mul_gaussianPDFReal_cexp
    ((Polynomial.hermite j).map (Int.castRingHom ℝ)) u).congr
    (ae_of_all _ fun x ↦ by simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map])

private lemma hasDerivAt_hermite_mul_gaussianPDFReal (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite j) * gaussianPDFReal 0 1 y)
      (-(Polynomial.aeval x (Polynomial.hermite (j + 1)) * gaussianPDFReal 0 1 x)) x := by
  have hg : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    rw [funext gaussianPDFReal_zero_one_eq]
    convert ((((hasDerivAt_pow 2 x).div_const 2).neg).exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      using 1; simp only [Pi.neg_apply]; ring
  refine (((Polynomial.hermite j).hasDerivAt_aeval x).mul hg).congr_deriv ?_
  rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]; ring

/-- Fourier transform of `x ↦ aeval x (hermite j) * gaussianPDFReal 0 1 x` equals
`(I * u) ^ j * exp (-u ^ 2 / 2)`. -/
theorem integral_hermite_mul_gaussianPDFReal_cexp (j : ℕ) (u : ℝ) :
    ∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
        Complex.exp (Complex.I * u * x) =
      (Complex.I * u) ^ j * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  induction j with
  | zero =>
    have hsqrt : ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    have hrew : (∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite 0) *
          gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (Complex.I * u * x)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, Complex.exp (Complex.I * (u : ℂ) * x) *
          Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Polynomial.hermite_zero, map_one, one_mul, gaussianPDFReal_zero_one_eq,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
      rw [show (-(x ^ 2 / 2) : ℝ) = -(1 / 2 : ℝ) * x ^ 2 by ring, mul_comm (Complex.exp _),
        ← mul_assoc]; push_cast; rfl
    rw [hrew, fourierIntegral_gaussian (by norm_num : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re) (u : ℂ),
      hsqrt, show Complex.exp (-(u : ℂ) ^ 2 / (4 * ((1 / 2 : ℝ) : ℂ))) =
        Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) by congr 1; push_cast; ring,
      ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_mul,
      pow_zero, one_mul]
  | succ j ih =>
    let f : ℝ → ℂ := fun x ↦
      ((Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x : ℝ) : ℂ)
    let f' : ℝ → ℂ := fun x ↦
      -((Polynomial.aeval x (Polynomial.hermite (j + 1)) * gaussianPDFReal 0 1 x : ℝ) : ℂ)
    let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * u * x)
    let e' : ℝ → ℂ := fun x ↦ Complex.I * u * Complex.exp (Complex.I * u * x)
    have hf : ∀ x ∈ tsupport e, HasDerivAt f (f' x) x := fun x _ ↦ by
      simpa [f, f'] using (hasDerivAt_hermite_mul_gaussianPDFReal j x).ofReal_comp
    have he : ∀ x ∈ tsupport f, HasDerivAt e (e' x) x := fun x _ ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ Complex.I * (u : ℂ) * (y : ℂ)) (Complex.I * u) x := by
        simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * u)
      simpa [e, e', mul_comm] using hl.cexp
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hf he
      (((integrable_hermite_mul_gaussianPDFReal_cexp j u).const_mul (Complex.I * u)).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, f, e']; ring))
      ((integrable_hermite_mul_gaussianPDFReal_cexp (j + 1) u).neg.congr
        (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply, Pi.neg_apply, f', e]; ring))
      (integrable_hermite_mul_gaussianPDFReal_cexp j u)
    have hleft : ∫ x : ℝ, f x * e' x = (Complex.I * u) * ∫ x : ℝ, f x * e x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [f, e, e']; ring)
    have hright : -∫ x : ℝ, f' x * e x = ∫ x : ℝ,
        ((Polynomial.aeval x (Polynomial.hermite (j + 1)) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * x) := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [f', e]; ring)
    rw [hleft, hright] at hibp; rw [← hibp, ih, pow_succ' (Complex.I * (u : ℂ)) j]; ring

/-- Inverse Fourier variant of `integral_hermite_mul_gaussianPDFReal_cexp` with `-I * u * x`. -/
theorem integral_hermite_mul_gaussianPDFReal_cexp_neg (j : ℕ) (u : ℝ) :
    ∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite j) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * u * x) =
      (-Complex.I * u) ^ j * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  have h := integral_hermite_mul_gaussianPDFReal_cexp j (-u)
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h |>.trans ?_
  · congr 2; push_cast; ring
  · congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring

/-- Fourier transform of `x ^ r * gaussianPDFReal 0 1 x`:
`∫ x, (x ^ r * φ(x)) * exp (I * t * x) = I ^ r * aeval t (hermite r) * exp (-t ^ 2 / 2)`. -/
theorem integral_pow_mul_gaussianPDFReal_cexp (r : ℕ) (t : ℝ) :
    ∫ x : ℝ, ((x ^ r * gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (Complex.I * t * x) =
      Complex.I ^ r * (Polynomial.aeval t (Polynomial.hermite r) : ℂ) *
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by
  induction r generalizing t with
  | zero => simpa using integral_hermite_mul_gaussianPDFReal_cexp 0 t
  | succ r ih =>
    let F : ℝ → ℝ → ℂ := fun s x ↦
      ((x ^ r * gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (Complex.I * s * x)
    let F' : ℝ → ℝ → ℂ := fun s x ↦ Complex.I *
      (((x ^ (r + 1) * gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (Complex.I * s * x))
    have hint : ∀ (k : ℕ) (s : ℝ), Integrable (fun x : ℝ ↦
        ((x ^ k * gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (Complex.I * s * x)) :=
      fun k s ↦ (integrable_aeval_mul_gaussianPDFReal_cexp (Polynomial.X ^ k) s).congr
        (ae_of_all _ fun x ↦ by simp)
    have hbound : Integrable (fun x : ℝ ↦ |x| ^ (r + 1) * gaussianPDFReal 0 1 x) :=
      (integrable_pow_mul_gaussianPDFReal (r + 1)).abs.congr (ae_of_all _ fun x ↦ by
        simp [abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)])
    have hdiff : ∀ (x s : ℝ), HasDerivAt (F · x) (F' s x) s := fun x s ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * (x : ℂ)) (Complex.I * x) s := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const (x : ℂ)
      convert (hl.cexp).const_mul ((x ^ r * gaussianPDFReal 0 1 x : ℝ) : ℂ) using 1
      dsimp [F']; push_cast; rw [pow_succ]; ring
    have hnorm : ∀ (x s : ℝ), ‖F' s x‖ ≤ |x| ^ (r + 1) * gaussianPDFReal 0 1 x := fun x s ↦ by
      dsimp [F']; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
        show Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Eventually.of_forall fun s ↦ (hint r s).aestronglyMeasurable) (hint r t)
      ((hint (r + 1) t).const_mul Complex.I).aestronglyMeasurable
      (ae_of_all _ fun x s _ ↦ hnorm x s) hbound (ae_of_all _ fun x s _ ↦ hdiff x s)
    have hRHS : HasDerivAt (fun y : ℝ ↦ Complex.I ^ r *
        (Polynomial.aeval y (Polynomial.hermite r) : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))
        (-Complex.I ^ r * (Polynomial.aeval t (Polynomial.hermite (r + 1)) : ℂ) *
          Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))) t := by
      have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))
          (-(t : ℂ) * Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))) t := by
        have hr : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-t) t := by
          convert (((hasDerivAt_pow 2 t).div_const 2).neg) using 1; ring
        simpa [mul_comm] using hr.ofReal_comp.cexp
      refine ((((Polynomial.hermite r).hasDerivAt_aeval t).ofReal_comp.const_mul
        (Complex.I ^ r)).mul he).congr_deriv ?_
      rw [Polynomial.hermite_succ]
      have ha : (Polynomial.aeval t (Polynomial.X * Polynomial.hermite r -
          Polynomial.derivative (Polynomial.hermite r)) : ℂ) =
          (t : ℂ) * (Polynomial.aeval t (Polynomial.hermite r) : ℂ) -
            (Polynomial.aeval t (Polynomial.derivative (Polynomial.hermite r)) : ℂ) := by
        simp only [map_sub, map_mul, Polynomial.aeval_X]; push_cast; rfl
      rw [ha]; ring
    rw [show (fun s : ℝ ↦ ∫ x, F s x) = fun y : ℝ ↦ Complex.I ^ r *
        (Polynomial.aeval y (Polynomial.hermite r) : ℂ) *
        Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) from funext ih] at hderiv
    have hu := hderiv.unique hRHS; rw [integral_const_mul] at hu
    have hres := congrArg (-Complex.I * ·) hu
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hres
    rw [hres, pow_succ']; ring

/-- Inverse Fourier variant of `integral_pow_mul_gaussianPDFReal_cexp` with `-I * t * x`. -/
theorem integral_pow_mul_gaussianPDFReal_cexp_neg (r : ℕ) (t : ℝ) :
    ∫ x : ℝ, ((x ^ r * gaussianPDFReal 0 1 x : ℝ) : ℂ) * Complex.exp (-Complex.I * t * x) =
      (-Complex.I) ^ r * (Polynomial.aeval t (Polynomial.hermite r) : ℂ) *
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by
  have h := integral_pow_mul_gaussianPDFReal_cexp r (-t)
  have hp : (Polynomial.aeval (-t) (Polynomial.hermite r) : ℂ) =
      (-1 : ℂ) ^ r * (Polynomial.aeval t (Polynomial.hermite r) : ℂ) := by
    exact_mod_cast aeval_neg_hermite r t
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans h |>.trans ?_
  · congr 2; push_cast; ring
  · rw [hp, show (-(((-t) ^ 2 / 2 : ℝ) : ℂ)) = -((t ^ 2 / 2 : ℝ) : ℂ) by congr 1; push_cast; ring]
    calc Complex.I ^ r * ((-1 : ℂ) ^ r * (Polynomial.aeval t (Polynomial.hermite r) : ℂ)) *
          Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))
        = ((-1 : ℂ) * Complex.I) ^ r * (Polynomial.aeval t (Polynomial.hermite r) : ℂ) *
            Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by rw [mul_pow]; ring
      _ = _ := by rw [neg_one_mul]

/-- The `m`-th iterated derivative of `u ↦ exp (-u ^ 2 / 2)` is
`(-1) ^ m * aeval u (hermite m) * exp (-u ^ 2 / 2)`. -/
theorem iteratedDeriv_gaussianCF (m : ℕ) (u : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u =
      (-1 : ℂ) ^ m * (Polynomial.aeval u (Polynomial.hermite m) : ℂ) *
        Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih]
    have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))
        (-(u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) u := by
      have hr : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-u) u := by
        convert (((hasDerivAt_pow 2 u).div_const 2).neg) using 1; ring
      simpa [mul_comm] using hr.ofReal_comp.cexp
    have hmul : HasDerivAt (fun y : ℝ ↦ (-1 : ℂ) ^ m * (Polynomial.aeval y
        (Polynomial.hermite m) : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) _ u :=
      (((Polynomial.hermite m).hasDerivAt_aeval u).ofReal_comp.const_mul ((-1 : ℂ) ^ m)).mul he
    rw [hmul.deriv, Polynomial.hermite_succ]
    have ha : (Polynomial.aeval u (Polynomial.X * Polynomial.hermite m -
        Polynomial.derivative (Polynomial.hermite m)) : ℂ) =
        (u : ℂ) * (Polynomial.aeval u (Polynomial.hermite m) : ℂ) -
          (Polynomial.aeval u (Polynomial.derivative (Polynomial.hermite m)) : ℂ) := by
      simp only [map_sub, map_mul, Polynomial.aeval_X]; push_cast; rfl
    rw [ha, pow_succ]; ring

/-! ### 2. Edgeworth Polynomials `edgeworthCharPoly` and `edgeworthPoly` -/

/-- Formal Edgeworth characteristic polynomial `P_ℓ(X)` of order `ℓ`. -/
def edgeworthCharPoly (γ : ℕ → ℝ) (ℓ : ℕ) : Polynomial ℝ :=
  PowerSeries.coeff ℓ (PowerSeries.subst (PowerSeries.mk fun r ↦
    if r = 0 then 0 else Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
      Polynomial.X ^ (r + 2)) (PowerSeries.exp (Polynomial ℝ)))

/-- Definitional expansion of `edgeworthCharPoly`. -/
theorem edgeworthCharPoly_def (γ : ℕ → ℝ) (ℓ : ℕ) :
    edgeworthCharPoly γ ℓ = PowerSeries.coeff ℓ (PowerSeries.subst (PowerSeries.mk fun r ↦
      if r = 0 then 0 else Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
        Polynomial.X ^ (r + 2)) (PowerSeries.exp (Polynomial ℝ))) := rfl

private lemma multiset_card_le_sum_of_pos {m : Multiset ℕ} (hm : ∀ r ∈ m, 0 < r) :
    m.card ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self _ _)
    have ihm := ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr)
    simp only [Multiset.card_cons, Multiset.sum_cons]; omega

private lemma coeff_pow_eq_zero_of_lt {A : Type*} [CommRing A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) {ℓ k : ℕ} (hk : ℓ < k) :
    PowerSeries.coeff ℓ (f ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order ℓ
    (lt_of_lt_of_le (Nat.cast_lt.mpr hk) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf))

private lemma polynomial_coe_finsetSum {A : Type*} [Semiring A] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial A) :
    ((∑ i ∈ s, f i : Polynomial A) : PowerSeries A) = ∑ i ∈ s, (f i : PowerSeries A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Polynomial.coe_add, ih, Finset.sum_insert hi]

private lemma multiset_prod_C_mul_X_pow_powerSeries {A : Type*} [CommRing A]
    (a : ℕ → A) (m : Multiset ℕ) :
    (m.map fun r ↦ PowerSeries.C (a r) * PowerSeries.X ^ r).prod =
      PowerSeries.C (m.map a).prod * PowerSeries.X ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, Multiset.map_cons,
      Multiset.prod_cons]; simp only [map_mul, pow_add]; ring

private lemma multiset_prod_C_mul_X_pow_poly (c : ℕ → ℝ) (m : Multiset ℕ) :
    (m.map fun r ↦ Polynomial.C (c r) * Polynomial.X ^ (r + 2)).prod =
      Polynomial.C (m.map c).prod * Polynomial.X ^ (m.sum + 2 * m.card) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, ih,
      Multiset.map_cons, Multiset.prod_cons]; simp only [map_mul, pow_add, mul_add, mul_one]; ring

private lemma inv_factorial_mul_countPerms (s : Finset ℕ) (m : Multiset ℕ) (hm : ∀ r ∈ m, r ∈ s) :
    ((m.card.factorial : ℝ)⁻¹ * (m.countPerms : ℝ)) =
      ∏ r ∈ s, ((m.count r).factorial : ℝ)⁻¹ := by
  have hsub : m.toFinsupp.support ⊆ s := fun r hr ↦ hm r (Multiset.count_pos.mp
    (Nat.pos_of_ne_zero (by simpa [Multiset.toFinsupp_apply] using Finsupp.mem_support_iff.mp hr)))
  have hspec := Nat.multinomial_spec m.toFinsupp.support m.toFinsupp
  have hsum : ∑ r ∈ m.toFinsupp.support, m.toFinsupp r = m.card := by
    rw [← Multiset.toFinset_sum_count_eq m]; exact Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl
  rw [show Nat.multinomial m.toFinsupp.support m.toFinsupp = m.countPerms from rfl, hsum] at hspec
  have hprod_eq : ∏ r ∈ s, (m.count r).factorial =
      ∏ r ∈ m.toFinsupp.support, (m.toFinsupp r).factorial := by
    symm; refine Finset.prod_subset hsub fun r _ hr ↦ ?_
    simp [show m.count r = 0 by
      rw [← Multiset.toFinsupp_apply]; exact Finsupp.notMem_support_iff.mp hr]
  have hreal : (∏ r ∈ s, ((m.count r).factorial : ℝ)) * (m.countPerms : ℝ) =
      (m.card.factorial : ℝ) := by exact_mod_cast (by rwa [hprod_eq] :
    (∏ r ∈ s, (m.count r).factorial) * m.countPerms = m.card.factorial)
  have hpos2 : (0 : ℝ) < ∏ r ∈ s, ((m.count r).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  rw [Finset.prod_inv_distrib]; field_simp [hpos2.ne']; linarith [hreal]

/-- Explicit partition expansion of `edgeworthCharPoly γ ℓ` over `Nat.Partition ℓ`. -/
theorem edgeworthCharPoly_eq_sum_partition (γ : ℕ → ℝ) (ℓ : ℕ) :
    edgeworthCharPoly γ ℓ =
      ∑ p : Nat.Partition ℓ,
        Polynomial.C
          (∏ r ∈ Finset.Icc 1 ℓ,
            ((p.parts.count r).factorial : ℝ)⁻¹ *
              (γ (r + 2) / ((r + 2).factorial : ℝ)) ^ p.parts.count r) *
          Polynomial.X ^ (ℓ + 2 * p.parts.card) := by
  let c : ℕ → ℝ := fun r ↦ γ (r + 2) / ((r + 2).factorial : ℝ)
  let a : ℕ → Polynomial ℝ := fun r ↦ Polynomial.C (c r) * Polynomial.X ^ (r + 2)
  let H : PowerSeries (Polynomial ℝ) := PowerSeries.mk fun r ↦ if r = 0 then 0 else a r
  have hH_const : PowerSeries.constantCoeff H = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [H]
  have hH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero' hH_const
  rw [edgeworthCharPoly_def, PowerSeries.coeff_subst' hH (PowerSeries.exp (Polynomial ℝ)) ℓ]
  have hsupp : Function.support (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.exp (Polynomial ℝ)) •
      PowerSeries.coeff ℓ (H ^ k)) ⊆ (Finset.range (ℓ + 1) : Set ℕ) := by
    intro k hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    apply hk; dsimp only; rw [coeff_pow_eq_zero_of_lt hH_const (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  let Htrunc : Polynomial (Polynomial ℝ) := PowerSeries.trunc (ℓ + 1) H
  have hHtrunc_eq : (Htrunc : PowerSeries (Polynomial ℝ)) =
      ∑ r ∈ Finset.Icc 1 ℓ, PowerSeries.C (a r) * PowerSeries.X ^ r := by
    dsimp only [Htrunc]
    rw [PowerSeries.trunc_apply, polynomial_coe_finsetSum,
      show Finset.Ico 0 (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [H, PowerSeries.coeff_mk, ↓reduceIte, map_zero, Polynomial.coe_zero, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := by have := Finset.mem_Icc.mp hr; omega
    simp [hr0, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hsmul : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.exp (Polynomial ℝ)) • PowerSeries.coeff ℓ (H ^ k) =
        ∑ m ∈ (Finset.Icc 1 ℓ).sym k, if (m : Multiset ℕ).sum = ℓ then
          Polynomial.C ((k.factorial : ℝ)⁻¹ * ((m : Multiset ℕ).countPerms : ℝ)) *
            ((m : Multiset ℕ).map a).prod else 0 := fun k ↦ by
    have ht1 : PowerSeries.coeff ℓ (H ^ k) =
        PowerSeries.coeff ℓ ((Htrunc : PowerSeries (Polynomial ℝ)) ^ k) := by
      rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self ℓ) (f := H ^ k),
        ← PowerSeries.trunc_trunc_pow H (ℓ + 1) k,
        PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self ℓ)]
    rw [PowerSeries.coeff_exp, ht1, hHtrunc_eq, Finset.sum_pow, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_eq := multiset_prod_C_mul_X_pow_powerSeries a (m : Multiset ℕ)
    change (algebraMap ℚ (Polynomial ℝ)) (1 / ↑k !) •
        (PowerSeries.coeff ℓ) ((↑(m : Multiset ℕ).countPerms : PowerSeries (Polynomial ℝ)) *
          ((m : Multiset ℕ).map fun r ↦ PowerSeries.C (a r) * PowerSeries.X ^ r).prod) = _
    rw [hm_eq, ← map_natCast (PowerSeries.C (R := Polynomial ℝ)), ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul_X_pow]
    by_cases hsum : (m : Multiset ℕ).sum = ℓ
    · rw [Algebra.smul_def, one_div, IsScalarTower.algebraMap_eq ℚ ℝ (Polynomial ℝ),
        Polynomial.algebraMap_eq]
      simp only [hsum, ↓reduceIte, RingHom.coe_comp, Function.comp_apply, map_inv₀, map_natCast]
      simp [mul_assoc]
    · simp only [hsum, ↓reduceIte]
      split_ifs with hs
      · exfalso; exact hsum hs.symm
      · simp
  simp_rw [hsmul]; rw [Finset.sum_sigma']
  rw [show (∑ x ∈ (Finset.range (ℓ + 1)).sigma (fun k ↦ (Finset.Icc 1 ℓ).sym k),
        if (x.2 : Multiset ℕ).sum = ℓ then Polynomial.C (((x.1).factorial : ℝ)⁻¹ *
          ((x.2 : Multiset ℕ).countPerms : ℝ)) * ((x.2 : Multiset ℕ).map a).prod else 0) =
      ∑ x ∈ ((Finset.range (ℓ + 1)).sigma (fun k ↦ (Finset.Icc 1 ℓ).sym k)).filter
          (fun x ↦ (x.2 : Multiset ℕ).sum = ℓ),
        Polynomial.C (((x.1).factorial : ℝ)⁻¹ * ((x.2 : Multiset ℕ).countPerms : ℝ)) *
          ((x.2 : Multiset ℕ).map a).prod by rw [Finset.sum_filter]]
  refine Finset.sum_bij (fun x hx ↦ ⟨(x.2 : Multiset ℕ), fun {i} hi ↦ (Finset.mem_Icc.mp
      ((Finset.mem_sym_iff.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2) i
        (Sym.mem_coe.mp hi))).1,
      (Finset.mem_filter.mp hx).2⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ _ x₂ _ heq
    have hval : (x₁.2 : Multiset ℕ) = (x₂.2 : Multiset ℕ) := congrArg Nat.Partition.parts heq
    have hcard : x₁.1 = x₂.1 := by
      rw [← x₁.2.property, ← x₂.2.property]; exact congrArg Multiset.card hval
    cases x₁; cases x₂; dsimp only at hcard hval; subst hcard; congr 1; exact Sym.ext hval
  · intro p _
    have hcard_le := (multiset_card_le_sum_of_pos fun r hr ↦ p.parts_pos hr).trans_eq p.parts_sum
    have hsym : (⟨p.parts, rfl⟩ : Sym ℕ p.parts.card) ∈ (Finset.Icc 1 ℓ).sym p.parts.card :=
      Finset.mem_sym_iff.mpr fun r hr ↦
        Finset.mem_Icc.mpr ⟨p.parts_pos hr, Nat.Partition.le_of_mem_parts hr⟩
    refine ⟨⟨p.parts.card, ⟨p.parts, rfl⟩⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨⟨hcard_le, hsym⟩, p.parts_sum⟩
  · intro x hx
    have hsum : (x.2 : Multiset ℕ).sum = ℓ := (Finset.mem_filter.mp hx).2
    have hxm : ∀ r ∈ (x.2 : Multiset ℕ), r ∈ Finset.Icc 1 ℓ := fun r hr ↦
      Finset.mem_sym_iff.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2 r
        (Sym.mem_coe.mpr hr)
    have hcf : ((x.1).factorial : ℝ)⁻¹ * ((x.2 : Multiset ℕ).countPerms : ℝ) =
        ∏ r ∈ Finset.Icc 1 ℓ, (((x.2 : Multiset ℕ).count r).factorial : ℝ)⁻¹ := by
      have hc := inv_factorial_mul_countPerms (Finset.Icc 1 ℓ) (x.2 : Multiset ℕ) hxm
      simpa [x.2.property] using hc
    have hprod_c : ((x.2 : Multiset ℕ).map c).prod =
        ∏ r ∈ Finset.Icc 1 ℓ, c r ^ (x.2 : Multiset ℕ).count r := by
      rw [Finset.prod_multiset_map_count]
      exact Finset.prod_subset (fun r hr ↦ hxm r (Multiset.mem_toFinset.mp hr)) fun r _ hr ↦ by
        rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hr), pow_zero]
    have hprod_a : ((x.2 : Multiset ℕ).map a).prod =
        Polynomial.C ((x.2 : Multiset ℕ).map c).prod *
          Polynomial.X ^ ((x.2 : Multiset ℕ).sum + 2 * (x.2 : Multiset ℕ).card) :=
      multiset_prod_C_mul_X_pow_poly c (x.2 : Multiset ℕ)
    rw [hcf, hprod_a, hprod_c, ← mul_assoc, ← map_mul, ← Finset.prod_mul_distrib]
    exact congrArg₂ (· * Polynomial.X ^ ·) rfl
      (congrArg₂ (· + 2 * ·) (Finset.mem_filter.mp hx).2 rfl)

/-- Constant term of `edgeworthCharPoly`: `edgeworthCharPoly γ 0 = 1`. -/
@[simp, grind =]
theorem edgeworthCharPoly_zero (γ : ℕ → ℝ) : edgeworthCharPoly γ 0 = 1 := by
  rw [edgeworthCharPoly_eq_sum_partition]; simp

/-- First-order Edgeworth characteristic polynomial:
`edgeworthCharPoly γ 1 = C (γ 3 / 6) * X ^ 3`. -/
@[simp]
theorem edgeworthCharPoly_one (γ : ℕ → ℝ) :
    edgeworthCharPoly γ 1 = Polynomial.C (γ 3 / 6) * Polynomial.X ^ 3 := by
  rw [edgeworthCharPoly_eq_sum_partition]
  have h1 : (Finset.univ : Finset (Nat.Partition 1)) = {default} := by
    ext p; simp [eq_iff_true_of_subsingleton]
  rw [h1, Finset.sum_singleton, Nat.Partition.partition_one_parts default]
  simp [Nat.factorial_succ]; norm_num

/-- Degree bound for `edgeworthCharPoly`: `(edgeworthCharPoly γ ℓ).natDegree ≤ 3 * ℓ`. -/
theorem natDegree_edgeworthCharPoly_le (γ : ℕ → ℝ) (ℓ : ℕ) :
    (edgeworthCharPoly γ ℓ).natDegree ≤ 3 * ℓ := by
  rw [edgeworthCharPoly_eq_sum_partition]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
  have hcard := (multiset_card_le_sum_of_pos fun r hr ↦ p.parts_pos hr).trans_eq p.parts_sum
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Every monomial `X ^ d` appearing in `edgeworthCharPoly γ ℓ` satisfies `Even (ℓ + d)`. -/
theorem coeff_edgeworthCharPoly_of_odd_add {γ : ℕ → ℝ} {ℓ d : ℕ} (h : Odd (ℓ + d)) :
    (edgeworthCharPoly γ ℓ).coeff d = 0 := by
  rw [edgeworthCharPoly_eq_sum_partition, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with hd
  · exact absurd h (Nat.not_odd_iff_even.mpr ⟨ℓ + p.parts.card, by rw [hd]; ring⟩)
  · rfl

/-- Polynomial composition identity under `X ↦ -X` for `edgeworthCharPoly`. -/
theorem comp_neg_X_edgeworthCharPoly (γ : ℕ → ℝ) (ℓ : ℕ) :
    (edgeworthCharPoly γ ℓ).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ ℓ) * edgeworthCharPoly γ ℓ := by
  ext d; rw [Polynomial.coeff_C_mul]
  have hterm : ∀ b : ℕ, ((Polynomial.C ((edgeworthCharPoly γ ℓ).coeff b) *
      Polynomial.X ^ b).comp (-Polynomial.X)).coeff d =
      if d = b then (-1 : ℝ) ^ b * (edgeworthCharPoly γ ℓ).coeff b else 0 := fun b ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      mul_left_comm, show (-1 : Polynomial ℝ) ^ b = Polynomial.C ((-1 : ℝ) ^ b) by simp,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  have hcomp : ((edgeworthCharPoly γ ℓ).comp (-Polynomial.X)).coeff d =
      (-1 : ℝ) ^ d * (edgeworthCharPoly γ ℓ).coeff d := by
    conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq (edgeworthCharPoly γ ℓ)]
    rw [Polynomial.sum_def, Polynomial.sum_comp, Polynomial.finsetSum_coeff]; simp_rw [hterm]
    by_cases hd : d ∈ (edgeworthCharPoly γ ℓ).support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd hd hm
    · have h0 : (edgeworthCharPoly γ ℓ).coeff d = 0 := by
        simpa [Polynomial.mem_support_iff] using hd
      rw [h0, mul_zero, Finset.sum_eq_zero]
      intro b hb; rw [ite_eq_right]; intro hdb; exfalso; exact hd (hdb ▸ hb)
  rw [hcomp]; by_cases hodd : Odd (ℓ + d)
  · simp [coeff_edgeworthCharPoly_of_odd_add hodd]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
    have h1 : (-1 : ℝ) ^ (ℓ + d) = 1 := by rw [hk, ← two_mul]; simp
    calc (-1 : ℝ) ^ d * (edgeworthCharPoly γ ℓ).coeff d
        = ((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (ℓ + d)) * (edgeworthCharPoly γ ℓ).coeff d := by
            rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul]; simp
      _ = _ := by rw [h1, mul_one]

/-- Parity of `edgeworthCharPoly γ ℓ` under negation. -/
theorem aeval_neg_edgeworthCharPoly (γ : ℕ → ℝ) (ℓ : ℕ) (z : ℝ) :
    Polynomial.aeval (-z) (edgeworthCharPoly γ ℓ) =
      (-1 : ℝ) ^ ℓ * Polynomial.aeval z (edgeworthCharPoly γ ℓ) := by
  simpa [Polynomial.aeval_comp] using
    congrArg (Polynomial.aeval z) (comp_neg_X_edgeworthCharPoly γ ℓ)

/-- Complex parity of `edgeworthCharPoly γ ℓ` under negation. -/
theorem aeval_neg_edgeworthCharPoly_complex (γ : ℕ → ℝ) (ℓ : ℕ) (z : ℂ) :
    Polynomial.aeval (-z) (edgeworthCharPoly γ ℓ) =
      (-1 : ℂ) ^ ℓ * Polynomial.aeval z (edgeworthCharPoly γ ℓ) := by
  simpa [Polynomial.aeval_comp] using
    congrArg (Polynomial.aeval z) (comp_neg_X_edgeworthCharPoly γ ℓ)

/-- For `1 ≤ ℓ`, `edgeworthCharPoly γ ℓ` vanishes at `0`. -/
theorem eval_zero_edgeworthCharPoly {γ : ℕ → ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Polynomial.eval 0 (edgeworthCharPoly γ ℓ) = 0 := by
  rw [edgeworthCharPoly_eq_sum_partition, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  simp [zero_pow (by omega : ℓ + 2 * p.parts.card ≠ 0)]

/-- Coefficient matching between the `K`-truncated exponential series and `edgeworthCharPoly`. -/
theorem coeff_trunc_exp_eq_edgeworthCharPoly (γ : ℕ → ℝ) {K ℓ : ℕ} (hℓ : ℓ ≤ K) :
    (∑ k ∈ Finset.range (K + 1),
      Polynomial.C (Polynomial.C ((k.factorial : ℝ)⁻¹)) *
        (∑ r ∈ Finset.Icc 1 K,
          Polynomial.C (Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
            Polynomial.X ^ (r + 2)) * Polynomial.X ^ r) ^ k).coeff ℓ =
      edgeworthCharPoly γ ℓ := by
  let a : ℕ → Polynomial ℝ := fun r ↦
    Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) * Polynomial.X ^ (r + 2)
  let H : PowerSeries (Polynomial ℝ) := PowerSeries.mk fun r ↦ if r = 0 then 0 else a r
  let HK : Polynomial (Polynomial ℝ) := ∑ r ∈ Finset.Icc 1 K, Polynomial.C (a r) * Polynomial.X ^ r
  have hH_const : PowerSeries.constantCoeff H = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [H]
  have hH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero' hH_const
  have hHK_trunc : PowerSeries.trunc (K + 1) H = HK := by
    rw [PowerSeries.trunc_apply, show Finset.Ico 0 (K + 1) = insert 0 (Finset.Icc 1 K) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [H, PowerSeries.coeff_mk, ↓reduceIte, map_zero, zero_add]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have hr0 : r ≠ 0 := by have := Finset.mem_Icc.mp hr; omega
      simp [hr0, Polynomial.C_mul_X_pow_eq_monomial]
  rw [edgeworthCharPoly_def, PowerSeries.coeff_subst' hH (PowerSeries.exp (Polynomial ℝ)) ℓ]
  have hsupp : Function.support (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.exp (Polynomial ℝ)) •
      PowerSeries.coeff ℓ (H ^ k)) ⊆ (Finset.range (K + 1) : Set ℕ) := by
    intro k hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    apply hk; dsimp only; rw [coeff_pow_eq_zero_of_lt hH_const (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_C_mul, PowerSeries.coeff_exp, Algebra.smul_def, one_div,
    IsScalarTower.algebraMap_eq ℚ ℝ (Polynomial ℝ), Polynomial.algebraMap_eq]
  simp only [RingHom.coe_comp, Function.comp_apply, map_inv₀, map_natCast]
  congr 1
  rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_of_le hℓ) (f := H ^ k),
    ← PowerSeries.trunc_trunc_pow H (K + 1) k, hHK_trunc,
    PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_of_le hℓ), ← Polynomial.coe_pow,
    Polynomial.coeff_coe]

/-- Polynomial truncation identity modulo `Y ^ (K + 1)`. -/
theorem edgeworthCharPoly_trunc_exp_eq (γ : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      Polynomial.C (Polynomial.C ((k.factorial : ℝ)⁻¹)) *
        (∑ r ∈ Finset.Icc 1 K,
          Polynomial.C (Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
            Polynomial.X ^ (r + 2)) * Polynomial.X ^ r) ^ k) %ₘ (Polynomial.X ^ (K + 1)) =
      ∑ ℓ ∈ Finset.range (K + 1), Polynomial.C (edgeworthCharPoly γ ℓ) * Polynomial.X ^ ℓ := by
  set P : Polynomial (Polynomial ℝ) := ∑ k ∈ Finset.range (K + 1),
    Polynomial.C (Polynomial.C ((k.factorial : ℝ)⁻¹)) *
      (∑ r ∈ Finset.Icc 1 K, Polynomial.C (Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
        Polynomial.X ^ (r + 2)) * Polynomial.X ^ r) ^ k
  set Q : Polynomial (Polynomial ℝ) := ∑ ℓ ∈ Finset.range (K + 1),
    Polynomial.C (edgeworthCharPoly γ ℓ) * Polynomial.X ^ ℓ
  have hdvd : Polynomial.X ^ (K + 1) ∣ P - Q := by
    rw [Polynomial.X_pow_dvd_iff]; intro ℓ hℓ
    rw [Polynomial.coeff_sub, coeff_trunc_exp_eq_edgeworthCharPoly γ (Nat.lt_succ_iff.mp hℓ),
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ℓ] <;> [simp; (intro b _ hb; simp [hb.symm]);
      (intro hm; exact absurd (Finset.mem_range.mpr hℓ) hm)]
  obtain ⟨R, hR⟩ := hdvd
  have hdegQ : Q.degree < (Polynomial.X ^ (K + 1) : Polynomial (Polynomial ℝ)).degree := by
    rw [Polynomial.degree_X_pow]; refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    exact fun ℓ hℓ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hℓ))
  exact (Polynomial.div_modByMonic_unique R Q (Polynomial.monic_X_pow (K + 1))
    ⟨by linear_combination -hR, hdegQ⟩).2

/-- Divisibility form of `edgeworthCharPoly_trunc_exp_eq`. -/
theorem dvd_sub_edgeworthCharPoly_trunc_exp (γ : ℕ → ℝ) (K : ℕ) :
    Polynomial.X ^ (K + 1) ∣
      (∑ k ∈ Finset.range (K + 1),
        Polynomial.C (Polynomial.C ((k.factorial : ℝ)⁻¹)) *
          (∑ r ∈ Finset.Icc 1 K,
            Polynomial.C (Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
              Polynomial.X ^ (r + 2)) * Polynomial.X ^ r) ^ k) -
      (∑ ℓ ∈ Finset.range (K + 1),
        Polynomial.C (edgeworthCharPoly γ ℓ) * Polynomial.X ^ ℓ) := by
  have hsub := Polynomial.dvd_modByMonic_sub
    (∑ k ∈ Finset.range (K + 1),
      Polynomial.C (Polynomial.C ((k.factorial : ℝ)⁻¹)) *
        (∑ r ∈ Finset.Icc 1 K, Polynomial.C (Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
          Polynomial.X ^ (r + 2)) * Polynomial.X ^ r) ^ k)
    (Polynomial.X ^ (K + 1))
  rw [edgeworthCharPoly_trunc_exp_eq γ K] at hsub
  obtain ⟨R, hR⟩ := hsub; exact ⟨-R, by linear_combination -hR⟩

private def hermiteMap : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ where
  toFun p := p.sum fun d c ↦ Polynomial.C c * (Polynomial.hermite d).map (Int.castRingHom ℝ)
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
  map_smul' r p := by
    rw [RingHom.id_apply, Polynomial.sum_smul_index _ _ _ (fun _ ↦ by simp), Polynomial.smul_sum]
    simp only [Polynomial.smul_eq_C_mul, map_mul, mul_assoc]

private lemma hermiteMap_C_mul_X_pow (c : ℝ) (d : ℕ) :
    hermiteMap (Polynomial.C c * Polynomial.X ^ d) =
      Polynomial.C c * (Polynomial.hermite d).map (Int.castRingHom ℝ) := by
  rw [hermiteMap, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index _ _ (by simp)]

/-- Edgeworth polynomial `Q_ℓ(x)` obtained by replacing `X ^ d` in `edgeworthCharPoly γ ℓ` with
`(Polynomial.hermite d).map (Int.castRingHom ℝ)`. -/
def edgeworthPoly (γ : ℕ → ℝ) (ℓ : ℕ) : Polynomial ℝ :=
  (edgeworthCharPoly γ ℓ).sum fun d c ↦
    Polynomial.C c * (Polynomial.hermite d).map (Int.castRingHom ℝ)

/-- Definitional expansion of `edgeworthPoly`. -/
theorem edgeworthPoly_def (γ : ℕ → ℝ) (ℓ : ℕ) :
    edgeworthPoly γ ℓ = (edgeworthCharPoly γ ℓ).sum fun d c ↦
      Polynomial.C c * (Polynomial.hermite d).map (Int.castRingHom ℝ) := rfl

private lemma edgeworthPoly_eq_hermiteMap (γ : ℕ → ℝ) (ℓ : ℕ) :
    edgeworthPoly γ ℓ = hermiteMap (edgeworthCharPoly γ ℓ) := rfl

/-- Constant-order Edgeworth polynomial: `edgeworthPoly γ 0 = 1`. -/
@[simp, grind =] theorem edgeworthPoly_zero (γ : ℕ → ℝ) : edgeworthPoly γ 0 = 1 := by
  rw [edgeworthPoly_eq_hermiteMap, edgeworthCharPoly_zero]; simpa using hermiteMap_C_mul_X_pow 1 0

/-- First-order Edgeworth polynomial: `edgeworthPoly γ 1 = (γ 3 / 6) • (hermite 3).map ℝ`. -/
@[simp] theorem edgeworthPoly_one (γ : ℕ → ℝ) :
    edgeworthPoly γ 1 = (γ 3 / 6) • (Polynomial.hermite 3).map (Int.castRingHom ℝ) := by
  rw [edgeworthPoly_eq_hermiteMap, edgeworthCharPoly_one, hermiteMap_C_mul_X_pow,
    Polynomial.smul_eq_C_mul]

/-- Explicit evaluation: `eval x (edgeworthPoly γ 1) = (γ 3 / 6) * (x ^ 3 - 3 * x)`. -/
theorem eval_edgeworthPoly_one (γ : ℕ → ℝ) (x : ℝ) :
    Polynomial.eval x (edgeworthPoly γ 1) = (γ 3 / 6) * (x ^ 3 - 3 * x) := by
  have h3 : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.hermite_succ, Polynomial.hermite_one, Polynomial.derivative_X]; ring
    rw [Polynomial.hermite_succ, h2, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one]
    simp only [Polynomial.C_ofNat, Nat.cast_ofNat]; ring
  rw [edgeworthPoly_one, Polynomial.eval_smul, smul_eq_mul, h3]; simp

/-- Explicit partition expansion of `edgeworthPoly γ ℓ` over `Nat.Partition ℓ`. -/
theorem edgeworthPoly_eq_sum_partition (γ : ℕ → ℝ) (ℓ : ℕ) :
    edgeworthPoly γ ℓ =
      ∑ p : Nat.Partition ℓ,
        Polynomial.C (∏ r ∈ Finset.Icc 1 ℓ, ((p.parts.count r).factorial : ℝ)⁻¹ *
            (γ (r + 2) / ((r + 2).factorial : ℝ)) ^ p.parts.count r) *
          (Polynomial.hermite (ℓ + 2 * p.parts.card)).map (Int.castRingHom ℝ) := by
  rw [edgeworthPoly_eq_hermiteMap, edgeworthCharPoly_eq_sum_partition, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ hermiteMap_C_mul_X_pow _ _

/-- Degree bound for `edgeworthPoly`: `(edgeworthPoly γ ℓ).natDegree ≤ 3 * ℓ`. -/
theorem natDegree_edgeworthPoly_le (γ : ℕ → ℝ) (ℓ : ℕ) : (edgeworthPoly γ ℓ).natDegree ≤ 3 * ℓ := by
  rw [edgeworthPoly_eq_sum_partition]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
  have hcard := (multiset_card_le_sum_of_pos fun r hr ↦ p.parts_pos hr).trans_eq p.parts_sum
  have hdeg : ((Polynomial.hermite (ℓ + 2 * p.parts.card)).map (Int.castRingHom ℝ)).natDegree ≤
      ℓ + 2 * p.parts.card := (Polynomial.natDegree_map_le).trans (by simp)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hdeg.trans (by omega))

/-- Parity of `edgeworthPoly γ ℓ` under negation. -/
theorem aeval_neg_edgeworthPoly (γ : ℕ → ℝ) (ℓ : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (edgeworthPoly γ ℓ) =
      (-1 : ℝ) ^ ℓ * Polynomial.aeval x (edgeworthPoly γ ℓ) := by
  rw [edgeworthPoly_eq_sum_partition, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have hH : Polynomial.aeval (-x)
      ((Polynomial.hermite (ℓ + 2 * p.parts.card)).map (Int.castRingHom ℝ)) =
      (-1 : ℝ) ^ (ℓ + 2 * p.parts.card) *
        Polynomial.aeval x ((Polynomial.hermite (ℓ + 2 * p.parts.card)).map (Int.castRingHom ℝ)) :=
    by simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using
      aeval_neg_hermite (ℓ + 2 * p.parts.card) x
  have hpow : (-1 : ℝ) ^ (ℓ + 2 * p.parts.card) = (-1 : ℝ) ^ ℓ := by rw [pow_add, pow_mul]; simp
  rw [hH, hpow]; ring

/-! ### 3. Edgeworth Density, Characteristic Function, Fourier Identities, and `expDerivPoly` -/

/-- Order-`s` Edgeworth approximation to the normalized density at sample size `n`. -/
def edgeworthDensity (γ : ℕ → ℝ) (s n : ℕ) (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x *
    (1 + ∑ ℓ ∈ Finset.Icc 1 (s - 2), Polynomial.eval x (edgeworthPoly γ ℓ) * (Real.sqrt n)⁻¹ ^ ℓ)

/-- Definitional expansion of `edgeworthDensity`. -/
theorem edgeworthDensity_def (γ : ℕ → ℝ) (s n : ℕ) (x : ℝ) :
    edgeworthDensity γ s n x = gaussianPDFReal 0 1 x *
      (1 + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
        Polynomial.eval x (edgeworthPoly γ ℓ) * (Real.sqrt n)⁻¹ ^ ℓ) := rfl

/-- When `s ≤ 2`, `edgeworthDensity γ s n x` reduces to `gaussianPDFReal 0 1 x`. -/
@[simp, grind =] theorem edgeworthDensity_of_le (γ : ℕ → ℝ) {s : ℕ} (hs : s ≤ 2) (n : ℕ) (x : ℝ) :
    edgeworthDensity γ s n x = gaussianPDFReal 0 1 x := by
  rw [edgeworthDensity_def, Nat.sub_eq_zero_of_le hs]; simp

/-- At `n = 0`, `edgeworthDensity γ s 0 x` reduces to `gaussianPDFReal 0 1 x`. -/
@[simp] theorem edgeworthDensity_zero_n (γ : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    edgeworthDensity γ s 0 x = gaussianPDFReal 0 1 x := by
  rw [edgeworthDensity_def, Finset.sum_eq_zero (fun ℓ hℓ ↦ by
    simp [zero_pow (by have := (Finset.mem_Icc.mp hℓ).1; omega : ℓ ≠ 0)]), add_zero, mul_one]

/-- Continuity of `edgeworthDensity γ s n`. -/
@[fun_prop] theorem continuous_edgeworthDensity (γ : ℕ → ℝ) (s n : ℕ) :
    Continuous (edgeworthDensity γ s n) := by
  rw [funext (edgeworthDensity_def γ s n), funext gaussianPDFReal_zero_one_eq]; fun_prop

/-- Every polynomial moment `x ^ k * edgeworthDensity γ s n x` is integrable on `ℝ`. -/
theorem integrable_pow_mul_edgeworthDensity (γ : ℕ → ℝ) (s n k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * edgeworthDensity γ s n x) := by
  let P : Polynomial ℝ := 1 + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
    Polynomial.C ((Real.sqrt n)⁻¹ ^ ℓ) * edgeworthPoly γ ℓ
  have h : (fun x : ℝ ↦ x ^ k * edgeworthDensity γ s n x) =
      fun x ↦ Polynomial.eval x (Polynomial.X ^ k * P) * gaussianPDFReal 0 1 x := by
    ext x; rw [edgeworthDensity_def]
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_C]
    simp_rw [mul_comm ((Real.sqrt n)⁻¹ ^ _)]; ring
  rw [h]; exact integrable_aeval_mul_gaussianPDFReal (Polynomial.X ^ k * P)

/-- Integrability of `edgeworthDensity γ s n` on `ℝ`. -/
@[fun_prop] theorem integrable_edgeworthDensity (γ : ℕ → ℝ) (s n : ℕ) :
    Integrable (edgeworthDensity γ s n) := by
  simpa using integrable_pow_mul_edgeworthDensity γ s n 0

/-- Order-`s` Edgeworth characteristic function at sample size `n`. -/
def edgeworthCharFun (γ : ℕ → ℝ) (s n : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) * (1 + ∑ ℓ ∈ Finset.Icc 1 (s - 2),
    Polynomial.aeval (Complex.I * u) (edgeworthCharPoly γ ℓ) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))

/-- Definitional expansion of `edgeworthCharFun`. -/
theorem edgeworthCharFun_def (γ : ℕ → ℝ) (s n : ℕ) (u : ℝ) :
    edgeworthCharFun γ s n u = Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) *
      (1 + ∑ ℓ ∈ Finset.Icc 1 (s - 2), Polynomial.aeval (Complex.I * u)
        (edgeworthCharPoly γ ℓ) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) := rfl

/-- When `s ≤ 2`, `edgeworthCharFun γ s n u` reduces to `exp (-u ^ 2 / 2)`. -/
@[simp, grind =] theorem edgeworthCharFun_of_le (γ : ℕ → ℝ) {s : ℕ} (hs : s ≤ 2) (n : ℕ)
    (u : ℝ) : edgeworthCharFun γ s n u = Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [edgeworthCharFun_def, Nat.sub_eq_zero_of_le hs]; simp

/-- At `n = 0`, `edgeworthCharFun γ s 0 u` reduces to `exp (-u ^ 2 / 2)`. -/
@[simp] theorem edgeworthCharFun_zero_n (γ : ℕ → ℝ) (s : ℕ) (u : ℝ) :
    edgeworthCharFun γ s 0 u = Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [edgeworthCharFun_def, Finset.sum_eq_zero (fun ℓ hℓ ↦ by
    simp [zero_pow (by have := (Finset.mem_Icc.mp hℓ).1; omega : ℓ ≠ 0)]), add_zero, mul_one]

/-- Evaluating `edgeworthCharFun γ s n` at frequency `0` gives `1`. -/
@[simp, grind =]
theorem edgeworthCharFun_zero (γ : ℕ → ℝ) (s n : ℕ) : edgeworthCharFun γ s n 0 = 1 := by
  rw [edgeworthCharFun_def]
  have hzero : ∑ ℓ ∈ Finset.Icc 1 (s - 2),
      Polynomial.aeval (0 : ℂ) (edgeworthCharPoly γ ℓ) *
        (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hev := eval_zero_edgeworthCharPoly (γ := γ) (Finset.mem_Icc.mp hℓ).1
    have ha : Polynomial.aeval (0 : ℂ) (edgeworthCharPoly γ ℓ) =
        ((Polynomial.eval 0 (edgeworthCharPoly γ ℓ) : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def, ← Complex.coe_algebraMap]
      simpa using Polynomial.eval₂_hom Complex.ofRealHom (0 : ℝ) (p := edgeworthCharPoly γ ℓ)
    simp [ha, hev]
  simp only [Complex.ofReal_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero,
    Complex.exp_zero, one_mul]
  rw [hzero, add_zero]

private def edgeworthCharFunPoly (γ : ℕ → ℝ) (s n : ℕ) : Polynomial ℂ :=
  1 + ∑ ℓ ∈ Finset.Icc 1 (s - 2), Polynomial.C (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
    ((edgeworthCharPoly γ ℓ).map (Complex.ofRealHom)).comp (Polynomial.C Complex.I * Polynomial.X)

private lemma edgeworthCharFun_eq_poly_mul_gaussian (γ : ℕ → ℝ) (s n : ℕ) (u : ℝ) :
    edgeworthCharFun γ s n u =
      (edgeworthCharFunPoly γ s n).eval (u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [edgeworthCharFun_def, mul_comm]; congr 1
  simp only [edgeworthCharFunPoly, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [Polynomial.aeval_def, ← Complex.coe_algebraMap, Polynomial.eval₂_eq_eval_map, mul_comm]; rfl

/-- `edgeworthCharFun γ s n` is `C^∞` on `ℝ`. -/
@[fun_prop]
theorem contDiff_edgeworthCharFun (γ : ℕ → ℝ) (s n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (edgeworthCharFun γ s n) := by
  rw [show edgeworthCharFun γ s n = fun u : ℝ ↦ (edgeworthCharFunPoly γ s n).eval (u : ℂ) *
      Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))
      from funext (edgeworthCharFun_eq_poly_mul_gaussian γ s n)]
  have hpoly_c : ContDiff ℂ ⊤ (fun z : ℂ ↦ (edgeworthCharFunPoly γ s n).eval z) := by
    induction (edgeworthCharFunPoly γ s n) using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [Polynomial.eval_add] using hp.add hq
    | monomial m a =>
      have hmon : (fun z : ℂ ↦ (Polynomial.monomial m a).eval z) = fun z : ℂ ↦ a * z ^ m :=
        funext fun z ↦ Polynomial.eval_monomial
      rw [hmon]; fun_prop
  have hpoly : ContDiff ℝ ⊤ (fun u : ℝ ↦ (edgeworthCharFunPoly γ s n).eval (u : ℂ)) :=
    (hpoly_c.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ ⊤ (fun u : ℝ ↦ Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun u : ℝ ↦ u ^ 2 / 2))).neg
  exact (hpoly.mul hexp).of_le le_top

private lemma iteratedDeriv_poly_mul_gaussianCF (m : ℕ) (Q : Polynomial ℂ) :
    ∃ Q' : Polynomial ℂ, ∀ u : ℝ,
      iteratedDeriv m (fun y : ℝ ↦ Q.eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u =
        Q'.eval (u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  induction m generalizing Q with
  | zero => exact ⟨Q, fun u ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Q₁, hQ₁⟩ := ih Q
    refine ⟨Polynomial.derivative Q₁ - Polynomial.X * Q₁, fun u ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hQ₁]
    have hp := (Q₁.hasDerivAt (u : ℂ)).comp_ofReal
    have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))
        (-(u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) u := by
      have hr : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-u) u := by
        convert (((hasDerivAt_pow 2 u).div_const 2).neg) using 1; ring
      simpa [mul_comm] using hr.ofReal_comp.cexp
    have hm : HasDerivAt (fun y : ℝ ↦ Q₁.eval (y : ℂ) *
        Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) _ u := hp.mul he
    rw [hm.deriv]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma integrable_poly_mul_gaussianCF (Q : Polynomial ℂ) :
    Integrable (fun u : ℝ ↦ Q.eval (u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) := by
  have hsum : (fun u : ℝ ↦ Q.eval (u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) =
      fun u : ℝ ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ((u : ℂ) ^ k * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) := by
    ext u; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul ?_ _
  refine ((integrable_pow_mul_gaussianPDFReal k).const_mul (Real.sqrt (2 * Real.pi))).norm.mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  have hexp : (-((u ^ 2 / 2 : ℝ) : ℂ)).re = -(u ^ 2 / 2) := by
    rw [Complex.neg_re, Complex.ofReal_re]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, hexp, Real.norm_eq_abs,
    gaussianPDFReal_zero_one_eq, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by
    rw [mul_left_comm (Real.sqrt (2 * Real.pi)), ← mul_assoc (Real.sqrt (2 * Real.pi)),
      mul_inv_cancel₀ hpos.ne', one_mul])

/-- Every iterated derivative of `edgeworthCharFun γ s n` is integrable on `ℝ`. -/
theorem integrable_iteratedDeriv_edgeworthCharFun (γ : ℕ → ℝ) (s n m : ℕ) :
    Integrable (iteratedDeriv m (edgeworthCharFun γ s n)) := by
  obtain ⟨Q', hQ'⟩ := iteratedDeriv_poly_mul_gaussianCF m (edgeworthCharFunPoly γ s n)
  rw [show edgeworthCharFun γ s n = fun u : ℝ ↦ (edgeworthCharFunPoly γ s n).eval (u : ℂ) *
      Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))
      from funext (edgeworthCharFun_eq_poly_mul_gaussian γ s n)]
  exact (integrable_poly_mul_gaussianCF Q').congr (ae_of_all _ fun u ↦ (hQ' u).symm)

private lemma integral_hermiteMap_mul_gaussianPDFReal_cexp (p : Polynomial ℝ) (u : ℝ) :
    ∫ x : ℝ, ((Polynomial.eval x (hermiteMap p) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
        Complex.exp (Complex.I * u * x) =
      Polynomial.aeval (Complex.I * u) p * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
  have hsum : (fun x : ℝ ↦ ((Polynomial.eval x (hermiteMap p) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
        Complex.exp (Complex.I * u * x)) =
      fun x : ℝ ↦ ∑ d ∈ p.support, ((p.coeff d : ℝ) : ℂ) *
        (((Polynomial.aeval x (Polynomial.hermite d) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * x)) := by
    ext x; conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq p]
    rw [Polynomial.sum_def, map_sum, Polynomial.eval_finsetSum]
    simp_rw [hermiteMap_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      show ∀ q : Polynomial ℤ, Polynomial.eval₂ (Int.castRingHom ℝ) x q = Polynomial.aeval x q from
        fun _ ↦ rfl]
    rw [Finset.sum_mul]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hsum, integral_finsetSum _ fun d _ ↦
    (integrable_hermite_mul_gaussianPDFReal_cexp d u).const_mul _]
  conv_rhs => rw [← Polynomial.sum_C_mul_X_pow_eq p]
  rw [Polynomial.sum_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul, integral_hermite_mul_gaussianPDFReal_cexp]
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]; ring

/-- Exact Fourier transform identity:
`∫ x, (edgeworthDensity γ s n x : ℂ) * exp (I * u * x) = edgeworthCharFun γ s n u`. -/
theorem edgeworthCharFun_eq_fourierIntegral (γ : ℕ → ℝ) (s n : ℕ) (u : ℝ) :
    ∫ x : ℝ, (edgeworthDensity γ s n x : ℂ) * Complex.exp (Complex.I * u * x) =
      edgeworthCharFun γ s n u := by
  have hsplit : (fun x : ℝ ↦ (edgeworthDensity γ s n x : ℂ) * Complex.exp (Complex.I * u * x)) =
      fun x : ℝ ↦ ((Polynomial.eval x (hermiteMap 1) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
          Complex.exp (Complex.I * u * x) +
        ∑ ℓ ∈ Finset.Icc 1 (s - 2), (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
          (((Polynomial.eval x (edgeworthPoly γ ℓ) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
            Complex.exp (Complex.I * u * x)) := by
    ext x
    rw [edgeworthDensity_def, show hermiteMap 1 = 1 from by simpa using hermiteMap_C_mul_X_pow 1 0]
    simp only [Polynomial.eval_one, one_mul, mul_one, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sum, add_mul, Finset.sum_mul, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
  rw [hsplit, integral_add (integrable_aeval_mul_gaussianPDFReal_cexp _ u)
    (integrable_finsetSum _ fun ℓ _ ↦ (integrable_aeval_mul_gaussianPDFReal_cexp _ u).const_mul _),
    integral_hermiteMap_mul_gaussianPDFReal_cexp, map_one, one_mul,
    integral_finsetSum _ fun ℓ _ ↦ (integrable_aeval_mul_gaussianPDFReal_cexp _ u).const_mul _,
    edgeworthCharFun_def, mul_add, mul_one, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [integral_const_mul, edgeworthPoly_eq_hermiteMap, integral_hermiteMap_mul_gaussianPDFReal_cexp]
  ring

private lemma inv_two_pi_mul_integral_poly_mul_gaussianCF (p : Polynomial ℝ) (x : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ u : ℝ, Complex.exp (-Complex.I * u * x) *
          (Polynomial.aeval (Complex.I * u) p * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) =
      ((Polynomial.eval x (hermiteMap p) * gaussianPDFReal 0 1 x : ℝ) : ℂ) := by
  have hint_term : ∀ d : ℕ, (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, Complex.exp (-Complex.I * u * x) *
        ((Complex.I * u) ^ d * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) =
      ((Polynomial.aeval x (Polynomial.hermite d) * gaussianPDFReal 0 1 x : ℝ) : ℂ) := fun d ↦ by
    have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h2pi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
    have heq : (fun u : ℝ ↦ Complex.exp (-Complex.I * u * x) *
        ((Complex.I * u) ^ d * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) =
      fun u : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ d *
        (((u ^ d * gaussianPDFReal 0 1 u : ℝ) : ℂ) * Complex.exp (-Complex.I * x * u)) := by
      ext u
      have hexp_u : Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) =
          ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      have hcexp : Complex.exp (-Complex.I * ↑u * ↑x) = Complex.exp (-Complex.I * ↑x * ↑u) := by
        congr 1; ring
      rw [hexp_u, hcexp, gaussianPDFReal_zero_one_eq, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_inv, mul_pow]
      calc Complex.exp (-Complex.I * ↑x * ↑u) *
            (Complex.I ^ d * ↑u ^ d * ↑(Real.exp (-(u ^ 2 / 2))))
          = 1 * (Complex.exp (-Complex.I * ↑x * ↑u) *
              (Complex.I ^ d * ↑u ^ d * ↑(Real.exp (-(u ^ 2 / 2))))) := (one_mul _).symm
        _ = (↑√(2 * π) * (↑(√(2 * π))⁻¹ : ℂ)) * (Complex.exp (-Complex.I * ↑x * ↑u) *
              (Complex.I ^ d * ↑u ^ d * ↑(Real.exp (-(u ^ 2 / 2))))) := by rw [h2pi]
        _ = _ := by rw [Complex.ofReal_inv]; ring
    have hpowI : Complex.I ^ d * (-Complex.I) ^ d = 1 := by
      rw [← mul_pow, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
        one_pow]
    have hsqrt_div : (2 * (Real.pi : ℂ))⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
      have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi)
      rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, ← Complex.ofReal_inv]
      congr 1; field_simp [Real.two_pi_pos.ne', hpos.ne']; linarith [hsq]
    have hexp_eq : Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
    rw [heq, integral_const_mul, integral_pow_mul_gaussianPDFReal_cexp_neg]
    calc (2 * (Real.pi : ℂ))⁻¹ * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.I ^ d *
          ((-Complex.I) ^ d * (Polynomial.aeval x (Polynomial.hermite d) : ℂ) *
            Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ))))
        = ((2 * (Real.pi : ℂ))⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
            (Complex.I ^ d * (-Complex.I) ^ d) * (Polynomial.aeval x (Polynomial.hermite d) : ℂ) *
            Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) := by ring
      _ = _ := by
          rw [hsqrt_div, hpowI, mul_one, hexp_eq, gaussianPDFReal_zero_one_eq]; push_cast; ring
  have hsum_int : (fun u : ℝ ↦ Complex.exp (-Complex.I * u * x) *
        (Polynomial.aeval (Complex.I * u) p * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) =
      fun u : ℝ ↦ ∑ d ∈ p.support, ((p.coeff d : ℝ) : ℂ) * (Complex.exp (-Complex.I * u * x) *
        ((Complex.I * u) ^ d * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := by
    ext u; conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq p]
    rw [Polynomial.sum_def, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]; ring
  have hint_each : ∀ d : ℕ, Integrable (fun u : ℝ ↦ Complex.exp (-Complex.I * u * x) *
      ((Complex.I * u) ^ d * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := fun d ↦ by
    have hq : Integrable (fun u : ℝ ↦
        (Complex.I * (u : ℂ)) ^ d * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) := by
      have hpe : (fun u : ℝ ↦ (Complex.I * (u : ℂ)) ^ d * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) =
          fun u : ℝ ↦ ((Polynomial.C Complex.I * Polynomial.X) ^ d).eval (u : ℂ) *
            Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by ext u; simp
      rw [hpe]; exact integrable_poly_mul_gaussianCF _
    refine hq.norm.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, show -Complex.I * (u : ℂ) * (x : ℂ) = ((-(u * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hsum_int, integral_finsetSum _ fun d _ ↦ (hint_each d).const_mul _, Finset.mul_sum]
  conv_rhs => rw [← Polynomial.sum_C_mul_X_pow_eq p]
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_finsetSum]
  simp_rw [hermiteMap_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
    show ∀ q : Polynomial ℤ, Polynomial.eval₂ (Int.castRingHom ℝ) x q = Polynomial.aeval x q from
      fun _ ↦ rfl]
  rw [Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul, mul_left_comm, hint_term d]
  simp only [Complex.ofReal_mul]; ring

/-- Inverse Fourier representation of `edgeworthDensity γ s n`:
`(edgeworthDensity γ s n x : ℂ) = (2π)⁻¹ * ∫ u, exp (-I * u * x) * edgeworthCharFun γ s n u`. -/
theorem ofReal_edgeworthDensity_eq_inv_two_pi_mul_integral_cexp (γ : ℕ → ℝ) (s n : ℕ) (x : ℝ) :
    (edgeworthDensity γ s n x : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ u : ℝ, Complex.exp (-Complex.I * u * x) * edgeworthCharFun γ s n u := by
  have hint : ∀ p : Polynomial ℝ, Integrable (fun u : ℝ ↦ Complex.exp (-Complex.I * u * x) *
      (Polynomial.aeval (Complex.I * u) p * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := fun p ↦ by
    have hpe : (fun u : ℝ ↦
        Polynomial.aeval (Complex.I * (u : ℂ)) p * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) =
        fun u : ℝ ↦ ((p.map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X)).eval
          (u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
      ext u; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    refine ((integrable_poly_mul_gaussianCF _).congr
      (ae_of_all _ fun u ↦ (congrFun hpe u).symm)).norm.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, show -Complex.I * (u : ℂ) * (x : ℂ) = ((-(u * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : (fun u : ℝ ↦ Complex.exp (-Complex.I * u * x) * edgeworthCharFun γ s n u) =
      fun u : ℝ ↦ Complex.exp (-Complex.I * u * x) *
          (Polynomial.aeval (Complex.I * u) (1 : Polynomial ℝ) *
            Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) +
        ∑ ℓ ∈ Finset.Icc 1 (s - 2), (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * u * x) *
            (Polynomial.aeval (Complex.I * u) (edgeworthCharPoly γ ℓ) *
              Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := by
    ext u; rw [edgeworthCharFun_def, map_one, one_mul, mul_add, mul_one, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
  rw [hsplit, integral_add (hint 1) (integrable_finsetSum _ fun ℓ _ ↦ (hint _).const_mul _),
    integral_finsetSum _ fun ℓ _ ↦ (hint _).const_mul _, mul_add,
    inv_two_pi_mul_integral_poly_mul_gaussianCF 1 x,
    show hermiteMap 1 = 1 from by simpa using hermiteMap_C_mul_X_pow 1 0,
    Finset.mul_sum, edgeworthDensity_def]
  simp only [Polynomial.eval_one, one_mul, mul_add, mul_one, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  calc (↑(gaussianPDFReal 0 1 x) : ℂ) * (↑(Polynomial.eval x (edgeworthPoly γ ℓ)) *
        (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))
      = (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
          ((Polynomial.eval x (hermiteMap (edgeworthCharPoly γ ℓ)) *
            gaussianPDFReal 0 1 x : ℝ) : ℂ) := by
          rw [edgeworthPoly_eq_hermiteMap]; push_cast; ring
    _ = _ := by
          rw [← inv_two_pi_mul_integral_poly_mul_gaussianCF (edgeworthCharPoly γ ℓ) x,
            integral_const_mul]; ring

private lemma integrable_cexp_mul_iteratedDeriv_edgeworthCharFun (γ : ℕ → ℝ) (s n k : ℕ) (x : ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (-Complex.I * u * x) * iteratedDeriv k (edgeworthCharFun γ s n) u) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (-Complex.I * u * x)) := by fun_prop
  have hcd : ContDiff ℝ (k : WithTop ℕ∞) (edgeworthCharFun γ s n) := contDiff_edgeworthCharFun γ s n
  refine (integrable_iteratedDeriv_edgeworthCharFun γ s n k).norm.mono'
    ((hcont.mul (hcd.continuous_iteratedDeriv' k)).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, show -Complex.I * (u : ℂ) * (x : ℂ) = ((-(u * x) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `m`-fold integration by parts on `ℝ` for `edgeworthCharFun`:
`(I * x) ^ m * (edgeworthDensity γ s n x : ℂ) =
  (2π)⁻¹ * ∫ u, exp (-I * u * x) * iteratedDeriv m (edgeworthCharFun γ s n) u`. -/
theorem integral_iteratedDeriv_edgeworthCharFun (γ : ℕ → ℝ) (s n m : ℕ) (x : ℝ) :
    (Complex.I * x) ^ m * (edgeworthDensity γ s n x : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ u : ℝ, Complex.exp (-Complex.I * u * x) *
          iteratedDeriv m (edgeworthCharFun γ s n) u := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    exact ofReal_edgeworthDensity_eq_inv_two_pi_mul_integral_cexp γ s n x
  | succ m ih =>
    let e : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * u * x)
    let e' : ℝ → ℂ := fun u ↦ (-Complex.I * x) * Complex.exp (-Complex.I * u * x)
    let v : ℝ → ℂ := iteratedDeriv m (edgeworthCharFun γ s n)
    let v' : ℝ → ℂ := iteratedDeriv (m + 1) (edgeworthCharFun γ s n)
    have he : ∀ u ∈ tsupport v, HasDerivAt e (e' u) u := fun u _ ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ -Complex.I * (y : ℂ) * (x : ℂ)) (-Complex.I * x) u := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I)).mul_const (x : ℂ)
      simpa [e, e', mul_comm] using hl.cexp
    have hv : ∀ u ∈ tsupport e, HasDerivAt v (v' u) u := fun u _ ↦ by
      have hcd : ContDiff ℝ (m + 1 : ℕ) (edgeworthCharFun γ s n) := contDiff_edgeworthCharFun γ s n
      have hd := (hcd.differentiable_iteratedDeriv m (mod_cast m.lt_succ_self) u).hasDerivAt
      rwa [show deriv v u = v' u by dsimp [v, v']; rw [iteratedDeriv_succ]] at hd
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable he hv
      (integrable_cexp_mul_iteratedDeriv_edgeworthCharFun γ s n (m + 1) x)
      (((integrable_cexp_mul_iteratedDeriv_edgeworthCharFun γ s n m x).const_mul
        (-Complex.I * (x : ℂ))).congr (ae_of_all _ fun u ↦ by dsimp [e', v]; ring))
      (integrable_cexp_mul_iteratedDeriv_edgeworthCharFun γ s n m x)
    have hRHS : -∫ u : ℝ, e' u * v u = (Complex.I * x) * ∫ u : ℝ,
        Complex.exp (-Complex.I * u * x) * iteratedDeriv m (edgeworthCharFun γ s n) u := by
      rw [← integral_neg, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp [e', v]; ring)
    have hibp' : ∫ u : ℝ, e u * v' u = (Complex.I * x) * ∫ u : ℝ,
        Complex.exp (-Complex.I * u * x) * iteratedDeriv m (edgeworthCharFun γ s n) u := by
      simpa only [hRHS] using hibp
    calc (Complex.I * x) ^ (m + 1) * (edgeworthDensity γ s n x : ℂ)
        = (Complex.I * x) * ((Complex.I * x) ^ m * (edgeworthDensity γ s n x : ℂ)) := by
            rw [pow_succ', mul_assoc]
      _ = (2 * (Real.pi : ℂ))⁻¹ * ((Complex.I * x) * ∫ u : ℝ,
            Complex.exp (-Complex.I * u * x) * iteratedDeriv m (edgeworthCharFun γ s n) u) := by
          rw [ih]; ring
      _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, e u * v' u := by rw [hibp']

/-- Interval-integral limit formulation of `integral_iteratedDeriv_edgeworthCharFun`. -/
theorem edgeworthDensity_mul_pow_eq_intervalIntegral (γ : ℕ → ℝ) (s n m : ℕ) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ u in (-R)..R,
        Complex.exp (-Complex.I * u * x) * iteratedDeriv m (edgeworthCharFun γ s n) u)
      atTop (𝓝 ((Complex.I * x) ^ m * (edgeworthDensity γ s n x : ℂ))) := by
  rw [integral_iteratedDeriv_edgeworthCharFun]
  exact (intervalIntegral_tendsto_integral
    (integrable_cexp_mul_iteratedDeriv_edgeworthCharFun γ s n m x)
    tendsto_neg_atTop_atBot tendsto_id).const_mul _

/-- Complete exponential Bell multivariate polynomial `B_m(X_0, ..., X_{m-1})`. -/
def expDerivMvPoly : ℕ → MvPolynomial ℕ ℂ
  | 0 => 1
  | m + 1 =>
    (Finset.range (m + 1)).attach.sum fun k ↦
      ((m.choose k.val : ℕ) : MvPolynomial ℕ ℂ) * MvPolynomial.X k.val * expDerivMvPoly (m - k.val)
termination_by m => m
decreasing_by have hk := Finset.mem_range.mp k.property; omega

/-- Base case `expDerivMvPoly 0 = 1`. -/
@[simp, grind =] theorem expDerivMvPoly_zero : expDerivMvPoly 0 = 1 := by rw [expDerivMvPoly]

/-- Recursive Bell-polynomial identity for `expDerivMvPoly (m + 1)`. -/
theorem expDerivMvPoly_succ (m : ℕ) :
    expDerivMvPoly (m + 1) = ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℕ) : MvPolynomial ℕ ℂ) * MvPolynomial.X k * expDerivMvPoly (m - k) := by
  rw [expDerivMvPoly]; exact Finset.sum_attach (Finset.range (m + 1)) fun k ↦
    ((m.choose k : ℕ) : MvPolynomial ℕ ℂ) * MvPolynomial.X k * expDerivMvPoly (m - k)

/-- Jet-evaluated exponential-derivative polynomial `MvPolynomial.eval jet (expDerivMvPoly m)`. -/
def expDerivPoly (m : ℕ) (jet : ℕ → ℂ) : ℂ := MvPolynomial.eval jet (expDerivMvPoly m)

/-- Definitional expansion of `expDerivPoly`. -/
theorem expDerivPoly_def (m : ℕ) (jet : ℕ → ℂ) :
    expDerivPoly m jet = MvPolynomial.eval jet (expDerivMvPoly m) := rfl

/-- Base case `expDerivPoly 0 jet = 1`. -/
@[simp, grind =] theorem expDerivPoly_zero (jet : ℕ → ℂ) : expDerivPoly 0 jet = 1 := by
  rw [expDerivPoly_def, expDerivMvPoly_zero, map_one]

/-- Recursive evaluation identity for `expDerivPoly (m + 1)`. -/
theorem expDerivPoly_succ (m : ℕ) (jet : ℕ → ℂ) :
    expDerivPoly (m + 1) jet =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * jet k * expDerivPoly (m - k) jet := by
  rw [expDerivPoly_def, expDerivMvPoly_succ, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [expDerivPoly_def]

/-- First-order evaluation: `expDerivPoly 1 jet = jet 0`. -/
@[simp] theorem expDerivPoly_one (jet : ℕ → ℂ) : expDerivPoly 1 jet = jet 0 := by
  rw [expDerivPoly_succ]; simp

/-- Second-order evaluation: `expDerivPoly 2 jet = jet 0 ^ 2 + jet 1`. -/
theorem expDerivPoly_two (jet : ℕ → ℂ) : expDerivPoly 2 jet = jet 0 ^ 2 + jet 1 := by
  rw [expDerivPoly_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring

/-- `expDerivPoly m jet` depends only on the jet coordinates `jet r` for `r < m`. -/
theorem expDerivPoly_congr {m : ℕ} {jet₁ jet₂ : ℕ → ℂ} (h : ∀ r < m, jet₁ r = jet₂ r) :
    expDerivPoly m jet₁ = expDerivPoly m jet₂ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [expDerivPoly_succ, expDerivPoly_succ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      rw [h k hk_lt, ih (m - k) (by omega) fun r hr ↦ h r (by omega)]

/-- Inductive exponential-derivative formula: if `g : ℝ → ℂ` is `C^m` at `u`, then
`iteratedDeriv m (Complex.exp ∘ g) u =
  expDerivPoly m (fun r ↦ iteratedDeriv (r + 1) g u) * exp (g u)`. -/
theorem iteratedDeriv_comp_exp {m : ℕ} {g : ℝ → ℂ} {u : ℝ} (hg : ContDiffAt ℝ m g u) :
    iteratedDeriv m (Complex.exp ∘ g) u =
      expDerivPoly m (fun r ↦ iteratedDeriv (r + 1) g u) * Complex.exp (g u) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hderiv_ev : deriv (Complex.exp ∘ g) =ᶠ[𝓝 u] fun y ↦ deriv g y * Complex.exp (g y) := by
        filter_upwards [hg.eventually (by simp)] with y hy
        change deriv (fun z ↦ Complex.exp (g z)) y = deriv g y * Complex.exp (g y)
        rw [deriv_cexp (hy.differentiableAt (by simp)), mul_comm]
      have hderiv_cd : ContDiffAt ℝ m (deriv g) u :=
        ContDiffAt.derivWithin hg (m := (m : WithTop ℕ∞)) (by simp)
      have hexp_cd : ContDiffAt ℝ m (fun y ↦ Complex.exp (g y)) u :=
        (hg.of_le (by exact_mod_cast Nat.le_succ m)).cexp
      have hmul := iteratedDeriv_fun_mul (n := m) hderiv_cd hexp_cd
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m, hmul, expDerivPoly_succ,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ih_k := ih (m - k) (by omega) (hg.of_le (by exact_mod_cast (by omega : m - k ≤ m + 1)))
      rw [← iteratedDeriv_succ' (f := g),
        show (fun y ↦ Complex.exp (g y)) = Complex.exp ∘ g from rfl, ih_k]; ring

private lemma choose_mul_sub_factorial_le (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) * ((m - k).factorial : ℝ) ≤ (m.factorial : ℝ) := by
  have hreal : (m.choose k : ℝ) * ((m - k).factorial : ℝ) * (k.factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast (by
    rw [mul_assoc, mul_comm (m - k).factorial k.factorial, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial hk] : m.choose k * (m - k).factorial * k.factorial =
      m.factorial)
  calc (m.choose k : ℝ) * ((m - k).factorial : ℝ)
      ≤ (m.choose k : ℝ) * ((m - k).factorial : ℝ) * (k.factorial : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos k)
    _ = (m.factorial : ℝ) := hreal

/-- Growth bound on `expDerivPoly`: `‖expDerivPoly m jet‖ ≤ m! * (1 + B) ^ m`. -/
theorem norm_expDerivPoly_le {m : ℕ} {jet : ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hjet : ∀ r < m, ‖jet r‖ ≤ B) :
    ‖expDerivPoly m jet‖ ≤ (m.factorial : ℝ) * (1 + B) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [expDerivPoly_succ]; have h1B : 1 ≤ 1 + B := by linarith
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range (m + 1), ‖(m.choose k : ℂ) * jet k * expDerivPoly (m - k) jet‖
          ≤ ∑ _ ∈ Finset.range (m + 1), (m.factorial : ℝ) * (1 + B) ^ (m + 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt := Finset.mem_range.mp hk
              have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk_lt
              have ih_k := ih (m - k) (by omega) fun r hr ↦ hjet r (by omega)
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              have hj : ‖jet k‖ ≤ 1 + B := (hjet k hk_lt).trans (by linarith)
              calc (m.choose k : ℝ) * ‖jet k‖ * ‖expDerivPoly (m - k) jet‖
                  ≤ (m.choose k : ℝ) * (1 + B) * ((m - k).factorial * (1 + B) ^ (m - k)) := by
                    gcongr
                _ = ((m.choose k : ℝ) * ((m - k).factorial : ℝ)) *
                      ((1 + B) * (1 + B) ^ (m - k)) := by ring
                _ ≤ (m.factorial : ℝ) * (1 + B) ^ (m + 1) := by
                    rw [pow_succ']; gcongr
                    · exact choose_mul_sub_factorial_le m k hk_le
                    · exact Nat.sub_le m k
        _ = ((m + 1).factorial : ℝ) * (1 + B) ^ (m + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ,
                Nat.cast_mul]; ring

/-- Jet Lipschitz/difference bound on `expDerivPoly`. -/
theorem norm_expDerivPoly_sub_le {m : ℕ} {jet₁ jet₂ : ℕ → ℂ} {B Δ : ℝ}
    (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (h₁ : ∀ r < m, ‖jet₁ r‖ ≤ B) (h₂ : ∀ r < m, ‖jet₂ r‖ ≤ B)
    (hd : ∀ r < m, ‖jet₁ r - jet₂ r‖ ≤ Δ) :
    ‖expDerivPoly m jet₁ - expDerivPoly m jet₂‖ ≤
      (m.factorial : ℝ) * (m : ℝ) * (1 + B) ^ m * Δ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [expDerivPoly_succ, expDerivPoly_succ, ← Finset.sum_sub_distrib]
      have h1B : 1 ≤ 1 + B := by linarith
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range (m + 1),
              ‖(m.choose k : ℂ) * jet₁ k * expDerivPoly (m - k) jet₁ -
                (m.choose k : ℂ) * jet₂ k * expDerivPoly (m - k) jet₂‖
          ≤ ∑ _ ∈ Finset.range (m + 1),
              ((m.factorial : ℝ) * (1 + B) ^ (m + 1) * Δ +
                (m.factorial : ℝ) * (m : ℝ) * (1 + B) ^ (m + 1) * Δ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt := Finset.mem_range.mp hk
              have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk_lt
              rw [show (m.choose k : ℂ) * jet₁ k * expDerivPoly (m - k) jet₁ -
                    (m.choose k : ℂ) * jet₂ k * expDerivPoly (m - k) jet₂ =
                  (m.choose k : ℂ) * ((jet₁ k - jet₂ k) * expDerivPoly (m - k) jet₁) +
                    (m.choose k : ℂ) * (jet₂ k *
                      (expDerivPoly (m - k) jet₁ - expDerivPoly (m - k) jet₂)) by ring]
              have hn1 := norm_expDerivPoly_le (m := m - k) hB fun r hr ↦ h₁ r (by omega)
              have hn2 := ih (m - k) (by omega) (fun r hr ↦ h₁ r (by omega))
                (fun r hr ↦ h₂ r (by omega)) (fun r hr ↦ hd r (by omega))
              have ht1 : ‖(m.choose k : ℂ) * ((jet₁ k - jet₂ k) * expDerivPoly (m - k) jet₁)‖ ≤
                  (m.factorial : ℝ) * (1 + B) ^ (m + 1) * Δ := by
                rw [norm_mul, norm_mul, Complex.norm_natCast]; have hdk := hd k hk_lt
                calc (m.choose k : ℝ) * (‖jet₁ k - jet₂ k‖ * ‖expDerivPoly (m - k) jet₁‖)
                    ≤ (m.choose k : ℝ) *
                        (Δ * (((m - k).factorial : ℝ) * (1 + B) ^ (m - k))) := by gcongr
                  _ = ((m.choose k : ℝ) * ((m - k).factorial : ℝ)) * (1 + B) ^ (m - k) * Δ := by
                      ring
                  _ ≤ (m.factorial : ℝ) * (1 + B) ^ (m + 1) * Δ := by
                      gcongr
                      · exact choose_mul_sub_factorial_le m k hk_le
                      · exact Nat.le_succ_of_le (Nat.sub_le m k)
              have ht2 : ‖(m.choose k : ℂ) *
                    (jet₂ k * (expDerivPoly (m - k) jet₁ - expDerivPoly (m - k) jet₂))‖ ≤
                  (m.factorial : ℝ) * (m : ℝ) * (1 + B) ^ (m + 1) * Δ := by
                rw [norm_mul, norm_mul, Complex.norm_natCast]
                have h2B : ‖jet₂ k‖ ≤ 1 + B := (h₂ k hk_lt).trans (by linarith)
                have hmk : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
                calc (m.choose k : ℝ) *
                      (‖jet₂ k‖ * ‖expDerivPoly (m - k) jet₁ - expDerivPoly (m - k) jet₂‖)
                    ≤ (m.choose k : ℝ) * ((1 + B) * (((m - k).factorial : ℝ) *
                        ((m - k : ℕ) : ℝ) * (1 + B) ^ (m - k) * Δ)) := by gcongr
                  _ = ((m.choose k : ℝ) * ((m - k).factorial : ℝ)) * ((m - k : ℕ) : ℝ) *
                        ((1 + B) * (1 + B) ^ (m - k)) * Δ := by ring
                  _ ≤ (m.factorial : ℝ) * (m : ℝ) * (1 + B) ^ (m + 1) * Δ := by
                      rw [pow_succ']; gcongr
                      · exact choose_mul_sub_factorial_le m k hk_le
                      · exact Nat.sub_le m k
              exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ = ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) * (1 + B) ^ (m + 1) * Δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ]
              push_cast; ring

/-- Quantitative comparison bound for
`iteratedDeriv m (Complex.exp ∘ g) u - iteratedDeriv m (Complex.exp ∘ h) u`. -/
theorem norm_iteratedDeriv_comp_exp_sub_le {m : ℕ} {g h : ℝ → ℂ} {u B : ℝ}
    (hg : ContDiffAt ℝ m g u) (hh : ContDiffAt ℝ m h u) (hB : 0 ≤ B)
    (hgb : ∀ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r g u‖ ≤ B)
    (hhb : ∀ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r h u‖ ≤ B) :
    ‖iteratedDeriv m (Complex.exp ∘ g) u - iteratedDeriv m (Complex.exp ∘ h) u‖ ≤
      (m.factorial : ℝ) * (1 + B) ^ m * ‖Complex.exp (g u) - Complex.exp (h u)‖ +
        (m.factorial : ℝ) * (m : ℝ) * (1 + B) ^ m *
          (∑ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r (g - h) u‖) * ‖Complex.exp (h u)‖ := by
  let jet₁ : ℕ → ℂ := fun r ↦ iteratedDeriv (r + 1) g u
  let jet₂ : ℕ → ℂ := fun r ↦ iteratedDeriv (r + 1) h u
  let Δ : ℝ := ∑ r ∈ Finset.Icc 1 m, ‖iteratedDeriv r (g - h) u‖
  have h1 : ∀ r < m, ‖jet₁ r‖ ≤ B := fun r hr ↦ hgb (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
  have h2 : ∀ r < m, ‖jet₂ r‖ ≤ B := fun r hr ↦ hhb (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hr⟩)
  have hd : ∀ r < m, ‖jet₁ r - jet₂ r‖ ≤ Δ := fun r hr ↦ by
    have hcg : ContDiffAt ℝ (r + 1 : ℕ) g u := hg.of_le (by exact_mod_cast (by omega : r + 1 ≤ m))
    have hch : ContDiffAt ℝ (r + 1 : ℕ) h u := hh.of_le (by exact_mod_cast (by omega : r + 1 ≤ m))
    rw [show jet₁ r - jet₂ r = iteratedDeriv (r + 1) (g - h) u from
      (iteratedDeriv_sub hcg hch).symm]
    exact Finset.single_le_sum (f := fun j : ℕ ↦ ‖iteratedDeriv j (g - h) u‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_Icc.mpr ⟨Nat.succ_pos r, hr⟩)
  rw [show iteratedDeriv m (Complex.exp ∘ g) u - iteratedDeriv m (Complex.exp ∘ h) u =
      expDerivPoly m jet₁ * (Complex.exp (g u) - Complex.exp (h u)) +
        (expDerivPoly m jet₁ - expDerivPoly m jet₂) * Complex.exp (h u) by
      rw [iteratedDeriv_comp_exp hg, iteratedDeriv_comp_exp hh]; ring]
  have hn1 := norm_expDerivPoly_le hB h1
  have hn2 := norm_expDerivPoly_sub_le hB (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1 h2 hd
  calc ‖expDerivPoly m jet₁ * (Complex.exp (g u) - Complex.exp (h u)) +
          (expDerivPoly m jet₁ - expDerivPoly m jet₂) * Complex.exp (h u)‖
      ≤ ‖expDerivPoly m jet₁‖ * ‖Complex.exp (g u) - Complex.exp (h u)‖ +
          ‖expDerivPoly m jet₁ - expDerivPoly m jet₂‖ * ‖Complex.exp (h u)‖ := by
        simpa only [norm_mul] using norm_add_le
          (expDerivPoly m jet₁ * (Complex.exp (g u) - Complex.exp (h u)))
          ((expDerivPoly m jet₁ - expDerivPoly m jet₂) * Complex.exp (h u))
    _ ≤ (m.factorial : ℝ) * (1 + B) ^ m * ‖Complex.exp (g u) - Complex.exp (h u)‖ +
          (m.factorial : ℝ) * (m : ℝ) * (1 + B) ^ m * Δ * ‖Complex.exp (h u)‖ := by gcongr

/-- Concrete `[Nontrivial]`, order-`1` Edgeworth polynomial evaluation, and Hermite–Gaussian
Fourier non-vanishing witness. -/
theorem exists_edgeworthPoly_nontrivial_and_hermite_fourier :
    Nontrivial (Polynomial ℝ) ∧
      (∃ γ : ℕ → ℝ, edgeworthPoly γ 1 ≠ 0 ∧ Polynomial.eval 2 (edgeworthPoly γ 1) = 2) ∧
      (∫ x : ℝ, ((Polynomial.aeval x (Polynomial.hermite 1) * gaussianPDFReal 0 1 x : ℝ) : ℂ) *
          Complex.exp (Complex.I * 1 * x) ≠ 0) ∧
      edgeworthCharFun (fun _ ↦ 6) 3 1 1 ≠ Complex.exp (-((1 ^ 2 / 2 : ℝ) : ℂ)) := by
  refine ⟨inferInstance, ⟨fun _ ↦ 6, ?_, ?_⟩, ?_, ?_⟩
  · intro h; have hev := congrArg (Polynomial.eval 2) h; rw [eval_edgeworthPoly_one] at hev
    norm_num at hev
  · rw [eval_edgeworthPoly_one]; norm_num
  · rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_cast, integral_hermite_mul_gaussianPDFReal_cexp 1 1]
    simp [Complex.exp_ne_zero]
  · rw [edgeworthCharFun_def]
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one,
      inv_one, one_pow, Complex.ofReal_one, mul_one, edgeworthCharPoly_one]
    have hexp : Complex.exp (-((1 ^ 2 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    intro heq
    have hmul : 1 + Polynomial.aeval Complex.I (Polynomial.C (6 / 6 : ℝ) * Polynomial.X ^ 3) = 1 :=
      mul_left_cancel₀ hexp (by simp at heq)
    simp only [div_self (by norm_num : (6 : ℝ) ≠ 0), map_one, one_mul, map_pow,
      Polynomial.aeval_X, Complex.I_pow_three, add_eq_left, neg_eq_zero, Complex.I_ne_zero] at hmul

end ProbabilityTheory
