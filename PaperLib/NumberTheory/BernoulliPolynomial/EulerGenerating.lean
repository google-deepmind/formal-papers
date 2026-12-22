module

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating

import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential Generating Series and Analytic Kernel for Euler Polynomials

This module develops the formal exponential generating power series `PowerSeries.eulerPoly` of
Euler polynomials over commutative $\mathbb{Q}$-algebras and the analytic Euler generating kernel
`eulerGenKernel` on $\mathbb{C} \times \{z \in \mathbb{C} : \|z\| < \pi\}$, following: formal
identities, derivatives, bridge
to `PowerSeries.euler`, zeros of $e^z + 1$, Bernoulli-kernel reduction, holomorphicity, and
convergent Taylor expansions on $\|z\| < \pi$ and $\lvert t \rvert < \pi$.

## Main declarations

- `PowerSeries.eulerPoly`, `PowerSeries.eulerPoly_def`, `PowerSeries.coeff_eulerPoly`,
  `PowerSeries.constantCoeff_eulerPoly`, `PowerSeries.map_eulerPoly`,
  `PowerSeries.eulerPoly_ne_zero`, `PowerSeries.eulerPoly_zero_ne_one`: formal EGF and witnesses
- `PowerSeries.eulerPoly_eq_eulerPoly_zero_mul_rescale_exp`, `PowerSeries.eulerPoly_add_one_add`,
  `PowerSeries.exp_add_one_mul_eulerPoly`, `PowerSeries.exp_add_one_mul_eulerPoly_zero`,
  `PowerSeries.coeff_derivative_eulerPoly`, `PowerSeries.derivative_eulerPoly`,
  `PowerSeries.exp_add_one_mul_derivative_eulerPoly`, `PowerSeries.derivative_eulerPoly_eq`,
  `PowerSeries.rescale_two_eulerPoly_half`: formal identities, derivatives, and Euler-number bridge
- `eulerGenKernel`, `eulerGenKernel_def`, `eulerGenKernel_zero`, `eulerGenKernel_eq_exp_mul_zero`,
  `eulerGenKernel_add_one_add`, `mul_eulerGenKernel_eq_two_mul_bernoulliGenKernel_sub`,
  `Complex.exp_add_one_eq_zero_iff`, `Complex.exp_add_one_ne_zero_of_norm_lt_pi`,
  `Complex.exists_norm_eq_pi_exp_add_one_eq_zero`: kernel, zero locus, and disk sharpness
- `differentiableAt_eulerGenKernel`, `differentiableOn_eulerGenKernel`,
  `analyticOnNhd_eulerGenKernel`, `differentiableAt_uncurry_eulerGenKernel`,
  `differentiableOn_uncurry_eulerGenKernel`, `continuousOn_uncurry_eulerGenKernel`,
  `hasSum_aeval_euler_mul_pow_div_factorial`, `tsum_aeval_euler_mul_pow_div_factorial`,
  `summable_norm_aeval_euler_mul_pow_div_factorial`, `iteratedDeriv_eulerGenKernel_zero`,
  `ofReal_eulerFun_eq_aeval`, `hasSum_eulerFun_mul_pow_div_factorial`,
  `tsum_eulerFun_mul_pow_div_factorial`, `hasSum_eulerFun_zero_div_factorial_one`: regularity,
  Taylor derivatives at $0$, and convergent complex/real series

## References

* Serkan Araci, Mehmet Acikgoz, Aynur Gursul, *Analytic Continuation of weighted q-Genocchi
  numbers and polynomials*, arXiv:1204.1996 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace PowerSeries

open Finset

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Exponential generating power series $\sum_{n=0}^\infty E_n(x) \frac{X^n}{n!}$ of the
classical Euler polynomials evaluated at $x \in R$. -/
noncomputable def eulerPoly (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.euler n)

/-- Definitional formula for `PowerSeries.eulerPoly`. -/
theorem eulerPoly_def (x : R) :
    eulerPoly x =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.euler n) :=
  rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.eulerPoly x` yields
$(n!)^{-1} E_n(x)$ in $R$. -/
@[simp, grind =]
theorem coeff_eulerPoly (x : R) (n : ℕ) :
    PowerSeries.coeff n (eulerPoly x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.euler n) :=
  PowerSeries.coeff_mk n _

/-- Constant term of `PowerSeries.eulerPoly x`: $[X^0] \mathcal{E}(x, X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_eulerPoly (x : R) : PowerSeries.constantCoeff (eulerPoly x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_eulerPoly, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, Polynomial.euler_zero, map_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.eulerPoly`. -/
@[simp, grind =]
theorem map_eulerPoly (f : R →+* S) (x : R) :
    PowerSeries.map f (eulerPoly x) = eulerPoly (f x) := by
  ext n
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  rw [coeff_map, coeff_eulerPoly, coeff_eulerPoly, Algebra.smul_def, Algebra.smul_def, map_mul,
    RingHom.map_rat_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    hcomp]

end Map

section Identities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Exponential factorization of `PowerSeries.eulerPoly` in $R\llbracket X \rrbracket$:
$\mathcal{E}(x, X) = \mathcal{E}(0, X)\exp(x X)$. -/
theorem eulerPoly_eq_eulerPoly_zero_mul_rescale_exp (x : R) :
    eulerPoly x = eulerPoly (0 : R) * PowerSeries.rescale x (PowerSeries.exp R) := by
  have h0 : eulerPoly (0 : R) =
      PowerSeries.mk fun k ↦ algebraMap ℚ R ((Polynomial.euler k).eval 0 / (k.factorial : ℚ)) := by
    ext k; rw [coeff_eulerPoly, PowerSeries.coeff_mk, Algebra.smul_def,
      ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map, ← map_mul, div_eq_inv_mul]
  ext n
  rw [coeff_eulerPoly, h0, PowerSeries.coeff_mk_div_factorial_mul_rescale_exp,
    ← zero_add x, Polynomial.aeval_euler_add n (0 : R) x, zero_add]
  exact congr_arg ((n.factorial : ℚ)⁻¹ • ·) (sum_congr rfl fun k _ ↦ by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map])

/-- Difference equation for `PowerSeries.eulerPoly` in $R\llbracket X \rrbracket$:
$\mathcal{E}(x + 1, X) + \mathcal{E}(x, X) = 2\exp(x X)$. -/
theorem eulerPoly_add_one_add (x : R) :
    eulerPoly (x + 1) + eulerPoly x = (2 : R⟦X⟧) * PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n
  rw [map_add, coeff_eulerPoly, coeff_eulerPoly, ← smul_add, Polynomial.aeval_euler_add_one_add,
    coeff_ofNat_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.smul_def, one_div]
  ring

/-- Generating functional equation for `PowerSeries.eulerPoly` over $R$:
$(\exp(X) + 1)\,\mathcal{E}(x, X) = 2\exp(x X)$. -/
theorem exp_add_one_mul_eulerPoly (x : R) :
    (PowerSeries.exp R + 1) * eulerPoly x =
      (2 : R⟦X⟧) * PowerSeries.rescale x (PowerSeries.exp R) := by
  have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp R) =
      PowerSeries.rescale x (PowerSeries.exp R) * PowerSeries.exp R := by
    rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  calc (PowerSeries.exp R + 1) * eulerPoly x
      = eulerPoly (0 : R) * PowerSeries.rescale (x + 1) (PowerSeries.exp R) +
          eulerPoly (0 : R) * PowerSeries.rescale x (PowerSeries.exp R) := by
        rw [eulerPoly_eq_eulerPoly_zero_mul_rescale_exp x, hexp]; ring
    _ = eulerPoly (x + 1) + eulerPoly x := by
        rw [← eulerPoly_eq_eulerPoly_zero_mul_rescale_exp,
          ← eulerPoly_eq_eulerPoly_zero_mul_rescale_exp]
    _ = (2 : R⟦X⟧) * PowerSeries.rescale x (PowerSeries.exp R) := eulerPoly_add_one_add x

/-- Coefficient formula for the formal derivative of `PowerSeries.eulerPoly x`:
$[X^n]\,\frac{\mathrm{d}}{\mathrm{d}X}\mathcal{E}(x, X) = \frac{E_{n+1}(x)}{n!}$. -/
theorem coeff_derivative_eulerPoly (x : R) (n : ℕ) :
    PowerSeries.coeff n (d⁄dX (eulerPoly x)) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.euler (n + 1)) := by
  rw [PowerSeries.coeff_derivative, coeff_eulerPoly, Algebra.smul_def, Algebra.smul_def]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by rw [map_add, map_natCast, map_one]
  have hrat : ((n + 1).factorial : ℚ)⁻¹ * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [show (n.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero n]
  rw [mul_right_comm, hcast, ← map_mul, hrat]

/-- Coefficient-shift formula for the formal derivative of `PowerSeries.eulerPoly x`. -/
theorem derivative_eulerPoly (x : R) :
    d⁄dX (eulerPoly x) =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.euler (n + 1)) :=
  PowerSeries.ext fun n ↦ by rw [coeff_derivative_eulerPoly, PowerSeries.coeff_mk]

private lemma derivative_rescale_exp (x : R) :
    d⁄dX (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by rw [map_add, map_natCast, map_one]
  have hrat : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [show (n.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero n]
  rw [pow_succ', hcast, mul_assoc (x * x ^ n), ← map_mul, hrat, mul_assoc]

/-- Differential-algebraic equation for `PowerSeries.eulerPoly`:
$(\exp(X) + 1)\,\frac{\mathrm{d}}{\mathrm{d}X}\mathcal{E}(x, X) + \exp(X)\,\mathcal{E}(x, X) =
2 x \exp(x X)$. -/
theorem exp_add_one_mul_derivative_eulerPoly (x : R) :
    (PowerSeries.exp R + 1) * d⁄dX (eulerPoly x) + PowerSeries.exp R * eulerPoly x =
      (2 : R⟦X⟧) * PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp R) := by
  have h := congr_arg (PowerSeries.derivative (R := R)) (exp_add_one_mul_eulerPoly x)
  rw [Derivation.leibniz, map_add, PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
    add_zero, Derivation.leibniz, ← map_ofNat PowerSeries.C 2, PowerSeries.derivative_C,
    map_ofNat, derivative_rescale_exp] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  linear_combination h

/-- In any nontrivial commutative $\mathbb{Q}$-algebra, `PowerSeries.eulerPoly x` is nonzero. -/
theorem eulerPoly_ne_zero [Nontrivial R] (x : R) : eulerPoly x ≠ 0 := fun h ↦ by
  have h0 := congr_arg PowerSeries.constantCoeff h
  rw [constantCoeff_eulerPoly, map_zero] at h0; exact one_ne_zero h0

/-- In any nontrivial commutative $\mathbb{Q}$-algebra, `PowerSeries.eulerPoly 0` differs from
`PowerSeries.eulerPoly 1`. -/
theorem eulerPoly_zero_ne_one [Nontrivial R] : eulerPoly (0 : R) ≠ eulerPoly (1 : R) := fun h ↦ by
  have h1 := congr_arg (PowerSeries.coeff 1) h
  simp only [coeff_eulerPoly, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    Polynomial.euler_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h1
  exact one_ne_zero (by linear_combination -h1 : (1 : R) = 0)

end Identities

/-- Generating functional equation at $x = 0$: $(\exp(X) + 1)\,\mathcal{E}(0, X) = 2$. -/
theorem exp_add_one_mul_eulerPoly_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.exp R + 1) * eulerPoly (0 : R) = 2 := by
  simpa [PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp] using
    exp_add_one_mul_eulerPoly (0 : R)

/-- Closed-form formal derivative of `PowerSeries.eulerPoly x`:
$\frac{\mathrm{d}}{\mathrm{d}X}\mathcal{E}(x, X) = x\,\mathcal{E}(x, X) -
\frac{1}{2}\mathcal{E}(0, X)\,\mathcal{E}(x + 1, X)$. -/
theorem derivative_eulerPoly_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    d⁄dX (eulerPoly x) =
      PowerSeries.C x * eulerPoly x -
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * eulerPoly (0 : R) * eulerPoly (x + 1) := by
  have hu : IsUnit (PowerSeries.exp R + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ R)
  apply hu.mul_left_injective
  have hexp : eulerPoly (x + 1) = PowerSeries.exp R * eulerPoly x := by
    rw [eulerPoly_eq_eulerPoly_zero_mul_rescale_exp, eulerPoly_eq_eulerPoly_zero_mul_rescale_exp x,
      ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]; ring
  have hhalf : (2 : R⟦X⟧) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [hexp]
  linear_combination exp_add_one_mul_derivative_eulerPoly x -
    PowerSeries.C x * exp_add_one_mul_eulerPoly x + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
      PowerSeries.exp R * eulerPoly x * exp_add_one_mul_eulerPoly_zero R +
    PowerSeries.exp R * eulerPoly x * hhalf

/-- Rescaling `PowerSeries.eulerPoly` at $x = 1/2$ by $2$ recovers the Euler-number exponential
generating series `PowerSeries.euler R`: $\mathcal{E}(1/2, 2X) = \mathcal{E}(X)$. -/
theorem rescale_two_eulerPoly_half (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.rescale (2 : R) (eulerPoly (algebraMap ℚ R (1 / 2 : ℚ))) = PowerSeries.euler R := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_eulerPoly, PowerSeries.coeff_euler, Algebra.smul_def,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, eulerNumber_def]
  simp only [map_mul, map_pow, map_ofNat, div_eq_inv_mul]; ring

end PowerSeries

section ComplexEulerKernel

open Complex Topology
open scoped NNReal ENNReal

/-- The complex exponential equation $e^z + 1 = 0$ holds if and only if $z = (2n + 1)\pi i$ for
some $n \in \mathbb{Z}$. -/
theorem Complex.exp_add_one_eq_zero_iff (z : ℂ) :
    Complex.exp z + 1 = 0 ↔ ∃ n : ℤ, z = (2 * (n : ℂ) + 1) * Real.pi * Complex.I := by
  rw [add_eq_zero_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  exact exists_congr fun n ↦ by ring_nf

/-- Every complex number $z$ in the open disk $\|z\| < \pi$ satisfies $e^z + 1 \ne 0$. -/
theorem Complex.exp_add_one_ne_zero_of_norm_lt_pi {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Complex.exp z + 1 ≠ 0 := by
  intro h
  rcases (Complex.exp_add_one_eq_zero_iff z).mp h with ⟨n, rfl⟩
  have h_abs : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by
    exact_mod_cast Int.one_le_abs (show (2 * n + 1 : ℤ) ≠ 0 by omega)
  have hre : (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hnorm : Real.pi ≤ ‖(2 * (n : ℂ) + 1) * Real.pi * Complex.I‖ := by
    rw [hre, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    nlinarith [Real.pi_pos]
  linarith

/-- Sharpness witness for `Complex.exp_add_one_ne_zero_of_norm_lt_pi`: $z = \pi i$ has
$\|z\| = \pi$ and $e^z + 1 = 0$. -/
theorem Complex.exists_norm_eq_pi_exp_add_one_eq_zero :
    ∃ z : ℂ, ‖z‖ = Real.pi ∧ Complex.exp z + 1 = 0 :=
  ⟨Real.pi * Complex.I, by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
      mul_one],
    by rw [Complex.exp_pi_mul_I, neg_add_cancel]⟩

/-- The complex exponential generating kernel of the Euler polynomials,
$K_E(x, z) = \frac{2 e^{x z}}{e^z + 1}$. -/
noncomputable def eulerGenKernel (x z : ℂ) : ℂ :=
  2 * Complex.exp (x * z) / (Complex.exp z + 1)

/-- Definitional formula for `eulerGenKernel`. -/
theorem eulerGenKernel_def (x z : ℂ) :
    eulerGenKernel x z = 2 * Complex.exp (x * z) / (Complex.exp z + 1) := rfl

/-- At $z = 0$, the Euler generating kernel evaluates to $1$ for every $x \in \mathbb{C}$. -/
@[simp, grind =]
theorem eulerGenKernel_zero (x : ℂ) : eulerGenKernel x 0 = 1 := by
  rw [eulerGenKernel_def, mul_zero, Complex.exp_zero, mul_one]; norm_num

/-- Multiplicative factorization $K_E(x, z) = e^{x z} K_E(0, z)$ of `eulerGenKernel`. -/
theorem eulerGenKernel_eq_exp_mul_zero (x z : ℂ) :
    eulerGenKernel x z = Complex.exp (x * z) * eulerGenKernel 0 z := by
  rw [eulerGenKernel_def, eulerGenKernel_def, zero_mul, Complex.exp_zero, mul_one]; ring

/-- Difference equation $K_E(x + 1, z) + K_E(x, z) = 2 e^{x z}$ whenever $e^z + 1 \ne 0$. -/
theorem eulerGenKernel_add_one_add {x z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    eulerGenKernel (x + 1) z + eulerGenKernel x z = 2 * Complex.exp (x * z) := by
  rw [eulerGenKernel_def, eulerGenKernel_def, add_mul, one_mul, Complex.exp_add, ← add_div]
  have hnum : 2 * (Complex.exp (x * z) * Complex.exp z) + 2 * Complex.exp (x * z) =
      2 * Complex.exp (x * z) * (Complex.exp z + 1) := by ring
  rw [hnum, mul_div_cancel_right₀ _ hz]

/-- On the open disk $\|z\| < \pi$, the Euler generating kernel satisfies
$z K_E(x, z) = 2\bigl(K(x, z) - K(x / 2, 2 z)\bigr)$ in terms of `Bernoulli.bernoulliGenKernel`. -/
theorem mul_eulerGenKernel_eq_two_mul_bernoulliGenKernel_sub (x : ℂ) {z : ℂ}
    (hz : ‖z‖ < Real.pi) :
    z * eulerGenKernel x z =
      2 * (Bernoulli.bernoulliGenKernel x z - Bernoulli.bernoulliGenKernel (x / 2) (2 * z)) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hz20 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
    have he1 := Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 (by linarith [Real.pi_pos])
    have he2 := Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz20
      (by rw [norm_mul, Complex.norm_ofNat]; linarith)
    have hep := Complex.exp_add_one_ne_zero_of_norm_lt_pi hz
    rw [eulerGenKernel_def, Bernoulli.bernoulliGenKernel_of_ne_zero x hz0,
      Bernoulli.bernoulliGenKernel_of_ne_zero (x / 2) hz20]
    have hexp2 : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add, sq]
    have hexpx : Complex.exp (x / 2 * (2 * z)) = Complex.exp (x * z) := by congr 1; ring
    rw [hexpx]; rw [hexp2] at he2 ⊢; field_simp [he1, he2, hep]; ring

/-- For every $x \in \mathbb{C}$, $z \mapsto K_E(x, z)$ is complex differentiable at every $z$ with
$\|z\| < \pi$. -/
theorem differentiableAt_eulerGenKernel (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    DifferentiableAt ℂ (eulerGenKernel x) z :=
  (((differentiableAt_id.const_mul x).cexp).const_mul 2).fun_div
    (Complex.differentiableAt_exp.add_const 1) (Complex.exp_add_one_ne_zero_of_norm_lt_pi hz)

/-- For every $x \in \mathbb{C}$, $z \mapsto K_E(x, z)$ is complex differentiable on
$\{z \in \mathbb{C} : \|z\| < \pi\}$. -/
theorem differentiableOn_eulerGenKernel (x : ℂ) :
    DifferentiableOn ℂ (eulerGenKernel x) {z : ℂ | ‖z‖ < Real.pi} :=
  fun _ hz ↦ (differentiableAt_eulerGenKernel x hz).differentiableWithinAt

/-- For every $x \in \mathbb{C}$, $z \mapsto K_E(x, z)$ is complex analytic on a neighborhood of
$\{z \in \mathbb{C} : \|z\| < \pi\}$. -/
theorem analyticOnNhd_eulerGenKernel (x : ℂ) :
    AnalyticOnNhd ℂ (eulerGenKernel x) {z : ℂ | ‖z‖ < Real.pi} :=
  (differentiableOn_eulerGenKernel x).analyticOnNhd (isOpen_lt continuous_norm continuous_const)

/-- Joint complex differentiability of $(x, z) \mapsto K_E(x, z)$ at every point
$p \in \mathbb{C} \times \mathbb{C}$ with $\|p.2\| < \pi$. -/
theorem differentiableAt_uncurry_eulerGenKernel {p : ℂ × ℂ} (hp : ‖p.2‖ < Real.pi) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ eulerGenKernel q.1 q.2) p := by
  simp only [eulerGenKernel_def, div_eq_mul_inv]
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ 2 * Complex.exp (q.1 * q.2)) p := by fun_prop
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ Complex.exp q.2 + 1) p := by fun_prop
  exact h1.mul (h2.inv (Complex.exp_add_one_ne_zero_of_norm_lt_pi hp))

/-- Joint complex differentiability of $(x, z) \mapsto K_E(x, z)$ on
$\mathbb{C} \times \{z \in \mathbb{C} : \|z\| < \pi\}$. -/
theorem differentiableOn_uncurry_eulerGenKernel :
    DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ eulerGenKernel q.1 q.2)
      (Set.univ ×ˢ {z : ℂ | ‖z‖ < Real.pi}) :=
  fun _ hp ↦ (differentiableAt_uncurry_eulerGenKernel hp.2).differentiableWithinAt

/-- Joint continuity of $(x, z) \mapsto K_E(x, z)$ on
$\mathbb{C} \times \{z \in \mathbb{C} : \|z\| < \pi\}$. -/
theorem continuousOn_uncurry_eulerGenKernel :
    ContinuousOn (fun q : ℂ × ℂ ↦ eulerGenKernel q.1 q.2)
      (Set.univ ×ˢ {z : ℂ | ‖z‖ < Real.pi}) :=
  differentiableOn_uncurry_eulerGenKernel.continuousOn

/-- Convergent exponential generating series of the Euler polynomials on the open disk
$\|z\| < \pi$: for every $x \in \mathbb{C}$ and $\|z\| < \pi$,
$\sum_{k=0}^\infty E_k(x) \frac{z^k}{k!} = K_E(x, z)$. -/
theorem hasSum_aeval_euler_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun k : ℕ ↦ Polynomial.aeval x (Polynomial.euler k) * z ^ k / (k.factorial : ℂ))
      (eulerGenKernel x z) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [eulerGenKernel_zero]
    exact (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k ↦ by cases k <;> simp
  · have h1 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial x (z := z)
      (by linarith [Real.pi_pos])
    have h2 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (x / 2) (z := 2 * z)
      (by rw [norm_mul, Complex.norm_ofNat]; linarith)
    have hshift := (hasSum_nat_add_iff' 1).mpr ((h1.sub h2).mul_left (2 : ℂ))
    rw [← mul_eulerGenKernel_eq_two_mul_bernoulliGenKernel_sub x hz] at hshift
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Polynomial.bernoulli_zero, map_one, sub_self, mul_zero, sub_zero] at hshift
    rw [← inv_mul_cancel_left₀ hz0 (eulerGenKernel x z)]
    refine (hshift.mul_left z⁻¹).congr_fun fun k ↦ ?_
    rw [Polynomial.aeval_euler, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div]
    push_cast
    have hx2 : algebraMap ℚ ℂ (1 / 2 : ℚ) * x = x / 2 := by rw [map_div₀, map_one, map_ofNat]; ring
    have hk1 : (k : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero k
    rw [hx2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ', mul_pow]
    field_simp [hz0, hk1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; ring

/-- `tsum` evaluation of the Euler polynomial exponential generating series on $\|z\| < \pi$:
$\sum_{k=0}^\infty E_k(x) \frac{z^k}{k!} = K_E(x, z)$. -/
theorem tsum_aeval_euler_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    (∑' k : ℕ, Polynomial.aeval x (Polynomial.euler k) * z ^ k / (k.factorial : ℂ)) =
      eulerGenKernel x z :=
  (hasSum_aeval_euler_mul_pow_div_factorial x hz).tsum_eq

private lemma hasFPowerSeriesOnBall_eulerGenKernel (x : ℂ) :
    HasFPowerSeriesOnBall (eulerGenKernel x)
      (FormalMultilinearSeries.ofScalars ℂ
        fun k ↦ Polynomial.aeval x (Polynomial.euler k) / (k.factorial : ℂ))
      0 (ENNReal.ofReal Real.pi) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    fun k ↦ Polynomial.aeval x (Polynomial.euler k) / (k.factorial : ℂ)
  have hrad : ENNReal.ofReal Real.pi ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_norm : ‖(r : ℂ)‖ < Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
        ← ENNReal.ofReal_lt_ofReal_iff Real.pi_pos, ENNReal.ofReal_coe_nnreal]
      exact hr
    have hnorm := (hasSum_aeval_euler_mul_pow_div_factorial x
      hr_norm).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg, Complex.norm_natCast, norm_div,
      Complex.norm_natCast]; ring
  refine ⟨hrad, ENNReal.ofReal_pos.mpr Real.pi_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : ‖y‖ < Real.pi := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff Real.pi_pos] at hy
  exact (hasSum_aeval_euler_mul_pow_div_factorial x hy_lt).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]

/-- Absolute summability of the Euler polynomial exponential generating series for every
$x \in \mathbb{C}$ and $\|z\| < \pi$. -/
theorem summable_norm_aeval_euler_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Summable
      (fun k : ℕ ↦ ‖Polynomial.aeval x (Polynomial.euler k) * z ^ k / (k.factorial : ℂ)‖) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    fun k ↦ Polynomial.aeval x (Polynomial.euler k) / (k.factorial : ℂ)
  have hzmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
    refine Metric.eball_subset_eball (hasFPowerSeriesOnBall_eulerGenKernel x).r_le ?_
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff Real.pi_pos]
  refine (p.summable_norm_apply hzmem).congr fun k ↦ ?_
  dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]

/-- At $z = 0$, the $k$-th complex derivative of $z \mapsto K_E(x, z)$ equals the $k$-th Euler
polynomial evaluated at $x \in \mathbb{C}$. -/
theorem iteratedDeriv_eulerGenKernel_zero (x : ℂ) (k : ℕ) :
    iteratedDeriv k (eulerGenKernel x) 0 = Polynomial.aeval x (Polynomial.euler k) := by
  have hfac := (hasFPowerSeriesOnBall_eulerGenKernel x).factorial_smul 1 k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  rw [← hfac, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Complex cast of `eulerFun k x` at $x \in \mathbb{R}$ agrees with the $\mathbb{C}$-algebra
evaluation of `Polynomial.euler k` at $(x : \mathbb{C})$. -/
theorem ofReal_eulerFun_eq_aeval (k : ℕ) (x : ℝ) :
    (eulerFun k x : ℂ) = Polynomial.aeval (x : ℂ) (Polynomial.euler k) := by
  rw [eulerFun_def]
  simpa using Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℚ) (ψ := Complex.ofRealHom)
    (Subsingleton.elim _ _) (Polynomial.euler k) x

/-- Convergent real exponential generating series of the Euler polynomials on
$\lvert t \rvert < \pi$: for every $x \in \mathbb{R}$ and $\lvert t \rvert < \pi$,
$\sum_{k=0}^\infty E_k(x) \frac{t^k}{k!} = \frac{2}{e^t + 1} e^{x t}$. -/
theorem hasSum_eulerFun_mul_pow_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun k : ℕ ↦ eulerFun k x * t ^ k / (k.factorial : ℝ))
      (2 / (Real.exp t + 1) * Real.exp (x * t)) := by
  have hC := hasSum_aeval_euler_mul_pow_div_factorial (x : ℂ) (z := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  have hval : Complex.reCLM (eulerGenKernel (x : ℂ) (t : ℂ)) =
      2 / (Real.exp t + 1) * Real.exp (x * t) := by
    have hc : eulerGenKernel (x : ℂ) (t : ℂ) =
        (((2 / (Real.exp t + 1) * Real.exp (x * t) : ℝ)) : ℂ) := by
      rw [eulerGenKernel_def, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      push_cast; ring
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hval]
  refine (Complex.reCLM.hasSum hC).congr_fun fun k ↦ ?_
  have hc : Polynomial.aeval (x : ℂ) (Polynomial.euler k) * (t : ℂ) ^ k / (k.factorial : ℂ) =
      (((eulerFun k x * t ^ k / (k.factorial : ℝ) : ℝ)) : ℂ) := by
    rw [← ofReal_eulerFun_eq_aeval]; push_cast; rfl
  rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

/-- `tsum` evaluation of the real Euler polynomial exponential generating series on
$\lvert t \rvert < \pi$: $\sum_{k=0}^\infty E_k(x) \frac{t^k}{k!} = \frac{2}{e^t + 1} e^{x t}$. -/
theorem tsum_eulerFun_mul_pow_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    (∑' k : ℕ, eulerFun k x * t ^ k / (k.factorial : ℝ)) =
      2 / (Real.exp t + 1) * Real.exp (x * t) :=
  (hasSum_eulerFun_mul_pow_div_factorial x ht).tsum_eq

/-- Active-domain witness for `hasSum_eulerFun_mul_pow_div_factorial` at $x = 0$ and $t = 1$
($\lvert 1 \rvert < \pi$): $\sum_{k=0}^\infty \frac{E_k(0)}{k!} = \frac{2}{e + 1}$. -/
theorem hasSum_eulerFun_zero_div_factorial_one :
    HasSum (fun k : ℕ ↦ eulerFun k (0 : ℝ) / (k.factorial : ℝ)) (2 / (Real.exp 1 + 1)) := by
  simpa only [one_pow, mul_one, zero_mul, Real.exp_zero] using
    hasSum_eulerFun_mul_pow_div_factorial 0 (t := 1) (by rw [abs_one]; linarith [Real.pi_gt_three])

end ComplexEulerKernel
