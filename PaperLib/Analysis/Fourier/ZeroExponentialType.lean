module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Rudin's Zero-Exponential-Type Entire Polynomial Theorem

An entire function $F : \mathbb{C}^n \to \mathbb{C}$ is said to have *zero exponential type of
polynomial growth* (in the sense of the Paley–Wiener–Schwartz theorem) if for every
$\varepsilon > 0$ there exist $N \in \mathbb{Z}$ and $\gamma \in \mathbb{R}$ such that
$$|F(z)| \le \gamma (1 + \|z\|)^N e^{\varepsilon \|\mathrm{Im}\, z\|} \qquad
  (\forall z \in \mathbb{C}^n).$$

Rudin's zero-exponential-type theorem (Walter Rudin, *Functional Analysis*, 2nd ed., Chapter 7,
§7.23 / Exercises; Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, §7.3)
asserts that every entire function on $\mathbb{C}^n$ satisfying this growth estimate is in fact a
multivariate polynomial in $\mathbb{C}[X_1, \dots, X_n]$. Conversely, every multivariate polynomial
is entire and satisfies this growth estimate (indeed with $\varepsilon = 0$), yielding a complete
characterization of complex multivariate polynomials among entire functions on $\mathbb{C}^n$.

The proof proceeds in four clean steps:
1. **Univariate Liouville polynomial bound**
   (`Complex.exists_polynomial_of_differentiable_poly_growth`):
   Cauchy's derivative estimates on circles of radius $R \to \infty$ force all Taylor coefficients
   of order $> d$ to vanish.
2. **Half-plane Phragmén–Lindelöf estimate**
   (`Complex.norm_le_of_upperHalfPlane_hasSlowZeroExponentialTypeOne`):
   applying the maximum modulus principle on half-disks $D_R = \{z : \mathrm{Im}\, z > 0,\,
   |z| < R\}$ to the damped function
   $H(z) = g(z)(z + i)^{-d} e^{i \varepsilon z} (1 - i \eta z)^{-(N+1)}$ and letting first
   $R \to \infty$, then $\eta \to 0^+$, then $\varepsilon \to 0^+$, propagates polynomial growth
   from $\mathbb{R}$ to the closed upper half-plane (and by $z \mapsto -z$ to the lower half-plane).
3. **Univariate theorem**
   (`Complex.exists_polynomial_of_differentiable_hasSlowZeroExponentialTypeOne`):
   combining Steps 1 and 2 yields the one-dimensional characterization.
4. **Multivariate induction via Lagrange interpolation**
   (`Complex.exists_mvPolynomial_of_differentiable_hasSlowZeroExponentialType`):
   for fixed $z' \in \mathbb{C}^n$, the slice $w \mapsto F(w, z')$ is a polynomial of degree
   $\le d$ (uniformly in $z'$ using the $\varepsilon = 1$ exponent), while the restrictions
   $z' \mapsto F(j, z')$ at the integer nodes $j = 0, 1, \dots, d$ are multivariate polynomials by
   the induction hypothesis; Lagrange interpolation at $0, 1, \dots, d$ reconstructs $F$ globally.

## Main declarations

* `Complex.HasSlowZeroExponentialTypeOne`, `Complex.HasSlowZeroExponentialType`: growth predicates
  for univariate and multivariate entire functions of zero exponential type with polynomial growth.
* `Complex.exists_polynomial_of_differentiable_poly_growth`: 1D entire functions of polynomial
  growth of degree $\le d$ are polynomials of degree $\le d$.
* `Complex.norm_le_of_upperHalfPlane_hasSlowZeroExponentialTypeOne`: half-plane Phragmén–Lindelöf
  propagation of polynomial growth from $\mathbb{R}$ to
  $\{z \in \mathbb{C} : \mathrm{Im}\, z \ge 0\}$.
* `Complex.exists_polynomial_of_differentiable_real_poly_growth`,
  `Complex.exists_polynomial_of_differentiable_hasSlowZeroExponentialTypeOne`,
  `Complex.differentiable_and_hasSlowZeroExponentialTypeOne_iff_exists_polynomial`:
  1D Rudin zero-exponential-type theorem and characterization.
* `Complex.exists_mvPolynomial_of_differentiable_hasSlowZeroExponentialType`,
  `Complex.differentiable_and_hasSlowZeroExponentialType_iff_exists_mvPolynomial`:
  Rudin's $n$-variable zero-exponential-type entire polynomial theorem and full characterization.
* `Complex.exists_nonconst_mvPolynomial_hasSlowZeroExponentialType`,
  `Complex.not_hasSlowZeroExponentialTypeOne_exp_I_mul`,
  `Complex.not_hasSlowZeroExponentialType_exp_I_mul_coord`: positive witness and univariate /
  multivariate sharpness counterexamples based on $z \mapsto e^{iz}$ (entire, bounded on
  $\mathbb{R}$, exponential type $1$, not a polynomial).
-/

public section

open Filter Set Topology

namespace Complex

section Definitions

/-- A function `g : ℂ → ℂ` has *zero exponential type with polynomial growth* if for every `ε > 0`
there exist `N : ℤ` and `γ : ℝ` such that
`‖g z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖)` for all `z : ℂ`. -/
def HasSlowZeroExponentialTypeOne (g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℤ) (γ : ℝ),
    ∀ z : ℂ, ‖g z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖)

/-- Unfolding lemma for `HasSlowZeroExponentialTypeOne`. -/
theorem hasSlowZeroExponentialTypeOne_def (g : ℂ → ℂ) :
    HasSlowZeroExponentialTypeOne g ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℤ) (γ : ℝ),
        ∀ z : ℂ, ‖g z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖) :=
  Iff.rfl

/-- A function `F : (Fin n → ℂ) → ℂ` has *zero exponential type with polynomial growth* if for
every `ε > 0` there exist `N : ℤ` and `γ : ℝ` such that
`‖F z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖)` for all `z : Fin n → ℂ`. -/
def HasSlowZeroExponentialType {n : ℕ} (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℤ) (γ : ℝ),
    ∀ z : Fin n → ℂ, ‖F z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖)

/-- Unfolding lemma for `HasSlowZeroExponentialType`. -/
theorem hasSlowZeroExponentialType_def {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    HasSlowZeroExponentialType F ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℤ) (γ : ℝ),
        ∀ z : Fin n → ℂ, ‖F z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖) :=
  Iff.rfl

/-- Equivalent formulation of `HasSlowZeroExponentialTypeOne` with a nonnegative integer exponent
`N : ℕ` and constant `γ ≥ 1`. -/
theorem hasSlowZeroExponentialTypeOne_iff_nat (g : ℂ → ℂ) :
    HasSlowZeroExponentialTypeOne g ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : ℝ), 1 ≤ γ ∧
        ∀ z : ℂ, ‖g z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖) := by
  constructor
  · intro hg ε hε
    obtain ⟨N, γ, hN⟩ := hg ε hε
    refine ⟨N.toNat, max γ 1, le_max_right γ 1, fun z ↦ ?_⟩
    have hz1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have hzpow : (1 + ‖z‖) ^ N ≤ (1 + ‖z‖) ^ N.toNat := by
      calc (1 + ‖z‖) ^ N ≤ (1 + ‖z‖) ^ (N.toNat : ℤ) := zpow_le_zpow_right₀ hz1 (by omega)
        _ = (1 + ‖z‖) ^ N.toNat := zpow_natCast _ _
    have hγ : γ ≤ max γ 1 := le_max_left γ 1
    have h1 : γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖) ≤
        max γ 1 * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖) := by
      gcongr
    have h2 : max γ 1 * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖) ≤
        max γ 1 * (1 + ‖z‖) ^ N.toNat * Real.exp (ε * ‖z.im‖) := by
      have hmax_nonneg : 0 ≤ max γ 1 := zero_le_one.trans (le_max_right γ 1)
      gcongr
    exact (hN z).trans (h1.trans h2)
  · intro hg ε hε
    obtain ⟨N, γ, _, hN⟩ := hg ε hε
    refine ⟨(N : ℤ), γ, fun z ↦ ?_⟩
    simpa only [zpow_natCast] using hN z

/-- Equivalent formulation of `HasSlowZeroExponentialType` with a nonnegative integer exponent
`N : ℕ` and constant `γ ≥ 1`. -/
theorem hasSlowZeroExponentialType_iff_nat {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    HasSlowZeroExponentialType F ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : ℝ), 1 ≤ γ ∧
        ∀ z : Fin n → ℂ, ‖F z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖) := by
  constructor
  · intro hF ε hε
    obtain ⟨N, γ, hN⟩ := hF ε hε
    refine ⟨N.toNat, max γ 1, le_max_right γ 1, fun z ↦ ?_⟩
    have hz1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have hzpow : (1 + ‖z‖) ^ N ≤ (1 + ‖z‖) ^ N.toNat := by
      calc (1 + ‖z‖) ^ N ≤ (1 + ‖z‖) ^ (N.toNat : ℤ) := zpow_le_zpow_right₀ hz1 (by omega)
        _ = (1 + ‖z‖) ^ N.toNat := zpow_natCast _ _
    have hγ : γ ≤ max γ 1 := le_max_left γ 1
    have h1 : γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖) ≤
        max γ 1 * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖) := by
      gcongr
    have h2 : max γ 1 * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖) ≤
        max γ 1 * (1 + ‖z‖) ^ N.toNat * Real.exp (ε * ‖fun i ↦ (z i).im‖) := by
      have hmax_nonneg : 0 ≤ max γ 1 := zero_le_one.trans (le_max_right γ 1)
      gcongr
    exact (hN z).trans (h1.trans h2)
  · intro hF ε hε
    obtain ⟨N, γ, _, hN⟩ := hF ε hε
    refine ⟨(N : ℤ), γ, fun z ↦ ?_⟩
    simpa only [zpow_natCast] using hN z

end Definitions

section Univariate

/-- **Univariate Liouville polynomial theorem**: an entire function `g : ℂ → ℂ` satisfying
`‖g z‖ ≤ C * (1 + ‖z‖) ^ d` for all `z : ℂ` is a polynomial of degree at most `d`. -/
theorem exists_polynomial_of_differentiable_poly_growth
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, ‖g z‖ ≤ C * (1 + ‖z‖) ^ d) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z : ℂ, g z = p.eval z := by
  have hderiv_zero : ∀ k : ℕ, d < k → iteratedDeriv k g 0 = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < ‖iteratedDeriv k g 0‖ := norm_pos_iff.mpr hne
    let M : ℝ := (k.factorial : ℝ) * C * 2 ^ d
    have hM_nonneg : 0 ≤ M := by positivity
    let R : ℝ := max 1 (M / ‖iteratedDeriv k g 0‖ + 1)
    have hR_ge_one : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
    have h_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ C * (1 + R) ^ d := by
      intro z hz
      have hz_norm : ‖z‖ = R := by simpa using hz
      simpa [hz_norm] using hbound z
    have h_cauchy :
        ‖iteratedDeriv k g 0‖ ≤ (k.factorial : ℝ) * (C * (1 + R) ^ d) / R ^ k :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hg.diffContOnCl h_sphere
    have h_1R : (1 + R) ^ d ≤ (2 * R) ^ d := by gcongr; linarith
    have h_pow : R ^ d * R ≤ R ^ k := by
      calc R ^ d * R = R ^ (d + 1) := by ring
        _ ≤ R ^ k := pow_le_pow_right₀ hR_ge_one hk
    have h_step : ‖iteratedDeriv k g 0‖ * R ≤ M := by
      have h1 : ‖iteratedDeriv k g 0‖ * R ^ k ≤ (k.factorial : ℝ) * (C * (1 + R) ^ d) :=
        (le_div_iff₀ (pow_pos hR_pos k)).mp h_cauchy
      have h2 : (k.factorial : ℝ) * (C * (1 + R) ^ d) ≤ M * R ^ d := by
        calc (k.factorial : ℝ) * (C * (1 + R) ^ d)
            ≤ (k.factorial : ℝ) * (C * (2 * R) ^ d) := by gcongr
          _ = M * R ^ d := by dsimp only [M]; rw [mul_pow]; ring
      have h3 : ‖iteratedDeriv k g 0‖ * (R ^ d * R) ≤ M * R ^ d :=
        (mul_le_mul_of_nonneg_left h_pow (norm_nonneg _)).trans (h1.trans h2)
      have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
      nlinarith
    have hR_gt : M / ‖iteratedDeriv k g 0‖ + 1 ≤ R := le_max_right _ _
    have hle := (div_le_iff₀ hpos).mp (show M / ‖iteratedDeriv k g 0‖ ≤ R - 1 by linarith)
    linarith
  let p : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.monomial k (((k.factorial : ℂ)⁻¹) * iteratedDeriv k g 0)
  refine ⟨p, ?_, fun z ↦ ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    dsimp only [p]
    rw [show (∑ j ∈ Finset.range (d + 1),
          Polynomial.monomial j ((j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0)).coeff k =
        ∑ j ∈ Finset.range (d + 1),
          (Polynomial.monomial j ((j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0)).coeff k from
      map_sum (Polynomial.lcoeff ℂ k) _ _]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.mem_range] at *
    exact ite_eq_right_iff.mpr fun hjk ↦ absurd hjk (by omega)
  · have h_eq_sum :
        g z = ∑ k ∈ Finset.range (d + 1),
          ((k.factorial : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k g 0) := by
      rw [← Complex.taylorSeries_eq_of_entire hg 0 z]
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp only [sub_zero, hderiv_zero k (by omega), smul_eq_mul, mul_zero]
    rw [h_eq_sum]
    dsimp only [p]
    rw [show Polynomial.eval z (∑ k ∈ Finset.range (d + 1),
          Polynomial.monomial k ((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0)) =
        ∑ k ∈ Finset.range (d + 1),
          Polynomial.eval z (Polynomial.monomial k ((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0)) from
      map_sum (Polynomial.evalRingHom z) _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_monomial, sub_zero, smul_eq_mul]
    ring

/-- Elementary upper half-plane norm identity: `‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2`. -/
private theorem sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- In the closed upper half-plane, `1 ≤ ‖z + I‖`. -/
private theorem one_le_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + Complex.I‖ := by
  have h1 : ‖z + Complex.I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
    simpa [Complex.add_re, Complex.add_im] using sq_norm_eq_re_sq_add_im_sq (z + Complex.I)
  exact (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp (by nlinarith)

/-- In the closed upper half-plane, `z + I ≠ 0`. -/
private theorem add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro hcontra
  have h1 := one_le_norm_add_I hz
  rw [hcontra, norm_zero] at h1
  linarith

/-- In the closed upper half-plane, `1 + ‖z‖ ≤ 2 * ‖z + I‖`. -/
private theorem one_add_norm_le_two_mul_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) :
    1 + ‖z‖ ≤ 2 * ‖z + Complex.I‖ := by
  have hsq : (1 + ‖z‖) ^ 2 ≤ (2 * ‖z + Complex.I‖) ^ 2 := by
    have h1 := sq_norm_eq_re_sq_add_im_sq z
    have h2 : ‖z + Complex.I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
      simpa [Complex.add_re, Complex.add_im] using sq_norm_eq_re_sq_add_im_sq (z + Complex.I)
    nlinarith [norm_nonneg z]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

/-- Explicit squared-norm identity for the Phragmén–Lindelöf damping factor `1 - i η z`. -/
private theorem sq_norm_one_sub_I_mul (η : ℝ) (z : ℂ) :
    ‖1 - Complex.I * (η : ℂ) * z‖ ^ 2 = 1 + 2 * η * z.im + η ^ 2 * ‖z‖ ^ 2 := by
  have hre : (1 - Complex.I * (η : ℂ) * z).re = 1 + η * z.im := by
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im]
  have him : (1 - Complex.I * (η : ℂ) * z).im = -(η * z.re) := by
    simp [Complex.sub_im, Complex.mul_im, Complex.mul_re]
  rw [sq_norm_eq_re_sq_add_im_sq, hre, him, sq_norm_eq_re_sq_add_im_sq]
  ring

/-- Auxiliary half-disk maximum-modulus estimate for the damped Phragmén–Lindelöf function
`z ↦ g z * (z + I)⁻¹ ^ d * exp (I * ε * z) * (1 - I * η * z)⁻¹ ^ (N + 1)`. -/
private theorem norm_mul_exp_le_of_upperHalfPlane_damped
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {d N : ℕ} {M ε γ η : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hη : 0 < η)
    (h_bound_real : ∀ x : ℝ, ‖g x * ((x : ℂ) + Complex.I)⁻¹ ^ d‖ ≤ M)
    (hN_bound : ∀ z : ℂ, ‖g z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖z.im‖))
    {z₀ : ℂ} (hz₀_pos : 0 < z₀.im) :
    ‖g z₀ * (z₀ + Complex.I)⁻¹ ^ d‖ * Real.exp (-ε * z₀.im) ≤
      M * (1 + η * ‖z₀‖) ^ (N + 1) := by
  let h : ℂ → ℂ := fun z ↦ g z * (z + Complex.I)⁻¹ ^ d
  have h_w_one : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖1 - Complex.I * (η : ℂ) * z‖ := fun z hz ↦
    (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp
      (by rw [sq_norm_one_sub_I_mul]; nlinarith)
  have h_w_ne : ∀ z : ℂ, 0 ≤ z.im → 1 - Complex.I * (η : ℂ) * z ≠ 0 := fun z hz hc ↦ by
    have h1 := h_w_one z hz
    rw [hc, norm_zero] at h1
    linarith
  have h_w_eta : ∀ z : ℂ, 0 ≤ z.im → η * ‖z‖ ≤ ‖1 - Complex.I * (η : ℂ) * z‖ := fun z hz ↦
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp
      (by rw [sq_norm_one_sub_I_mul]; nlinarith)
  let A : ℝ := γ * 2 ^ N / (M * η ^ (N + 1))
  let R : ℝ := max (‖z₀‖ + 1) (max 1 (A + 1))
  have hR_gt_z0 : ‖z₀‖ < R := by linarith [le_max_left (‖z₀‖ + 1) (max 1 (A + 1))]
  have hR_ge_one : 1 ≤ R :=
    (le_max_left 1 (A + 1)).trans (le_max_right (‖z₀‖ + 1) (max 1 (A + 1)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hR_ge_A : A ≤ R := by
    linarith [(le_max_right 1 (A + 1)).trans (le_max_right (‖z₀‖ + 1) (max 1 (A + 1)))]
  let D_R : Set ℂ := {z : ℂ | 0 < z.im} ∩ Metric.ball 0 R
  have hD_open : IsOpen D_R :=
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  have hD_bdd : Bornology.IsBounded D_R := Metric.isBounded_ball.subset Set.inter_subset_right
  have hcl : closure D_R ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, (mem_ball_zero_iff.mp hz.2).le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const))
  let H : ℂ → ℂ := fun z ↦
    h z * Complex.exp (Complex.I * (ε : ℂ) * z) * (1 - Complex.I * (η : ℂ) * z)⁻¹ ^ (N + 1)
  have h_exp_norm : ∀ z : ℂ,
      ‖Complex.exp (Complex.I * (ε : ℂ) * z)‖ = Real.exp (-ε * z.im) := fun z ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hDiff : DifferentiableOn ℂ H (closure D_R) := by
    intro z hz
    have hz_im : 0 ≤ z.im := (hcl hz).1
    have h1 : DifferentiableAt ℂ g z := hg.differentiableAt
    have h2 : DifferentiableAt ℂ (fun w ↦ (w + Complex.I)⁻¹ ^ d) z :=
      DifferentiableAt.pow ((differentiableAt_id.add (differentiableAt_const Complex.I)).inv
        (add_I_ne_zero_of_im_nonneg hz_im)) d
    have h3 : DifferentiableAt ℂ (fun w ↦ Complex.exp (Complex.I * (ε : ℂ) * w)) z :=
      ((differentiableAt_const (Complex.I * (ε : ℂ))).mul differentiableAt_id).cexp
    have h4 : DifferentiableAt ℂ (fun w ↦ (1 - Complex.I * (η : ℂ) * w)⁻¹ ^ (N + 1)) z :=
      DifferentiableAt.pow (((differentiableAt_const 1).sub
        ((differentiableAt_const (Complex.I * (η : ℂ))).mul differentiableAt_id)).inv
        (h_w_ne z hz_im)) (N + 1)
    exact (((h1.mul h2).mul h3).mul h4).differentiableWithinAt
  have hDC : DiffContOnCl ℂ H D_R := ⟨hDiff.mono subset_closure, hDiff.continuousOn⟩
  have h_frontier : ∀ z ∈ frontier D_R, ‖H z‖ ≤ M := by
    intro z hz
    have hz_cl : 0 ≤ z.im ∧ ‖z‖ ≤ R := hcl hz.1
    have hz_not : ¬ (0 < z.im ∧ ‖z‖ < R) := by
      have hz2 : z ∉ interior D_R := hz.2
      rwa [hD_open.interior_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ball_zero_iff] at hz2
    have h_cases : z.im = 0 ∨ ‖z‖ = R := by
      rcases hz_cl.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hz_cl.2.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hz_not ⟨h1, h2⟩)
    rcases h_cases with h_im_zero | h_norm_R
    · have hz_real : z = (z.re : ℂ) := Complex.ext rfl h_im_zero
      simp only [H, norm_mul, h_exp_norm, h_im_zero, mul_zero, Real.exp_zero, mul_one,
        norm_pow, norm_inv]
      have hw_inv : ‖1 - Complex.I * (η : ℂ) * z‖⁻¹ ^ (N + 1) ≤ 1 := by
        rw [inv_pow]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (h_w_one z hz_cl.1))
      calc ‖h z‖ * ‖1 - Complex.I * (η : ℂ) * z‖⁻¹ ^ (N + 1) ≤ ‖h z‖ * 1 := by gcongr
        _ = ‖h (z.re : ℂ)‖ := by rw [mul_one, ← hz_real]
        _ ≤ M := h_bound_real z.re
    · have h_gz : ‖g z‖ * Real.exp (-ε * z.im) ≤ γ * (1 + R) ^ N := by
        have h1 := hN_bound z
        rw [Real.norm_of_nonneg hz_cl.1, h_norm_R] at h1
        calc ‖g z‖ * Real.exp (-ε * z.im)
            ≤ γ * (1 + R) ^ N * Real.exp (ε * z.im) * Real.exp (-ε * z.im) := by gcongr
          _ = γ * (1 + R) ^ N * Real.exp (ε * z.im + (-ε * z.im)) := by
                rw [mul_assoc, ← Real.exp_add]
          _ = γ * (1 + R) ^ N := by simp
      have h_hz : ‖h z‖ ≤ ‖g z‖ := by
        simp only [h, norm_mul, norm_pow, norm_inv]
        have hzi1 : ‖z + Complex.I‖⁻¹ ^ d ≤ 1 := by
          rw [inv_pow]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_norm_add_I hz_cl.1))
        calc ‖g z‖ * ‖z + Complex.I‖⁻¹ ^ d ≤ ‖g z‖ * 1 := by gcongr
          _ = ‖g z‖ := mul_one _
      have h_wR : η * R ≤ ‖1 - Complex.I * (η : ℂ) * z‖ := by
        simpa [h_norm_R] using h_w_eta z hz_cl.1
      have h_w_pos : 0 < ‖1 - Complex.I * (η : ℂ) * z‖ :=
        lt_of_lt_of_le (mul_pos hη hR_pos) h_wR
      simp only [H, norm_mul, h_exp_norm, norm_pow, norm_inv]
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h_w_pos (N + 1))]
      have h_1R : (1 + R) ^ N ≤ (2 * R) ^ N := by gcongr; linarith
      calc ‖h z‖ * Real.exp (-ε * z.im)
          ≤ ‖g z‖ * Real.exp (-ε * z.im) := by gcongr
        _ ≤ γ * (1 + R) ^ N := h_gz
        _ ≤ γ * (2 * R) ^ N := by gcongr
        _ = M * A * (η * R) ^ (N + 1) / R := by
              dsimp only [A]
              rw [mul_pow]
              field_simp [hM.ne', hη.ne', hR_pos.ne']
              ring
        _ ≤ M * R * (η * R) ^ (N + 1) / R := by gcongr
        _ = M * (η * R) ^ (N + 1) := by field_simp [hR_pos.ne']
        _ ≤ M * ‖1 - Complex.I * (η : ℂ) * z‖ ^ (N + 1) := by gcongr
  have hz0_mem : z₀ ∈ closure D_R := subset_closure ⟨hz₀_pos, mem_ball_zero_iff.mpr hR_gt_z0⟩
  have h_max := Complex.norm_le_of_forall_mem_frontier_norm_le hD_bdd hDC h_frontier hz0_mem
  simp only [H, norm_mul, h_exp_norm, norm_pow, norm_inv] at h_max
  have hw0_pos : 0 < ‖1 - Complex.I * (η : ℂ) * z₀‖ :=
    lt_of_lt_of_le zero_lt_one (h_w_one z₀ hz₀_pos.le)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hw0_pos (N + 1))] at h_max
  have hw0_le : ‖1 - Complex.I * (η : ℂ) * z₀‖ ≤ 1 + η * ‖z₀‖ := by
    calc ‖1 - Complex.I * (η : ℂ) * z₀‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (η : ℂ) * z₀‖ := norm_sub_le _ _
      _ = 1 + η * ‖z₀‖ := by simp [Complex.norm_real, abs_of_pos hη]
  exact h_max.trans (by gcongr)

/-- **Upper half-plane Phragmén–Lindelöf polynomial bound**: if an entire function `g : ℂ → ℂ`
satisfies `HasSlowZeroExponentialTypeOne g` and has polynomial growth of degree `≤ d` on `ℝ`,
then `‖g z‖ ≤ 2 ^ d * C * (1 + ‖z‖) ^ d` throughout the closed upper half-plane `0 ≤ z.im`. -/
theorem norm_le_of_upperHalfPlane_hasSlowZeroExponentialTypeOne
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {d : ℕ} {C : ℝ}
    (h_real : ∀ x : ℝ, ‖g x‖ ≤ C * (1 + ‖(x : ℂ)‖) ^ d)
    (h_exp : HasSlowZeroExponentialTypeOne g) :
    ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ 2 ^ d * C * (1 + ‖z‖) ^ d := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := h_real 0
    simp only [Complex.ofReal_zero, norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have h_exp_nat := (hasSlowZeroExponentialTypeOne_iff_nat g).mp h_exp
  intro z₀ hz₀
  have h_zi_upper : ‖z₀ + Complex.I‖ ≤ 1 + ‖z₀‖ := by
    calc ‖z₀ + Complex.I‖ ≤ ‖z₀‖ + ‖Complex.I‖ := norm_add_le z₀ Complex.I
      _ = 1 + ‖z₀‖ := by simp [add_comm]
  let h : ℂ → ℂ := fun z ↦ g z * (z + Complex.I)⁻¹ ^ d
  have h_bound_real : ∀ x : ℝ, ‖h x‖ ≤ 2 ^ d * C := fun x ↦ by
    have hx_im : 0 ≤ (x : ℂ).im := by simp
    have hlow := one_add_norm_le_two_mul_norm_add_I hx_im
    have hpos_zi : 0 < ‖(x : ℂ) + Complex.I‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_add_I hx_im)
    simp only [h, norm_mul, norm_pow, norm_inv]
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hpos_zi d)]
    calc ‖g x‖ ≤ C * (1 + ‖(x : ℂ)‖) ^ d := h_real x
      _ ≤ C * (2 * ‖(x : ℂ) + Complex.I‖) ^ d := by gcongr
      _ = 2 ^ d * C * ‖(x : ℂ) + Complex.I‖ ^ d := by ring
  suffices h_upper_bound : ‖h z₀‖ ≤ 2 ^ d * C by
    have hg_eq : g z₀ = h z₀ * (z₀ + Complex.I) ^ d := by
      simp only [h]
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (add_I_ne_zero_of_im_nonneg hz₀), one_pow, mul_one]
    rw [hg_eq, norm_mul, norm_pow]
    calc ‖h z₀‖ * ‖z₀ + Complex.I‖ ^ d ≤ (2 ^ d * C) * (1 + ‖z₀‖) ^ d := by gcongr
      _ = 2 ^ d * C * (1 + ‖z₀‖) ^ d := by ring
  rcases hz₀.eq_or_lt with hz₀_eq | hz₀_pos
  · rw [show z₀ = (z₀.re : ℂ) from Complex.ext rfl hz₀_eq.symm]
    exact h_bound_real z₀.re
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let M : ℝ := 2 ^ d * C + δ
    have hM_pos : 0 < M := by positivity
    have h_eps : ∀ ε : ℝ, 0 < ε → ‖h z₀‖ * Real.exp (-ε * z₀.im) ≤ M := by
      intro ε hε
      obtain ⟨N, γ, hγ, hN_bound⟩ := h_exp_nat ε hε
      have h_eta : ∀ η : ℝ, 0 < η →
          ‖h z₀‖ * Real.exp (-ε * z₀.im) ≤ M * (1 + η * ‖z₀‖) ^ (N + 1) := fun η hη ↦
        norm_mul_exp_le_of_upperHalfPlane_damped hg hM_pos (by linarith) hη
          (fun x ↦ (h_bound_real x).trans (by dsimp only [M]; linarith)) hN_bound hz₀_pos
      have hcont_eta : Continuous (fun η : ℝ ↦ M * (1 + η * ‖z₀‖) ^ (N + 1)) := by fun_prop
      simpa using ge_of_tendsto
        ((hcont_eta.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        (Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : η ∈ Set.Ioi 0) ↦ h_eta η hη)
    have hcont_eps : Continuous (fun ε : ℝ ↦ ‖h z₀‖ * Real.exp (-ε * z₀.im)) := by fun_prop
    simpa using le_of_tendsto
      ((hcont_eps.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : ε ∈ Set.Ioi 0) ↦ h_eps ε hε)

/-- **1D Rudin zero-exponential-type theorem with degree bound**: an entire function `g : ℂ → ℂ`
satisfying `HasSlowZeroExponentialTypeOne g` and `‖g x‖ ≤ C * (1 + ‖(x : ℂ)‖) ^ d` on `ℝ` is a
polynomial of degree at most `d`. -/
theorem exists_polynomial_of_differentiable_real_poly_growth
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {d : ℕ} {C : ℝ}
    (h_real : ∀ x : ℝ, ‖g x‖ ≤ C * (1 + ‖(x : ℂ)‖) ^ d)
    (h_exp : HasSlowZeroExponentialTypeOne g) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z : ℂ, g z = p.eval z := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := h_real 0
    simp only [Complex.ofReal_zero, norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine exists_polynomial_of_differentiable_poly_growth hg (C := 2 ^ d * C) (by positivity)
    fun z ↦ ?_
  rcases le_total 0 z.im with hz | hz
  · exact norm_le_of_upperHalfPlane_hasSlowZeroExponentialTypeOne hg h_real h_exp z hz
  · have h_exp_neg : HasSlowZeroExponentialTypeOne (fun w ↦ g (-w)) := by
      intro ε hε
      obtain ⟨N, γ, hN⟩ := h_exp ε hε
      exact ⟨N, γ, fun w ↦ by simpa using hN (-w)⟩
    have h_app := norm_le_of_upperHalfPlane_hasSlowZeroExponentialTypeOne
      (hg.comp differentiable_neg) (fun x ↦ by simpa using h_real (-x)) h_exp_neg
      (-z) (by simp [hz])
    simpa using h_app

/-- **1D Rudin zero-exponential-type theorem**: every entire function `g : ℂ → ℂ` satisfying
`HasSlowZeroExponentialTypeOne g` is a polynomial. -/
theorem exists_polynomial_of_differentiable_hasSlowZeroExponentialTypeOne
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h_exp : HasSlowZeroExponentialTypeOne g) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, g z = p.eval z := by
  obtain ⟨d, C, _, h1⟩ := (hasSlowZeroExponentialTypeOne_iff_nat g).mp h_exp 1 zero_lt_one
  have h_real : ∀ x : ℝ, ‖g x‖ ≤ C * (1 + ‖(x : ℂ)‖) ^ d := fun x ↦ by
    simpa using h1 (x : ℂ)
  obtain ⟨p, _, hp⟩ := exists_polynomial_of_differentiable_real_poly_growth hg h_real h_exp
  exact ⟨p, hp⟩

/-- Every univariate complex polynomial satisfies a global polynomial growth bound. -/
theorem exists_poly_bound_polynomial (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ C * (1 + ‖z‖) ^ p.natDegree := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  calc ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * (1 + ‖z‖) ^ p.natDegree := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [norm_mul, norm_pow]
      gcongr
      calc ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k := by gcongr; linarith
        _ ≤ (1 + ‖z‖) ^ p.natDegree :=
          pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z)) (by omega)

/-- Every univariate complex polynomial satisfies `HasSlowZeroExponentialTypeOne`. -/
theorem polynomial_hasSlowZeroExponentialTypeOne (p : Polynomial ℂ) :
    HasSlowZeroExponentialTypeOne (fun z : ℂ ↦ p.eval z) := by
  obtain ⟨C, hC, hbound⟩ := exists_poly_bound_polynomial p
  intro ε hε
  refine ⟨(p.natDegree : ℤ), C, fun z ↦ ?_⟩
  rw [zpow_natCast]
  have hexp : 1 ≤ Real.exp (ε * ‖z.im‖) := Real.one_le_exp (by positivity)
  calc ‖p.eval z‖ ≤ C * (1 + ‖z‖) ^ p.natDegree := hbound z
    _ = C * (1 + ‖z‖) ^ p.natDegree * 1 := (mul_one _).symm
    _ ≤ C * (1 + ‖z‖) ^ p.natDegree * Real.exp (ε * ‖z.im‖) := by gcongr

/-- **Complete 1D characterization**: a function `g : ℂ → ℂ` is entire and has slow zero
exponential type if and only if it is the evaluation of a complex polynomial. -/
theorem differentiable_and_hasSlowZeroExponentialTypeOne_iff_exists_polynomial (g : ℂ → ℂ) :
    (Differentiable ℂ g ∧ HasSlowZeroExponentialTypeOne g) ↔
      ∃ p : Polynomial ℂ, ∀ z : ℂ, g z = p.eval z := by
  constructor
  · rintro ⟨hg, hexp⟩
    exact exists_polynomial_of_differentiable_hasSlowZeroExponentialTypeOne hg hexp
  · rintro ⟨p, hp⟩
    have hfun : g = fun z ↦ p.eval z := funext hp
    rw [hfun]
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ p.eval z) := by
      have heq : (fun z : ℂ ↦ p.eval z) =
          fun z ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k :=
        funext fun z ↦ Polynomial.eval_eq_sum_range z
      rw [heq]
      fun_prop
    exact ⟨hdiff, polynomial_hasSlowZeroExponentialTypeOne p⟩

end Univariate

section Multivariate

/-- Inductive slice-and-node lemma for Rudin's multivariate zero-exponential-type theorem:
given the theorem in `n` variables, every entire function `F` on `ℂ^{n+1}` satisfying
`HasSlowZeroExponentialType F` admits a uniform degree `d` such that every 1D slice
`w ↦ F (Fin.cons w z')` is a polynomial of degree `≤ d`, and each integer-node slice
`z' ↦ F (Fin.cons (j : ℂ) z')` (`j : Fin (d + 1)`) is a multivariate polynomial on `ℂ^n`. -/
private theorem slice_and_node_step
    (n : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (h_growth : HasSlowZeroExponentialType F)
    (ih : ∀ (G : (Fin n → ℂ) → ℂ), Differentiable ℂ G → HasSlowZeroExponentialType G →
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ, G z = MvPolynomial.eval z P) :
    ∃ d : ℕ,
      (∀ z' : Fin n → ℂ,
        ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ w : ℂ, F (Fin.cons w z') = p.eval w) ∧
      (∀ j : Fin (d + 1),
        ∃ P_j : MvPolynomial (Fin n) ℂ,
          ∀ z' : Fin n → ℂ, F (Fin.cons (j : ℂ) z') = MvPolynomial.eval z' P_j) := by
  have h_growth_nat := (hasSlowZeroExponentialType_iff_nat F).mp h_growth
  obtain ⟨d, C₁, hC₁, hd_bound⟩ := h_growth_nat 1 zero_lt_one
  have h_cons_norm : ∀ (w : ℂ) (z' : Fin n → ℂ),
      ‖(Fin.cons w z' : Fin (n + 1) → ℂ)‖ ≤ ‖w‖ + ‖z'‖ := fun w z' ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact Fin.cases (by simp) fun j ↦
      le_add_of_nonneg_of_le (norm_nonneg w) (norm_le_pi_norm z' j)
  have h_cons_im : ∀ (w : ℂ) (z' : Fin n → ℂ),
      ‖fun i ↦ ((Fin.cons w z' : Fin (n + 1) → ℂ) i).im‖ ≤ ‖w.im‖ + ‖fun j ↦ (z' j).im‖ :=
    fun w z' ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact Fin.cases (by simp) fun j ↦
        le_add_of_nonneg_of_le (norm_nonneg w.im) (norm_le_pi_norm (fun j ↦ (z' j).im) j)
  refine ⟨d, fun z' ↦ ?_, fun j ↦ ?_⟩
  · let g : ℂ → ℂ := fun w ↦ F (Fin.cons w z')
    have hg : Differentiable ℂ g :=
      hF.comp (differentiable_pi.mpr <| Fin.cases differentiable_id fun _ ↦ differentiable_const _)
    let K : ℝ := C₁ * (1 + ‖z'‖) ^ d * Real.exp ‖fun j ↦ (z' j).im‖
    refine exists_polynomial_of_differentiable_real_poly_growth hg (C := K) (fun x ↦ ?_) ?_
    · have h_im : ‖fun i ↦ ((Fin.cons (x : ℂ) z' : Fin (n + 1) → ℂ) i).im‖ ≤
          ‖fun j ↦ (z' j).im‖ := by simpa using h_cons_im (x : ℂ) z'
      have h_nm : 1 + ‖(Fin.cons (x : ℂ) z' : Fin (n + 1) → ℂ)‖ ≤
          (1 + ‖z'‖) * (1 + ‖(x : ℂ)‖) := by
        nlinarith [h_cons_norm (x : ℂ) z', norm_nonneg (x : ℂ), norm_nonneg z']
      calc ‖g x‖ ≤ C₁ * (1 + ‖(Fin.cons (x : ℂ) z' : Fin (n + 1) → ℂ)‖) ^ d *
            Real.exp (1 * ‖fun i ↦ ((Fin.cons (x : ℂ) z' : Fin (n + 1) → ℂ) i).im‖) :=
              hd_bound (Fin.cons (x : ℂ) z')
        _ ≤ C₁ * ((1 + ‖z'‖) * (1 + ‖(x : ℂ)‖)) ^ d * Real.exp ‖fun j ↦ (z' j).im‖ := by
              rw [one_mul]; gcongr
        _ = K * (1 + ‖(x : ℂ)‖) ^ d := by dsimp only [K]; rw [mul_pow]; ring
    · rw [hasSlowZeroExponentialTypeOne_iff_nat]
      intro ε hε
      obtain ⟨N, C_ε, hC_ε, hN⟩ := h_growth_nat ε hε
      let γ : ℝ := C_ε * (1 + ‖z'‖) ^ N * Real.exp (ε * ‖fun j ↦ (z' j).im‖)
      have hγ : 1 ≤ γ :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hC_ε
            (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z'))))
          (Real.one_le_exp (by positivity))
      refine ⟨N, γ, hγ, fun w ↦ ?_⟩
      have h_im := h_cons_im w z'
      have h_nm : 1 + ‖(Fin.cons w z' : Fin (n + 1) → ℂ)‖ ≤ (1 + ‖z'‖) * (1 + ‖w‖) := by
        nlinarith [h_cons_norm w z', norm_nonneg w, norm_nonneg z']
      calc ‖g w‖ ≤ C_ε * (1 + ‖(Fin.cons w z' : Fin (n + 1) → ℂ)‖) ^ N *
            Real.exp (ε * ‖fun i ↦ ((Fin.cons w z' : Fin (n + 1) → ℂ) i).im‖) :=
              hN (Fin.cons w z')
        _ ≤ C_ε * ((1 + ‖z'‖) * (1 + ‖w‖)) ^ N *
            Real.exp (ε * (‖w.im‖ + ‖fun j ↦ (z' j).im‖)) := by gcongr
        _ = γ * (1 + ‖w‖) ^ N * Real.exp (ε * ‖w.im‖) := by
              dsimp only [γ]; rw [mul_pow, mul_add, Real.exp_add]; ring
  · let F_j : (Fin n → ℂ) → ℂ := fun z' ↦ F (Fin.cons (j : ℂ) z')
    have hF_j : Differentiable ℂ F_j :=
      hF.comp (differentiable_pi.mpr <| Fin.cases (differentiable_const _) fun k ↦
        differentiable_apply k)
    refine ih F_j hF_j fun ε hε ↦ ?_
    obtain ⟨N, C_ε, _, hN⟩ := h_growth_nat ε hε
    refine ⟨(N : ℤ), C_ε * (1 + ‖((j : ℕ) : ℂ)‖) ^ N, fun z' ↦ ?_⟩
    have h_im : ‖fun i ↦ ((Fin.cons (j : ℂ) z' : Fin (n + 1) → ℂ) i).im‖ ≤
        ‖fun k ↦ (z' k).im‖ := by simpa using h_cons_im (j : ℂ) z'
    have h_nm : 1 + ‖(Fin.cons (j : ℂ) z' : Fin (n + 1) → ℂ)‖ ≤
        (1 + ‖((j : ℕ) : ℂ)‖) * (1 + ‖z'‖) := by
      nlinarith [h_cons_norm (j : ℂ) z', norm_nonneg ((j : ℕ) : ℂ), norm_nonneg z']
    calc ‖F_j z'‖ ≤ C_ε * (1 + ‖(Fin.cons (j : ℂ) z' : Fin (n + 1) → ℂ)‖) ^ N *
          Real.exp (ε * ‖fun i ↦ ((Fin.cons (j : ℂ) z' : Fin (n + 1) → ℂ) i).im‖) :=
            hN (Fin.cons (j : ℂ) z')
      _ ≤ C_ε * ((1 + ‖((j : ℕ) : ℂ)‖) * (1 + ‖z'‖)) ^ N *
          Real.exp (ε * ‖fun k ↦ (z' k).im‖) := by gcongr
      _ = C_ε * (1 + ‖((j : ℕ) : ℂ)‖) ^ N * (1 + ‖z'‖) ^ (N : ℤ) *
          Real.exp (ε * ‖fun k ↦ (z' k).im‖) := by rw [zpow_natCast, mul_pow]; ring

/-- **Rudin's Zero-Exponential-Type Entire Polynomial Theorem**:
if `F : (Fin n → ℂ) → ℂ` is entire and satisfies `HasSlowZeroExponentialType F`, i.e., for every
`ε > 0` there exist `N : ℤ` and `γ : ℝ` such that
`‖F z‖ ≤ γ * (1 + ‖z‖) ^ N * Real.exp (ε * ‖fun i ↦ (z i).im‖)` for all `z : Fin n → ℂ`,
then `F` is a multivariate polynomial. -/
theorem exists_mvPolynomial_of_differentiable_hasSlowZeroExponentialType
    {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h_growth : HasSlowZeroExponentialType F) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ, F z = MvPolynomial.eval z P := by
  induction n with
  | zero =>
    refine ⟨MvPolynomial.C (F 0), fun z ↦ ?_⟩
    rw [MvPolynomial.eval_C, Subsingleton.elim z 0]
  | succ n ih =>
    obtain ⟨d, h_slice_poly, h_node_poly⟩ :=
      slice_and_node_step n F hF h_growth fun G hG hGg ↦ ih hG hGg
    let v : Fin (d + 1) → ℂ := fun j ↦ (j : ℂ)
    have hv : Function.Injective v := fun a b h ↦ Fin.ext (Nat.cast_injective h)
    choose P_of hP_of using h_node_poly
    refine ⟨∑ j : Fin (d + 1),
      MvPolynomial.rename Fin.succ (P_of j) *
        Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1))) (Lagrange.basis Finset.univ v j),
      fun Z ↦ ?_⟩
    let z' : Fin n → ℂ := Z ∘ Fin.succ
    have hZ : Z = Fin.cons (Z 0) z' := (Fin.cons_self_tail Z).symm
    obtain ⟨p, hp_deg, hp_eval⟩ := h_slice_poly z'
    have hp_lt : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
      rw [Finset.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hp_deg) (by norm_cast; omega)
    have h_aeval : ∀ q : Polynomial ℂ,
        MvPolynomial.eval Z (Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1))) q) =
          q.eval (Z 0) := fun q ↦ by
      have hf : ((MvPolynomial.aeval Z).comp
          (Polynomial.aeval (MvPolynomial.X (0 : Fin (n + 1))))) = Polynomial.aeval (Z 0) :=
        Polynomial.algHom_ext (R := ℂ) (by simp [MvPolynomial.aeval_eq_eval])
      simpa [MvPolynomial.aeval_def, Polynomial.aeval_def] using DFunLike.congr_fun hf q
    rw [hZ, hp_eval (Z 0)]
    conv_lhs => rw [Lagrange.eq_interpolate hv.injOn hp_lt]
    rw [Lagrange.interpolate_apply,
      show Polynomial.eval (Z 0) (∑ i : Fin (d + 1),
            Polynomial.C (p.eval (v i)) * Lagrange.basis Finset.univ v i) =
          ∑ i : Fin (d + 1), Polynomial.eval (Z 0)
            (Polynomial.C (p.eval (v i)) * Lagrange.basis Finset.univ v i) from
        map_sum (Polynomial.evalRingHom (Z 0)) _ _]
    simp only [← hZ, map_sum, map_mul, MvPolynomial.eval_rename, h_aeval,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hp_eval (v j), hP_of j z']

/-- Every multivariate complex polynomial defines an entire function on `Fin n → ℂ`. -/
theorem mvPolynomial_differentiable {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (differentiable_apply i)

/-- Every multivariate complex polynomial satisfies a global polynomial growth bound on
`Fin n → ℂ`. -/
theorem exists_poly_bound_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ z : Fin n → ℂ, ‖MvPolynomial.eval z P‖ ≤ C * (1 + ‖z‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ‖a‖, norm_nonneg a, fun z ↦ ?_⟩
    simp [MvPolynomial.eval_C]
  | add p q hp hq =>
    obtain ⟨d₁, C₁, hC₁, hp_le⟩ := hp
    obtain ⟨d₂, C₂, hC₂, hq_le⟩ := hq
    refine ⟨max d₁ d₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun z ↦ ?_⟩
    have hz1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    rw [map_add, add_mul]
    calc ‖MvPolynomial.eval z p + MvPolynomial.eval z q‖
        ≤ ‖MvPolynomial.eval z p‖ + ‖MvPolynomial.eval z q‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖z‖) ^ d₁ + C₂ * (1 + ‖z‖) ^ d₂ := add_le_add (hp_le z) (hq_le z)
      _ ≤ C₁ * (1 + ‖z‖) ^ max d₁ d₂ + C₂ * (1 + ‖z‖) ^ max d₁ d₂ := by
          gcongr
          · exact le_max_left d₁ d₂
          · exact le_max_right d₁ d₂
  | mul_X p i hp =>
    obtain ⟨d, C, hC, hp_le⟩ := hp
    refine ⟨d + 1, C, hC, fun z ↦ ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ]
    have hzi : ‖z i‖ ≤ 1 + ‖z‖ := by
      calc ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
        _ ≤ 1 + ‖z‖ := by linarith
    calc ‖MvPolynomial.eval z p‖ * ‖z i‖
        ≤ (C * (1 + ‖z‖) ^ d) * (1 + ‖z‖) := by gcongr; exact hp_le z
      _ = C * ((1 + ‖z‖) ^ d * (1 + ‖z‖)) := by ring

/-- Every multivariate complex polynomial satisfies `HasSlowZeroExponentialType`. -/
theorem mvPolynomial_hasSlowZeroExponentialType {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    HasSlowZeroExponentialType (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  obtain ⟨d, C, hC, hbound⟩ := exists_poly_bound_mvPolynomial P
  intro ε hε
  refine ⟨(d : ℤ), C, fun z ↦ ?_⟩
  rw [zpow_natCast]
  have hexp : 1 ≤ Real.exp (ε * ‖fun i ↦ (z i).im‖) := Real.one_le_exp (by positivity)
  calc ‖MvPolynomial.eval z P‖ ≤ C * (1 + ‖z‖) ^ d := hbound z
    _ = C * (1 + ‖z‖) ^ d * 1 := (mul_one _).symm
    _ ≤ C * (1 + ‖z‖) ^ d * Real.exp (ε * ‖fun i ↦ (z i).im‖) := by gcongr

/-- **Complete multivariate characterization**: a function `F : (Fin n → ℂ) → ℂ` is entire and
satisfies `HasSlowZeroExponentialType F` if and only if it is the evaluation of a multivariate
complex polynomial. -/
theorem differentiable_and_hasSlowZeroExponentialType_iff_exists_mvPolynomial
    {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    (Differentiable ℂ F ∧ HasSlowZeroExponentialType F) ↔
      ∃ P : MvPolynomial (Fin n) ℂ, ∀ z : Fin n → ℂ, F z = MvPolynomial.eval z P := by
  constructor
  · rintro ⟨hF, h_growth⟩
    exact exists_mvPolynomial_of_differentiable_hasSlowZeroExponentialType hF h_growth
  · rintro ⟨P, hP⟩
    have hfun : F = fun z ↦ MvPolynomial.eval z P := funext hP
    rw [hfun]
    exact ⟨mvPolynomial_differentiable P, mvPolynomial_hasSlowZeroExponentialType P⟩

end Multivariate

section Witnesses

/-- Positive witness: in every dimension `n ≥ 1`, there exists a nonconstant entire function on
`Fin n → ℂ` satisfying `HasSlowZeroExponentialType` (namely, the first coordinate projection). -/
theorem exists_nonconst_mvPolynomial_hasSlowZeroExponentialType {n : ℕ} (hn : 0 < n) :
    ∃ F : (Fin n → ℂ) → ℂ, Differentiable ℂ F ∧ HasSlowZeroExponentialType F ∧
      ∃ z₁ z₂ : Fin n → ℂ, F z₁ ≠ F z₂ := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun z ↦ MvPolynomial.eval z (MvPolynomial.X i₀),
    mvPolynomial_differentiable _, mvPolynomial_hasSlowZeroExponentialType _,
    0, fun _ ↦ 1, ?_⟩
  simp

/-- The entire function `z ↦ exp (I * z)` is differentiable on `ℂ`. -/
theorem differentiable_exp_I_mul : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z)) :=
  (differentiable_const Complex.I |>.mul differentiable_id).cexp

/-- On `ℝ`, `z ↦ exp (I * z)` is bounded with constant modulus `1`. -/
theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

/-- Globally on `ℂ`, `z ↦ exp (I * z)` has exponential type `1`:
`‖exp (I * z)‖ ≤ exp (1 * ‖z.im‖)`. -/
theorem norm_exp_I_mul_le (z : ℂ) :
    ‖Complex.exp (Complex.I * z)‖ ≤ Real.exp (1 * ‖z.im‖) := by
  rw [Complex.norm_exp, one_mul, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    Real.norm_eq_abs]
  exact neg_le_abs z.im

/-- `z ↦ exp (I * z)` is not a polynomial. -/
theorem not_exists_polynomial_exp_I_mul :
    ¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, Complex.exp (Complex.I * z) = p.eval z := by
  rintro ⟨p, hp⟩
  obtain ⟨C, hC, hbound⟩ := exists_poly_bound_polynomial p
  let d : ℕ := p.natDegree
  let K : ℝ := C * 2 ^ d * ((d + 1).factorial : ℝ)
  let t : ℝ := max 1 (K + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hz_eval : ‖Complex.exp (Complex.I * (-(t : ℂ) * Complex.I))‖ = Real.exp t := by
    have hmul : Complex.I * (-(t : ℂ) * Complex.I) = (t : ℂ) := by
      calc Complex.I * (-(t : ℂ) * Complex.I) = -(t : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(t : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = (t : ℂ) := by ring
    rw [hmul, Complex.norm_exp_ofReal]
  have hz_norm : ‖-(t : ℂ) * Complex.I‖ = t := by
    simp [abs_of_pos ht_pos]
  have hpoly_upper : Real.exp t ≤ C * (2 * t) ^ d := by
    rw [← hz_eval, hp (-(t : ℂ) * Complex.I)]
    calc ‖p.eval (-(t : ℂ) * Complex.I)‖
        ≤ C * (1 + ‖-(t : ℂ) * Complex.I‖) ^ d := hbound _
      _ = C * (1 + t) ^ d := by rw [hz_norm]
      _ ≤ C * (2 * t) ^ d := by gcongr; linarith
  have hexp_lower : t ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp t ht_pos.le (d + 1)
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hstep : t ^ (d + 1) ≤ K * t ^ d := by
    have h1 := hexp_lower.trans hpoly_upper
    have h2 := (div_le_iff₀ hfac_pos).mp h1
    calc t ^ (d + 1) ≤ C * (2 * t) ^ d * ((d + 1).factorial : ℝ) := h2
      _ = K * t ^ d := by dsimp only [K]; rw [mul_pow]; ring
  have htd_pos : 0 < t ^ d := pow_pos ht_pos d
  have ht_le_K : t ≤ K := by
    have hmul : t * t ^ d ≤ K * t ^ d := by
      simpa [pow_succ, mul_comm] using hstep
    exact le_of_mul_le_mul_right hmul htd_pos
  linarith [le_max_right (1 : ℝ) (K + 1)]

/-- **Sharpness counterexample**: `z ↦ exp (I * z)` is entire, bounded by `1` on `ℝ`, and of
exponential type `1`, yet fails `HasSlowZeroExponentialTypeOne` (and is not a polynomial),
showing that the `∀ ε > 0` hypothesis in Rudin's theorem cannot be relaxed to a fixed positive
exponential type. -/
theorem not_hasSlowZeroExponentialTypeOne_exp_I_mul :
    ¬ HasSlowZeroExponentialTypeOne (fun z : ℂ ↦ Complex.exp (Complex.I * z)) := fun h ↦
  not_exists_polynomial_exp_I_mul
    (exists_polynomial_of_differentiable_hasSlowZeroExponentialTypeOne differentiable_exp_I_mul h)

/-- **Multivariate sharpness counterexample**: in every dimension `n ≥ 1`, the function
`z ↦ exp (I * z 0)` is entire, bounded by `1` on `ℝ^n`, and of exponential type `1`, yet fails
`HasSlowZeroExponentialType`. -/
theorem not_hasSlowZeroExponentialType_exp_I_mul_coord {n : ℕ} (hn : 0 < n) :
    ¬ HasSlowZeroExponentialType (fun z : Fin n → ℂ ↦ Complex.exp (Complex.I * z ⟨0, hn⟩)) := by
  intro h
  apply not_hasSlowZeroExponentialTypeOne_exp_I_mul
  intro ε hε
  obtain ⟨N, γ, hN⟩ := h ε hε
  refine ⟨N, γ, fun w ↦ ?_⟩
  let z : Fin n → ℂ := fun i ↦ if i = ⟨0, hn⟩ then w else 0
  have hz_norm : ‖z‖ = ‖w‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i ↦ ?_
      by_cases hi : i = ⟨0, hn⟩ <;> simp [z, hi]
    · simpa [z] using norm_le_pi_norm z ⟨0, hn⟩
  have hz_im : ‖fun i : Fin n ↦ (z i).im‖ = ‖w.im‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w.im)).mpr fun i ↦ ?_
      by_cases hi : i = ⟨0, hn⟩ <;> simp [z, hi]
    · simpa [z] using norm_le_pi_norm (fun i : Fin n ↦ (z i).im) ⟨0, hn⟩
  simpa [z, hz_norm, hz_im] using hN z

end Witnesses

end Complex
