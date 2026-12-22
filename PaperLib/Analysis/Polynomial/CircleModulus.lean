module

public import PaperLib.Analysis.Polynomial.BernsteinLax

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Concentric Circle Moduli, Exterior Domination, and Radial Growth of Polynomials

This module develops the extremal theory of univariate complex polynomials on concentric circles
$S_k = \{z \in \mathbb{C} : |z| = k\}$, closed disks $\{|z| \le k\}$, and exterior domains
$\{|z| \ge k\}$:

1. **Concentric circle maximum and minimum moduli** (`Polynomial.circleMaxModulus`,
   `Polynomial.circleMinModulus`): compact attainment on $S_k$ for $k \ge 0$, evaluations on
   constants, monomials, powers, and binomials $a X^n + b$, scalar homogeneity, radial dilation
   $(P \circ (c X))$, and positivity / root-freeness characterizations.
2. **Conjugate-reciprocal reflection on $S_k$** ($k > 0$): pointwise evaluation
   $|P^{*,n}(z / k^2)| = |P(z)| / k^n$ on $|z| = k$ and rescaled circle-modulus identities.
3. **Closed-disk maximum/minimum modulus, peripheral factorization, and exterior domination**:
   maximum and minimum modulus principles on $\{|z| \le k\}$, boundary root-multiplicity comparison,
   extraction of peripheral roots under $|P(z)| \le |F(z)|$ on $|z| = k$, exterior ratio and
   leading-coefficient domination on $\{|z| \ge k\}$, and Rouché-type degree and root localization
   for $P - \mu F$ ($|\mu| > 1$).
4. **Aziz–Zargar radial growth inequalities**: sharp radial comparison
   $\bigl((R + k)/(r + k)\bigr)^n |P(r z)| \le |P(R z)|$ on $|z| = 1$ under $k^2 \le R r$, and
   strict comparison $\bigl((R + k)/(k + r)\bigr)^n |P(r z)| < |P(R z)|$ on $|z| = 1$ and throughout
   $|z| \ge 1$ when $0 < k \le r < R$ and $P$ has at least one root strictly inside $\{|w| < k\}$.

## Main declarations

- `Polynomial.circleMaxModulus`, `Polynomial.circleMinModulus`, `Polynomial.circleMaxModulus_def`,
  `Polynomial.circleMinModulus_def`, `Polynomial.circleMaxModulus_one`,
  `Polynomial.isGreatest_circleMaxModulus`, `Polynomial.isLeast_circleMinModulus`,
  `Polynomial.circleMaxModulus_comp_C_mul_X`, `Polynomial.circleMinModulus_comp_C_mul_X`,
  `Polynomial.circleMaxModulus_C_mul_X_pow_add_C`, `Polynomial.circleMinModulus_C_mul_X_pow_add_C`,
  `Polynomial.circleMaxModulus_pos_of_ne_zero`, `Polynomial.circleMinModulus_pos_iff`.
- `Polynomial.norm_eval_conjReverse_div_sq`,
  `Polynomial.circleMaxModulus_conjReverse_comp_inv_sq`,
  `Polynomial.circleMinModulus_conjReverse_comp_inv_sq`,
  `Polynomial.circleMaxModulus_conjReverse_inv`, `Polynomial.circleMinModulus_conjReverse_inv`.
- `Polynomial.norm_eval_le_circleMaxModulus_of_norm_le`,
  `Polynomial.circleMinModulus_le_norm_eval_of_norm_le`,
  `Polynomial.rootMultiplicity_le_of_norm_eval_le_sphere`,
  `Polynomial.exists_eq_C_mul_or_factor_sphere_lt`,
  `Polynomial.norm_eval_le_mul_of_norm_ge_and_coeff`,
  `Polynomial.degree_sub_C_mul_and_norm_lt_of_one_lt_norm`.
- `Polynomial.pow_div_mul_norm_eval_le_norm_eval`,
  `Polynomial.pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt`,
  `Polynomial.pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt_of_one_le_norm`.

## References

* N. A. Rather, Suhail Gulzar, *On an Operator Preserving Inequalities between Polynomials*,
  arXiv:1304.0067 (2013) (source licensed under CC BY 3.0).
-/

public section

open scoped Polynomial Real

namespace Polynomial

/-! ### Concentric Circle Maximum and Minimum Moduli -/

section CircleModuli

/-- The maximum modulus $M(p, k) = \sup_{|z| = k} |p(z)|$ of a complex polynomial
$p \in \mathbb{C}[X]$ on the circle of radius $k$ centered at the origin. -/
@[expose] noncomputable def circleMaxModulus (k : ℝ) (p : ℂ[X]) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k)

/-- The minimum modulus $m(p, k) = \inf_{|z| = k} |p(z)|$ of a complex polynomial
$p \in \mathbb{C}[X]$ on the circle of radius $k$ centered at the origin. -/
@[expose] noncomputable def circleMinModulus (k : ℝ) (p : ℂ[X]) : ℝ :=
  sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k)

/-- Unfolding equation for `Polynomial.circleMaxModulus`. -/
theorem circleMaxModulus_def (k : ℝ) (p : ℂ[X]) :
    p.circleMaxModulus k = sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k) := rfl

/-- Unfolding equation for `Polynomial.circleMinModulus`. -/
theorem circleMinModulus_def (k : ℝ) (p : ℂ[X]) :
    p.circleMinModulus k = sInf ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k) := rfl

/-- At radius `1`, `Polynomial.circleMaxModulus` coincides with `Polynomial.circleSupNorm`. -/
@[simp, grind =] theorem circleMaxModulus_one (p : ℂ[X]) :
    p.circleMaxModulus 1 = p.circleSupNorm := by
  rw [circleMaxModulus_def, circleSupNorm_def]

/-- At radius `0`, `Polynomial.circleMaxModulus` equals `‖p.eval 0‖`. -/
@[simp, grind =] theorem circleMaxModulus_zero_radius (p : ℂ[X]) :
    p.circleMaxModulus 0 = ‖p.eval 0‖ := by
  simp [circleMaxModulus_def]

/-- At radius `0`, `Polynomial.circleMinModulus` equals `‖p.eval 0‖`. -/
@[simp, grind =] theorem circleMinModulus_zero_radius (p : ℂ[X]) :
    p.circleMinModulus 0 = ‖p.eval 0‖ := by
  simp [circleMinModulus_def]

private lemma sphere_zero_nonempty {k : ℝ} (hk : 0 ≤ k) : (Metric.sphere (0 : ℂ) k).Nonempty :=
  ⟨(k : ℂ), by simp [abs_of_nonneg hk]⟩

/-- For `0 ≤ k`, `|p(z)|` on `Metric.sphere (0 : ℂ) k` attains `p.circleMaxModulus k` as a greatest
element. -/
theorem isGreatest_circleMaxModulus {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    IsGreatest ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k) (p.circleMaxModulus k) := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k) :=
    (isCompact_sphere (0 : ℂ) k).image p.continuous.norm
  rw [circleMaxModulus_def]
  exact ⟨hcomp.sSup_mem ((sphere_zero_nonempty hk).image _),
    fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- For `0 ≤ k`, `|p(z)|` on `Metric.sphere (0 : ℂ) k` attains `p.circleMinModulus k` as a least
element. -/
theorem isLeast_circleMinModulus {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    IsLeast ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k) (p.circleMinModulus k) := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 k) :=
    (isCompact_sphere (0 : ℂ) k).image p.continuous.norm
  rw [circleMinModulus_def]
  exact ⟨hcomp.sInf_mem ((sphere_zero_nonempty hk).image _),
    fun _ hy ↦ csInf_le hcomp.bddBelow hy⟩

/-- For `0 ≤ k`, every complex polynomial attains its circle maximum modulus at some `z : ℂ` with
`‖z‖ = k`. -/
theorem exists_norm_eq_norm_eval_eq_circleMaxModulus {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    ∃ z : ℂ, ‖z‖ = k ∧ ‖p.eval z‖ = p.circleMaxModulus k := by
  obtain ⟨z, hz, heq⟩ := (isGreatest_circleMaxModulus hk p).1
  exact ⟨z, mem_sphere_zero_iff_norm.mp hz, heq⟩

/-- For `0 ≤ k`, every complex polynomial attains its circle minimum modulus at some `z : ℂ` with
`‖z‖ = k`. -/
theorem exists_norm_eq_norm_eval_eq_circleMinModulus {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    ∃ z : ℂ, ‖z‖ = k ∧ ‖p.eval z‖ = p.circleMinModulus k := by
  obtain ⟨z, hz, heq⟩ := (isLeast_circleMinModulus hk p).1
  exact ⟨z, mem_sphere_zero_iff_norm.mp hz, heq⟩

/-- Pointwise upper bound on the circle `‖z‖ = k` by `p.circleMaxModulus k`. -/
theorem norm_eval_le_circleMaxModulus {p : ℂ[X]} {k : ℝ} {z : ℂ} (hz : ‖z‖ = k) :
    ‖p.eval z‖ ≤ p.circleMaxModulus k :=
  (isGreatest_circleMaxModulus (hz ▸ norm_nonneg z) p).2 ⟨z, mem_sphere_zero_iff_norm.mpr hz, rfl⟩

/-- Pointwise lower bound on the circle `‖z‖ = k` by `p.circleMinModulus k`. -/
theorem circleMinModulus_le_norm_eval {p : ℂ[X]} {k : ℝ} {z : ℂ} (hz : ‖z‖ = k) :
    p.circleMinModulus k ≤ ‖p.eval z‖ :=
  (isLeast_circleMinModulus (hz ▸ norm_nonneg z) p).2 ⟨z, mem_sphere_zero_iff_norm.mpr hz, rfl⟩

/-- The circle maximum modulus is nonnegative for every real radius `k`. -/
theorem circleMaxModulus_nonneg (k : ℝ) (p : ℂ[X]) : 0 ≤ p.circleMaxModulus k := by
  rw [circleMaxModulus_def]
  exact Real.sSup_nonneg fun _ ⟨z, _, hy⟩ ↦ hy ▸ norm_nonneg (p.eval z)

/-- The circle minimum modulus is nonnegative for every real radius `k`. -/
theorem circleMinModulus_nonneg (k : ℝ) (p : ℂ[X]) : 0 ≤ p.circleMinModulus k := by
  rw [circleMinModulus_def]
  exact Real.sInf_nonneg fun _ ⟨z, _, hy⟩ ↦ hy ▸ norm_nonneg (p.eval z)

/-- For `0 ≤ k`, the circle minimum modulus is at most the circle maximum modulus. -/
theorem circleMinModulus_le_circleMaxModulus {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    p.circleMinModulus k ≤ p.circleMaxModulus k := by
  have hz : ‖(k : ℂ)‖ = k := by simp [abs_of_nonneg hk]
  exact (circleMinModulus_le_norm_eval hz).trans (norm_eval_le_circleMaxModulus hz)

/-- Upper-bound characterization of `Polynomial.circleMaxModulus` for `0 ≤ k`. -/
theorem circleMaxModulus_le_iff {p : ℂ[X]} {k M : ℝ} (hk : 0 ≤ k) :
    p.circleMaxModulus k ≤ M ↔ ∀ z : ℂ, ‖z‖ = k → ‖p.eval z‖ ≤ M := by
  refine ⟨fun h z hz ↦ (norm_eval_le_circleMaxModulus hz).trans h, fun h ↦ ?_⟩
  rw [circleMaxModulus_def]
  refine csSup_le ((sphere_zero_nonempty hk).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_sphere_zero_iff_norm.mp hz)

/-- Lower-bound characterization of `Polynomial.circleMinModulus` for `0 ≤ k`. -/
theorem le_circleMinModulus_iff {p : ℂ[X]} {k m : ℝ} (hk : 0 ≤ k) :
    m ≤ p.circleMinModulus k ↔ ∀ z : ℂ, ‖z‖ = k → m ≤ ‖p.eval z‖ := by
  refine ⟨fun h z hz ↦ h.trans (circleMinModulus_le_norm_eval hz), fun h ↦ ?_⟩
  rw [circleMinModulus_def]
  refine le_csInf ((sphere_zero_nonempty hk).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_sphere_zero_iff_norm.mp hz)

/-- The circle maximum modulus of the zero polynomial is zero. -/
@[simp, grind =] theorem circleMaxModulus_zero (k : ℝ) : (0 : ℂ[X]).circleMaxModulus k = 0 := by
  rcases le_or_gt 0 k with hk | hk
  · refine le_antisymm ((circleMaxModulus_le_iff hk).mpr fun _ _ ↦ by simp)
      (circleMaxModulus_nonneg k 0)
  · simp [circleMaxModulus_def, Metric.sphere_eq_empty_of_neg hk]

/-- The circle minimum modulus of the zero polynomial is zero. -/
@[simp, grind =] theorem circleMinModulus_zero (k : ℝ) : (0 : ℂ[X]).circleMinModulus k = 0 := by
  rcases le_or_gt 0 k with hk | hk
  · have hz : ‖(k : ℂ)‖ = k := by simp [abs_of_nonneg hk]
    exact le_antisymm (by simpa using circleMinModulus_le_norm_eval (p := 0) hz)
      (circleMinModulus_nonneg k 0)
  · simp [circleMinModulus_def, Metric.sphere_eq_empty_of_neg hk]

/-- For `0 ≤ k`, the circle maximum modulus of a monomial `monomial n c` is `‖c‖ * k ^ n`. -/
@[simp, grind =] theorem circleMaxModulus_monomial {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (c : ℂ) :
    (monomial n c).circleMaxModulus k = ‖c‖ * k ^ n := by
  have hz : ‖(k : ℂ)‖ = k := by simp [abs_of_nonneg hk]
  refine le_antisymm ((circleMaxModulus_le_iff hk).mpr fun z hz' ↦ by simp [hz']) ?_
  simpa [abs_of_nonneg hk] using norm_eval_le_circleMaxModulus (p := monomial n c) hz

/-- For `0 ≤ k`, the circle minimum modulus of a monomial `monomial n c` is `‖c‖ * k ^ n`. -/
@[simp, grind =] theorem circleMinModulus_monomial {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (c : ℂ) :
    (monomial n c).circleMinModulus k = ‖c‖ * k ^ n := by
  have hz : ‖(k : ℂ)‖ = k := by simp [abs_of_nonneg hk]
  refine le_antisymm ?_ ((le_circleMinModulus_iff hk).mpr fun z hz' ↦ by simp [hz'])
  simpa [abs_of_nonneg hk] using circleMinModulus_le_norm_eval (p := monomial n c) hz

/-- For `0 ≤ k`, the circle maximum modulus of a constant polynomial `C c` is `‖c‖`. -/
@[simp, grind =] theorem circleMaxModulus_C {k : ℝ} (hk : 0 ≤ k) (c : ℂ) :
    (C c).circleMaxModulus k = ‖c‖ := by
  simpa [← monomial_zero_left] using circleMaxModulus_monomial hk 0 c

/-- For `0 ≤ k`, the circle minimum modulus of a constant polynomial `C c` is `‖c‖`. -/
@[simp, grind =] theorem circleMinModulus_C {k : ℝ} (hk : 0 ≤ k) (c : ℂ) :
    (C c).circleMinModulus k = ‖c‖ := by
  simpa [← monomial_zero_left] using circleMinModulus_monomial hk 0 c

/-- For `0 ≤ k`, the circle maximum modulus of `X ^ n` is `k ^ n`. -/
@[simp, grind =] theorem circleMaxModulus_X_pow {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    (X ^ n : ℂ[X]).circleMaxModulus k = k ^ n := by
  simpa [← monomial_one_right_eq_X_pow] using circleMaxModulus_monomial hk n 1

/-- For `0 ≤ k`, the circle minimum modulus of `X ^ n` is `k ^ n`. -/
@[simp, grind =] theorem circleMinModulus_X_pow {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    (X ^ n : ℂ[X]).circleMinModulus k = k ^ n := by
  simpa [← monomial_one_right_eq_X_pow] using circleMinModulus_monomial hk n 1

/-- For `0 ≤ k`, the constant polynomial `1 : ℂ[X]` has circle maximum modulus `1`. -/
@[simp, grind =] theorem circleMaxModulus_one_right {k : ℝ} (hk : 0 ≤ k) :
    (1 : ℂ[X]).circleMaxModulus k = 1 := by
  rw [← C_1, circleMaxModulus_C hk, norm_one]

/-- For `0 ≤ k`, the constant polynomial `1 : ℂ[X]` has circle minimum modulus `1`. -/
@[simp, grind =] theorem circleMinModulus_one_right {k : ℝ} (hk : 0 ≤ k) :
    (1 : ℂ[X]).circleMinModulus k = 1 := by
  rw [← C_1, circleMinModulus_C hk, norm_one]

/-- For `0 ≤ k`, the indeterminate `X : ℂ[X]` has circle maximum modulus `k`. -/
@[simp, grind =] theorem circleMaxModulus_X {k : ℝ} (hk : 0 ≤ k) :
    (X : ℂ[X]).circleMaxModulus k = k := by
  simpa using circleMaxModulus_X_pow hk 1

/-- For `0 ≤ k`, the indeterminate `X : ℂ[X]` has circle minimum modulus `k`. -/
@[simp, grind =] theorem circleMinModulus_X {k : ℝ} (hk : 0 ≤ k) :
    (X : ℂ[X]).circleMinModulus k = k := by
  simpa using circleMinModulus_X_pow hk 1

/-- Scalar homogeneity of `Polynomial.circleMaxModulus` over any normed field acting on `ℂ`. -/
theorem circleMaxModulus_smul {K : Type*} [NormedField K] [NormedAlgebra K ℂ] (c : K) (k : ℝ)
    (p : ℂ[X]) : (c • p).circleMaxModulus k = ‖c‖ * p.circleMaxModulus k := by
  rcases le_or_gt 0 k with hk | hk
  · refine le_antisymm ((circleMaxModulus_le_iff hk).mpr fun z hz ↦ ?_) ?_
    · rw [eval_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_eval_le_circleMaxModulus hz) (norm_nonneg c)
    · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMaxModulus hk p
      rw [← heq, ← norm_smul, ← eval_smul]
      exact norm_eval_le_circleMaxModulus hz
  · simp [circleMaxModulus_def, Metric.sphere_eq_empty_of_neg hk]

/-- Scalar homogeneity of `Polynomial.circleMinModulus` over any normed field acting on `ℂ`. -/
theorem circleMinModulus_smul {K : Type*} [NormedField K] [NormedAlgebra K ℂ] (c : K) (k : ℝ)
    (p : ℂ[X]) : (c • p).circleMinModulus k = ‖c‖ * p.circleMinModulus k := by
  rcases le_or_gt 0 k with hk | hk
  · refine le_antisymm ?_ ((le_circleMinModulus_iff hk).mpr fun z hz ↦ ?_)
    · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMinModulus hk p
      rw [← heq, ← norm_smul, ← eval_smul]
      exact circleMinModulus_le_norm_eval hz
    · rw [eval_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (circleMinModulus_le_norm_eval hz) (norm_nonneg c)
  · simp [circleMinModulus_def, Metric.sphere_eq_empty_of_neg hk]

/-- Left multiplication by `C c` scales `circleMaxModulus` by `‖c‖`. -/
@[simp, grind =] theorem circleMaxModulus_C_mul (c : ℂ) (k : ℝ) (p : ℂ[X]) :
    (C c * p).circleMaxModulus k = ‖c‖ * p.circleMaxModulus k := by
  rw [← smul_eq_C_mul, circleMaxModulus_smul]

/-- Left multiplication by `C c` scales `circleMinModulus` by `‖c‖`. -/
@[simp, grind =] theorem circleMinModulus_C_mul (c : ℂ) (k : ℝ) (p : ℂ[X]) :
    (C c * p).circleMinModulus k = ‖c‖ * p.circleMinModulus k := by
  rw [← smul_eq_C_mul, circleMinModulus_smul]

/-- Negating a polynomial preserves `Polynomial.circleMaxModulus`. -/
@[simp, grind =] theorem circleMaxModulus_neg (k : ℝ) (p : ℂ[X]) :
    (-p).circleMaxModulus k = p.circleMaxModulus k := by
  simpa using circleMaxModulus_smul (-1 : ℂ) k p

/-- Negating a polynomial preserves `Polynomial.circleMinModulus`. -/
@[simp, grind =] theorem circleMinModulus_neg (k : ℝ) (p : ℂ[X]) :
    (-p).circleMinModulus k = p.circleMinModulus k := by
  simpa using circleMinModulus_smul (-1 : ℂ) k p

/-- For `0 ≤ k`, multiplying by `X ^ n` scales `circleMaxModulus` by `k ^ n`. -/
@[simp, grind =] theorem circleMaxModulus_mul_X_pow {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) (n : ℕ) :
    (p * X ^ n).circleMaxModulus k = p.circleMaxModulus k * k ^ n := by
  refine le_antisymm ((circleMaxModulus_le_iff hk).mpr fun z hz ↦ ?_) ?_
  · rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_right (norm_eval_le_circleMaxModulus hz) (pow_nonneg hk n)
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMaxModulus hk p
    have h := norm_eval_le_circleMaxModulus (p := p * X ^ n) hz
    rwa [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, heq] at h

/-- For `0 ≤ k`, multiplying by `X ^ n` scales `circleMinModulus` by `k ^ n`. -/
@[simp, grind =] theorem circleMinModulus_mul_X_pow {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) (n : ℕ) :
    (p * X ^ n).circleMinModulus k = p.circleMinModulus k * k ^ n := by
  refine le_antisymm ?_ ((le_circleMinModulus_iff hk).mpr fun z hz ↦ ?_)
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMinModulus hk p
    have h := circleMinModulus_le_norm_eval (p := p * X ^ n) hz
    rwa [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, heq] at h
  · rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_right (circleMinModulus_le_norm_eval hz) (pow_nonneg hk n)

/-- Triangle inequality for `Polynomial.circleMaxModulus` when `0 ≤ k`. -/
theorem circleMaxModulus_add_le {k : ℝ} (hk : 0 ≤ k) (p q : ℂ[X]) :
    (p + q).circleMaxModulus k ≤ p.circleMaxModulus k + q.circleMaxModulus k :=
  (circleMaxModulus_le_iff hk).mpr fun z hz ↦ by
    rw [eval_add]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_eval_le_circleMaxModulus hz) (norm_eval_le_circleMaxModulus hz))

/-- Submultiplicativity of `Polynomial.circleMaxModulus` when `0 ≤ k`. -/
theorem circleMaxModulus_mul_le {k : ℝ} (hk : 0 ≤ k) (p q : ℂ[X]) :
    (p * q).circleMaxModulus k ≤ p.circleMaxModulus k * q.circleMaxModulus k :=
  (circleMaxModulus_le_iff hk).mpr fun z hz ↦ by
    rw [eval_mul, norm_mul]
    exact mul_le_mul (norm_eval_le_circleMaxModulus hz) (norm_eval_le_circleMaxModulus hz)
      (norm_nonneg _) (circleMaxModulus_nonneg k p)

/-- Supermultiplicativity of `Polynomial.circleMinModulus` when `0 ≤ k`. -/
theorem circleMinModulus_mul_ge {k : ℝ} (hk : 0 ≤ k) (p q : ℂ[X]) :
    p.circleMinModulus k * q.circleMinModulus k ≤ (p * q).circleMinModulus k :=
  (le_circleMinModulus_iff hk).mpr fun z hz ↦ by
    rw [eval_mul, norm_mul]
    exact mul_le_mul (circleMinModulus_le_norm_eval hz) (circleMinModulus_le_norm_eval hz)
      (circleMinModulus_nonneg k q) (norm_nonneg _)

private lemma image_norm_eval_comp_C_mul_X_sphere {k : ℝ} (hk : 0 ≤ k) (c : ℂ) (p : ℂ[X]) :
    ((fun z : ℂ ↦ ‖(p.comp (C c * X)).eval z‖) '' Metric.sphere 0 k) =
      ((fun w : ℂ ↦ ‖p.eval w‖) '' Metric.sphere 0 (‖c‖ * k)) := by
  ext y
  simp only [Set.mem_image, mem_sphere_zero_iff_norm, eval_comp, eval_mul, eval_C, eval_X]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ ⟨c * z, by rw [norm_mul, hz], hy⟩, fun ⟨w, hw, hy⟩ ↦ ?_⟩
  by_cases hc : c = 0
  · refine ⟨(k : ℂ), by simp [abs_of_nonneg hk], ?_⟩
    have hw0 : w = 0 := norm_eq_zero.mp (by simpa [hc] using hw)
    subst hc hw0
    simpa using hy
  · refine ⟨c⁻¹ * w, ?_, by rw [mul_inv_cancel_left₀ hc, hy]⟩
    rw [norm_mul, norm_inv, hw, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Radial dilation formula `(p.comp (C c * X)).circleMaxModulus k = p.circleMaxModulus (‖c‖ * k)`
for `0 ≤ k`. -/
theorem circleMaxModulus_comp_C_mul_X {k : ℝ} (hk : 0 ≤ k) (c : ℂ) (p : ℂ[X]) :
    (p.comp (C c * X)).circleMaxModulus k = p.circleMaxModulus (‖c‖ * k) := by
  rw [circleMaxModulus_def, circleMaxModulus_def, image_norm_eval_comp_C_mul_X_sphere hk]

/-- Radial dilation formula `(p.comp (C c * X)).circleMinModulus k = p.circleMinModulus (‖c‖ * k)`
for `0 ≤ k`. -/
theorem circleMinModulus_comp_C_mul_X {k : ℝ} (hk : 0 ≤ k) (c : ℂ) (p : ℂ[X]) :
    (p.comp (C c * X)).circleMinModulus k = p.circleMinModulus (‖c‖ * k) := by
  rw [circleMinModulus_def, circleMinModulus_def, image_norm_eval_comp_C_mul_X_sphere hk]

private noncomputable def unitPhaseOf (w : ℂ) : ℂ :=
  if w = 0 then 1 else w / ‖w‖

private lemma norm_unitPhaseOf (w : ℂ) : ‖unitPhaseOf w‖ = 1 := by
  dsimp only [unitPhaseOf]
  split_ifs with hw
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      div_self (norm_ne_zero_iff.mpr hw)]

private lemma norm_mul_unitPhaseOf (w : ℂ) : (‖w‖ : ℂ) * unitPhaseOf w = w := by
  dsimp only [unitPhaseOf]
  split_ifs with hw
  · simp [hw]
  · exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))

private lemma unitPhaseOf_mul_conj (w : ℂ) :
    unitPhaseOf w * starRingEnd ℂ (unitPhaseOf w) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitPhaseOf, one_pow, Complex.ofReal_one]

private lemma exists_norm_eq_and_pow_eq {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k) {u : ℂ}
    (hu : ‖u‖ = 1) : ∃ z : ℂ, ‖z‖ = k ∧ z ^ n = ((k ^ n : ℝ) : ℂ) * u := by
  have hn0 : n ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (((u.arg / n : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ n = u := by
    have hexp := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at hexp
    rwa [← Complex.exp_natCast_mul, show (n : ℂ) * (((u.arg / n : ℝ) : ℂ) * Complex.I) =
      (u.arg : ℂ) * Complex.I by push_cast; field_simp [Nat.cast_ne_zero.mpr hn0]]
  refine ⟨(k : ℂ) * ζ, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, hζ_norm, mul_one]
  · rw [mul_pow, hζ_pow, Complex.ofReal_pow]

/-- Exact circle maximum modulus of a binomial `C a * X ^ n + C b` (`1 ≤ n`, `0 ≤ k`):
`M(a X^n + b, k) = ‖a‖ * k ^ n + ‖b‖`. -/
theorem circleMaxModulus_C_mul_X_pow_add_C {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k)
    (a b : ℂ) : (C a * X ^ n + C b).circleMaxModulus k = ‖a‖ * k ^ n + ‖b‖ := by
  refine le_antisymm ((circleMaxModulus_le_iff hk).mpr fun z hz ↦ ?_) ?_
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_pow, hz])
  · let u : ℂ := starRingEnd ℂ (unitPhaseOf a) * unitPhaseOf b
    have hu : ‖u‖ = 1 := by simp [u, norm_unitPhaseOf]
    obtain ⟨z, hz, hz_pow⟩ := exists_norm_eq_and_pow_eq hn hk hu
    have heval : (C a * X ^ n + C b).eval z =
        ((‖a‖ * k ^ n + ‖b‖ : ℝ) : ℂ) * unitPhaseOf b := by
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hz_pow, u]
      calc
        a * (((k ^ n : ℝ) : ℂ) * (starRingEnd ℂ (unitPhaseOf a) * unitPhaseOf b)) + b
          = (‖a‖ : ℂ) * unitPhaseOf a * (((k ^ n : ℝ) : ℂ) *
              (starRingEnd ℂ (unitPhaseOf a) * unitPhaseOf b)) +
              (‖b‖ : ℂ) * unitPhaseOf b := by
            symm; rw [norm_mul_unitPhaseOf a, norm_mul_unitPhaseOf b]
        _ = ((‖a‖ : ℂ) * ((k ^ n : ℝ) : ℂ) *
              (unitPhaseOf a * starRingEnd ℂ (unitPhaseOf a)) + (‖b‖ : ℂ)) *
              unitPhaseOf b := by ring
        _ = ((‖a‖ * k ^ n + ‖b‖ : ℝ) : ℂ) * unitPhaseOf b := by
          rw [unitPhaseOf_mul_conj, mul_one]; push_cast; ring
    have hnorm : ‖(C a * X ^ n + C b).eval z‖ = ‖a‖ * k ^ n + ‖b‖ := by
      rw [heval, norm_mul, norm_unitPhaseOf, mul_one,
        Complex.norm_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg a) (pow_nonneg hk n))
          (norm_nonneg b))]
    exact hnorm ▸ norm_eval_le_circleMaxModulus hz

/-- Exact circle minimum modulus of a binomial `C a * X ^ n + C b` (`1 ≤ n`, `0 ≤ k`):
`m(a X^n + b, k) = |‖a‖ * k ^ n - ‖b‖|`. -/
theorem circleMinModulus_C_mul_X_pow_add_C {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 ≤ k)
    (a b : ℂ) : (C a * X ^ n + C b).circleMinModulus k = |‖a‖ * k ^ n - ‖b‖| := by
  refine le_antisymm ?_ ((le_circleMinModulus_iff hk).mpr fun z hz ↦ ?_)
  · let u : ℂ := -(starRingEnd ℂ (unitPhaseOf a) * unitPhaseOf b)
    have hu : ‖u‖ = 1 := by simp [u, norm_unitPhaseOf]
    obtain ⟨z, hz, hz_pow⟩ := exists_norm_eq_and_pow_eq hn hk hu
    have heval : (C a * X ^ n + C b).eval z =
        ((‖b‖ - ‖a‖ * k ^ n : ℝ) : ℂ) * unitPhaseOf b := by
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hz_pow, u]
      calc
        a * (((k ^ n : ℝ) : ℂ) * -(starRingEnd ℂ (unitPhaseOf a) * unitPhaseOf b)) + b
          = (‖a‖ : ℂ) * unitPhaseOf a * (((k ^ n : ℝ) : ℂ) *
              -(starRingEnd ℂ (unitPhaseOf a) * unitPhaseOf b)) +
              (‖b‖ : ℂ) * unitPhaseOf b := by
            symm; rw [norm_mul_unitPhaseOf a, norm_mul_unitPhaseOf b]
        _ = ((‖b‖ : ℂ) - (‖a‖ : ℂ) * ((k ^ n : ℝ) : ℂ) *
              (unitPhaseOf a * starRingEnd ℂ (unitPhaseOf a))) *
              unitPhaseOf b := by ring
        _ = ((‖b‖ - ‖a‖ * k ^ n : ℝ) : ℂ) * unitPhaseOf b := by
          rw [unitPhaseOf_mul_conj, mul_one]; push_cast; ring
    have hnorm : ‖(C a * X ^ n + C b).eval z‖ = |‖a‖ * k ^ n - ‖b‖| := by
      rw [heval, norm_mul, norm_unitPhaseOf, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
    exact hnorm ▸ circleMinModulus_le_norm_eval hz
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    simpa [norm_mul, norm_pow, hz, norm_neg, sub_neg_eq_add] using
      abs_norm_sub_norm_le (a * z ^ n) (-b)

private lemma circleArc_injOn_Ioo {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Set.InjOn (fun t : ℝ ↦ z₀ * Complex.exp ((t : ℂ) * Complex.I)) (Set.Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hz₀ heq)
  have him : t₁ = t₂ + (m : ℝ) * (2 * π) := by
    simpa [Complex.ext_iff, mul_assoc] using congrArg Complex.im hm
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hmlt | hmgt
    · nlinarith [(by exact_mod_cast Int.le_sub_one_of_lt hmlt : (m : ℝ) ≤ -1),
        Real.two_le_pi, ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    · nlinarith [(by exact_mod_cast hmgt : (1 : ℝ) ≤ m), Real.two_le_pi,
        ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  subst hm0
  simpa using him

/-- Every nonzero complex polynomial has strictly positive circle maximum modulus at every positive
radius `k > 0`. -/
theorem circleMaxModulus_pos_of_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {k : ℝ} (hk : 0 < k) :
    0 < p.circleMaxModulus k := by
  let γ : ℝ → ℂ := fun t ↦ (k : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hfin : {t ∈ Set.Ioo (0 : ℝ) 1 | p.eval (γ t) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := γ) (p.roots.finite_toSet.subset ?_) ?_
    · rintro _ ⟨t, ⟨_, hpt⟩, rfl⟩
      exact (mem_roots hp).mpr hpt
    · exact (circleArc_injOn_Ioo hk_ne).mono fun _ ht ↦ ht.1
  obtain ⟨t, ht_Ioo, ht_nroot⟩ := ((Set.Ioo_infinite zero_lt_one).sdiff hfin).nonempty
  have hpt : p.eval (γ t) ≠ 0 := fun h0 ↦ ht_nroot ⟨ht_Ioo, h0⟩
  have hγ_norm : ‖γ t‖ = k := by
    simp [γ, abs_of_pos hk, Complex.norm_exp_ofReal_mul_I]
  exact (norm_pos_iff.mpr hpt).trans_le (norm_eval_le_circleMaxModulus hγ_norm)

/-- For `0 ≤ k`, `p.circleMinModulus k` is strictly positive if and only if `p` has no zeros on the
circle `‖z‖ = k`. -/
theorem circleMinModulus_pos_iff {p : ℂ[X]} {k : ℝ} (hk : 0 ≤ k) :
    0 < p.circleMinModulus k ↔ ∀ z : ℂ, ‖z‖ = k → p.eval z ≠ 0 := by
  refine ⟨fun hpos z hz h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hle := circleMinModulus_le_norm_eval (p := p) hz
    simp [h0] at hle
    linarith
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMinModulus hk p
    exact heq ▸ norm_pos_iff.mpr (hne z hz)

end CircleModuli

/-! ### Conjugate-Reciprocal Reflection Across `|z| = k` -/

section ConjReverseCircle

private lemma forall_coeff_gt_eq_zero_of_degree_le {n : ℕ} {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) : ∀ j > n, p.coeff j = 0 :=
  fun _ hj ↦ coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (Nat.cast_lt.mpr hj))

/-- On the circle `‖z‖ = k` (`0 < k`), the degree-`n` conjugate-reciprocal polynomial of `p`
(`p.degree ≤ n`) satisfies `‖(p.conjReverse n).eval (z / k^2)‖ = ‖p.eval z‖ / k ^ n`. -/
theorem norm_eval_conjReverse_div_sq {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ))
    {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = k) :
    ‖(p.conjReverse n).eval (z / (k : ℂ) ^ 2)‖ = ‖p.eval z‖ / k ^ n := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ hk.ne')
  have hw_ne : z / (k : ℂ) ^ 2 ≠ 0 := div_ne_zero hz_ne (pow_ne_zero 2 hk_ne)
  have hinv : (starRingEnd ℂ (z / (k : ℂ) ^ 2))⁻¹ = z := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [map_div₀, map_pow, Complex.conj_ofReal, div_mul_eq_mul_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hk_ne), mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hz, Complex.ofReal_pow]
  rw [eval_conjReverse_of_ne_zero (forall_coeff_gt_eq_zero_of_degree_le hp) hw_ne, hinv,
    norm_mul, norm_pow, norm_div, hz, Complex.norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hk.le, Complex.norm_conj,
    show k / k ^ 2 = k⁻¹ by field_simp [hk.ne'], inv_pow, inv_mul_eq_div]

/-- Rescaled circle maximum modulus identity for `p.conjReverse n` on `|z| = k` (`0 < k`,
`p.degree ≤ n`). -/
theorem circleMaxModulus_conjReverse_comp_inv_sq {n : ℕ} {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k) :
    ((p.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).circleMaxModulus k =
      p.circleMaxModulus k / k ^ n := by
  have heval : ∀ {z : ℂ}, ‖z‖ = k →
      ‖((p.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).eval z‖ = ‖p.eval z‖ / k ^ n := by
    intro z hz
    rw [eval_comp, eval_mul, eval_C, eval_X, inv_mul_eq_div]
    exact norm_eval_conjReverse_div_sq hp hk hz
  refine le_antisymm ((circleMaxModulus_le_iff hk.le).mpr fun z hz ↦ ?_) ?_
  · rw [heval hz]
    exact div_le_div_of_nonneg_right (norm_eval_le_circleMaxModulus hz) (pow_nonneg hk.le n)
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMaxModulus hk.le p
    rw [← heq, ← heval hz]
    exact norm_eval_le_circleMaxModulus hz

/-- Rescaled circle minimum modulus identity for `p.conjReverse n` on `|z| = k` (`0 < k`,
`p.degree ≤ n`). -/
theorem circleMinModulus_conjReverse_comp_inv_sq {n : ℕ} {p : ℂ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k) :
    ((p.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).circleMinModulus k =
      p.circleMinModulus k / k ^ n := by
  have heval : ∀ {z : ℂ}, ‖z‖ = k →
      ‖((p.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).eval z‖ = ‖p.eval z‖ / k ^ n := by
    intro z hz
    rw [eval_comp, eval_mul, eval_C, eval_X, inv_mul_eq_div]
    exact norm_eval_conjReverse_div_sq hp hk hz
  refine le_antisymm ?_ ((le_circleMinModulus_iff hk.le).mpr fun z hz ↦ ?_)
  · obtain ⟨z, hz, heq⟩ := exists_norm_eq_norm_eval_eq_circleMinModulus hk.le p
    rw [← heq, ← heval hz]
    exact circleMinModulus_le_norm_eval hz
  · rw [heval hz]
    exact div_le_div_of_nonneg_right (circleMinModulus_le_norm_eval hz) (pow_nonneg hk.le n)

/-- Circle maximum modulus of `p.conjReverse n` at radius `k⁻¹` (`0 < k`, `p.degree ≤ n`). -/
theorem circleMaxModulus_conjReverse_inv {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ))
    {k : ℝ} (hk : 0 < k) :
    (p.conjReverse n).circleMaxModulus k⁻¹ = p.circleMaxModulus k / k ^ n := by
  have hrad : ‖(((k : ℂ) ^ 2)⁻¹)‖ * k = k⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    field_simp [hk.ne']
  rw [← hrad, ← circleMaxModulus_comp_C_mul_X hk.le, circleMaxModulus_conjReverse_comp_inv_sq hp hk]

/-- Circle minimum modulus of `p.conjReverse n` at radius `k⁻¹` (`0 < k`, `p.degree ≤ n`). -/
theorem circleMinModulus_conjReverse_inv {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ))
    {k : ℝ} (hk : 0 < k) :
    (p.conjReverse n).circleMinModulus k⁻¹ = p.circleMinModulus k / k ^ n := by
  have hrad : ‖(((k : ℂ) ^ 2)⁻¹)‖ * k = k⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    field_simp [hk.ne']
  rw [← hrad, ← circleMinModulus_comp_C_mul_X hk.le, circleMinModulus_conjReverse_comp_inv_sq hp hk]

end ConjReverseCircle

/-! ### Closed-Disk Extrema, Boundary Multiplicity, and Exterior Ratio Domination -/

section DiskAndExteriorDomination

/-- **Maximum modulus principle on the closed disk `‖z‖ ≤ k`**: `‖p.eval z‖ ≤ p.circleMaxModulus k`
whenever `‖z‖ ≤ k`. -/
theorem norm_eval_le_circleMaxModulus_of_norm_le {p : ℂ[X]} {k : ℝ} {z : ℂ} (hz : ‖z‖ ≤ k) :
    ‖p.eval z‖ ≤ p.circleMaxModulus k := by
  have hk : 0 ≤ k := (norm_nonneg z).trans hz
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · have hz0 : z = 0 := norm_le_zero_iff.mp hz
    simp [hz0]
  · have hcl : z ∈ closure (Metric.ball (0 : ℂ) k) := by
      rw [closure_ball (0 : ℂ) hk_pos.ne']
      exact mem_closedBall_zero_iff.mpr hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      p.differentiable.diffContOnCl (fun w hw ↦ ?_) hcl
    rw [frontier_ball (0 : ℂ) hk_pos.ne'] at hw
    exact norm_eval_le_circleMaxModulus (mem_sphere_zero_iff_norm.mp hw)

/-- For `0 ≤ k`, the supremum of `|p(z)|` over `Metric.closedBall (0 : ℂ) k` equals
`p.circleMaxModulus k`. -/
theorem sSup_norm_eval_closedBall_eq_circleMaxModulus {k : ℝ} (hk : 0 ≤ k) (p : ℂ[X]) :
    sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.closedBall 0 k) = p.circleMaxModulus k := by
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by simp [hk]⟩) ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact norm_eval_le_circleMaxModulus_of_norm_le (mem_closedBall_zero_iff.mp hz)
  · rw [circleMaxModulus_def]
    exact csSup_le_csSup ((isCompact_closedBall (0 : ℂ) k).image p.continuous.norm).bddAbove
      ((sphere_zero_nonempty hk).image _) (Set.image_mono Metric.sphere_subset_closedBall)

/-- **Minimum modulus principle on the closed disk `‖z‖ ≤ k`**: if `p` has no zeros in the closed
disk `‖w‖ ≤ k`, then `p.circleMinModulus k ≤ ‖p.eval z‖` for every `z` with `‖z‖ ≤ k`. -/
theorem circleMinModulus_le_norm_eval_of_norm_le {p : ℂ[X]} {k : ℝ}
    (hzero : ∀ w : ℂ, ‖w‖ ≤ k → p.eval w ≠ 0) {z : ℂ} (hz : ‖z‖ ≤ k) :
    p.circleMinModulus k ≤ ‖p.eval z‖ := by
  have hk : 0 ≤ k := (norm_nonneg z).trans hz
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · have hz0 : z = 0 := norm_le_zero_iff.mp hz
    simp [hz0]
  · have hmin_pos : 0 < p.circleMinModulus k :=
      (circleMinModulus_pos_iff hk_pos.le).mpr fun w hw ↦ hzero w hw.le
    have hpz_pos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr (hzero z hz)
    have hdiff : DiffContOnCl ℂ (fun w : ℂ ↦ (p.eval w)⁻¹) (Metric.ball 0 k) :=
      ⟨p.differentiable.differentiableOn.inv fun w hw ↦
          hzero w (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hw)),
        by
          rw [closure_ball (0 : ℂ) hk_pos.ne']
          exact p.continuous.continuousOn.inv₀ fun w hw ↦
            hzero w (mem_closedBall_zero_iff.mp hw)⟩
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) k) := by
      rw [closure_ball (0 : ℂ) hk_pos.ne']
      exact mem_closedBall_zero_iff.mpr hz
    have hinv_le : ‖(p.eval z)⁻¹‖ ≤ (p.circleMinModulus k)⁻¹ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff
        (fun w hw ↦ ?_) hcl
      rw [frontier_ball (0 : ℂ) hk_pos.ne'] at hw
      rw [norm_inv]
      exact inv_anti₀ hmin_pos (circleMinModulus_le_norm_eval (mem_sphere_zero_iff_norm.mp hw))
    rw [norm_inv] at hinv_le
    exact (inv_le_inv₀ hpz_pos hmin_pos).mp hinv_le

private lemma tendsto_le_along_circleArc {z₀ : ℂ} {Φ Ψ : ℂ → ℝ} (hΦ : Continuous Φ)
    (hΨ : Continuous Ψ)
    (havoid : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ Φ (z₀ * Complex.exp ((t : ℂ) * Complex.I)) ≤
      Ψ (z₀ * Complex.exp ((t : ℂ) * Complex.I))}.Finite) :
    Φ z₀ ≤ Ψ z₀ := by
  let γ : ℝ → ℂ := fun t ↦ z₀ * Complex.exp ((t : ℂ) * Complex.I)
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hcont : Continuous (fun t : ℝ ↦ Φ (γ t) - Ψ (γ t)) := by
    have hγ_cont : Continuous γ := by fun_prop
    exact (hΦ.comp hγ_cont).sub (hΨ.comp hγ_cont)
  suffices ∀ ε > (0 : ℝ), Φ (γ 0) - Ψ (γ 0) ≤ 0 + ε by
    have h0 := le_of_forall_pos_le_add this
    rw [hγ0] at h0
    linarith
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp (hcont.tendsto 0) ε hε
  have hr_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨t, ht_Ioo, ht_ok⟩ := ((Set.Ioo_infinite hr_pos).sdiff havoid).nonempty
  have ht_sub : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht_Ioo.1, ht_Ioo.2.trans_le ((min_le_right _ _).trans (by norm_num))⟩
  have hle_t : Φ (γ t) ≤ Ψ (γ t) := by
    by_contra hnot
    exact ht_ok ⟨ht_sub, hnot⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
    exact ht_Ioo.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
  have hclose := hδ_lt hdist
  rw [Real.dist_eq] at hclose
  linarith [abs_lt.mp hclose]

/-- **Boundary root-multiplicity domination**: if `0 < k`, `‖z₀‖ = k`, `p ≠ 0`, and
`‖p.eval z‖ ≤ ‖f.eval z‖` on the circle `‖z‖ = k`, then
`f.rootMultiplicity z₀ ≤ p.rootMultiplicity z₀`. -/
theorem rootMultiplicity_le_of_norm_eval_le_sphere {p f : ℂ[X]} {k : ℝ} (hk : 0 < k)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = k) (hp : p ≠ 0)
    (hle : ∀ z : ℂ, ‖z‖ = k → ‖p.eval z‖ ≤ ‖f.eval z‖) :
    f.rootMultiplicity z₀ ≤ p.rootMultiplicity z₀ := by
  by_contra! hlt
  let b := p.rootMultiplicity z₀
  obtain ⟨q, hpq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z₀
  have hqz₀ : q.eval z₀ ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
  have hdvd_f : (X - C z₀) ^ (b + 1) ∣ f :=
    (pow_dvd_pow (X - C z₀) (Nat.succ_le_of_lt hlt)).trans (pow_rootMultiplicity_dvd f z₀)
  obtain ⟨g, hfg⟩ := hdvd_f
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ hk.ne')
  have hle_arc : ‖q.eval z₀‖ ≤ ‖z₀ - z₀‖ * ‖g.eval z₀‖ := by
    refine tendsto_le_along_circleArc (Φ := fun z ↦ ‖q.eval z‖)
      (Ψ := fun z ↦ ‖z - z₀‖ * ‖g.eval z‖) q.continuous.norm (by fun_prop) ?_
    refine Set.Finite.subset (Set.finite_empty) fun t ⟨ht, hnot⟩ ↦ ?_
    apply hnot
    let z := z₀ * Complex.exp ((t : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = k := by simp [z, hz₀, Complex.norm_exp_ofReal_mul_I]
    have hz_ne : z ≠ z₀ := fun heq ↦ by
      have h0 : z = z₀ * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simpa using heq
      have h1 : (0 : ℝ) < t ∧ t < 1 := ht
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hz₀_ne h0)
      have him : t = 0 + (m : ℝ) * (2 * π) := by
        simpa [Complex.ext_iff, mul_assoc] using congrArg Complex.im hm
      rcases eq_or_ne m 0 with rfl | hm_ne
      · simp at him; linarith
      · rcases lt_or_gt_of_ne hm_ne with hmlt | hmgt
        · nlinarith [(by exact_mod_cast Int.le_sub_one_of_lt hmlt : (m : ℝ) ≤ -1), Real.two_le_pi]
        · nlinarith [(by exact_mod_cast hmgt : (1 : ℝ) ≤ m), Real.two_le_pi]
    have hpos : 0 < ‖z - z₀‖ ^ b := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)) b
    have hmain := hle z hz_norm
    rw [hpq, hfg, eval_mul, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C,
      norm_mul, norm_mul, norm_pow, norm_pow, pow_succ, mul_assoc] at hmain
    exact le_of_mul_le_mul_left hmain hpos
  rw [sub_self, norm_zero, zero_mul] at hle_arc
  exact hqz₀ (norm_le_zero_iff.mp hle_arc)

/-- **Peripheral root extraction under circle domination**: if `f.degree = n`, `p.degree ≤ n`,
`0 < k`, all roots of `f` lie in `{‖z‖ ≤ k}`, and `‖p.eval z‖ ≤ ‖f.eval z‖` on `‖z‖ = k`, then
either `p = C c * f` with `‖c‖ ≤ 1`, or factoring out the peripheral roots of `f` on `‖z‖ = k`
yields `f = f₁ * f₂` and `p = p₁ * f₁` with `f₁.degree = m < n`, `f₂.degree = n - m`,
`p₁.degree ≤ n - m`, all roots of `f₁` on `‖z‖ = k`, all roots of `f₂` in `{‖z‖ < k}`, and
`‖p₁.eval z‖ ≤ ‖f₂.eval z‖` on `‖z‖ = k`. -/
theorem exists_eq_C_mul_or_factor_sphere_lt {n : ℕ} {f p : ℂ[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) (hp_deg : p.degree ≤ (n : WithBot ℕ)) {k : ℝ}
    (hk : 0 < k) (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ k)
    (hle : ∀ z : ℂ, ‖z‖ = k → ‖p.eval z‖ ≤ ‖f.eval z‖) :
    (∃ c : ℂ, ‖c‖ ≤ 1 ∧ p = C c * f) ∨
      ∃ (m : ℕ) (f₁ f₂ p₁ : ℂ[X]),
        m < n ∧ f = f₁ * f₂ ∧ p = p₁ * f₁ ∧
        f₁.degree = (m : WithBot ℕ) ∧
        f₂.degree = ((n - m : ℕ) : WithBot ℕ) ∧
        p₁.degree ≤ ((n - m : ℕ) : WithBot ℕ) ∧
        (∀ z : ℂ, f₁.eval z = 0 → ‖z‖ = k) ∧
        (∀ z : ℂ, f₂.eval z = 0 → ‖z‖ < k) ∧
        (∀ z : ℂ, ‖z‖ = k → ‖p₁.eval z‖ ≤ ‖f₂.eval z‖) := by
  classical
  by_cases hp0 : p = 0
  · exact Or.inl ⟨0, by simp, by simp [hp0]⟩
  have hf0 : f ≠ 0 := degree_ne_bot.mp (hf_deg ▸ WithBot.coe_ne_bot)
  have hf_nat : f.natDegree = n := natDegree_eq_of_degree_eq_some hf_deg
  have hcard_f : Multiset.card f.roots = n := IsAlgClosed.card_roots_eq_natDegree.trans hf_nat
  let s₁ : Multiset ℂ := f.roots.filter fun α ↦ ‖α‖ = k
  let s₂ : Multiset ℂ := f.roots.filter fun α ↦ ¬‖α‖ = k
  have hs_add : s₁ + s₂ = f.roots := Multiset.filter_add_not _ f.roots
  let m : ℕ := Multiset.card s₁
  have hm_le : m ≤ n := by
    have hcard_sum : Multiset.card s₁ + Multiset.card s₂ = n := by
      rw [← Multiset.card_add, hs_add, hcard_f]
    omega
  have hcard_s₂ : Multiset.card s₂ = n - m := by
    have hcard_sum : m + Multiset.card s₂ = n := by
      dsimp only [m]; rw [← Multiset.card_add, hs_add, hcard_f]
    omega
  let f₁ : ℂ[X] := (s₁.map fun α ↦ X - C α).prod
  let f₂ : ℂ[X] := C f.leadingCoeff * (s₂.map fun α ↦ X - C α).prod
  have hf₁_monic : f₁.Monic := monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hf₁_ne : f₁ ≠ 0 := hf₁_monic.ne_zero
  have hf₁_deg : f₁.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hf₁_ne, natDegree_multiset_prod_X_sub_C_eq_card]
  have hf₂_deg : f₂.degree = ((n - m : ℕ) : WithBot ℕ) := by
    have hmon₂ : ((s₂.map fun α ↦ X - C α).prod).Monic :=
      monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    rw [degree_C_mul (leadingCoeff_ne_zero.mpr hf0), degree_eq_natDegree hmon₂.ne_zero,
      natDegree_multiset_prod_X_sub_C_eq_card, hcard_s₂]
  have hf_eq : f = f₁ * f₂ := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, ← hs_add, Multiset.map_add,
      Multiset.prod_add]
    dsimp only [f₁, f₂]
    ring
  have hs₁_le_p : s₁ ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z₀
    dsimp only [s₁]
    rw [Multiset.count_filter]
    split_ifs with hz₀
    · rw [count_roots, count_roots]
      exact rootMultiplicity_le_of_norm_eval_le_sphere hk hz₀ hp0 hle
    · exact Nat.zero_le _
  obtain ⟨t, hpt_eq⟩ := Multiset.le_iff_exists_add.mp hs₁_le_p
  let p₁ : ℂ[X] := C p.leadingCoeff * (t.map fun α ↦ X - C α).prod
  have hp_eq : p = p₁ * f₁ := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, hpt_eq, Multiset.map_add,
      Multiset.prod_add]
    dsimp only [p₁, f₁]
    ring
  have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ hp0 (by simp [hp_eq, h0])
  have hp₁_deg : p₁.degree ≤ ((n - m : ℕ) : WithBot ℕ) := by
    have hp_nat : p.natDegree ≤ n := natDegree_le_of_degree_le hp_deg
    rw [hp_eq, natDegree_mul hp₁_ne hf₁_ne, natDegree_eq_of_degree_eq_some hf₁_deg] at hp_nat
    rw [degree_eq_natDegree hp₁_ne]
    exact Nat.cast_le.mpr (by omega)
  rcases eq_or_lt_of_le hm_le with rfl | hm_lt
  · left
    have hs₂_empty : s₂ = 0 := Multiset.card_eq_zero.mp (by simpa using hcard_s₂)
    have hf₂_eq : f₂ = C f.leadingCoeff := by simp [f₂, hs₂_empty]
    have hp₁_C : p₁ = C (p₁.coeff 0) := eq_C_of_degree_le_zero (by simpa using hp₁_deg)
    let c : ℂ := p₁.coeff 0 / f.leadingCoeff
    have hcf : p = C c * f := by
      rw [hp_eq, hp₁_C, hf_eq, hf₂_eq, mul_comm f₁, ← mul_assoc, ← C_mul,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hf0)]
    have hc_le : ‖c‖ ≤ 1 := by
      have hf_max_pos : 0 < f.circleMaxModulus k := circleMaxModulus_pos_of_ne_zero hf0 hk
      have hmax_le : (C c * f).circleMaxModulus k ≤ 1 * f.circleMaxModulus k := by
        rw [one_mul, ← hcf]
        exact (circleMaxModulus_le_iff hk.le).mpr fun z hz ↦
          (hle z hz).trans (norm_eval_le_circleMaxModulus hz)
      rw [circleMaxModulus_C_mul] at hmax_le
      exact le_of_mul_le_mul_right hmax_le hf_max_pos
    exact ⟨c, hc_le, hcf⟩
  · right
    refine ⟨m, f₁, f₂, p₁, hm_lt, hf_eq, hp_eq, hf₁_deg, hf₂_deg, hp₁_deg, ?_, ?_, ?_⟩
    · intro z hz
      have hmem : z ∈ s₁ := by
        simpa [f₁, eval_multiset_prod, sub_eq_zero] using hz
      exact (Multiset.mem_filter.mp hmem).2
    · intro z hz
      have hz' : z ∈ s₂ := by
        have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
        simpa [f₂, hlc, eval_multiset_prod, sub_eq_zero] using hz
      obtain ⟨hmem_f, hne_k⟩ := Multiset.mem_filter.mp hz'
      exact lt_of_le_of_ne (hf_roots z ((mem_roots hf0).mp hmem_f)) hne_k
    · intro z hz
      have hopen : ∀ w : ℂ, ‖w‖ = k → f₁.eval w ≠ 0 → ‖p₁.eval w‖ ≤ ‖f₂.eval w‖ := by
        intro w hw hfw
        have hpos : 0 < ‖f₁.eval w‖ := norm_pos_iff.mpr hfw
        have hp_w : ‖p.eval w‖ = ‖f₁.eval w‖ * ‖p₁.eval w‖ := by
          rw [hp_eq, eval_mul, norm_mul, mul_comm]
        have hf_w : ‖f.eval w‖ = ‖f₁.eval w‖ * ‖f₂.eval w‖ := by
          rw [hf_eq, eval_mul, norm_mul]
        have hmain := hle w hw
        rw [hp_w, hf_w] at hmain
        exact le_of_mul_le_mul_left hmain hpos
      refine tendsto_le_along_circleArc p₁.continuous.norm f₂.continuous.norm ?_
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ hk.ne')
      let γ : ℝ → ℂ := fun t ↦ z * Complex.exp ((t : ℂ) * Complex.I)
      have hfin_roots : {t ∈ Set.Ioo (0 : ℝ) 1 | f₁.eval (γ t) = 0}.Finite := by
        refine Set.Finite.of_finite_image (f := γ) (f₁.roots.finite_toSet.subset ?_) ?_
        · rintro _ ⟨t, ⟨_, hft⟩, rfl⟩
          exact (mem_roots hf₁_ne).mpr hft
        · exact (circleArc_injOn_Ioo hz_ne).mono fun _ ht ↦ ht.1
      refine hfin_roots.subset fun t ⟨ht, hnot⟩ ↦ ⟨ht, ?_⟩
      by_contra hfw
      exact hnot (hopen (γ t) (by simp [γ, hz, Complex.norm_exp_ofReal_mul_I]) hfw)

private lemma coeff_comp_C_mul_X (p : ℂ[X]) (c : ℂ) (j : ℕ) :
    (p.comp (C c * X)).coeff j = c ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr => simp [add_comp, hq, hr, mul_add]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hjm
    · subst hjm; ring
    · simp

private lemma degree_C_mul_le_self (c : ℂ) (q : ℂ[X]) : (C c * q).degree ≤ q.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degree_C_mul hc]

/-- **Exterior polynomial ratio and leading-coefficient domination**: if `f.degree = d`,
`p.degree ≤ d`, `0 < k`, all roots of `f` satisfy `‖z‖ < k`, and `‖p.eval z‖ ≤ M * ‖f.eval z‖` on
`‖z‖ = k`, then `‖p.eval z‖ ≤ M * ‖f.eval z‖` for every `z` with `k ≤ ‖z‖`, and
`‖p.coeff d‖ ≤ M * ‖f.coeff d‖`. -/
theorem norm_eval_le_mul_of_norm_ge_and_coeff {d : ℕ} {f p : ℂ[X]}
    (hf_deg : f.degree = (d : WithBot ℕ)) (hp_deg : p.degree ≤ (d : WithBot ℕ)) {k : ℝ}
    (hk : 0 < k) (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ < k) {M : ℝ}
    (hle : ∀ z : ℂ, ‖z‖ = k → ‖p.eval z‖ ≤ M * ‖f.eval z‖) :
    (∀ z : ℂ, k ≤ ‖z‖ → ‖p.eval z‖ ≤ M * ‖f.eval z‖) ∧ ‖p.coeff d‖ ≤ M * ‖f.coeff d‖ := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hf0 : f ≠ 0 := degree_ne_bot.mp (hf_deg ▸ WithBot.coe_ne_bot)
  have hf_nat : f.natDegree = d := natDegree_eq_of_degree_eq_some hf_deg
  have hfd_ne : f.coeff d ≠ 0 := by rw [← hf_nat]; exact leadingCoeff_ne_zero.mpr hf0
  let pk : ℂ[X] := p.comp (C (k : ℂ) * X)
  let fk : ℂ[X] := f.comp (C (k : ℂ) * X)
  have hpk_deg : ∀ j > d, pk.coeff j = 0 := fun j hj ↦ by
    rw [coeff_comp_C_mul_X, forall_coeff_gt_eq_zero_of_degree_le hp_deg j hj, mul_zero]
  have hfk_deg : ∀ j > d, fk.coeff j = 0 := fun j hj ↦ by
    rw [coeff_comp_C_mul_X, forall_coeff_gt_eq_zero_of_degree_le hf_deg.le j hj, mul_zero]
  let P : ℂ[X] := pk.conjReverse d
  let F : ℂ[X] := fk.conjReverse d
  have hF_nzero : ∀ w : ℂ, ‖w‖ ≤ 1 → F.eval w ≠ 0 := by
    intro w hw h0
    by_cases hw0 : w = 0
    · rw [hw0, ← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le d),
        Nat.sub_zero, coeff_comp_C_mul_X, map_eq_zero] at h0
      exact mul_ne_zero (pow_ne_zero d hk_ne) hfd_ne h0
    · have hfk0 := (eval_conjReverse_eq_zero_iff hfk_deg hw0).mp h0
      simp only [fk, eval_comp, eval_mul, eval_C, eval_X] at hfk0
      have hlt := hf_roots _ hfk0
      have hge : k ≤ ‖(k : ℂ) * (starRingEnd ℂ w)⁻¹‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, norm_inv, Complex.norm_conj]
        exact le_mul_of_one_le_right hk.le (one_le_inv₀ (norm_pos_iff.mpr hw0) |>.mpr hw)
      linarith
  have hdisk : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ M * ‖F.eval w‖ := by
    intro w hw
    have hFw_pos : 0 < ‖F.eval w‖ := norm_pos_iff.mpr (hF_nzero w hw)
    rw [← div_le_iff₀ hFw_pos, ← norm_div]
    have hdiff : DiffContOnCl ℂ (fun ζ : ℂ ↦ P.eval ζ / F.eval ζ) (Metric.ball 0 1) :=
      ⟨P.differentiable.differentiableOn.div F.differentiable.differentiableOn fun ζ hζ ↦
          hF_nzero ζ (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hζ)),
        by
          rw [closure_ball (0 : ℂ) one_ne_zero]
          exact P.continuous.continuousOn.div F.continuous.continuousOn fun ζ hζ ↦
            hF_nzero ζ (mem_closedBall_zero_iff.mp hζ)⟩
    have hcl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.mpr hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff
      (fun ζ hζ ↦ ?_) hcl
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hFζ_pos : 0 < ‖F.eval ζ‖ := norm_pos_iff.mpr (hF_nzero ζ hζ1.le)
    rw [norm_div, div_le_iff₀ hFζ_pos, norm_eval_conjReverse_of_norm_eq_one hpk_deg hζ1,
      norm_eval_conjReverse_of_norm_eq_one hfk_deg hζ1]
    simpa [pk, fk] using hle ((k : ℂ) * ζ) (by simp [abs_of_pos hk, hζ1])
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hz_pos : 0 < ‖z‖ := hk.trans_le hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    let w : ℂ := (k : ℂ) * (starRingEnd ℂ z)⁻¹
    have hw_ne : w ≠ 0 := mul_ne_zero hk_ne (inv_ne_zero
      (norm_ne_zero_iff.mp (by rw [Complex.norm_conj]; exact hz_pos.ne')))
    have hw_le : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, norm_inv, Complex.norm_conj,
        ← div_eq_mul_inv]
      exact (div_le_one hz_pos).mpr hz
    have hw_inv : (starRingEnd ℂ w)⁻¹ = z / (k : ℂ) := by
      dsimp only [w]
      rw [map_mul, Complex.conj_ofReal, map_inv₀, Complex.conj_conj, mul_inv_rev, inv_inv,
        div_eq_mul_inv]
    have hP_eval : ‖P.eval w‖ = ‖w‖ ^ d * ‖p.eval z‖ := by
      rw [eval_conjReverse_of_ne_zero hpk_deg hw_ne, hw_inv, norm_mul, norm_pow, Complex.norm_conj]
      simp [pk, mul_div_cancel₀ _ hk_ne]
    have hF_eval : ‖F.eval w‖ = ‖w‖ ^ d * ‖f.eval z‖ := by
      rw [eval_conjReverse_of_ne_zero hfk_deg hw_ne, hw_inv, norm_mul, norm_pow, Complex.norm_conj]
      simp [fk, mul_div_cancel₀ _ hk_ne]
    have hmain := hdisk w hw_le
    rw [hP_eval, hF_eval, ← mul_assoc, mul_comm M, mul_assoc] at hmain
    exact le_of_mul_le_mul_left hmain (pow_pos (norm_pos_iff.mpr hw_ne) d)
  · have h0 := hdisk 0 (by simp)
    have hP0 : ‖P.eval 0‖ = k ^ d * ‖p.coeff d‖ := by
      dsimp only [P, pk]
      rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le d), Nat.sub_zero,
        coeff_comp_C_mul_X, map_mul, map_pow, Complex.conj_ofReal, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hk.le, Complex.norm_conj]
    have hF0 : ‖F.eval 0‖ = k ^ d * ‖f.coeff d‖ := by
      dsimp only [F, fk]
      rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le d), Nat.sub_zero,
        coeff_comp_C_mul_X, map_mul, map_pow, Complex.conj_ofReal, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hk.le, Complex.norm_conj]
    rw [hP0, hF0, ← mul_assoc, mul_comm M, mul_assoc] at h0
    exact le_of_mul_le_mul_left h0 (pow_pos hk d)

/-- **Rouché-type degree and root localization for `p - C μ * f`**: if `f.degree = d`,
`p.degree ≤ d`, `0 < k`, all roots of `f` satisfy `‖z‖ < k`, and `‖p.eval z‖ ≤ ‖f.eval z‖` on
`‖z‖ = k`, then for every `μ : ℂ` with `1 < ‖μ‖`, `(p - C μ * f).degree = d` and all roots of
`p - C μ * f` satisfy `‖z‖ < k`. -/
theorem degree_sub_C_mul_and_norm_lt_of_one_lt_norm {d : ℕ} {f p : ℂ[X]}
    (hf_deg : f.degree = (d : WithBot ℕ)) (hp_deg : p.degree ≤ (d : WithBot ℕ)) {k : ℝ}
    (hk : 0 < k) (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ < k)
    (hle : ∀ z : ℂ, ‖z‖ = k → ‖p.eval z‖ ≤ ‖f.eval z‖) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    (p - C μ * f).degree = (d : WithBot ℕ) ∧
      ∀ z : ℂ, (p - C μ * f).eval z = 0 → ‖z‖ < k := by
  obtain ⟨hext, hcoeff⟩ := norm_eval_le_mul_of_norm_ge_and_coeff hf_deg hp_deg hk hf_roots
    (M := 1) (by simpa using hle)
  rw [one_mul] at hcoeff
  have hf0 : f ≠ 0 := degree_ne_bot.mp (hf_deg ▸ WithBot.coe_ne_bot)
  have hf_nat : f.natDegree = d := natDegree_eq_of_degree_eq_some hf_deg
  have hfd_pos : 0 < ‖f.coeff d‖ := by
    rw [← hf_nat]
    exact norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf0)
  refine ⟨le_antisymm ?_ ?_, fun z hz ↦ ?_⟩
  · exact (degree_sub_le p (C μ * f)).trans
      (max_le hp_deg ((degree_C_mul_le_self μ f).trans_eq hf_deg))
  · refine le_degree_of_ne_zero ?_
    rw [coeff_sub, coeff_C_mul, sub_ne_zero]
    intro heq
    have hlt : ‖p.coeff d‖ < ‖μ * f.coeff d‖ := by
      rw [norm_mul]
      exact hcoeff.trans_lt (lt_mul_of_one_lt_left hfd_pos hμ)
    exact hlt.ne (congrArg norm heq)
  · by_contra! hge
    have hpz : p.eval z = μ * f.eval z := sub_eq_zero.mp (by simpa using hz)
    have hfz_pos : 0 < ‖f.eval z‖ := norm_pos_iff.mpr fun h0 ↦ (hf_roots z h0).not_ge hge
    have hle_z := hext z hge
    rw [one_mul, hpz, norm_mul] at hle_z
    linarith [lt_mul_of_one_lt_left hfz_pos hμ]

end DiskAndExteriorDomination

/-! ### Aziz–Zargar Radial Growth Inequalities -/

section AzizZargar

private lemma aziz_zargar_factor_sq_sub {k r R : ℝ} {α z : ℂ} (hz : ‖z‖ = 1) :
    (r + k) ^ 2 * ‖(R : ℂ) * z - α‖ ^ 2 - (R + k) ^ 2 * ‖(r : ℂ) * z - α‖ ^ 2 =
      2 * (R - r) * (R * r - k ^ 2) * ((starRingEnd ℂ z * α).re + k) +
        (R - r) * (R + r + 2 * k) * (k ^ 2 - ‖starRingEnd ℂ z * α‖ ^ 2) := by
  let w : ℂ := starRingEnd ℂ z * α
  have hnorm_sub : ∀ t : ℝ, ‖(t : ℂ) * z - α‖ ^ 2 = t ^ 2 - 2 * t * w.re + ‖w‖ ^ 2 := fun t ↦ by
    have hmul : ‖(t : ℂ) * z - α‖ = ‖(t : ℂ) - w‖ := by
      rw [← one_mul ‖(t : ℂ) * z - α‖, ← hz, ← Complex.norm_conj z, ← norm_mul, mul_sub]
      have hzz : starRingEnd ℂ z * ((t : ℂ) * z) = (t : ℂ) := by
        calc
          starRingEnd ℂ z * ((t : ℂ) * z) = (t : ℂ) * (z * starRingEnd ℂ z) := by ring
          _ = (t : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one,
              mul_one]
      rw [hzz]
    rw [hmul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hnorm_sub R, hnorm_sub r]
  ring

private lemma aziz_zargar_factor_le {k r R : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hkRr : k ^ 2 ≤ R * r) (hrk : 0 < r + k) {α z : ℂ} (hα : ‖α‖ ≤ k) (hz : ‖z‖ = 1) :
    ((R + k) / (r + k)) * ‖(r : ℂ) * z - α‖ ≤ ‖(R : ℂ) * z - α‖ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hrk, mul_comm ‖(R : ℂ) * z - α‖]
  have hRk_nn : 0 ≤ R + k := add_nonneg (hr.trans hrR) hk
  rw [← sq_le_sq₀ (mul_nonneg hRk_nn (norm_nonneg _)) (mul_nonneg hrk.le (norm_nonneg _)),
    mul_pow, mul_pow, ← sub_nonneg, aziz_zargar_factor_sq_sub hz]
  let w : ℂ := starRingEnd ℂ z * α
  have hw_le : ‖w‖ ≤ k := by simpa [w, hz] using hα
  have hre : 0 ≤ w.re + k := by
    have habs : |w.re| ≤ k := (Complex.abs_re_le_norm w).trans hw_le
    linarith [abs_le.mp habs]
  have hsq : 0 ≤ k ^ 2 - ‖w‖ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hw_le 2)
  exact add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hrR))
      (sub_nonneg.mpr hkRr)) hre)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hrR)
      (add_nonneg (add_nonneg (hr.trans hrR) hr) (mul_nonneg (by norm_num) hk))) hsq)

private lemma aziz_zargar_multiset_prod_le {k r R : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hkRr : k ^ 2 ≤ R * r) (hrk : 0 < r + k) {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≤ k) →
      ((R + k) / (r + k)) ^ Multiset.card s * (s.map fun α ↦ ‖(r : ℂ) * z - α‖).prod ≤
        (s.map fun α ↦ ‖(R : ℂ) * z - α‖).prod := by
  have hratio_nn : 0 ≤ (R + k) / (r + k) := div_nonneg (add_nonneg (hr.trans hrR) hk) hrk.le
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    calc
      (R + k) / (r + k) * ((R + k) / (r + k)) ^ s.card *
          (‖(r : ℂ) * z - α‖ * (Multiset.map (fun α ↦ ‖(r : ℂ) * z - α‖) s).prod)
        = (((R + k) / (r + k)) * ‖(r : ℂ) * z - α‖) *
            (((R + k) / (r + k)) ^ s.card * (Multiset.map (fun α ↦ ‖(r : ℂ) * z - α‖) s).prod) := by
          ring
      _ ≤ ‖(R : ℂ) * z - α‖ * (Multiset.map (fun α ↦ ‖(R : ℂ) * z - α‖) s).prod :=
        mul_le_mul
          (aziz_zargar_factor_le hk hr hrR hkRr hrk (hs α (Multiset.mem_cons_self α s)) hz)
          (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
          (mul_nonneg (pow_nonneg hratio_nn _)
            (Multiset.prod_nonneg fun _ hx ↦ by
              obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _))
          (norm_nonneg _)

/-- **Aziz–Zargar radial growth inequality**: if `p.degree = n`, `0 ≤ k`, `0 ≤ r ≤ R`,
`k ^ 2 ≤ R * r`, `0 < r + k`, and every root `w` of `p` satisfies `‖w‖ ≤ k`, then for every `z`
with `‖z‖ = 1`, `((R + k) / (r + k)) ^ n * ‖p.eval (r * z)‖ ≤ ‖p.eval (R * z)‖`. -/
theorem pow_div_mul_norm_eval_le_norm_eval {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.degree = (n : WithBot ℕ)) {k r R : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hkRr : k ^ 2 ≤ R * r) (hrk : 0 < r + k) (hroots : ∀ w : ℂ, p.eval w = 0 → ‖w‖ ≤ k)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ((R + k) / (r + k)) ^ n * ‖p.eval ((r : ℂ) * z)‖ ≤ ‖p.eval ((R : ℂ) * z)‖ := by
  have hp0 : p ≠ 0 := degree_ne_bot.mp (hp_deg ▸ WithBot.coe_ne_bot)
  have hcard : Multiset.card p.roots = n :=
    IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_eq_of_degree_eq_some hp_deg)
  have hnorm_eval : ∀ w : ℂ, ‖p.eval w‖ =
      ‖p.leadingCoeff‖ * (p.roots.map fun α ↦ ‖w - α‖).prod := fun w ↦ by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [eval_multiset_prod, Multiset.map_map, Multiset.norm_prod]
  rw [hnorm_eval, hnorm_eval, ← mul_assoc, mul_comm (((R + k) / (r + k)) ^ n), mul_assoc, ← hcard]
  exact mul_le_mul_of_nonneg_left
    (aziz_zargar_multiset_prod_le hk hr hrR hkRr hrk hz p.roots
      fun α hα ↦ hroots α ((mem_roots hp0).mp hα))
    (norm_nonneg p.leadingCoeff)

/-- **Strict Aziz–Zargar radial growth inequality on the unit circle**: if `p.degree = n`,
`0 < k ≤ r < R`, all roots of `p` satisfy `‖w‖ ≤ k`, and `p` has at least one root strictly inside
`{‖w₀‖ < k}`, then `((R + k) / (k + r)) ^ n * ‖p.eval (r * z)‖ < ‖p.eval (R * z)‖` for every `z`
with `‖z‖ = 1`. -/
theorem pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.degree = (n : WithBot ℕ)) {k r R : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R)
    (hroots : ∀ w : ℂ, p.eval w = 0 → ‖w‖ ≤ k) (hex : ∃ w₀ : ℂ, p.eval w₀ = 0 ∧ ‖w₀‖ < k)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ((R + k) / (k + r)) ^ n * ‖p.eval ((r : ℂ) * z)‖ < ‖p.eval ((R : ℂ) * z)‖ := by
  have hp0 : p ≠ 0 := degree_ne_bot.mp (hp_deg ▸ WithBot.coe_ne_bot)
  have hr_nn : 0 ≤ r := hk.le.trans hkr
  have hR_pos : 0 < R := (hk.trans_le hkr).trans hrR
  have hkRr : k ^ 2 ≤ R * r := by
    calc
      k ^ 2 = k * k := sq k
      _ ≤ R * r := mul_le_mul (hkr.trans hrR.le) hkr hk.le hR_pos.le
  have hrk : 0 < r + k := add_pos_of_nonneg_of_pos hr_nn hk
  by_cases hpz : p.eval ((r : ℂ) * z) = 0
  · rw [hpz, norm_zero, mul_zero]
    refine norm_pos_iff.mpr fun hRz ↦ ?_
    have hle := hroots ((R : ℂ) * z) hRz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hz, mul_one] at hle
    linarith
  · obtain ⟨w₀, hw₀_root, hw₀_lt⟩ := hex
    have hw₀_mem : w₀ ∈ p.roots := (mem_roots hp0).mpr hw₀_root
    have hcard : Multiset.card p.roots = n :=
      IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_eq_of_degree_eq_some hp_deg)
    have hnorm_eval : ∀ w : ℂ, ‖p.eval w‖ =
        ‖p.leadingCoeff‖ * (p.roots.map fun α ↦ ‖w - α‖).prod := fun w ↦ by
      conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
      simp [eval_multiset_prod, Multiset.map_map, Multiset.norm_prod]
    have hstrict_w₀ : ((R + k) / (r + k)) * ‖(r : ℂ) * z - w₀‖ < ‖(R : ℂ) * z - w₀‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hrk, mul_comm ‖(R : ℂ) * z - w₀‖]
      rw [← sq_lt_sq₀ (mul_nonneg (add_nonneg hR_pos.le hk.le) (norm_nonneg _))
        (mul_nonneg hrk.le (norm_nonneg _)), mul_pow, mul_pow, ← sub_pos,
        aziz_zargar_factor_sq_sub hz]
      let w : ℂ := starRingEnd ℂ z * w₀
      have hw_lt : ‖w‖ < k := by simpa [w, hz] using hw₀_lt
      have hre : 0 ≤ w.re + k := by
        have habs : |w.re| ≤ k := (Complex.abs_re_le_norm w).trans hw_lt.le
        linarith [abs_le.mp habs]
      have hsq_pos : 0 < k ^ 2 - ‖w‖ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hw_lt (norm_nonneg w)
        (by omega))
      have ht1 : 0 ≤ 2 * (R - r) * (R * r - k ^ 2) * (w.re + k) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hrR.le))
          (sub_nonneg.mpr hkRr)) hre
      have ht2 : 0 < (R - r) * (R + r + 2 * k) * (k ^ 2 - ‖w‖ ^ 2) :=
        mul_pos (mul_pos (sub_pos.mpr hrR) (by linarith)) hsq_pos
      linarith
    let s' : Multiset ℂ := p.roots.erase w₀
    have hcons : w₀ ::ₘ s' = p.roots := Multiset.cons_erase hw₀_mem
    have hs'_le := aziz_zargar_multiset_prod_le hk.le hr_nn hrR.le hkRr hrk hz s'
      fun α hα ↦ hroots α ((mem_roots hp0).mp (Multiset.mem_of_mem_erase hα))
    have hs'_pos : 0 < ((R + k) / (r + k)) ^ s'.card *
        (s'.map fun α ↦ ‖(r : ℂ) * z - α‖).prod := by
      refine mul_pos (pow_pos (div_pos (by linarith) hrk) _)
        (Multiset.prod_pos fun x hx ↦ ?_)
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hpz ?_)
      exact heq ▸ (mem_roots hp0).mp (Multiset.mem_of_mem_erase hα)
    have hprod_lt :
        ((R + k) / (r + k)) ^ n * (p.roots.map fun α ↦ ‖(r : ℂ) * z - α‖).prod <
          (p.roots.map fun α ↦ ‖(R : ℂ) * z - α‖).prod := by
      rw [← hcard, ← hcons, Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.map_cons,
        Multiset.prod_cons, Multiset.prod_cons]
      calc
        (R + k) / (r + k) * ((R + k) / (r + k)) ^ s'.card *
            (‖(r : ℂ) * z - w₀‖ * (s'.map fun α ↦ ‖(r : ℂ) * z - α‖).prod)
          = (((R + k) / (r + k)) * ‖(r : ℂ) * z - w₀‖) *
              (((R + k) / (r + k)) ^ s'.card * (s'.map fun α ↦ ‖(r : ℂ) * z - α‖).prod) := by
            ring
        _ < ‖(R : ℂ) * z - w₀‖ * (s'.map fun α ↦ ‖(R : ℂ) * z - α‖).prod :=
          mul_lt_mul hstrict_w₀ hs'_le hs'_pos (norm_nonneg _)
    rw [add_comm k r, hnorm_eval, hnorm_eval, ← mul_assoc, mul_comm (((R + k) / (r + k)) ^ n),
      mul_assoc]
    exact mul_lt_mul_of_pos_left hprod_lt (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0))

/-- **Exterior strict Aziz–Zargar radial growth inequality (`1 ≤ ‖z‖`)**: if `p.degree = n`,
`0 < k ≤ r < R`, all roots of `p` satisfy `‖w‖ ≤ k`, and `p` has at least one root strictly inside
`{‖w₀‖ < k}`, then `((R + k) / (k + r)) ^ n * ‖p.eval (r * z)‖ < ‖p.eval (R * z)‖` for every `z`
with `1 ≤ ‖z‖`. -/
theorem pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt_of_one_le_norm {n : ℕ} {p : ℂ[X]}
    (hp_deg : p.degree = (n : WithBot ℕ)) {k r R : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R)
    (hroots : ∀ w : ℂ, p.eval w = 0 → ‖w‖ ≤ k) (hex : ∃ w₀ : ℂ, p.eval w₀ = 0 ∧ ‖w₀‖ < k)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ((R + k) / (k + r)) ^ n * ‖p.eval ((r : ℂ) * z)‖ < ‖p.eval ((R : ℂ) * z)‖ := by
  have hr_pos : 0 < r := hk.trans_le hkr
  have hR_pos : 0 < R := hr_pos.trans hrR
  let A : ℝ := ((R + k) / (k + r)) ^ n
  have hA_pos : 0 < A := pow_pos (div_pos (by linarith) (by linarith)) n
  let q : ℂ[X] := C (A : ℂ) * p.comp (C (r : ℂ) * X)
  let g : ℂ[X] := p.comp (C (R : ℂ) * X)
  have hdeg_lin : ∀ {c : ℝ}, 0 < c → (C (c : ℂ) * X).degree = 1 := fun {c} hc ↦ by
    rw [C_mul_X_eq_monomial, degree_monomial _ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rfl
  have hg_deg : g.degree = (n : WithBot ℕ) := by
    rw [degree_comp (by rw [hdeg_lin hR_pos]; exact zero_lt_one), hp_deg, hdeg_lin hR_pos, mul_one]
  have hq_deg : q.degree ≤ (n : WithBot ℕ) := by
    refine (degree_C_mul_le_self (A : ℂ) _).trans ?_
    rw [degree_comp (by rw [hdeg_lin hr_pos]; exact zero_lt_one), hp_deg, hdeg_lin hr_pos, mul_one]
  have hg_roots : ∀ w : ℂ, g.eval w = 0 → ‖w‖ < 1 := by
    intro w hw
    simp only [g, eval_comp, eval_mul, eval_C, eval_X] at hw
    have hle := hroots ((R : ℂ) * w) hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hle
    exact (lt_div_iff₀' hR_pos |>.mpr (hle.trans_lt (hkr.trans_lt hrR))).trans_eq
      (div_self hR_pos.ne')
  have hg_ne_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, g.eval ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hlt := hg_roots ζ h0
    rw [mem_sphere_zero_iff_norm.mp hζ] at hlt
    exact lt_irrefl 1 hlt
  let φ : ℂ → ℝ := fun ζ ↦ ‖q.eval ζ‖ / ‖g.eval ζ‖
  have hφ_cont : ContinuousOn φ (Metric.sphere (0 : ℂ) 1) :=
    q.continuous.norm.continuousOn.div g.continuous.norm.continuousOn
      fun ζ hζ ↦ norm_ne_zero_iff.mpr (hg_ne_sphere ζ hζ)
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_max⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn (sphere_zero_nonempty zero_le_one) hφ_cont
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_mem
  let μ : ℝ := φ ζ₀
  have hμ_lt : μ < 1 := by
    dsimp only [μ, φ]
    rw [div_lt_one (norm_pos_iff.mpr (hg_ne_sphere ζ₀ hζ₀_mem))]
    have hq_eval : ‖q.eval ζ₀‖ = A * ‖p.eval ((r : ℂ) * ζ₀)‖ := by
      simp [q, abs_of_pos hA_pos]
    rw [hq_eval]
    simpa [g, A] using
      pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt hp_deg hk hkr hrR hroots hex hζ₀_norm
  have hle_sphere : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖q.eval ζ‖ ≤ μ * ‖g.eval ζ‖ := by
    intro ζ hζ
    have hζ_mem : ζ ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hζ
    have hg_pos : 0 < ‖g.eval ζ‖ := norm_pos_iff.mpr (hg_ne_sphere ζ hζ_mem)
    exact (div_le_iff₀ hg_pos).mp (hζ₀_max hζ_mem)
  obtain ⟨hext, _⟩ := norm_eval_le_mul_of_norm_ge_and_coeff hg_deg hq_deg zero_lt_one hg_roots
    hle_sphere
  have hz_le := hext z hz
  have hqz : ‖q.eval z‖ = A * ‖p.eval ((r : ℂ) * z)‖ := by
    simp [q, abs_of_pos hA_pos]
  have hgz : ‖g.eval z‖ = ‖p.eval ((R : ℂ) * z)‖ := by simp [g]
  have hgz_pos : 0 < ‖g.eval z‖ := norm_pos_iff.mpr fun h0 ↦ (hg_roots z h0).not_ge hz
  rw [hqz, hgz] at hz_le
  rw [hgz] at hgz_pos
  exact hz_le.trans_lt (mul_lt_of_lt_one_left hgz_pos hμ_lt)

end AzizZargar

end Polynomial
