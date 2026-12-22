module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Laguerre Polar Derivatives, Jensen Circles, and Turán–Malik Inverse Derivative Bounds

This module formalizes the algebraic and complex-analytic theory of Laguerre polar derivatives of
univariate polynomials, Laguerre's root-preservation theorems on closed half-planes, closed disks,
and exteriors of open disks, Jensen's circle theorem for non-real critical points of real
polynomials, and the Turán–Malik inverse derivative inequalities on the complex unit circle.

## Main declarations

* `Polynomial.polarDeriv`: the bundled `R`-linear order-`n` polar derivative
  `p ↦ (n : R[X]) * p + (C ζ - X) * p.derivative`, with monomial, degree-drop, graded Leibniz
  (`Polynomial.polarDeriv_add_mul`, `Polynomial.polarDeriv_sum_prod`), and split partial-fraction
  identities (`Polynomial.Splits.eval_polarDeriv_div_eval`).
* `Polynomial.re_star_mul_le_of_isRoot_polarDeriv`, `Polynomial.norm_sub_le_of_isRoot_polarDeriv`,
  `Polynomial.le_norm_sub_of_isRoot_polarDeriv`: Laguerre's polar-derivative theorem on closed
  half-planes, closed disks, and exteriors of open disks in `ℂ`.
* `Complex.jensenDisk`, `Polynomial.exists_mem_jensenDisk_of_mem_rootSet_derivative`,
  `Polynomial.exists_mem_jensenDisk_of_aeval_derivative_eq_zero`: Jensen's circle theorem.
* `Polynomial.natDegree_mul_norm_eval_le_of_norm_rootSet_le`,
  `Polynomial.natDegree_mul_sSup_norm_eval_sphere_le_of_norm_rootSet_le`,
  `Polynomial.natDegree_div_two_mul_sSup_norm_eval_sphere_le`: the Turán–Malik and Turán inverse
  unit-circle derivative inequalities, with sharpness and non-vacuity witnesses.

## References

* Aurelien Gribinski, *A notion of entropy on the roots of polynomials*, arXiv:1907.12826 (2019)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section PolarDerivDefs

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

/-- The order-`n` polar derivative of univariate polynomials over a commutative ring `R` with
respect to a pole `ζ : R`, bundled as the `R`-linear endomorphism sending `p : R[X]` to
`(n : R[X]) * p + (C ζ - X) * p.derivative`. -/
noncomputable def polarDeriv (n : ℕ) (ζ : R) : R[X] →ₗ[R] R[X] :=
  (n : Module.End R R[X]) + LinearMap.mulLeft R (C ζ - X) ∘ₗ derivative

/-- Unapplied unfolding equation for `Polynomial.polarDeriv`. -/
theorem polarDeriv_def (n : ℕ) (ζ : R) :
    polarDeriv n ζ = (n : Module.End R R[X]) + LinearMap.mulLeft R (C ζ - X) ∘ₗ derivative := rfl

/-- Applying `polarDeriv n ζ` sends `p` to `(n : R[X]) * p + (C ζ - X) * p.derivative`. -/
theorem polarDeriv_apply (n : ℕ) (ζ : R) (p : R[X]) :
    polarDeriv n ζ p = (n : R[X]) * p + (C ζ - X) * p.derivative := by
  simp [polarDeriv_def, nsmul_eq_mul]

/-- Evaluation formula for `polarDeriv n ζ p` at `x`:
`(n : R) * p.eval x + (ζ - x) * p.derivative.eval x`. -/
@[simp, grind =]
theorem eval_polarDeriv (n : ℕ) (ζ x : R) (p : R[X]) :
    (polarDeriv n ζ p).eval x = (n : R) * p.eval x + (ζ - x) * p.derivative.eval x := by
  simp [polarDeriv_apply]

/-- Algebra evaluation of `polarDeriv n ζ p` at `a : A`. -/
theorem aeval_polarDeriv (n : ℕ) (ζ : R) (a : A) (p : R[X]) :
    aeval a (polarDeriv n ζ p) =
      (n : A) * aeval a p + (algebraMap R A ζ - a) * aeval a p.derivative := by
  simp [polarDeriv_apply]

/-- Action of `polarDeriv n ζ` on a constant polynomial `C a`. -/
@[simp, grind =]
theorem polarDeriv_C (n : ℕ) (ζ a : R) : polarDeriv n ζ (C a) = C ((n : R) * a) := by
  simp [polarDeriv_apply, C_mul]

/-- Action of `polarDeriv n ζ` on the unit polynomial `1`. -/
@[simp, grind =]
theorem polarDeriv_one (n : ℕ) (ζ : R) : polarDeriv n ζ (1 : R[X]) = (n : R[X]) := by
  simp [polarDeriv_apply]

/-- Action of `polarDeriv n ζ` on the indeterminate `X`. -/
@[simp, grind =]
theorem polarDeriv_X (n : ℕ) (ζ : R) :
    polarDeriv n ζ (X : R[X]) = C ζ + ((n : ℤ) - 1 : ℤ) • (X : R[X]) := by
  rw [polarDeriv_apply, derivative_X, mul_one, zsmul_eq_mul]; push_cast; ring

/-- The order-`0` polar derivative equals `(C ζ - X) * p.derivative`. -/
@[simp, grind =]
theorem polarDeriv_zero_order (ζ : R) (p : R[X]) :
    polarDeriv 0 ζ p = (C ζ - X) * p.derivative := by simp [polarDeriv_apply]

/-- At the pole `ζ`, `(polarDeriv n ζ p).eval ζ = (n : R) * p.eval ζ`. -/
@[grind =]
theorem eval_polarDeriv_self (n : ℕ) (ζ : R) (p : R[X]) :
    (polarDeriv n ζ p).eval ζ = (n : R) * p.eval ζ := by simp

/-- `Polynomial.polarDeriv` commutes with any ring homomorphism `f : R →+* S`. -/
theorem polarDeriv_map (f : R →+* S) (n : ℕ) (ζ : R) (p : R[X]) :
    (polarDeriv n ζ p).map f = polarDeriv n (f ζ) (p.map f) := by
  simp [polarDeriv_apply, Polynomial.map_sub, derivative_map]

end PolarDerivDefs

section PolarDerivIdentities

variable {R : Type*} [CommRing R]

/-- Action of `polarDeriv n ζ` on `monomial k a`. -/
theorem polarDeriv_monomial (n k : ℕ) (ζ a : R) :
    polarDeriv n ζ (monomial k a) =
      monomial k (((n : ℤ) - (k : ℤ) : R) * a) + monomial (k - 1) ((k : R) * ζ * a) := by
  rcases k with _ | k
  · simp [polarDeriv_apply, monomial_zero_left]
  · rw [polarDeriv_apply, derivative_monomial_succ, ← C_mul_X_pow_eq_monomial,
      ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      Nat.add_sub_cancel, pow_succ]
    push_cast; simp only [C_sub, C_mul, C_add, C_1, C_eq_natCast]; ring

/-- Action of `polarDeriv n ζ` on `C a * X ^ k`. -/
theorem polarDeriv_C_mul_X_pow (n k : ℕ) (ζ a : R) :
    polarDeriv n ζ (C a * X ^ k) =
      C (((n : ℤ) - (k : ℤ) : R) * a) * X ^ k + C ((k : R) * ζ * a) * X ^ (k - 1) := by
  simp only [C_mul_X_pow_eq_monomial, polarDeriv_monomial]

/-- Degree-matched action of `polarDeriv n ζ` on `monomial n a`, which drops the degree by one. -/
@[simp, grind =]
theorem polarDeriv_monomial_self (n : ℕ) (ζ a : R) :
    polarDeriv n ζ (monomial n a) =
      if n = 0 then 0 else monomial (n - 1) ((n : R) * ζ * a) := by
  split_ifs with hn
  · subst hn; simp [polarDeriv_apply, monomial_zero_left]
  · rw [polarDeriv_monomial, sub_self, zero_mul, monomial_zero_right, zero_add]

/-- Coefficient formula for `polarDeriv n ζ p`: the `k`-th coefficient equals
`((n : ℤ) - (k : ℤ) : R) * p.coeff k + ((k + 1 : ℕ) : R) * ζ * p.coeff (k + 1)`. -/
theorem coeff_polarDeriv (n : ℕ) (ζ : R) (p : R[X]) (k : ℕ) :
    (polarDeriv n ζ p).coeff k =
      ((n : ℤ) - (k : ℤ) : R) * p.coeff k + ((k + 1 : ℕ) : R) * ζ * p.coeff (k + 1) := by
  rw [polarDeriv_apply, sub_mul, coeff_add, coeff_sub, ← C_eq_natCast, coeff_C_mul, coeff_C_mul,
    coeff_derivative]
  rcases k with _ | k
  · rw [coeff_X_mul_zero]; push_cast; ring
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- If every coefficient of `p` of index `> n` vanishes, then every coefficient of
`polarDeriv n ζ p` of index `≥ n` vanishes. -/
theorem coeff_polarDeriv_of_ge {n : ℕ} (ζ : R) {p : R[X]}
    (hp : ∀ j, n < j → p.coeff j = 0) {k : ℕ} (hk : n ≤ k) :
    (polarDeriv n ζ p).coeff k = 0 := by
  rw [coeff_polarDeriv, hp (k + 1) (Nat.lt_succ_of_le hk), mul_zero, add_zero]
  rcases hk.eq_or_lt with rfl | hlt
  · simp
  · rw [hp k hlt, mul_zero]

/-- Degree drop for the order-`n` polar derivative: if `1 ≤ n` and `p.degree ≤ n`, then
`(polarDeriv n ζ p).degree ≤ (n - 1 : ℕ)`. -/
theorem degree_polarDeriv_le {n : ℕ} (hn : 1 ≤ n) (ζ : R) {p : R[X]} (hp : p.degree ≤ n) :
    (polarDeriv n ζ p).degree ≤ (n - 1 : ℕ) := by
  refine (degree_le_iff_coeff_zero _ _).mpr fun k hk ↦ ?_
  have hk' : n - 1 < k := WithBot.coe_lt_coe.mp hk
  refine coeff_polarDeriv_of_ge ζ (fun j hj ↦ ?_) (by omega)
  exact coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr hj))

/-- Graded Leibniz rule for the polar derivative:
`polarDeriv (n + m) ζ (p * q) = polarDeriv n ζ p * q + p * polarDeriv m ζ q`. -/
theorem polarDeriv_add_mul (n m : ℕ) (ζ : R) (p q : R[X]) :
    polarDeriv (n + m) ζ (p * q) = polarDeriv n ζ p * q + p * polarDeriv m ζ q := by
  simp only [polarDeriv_apply, derivative_mul, Nat.cast_add]; ring

/-- Finite-product graded Leibniz rule for `Polynomial.polarDeriv`: for any finite index set `s`,
orders `d : ι → ℕ`, and polynomials `f : ι → R[X]`,
`polarDeriv (∑ i ∈ s, d i) ζ (∏ i ∈ s, f i) =
∑ i ∈ s, polarDeriv (d i) ζ (f i) * ∏ j ∈ s.erase i, f j`. -/
theorem polarDeriv_sum_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) (ζ : R)
    (f : ι → R[X]) :
    polarDeriv (∑ i ∈ s, d i) ζ (∏ i ∈ s, f i) =
      ∑ i ∈ s, polarDeriv (d i) ζ (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat, polarDeriv_add_mul, ih,
      Finset.sum_insert hat, Finset.erase_insert hat, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ hat (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h ↦ hat (Finset.mem_of_mem_erase h))]
    ring

end PolarDerivIdentities

section PolarDerivSplits

variable {K : Type*} [Field K]

/-- Partial-fraction identity for the order-`n` polar derivative of a nonzero split polynomial
`p : K[X]` at `z : K` with `p.eval z ≠ 0`:
`(polarDeriv n ζ p).eval z / p.eval z =
((n : ℤ) - (p.natDegree : ℤ) : K) + (p.roots.map fun r ↦ (ζ - r) / (z - r)).sum`. -/
theorem Splits.eval_polarDeriv_div_eval {p : K[X]} (hp : p.Splits) (hp0 : p ≠ 0) (n : ℕ) (ζ : K)
    {z : K} (hz : p.eval z ≠ 0) :
    (polarDeriv n ζ p).eval z / p.eval z =
      ((n : ℤ) - (p.natDegree : ℤ) : K) + (p.roots.map fun r ↦ (ζ - r) / (z - r)).sum := by
  have hcongr :
      p.roots.map (fun r ↦ (ζ - r) / (z - r)) =
        p.roots.map (fun r ↦ (1 : K) + (ζ - z) * (1 / (z - r))) := by
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    have hzr : z - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ (mem_roots hp0).mp hr)
    field_simp [hzr]; ring
  rw [eval_polarDeriv, add_div, mul_div_cancel_right₀ _ hz, mul_div_assoc,
    hp.eval_derivative_div_eval_of_ne_zero hz, hcongr, Multiset.sum_map_add, Multiset.map_const',
    Multiset.sum_replicate, nsmul_one, ← Multiset.sum_map_mul_left, hp.natDegree_eq_card_roots]
  push_cast; ring

/-- Degree-matched partial-fraction identity for the polar derivative of a nonzero split polynomial
`p : K[X]` of degree `p.natDegree = n` at `z : K` with `p.eval z ≠ 0`:
`(polarDeriv n ζ p).eval z / p.eval z = (p.roots.map fun r ↦ (ζ - r) / (z - r)).sum`. -/
theorem Splits.eval_polarDeriv_natDegree_div_eval {p : K[X]} (hp : p.Splits) (hp0 : p ≠ 0)
    {n : ℕ} (hn : p.natDegree = n) (ζ : K) {z : K} (hz : p.eval z ≠ 0) :
    (polarDeriv n ζ p).eval z / p.eval z =
      (p.roots.map fun r ↦ (ζ - r) / (z - r)).sum := by
  rw [hp.eval_polarDeriv_div_eval hp0 n ζ hz, hn, sub_self, zero_add]

end PolarDerivSplits

section LaguerrePolarDeriv

open scoped ComplexConjugate

private lemma norm_inv_sub_inv_two_mul_le_iff {s : ℂ} (hs : s ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖s⁻¹ - ((2 * δ : ℝ) : ℂ)⁻¹‖ ≤ (2 * δ)⁻¹ ↔ δ ≤ s.re := by
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  have hs2 : 0 < ‖s‖ ^ 2 := by positivity
  have hsq :
      ‖s⁻¹ - ((2 * δ : ℝ) : ℂ)⁻¹‖ ^ 2 - ((2 * δ)⁻¹) ^ 2 = (δ - s.re) / (δ * ‖s‖ ^ 2) := by
    have h2δc : ((2 * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2δ.ne'
    have h1 : s⁻¹ - ((2 * δ : ℝ) : ℂ)⁻¹ = ((2 * δ : ℝ) - s) / (s * (2 * δ : ℝ)) := by
      field_simp [hs, h2δc]
    rw [h1, norm_div, norm_mul, Complex.norm_of_nonneg h2δ.le, div_pow, mul_pow]
    have hnum_eq : ‖((2 * δ : ℝ) : ℂ) - s‖ ^ 2 = 4 * δ ^ 2 - 4 * δ * s.re + ‖s‖ ^ 2 := by
      have hsq_eq : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
      linear_combination hsq_eq
    rw [hnum_eq]; field_simp [hδ.ne', hs2.ne']; ring
  refine ⟨fun hle ↦ ?_, fun hre ↦ ?_⟩
  · have hsub : (δ - s.re) / (δ * ‖s‖ ^ 2) ≤ 0 := by
      rw [← hsq]; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    rw [div_le_iff₀ (by positivity)] at hsub; linarith
  · have hsub : ‖s⁻¹ - ((2 * δ : ℝ) : ℂ)⁻¹‖ ^ 2 - ((2 * δ)⁻¹) ^ 2 ≤ 0 := by
      rw [hsq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact le_of_sq_le_sq (by linarith) (by positivity)

private lemma norm_inv_sub_sign_conj_div_sq {z w : ℂ} (hzw : z ≠ w) {R σ : ℝ} (hσ : σ ^ 2 = 1)
    (hE : 0 < σ * (‖z‖ ^ 2 - R ^ 2)) :
    ‖(z - w)⁻¹ - ((σ : ℂ) * conj z) / ((σ * (‖z‖ ^ 2 - R ^ 2) : ℝ) : ℂ)‖ ^ 2 -
        (R / (σ * (‖z‖ ^ 2 - R ^ 2))) ^ 2 =
      σ * (‖w‖ ^ 2 - R ^ 2) / ((σ * (‖z‖ ^ 2 - R ^ 2)) * ‖z - w‖ ^ 2) := by
  set E : ℝ := σ * (‖z‖ ^ 2 - R ^ 2)
  have hsub_ne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hzn : ‖z - w‖ ^ 2 ≠ 0 := (by positivity : 0 < ‖z - w‖ ^ 2).ne'
  have halg :
      (z - w)⁻¹ - ((σ : ℂ) * conj z) / (E : ℂ) =
        ((E : ℂ) - (σ : ℂ) * conj z * (z - w)) / ((z - w) * (E : ℂ)) := by
    field_simp [hsub_ne, Complex.ofReal_ne_zero.mpr hE.ne']
  have hnum :
      ‖(E : ℂ) - (σ : ℂ) * conj z * (z - w)‖ ^ 2 - R ^ 2 * ‖z - w‖ ^ 2 =
        E * (σ * (‖w‖ ^ 2 - R ^ 2)) := by
    have hz_conj : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexp : (E : ℂ) - (σ : ℂ) * conj z * (z - w) =
        (σ : ℂ) * (conj z * w - ((R ^ 2 : ℝ) : ℂ)) := by
      calc
        (E : ℂ) - (σ : ℂ) * conj z * (z - w)
            = ((σ * (‖z‖ ^ 2 - R ^ 2) : ℝ) : ℂ) - (σ : ℂ) * (conj z * z) +
                (σ : ℂ) * (conj z * w) := by ring
        _ = (σ : ℂ) * (conj z * w - ((R ^ 2 : ℝ) : ℂ)) := by rw [hz_conj]; push_cast; ring
    rw [hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hσ, one_mul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_im]
    have hzs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hE_def : E = σ * (‖z‖ ^ 2 - R ^ 2) := rfl
    linear_combination (w.re ^ 2 + w.im ^ 2 - R ^ 2) * hzs -
      σ * (‖w‖ ^ 2 - R ^ 2) * hE_def - (‖z‖ ^ 2 - R ^ 2) * (w.re ^ 2 + w.im ^ 2 - R ^ 2) * hσ
  rw [halg, norm_div, norm_mul, Complex.norm_of_nonneg hE.le, div_pow, mul_pow, div_pow]
  calc
    ‖(E : ℂ) - (σ : ℂ) * conj z * (z - w)‖ ^ 2 / (‖z - w‖ ^ 2 * E ^ 2) - R ^ 2 / E ^ 2
        = (‖(E : ℂ) - (σ : ℂ) * conj z * (z - w)‖ ^ 2 - R ^ 2 * ‖z - w‖ ^ 2) /
            (‖z - w‖ ^ 2 * E ^ 2) := by field_simp [hzn, hE.ne']
    _ = σ * (‖w‖ ^ 2 - R ^ 2) / (E * ‖z - w‖ ^ 2) := by rw [hnum]; field_simp [hzn, hE.ne']

private lemma norm_inv_sub_sign_conj_div_le_iff {z w : ℂ} (hzw : z ≠ w) {R σ : ℝ} (hR : 0 ≤ R)
    (hσ : σ ^ 2 = 1) (hE : 0 < σ * (‖z‖ ^ 2 - R ^ 2)) :
    ‖(z - w)⁻¹ - ((σ : ℂ) * conj z) / ((σ * (‖z‖ ^ 2 - R ^ 2) : ℝ) : ℂ)‖ ≤
        R / (σ * (‖z‖ ^ 2 - R ^ 2)) ↔ σ * (‖w‖ ^ 2 - R ^ 2) ≤ 0 := by
  have hsq := norm_inv_sub_sign_conj_div_sq hzw hσ hE
  have hden : 0 < (σ * (‖z‖ ^ 2 - R ^ 2)) * ‖z - w‖ ^ 2 :=
    mul_pos hE (by have : z - w ≠ 0 := sub_ne_zero.mpr hzw; positivity)
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hsub : σ * (‖w‖ ^ 2 - R ^ 2) / ((σ * (‖z‖ ^ 2 - R ^ 2)) * ‖z - w‖ ^ 2) ≤ 0 := by
      rw [← hsq]; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    exact (div_le_iff₀ hden).mp hsub |>.trans_eq (zero_mul _)
  · have hpow := div_nonpos_of_nonpos_of_nonneg hle hden.le
    exact le_of_sq_le_sq (by linarith [hsq]) (div_nonneg hR hE.le)

private lemma norm_inv_sub_conj_div_le_iff {z w : ℂ} (hzw : z ≠ w) {R : ℝ} (hR : 0 ≤ R)
    (hzR : R < ‖z‖) :
    ‖(z - w)⁻¹ - conj z / ((‖z‖ ^ 2 - R ^ 2 : ℝ) : ℂ)‖ ≤ R / (‖z‖ ^ 2 - R ^ 2) ↔ ‖w‖ ≤ R := by
  have hD : 0 < ‖z‖ ^ 2 - R ^ 2 := by linarith [pow_lt_pow_left₀ hzR hR (by decide : 2 ≠ 0)]
  have h := norm_inv_sub_sign_conj_div_le_iff hzw hR (σ := 1) (by norm_num) (by linarith)
  simp only [Complex.ofReal_one, one_mul] at h
  exact h.trans ⟨fun hle ↦ le_of_sq_le_sq (by linarith) hR,
    fun hwR ↦ by linarith [pow_le_pow_left₀ (norm_nonneg _) hwR 2]⟩

private lemma norm_inv_add_conj_div_le_iff {z w : ℂ} (hzw : z ≠ w) {R : ℝ} (hzR : ‖z‖ < R) :
    ‖(z - w)⁻¹ + conj z / ((R ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ R / (R ^ 2 - ‖z‖ ^ 2) ↔ R ≤ ‖w‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR.le
  have hE : 0 < R ^ 2 - ‖z‖ ^ 2 := by
    linarith [pow_lt_pow_left₀ hzR (norm_nonneg z) (by decide : 2 ≠ 0)]
  have h := norm_inv_sub_sign_conj_div_le_iff hzw hR0 (σ := -1) (by norm_num) (by linarith)
  have hsub_eq : (-1 : ℝ) * (‖z‖ ^ 2 - R ^ 2) = R ^ 2 - ‖z‖ ^ 2 := by ring
  have hterm_eq :
      (z - w)⁻¹ - (((-1 : ℝ) : ℂ) * conj z) / (((-1 : ℝ) * (‖z‖ ^ 2 - R ^ 2) : ℝ) : ℂ) =
        (z - w)⁻¹ + conj z / ((R ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hsub_eq]; push_cast; ring
  rw [hterm_eq, hsub_eq] at h
  exact h.trans ⟨fun hle ↦ le_of_sq_le_sq (by linarith) (norm_nonneg w),
    fun hwR ↦ by linarith [pow_le_pow_left₀ hR0 hwR 2]⟩

private lemma ne_pole_and_inv_sub_eq_mean {p : ℂ[X]} (hn : 1 ≤ p.natDegree) {ζ z : ℂ}
    (hroot : (polarDeriv p.natDegree ζ p).IsRoot z) (hzp : p.eval z ≠ 0) :
    z ≠ ζ ∧ (z - ζ)⁻¹ = ((p.natDegree : ℂ))⁻¹ * (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
  have hnc : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzζ : z ≠ ζ := by
    rintro rfl
    have hev : (polarDeriv p.natDegree z p).eval z = 0 := hroot
    rw [eval_polarDeriv_self, mul_eq_zero] at hev
    exact hzp (hev.resolve_left hnc)
  refine ⟨hzζ, ?_⟩
  have hev : (p.natDegree : ℂ) * p.eval z + (ζ - z) * p.derivative.eval z = 0 := by
    simpa [IsRoot.def, eval_polarDeriv] using hroot
  have hdiv : (p.natDegree : ℂ) + (ζ - z) * (p.derivative.eval z / p.eval z) = 0 := by
    have := congrArg (· / p.eval z) hev
    rwa [add_div, mul_div_cancel_right₀ _ hzp, mul_div_assoc, zero_div] at this
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hzp] at hdiv
  simp only [one_div] at hdiv
  have hsub2 : z - ζ ≠ 0 := sub_ne_zero.mpr hzζ
  set S : ℂ := (p.roots.map fun r ↦ (z - r)⁻¹).sum
  have hlin : (z - ζ) * S = (p.natDegree : ℂ) := by linear_combination -hdiv
  calc
    (z - ζ)⁻¹ = (z - ζ)⁻¹ * ((p.natDegree : ℂ)⁻¹ * ((z - ζ) * S)) := by
      rw [hlin, inv_mul_cancel₀ hnc, mul_one]
    _ = (p.natDegree : ℂ)⁻¹ * (((z - ζ)⁻¹ * (z - ζ)) * S) := by ring
    _ = (p.natDegree : ℂ)⁻¹ * S := by rw [inv_mul_cancel₀ hsub2, one_mul]

private lemma norm_mean_sub_le_of_forall {m : Multiset ℂ} (hm : 1 ≤ m.card) (c : ℂ) {ρ : ℝ}
    (h : ∀ v ∈ m, ‖v - c‖ ≤ ρ) :
    ‖((m.card : ℂ))⁻¹ * m.sum - c‖ ≤ ρ := by
  have hcard_pos : (0 : ℝ) < m.card := by exact_mod_cast (show 0 < m.card by omega)
  have hcard_ne : (m.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrewrite : ((m.card : ℂ))⁻¹ * m.sum - c =
      ((m.card : ℂ))⁻¹ * (m.map fun v ↦ v - c).sum := by
    rw [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul]
    field_simp [hcard_ne]
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard_pos]
  calc
    ‖(m.map fun v ↦ v - c).sum‖
        ≤ ((m.map fun v ↦ v - c).map fun w ↦ ‖w‖).sum := norm_multiset_sum_le _
    _ = (m.map fun v ↦ ‖v - c‖).sum := by rw [Multiset.map_map]; rfl
    _ ≤ (m.map fun _ ↦ ρ).sum := Multiset.sum_map_le_sum_map _ _ h
    _ = m.card * ρ := by rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]

private lemma inv_pole_mem_ball_of_roots {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {ζ z a : ℂ} {ρ : ℝ} (hz : (polarDeriv p.natDegree ζ p).IsRoot z) (hzp : p.eval z ≠ 0)
    (hr_ball : ∀ r ∈ p.rootSet ℂ, z ≠ r → ‖(z - r)⁻¹ - a‖ ≤ ρ) :
    z ≠ ζ ∧ ‖(z - ζ)⁻¹ - a‖ ≤ ρ := by
  rcases ne_pole_and_inv_sub_eq_mean hn hz hzp with ⟨hzζ, hmean⟩
  set m : Multiset ℂ := p.roots.map fun r ↦ (z - r)⁻¹
  have hm_card : m.card = p.natDegree := by
    rw [Multiset.card_map, (IsAlgClosed.splits p).natDegree_eq_card_roots]
  refine ⟨hzζ, ?_⟩
  rw [hmean, ← hm_card]
  refine norm_mean_sub_le_of_forall (by omega) a fun v hv ↦ ?_
  rcases Multiset.mem_map.mp hv with ⟨r, hr_mem, rfl⟩
  exact hr_ball r ((mem_rootSet_of_ne hp).mpr (by simpa using (mem_roots hp).mp hr_mem))
    (fun h ↦ hzp (h ▸ (mem_roots hp).mp hr_mem))

/-- If `p : ℂ[X]` has positive degree (`0 < p.degree`) and `p.eval ζ ≠ 0`, then
`polarDeriv p.natDegree ζ p ≠ 0`. -/
theorem polarDeriv_natDegree_ne_zero_of_eval_ne_zero {p : ℂ[X]} (hp : 0 < p.degree)
    {ζ : ℂ} (hζ : p.eval ζ ≠ 0) :
    polarDeriv p.natDegree ζ p ≠ 0 := by
  intro hzero
  have hev : (polarDeriv p.natDegree ζ p).eval ζ = 0 := by simp [hzero]
  rw [eval_polarDeriv_self, mul_eq_zero] at hev
  exact hζ (hev.resolve_left (Nat.cast_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr hp).ne'))

/-- If `p : ℂ[X]` is nonzero of degree `p.natDegree ≥ 1`, every complex root `r` of `p` lies in the
closed half-plane `{w | (conj u * w).re ≤ α}`, and `ζ` lies strictly outside it, then
`polarDeriv p.natDegree ζ p ≠ 0`. -/
theorem polarDeriv_ne_zero_of_re_star_mul_le {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {u ζ : ℂ} {α : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, (conj u * r).re ≤ α) (hζ : α < (conj u * ζ).re) :
    polarDeriv p.natDegree ζ p ≠ 0 :=
  polarDeriv_natDegree_ne_zero_of_eval_ne_zero (natDegree_pos_iff_degree_pos.mp hn) fun hpζ ↦
    (hr ζ ((mem_rootSet_of_ne hp).mpr (by simpa using hpζ))).not_gt hζ

/-- **Laguerre's Polar-Derivative Theorem (Closed Half-Planes)**: for a nonzero polynomial
`p : ℂ[X]` with `1 ≤ p.natDegree`, if all complex roots of `p` satisfy `(conj u * r).re ≤ α`
(`u ≠ 0`) and `α < (conj u * ζ).re`, then every complex root `z` of
`polarDeriv p.natDegree ζ p` satisfies `(conj u * z).re ≤ α`. -/
theorem re_star_mul_le_of_isRoot_polarDeriv {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {u ζ : ℂ} (hu : u ≠ 0) {α : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, (conj u * r).re ≤ α)
    (hζ : α < (conj u * ζ).re) {z : ℂ} (hz : (polarDeriv p.natDegree ζ p).IsRoot z) :
    (conj u * z).re ≤ α := by
  by_contra! hz_gt
  have hzp : p.eval z ≠ 0 := fun hpz ↦
    (hr z ((mem_rootSet_of_ne hp).mpr (by simpa using hpz))).not_gt hz_gt
  have hu_conj : conj u ≠ 0 := star_ne_zero.mpr hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set δ : ℝ := (conj u * z).re - α
  have hδ : 0 < δ := sub_pos.mpr hz_gt
  rcases inv_pole_mem_ball_of_roots hp hn hz hzp (a := conj u * ((2 * δ : ℝ) : ℂ)⁻¹)
    (ρ := ‖u‖ * (2 * δ)⁻¹) (fun r hr_set hzr ↦ by
      have hre : δ ≤ (conj u * (z - r)).re := by
        rw [mul_sub, Complex.sub_re]; linarith [hr r hr_set]
      have hd := (norm_inv_sub_inv_two_mul_le_iff
        (mul_ne_zero hu_conj (sub_ne_zero.mpr hzr)) hδ).mpr hre
      have heq : (z - r)⁻¹ - conj u * ((2 * δ : ℝ) : ℂ)⁻¹ =
          conj u * ((conj u * (z - r))⁻¹ - ((2 * δ : ℝ) : ℂ)⁻¹) := by
        have h1 : conj u * (conj u * (z - r))⁻¹ = (z - r)⁻¹ := by
          rw [mul_inv_rev, mul_comm, inv_mul_cancel_right₀ hu_conj]
        linear_combination -h1
      rw [heq, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hd hu_pos.le) with ⟨hzζ, hpole⟩
  have heqζ : (z - ζ)⁻¹ - conj u * ((2 * δ : ℝ) : ℂ)⁻¹ =
      conj u * ((conj u * (z - ζ))⁻¹ - ((2 * δ : ℝ) : ℂ)⁻¹) := by
    have h1 : conj u * (conj u * (z - ζ))⁻¹ = (z - ζ)⁻¹ := by
      rw [mul_inv_rev, mul_comm, inv_mul_cancel_right₀ hu_conj]
    linear_combination -h1
  rw [heqζ, norm_mul, Complex.norm_conj, mul_le_mul_iff_right₀ hu_pos] at hpole
  have hre_le := (norm_inv_sub_inv_two_mul_le_iff
    (mul_ne_zero hu_conj (sub_ne_zero.mpr hzζ)) hδ).mp hpole
  rw [mul_sub, Complex.sub_re] at hre_le
  linarith

/-- Root-set version of Laguerre's closed half-plane theorem. -/
theorem re_star_mul_le_of_mem_rootSet_polarDeriv {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {u ζ : ℂ} (hu : u ≠ 0) {α : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, (conj u * r).re ≤ α)
    (hζ : α < (conj u * ζ).re) {z : ℂ} (hz : z ∈ (polarDeriv p.natDegree ζ p).rootSet ℂ) :
    (conj u * z).re ≤ α := by
  rw [mem_rootSet, coe_aeval_eq_eval] at hz
  exact re_star_mul_le_of_isRoot_polarDeriv hp hn hu hr hζ hz.2

/-- If `p : ℂ[X]` is nonzero of degree `p.natDegree ≥ 1`, every complex root `r` of `p` satisfies
`‖r - c‖ ≤ R`, and `R < ‖ζ - c‖`, then `polarDeriv p.natDegree ζ p ≠ 0`. -/
theorem polarDeriv_ne_zero_of_norm_sub_le {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {c ζ : ℂ} {R : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, ‖r - c‖ ≤ R) (hζ : R < ‖ζ - c‖) :
    polarDeriv p.natDegree ζ p ≠ 0 :=
  polarDeriv_natDegree_ne_zero_of_eval_ne_zero (natDegree_pos_iff_degree_pos.mp hn) fun hpζ ↦
    (hr ζ ((mem_rootSet_of_ne hp).mpr (by simpa using hpζ))).not_gt hζ

/-- **Laguerre's Polar-Derivative Theorem (Closed Disks)**: for a nonzero polynomial `p : ℂ[X]`
with `1 ≤ p.natDegree` and `0 ≤ R`, if all complex roots `r` of `p` satisfy `‖r - c‖ ≤ R` and
`R < ‖ζ - c‖`, then every complex root `z` of `polarDeriv p.natDegree ζ p` satisfies
`‖z - c‖ ≤ R`. -/
theorem norm_sub_le_of_isRoot_polarDeriv {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {c ζ : ℂ} {R : ℝ} (hR : 0 ≤ R) (hr : ∀ r ∈ p.rootSet ℂ, ‖r - c‖ ≤ R) (hζ : R < ‖ζ - c‖)
    {z : ℂ} (hz : (polarDeriv p.natDegree ζ p).IsRoot z) : ‖z - c‖ ≤ R := by
  by_contra! hz_gt
  have hzp : p.eval z ≠ 0 := fun hpz ↦
    (hr z ((mem_rootSet_of_ne hp).mpr (by simpa using hpz))).not_gt hz_gt
  rcases inv_pole_mem_ball_of_roots hp hn hz hzp
    (a := conj (z - c) / ((‖z - c‖ ^ 2 - R ^ 2 : ℝ) : ℂ)) (ρ := R / (‖z - c‖ ^ 2 - R ^ 2))
    (fun r hr_set hzr ↦ by
      rw [show z - r = (z - c) - (r - c) by ring]
      exact (norm_inv_sub_conj_div_le_iff (fun h ↦ hzr (by linear_combination h)) hR hz_gt).mpr
        (hr r hr_set)) with ⟨hzζ, hpole⟩
  rw [show z - ζ = (z - c) - (ζ - c) by ring] at hpole
  linarith [(norm_inv_sub_conj_div_le_iff (fun h ↦ hzζ (by linear_combination h)) hR hz_gt).mp
    hpole]

/-- Closed-ball `rootSet` inclusion form of Laguerre's closed-disk polar-derivative theorem. -/
theorem rootSet_polarDeriv_subset_closedBall {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {c ζ : ℂ} {R : ℝ} (hR : 0 ≤ R) (hr : p.rootSet ℂ ⊆ Metric.closedBall c R) (hζ : R < ‖ζ - c‖) :
    (polarDeriv p.natDegree ζ p).rootSet ℂ ⊆ Metric.closedBall c R := fun z hz ↦ by
  rw [mem_rootSet, coe_aeval_eq_eval] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_le_of_isRoot_polarDeriv hp hn hR
    (fun r hr_mem ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hr hr_mem) hζ hz.2

/-- If `p : ℂ[X]` is nonzero of degree `p.natDegree ≥ 1`, every complex root `r` of `p` satisfies
`R ≤ ‖r - c‖`, and `‖ζ - c‖ < R`, then `polarDeriv p.natDegree ζ p ≠ 0`. -/
theorem polarDeriv_ne_zero_of_le_norm_sub {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {c ζ : ℂ} {R : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, R ≤ ‖r - c‖) (hζ : ‖ζ - c‖ < R) :
    polarDeriv p.natDegree ζ p ≠ 0 :=
  polarDeriv_natDegree_ne_zero_of_eval_ne_zero (natDegree_pos_iff_degree_pos.mp hn) fun hpζ ↦
    (hr ζ ((mem_rootSet_of_ne hp).mpr (by simpa using hpζ))).not_gt hζ

/-- **Laguerre's Polar-Derivative Theorem (Exteriors of Open Disks)**: for a nonzero polynomial
`p : ℂ[X]` with `1 ≤ p.natDegree`, if all complex roots `r` of `p` satisfy `R ≤ ‖r - c‖` and
`‖ζ - c‖ < R`, then every complex root `z` of `polarDeriv p.natDegree ζ p` satisfies
`R ≤ ‖z - c‖`. -/
theorem le_norm_sub_of_isRoot_polarDeriv {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {c ζ : ℂ} {R : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, R ≤ ‖r - c‖) (hζ : ‖ζ - c‖ < R) {z : ℂ}
    (hz : (polarDeriv p.natDegree ζ p).IsRoot z) : R ≤ ‖z - c‖ := by
  by_contra! hz_lt
  have hzp : p.eval z ≠ 0 := fun hpz ↦
    (hr z ((mem_rootSet_of_ne hp).mpr (by simpa using hpz))).not_gt hz_lt
  set E : ℝ := R ^ 2 - ‖z - c‖ ^ 2
  rcases inv_pole_mem_ball_of_roots hp hn hz hzp (a := -conj (z - c) / (E : ℂ)) (ρ := R / E)
    (fun r hr_set hzr ↦ by
      have h : ‖((z - c) - (r - c))⁻¹ + conj (z - c) / (E : ℂ)‖ ≤ R / E :=
        (norm_inv_add_conj_div_le_iff (fun heq ↦ hzr (by linear_combination heq)) hz_lt).mpr
          (hr r hr_set)
      rw [show z - r = (z - c) - (r - c) by ring]
      simpa only [sub_neg_eq_add, neg_div] using h) with ⟨hzζ, hpole⟩
  have hpole' : ‖((z - c) - (ζ - c))⁻¹ + conj (z - c) / (E : ℂ)‖ ≤ R / E := by
    rw [show (z - c) - (ζ - c) = z - ζ by ring]
    simpa only [sub_neg_eq_add, neg_div] using hpole
  linarith [(norm_inv_add_conj_div_le_iff (fun h ↦ hzζ (by linear_combination h)) hz_lt).mp
    hpole']

/-- Root-set version of Laguerre's exterior-disk polar-derivative theorem. -/
theorem le_norm_sub_of_mem_rootSet_polarDeriv {p : ℂ[X]} (hp : p ≠ 0) (hn : 1 ≤ p.natDegree)
    {c ζ : ℂ} {R : ℝ} (hr : ∀ r ∈ p.rootSet ℂ, R ≤ ‖r - c‖) (hζ : ‖ζ - c‖ < R) {z : ℂ}
    (hz : z ∈ (polarDeriv p.natDegree ζ p).rootSet ℂ) : R ≤ ‖z - c‖ := by
  rw [mem_rootSet, coe_aeval_eq_eval] at hz
  exact le_norm_sub_of_isRoot_polarDeriv hp hn hr hζ hz.2

end LaguerrePolarDeriv

end Polynomial

namespace Complex

open scoped ComplexConjugate

/-- The **Jensen disk** of a complex number `r : ℂ` is the closed disk
`Metric.closedBall (r.re : ℂ) |r.im|` centered at `(r.re : ℂ)` on the real axis with diameter
spanning `r` and `conj r`. -/
noncomputable def jensenDisk (r : ℂ) : Set ℂ :=
  Metric.closedBall (r.re : ℂ) |r.im|

/-- Unfolding equation for `Complex.jensenDisk`. -/
theorem jensenDisk_def (r : ℂ) : jensenDisk r = Metric.closedBall (r.re : ℂ) |r.im| := rfl

/-- Membership characterization of `Complex.jensenDisk r`:
`z ∈ jensenDisk r ↔ ‖z - (r.re : ℂ)‖ ≤ |r.im|`. -/
@[simp, grind =]
theorem mem_jensenDisk_iff (z r : ℂ) : z ∈ jensenDisk r ↔ ‖z - (r.re : ℂ)‖ ≤ |r.im| := by
  rw [jensenDisk_def, Metric.mem_closedBall, dist_eq_norm]

/-- Every complex number `r` belongs to its own Jensen disk `Complex.jensenDisk r`. -/
theorem self_mem_jensenDisk (r : ℂ) : r ∈ jensenDisk r := by
  rw [mem_jensenDisk_iff]
  have hsub : r - (r.re : ℂ) = (r.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [hsub, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The complex conjugate `conj r` belongs to `Complex.jensenDisk r`. -/
theorem conj_mem_jensenDisk (r : ℂ) : conj r ∈ jensenDisk r := by
  rw [mem_jensenDisk_iff]
  have hsub : conj r - (r.re : ℂ) = -(r.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [hsub, norm_mul, norm_neg, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Complex conjugation preserves the Jensen disk: `jensenDisk (conj r) = jensenDisk r`. -/
@[simp, grind =]
theorem jensenDisk_conj (r : ℂ) : jensenDisk (conj r) = jensenDisk r := by
  simp [jensenDisk_def]

end Complex

namespace Polynomial

section JensenAndTuran

open scoped ComplexConjugate

private lemma im_inv_sub_add_inv_sub_conj {z r : ℂ} (hzr : z ≠ r) (hzc : z ≠ conj r) :
    0 < ‖(z - r) * (z - conj r)‖ ^ 2 ∧
      ((z - r)⁻¹ + (z - conj r)⁻¹).im =
        -2 * z.im * (‖z - (r.re : ℂ)‖ ^ 2 - r.im ^ 2) /
          ‖(z - r) * (z - conj r)‖ ^ 2 := by
  have h1 : z - r ≠ 0 := sub_ne_zero.mpr hzr
  have h2 : z - conj r ≠ 0 := sub_ne_zero.mpr hzc
  have hprod_ne : (z - r) * (z - conj r) ≠ 0 := mul_ne_zero h1 h2
  refine ⟨by positivity, ?_⟩
  set w : ℂ := z - (r.re : ℂ)
  have hzr_eq : z - r = w - (r.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [w]
  have hzc_eq : z - conj r = w + (r.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [w]
  have hadd : (z - r) + (z - conj r) = 2 * w := by rw [hzr_eq, hzc_eq]; ring
  have hmul : (z - r) * (z - conj r) = w ^ 2 + ((r.im ^ 2 : ℝ) : ℂ) := by
    rw [hzr_eq, hzc_eq]
    calc
      (w - (r.im : ℂ) * Complex.I) * (w + (r.im : ℂ) * Complex.I)
          = w ^ 2 - ((r.im : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = w ^ 2 + ((r.im ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hsum : (z - r)⁻¹ + (z - conj r)⁻¹ = (2 * w) / ((z - r) * (z - conj r)) := by
    rw [← hadd]; field_simp [h1, h2]; ring
  set P : ℂ := (z - r) * (z - conj r)
  have hdiv_conj : (2 * w) / P = (2 * w * conj P) / ((‖P‖ ^ 2 : ℝ) : ℂ) := by
    have hPc : ((‖P‖ ^ 2 : ℝ) : ℂ) = P * conj P := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hPconj : conj P ≠ 0 := star_ne_zero.mpr hprod_ne
    rw [hPc, mul_div_mul_right (2 * w) P hPconj]
  rw [hsum, hdiv_conj, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
  have hw_im : w.im = z.im := by simp [w]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him_num : (2 * w * conj P).im = -2 * z.im * (‖w‖ ^ 2 - r.im ^ 2) := by
    rw [show P = w ^ 2 + ((r.im ^ 2 : ℝ) : ℂ) from hmul]
    simp only [map_add, Complex.conj_ofReal, sq, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination -2 * z.im * hw_sq + (2 * (r.im ^ 2 - w.re ^ 2 - w.im ^ 2)) * hw_im
  rw [him_num]; ring

/-- **Jensen's Circle Theorem**: for every real polynomial `p : ℝ[X]` and every non-real complex
root `z ∈ p.derivative.rootSet ℂ` (`z.im ≠ 0`), some `r ∈ p.rootSet ℂ` satisfies
`z ∈ Complex.jensenDisk r`. -/
theorem exists_mem_jensenDisk_of_mem_rootSet_derivative {p : ℝ[X]} {z : ℂ}
    (hz_im : z.im ≠ 0) (hz : z ∈ p.derivative.rootSet ℂ) :
    ∃ r ∈ p.rootSet ℂ, z ∈ Complex.jensenDisk r := by
  rcases mem_rootSet.mp hz with ⟨hp', hz_ev⟩
  have hp : p ≠ 0 := by rintro rfl; exact hp' derivative_zero
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hp
  by_cases hPz : P.eval z = 0
  · exact ⟨z, (mem_rootSet_of_ne hp).mpr (by rwa [← eval_map_algebraMap]),
      Complex.self_mem_jensenDisk z⟩
  · have hP'_eval : P.derivative.eval z = 0 := by rwa [derivative_map, eval_map_algebraMap]
    have hP_sp : P.Splits := IsAlgClosed.splits P
    have hdeg_pos : 0 < P.roots.card := by
      rw [← hP_sp.natDegree_eq_card_roots, natDegree_map (algebraMap ℝ ℂ)]
      exact Nat.pos_of_ne_zero (derivative_ne_zero.mp hp')
    have hconj_roots : P.roots.map conj = P.roots := by
      have hmap_conj : P.map (conj : ℂ →+* ℂ) = P := by ext k; simp [P]
      have hrm := hP_sp.roots_map (conj : ℂ →+* ℂ)
      rw [hmap_conj] at hrm; exact hrm.symm
    have hlog0 : (P.roots.map fun r ↦ (z - r)⁻¹).sum = 0 := by
      have h := hP_sp.eval_derivative_div_eval_of_ne_zero hPz
      rw [hP'_eval, zero_div] at h; simpa [one_div] using h.symm
    have hpair0 : (P.roots.map fun r ↦ (z - r)⁻¹ + (z - conj r)⁻¹).sum = 0 := by
      rw [Multiset.sum_map_add, hlog0, zero_add]
      have hcomp : (P.roots.map fun r ↦ (z - conj r)⁻¹) =
          (P.roots.map conj).map fun r ↦ (z - r)⁻¹ := by rw [Multiset.map_map]; rfl
      rw [hcomp, hconj_roots, hlog0]
    by_contra! hno
    have him_sum0 : (P.roots.map fun r ↦ ((z - r)⁻¹ + (z - conj r)⁻¹).im).sum = 0 := by
      simpa [← Complex.imLm_coe, map_multiset_sum] using congrArg Complex.im hpair0
    set f : ℂ → ℝ := fun r ↦
      (‖z - (r.re : ℂ)‖ ^ 2 - r.im ^ 2) / ‖(z - r) * (z - conj r)‖ ^ 2
    have hzr_zc : ∀ r ∈ P.roots, z ≠ r ∧ z ≠ conj r := fun r hr ↦
      ⟨fun h ↦ hPz (h ▸ (mem_roots hP0).mp hr), fun h ↦
        hPz (h ▸ (mem_roots hP0).mp (hconj_roots ▸ Multiset.mem_map_of_mem _ hr))⟩
    have hf_eq :
        (P.roots.map fun r ↦ ((z - r)⁻¹ + (z - conj r)⁻¹).im) =
          P.roots.map fun r ↦ (-2 * z.im) * f r := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      rcases hzr_zc r hr with ⟨hzr, hzc⟩
      rw [(im_inv_sub_add_inv_sub_conj hzr hzc).2]; dsimp [f]; ring
    rw [hf_eq, Multiset.sum_map_mul_left] at him_sum0
    have hf_sum0 : (P.roots.map f).sum = 0 :=
      (mul_eq_zero.mp him_sum0).resolve_left (mul_ne_zero (by norm_num) hz_im)
    obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hdeg_pos
    have hf_pos : ∀ r ∈ P.roots, 0 < f r := fun r hr ↦ by
      have hr_set : r ∈ p.rootSet ℂ :=
        (mem_rootSet_of_ne hp).mpr (by rw [← eval_map_algebraMap]; exact (mem_roots hP0).mp hr)
      have hgt : |r.im| < ‖z - (r.re : ℂ)‖ := by
        simpa [Complex.mem_jensenDisk_iff] using hno r hr_set
      have hsq_lt : r.im ^ 2 < ‖z - (r.re : ℂ)‖ ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hgt (abs_nonneg r.im) (by decide : 2 ≠ 0)
      exact div_pos (sub_pos.mpr hsq_lt) (im_inv_sub_add_inv_sub_conj (hzr_zc r hr).1
        (hzr_zc r hr).2).1
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr₀
    have htail : 0 ≤ (t.map f).sum := Multiset.sum_nonneg fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨r, hr_t, rfl⟩
      exact (hf_pos r (ht ▸ Multiset.mem_cons_of_mem hr_t)).le
    rw [ht, Multiset.map_cons, Multiset.sum_cons] at hf_sum0
    linarith [hf_pos r₀ hr₀]

/-- **Jensen's Circle Theorem (`aeval` form)**: for every nonconstant real polynomial `p : ℝ[X]`
(`0 < p.degree`, equivalently `p.derivative ≠ 0`) and every non-real `z : ℂ` (`z.im ≠ 0`) with
`aeval z p.derivative = 0`, there exists `r ∈ p.rootSet ℂ` with `z ∈ Complex.jensenDisk r`. -/
theorem exists_mem_jensenDisk_of_aeval_derivative_eq_zero {p : ℝ[X]} (hp : 0 < p.degree)
    {z : ℂ} (hz_im : z.im ≠ 0) (hz : aeval z p.derivative = 0) :
    ∃ r ∈ p.rootSet ℂ, z ∈ Complex.jensenDisk r :=
  exists_mem_jensenDisk_of_mem_rootSet_derivative hz_im
    (mem_rootSet.mpr ⟨derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr hp).ne', hz⟩)

private lemma inv_one_add_le_re_inv_one_sub {w : ℂ} (hw1 : w ≠ 1) {k : ℝ} (hwk : ‖w‖ ≤ k)
    (hk1 : k ≤ 1) :
    (1 + k)⁻¹ ≤ ((1 - w)⁻¹).re := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hden_pos : 0 < ‖1 - w‖ ^ 2 := by positivity
  have hw_le1 : ‖w‖ ≤ 1 := hwk.trans hk1
  have hre_le : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
  have h1_re : ((1 - w)⁻¹).re = (1 - w.re) / ‖1 - w‖ ^ 2 := by
    have hdiv : (1 - w)⁻¹ = conj (1 - w) / ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : (1 - w) * conj (1 - w) = ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hconj_ne : conj (1 - w) ≠ 0 := star_ne_zero.mpr h1w
      rw [← hmul, inv_eq_one_div, ← mul_div_mul_right 1 (1 - w) hconj_ne, one_mul]
    rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    simp [div_eq_mul_inv, mul_comm]
  have h1w_sq : ‖1 - w‖ ^ 2 ≤ 1 - 2 * w.re + ‖w‖ ^ 2 := by
    have hws : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]; linarith
  have hineq : ‖1 - w‖ ^ 2 ≤ (1 - w.re) * (1 + ‖w‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw_le1) (by linarith : 0 ≤ ‖w‖ + w.re)]
  have hstep1 : (1 + ‖w‖)⁻¹ ≤ ((1 - w)⁻¹).re := by
    rw [h1_re, inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]; linarith
  exact (inv_anti₀ (by positivity) (by linarith)).trans hstep1

/-- **Pointwise Turán–Malik Inverse Derivative Inequality**: if `p : ℂ[X]` is nonzero with
`0 ≤ k ≤ 1` and every complex root `r` of `p` satisfies `‖r‖ ≤ k`, then for every `z : ℂ` on
the unit circle (`‖z‖ = 1`),
`(p.natDegree : ℝ) * ‖p.eval z‖ ≤ (1 + k) * ‖p.derivative.eval z‖`. -/
theorem natDegree_mul_norm_eval_le_of_norm_rootSet_le {p : ℂ[X]} (hp : p ≠ 0) {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hr : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    (p.natDegree : ℝ) * ‖p.eval z‖ ≤ (1 + k) * ‖p.derivative.eval z‖ := by
  by_cases hdeg0 : p.natDegree = 0
  · simp only [hdeg0, Nat.cast_zero, zero_mul]; positivity
  · by_cases hpz : p.eval z = 0
    · simp only [hpz, norm_zero, mul_zero]; positivity
    · have hp_sp : p.Splits := IsAlgClosed.splits p
      have hz_ne : z ≠ 0 := by rintro rfl; simp at hz
      have hconj_z : conj z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
      have hlog : z * (p.derivative.eval z / p.eval z) =
          (p.roots.map fun r ↦ (1 - conj z * r)⁻¹).sum := by
        rw [hp_sp.eval_derivative_div_eval_of_ne_zero hpz, ← Multiset.sum_map_mul_left]
        congr 1
        refine Multiset.map_congr rfl fun r hr_mem ↦ ?_
        have hzr : z - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hpz (h ▸ (mem_roots hp).mp hr_mem)
        have hrel : z - r = z * (1 - conj z * r) := by linear_combination r * hconj_z
        have h1w : 1 - conj z * r ≠ 0 := fun h ↦ hzr (by rw [hrel, h, mul_zero])
        rw [hrel]; field_simp [hz_ne, h1w]
      have hre_eq : ((z * (p.derivative.eval z / p.eval z))).re =
          (p.roots.map fun r ↦ ((1 - conj z * r)⁻¹).re).sum := by
        simpa [← Complex.reLm_coe, map_multiset_sum] using congrArg Complex.re hlog
      have hre_sum :
          (p.natDegree : ℝ) * (1 + k)⁻¹ ≤ ((z * (p.derivative.eval z / p.eval z))).re := by
        rw [hre_eq, hp_sp.natDegree_eq_card_roots]
        have hbound : ∀ x ∈ p.roots, (1 + k)⁻¹ ≤ ((1 - conj z * x)⁻¹).re := by
          intro r hr_mem
          have hr_set : r ∈ p.rootSet ℂ :=
            (mem_rootSet_of_ne hp).mpr (by simpa using (mem_roots hp).mp hr_mem)
          have hw_norm : ‖conj z * r‖ ≤ k := by
            rw [norm_mul, Complex.norm_conj, hz, one_mul]; exact hr r hr_set
          have hw_ne1 : conj z * r ≠ 1 := fun h1 ↦ hpz <| by
            have : z = r := by
              calc
                z = z * (conj z * r) := by rw [h1, mul_one]
                _ = (conj z * z) * r := by ring
                _ = r := by rw [hconj_z, one_mul]
            exact this ▸ (mem_roots hp).mp hr_mem
          exact inv_one_add_le_re_inv_one_sub hw_ne1 hw_norm hk1
        simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using
          Multiset.sum_map_le_sum_map (fun _ ↦ (1 + k)⁻¹)
            (fun r ↦ ((1 - conj z * r)⁻¹).re) hbound
      have hnorm_ge :
          ((z * (p.derivative.eval z / p.eval z))).re ≤
            ‖p.derivative.eval z‖ / ‖p.eval z‖ :=
        (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_div, hz, one_mul])
      have hratio := hre_sum.trans hnorm_ge
      have hk_pos : 0 < 1 + k := by linarith
      rw [le_div_iff₀ (norm_pos_iff.mpr hpz)] at hratio
      calc
        (p.natDegree : ℝ) * ‖p.eval z‖
            = (1 + k) * ((p.natDegree : ℝ) * (1 + k)⁻¹ * ‖p.eval z‖) := by
              field_simp [hk_pos.ne']
        _ ≤ (1 + k) * ‖p.derivative.eval z‖ := mul_le_mul_of_nonneg_left hratio hk_pos.le

private lemma bddAbove_norm_eval_sphere (q : ℂ[X]) :
    BddAbove ((fun z : ℂ ↦ ‖q.eval z‖) '' Metric.sphere (0 : ℂ) 1) :=
  (isCompact_sphere (0 : ℂ) 1).bddAbove_image (continuous_norm.comp q.continuous).continuousOn

private lemma sSup_norm_eval_sphere_nonneg (q : ℂ[X]) :
    0 ≤ sSup ((fun z : ℂ ↦ ‖q.eval z‖) '' Metric.sphere (0 : ℂ) 1) :=
  le_trans (norm_nonneg (q.eval 1)) (le_csSup (bddAbove_norm_eval_sphere q) ⟨1, by simp, rfl⟩)

/-- **Uniform Turán–Malik Inverse Derivative Inequality on the Unit Circle**: if `p : ℂ[X]` is
nonzero with `0 ≤ k ≤ 1` and every complex root `r` of `p` satisfies `‖r‖ ≤ k`, then
`(p.natDegree : ℝ) * sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) ≤
(1 + k) * sSup ((fun z : ℂ ↦ ‖p.derivative.eval z‖) '' Metric.sphere 0 1)`. -/
theorem natDegree_mul_sSup_norm_eval_sphere_le_of_norm_rootSet_le {p : ℂ[X]} (hp : p ≠ 0)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hr : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ k) :
    (p.natDegree : ℝ) * sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere (0 : ℂ) 1) ≤
      (1 + k) * sSup ((fun z : ℂ ↦ ‖p.derivative.eval z‖) '' Metric.sphere (0 : ℂ) 1) := by
  by_cases hn0 : p.natDegree = 0
  · rw [hn0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by linarith) (sSup_norm_eval_sphere_nonneg p.derivative)
  · have hn_pos : (0 : ℝ) < p.natDegree := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [← le_div_iff₀' hn_pos]
    refine csSup_le ⟨‖p.eval 1‖, 1, by simp, rfl⟩ ?_
    rintro _ ⟨z, hz_mem, rfl⟩
    rw [le_div_iff₀' hn_pos]
    exact (natDegree_mul_norm_eval_le_of_norm_rootSet_le hp hk0 hk1 hr
      (by simpa using hz_mem)).trans
      (mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_norm_eval_sphere p.derivative) ⟨z, hz_mem, rfl⟩) (by linarith))

/-- **Pointwise Turán Inequality (`k = 1`)**: if `p : ℂ[X]` is nonzero and all complex roots `r`
of `p` satisfy `‖r‖ ≤ 1`, then `(p.natDegree : ℝ) * ‖p.eval z‖ ≤ 2 * ‖p.derivative.eval z‖` on
`‖z‖ = 1`. -/
theorem natDegree_mul_norm_eval_le_two_mul_norm_eval_derivative {p : ℂ[X]} (hp : p ≠ 0)
    (hr : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    (p.natDegree : ℝ) * ‖p.eval z‖ ≤ 2 * ‖p.derivative.eval z‖ := by
  simpa [one_add_one_eq_two] using
    natDegree_mul_norm_eval_le_of_norm_rootSet_le hp zero_le_one le_rfl hr hz

/-- **Turán's Inequality on the Unit Circle**: if `p : ℂ[X]` is nonzero and all complex roots `r`
of `p` satisfy `‖r‖ ≤ 1`, then `(p.natDegree : ℝ) / 2 * ‖p‖_{𝕋} ≤ ‖p'‖_{𝕋}`. -/
theorem natDegree_div_two_mul_sSup_norm_eval_sphere_le {p : ℂ[X]} (hp : p ≠ 0)
    (hr : ∀ r ∈ p.rootSet ℂ, ‖r‖ ≤ 1) :
    (p.natDegree : ℝ) / 2 * sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere (0 : ℂ) 1) ≤
      sSup ((fun z : ℂ ↦ ‖p.derivative.eval z‖) '' Metric.sphere (0 : ℂ) 1) := by
  linarith [natDegree_mul_sSup_norm_eval_sphere_le_of_norm_rootSet_le hp zero_le_one le_rfl hr]

private lemma sSup_norm_eval_C_mul_X_add_one_pow_sphere (a : ℂ) (m : ℕ) :
    sSup ((fun z : ℂ ↦ ‖(C a * (X + 1 : ℂ[X]) ^ m).eval z‖) '' Metric.sphere (0 : ℂ) 1) =
      ‖a‖ * (2 : ℝ) ^ m := by
  set q : ℂ[X] := C a * (X + 1) ^ m
  refine le_antisymm (csSup_le ⟨‖q.eval 1‖, 1, by simp, rfl⟩ ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hzn : ‖z‖ = 1 := by simpa using hz
    simp only [q, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le z 1).trans_eq (by rw [hzn, norm_one]; norm_num)) m)
      (norm_nonneg a)
  · rw [← show ‖q.eval 1‖ = ‖a‖ * (2 : ℝ) ^ m by simp [q, one_add_one_eq_two]]
    exact le_csSup (bddAbove_norm_eval_sphere q) ⟨1, by simp, rfl⟩

/-- On `Metric.sphere (0 : ℂ) 1`, `‖((X + 1) ^ n).eval z‖` has supremum `2 ^ n`. -/
theorem sSup_norm_eval_X_add_one_pow_sphere (n : ℕ) :
    sSup ((fun z : ℂ ↦ ‖((X + 1 : ℂ[X]) ^ n).eval z‖) '' Metric.sphere (0 : ℂ) 1) =
      (2 : ℝ) ^ n := by
  simpa using sSup_norm_eval_C_mul_X_add_one_pow_sphere 1 n

/-- On `Metric.sphere (0 : ℂ) 1`, `((X + 1) ^ n).derivative` has supremum `n * 2 ^ (n - 1)`. -/
theorem sSup_norm_eval_derivative_X_add_one_pow_sphere (n : ℕ) :
    sSup ((fun z : ℂ ↦ ‖(((X + 1 : ℂ[X]) ^ n).derivative).eval z‖) ''
      Metric.sphere (0 : ℂ) 1) = (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
  have hderiv : ((X + 1 : ℂ[X]) ^ n).derivative = C (n : ℂ) * (X + 1) ^ (n - 1) := by
    simpa using derivative_X_add_C_pow (1 : ℂ) n
  simpa [hderiv] using sSup_norm_eval_C_mul_X_add_one_pow_sphere (n : ℂ) (n - 1)

/-- Sharpness witness for Turán's inequality: for `p = (X + 1) ^ n : ℂ[X]`, all roots of `p` lie
in the closed unit disk (`r = -1` when `1 ≤ n`), and
`‖p'‖_{𝕋} = (n / 2) * ‖p‖_{𝕋}` holds with exact equality for every `n : ℕ`. -/
theorem turan_sharp_X_add_one_pow (n : ℕ) :
    (∀ r ∈ ((X + 1 : ℂ[X]) ^ n).rootSet ℂ, ‖r‖ ≤ 1) ∧
      sSup ((fun z : ℂ ↦ ‖(((X + 1 : ℂ[X]) ^ n).derivative).eval z‖) ''
        Metric.sphere (0 : ℂ) 1) =
        (n : ℝ) / 2 *
          sSup ((fun z : ℂ ↦ ‖((X + 1 : ℂ[X]) ^ n).eval z‖) '' Metric.sphere (0 : ℂ) 1) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have hp0 : ((X + 1 : ℂ[X]) ^ n) ≠ 0 := pow_ne_zero n (by simpa using X_add_C_ne_zero (1 : ℂ))
    rw [mem_rootSet_of_ne hp0, coe_aeval_eq_eval, eval_pow, eval_add, eval_X, eval_one] at hr
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hr
    · simp [eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff hn0).mp hr)]
  · rw [sSup_norm_eval_derivative_X_add_one_pow_sphere, sSup_norm_eval_X_add_one_pow_sphere]
    rcases n with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Concrete non-vacuity witness for Jensen's circle theorem on
`p = (X ^ 2 + 1) * (X ^ 2 + 4) : ℝ[X]`: at `z = √(5 / 2) * I`, `z` is a non-real critical point of
`p` (`z ∈ p.derivative.rootSet ℂ`), `z` lies strictly outside `Complex.jensenDisk I`, and `z`
belongs to `Complex.jensenDisk (2 * I)`. -/
theorem jensen_witness_quartic :
    let p : ℝ[X] := (X ^ 2 + 1) * (X ^ 2 + C 4)
    let z : ℂ := ((Real.sqrt (5 / 2) : ℝ) : ℂ) * Complex.I
    0 < p.degree ∧ z.im ≠ 0 ∧ z ∈ p.derivative.rootSet ℂ ∧
      Complex.I ∈ p.rootSet ℂ ∧ z ∉ Complex.jensenDisk Complex.I ∧
      (2 * Complex.I) ∈ p.rootSet ℂ ∧ z ∈ Complex.jensenDisk (2 * Complex.I) := by
  intro p z
  have hsqrt_pos : 0 < Real.sqrt (5 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have hev : p.eval 0 = 0 := by simp [h0]
    norm_num [p] at hev
  have hp_deg : 0 < p.degree := by
    have h01 : p.eval 0 ≠ p.eval 1 := by norm_num [p]
    exact not_le.mp fun hle ↦ h01 (by rw [eq_C_of_degree_le_zero hle]; simp)
  have hz_im : z.im ≠ 0 := (show z.im = Real.sqrt (5 / 2) by simp [z]) ▸ hsqrt_pos.ne'
  have hz_sq : z ^ 2 = -(5 / 2 : ℂ) := by
    rw [show z ^ 2 = ((Real.sqrt (5 / 2) ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 by simp [z, mul_pow],
      Real.sq_sqrt (by norm_num), Complex.I_sq]; norm_num
  have hcrit_ev : aeval z p.derivative = 0 := by
    dsimp [p]
    rw [derivative_mul, derivative_add, derivative_add, derivative_X_sq, derivative_one,
      derivative_C, add_zero]
    simp only [map_add, map_mul, map_pow, aeval_X, map_one, aeval_C]
    rw [show (algebraMap ℝ ℂ) 2 = 2 by norm_num, show (algebraMap ℝ ℂ) 4 = 4 by norm_num]
    linear_combination (4 * z) * hz_sq
  have hcrit : z ∈ p.derivative.rootSet ℂ :=
    mem_rootSet.mpr
      ⟨derivative_ne_zero.mpr (natDegree_pos_iff_degree_pos.mpr hp_deg).ne', hcrit_ev⟩
  have hI_mem : Complex.I ∈ p.rootSet ℂ := by rw [mem_rootSet_of_ne hp_ne]; simp [p, Complex.I_sq]
  have h2I_mem : (2 * Complex.I) ∈ p.rootSet ℂ := by
    rw [mem_rootSet_of_ne hp_ne]
    simp only [p, map_mul, map_add, map_pow, aeval_X, aeval_one, aeval_C]
    rw [show (algebraMap ℝ ℂ) 4 = 4 by norm_num,
      show (2 * Complex.I) ^ 2 = -4 by rw [mul_pow, Complex.I_sq]; norm_num]; norm_num
  have hz_norm : ‖z‖ = Real.sqrt (5 / 2) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hnot_I : z ∉ Complex.jensenDisk Complex.I := by
    rw [Complex.mem_jensenDisk_iff]
    simp only [Complex.I_re, Complex.ofReal_zero, sub_zero, Complex.I_im, abs_one, hz_norm, not_le]
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hmem_2I : z ∈ Complex.jensenDisk (2 * Complex.I) := by
    rw [Complex.mem_jensenDisk_iff, show (2 * Complex.I).re = 0 by simp,
      show |(2 * Complex.I).im| = 2 by simp, Complex.ofReal_zero, sub_zero, hz_norm]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨hp_deg, hz_im, hcrit, hI_mem, hnot_I, h2I_mem, hmem_2I⟩

end JensenAndTuran

end Polynomial
