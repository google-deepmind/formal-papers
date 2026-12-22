module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Unitary Rational Functions on the Imaginary Axis

This module develops the algebraic and analytic foundation for $(n,n)$-rational functions that are
unitary along the imaginary axis $\mathrm{i}\mathbb{R}$, represented canonically via `RatFunc ℂ`.

## Main declarations

* `Polynomial.paraConj`: the paraconjugate ring endomorphism
  $p^\#(z) = \overline{p(-\bar{z})}$ on `R[X]` for any `[CommRing R] [StarRing R]`.
* `RatFunc.IsImagUnitary`: predicate asserting `‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ = 1` for
  all `x : ℝ`, together with quotient evaluation `RatFunc.eval_imag_eq` (`eval_imag_eq`), its
  algebraic characterization `RatFunc.isImagUnitary_iff_paraConj`, absence of imaginary-axis poles
  and zeros, degree equality `r.num.natDegree = r.denom.natDegree`, continuity/differentiability on
  `ℝ`, and the real-polynomial Cayley representation `RatFunc.IsImagUnitary.exists_realPoly_pair`.
* `RatFunc.unitaryRatSet`: the class $\mathcal{U}_n$ of unitary $(n,n)$-rational functions.
* `RatFunc.IsDegenerateOfDeg`: predicate characterizing $(n,n)$-rational functions admitting a
  lower-degree $(n-k,n-k)$ description ($k > 0$).
* `RatFunc.eq_of_eval_imag_eq` and `RatFunc.isImagUnitary_of_interp_exp_imag`: uniqueness of
  $(n,n)$-rational functions from $2n+1$ imaginary-axis values and unitarity of $(n,n)$-rational
  interpolants to $e^{\mathrm{i}\omega x}$ at $2n+1$ distinct real nodes.
* `RatFunc.IsImagSymmetric`: symmetry predicate $r(-z)^{-1} = r(z)$ for rational functions.
* Non-degenerate positive and negative witnesses (`RatFunc.isImagUnitary_one`,
  `RatFunc.cayleyUnit_mem_unitaryRatSet`, `RatFunc.not_isDegenerateOfDeg_cayleyUnit`,
  `RatFunc.isImagSymmetric_cayleyUnit`, `RatFunc.not_isImagUnitary_X`).

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial ComplexConjugate

namespace Polynomial

section ParaConj

variable {R : Type*} [CommRing R] [StarRing R]

private lemma coeff_comp_C_mul_X {S : Type*} [CommRing S] (a : S) (p : S[X]) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n c =>
      rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow, coeff_monomial]
      by_cases h : k = n
      · subst h; simp [mul_comm]
      · simp [h]

private lemma natDegree_comp_C_mul_X {S : Type*} [CommRing S] [IsDomain S]
    {a : S} (ha : a ≠ 0) (p : S[X]) :
    (p.comp (C a * X)).natDegree = p.natDegree := by
  have hdeg : (C a * X : S[X]).natDegree = 1 := by rw [natDegree_C_mul ha, natDegree_X]
  rw [natDegree_comp, hdeg, mul_one]

/-- The paraconjugate ring endomorphism `p ↦ (p.map (starRingEnd R)).comp (-X)` on `R[X]`,
representing `z ↦ star (p (-star z))`. -/
noncomputable def paraConj : R[X] →+* R[X] :=
  (compRingHom (-X)).comp (mapRingHom (starRingEnd R))

/-- Definitional unfolding of `Polynomial.paraConj`. -/
theorem paraConj_def :
    (paraConj : R[X] →+* R[X]) =
      (compRingHom (-X)).comp (mapRingHom (starRingEnd R)) := by rfl

/-- Pointwise evaluation of `Polynomial.paraConj` as `(p.map (starRingEnd R)).comp (-X)`. -/
theorem paraConj_apply (p : R[X]) :
    paraConj p = (p.map (starRingEnd R)).comp (-X) := by rfl

@[simp]
theorem paraConj_C (a : R) : paraConj (C a) = C (star a) := by
  simp [paraConj_apply, starRingEnd_apply]

@[simp]
theorem paraConj_X : paraConj (X : R[X]) = -X := by
  simp [paraConj_apply]

/-- Coefficient formula for `Polynomial.paraConj p`. -/
theorem coeff_paraConj (p : R[X]) (k : ℕ) :
    (paraConj p).coeff k = (-1 : R) ^ k * star (p.coeff k) := by
  rw [paraConj_apply, show (-X : R[X]) = C (-1 : R) * X by simp, coeff_comp_C_mul_X,
    coeff_map, starRingEnd_apply]

@[simp]
theorem paraConj_paraConj (p : R[X]) : paraConj (paraConj p) = p := by
  ext k
  rw [coeff_paraConj, coeff_paraConj, star_mul, star_pow, star_neg, star_one, star_star]
  have h1 : ((-1 : R) ^ k) * ((-1 : R) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ k * (p.coeff k * (-1 : R) ^ k)
      = ((-1 : R) ^ k * (-1 : R) ^ k) * p.coeff k := by ring
    _ = p.coeff k := by rw [h1, one_mul]

/-- `Polynomial.paraConj` is an involution on `R[X]`. -/
theorem paraConj_involutive : Function.Involutive (paraConj : R[X] → R[X]) :=
  paraConj_paraConj

/-- `Polynomial.paraConj` is injective on `R[X]`. -/
theorem paraConj_injective : Function.Injective (paraConj : R[X] → R[X]) :=
  paraConj_involutive.injective

@[simp]
theorem paraConj_inj {p q : R[X]} : paraConj p = paraConj q ↔ p = q :=
  paraConj_injective.eq_iff

@[simp]
theorem paraConj_eq_zero_iff {p : R[X]} : paraConj p = 0 ↔ p = 0 :=
  map_eq_zero_iff paraConj paraConj_injective

@[simp]
theorem support_paraConj (p : R[X]) : (paraConj p).support = p.support := by
  ext k
  simp only [mem_support_iff, coeff_paraConj, ne_eq]
  constructor
  · intro h hk; apply h; rw [hk, star_zero, mul_zero]
  · intro h hk
    have hm : (-1 : R) ^ k * ((-1 : R) ^ k * star (p.coeff k)) = 0 := by rw [hk, mul_zero]
    have h1 : ((-1 : R) ^ k) * ((-1 : R) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← mul_assoc, h1, one_mul, star_eq_zero] at hm
    exact h hm

@[simp]
theorem degree_paraConj (p : R[X]) : (paraConj p).degree = p.degree := by
  simp only [degree, support_paraConj]

@[simp]
theorem natDegree_paraConj (p : R[X]) : (paraConj p).natDegree = p.natDegree := by
  simp only [natDegree, degree_paraConj]

@[simp]
theorem eval_paraConj (p : R[X]) (z : R) :
    (paraConj p).eval z = star (p.eval (-star z)) := by
  rw [paraConj_apply, eval_comp, eval_neg, eval_X]
  change (p.map (starRingEnd R)).eval (-z) = starRingEnd R (p.eval₂ (RingHom.id R) (-star z))
  rw [hom_eval₂, RingHom.comp_id, map_neg, starRingEnd_apply, star_star, ← eval_map]

/-- Divisibility equivalence under `Polynomial.paraConj`. -/
theorem paraConj_dvd_paraConj_iff {p q : R[X]} :
    paraConj p ∣ paraConj q ↔ p ∣ q :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨paraConj d, by
      have := congrArg paraConj hd
      simpa only [paraConj_paraConj, map_mul] using this⟩,
    fun ⟨d, hd⟩ ↦ ⟨paraConj d, by rw [hd, map_mul]⟩⟩

end ParaConj

/-- Along the imaginary axis, `(paraConj p).eval (I * x)` equals `star (p.eval (I * x))`. -/
theorem eval_paraConj_I_mul (p : ℂ[X]) (x : ℝ) :
    (paraConj p).eval (Complex.I * x) = star (p.eval (Complex.I * x)) := by
  rw [eval_paraConj]
  congr 2
  simp [Complex.conj_ofReal]

end Polynomial

namespace RatFunc

open Polynomial

private lemma eq_zero_of_forall_eval_I_mul_eq_zero {p : ℂ[X]}
    (h : ∀ x : ℝ, p.eval (Complex.I * x) = 0) : p = 0 := by
  by_contra hp
  have hinj : Function.Injective (fun x : ℝ ↦ Complex.I * (x : ℂ)) := fun _ _ hxy ↦
    by simpa using congrArg Complex.im hxy
  have hinf : (Set.range (fun x : ℝ ↦ Complex.I * (x : ℂ))).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun x : ℝ ↦ Complex.I * (x : ℂ)) ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro z ⟨x, rfl⟩; simp [hp, h x]
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

/-- A rational function `r : RatFunc ℂ` is unitary along the imaginary axis if
`‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ = 1` for every real `x : ℝ`. -/
def IsImagUnitary (r : RatFunc ℂ) : Prop :=
  ∀ x : ℝ, ‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ = 1

/-- Definitional unfolding of `RatFunc.IsImagUnitary`. -/
theorem isImagUnitary_def (r : RatFunc ℂ) :
    r.IsImagUnitary = ∀ x : ℝ, ‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ = 1 := by rfl

/-- Unitary rational functions have unit modulus at every imaginary-axis point `i * x`. -/
theorem IsImagUnitary.norm_eval_imag {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    ‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ = 1 := hr x

/-- An imaginary-axis unitary rational function has no poles on `iℝ`. -/
theorem IsImagUnitary.denom_eval_imag_ne_zero {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    r.denom.eval (Complex.I * x) ≠ 0 := by
  intro h0
  have hn := hr x
  rw [RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero (by simpa using h0), norm_zero] at hn
  norm_num at hn

/-- An imaginary-axis unitary rational function has no zeros on `iℝ`. -/
theorem IsImagUnitary.num_eval_imag_ne_zero {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    r.num.eval (Complex.I * x) ≠ 0 := by
  intro h0
  have hn := hr x
  have hev : r.eval (RingHom.id ℂ) (Complex.I * x) = 0 := by simp [RatFunc.eval, h0]
  rw [hev, norm_zero] at hn
  norm_num at hn

/-- An imaginary-axis unitary rational function is nonzero. -/
theorem IsImagUnitary.ne_zero {r : RatFunc ℂ} (hr : r.IsImagUnitary) : r ≠ 0 := by
  intro h0
  have := hr.num_eval_imag_ne_zero 0
  simp [h0] at this

/-- Quotient evaluation of a rational function along `iℝ`. -/
theorem eval_imag_eq (r : RatFunc ℂ) (x : ℝ) :
    r.eval (RingHom.id ℂ) (Complex.I * x) =
      r.num.eval (Complex.I * x) / r.denom.eval (Complex.I * x) := by
  simp [RatFunc.eval]

/-- Algebraic paraconjugate characterization of unitarity along the imaginary axis:
`r` is imaginary-axis unitary iff `r.num * paraConj r.num = r.denom * paraConj r.denom`. -/
theorem isImagUnitary_iff_paraConj {r : RatFunc ℂ} :
    r.IsImagUnitary ↔ r.num * paraConj r.num = r.denom * paraConj r.denom := by
  constructor
  · intro hr
    refine sub_eq_zero.mp (eq_zero_of_forall_eval_I_mul_eq_zero fun x ↦ ?_)
    have hn : ‖r.num.eval (Complex.I * x) / r.denom.eval (Complex.I * x)‖ = 1 := by
      simpa [RatFunc.eval] using hr x
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hr.denom_eval_imag_ne_zero x))] at hn
    have hsq : (‖r.num.eval (Complex.I * x)‖ : ℂ) ^ 2 =
        (‖r.denom.eval (Complex.I * x)‖ : ℂ) ^ 2 := by rw [hn]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, eval_paraConj_I_mul,
      eval_paraConj_I_mul, Complex.star_def, Complex.mul_conj', Complex.mul_conj']
    exact sub_eq_zero.mpr hsq
  · intro heq x
    have hd0 : r.denom.eval (Complex.I * x) ≠ 0 := by
      intro hd
      have hprod := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * x)) heq
      rw [Polynomial.eval_mul, Polynomial.eval_mul, eval_paraConj_I_mul, hd, zero_mul,
        Complex.star_def, Complex.mul_conj'] at hprod
      norm_cast at hprod
      have hn0 : r.num.eval (Complex.I * x) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hprod)
      obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
      have h1 := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * x)) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hn0, hd, mul_zero, add_zero,
        Polynomial.eval_one] at h1
      exact zero_ne_one h1
    have hprod := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * x)) heq
    rw [Polynomial.eval_mul, Polynomial.eval_mul, eval_paraConj_I_mul, eval_paraConj_I_mul,
      Complex.star_def, Complex.mul_conj', Complex.mul_conj'] at hprod
    norm_cast at hprod
    have hnorm : ‖r.num.eval (Complex.I * x)‖ = ‖r.denom.eval (Complex.I * x)‖ := by
      nlinarith [norm_nonneg (r.num.eval (Complex.I * x)),
        norm_nonneg (r.denom.eval (Complex.I * x))]
    rw [RatFunc.eval, eval₂_eq_eval_map, map_id, eval₂_eq_eval_map, map_id, norm_div, hnorm,
      div_self (norm_ne_zero_iff.mpr hd0)]

/-- An imaginary-axis unitary rational function has equal numerator and denominator degrees. -/
theorem IsImagUnitary.natDegree_num_eq_denom {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    r.num.natDegree = r.denom.natDegree := by
  have heq := isImagUnitary_iff_paraConj.mp hr
  have hnum0 : r.num ≠ 0 := RatFunc.num_ne_zero hr.ne_zero
  have hden0 : r.denom ≠ 0 := r.denom_ne_zero
  have h1 := congrArg Polynomial.natDegree heq
  rw [natDegree_mul hnum0 (by simp [hnum0]), natDegree_mul hden0 (by simp [hden0]),
    natDegree_paraConj, natDegree_paraConj] at h1
  omega

/-- Restriction of an imaginary-axis unitary rational function to `iℝ` is continuous. -/
theorem IsImagUnitary.continuous_eval_imag {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Continuous (fun x : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * x)) := by
  have hfun : (fun x : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * x)) =
      fun x : ℝ ↦ r.num.eval (Complex.I * x) / r.denom.eval (Complex.I * x) := by
    ext x; simp [RatFunc.eval]
  rw [hfun]
  exact (r.num.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).div
    (r.denom.continuous.comp (continuous_const.mul Complex.continuous_ofReal))
    hr.denom_eval_imag_ne_zero

/-- Restriction of an imaginary-axis unitary rational function to `iℝ` is `ℝ`-differentiable. -/
theorem IsImagUnitary.differentiable_eval_imag {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Differentiable ℝ (fun x : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * x)) := by
  have hfun : (fun x : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * x)) =
      fun x : ℝ ↦ r.num.eval (Complex.I * x) / r.denom.eval (Complex.I * x) := by
    ext x; simp [RatFunc.eval]
  rw [hfun]
  have hlin : Differentiable ℝ (fun x : ℝ ↦ Complex.I * (x : ℂ)) :=
    Complex.ofRealCLM.differentiable.const_mul Complex.I
  exact ((r.num.differentiable.restrictScalars ℝ).comp hlin).div
    ((r.denom.differentiable.restrictScalars ℝ).comp hlin) hr.denom_eval_imag_ne_zero

@[simp]
theorem isImagUnitary_one : IsImagUnitary (1 : RatFunc ℂ) := fun _ ↦ by simp

/-- Any unimodular constant rational function is imaginary-axis unitary. -/
theorem isImagUnitary_C_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    IsImagUnitary (RatFunc.C c) := fun _ ↦ by simpa using hc

/-- Evaluation of `r⁻¹` at `i * x` for an imaginary-axis unitary rational function. -/
theorem IsImagUnitary.eval_inv_imag {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    r⁻¹.eval (RingHom.id ℂ) (Complex.I * x) =
      (r.eval (RingHom.id ℂ) (Complex.I * x))⁻¹ := by
  have h1 : (r⁻¹ : RatFunc ℂ) = algebraMap _ _ r.denom / algebraMap _ _ r.num := by
    conv_lhs => rw [← RatFunc.num_div_denom r, inv_div]
  have hn0 : r.num.eval (Complex.I * x) ≠ 0 := hr.num_eval_imag_ne_zero x
  have hd0' : r⁻¹.denom.eval (Complex.I * x) ≠ 0 := fun h0 ↦
    hn0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd r) h0)
  have hmul : r⁻¹.num * r.num = r.denom * r⁻¹.denom := by
    simpa [mul_comm] using
      (RatFunc.num_mul_eq_mul_denom_iff (RatFunc.num_ne_zero hr.ne_zero)).mpr h1
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * x)) hmul
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at hev
  rw [RatFunc.eval, eval₂_eq_eval_map, map_id, eval₂_eq_eval_map, map_id,
    RatFunc.eval, eval₂_eq_eval_map, map_id, eval₂_eq_eval_map, map_id, inv_div]
  exact (div_eq_div_iff hd0' hn0).mpr hev

/-- Closure of `RatFunc.IsImagUnitary` under inversion. -/
theorem IsImagUnitary.inv {r : RatFunc ℂ} (hr : r.IsImagUnitary) : r⁻¹.IsImagUnitary := fun x ↦ by
  rw [hr.eval_inv_imag x, norm_inv, hr x, inv_one]

/-- Closure of `RatFunc.IsImagUnitary` under multiplication. -/
theorem IsImagUnitary.mul {r₁ r₂ : RatFunc ℂ} (h₁ : r₁.IsImagUnitary) (h₂ : r₂.IsImagUnitary) :
    (r₁ * r₂).IsImagUnitary := by
  intro x
  have hd1 := h₁.denom_eval_imag_ne_zero x
  have hd2 := h₂.denom_eval_imag_ne_zero x
  have hd12 : (r₁ * r₂).denom.eval (Complex.I * x) ≠ 0 := fun h0 ↦ by
    have hm := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r₁ r₂) h0
    rw [Polynomial.eval_mul] at hm
    exact mul_ne_zero hd1 hd2 hm
  have hm := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * x)) (RatFunc.num_denom_mul r₁ r₂)
  simp only [Polynomial.eval_mul] at hm
  have hev : (r₁ * r₂).eval (RingHom.id ℂ) (Complex.I * x) =
      r₁.eval (RingHom.id ℂ) (Complex.I * x) * r₂.eval (RingHom.id ℂ) (Complex.I * x) := by
    simp only [RatFunc.eval, eval₂_eq_eval_map, map_id, div_mul_div_comm]
    exact (div_eq_div_iff hd12 (mul_ne_zero hd1 hd2)).mpr hm
  rw [hev, norm_mul, h₁ x, h₂ x, one_mul]

/-- The class `U_n` of unitary `(n,n)`-rational functions: rational functions `r : RatFunc ℂ`
whose reduced numerator and denominator have degree at most `n` and satisfy `r.IsImagUnitary`. -/
def unitaryRatSet (n : ℕ) : Set (RatFunc ℂ) :=
  {r | r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n ∧ r.IsImagUnitary}

@[simp]
theorem mem_unitaryRatSet_iff {n : ℕ} {r : RatFunc ℂ} :
    r ∈ unitaryRatSet n ↔ r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n ∧ r.IsImagUnitary := by
  rfl

/-- Inclusion `unitaryRatSet m ⊆ unitaryRatSet n` for `m ≤ n`. -/
theorem unitaryRatSet_mono {m n : ℕ} (hmn : m ≤ n) :
    unitaryRatSet m ⊆ unitaryRatSet n := fun _ hr ↦
  ⟨hr.1.trans hmn, hr.2.1.trans hmn, hr.2.2⟩

/-- The constant function `1` lies in `unitaryRatSet n` for all `n`. -/
theorem one_mem_unitaryRatSet (n : ℕ) : (1 : RatFunc ℂ) ∈ unitaryRatSet n := by
  simp [unitaryRatSet]

/-- Every unimodular constant lies in `unitaryRatSet n`. -/
theorem C_mem_unitaryRatSet {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) :
    RatFunc.C c ∈ unitaryRatSet n := by
  refine ⟨?_, ?_, isImagUnitary_C_of_norm_eq_one hc⟩ <;> simp

/-- A quotient of polynomials of degree at most `n` that is unitary on `iℝ` belongs to
`unitaryRatSet n`. -/
theorem mem_unitaryRatSet_of_poly_div {n : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hq0 : q ≠ 0) (hu : (algebraMap ℂ[X] ℂ⟮X⟯ p /
      algebraMap ℂ[X] ℂ⟮X⟯ q).IsImagUnitary) :
    algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q ∈ unitaryRatSet n := by
  refine ⟨?_, ?_, hu⟩
  · have hp0 : p ≠ 0 := by
      intro h0
      have hu0 := hu
      rw [h0, map_zero, zero_div] at hu0
      exact hu0.ne_zero rfl
    exact (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd p hq0) hp0).trans hp
  · exact (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq0).trans hq

/-- An `(n,n)`-rational function `r` is degenerate if it can be represented with numerator and
denominator degrees at most `n - k` for some `k > 0` (`k ≤ n`). -/
def IsDegenerateOfDeg (n : ℕ) (r : RatFunc ℂ) : Prop :=
  ∃ k > 0, k ≤ n ∧ r.num.natDegree ≤ n - k ∧ r.denom.natDegree ≤ n - k

/-- Definitional characterization of `RatFunc.IsDegenerateOfDeg`. -/
theorem isDegenerateOfDeg_iff {n : ℕ} {r : RatFunc ℂ} :
    IsDegenerateOfDeg n r ↔
      ∃ k > 0, k ≤ n ∧ r.num.natDegree ≤ n - k ∧ r.denom.natDegree ≤ n - k := by rfl

/-- No rational function is degenerate in degree `0`. -/
theorem not_isDegenerateOfDeg_zero (r : RatFunc ℂ) : ¬ IsDegenerateOfDeg 0 r := by
  rintro ⟨k, hk0, hkn, _⟩; omega

/-- For `0 < n`, degeneracy of an `(n,n)`-rational function is strict degree `< n`. -/
theorem isDegenerateOfDeg_iff_lt {n : ℕ} (hn : 0 < n) {r : RatFunc ℂ}
    (hr : r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n) :
    IsDegenerateOfDeg n r ↔ r.num.natDegree < n ∧ r.denom.natDegree < n :=
  ⟨fun ⟨k, hk0, hkn, h1, h2⟩ ↦ ⟨by omega, by omega⟩,
   fun ⟨h1, h2⟩ ↦ ⟨1, zero_lt_one, hn, by omega, by omega⟩⟩

/-- Non-degeneracy in `unitaryRatSet n` is equivalent to attaining exact degree `(n, n)`. -/
theorem IsImagUnitary.not_isDegenerateOfDeg_iff {n : ℕ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryRatSet n) :
    ¬ IsDegenerateOfDeg n r ↔ r.num.natDegree = n ∧ r.denom.natDegree = n := by
  rcases hr with ⟨hnum_le, hden_le, hu⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ ⟨Nat.eq_zero_of_le_zero hnum_le, Nat.eq_zero_of_le_zero hden_le⟩,
      fun _ ↦ not_isDegenerateOfDeg_zero r⟩
  · rw [isDegenerateOfDeg_iff_lt hn ⟨hnum_le, hden_le⟩, hu.natDegree_num_eq_denom]
    omega

/-- The real-polynomial Cayley representation of any imaginary-axis unitary rational function `r`:
there exist a phase angle `θ : ℝ` and coprime real polynomials `A, B : ℝ[X]` of degrees at most
`r.num.natDegree` (with at least one attaining `r.num.natDegree`), satisfying `A(x)^2 + B(x)^2 > 0`
and `r(i x) = exp (i θ) * (A(x) + i B(x)) / (A(x) - i B(x))` for all `x : ℝ`. -/
theorem IsImagUnitary.exists_realPoly_pair {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    ∃ (θ : ℝ) (A B : ℝ[X]),
      A.natDegree ≤ r.num.natDegree ∧
      B.natDegree ≤ r.num.natDegree ∧
      (A.natDegree = r.num.natDegree ∨ B.natDegree = r.num.natDegree) ∧
      IsCoprime A B ∧
      (∀ x : ℝ, 0 < A.eval x ^ 2 + B.eval x ^ 2) ∧
      (∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) =
        Complex.exp (Complex.I * θ) *
          ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
           (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ)))) := by
  classical
  set p : ℂ[X] := r.num
  set q : ℂ[X] := r.denom
  have heq : p * paraConj p = q * paraConj q := isImagUnitary_iff_paraConj.mp hr
  have hcop : IsCoprime p q := r.isCoprime_num_denom
  have hp_dvd : p ∣ paraConj q := hcop.dvd_of_dvd_mul_left ⟨paraConj p, by rw [heq, mul_comm]⟩
  have hq_dvd : q ∣ paraConj p :=
    hcop.symm.dvd_of_dvd_mul_left ⟨paraConj q, by rw [← heq, mul_comm]⟩
  have hp'_dvd : paraConj p ∣ q := by
    simpa only [paraConj_paraConj] using paraConj_dvd_paraConj_iff.mpr hp_dvd
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hp'_dvd hq_dvd
  obtain ⟨c, -, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hqc : q = Polynomial.C c * paraConj p := by rw [← hu, ← hc_eq, mul_comm]
  have hc0 : c ≠ 0 := fun h0 ↦
    r.denom_ne_zero (show q = 0 by rw [hqc, h0, map_zero, zero_mul])
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hr.ne_zero
  have hpp0 : p * paraConj p ≠ 0 := mul_ne_zero hp0 (by simp [hp0])
  have hc_norm : ‖c‖ = 1 := by
    have h1 : p * paraConj p = Polynomial.C (c * star c) * (p * paraConj p) := by
      calc p * paraConj p = q * paraConj q := heq
        _ = (Polynomial.C c * paraConj p) * (Polynomial.C (star c) * p) := by
            rw [hqc, map_mul, paraConj_C, paraConj_paraConj]
        _ = Polynomial.C (c * star c) * (p * paraConj p) := by rw [map_mul]; ring
    have h2 : Polynomial.C (c * star c) = (1 : ℂ[X]) :=
      mul_right_cancel₀ hpp0 (by rw [one_mul]; exact h1.symm)
    have h3 := congrArg (fun f : ℂ[X] ↦ f.coeff 0) h2
    simp only [coeff_C_zero, AddMonoidAlgebra.coeff_one_zero (M := ℕ)] at h3
    rw [Complex.star_def, Complex.mul_conj'] at h3
    norm_cast at h3
    nlinarith [norm_nonneg c]
  have hc_inv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc_norm, inv_one]
  set θ : ℝ := Complex.arg c⁻¹
  have hexp_θ : Complex.exp (Complex.I * θ) = c⁻¹ := by
    have h := Complex.norm_mul_exp_arg_mul_I c⁻¹
    rw [hc_inv_norm, Complex.ofReal_one, one_mul] at h
    simpa [θ, mul_comm] using h
  set P₀ : ℂ[X] := p.comp (Polynomial.C Complex.I * Polynomial.X)
  let A : ℝ[X] := ∑ k ∈ Finset.range (P₀.natDegree + 1), Polynomial.monomial k (P₀.coeff k).re
  let B : ℝ[X] := ∑ k ∈ Finset.range (P₀.natDegree + 1), Polynomial.monomial k (P₀.coeff k).im
  have hAB_coeff : ∀ (f : ℂ → ℝ) (_ : f 0 = 0) (k : ℕ),
      (∑ b ∈ Finset.range (P₀.natDegree + 1), Polynomial.monomial b (f (P₀.coeff b))).coeff k =
        f (P₀.coeff k) := fun f hf k ↦ by
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), hf]
  have hA_coeff : ∀ k : ℕ, A.coeff k = (P₀.coeff k).re := hAB_coeff Complex.re Complex.zero_re
  have hB_coeff : ∀ k : ℕ, B.coeff k = (P₀.coeff k).im :=
    hAB_coeff Complex.im Complex.zero_im
  have hP₀_deg : P₀.natDegree = p.natDegree :=
    Polynomial.natDegree_comp_C_mul_X Complex.I_ne_zero p
  have hA_deg : A.natDegree ≤ p.natDegree := by
    rw [← hP₀_deg]
    exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hA_coeff, coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]
  have hB_deg : B.natDegree ≤ p.natDegree := by
    rw [← hP₀_deg]
    exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hB_coeff, coeff_eq_zero_of_natDegree_lt hk, Complex.zero_im]
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ hr.num_eval_imag_ne_zero 0 (by
    have h := congrArg (fun f : ℂ[X] ↦ f.eval 0) h0
    simp only [P₀, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, Polynomial.eval_zero] at h
    simpa using h)
  have hAB_deg : A.natDegree = p.natDegree ∨ B.natDegree = p.natDegree := by
    have hlc : P₀.coeff P₀.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP₀_ne
    have hre_or_im : (P₀.coeff P₀.natDegree).re ≠ 0 ∨ (P₀.coeff P₀.natDegree).im ≠ 0 := by
      by_contra! hboth
      exact hlc (Complex.ext hboth.1 hboth.2)
    rcases hre_or_im with hre | him
    · left
      have hle : P₀.natDegree ≤ A.natDegree :=
        le_natDegree_of_ne_zero (by rw [hA_coeff]; exact hre)
      omega
    · right
      have hle : P₀.natDegree ≤ B.natDegree :=
        le_natDegree_of_ne_zero (by rw [hB_coeff]; exact him)
      omega
  have hP₀_eq :
      A.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ) = P₀ := by
    ext k
    simp only [coeff_add, coeff_map, Complex.coe_algebraMap, coeff_C_mul, hA_coeff, hB_coeff]
    simp [mul_comm Complex.I]
  have hP₀_conj_eq :
      A.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ) =
        (paraConj p).comp (Polynomial.C Complex.I * Polynomial.X) := by
    ext k
    simp only [coeff_sub, coeff_map, Complex.coe_algebraMap, coeff_C_mul,
      hA_coeff, hB_coeff, Polynomial.coeff_comp_C_mul_X, coeff_paraConj]
    have hstar : ((P₀.coeff k).re : ℂ) - Complex.I * ((P₀.coeff k).im : ℂ) =
        star (P₀.coeff k) := by apply Complex.ext <;> simp
    have hi : star (Complex.I ^ k) = Complex.I ^ k * (-1 : ℂ) ^ k := by
      calc star (Complex.I ^ k) = (star Complex.I) ^ k := by rw [star_pow]
        _ = (-Complex.I) ^ k := by simp
        _ = ((-1 : ℂ) * Complex.I) ^ k := by ring_nf
        _ = Complex.I ^ k * (-1 : ℂ) ^ k := by rw [mul_pow]; ring
    rw [hstar, show P₀.coeff k = Complex.I ^ k * p.coeff k from
      Polynomial.coeff_comp_C_mul_X _ _ k, star_mul, hi]
    ring
  have hcopAB : IsCoprime A B := by
    refine EuclideanDomain.gcd_isUnit_iff.mp ?_
    by_contra hnu
    set d := EuclideanDomain.gcd A B
    have hd_ne : d ≠ 0 := fun hd0 ↦ hP₀_ne (by
      have hA0 : A = 0 := zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_left A B)
      have hB0 : B = 0 := zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_right A B)
      rw [← hP₀_eq, hA0, hB0]; simp)
    have hdeg_pos : 0 < (d.map (algebraMap ℝ ℂ)).degree := by
      have hnat_pos : 0 < d.natDegree := by
        by_contra h0
        have hd_eq : d = Polynomial.C (d.coeff 0) :=
          eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
        have hc0' : d.coeff 0 ≠ 0 := fun hc ↦ hd_ne (by rw [hd_eq, hc, map_zero])
        exact hnu (hd_eq ▸ isUnit_C.mpr hc0'.isUnit)
      rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact natDegree_pos_iff_degree_pos.mp hnat_pos
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
    have hzA : (A.map (algebraMap ℝ ℂ)).eval z = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd (algebraMap ℝ ℂ) (EuclideanDomain.gcd_dvd_left A B)) hz
    have hzB : (B.map (algebraMap ℝ ℂ)).eval z = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd (algebraMap ℝ ℂ) (EuclideanDomain.gcd_dvd_right A B)) hz
    have hzP : p.eval (Complex.I * z) = 0 := by
      have h := congrArg (fun f : ℂ[X] ↦ f.eval z) hP₀_eq
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hzA, hzB, mul_zero,
        add_zero] at h
      simpa [P₀, Polynomial.eval_comp] using h.symm
    have hzPc : (paraConj p).eval (Complex.I * z) = 0 := by
      have h := congrArg (fun f : ℂ[X] ↦ f.eval z) hP₀_conj_eq
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hzA, hzB, mul_zero,
        sub_zero] at h
      simpa [Polynomial.eval_comp] using h.symm
    obtain ⟨a, b, hab⟩ := hcop
    have h1 := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * z)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hzP, hqc, hzPc,
      mul_zero, add_zero, Polynomial.eval_one] at h1
    exact zero_ne_one h1
  have hevMap : ∀ (Q : ℝ[X]) (x : ℝ),
      (Q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((Q.eval x : ℝ) : ℂ) := fun Q x ↦ by
    simpa [Polynomial.eval_map] using
      (Polynomial.hom_eval₂ Q (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  have hp_eval_fn : ∀ x : ℝ, p.eval (Complex.I * x) =
      ((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ) := fun x ↦ by
    have h := congrArg (fun f : ℂ[X] ↦ f.eval (x : ℂ)) hP₀_eq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hevMap, hevMap] at h
    simpa [P₀, Polynomial.eval_comp] using h.symm
  refine ⟨θ, A, B, hA_deg, hB_deg, hAB_deg, hcopAB, ?_, ?_⟩
  · intro x
    have hsq : (A.eval x ^ 2 + B.eval x ^ 2 : ℝ) = ‖p.eval (Complex.I * x)‖ ^ 2 := by
      have hc : (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) =
          ⟨A.eval x, B.eval x⟩ := by apply Complex.ext <;> simp
      rw [hp_eval_fn x, hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      ring
    rw [hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hr.num_eval_imag_ne_zero x))
  · intro x
    have hpc_eval : (paraConj p).eval (Complex.I * x) =
        ((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ) := by
      have h := congrArg (fun f : ℂ[X] ↦ f.eval (x : ℂ)) hP₀_conj_eq
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hevMap, hevMap] at h
      simpa [Polynomial.eval_comp] using h.symm
    have hpc_ne : (paraConj p).eval (Complex.I * x) ≠ 0 := by
      rw [eval_paraConj_I_mul]
      exact star_ne_zero.mpr (hr.num_eval_imag_ne_zero x)
    rw [r.eval_imag_eq x, show r.num = p from rfl, show r.denom = q from rfl, hqc,
      Polynomial.eval_mul, Polynomial.eval_C, hp_eval_fn x, hpc_eval, hexp_θ, mul_div_assoc']
    rw [div_eq_div_iff (mul_ne_zero hc0 (by rwa [← hpc_eval])) (by rwa [← hpc_eval])]
    calc (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) *
          (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))
        = (c⁻¹ * c) * (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) *
            (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ)) := by
            rw [inv_mul_cancel₀ hc0, one_mul]
      _ = (c⁻¹ * (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ))) *
            (c * (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) := by ring

/-- Two `(n,n)`-rational functions that agree at `2 * n + 1` distinct points on the imaginary axis
(away from poles) are identical. -/
theorem eq_of_eval_imag_eq {n : ℕ} {r₁ r₂ : RatFunc ℂ}
    (hr₁_num : r₁.num.natDegree ≤ n) (hr₁_den : r₁.denom.natDegree ≤ n)
    (hr₂_num : r₂.num.natDegree ≤ n) (hr₂_den : r₂.denom.natDegree ≤ n)
    {t : Fin (2 * n + 1) → ℝ} (ht : Function.Injective t)
    (hd₁ : ∀ j, r₁.denom.eval (Complex.I * t j) ≠ 0)
    (hd₂ : ∀ j, r₂.denom.eval (Complex.I * t j) ≠ 0)
    (heq : ∀ j, r₁.eval (RingHom.id ℂ) (Complex.I * t j) =
      r₂.eval (RingHom.id ℂ) (Complex.I * t j)) :
    r₁ = r₂ := by
  set D : ℂ[X] := r₁.num * r₂.denom - r₂.num * r₁.denom
  have hdeg : D.degree < (Finset.univ : Finset (Fin (2 * n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (r₁.num * r₂.denom).natDegree ≤ 2 * n := (natDegree_mul_le).trans (by omega)
    have h2 : (r₂.num * r₁.denom).natDegree ≤ 2 * n := (natDegree_mul_le).trans (by omega)
    exact (degree_le_natDegree).trans_lt
      (by norm_cast; exact ((natDegree_sub_le _ _).trans (max_le h1 h2)).trans_lt (by omega))
  have hit_inj :
      Set.InjOn (fun j : Fin (2 * n + 1) ↦ Complex.I * (t j : ℂ))
        ((Finset.univ : Finset (Fin (2 * n + 1))) : Set (Fin (2 * n + 1))) := fun i _ j _ hij ↦
    ht (by simpa using congrArg Complex.im hij)
  have hD0 : D = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hit_inj hdeg fun j _ ↦ by
      have hj := heq j
      simp only [RatFunc.eval, eval₂_eq_eval_map, map_id] at hj
      simp only [D, Polynomial.eval_sub, Polynomial.eval_mul]
      exact sub_eq_zero.mpr ((div_eq_div_iff (hd₁ j) (hd₂ j)).mp hj)
  have hcross : r₁.num * r₂.denom = r₂.num * r₁.denom := sub_eq_zero.mp hD0
  rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂,
    div_eq_div_iff (algebraMap_ne_zero r₁.denom_ne_zero) (algebraMap_ne_zero r₂.denom_ne_zero),
    ← map_mul, ← map_mul, hcross]

/-- **Unitarity of rational interpolants to `exp (i ω x)`**: any `(n,n)`-rational function
interpolating `x ↦ exp (i ω x)` at `2 * n + 1` distinct real points belongs to `unitaryRatSet n`.
-/
theorem isImagUnitary_of_interp_exp_imag {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr_num : r.num.natDegree ≤ n) (hr_den : r.denom.natDegree ≤ n)
    {t : Fin (2 * n + 1) → ℝ} (ht : Function.Injective t)
    (hd : ∀ j, r.denom.eval (Complex.I * t j) ≠ 0)
    (hinterp : ∀ j, r.eval (RingHom.id ℂ) (Complex.I * t j) =
      Complex.exp (Complex.I * ω * t j)) :
    r ∈ unitaryRatSet n := by
  refine ⟨hr_num, hr_den, isImagUnitary_iff_paraConj.mpr ?_⟩
  set D : ℂ[X] := r.num * paraConj r.num - r.denom * paraConj r.denom
  have hdeg : D.degree < (Finset.univ : Finset (Fin (2 * n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (r.num * paraConj r.num).natDegree ≤ 2 * n :=
      (natDegree_mul_le).trans (by rw [natDegree_paraConj]; omega)
    have h2 : (r.denom * paraConj r.denom).natDegree ≤ 2 * n :=
      (natDegree_mul_le).trans (by rw [natDegree_paraConj]; omega)
    exact (degree_le_natDegree).trans_lt
      (by norm_cast; exact ((natDegree_sub_le _ _).trans (max_le h1 h2)).trans_lt (by omega))
  have hit_inj :
      Set.InjOn (fun j : Fin (2 * n + 1) ↦ Complex.I * (t j : ℂ))
        ((Finset.univ : Finset (Fin (2 * n + 1))) : Set (Fin (2 * n + 1))) := fun i _ j _ hij ↦
    ht (by simpa using congrArg Complex.im hij)
  have hD0 : D = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hit_inj hdeg fun j _ ↦ by
      have hj := hinterp j
      simp only [RatFunc.eval, eval₂_eq_eval_map, map_id] at hj
      have hnum_eq : r.num.eval (Complex.I * t j) =
          Complex.exp (Complex.I * ω * t j) * r.denom.eval (Complex.I * t j) :=
        (div_eq_iff (hd j)).mp hj
      have hpc_eq : (paraConj r.num).eval (Complex.I * t j) =
          star (Complex.exp (Complex.I * ω * t j)) * (paraConj r.denom).eval (Complex.I * t j) := by
        rw [eval_paraConj_I_mul, eval_paraConj_I_mul, hnum_eq, star_mul, mul_comm]
      have hexp_norm : Complex.exp (Complex.I * ω * t j) *
          star (Complex.exp (Complex.I * ω * t j)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj']
        have harg : (Complex.I * (ω : ℂ) * (t j : ℂ)) = ((ω * t j : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
        norm_num
      simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, hnum_eq, hpc_eq]
      have hre : Complex.exp (Complex.I * ω * t j) * r.denom.eval (Complex.I * t j) *
            (star (Complex.exp (Complex.I * ω * t j)) * (paraConj r.denom).eval (Complex.I * t j)) =
          (Complex.exp (Complex.I * ω * t j) * star (Complex.exp (Complex.I * ω * t j))) *
            (r.denom.eval (Complex.I * t j) * (paraConj r.denom).eval (Complex.I * t j)) := by ring
      rw [hre, hexp_norm, one_mul, sub_self]
  exact sub_eq_zero.mp hD0

/-- A rational function `r : RatFunc ℂ` is symmetric (`r (-z)⁻¹ = r z`) if its reduced numerator
and denominator satisfy `r.num * r.num.comp (-X) = r.denom * r.denom.comp (-X)`. -/
def IsImagSymmetric (r : RatFunc ℂ) : Prop :=
  r.num * r.num.comp (-Polynomial.X) = r.denom * r.denom.comp (-Polynomial.X)

/-- Definitional unfolding of `RatFunc.IsImagSymmetric`. -/
theorem isImagSymmetric_def (r : RatFunc ℂ) :
    r.IsImagSymmetric =
      (r.num * r.num.comp (-Polynomial.X) = r.denom * r.denom.comp (-Polynomial.X)) := by rfl

/-- Functional symmetry `r(-z)⁻¹ = r(z)` for `RatFunc.IsImagSymmetric`. -/
theorem IsImagSymmetric.eval_neg_inv {r : RatFunc ℂ} (hr : r.IsImagSymmetric) (z : ℂ) :
    (r.eval (RingHom.id ℂ) (-z))⁻¹ = r.eval (RingHom.id ℂ) z := by
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval z) hr
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
    Polynomial.eval_X] at hev
  simp only [RatFunc.eval, eval₂_eq_eval_map, map_id, inv_div]
  have hcop_ne : ∀ w : ℂ, r.denom.eval w = 0 → r.num.eval w ≠ 0 := fun w hdw hnw ↦ by
    obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
    have h1 := congrArg (fun p : ℂ[X] ↦ p.eval w) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hnw, hdw, mul_zero, add_zero,
      Polynomial.eval_one] at h1
    exact zero_ne_one h1
  by_cases hdz : r.denom.eval z = 0
  · rw [hdz, zero_mul] at hev
    simp [hdz, (mul_eq_zero.mp hev).resolve_left (hcop_ne z hdz)]
  · by_cases hdmz : r.denom.eval (-z) = 0
    · rw [hdmz, mul_zero] at hev
      simp [hdmz, (mul_eq_zero.mp hev).resolve_right (hcop_ne (-z) hdmz)]
    · exact (div_eq_div_iff (fun h0 ↦ by
        rw [h0, mul_zero] at hev
        exact mul_ne_zero hdz hdmz hev.symm) hdz).mpr (by rw [mul_comm, hev])

/-- On the imaginary axis, symmetric unitary rational functions satisfy `star (r (-i x)) = r (i x)`.
-/
theorem IsImagSymmetric.star_eval_neg_imag {r : RatFunc ℂ}
    (hsym : r.IsImagSymmetric) (hu : r.IsImagUnitary) (x : ℝ) :
    star (r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ))) =
      r.eval (RingHom.id ℂ) (Complex.I * x) := by
  have h1 : (r.eval (RingHom.id ℂ) (-(Complex.I * x)))⁻¹ =
      r.eval (RingHom.id ℂ) (Complex.I * x) := hsym.eval_neg_inv (Complex.I * x)
  have hnorm : ‖r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ))‖ = 1 := hu (-x)
  have hinv : (r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ)))⁻¹ =
      star (r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ))) := by
    have hmul : r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ)) *
        star (r.eval (RingHom.id ℂ) (Complex.I * (-x : ℝ))) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  have hneg : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [hneg] at h1
  rw [← hinv, h1]

/-! ### Non-Degenerate Positive and Negative Witnesses -/

/-- Canonical degree-1 unitary symmetric Cayley approximant `(X - 1) / (X + 1)`. -/
noncomputable def cayleyUnit : RatFunc ℂ :=
  (RatFunc.X - 1) / (RatFunc.X + 1)

/-- Definitional unfolding of `RatFunc.cayleyUnit`. -/
theorem cayleyUnit_def :
    cayleyUnit = (RatFunc.X - 1) / (RatFunc.X + 1) := by rfl

private lemma cayleyUnit_eq_div :
    cayleyUnit =
      algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.X - 1) / algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.X + 1) := by
  rw [cayleyUnit_def, ← RatFunc.algebraMap_X]
  simp only [map_sub, map_add, map_one]

private lemma isCoprime_X_sub_one_X_add_one :
    IsCoprime (Polynomial.X - 1 : ℂ[X]) (Polynomial.X + 1 : ℂ[X]) := by
  refine ⟨-Polynomial.C (2⁻¹ : ℂ), Polynomial.C (2⁻¹ : ℂ), ?_⟩
  have h : -Polynomial.C (2⁻¹ : ℂ) * (Polynomial.X - 1) +
      Polynomial.C (2⁻¹ : ℂ) * (Polynomial.X + 1) = Polynomial.C ((2⁻¹ : ℂ) + 2⁻¹) := by
    rw [map_add]; ring
  rw [h]
  norm_num

/-- Reduced numerator of `RatFunc.cayleyUnit` is `Polynomial.X - 1`. -/
theorem num_cayleyUnit : cayleyUnit.num = Polynomial.X - 1 := by
  have h1 : cayleyUnit.num * (Polynomial.X + 1) = (Polynomial.X - 1) * cayleyUnit.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (X_add_C_ne_zero 1)).mpr cayleyUnit_eq_div
  have hcop := cayleyUnit.isCoprime_num_denom
  have hd1 : cayleyUnit.denom ∣ Polynomial.X + 1 :=
    hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.X - 1, by rw [h1, mul_comm]⟩
  have hd2 : Polynomial.X + 1 ∣ cayleyUnit.denom :=
    isCoprime_X_sub_one_X_add_one.symm.dvd_of_dvd_mul_left
      ⟨cayleyUnit.num, by rw [← h1, mul_comm]⟩
  have hdeq : cayleyUnit.denom = Polynomial.X + 1 :=
    eq_of_monic_of_associated cayleyUnit.monic_denom (monic_X_add_C 1)
      (associated_of_dvd_dvd hd1 hd2)
  rw [hdeq] at h1
  exact mul_right_cancel₀ (X_add_C_ne_zero 1) h1

/-- Reduced denominator of `RatFunc.cayleyUnit` is `Polynomial.X + 1`. -/
theorem denom_cayleyUnit : cayleyUnit.denom = Polynomial.X + 1 := by
  have h1 : cayleyUnit.num * (Polynomial.X + 1) = (Polynomial.X - 1) * cayleyUnit.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (X_add_C_ne_zero 1)).mpr cayleyUnit_eq_div
  rw [num_cayleyUnit] at h1
  exact (mul_left_cancel₀ (X_sub_C_ne_zero 1) h1).symm

/-- Non-degenerate positive witness: `(X - 1) / (X + 1)` belongs to `unitaryRatSet 1`. -/
theorem cayleyUnit_mem_unitaryRatSet : cayleyUnit ∈ unitaryRatSet 1 := by
  refine ⟨?_, ?_, isImagUnitary_iff_paraConj.mpr ?_⟩
  · rw [num_cayleyUnit, ← Polynomial.C_1, natDegree_X_sub_C]
  · rw [denom_cayleyUnit, ← Polynomial.C_1, natDegree_X_add_C]
  · rw [num_cayleyUnit, denom_cayleyUnit]
    simp only [map_sub, map_add, paraConj_X, map_one]
    ring

/-- Non-degenerate witness: `(X - 1) / (X + 1)` is non-degenerate in degree `1`. -/
theorem not_isDegenerateOfDeg_cayleyUnit : ¬ IsDegenerateOfDeg 1 cayleyUnit := by
  rw [IsImagUnitary.not_isDegenerateOfDeg_iff cayleyUnit_mem_unitaryRatSet]
  rw [num_cayleyUnit, denom_cayleyUnit, ← Polynomial.C_1, natDegree_X_sub_C, natDegree_X_add_C]
  exact ⟨rfl, rfl⟩

/-- Non-degenerate positive witness: `(X - 1) / (X + 1)` is imaginary-axis symmetric. -/
theorem isImagSymmetric_cayleyUnit : cayleyUnit.IsImagSymmetric := by
  rw [isImagSymmetric_def, num_cayleyUnit, denom_cayleyUnit]
  simp only [sub_comp, add_comp, X_comp, one_comp]
  ring

/-- Non-degenerate negative witness: `RatFunc.X` is not unitary along the imaginary axis. -/
theorem not_isImagUnitary_X : ¬ IsImagUnitary (RatFunc.X : RatFunc ℂ) := fun h ↦ by
  have h0 := h 0; simp at h0

end RatFunc
