module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Nodal Polynomial Derivative Ratios, Logarithmic Derivatives, and Root Conjugation

This module develops partial-fraction logarithmic first- and second-derivative identities for
factored and split polynomials (with arbitrary root multiplicities), parameter-dependent
differentiation of nodal products and their spatial derivatives, punctured nodal derivative ratios
and second- and third-derivative identities at simple nodes of `Lagrange.nodal`, Lagrange nodal
reconstruction formulas, and the complex-conjugation root involution `Polynomial.conjRootEquiv`
associated with polynomials over `ℝ` split over an `RCLike` extension.

## Main declarations

* `Polynomial.factoredPoly`: multiplicity-factored polynomial `C c * ∏ i ∈ s, (X - C (r i)) ^ m i`
  over a commutative ring with arbitrary root multiplicities.
* `Polynomial.eval_derivative_factoredPoly_div_eval`,
  `Polynomial.eval_second_derivative_factoredPoly_div_eval_sub_sq`,
  `Polynomial.eval_derivative_nodal_div_eval`,
  `Polynomial.eval_second_derivative_nodal_div_eval`,
  `Polynomial.eval_second_derivative_nodal_div_eval_sub_sq`,
  `Polynomial.Splits.eval_second_derivative_div_eval_sub_sq`: first- and second-order logarithmic
  derivative partial-fraction identities for multiplicity-factored polynomials, nodal products,
  and split polynomials.
* `Lagrange.hasDerivAt_eval_nodal_param`,
  `Lagrange.hasDerivAt_eval_derivative_nodal_param`,
  `Lagrange.hasDerivAt_eval_second_derivative_nodal_param`: parameter differentiation (`HasDerivAt`)
  of `∏ i ∈ s, (η - z i t)` and its first and second `η`-derivatives.
* `Lagrange.eval_nodal_erase_div_eval_derivative_nodal`,
  `Lagrange.eval_second_derivative_nodal_div_eval_derivative_nodal`,
  `Lagrange.eval_derivative_nodal_erase_div_eval_derivative_nodal`,
  `Lagrange.eval_derivative_nodal_erase_div_eval_derivative_nodal_of_ne`,
  `Lagrange.eval_second_derivative_nodal_erase_div_eval_derivative_nodal_of_ne`,
  `Lagrange.eval_third_derivative_nodal_at_node`,
  `Lagrange.eval_second_derivative_nodal_erase_div_eval_derivative_nodal_self`: punctured nodal
  derivative ratios at simple nodes.
* `Lagrange.eq_sum_div_eval_derivative_nodal_mul_nodal_erase`,
  `Lagrange.eval_eq_eval_nodal_mul_sum_div_eval_derivative_nodal`: Lagrange nodal polynomial and
  pointwise barycentric reconstruction in terms of `Lagrange.nodal`.
* `Polynomial.conjRootEquiv`: canonical conjugation involution on an injective root indexing with
  `star`-invariant range, together with derivative equivariance for polynomials mapped from
  `ℝ[X]` to `K[X]` over an `RCLike` scalar field `K`.

## References

* Bogdan Nica, *Polynomials over structured grids*, arXiv:2110.05616 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section FactoredPolyDefs

variable {R ι : Type*} [CommRing R]

/-- The multiplicity-factored polynomial `C c * ∏ i ∈ s, (X - C (r i)) ^ m i` over a commutative
ring `R` associated with leading scalar `c : R`, finite index set `s`, root family `r : ι → R`,
and multiplicity function `m : ι → ℕ`. -/
noncomputable def factoredPoly (c : R) (s : Finset ι) (r : ι → R) (m : ι → ℕ) : R[X] :=
  C c * ∏ i ∈ s, (X - C (r i)) ^ m i

/-- Unfolding equation for `Polynomial.factoredPoly`. -/
theorem factoredPoly_def (c : R) (s : Finset ι) (r : ι → R) (m : ι → ℕ) :
    factoredPoly c s r m = C c * ∏ i ∈ s, (X - C (r i)) ^ m i :=
  rfl

/-- Over an empty index set, `Polynomial.factoredPoly c ∅ r m` reduces to the constant polynomial
`C c`. -/
@[simp, grind =]
theorem factoredPoly_empty (c : R) (r : ι → R) (m : ι → ℕ) :
    factoredPoly c ∅ r m = C c := by
  simp [factoredPoly_def]

/-- With leading scalar `0`, `Polynomial.factoredPoly 0 s r m` equals `0`. -/
@[simp, grind =]
theorem factoredPoly_zero_left (s : Finset ι) (r : ι → R) (m : ι → ℕ) :
    factoredPoly (0 : R) s r m = 0 := by
  simp [factoredPoly_def]

/-- Multiplicativity of `Polynomial.factoredPoly` in the leading scalar argument. -/
theorem factoredPoly_mul_left (c₁ c₂ : R) (s : Finset ι) (r : ι → R) (m : ι → ℕ) :
    factoredPoly (c₁ * c₂) s r m = C c₁ * factoredPoly c₂ s r m := by
  simp [factoredPoly_def, mul_assoc]

/-- Inserting a fresh index `i ∉ s` splits off `(X - C (r i)) ^ m i`. -/
theorem factoredPoly_insert [DecidableEq ι] (c : R) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (r : ι → R) (m : ι → ℕ) :
    factoredPoly c (insert i s) r m = (X - C (r i)) ^ m i * factoredPoly c s r m := by
  rw [factoredPoly_def, factoredPoly_def, Finset.prod_insert hi]
  ring

/-- With leading scalar `1` and unit multiplicities, `Polynomial.factoredPoly` coincides with
`Lagrange.nodal`. -/
@[simp, grind =]
theorem factoredPoly_one_mul_ones_eq_nodal (s : Finset ι) (r : ι → R) :
    factoredPoly (1 : R) s r (fun _ ↦ 1) = Lagrange.nodal s r := by
  simp [factoredPoly_def, Lagrange.nodal]

/-- With unit multiplicities, `factoredPoly c s r (fun _ ↦ 1)` equals `C c * Lagrange.nodal s r`. -/
theorem factoredPoly_ones_eq_C_mul_nodal (c : R) (s : Finset ι) (r : ι → R) :
    factoredPoly c s r (fun _ ↦ 1) = C c * Lagrange.nodal s r := by
  simp [factoredPoly_def, Lagrange.nodal]

/-- Evaluation of `Polynomial.factoredPoly c s r m` at `x : R` equals
`c * ∏ i ∈ s, (x - r i) ^ m i`. -/
@[simp, grind =]
theorem eval_factoredPoly (c : R) (s : Finset ι) (r : ι → R) (m : ι → ℕ) (x : R) :
    (factoredPoly c s r m).eval x = c * ∏ i ∈ s, (x - r i) ^ m i := by
  simp [factoredPoly_def, eval_prod]

/-- Over a nontrivial commutative ring without zero divisors, `factoredPoly c s r m` is nonzero at
any point `x` avoiding `r i` (`i ∈ s`) when `c ≠ 0`. -/
theorem eval_factoredPoly_ne_zero [Nontrivial R] [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    {s : Finset ι} {r : ι → R} (m : ι → ℕ) {x : R} (hx : ∀ i ∈ s, x ≠ r i) :
    (factoredPoly c s r m).eval x ≠ 0 := by
  rw [eval_factoredPoly]
  refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
  exact pow_ne_zero (m i) (sub_ne_zero.mpr (hx i hi))

end FactoredPolyDefs

section FactoredLogDeriv

variable {K ι : Type*} [Field K]

/-- Over a field `K`, for `P = factoredPoly c s r m` and any `x : K` avoiding all `r i` (`i ∈ s`),
`P.derivative.eval x = P.eval x * ∑ i ∈ s, (m i : K) / (x - r i)`. -/
theorem eval_derivative_factoredPoly_eq_eval_mul_sum (c : K) (s : Finset ι) (r : ι → K)
    (m : ι → ℕ) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (factoredPoly c s r m).derivative.eval x =
      (factoredPoly c s r m).eval x * ∑ i ∈ s, (m i : K) / (x - r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hxa : x - r a ≠ 0 := sub_ne_zero.mpr (hx a (Finset.mem_insert_self a t))
    have hxt : ∀ i ∈ t, x ≠ r i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    rw [eval_factoredPoly, Finset.prod_insert hat, factoredPoly_insert c hat, derivative_mul,
      eval_add, eval_mul, eval_mul, ih hxt, Finset.sum_insert hat, eval_factoredPoly]
    rcases eq_or_ne (m a) 0 with hma | hma
    · simp only [hma, pow_zero, derivative_one, eval_zero, zero_mul, eval_one, one_mul,
        Nat.cast_zero, zero_div, zero_add]
    · obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hma
      rw [Nat.succ_eq_add_one] at hmk
      rw [hmk, derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hpow : (x - r a) ^ (k + 1) = (x - r a) * (x - r a) ^ k := pow_succ' (x - r a) k
      set E := c * ∏ i ∈ t, (x - r i) ^ m i
      set S := ∑ i ∈ t, (m i : K) / (x - r i)
      have hdiv : ((k + 1 : ℕ) : K) / (x - r a) * (x - r a) = ((k + 1 : ℕ) : K) :=
        div_mul_cancel₀ _ hxa
      calc
        ((k + 1 : ℕ) : K) * (x - r a) ^ k * E + (x - r a) ^ (k + 1) * (E * S)
            = (((k + 1 : ℕ) : K) / (x - r a) * (x - r a)) * (x - r a) ^ k * E +
                (x - r a) ^ (k + 1) * (E * S) := by rw [hdiv]
        _ = c * ((x - r a) ^ (k + 1) * ∏ i ∈ t, (x - r i) ^ m i) *
              (((k + 1 : ℕ) : K) / (x - r a) + S) := by
          rw [hpow]
          ring

/-- Logarithmic first derivative of `P = factoredPoly c s r m`: when `c ≠ 0` and `x ≠ r i` for all
`i ∈ s`, `P.derivative.eval x / P.eval x = ∑ i ∈ s, (m i : K) / (x - r i)`. -/
theorem eval_derivative_factoredPoly_div_eval {c : K} (hc : c ≠ 0) (s : Finset ι) (r : ι → K)
    (m : ι → ℕ) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (factoredPoly c s r m).derivative.eval x / (factoredPoly c s r m).eval x =
      ∑ i ∈ s, (m i : K) / (x - r i) := by
  rw [eval_derivative_factoredPoly_eq_eval_mul_sum c s r m hx,
    mul_div_cancel_left₀ _ (eval_factoredPoly_ne_zero hc m hx)]

private lemma eval_second_derivative_X_sub_C_pow_div_eval {r₀ x : K} (hx : x - r₀ ≠ 0) (n : ℕ) :
    (derivative^[2] ((X - C r₀ : K[X]) ^ n)).eval x / ((X - C r₀ : K[X]) ^ n).eval x =
      ((n : K) / (x - r₀)) ^ 2 - (n : K) / (x - r₀) ^ 2 := by
  rcases n with _ | _ | k
  · simp [Function.iterate_succ_apply']
  · rw [pow_one, Function.iterate_succ_apply', Function.iterate_one, derivative_sub, derivative_X,
      derivative_C, sub_zero, derivative_one, eval_zero, zero_div, Nat.cast_one]
    field_simp [hx]
    ring
  · have hd1 : ((X - C r₀ : K[X]) ^ (k + 1 + 1)).derivative =
        C ((k + 2 : ℕ) : K) * (X - C r₀) ^ (k + 1) := by
      rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, C_eq_natCast]
    have hd2 : derivative^[2] ((X - C r₀ : K[X]) ^ (k + 1 + 1)) =
        C ((k + 2 : ℕ) : K) * (C ((k + 1 : ℕ) : K) * (X - C r₀) ^ k) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1, derivative_C_mul,
        derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, C_eq_natCast]
    rw [hd2]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one]
    have hpow2 : (x - r₀) ^ (k + 2) = (x - r₀) ^ k * (x - r₀) ^ 2 := pow_add (x - r₀) k 2
    have hpk : (x - r₀) ^ k ≠ 0 := pow_ne_zero k hx
    rw [hpow2]
    field_simp [hx, hpk]
    ring

/-- Second derivative ratio of `P = factoredPoly c s r m`: when `c ≠ 0` and `x ≠ r i` for all
`i ∈ s`,
`(derivative^[2] P).eval x / P.eval x = (∑ i ∈ s, (m i : K) / (x - r i)) ^ 2 -
∑ i ∈ s, (m i : K) / (x - r i) ^ 2`. -/
theorem eval_second_derivative_factoredPoly_div_eval {c : K} (hc : c ≠ 0) (s : Finset ι)
    (r : ι → K) (m : ι → ℕ) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[2] (factoredPoly c s r m)).eval x / (factoredPoly c s r m).eval x =
      (∑ i ∈ s, (m i : K) / (x - r i)) ^ 2 - ∑ i ∈ s, (m i : K) / (x - r i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Function.iterate_succ_apply']
  | insert a t hat ih =>
    have hxa : x - r a ≠ 0 := sub_ne_zero.mpr (hx a (Finset.mem_insert_self a t))
    have hxt : ∀ i ∈ t, x ≠ r i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    set Q := factoredPoly c t r m
    have hQx : Q.eval x ≠ 0 := eval_factoredPoly_ne_zero hc m hxt
    have hQ1 : Q.derivative.eval x / Q.eval x = ∑ i ∈ t, (m i : K) / (x - r i) :=
      eval_derivative_factoredPoly_div_eval hc t r m hxt
    have hQ2 : (derivative^[2] Q).eval x / Q.eval x =
        (∑ i ∈ t, (m i : K) / (x - r i)) ^ 2 - ∑ i ∈ t, (m i : K) / (x - r i) ^ 2 := ih hxt
    set F : K[X] := (X - C (r a)) ^ m a
    have hFx_ne : F.eval x ≠ 0 := by
      simp only [F, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ hxa
    have hF1_div : F.derivative.eval x / F.eval x = (m a : K) / (x - r a) := by
      have h := eval_derivative_factoredPoly_div_eval (one_ne_zero' K) {a} r m
        fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hx a (Finset.mem_insert_self a t)
      simpa [factoredPoly_def, F] using h
    have hF2_div : (derivative^[2] F).eval x / F.eval x =
        ((m a : K) / (x - r a)) ^ 2 - (m a : K) / (x - r a) ^ 2 :=
      eval_second_derivative_X_sub_C_pow_div_eval hxa (m a)
    have hleib : derivative^[2] (F * Q) =
        derivative^[2] F * Q + C 2 * (F.derivative * Q.derivative) + F * derivative^[2] Q := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, derivative_mul,
        derivative_add]
      ext n
      simp only [coeff_add, coeff_C_mul]
      ring
    rw [factoredPoly_insert c hat, hleib]
    simp only [eval_add, eval_mul, eval_C]
    have hsplit : (eval x (derivative^[2] F) * eval x Q +
          2 * (eval x F.derivative * eval x Q.derivative) + eval x F * eval x (derivative^[2] Q)) /
          (eval x F * eval x Q) =
        eval x (derivative^[2] F) / eval x F +
          2 * (eval x F.derivative / eval x F) * (eval x Q.derivative / eval x Q) +
          eval x (derivative^[2] Q) / eval x Q := by
      field_simp [hFx_ne, hQx]
    rw [hsplit, hF2_div, hF1_div, hQ1, hQ2, Finset.sum_insert hat, Finset.sum_insert hat]
    ring

/-- Logarithmic second derivative of `P = factoredPoly c s r m`: when `c ≠ 0` and `x ≠ r i` for
all `i ∈ s`,
`(derivative^[2] P).eval x / P.eval x - (P.derivative.eval x / P.eval x) ^ 2 =
-∑ i ∈ s, (m i : K) / (x - r i) ^ 2`. -/
theorem eval_second_derivative_factoredPoly_div_eval_sub_sq {c : K} (hc : c ≠ 0) (s : Finset ι)
    (r : ι → K) (m : ι → ℕ) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[2] (factoredPoly c s r m)).eval x / (factoredPoly c s r m).eval x -
        ((factoredPoly c s r m).derivative.eval x / (factoredPoly c s r m).eval x) ^ 2 =
      -∑ i ∈ s, (m i : K) / (x - r i) ^ 2 := by
  rw [eval_second_derivative_factoredPoly_div_eval hc s r m hx,
    eval_derivative_factoredPoly_div_eval hc s r m hx]
  ring

end FactoredLogDeriv

section NodalAndSplitsLogDeriv

variable {K ι : Type*} [Field K]

/-- Logarithmic first derivative of `C c * Lagrange.nodal s r` (without assuming injectivity of
`r`): for `c ≠ 0` and `x ≠ r i` (`i ∈ s`),
`(C c * Lagrange.nodal s r).derivative.eval x / (C c * Lagrange.nodal s r).eval x =
∑ i ∈ s, 1 / (x - r i)`. -/
theorem eval_derivative_C_mul_nodal_div_eval {c : K} (hc : c ≠ 0) (s : Finset ι) (r : ι → K)
    {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (C c * Lagrange.nodal s r).derivative.eval x / (C c * Lagrange.nodal s r).eval x =
      ∑ i ∈ s, 1 / (x - r i) := by
  simpa [factoredPoly_ones_eq_C_mul_nodal] using
    eval_derivative_factoredPoly_div_eval hc s r (fun _ ↦ 1) hx

/-- Logarithmic second derivative of `P = C c * Lagrange.nodal s r` (without assuming injectivity
of `r`): for `c ≠ 0` and `x ≠ r i` (`i ∈ s`),
`(derivative^[2] P).eval x / P.eval x - (P.derivative.eval x / P.eval x) ^ 2 =
-∑ i ∈ s, 1 / (x - r i) ^ 2`. -/
theorem eval_second_derivative_C_mul_nodal_div_eval_sub_sq {c : K} (hc : c ≠ 0) (s : Finset ι)
    (r : ι → K) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[2] (C c * Lagrange.nodal s r)).eval x / (C c * Lagrange.nodal s r).eval x -
        ((C c * Lagrange.nodal s r).derivative.eval x / (C c * Lagrange.nodal s r).eval x) ^ 2 =
      -∑ i ∈ s, 1 / (x - r i) ^ 2 := by
  simpa [factoredPoly_ones_eq_C_mul_nodal] using
    eval_second_derivative_factoredPoly_div_eval_sub_sq hc s r (fun _ ↦ 1) hx

/-- Logarithmic first derivative of `Lagrange.nodal`: for `x ≠ r i` (`i ∈ s`),
`(Lagrange.nodal s r).derivative.eval x / (Lagrange.nodal s r).eval x = ∑ i ∈ s, 1 / (x - r i)`. -/
theorem eval_derivative_nodal_div_eval (s : Finset ι) (r : ι → K) {x : K}
    (hx : ∀ i ∈ s, x ≠ r i) :
    (Lagrange.nodal s r).derivative.eval x / (Lagrange.nodal s r).eval x =
      ∑ i ∈ s, 1 / (x - r i) := by
  simpa using eval_derivative_C_mul_nodal_div_eval (one_ne_zero' K) s r hx

/-- Second derivative ratio of `Lagrange.nodal`: for `x ≠ r i` (`i ∈ s`),
`(derivative^[2] (Lagrange.nodal s r)).eval x / (Lagrange.nodal s r).eval x =
(∑ i ∈ s, 1 / (x - r i)) ^ 2 - ∑ i ∈ s, 1 / (x - r i) ^ 2`. -/
theorem eval_second_derivative_nodal_div_eval (s : Finset ι) (r : ι → K) {x : K}
    (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[2] (Lagrange.nodal s r)).eval x / (Lagrange.nodal s r).eval x =
      (∑ i ∈ s, 1 / (x - r i)) ^ 2 - ∑ i ∈ s, 1 / (x - r i) ^ 2 := by
  simpa using eval_second_derivative_factoredPoly_div_eval (one_ne_zero' K) s r (fun _ ↦ 1) hx

/-- Logarithmic second derivative of `Q = Lagrange.nodal s r`: for `x ≠ r i` (`i ∈ s`),
`(derivative^[2] Q).eval x / Q.eval x - (Q.derivative.eval x / Q.eval x) ^ 2 =
-∑ i ∈ s, 1 / (x - r i) ^ 2`. -/
theorem eval_second_derivative_nodal_div_eval_sub_sq (s : Finset ι) (r : ι → K) {x : K}
    (hx : ∀ i ∈ s, x ≠ r i) :
    (derivative^[2] (Lagrange.nodal s r)).eval x / (Lagrange.nodal s r).eval x -
        ((Lagrange.nodal s r).derivative.eval x / (Lagrange.nodal s r).eval x) ^ 2 =
      -∑ i ∈ s, 1 / (x - r i) ^ 2 := by
  simpa using eval_second_derivative_C_mul_nodal_div_eval_sub_sq (one_ne_zero' K) s r hx

/-- Second derivative ratio of a split polynomial `P : K[X]` at `x : K` with `P.eval x ≠ 0`:
`(derivative^[2] P).eval x / P.eval x =
(P.roots.map fun z ↦ 1 / (x - z)).sum ^ 2 - (P.roots.map fun z ↦ 1 / (x - z) ^ 2).sum`
(counting roots with multiplicity). -/
theorem Splits.eval_second_derivative_div_eval {P : K[X]} (hP : P.Splits) {x : K}
    (hx : P.eval x ≠ 0) :
    (derivative^[2] P).eval x / P.eval x =
      (P.roots.map fun z ↦ 1 / (x - z)).sum ^ 2 -
        (P.roots.map fun z ↦ 1 / (x - z) ^ 2).sum := by
  classical
  have hP0 : P ≠ 0 := by rintro rfl; exact hx eval_zero
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hfact : P = factoredPoly P.leadingCoeff P.roots.toFinset id (fun z ↦ P.roots.count z) := by
    conv_lhs => rw [hP.eq_prod_roots]
    rw [factoredPoly_def, Finset.prod_multiset_map_count]
    rfl
  have hx_ne : ∀ z ∈ P.roots.toFinset, x ≠ z := by
    intro z hz hxz
    subst hxz
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def] at hz
    exact hx hz
  have hsum1 : (P.roots.map fun z ↦ 1 / (x - z)).sum =
      ∑ z ∈ P.roots.toFinset, (P.roots.count z : K) / (x - z) := by
    rw [Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [nsmul_eq_mul, mul_one_div]
  have hsum2 : (P.roots.map fun z ↦ 1 / (x - z) ^ 2).sum =
      ∑ z ∈ P.roots.toFinset, (P.roots.count z : K) / (x - z) ^ 2 := by
    rw [Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [nsmul_eq_mul, mul_one_div]
  rw [hsum1, hsum2]
  conv_lhs => rw [hfact]
  exact eval_second_derivative_factoredPoly_div_eval hlc P.roots.toFinset id
    (fun z ↦ P.roots.count z) hx_ne

/-- Logarithmic second derivative of a split polynomial `P : K[X]` at `x : K` with `P.eval x ≠ 0`:
`(derivative^[2] P).eval x / P.eval x - (P.derivative.eval x / P.eval x) ^ 2 =
-(P.roots.map fun z ↦ 1 / (x - z) ^ 2).sum` (counting roots with multiplicity). -/
theorem Splits.eval_second_derivative_div_eval_sub_sq {P : K[X]} (hP : P.Splits) {x : K}
    (hx : P.eval x ≠ 0) :
    (derivative^[2] P).eval x / P.eval x - (P.derivative.eval x / P.eval x) ^ 2 =
      -(P.roots.map fun z ↦ 1 / (x - z) ^ 2).sum := by
  rw [hP.eval_second_derivative_div_eval hx, hP.eval_derivative_div_eval_of_ne_zero hx]
  ring

end NodalAndSplitsLogDeriv

end Polynomial

namespace Lagrange

section ParametricNodalDeriv

open Polynomial

private lemma second_derivative_nodal_eq_sum {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (v : ι → R) :
    derivative^[2] (nodal s v) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, nodal ((s.erase i).erase j) v := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_nodal, derivative_sum]
  exact Finset.sum_congr rfl fun i _ ↦ derivative_nodal

private lemma sum_erase_comm {α ι : Type*} [AddCommMonoid α] [DecidableEq ι]
    (s : Finset ι) (f : ι → ι → α) :
    ∑ j ∈ s, ∑ i ∈ s.erase j, f j i = ∑ i ∈ s, ∑ j ∈ s.erase i, f j i :=
  Finset.sum_comm' fun j i ↦ by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2.symm, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1.symm, h3⟩⟩

/-- Parameter derivative (`HasDerivAt`) of a nodal polynomial evaluation
`t ↦ (nodal s (fun i ↦ z i t)).eval η`: if each `z i` (`i ∈ s`) has derivative `z' i` at `t₀`,
then `t ↦ (nodal s (fun i ↦ z i t)).eval η` has derivative
`-∑ i ∈ s, z' i * (nodal (s.erase i) (fun j ↦ z j t₀)).eval η` at `t₀`. -/
theorem hasDerivAt_eval_nodal_param {𝕜 𝔸 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] [DecidableEq ι]
    (s : Finset ι) {z : ι → 𝕜 → 𝔸} {z' : ι → 𝔸} {t₀ : 𝕜} (η : 𝔸)
    (hz : ∀ i ∈ s, HasDerivAt (z i) (z' i) t₀) :
    HasDerivAt (fun t ↦ (nodal s (fun i ↦ z i t)).eval η)
      (-∑ i ∈ s, z' i * (nodal (s.erase i) (fun j ↦ z j t₀)).eval η) t₀ := by
  have hprod : HasDerivAt (fun t ↦ ∏ i ∈ s, (η - z i t))
      (∑ i ∈ s, (∏ j ∈ s.erase i, (η - z j t₀)) • (-z' i)) t₀ :=
    HasDerivAt.fun_finsetProd fun i hi ↦ HasDerivAt.const_sub η (hz i hi)
  convert hprod using 1
  · ext t
    exact eval_nodal
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_nodal, smul_eq_mul]
    ring

/-- Parameter derivative (`HasDerivAt`) of the first `η`-derivative of a nodal product: if each
`z i` (`i ∈ s`) has derivative `z' i` at `t₀`, then
`t ↦ (nodal s (fun i ↦ z i t)).derivative.eval η` has derivative
`-∑ i ∈ s, z' i * (nodal (s.erase i) (fun j ↦ z j t₀)).derivative.eval η` at `t₀`. -/
theorem hasDerivAt_eval_derivative_nodal_param {𝕜 𝔸 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] [DecidableEq ι]
    (s : Finset ι) {z : ι → 𝕜 → 𝔸} {z' : ι → 𝔸} {t₀ : 𝕜} (η : 𝔸)
    (hz : ∀ i ∈ s, HasDerivAt (z i) (z' i) t₀) :
    HasDerivAt (fun t ↦ (nodal s (fun i ↦ z i t)).derivative.eval η)
      (-∑ i ∈ s, z' i * (nodal (s.erase i) (fun j ↦ z j t₀)).derivative.eval η) t₀ := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ j ∈ s, (nodal (s.erase j) (fun i ↦ z i t)).eval η)
      (∑ j ∈ s, -∑ i ∈ s.erase j,
        z' i * (nodal ((s.erase j).erase i) (fun k ↦ z k t₀)).eval η) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_eval_nodal_param (s.erase j) η fun i hi ↦ hz i (Finset.mem_of_mem_erase hi)
  convert hsum using 1
  · ext t
    rw [derivative_nodal, eval_finsetSum]
  · rw [Finset.sum_neg_distrib, neg_inj, sum_erase_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivative_nodal, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.erase_right_comm]

/-- Parameter derivative (`HasDerivAt`) of the second `η`-derivative of a nodal product: if each
`z i` (`i ∈ s`) has derivative `z' i` at `t₀`, then
`t ↦ (derivative^[2] (nodal s (fun i ↦ z i t))).eval η` has derivative
`-∑ i ∈ s, z' i * (derivative^[2] (nodal (s.erase i) (fun j ↦ z j t₀))).eval η` at `t₀`. -/
theorem hasDerivAt_eval_second_derivative_nodal_param {𝕜 𝔸 ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] [DecidableEq ι]
    (s : Finset ι) {z : ι → 𝕜 → 𝔸} {z' : ι → 𝔸} {t₀ : 𝕜} (η : 𝔸)
    (hz : ∀ i ∈ s, HasDerivAt (z i) (z' i) t₀) :
    HasDerivAt (fun t ↦ (derivative^[2] (nodal s (fun i ↦ z i t))).eval η)
      (-∑ i ∈ s, z' i * (derivative^[2] (nodal (s.erase i) (fun j ↦ z j t₀))).eval η) t₀ := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ j ∈ s, (nodal (s.erase j) (fun i ↦ z i t)).derivative.eval η)
      (∑ j ∈ s, -∑ i ∈ s.erase j,
        z' i * (nodal ((s.erase j).erase i) (fun k ↦ z k t₀)).derivative.eval η) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦
      hasDerivAt_eval_derivative_nodal_param (s.erase j) η fun i hi ↦
        hz i (Finset.mem_of_mem_erase hi)
  convert hsum using 1
  · ext t
    rw [second_derivative_nodal_eq_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivative_nodal, eval_finsetSum]
  · rw [Finset.sum_neg_distrib, neg_inj, sum_erase_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [second_derivative_nodal_eq_sum, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_finsetSum, derivative_nodal, eval_finsetSum]
    congr 1
    rw [Finset.erase_right_comm]

end ParametricNodalDeriv

section PuncturedNodalCommRing

open Polynomial

variable {R ι : Type*} [CommRing R] [DecidableEq ι] {s : Finset ι} {r : ι → R}

private lemma second_derivative_X_sub_C_mul (a : R) (p : R[X]) :
    derivative^[2] ((X - C a) * p) = C 2 * p.derivative + (X - C a) * derivative^[2] p := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, derivative_mul,
    derivative_add, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  ext k
  simp only [coeff_add, coeff_C_mul]
  ring

private lemma third_derivative_X_sub_C_mul (a : R) (p : R[X]) :
    derivative^[3] ((X - C a) * p) = C 3 * derivative^[2] p + (X - C a) * derivative^[3] p := by
  have h3 : derivative^[3] ((X - C a) * p) = derivative (derivative^[2] ((X - C a) * p)) := by
    rw [Function.iterate_succ_apply']
  rw [h3, second_derivative_X_sub_C_mul, derivative_add, derivative_C_mul, derivative_mul,
    derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have h2 : derivative p.derivative = derivative^[2] p := rfl
  have h23 : derivative (derivative^[2] p) = derivative^[3] p :=
    (Function.iterate_succ_apply' derivative 2 p).symm
  rw [h2, h23]
  ext k
  simp only [coeff_add, coeff_C_mul]
  ring

/-- At a node `n ∈ s`, the first derivative of `nodal s r` evaluates to
`∏ k ∈ s.erase n, (r n - r k)`. -/
theorem eval_derivative_nodal_eq_prod {n : ι} (hn : n ∈ s) :
    (nodal s r).derivative.eval (r n) = ∏ k ∈ s.erase n, (r n - r k) := by
  rw [eval_nodal_derivative_eval_node_eq hn, eval_nodal]

/-- At a node `n ∈ s`, the second derivative of `Q = nodal s r` satisfies
`(derivative^[2] Q).eval (r n) = 2 * (nodal (s.erase n) r).derivative.eval (r n)`. -/
theorem eval_second_derivative_nodal_at_node {n : ι} (hn : n ∈ s) :
    (derivative^[2] (nodal s r)).eval (r n) =
      2 * (nodal (s.erase n) r).derivative.eval (r n) := by
  rw [nodal_eq_mul_nodal_erase hn, second_derivative_X_sub_C_mul]
  simp

/-- At a node `n ∈ s`, the third derivative of `Q = nodal s r` satisfies
`(derivative^[3] Q).eval (r n) = 3 * (derivative^[2] (nodal (s.erase n) r)).eval (r n)`. -/
theorem eval_third_derivative_nodal_at_node {n : ι} (hn : n ∈ s) :
    (derivative^[3] (nodal s r)).eval (r n) =
      3 * (derivative^[2] (nodal (s.erase n) r)).eval (r n) := by
  rw [nodal_eq_mul_nodal_erase hn, third_derivative_X_sub_C_mul]
  simp

/-- For `m ≠ n` with `n ∈ s`, the punctured nodal polynomial `nodal (s.erase m) r` vanishes at
`r n`. -/
theorem eval_nodal_erase_of_ne {m n : ι} (hn : n ∈ s) (hmn : m ≠ n) :
    (nodal (s.erase m) r).eval (r n) = 0 :=
  eval_nodal_at_node (Finset.mem_erase.mpr ⟨hmn.symm, hn⟩)

/-- For `m ≠ n` with `n ∈ s`, the first derivative of `nodal (s.erase m) r` at `r n` equals
`∏ k ∈ (s.erase m).erase n, (r n - r k)`. -/
theorem eval_derivative_nodal_erase_of_ne {m n : ι} (hn : n ∈ s) (hmn : m ≠ n) :
    (nodal (s.erase m) r).derivative.eval (r n) =
      ∏ k ∈ (s.erase m).erase n, (r n - r k) := by
  have hn_mem : n ∈ s.erase m := Finset.mem_erase.mpr ⟨hmn.symm, hn⟩
  rw [eval_nodal_derivative_eval_node_eq hn_mem, eval_nodal]

end PuncturedNodalCommRing

section PuncturedNodalField

open Polynomial

variable {K ι : Type*} [Field K] [DecidableEq ι] {s : Finset ι} {r : ι → K}

omit [DecidableEq ι] in
/-- When `r` is injective on `s` and `n ∈ s`, `(nodal s r).derivative.eval (r n) ≠ 0`. -/
theorem _root_.PaperLib.Algebra.eval_derivative_nodal_ne_zero (hrs : Set.InjOn r s) {n : ι}
  (hn : n ∈ s) :
    (nodal s r).derivative.eval (r n) ≠ 0 := by
  classical
  rw [eval_derivative_nodal_eq_prod hn, Finset.prod_ne_zero_iff]
  intro k hk
  rcases Finset.mem_erase.mp hk with ⟨hkn, hks⟩
  exact sub_ne_zero.mpr fun heq ↦ hkn (hrs hks hn heq.symm)

/-- Kronecker delta identity for punctured nodal polynomials: when `r` is injective on `s` and
`n ∈ s`, `(nodal (s.erase m) r).eval (r n) / (nodal s r).derivative.eval (r n)` equals `1` if
`m = n` and `0` otherwise. -/
theorem eval_nodal_erase_div_eval_derivative_nodal (hrs : Set.InjOn r s) {m n : ι}
    (hn : n ∈ s) :
    (nodal (s.erase m) r).eval (r n) / (nodal s r).derivative.eval (r n) =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl, ← eval_nodal_derivative_eval_node_eq hn,
      div_self (PaperLib.Algebra.eval_derivative_nodal_ne_zero hrs hn)]
  · rw [ite_eq_right hmn, eval_nodal_erase_of_ne hn hmn, zero_div]

/-- For `r` injective on `s` and `n ∈ s`,
`(nodal (s.erase n) r).derivative.eval (r n) / (nodal s r).derivative.eval (r n) =
∑ k ∈ s.erase n, 1 / (r n - r k)`. -/
theorem eval_derivative_nodal_erase_div_eval_derivative_nodal (hrs : Set.InjOn r s) {n : ι}
    (hn : n ∈ s) :
    (nodal (s.erase n) r).derivative.eval (r n) / (nodal s r).derivative.eval (r n) =
      ∑ k ∈ s.erase n, 1 / (r n - r k) := by
  rw [eval_nodal_derivative_eval_node_eq hn]
  refine Polynomial.eval_derivative_nodal_div_eval (s.erase n) r fun k hk ↦ ?_
  rcases Finset.mem_erase.mp hk with ⟨hkn, hks⟩
  exact fun heq ↦ hkn (hrs hks hn heq.symm)

/-- For `r` injective on `s` and `n ∈ s`,
`(derivative^[2] (nodal s r)).eval (r n) / (nodal s r).derivative.eval (r n) =
2 * ∑ k ∈ s.erase n, 1 / (r n - r k)`. -/
theorem eval_second_derivative_nodal_div_eval_derivative_nodal (hrs : Set.InjOn r s) {n : ι}
    (hn : n ∈ s) :
    (derivative^[2] (nodal s r)).eval (r n) / (nodal s r).derivative.eval (r n) =
      2 * ∑ k ∈ s.erase n, 1 / (r n - r k) := by
  rw [eval_second_derivative_nodal_at_node hn, mul_div_assoc,
    eval_derivative_nodal_erase_div_eval_derivative_nodal hrs hn]

/-- When `(2 : K) ≠ 0` and `n ∈ s`,
`(nodal (s.erase n) r).derivative.eval (r n) / (nodal s r).derivative.eval (r n) =
(1 / 2) * ((derivative^[2] (nodal s r)).eval (r n) / (nodal s r).derivative.eval (r n))`. -/
theorem eval_derivative_nodal_erase_div_eval_derivative_nodal_eq_half (h2 : (2 : K) ≠ 0)
    {n : ι} (hn : n ∈ s) :
    (nodal (s.erase n) r).derivative.eval (r n) / (nodal s r).derivative.eval (r n) =
      (1 / 2 : K) *
        ((derivative^[2] (nodal s r)).eval (r n) / (nodal s r).derivative.eval (r n)) := by
  rw [eval_second_derivative_nodal_at_node hn]
  field_simp [h2]

/-- Off-diagonal first-derivative ratio for punctured nodal polynomials: for `m, n ∈ s` with
`m ≠ n` and `r` injective on `s`,
`(nodal (s.erase m) r).derivative.eval (r n) / (nodal s r).derivative.eval (r n) =
1 / (r n - r m)`. -/
theorem eval_derivative_nodal_erase_div_eval_derivative_nodal_of_ne (hrs : Set.InjOn r s)
    {m n : ι} (hm : m ∈ s) (hn : n ∈ s) (hmn : m ≠ n) :
    (nodal (s.erase m) r).derivative.eval (r n) / (nodal s r).derivative.eval (r n) =
      1 / (r n - r m) := by
  have hm_erase : m ∈ s.erase n := Finset.mem_erase.mpr ⟨hmn, hm⟩
  have hsub_ne : r n - r m ≠ 0 := sub_ne_zero.mpr fun heq ↦ hmn (hrs hm hn heq.symm)
  have hprod_ne : ∏ k ∈ (s.erase n).erase m, (r n - r k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rcases Finset.mem_erase.mp (Finset.mem_of_mem_erase hk) with ⟨hkn, hks⟩
    exact sub_ne_zero.mpr fun heq ↦ hkn (hrs hks hn heq.symm)
  rw [eval_derivative_nodal_erase_of_ne hn hmn, Finset.erase_right_comm,
    eval_derivative_nodal_eq_prod hn, ← Finset.mul_prod_erase _ _ hm_erase]
  field_simp [hsub_ne, hprod_ne]

/-- Off-diagonal second-derivative ratio for punctured nodal polynomials (punctured sum form):
for `m, n ∈ s` with `m ≠ n` and `r` injective on `s`,
`(derivative^[2] (nodal (s.erase m) r)).eval (r n) / (nodal s r).derivative.eval (r n) =
(2 / (r n - r m)) * ∑ k ∈ (s.erase n).erase m, 1 / (r n - r k)`. -/
theorem eval_second_derivative_nodal_erase_div_eval_derivative_nodal_of_ne (hrs : Set.InjOn r s)
    {m n : ι} (hm : m ∈ s) (hn : n ∈ s) (hmn : m ≠ n) :
    (derivative^[2] (nodal (s.erase m) r)).eval (r n) / (nodal s r).derivative.eval (r n) =
      (2 / (r n - r m)) * ∑ k ∈ (s.erase n).erase m, 1 / (r n - r k) := by
  have hn_mem : n ∈ s.erase m := Finset.mem_erase.mpr ⟨hmn.symm, hn⟩
  have hrs_m : Set.InjOn r (s.erase m) := hrs.mono (Finset.erase_subset m s)
  have hQm' : (nodal (s.erase m) r).derivative.eval (r n) ≠ 0 :=
    PaperLib.Algebra.eval_derivative_nodal_ne_zero hrs_m hn_mem
  have h1 := eval_second_derivative_nodal_div_eval_derivative_nodal hrs_m hn_mem
  have h2 := eval_derivative_nodal_erase_div_eval_derivative_nodal_of_ne hrs hm hn hmn
  have hmul : (derivative^[2] (nodal (s.erase m) r)).eval (r n) /
        (nodal s r).derivative.eval (r n) =
      ((derivative^[2] (nodal (s.erase m) r)).eval (r n) /
        (nodal (s.erase m) r).derivative.eval (r n)) *
      ((nodal (s.erase m) r).derivative.eval (r n) /
        (nodal s r).derivative.eval (r n)) := by
    field_simp [hQm']
  rw [hmul, h1, h2, Finset.erase_right_comm]
  ring

/-- Off-diagonal second-derivative ratio for punctured nodal polynomials (difference form):
for `m, n ∈ s` with `m ≠ n` and `r` injective on `s`,
`(derivative^[2] (nodal (s.erase m) r)).eval (r n) / (nodal s r).derivative.eval (r n) =
(1 / (r n - r m)) * ((derivative^[2] (nodal s r)).eval (r n) / (nodal s r).derivative.eval (r n)) -
2 / (r n - r m) ^ 2`. -/
theorem eval_second_derivative_nodal_erase_div_eval_derivative_nodal_of_ne_eq_sub
    (hrs : Set.InjOn r s) {m n : ι} (hm : m ∈ s) (hn : n ∈ s) (hmn : m ≠ n) :
    (derivative^[2] (nodal (s.erase m) r)).eval (r n) / (nodal s r).derivative.eval (r n) =
      (1 / (r n - r m)) *
        ((derivative^[2] (nodal s r)).eval (r n) / (nodal s r).derivative.eval (r n)) -
      2 / (r n - r m) ^ 2 := by
  have hm_erase : m ∈ s.erase n := Finset.mem_erase.mpr ⟨hmn, hm⟩
  have hsub_ne : r n - r m ≠ 0 := sub_ne_zero.mpr fun heq ↦ hmn (hrs hm hn heq.symm)
  rw [eval_second_derivative_nodal_erase_div_eval_derivative_nodal_of_ne hrs hm hn hmn,
    eval_second_derivative_nodal_div_eval_derivative_nodal hrs hn,
    ← Finset.add_sum_erase _ _ hm_erase]
  field_simp [hsub_ne]
  ring

/-- Diagonal second-derivative ratio for punctured nodal polynomials: for `r` injective on `s`
and `n ∈ s`,
`(derivative^[2] (nodal (s.erase n) r)).eval (r n) / (nodal s r).derivative.eval (r n) =
(∑ k ∈ s.erase n, 1 / (r n - r k)) ^ 2 - ∑ k ∈ s.erase n, 1 / (r n - r k) ^ 2`. -/
theorem eval_second_derivative_nodal_erase_div_eval_derivative_nodal_self (hrs : Set.InjOn r s)
    {n : ι} (hn : n ∈ s) :
    (derivative^[2] (nodal (s.erase n) r)).eval (r n) / (nodal s r).derivative.eval (r n) =
      (∑ k ∈ s.erase n, 1 / (r n - r k)) ^ 2 - ∑ k ∈ s.erase n, 1 / (r n - r k) ^ 2 := by
  rw [eval_nodal_derivative_eval_node_eq hn]
  refine Polynomial.eval_second_derivative_nodal_div_eval (s.erase n) r fun k hk ↦ ?_
  rcases Finset.mem_erase.mp hk with ⟨hkn, hks⟩
  exact fun heq ↦ hkn (hrs hks hn heq.symm)

end PuncturedNodalField

section LagrangeNodalReconstruction

open Polynomial

variable {K ι : Type*} [Field K] [DecidableEq ι] {s : Finset ι} {r : ι → K}

/-- Lagrange nodal polynomial reconstruction: for any polynomial `P : K[X]` with
`P.degree < s.card` and `r` injective on `s`,
`P = ∑ k ∈ s, C (P.eval (r k) / (nodal s r).derivative.eval (r k)) * nodal (s.erase k) r`. -/
theorem eq_sum_div_eval_derivative_nodal_mul_nodal_erase (hrs : Set.InjOn r s) {P : K[X]}
    (hdeg : P.degree < s.card) :
    P = ∑ k ∈ s, C (P.eval (r k) / (nodal s r).derivative.eval (r k)) * nodal (s.erase k) r := by
  conv_lhs => rw [eq_interpolate hrs hdeg, interpolate_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [eval_derivative_nodal_eq_prod hk, nodal_eq]

/-- Lagrange nodal polynomial reconstruction under a `Polynomial.natDegree` bound: if `r` is
injective on `s` and either `P = 0` or `P.natDegree < s.card`, then
`P = ∑ k ∈ s, C (P.eval (r k) / (nodal s r).derivative.eval (r k)) * nodal (s.erase k) r`. -/
theorem eq_sum_div_eval_derivative_nodal_mul_nodal_erase_of_natDegree_lt (hrs : Set.InjOn r s)
    {P : K[X]} (hP : P = 0 ∨ P.natDegree < s.card) :
    P = ∑ k ∈ s, C (P.eval (r k) / (nodal s r).derivative.eval (r k)) * nodal (s.erase k) r := by
  refine eq_sum_div_eval_derivative_nodal_mul_nodal_erase hrs ?_
  rcases hP with rfl | hlt
  · rw [degree_zero]
    exact WithBot.bot_lt_coe s.card
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)

omit [DecidableEq ι] in
/-- Pointwise barycentric nodal reconstruction: for `P : K[X]` with `P.degree < s.card`, `r`
injective on `s`, and `x : K` avoiding all nodes `r k` (`k ∈ s`),
`P.eval x = (nodal s r).eval x * ∑ k ∈ s, P.eval (r k) / ((nodal s r).derivative.eval (r k) *
(x - r k))`. -/
theorem eval_eq_eval_nodal_mul_sum_div_eval_derivative_nodal (hrs : Set.InjOn r s) {P : K[X]}
    (hdeg : P.degree < s.card) {x : K} (hx : ∀ k ∈ s, x ≠ r k) :
    P.eval x =
      (nodal s r).eval x *
        ∑ k ∈ s, P.eval (r k) / ((nodal s r).derivative.eval (r k) * (x - r k)) := by
  classical
  conv_lhs => rw [eq_interpolate hrs hdeg]
  rw [eval_interpolate_not_at_node (fun k ↦ P.eval (r k)) hx]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [nodalWeight_eq_eval_derivative_nodal hk, ← mul_inv, div_eq_mul_inv, mul_comm]

omit [DecidableEq ι] in
/-- Pointwise barycentric nodal reconstruction under a `Polynomial.natDegree` bound: if `r` is
injective on `s`, either `P = 0` or `P.natDegree < s.card`, and `x ≠ r k` for all `k ∈ s`, then
`P.eval x = (nodal s r).eval x * ∑ k ∈ s, P.eval (r k) / ((nodal s r).derivative.eval (r k) *
(x - r k))`. -/
theorem eval_eq_eval_nodal_mul_sum_div_eval_derivative_nodal_of_natDegree_lt (hrs : Set.InjOn r s)
    {P : K[X]} (hP : P = 0 ∨ P.natDegree < s.card) {x : K} (hx : ∀ k ∈ s, x ≠ r k) :
    P.eval x =
      (nodal s r).eval x *
        ∑ k ∈ s, P.eval (r k) / ((nodal s r).derivative.eval (r k) * (x - r k)) := by
  refine eval_eq_eval_nodal_mul_sum_div_eval_derivative_nodal hrs ?_ hx
  rcases hP with rfl | hlt
  · rw [degree_zero]
    exact WithBot.bot_lt_coe s.card
  · exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)

end LagrangeNodalReconstruction

end Lagrange

namespace Polynomial

section ConjugateRootInvolution

/-- Given an injective map `r : ι → α` into a type `α` equipped with an involutive `Star.star`
operation whose range `Set.range r` is `Star.star`-invariant, `Polynomial.conjRootEquiv` is the
canonical involution `ι ≃ ι` sending `i` to the unique index `j` with `r j = star (r i)`. -/
noncomputable def conjRootEquiv {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) : ι ≃ ι where
  toFun i := (Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩
  invFun i := (Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩
  left_inv i := hr <| by
    have h1 := Equiv.apply_ofInjective_symm hr ⟨star (r i), hstar i⟩
    have h2 := Equiv.apply_ofInjective_symm hr
      ⟨star (r ((Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩)), hstar _⟩
    dsimp only at h1 h2
    rw [h2, h1, star_star]
  right_inv i := hr <| by
    have h1 := Equiv.apply_ofInjective_symm hr ⟨star (r i), hstar i⟩
    have h2 := Equiv.apply_ofInjective_symm hr
      ⟨star (r ((Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩)), hstar _⟩
    dsimp only at h1 h2
    rw [h2, h1, star_star]

/-- Unapplied unfolding equation for `Polynomial.conjRootEquiv`. -/
theorem conjRootEquiv_def {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) :
    (conjRootEquiv hr hstar : ι → ι) =
      fun i ↦ (Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩ :=
  rfl

/-- Evaluation of `Polynomial.conjRootEquiv` at an index `i : ι`. -/
@[simp, grind =]
theorem conjRootEquiv_apply {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i : ι) :
    conjRootEquiv hr hstar i = (Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩ :=
  rfl

/-- Evaluation of `(Polynomial.conjRootEquiv hr hstar).symm` at an index `i : ι`. -/
@[simp, grind =]
theorem conjRootEquiv_symm_apply {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i : ι) :
    (conjRootEquiv hr hstar).symm i = (Equiv.ofInjective r hr).symm ⟨star (r i), hstar i⟩ :=
  rfl

/-- Applying `r` after `Polynomial.conjRootEquiv` conjugates `r i`:
`r (conjRootEquiv hr hstar i) = star (r i)`. -/
theorem apply_conjRootEquiv {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i : ι) :
    r (conjRootEquiv hr hstar i) = star (r i) :=
  Equiv.apply_ofInjective_symm hr ⟨star (r i), hstar i⟩

/-- Function-composition form of `Polynomial.apply_conjRootEquiv`:
`r ∘ conjRootEquiv hr hstar = star ∘ r`. -/
@[simp, grind =]
theorem comp_conjRootEquiv {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) :
    r ∘ conjRootEquiv hr hstar = star ∘ r :=
  _root_.funext fun i ↦ apply_conjRootEquiv hr hstar i

/-- `Polynomial.conjRootEquiv` is an involution on `ι`. -/
theorem involutive_conjRootEquiv {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) :
    Function.Involutive (conjRootEquiv hr hstar) :=
  (conjRootEquiv hr hstar).left_inv

/-- `conjRootEquiv hr hstar i = j` if and only if `r j = star (r i)`. -/
theorem conjRootEquiv_eq_iff {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i j : ι) :
    conjRootEquiv hr hstar i = j ↔ r j = star (r i) := by
  refine ⟨fun h ↦ by rw [← h, apply_conjRootEquiv hr hstar], fun h ↦ hr ?_⟩
  rw [apply_conjRootEquiv hr hstar, h]

/-- `conjRootEquiv hr hstar i = i` if and only if `star (r i) = r i`. -/
theorem conjRootEquiv_eq_self_iff {ι α : Type*} [InvolutiveStar α] {r : ι → α}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i : ι) :
    conjRootEquiv hr hstar i = i ↔ star (r i) = r i := by
  rw [conjRootEquiv_eq_iff, eq_comm]

end ConjugateRootInvolution

section RealPolynomialConjugateDerivatives

variable {K ι : Type*} [RCLike K]

/-- Conjugation equivariance of evaluation for a real polynomial mapped to `K[X]` over an
`RCLike` scalar field `K`:
`(A.map (algebraMap ℝ K)).eval (star z) = star ((A.map (algebraMap ℝ K)).eval z)`. -/
theorem eval_map_real_star (A : ℝ[X]) (z : K) :
    (A.map (algebraMap ℝ K)).eval (star z) = star ((A.map (algebraMap ℝ K)).eval z) := by
  simpa only [eval_map_algebraMap, RCLike.star_def] using aeval_conj A z

/-- Commutation of formal differentiation with scalar extension `ℝ[X] → K[X]`. -/
theorem derivative_map_real (A : ℝ[X]) :
    (A.map (algebraMap ℝ K)).derivative = A.derivative.map (algebraMap ℝ K) :=
  derivative_map A (algebraMap ℝ K)

/-- Commutation of iterated formal differentiation with scalar extension `ℝ[X] → K[X]`. -/
theorem iterate_derivative_map_real (A : ℝ[X]) (k : ℕ) :
    derivative^[k] (A.map (algebraMap ℝ K)) = (derivative^[k] A).map (algebraMap ℝ K) :=
  iterate_derivative_map A (algebraMap ℝ K) k

/-- Conjugation equivariance of the `k`-th formal derivative of `A.map (algebraMap ℝ K)` for
`A : ℝ[X]`. -/
theorem eval_iterate_derivative_map_real_star (A : ℝ[X]) (k : ℕ) (z : K) :
    (derivative^[k] (A.map (algebraMap ℝ K))).eval (star z) =
      star ((derivative^[k] (A.map (algebraMap ℝ K))).eval z) := by
  rw [iterate_derivative_map_real, eval_map_real_star]

/-- If `P : ℝ[X]` splits over `K` as `P.map (algebraMap ℝ K) = C c * Lagrange.nodal Finset.univ r`
with `c ≠ 0`, then the range of `r` is `Star.star`-invariant. -/
theorem star_mem_range_of_map_real_eq_C_mul_nodal [Fintype ι] {P : ℝ[X]} {c : K} (hc : c ≠ 0)
    {r : ι → K} (hP : P.map (algebraMap ℝ K) = C c * Lagrange.nodal Finset.univ r) (i : ι) :
    star (r i) ∈ Set.range r := by
  have h0 : (P.map (algebraMap ℝ K)).eval (r i) = 0 := by
    rw [hP, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), mul_zero]
  have hstar0 : (P.map (algebraMap ℝ K)).eval (star (r i)) = 0 := by
    rw [eval_map_real_star, h0, star_zero]
  rw [hP, eval_mul, eval_C, Lagrange.eval_nodal, mul_eq_zero, or_iff_right hc,
    Finset.prod_eq_zero_iff] at hstar0
  rcases hstar0 with ⟨j, _, hj⟩
  exact ⟨j, (sub_eq_zero.mp hj).symm⟩

/-- Conjugation equivariance of `(P.map (algebraMap ℝ K)).derivative` along
`Polynomial.conjRootEquiv`. -/
theorem eval_derivative_map_real_conjRootEquiv (P : ℝ[X]) {r : ι → K}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i : ι) :
    (P.map (algebraMap ℝ K)).derivative.eval (r (conjRootEquiv hr hstar i)) =
      star ((P.map (algebraMap ℝ K)).derivative.eval (r i)) := by
  rw [apply_conjRootEquiv hr hstar, derivative_map_real, eval_map_real_star]

/-- Conjugation equivariance of the second formal derivative of `P.map (algebraMap ℝ K)` along
`Polynomial.conjRootEquiv`. -/
theorem eval_second_derivative_map_real_conjRootEquiv (P : ℝ[X]) {r : ι → K}
    (hr : Function.Injective r) (hstar : ∀ i, star (r i) ∈ Set.range r) (i : ι) :
    (P.map (algebraMap ℝ K)).derivative.derivative.eval (r (conjRootEquiv hr hstar i)) =
      star ((P.map (algebraMap ℝ K)).derivative.derivative.eval (r i)) := by
  have h2 : (P.map (algebraMap ℝ K)).derivative.derivative =
      derivative^[2] (P.map (algebraMap ℝ K)) := rfl
  rw [h2, apply_conjRootEquiv hr hstar, eval_iterate_derivative_map_real_star]

end RealPolynomialConjugateDerivatives

end Polynomial

namespace Lagrange

section PairwiseReciprocalIdentity

/-- Pairwise product square identity over a commutative ring `R`: for any finite set
`s : Finset ι` with a linear order on `ι` and `a : ι → R`,
`2 * (∑ j ∈ s, ∑ k ∈ s.filter (j < ·), a j * a k) - (∑ j ∈ s, a j) ^ 2 = -∑ j ∈ s, a j ^ 2`. -/
theorem two_mul_sum_lt_sub_sq {R ι : Type*} [CommRing R] [LinearOrder ι]
    (s : Finset ι) (a : ι → R) :
    2 * (∑ j ∈ s, ∑ k ∈ s.filter (j < ·), a j * a k) - (∑ j ∈ s, a j) ^ 2 =
      -∑ j ∈ s, a j ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    have hfilter_self : ¬ x < x := lt_irrefl x
    have hsplit : ∀ y ∈ t, a x * a y =
        (if x < y then a x * a y else 0) + (if y < x then a y * a x else 0) := by
      intro y hyt
      have hne : x ≠ y := fun h ↦ hxt (h ▸ hyt)
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · rw [ite_eq_left hlt, ite_eq_right (lt_asymm hlt), add_zero]
      · exact (hne rfl).elim
      · rw [ite_eq_right (lt_asymm hgt), ite_eq_left hgt, zero_add, mul_comm]
    have hsum_cross : ∑ y ∈ t, a x * a y =
        (∑ y ∈ t.filter (x < ·), a x * a y) + ∑ y ∈ t, if y < x then a y * a x else 0 := by
      calc
        ∑ y ∈ t, a x * a y
            = ∑ y ∈ t, ((if x < y then a x * a y else 0) + (if y < x then a y * a x else 0)) :=
              Finset.sum_congr rfl hsplit
        _ = (∑ y ∈ t, if x < y then a x * a y else 0) +
              ∑ y ∈ t, if y < x then a y * a x else 0 := Finset.sum_add_distrib
        _ = (∑ y ∈ t.filter (x < ·), a x * a y) +
              ∑ y ∈ t, if y < x then a y * a x else 0 := by rw [← Finset.sum_filter]
    have hinner : ∑ j ∈ insert x t, ∑ k ∈ (insert x t).filter (j < ·), a j * a k =
        (∑ k ∈ t.filter (x < ·), a x * a k) +
          ∑ j ∈ t, ((if j < x then a j * a x else 0) + ∑ k ∈ t.filter (j < ·), a j * a k) := by
      rw [Finset.sum_insert hxt]
      congr 1
      · rw [Finset.filter_insert, ite_eq_right hfilter_self]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.filter_insert]
        split_ifs with hjx
        · rw [Finset.sum_insert (Finset.mem_filter.not.mpr fun h ↦ hxt h.1)]
        · simp
    rw [hinner, Finset.sum_add_distrib, ← add_assoc, ← hsum_cross,
      Finset.sum_insert hxt, Finset.sum_insert hxt, ← Finset.mul_sum]
    linear_combination ih

end PairwiseReciprocalIdentity

end Lagrange
