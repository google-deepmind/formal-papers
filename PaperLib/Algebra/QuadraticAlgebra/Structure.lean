module

public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Algebra.QuadraticAlgebra.Polynomial
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber

import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.QuadraticAlgebra.Split

/-!
# Structure of Quadratic Algebras: Idempotent Splittings, Nilpotents, and Field Trichotomy

This module develops the intrinsic ring-theoretic structure of a general quadratic algebra
`QuadraticAlgebra R a b` (`ω ^ 2 = a + b • ω`, discriminant `discr a b = b ^ 2 + 4 * a`)
without restricting `b = 0` or inverting `2`:

1. **Idempotent splittings and characteristic-free splitting classification**:
   An element `z : QuadraticAlgebra R a b` with `trace z = 1` and `norm z = 0` is an idempotent
   orthogonal to `star z` with `z + star z = 1`, unit imaginary part, unit discriminant, and
   Peirce projections `w * z = trace (w * z) • z` and `w * star z = trace (w * star z) • star z`.
   This yields the computable, characteristic-free isomorphism
   `QuadraticAlgebra.algEquivProdOfTraceOneNormZero : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the
   3-way classification `QuadraticAlgebra.split_tfae` over any commutative ring `R`, and the
   complete description of idempotents over integral domains.
2. **Nilpotents, reducedness, and integral domains**:
   Over any reduced commutative ring `R`, `IsNilpotent z ↔ z ^ 2 = 0 ↔ trace z = 0 ∧ norm z = 0`,
   and regularity of `discr a b` implies `IsReduced (QuadraticAlgebra R a b)`. Over an integral
   domain `R`, `QuadraticAlgebra R a b` is an integral domain iff its norm is anisotropic, and
   when `2 ≠ 0` it is reduced iff `discr a b ≠ 0`.
3. **General characteristic-free field trichotomy, invariants, and algebraically closed
   specialization**:
   Over any commutative ring `R`, `QuadraticAlgebra R a b ≃ₐ[R] DualNumber R` exists iff the
   defining polynomial has a double root (`a = -r ^ 2 ∧ b = 2 * r`), and any splitting or
   dual-number equivalence determines norm, trace, and `star` explicitly in coordinates. Over any
   field `K` of arbitrary characteristic, `QuadraticAlgebra K a b` is split (`K × K`), a field
   (equivalently an integral domain, equivalently `∀ r, r ^ 2 ≠ a + b * r`), or `DualNumber K`
   (equivalently non-reduced), and these three cases are pairwise mutually exclusive; over an
   algebraically closed field `K`, it splits iff `discr a b ≠ 0`, is `DualNumber K` iff
   `discr a b = 0`, and is never a field. Witnesses over `ZMod 2` and `ℤ` realize all regimes.

## Main declarations

- `QuadraticAlgebra.isIdempotentElem_of_trace_one_norm_zero`,
  `QuadraticAlgebra.isIdempotentElem_star_of_trace_one_norm_zero`,
  `QuadraticAlgebra.add_star_eq_one_of_trace_one`,
  `QuadraticAlgebra.mul_star_eq_zero_of_norm_zero`,
  `QuadraticAlgebra.im_sq_mul_discr_eq_one`,
  `QuadraticAlgebra.isUnit_im_of_trace_one_norm_zero`,
  `QuadraticAlgebra.isUnit_discr_of_trace_one_norm_zero`: properties of elements with trace `1`
  and norm `0`.
- `QuadraticAlgebra.mul_eq_trace_mul_smul`, `QuadraticAlgebra.mul_star_eq_trace_mul_star_smul`:
  characteristic-free Peirce projection identities.
- `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`,
  `QuadraticAlgebra.algEquivProdOfTraceOneNormZero_def`,
  `QuadraticAlgebra.algEquivProdOfTraceOneNormZero_apply`,
  `QuadraticAlgebra.algEquivProdOfTraceOneNormZero_symm_apply`,
  `QuadraticAlgebra.algEquivProdOfTraceOneNormZero_star`,
  `QuadraticAlgebra.norm_eq_mul_algEquivProdOfTraceOneNormZero`,
  `QuadraticAlgebra.trace_eq_add_algEquivProdOfTraceOneNormZero`: computable splitting isomorphism
  with involution, norm, and trace formulas.
- `QuadraticAlgebra.isUnit_sub_of_algEquiv_prod`, `QuadraticAlgebra.eq_neg_mul_of_algEquiv_prod`,
  `QuadraticAlgebra.eq_add_of_algEquiv_prod`,
  `QuadraticAlgebra.trace_symm_one_zero_of_algEquiv_prod`,
  `QuadraticAlgebra.norm_symm_one_zero_of_algEquiv_prod`,
  `QuadraticAlgebra.isUnit_discr_of_algEquiv_prod`: root and idempotent extraction from splittings.
- `QuadraticAlgebra.split_tfae`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_iff_exists_trace_one_norm_zero`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_iff_exists_roots`,
  `QuadraticAlgebra.isIdempotentElem_iff_of_isDomain`: splitting classification and domain
  idempotents.
- `QuadraticAlgebra.isNilpotent_iff_sq_eq_zero`,
  `QuadraticAlgebra.isNilpotent_iff_trace_eq_zero_and_norm_eq_zero`,
  `QuadraticAlgebra.isReduced_of_isRegular_discr`,
  `QuadraticAlgebra.isDomain_iff_norm_eq_zero_imp`,
  `QuadraticAlgebra.isDomain_iff_anisotropic`,
  `QuadraticAlgebra.isReduced_iff_discr_ne_zero`: nilpotent, reducedness, and domain criteria.
- `QuadraticAlgebra.nonempty_algEquiv_dualNumber_iff_exists_double_root`,
  `QuadraticAlgebra.isField_iff_forall_sq_ne`, `QuadraticAlgebra.isDomain_iff_isField`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_iff_exists_distinct_roots`,
  `QuadraticAlgebra.isReduced_iff_not_exists_double_root`,
  `QuadraticAlgebra.isReduced_iff_isEmpty_algEquiv_dualNumber`,
  `QuadraticAlgebra.nonempty_algEquiv_dualNumber_iff_discr_eq_zero`,
  `QuadraticAlgebra.trichotomy_general`,
  `QuadraticAlgebra.not_isField_of_nonempty_algEquiv_prod`,
  `QuadraticAlgebra.not_isField_of_nonempty_algEquiv_dualNumber`,
  `QuadraticAlgebra.isEmpty_algEquiv_dualNumber_of_nonempty_algEquiv_prod`: general
  characteristic-free trichotomy and pairwise exclusivity.
- `QuadraticAlgebra.isField_zmod_two_one_one`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_zmod_two_zero_one`,
  `QuadraticAlgebra.nonempty_algEquiv_dualNumber_zmod_two_one_zero`,
  `QuadraticAlgebra.isDomain_int_neg_one_zero`, `QuadraticAlgebra.not_isDomain_int_one_zero`,
  `QuadraticAlgebra.not_isReduced_int_zero_zero`: concrete `ZMod 2` and `ℤ` witnesses.
- `QuadraticAlgebra.norm_eq_fst_mul_snd_of_algEquiv_prod`,
  `QuadraticAlgebra.trace_eq_fst_add_snd_of_algEquiv_prod`, `QuadraticAlgebra.algEquiv_prod_star`,
  `QuadraticAlgebra.norm_eq_sq_fst_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.trace_eq_two_mul_fst_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.algEquiv_dualNumber_star`: split and dual-number coordinate invariants.
- `QuadraticAlgebra.nonempty_algEquiv_prod_of_isAlgClosed`,
  `QuadraticAlgebra.nonempty_algEquiv_dualNumber_of_isAlgClosed`,
  `QuadraticAlgebra.not_isField_of_isAlgClosed`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_iff_discr_ne_zero_of_isAlgClosed`,
  `QuadraticAlgebra.nonempty_algEquiv_dualNumber_iff_discr_eq_zero_of_isAlgClosed`: algebraically
  closed specialization.
-/

public section

namespace QuadraticAlgebra

/-! ### 1. Idempotent splittings and characteristic-free splitting classification -/

section IdempotentSplitting

variable {R : Type*} [CommRing R] {a b : R}

/-- Over any commutative ring `R`, an element of `QuadraticAlgebra R a b` with trace `1` and norm
`0` is idempotent. -/
theorem isIdempotentElem_of_trace_one_norm_zero {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) : IsIdempotentElem z := by
  rw [IsIdempotentElem, ← sq, sq_eq_trace_smul_sub_norm, htr, hnm, one_smul, map_zero, sub_zero]

/-- Over any commutative ring `R`, the quadratic conjugate of an element of trace `1` and norm `0`
is idempotent. -/
theorem isIdempotentElem_star_of_trace_one_norm_zero {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) : IsIdempotentElem (star z) :=
  isIdempotentElem_of_trace_one_norm_zero (by rwa [trace_star]) (by rwa [norm_star])

/-- Over any commutative ring `R`, an element of `QuadraticAlgebra R a b` with trace `1` is
complementary to its quadratic conjugate: `z + star z = 1`. -/
theorem add_star_eq_one_of_trace_one {z : QuadraticAlgebra R a b} (htr : trace z = 1) :
    z + star z = 1 := by
  rw [← algebraMap_trace_eq_add_star, htr, map_one]

/-- Over any commutative ring `R`, an element of `QuadraticAlgebra R a b` with norm `0` is
orthogonal to its quadratic conjugate: `z * star z = 0`. -/
theorem mul_star_eq_zero_of_norm_zero {z : QuadraticAlgebra R a b} (hnm : norm z = 0) :
    z * star z = 0 := by
  rw [← algebraMap_norm_eq_mul_star, hnm, map_zero]

/-- Over any commutative ring `R`, an element `z` of trace `1` and norm `0` satisfies
`z.im ^ 2 * discr a b = 1`. -/
theorem im_sq_mul_discr_eq_one {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) : z.im ^ 2 * discr a b = 1 := by
  rw [im_sq_mul_discr, htr, hnm]
  ring

/-- Over any commutative ring `R`, the imaginary part of an element of trace `1` and norm `0` is a
unit. -/
theorem isUnit_im_of_trace_one_norm_zero {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) : IsUnit z.im :=
  isUnit_iff_exists_inv.mpr ⟨z.im * discr a b, by
    rw [← mul_assoc, ← sq, im_sq_mul_discr_eq_one htr hnm]⟩

/-- Over any commutative ring `R`, the existence of an element of trace `1` and norm `0` forces the
discriminant `discr a b` to be a unit. -/
theorem isUnit_discr_of_trace_one_norm_zero {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) : IsUnit (discr a b) :=
  isUnit_iff_exists_inv'.mpr ⟨z.im ^ 2, im_sq_mul_discr_eq_one htr hnm⟩

/-- Characteristic-free Peirce projection identity: when `trace z = 1` and `norm z = 0`, every
element `w : QuadraticAlgebra R a b` satisfies `w * z = trace (w * z) • z`. -/
theorem mul_eq_trace_mul_smul {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    w * z = trace (w * z) • z := by
  have hidem : z * z = z := isIdempotentElem_of_trace_one_norm_zero htr hnm
  have horth : z * star z = 0 := mul_star_eq_zero_of_norm_zero hnm
  rw [Algebra.smul_def, algebraMap_trace_eq_add_star, add_mul, star_mul, mul_assoc, hidem]
  calc
    w * z = w * z + star w * (z * star z) := by rw [horth, mul_zero, add_zero]
    _ = w * z + star z * star w * z := by ring

/-- Conjugate Peirce projection identity: when `trace z = 1` and `norm z = 0`, every element
`w : QuadraticAlgebra R a b` satisfies `w * star z = trace (w * star z) • star z`. -/
theorem mul_star_eq_trace_mul_star_smul {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    w * star z = trace (w * star z) • star z :=
  mul_eq_trace_mul_smul (by rwa [trace_star]) (by rwa [norm_star]) w

private theorem trace_mul_mul_of_trace_one_norm_zero {z : QuadraticAlgebra R a b}
    (htr : trace z = 1) (hnm : norm z = 0) (w₁ w₂ : QuadraticAlgebra R a b) :
    trace (w₁ * w₂ * z) = trace (w₁ * z) * trace (w₂ * z) := by
  have hidem : z * z = z := isIdempotentElem_of_trace_one_norm_zero htr hnm
  have hmul : w₁ * w₂ * z = (trace (w₁ * z) * trace (w₂ * z)) • z := by
    calc
      w₁ * w₂ * z = w₁ * w₂ * (z * z) := by rw [hidem]
      _ = (w₁ * z) * (w₂ * z) := by ring
      _ = (trace (w₁ * z) • z) * (trace (w₂ * z) • z) := by
        rw [← mul_eq_trace_mul_smul htr hnm w₁, ← mul_eq_trace_mul_smul htr hnm w₂]
      _ = (trace (w₁ * z) * trace (w₂ * z)) • (z * z) := by rw [smul_mul_smul]
      _ = (trace (w₁ * z) * trace (w₂ * z)) • z := by rw [hidem]
  rw [hmul, map_smul, htr, smul_eq_mul, mul_one]

/-- Computable, characteristic-free splitting isomorphism `QuadraticAlgebra R a b ≃ₐ[R] R × R`
associated to an element `z` of trace `1` and norm `0`, sending `w` to
`(trace (w * z), trace (w * star z))` with inverse `(x, y) ↦ x • z + y • star z`. -/
def algEquivProdOfTraceOneNormZero (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) :
    QuadraticAlgebra R a b ≃ₐ[R] R × R where
  toFun w := (trace (w * z), trace (w * star z))
  invFun p := p.1 • z + p.2 • star z
  left_inv w := by
    dsimp only
    rw [← mul_eq_trace_mul_smul htr hnm w, ← mul_star_eq_trace_mul_star_smul htr hnm w,
      ← mul_add, add_star_eq_one_of_trace_one htr, mul_one]
  right_inv p := by
    have hidem : z * z = z := isIdempotentElem_of_trace_one_norm_zero htr hnm
    have hidem' : star z * star z = star z :=
      isIdempotentElem_star_of_trace_one_norm_zero htr hnm
    have horth : z * star z = 0 := mul_star_eq_zero_of_norm_zero hnm
    have horth' : star z * z = 0 := by rw [mul_comm, horth]
    ext
    · simp only [add_mul, smul_mul_assoc, hidem, horth', smul_zero, add_zero, map_smul, htr,
        smul_eq_mul, mul_one]
    · simp only [add_mul, smul_mul_assoc, horth, hidem', smul_zero, zero_add, map_smul,
        trace_star, htr, smul_eq_mul, mul_one]
  map_mul' w₁ w₂ := by
    refine Prod.ext (trace_mul_mul_of_trace_one_norm_zero htr hnm w₁ w₂) ?_
    exact trace_mul_mul_of_trace_one_norm_zero (by rwa [trace_star]) (by rwa [norm_star]) w₁ w₂
  map_add' w₁ w₂ := by ext <;> simp [add_mul]
  map_smul' r w := by ext <;> simp

/-- Definitional evaluation formula for `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`. -/
theorem algEquivProdOfTraceOneNormZero_def (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    algEquivProdOfTraceOneNormZero z htr hnm w = (trace (w * z), trace (w * star z)) := by
  rfl

/-- Forward evaluation formula for `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`. -/
@[simp, grind =]
theorem algEquivProdOfTraceOneNormZero_apply (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    algEquivProdOfTraceOneNormZero z htr hnm w = (trace (w * z), trace (w * star z)) := by
  rfl

/-- Inverse evaluation formula for `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`. -/
@[simp, grind =]
theorem algEquivProdOfTraceOneNormZero_symm_apply (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) (p : R × R) :
    (algEquivProdOfTraceOneNormZero z htr hnm).symm p = p.1 • z + p.2 • star z := by
  rfl

/-- Under `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`, the quadratic involution swaps the two
product coordinates. -/
theorem algEquivProdOfTraceOneNormZero_star (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    algEquivProdOfTraceOneNormZero z htr hnm (star w) =
      (algEquivProdOfTraceOneNormZero z htr hnm w).swap := by
  ext
  · simp only [algEquivProdOfTraceOneNormZero_apply, Prod.fst_swap]
    rw [← trace_star (star w * z), star_mul, star_star, mul_comm]
  · simp only [algEquivProdOfTraceOneNormZero_apply, Prod.snd_swap]
    rw [← trace_star (star w * star z), star_mul, star_star, star_star, mul_comm]

/-- Under `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`, the norm equals the product of the two
coordinates. -/
theorem norm_eq_mul_algEquivProdOfTraceOneNormZero (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    norm w = (algEquivProdOfTraceOneNormZero z htr hnm w).1 *
      (algEquivProdOfTraceOneNormZero z htr hnm w).2 := by
  have h := congrArg (fun x ↦ (algEquivProdOfTraceOneNormZero z htr hnm x).1)
    (algebraMap_norm_eq_mul_star w)
  rw [AlgEquiv.commutes, map_mul, Prod.fst_mul, algEquivProdOfTraceOneNormZero_star] at h
  exact h

/-- Under `QuadraticAlgebra.algEquivProdOfTraceOneNormZero`, the trace equals the sum of the two
coordinates. -/
theorem trace_eq_add_algEquivProdOfTraceOneNormZero (z : QuadraticAlgebra R a b)
    (htr : trace z = 1) (hnm : norm z = 0) (w : QuadraticAlgebra R a b) :
    trace w = (algEquivProdOfTraceOneNormZero z htr hnm w).1 +
      (algEquivProdOfTraceOneNormZero z htr hnm w).2 := by
  have h := congrArg (fun x ↦ (algEquivProdOfTraceOneNormZero z htr hnm x).1)
    (algebraMap_trace_eq_add_star w)
  rw [AlgEquiv.commutes, map_add, Prod.fst_add, algEquivProdOfTraceOneNormZero_star] at h
  exact h

end IdempotentSplitting

section SplitClassification

variable {R : Type*} [CommRing R] {a b : R}

private theorem algEquiv_prod_apply (e : QuadraticAlgebra R a b ≃ₐ[R] R × R)
    (w : QuadraticAlgebra R a b) :
    e w = (w.re + w.im * (e ω).1, w.re + w.im * (e ω).2) := by
  have h := congrArg e (re_smul_add_im_smul w).symm
  simpa [Prod.ext_iff, smul_eq_mul] using h

private theorem symm_one_zero_im_mul_sub (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    (e.symm (1, 0)).im * ((e ω).1 - (e ω).2) = 1 := by
  have h := algEquiv_prod_apply e (e.symm (1, 0))
  rw [AlgEquiv.apply_symm_apply] at h
  have h1 : (e.symm (1, 0)).re + (e.symm (1, 0)).im * (e ω).1 = 1 := (congrArg Prod.fst h).symm
  have h2 : (e.symm (1, 0)).re + (e.symm (1, 0)).im * (e ω).2 = 0 := (congrArg Prod.snd h).symm
  linear_combination h1 - h2

/-- From any `R`-algebra splitting `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the difference of the
two root coordinates `(e ω).1 - (e ω).2` is a unit in `R`. -/
theorem isUnit_sub_of_algEquiv_prod (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    IsUnit ((e ω).1 - (e ω).2) :=
  isUnit_iff_exists_inv'.mpr ⟨(e.symm (1, 0)).im, symm_one_zero_im_mul_sub e⟩

/-- From any `R`-algebra splitting `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the linear coefficient
equals the sum of the two root coordinates: `b = (e ω).1 + (e ω).2`. -/
theorem eq_add_of_algEquiv_prod (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    b = (e ω).1 + (e ω).2 := by
  have hω := congrArg e (omega_mul_omega_eq_add (R := R) (a := a) (b := b))
  simp only [map_mul, map_add, map_smul, map_one, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
    smul_eq_mul, mul_one] at hω
  have hdiff : ((e ω).1 + (e ω).2 - b) * ((e ω).1 - (e ω).2) = 0 := by
    linear_combination hω.1 - hω.2
  have hsub := symm_one_zero_im_mul_sub e
  linear_combination (e.symm (1, 0)).im * (-hdiff) + ((e ω).1 + (e ω).2 - b) * hsub

/-- From any `R`-algebra splitting `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the constant
coefficient equals the negated product of the two root coordinates: `a = -((e ω).1 * (e ω).2)`. -/
theorem eq_neg_mul_of_algEquiv_prod (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    a = -((e ω).1 * (e ω).2) := by
  have hω := congrArg (fun x ↦ (e x).1) (omega_mul_omega_eq_add (R := R) (a := a) (b := b))
  simp only [map_mul, map_add, map_smul, map_one, Prod.fst_mul, Prod.fst_add, Prod.smul_fst,
    Prod.fst_one, smul_eq_mul, mul_one] at hω
  have hb := eq_add_of_algEquiv_prod e
  linear_combination -hω - (e ω).1 * hb

/-- From any `R`-algebra splitting `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the idempotent
`e.symm (1, 0)` has trace `1`. -/
theorem trace_symm_one_zero_of_algEquiv_prod (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    trace (e.symm (1, 0)) = 1 := by
  have h := algEquiv_prod_apply e (e.symm (1, 0))
  rw [AlgEquiv.apply_symm_apply] at h
  have h1 : (e.symm (1, 0)).re + (e.symm (1, 0)).im * (e ω).1 = 1 := (congrArg Prod.fst h).symm
  have h2 : (e.symm (1, 0)).re + (e.symm (1, 0)).im * (e ω).2 = 0 := (congrArg Prod.snd h).symm
  have hb := eq_add_of_algEquiv_prod e
  rw [trace_def]
  linear_combination h1 + h2 + (e.symm (1, 0)).im * hb

/-- From any `R`-algebra splitting `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the idempotent
`e.symm (1, 0)` has norm `0`. -/
theorem norm_symm_one_zero_of_algEquiv_prod (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    norm (e.symm (1, 0)) = 0 := by
  have h := algEquiv_prod_apply e (e.symm (1, 0))
  rw [AlgEquiv.apply_symm_apply] at h
  have h2 : (e.symm (1, 0)).re + (e.symm (1, 0)).im * (e ω).2 = 0 := (congrArg Prod.snd h).symm
  have ha := eq_neg_mul_of_algEquiv_prod e
  have hb := eq_add_of_algEquiv_prod e
  rw [norm_def]
  linear_combination (e.symm (1, 0)).re * (e.symm (1, 0)).im * hb -
    (e.symm (1, 0)).im ^ 2 * ha + ((e.symm (1, 0)).re + (e.symm (1, 0)).im * (e ω).1) * h2

/-- Any split quadratic algebra over a commutative ring `R` has unit discriminant. -/
theorem isUnit_discr_of_algEquiv_prod (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    IsUnit (discr a b) :=
  isUnit_discr_of_trace_one_norm_zero (trace_symm_one_zero_of_algEquiv_prod e)
    (norm_symm_one_zero_of_algEquiv_prod e)

/-- **Characteristic-free splitting classification** for `QuadraticAlgebra R a b` over any
commutative ring `R`. The following are equivalent:
1. `QuadraticAlgebra R a b` splits as `R × R`;
2. there exists an element `z : QuadraticAlgebra R a b` with `trace z = 1` and `norm z = 0`;
3. there exist `r s : R` with `IsUnit (r - s)`, `a = -(r * s)`, and `b = r + s`. -/
theorem split_tfae (a b : R) :
    [ Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R),
      ∃ z : QuadraticAlgebra R a b, trace z = 1 ∧ norm z = 0,
      ∃ r s : R, IsUnit (r - s) ∧ a = -(r * s) ∧ b = r + s ].TFAE := by
  tfae_have 1 → 2 := fun ⟨e⟩ ↦
    ⟨e.symm (1, 0), trace_symm_one_zero_of_algEquiv_prod e, norm_symm_one_zero_of_algEquiv_prod e⟩
  tfae_have 2 → 1 := fun ⟨z, htr, hnm⟩ ↦ ⟨algEquivProdOfTraceOneNormZero z htr hnm⟩
  tfae_have 1 → 3 := fun ⟨e⟩ ↦
    ⟨(e ω).1, (e ω).2, isUnit_sub_of_algEquiv_prod e, eq_neg_mul_of_algEquiv_prod e,
      eq_add_of_algEquiv_prod e⟩
  tfae_have 3 → 1 := fun ⟨r, s, h, ha, hb⟩ ↦ ⟨algEquivProdOfRoots r s h ha hb⟩
  tfae_finish

/-- Over any commutative ring `R`, `QuadraticAlgebra R a b` splits as `R × R` if and only if it
contains an element of trace `1` and norm `0`. -/
theorem nonempty_algEquiv_prod_iff_exists_trace_one_norm_zero :
    Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R) ↔
      ∃ z : QuadraticAlgebra R a b, trace z = 1 ∧ norm z = 0 :=
  (split_tfae a b).out 1 2

/-- Over any commutative ring `R`, `QuadraticAlgebra R a b` splits as `R × R` if and only if its
defining polynomial has two roots whose difference is a unit. -/
theorem nonempty_algEquiv_prod_iff_exists_roots :
    Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R) ↔
      ∃ r s : R, IsUnit (r - s) ∧ a = -(r * s) ∧ b = r + s :=
  (split_tfae a b).out 1 3

end SplitClassification

section DomainIdempotents

variable {R : Type*} [CommRing R] [IsDomain R] {a b : R}

/-- Over an integral domain `R` of arbitrary characteristic, an element `z : QuadraticAlgebra R a b`
is idempotent if and only if `z = 0`, `z = 1`, or `trace z = 1 ∧ norm z = 0`. -/
theorem isIdempotentElem_iff_of_isDomain {z : QuadraticAlgebra R a b} :
    IsIdempotentElem z ↔ z = 0 ∨ z = 1 ∨ (trace z = 1 ∧ norm z = 0) := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · have hchar : (trace z - 1) • z = algebraMap R (QuadraticAlgebra R a b) (norm z) := by
      have hsq : z ^ 2 = z := by rw [sq]; exact hz
      have hch := sq_sub_trace_smul_add_norm_eq_zero z
      rw [hsq] at hch
      rw [sub_smul, one_smul]
      linear_combination -hch
    have him : (trace z - 1) * z.im = 0 := by simpa using congrArg im hchar
    rcases mul_eq_zero.mp him with htr | hzim
    · have htr1 : trace z = 1 := sub_eq_zero.mp htr
      have hnm0 : norm z = 0 := by
        apply algebraMap_injective (R := R) (a := a) (b := b)
        rw [← hchar, htr1, sub_self, zero_smul, map_zero]
      exact Or.inr (Or.inr ⟨htr1, hnm0⟩)
    · have hre : z.re * (z.re - 1) = 0 := by
        have hmul := congrArg re hz
        simp only [re_mul, hzim, mul_zero, add_zero] at hmul
        linear_combination hmul
      rcases mul_eq_zero.mp hre with hzre | hzre
      · exact Or.inl (QuadraticAlgebra.ext hzre hzim)
      · exact Or.inr (Or.inl (QuadraticAlgebra.ext (sub_eq_zero.mp hzre) hzim))
  · rcases h with rfl | rfl | ⟨htr, hnm⟩
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · exact isIdempotentElem_of_trace_one_norm_zero htr hnm

end DomainIdempotents

/-! ### 2. Nilpotents, reducedness, and integral domains -/

private theorem pow_succ_eq_trace_pow_smul {R : Type*} [CommRing R] {a b : R}
    {z : QuadraticAlgebra R a b} (hnm : norm z = 0) :
    ∀ k : ℕ, z ^ (k + 1) = trace z ^ k • z
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ_eq_trace_pow_smul hnm k, smul_mul_assoc, ← sq,
      sq_eq_trace_smul_sub_norm, hnm, map_zero, sub_zero, smul_smul, ← pow_succ]

section NilpotentReduced

variable {R : Type*} [CommRing R] [IsReduced R] {a b : R}

/-- Over any reduced commutative ring `R`, an element `z : QuadraticAlgebra R a b` is nilpotent if
and only if `trace z = 0` and `norm z = 0`. -/
theorem isNilpotent_iff_trace_eq_zero_and_norm_eq_zero {z : QuadraticAlgebra R a b} :
    IsNilpotent z ↔ trace z = 0 ∧ norm z = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨htr, hnm⟩ ↦ ⟨2, ?_⟩⟩
  · have hn1 : z ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    have hnm : norm z = 0 := by
      refine isNilpotent_iff_eq_zero.mp ⟨n + 1, ?_⟩
      rw [← map_pow, hn1, norm_zero]
    have htr : trace z = 0 := by
      refine isNilpotent_iff_eq_zero.mp ⟨n + 1, ?_⟩
      have h0 := congrArg trace hn1
      rw [pow_succ_eq_trace_pow_smul hnm n, map_smul, map_zero, smul_eq_mul, ← pow_succ] at h0
      exact h0
    exact ⟨htr, hnm⟩
  · rw [sq_eq_trace_smul_sub_norm, htr, hnm, zero_smul, map_zero, sub_zero]

/-- Over any reduced commutative ring `R`, an element `z : QuadraticAlgebra R a b` is nilpotent if
and only if `z ^ 2 = 0`. -/
theorem isNilpotent_iff_sq_eq_zero {z : QuadraticAlgebra R a b} :
    IsNilpotent z ↔ z ^ 2 = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ⟨2, hz⟩⟩
  obtain ⟨htr, hnm⟩ := isNilpotent_iff_trace_eq_zero_and_norm_eq_zero.mp hz
  rw [sq_eq_trace_smul_sub_norm, htr, hnm, zero_smul, map_zero, sub_zero]

/-- Over any reduced commutative ring `R`, if `discr a b` is regular then `QuadraticAlgebra R a b`
is reduced. -/
theorem isReduced_of_isRegular_discr (hd : IsRegular (discr a b)) :
    IsReduced (QuadraticAlgebra R a b) := by
  refine ⟨fun z hz ↦ ?_⟩
  obtain ⟨htr, hnm⟩ := isNilpotent_iff_trace_eq_zero_and_norm_eq_zero.mp hz
  have him_sq : z.im ^ 2 = 0 := hd.right <| by
    dsimp only
    rw [zero_mul, im_sq_mul_discr, htr, hnm]
    ring
  have him : z.im = 0 := isNilpotent_iff_eq_zero.mp ⟨2, him_sq⟩
  have hre_sq : z.re ^ 2 = 0 := by
    rw [norm_def, him] at hnm
    linear_combination hnm
  have hre : z.re = 0 := isNilpotent_iff_eq_zero.mp ⟨2, hre_sq⟩
  exact QuadraticAlgebra.ext hre him

end NilpotentReduced

section DomainAndDiscriminant

variable {R : Type*} [CommRing R] [IsDomain R] {a b : R}

/-- Over an integral domain `R`, `QuadraticAlgebra R a b` is an integral domain if and only if `0`
is the only element of norm `0`. -/
theorem isDomain_iff_norm_eq_zero_imp :
    IsDomain (QuadraticAlgebra R a b) ↔ ∀ z : QuadraticAlgebra R a b, norm z = 0 → z = 0 := by
  refine ⟨fun hdom z hnm ↦ ?_, fun h ↦ ?_⟩
  · have hmul : z * star z = 0 := mul_star_eq_zero_of_norm_zero hnm
    rcases mul_eq_zero.mp hmul with hz | hsz
    · exact hz
    · simpa using congrArg star hsz
  · have : NoZeroDivisors (QuadraticAlgebra R a b) :=
      ⟨fun {z w} hzw ↦ by
        have hnm : norm z * norm w = 0 := by rw [← map_mul, hzw, norm_zero]
        rcases mul_eq_zero.mp hnm with hz | hw
        · exact Or.inl (h z hz)
        · exact Or.inr (h w hw)⟩
    exact NoZeroDivisors.to_isDomain _

/-- Over an integral domain `R`, `QuadraticAlgebra R a b` is an integral domain if and only if the
binary quadratic norm form `x ^ 2 + b * x * y - a * y ^ 2` is anisotropic over `R`. -/
theorem isDomain_iff_anisotropic :
    IsDomain (QuadraticAlgebra R a b) ↔
      ∀ x y : R, x ^ 2 + b * x * y - a * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  rw [isDomain_iff_norm_eq_zero_imp]
  refine ⟨fun h x y hxy ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz : (⟨x, y⟩ : QuadraticAlgebra R a b) = 0 :=
      h ⟨x, y⟩ (by rw [norm_def]; linear_combination hxy)
    exact QuadraticAlgebra.ext_iff.mp hz
  · rw [norm_def] at hz
    obtain ⟨hre, him⟩ := h z.re z.im (by linear_combination hz)
    exact QuadraticAlgebra.ext hre him

/-- Over an integral domain `R` with `2 ≠ 0`, `QuadraticAlgebra R a b` is reduced if and only if
its discriminant `discr a b` is nonzero. -/
theorem isReduced_iff_discr_ne_zero [NeZero (2 : R)] :
    IsReduced (QuadraticAlgebra R a b) ↔ discr a b ≠ 0 := by
  refine ⟨fun hred hd ↦ ?_, fun hd ↦ isReduced_of_isRegular_discr (IsRegular.of_ne_zero hd)⟩
  let z : QuadraticAlgebra R a b := ⟨-b, 2⟩
  have htr : trace z = 0 := by
    rw [trace_def]
    dsimp only [z]
    ring
  have hnm : norm z = 0 := by
    rw [norm_def]
    rw [discr_def] at hd
    dsimp only [z]
    linear_combination -hd
  have hz0 : z = 0 :=
    isNilpotent_iff_eq_zero.mp (isNilpotent_iff_trace_eq_zero_and_norm_eq_zero.mpr ⟨htr, hnm⟩)
  exact two_ne_zero (α := R) (by simpa [z] using congrArg im hz0)

end DomainAndDiscriminant

/-! ### 3. General characteristic-free trichotomy and witnesses -/

section DualNumberAndExclusivity

variable {R : Type*} [CommRing R] {a b : R}

/-- Over any commutative ring `R`, `QuadraticAlgebra R a b` is `R`-algebra isomorphic to
`DualNumber R` if and only if its defining polynomial has a double root `r : R`, i.e.,
`a = -r ^ 2` and `b = 2 * r`. -/
theorem nonempty_algEquiv_dualNumber_iff_exists_double_root :
    Nonempty (QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) ↔
      ∃ r : R, a = -r ^ 2 ∧ b = 2 * r := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨r, ha, hb⟩ ↦ ⟨algEquivDualNumberOfDoubleRoot r ha hb⟩⟩
  let r : R := (e ω).fst
  let u : R := (e ω).snd
  let z : QuadraticAlgebra R a b := e.symm DualNumber.eps
  have hz : e z = DualNumber.eps := AlgEquiv.apply_symm_apply e DualNumber.eps
  have hzu : z.im * u = 1 := by
    have hdec := congrArg (fun x ↦ (e x).snd) (re_smul_add_im_smul z).symm
    rw [hz] at hdec
    simpa [u, map_add, map_smul, map_one, smul_eq_mul] using hdec.symm
  have hω := congrArg e (omega_mul_omega_eq_add (R := R) (a := a) (b := b))
  have hfst : r * r = a + b * r := by
    have h := congrArg TrivSqZeroExt.fst hω
    simpa [r, map_mul, map_add, map_smul, map_one, smul_eq_mul] using h
  have hsnd : r * u + u * r = b * u := by
    have h := congrArg TrivSqZeroExt.snd hω
    simpa [r, u, map_mul, map_add, map_smul, map_one, smul_eq_mul] using h
  have hb : b = 2 * r := by linear_combination -z.im * hsnd - (b - 2 * r) * hzu
  have ha : a = -r ^ 2 := by linear_combination -hfst - r * hb
  exact ⟨r, ha, hb⟩

/-- Over any nontrivial commutative ring `R`, a split quadratic algebra `QuadraticAlgebra R a b`
is not a field. -/
theorem not_isField_of_nonempty_algEquiv_prod [Nontrivial R]
    (h : Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R)) :
    ¬ IsField (QuadraticAlgebra R a b) := by
  obtain ⟨e⟩ := h
  intro hf
  have := (e.symm.toMulEquiv.isField hf).isDomain
  exact false_of_nontrivial_of_product_domain R R

/-- Over any nontrivial commutative ring `R`, a quadratic algebra isomorphic to `DualNumber R` is
not a field. -/
theorem not_isField_of_nonempty_algEquiv_dualNumber [Nontrivial R]
    (h : Nonempty (QuadraticAlgebra R a b ≃ₐ[R] DualNumber R)) :
    ¬ IsField (QuadraticAlgebra R a b) := by
  obtain ⟨e⟩ := h
  intro hf
  exact DualNumber.not_isField (e.symm.toMulEquiv.isField hf)

/-- Over any nontrivial reduced commutative ring `R`, a split quadratic algebra
`QuadraticAlgebra R a b` cannot be isomorphic to `DualNumber R`. -/
theorem isEmpty_algEquiv_dualNumber_of_nonempty_algEquiv_prod [Nontrivial R] [IsReduced R]
    (h : Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R)) :
    IsEmpty (QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) := by
  obtain ⟨e₁⟩ := h
  refine ⟨fun e₂ ↦ ?_⟩
  exact DualNumber.not_isReduced <|
    isReduced_of_injective (e₂.symm.trans e₁) (AlgEquiv.injective _)

end DualNumberAndExclusivity

section FieldTrichotomy

variable {K : Type*} [Field K] {a b : K}

private theorem sq_ne_of_isDomain (hdom : IsDomain (QuadraticAlgebra K a b)) (r : K) :
    r ^ 2 ≠ a + b * r := by
  intro hr
  let z : QuadraticAlgebra K a b := ⟨-r, 1⟩
  have hnm : norm z = 0 := by
    rw [norm_def]
    dsimp only [z]
    linear_combination hr
  have hz0 : z = 0 := isDomain_iff_norm_eq_zero_imp.mp hdom z hnm
  exact one_ne_zero (α := K) (by simpa [z] using congrArg im hz0)

/-- Over any field `K` of arbitrary characteristic, `QuadraticAlgebra K a b` is a field if and only
if `X ^ 2 - b * X - a` has no root in `K`. -/
theorem isField_iff_forall_sq_ne :
    IsField (QuadraticAlgebra K a b) ↔ ∀ r : K, r ^ 2 ≠ a + b * r := by
  refine ⟨fun hfield ↦ sq_ne_of_isDomain hfield.isDomain, fun h ↦ ?_⟩
  have : Fact (∀ r : K, r ^ 2 ≠ a + b * r) := ⟨h⟩
  exact Field.toIsField (QuadraticAlgebra K a b)

/-- Over any field `K` of arbitrary characteristic, `QuadraticAlgebra K a b` is an integral domain
if and only if it is a field. -/
theorem isDomain_iff_isField :
    IsDomain (QuadraticAlgebra K a b) ↔ IsField (QuadraticAlgebra K a b) :=
  ⟨fun hdom ↦ isField_iff_forall_sq_ne.mpr (sq_ne_of_isDomain hdom), IsField.isDomain⟩

/-- Over any field `K` of arbitrary characteristic, `QuadraticAlgebra K a b` splits as `K × K` if
and only if its defining polynomial has two distinct roots in `K`. -/
theorem nonempty_algEquiv_prod_iff_exists_distinct_roots :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K) ↔
      ∃ r s : K, r ≠ s ∧ a = -(r * s) ∧ b = r + s := by
  rw [nonempty_algEquiv_prod_iff_exists_roots]
  simp only [isUnit_iff_ne_zero, sub_ne_zero]

/-- Over any field `K` of arbitrary characteristic, `QuadraticAlgebra K a b` is reduced if and only
if its defining polynomial does not have a double root in `K`. -/
theorem isReduced_iff_not_exists_double_root :
    IsReduced (QuadraticAlgebra K a b) ↔ ¬ ∃ r : K, a = -r ^ 2 ∧ b = 2 * r := by
  refine ⟨fun hred ⟨r, ha, hb⟩ ↦ not_isReduced_of_double_root r ha hb hred, fun h ↦ ?_⟩
  by_contra hnotred
  rw [isReduced_iff] at hnotred
  push Not at hnotred
  obtain ⟨z, hnil, hz0⟩ := hnotred
  obtain ⟨htr, hnm⟩ := isNilpotent_iff_trace_eq_zero_and_norm_eq_zero.mp hnil
  have hzim : z.im ≠ 0 := by
    intro him0
    rw [norm_def, him0] at hnm
    have hre0 : z.re = 0 := sq_eq_zero_iff.mp (by linear_combination hnm)
    exact hz0 (QuadraticAlgebra.ext hre0 him0)
  let r : K := -z.re / z.im
  have hre_eq : z.re = -r * z.im := by
    dsimp only [r]
    field_simp
  have hb : b = 2 * r := by
    rw [trace_def, hre_eq] at htr
    have hmul : (b - 2 * r) * z.im = 0 := by linear_combination htr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hzim)
  have ha : a = -r ^ 2 := by
    rw [norm_def, hre_eq] at hnm
    have hmul : (a + r ^ 2) * z.im ^ 2 = 0 := by linear_combination -hnm - r * z.im ^ 2 * hb
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hzim))
  exact h ⟨r, ha, hb⟩

/-- Over any field `K` of arbitrary characteristic, `QuadraticAlgebra K a b` is reduced if and only
if it is not `K`-algebra isomorphic to `DualNumber K`. -/
theorem isReduced_iff_isEmpty_algEquiv_dualNumber :
    IsReduced (QuadraticAlgebra K a b) ↔ IsEmpty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) := by
  rw [isReduced_iff_not_exists_double_root, ← nonempty_algEquiv_dualNumber_iff_exists_double_root,
    not_nonempty_iff]

/-- Over any field `K` with `2 ≠ 0`, `QuadraticAlgebra K a b` is `K`-algebra isomorphic to
`DualNumber K` if and only if `discr a b = 0`. -/
theorem nonempty_algEquiv_dualNumber_iff_discr_eq_zero [NeZero (2 : K)] :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) ↔ discr a b = 0 := by
  rw [← not_iff_not, not_nonempty_iff, ← isReduced_iff_isEmpty_algEquiv_dualNumber,
    isReduced_iff_discr_ne_zero]

/-- **General characteristic-free trichotomy**: over any field `K` (including characteristic `2`)
and for any `a b : K`, `QuadraticAlgebra K a b` is either split (`K × K`), a field, or isomorphic
to `DualNumber K`. By `not_isField_of_nonempty_algEquiv_prod`,
`not_isField_of_nonempty_algEquiv_dualNumber`, and
`isEmpty_algEquiv_dualNumber_of_nonempty_algEquiv_prod`, these three cases are pairwise mutually
exclusive. -/
theorem trichotomy_general (a b : K) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K) ∨
      IsField (QuadraticAlgebra K a b) ∨
      Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) := by
  by_cases h : ∀ r : K, r ^ 2 ≠ a + b * r
  · exact Or.inr (Or.inl (isField_iff_forall_sq_ne.mpr h))
  · push Not at h
    obtain ⟨r, hr⟩ := h
    let s : K := b - r
    have ha : a = -(r * s) := by
      dsimp only [s]
      linear_combination -hr
    have hb : b = r + s := by
      dsimp only [s]
      ring
    by_cases hrs : r = s
    · refine Or.inr (Or.inr (nonempty_algEquiv_dualNumber_iff_exists_double_root.mpr ⟨r, ?_, ?_⟩))
      · rw [ha, ← hrs, sq]
      · rw [hb, ← hrs, two_mul]
    · exact Or.inl (nonempty_algEquiv_prod_iff_exists_distinct_roots.mpr ⟨r, s, hrs, ha, hb⟩)

end FieldTrichotomy

/-! ### 4. Characteristic-2 and arithmetic witnesses -/

section Witnesses

/-- Characteristic-2 field witness: `QuadraticAlgebra (ZMod 2) 1 1 ≅ 𝔽₄` is a field, since
`X ^ 2 + X + 1` has no root in `ZMod 2`. -/
theorem isField_zmod_two_one_one : IsField (QuadraticAlgebra (ZMod 2) 1 1) := by
  rw [isField_iff_forall_sq_ne]
  intro r
  fin_cases r <;> decide

/-- Characteristic-2 split witness: `QuadraticAlgebra (ZMod 2) 0 1` splits as `ZMod 2 × ZMod 2`
via its trace-`1`, norm-`0` idempotent `ω`. -/
theorem nonempty_algEquiv_prod_zmod_two_zero_one :
    Nonempty (QuadraticAlgebra (ZMod 2) 0 1 ≃ₐ[ZMod 2] ZMod 2 × ZMod 2) :=
  ⟨algEquivProdOfTraceOneNormZero ω (by simp) (by simp [norm_def])⟩

/-- Characteristic-2 dual-number witness: `QuadraticAlgebra (ZMod 2) 1 0` is isomorphic to
`DualNumber (ZMod 2)`, since `X ^ 2 - 1 = (X - 1) ^ 2` in characteristic `2`. -/
theorem nonempty_algEquiv_dualNumber_zmod_two_one_zero :
    Nonempty (QuadraticAlgebra (ZMod 2) 1 0 ≃ₐ[ZMod 2] DualNumber (ZMod 2)) :=
  nonempty_algEquiv_dualNumber_iff_exists_double_root.mpr ⟨1, by decide, by decide⟩

/-- Arithmetic domain witness: the Gaussian integers `QuadraticAlgebra ℤ (-1) 0` form an integral
domain, since `x ^ 2 + y ^ 2 = 0` over `ℤ` forces `x = 0 ∧ y = 0`. -/
theorem isDomain_int_neg_one_zero : IsDomain (QuadraticAlgebra ℤ (-1) 0) := by
  rw [isDomain_iff_anisotropic]
  intro x y hxy
  have hsum : x ^ 2 + y ^ 2 = 0 := by linear_combination hxy
  have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy0 : y ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hy0⟩

/-- Arithmetic non-domain witness: `QuadraticAlgebra ℤ 1 0` is not an integral domain, since
`1 ^ 2 - 1 ^ 2 = 0` witnesses an isotropic norm vector. -/
theorem not_isDomain_int_one_zero : ¬ IsDomain (QuadraticAlgebra ℤ 1 0) := by
  rw [isDomain_iff_anisotropic]
  intro h
  have := (h 1 1 (by norm_num)).1
  norm_num at this

/-- Arithmetic non-reduced witness: `QuadraticAlgebra ℤ 0 0` is not reduced, as its discriminant
vanishes. -/
theorem not_isReduced_int_zero_zero : ¬ IsReduced (QuadraticAlgebra ℤ 0 0) := by
  rw [isReduced_iff_discr_ne_zero]
  simp [discr_def]

end Witnesses

/-! ### 5. Split and dual-number coordinate invariants -/

section SplitDualInvariants

variable {R : Type*} [CommRing R] {a b : R}

/-- Under any `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the quadratic norm
equals the product of the two coordinates. -/
theorem norm_eq_fst_mul_snd_of_algEquiv_prod
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (z : QuadraticAlgebra R a b) :
    norm z = (e z).1 * (e z).2 := by
  rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e,
    Algebra.norm_eq_matrix_det (Module.Basis.finTwoProd R)]
  have hm : Algebra.leftMulMatrix (Module.Basis.finTwoProd R) (e z) =
      Matrix.of ![![(e z).1, 0], ![0, (e z).2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.leftMulMatrix_eq_repr_mul]
  rw [hm, Matrix.det_fin_two_of]
  ring

/-- Under any `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] R × R`, the quadratic trace
equals the sum of the two coordinates. -/
theorem trace_eq_fst_add_snd_of_algEquiv_prod
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (z : QuadraticAlgebra R a b) :
    trace z = (e z).1 + (e z).2 := by
  rw [← Algebra.trace_quadraticAlgebra_apply, ← Algebra.trace_eq_of_algEquiv e,
    Algebra.trace_prod_apply, Algebra.trace_self]
  rfl

/-- Any `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] R × R` intertwines quadratic
conjugation `star` with coordinate exchange `Prod.swap`. -/
theorem algEquiv_prod_star
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (z : QuadraticAlgebra R a b) :
    e (star z) = (e z).swap := by
  rw [star_eq, map_sub, AlgEquiv.commutes, trace_eq_fst_add_snd_of_algEquiv_prod e z]
  ext <;> simp

/-- Under any `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R`, the
quadratic norm equals `(e z).fst ^ 2`. -/
theorem norm_eq_sq_fst_of_algEquiv_dualNumber
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (z : QuadraticAlgebra R a b) :
    norm z = (e z).fst ^ 2 := by
  rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e,
    Algebra.norm_apply]
  exact (DualNumber.det_mulLeft (e z)).trans (DualNumber.normMonoidHom_apply (e z))

/-- Under any `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R`, the
quadratic trace equals `2 * (e z).fst`. -/
theorem trace_eq_two_mul_fst_of_algEquiv_dualNumber
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (z : QuadraticAlgebra R a b) :
    trace z = 2 * (e z).fst := by
  rw [← Algebra.trace_quadraticAlgebra_apply, ← Algebra.trace_eq_of_algEquiv e,
    Algebra.trace_apply]
  exact (DualNumber.trace_mulLeft (e z)).trans
    ((DualNumber.algebraTrace_apply (e z)).trans ((two_smul ℕ _).trans (two_mul _).symm))

/-- Any `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R` intertwines
quadratic conjugation `star` with dual-number conjugation `⟨x.fst, -x.snd⟩`. -/
theorem algEquiv_dualNumber_star
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (z : QuadraticAlgebra R a b) :
    e (star z) = ⟨(e z).fst, -(e z).snd⟩ := by
  rw [star_eq, map_sub, AlgEquiv.commutes, trace_eq_two_mul_fst_of_algEquiv_dualNumber e z,
    TrivSqZeroExt.algebraMap_eq_inl]
  ext <;> simp [two_mul]

end SplitDualInvariants

/-! ### 6. Algebraically closed base fields -/

section IsAlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

private lemma exists_roots_of_isAlgClosed (a b : K) :
    ∃ r s : K, a = -(r * s) ∧ b = r + s ∧ discr a b = (r - s) ^ 2 := by
  have hdeg : (defPoly a b).degree ≠ 0 := by
    rw [degree_defPoly]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (defPoly a b) hdeg
  rw [Polynomial.IsRoot.def, defPoly_def, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C] at hr
  refine ⟨r, b - r, ?_, ?_, ?_⟩
  · linear_combination -hr
  · ring
  · rw [discr_def]
    linear_combination -4 * hr

/-- Over an algebraically closed field `K`, `QuadraticAlgebra K a b` splits as `K × K` whenever
`discr a b ≠ 0`. -/
theorem nonempty_algEquiv_prod_of_isAlgClosed {a b : K} (hd : discr a b ≠ 0) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K) := by
  obtain ⟨r, s, ha, hb, hdiscr⟩ := exists_roots_of_isAlgClosed a b
  have hrs : r - s ≠ 0 := fun h ↦ hd (by rw [hdiscr, h, zero_pow two_ne_zero])
  exact ⟨algEquivProdOfRoots r s (isUnit_iff_ne_zero.mpr hrs) ha hb⟩

/-- Over an algebraically closed field `K`, `QuadraticAlgebra K a b` is isomorphic to
`DualNumber K` whenever `discr a b = 0`. -/
theorem nonempty_algEquiv_dualNumber_of_isAlgClosed {a b : K} (hd : discr a b = 0) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) := by
  obtain ⟨r, s, ha, hb, hdiscr⟩ := exists_roots_of_isAlgClosed a b
  have hrs : r = s := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hdiscr ▸ hd))
  refine ⟨algEquivDualNumberOfDoubleRoot r ?_ ?_⟩
  · rw [ha, ← hrs, sq]
  · rw [hb, ← hrs, two_mul]

/-- Over an algebraically closed field `K`, `QuadraticAlgebra K a b` is never a field. -/
theorem not_isField_of_isAlgClosed (a b : K) : ¬ IsField (QuadraticAlgebra K a b) := by
  rcases eq_or_ne (discr a b) 0 with hd | hd
  · exact not_isField_of_nonempty_algEquiv_dualNumber
      (nonempty_algEquiv_dualNumber_of_isAlgClosed hd)
  · exact not_isField_of_nonempty_algEquiv_prod (nonempty_algEquiv_prod_of_isAlgClosed hd)

/-- Over an algebraically closed field `K`, `QuadraticAlgebra K a b` splits as `K × K` if and only
if `discr a b ≠ 0`. -/
theorem nonempty_algEquiv_prod_iff_discr_ne_zero_of_isAlgClosed (a b : K) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K) ↔ discr a b ≠ 0 := by
  refine ⟨fun h hd ↦ ?_, nonempty_algEquiv_prod_of_isAlgClosed⟩
  exact (isEmpty_algEquiv_dualNumber_of_nonempty_algEquiv_prod h).false
    (Classical.choice (nonempty_algEquiv_dualNumber_of_isAlgClosed hd))

/-- Over an algebraically closed field `K`, `QuadraticAlgebra K a b` is isomorphic to
`DualNumber K` if and only if `discr a b = 0`. -/
theorem nonempty_algEquiv_dualNumber_iff_discr_eq_zero_of_isAlgClosed (a b : K) :
    Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K) ↔ discr a b = 0 := by
  refine ⟨fun h ↦ ?_, nonempty_algEquiv_dualNumber_of_isAlgClosed⟩
  obtain ⟨r, ha, hb⟩ := nonempty_algEquiv_dualNumber_iff_exists_double_root.mp h
  rw [discr_def, ha, hb]
  ring

end IsAlgClosed

end QuadraticAlgebra

