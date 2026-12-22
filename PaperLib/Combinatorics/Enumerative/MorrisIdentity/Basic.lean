module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finsupp.Order

/-!
# Multivariate Laurent Polynomials, Logarithmic Derivatives, and Constant Terms

This module develops multivariate Laurent polynomials `PaperLib.MvLaurentPolynomial σ R` as
`AddMonoidAlgebra R (σ →₀ ℤ)` over a semiring `R`, together with constant embeddings `C`,
monomial indeterminates `X`, `XInv`, `XPow`, constant-term extraction `constantTerm`, base-ring
change `mapRingHom`, the polynomial-to-Laurent embedding `toLaurentAlg`, the logarithmic partial
derivative `logPDeriv`, variable renaming `rename` / `renameEquiv`, variable-killing projection
`killVar`, and total-degree / sign-constrained constant-term collapse lemmas.

## Main definitions

- `PaperLib.MvLaurentPolynomial`: multivariate Laurent polynomial ring
  `AddMonoidAlgebra R (σ →₀ ℤ)`.
- `PaperLib.MvLaurentPolynomial.C`, `PaperLib.MvLaurentPolynomial.X`,
  `PaperLib.MvLaurentPolynomial.XInv`, `PaperLib.MvLaurentPolynomial.XPow`: constant embedding and
  signed monomial generators.
- `PaperLib.MvLaurentPolynomial.constantTerm`, `PaperLib.MvLaurentPolynomial.mapRingHom`,
  `PaperLib.MvLaurentPolynomial.toLaurentAlg`, `PaperLib.MvLaurentPolynomial.logPDeriv`,
  `PaperLib.MvLaurentPolynomial.rename`, `PaperLib.MvLaurentPolynomial.renameEquiv`,
  `PaperLib.MvLaurentPolynomial.killVar`, `PaperLib.MvLaurentPolynomial.totalDeg`:
  constant-term extraction, functorial maps, logarithmic partial derivative, variable-killing
  projection, and total degree.

## Main results

- `PaperLib.MvLaurentPolynomial.ext`, `PaperLib.MvLaurentPolynomial.induction_on'`,
  `PaperLib.MvLaurentPolynomial.C_injective`, `PaperLib.MvLaurentPolynomial.X_injective`,
  `PaperLib.MvLaurentPolynomial.XInv_injective`, `PaperLib.MvLaurentPolynomial.isUnit_XPow`.
- `PaperLib.MvLaurentPolynomial.constantTerm_def`,
  `PaperLib.MvLaurentPolynomial.constantTerm_mapRingHom`,
  `PaperLib.MvLaurentPolynomial.constantTerm_toLaurentAlg`,
  `PaperLib.MvLaurentPolynomial.toLaurentAlg_injective`.
- `PaperLib.MvLaurentPolynomial.logPDeriv_def`,
  `PaperLib.MvLaurentPolynomial.constantTerm_logPDeriv`,
  `PaperLib.MvLaurentPolynomial.logPDeriv_mul`, `PaperLib.MvLaurentPolynomial.logPDeriv_pow`,
  `PaperLib.MvLaurentPolynomial.logPDeriv_prod`.
- `PaperLib.MvLaurentPolynomial.constantTerm_rename_of_injective`,
  `PaperLib.MvLaurentPolynomial.constantTerm_renameEquiv`.
- `PaperLib.MvLaurentPolynomial.constantTerm_killVar`,
  `PaperLib.MvLaurentPolynomial.killVar_mul_of_nonneg`,
  `PaperLib.MvLaurentPolynomial.killVar_mul_of_nonpos`,
  `PaperLib.MvLaurentPolynomial.killVar_prod_of_nonneg`,
  `PaperLib.MvLaurentPolynomial.killVar_prod_of_nonpos`,
  `PaperLib.MvLaurentPolynomial.constantTerm_XPow_mul_eq_zero_of_nonneg`,
  `PaperLib.MvLaurentPolynomial.constantTerm_XPow_mul_eq_zero_of_nonpos`,
  `PaperLib.MvLaurentPolynomial.constantTerm_mul_of_totalDeg_zero`.

## References

- F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*,
  J. Math. Phys. 3 (1962), no. 1, 140–156. DOI: 10.1063/1.1703773.
- I. G. Macdonald, *Some Conjectures for Root Systems*,
  SIAM J. Math. Anal. 13 (1982), no. 6, 988–1007. DOI: 10.1137/0513070.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*,
  Oxford University Press, 1995. DOI: 10.1093/oso/9780198534891.001.0001.
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*,
  Cambridge University Press, 2004. DOI: 10.1017/cbo9780511526251.
- P. J. Forrester and S. O. Warnaar, *The importance of the Selberg integral*,
  Bull. Amer. Math. Soc. 45 (2008), no. 4, 489–534. DOI: 10.1090/s0273-0979-08-01221-4.
* Alexander Varchenko, *Notes on $2D$ $\mathbb F_p$-Selberg integrals*, arXiv:2409.08442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open AddMonoidAlgebra
open Finsupp hiding single mapDomain

noncomputable section

namespace PaperLib

/-- The ring of multivariate Laurent polynomials in variables `σ` with coefficients in `R`,
realized as the additive monoid algebra `AddMonoidAlgebra R (σ →₀ ℤ)`. -/
abbrev MvLaurentPolynomial (σ R : Type*) [Semiring R] :=
  AddMonoidAlgebra R (σ →₀ ℤ)

namespace MvLaurentPolynomial

section Basic

variable {σ R S : Type*}

/-- Extensionality for multivariate Laurent polynomials by monomial coefficients. -/
theorem ext [Semiring R] {f g : MvLaurentPolynomial σ R}
    (h : ∀ m : σ →₀ ℤ, f.coeff m = g.coeff m) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

/-- Constant Laurent polynomial embedding `C : R →+* MvLaurentPolynomial σ R`. -/
def C [Semiring R] : R →+* MvLaurentPolynomial σ R :=
  AddMonoidAlgebra.singleZeroRingHom

/-- Definitional unfolding of the constant embedding `C`. -/
theorem C_def [Semiring R] :
    (C : R →+* MvLaurentPolynomial σ R) = AddMonoidAlgebra.singleZeroRingHom :=
  by rfl

/-- Application formula for `C r` as a single zero-exponent monomial. -/
@[simp]
theorem C_apply [Semiring R] (r : R) : (C r : MvLaurentPolynomial σ R) = single 0 r :=
  by rfl

/-- Coefficient of a constant Laurent polynomial `C r` at exponent `m`. -/
theorem coeff_C [Semiring R] [DecidableEq σ] (r : R) (m : σ →₀ ℤ) :
    (C r : MvLaurentPolynomial σ R).coeff m = if m = 0 then r else 0 := by
  rw [C_apply, coeff_single, Finsupp.single_apply]

/-- Injectivity of the constant embedding `C`. -/
theorem C_injective [Semiring R] :
    Function.Injective (C : R → MvLaurentPolynomial σ R) :=
  AddMonoidAlgebra.single_right_injective

/-- Equality criterion for constant Laurent polynomials `C r = C s`. -/
theorem C_inj [Semiring R] {r s : R} :
    (C r : MvLaurentPolynomial σ R) = C s ↔ r = s :=
  C_injective.eq_iff

/-- Zero criterion for a constant Laurent polynomial `C r`. -/
theorem C_eq_zero [Semiring R] {r : R} :
    (C r : MvLaurentPolynomial σ R) = 0 ↔ r = 0 := by
  rw [← map_zero C, C_inj]

/-- Identification of `C` with `algebraMap R (MvLaurentPolynomial σ R)`. -/
theorem C_eq_algebraMap [CommSemiring R] (r : R) :
    (C r : MvLaurentPolynomial σ R) = algebraMap R (MvLaurentPolynomial σ R) r :=
  by rfl

/-- Left multiplication of `single m a` by a constant Laurent polynomial `C r`. -/
theorem C_mul_single [Semiring R] (r a : R) (m : σ →₀ ℤ) :
    C r * single m a = single m (r * a) := by
  rw [C_apply, single_mul_single, zero_add]

/-- Scalar multiplication on `MvLaurentPolynomial σ R` expressed via `C r * f`. -/
theorem smul_eq_C_mul [CommSemiring R] (r : R) (f : MvLaurentPolynomial σ R) :
    r • f = C r * f := by
  rw [C_eq_algebraMap, Algebra.smul_def]

/-- Natural-number cast equality `C (n : R) = n`. -/
theorem C_eq_natCast [Semiring R] (n : ℕ) :
    (C (n : R) : MvLaurentPolynomial σ R) = n :=
  map_natCast C n

/-- Integer cast equality `C (k : R) = k`. -/
theorem C_eq_intCast [Ring R] (k : ℤ) :
    (C (k : R) : MvLaurentPolynomial σ R) = k :=
  map_intCast C k

/-- The degree-`1` indeterminate `X i` in `MvLaurentPolynomial σ R`. -/
def X [Semiring R] (i : σ) : MvLaurentPolynomial σ R :=
  single (Finsupp.single i 1) 1

/-- Definitional unfolding of `X`. -/
theorem X_def [Semiring R] (i : σ) :
    (X i : MvLaurentPolynomial σ R) = single (Finsupp.single i 1) 1 :=
  by rfl

/-- Coefficient of `X i` at exponent `m`. -/
@[simp]
theorem coeff_X [Semiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℤ) :
    (X i : MvLaurentPolynomial σ R).coeff m = if Finsupp.single i 1 = m then 1 else 0 := by
  rw [X_def, coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Injectivity of `X : σ → MvLaurentPolynomial σ R` over a nontrivial semiring. -/
theorem X_injective [Semiring R] [Nontrivial R] :
    Function.Injective (X : σ → MvLaurentPolynomial σ R) :=
  (AddMonoidAlgebra.single_left_injective one_ne_zero).comp
    (Finsupp.single_left_injective one_ne_zero)

/-- Equality criterion for variables `X i = X j`. -/
@[simp]
theorem X_inj [Semiring R] [Nontrivial R] {i j : σ} :
    (X i : MvLaurentPolynomial σ R) = X j ↔ i = j :=
  X_injective.eq_iff

/-- The inverse indeterminate `XInv i` representing `x_i⁻¹` in `MvLaurentPolynomial σ R`. -/
def XInv [Semiring R] (i : σ) : MvLaurentPolynomial σ R :=
  single (Finsupp.single i (-1)) 1

/-- Definitional unfolding of `XInv`. -/
theorem XInv_def [Semiring R] (i : σ) :
    (XInv i : MvLaurentPolynomial σ R) = single (Finsupp.single i (-1)) 1 :=
  by rfl

/-- Coefficient of `XInv i` at exponent `m`. -/
@[simp]
theorem coeff_XInv [Semiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℤ) :
    (XInv i : MvLaurentPolynomial σ R).coeff m = if Finsupp.single i (-1) = m then 1 else 0 := by
  rw [XInv_def, coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Injectivity of `XInv : σ → MvLaurentPolynomial σ R` over a nontrivial semiring. -/
theorem XInv_injective [Semiring R] [Nontrivial R] :
    Function.Injective (XInv : σ → MvLaurentPolynomial σ R) :=
  (AddMonoidAlgebra.single_left_injective one_ne_zero).comp
    (Finsupp.single_left_injective (by decide : (-1 : ℤ) ≠ 0))

/-- Equality criterion for inverse variables `XInv i = XInv j`. -/
@[simp]
theorem XInv_inj [Semiring R] [Nontrivial R] {i j : σ} :
    (XInv i : MvLaurentPolynomial σ R) = XInv j ↔ i = j :=
  XInv_injective.eq_iff

/-- Integer-exponent power `XPow i k` representing `x_i ^ k` in `MvLaurentPolynomial σ R`. -/
def XPow [Semiring R] (i : σ) (k : ℤ) : MvLaurentPolynomial σ R :=
  single (Finsupp.single i k) 1

/-- Definitional unfolding of `XPow`. -/
theorem XPow_def [Semiring R] (i : σ) (k : ℤ) :
    (XPow i k : MvLaurentPolynomial σ R) = single (Finsupp.single i k) 1 :=
  by rfl

/-- Coefficient of `XPow i k` at exponent `m`. -/
@[simp]
theorem coeff_XPow [Semiring R] [DecidableEq σ] (i : σ) (k : ℤ) (m : σ →₀ ℤ) :
    (XPow i k : MvLaurentPolynomial σ R).coeff m = if Finsupp.single i k = m then 1 else 0 := by
  rw [XPow_def, coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Zeroth Laurent power `XPow i 0 = 1`. -/
@[simp]
theorem XPow_zero [Semiring R] (i : σ) : (XPow i 0 : MvLaurentPolynomial σ R) = 1 := by
  rw [XPow_def, Finsupp.single_zero, one_def]

/-- First Laurent power `XPow i 1 = X i`. -/
@[simp]
theorem XPow_one [Semiring R] (i : σ) : (XPow i 1 : MvLaurentPolynomial σ R) = X i :=
  by rfl

/-- Negative-unit Laurent power `XPow i (-1) = XInv i`. -/
@[simp]
theorem XPow_neg_one [Semiring R] (i : σ) : (XPow i (-1) : MvLaurentPolynomial σ R) = XInv i :=
  by rfl

/-- Exponent addition law `XPow i (m + n) = XPow i m * XPow i n`. -/
theorem XPow_add [Semiring R] (i : σ) (m n : ℤ) :
    (XPow i (m + n) : MvLaurentPolynomial σ R) = XPow i m * XPow i n := by
  rw [XPow_def, XPow_def, XPow_def, single_mul_single, Finsupp.single_add, one_mul]

/-- Exponent subtraction law `XPow i (m - n) = XPow i m * XPow i (-n)`. -/
theorem XPow_sub [Semiring R] (i : σ) (m n : ℤ) :
    (XPow i (m - n) : MvLaurentPolynomial σ R) = XPow i m * XPow i (-n) := by
  rw [sub_eq_add_neg, XPow_add]

/-- Natural-number power of `XPow`: `(XPow i m) ^ n = XPow i (n * m)`. -/
@[simp]
theorem XPow_pow [Semiring R] (i : σ) (m : ℤ) (n : ℕ) :
    (XPow i m ^ n : MvLaurentPolynomial σ R) = XPow i (n * m) := by
  rw [XPow_def, XPow_def, single_pow, one_pow, Finsupp.smul_single, nsmul_eq_mul]

/-- Nonnegative integer power identification `XPow i (n : ℤ) = X i ^ n`. -/
@[simp]
theorem XPow_natCast [Semiring R] (i : σ) (n : ℕ) :
    (XPow i (n : ℤ) : MvLaurentPolynomial σ R) = X i ^ n := by
  rw [← XPow_one, XPow_pow, mul_one]

/-- Nonpositive integer power identification `XPow i (-(n : ℤ)) = XInv i ^ n`. -/
@[simp]
theorem XPow_neg_natCast [Semiring R] (i : σ) (n : ℕ) :
    (XPow i (-(n : ℤ)) : MvLaurentPolynomial σ R) = XInv i ^ n := by
  rw [← XPow_neg_one, XPow_pow, mul_neg_one]

/-- Inverse cancellation `X i * XInv i = 1`. -/
@[simp]
theorem X_mul_XInv [Semiring R] (i : σ) :
    (X i : MvLaurentPolynomial σ R) * XInv i = 1 := by
  rw [← XPow_one, ← XPow_neg_one, ← XPow_add, add_neg_cancel, XPow_zero]

/-- Inverse cancellation `XInv i * X i = 1`. -/
@[simp]
theorem XInv_mul_X [Semiring R] (i : σ) :
    (XInv i : MvLaurentPolynomial σ R) * X i = 1 := by
  rw [← XPow_neg_one, ← XPow_one, ← XPow_add, neg_add_cancel, XPow_zero]

/-- Opposite-exponent cancellation `XPow i k * XPow i (-k) = 1`. -/
@[simp]
theorem XPow_mul_XPow_neg [Semiring R] (i : σ) (k : ℤ) :
    (XPow i k : MvLaurentPolynomial σ R) * XPow i (-k) = 1 := by
  rw [← XPow_add, add_neg_cancel, XPow_zero]

/-- Opposite-exponent cancellation `XPow i (-k) * XPow i k = 1`. -/
@[simp]
theorem XPow_neg_mul_XPow [Semiring R] (i : σ) (k : ℤ) :
    (XPow i (-k) : MvLaurentPolynomial σ R) * XPow i k = 1 := by
  rw [← XPow_add, neg_add_cancel, XPow_zero]

/-- Commutativity of monomial powers `XPow i m` and `XPow j n`. -/
theorem commute_XPow [Semiring R] (i j : σ) (m n : ℤ) :
    Commute (XPow i m : MvLaurentPolynomial σ R) (XPow j n) := by
  rw [Commute, SemiconjBy, XPow_def, XPow_def, single_mul_single, single_mul_single, add_comm]

/-- Commutativity of indeterminates `X i` and `X j`. -/
theorem commute_X [Semiring R] (i j : σ) :
    Commute (X i : MvLaurentPolynomial σ R) (X j) :=
  commute_XPow i j 1 1

/-- Commutativity of inverse indeterminates `XInv i` and `XInv j`. -/
theorem commute_XInv [Semiring R] (i j : σ) :
    Commute (XInv i : MvLaurentPolynomial σ R) (XInv j) :=
  commute_XPow i j (-1) (-1)

/-- Commutativity of `X i` and `XInv j`. -/
theorem commute_X_XInv [Semiring R] (i j : σ) :
    Commute (X i : MvLaurentPolynomial σ R) (XInv j) :=
  commute_XPow i j 1 (-1)

/-- Every Laurent monomial power `XPow i k` is a unit. -/
theorem isUnit_XPow [Semiring R] (i : σ) (k : ℤ) :
    IsUnit (XPow i k : MvLaurentPolynomial σ R) :=
  ⟨⟨XPow i k, XPow i (-k), XPow_mul_XPow_neg i k, XPow_neg_mul_XPow i k⟩, rfl⟩

/-- Every indeterminate `X i` is a unit in `MvLaurentPolynomial σ R`. -/
theorem isUnit_X [Semiring R] (i : σ) : IsUnit (X i : MvLaurentPolynomial σ R) :=
  isUnit_XPow i 1

/-- Every inverse indeterminate `XInv i` is a unit in `MvLaurentPolynomial σ R`. -/
theorem isUnit_XInv [Semiring R] (i : σ) : IsUnit (XInv i : MvLaurentPolynomial σ R) :=
  isUnit_XPow i (-1)

/-- Additive-and-monomial induction principle for multivariate Laurent polynomials. -/
theorem induction_on' [Semiring R] {M : MvLaurentPolynomial σ R → Prop}
    (f : MvLaurentPolynomial σ R) (h_single : ∀ (m : σ →₀ ℤ) (r : R), M (single m r))
    (h_add : ∀ p q, M p → M q → M (p + q)) : M f :=
  AddMonoidAlgebra.induction_linear f (by simpa using h_single 0 0) h_add h_single

/-- Constant term of a multivariate Laurent polynomial: the coefficient of the zero exponent `0`. -/
def constantTerm [Semiring R] (f : MvLaurentPolynomial σ R) : R :=
  f.coeff 0

/-- Definitional unfolding of `constantTerm`. -/
theorem constantTerm_def [Semiring R] (f : MvLaurentPolynomial σ R) :
    f.constantTerm = f.coeff 0 :=
  by rfl

/-- Constant term of `0` is `0`. -/
@[simp, grind =]
theorem constantTerm_zero [Semiring R] :
    (0 : MvLaurentPolynomial σ R).constantTerm = 0 := by
  rw [constantTerm_def, coeff_zero, zero_apply]

/-- Constant term of `1` is `1`. -/
@[simp, grind =]
theorem constantTerm_one [Semiring R] :
    (1 : MvLaurentPolynomial σ R).constantTerm = 1 := by
  rw [constantTerm_def, one_def, coeff_single, Finsupp.single_eq_same]

/-- Constant term of a constant Laurent polynomial `C r` is `r`. -/
theorem constantTerm_C [Semiring R] (r : R) :
    (C r : MvLaurentPolynomial σ R).constantTerm = r := by
  rw [constantTerm_def, C_apply, coeff_single, Finsupp.single_eq_same]

/-- Additivity of `constantTerm`. -/
@[simp, grind =]
theorem constantTerm_add [Semiring R] (f g : MvLaurentPolynomial σ R) :
    (f + g).constantTerm = f.constantTerm + g.constantTerm := by
  rw [constantTerm_def, constantTerm_def, constantTerm_def, coeff_add, add_apply]

/-- Negation compatibility of `constantTerm`. -/
@[simp, grind =]
theorem constantTerm_neg [Ring R] (f : MvLaurentPolynomial σ R) :
    (-f).constantTerm = -f.constantTerm := by
  rw [constantTerm_def, constantTerm_def, coeff_neg, neg_apply]

/-- Subtraction compatibility of `constantTerm`. -/
@[simp, grind =]
theorem constantTerm_sub [Ring R] (f g : MvLaurentPolynomial σ R) :
    (f - g).constantTerm = f.constantTerm - g.constantTerm := by
  rw [constantTerm_def, constantTerm_def, constantTerm_def, coeff_sub, sub_apply]

/-- Scalar multiplication compatibility of `constantTerm`. -/
@[simp]
theorem constantTerm_smul [Monoid S] [Semiring R] [DistribMulAction S R]
    (s : S) (f : MvLaurentPolynomial σ R) :
    (s • f).constantTerm = s • f.constantTerm := by
  rw [constantTerm_def, constantTerm_def, coeff_smul, smul_apply]

/-- Finite-sum compatibility of `constantTerm`. -/
@[simp]
theorem constantTerm_sum {ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MvLaurentPolynomial σ R) :
    (∑ i ∈ s, f i).constantTerm = ∑ i ∈ s, (f i).constantTerm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Constant term of a single monomial `single m r`. -/
@[simp]
theorem constantTerm_single [Semiring R] [DecidableEq σ] (m : σ →₀ ℤ) (r : R) :
    constantTerm (single m r : MvLaurentPolynomial σ R) = if m = 0 then r else 0 := by
  rw [constantTerm_def, coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Constant term of a univariate Laurent monomial power `XPow i k`. -/
@[simp]
theorem constantTerm_XPow [Semiring R] (i : σ) (k : ℤ) :
    (XPow i k : MvLaurentPolynomial σ R).constantTerm = if k = 0 then 1 else 0 := by
  classical
  rw [XPow_def]
  exact (constantTerm_single (σ := σ) (Finsupp.single i k) (1 : R)).trans (by
    simp only [Finsupp.single_eq_zero])

/-- Constant term of `X i` is `0`. -/
@[simp]
theorem constantTerm_X [Semiring R] (i : σ) :
    (X i : MvLaurentPolynomial σ R).constantTerm = 0 := by
  rw [← XPow_one, constantTerm_XPow, ite_eq_right (fun h ↦ one_ne_zero h)]

/-- Constant term of `XInv i` is `0`. -/
@[simp]
theorem constantTerm_XInv [Semiring R] (i : σ) :
    (XInv i : MvLaurentPolynomial σ R).constantTerm = 0 := by
  rw [← XPow_neg_one, constantTerm_XPow, ite_eq_right (by decide : (-1 : ℤ) ≠ 0)]

/-- Constant-left-multiplication compatibility of `constantTerm`. -/
theorem constantTerm_C_mul [Semiring R] (r : R) (f : MvLaurentPolynomial σ R) :
    (C r * f).constantTerm = r * f.constantTerm := by
  classical
  induction f using induction_on' with
  | h_single m a =>
    rw [C_mul_single]
    rw [constantTerm_single (σ := σ), constantTerm_single (σ := σ)]
    split_ifs <;> simp
  | h_add p q hp hq =>
    rw [mul_add, constantTerm_add, constantTerm_add, hp, hq, mul_add]

/-- Constant-right-multiplication compatibility of `constantTerm`. -/
theorem constantTerm_mul_C [Semiring R] (f : MvLaurentPolynomial σ R) (r : R) :
    (f * C r).constantTerm = f.constantTerm * r := by
  classical
  induction f using induction_on' with
  | h_single m a =>
    rw [C_apply, single_mul_single, add_zero]
    rw [constantTerm_single (σ := σ), constantTerm_single (σ := σ)]
    split_ifs <;> simp
  | h_add p q hp hq =>
    rw [add_mul, constantTerm_add, constantTerm_add, hp, hq, add_mul]

/-- Base-ring homomorphism induced on `MvLaurentPolynomial σ R` by `φ : R →+* S`. -/
def mapRingHom [Semiring R] [Semiring S] (φ : R →+* S) :
    MvLaurentPolynomial σ R →+* MvLaurentPolynomial σ S :=
  AddMonoidAlgebra.mapRingHom (σ →₀ ℤ) φ

/-- Definitional unfolding of `mapRingHom`. -/
theorem mapRingHom_def [Semiring R] [Semiring S] (φ : R →+* S) :
    (mapRingHom (σ := σ) φ) = AddMonoidAlgebra.mapRingHom (σ →₀ ℤ) φ :=
  by rfl

/-- Coefficient action of `mapRingHom φ`. -/
@[simp]
theorem coeff_mapRingHom [Semiring R] [Semiring S] (φ : R →+* S)
    (f : MvLaurentPolynomial σ R) (m : σ →₀ ℤ) :
    (mapRingHom φ f).coeff m = φ (f.coeff m) :=
  AddMonoidAlgebra.coeff_mapRingHom φ f m

/-- Action of `mapRingHom φ` on a single monomial `single m r`. -/
@[simp]
theorem mapRingHom_single [Semiring R] [Semiring S] (φ : R →+* S)
    (m : σ →₀ ℤ) (r : R) :
    mapRingHom φ (single m r) = single m (φ r) :=
  AddMonoidAlgebra.mapRingHom_single φ m r

/-- Action of `mapRingHom φ` on a constant Laurent polynomial `C r`. -/
theorem mapRingHom_C [Semiring R] [Semiring S] (φ : R →+* S) (r : R) :
    mapRingHom φ (C r : MvLaurentPolynomial σ R) = C (φ r) := by
  rw [C_apply, mapRingHom_single, C_apply]

/-- Preservation of `XPow i k` under `mapRingHom φ`. -/
@[simp]
theorem mapRingHom_XPow [Semiring R] [Semiring S] (φ : R →+* S) (i : σ) (k : ℤ) :
    mapRingHom φ (XPow i k : MvLaurentPolynomial σ R) = XPow i k := by
  rw [XPow_def, mapRingHom_single, map_one, XPow_def]

/-- Preservation of `X i` under `mapRingHom φ`. -/
@[simp]
theorem mapRingHom_X [Semiring R] [Semiring S] (φ : R →+* S) (i : σ) :
    mapRingHom φ (X i : MvLaurentPolynomial σ R) = X i :=
  mapRingHom_XPow φ i 1

/-- Preservation of `XInv i` under `mapRingHom φ`. -/
@[simp]
theorem mapRingHom_XInv [Semiring R] [Semiring S] (φ : R →+* S) (i : σ) :
    mapRingHom φ (XInv i : MvLaurentPolynomial σ R) = XInv i :=
  mapRingHom_XPow φ i (-1)

/-- Functoriality of `constantTerm` under `mapRingHom φ`. -/
@[simp]
theorem constantTerm_mapRingHom [Semiring R] [Semiring S] (φ : R →+* S)
    (f : MvLaurentPolynomial σ R) :
    (mapRingHom φ f).constantTerm = φ f.constantTerm := by
  rw [constantTerm_def, coeff_mapRingHom, constantTerm_def]

end Basic

section ToLaurentAlg

variable {σ R : Type*} [CommSemiring R]

/-- Canonical `R`-algebra embedding of multivariate polynomials `MvPolynomial σ R` into
`MvLaurentPolynomial σ R`. -/
def toLaurentAlg : MvPolynomial σ R →ₐ[R] MvLaurentPolynomial σ R :=
  AddMonoidAlgebra.mapDomainAlgHom R R
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

/-- Definitional unfolding of `toLaurentAlg` via `AddMonoidAlgebra.mapDomainAlgHom`. -/
theorem toLaurentAlg_def :
    (toLaurentAlg : MvPolynomial σ R →ₐ[R] MvLaurentPolynomial σ R) =
      AddMonoidAlgebra.mapDomainAlgHom R R
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)) :=
  by rfl

@[simp]
theorem toLaurentAlg_monomial (s : σ →₀ ℕ) (r : R) :
    toLaurentAlg (MvPolynomial.monomial s r) =
      single (s.mapRange Int.ofNat rfl) r := by
  rw [toLaurentAlg_def, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply]
  simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- Compatibility of `toLaurentAlg` with constant embeddings `MvPolynomial.C` and `C`. -/
theorem toLaurentAlg_C (r : R) :
    toLaurentAlg (MvPolynomial.C r : MvPolynomial σ R) = C r := by
  rw [MvPolynomial.C_apply, toLaurentAlg_monomial, Finsupp.mapRange_zero, C_apply]

@[simp]
theorem toLaurentAlg_X (i : σ) :
    toLaurentAlg (MvPolynomial.X i : MvPolynomial σ R) = X i := by
  rw [MvPolynomial.X, toLaurentAlg_monomial, Finsupp.mapRange_single, X_def]
  rfl

/-- Identification of `toLaurentAlg` with `MvPolynomial.aeval X`. -/
theorem toLaurentAlg_eq_aeval :
    (toLaurentAlg : MvPolynomial σ R →ₐ[R] MvLaurentPolynomial σ R) =
      MvPolynomial.aeval X := by
  ext i
  simp

/-- Injectivity of the polynomial-to-Laurent algebra embedding `toLaurentAlg`. -/
theorem toLaurentAlg_injective :
    Function.Injective (toLaurentAlg (σ := σ) (R := R)) := by
  rw [toLaurentAlg_def]
  apply AddMonoidAlgebra.mapDomain_injective
  exact Finsupp.mapRange_injective _ rfl Nat.cast_injective

@[simp]
theorem constantTerm_toLaurentAlg (p : MvPolynomial σ R) :
    (toLaurentAlg p).constantTerm = MvPolynomial.constantCoeff p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [toLaurentAlg_monomial, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_monomial,
      constantTerm_single (σ := σ)]
    have h0 : s.mapRange Int.ofNat rfl = 0 ↔ s = 0 := by
      rw [← Finsupp.mapRange_zero (f := Int.ofNat) (hf := rfl)]
      exact (Finsupp.mapRange_injective Int.ofNat rfl Nat.cast_injective).eq_iff
    simp only [h0, eq_comm]
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- Every monomial exponent in the support of `toLaurentAlg p` is coordinatewise nonnegative. -/
theorem nonneg_of_mem_support_toLaurentAlg (p : MvPolynomial σ R)
    {m : σ →₀ ℤ} (hm : m ∈ (toLaurentAlg p).coeff.support) (i : σ) : 0 ≤ m i := by
  classical
  induction p using MvPolynomial.induction_on' generalizing m with
  | monomial s r =>
    rw [toLaurentAlg_monomial, coeff_single] at hm
    have hsm := Finsupp.support_single_subset hm
    rw [Finset.mem_singleton] at hsm
    subst hsm
    simp [Finsupp.mapRange_apply]
  | add p q hp hq =>
    rw [map_add, coeff_add] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
    · exact hp h
    · exact hq h

end ToLaurentAlg

section LogPDeriv

variable {σ R : Type*}

/-- Logarithmic partial derivative `D_i = x_i ∂/∂x_i` on `MvLaurentPolynomial σ R`, sending
`single m r` to `(m i : R) • single m r`. -/
def logPDeriv [Ring R] (i : σ) :
    MvLaurentPolynomial σ R →ₗ[R] MvLaurentPolynomial σ R where
  toFun f :=
    AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset f.coeff.support (fun m ↦ (m i : R) * f.coeff m) fun m hm ↦ by
        rw [Finsupp.mem_support_iff]
        intro h0
        apply hm
        simp [h0])
  map_add' f g := by
    apply ext
    intro m
    simp [Finsupp.onFinset_apply, mul_add]
  map_smul' r f := by
    apply ext
    intro m
    simp only [RingHom.id_apply, coeff_smul, smul_apply, smul_eq_mul,
      Finsupp.onFinset_apply]
    rw [← mul_assoc, (Int.cast_commute (m i) r).eq, mul_assoc]

/-- Definitional coefficient formula for `logPDeriv i f` at exponent `m`. -/
theorem logPDeriv_def [Ring R] (i : σ) (f : MvLaurentPolynomial σ R) (m : σ →₀ ℤ) :
    (logPDeriv i f).coeff m = (m i : R) * f.coeff m :=
  by rfl

@[simp]
theorem coeff_logPDeriv [Ring R] (i : σ) (f : MvLaurentPolynomial σ R) (m : σ →₀ ℤ) :
    (logPDeriv i f).coeff m = (m i : R) * f.coeff m :=
  by rfl

@[simp]
theorem logPDeriv_single [Ring R] (i : σ) (m : σ →₀ ℤ) (r : R) :
    logPDeriv i (single m r) = (m i : R) • single m r := by
  classical
  apply ext
  intro n
  rw [coeff_logPDeriv, coeff_smul, smul_apply, coeff_single,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rfl
  · rw [mul_zero, mul_zero]

@[simp]
theorem constantTerm_logPDeriv [Ring R] (i : σ) (f : MvLaurentPolynomial σ R) :
    (logPDeriv i f).constantTerm = 0 := by
  rw [constantTerm_def, coeff_logPDeriv, zero_apply, Int.cast_zero, zero_mul]

/-- Vanishing of `logPDeriv i` on constant Laurent polynomials `C r`. -/
theorem logPDeriv_C [Ring R] (i : σ) (r : R) :
    logPDeriv i (C r : MvLaurentPolynomial σ R) = 0 := by
  rw [C_apply, logPDeriv_single, zero_apply, Int.cast_zero, zero_smul]

@[simp]
theorem logPDeriv_one [Ring R] (i : σ) :
    logPDeriv i (1 : MvLaurentPolynomial σ R) = 0 := by
  rw [← map_one C, logPDeriv_C]

@[simp]
theorem logPDeriv_XPow [Ring R] [DecidableEq σ] (i j : σ) (k : ℤ) :
    logPDeriv i (XPow j k : MvLaurentPolynomial σ R) =
      if j = i then (k : R) • XPow j k else 0 := by
  rw [XPow_def, logPDeriv_single, Finsupp.single_apply]
  by_cases h : j = i
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Int.cast_zero, zero_smul]

@[simp]
theorem logPDeriv_XPow_self [Ring R] (i : σ) (k : ℤ) :
    logPDeriv i (XPow i k : MvLaurentPolynomial σ R) = (k : R) • XPow i k := by
  classical
  rw [logPDeriv_XPow, ite_eq_left rfl]

@[simp]
theorem logPDeriv_XPow_of_ne [Ring R] {i j : σ} (h : j ≠ i) (k : ℤ) :
    logPDeriv i (XPow j k : MvLaurentPolynomial σ R) = 0 := by
  classical
  rw [logPDeriv_XPow, ite_eq_right h]

@[simp]
theorem logPDeriv_X_self [Ring R] (i : σ) :
    logPDeriv i (X i : MvLaurentPolynomial σ R) = X i := by
  rw [← XPow_one, logPDeriv_XPow_self, Int.cast_one, one_smul]

@[simp]
theorem logPDeriv_X_of_ne [Ring R] {i j : σ} (h : j ≠ i) :
    logPDeriv i (X j : MvLaurentPolynomial σ R) = 0 := by
  rw [← XPow_one, logPDeriv_XPow_of_ne h]

@[simp]
theorem logPDeriv_XInv_self [Ring R] (i : σ) :
    logPDeriv i (XInv i : MvLaurentPolynomial σ R) = -XInv i := by
  rw [← XPow_neg_one, logPDeriv_XPow_self, Int.cast_neg, Int.cast_one, neg_one_smul]

@[simp]
theorem logPDeriv_XInv_of_ne [Ring R] {i j : σ} (h : j ≠ i) :
    logPDeriv i (XInv j : MvLaurentPolynomial σ R) = 0 := by
  rw [← XPow_neg_one, logPDeriv_XPow_of_ne h]

/-- Leibniz derivation rule for `logPDeriv i` on a product `f * g`. -/
theorem logPDeriv_mul [Ring R] (i : σ) (f g : MvLaurentPolynomial σ R) :
    logPDeriv i (f * g) = logPDeriv i f * g + f * logPDeriv i g := by
  induction f using induction_on' with
  | h_single m a =>
    induction g using induction_on' with
    | h_single n b =>
      rw [single_mul_single, logPDeriv_single, logPDeriv_single, logPDeriv_single,
        AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
        AddMonoidAlgebra.smul_single, single_mul_single, single_mul_single,
        add_apply, Int.cast_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        add_mul, ← AddMonoidAlgebra.single_add]
      congr 2
      · rw [mul_assoc]
      · rw [← mul_assoc, (Int.cast_commute (n i) a).eq, mul_assoc]
    | h_add g₁ g₂ hg₁ hg₂ =>
      rw [mul_add, map_add, hg₁, hg₂, map_add, mul_add, mul_add]
      abel
  | h_add f₁ f₂ hf₁ hf₂ =>
    rw [add_mul, map_add, hf₁, hf₂, map_add, add_mul, add_mul]
    abel

/-- Power rule for `logPDeriv i` on `f ^ k` over a commutative ring. -/
theorem logPDeriv_pow [CommRing R] (i : σ) (f : MvLaurentPolynomial σ R) :
    ∀ k : ℕ, logPDeriv i (f ^ k) = (k : R) • (f ^ (k - 1) * logPDeriv i f)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', logPDeriv_mul, logPDeriv_pow i f k, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp [add_comm]
    · rw [Nat.add_sub_cancel]
      simp only [smul_eq_C_mul, C_eq_natCast, pow_succ' f k]
      push_cast
      rw [mul_left_comm f ((k : MvLaurentPolynomial σ R) + 1), ← mul_assoc f (f ^ k),
        mul_comm (logPDeriv i f) (f * f ^ k)]
      conv_lhs =>
        lhs
        rw [← one_mul (f * f ^ k * logPDeriv i f)]
      rw [← add_mul, add_comm (1 : MvLaurentPolynomial σ R)]

/-- Finite-product derivation rule for `logPDeriv i`. -/
theorem logPDeriv_prod {ι : Type*} [CommRing R] (i : σ) (s : Finset ι)
    (f : ι → MvLaurentPolynomial σ R) [DecidableEq ι] :
    logPDeriv i (∏ j ∈ s, f j) =
      ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * logPDeriv i (f j) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, logPDeriv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
    · apply Finset.sum_congr rfl
      intro j hj
      have hne : a ≠ j := (ne_of_mem_of_not_mem hj ha).symm
      have hnot : a ∉ s.erase j := fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
      have hins : insert a (s.erase j) = (insert a s).erase j := by
        ext x
        by_cases hxa : x = a <;> by_cases hxj : x = j <;>
          simp [Finset.mem_insert, Finset.mem_erase, hxa, hxj, hne, hne.symm]
      rw [← mul_assoc, ← Finset.prod_insert hnot, hins]

/-- Vanishing of `logPDeriv i f` when variable `i` has zero exponent across the support of `f`. -/
theorem logPDeriv_eq_zero_of_forall_apply_eq_zero [Ring R] (i : σ)
    {f : MvLaurentPolynomial σ R} (h : ∀ m ∈ f.coeff.support, m i = 0) :
    logPDeriv i f = 0 := by
  apply ext
  intro m
  rw [coeff_logPDeriv, coeff_zero, zero_apply]
  by_cases hm : m ∈ f.coeff.support
  · rw [h m hm, Int.cast_zero, zero_mul]
  · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

end LogPDeriv

section Rename

variable {σ τ α R : Type*} [CommSemiring R]

/-- Variable renaming `MvLaurentPolynomial σ R →ₐ[R] MvLaurentPolynomial τ R` induced by
`f : σ → τ`. -/
def rename (f : σ → τ) : MvLaurentPolynomial σ R →ₐ[R] MvLaurentPolynomial τ R :=
  AddMonoidAlgebra.mapDomainAlgHom R R (Finsupp.mapDomain.addMonoidHom f)

/-- Definitional unfolding of `rename` via `AddMonoidAlgebra.mapDomainAlgHom`. -/
theorem rename_def (f : σ → τ) :
    (rename (R := R) f) =
      AddMonoidAlgebra.mapDomainAlgHom R R (Finsupp.mapDomain.addMonoidHom f) :=
  by rfl

@[simp]
theorem rename_single (f : σ → τ) (m : σ →₀ ℤ) (r : R) :
    rename f (single m r) = single (m.mapDomain f) r := by
  rw [rename_def]
  simp

/-- Action of `rename f` on a constant Laurent polynomial `C r`. -/
theorem rename_C (f : σ → τ) (r : R) :
    rename f (C r : MvLaurentPolynomial σ R) = C r := by
  rw [C_apply, rename_single, Finsupp.mapDomain_zero, C_apply]

@[simp]
theorem rename_XPow (f : σ → τ) (i : σ) (k : ℤ) :
    rename f (XPow i k : MvLaurentPolynomial σ R) = XPow (f i) k := by
  rw [XPow_def, rename_single, Finsupp.mapDomain_single, XPow_def]

@[simp]
theorem rename_X (f : σ → τ) (i : σ) :
    rename f (X i : MvLaurentPolynomial σ R) = X (f i) :=
  rename_XPow f i 1

@[simp]
theorem rename_XInv (f : σ → τ) (i : σ) :
    rename f (XInv i : MvLaurentPolynomial σ R) = XInv (f i) :=
  rename_XPow f i (-1)

@[simp]
theorem rename_id : rename id = AlgHom.id R (MvLaurentPolynomial σ R) := by
  ext m
  simp

/-- Pointwise identity law `rename id p = p`. -/
theorem rename_id_apply (p : MvLaurentPolynomial σ R) : rename id p = p := by
  rw [rename_id, AlgHom.id_apply]

@[simp]
theorem rename_rename (f : σ → τ) (g : τ → α) (p : MvLaurentPolynomial σ R) :
    rename g (rename f p) = rename (g ∘ f) p := by
  induction p using induction_on' with
  | h_single m r =>
    rw [rename_single, rename_single, rename_single, Finsupp.mapDomain_comp]
  | h_add p q hp hq =>
    simp [hp, hq]

/-- Preservation of `constantTerm` under `rename f` when `f` is injective. -/
theorem constantTerm_rename_of_injective {f : σ → τ} (hf : Function.Injective f)
    (p : MvLaurentPolynomial σ R) :
    (rename f p).constantTerm = p.constantTerm := by
  classical
  induction p using induction_on' with
  | h_single m r =>
    rw [rename_single, constantTerm_single (σ := τ), constantTerm_single (σ := σ)]
    have h0 : m.mapDomain f = 0 ↔ m = 0 := by
      rw [← Finsupp.mapDomain_zero (f := f)]
      exact (Finsupp.mapDomain_injective hf).eq_iff
    simp only [h0]
  | h_add p q hp hq =>
    simp [hp, hq]

/-- Equivalence of multivariate Laurent polynomial algebras induced by a bijection of variables
`e : σ ≃ τ`. -/
def renameEquiv (e : σ ≃ τ) :
    MvLaurentPolynomial σ R ≃ₐ[R] MvLaurentPolynomial τ R :=
  AlgEquiv.ofAlgHom (rename e) (rename e.symm)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        simp only [AlgHom.coe_comp, Function.comp_apply, rename_single, AlgHom.coe_id, id_eq]
        rw [← Finsupp.mapDomain_fun_comp]
        simp
      · ext
    )
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        simp only [AlgHom.coe_comp, Function.comp_apply, rename_single, AlgHom.coe_id, id_eq]
        rw [← Finsupp.mapDomain_fun_comp]
        simp
      · ext
    )

/-- Underlying algebra homomorphism of `renameEquiv e` equals `rename e`. -/
theorem renameEquiv_def (e : σ ≃ τ) :
    (renameEquiv (R := R) e).toAlgHom = rename e :=
  by rfl

@[simp]
theorem coe_renameEquiv (e : σ ≃ τ) :
    ⇑(renameEquiv (R := R) e) = rename e :=
  by rfl

@[simp]
theorem renameEquiv_symm (e : σ ≃ τ) :
    (renameEquiv (R := R) e).symm = renameEquiv e.symm :=
  by rfl

/-- Action of `renameEquiv e` on a constant Laurent polynomial `C r`. -/
theorem renameEquiv_C (e : σ ≃ τ) (r : R) :
    renameEquiv e (C r : MvLaurentPolynomial σ R) = C r :=
  rename_C e r

@[simp]
theorem renameEquiv_XPow (e : σ ≃ τ) (i : σ) (k : ℤ) :
    renameEquiv e (XPow i k : MvLaurentPolynomial σ R) = XPow (e i) k :=
  rename_XPow e i k

@[simp]
theorem renameEquiv_X (e : σ ≃ τ) (i : σ) :
    renameEquiv e (X i : MvLaurentPolynomial σ R) = X (e i) :=
  rename_X e i

@[simp]
theorem renameEquiv_XInv (e : σ ≃ τ) (i : σ) :
    renameEquiv e (XInv i : MvLaurentPolynomial σ R) = XInv (e i) :=
  rename_XInv e i

/-- Preservation of `constantTerm` under a variable equivalence `renameEquiv e`. -/
theorem constantTerm_renameEquiv (e : σ ≃ τ) (p : MvLaurentPolynomial σ R) :
    (renameEquiv e p).constantTerm = p.constantTerm :=
  constantTerm_rename_of_injective e.injective p

end Rename

section Collapse

variable {σ R : Type*}

/-- Projection `killVar i` retaining only monomials in which variable `i` has exponent `0`.
This acts as an algebra homomorphism on Laurent polynomials in which variable `i` appears only
with nonnegative exponents or only with nonpositive exponents. -/
def killVar [Semiring R] (i : σ) :
    MvLaurentPolynomial σ R →ₗ[R] MvLaurentPolynomial σ R where
  toFun f := .ofCoeff (f.coeff.filter fun m : σ →₀ ℤ ↦ m i = 0)
  map_add' f g := by
    apply ext
    intro m
    simp [Finsupp.filter_add]
  map_smul' r f := by
    apply ext
    intro m
    simp only [RingHom.id_apply, coeff_smul, smul_apply, Finsupp.filter_apply]
    split_ifs <;> simp

/-- Definitional unfolding of `killVar i f` via `Finsupp.filter`. -/
theorem killVar_def [Semiring R] (i : σ) (f : MvLaurentPolynomial σ R) :
    killVar i f = .ofCoeff (f.coeff.filter fun m : σ →₀ ℤ ↦ m i = 0) :=
  by rfl

@[simp]
theorem coeff_killVar [Semiring R] (i : σ) (f : MvLaurentPolynomial σ R) (m : σ →₀ ℤ) :
    (killVar i f).coeff m = if m i = 0 then f.coeff m else 0 := by
  rw [killVar_def, coeff_ofCoeff, Finsupp.filter_apply]

@[simp]
theorem constantTerm_killVar [Semiring R] (i : σ) (f : MvLaurentPolynomial σ R) :
    (killVar i f).constantTerm = f.constantTerm := by
  rw [constantTerm_def, coeff_killVar, zero_apply, ite_eq_left rfl, constantTerm_def]

@[simp]
theorem killVar_single [Semiring R] (i : σ) (m : σ →₀ ℤ) (r : R) :
    killVar i (single m r) = if m i = 0 then single m r else 0 := by
  classical
  apply ext
  intro n
  simp only [coeff_killVar, coeff_single, Finsupp.single_apply]
  by_cases hnm : n = m
  · subst hnm
    by_cases hm : n i = 0 <;> simp [hm]
  · by_cases hm : m i = 0 <;> simp [hm, hnm]

/-- Action of `killVar i` on a constant Laurent polynomial `C r`. -/
theorem killVar_C [Semiring R] (i : σ) (r : R) :
    killVar i (C r : MvLaurentPolynomial σ R) = C r := by
  rw [C_apply, killVar_single, zero_apply, ite_eq_left rfl]

@[simp]
theorem killVar_one [Semiring R] (i : σ) :
    killVar i (1 : MvLaurentPolynomial σ R) = 1 := by
  rw [← map_one C, killVar_C]

@[simp]
theorem killVar_XPow [Semiring R] [DecidableEq σ] (i j : σ) (k : ℤ) :
    killVar i (XPow j k : MvLaurentPolynomial σ R) =
      if j ≠ i ∨ k = 0 then XPow j k else 0 := by
  rw [XPow_def, killVar_single, Finsupp.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp]
theorem killVar_X_self [Semiring R] (i : σ) :
    killVar i (X i : MvLaurentPolynomial σ R) = 0 := by
  classical
  rw [← XPow_one, killVar_XPow, ite_eq_right (by simp)]

@[simp]
theorem killVar_XInv_self [Semiring R] (i : σ) :
    killVar i (XInv i : MvLaurentPolynomial σ R) = 0 := by
  classical
  rw [← XPow_neg_one, killVar_XPow, ite_eq_right (by simp)]

@[simp]
theorem killVar_X_of_ne [Semiring R] {i j : σ} (h : j ≠ i) :
    killVar i (X j : MvLaurentPolynomial σ R) = X j := by
  classical
  rw [← XPow_one, killVar_XPow, ite_eq_left (Or.inl h)]

@[simp]
theorem killVar_XInv_of_ne [Semiring R] {i j : σ} (h : j ≠ i) :
    killVar i (XInv j : MvLaurentPolynomial σ R) = XInv j := by
  classical
  rw [← XPow_neg_one, killVar_XPow, ite_eq_left (Or.inl h)]

/-- Fixed-point property `killVar i f = f` when variable `i` has zero exponent on the support. -/
theorem killVar_eq_self_of_forall_apply_eq_zero [Semiring R] (i : σ)
    {f : MvLaurentPolynomial σ R} (h : ∀ m ∈ f.coeff.support, m i = 0) :
    killVar i f = f := by
  apply ext
  intro m
  rw [coeff_killVar]
  split_ifs with hm
  · rfl
  · symm
    by_contra hne
    exact hm (h m (Finsupp.mem_support_iff.mpr hne))

private theorem killVar_mul_aux [Semiring R] (i : σ) {f g : MvLaurentPolynomial σ R}
    (h : ∀ m ∈ f.coeff.support, ∀ k ∈ g.coeff.support, m i + k i = 0 → m i = 0 ∧ k i = 0) :
    killVar i (f * g) = killVar i f * killVar i g := by
  classical
  apply ext
  intro u
  rw [coeff_killVar, coeff_mul, coeff_mul]
  by_cases hu : u i = 0
  · rw [ite_eq_left hu]
    simp only [Finsupp.sum]
    have hsub1 : (killVar i f).coeff.support ⊆ f.coeff.support := by
      intro m hm
      rw [Finsupp.mem_support_iff, coeff_killVar] at hm
      rw [Finsupp.mem_support_iff]
      split_ifs at hm with h0
      · exact hm
      · exact (hm rfl).elim
    have hsub2 : (killVar i g).coeff.support ⊆ g.coeff.support := by
      intro k hk
      rw [Finsupp.mem_support_iff, coeff_killVar] at hk
      rw [Finsupp.mem_support_iff]
      split_ifs at hk with h0
      · exact hk
      · exact (hk rfl).elim
    rw [Finset.sum_subset hsub1 (fun m _ hm ↦ by
      rw [Finsupp.mem_support_iff, not_not] at hm
      simp [hm])]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_subset hsub2 (fun k _ hk ↦ by
      rw [Finsupp.mem_support_iff, not_not] at hk
      simp [hk])]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [coeff_killVar]
    by_cases heq : m + k = u
    · rw [ite_eq_left heq, ite_eq_left heq]
      by_cases hm0 : m i = 0 <;> by_cases hk0 : k i = 0
      · simp [hm0, hk0]
      · exfalso
        exact hk0 (h m hm k hk (by rw [← add_apply, heq, hu])).2
      · exfalso
        exact hm0 (h m hm k hk (by rw [← add_apply, heq, hu])).1
      · exfalso
        exact hm0 (h m hm k hk (by rw [← add_apply, heq, hu])).1
    · rw [ite_eq_right heq, ite_eq_right heq]
  · rw [ite_eq_right hu]
    symm
    simp only [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with heq
    · have hm0 : (killVar i f).coeff m = 0 ∨ (killVar i g).coeff k = 0 := by
        by_contra hne
        rw [not_or, coeff_killVar, coeff_killVar] at hne
        rcases hne with ⟨h1, h2⟩
        split_ifs at h1 with hm0
        · split_ifs at h2 with hk0
          · apply hu
            rw [← heq, add_apply, hm0, hk0, add_zero]
          · exact h2 rfl
        · exact h1 rfl
      rcases hm0 with h0 | h0 <;> simp [h0]
    · rfl

/-- Multiplicativity of `killVar i` when both factors have nonnegative exponents in variable `i`. -/
theorem killVar_mul_of_nonneg [Semiring R] (i : σ) {f g : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, 0 ≤ m i) (hg : ∀ m ∈ g.coeff.support, 0 ≤ m i) :
    killVar i (f * g) = killVar i f * killVar i g :=
  killVar_mul_aux i fun m hm k hk hsum ↦ by
    have hm0 := hf m hm
    have hk0 := hg k hk
    omega

/-- Multiplicativity of `killVar i` when both factors have nonpositive exponents in variable `i`. -/
theorem killVar_mul_of_nonpos [Semiring R] (i : σ) {f g : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, m i ≤ 0) (hg : ∀ m ∈ g.coeff.support, m i ≤ 0) :
    killVar i (f * g) = killVar i f * killVar i g :=
  killVar_mul_aux i fun m hm k hk hsum ↦ by
    have hm0 := hf m hm
    have hk0 := hg k hk
    omega

/-- Closure of an additively closed exponent predicate `P` across the support of `f * g`. -/
theorem mem_support_mul_of_forall [Semiring R] (P : (σ →₀ ℤ) → Prop)
    (hadd : ∀ a b, P a → P b → P (a + b)) {f g : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, P m) (hg : ∀ k ∈ g.coeff.support, P k)
    {u : σ →₀ ℤ} (hu : u ∈ (f * g).coeff.support) : P u := by
  classical
  rw [Finsupp.mem_support_iff, coeff_mul] at hu
  by_contra hPu
  apply hu
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro k hk
  split_ifs with heq
  · exfalso
    exact hPu (heq ▸ hadd m k (hf m hm) (hg k hk))
  · rfl

/-- Closure of a submonoid exponent predicate `P` across the support of a power `f ^ n`. -/
theorem mem_support_pow_of_forall [Semiring R] (P : (σ →₀ ℤ) → Prop)
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) {f : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, P m) (n : ℕ)
    {u : σ →₀ ℤ} (hu : u ∈ (f ^ n).coeff.support) : P u := by
  classical
  induction n generalizing u with
  | zero =>
    rw [pow_zero, one_def, coeff_single] at hu
    have hu0 := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu0
    exact hu0 ▸ hzero
  | succ n ih =>
    rw [pow_succ'] at hu
    exact mem_support_mul_of_forall P hadd hf (fun k hk ↦ ih hk) hu

/-- Closure of a submonoid exponent predicate `P` across the support of a finite product. -/
theorem mem_support_prod_of_forall {ι : Type*} [CommSemiring R] (P : (σ →₀ ℤ) → Prop)
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (s : Finset ι)
    (f : ι → MvLaurentPolynomial σ R)
    (hf : ∀ j ∈ s, ∀ m ∈ (f j).coeff.support, P m)
    {u : σ →₀ ℤ} (hu : u ∈ (∏ j ∈ s, f j).coeff.support) : P u := by
  classical
  induction s using Finset.induction generalizing u with
  | empty =>
    rw [Finset.prod_empty, one_def, coeff_single] at hu
    have hu0 := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at hu0
    exact hu0 ▸ hzero
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hu
    exact mem_support_mul_of_forall P hadd
      (hf a (Finset.mem_insert_self a s))
      (fun k hk ↦ ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hk) hu

/-- Compatibility of `killVar i` with natural powers when variable `i` has nonnegative exponents. -/
theorem killVar_pow_of_nonneg [Semiring R] (i : σ) {f : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, 0 ≤ m i) (n : ℕ) :
    killVar i (f ^ n) = (killVar i f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', killVar_mul_of_nonneg i hf
      (fun u hu ↦ mem_support_pow_of_forall (fun m ↦ 0 ≤ m i) (by simp)
        (fun a b ha hb ↦ by rw [add_apply]; omega) hf n hu), ih]

/-- Compatibility of `killVar i` with natural powers when variable `i` has nonpositive exponents. -/
theorem killVar_pow_of_nonpos [Semiring R] (i : σ) {f : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, m i ≤ 0) (n : ℕ) :
    killVar i (f ^ n) = (killVar i f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', killVar_mul_of_nonpos i hf
      (fun u hu ↦ mem_support_pow_of_forall (fun m ↦ m i ≤ 0) (by simp)
        (fun a b ha hb ↦ by rw [add_apply]; omega) hf n hu), ih]

/-- Multiplicativity of `killVar i` on finite products with nonnegative `i`-exponents. -/
theorem killVar_prod_of_nonneg {ι : Type*} [CommSemiring R] (i : σ) (s : Finset ι)
    (f : ι → MvLaurentPolynomial σ R)
    (hf : ∀ j ∈ s, ∀ m ∈ (f j).coeff.support, 0 ≤ m i) :
    killVar i (∏ j ∈ s, f j) = ∏ j ∈ s, killVar i (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, killVar_mul_of_nonneg i
      (hf a (Finset.mem_insert_self a s))
      (fun u hu ↦ mem_support_prod_of_forall (fun m ↦ 0 ≤ m i) (by simp)
        (fun x y hx hy ↦ by rw [add_apply]; omega) s f
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hu),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Multiplicativity of `killVar i` on finite products with nonpositive `i`-exponents. -/
theorem killVar_prod_of_nonpos {ι : Type*} [CommSemiring R] (i : σ) (s : Finset ι)
    (f : ι → MvLaurentPolynomial σ R)
    (hf : ∀ j ∈ s, ∀ m ∈ (f j).coeff.support, m i ≤ 0) :
    killVar i (∏ j ∈ s, f j) = ∏ j ∈ s, killVar i (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, killVar_mul_of_nonpos i
      (hf a (Finset.mem_insert_self a s))
      (fun u hu ↦ mem_support_prod_of_forall (fun m ↦ m i ≤ 0) (by simp)
        (fun x y hx hy ↦ by rw [add_apply]; omega) s f
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hu),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Vanishing of `(XPow i k * f).constantTerm` for `k > 0` when `f` has nonnegative `i`-degree. -/
theorem constantTerm_XPow_mul_eq_zero_of_nonneg [Semiring R] (i : σ) {k : ℤ} (hk : 0 < k)
    {f : MvLaurentPolynomial σ R} (hf : ∀ m ∈ f.coeff.support, 0 ≤ m i) :
    (XPow i k * f).constantTerm = 0 := by
  classical
  rw [← constantTerm_killVar i, killVar_mul_of_nonneg i
    (fun m hm ↦ by
      rw [XPow_def, coeff_single] at hm
      have hmk := Finsupp.support_single_subset hm
      rw [Finset.mem_singleton] at hmk
      subst hmk
      rw [Finsupp.single_apply, ite_eq_left rfl]
      exact hk.le) hf,
    killVar_XPow, ite_eq_right (by simp [hk.ne']), zero_mul, constantTerm_zero]

/-- Vanishing of `(XPow i k * f).constantTerm` for `k < 0` when `f` has nonpositive `i`-degree. -/
theorem constantTerm_XPow_mul_eq_zero_of_nonpos [Semiring R] (i : σ) {k : ℤ} (hk : k < 0)
    {f : MvLaurentPolynomial σ R} (hf : ∀ m ∈ f.coeff.support, m i ≤ 0) :
    (XPow i k * f).constantTerm = 0 := by
  classical
  rw [← constantTerm_killVar i, killVar_mul_of_nonpos i
    (fun m hm ↦ by
      rw [XPow_def, coeff_single] at hm
      have hmk := Finsupp.support_single_subset hm
      rw [Finset.mem_singleton] at hmk
      subst hmk
      rw [Finsupp.single_apply, ite_eq_left rfl]
      exact hk.le) hf,
    killVar_XPow, ite_eq_right (by simp [hk.ne]), zero_mul, constantTerm_zero]

/-- Total degree (sum of all integer exponents) of a Laurent monomial `m : σ →₀ ℤ`. -/
def totalDeg (m : σ →₀ ℤ) : ℤ :=
  m.sum fun _ k ↦ k

/-- Definitional unfolding of `totalDeg m` as `m.sum (fun _ k ↦ k)`. -/
theorem totalDeg_def (m : σ →₀ ℤ) : totalDeg m = m.sum fun _ k ↦ k :=
  by rfl

@[simp]
theorem totalDeg_zero : totalDeg (0 : σ →₀ ℤ) = 0 := by
  rw [totalDeg_def, Finsupp.sum_zero_index]

@[simp]
theorem totalDeg_add (m n : σ →₀ ℤ) : totalDeg (m + n) = totalDeg m + totalDeg n := by
  rw [totalDeg_def, totalDeg_def, totalDeg_def,
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

@[simp]
theorem totalDeg_single (i : σ) (k : ℤ) : totalDeg (Finsupp.single i k) = k := by
  rw [totalDeg_def, Finsupp.sum_single_index rfl]

/-- A coordinatewise nonnegative exponent vector of total degree `0` equals `0`. -/
theorem eq_zero_of_nonneg_of_totalDeg_eq_zero {m : σ →₀ ℤ}
    (hm : ∀ i, 0 ≤ m i) (hdeg : totalDeg m = 0) : m = 0 := by
  ext i
  rw [zero_apply]
  by_cases hi : i ∈ m.support
  · have hsum : m.sum (fun _ k ↦ k) = 0 := hdeg
    rw [Finsupp.sum] at hsum
    exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hm j) |>.mp hsum i hi
  · exact Finsupp.notMem_support_iff.mp hi

/-- Multiplicativity of `constantTerm` on `f * g` when `f` has nonnegative exponents and `g` is
homogeneous of total degree `0`. -/
theorem constantTerm_mul_of_totalDeg_zero [Semiring R] {f g : MvLaurentPolynomial σ R}
    (hf : ∀ m ∈ f.coeff.support, ∀ i, 0 ≤ m i)
    (hg : ∀ k ∈ g.coeff.support, totalDeg k = 0) :
    (f * g).constantTerm = f.constantTerm * g.constantTerm := by
  classical
  rw [constantTerm_def, coeff_mul, constantTerm_def, constantTerm_def]
  simp only [Finsupp.sum]
  by_cases hf0 : (0 : σ →₀ ℤ) ∈ f.coeff.support
  · rw [Finset.sum_eq_single 0]
    · by_cases hg0 : (0 : σ →₀ ℤ) ∈ g.coeff.support
      · rw [Finset.sum_eq_single 0]
        · rw [zero_add, ite_eq_left rfl]
        · intro k _ hk0
          rw [zero_add, ite_eq_right hk0]
        · intro hk0; exact absurd hg0 hk0
      · rw [Finsupp.notMem_support_iff.mp hg0, mul_zero]
        apply Finset.sum_eq_zero
        intro k hk
        by_cases hk0 : k = 0
        · exact absurd (hk0 ▸ hk) hg0
        · rw [zero_add, ite_eq_right hk0]
    · intro m hm hm0
      apply Finset.sum_eq_zero
      intro k hk
      split_ifs with hmk
      · exfalso
        have hdeg : totalDeg m + totalDeg k = 0 := by
          rw [← totalDeg_add, hmk, totalDeg_zero]
        rw [hg k hk, add_zero] at hdeg
        exact hm0 (eq_zero_of_nonneg_of_totalDeg_eq_zero (hf m hm) hdeg)
      · rfl
    · intro h0; exact absurd hf0 h0
  · rw [Finsupp.notMem_support_iff.mp hf0, zero_mul]
    apply Finset.sum_eq_zero
    intro m hm
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with hmk
    · exfalso
      have hdeg : totalDeg m + totalDeg k = 0 := by
        rw [← totalDeg_add, hmk, totalDeg_zero]
      rw [hg k hk, add_zero] at hdeg
      have hm0 := eq_zero_of_nonneg_of_totalDeg_eq_zero (hf m hm) hdeg
      exact hf0 (hm0 ▸ hm)
    · rfl

end Collapse

end MvLaurentPolynomial

end PaperLib
