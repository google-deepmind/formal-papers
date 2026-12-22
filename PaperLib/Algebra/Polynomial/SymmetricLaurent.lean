module

public import PaperLib.Algebra.Polynomial.FoxMilnor

import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Symmetric Laurent Polynomials and Unit-Equivalence Rigidity

This module develops evaluation at `T = 1` (`LaurentPolynomial.evalOne`) and inversion symmetry
(`LaurentPolynomial.IsSymmetric`, i.e. `invert p = p`) for univariate Laurent polynomials over
commutative semirings and commutative rings, together with integral-domain and integer
unit-equivalence rigidity (`LaurentPolynomial.LaurentUnitEquiv`) for symmetric Laurent polynomials.

Over any commutative semiring `R`, `LaurentPolynomial.evalOne` is the canonical ring homomorphism
`R[T;T⁻¹] →+* R` sending `T` to `1`, and `LaurentPolynomial.IsSymmetric p` asserts `invert p = p`
(equivalently `p.coeff (-n) = p.coeff n` for all `n : ℤ`). Over any integral domain `R`, two
symmetric Laurent polynomials differing by a unit monomial `C u * T k` must have `k = 0`, so
associated symmetric Laurent polynomials differ only by a unit scalar `C u`. Specializing to
`ℤ[T;T⁻¹]`, unit-equivalent symmetric Laurent polynomials satisfy `p = q ∨ p = -q`, and
normalization at `T = 1` with `q.evalOne ≠ 0` (in particular `p.evalOne = q.evalOne = 1`) forces
exact equality `p = q`.

## Main declarations

* `LaurentPolynomial.evalOne`, `LaurentPolynomial.evalOne_def`, `LaurentPolynomial.evalOne_C`,
  `LaurentPolynomial.evalOne_T`, `LaurentPolynomial.evalOne_invert`,
  `LaurentPolynomial.evalOne_eq_sum`: evaluation at `T = 1` as a ring homomorphism `R[T;T⁻¹] →+* R`
  over a commutative semiring `R`.
* `LaurentPolynomial.IsSymmetric`, `LaurentPolynomial.isSymmetric_iff`,
  `LaurentPolynomial.coeff_neg_of_isSymmetric`, `LaurentPolynomial.isSymmetric_iff_coeff`,
  `LaurentPolynomial.isSymmetric_T_iff`: inversion symmetry `invert p = p`, coefficient
  characterization, closure under ring operations and coefficient maps, Chebyshev/Conway
  presentations over commutative rings, and symmetric half-sum decomposition.
* `LaurentPolynomial.eq_zero_of_isSymmetric_of_eq_C_mul_T`,
  `LaurentPolynomial.associated_iff_exists_isUnit_mul_of_isSymmetric`: integral-domain exponent
  cancellation `k = 0` and unit-scalar characterization of `Associated` for symmetric Laurent
  polynomials.
* `LaurentPolynomial.LaurentUnitEquiv.of_eq`, `LaurentPolynomial.LaurentUnitEquiv.prod`,
  `LaurentPolynomial.LaurentUnitEquiv.mul_cancel_left`,
  `LaurentPolynomial.LaurentUnitEquiv.mul_cancel_right`,
  `LaurentPolynomial.laurentUnitEquiv_iff_eq_or_eq_neg_of_isSymmetric`,
  `LaurentPolynomial.laurentUnitEquiv_iff_eq_of_isSymmetric_of_evalOne`,
  `LaurentPolynomial.laurentUnitEquiv_iff_eq_of_isSymmetric_of_evalOne_eq_one`: unit-equivalence
  cancellation and normalization rigidity in `ℤ[T;T⁻¹]`.
* `LaurentPolynomial.isSymmetric_trefoilLaurent`, `LaurentPolynomial.evalOne_trefoilLaurent`,
  `LaurentPolynomial.not_isSymmetric_T_one`,
  `LaurentPolynomial.exists_isSymmetric_laurentUnitEquiv_neg_ne`,
  `LaurentPolynomial.exists_isSymmetric_evalOne_zero_laurentUnitEquiv_ne`,
  `LaurentPolynomial.exists_not_isSymmetric_evalOne_eq_one_laurentUnitEquiv_ne`: nontriviality
  and hypothesis-sharpness witnesses on `ℤ[T;T⁻¹]`.
-/

@[expose] public section

namespace LaurentPolynomial

section EvalOneCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluation of a Laurent polynomial `p : R[T;T⁻¹]` at `T = 1`, bundled as a ring homomorphism
`R[T;T⁻¹] →+* R` over a commutative semiring `R`. -/
noncomputable def evalOne : R[T;T⁻¹] →+* R :=
  eval₂ (RingHom.id R) 1

/-- Unapplied unfolding equation for `LaurentPolynomial.evalOne`. -/
theorem evalOne_def : (evalOne (R := R) : R[T;T⁻¹] →+* R) = eval₂ (RingHom.id R) 1 :=
  rfl

/-- Applying `LaurentPolynomial.evalOne` to `p : R[T;T⁻¹]` equals `eval₂ (RingHom.id R) 1 p`. -/
theorem evalOne_apply (p : R[T;T⁻¹]) : p.evalOne = eval₂ (RingHom.id R) 1 p :=
  rfl

/-- Evaluating a constant Laurent polynomial `C r` at `T = 1` yields `r`. -/
@[simp, grind =]
theorem evalOne_C (r : R) : (C r : R[T;T⁻¹]).evalOne = r := by
  rw [evalOne_apply, eval₂_C, RingHom.id_apply]

/-- Evaluating any Laurent monomial `T n` at `T = 1` yields `1`. -/
@[simp, grind =]
theorem evalOne_T (n : ℤ) : (T n : R[T;T⁻¹]).evalOne = 1 := by
  rw [evalOne_apply, eval₂_T, one_zpow, Units.val_one]

/-- Evaluating `invert p` at `T = 1` equals evaluating `p` at `T = 1`. -/
@[simp, grind =]
theorem evalOne_invert (p : R[T;T⁻¹]) : (invert p).evalOne = p.evalOne := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n r => simp [map_mul, invert_C, invert_T]

/-- Scalar multiplication scales `evalOne` by the scalar coefficient. -/
@[simp, grind =]
theorem evalOne_smul (r : R) (p : R[T;T⁻¹]) : (r • p).evalOne = r * p.evalOne := by
  rw [smul_eq_C_mul, map_mul, evalOne_C]

/-- Evaluating the Laurent image of an ordinary polynomial `p : R[X]` at `T = 1` equals
`p.eval 1`. -/
@[simp, grind =]
theorem evalOne_toLaurent (p : Polynomial R) : p.toLaurent.evalOne = p.eval 1 := by
  rw [evalOne_apply, eval₂_toLaurent, Polynomial.eval₂_id, Units.val_one]

/-- Evaluation at `T = 1` commutes with coefficientwise ring homomorphisms `f : R →+* S`. -/
theorem evalOne_map {S : Type*} [CommSemiring S] (f : R →+* S) (p : R[T;T⁻¹]) :
    evalOne (AddMonoidAlgebra.mapRingHom ℤ f p : S[T;T⁻¹]) = f p.evalOne := by
  rw [evalOne_apply, evalOne_apply, eval₂_mapRingHom, RingHom.id_comp]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n r => simp [map_mul]

/-- Evaluating `p : R[T;T⁻¹]` at `T = 1` equals the finite sum of its coefficients over its
support. -/
theorem evalOne_eq_sum (p : R[T;T⁻¹]) : p.evalOne = ∑ n ∈ p.coeff.support, p.coeff n := by
  have hid : RingHom.id R = algebraMap R R := rfl
  rw [evalOne_apply, hid]
  calc eval₂ (algebraMap R R) 1 p = p.smeval 1 := eval₂_eq_smeval p 1
    _ = p.coeff.sum fun n r ↦ r • ((1 : Rˣ) ^ n).val := smeval_eq_sum p 1
    _ = ∑ n ∈ p.coeff.support, p.coeff n := by
      simp [Finsupp.sum]

/-- Evaluating `p : R[T;T⁻¹]` at `T = 1` equals the sum of `p.coeff n` over any `Finset ℤ`
containing `p.coeff.support`. -/
theorem evalOne_eq_sum_of_support_subset {p : R[T;T⁻¹]} {s : Finset ℤ}
    (hs : p.coeff.support ⊆ s) : p.evalOne = ∑ n ∈ s, p.coeff n := by
  rw [evalOne_eq_sum]
  exact Finset.sum_subset hs fun n _ hn ↦ Finsupp.notMem_support_iff.mp hn

/-- Evaluating `p * invert p` at `T = 1` equals `p.evalOne ^ 2`. -/
theorem evalOne_mul_invert (p : R[T;T⁻¹]) : (p * invert p).evalOne = p.evalOne ^ 2 := by
  rw [map_mul, evalOne_invert, sq]

/-- Evaluating `T n + T (-n)` at `T = 1` yields `2`. -/
theorem evalOne_T_add_T_neg (n : ℤ) : (T n + T (-n) : R[T;T⁻¹]).evalOne = 2 := by
  simp [one_add_one_eq_two]

end EvalOneCommSemiring

section EvalOneCommRing

variable {R : Type*} [CommRing R]

/-- Evaluating `T n - T (-n)` at `T = 1` over a commutative ring yields `0`. -/
theorem evalOne_T_sub_T_neg (n : ℤ) : (T n - T (-n) : R[T;T⁻¹]).evalOne = 0 := by
  simp

end EvalOneCommRing

section IsSymmetricCommSemiring

variable {R : Type*} [CommSemiring R]

/-- A Laurent polynomial `p : R[T;T⁻¹]` over a commutative semiring `R` is symmetric
(palindromic) if it is fixed by the inversion involution `T ↦ T⁻¹`, i.e., `invert p = p`. -/
def IsSymmetric (p : R[T;T⁻¹]) : Prop :=
  invert p = p

/-- Unapplied unfolding equation for `LaurentPolynomial.IsSymmetric`. -/
theorem isSymmetric_def : IsSymmetric (R := R) = fun p ↦ invert p = p :=
  rfl

/-- Definitional characterization of `LaurentPolynomial.IsSymmetric`: `p.IsSymmetric` holds if and
only if `invert p = p`. -/
@[simp, grind =]
theorem isSymmetric_iff {p : R[T;T⁻¹]} : p.IsSymmetric ↔ invert p = p :=
  Iff.rfl

/-- Dot-notation projection extracting `invert p = p` from `hp : p.IsSymmetric`. -/
theorem IsSymmetric.invert_eq {p : R[T;T⁻¹]} (hp : p.IsSymmetric) : invert p = p :=
  hp

/-- If `p : R[T;T⁻¹]` is symmetric, then `p.coeff (-n) = p.coeff n` for every `n : ℤ`. -/
theorem coeff_neg_of_isSymmetric {p : R[T;T⁻¹]} (hp : p.IsSymmetric) (n : ℤ) :
    p.coeff (-n) = p.coeff n := by
  rw [← invert_apply, hp.invert_eq]

/-- A Laurent polynomial `p : R[T;T⁻¹]` is symmetric if and only if `p.coeff (-n) = p.coeff n` for
all `n : ℤ`. -/
theorem isSymmetric_iff_coeff {p : R[T;T⁻¹]} :
    p.IsSymmetric ↔ ∀ n : ℤ, p.coeff (-n) = p.coeff n :=
  ⟨coeff_neg_of_isSymmetric, fun h ↦
    isSymmetric_iff.mpr <| LaurentPolynomial.ext fun n ↦ by simpa only [invert_apply] using h n⟩

/-- The zero Laurent polynomial `0 : R[T;T⁻¹]` is symmetric. -/
theorem IsSymmetric.zero : (0 : R[T;T⁻¹]).IsSymmetric :=
  isSymmetric_iff.mpr (map_zero invert)

/-- The multiplicative identity `1 : R[T;T⁻¹]` is symmetric. -/
theorem IsSymmetric.one : (1 : R[T;T⁻¹]).IsSymmetric :=
  isSymmetric_iff.mpr (map_one invert)

/-- Every constant Laurent polynomial `C r : R[T;T⁻¹]` is symmetric. -/
theorem IsSymmetric.C (r : R) : (C r : R[T;T⁻¹]).IsSymmetric :=
  isSymmetric_iff.mpr (invert_C r)

/-- For every `n : ℤ`, the palindromic binomial `T n + T (-n) : R[T;T⁻¹]` is symmetric. -/
theorem isSymmetric_T_add_T_neg (n : ℤ) : IsSymmetric (T n + T (-n) : R[T;T⁻¹]) := by
  rw [isSymmetric_iff, map_add, invert_T, invert_T, neg_neg, add_comm]

/-- Symmetric Laurent polynomials are closed under addition. -/
theorem IsSymmetric.add {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    (p + q).IsSymmetric := by
  rw [isSymmetric_iff, map_add, hp.invert_eq, hq.invert_eq]

/-- Symmetric Laurent polynomials are closed under any zero-preserving scalar action on the
coefficients. -/
theorem IsSymmetric.smul {M : Type*} [SMulZeroClass M R] {p : R[T;T⁻¹]} (hp : p.IsSymmetric)
    (c : M) : (c • p).IsSymmetric :=
  isSymmetric_iff_coeff.mpr fun n ↦ by
    change c • p.coeff (-n) = c • p.coeff n
    rw [coeff_neg_of_isSymmetric hp n]

/-- Finite sums of symmetric Laurent polynomials are symmetric. -/
theorem IsSymmetric.sum {ι : Type*} {s : Finset ι} {f : ι → R[T;T⁻¹]}
    (hf : ∀ i ∈ s, (f i).IsSymmetric) : (∑ i ∈ s, f i).IsSymmetric := by
  rw [isSymmetric_iff, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).invert_eq

/-- Symmetric Laurent polynomials are closed under multiplication. -/
theorem IsSymmetric.mul {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    (p * q).IsSymmetric := by
  rw [isSymmetric_iff, map_mul, hp.invert_eq, hq.invert_eq]

/-- Natural powers of symmetric Laurent polynomials are symmetric. -/
theorem IsSymmetric.pow {p : R[T;T⁻¹]} (hp : p.IsSymmetric) (n : ℕ) : (p ^ n).IsSymmetric := by
  rw [isSymmetric_iff, map_pow, hp.invert_eq]

/-- Finite products of symmetric Laurent polynomials are symmetric. -/
theorem IsSymmetric.prod {ι : Type*} {s : Finset ι} {f : ι → R[T;T⁻¹]}
    (hf : ∀ i ∈ s, (f i).IsSymmetric) : (∏ i ∈ s, f i).IsSymmetric := by
  rw [isSymmetric_iff, map_prod]
  exact Finset.prod_congr rfl fun i hi ↦ (hf i hi).invert_eq

/-- For any Laurent polynomial `p : R[T;T⁻¹]`, the reciprocal norm product `p * invert p` is
symmetric. -/
theorem IsSymmetric.mul_invert (p : R[T;T⁻¹]) : (p * invert p).IsSymmetric := by
  rw [isSymmetric_iff, map_mul, involutive_invert, mul_comm]

/-- A Laurent polynomial `invert p` is symmetric if and only if `p` is symmetric. -/
theorem isSymmetric_invert_iff {p : R[T;T⁻¹]} : (invert p).IsSymmetric ↔ p.IsSymmetric :=
  ⟨fun h ↦ isSymmetric_iff.mpr (invert.injective h.invert_eq),
   fun h ↦ isSymmetric_iff.mpr (congr_arg invert h.invert_eq)⟩

/-- Coefficientwise application of a ring homomorphism `f : R →+* S` preserves `IsSymmetric`. -/
theorem IsSymmetric.map {S : Type*} [CommSemiring S] (f : R →+* S) {p : R[T;T⁻¹]}
    (hp : p.IsSymmetric) : IsSymmetric (AddMonoidAlgebra.mapRingHom ℤ f p : S[T;T⁻¹]) :=
  isSymmetric_iff_coeff.mpr fun n ↦ by
    rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_mapRingHom,
      coeff_neg_of_isSymmetric hp n]

/-- An ordinary polynomial `p : R[X]` has symmetric Laurent image `p.toLaurent` if and only if `p`
is a constant polynomial `Polynomial.C (p.coeff 0)`. -/
theorem isSymmetric_toLaurent_iff {p : Polynomial R} :
    p.toLaurent.IsSymmetric ↔ p = Polynomial.C (p.coeff 0) := by
  constructor
  · intro hp
    ext n
    rcases n with _ | n
    · simp
    · have hneg : (p.toLaurent).coeff (-(↑(n + 1) : ℤ)) = 0 := by
        rw [coeff_toLaurent, ← Nat.castEmbedding_apply]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨k, hk⟩
        change (k : ℤ) = -(↑(n + 1) : ℤ) at hk
        omega
      have hpos : p.coeff (n + 1) = (p.toLaurent).coeff (↑(n + 1) : ℤ) := by
        rw [coeff_toLaurent, ← Nat.castEmbedding_apply,
          Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective]
      rw [hpos, ← coeff_neg_of_isSymmetric hp, hneg, Polynomial.coeff_C_succ]
  · intro hp
    rw [hp, Polynomial.toLaurent_C]
    exact IsSymmetric.C _

/-- Over a nontrivial commutative semiring `R`, a Laurent monomial `T n : R[T;T⁻¹]` is symmetric
if and only if `n = 0`. -/
theorem isSymmetric_T_iff [Nontrivial R] {n : ℤ} : IsSymmetric (T n : R[T;T⁻¹]) ↔ n = 0 := by
  constructor
  · intro h
    have hc := congr_arg (fun p : R[T;T⁻¹] ↦ p.coeff n) h.invert_eq
    simp only [invert_T, T_apply, ↓reduceIte] at hc
    split_ifs at hc with hne
    · omega
    · exact absurd hc zero_ne_one
  · rintro rfl
    rw [T_zero]
    exact IsSymmetric.one

/-- Non-vacuity witness: over any nontrivial commutative semiring `R`, there exists a nonzero
symmetric Laurent polynomial in `R[T;T⁻¹]`. -/
theorem exists_isSymmetric_ne_zero [Nontrivial R] :
    ∃ p : R[T;T⁻¹], p ≠ 0 ∧ p.IsSymmetric := by
  refine ⟨T 1 + T (-1), fun h ↦ ?_, isSymmetric_T_add_T_neg 1⟩
  have hc := congr_arg (fun p : R[T;T⁻¹] ↦ p.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_add, add_apply, T_apply, AddMonoidAlgebra.coeff_zero,
    FunLike.coe_zero, Pi.zero_apply] at hc
  split_ifs at hc <;> simp_all

/-- Negative non-tautology witness: over any nontrivial commutative semiring `R`, there exists a
non-symmetric Laurent polynomial in `R[T;T⁻¹]`. -/
theorem exists_not_isSymmetric [Nontrivial R] : ∃ p : R[T;T⁻¹], ¬ p.IsSymmetric :=
  ⟨T 1, mt isSymmetric_T_iff.mp one_ne_zero⟩

/-- For any symmetric Laurent polynomial `p : R[T;T⁻¹]`, evaluating `p` at `T = 1` decomposes as
`p.coeff 0 + 2 * ∑ n ∈ p.coeff.support with 0 < n, p.coeff n`. -/
theorem IsSymmetric.evalOne_eq_coeff_zero_add_two_mul_sum_pos {p : R[T;T⁻¹]}
    (hp : p.IsSymmetric) :
    p.evalOne = p.coeff 0 + 2 * ∑ n ∈ p.coeff.support with 0 < n, p.coeff n := by
  classical
  rw [evalOne_eq_sum]
  have hsplit : p.coeff.support =
      ({n ∈ p.coeff.support | n = 0} ∪ {n ∈ p.coeff.support | 0 < n}) ∪
        {n ∈ p.coeff.support | n < 0} := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · exact Or.inr ⟨hn, hlt⟩
      · exact Or.inl (Or.inl ⟨hn, rfl⟩)
      · exact Or.inl (Or.inr ⟨hn, hgt⟩)
    · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
  have hdisj1 : Disjoint {n ∈ p.coeff.support | n = 0} {n ∈ p.coeff.support | 0 < n} :=
    Finset.disjoint_filter.mpr fun _ _ h0 hlt ↦ by omega
  have hdisj2 : Disjoint ({n ∈ p.coeff.support | n = 0} ∪ {n ∈ p.coeff.support | 0 < n})
      {n ∈ p.coeff.support | n < 0} := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 hlt ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ hgt hlt ↦ by omega⟩
  have hzero : ∑ n ∈ p.coeff.support with n = 0, p.coeff n = p.coeff 0 := by
    by_cases h0 : (0 : ℤ) ∈ p.coeff.support
    · have hfilt : {n ∈ p.coeff.support | n = 0} = {0} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨h0, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · have hfilt : {n ∈ p.coeff.support | n = 0} = ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hn rfl
        exact h0 hn
      rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp h0]
  have hneg : ∑ n ∈ p.coeff.support with n < 0, p.coeff n =
      ∑ n ∈ p.coeff.support with 0 < n, p.coeff n := by
    refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hn ⊢
      refine ⟨?_, by omega⟩
      rw [coeff_neg_of_isSymmetric hp]
      exact hn.1
    · intro _ _ _ _ h
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hn
      refine ⟨-n, ?_, neg_neg n⟩
      simp only [Finset.mem_filter, Finsupp.mem_support_iff]
      exact ⟨by rw [coeff_neg_of_isSymmetric hp]; exact hn.1, by omega⟩
    · intro n _
      exact (coeff_neg_of_isSymmetric hp n).symm
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hzero, hneg, two_mul, add_assoc]

end IsSymmetricCommSemiring

section IsSymmetricCommRing

variable {R : Type*} [CommRing R]

/-- Negation preserves symmetry of Laurent polynomials over a commutative ring. -/
theorem IsSymmetric.neg {p : R[T;T⁻¹]} (hp : p.IsSymmetric) : (-p).IsSymmetric := by
  rw [isSymmetric_iff, map_neg, hp.invert_eq]

/-- `-p` is symmetric if and only if `p` is symmetric over a commutative ring. -/
theorem isSymmetric_neg_iff {p : R[T;T⁻¹]} : (-p).IsSymmetric ↔ p.IsSymmetric :=
  ⟨fun h ↦ by simpa using h.neg, IsSymmetric.neg⟩

/-- Symmetric Laurent polynomials over a commutative ring are closed under subtraction. -/
theorem IsSymmetric.sub {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    (p - q).IsSymmetric := by
  rw [isSymmetric_iff, map_sub, hp.invert_eq, hq.invert_eq]

/-- A Laurent polynomial `p : R[T;T⁻¹]` over a commutative ring `R` is symmetric if and only if it
is a polynomial in `T + T⁻¹`. -/
theorem isSymmetric_iff_exists_eval₂ (p : R[T;T⁻¹]) :
    p.IsSymmetric ↔ ∃ q : Polynomial R, Polynomial.eval₂ C (T 1 + T (-1)) q = p := by
  rw [isSymmetric_iff, invert_eq_self_iff_exists_eval₂]

/-- A Laurent polynomial `p : R[T;T⁻¹]` over a commutative ring `R` is symmetric if and only if it
is a polynomial in the shifted Conway-type generator `T + T⁻¹ - 2`. -/
theorem isSymmetric_iff_exists_eval₂_sub_two (p : R[T;T⁻¹]) :
    p.IsSymmetric ↔ ∃ q : Polynomial R, Polynomial.eval₂ C (T 1 + T (-1) - 2) q = p := by
  rw [isSymmetric_iff, invert_eq_self_iff_exists_eval₂_sub_two]

/-- Evaluating a Conway-type polynomial `q(T + T⁻¹ - 2)` at `T = 1` extracts the constant
coefficient `q.coeff 0`. -/
theorem evalOne_eval₂_sub_two (q : Polynomial R) :
    (Polynomial.eval₂ C (T 1 + T (-1) - 2) q).evalOne = q.coeff 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [map_sum, map_mul, map_pow, evalOne_C, map_sub, map_add, evalOne_T, map_ofNat]
  rw [show (1 + 1 - 2 : R) = 0 by ring]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · simp

end IsSymmetricCommRing

section Rigidity

/-- Over any integral domain `R`, if two symmetric Laurent polynomials `p, q : R[T;T⁻¹]` with
`q ≠ 0` satisfy `p = C u * T k * q` for some `u ≠ 0` and `k : ℤ`, then `k = 0`. -/
theorem eq_zero_of_isSymmetric_of_eq_C_mul_T {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric) (hq0 : q ≠ 0)
    {u : R} (hu : u ≠ 0) {k : ℤ} (h : p = C u * T k * q) : k = 0 := by
  have hC : (C u : R[T;T⁻¹]) ≠ 0 := fun hc ↦
    hu (by simpa using congr_arg (fun r : R[T;T⁻¹] ↦ r.coeff 0) hc)
  have hinv : C u * T (-k) * q = C u * T k * q := by
    calc C u * T (-k) * q = invert (C u * T k * q) := by
          simp [map_mul, invert_C, invert_T, hq.invert_eq]
      _ = invert p := by rw [← h]
      _ = p := hp.invert_eq
      _ = C u * T k * q := h
  have hT : (T (-k) : R[T;T⁻¹]) = T k :=
    mul_left_cancel₀ hC (mul_right_cancel₀ hq0 hinv)
  have hcoeff := congr_arg (fun r : R[T;T⁻¹] ↦ r.coeff k) hT
  simp only [T_apply, ↓reduceIte] at hcoeff
  split_ifs at hcoeff with hne
  · omega
  · exact absurd hcoeff zero_ne_one

/-- Over any integral domain `R`, if two symmetric Laurent polynomials `p, q : R[T;T⁻¹]` satisfy
`p = C u * T k * q` for some `u ≠ 0` and `k : ℤ`, then `p = C u * q`. -/
theorem eq_C_mul_of_isSymmetric_of_eq_C_mul_T {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    {u : R} (hu : u ≠ 0) {k : ℤ} (h : p = C u * T k * q) : p = C u * q := by
  by_cases hq0 : q = 0
  · subst hq0
    simpa using h
  · obtain rfl := eq_zero_of_isSymmetric_of_eq_C_mul_T hp hq hq0 hu h
    simpa using h

/-- Over any integral domain `R`, two symmetric Laurent polynomials `p, q : R[T;T⁻¹]` are
`Associated` in `R[T;T⁻¹]` if and only if `p = C u * q` for some unit `u : R`. -/
theorem associated_iff_exists_isUnit_mul_of_isSymmetric {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[T;T⁻¹]} (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    Associated p q ↔ ∃ u : R, IsUnit u ∧ p = C u * q := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, k, huv⟩ := isUnit_iff.mp (v⁻¹).isUnit
    have hq_eq : q * (↑v⁻¹ : R[T;T⁻¹]) = p := by rw [← hv]; simp
    have hmul : p = C u * T k * q := by
      calc p = (↑v⁻¹ : R[T;T⁻¹]) * q := by rw [← hq_eq, mul_comm]
        _ = C u * T k * q := by rw [huv]
    exact ⟨u, hu, eq_C_mul_of_isSymmetric_of_eq_C_mul_T hp hq hu.ne_zero hmul⟩
  · rintro ⟨u, hu, rfl⟩
    exact associated_unit_mul_left q _ (isUnit_C.mpr hu)

end Rigidity

section IntRigidity

/-- Equality implies Laurent unit equivalence in `ℤ[T;T⁻¹]`. -/
theorem LaurentUnitEquiv.of_eq {p q : ℤ[T;T⁻¹]} (h : p = q) : LaurentUnitEquiv p q :=
  h ▸ LaurentUnitEquiv.refl p

/-- Negating the left argument preserves Laurent unit equivalence in `ℤ[T;T⁻¹]`. -/
theorem LaurentUnitEquiv.neg_left {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    LaurentUnitEquiv (-p) q := by
  have hneg : LaurentUnitEquiv (-p) p := by
    refine laurentUnitEquiv_iff.mpr ⟨-1, 0, Or.inr (Eq.refl (-1)), ?_⟩
    simp
  exact hneg.trans h

/-- Negating the right argument preserves Laurent unit equivalence in `ℤ[T;T⁻¹]`. -/
theorem LaurentUnitEquiv.neg_right {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    LaurentUnitEquiv p (-q) :=
  (h.symm.neg_left).symm

/-- Natural powers preserve Laurent unit equivalence in `ℤ[T;T⁻¹]`. -/
theorem LaurentUnitEquiv.pow {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) (n : ℕ) :
    LaurentUnitEquiv (p ^ n) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LaurentUnitEquiv.refl 1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-- Finite products preserve Laurent unit equivalence in `ℤ[T;T⁻¹]`. -/
theorem LaurentUnitEquiv.prod {ι : Type*} {s : Finset ι} {p q : ι → ℤ[T;T⁻¹]}
    (h : ∀ i ∈ s, LaurentUnitEquiv (p i) (q i)) :
    LaurentUnitEquiv (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact LaurentUnitEquiv.refl 1
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Left cancellation of a nonzero factor `h : ℤ[T;T⁻¹]` for Laurent unit equivalence. -/
theorem LaurentUnitEquiv.mul_cancel_left {h p q : ℤ[T;T⁻¹]} (hh : h ≠ 0) :
    LaurentUnitEquiv (h * p) (h * q) ↔ LaurentUnitEquiv p q := by
  constructor
  · rintro ⟨ε, k, hε, hpq⟩
    refine ⟨ε, k, hε, mul_left_cancel₀ hh ?_⟩
    rw [hpq]
    ring
  · intro hpq
    exact LaurentUnitEquiv.rfl.mul hpq

/-- Right cancellation of a nonzero factor `h : ℤ[T;T⁻¹]` for Laurent unit equivalence. -/
theorem LaurentUnitEquiv.mul_cancel_right {h p q : ℤ[T;T⁻¹]} (hh : h ≠ 0) :
    LaurentUnitEquiv (p * h) (q * h) ↔ LaurentUnitEquiv p q := by
  rw [mul_comm p h, mul_comm q h]
  exact LaurentUnitEquiv.mul_cancel_left hh

/-- Unit-equivalent integer Laurent polynomials have equal evaluations at `T = 1` up to sign. -/
theorem LaurentUnitEquiv.evalOne_eq_or_eq_neg {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    p.evalOne = q.evalOne ∨ p.evalOne = -q.evalOne := by
  rcases laurentUnitEquiv_iff.mp h with ⟨ε, k, rfl | rfl, rfl⟩ <;> simp

/-- Unit-equivalent integer Laurent polynomials have the same `natAbs` at `T = 1`. -/
theorem LaurentUnitEquiv.natAbs_evalOne_eq {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    p.evalOne.natAbs = q.evalOne.natAbs := by
  rcases h.evalOne_eq_or_eq_neg with hpq | hpq
  · rw [hpq]
  · rw [hpq, Int.natAbs_neg]

/-- Two symmetric integer Laurent polynomials `p, q : ℤ[T;T⁻¹]` are unit-equivalent (`p ≐ q`)
if and only if `p = q ∨ p = -q`. -/
theorem laurentUnitEquiv_iff_eq_or_eq_neg_of_isSymmetric {p q : ℤ[T;T⁻¹]}
    (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    LaurentUnitEquiv p q ↔ p = q ∨ p = -q := by
  constructor
  · intro h
    rcases laurentUnitEquiv_iff.mp h with ⟨ε, k, hε, hpq⟩
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
    have hq_mul : p = C ε * q := eq_C_mul_of_isSymmetric_of_eq_C_mul_T hp hq hε0 hpq
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using hq_mul)
    · exact Or.inr (by simpa using hq_mul)
  · rintro (rfl | rfl)
    · exact LaurentUnitEquiv.refl p
    · exact (LaurentUnitEquiv.refl q).neg_left

/-- Two symmetric integer Laurent polynomials `p, q : ℤ[T;T⁻¹]` with equal nonzero evaluation at
`T = 1` are unit-equivalent (`p ≐ q`) if and only if `p = q`. -/
theorem laurentUnitEquiv_iff_eq_of_isSymmetric_of_evalOne {p q : ℤ[T;T⁻¹]}
    (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (heval : p.evalOne = q.evalOne) (hne : q.evalOne ≠ 0) :
    LaurentUnitEquiv p q ↔ p = q := by
  rw [laurentUnitEquiv_iff_eq_or_eq_neg_of_isSymmetric hp hq]
  refine ⟨fun h ↦ h.elim id fun hneg ↦ False.elim ?_, Or.inl⟩
  have h1 : p.evalOne = -q.evalOne := by rw [hneg, map_neg]
  rw [heval] at h1
  omega

/-- Two symmetric integer Laurent polynomials `p, q : ℤ[T;T⁻¹]` normalized to `evalOne = 1` are
unit-equivalent (`p ≐ q`) if and only if `p = q`. -/
theorem laurentUnitEquiv_iff_eq_of_isSymmetric_of_evalOne_eq_one {p q : ℤ[T;T⁻¹]}
    (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (hp1 : p.evalOne = 1) (hq1 : q.evalOne = 1) :
    LaurentUnitEquiv p q ↔ p = q :=
  laurentUnitEquiv_iff_eq_of_isSymmetric_of_evalOne hp hq (hp1.trans hq1.symm) (by simp [hq1])

/-- Two symmetric integer Laurent polynomials `p, q : ℤ[T;T⁻¹]` with equal nonzero evaluation at
`T = 1` are `Associated` in `ℤ[T;T⁻¹]` if and only if `p = q`. -/
theorem associated_iff_eq_of_isSymmetric_of_evalOne {p q : ℤ[T;T⁻¹]}
    (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (heval : p.evalOne = q.evalOne) (hne : q.evalOne ≠ 0) :
    Associated p q ↔ p = q := by
  rw [← laurentUnitEquiv_iff_associated]
  exact laurentUnitEquiv_iff_eq_of_isSymmetric_of_evalOne hp hq heval hne

end IntRigidity

section Witnesses

/-- Positive witness: the symmetrized trefoil Alexander Laurent polynomial `T 1 + T (-1) - 1` in
`ℤ[T;T⁻¹]` is symmetric. -/
theorem isSymmetric_trefoilLaurent : IsSymmetric (T 1 + T (-1) - 1 : ℤ[T;T⁻¹]) :=
  (isSymmetric_T_add_T_neg 1).sub IsSymmetric.one

/-- The symmetrized trefoil Alexander Laurent polynomial `T 1 + T (-1) - 1 : ℤ[T;T⁻¹]` evaluates
to `1` at `T = 1`. -/
theorem evalOne_trefoilLaurent : evalOne (T 1 + T (-1) - 1 : ℤ[T;T⁻¹]) = 1 := by
  simp

/-- Negative non-tautology witness: `T 1 : ℤ[T;T⁻¹]` is not symmetric. -/
theorem not_isSymmetric_T_one : ¬ IsSymmetric (T 1 : ℤ[T;T⁻¹]) :=
  mt isSymmetric_T_iff.mp one_ne_zero

/-- Sharpness witness: symmetry alone (without `evalOne` normalization) permits a nontrivial sign
flip `p ≐ -p` with `p ≠ -p`, realized by the trefoil Laurent polynomial `T 1 + T (-1) - 1`. -/
theorem exists_isSymmetric_laurentUnitEquiv_neg_ne :
    ∃ p : ℤ[T;T⁻¹], p.IsSymmetric ∧ (-p).IsSymmetric ∧ LaurentUnitEquiv p (-p) ∧ p ≠ -p := by
  refine ⟨T 1 + T (-1) - 1, isSymmetric_trefoilLaurent, isSymmetric_trefoilLaurent.neg,
    (LaurentUnitEquiv.refl _).neg_right, fun h ↦ ?_⟩
  have hev := congr_arg evalOne h
  rw [evalOne_trefoilLaurent, map_neg, evalOne_trefoilLaurent] at hev
  omega

/-- Sharpness witness: when `q.evalOne = 0`, even matching `evalOne` on symmetric Laurent
polynomials does not preclude `p ≐ q` with `p ≠ q`, realized by `p = T 1 + T (-1) - 2` and
`q = -p`. -/
theorem exists_isSymmetric_evalOne_zero_laurentUnitEquiv_ne :
    ∃ p q : ℤ[T;T⁻¹],
      p.IsSymmetric ∧ q.IsSymmetric ∧ p.evalOne = q.evalOne ∧ q.evalOne = 0 ∧
        LaurentUnitEquiv p q ∧ p ≠ q := by
  let p : ℤ[T;T⁻¹] := T 1 + T (-1) - 2
  have h2 : (2 : ℤ[T;T⁻¹]).IsSymmetric := isSymmetric_iff.mpr (map_ofNat invert 2)
  have hp_symm : p.IsSymmetric := (isSymmetric_T_add_T_neg 1).sub h2
  have hp_eval : p.evalOne = 0 := by simp [p, map_ofNat]
  have hp_ne : p ≠ -p := by
    intro h
    have hc := congr_arg (fun r : ℤ[T;T⁻¹] ↦ r.coeff 1) h
    simp [p, T_apply] at hc
  refine ⟨p, -p, hp_symm, hp_symm.neg, by simp [hp_eval], by simp [hp_eval],
    (LaurentUnitEquiv.refl p).neg_right, hp_ne⟩

/-- Sharpness witness: normalization `evalOne = 1` without `IsSymmetric` on both polynomials does
not imply `p = q` from `p ≐ q`, realized by `p = T 1` and `q = 1`. -/
theorem exists_not_isSymmetric_evalOne_eq_one_laurentUnitEquiv_ne :
    ∃ p q : ℤ[T;T⁻¹],
      ¬ p.IsSymmetric ∧ q.IsSymmetric ∧ p.evalOne = 1 ∧ q.evalOne = 1 ∧
        LaurentUnitEquiv p q ∧ p ≠ q := by
  refine ⟨T 1, 1, not_isSymmetric_T_one, IsSymmetric.one, by simp, by simp,
    laurentUnitEquiv_T_one, fun h ↦ ?_⟩
  exact not_isSymmetric_T_one (h ▸ IsSymmetric.one)

end Witnesses

end LaurentPolynomial
