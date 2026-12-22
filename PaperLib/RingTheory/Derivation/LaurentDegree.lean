module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Minimum Degree and Degree Arithmetic of Laurent Polynomials

This module develops the minimum-degree and integer-degree calculus of Laurent polynomials over
semirings, rings, and fields, symmetrically extending Mathlib's `LaurentPolynomial.degree`:

1. **Minimum degree (`LaurentPolynomial.minDegree`) and integer bounds
   (`LaurentPolynomial.maxIntDegree`, `LaurentPolynomial.minIntDegree`,
   `LaurentPolynomial.leadingCoeff`, `LaurentPolynomial.trailingCoeff`)**:
   `minDegree f : WithTop ℤ` is the minimum of `f.coeff.support` (with `⊤` at `0`), equipped with
   `@[simp, grind =]` characterization lemmas, `maxIntDegree`/`minIntDegree` bounds for nonzero
   Laurent polynomials, and leading/trailing coefficient support lemmas.
2. **Ultrametric, multiplicative, and subtraction laws (`LaurentPolynomial.le_minDegree_add`,
   `LaurentPolynomial.degree_add_le`, `LaurentPolynomial.le_minDegree_mul`,
   `LaurentPolynomial.degree_mul_le`, `LaurentPolynomial.le_minDegree_sub`,
   `LaurentPolynomial.degree_sub_le`, `LaurentPolynomial.le_minDegree_prod`,
   `LaurentPolynomial.degree_prod_le`)**:
   bounds for sums, products, negations (`LaurentPolynomial.degree_neg`,
   `LaurentPolynomial.minDegree_neg`), and differences, together with
   `LaurentPolynomial.eq_C_mul_T_of_minIntDegree_eq_maxIntDegree`.
3. **Linear independence and leading/trailing cancellation
   (`LaurentPolynomial.linearIndependent_T_of_injective`, `LaurentPolynomial.degree_sub_C_mul_lt`,
   `LaurentPolynomial.lt_minDegree_sub_C_mul`)**:
   linear independence of distinct Laurent monomials over arbitrary rings and leading/trailing-term
   cancellation over fields.

## Main declarations

* `LaurentPolynomial.minDegree`, `LaurentPolynomial.minDegree_def`,
  `LaurentPolynomial.minDegree_zero`, `LaurentPolynomial.minDegree_eq_top_iff`,
  `LaurentPolynomial.minDegree_C_mul_T`, `LaurentPolynomial.minDegree_T`,
  `LaurentPolynomial.minDegree_C`, `LaurentPolynomial.minDegree_one`,
  `LaurentPolynomial.le_minDegree_C_mul_T`, `LaurentPolynomial.le_minDegree_T`,
  `LaurentPolynomial.zero_le_minDegree_C`, `LaurentPolynomial.zero_le_minDegree_one`: minimum
  degree of Laurent polynomials.
* `LaurentPolynomial.maxIntDegree`, `LaurentPolynomial.minIntDegree`,
  `LaurentPolynomial.leadingCoeff`, `LaurentPolynomial.trailingCoeff`: integer degree bounds and
  leading/trailing coefficients.
* `LaurentPolynomial.le_minDegree_add`, `LaurentPolynomial.degree_add_le`,
  `LaurentPolynomial.le_minDegree_sum`, `LaurentPolynomial.degree_sum_le`,
  `LaurentPolynomial.le_minDegree_mul`, `LaurentPolynomial.degree_mul_le`,
  `LaurentPolynomial.le_minDegree_prod`, `LaurentPolynomial.degree_prod_le`,
  `LaurentPolynomial.le_minDegree_sub`, `LaurentPolynomial.degree_sub_le`,
  `LaurentPolynomial.degree_one`, `LaurentPolynomial.degree_neg`,
  `LaurentPolynomial.minDegree_neg`: ultrametric and multiplicative degree calculus.
* `LaurentPolynomial.eq_C_mul_T_of_minIntDegree_eq_maxIntDegree`,
  `LaurentPolynomial.linearIndependent_T_of_injective`, `LaurentPolynomial.degree_sub_C_mul_lt`,
  `LaurentPolynomial.lt_minDegree_sub_C_mul`: monomial rigidity, linear independence, and
  leading/trailing-term cancellation.

## References

* Carlos Hermoso, Juan Gerardo Alcázar, *Nonzero Constant Wronskians of Polynomials and Laurent
  Polynomials, and Geometric Consequences*, arXiv:2410.18867 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped LaurentPolynomial

namespace LaurentPolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The minimum degree of a Laurent polynomial takes values in `WithTop ℤ`, returning the minimum
of `f.coeff.support` or `⊤` when `f = 0`. -/
@[expose] def minDegree (f : R[T;T⁻¹]) : WithTop ℤ := f.coeff.support.min

/-- Definitional expansion of `LaurentPolynomial.minDegree`. -/
theorem minDegree_def (f : R[T;T⁻¹]) : f.minDegree = f.coeff.support.min := rfl

/-- The minimum degree of `0` is `⊤`. -/
@[simp, grind =]
theorem minDegree_zero : minDegree (0 : R[T;T⁻¹]) = ⊤ := rfl

/-- A Laurent polynomial has minimum degree `⊤` if and only if it is `0`. -/
@[simp, grind =]
theorem minDegree_eq_top_iff {f : R[T;T⁻¹]} : f.minDegree = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ minDegree_zero⟩
  ext n; rw [minDegree_def, Finset.min_eq_top, Finsupp.support_eq_empty] at h; simp [h]

/-- The minimum degree of `C a * T n` is `n` whenever `a ≠ 0`. -/
@[simp, grind =]
theorem minDegree_C_mul_T (n : ℤ) (a : R) (ha : a ≠ 0) : minDegree (C a * T n) = n := by
  rw [minDegree_def, support_coeff_C_mul_T_of_ne_zero ha n]; exact Finset.min_singleton

/-- Over a nontrivial semiring, the minimum degree of `T n` is `n`. -/
@[simp, grind =]
theorem minDegree_T [Nontrivial R] (n : ℤ) : (T n : R[T;T⁻¹]).minDegree = n := by
  rw [← one_mul (T n), ← map_one C]; exact minDegree_C_mul_T n 1 one_ne_zero

/-- The minimum degree of a nonzero constant Laurent polynomial `C a` is `0`. -/
@[simp, grind =]
theorem minDegree_C {a : R} (ha : a ≠ 0) : (C a : R[T;T⁻¹]).minDegree = 0 := by
  rw [← mul_one (C a), ← T_zero]; exact minDegree_C_mul_T 0 a ha

/-- Over a nontrivial semiring, the degree of `1` is `0`. -/
theorem degree_one [Nontrivial R] : (1 : R[T;T⁻¹]).degree = 0 :=
  (map_one (C : R →+* R[T;T⁻¹])) ▸ degree_C one_ne_zero

/-- Over a nontrivial semiring, the minimum degree of `1` is `0`. -/
@[simp, grind =]
theorem minDegree_one [Nontrivial R] : (1 : R[T;T⁻¹]).minDegree = 0 :=
  (map_one (C : R →+* R[T;T⁻¹])) ▸ minDegree_C one_ne_zero

/-- Lower bound on the minimum degree of `C a * T n` without assuming `a ≠ 0`. -/
theorem le_minDegree_C_mul_T (n : ℤ) (a : R) : (n : WithTop ℤ) ≤ minDegree (C a * T n) := by
  by_cases ha : a = 0 <;> [simp [ha]; exact (minDegree_C_mul_T n a ha).ge]

/-- Lower bound on the minimum degree of `T n`. -/
theorem le_minDegree_T (n : ℤ) : (n : WithTop ℤ) ≤ (T n : R[T;T⁻¹]).minDegree := by
  simpa using le_minDegree_C_mul_T n (1 : R)

/-- Lower bound on the minimum degree of `C a`. -/
theorem zero_le_minDegree_C (a : R) : (0 : WithTop ℤ) ≤ (C a : R[T;T⁻¹]).minDegree := by
  simpa using le_minDegree_C_mul_T 0 a

/-- Lower bound on the minimum degree of `1`. -/
theorem zero_le_minDegree_one : (0 : WithTop ℤ) ≤ (1 : R[T;T⁻¹]).minDegree := by
  simpa using zero_le_minDegree_C (1 : R)

/-- The integer upper degree of a Laurent polynomial, defaulting to `0` at `0`. -/
@[expose] def maxIntDegree (f : R[T;T⁻¹]) : ℤ := WithBot.unbotD 0 f.degree

/-- The integer lower degree of a Laurent polynomial, defaulting to `0` at `0`. -/
@[expose] def minIntDegree (f : R[T;T⁻¹]) : ℤ := WithTop.untopD 0 f.minDegree

/-- The leading coefficient of a Laurent polynomial, i.e. the coefficient at `maxIntDegree`. -/
@[expose] def leadingCoeff (f : R[T;T⁻¹]) : R := f.coeff f.maxIntDegree

/-- The trailing coefficient of a Laurent polynomial, i.e. the coefficient at `minIntDegree`. -/
@[expose] def trailingCoeff (f : R[T;T⁻¹]) : R := f.coeff f.minIntDegree

/-- Definitional expansion of `LaurentPolynomial.maxIntDegree`. -/
theorem maxIntDegree_def (f : R[T;T⁻¹]) : f.maxIntDegree = WithBot.unbotD 0 f.degree := rfl

/-- Definitional expansion of `LaurentPolynomial.minIntDegree`. -/
theorem minIntDegree_def (f : R[T;T⁻¹]) : f.minIntDegree = WithTop.untopD 0 f.minDegree := rfl

/-- Definitional expansion of `LaurentPolynomial.leadingCoeff`. -/
theorem leadingCoeff_def (f : R[T;T⁻¹]) : f.leadingCoeff = f.coeff f.maxIntDegree := rfl

/-- Definitional expansion of `LaurentPolynomial.trailingCoeff`. -/
theorem trailingCoeff_def (f : R[T;T⁻¹]) : f.trailingCoeff = f.coeff f.minIntDegree := rfl

/-- The `maxIntDegree` of `0` is `0`. -/
@[simp, grind =]
theorem maxIntDegree_zero : (0 : R[T;T⁻¹]).maxIntDegree = 0 := rfl

/-- The `minIntDegree` of `0` is `0`. -/
@[simp, grind =]
theorem minIntDegree_zero : (0 : R[T;T⁻¹]).minIntDegree = 0 := rfl

/-- The leading coefficient of `0` is `0`. -/
@[simp, grind =]
theorem leadingCoeff_zero : (0 : R[T;T⁻¹]).leadingCoeff = 0 := rfl

/-- The trailing coefficient of `0` is `0`. -/
@[simp, grind =]
theorem trailingCoeff_zero : (0 : R[T;T⁻¹]).trailingCoeff = 0 := rfl

/-- For a nonzero Laurent polynomial `f`, `f.degree` equals `(f.maxIntDegree : WithBot ℤ)`. -/
theorem degree_eq_maxIntDegree {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    f.degree = (f.maxIntDegree : WithBot ℤ) := by
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt degree_eq_bot_iff.mp hf)
  rw [maxIntDegree_def, ← hm]; rfl

/-- For a nonzero Laurent polynomial `f`, `f.minDegree` equals `(f.minIntDegree : WithTop ℤ)`. -/
theorem minDegree_eq_minIntDegree {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    f.minDegree = (f.minIntDegree : WithTop ℤ) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (mt minDegree_eq_top_iff.mp hf)
  rw [minIntDegree_def, ← hm]; rfl

/-- For a nonzero Laurent polynomial `f`, `f.maxIntDegree` lies in `f.coeff.support`. -/
theorem maxIntDegree_mem_support {f : R[T;T⁻¹]} (hf : f ≠ 0) : f.maxIntDegree ∈ f.coeff.support :=
  Finset.mem_of_max (degree_eq_maxIntDegree hf)

/-- For a nonzero Laurent polynomial `f`, `f.minIntDegree` lies in `f.coeff.support`. -/
theorem minIntDegree_mem_support {f : R[T;T⁻¹]} (hf : f ≠ 0) : f.minIntDegree ∈ f.coeff.support :=
  Finset.mem_of_min (minDegree_eq_minIntDegree hf)

/-- For a nonzero Laurent polynomial `f`, `f.coeff f.maxIntDegree ≠ 0`. -/
theorem coeff_maxIntDegree_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) : f.coeff f.maxIntDegree ≠ 0 :=
  Finsupp.mem_support_iff.mp (maxIntDegree_mem_support hf)

/-- For a nonzero Laurent polynomial `f`, `f.coeff f.minIntDegree ≠ 0`. -/
theorem coeff_minIntDegree_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) : f.coeff f.minIntDegree ≠ 0 :=
  Finsupp.mem_support_iff.mp (minIntDegree_mem_support hf)

/-- The leading coefficient of a Laurent polynomial vanishes iff the polynomial is `0`. -/
@[simp, grind =]
theorem leadingCoeff_eq_zero {f : R[T;T⁻¹]} : f.leadingCoeff = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ coeff_maxIntDegree_ne_zero hf h, fun h ↦ h ▸ leadingCoeff_zero⟩

/-- The trailing coefficient of a Laurent polynomial vanishes iff the polynomial is `0`. -/
@[simp, grind =]
theorem trailingCoeff_eq_zero {f : R[T;T⁻¹]} : f.trailingCoeff = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ coeff_minIntDegree_ne_zero hf h, fun h ↦ h ▸ trailingCoeff_zero⟩

/-- The minimum integer degree of any Laurent polynomial is at most its maximum integer degree. -/
theorem minIntDegree_le_maxIntDegree (f : R[T;T⁻¹]) : f.minIntDegree ≤ f.maxIntDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hle : (f.minIntDegree : WithBot ℤ) ≤ f.degree :=
      Finset.le_max (minIntDegree_mem_support hf)
    rwa [degree_eq_maxIntDegree hf, WithBot.coe_le_coe] at hle

/-- Every coefficient strictly above `f.maxIntDegree` vanishes. -/
theorem coeff_eq_zero_of_maxIntDegree_lt {f : R[T;T⁻¹]} {k : ℤ} (hk : f.maxIntDegree < k) :
    f.coeff k = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact Finsupp.notMem_support_iff.mp (Finset.notMem_of_max_lt hk (degree_eq_maxIntDegree hf))

/-- Every coefficient strictly below `f.minIntDegree` vanishes. -/
theorem coeff_eq_zero_of_lt_minIntDegree {f : R[T;T⁻¹]} {k : ℤ} (hk : k < f.minIntDegree) :
    f.coeff k = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact Finsupp.notMem_support_iff.mp (Finset.notMem_of_lt_min hk (minDegree_eq_minIntDegree hf))

/-- Any exponent `k` with `f.coeff k ≠ 0` satisfies `k ≤ f.maxIntDegree`. -/
theorem le_maxIntDegree_of_ne_zero {f : R[T;T⁻¹]} {k : ℤ} (hk : f.coeff k ≠ 0) :
    k ≤ f.maxIntDegree :=
  by_contra fun hle ↦ hk (coeff_eq_zero_of_maxIntDegree_lt (not_le.mp hle))

/-- Any exponent `k` with `f.coeff k ≠ 0` satisfies `f.minIntDegree ≤ k`. -/
theorem minIntDegree_le_of_ne_zero {f : R[T;T⁻¹]} {k : ℤ} (hk : f.coeff k ≠ 0) :
    f.minIntDegree ≤ k :=
  by_contra fun hle ↦ hk (coeff_eq_zero_of_lt_minIntDegree (not_le.mp hle))

/-- The `maxIntDegree` of `C a * T n` is `n` when `a ≠ 0`. -/
@[simp, grind =]
theorem maxIntDegree_C_mul_T (n : ℤ) (a : R) (ha : a ≠ 0) : (C a * T n).maxIntDegree = n := by
  rw [maxIntDegree_def, degree_C_mul_T n a ha]; rfl

/-- The `minIntDegree` of `C a * T n` is `n` when `a ≠ 0`. -/
@[simp, grind =]
theorem minIntDegree_C_mul_T (n : ℤ) (a : R) (ha : a ≠ 0) : (C a * T n).minIntDegree = n := by
  rw [minIntDegree_def, minDegree_C_mul_T n a ha]; rfl

/-- Over a nontrivial semiring, the `maxIntDegree` of `T n` is `n`. -/
@[simp, grind =]
theorem maxIntDegree_T [Nontrivial R] (n : ℤ) : (T n : R[T;T⁻¹]).maxIntDegree = n := by
  rw [maxIntDegree_def, degree_T n]; rfl

/-- Over a nontrivial semiring, the `minIntDegree` of `T n` is `n`. -/
@[simp, grind =]
theorem minIntDegree_T [Nontrivial R] (n : ℤ) : (T n : R[T;T⁻¹]).minIntDegree = n := by
  rw [minIntDegree_def, minDegree_T n]; rfl

/-- The `maxIntDegree` of `C a` is `0` when `a ≠ 0`. -/
@[simp, grind =]
theorem maxIntDegree_C {a : R} (ha : a ≠ 0) : (C a : R[T;T⁻¹]).maxIntDegree = 0 := by
  rw [maxIntDegree_def, degree_C ha]; rfl

/-- The `minIntDegree` of `C a` is `0` when `a ≠ 0`. -/
@[simp, grind =]
theorem minIntDegree_C {a : R} (ha : a ≠ 0) : (C a : R[T;T⁻¹]).minIntDegree = 0 := by
  rw [minIntDegree_def, minDegree_C ha]; rfl

/-- Ultrametric inequality for `LaurentPolynomial.minDegree` under addition. -/
theorem le_minDegree_add (f g : R[T;T⁻¹]) : min f.minDegree g.minDegree ≤ (f + g).minDegree := by
  rw [minDegree_def, minDegree_def, minDegree_def]
  refine Finset.le_min fun k hk ↦ ?_
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with hkf | hkg
  · exact min_le_of_left_le (Finset.min_le hkf)
  · exact min_le_of_right_le (Finset.min_le hkg)

/-- If `f.minDegree < g.minDegree`, then `(f + g).minDegree = f.minDegree`. -/
theorem minDegree_add_eq_left_of_lt {f g : R[T;T⁻¹]} (h : f.minDegree < g.minDegree) :
    (f + g).minDegree = f.minDegree := by
  have hf0 : f ≠ 0 := fun h0 ↦ not_top_lt (h0 ▸ h)
  let m : ℤ := f.minIntDegree
  have hfm : f.minDegree = (m : WithTop ℤ) := minDegree_eq_minIntDegree hf0
  have hm_not_g : m ∉ g.coeff.support := fun hmg ↦ (h.trans_le (Finset.min_le hmg)).ne hfm
  have hm_add : m ∈ (f + g).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply,
      Finsupp.notMem_support_iff.mp hm_not_g, add_zero]
    exact coeff_minIntDegree_ne_zero hf0
  exact le_antisymm (hfm ▸ Finset.min_le hm_add)
    ((min_eq_left h.le).symm.trans_le (le_minDegree_add f g))

/-- If `g.minDegree < f.minDegree`, then `(f + g).minDegree = g.minDegree`. -/
theorem minDegree_add_eq_right_of_lt {f g : R[T;T⁻¹]} (h : g.minDegree < f.minDegree) :
    (f + g).minDegree = g.minDegree :=
  add_comm f g ▸ minDegree_add_eq_left_of_lt h

/-- Ultrametric inequality for `LaurentPolynomial.minDegree` over finite sums. -/
theorem le_minDegree_sum {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) :
    s.inf (fun i ↦ (f i).minDegree) ≤ (∑ i ∈ s, f i).minDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.inf_insert]
    exact (min_le_min_left _ ih).trans (le_minDegree_add _ _)

/-- Ultrametric inequality for `LaurentPolynomial.degree` under addition. -/
theorem degree_add_le (f g : R[T;T⁻¹]) : (f + g).degree ≤ max f.degree g.degree := by
  rw [degree, degree, degree]
  refine Finset.max_le fun k hk ↦ ?_
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with hkf | hkg
  · exact le_max_of_le_left (Finset.le_max hkf)
  · exact le_max_of_le_right (Finset.le_max hkg)

/-- If `g.degree < f.degree`, then `(f + g).degree = f.degree`. -/
theorem degree_add_eq_left_of_lt {f g : R[T;T⁻¹]} (h : g.degree < f.degree) :
    (f + g).degree = f.degree := by
  have hf0 : f ≠ 0 := fun h0 ↦ not_lt_bot (h0 ▸ h)
  let m : ℤ := f.maxIntDegree
  have hfm : f.degree = (m : WithBot ℤ) := degree_eq_maxIntDegree hf0
  have hm_not_g : m ∉ g.coeff.support := fun hmg ↦ (h.trans_le' (Finset.le_max hmg)).ne' hfm
  have hm_add : m ∈ (f + g).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply,
      Finsupp.notMem_support_iff.mp hm_not_g, add_zero]
    exact coeff_maxIntDegree_ne_zero hf0
  exact le_antisymm ((degree_add_le f g).trans_eq (max_eq_left h.le)) (hfm ▸ Finset.le_max hm_add)

/-- If `f.degree < g.degree`, then `(f + g).degree = g.degree`. -/
theorem degree_add_eq_right_of_lt {f g : R[T;T⁻¹]} (h : f.degree < g.degree) :
    (f + g).degree = g.degree :=
  add_comm f g ▸ degree_add_eq_left_of_lt h

/-- Ultrametric inequality for `LaurentPolynomial.degree` over finite sums. -/
theorem degree_sum_le {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) :
    (∑ i ∈ s, f i).degree ≤ s.sup (fun i ↦ (f i).degree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (degree_add_le _ _).trans (max_le_max_left _ ih)

private lemma exists_add_eq_of_mem_support_mul {f g : R[T;T⁻¹]} {k : ℤ}
    (hk : k ∈ (f * g).coeff.support) :
    ∃ i ∈ f.coeff.support, ∃ j ∈ g.coeff.support, i + j = k := by
  by_contra hnone
  push Not at hnone
  have hcoeff : (f * g).coeff k = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
      ite_eq_right (hnone i hi j hj)
  exact Finsupp.mem_support_iff.mp hk hcoeff

/-- Multiplicative upper bound for `LaurentPolynomial.degree`. -/
theorem degree_mul_le (f g : R[T;T⁻¹]) : (f * g).degree ≤ f.degree + g.degree := by
  rw [degree, degree, degree]
  refine Finset.max_le fun k hk ↦ ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := exists_add_eq_of_mem_support_mul hk
  rw [WithBot.coe_add]; exact add_le_add (Finset.le_max hi) (Finset.le_max hj)

/-- Multiplicative lower bound for `LaurentPolynomial.minDegree`. -/
theorem le_minDegree_mul (f g : R[T;T⁻¹]) : f.minDegree + g.minDegree ≤ (f * g).minDegree := by
  rw [minDegree_def, minDegree_def, minDegree_def]
  refine Finset.le_min fun k hk ↦ ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := exists_add_eq_of_mem_support_mul hk
  rw [WithTop.coe_add]; exact add_le_add (Finset.min_le hi) (Finset.min_le hj)

/-- A Laurent polynomial whose `minIntDegree` and `maxIntDegree` both equal `m` is the monomial
`C (f.coeff m) * T m`. -/
theorem eq_C_mul_T_of_minIntDegree_eq_maxIntDegree {f : R[T;T⁻¹]} {m : ℤ}
    (hmin : f.minIntDegree = m) (hmax : f.maxIntDegree = m) : f = C (f.coeff m) * T m := by
  ext k
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, coeff_eq_zero_of_lt_minIntDegree (hmin ▸ hlt)]
  · simp
  · rw [ite_eq_right hgt.ne', coeff_eq_zero_of_maxIntDegree_lt (hmax ▸ hgt)]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Upper bound on the degree of a finite product of Laurent polynomials. -/
theorem degree_prod_le {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) :
    (∏ i ∈ s, f i).degree ≤ ∑ i ∈ s, (f i).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_C_le (1 : R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degree_mul_le _ _).trans (add_le_add le_rfl ih)

/-- Lower bound on the minimum degree of a finite product of Laurent polynomials. -/
theorem le_minDegree_prod {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) :
    ∑ i ∈ s, (f i).minDegree ≤ (∏ i ∈ s, f i).minDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_le_minDegree_one (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_minDegree_mul _ _)

end CommSemiring

section Ring

variable {R : Type*} [Ring R]

/-- Negation preserves `LaurentPolynomial.degree`. -/
theorem degree_neg (f : R[T;T⁻¹]) : (-f).degree = f.degree := by
  change (-f.coeff).support.max = f.coeff.support.max; rw [Finsupp.support_neg]

/-- Negation preserves `LaurentPolynomial.minDegree`. -/
@[simp, grind =]
theorem minDegree_neg (f : R[T;T⁻¹]) : (-f).minDegree = f.minDegree := by
  change (-f.coeff).support.min = f.coeff.support.min; rw [Finsupp.support_neg]

/-- Ultrametric inequality for `LaurentPolynomial.degree` under subtraction. -/
theorem degree_sub_le (f g : R[T;T⁻¹]) : (f - g).degree ≤ max f.degree g.degree := by
  rw [sub_eq_add_neg, ← degree_neg g]; exact degree_add_le f (-g)

/-- Ultrametric inequality for `LaurentPolynomial.minDegree` under subtraction. -/
theorem le_minDegree_sub (f g : R[T;T⁻¹]) : min f.minDegree g.minDegree ≤ (f - g).minDegree := by
  rw [sub_eq_add_neg, ← minDegree_neg g]; exact le_minDegree_add f (-g)

/-- Distinct Laurent monomials `i ↦ T (r i)` are `R`-linearly independent over any ring `R`. -/
theorem linearIndependent_T_of_injective {ι : Type*} {r : ι → ℤ} (hr : Function.Injective r) :
    LinearIndependent R (fun i ↦ (T (r i) : R[T;T⁻¹])) := by
  rw [linearIndependent_iff']
  intro s a ha i hi
  have hcoeff := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (r i)) ha
  rw [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcoeff
  have hsum : (∑ j ∈ s, a j • (T (r j) : R[T;T⁻¹])).coeff (r i) = a i := by
    rw [AddMonoidAlgebra.coeff_sum, sum_apply]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi' ↦ absurd hi hi')).trans ?_
    · rw [smul_eq_C_mul, coeff_C_mul, T_apply, ite_eq_right (hr.ne hji.symm), mul_zero]
    · rw [smul_eq_C_mul, coeff_C_mul, T_apply, ite_eq_left rfl, mul_one]
  exact hsum ▸ hcoeff

end Ring

section Field

variable {K : Type*} [Field K]

/-- Leading-term cancellation for Laurent polynomials over a field `K`: if `f ≠ 0`, `g ≠ 0`, and
`f.maxIntDegree = g.maxIntDegree`, then subtracting the matching scalar multiple of `g` from `f`
strictly lowers `degree`. -/
theorem degree_sub_C_mul_lt {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdeg : f.maxIntDegree = g.maxIntDegree) :
    (f - C (f.coeff f.maxIntDegree / g.coeff g.maxIntDegree) * g).degree < f.degree := by
  let q : K[T;T⁻¹] := f - C (f.coeff f.maxIntDegree / g.coeff g.maxIntDegree) * g
  change q.degree < f.degree; rw [degree_eq_maxIntDegree hf]
  by_cases hq : q = 0
  · rw [hq, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_maxIntDegree hq, WithBot.coe_lt_coe]
    by_contra hle
    have hq_ne : q.coeff q.maxIntDegree ≠ 0 := coeff_maxIntDegree_ne_zero hq
    rcases eq_or_lt_of_le (not_lt.mp hle) with hm_eq | hm_gt
    · have hq_zero : q.coeff f.maxIntDegree = 0 := by
        simp only [q, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C_mul]
        rw [← hdeg, div_mul_cancel₀ _ (hdeg ▸ coeff_maxIntDegree_ne_zero hg), sub_self]
      exact hq_ne (hm_eq ▸ hq_zero)
    · exact hq_ne (by simp [q, coeff_eq_zero_of_maxIntDegree_lt hm_gt,
        coeff_eq_zero_of_maxIntDegree_lt (hdeg ▸ hm_gt)])

/-- Trailing-term cancellation for Laurent polynomials over a field `K`: if `f ≠ 0`, `g ≠ 0`, and
`f.minIntDegree = g.minIntDegree`, then subtracting the matching scalar multiple of `g` from `f`
strictly raises `minDegree`. -/
theorem lt_minDegree_sub_C_mul {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hmin : f.minIntDegree = g.minIntDegree) :
    f.minDegree < (f - C (f.coeff f.minIntDegree / g.coeff g.minIntDegree) * g).minDegree := by
  let q : K[T;T⁻¹] := f - C (f.coeff f.minIntDegree / g.coeff g.minIntDegree) * g
  change f.minDegree < q.minDegree; rw [minDegree_eq_minIntDegree hf]
  by_cases hq : q = 0
  · rw [hq, minDegree_zero]; exact WithTop.coe_lt_top _
  · rw [minDegree_eq_minIntDegree hq, WithTop.coe_lt_coe]
    by_contra hle
    have hq_ne : q.coeff q.minIntDegree ≠ 0 := coeff_minIntDegree_ne_zero hq
    rcases eq_or_lt_of_le (not_lt.mp hle) with hm_eq | hm_lt
    · have hq_zero : q.coeff f.minIntDegree = 0 := by
        simp only [q, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C_mul]
        rw [← hmin, div_mul_cancel₀ _ (hmin ▸ coeff_minIntDegree_ne_zero hg), sub_self]
      exact hq_ne (hm_eq.symm ▸ hq_zero)
    · exact hq_ne (by simp [q, coeff_eq_zero_of_lt_minIntDegree hm_lt,
        coeff_eq_zero_of_lt_minIntDegree (hmin ▸ hm_lt)])

end Field

end LaurentPolynomial
