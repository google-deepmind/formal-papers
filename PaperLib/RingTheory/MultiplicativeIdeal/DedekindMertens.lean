module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.ContentIdeal

/-!
# Content Ideal Calculus and Coquand's Constructive Dedekind–Mertens Theorem

This module develops the calculus of polynomial content ideals (`Polynomial.contentIdeal`),
universal binomial and power-sum ideal identities, Coquand's constructive proof of the sharp
Dedekind–Mertens theorem over arbitrary commutative rings, multiplicative and fractional-ideal
cancellation corollaries for Gauss's content multiplicativity, and the cuspidal subalgebra
$\mathbb{Q}[T^2, T^3] \subseteq \mathbb{Q}[T]$ witnessing both non-multiplicativity of content
ideals over non-integrally-closed domains and sharpness of the Dedekind–Mertens exponent.

## Main declarations

- `Ideal.pow_mul_left_cancel`, `Ideal.sup_pow_succ_le`, `Ideal.sup_pow_succ_le_left`,
  `Ideal.span_pair_mul_span_pair_sq`, `Ideal.mul_left_cancel_of_isUnit_coeIdeal`:
  iterated left cancellation, supremum power-sum bounds, the universal cubic identity
  $(a, b)(a^2, b^2) = (a, b)^3$ over commutative semirings, and cancellation of ideals that become
  units in the total ring of fractions.
- `Polynomial.contentIdeal_le_iff`, `Polynomial.contentIdeal_neg`,
  `Polynomial.contentIdeal_add_le`, `Polynomial.contentIdeal_sub_le`,
  `Polynomial.contentIdeal_C_mul`, `Polynomial.contentIdeal_mul_C`,
  `Polynomial.contentIdeal_X`, `Polynomial.contentIdeal_X_pow`,
  `Polynomial.contentIdeal_X_pow_mul`, `Polynomial.contentIdeal_mul_X_pow`,
  `Polynomial.contentIdeal_X_mul`, `Polynomial.contentIdeal_mul_X`,
  `Polynomial.contentIdeal_monomial_mul`, `Polynomial.contentIdeal_mul_monomial`,
  `Polynomial.Monic.contentIdeal_eq_top`,
  `Polynomial.contentIdeal_C_add_C_mul_X_pow`, `Polynomial.contentIdeal_C_add_C_mul_X`,
  `Polynomial.contentIdeal_C_sub_C_mul_X_pow`, `Polynomial.contentIdeal_C_sub_C_mul_X`,
  `Polynomial.C_add_C_mul_X_mul_C_sub_C_mul_X`,
  `Polynomial.contentIdeal_C_add_C_mul_X_mul_C_sub_C_mul_X`:
  algebraic calculus of `Polynomial.contentIdeal` across semirings, rings, commutative semirings,
  and commutative rings.
- `Polynomial.contentIdeal_pow_succ_mul_contentIdeal_of_coeff_eq_zero`,
  `Polynomial.contentIdeal_pow_succ_mul_contentIdeal_of_natDegree_le`,
  `Polynomial.contentIdeal_pow_succ_mul_contentIdeal`,
  `Polynomial.contentIdeal_mul_contentIdeal_pow_succ`:
  Coquand's constructive bounded-degree and sharp `natDegree` Dedekind–Mertens equalities over an
  arbitrary commutative ring.
- `Polynomial.contentIdeal_mul_of_mul_left_cancel`,
  `Polynomial.contentIdeal_mul_of_mul_right_cancel`,
  `Polynomial.contentIdeal_mul_of_isUnit_coeIdeal`,
  `Polynomial.contentIdeal_mul_of_isUnit_coeIdeal_right`:
  multiplicativity of content ideals when one factor has a cancellative or fractionally invertible
  content ideal.
- `Polynomial.cuspSubalgebra`, `Polynomial.cuspSubalgebra_def`,
  `Polynomial.X_sq_mem_cuspSubalgebra`, `Polynomial.X_cube_mem_cuspSubalgebra`,
  `Polynomial.X_pow_mem_cuspSubalgebra`, `Polynomial.coeff_one_eq_zero_of_mem_cuspSubalgebra`,
  `Polynomial.mem_cuspSubalgebra_iff`, `Polynomial.X_notMem_cuspSubalgebra`,
  `Polynomial.cuspSubalgebra_nontrivial`, `Polynomial.cuspSubalgebra_isDomain`,
  `Polynomial.not_isIntegrallyClosed_cuspSubalgebra`,
  `Polynomial.cuspPolyPlus`, `Polynomial.cuspPolyMinus`,
  `Polynomial.contentIdeal_cuspPolyPlus_mul_cuspPolyMinus`,
  `Polynomial.contentIdeal_cuspPolyPlus_mul_contentIdeal_cuspPolyMinus`,
  `Polynomial.contentIdeal_cuspPolyPlus_mul_cuspPolyMinus_lt`,
  `Polynomial.contentIdeal_cuspPolyPlus_sq_mul_cuspPolyMinus`:
  the cuspidal subalgebra $\mathbb{Q}[T^2, T^3]$ and linear polynomials witnessing strict content
  inclusion $c(f g) \subsetneq c(f) c(g)$ and sharpness of Dedekind–Mertens at exponent $1$.

## References

* C. Bakkari, S. Kabbaj, N. Mahdou, *Trivial extensions defined by Prufer conditions*,
  arXiv:0808.0275 (2008) (source licensed under CC BY 3.0).
-/

public section

open scoped Polynomial nonZeroDivisors

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Left cancellation of multiplication by an ideal `I` extends by induction to left cancellation of
multiplication by every power `I ^ n`. -/
theorem pow_mul_left_cancel {I : Ideal R}
    (hc : ∀ ⦃J₁ J₂ : Ideal R⦄, I * J₁ = I * J₂ → J₁ = J₂) :
    ∀ (n : ℕ) ⦃J₁ J₂ : Ideal R⦄, I ^ n * J₁ = I ^ n * J₂ → J₁ = J₂
  | 0, _, _, h => by simpa only [pow_zero, one_mul] using h
  | n + 1, _, _, h => pow_mul_left_cancel hc n (hc (by simpa only [pow_succ', mul_assoc] using h))

/-- Over a commutative semiring, the `(m + 1)`-st power of a supremum of two ideals satisfies
`(I ⊔ K) ^ (m + 1) ≤ I ^ (m + 1) ⊔ K * (I ⊔ K) ^ m`. -/
theorem sup_pow_succ_le (I K : Ideal R) :
    ∀ m : ℕ, (I ⊔ K) ^ (m + 1) ≤ I ^ (m + 1) ⊔ K * (I ⊔ K) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := sup_pow_succ_le I K m
    have hIK : I ≤ I ⊔ K := le_sup_left
    calc
      (I ⊔ K) ^ (m + 2) = I * (I ⊔ K) ^ (m + 1) ⊔ K * (I ⊔ K) ^ (m + 1) := by
        rw [pow_succ', Submodule.sup_mul]
      _ ≤ I * (I ^ (m + 1) ⊔ K * (I ⊔ K) ^ m) ⊔ K * (I ⊔ K) ^ (m + 1) := by gcongr
      _ = I ^ (m + 2) ⊔ K * (I * (I ⊔ K) ^ m) ⊔ K * (I ⊔ K) ^ (m + 1) := by
        rw [Submodule.mul_sup, ← pow_succ', ← mul_assoc, mul_comm I K, mul_assoc]
      _ ≤ I ^ (m + 2) ⊔ K * (I ⊔ K) ^ (m + 1) :=
        sup_le (sup_le le_sup_left (le_sup_of_le_right (by rw [pow_succ']; gcongr))) le_sup_right

/-- Symmetric supremum power-sum bound over a commutative semiring:
`(I ⊔ K) ^ (m + 1) ≤ I * (I ⊔ K) ^ m ⊔ K ^ (m + 1)`. -/
theorem sup_pow_succ_le_left (I K : Ideal R) (m : ℕ) :
    (I ⊔ K) ^ (m + 1) ≤ I * (I ⊔ K) ^ m ⊔ K ^ (m + 1) := by
  simpa only [sup_comm] using sup_pow_succ_le K I m

/-- Universal cubic binomial ideal identity over a commutative semiring:
`(a, b) * (a ^ 2, b ^ 2) = (a, b) ^ 3`. -/
theorem span_pair_mul_span_pair_sq (a b : R) :
    Ideal.span {a, b} * Ideal.span {a ^ 2, b ^ 2} = Ideal.span {a, b} ^ 3 := by
  have ha : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
  have ha2 : a ^ 2 ∈ Ideal.span ({a ^ 2, b ^ 2} : Set R) := Ideal.subset_span (by simp)
  have hb2 : b ^ 2 ∈ Ideal.span ({a ^ 2, b ^ 2} : Set R) := Ideal.subset_span (by simp)
  apply le_antisymm
  · have hsq : Ideal.span ({a ^ 2, b ^ 2} : Set R) ≤ Ideal.span {a, b} ^ 2 := by
      rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> rw [SetLike.mem_coe, sq, sq]
      · exact Submodule.mul_mem_mul ha ha
      · exact Submodule.mul_mem_mul hb hb
    calc
      Ideal.span ({a, b} : Set R) * Ideal.span {a ^ 2, b ^ 2}
        ≤ Ideal.span ({a, b} : Set R) * Ideal.span ({a, b} : Set R) ^ 2 := by gcongr
      _ = Ideal.span ({a, b} : Set R) ^ 3 := (pow_succ' (Ideal.span ({a, b} : Set R)) 2).symm
  · rw [pow_succ', sq, Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, u, ⟨y, hy, w, hw, rfl⟩, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hw
    rw [SetLike.mem_coe]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hw with hw | hw <;>
      rw [hx, hy, hw]
    · simpa only [show a * (a * a) = a * a ^ 2 by ring] using Submodule.mul_mem_mul ha ha2
    · simpa only [show a * (a * b) = b * a ^ 2 by ring] using Submodule.mul_mem_mul hb ha2
    · simpa only [show a * (b * a) = b * a ^ 2 by ring] using Submodule.mul_mem_mul hb ha2
    · simpa only [show a * (b * b) = a * b ^ 2 by ring] using Submodule.mul_mem_mul ha hb2
    · simpa only [show b * (a * a) = b * a ^ 2 by ring] using Submodule.mul_mem_mul hb ha2
    · simpa only [show b * (a * b) = a * b ^ 2 by ring] using Submodule.mul_mem_mul ha hb2
    · simpa only [show b * (b * a) = a * b ^ 2 by ring] using Submodule.mul_mem_mul ha hb2
    · simpa only [show b * (b * b) = b * b ^ 2 by ring] using Submodule.mul_mem_mul hb hb2

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- If an ideal `I` of a commutative ring `R` becomes a unit as a fractional ideal in a total ring
of fractions `K` of `R`, then left multiplication by `I` cancels on ideals of `R`. -/
theorem mul_left_cancel_of_isUnit_coeIdeal {K : Type*} [CommRing K] [Algebra R K]
    [IsFractionRing R K] {I J₁ J₂ : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ K))
    (h : I * J₁ = I * J₂) : J₁ = J₂ := by
  refine (FractionalIdeal.coeIdeal_inj' le_rfl).mp (hI.mul_left_cancel ?_)
  rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, h]

end CommRing

end Ideal

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The content ideal of a polynomial `p` is contained in an ideal `I` if and only if every
coefficient of `p` belongs to `I`. -/
theorem contentIdeal_le_iff {p : R[X]} {I : Ideal R} :
    p.contentIdeal ≤ I ↔ ∀ n : ℕ, p.coeff n ∈ I := by
  refine ⟨fun h n ↦ h (p.coeff_mem_contentIdeal n), fun h ↦ ?_⟩
  rw [contentIdeal_def, Ideal.span_le]
  intro c hc
  obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hc)
  exact h n

/-- Subadditivity of content ideals over a semiring:
`(p + q).contentIdeal ≤ p.contentIdeal ⊔ q.contentIdeal`. -/
theorem contentIdeal_add_le (p q : R[X]) :
    (p + q).contentIdeal ≤ p.contentIdeal ⊔ q.contentIdeal :=
  contentIdeal_le_iff.mpr fun n ↦ coeff_add p q n ▸
    add_mem (Ideal.mem_sup_left (p.coeff_mem_contentIdeal n))
      (Ideal.mem_sup_right (q.coeff_mem_contentIdeal n))

/-- Every monic polynomial over a semiring has content ideal equal to `⊤`. -/
theorem Monic.contentIdeal_eq_top {p : R[X]} (hp : p.Monic) : p.contentIdeal = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact hp.leadingCoeff ▸ p.coeff_mem_contentIdeal p.natDegree

/-- The indeterminate `X` over a semiring has content ideal `⊤`. -/
@[simp]
theorem contentIdeal_X : (X : R[X]).contentIdeal = ⊤ := monic_X.contentIdeal_eq_top

/-- Every monomial power `X ^ n` over a semiring has content ideal `⊤`. -/
@[simp]
theorem contentIdeal_X_pow (n : ℕ) : (X ^ n : R[X]).contentIdeal = ⊤ :=
  (monic_X_pow n).contentIdeal_eq_top

/-- Right multiplication by `X ^ n` preserves the content ideal over any semiring. -/
@[simp]
theorem contentIdeal_mul_X_pow (p : R[X]) (n : ℕ) :
    (p * X ^ n).contentIdeal = p.contentIdeal := by
  refine le_antisymm (contentIdeal_le_iff.mpr fun j ↦ ?_) (contentIdeal_le_iff.mpr fun k ↦ ?_)
  · by_cases hj : n ≤ j
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      simpa only [coeff_mul_X_pow] using p.coeff_mem_contentIdeal k
    · simp [coeff_mul_X_pow', hj]
  · have hk := (p * X ^ n).coeff_mem_contentIdeal (k + n)
    rwa [coeff_mul_X_pow] at hk

/-- Left multiplication by `X ^ n` preserves the content ideal over any semiring. -/
@[simp]
theorem contentIdeal_X_pow_mul (n : ℕ) (p : R[X]) :
    (X ^ n * p).contentIdeal = p.contentIdeal := by
  rw [(commute_X p).pow_left n, contentIdeal_mul_X_pow]

/-- Right multiplication by `X` preserves the content ideal over any semiring. -/
@[simp]
theorem contentIdeal_mul_X (p : R[X]) : (p * X).contentIdeal = p.contentIdeal := by
  simpa only [pow_one] using contentIdeal_mul_X_pow p 1

/-- Left multiplication by `X` preserves the content ideal over any semiring. -/
@[simp]
theorem contentIdeal_X_mul (p : R[X]) : (X * p).contentIdeal = p.contentIdeal := by
  simpa only [pow_one] using contentIdeal_X_pow_mul 1 p

/-- For `n ≠ 0`, the binomial `C a + C b * X ^ n` over a semiring has content ideal `(a, b)`. -/
theorem contentIdeal_C_add_C_mul_X_pow (a b : R) {n : ℕ} (hn : n ≠ 0) :
    (C a + C b * X ^ n).contentIdeal = Ideal.span {a, b} := by
  apply le_antisymm
  · refine contentIdeal_le_iff.mpr fun k ↦ ?_
    rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, hn.symm, add_zero]
      exact Ideal.subset_span (by simp)
    · simp only [hk0, ↓reduceIte, zero_add]
      split_ifs
      · exact Ideal.subset_span (by simp)
      · exact zero_mem _
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe]
    rcases hx with rfl | rfl
    · have h0 := (C x + C b * X ^ n).coeff_mem_contentIdeal 0
      simpa only [coeff_add, coeff_C_zero, coeff_C_mul_X_pow, hn.symm, ↓reduceIte, add_zero]
        using h0
    · have hn' := (C a + C x * X ^ n).coeff_mem_contentIdeal n
      simpa only [coeff_add, coeff_C, hn, ↓reduceIte, coeff_C_mul_X_pow, zero_add] using hn'

/-- The linear polynomial `C a + C b * X` over a semiring has content ideal `Ideal.span {a, b}`. -/
@[simp]
theorem contentIdeal_C_add_C_mul_X (a b : R) :
    (C a + C b * X).contentIdeal = Ideal.span {a, b} := by
  simpa only [pow_one] using contentIdeal_C_add_C_mul_X_pow a b one_ne_zero

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Negating a polynomial over a ring preserves its content ideal. -/
@[simp]
theorem contentIdeal_neg (p : R[X]) : (-p).contentIdeal = p.contentIdeal := by
  have hle : ∀ q : R[X], (-q).contentIdeal ≤ q.contentIdeal := fun q ↦
    contentIdeal_le_iff.mpr fun n ↦ coeff_neg q n ▸ neg_mem (q.coeff_mem_contentIdeal n)
  exact le_antisymm (hle p) (by simpa only [neg_neg] using hle (-p))

/-- Content ideal of a difference of polynomials over a ring:
`(p - q).contentIdeal ≤ p.contentIdeal ⊔ q.contentIdeal`. -/
theorem contentIdeal_sub_le (p q : R[X]) :
    (p - q).contentIdeal ≤ p.contentIdeal ⊔ q.contentIdeal := by
  rw [sub_eq_add_neg, ← contentIdeal_neg q]
  exact contentIdeal_add_le p (-q)

/-- For `n ≠ 0`, the binomial `C a - C b * X ^ n` over a ring has content ideal `(a, b)`. -/
theorem contentIdeal_C_sub_C_mul_X_pow (a b : R) {n : ℕ} (hn : n ≠ 0) :
    (C a - C b * X ^ n).contentIdeal = Ideal.span {a, b} := by
  have hspan : Ideal.span ({a, -b} : Set R) = Ideal.span {a, b} := by
    apply le_antisymm <;> rw [Ideal.span_le] <;> intro x hx <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx <;>
      rw [SetLike.mem_coe] <;> rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact neg_mem (Ideal.subset_span (by simp))
    · exact Ideal.subset_span (by simp)
    · have hnx : -x ∈ Ideal.span ({a, -x} : Set R) := Ideal.subset_span (by simp)
      simpa only [neg_neg] using neg_mem hnx
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg, contentIdeal_C_add_C_mul_X_pow a (-b) hn, hspan]

/-- The linear polynomial `C a - C b * X` over a ring has content ideal `Ideal.span {a, b}`. -/
@[simp]
theorem contentIdeal_C_sub_C_mul_X (a b : R) :
    (C a - C b * X).contentIdeal = Ideal.span {a, b} := by
  simpa only [pow_one] using contentIdeal_C_sub_C_mul_X_pow a b one_ne_zero

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Left multiplication by a constant polynomial scales the content ideal by `Ideal.span {a}` over
a commutative semiring. -/
theorem contentIdeal_C_mul (a : R) (p : R[X]) :
    (C a * p).contentIdeal = Ideal.span {a} * p.contentIdeal := by
  apply le_antisymm
  · simpa only [contentIdeal_C] using contentIdeal_mul_le_mul_contentIdeal (C a) p
  · rw [contentIdeal_def p, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, rfl, y, hy, rfl⟩
    obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp (Finset.mem_coe.mp hy)
    change x * p.coeff n ∈ (C x * p).contentIdeal
    rw [← coeff_C_mul]
    exact (C x * p).coeff_mem_contentIdeal n

/-- Right multiplication by a constant polynomial scales the content ideal by `Ideal.span {a}` over
a commutative semiring. -/
theorem contentIdeal_mul_C (p : R[X]) (a : R) :
    (p * C a).contentIdeal = p.contentIdeal * Ideal.span {a} := by
  rw [mul_comm, contentIdeal_C_mul, mul_comm]

/-- Left multiplication by `monomial n a` scales the content ideal by `Ideal.span {a}` over a
commutative semiring. -/
theorem contentIdeal_monomial_mul (n : ℕ) (a : R) (p : R[X]) :
    (monomial n a * p).contentIdeal = Ideal.span {a} * p.contentIdeal := by
  rw [← C_mul_X_pow_eq_monomial, mul_comm (C a) (X ^ n), mul_assoc, contentIdeal_X_pow_mul,
    contentIdeal_C_mul]

/-- Right multiplication by `monomial n a` scales the content ideal by `Ideal.span {a}` over a
commutative semiring. -/
theorem contentIdeal_mul_monomial (p : R[X]) (n : ℕ) (a : R) :
    (p * monomial n a).contentIdeal = p.contentIdeal * Ideal.span {a} := by
  rw [mul_comm, contentIdeal_monomial_mul, mul_comm]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Difference-of-squares product identity for linear polynomials over a commutative ring:
`(C a + C b * X) * (C a - C b * X) = C (a ^ 2) - C (b ^ 2) * X ^ 2`. -/
theorem C_add_C_mul_X_mul_C_sub_C_mul_X (a b : R) :
    (C a + C b * X) * (C a - C b * X) = C (a ^ 2) - C (b ^ 2) * X ^ 2 := by
  simp only [map_pow]
  ring

/-- Content ideal of the quadratic product `(C a + C b * X) * (C a - C b * X)` over a commutative
ring. -/
theorem contentIdeal_C_add_C_mul_X_mul_C_sub_C_mul_X (a b : R) :
    ((C a + C b * X) * (C a - C b * X)).contentIdeal = Ideal.span {a ^ 2, b ^ 2} := by
  rw [C_add_C_mul_X_mul_C_sub_C_mul_X, contentIdeal_C_sub_C_mul_X_pow (a ^ 2) (b ^ 2) two_ne_zero]

end CommRing

section DedekindMertens

variable {R : Type*} [CommRing R]

private lemma eq_C_coeff_zero_of_coeff_eq_zero {p : R[X]} (hp : ∀ k > 0, p.coeff k = 0) :
    p = C (p.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [hp (k + 1) (Nat.succ_pos k)]

private lemma coeff_sub_monomial_eq_zero {p : R[X]} {m : ℕ}
    (hp : ∀ k > m + 1, p.coeff k = 0) :
    ∀ k > m, (p - monomial (m + 1) (p.coeff (m + 1))).coeff k = 0 := by
  intro k hk
  rw [coeff_sub, coeff_monomial]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk'
  · simp
  · simp [hp k hk', ne_of_lt hk']

private lemma contentIdeal_sub_monomial_coeff_le (p : R[X]) (d : ℕ) :
    (p - monomial d (p.coeff d)).contentIdeal ≤ p.contentIdeal := by
  refine contentIdeal_le_iff.mpr fun k ↦ ?_
  rw [coeff_sub, coeff_monomial]
  by_cases hkd : d = k
  · subst hkd; simp
  · simpa [hkd] using p.coeff_mem_contentIdeal k

private lemma coeff_mul_add_of_coeff_eq_zero {f g : R[X]} {n m : ℕ}
    (hf : ∀ i > n, f.coeff i = 0) (hg : ∀ k > m, g.coeff k = 0) :
    (f * g).coeff (n + m) = f.coeff n * g.coeff m := by
  have hmem : (n, m) ∈ Finset.antidiagonal (n + m) := by simp
  rw [coeff_mul, Finset.sum_eq_single (n, m)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : n < ij.1
    · simp [hf ij.1 hi]
    · have hj : m < ij.2 := by
        rcases eq_or_lt_of_le (le_of_not_gt hi) with h_eq | hlt
        · exfalso; exact hne (Prod.ext h_eq (by omega))
        · omega
      simp [hg ij.2 hj]
  · exact fun hnot ↦ absurd hmem hnot

private lemma contentIdeal_le_sub_monomial_sup_span (p : R[X]) (d : ℕ) :
    p.contentIdeal ≤ (p - monomial d (p.coeff d)).contentIdeal ⊔ Ideal.span {p.coeff d} := by
  calc
    p.contentIdeal = (p - monomial d (p.coeff d) + monomial d (p.coeff d)).contentIdeal := by
      rw [sub_add_cancel]
    _ ≤ (p - monomial d (p.coeff d)).contentIdeal ⊔ (monomial d (p.coeff d)).contentIdeal :=
      contentIdeal_add_le _ _
    _ = (p - monomial d (p.coeff d)).contentIdeal ⊔ Ideal.span {p.coeff d} := by
      rw [contentIdeal_monomial]

private lemma contentIdeal_pow_succ_mul_le :
    ∀ (m : ℕ) {g : R[X]}, (∀ k > m, g.coeff k = 0) → ∀ f : R[X],
      f.contentIdeal ^ (m + 1) * g.contentIdeal ≤ f.contentIdeal ^ m * (f * g).contentIdeal
  | 0, g, hg, f => by
    rw [eq_C_coeff_zero_of_coeff_eq_zero hg, pow_one, pow_zero, one_mul, contentIdeal_C,
      contentIdeal_mul_C]
  | m + 1, g, hg, f => by
    have ih_m : ∀ {g' : R[X]}, (∀ k > m, g'.coeff k = 0) → ∀ f' : R[X],
        f'.contentIdeal ^ (m + 1) * g'.contentIdeal ≤
          f'.contentIdeal ^ m * (f' * g').contentIdeal :=
      fun hg' f' ↦ contentIdeal_pow_succ_mul_le m hg' f'
    suffices h_inner : ∀ (n : ℕ) {f : R[X]}, (∀ i > n, f.coeff i = 0) →
        f.contentIdeal ^ (m + 2) * g.contentIdeal ≤
          f.contentIdeal ^ (m + 1) * (f * g).contentIdeal from
      h_inner f.natDegree (fun _ hi ↦ coeff_eq_zero_of_natDegree_lt hi)
    intro n
    induction n with
    | zero =>
      intro f hf
      rw [eq_C_coeff_zero_of_coeff_eq_zero hf, contentIdeal_C, contentIdeal_C_mul, pow_succ,
        mul_assoc]
    | succ n ih_n =>
      intro f hf
      let b : R := g.coeff (m + 1)
      let g₁ : R[X] := g - monomial (m + 1) b
      let a : R := f.coeff (n + 1)
      let f₁ : R[X] := f - monomial (n + 1) a
      have hg₁_deg : ∀ k > m, g₁.coeff k = 0 := coeff_sub_monomial_eq_zero hg
      have hf₁_deg : ∀ i > n, f₁.coeff i = 0 := coeff_sub_monomial_eq_zero hf
      have ha : Ideal.span {a} ≤ f.contentIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (f.coeff_mem_contentIdeal (n + 1)))
      have hb : Ideal.span {b} ≤ g.contentIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (g.coeff_mem_contentIdeal (m + 1)))
      have hf₁_le : f₁.contentIdeal ≤ f.contentIdeal :=
        contentIdeal_sub_monomial_coeff_le f (n + 1)
      have hf_le : f.contentIdeal ≤ f₁.contentIdeal ⊔ Ideal.span {a} :=
        contentIdeal_le_sub_monomial_sup_span f (n + 1)
      have hg_le : g.contentIdeal ≤ g₁.contentIdeal ⊔ Ideal.span {b} :=
        contentIdeal_le_sub_monomial_sup_span g (m + 1)
      have hab : Ideal.span {a * b} ≤ (f * g).contentIdeal := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
          ← coeff_mul_add_of_coeff_eq_zero hf hg]
        exact (f * g).coeff_mem_contentIdeal ((n + 1) + (m + 1))
      have hfg₁ : (f * g₁).contentIdeal ≤ (f * g).contentIdeal ⊔ Ideal.span {b} * f.contentIdeal :=
        calc
          (f * g₁).contentIdeal = (f * g - monomial (m + 1) b * f).contentIdeal := by
            rw [show f * g₁ = f * g - monomial (m + 1) b * f by simp [g₁, mul_sub, mul_comm]]
          _ ≤ (f * g).contentIdeal ⊔ (monomial (m + 1) b * f).contentIdeal :=
            contentIdeal_sub_le _ _
          _ = (f * g).contentIdeal ⊔ Ideal.span {b} * f.contentIdeal := by
            rw [contentIdeal_monomial_mul]
      have hf₁g : (f₁ * g).contentIdeal ≤ (f * g).contentIdeal ⊔ Ideal.span {a} * g₁.contentIdeal :=
        by
          have hpoly : f₁ * g =
              f * g - monomial (n + 1) a * g₁ - monomial ((n + 1) + (m + 1)) (a * b) := by
            rw [← monomial_mul_monomial]; simp only [f₁, g₁]; ring
          calc
            (f₁ * g).contentIdeal =
                (f * g - monomial (n + 1) a * g₁ -
                  monomial ((n + 1) + (m + 1)) (a * b)).contentIdeal := by rw [hpoly]
            _ ≤ ((f * g).contentIdeal ⊔ (monomial (n + 1) a * g₁).contentIdeal) ⊔
                  Ideal.span {a * b} := by
              rw [← contentIdeal_monomial ((n + 1) + (m + 1)) (a * b)]
              exact (contentIdeal_sub_le _ _).trans (sup_le_sup_right (contentIdeal_sub_le _ _) _)
            _ ≤ (f * g).contentIdeal ⊔ Ideal.span {a} * g₁.contentIdeal := by
              rw [contentIdeal_monomial_mul]
              exact sup_le le_rfl (hab.trans le_sup_left)
      let cf : Ideal R := f.contentIdeal
      let cfg : Ideal R := (f * g).contentIdeal
      let rhs : Ideal R := cf ^ (m + 1) * cfg
      have hstepA : Ideal.span {a} * (cf ^ (m + 1) * g₁.contentIdeal) ≤ rhs := by
        have h1 : cf ^ (m + 1) * g₁.contentIdeal ≤ cf ^ m * (f * g₁).contentIdeal := ih_m hg₁_deg f
        calc
          Ideal.span {a} * (cf ^ (m + 1) * g₁.contentIdeal)
            ≤ Ideal.span {a} * (cf ^ m * (f * g₁).contentIdeal) := by gcongr
          _ ≤ Ideal.span {a} * (cf ^ m * (cfg ⊔ Ideal.span {b} * cf)) := by gcongr
          _ = (Ideal.span {a} * cf ^ m) * cfg ⊔ cf ^ (m + 1) * (Ideal.span {a} * Ideal.span {b}) :=
            by rw [Submodule.mul_sup, Submodule.mul_sup]; congr 1 <;> ring
          _ ≤ rhs := by
            dsimp only [rhs]
            refine sup_le ?_ (by rw [Ideal.span_singleton_mul_span_singleton]; gcongr)
            have ha_pow : Ideal.span {a} * cf ^ m ≤ cf ^ (m + 1) := by rw [pow_succ']; gcongr
            gcongr
      have hstepB : f₁.contentIdeal ^ (m + 2) * Ideal.span {b} ≤ rhs := by
        have h2 := ih_n hf₁_deg
        calc
          f₁.contentIdeal ^ (m + 2) * Ideal.span {b}
            ≤ f₁.contentIdeal ^ (m + 2) * g.contentIdeal := by gcongr
          _ ≤ f₁.contentIdeal ^ (m + 1) * (f₁ * g).contentIdeal := h2
          _ ≤ f₁.contentIdeal ^ (m + 1) * (cfg ⊔ Ideal.span {a} * g₁.contentIdeal) := by gcongr
          _ ≤ cf ^ (m + 1) * (cfg ⊔ Ideal.span {a} * g₁.contentIdeal) := by gcongr
          _ = rhs ⊔ Ideal.span {a} * (cf ^ (m + 1) * g₁.contentIdeal) := by
            dsimp only [rhs]; rw [Submodule.mul_sup]; congr 1; ring
          _ ≤ rhs := sup_le le_rfl hstepA
      have hstepC : cf ^ (m + 2) * Ideal.span {b} ≤ rhs := by
        have hsup_le : f₁.contentIdeal ⊔ Ideal.span {a} ≤ cf := sup_le hf₁_le ha
        have hpow := Ideal.sup_pow_succ_le f₁.contentIdeal (Ideal.span {a}) (m + 1)
        calc
          cf ^ (m + 2) * Ideal.span {b}
            ≤ (f₁.contentIdeal ⊔ Ideal.span {a}) ^ (m + 2) * Ideal.span {b} := by gcongr
          _ ≤ (f₁.contentIdeal ^ (m + 2) ⊔
                Ideal.span {a} * (f₁.contentIdeal ⊔ Ideal.span {a}) ^ (m + 1)) *
                  Ideal.span {b} := by gcongr
          _ ≤ (f₁.contentIdeal ^ (m + 2) ⊔ Ideal.span {a} * cf ^ (m + 1)) * Ideal.span {b} := by
            gcongr
          _ = f₁.contentIdeal ^ (m + 2) * Ideal.span {b} ⊔
                cf ^ (m + 1) * (Ideal.span {a} * Ideal.span {b}) := by
            rw [Submodule.sup_mul]; congr 1; ring
          _ ≤ rhs := sup_le hstepB
              (by dsimp only [rhs]; rw [Ideal.span_singleton_mul_span_singleton]; gcongr)
      have hstepD : cf ^ (m + 2) * g₁.contentIdeal ≤ rhs := by
        have h1 : cf ^ (m + 1) * g₁.contentIdeal ≤ cf ^ m * (f * g₁).contentIdeal := ih_m hg₁_deg f
        calc
          cf ^ (m + 2) * g₁.contentIdeal = cf * (cf ^ (m + 1) * g₁.contentIdeal) := by ring
          _ ≤ cf * (cf ^ m * (f * g₁).contentIdeal) := by gcongr
          _ ≤ cf * (cf ^ m * (cfg ⊔ Ideal.span {b} * cf)) := by gcongr
          _ = rhs ⊔ cf ^ (m + 2) * Ideal.span {b} := by
            dsimp only [rhs]; rw [Submodule.mul_sup, Submodule.mul_sup]; congr 1 <;> ring
          _ ≤ rhs := sup_le le_rfl hstepC
      calc
        cf ^ (m + 2) * g.contentIdeal
          ≤ cf ^ (m + 2) * (g₁.contentIdeal ⊔ Ideal.span {b}) := by gcongr
        _ = cf ^ (m + 2) * g₁.contentIdeal ⊔ cf ^ (m + 2) * Ideal.span {b} :=
          Submodule.mul_sup _ _ _
        _ ≤ rhs := sup_le hstepD hstepC

/-- Coquand's constructive bounded-degree Dedekind–Mertens theorem over an arbitrary commutative
ring: if `g.coeff k = 0` for every `k > m`, then
`f.contentIdeal ^ (m + 1) * g.contentIdeal = f.contentIdeal ^ m * (f * g).contentIdeal`. -/
theorem contentIdeal_pow_succ_mul_contentIdeal_of_coeff_eq_zero {m : ℕ} {g : R[X]}
    (hg : ∀ k > m, g.coeff k = 0) (f : R[X]) :
    f.contentIdeal ^ (m + 1) * g.contentIdeal = f.contentIdeal ^ m * (f * g).contentIdeal := by
  apply le_antisymm (contentIdeal_pow_succ_mul_le m hg f)
  have hmul := contentIdeal_mul_le_mul_contentIdeal f g
  calc
    f.contentIdeal ^ m * (f * g).contentIdeal
      ≤ f.contentIdeal ^ m * (f.contentIdeal * g.contentIdeal) := by gcongr
    _ = f.contentIdeal ^ (m + 1) * g.contentIdeal := by rw [← mul_assoc, ← pow_succ]

/-- Bounded-degree Dedekind–Mertens equality in terms of `Polynomial.natDegree`: if
`g.natDegree ≤ m`, then
`f.contentIdeal ^ (m + 1) * g.contentIdeal = f.contentIdeal ^ m * (f * g).contentIdeal`. -/
theorem contentIdeal_pow_succ_mul_contentIdeal_of_natDegree_le {m : ℕ} {g : R[X]}
    (hg : g.natDegree ≤ m) (f : R[X]) :
    f.contentIdeal ^ (m + 1) * g.contentIdeal = f.contentIdeal ^ m * (f * g).contentIdeal :=
  contentIdeal_pow_succ_mul_contentIdeal_of_coeff_eq_zero
    (fun _ hk ↦ coeff_eq_zero_of_natDegree_lt (hg.trans_lt hk)) f

/-- **Dedekind–Mertens Theorem** over an arbitrary commutative ring: for all `f, g : R[X]`,
`f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal` equals
`f.contentIdeal ^ g.natDegree * (f * g).contentIdeal`. -/
theorem contentIdeal_pow_succ_mul_contentIdeal (f g : R[X]) :
    f.contentIdeal ^ (g.natDegree + 1) * g.contentIdeal =
      f.contentIdeal ^ g.natDegree * (f * g).contentIdeal :=
  contentIdeal_pow_succ_mul_contentIdeal_of_natDegree_le le_rfl f

/-- Symmetric right-hand Dedekind–Mertens equality over an arbitrary commutative ring: for all
`f, g : R[X]`, `f.contentIdeal * g.contentIdeal ^ (f.natDegree + 1)` equals
`(f * g).contentIdeal * g.contentIdeal ^ f.natDegree`. -/
theorem contentIdeal_mul_contentIdeal_pow_succ (f g : R[X]) :
    f.contentIdeal * g.contentIdeal ^ (f.natDegree + 1) =
      (f * g).contentIdeal * g.contentIdeal ^ f.natDegree := by
  calc
    f.contentIdeal * g.contentIdeal ^ (f.natDegree + 1)
      = g.contentIdeal ^ (f.natDegree + 1) * f.contentIdeal := mul_comm _ _
    _ = g.contentIdeal ^ f.natDegree * (g * f).contentIdeal :=
      contentIdeal_pow_succ_mul_contentIdeal g f
    _ = (f * g).contentIdeal * g.contentIdeal ^ f.natDegree := by rw [mul_comm g f, mul_comm]

end DedekindMertens

section Cancellation

variable {R : Type*} [CommRing R]

/-- If left multiplication by `f.contentIdeal` cancels on ideals of `R`, then content ideals
multiply: `(f * g).contentIdeal = f.contentIdeal * g.contentIdeal`. -/
theorem contentIdeal_mul_of_mul_left_cancel {f : R[X]}
    (hc : ∀ ⦃I J : Ideal R⦄, f.contentIdeal * I = f.contentIdeal * J → I = J) (g : R[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  refine Ideal.pow_mul_left_cancel hc g.natDegree ?_
  rw [← contentIdeal_pow_succ_mul_contentIdeal f g, pow_succ, mul_assoc]

/-- Symmetric right-cancellation corollary: if right multiplication by `g.contentIdeal` cancels on
ideals of `R`, then `(f * g).contentIdeal = f.contentIdeal * g.contentIdeal`. -/
theorem contentIdeal_mul_of_mul_right_cancel {g : R[X]}
    (hc : ∀ ⦃I J : Ideal R⦄, I * g.contentIdeal = J * g.contentIdeal → I = J) (f : R[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  rw [mul_comm f g, contentIdeal_mul_of_mul_left_cancel (f := g)
    (fun I J h ↦ hc (by simpa only [mul_comm] using h)) f, mul_comm]

/-- Fractional-ideal Gauss lemma over an arbitrary commutative ring: if `f.contentIdeal` is
invertible as a fractional ideal in a total ring of fractions `K` of `R`, then
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `g : R[X]`. -/
theorem contentIdeal_mul_of_isUnit_coeIdeal {K : Type*} [CommRing K] [Algebra R K]
    [IsFractionRing R K] {f : R[X]} (hf : IsUnit (f.contentIdeal : FractionalIdeal R⁰ K))
    (g : R[X]) : (f * g).contentIdeal = f.contentIdeal * g.contentIdeal :=
  contentIdeal_mul_of_mul_left_cancel (fun _ _ ↦ Ideal.mul_left_cancel_of_isUnit_coeIdeal hf) g

/-- Symmetric fractional-ideal Gauss lemma over an arbitrary commutative ring: if `g.contentIdeal`
is invertible as a fractional ideal in a total ring of fractions `K` of `R`, then
`(f * g).contentIdeal = f.contentIdeal * g.contentIdeal` for every `f : R[X]`. -/
theorem contentIdeal_mul_of_isUnit_coeIdeal_right {K : Type*} [CommRing K] [Algebra R K]
    [IsFractionRing R K] (f : R[X]) {g : R[X]}
    (hg : IsUnit (g.contentIdeal : FractionalIdeal R⁰ K)) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  rw [mul_comm f g, contentIdeal_mul_of_isUnit_coeIdeal hg f, mul_comm]

end Cancellation

section CuspSubalgebra

/-- The cuspidal subalgebra `ℚ[X ^ 2, X ^ 3] ⊆ ℚ[X]` generated over `ℚ` by `X ^ 2` and `X ^ 3`. -/
noncomputable def cuspSubalgebra : Subalgebra ℚ ℚ[X] :=
  Algebra.adjoin ℚ {X ^ 2, X ^ 3}

/-- Definitional unfolding of `Polynomial.cuspSubalgebra`. -/
theorem cuspSubalgebra_def :
    cuspSubalgebra = Algebra.adjoin ℚ {(X : ℚ[X]) ^ 2, X ^ 3} := by rfl

/-- The generator `X ^ 2` belongs to `Polynomial.cuspSubalgebra`. -/
theorem X_sq_mem_cuspSubalgebra : (X : ℚ[X]) ^ 2 ∈ cuspSubalgebra :=
  Algebra.subset_adjoin (by simp)

/-- The generator `X ^ 3` belongs to `Polynomial.cuspSubalgebra`. -/
theorem X_cube_mem_cuspSubalgebra : (X : ℚ[X]) ^ 3 ∈ cuspSubalgebra :=
  Algebra.subset_adjoin (by simp)

/-- Every monomial power `X ^ n` with `n ≠ 1` belongs to `Polynomial.cuspSubalgebra`. -/
theorem X_pow_mem_cuspSubalgebra : ∀ {n : ℕ}, n ≠ 1 → (X : ℚ[X]) ^ n ∈ cuspSubalgebra
  | 0, _ => by simpa only [pow_zero] using cuspSubalgebra.one_mem
  | 1, h => absurd rfl h
  | 2, _ => X_sq_mem_cuspSubalgebra
  | 3, _ => X_cube_mem_cuspSubalgebra
  | n + 4, _ => by
    have hprev : (X : ℚ[X]) ^ (n + 2) ∈ cuspSubalgebra := X_pow_mem_cuspSubalgebra (by omega)
    simpa only [show n + 4 = (n + 2) + 2 by omega, pow_add] using
      cuspSubalgebra.mul_mem hprev X_sq_mem_cuspSubalgebra

/-- Every element of `Polynomial.cuspSubalgebra` has vanishing linear (`X ^ 1`) coefficient. -/
theorem coeff_one_eq_zero_of_mem_cuspSubalgebra {p : ℚ[X]} (hp : p ∈ cuspSubalgebra) :
    p.coeff 1 = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · rintro q (rfl | rfl) <;> simp
  · intro r; simp
  · intro f g _ _ hf hg; rw [coeff_add, hf, hg, add_zero]
  · intro f g _ _ hf hg
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [coeff_mul, hant]
    simp [hf, hg]

/-- Exact coefficient characterization of `Polynomial.cuspSubalgebra`: a polynomial `p : ℚ[X]`
belongs to `ℚ[X ^ 2, X ^ 3]` if and only if `p.coeff 1 = 0`. -/
@[simp, grind =]
theorem mem_cuspSubalgebra_iff {p : ℚ[X]} :
    p ∈ cuspSubalgebra ↔ p.coeff 1 = 0 := by
  refine ⟨coeff_one_eq_zero_of_mem_cuspSubalgebra, fun hp ↦ ?_⟩
  rw [p.as_sum_support_C_mul_X_pow]
  refine Subalgebra.sum_mem cuspSubalgebra fun n hn ↦ ?_
  have hn1 : n ≠ 1 := fun h ↦ mem_support_iff.mp hn (h ▸ hp)
  simpa only [Algebra.smul_def, algebraMap_eq] using
    cuspSubalgebra.smul_mem (X_pow_mem_cuspSubalgebra hn1) (p.coeff n)

/-- The indeterminate `X` does not belong to `Polynomial.cuspSubalgebra`. -/
theorem X_notMem_cuspSubalgebra : (X : ℚ[X]) ∉ cuspSubalgebra := by simp

/-- `Polynomial.cuspSubalgebra` is nontrivial. -/
theorem cuspSubalgebra_nontrivial : Nontrivial cuspSubalgebra := inferInstance

/-- `Polynomial.cuspSubalgebra` is an integral domain. -/
theorem cuspSubalgebra_isDomain : IsDomain cuspSubalgebra := inferInstance

/-- The cuspidal domain `ℚ[X ^ 2, X ^ 3]` is not integrally closed: the fraction `X ^ 3 / X ^ 2`
in `FractionRing cuspSubalgebra` satisfies `(X ^ 3 / X ^ 2) ^ 2 = X ^ 2` and so is integral over
`cuspSubalgebra`, yet has no preimage in `cuspSubalgebra`. -/
theorem not_isIntegrallyClosed_cuspSubalgebra : ¬ IsIntegrallyClosed cuspSubalgebra := by
  intro hclosed
  let u : cuspSubalgebra := ⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩
  let v : cuspSubalgebra := ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hcoeff : (u : ℚ[X]).coeff 2 = 0 := by simp [hu0]
    norm_num [u] at hcoeff
  let K := FractionRing cuspSubalgebra
  have huK : algebraMap cuspSubalgebra K u ≠ 0 :=
    (map_ne_zero_iff (algebraMap cuspSubalgebra K) (IsFractionRing.injective cuspSubalgebra K)).mpr
      hu_ne
  let z : K := algebraMap cuspSubalgebra K v / algebraMap cuspSubalgebra K u
  have hv2 : v ^ 2 = u ^ 3 := Subtype.ext (by change ((X : ℚ[X]) ^ 3) ^ 2 = (X ^ 2) ^ 3; ring)
  have hz_sq : z ^ 2 = algebraMap cuspSubalgebra K u := by
    dsimp only [z]
    rw [div_pow, ← map_pow, hv2, map_pow, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 huK)]
  have hz_int : IsIntegral cuspSubalgebra z :=
    ⟨X ^ 2 - C u, monic_X_pow_sub_C u two_ne_zero, by simp [hz_sq]⟩
  obtain ⟨a, ha⟩ :=
    (IsIntegralClosure.isIntegral_iff (R := cuspSubalgebra) (A := cuspSubalgebra) (B := K)).mp
      hz_int
  have hau_eq : a * u = v := IsFractionRing.injective cuspSubalgebra K <| by
    rw [map_mul, ha]; exact div_mul_cancel₀ _ huK
  have hcoeff3 := congrArg (fun p : ℚ[X] ↦ p.coeff 3) (congrArg Subtype.val hau_eq)
  have hlhs : ((a : ℚ[X]) * X ^ 2).coeff 3 = 0 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, coeff_mul_X_pow]
    exact coeff_one_eq_zero_of_mem_cuspSubalgebra a.property
  have hrhs : ((X : ℚ[X]) ^ 3).coeff 3 = 1 := by simp
  exact zero_ne_one (hlhs ▸ hrhs ▸ hcoeff3)

/-- The linear polynomial `C ⟨X ^ 2, _⟩ + C ⟨X ^ 3, _⟩ * X` over `Polynomial.cuspSubalgebra`. -/
noncomputable def cuspPolyPlus : cuspSubalgebra[X] :=
  C ⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩ + C ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩ * X

/-- Definitional unfolding of `Polynomial.cuspPolyPlus`. -/
theorem cuspPolyPlus_def :
    cuspPolyPlus =
      C ⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩ + C ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩ * X := by rfl

/-- The content ideal of `cuspPolyPlus` in `Polynomial.cuspSubalgebra` is generated by `X ^ 2` and
`X ^ 3`. -/
@[simp, grind =]
theorem contentIdeal_cuspPolyPlus :
    cuspPolyPlus.contentIdeal =
      Ideal.span {⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩, ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩} := by
  rw [cuspPolyPlus_def, contentIdeal_C_add_C_mul_X]

/-- The linear polynomial `C ⟨X ^ 2, _⟩ - C ⟨X ^ 3, _⟩ * X` over `Polynomial.cuspSubalgebra`. -/
noncomputable def cuspPolyMinus : cuspSubalgebra[X] :=
  C ⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩ - C ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩ * X

/-- Definitional unfolding of `Polynomial.cuspPolyMinus`. -/
theorem cuspPolyMinus_def :
    cuspPolyMinus =
      C ⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩ - C ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩ * X := by rfl

/-- The content ideal of `cuspPolyMinus` in `Polynomial.cuspSubalgebra` is generated by `X ^ 2` and
`X ^ 3`. -/
@[simp, grind =]
theorem contentIdeal_cuspPolyMinus :
    cuspPolyMinus.contentIdeal =
      Ideal.span {⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩, ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩} := by
  rw [cuspPolyMinus_def, contentIdeal_C_sub_C_mul_X]

/-- The polynomial `cuspPolyMinus` has degree `1` over `Polynomial.cuspSubalgebra`. -/
@[simp]
theorem natDegree_cuspPolyMinus : cuspPolyMinus.natDegree = 1 := by
  refine le_antisymm (by rw [cuspPolyMinus_def]; compute_degree) (le_natDegree_of_ne_zero ?_)
  rw [cuspPolyMinus_def, coeff_sub, coeff_C_succ, coeff_C_mul, coeff_X_one, mul_one, zero_sub,
    neg_ne_zero]
  intro h0
  have hcoeff : ((X : ℚ[X]) ^ 3).coeff 3 = 0 := congrArg (fun x : cuspSubalgebra ↦ x.val.coeff 3) h0
  simp at hcoeff

/-- The content ideal of `cuspPolyPlus * cuspPolyMinus` in `Polynomial.cuspSubalgebra` is generated
by `X ^ 4` and `X ^ 6`. -/
theorem contentIdeal_cuspPolyPlus_mul_cuspPolyMinus :
    (cuspPolyPlus * cuspPolyMinus).contentIdeal =
      Ideal.span {⟨X ^ 4, X_pow_mem_cuspSubalgebra (by decide)⟩,
        ⟨X ^ 6, X_pow_mem_cuspSubalgebra (by decide)⟩} := by
  rw [cuspPolyPlus_def, cuspPolyMinus_def, contentIdeal_C_add_C_mul_X_mul_C_sub_C_mul_X]
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  change (z.val = (X ^ 2) ^ 2 ∨ z.val = (X ^ 3) ^ 2) ↔ z.val = X ^ 4 ∨ z.val = X ^ 6
  ring_nf

/-- The product `cuspPolyPlus.contentIdeal * cuspPolyMinus.contentIdeal` in
`Polynomial.cuspSubalgebra` is generated by `X ^ 4`, `X ^ 5`, and `X ^ 6`. -/
theorem contentIdeal_cuspPolyPlus_mul_contentIdeal_cuspPolyMinus :
    cuspPolyPlus.contentIdeal * cuspPolyMinus.contentIdeal =
      Ideal.span {⟨X ^ 4, X_pow_mem_cuspSubalgebra (by decide)⟩,
        ⟨X ^ 5, X_pow_mem_cuspSubalgebra (by decide)⟩,
        ⟨X ^ 6, X_pow_mem_cuspSubalgebra (by decide)⟩} := by
  rw [contentIdeal_cuspPolyPlus, contentIdeal_cuspPolyMinus, Ideal.span_mul_span]
  congr 1
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (Subtype.ext (by change (X : ℚ[X]) ^ 2 * X ^ 2 = X ^ 4; ring))
    · exact Or.inr (Or.inl (Subtype.ext (by change (X : ℚ[X]) ^ 2 * X ^ 3 = X ^ 5; ring)))
    · exact Or.inr (Or.inl (Subtype.ext (by change (X : ℚ[X]) ^ 3 * X ^ 2 = X ^ 5; ring)))
    · exact Or.inr (Or.inr (Subtype.ext (by change (X : ℚ[X]) ^ 3 * X ^ 3 = X ^ 6; ring)))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩, by simp,
        ⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩, by simp,
        Subtype.ext (by change (X : ℚ[X]) ^ 2 * X ^ 2 = X ^ 4; ring)⟩
    · exact ⟨⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩, by simp,
        ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩, by simp,
        Subtype.ext (by change (X : ℚ[X]) ^ 2 * X ^ 3 = X ^ 5; ring)⟩
    · exact ⟨⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩, by simp,
        ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩, by simp,
        Subtype.ext (by change (X : ℚ[X]) ^ 3 * X ^ 3 = X ^ 6; ring)⟩

/-- Over the non-integrally-closed domain `ℚ[X ^ 2, X ^ 3]`, Gauss's content multiplicativity fails
strictly for `cuspPolyPlus` and `cuspPolyMinus`, witnessed by `X ^ 5 ∈ (X ^ 2, X ^ 3) ^ 2` with
`X ^ 5 ∉ (X ^ 4, X ^ 6)`. -/
theorem contentIdeal_cuspPolyPlus_mul_cuspPolyMinus_lt :
    (cuspPolyPlus * cuspPolyMinus).contentIdeal <
      cuspPolyPlus.contentIdeal * cuspPolyMinus.contentIdeal := by
  refine lt_of_le_of_ne (contentIdeal_mul_le_mul_contentIdeal cuspPolyPlus cuspPolyMinus) ?_
  intro heq
  let w : cuspSubalgebra := ⟨X ^ 5, X_pow_mem_cuspSubalgebra (by decide)⟩
  have hw_rhs : w ∈ cuspPolyPlus.contentIdeal * cuspPolyMinus.contentIdeal := by
    have hx2 : (⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩ : cuspSubalgebra) ∈ cuspPolyPlus.contentIdeal := by
      rw [contentIdeal_cuspPolyPlus]; exact Ideal.subset_span (by simp)
    have hx3 : (⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩ : cuspSubalgebra) ∈ cuspPolyMinus.contentIdeal :=
      by rw [contentIdeal_cuspPolyMinus]; exact Ideal.subset_span (by simp)
    have hmul : (⟨X ^ 2, X_sq_mem_cuspSubalgebra⟩ : cuspSubalgebra) *
        ⟨X ^ 3, X_cube_mem_cuspSubalgebra⟩ = w :=
      Subtype.ext (by change (X : ℚ[X]) ^ 2 * X ^ 3 = X ^ 5; ring)
    exact hmul ▸ Submodule.mul_mem_mul hx2 hx3
  obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp
    (contentIdeal_cuspPolyPlus_mul_cuspPolyMinus ▸ heq ▸ hw_rhs)
  have hcoeff5 := congrArg (fun z : cuspSubalgebra ↦ z.val.coeff 5) hrs
  have hlhs5 : (r.val * X ^ 4 + s.val * X ^ 6).coeff 5 = 0 := by
    have hr5 : (r.val * X ^ 4).coeff 5 = 0 := by
      rw [show (5 : ℕ) = 1 + 4 from rfl, coeff_mul_X_pow]
      exact coeff_one_eq_zero_of_mem_cuspSubalgebra r.property
    have hs5 : (s.val * X ^ 6).coeff 5 = 0 := by simp [coeff_mul_X_pow']
    rw [coeff_add, hr5, hs5, add_zero]
  have hrhs5 : w.val.coeff 5 = 1 := by simp [w]
  change (r.val * X ^ 4 + s.val * X ^ 6).coeff 5 = w.val.coeff 5 at hcoeff5
  exact zero_ne_one (hlhs5 ▸ hrhs5 ▸ hcoeff5)

/-- Sharpness of the Dedekind–Mertens exponent `1 = cuspPolyMinus.natDegree`: multiplying the strict
content inclusion for `cuspPolyPlus` and `cuspPolyMinus` once by `cuspPolyPlus.contentIdeal`
restores equality. -/
theorem contentIdeal_cuspPolyPlus_sq_mul_cuspPolyMinus :
    cuspPolyPlus.contentIdeal ^ 2 * cuspPolyMinus.contentIdeal =
      cuspPolyPlus.contentIdeal * (cuspPolyPlus * cuspPolyMinus).contentIdeal := by
  simpa only [natDegree_cuspPolyMinus, pow_one] using
    contentIdeal_pow_succ_mul_contentIdeal cuspPolyPlus cuspPolyMinus

end CuspSubalgebra

end Polynomial
