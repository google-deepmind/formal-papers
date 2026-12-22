module

public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Polynomial Annihilators of Finite Sequences and Greatest Common Divisors

This module develops the finite-horizon linear-recurrence polynomial annihilator predicate
`Polynomial.annihilatesSeq` over commutative rings, closure and sparse-dilation (`Q.comp (X ^ r)`)
identities, Konyagin's GCD closure theorem over arbitrary fields (`Polynomial.annihilatesSeq_gcd`)
and over the integers (`Polynomial.Int.annihilatesSeq_gcd`), together with concrete (Lean with
standard axioms)
annihilation and degree-bound sharpness witnesses.

## Main declarations

* `Polynomial.annihilatesSeq`, `Polynomial.annihilatesSeq_def`, `Polynomial.annihilatesSeq_iff`,
  `Polynomial.annihilatesSeq_zero`: finite-horizon polynomial annihilator predicate $\Lambda(x, N)$
  and its basic API.
* `Polynomial.annihilatesSeq_neg`, `Polynomial.annihilatesSeq_C_mul`,
  `Polynomial.annihilatesSeq_C_mul_of_isUnit`, `Polynomial.annihilatesSeq_X_pow_mul`,
  `Polynomial.annihilatesSeq_mul_X_pow`, `Polynomial.annihilatesSeq_add_of_natDegree_le`,
  `Polynomial.annihilatesSeq_mul_of_natDegree_add_le`,
  `Polynomial.annihilatesSeq_mul_left_of_natDegree_add_le`,
  `Polynomial.annihilatesSeq_map_iff`, `Polynomial.annihilatesSeq_mono`: closure, scalar, shift,
  multiplication, and ring-homomorphism transport laws.
* `Polynomial.annihilatesSeq_comp_X_pow`, `Polynomial.annihilatesSeq_subseq_of_comp_X_pow`:
  equivalence between sparse recurrence annihilation by `Q.comp (X ^ r)` and annihilation of the
  `r`-strided subsequences `fun j ↦ x (j * r + j₀)` by `Q`.
* `Polynomial.annihilatesSeq_gcd`: Konyagin's GCD closure theorem over any field `F`: if `P₁` and
  `P₂` annihilate `x` up to `N` and `P₁.natDegree + P₂.natDegree ≤ N`, then
  `EuclideanDomain.gcd P₁ P₂` annihilates `x` up to `N`.
* `Polynomial.Int.annihilatesSeq_gcd`: integer specialization over `ℤ[X]` via Gauss's lemma and the
  `NormalizedGCDMonoid ℤ[X]` greatest common divisor.
* `Polynomial.Int.annihilatesSeq_gcd_two_pow_witness`,
  `Polynomial.Int.not_annihilatesSeq_gcd_sharpness`,
  `Polynomial.Rat.not_annihilatesSeq_gcd_sharpness`: concrete `2 ^ n` GCD witness and sharpness
  counterexample showing `P₁.natDegree + P₂.natDegree ≤ N` cannot be dropped.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section Basic

variable {R : Type*} [CommRing R]

/-- A nonzero polynomial `P : R[X]` annihilates the finite-horizon prefix `(x 0, ..., x N)` of a
sequence `x : ℕ → R` if `P.natDegree ≤ N` and `∑ j ≤ P.natDegree, P.coeff j * x (j + j₀) = 0`
for all shifts `0 ≤ j₀ ≤ N - P.natDegree`. -/
def annihilatesSeq (x : ℕ → R) (N : ℕ) (P : R[X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ N ∧
    ∀ j₀ : ℕ, j₀ ≤ N - P.natDegree →
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀) = 0

/-- Definitional unfolding of `Polynomial.annihilatesSeq`. -/
theorem annihilatesSeq_def (x : ℕ → R) (N : ℕ) (P : R[X]) :
    P.annihilatesSeq x N ↔
      P ≠ 0 ∧ P.natDegree ≤ N ∧
        ∀ j₀ : ℕ, j₀ ≤ N - P.natDegree →
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀) = 0 :=
  Iff.rfl

/-- Characterization of `Polynomial.annihilatesSeq` with implicit sequence, horizon, and
polynomial arguments. -/
theorem annihilatesSeq_iff {x : ℕ → R} {N : ℕ} {P : R[X]} :
    P.annihilatesSeq x N ↔
      P ≠ 0 ∧ P.natDegree ≤ N ∧
        ∀ j₀ : ℕ, j₀ ≤ N - P.natDegree →
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀) = 0 :=
  Iff.rfl

/-- The zero polynomial never annihilates any sequence. -/
@[simp]
theorem annihilatesSeq_zero (x : ℕ → R) (N : ℕ) :
    ¬ (0 : R[X]).annihilatesSeq x N :=
  fun h ↦ h.1 rfl

/-- A polynomial annihilating a sequence up to horizon `N` is nonzero. -/
theorem annihilatesSeq.ne_zero {x : ℕ → R} {N : ℕ} {P : R[X]}
    (h : P.annihilatesSeq x N) : P ≠ 0 :=
  h.1

/-- A polynomial annihilating a sequence up to horizon `N` has `natDegree ≤ N`. -/
theorem annihilatesSeq.natDegree_le {x : ℕ → R} {N : ℕ} {P : R[X]}
    (h : P.annihilatesSeq x N) : P.natDegree ≤ N :=
  h.2.1

/-- The shifted recurrence sum of an annihilating polynomial vanishes for all
`j₀ ≤ N - P.natDegree`. -/
theorem annihilatesSeq.sum_coeff_mul_eq_zero {x : ℕ → R} {N : ℕ} {P : R[X]}
    (h : P.annihilatesSeq x N) {j₀ : ℕ} (hj₀ : j₀ ≤ N - P.natDegree) :
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀) = 0 :=
  h.2.2 j₀ hj₀

private noncomputable def seqDot (x : ℕ → R) (j₀ : ℕ) : R[X] →ₗ[R] R where
  toFun Q := Q.sum fun j c ↦ c * x (j + j₀)
  map_add' Q₁ Q₂ := by
    simp only [Polynomial.sum_def]
    calc ∑ j ∈ (Q₁ + Q₂).support, (Q₁ + Q₂).coeff j * x (j + j₀)
        = ∑ j ∈ Q₁.support ∪ Q₂.support, (Q₁ + Q₂).coeff j * x (j + j₀) := by
          refine Finset.sum_subset support_add fun j _ hj ↦ ?_
          rw [notMem_support_iff.mp hj, zero_mul]
      _ = ∑ j ∈ Q₁.support ∪ Q₂.support,
            (Q₁.coeff j * x (j + j₀) + Q₂.coeff j * x (j + j₀)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coeff_add, add_mul]
      _ = ∑ j ∈ Q₁.support ∪ Q₂.support, Q₁.coeff j * x (j + j₀) +
            ∑ j ∈ Q₁.support ∪ Q₂.support, Q₂.coeff j * x (j + j₀) := Finset.sum_add_distrib
      _ = ∑ j ∈ Q₁.support, Q₁.coeff j * x (j + j₀) +
            ∑ j ∈ Q₂.support, Q₂.coeff j * x (j + j₀) := by
          congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
              simp [notMem_support_iff.mp hj]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
              simp [notMem_support_iff.mp hj]).symm
  map_smul' c Q := by
    simp only [Polynomial.sum_def, RingHom.id_apply, smul_eq_mul]
    calc ∑ j ∈ (c • Q).support, (c • Q).coeff j * x (j + j₀)
        = ∑ j ∈ Q.support, (c • Q).coeff j * x (j + j₀) := by
          refine Finset.sum_subset (support_smul c Q) fun j _ hj ↦ ?_
          rw [notMem_support_iff.mp hj, zero_mul]
      _ = ∑ j ∈ Q.support, c * (Q.coeff j * x (j + j₀)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]
      _ = c * ∑ j ∈ Q.support, Q.coeff j * x (j + j₀) := (Finset.mul_sum ..).symm

private lemma seqDot_eq_sum_range {x : ℕ → R} {j₀ m : ℕ} {Q : R[X]} (hm : Q.natDegree ≤ m) :
    seqDot x j₀ Q = ∑ j ∈ Finset.range (m + 1), Q.coeff j * x (j + j₀) := by
  simp only [seqDot, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_def]
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr ?_) ?_
  · exact Nat.lt_succ_of_le ((le_natDegree_of_mem_supp j hj).trans hm)
  · intro j _ hj; simp [notMem_support_iff.mp hj]

private lemma seqDot_monomial (x : ℕ → R) (j₀ k : ℕ) (c : R) :
    seqDot x j₀ (monomial k c) = c * x (k + j₀) := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [seqDot, Polynomial.sum_def, support_monomial k hc]

private lemma seqDot_X_pow (x : ℕ → R) (j₀ k : ℕ) :
    seqDot x j₀ (X ^ k : R[X]) = x (k + j₀) := by
  rw [← one_mul (X ^ k : R[X]), ← C_1, C_mul_X_pow_eq_monomial, seqDot_monomial, one_mul]

private lemma seqDot_C_mul (x : ℕ → R) (j₀ : ℕ) (c : R) (Q : R[X]) :
    seqDot x j₀ (C c * Q) = c * seqDot x j₀ Q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma seqDot_X_pow_mul (x : ℕ → R) (j₀ k : ℕ) (Q : R[X]) :
    seqDot x j₀ (X ^ k * Q) = seqDot x (k + j₀) Q := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, map_sum, seqDot_eq_sum_range le_rfl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm (X ^ k), mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial,
    seqDot_monomial, add_assoc, add_left_comm k j j₀]

private lemma seqDot_mul (x : ℕ → R) (j₀ : ℕ) (A B : R[X]) :
    seqDot x j₀ (A * B) =
      ∑ i ∈ Finset.range (A.natDegree + 1), A.coeff i * seqDot x (i + j₀) B := by
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, seqDot_C_mul, seqDot_X_pow_mul]

/-- Characterization of `Polynomial.annihilatesSeq` using the polynomial support sum. -/
theorem annihilatesSeq_iff_sum {x : ℕ → R} {N : ℕ} {P : R[X]} :
    P.annihilatesSeq x N ↔
      P ≠ 0 ∧ P.natDegree ≤ N ∧
        ∀ j₀ : ℕ, j₀ ≤ N - P.natDegree → P.sum (fun j c ↦ c * x (j + j₀)) = 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j₀ ↦ imp_congr_right fun _ ↦ ?_
  rw [← seqDot_eq_sum_range le_rfl]
  rfl

/-- Negating a polynomial preserves `Polynomial.annihilatesSeq`. -/
@[simp]
theorem annihilatesSeq_neg (x : ℕ → R) (N : ℕ) (P : R[X]) :
    (-P).annihilatesSeq x N ↔ P.annihilatesSeq x N := by
  simp only [annihilatesSeq_def, ne_eq, neg_eq_zero, natDegree_neg, coeff_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- Multiplying an annihilating polynomial by a unit constant preserves
`Polynomial.annihilatesSeq`. -/
theorem annihilatesSeq_C_mul_of_isUnit {x : ℕ → R} {N : ℕ} {P : R[X]} {c : R}
    (hc : IsUnit c) (hP : P.annihilatesSeq x N) :
    (C c * P).annihilatesSeq x N := by
  obtain ⟨u, rfl⟩ := hc
  have hne : C (u : R) * P ≠ 0 := by
    intro h0
    apply hP.1
    calc P = C ((u⁻¹ : Rˣ) : R) * (C (u : R) * P) := by
          rw [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hdeg : (C (u : R) * P).natDegree = P.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_C_mul_le _ _) ?_
    rw [coeff_C_mul, ← leadingCoeff]
    intro h0
    apply leadingCoeff_ne_zero.mpr hP.1
    calc P.leadingCoeff = ((u⁻¹ : Rˣ) : R) * ((u : R) * P.leadingCoeff) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  refine ⟨hne, hdeg ▸ hP.2.1, fun j₀ hj₀ ↦ ?_⟩
  rw [hdeg] at hj₀ ⊢
  calc ∑ j ∈ Finset.range (P.natDegree + 1), (C (u : R) * P).coeff j * x (j + j₀)
      = ∑ j ∈ Finset.range (P.natDegree + 1), (u : R) * (P.coeff j * x (j + j₀)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_C_mul, mul_assoc]
    _ = (u : R) * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀) := by
        rw [← Finset.mul_sum]
    _ = 0 := by rw [hP.2.2 j₀ hj₀, mul_zero]

/-- Over a ring with no zero divisors, scaling an annihilating polynomial by a nonzero constant `c`
preserves `Polynomial.annihilatesSeq`. -/
theorem annihilatesSeq_C_mul [NoZeroDivisors R] {x : ℕ → R} {N : ℕ} {P : R[X]} {c : R}
    (hc : c ≠ 0) (hP : P.annihilatesSeq x N) :
    (C c * P).annihilatesSeq x N := by
  have hne : C c * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hP.1
  have hdeg : (C c * P).natDegree = P.natDegree := natDegree_C_mul hc
  refine ⟨hne, hdeg ▸ hP.2.1, fun j₀ hj₀ ↦ ?_⟩
  rw [hdeg] at hj₀ ⊢
  calc ∑ j ∈ Finset.range (P.natDegree + 1), (C c * P).coeff j * x (j + j₀)
      = c * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_C_mul, mul_assoc]
    _ = 0 := by rw [hP.2.2 j₀ hj₀, mul_zero]

/-- Multiplying an annihilating polynomial `P` on the left by `X ^ k` preserves annihilation when
`P.natDegree + k ≤ N`. -/
theorem annihilatesSeq_X_pow_mul {x : ℕ → R} {N k : ℕ} {P : R[X]}
    (hP : P.annihilatesSeq x N) (hk : P.natDegree + k ≤ N) :
    (X ^ k * P).annihilatesSeq x N := by
  have hne : X ^ k * P ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : R[X] ↦ q.coeff (P.natDegree + k)) h0
    rw [mul_comm, coeff_mul_X_pow, coeff_zero] at hcoeff
    exact leadingCoeff_ne_zero.mpr hP.1 hcoeff
  have hdeg : (X ^ k * P).natDegree = P.natDegree + k := by
    have : Nontrivial R :=
      nontrivial_of_ne (P.coeff P.natDegree) 0 (leadingCoeff_ne_zero.mpr hP.1)
    rw [mul_comm, natDegree_mul_X_pow k hP.1]
  refine ⟨hne, hdeg ▸ hk, fun j₀ hj₀ ↦ ?_⟩
  rw [hdeg] at hj₀
  rw [← seqDot_eq_sum_range le_rfl, seqDot_X_pow_mul, seqDot_eq_sum_range le_rfl]
  exact hP.2.2 (k + j₀) (by omega)

/-- Multiplying an annihilating polynomial `P` on the right by `X ^ k` preserves annihilation when
`P.natDegree + k ≤ N`. -/
theorem annihilatesSeq_mul_X_pow {x : ℕ → R} {N k : ℕ} {P : R[X]}
    (hP : P.annihilatesSeq x N) (hk : P.natDegree + k ≤ N) :
    (P * X ^ k).annihilatesSeq x N := by
  rw [mul_comm]
  exact annihilatesSeq_X_pow_mul hP hk

/-- Monotonicity of `Polynomial.annihilatesSeq` under shrinking the horizon `N`. -/
theorem annihilatesSeq_mono {x : ℕ → R} {M N : ℕ} {P : R[X]}
    (hP : P.annihilatesSeq x N) (hPM : P.natDegree ≤ M) (hMN : M ≤ N) :
    P.annihilatesSeq x M :=
  ⟨hP.1, hPM, fun j₀ hj₀ ↦ hP.2.2 j₀ (by omega)⟩

/-- If `P₁` and `P₂` annihilate `x` up to `N`, `P₁ + P₂ ≠ 0`, and no leading-term cancellation
reduces the degree below `max P₁.natDegree P₂.natDegree`, then `P₁ + P₂` annihilates `x` up
to `N`. -/
theorem annihilatesSeq_add_of_natDegree_le {x : ℕ → R} {N : ℕ} {P₁ P₂ : R[X]}
    (h₁ : P₁.annihilatesSeq x N) (h₂ : P₂.annihilatesSeq x N) (hne : P₁ + P₂ ≠ 0)
    (hdeg : max P₁.natDegree P₂.natDegree ≤ (P₁ + P₂).natDegree) :
    (P₁ + P₂).annihilatesSeq x N := by
  have hleN : (P₁ + P₂).natDegree ≤ N :=
    (natDegree_add_le P₁ P₂).trans (max_le h₁.2.1 h₂.2.1)
  refine ⟨hne, hleN, fun j₀ hj₀ ↦ ?_⟩
  have h1deg : P₁.natDegree ≤ (P₁ + P₂).natDegree := (le_max_left _ _).trans hdeg
  have h2deg : P₂.natDegree ≤ (P₁ + P₂).natDegree := (le_max_right _ _).trans hdeg
  rw [← seqDot_eq_sum_range le_rfl, map_add, seqDot_eq_sum_range le_rfl,
    seqDot_eq_sum_range le_rfl, h₁.2.2 j₀ (by omega), h₂.2.2 j₀ (by omega), add_zero]

/-- Over a ring with no zero divisors, if `P` annihilates `x` up to `N` and `Q ≠ 0` satisfies
`P.natDegree + Q.natDegree ≤ N`, then `P * Q` annihilates `x` up to `N`. -/
theorem annihilatesSeq_mul_of_natDegree_add_le [NoZeroDivisors R] {x : ℕ → R} {N : ℕ}
    {P Q : R[X]} (hP : P.annihilatesSeq x N) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + Q.natDegree ≤ N) :
    (P * Q).annihilatesSeq x N := by
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP.1 hQ
  have hdeg_mul : (P * Q).natDegree = P.natDegree + Q.natDegree := natDegree_mul hP.1 hQ
  refine ⟨hPQ, hdeg_mul ▸ hdeg, fun j₀ hj₀ ↦ ?_⟩
  rw [hdeg_mul] at hj₀
  rw [← seqDot_eq_sum_range le_rfl, mul_comm P Q, seqDot_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [seqDot_eq_sum_range le_rfl, hP.2.2 (i + j₀) (by omega), mul_zero]

/-- Over a ring with no zero divisors, if `P` annihilates `x` up to `N` and `Q ≠ 0` satisfies
`P.natDegree + Q.natDegree ≤ N`, then `Q * P` annihilates `x` up to `N`. -/
theorem annihilatesSeq_mul_left_of_natDegree_add_le [NoZeroDivisors R] {x : ℕ → R} {N : ℕ}
    {P Q : R[X]} (hP : P.annihilatesSeq x N) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + Q.natDegree ≤ N) :
    (Q * P).annihilatesSeq x N := by
  rw [mul_comm]
  exact annihilatesSeq_mul_of_natDegree_add_le hP hQ hdeg

/-- Transport of `Polynomial.annihilatesSeq` along an injective ring homomorphism. -/
theorem annihilatesSeq_map_iff {S : Type*} [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {x : ℕ → R} {N : ℕ} {P : R[X]} :
    (P.map φ).annihilatesSeq (fun n ↦ φ (x n)) N ↔ P.annihilatesSeq x N := by
  have hne_iff : P.map φ ≠ 0 ↔ P ≠ 0 := by
    rw [not_iff_not]
    exact ⟨fun h ↦ Polynomial.map_injective φ hφ (by simpa using h), fun h ↦ by simp [h]⟩
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective hφ P
  simp only [annihilatesSeq_def, hne_iff, hdeg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j₀ ↦ imp_congr_right fun _ ↦ ?_
  have hsum : ∑ j ∈ Finset.range (P.natDegree + 1), (P.map φ).coeff j * φ (x (j + j₀)) =
      φ (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x (j + j₀)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_map, map_mul]
  rw [hsum]
  exact ⟨fun h ↦ hφ (by simpa using h), fun h ↦ by simp [h]⟩

private lemma natDegree_comp_X_pow {r : ℕ} (hr : 0 < r) (Q : R[X]) :
    (Q.comp (X ^ r)).natDegree = Q.natDegree * r := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [← expand_eq_comp_X_pow]
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [expand_eq_comp_X_pow]
      exact natDegree_comp_le.trans (Nat.mul_le_mul_left _ (natDegree_X_pow_le r))
    · rw [coeff_expand_mul hr]
      exact leadingCoeff_ne_zero.mpr hQ

private lemma comp_X_pow_ne_zero_iff {r : ℕ} (hr : 0 < r) (Q : R[X]) :
    Q.comp (X ^ r) ≠ 0 ↔ Q ≠ 0 := by
  rw [← expand_eq_comp_X_pow, not_iff_not]
  exact ⟨fun h ↦ expand_injective hr (by simpa using h), fun h ↦ by simp [h]⟩

private lemma sum_comp_X_pow_coeff_mul {r : ℕ} (hr : 0 < r) (Q : R[X]) (x : ℕ → R) (i₀ : ℕ) :
    ∑ k ∈ Finset.range (Q.natDegree * r + 1), (Q.comp (X ^ r)).coeff k * x (k + i₀) =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * x (j * r + i₀) := by
  rw [← expand_eq_comp_X_pow]
  have hsub : Finset.image (fun j : ℕ ↦ j * r) (Finset.range (Q.natDegree + 1)) ⊆
      Finset.range (Q.natDegree * r + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right r (Nat.lt_succ_iff.mp hj))
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_expand_mul hr]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hr hab
  · intro k hk hnot
    rw [coeff_expand hr]
    split_ifs with hdvd
    · exfalso
      apply hnot
      refine Finset.mem_image.mpr ⟨k / r, Finset.mem_range.mpr ?_, Nat.div_mul_cancel hdvd⟩
      rw [Finset.mem_range] at hk
      rw [Nat.lt_succ_iff, Nat.div_le_iff_le_mul_add_pred hr]
      have hk' : k ≤ Q.natDegree * r := Nat.lt_succ_iff.mp hk
      rcases hdvd with ⟨q, rfl⟩
      have hq : q ≤ Q.natDegree := by
        by_contra hlt
        have h1 : Q.natDegree + 1 ≤ q := Nat.lt_of_not_ge hlt
        have h2 : (Q.natDegree + 1) * r ≤ r * q := by
          rw [mul_comm r q]
          exact Nat.mul_le_mul_right r h1
        have h3 : Q.natDegree * r + r ≤ r * q := by
          rwa [Nat.add_mul, one_mul] at h2
        omega
      calc r * q = q * r := mul_comm r q
        _ ≤ Q.natDegree * r := Nat.mul_le_mul_right r hq
        _ = r * Q.natDegree := mul_comm _ _
        _ ≤ r * Q.natDegree + (r - 1) := Nat.le_add_right _ _
    · simp

/-- Forward strided subsequence annihilation from sparse recurrence annihilation by
`Q.comp (X ^ r)`. -/
theorem annihilatesSeq_subseq_of_comp_X_pow {x : ℕ → R} {N r j₀ : ℕ} (hr : 0 < r)
    {Q : R[X]} (h : (Q.comp (X ^ r)).annihilatesSeq x N) (hj₀ : Q.natDegree * r + j₀ ≤ N) :
    Q.annihilatesSeq (fun j ↦ x (j * r + j₀)) ((N - j₀) / r) := by
  have hQ : Q ≠ 0 := (comp_X_pow_ne_zero_iff hr Q).mp h.1
  have hdeg_le : Q.natDegree ≤ (N - j₀) / r :=
    (Nat.le_div_iff_mul_le hr).mpr (by omega)
  refine ⟨hQ, hdeg_le, fun m hm ↦ ?_⟩
  have hm_mul : m * r + Q.natDegree * r ≤ N - j₀ := by
    rw [← Nat.add_mul]
    exact (Nat.le_div_iff_mul_le hr).mp (by omega)
  have hi₀ : m * r + j₀ ≤ N - (Q.comp (X ^ r)).natDegree := by
    rw [natDegree_comp_X_pow hr]
    omega
  have hsum := h.2.2 (m * r + j₀) hi₀
  rw [natDegree_comp_X_pow hr, sum_comp_X_pow_coeff_mul hr] at hsum
  calc ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * x ((j + m) * r + j₀)
      = ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * x (j * r + (m * r + j₀)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.add_mul, add_assoc]
    _ = 0 := hsum

/-- Equivalence between sparse recurrence annihilation by `Q.comp (X ^ r)` and annihilation of
the strided subsequences `fun j ↦ x (j * r + j₀)` by `Q`. -/
theorem annihilatesSeq_comp_X_pow {x : ℕ → R} {N r : ℕ} (hr : 0 < r) (Q : R[X]) :
    (Q.comp (X ^ r)).annihilatesSeq x N ↔
      ∀ j₀ : ℕ, j₀ < r → j₀ ≤ N - Q.natDegree * r →
        Q.annihilatesSeq (fun j ↦ x (j * r + j₀)) ((N - j₀) / r) := by
  constructor
  · intro h j₀ _ hj₀
    exact annihilatesSeq_subseq_of_comp_X_pow hr h (by
      have hdeg : Q.natDegree * r ≤ N := by
        simpa [natDegree_comp_X_pow hr] using h.2.1
      omega)
  · intro h
    have h0 := h 0 hr (Nat.zero_le _)
    have hQ : Q ≠ 0 := h0.1
    have hdeg_le : Q.natDegree * r ≤ N :=
      (Nat.le_div_iff_mul_le hr).mp (by simpa using h0.2.1)
    refine ⟨(comp_X_pow_ne_zero_iff hr Q).mpr hQ, ?_, fun i₀ hi₀ ↦ ?_⟩
    · rwa [natDegree_comp_X_pow hr]
    · rw [natDegree_comp_X_pow hr] at hi₀ ⊢
      rw [sum_comp_X_pow_coeff_mul hr]
      have hrem : i₀ % r < r := Nat.mod_lt i₀ hr
      have hrem_le : i₀ % r ≤ N - Q.natDegree * r := (Nat.mod_le i₀ r).trans hi₀
      have hsub := h (i₀ % r) hrem hrem_le
      have hm : i₀ / r ≤ (N - i₀ % r) / r - Q.natDegree := by
        rw [Nat.le_sub_iff_add_le ((Nat.le_div_iff_mul_le hr).mpr (by omega)),
          Nat.le_div_iff_mul_le hr, Nat.add_mul]
        have hdiv : i₀ / r * r + i₀ % r = i₀ := by
          rw [mul_comm]
          exact Nat.div_add_mod i₀ r
        omega
      have hsum := hsub.2.2 (i₀ / r) hm
      convert hsum using 2 with j _
      dsimp only
      congr 2
      rw [Nat.add_mul, add_assoc]
      have hdiv : i₀ / r * r + i₀ % r = i₀ := by
        rw [mul_comm]
        exact Nat.div_add_mod i₀ r
      omega

end Basic

section FieldGcd

variable {F : Type*} [Field F] [DecidableEq F]

private lemma gcd_dvd_one_of_dvd_of_dvd {U V G : F[X]} (hG : G ≠ 0)
    (hcop : ∀ D : F[X], D ∣ G * U → D ∣ G * V → D ∣ G) :
    IsUnit (EuclideanDomain.gcd U V) := by
  have hdvdU : EuclideanDomain.gcd U V ∣ U := EuclideanDomain.gcd_dvd_left U V
  have hdvdV : EuclideanDomain.gcd U V ∣ V := EuclideanDomain.gcd_dvd_right U V
  have hdvdG : G * EuclideanDomain.gcd U V ∣ G :=
    hcop (G * EuclideanDomain.gcd U V) (mul_dvd_mul_left G hdvdU) (mul_dvd_mul_left G hdvdV)
  rcases hdvdG with ⟨q, hq⟩
  have h1 : EuclideanDomain.gcd U V * q = 1 := by
    apply mul_left_cancel₀ hG
    calc G * (EuclideanDomain.gcd U V * q) = G * EuclideanDomain.gcd U V * q := by ring
      _ = G := hq.symm
      _ = G * 1 := (mul_one G).symm
  exact isUnit_iff_exists_inv.mpr ⟨q, h1⟩

private lemma isCoprime_of_mul_eq_gcd {P₁ P₂ G U V : F[X]}
    (hG_eq : G = EuclideanDomain.gcd P₁ P₂) (hG_ne : G ≠ 0)
    (hU : P₁ = G * U) (hV : P₂ = G * V) :
    IsCoprime U V := by
  have hunit : IsUnit (EuclideanDomain.gcd U V) := by
    refine gcd_dvd_one_of_dvd_of_dvd hG_ne fun D hDU hDV ↦ ?_
    rw [← hU] at hDU
    rw [← hV] at hDV
    rw [hG_eq]
    exact EuclideanDomain.dvd_gcd hDU hDV
  rcases hunit with ⟨w, hw⟩
  refine ⟨(w⁻¹ : (F[X])ˣ) * EuclideanDomain.gcdA U V,
    (w⁻¹ : (F[X])ˣ) * EuclideanDomain.gcdB U V, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab U V
  calc ((w⁻¹ : (F[X])ˣ) : F[X]) * EuclideanDomain.gcdA U V * U +
        ((w⁻¹ : (F[X])ˣ) : F[X]) * EuclideanDomain.gcdB U V * V
      = ((w⁻¹ : (F[X])ˣ) : F[X]) *
          (U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V) := by ring
    _ = ((w⁻¹ : (F[X])ˣ) : F[X]) * (w : F[X]) := by rw [← hbez, hw]
    _ = 1 := Units.inv_mul w

/-- Konyagin's GCD closure theorem over an arbitrary field `F`: if `P₁, P₂ : F[X]` annihilate
the sequence `x : ℕ → F` up to horizon `N` and `P₁.natDegree + P₂.natDegree ≤ N`, then
`EuclideanDomain.gcd P₁ P₂` also annihilates `x` up to `N`. -/
theorem annihilatesSeq_gcd {x : ℕ → F} {N : ℕ} {P₁ P₂ : F[X]}
    (h₁ : P₁.annihilatesSeq x N) (h₂ : P₂.annihilatesSeq x N)
    (hdeg : P₁.natDegree + P₂.natDegree ≤ N) :
    (EuclideanDomain.gcd P₁ P₂).annihilatesSeq x N := by
  set G : F[X] := EuclideanDomain.gcd P₁ P₂
  have hG_ne : G ≠ 0 := ne_zero_of_dvd_ne_zero h₁.1 (EuclideanDomain.gcd_dvd_left P₁ P₂)
  obtain ⟨U, hU⟩ := EuclideanDomain.gcd_dvd_left P₁ P₂
  obtain ⟨V, hV⟩ := EuclideanDomain.gcd_dvd_right P₁ P₂
  have hU_ne : U ≠ 0 := right_ne_zero_of_mul (hU ▸ h₁.1)
  have hV_ne : V ≠ 0 := right_ne_zero_of_mul (hV ▸ h₂.1)
  have hP₁_deg : P₁.natDegree = G.natDegree + U.natDegree := by
    rw [hU, natDegree_mul hG_ne hU_ne]
  have hP₂_deg : P₂.natDegree = G.natDegree + V.natDegree := by
    rw [hV, natDegree_mul hG_ne hV_ne]
  have hG_deg_le : G.natDegree ≤ N := by omega
  set M : ℕ := N - G.natDegree
  let y : ℕ → F := fun j ↦ seqDot x j G
  have hUy : U.annihilatesSeq y M := by
    refine ⟨hU_ne, by omega, fun j₀ hj₀ ↦ ?_⟩
    rw [← seqDot_eq_sum_range le_rfl]
    calc seqDot y j₀ U
        = ∑ j ∈ Finset.range (U.natDegree + 1), U.coeff j * seqDot x (j + j₀) G := by
          rw [seqDot_eq_sum_range le_rfl]
      _ = seqDot x j₀ (U * G) := (seqDot_mul x j₀ U G).symm
      _ = seqDot x j₀ P₁ := by rw [mul_comm U G, ← hU]
      _ = 0 := by
          rw [seqDot_eq_sum_range le_rfl]
          exact h₁.2.2 j₀ (by omega)
  have hVy : V.annihilatesSeq y M := by
    refine ⟨hV_ne, by omega, fun j₀ hj₀ ↦ ?_⟩
    rw [← seqDot_eq_sum_range le_rfl]
    calc seqDot y j₀ V
        = ∑ j ∈ Finset.range (V.natDegree + 1), V.coeff j * seqDot x (j + j₀) G := by
          rw [seqDot_eq_sum_range le_rfl]
      _ = seqDot x j₀ (V * G) := (seqDot_mul x j₀ V G).symm
      _ = seqDot x j₀ P₂ := by rw [mul_comm V G, ← hV]
      _ = 0 := by
          rw [seqDot_eq_sum_range le_rfl]
          exact h₂.2.2 j₀ (by omega)
  have hcop : IsCoprime U V := isCoprime_of_mul_eq_gcd rfl hG_ne hU hV
  rcases hcop with ⟨A₀, B₀, hbez⟩
  refine ⟨hG_ne, hG_deg_le, fun k hk ↦ ?_⟩
  rw [← seqDot_eq_sum_range le_rfl]
  change y k = 0
  set u := U.natDegree
  set v := V.natDegree
  have huv_le : u + v ≤ M := by omega
  by_cases hu0 : u = 0
  · have hU_deg : U.natDegree = 0 := hu0
    have hU_coeff : U.coeff 0 ≠ 0 := by
      have hlc := leadingCoeff_ne_zero.mpr hU_ne
      rwa [leadingCoeff, hU_deg] at hlc
    have hsum := hUy.2.2 k (by omega)
    rw [hU_deg, zero_add, Finset.range_one, Finset.sum_singleton] at hsum
    simpa using (mul_eq_zero.mp hsum).resolve_left hU_coeff
  by_cases hv0 : v = 0
  · have hV_deg : V.natDegree = 0 := hv0
    have hV_coeff : V.coeff 0 ≠ 0 := by
      have hlc := leadingCoeff_ne_zero.mpr hV_ne
      rwa [leadingCoeff, hV_deg] at hlc
    have hsum := hVy.2.2 k (by omega)
    rw [hV_deg, zero_add, Finset.range_one, Finset.sum_singleton] at hsum
    simpa using (mul_eq_zero.mp hsum).resolve_left hV_coeff
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu0
  have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero hv0
  let m : ℕ := if k < u + v then 0 else k + 1 - (u + v)
  let r : ℕ := k - m
  have hmr_eq : m + r = k := by dsimp [m, r]; split_ifs <;> omega
  have hr_lt : r < u + v := by dsimp [m, r]; split_ifs <;> omega
  have hm_bound : m + u + v - 1 ≤ M := by dsimp [m]; split_ifs <;> omega
  let A : F[X] := (A₀ * X ^ r) % V
  let B : F[X] := B₀ * X ^ r + ((A₀ * X ^ r) / V) * U
  have hAB : A * U + B * V = X ^ r := by
    calc A * U + B * V
        = ((A₀ * X ^ r) % V + V * ((A₀ * X ^ r) / V)) * U + B₀ * X ^ r * V := by
          dsimp [A, B]; ring
      _ = (A₀ * X ^ r) * U + B₀ * X ^ r * V := by
          rw [EuclideanDomain.mod_add_div]
      _ = (A₀ * U + B₀ * V) * X ^ r := by ring
      _ = X ^ r := by rw [hbez, one_mul]
  have hA_deg : A = 0 ∨ A.natDegree < v := by
    by_cases hA0 : A = 0
    · exact Or.inl hA0
    · right
      have hdeg_lt : A.degree < V.degree := EuclideanDomain.mod_lt _ hV_ne
      rw [degree_eq_natDegree hA0, degree_eq_natDegree hV_ne] at hdeg_lt
      exact WithBot.coe_lt_coe.mp hdeg_lt
  have hB_deg : B = 0 ∨ B.natDegree < u := by
    by_cases hB0 : B = 0
    · exact Or.inl hB0
    · right
      have hBV : B * V = X ^ r - A * U := eq_sub_of_add_eq' hAB
      have hBV_ne : B * V ≠ 0 := mul_ne_zero hB0 hV_ne
      have hBV_deg : (B * V).natDegree = B.natDegree + v := natDegree_mul hB0 hV_ne
      have hAU_lt : (A * U).natDegree < u + v := by
        rcases hA_deg with hA0 | hAlt
        · simp [hA0]; omega
        · exact (natDegree_mul_le (p := A) (q := U)).trans_lt (by omega)
      have hXr_lt : (X ^ r : F[X]).natDegree < u + v := by simpa using hr_lt
      have hsub_lt : (X ^ r - A * U).natDegree < u + v :=
        lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hXr_lt hAU_lt)
      rw [← hBV, hBV_deg] at hsub_lt
      omega
  have hAU_zero : seqDot y m (A * U) = 0 := by
    rcases hA_deg with hA0 | hAlt
    · simp [hA0]
    · rw [seqDot_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < v := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hAlt
      rw [seqDot_eq_sum_range le_rfl, hUy.2.2 (i + m) (by omega), mul_zero]
  have hBV_zero : seqDot y m (B * V) = 0 := by
    rcases hB_deg with hB0 | hBlt
    · simp [hB0]
    · rw [seqDot_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < u := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hBlt
      rw [seqDot_eq_sum_range le_rfl, hVy.2.2 (j + m) (by omega), mul_zero]
  calc y k = y (r + m) := by rw [add_comm r m, hmr_eq]
    _ = seqDot y m (X ^ r) := (seqDot_X_pow y m r).symm
    _ = seqDot y m (A * U + B * V) := by rw [hAB]
    _ = seqDot y m (A * U) + seqDot y m (B * V) := map_add _ _ _
    _ = 0 := by rw [hAU_zero, hBV_zero, add_zero]

end FieldGcd

section IntGcd

/-- Integer specialization of Konyagin's GCD closure theorem (`NormalizedGCDMonoid ℤ[X]`):
if `P₁, P₂ : ℤ[X]` annihilate `x : ℕ → ℤ` up to horizon `N` and `P₁.natDegree + P₂.natDegree ≤ N`,
then `gcd P₁ P₂` annihilates `x` up to `N`. -/
theorem Int.annihilatesSeq_gcd {x : ℕ → ℤ} {N : ℕ} {P₁ P₂ : ℤ[X]}
    (h₁ : P₁.annihilatesSeq x N) (h₂ : P₂.annihilatesSeq x N)
    (hdeg : P₁.natDegree + P₂.natDegree ≤ N) :
    (gcd P₁ P₂).annihilatesSeq x N := by
  let φ : ℤ →+* ℚ := _root_.Int.castRingHom ℚ
  have hφ_eq : algebraMap ℤ ℚ = φ := rfl
  have hφ : Function.Injective φ := _root_.Int.cast_injective
  set G : ℤ[X] := gcd P₁ P₂
  let Q₁ : ℚ[X] := P₁.map φ
  let Q₂ : ℚ[X] := P₂.map φ
  let D : ℚ[X] := EuclideanDomain.gcd Q₁ Q₂
  have hQ₁ : Q₁.annihilatesSeq (fun n ↦ (x n : ℚ)) N :=
    (annihilatesSeq_map_iff φ hφ).mpr h₁
  have hQ₂ : Q₂.annihilatesSeq (fun n ↦ (x n : ℚ)) N :=
    (annihilatesSeq_map_iff φ hφ).mpr h₂
  have hdegQ : Q₁.natDegree + Q₂.natDegree ≤ N := by
    simpa [Q₁, Q₂, natDegree_map_eq_of_injective hφ] using hdeg
  have hD : D.annihilatesSeq (fun n ↦ (x n : ℚ)) N :=
    Polynomial.annihilatesSeq_gcd hQ₁ hQ₂ hdegQ
  have hGD_dvd : G.map φ ∣ D :=
    EuclideanDomain.dvd_gcd (Polynomial.map_dvd φ (gcd_dvd_left P₁ P₂))
      (Polynomial.map_dvd φ (gcd_dvd_right P₁ P₂))
  let n₀ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) D
  let d₀ : ℤ[X] := n₀.primPart
  have hd₀_prim : d₀.IsPrimitive := n₀.isPrimitive_primPart
  obtain ⟨b, hb, hbn₀⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) D
  have hbn₀' : n₀.map φ = (b : ℤ) • D := by
    simpa [n₀, hφ_eq] using hbn₀
  have hb_ne : (b : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hn₀_ne : n₀ ≠ 0 := by
    intro h0
    have hD0 : (b : ℤ) • D = 0 := by rw [← hbn₀', h0, Polynomial.map_zero]
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul] at hD0
    have hbQ : C ((b : ℤ) : ℚ) ≠ 0 := C_ne_zero.mpr (_root_.Int.cast_ne_zero.mpr hb_ne)
    exact hD.1 ((mul_eq_zero.mp hD0).resolve_left hbQ)
  have hcon_ne : (n₀.content : ℚ) ≠ 0 :=
    _root_.Int.cast_ne_zero.mpr (content_eq_zero_iff.not.mpr hn₀_ne)
  have hD_assoc_d₀ : Associated (d₀.map φ) D := by
    have heq : C (n₀.content : ℚ) * d₀.map φ = C ((b : ℤ) : ℚ) * D := by
      calc C (n₀.content : ℚ) * d₀.map φ
          = C (φ n₀.content) * d₀.map φ := rfl
        _ = (C n₀.content * d₀).map φ := by rw [Polynomial.map_mul, map_C]
        _ = n₀.map φ := by rw [← n₀.eq_C_content_mul_primPart]
        _ = (b : ℤ) • D := hbn₀'
        _ = C ((b : ℤ) : ℚ) * D := by rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
    have hu1 : IsUnit (C (n₀.content : ℚ)) := isUnit_C.mpr (Ne.isUnit hcon_ne)
    have hu2 : IsUnit (C ((b : ℤ) : ℚ)) :=
      isUnit_C.mpr (Ne.isUnit (_root_.Int.cast_ne_zero.mpr hb_ne))
    have hassoc : Associated (C (n₀.content : ℚ) * d₀.map φ) (C ((b : ℤ) : ℚ) * D) :=
      Associated.of_eq heq
    rw [associated_isUnit_mul_left_iff hu1, associated_isUnit_mul_right_iff hu2] at hassoc
    exact hassoc
  have hd₀_P₁ : d₀ ∣ P₁ :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast d₀ P₁ hd₀_prim).mpr
      (hD_assoc_d₀.dvd.trans (EuclideanDomain.gcd_dvd_left Q₁ Q₂))
  have hd₀_P₂ : d₀ ∣ P₂ :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast d₀ P₂ hd₀_prim).mpr
      (hD_assoc_d₀.dvd.trans (EuclideanDomain.gcd_dvd_right Q₁ Q₂))
  have hDG_dvd : D ∣ G.map φ :=
    hD_assoc_d₀.symm.dvd.trans (Polynomial.map_dvd φ (dvd_gcd hd₀_P₁ hd₀_P₂))
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hDG_dvd hGD_dvd
  have huc : ∃ c : ℚ, c ≠ 0 ∧ (u : ℚ[X]) = C c := by
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    exact ⟨c, hc.1.ne_zero, hc.2.symm⟩
  rcases huc with ⟨c, hc, huC⟩
  have hG_rat : (G.map φ).annihilatesSeq (fun n ↦ (x n : ℚ)) N := by
    rw [← hu, huC, mul_comm]
    exact annihilatesSeq_C_mul hc hD
  exact (annihilatesSeq_map_iff φ hφ).mp hG_rat

end IntGcd

section Witnesses

/-- Concrete integer witness for GCD annihilation of `x n = 2 ^ n` up to `N = 3` with
`P₁ = (X - 2) * (X - 1)` and `P₂ = (X - 2) * (X - 3)`. -/
theorem Int.annihilatesSeq_gcd_two_pow_witness :
    let x : ℕ → ℤ := fun n ↦ (2 : ℤ) ^ n
    let P₁ : ℤ[X] := (X - 2) * (X - 1)
    let P₂ : ℤ[X] := (X - 2) * (X - 3)
    P₁.annihilatesSeq x 3 ∧ P₂.annihilatesSeq x 3 ∧ (gcd P₁ P₂).annihilatesSeq x 3 := by
  intro x P₁ P₂
  have hx2 : (X - C (2 : ℤ)).annihilatesSeq x 3 := by
    have hdeg : (X - C (2 : ℤ)).natDegree = 1 := natDegree_X_sub_C 2
    refine ⟨X_sub_C_ne_zero 2, by omega, fun j₀ hj₀ ↦ ?_⟩
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp [x, pow_add, mul_comm]
  have hP₁ : P₁.annihilatesSeq x 3 := by
    have h1 : (X - C (1 : ℤ)) ≠ 0 := X_sub_C_ne_zero 1
    have hdeg : (X - C (2 : ℤ)).natDegree + (X - C (1 : ℤ)).natDegree ≤ 3 := by
      rw [natDegree_X_sub_C, natDegree_X_sub_C]
      decide
    have hmul := annihilatesSeq_mul_of_natDegree_add_le hx2 h1 hdeg
    simpa [P₁] using hmul
  have hP₂ : P₂.annihilatesSeq x 3 := by
    have h3 : (X - C (3 : ℤ)) ≠ 0 := X_sub_C_ne_zero 3
    have hdeg : (X - C (2 : ℤ)).natDegree + (X - C (3 : ℤ)).natDegree ≤ 3 := by
      rw [natDegree_X_sub_C, natDegree_X_sub_C]
      decide
    have hmul := annihilatesSeq_mul_of_natDegree_add_le hx2 h3 hdeg
    simpa [P₂] using hmul
  have hcop : IsUnit (gcd (X - C (1 : ℤ)) (X - C (3 : ℤ))) := by
    set g := gcd (X - C (1 : ℤ)) (X - C (3 : ℤ))
    have hg1 : g ∣ X - C (1 : ℤ) := gcd_dvd_left _ _
    have hg3 : g ∣ X - C (3 : ℤ) := gcd_dvd_right _ _
    have hg2 : g ∣ C (2 : ℤ) := by
      have : (X - C (3 : ℤ)) - (X - C (1 : ℤ)) = -C (2 : ℤ) := by
        rw [sub_sub_sub_cancel_left, ← C_sub]
        norm_num
      have hd := dvd_sub hg3 hg1
      rw [this] at hd
      exact dvd_neg.mp hd
    have hg_deg : g.natDegree = 0 := by
      have hle := natDegree_le_of_dvd hg2 (C_ne_zero.mpr (by norm_num))
      simpa using hle
    have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg_deg
    have hcoeff1 : g.coeff 0 ∣ 1 := by
      rcases hg1 with ⟨q, hq⟩
      rw [hgC] at hq
      have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hq
      simp only [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, coeff_C_mul] at h1
      exact ⟨q.coeff 1, h1⟩
    rw [hgC]
    exact isUnit_C.mpr (isUnit_of_dvd_one hcoeff1)
  have hassoc : Associated (gcd P₁ P₂) (X - C (2 : ℤ)) := by
    have hmul : Associated (gcd P₁ P₂)
        ((X - C (2 : ℤ)) * gcd (X - C (1 : ℤ)) (X - C (3 : ℤ))) := by
      have hgm := gcd_mul_left (X - C (2 : ℤ)) (X - C (1 : ℤ)) (X - C (3 : ℤ))
      have hnorm : normalize (X - C (2 : ℤ)) * gcd (X - C (1 : ℤ)) (X - C (3 : ℤ)) =
          gcd P₁ P₂ := by
        simp [P₁, P₂]
      rw [← hnorm]
      exact (associated_normalize (X - C (2 : ℤ))).symm.mul_right _
    rcases hcop with ⟨w, hw⟩
    have hu : Associated ((X - C (2 : ℤ)) * gcd (X - C (1 : ℤ)) (X - C (3 : ℤ)))
        (X - C (2 : ℤ)) := ⟨w⁻¹, by rw [← hw, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hmul.trans hu
  rcases hassoc with ⟨u, hu⟩
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rcases hc_unit with ⟨uc, rfl⟩
  have hgcd : (gcd P₁ P₂).annihilatesSeq x 3 := by
    have hgc : gcd P₁ P₂ = C ((uc⁻¹ : ℤˣ) : ℤ) * (X - C (2 : ℤ)) := by
      have hu' : gcd P₁ P₂ * C (uc : ℤ) = X - C (2 : ℤ) := by
        simpa [hc_eq] using hu
      calc gcd P₁ P₂ = gcd P₁ P₂ * (C (uc : ℤ) * C ((uc⁻¹ : ℤˣ) : ℤ)) := by
            rw [← C_mul, Units.mul_inv, C_1, mul_one]
        _ = (gcd P₁ P₂ * C (uc : ℤ)) * C ((uc⁻¹ : ℤˣ) : ℤ) := by ring
        _ = C ((uc⁻¹ : ℤˣ) : ℤ) * (X - C (2 : ℤ)) := by rw [hu', mul_comm]
    rw [hgc]
    exact annihilatesSeq_C_mul (Units.ne_zero uc⁻¹) hx2
  exact ⟨hP₁, hP₂, hgcd⟩

private lemma sharpness_bezout (R : Type*) [CommRing R] :
    -(X + 1 : R[X]) * (X ^ 2 - X - 1) + X * (X ^ 2 - 2) = 1 := by
  ring

private lemma sharpness_annihilates (R : Type*) [CommRing R] [Nontrivial R] :
    let x : ℕ → R := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 2
    let P₁ : R[X] := X ^ 2 - X - 1
    let P₂ : R[X] := X ^ 2 - 2
    P₁.annihilatesSeq x 2 ∧ P₂.annihilatesSeq x 2 ∧ P₁.natDegree = 2 ∧ P₂.natDegree = 2 := by
  intro x P₁ P₂
  have hP₁_coeff2 : P₁.coeff 2 = 1 := by
    simp [P₁, coeff_X, coeff_one]
  have hP₂_coeff2 : P₂.coeff 2 = 1 := by
    simp [P₂]
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : R[X] ↦ p.coeff 2) h0
    rw [hP₁_coeff2, coeff_zero] at hc
    exact one_ne_zero hc
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : R[X] ↦ p.coeff 2) h0
    rw [hP₂_coeff2, coeff_zero] at hc
    exact one_ne_zero hc
  have hP₁_deg : P₁.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans ?_) ?_)
      · exact max_le (natDegree_X_pow_le 2) (natDegree_X_le.trans (by omega))
      · simp
    · rw [hP₁_coeff2]; exact one_ne_zero
  have hP₂_deg : P₂.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le 2) (by simp))
    · rw [hP₂_coeff2]; exact one_ne_zero
  refine ⟨?_, ?_, hP₁_deg, hP₂_deg⟩
  · refine ⟨hP₁_ne, by omega, fun j₀ hj₀ ↦ ?_⟩
    obtain rfl : j₀ = 0 := by omega
    rw [hP₁_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [P₁, x, coeff_X, coeff_one]
    ring
  · refine ⟨hP₂_ne, by omega, fun j₀ hj₀ ↦ ?_⟩
    obtain rfl : j₀ = 0 := by omega
    rw [hP₂_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [P₂, x]

/-- Sharpness witness over `ℤ`: `P₁ = X ^ 2 - X - 1` and `P₂ = X ^ 2 - 2` both annihilate
`![1, 1, 2]` up to `N = 2` with `P₁.natDegree + P₂.natDegree = 4 > 2`, yet `gcd P₁ P₂` does not
annihilate `x` up to `N = 2`. -/
theorem Int.not_annihilatesSeq_gcd_sharpness :
    let x : ℕ → ℤ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 2
    let P₁ : ℤ[X] := X ^ 2 - X - 1
    let P₂ : ℤ[X] := X ^ 2 - 2
    P₁.annihilatesSeq x 2 ∧ P₂.annihilatesSeq x 2 ∧
      2 < P₁.natDegree + P₂.natDegree ∧ ¬ (gcd P₁ P₂).annihilatesSeq x 2 := by
  intro x P₁ P₂
  obtain ⟨hP₁, hP₂, hP₁_deg, hP₂_deg⟩ := sharpness_annihilates ℤ
  have hdeg : 2 < P₁.natDegree + P₂.natDegree := by
    change 2 < (X ^ 2 - X - 1 : ℤ[X]).natDegree + (X ^ 2 - 2 : ℤ[X]).natDegree
    omega
  have hnot : ¬ (gcd P₁ P₂).annihilatesSeq x 2 := by
    intro hg
    have hdvd : gcd P₁ P₂ ∣ 1 := by
      rw [← sharpness_bezout ℤ]
      exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left P₁ P₂) _)
        (dvd_mul_of_dvd_right (gcd_dvd_right P₁ P₂) _)
    have hunit : IsUnit (gcd P₁ P₂) := isUnit_of_dvd_one hdvd
    have hg_deg : (gcd P₁ P₂).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
    have hg0 : (gcd P₁ P₂).coeff 0 ≠ 0 := by
      have hlc : (gcd P₁ P₂).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg.1
      rwa [leadingCoeff, hg_deg] at hlc
    have hsum := hg.2.2 0 (by omega)
    simp only [hg_deg, zero_add, Finset.range_one, Finset.sum_singleton, x, ↓reduceIte,
      mul_one] at hsum
    exact hg0 hsum
  exact ⟨hP₁, hP₂, hdeg, hnot⟩

/-- Sharpness witness over `ℚ`: `P₁ = X ^ 2 - X - 1` and `P₂ = X ^ 2 - 2` both annihilate
`![1, 1, 2]` up to `N = 2` with `P₁.natDegree + P₂.natDegree = 4 > 2`, yet
`EuclideanDomain.gcd P₁ P₂` does not annihilate `x` up to `N = 2`. -/
theorem Rat.not_annihilatesSeq_gcd_sharpness :
    let x : ℕ → ℚ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 2
    let P₁ : ℚ[X] := X ^ 2 - X - 1
    let P₂ : ℚ[X] := X ^ 2 - 2
    P₁.annihilatesSeq x 2 ∧ P₂.annihilatesSeq x 2 ∧
      2 < P₁.natDegree + P₂.natDegree ∧ ¬ (EuclideanDomain.gcd P₁ P₂).annihilatesSeq x 2 := by
  intro x P₁ P₂
  obtain ⟨hP₁, hP₂, hP₁_deg, hP₂_deg⟩ := sharpness_annihilates ℚ
  have hdeg : 2 < P₁.natDegree + P₂.natDegree := by
    change 2 < (X ^ 2 - X - 1 : ℚ[X]).natDegree + (X ^ 2 - 2 : ℚ[X]).natDegree
    omega
  have hnot : ¬ (EuclideanDomain.gcd P₁ P₂).annihilatesSeq x 2 := by
    intro hg
    have hdvd : EuclideanDomain.gcd P₁ P₂ ∣ 1 := by
      rw [← sharpness_bezout ℚ]
      exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left P₁ P₂) _)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right P₁ P₂) _)
    have hunit : IsUnit (EuclideanDomain.gcd P₁ P₂) := isUnit_of_dvd_one hdvd
    have hg_deg : (EuclideanDomain.gcd P₁ P₂).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
    have hg0 : (EuclideanDomain.gcd P₁ P₂).coeff 0 ≠ 0 := by
      have hlc : (EuclideanDomain.gcd P₁ P₂).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg.1
      rwa [leadingCoeff, hg_deg] at hlc
    have hsum := hg.2.2 0 (by omega)
    simp only [hg_deg, zero_add, Finset.range_one, Finset.sum_singleton, x, ↓reduceIte,
      mul_one] at hsum
    exact hg0 hsum
  exact ⟨hP₁, hP₂, hdeg, hnot⟩

end Witnesses

end Polynomial
