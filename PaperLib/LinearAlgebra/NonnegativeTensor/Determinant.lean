module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue
public import PaperLib.RingTheory.MvPolynomial.GenericDeterminant.Basic
public import PaperLib.RingTheory.MvPolynomial.GenericDeterminant.Primitive
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Hypermatrix Determinants, Resultant Uniqueness, and Eigenvalue Characteristic Polynomials

Tensor determinant, Macaulay resultant construction, characteristic polynomial, and eigenvalue
multiset spectrum for order-`m` hypermatrices `Hypermatrix m V ℂ := (Fin m → V) → ℂ`, following
Hu–Huang–Ling–Qi (2013), *On determinants and eigenvalue theory of tensors* (J. Symbolic Comput. 50,
508–531, Definition 2.1, Proposition 2.4, Theorem 3.2), Shao–Shan–Zhang (2013), and Macaulay
resultant degree and irreducibility (Cox–Little–O'Shea 1998, Chapter 3, Theorems 1.3 & 3.1).

1. **Specification, uniqueness, base cases, and sharpness (under standard Lean axioms)**:
   `Hypermatrix.IsHypermatrixDetPoly`, `Hypermatrix.eq_of_isHypermatrixDetPoly` (Nullstellensatz,
   UFD primality, unit normalization), base cases `Hypermatrix.isHypermatrixDetPoly_unique` and
   `Hypermatrix.isHypermatrixDetPoly_two`, and sharpness witnesses
   `Hypermatrix.not_exists_detPoly_order_one`, `Hypermatrix.not_exists_real_detPoly_order_three`,
   and `Hypermatrix.not_isHypermatrixDetPoly_of_isEmpty`.
2. **Macaulay resultant existence (under standard Lean axioms)**:
   `Hypermatrix.exists_hypermatrixDetPoly` (`2 ≤ m`, `[Nonempty V]`, homogeneous of degree
   `Fintype.card V * (m - 1) ^ (Fintype.card V - 1)`), obtained by pulling back the universal
   Macaulay resultant along the surjective linear symmetrization of tail multi-indices.
3. **Canonical determinant, characteristic polynomial, and spectral API**:
   `Hypermatrix.detPoly`, `Hypermatrix.det`, `Hypermatrix.charpoly`, and
   `Hypermatrix.spectrumMultiset` (plus `Hypermatrix.det_eq_matrix_det_two` and
   `Hypermatrix.det_unique_index`), together with homogeneity, reindexing, diagonal, and
   majorization formulas for general `2 ≤ m` (`Hypermatrix.det_smul`, `Hypermatrix.det_reindex`,
   `Hypermatrix.det_permute`, `Hypermatrix.det_diagonalTensor`,
   `Hypermatrix.det_ofMajorizationMatrix`, monicity and degree of `charpoly`, spectrum
   characterization, and `Hypermatrix.charpoly_ofMajorizationMatrix`).

## Main declarations

* `Hypermatrix.IsHypermatrixDetPoly`, `Hypermatrix.eq_of_isHypermatrixDetPoly`,
  `Hypermatrix.isHypermatrixDetPoly_unique`, `Hypermatrix.isHypermatrixDetPoly_two`,
  `Hypermatrix.not_exists_detPoly_order_one`, `Hypermatrix.not_exists_real_detPoly_order_three`,
  `Hypermatrix.not_isHypermatrixDetPoly_of_isEmpty`.
* `Hypermatrix.exists_hypermatrixDetPoly`.
* `Hypermatrix.detPoly`, `Hypermatrix.det`, `Hypermatrix.det_unitTensor`,
  `Hypermatrix.det_eq_zero_iff`, `Hypermatrix.det_smul`, `Hypermatrix.det_eq_matrix_det_two`,
  `Hypermatrix.det_unique_index`, `Hypermatrix.detPoly_reindex`, `Hypermatrix.det_reindex`,
  `Hypermatrix.det_permute`, `Hypermatrix.det_diagonalTensor`,
  `Hypermatrix.det_ofMajorizationMatrix`.
* `Hypermatrix.charpoly`, `Hypermatrix.spectrumMultiset`, `Hypermatrix.charpoly_eval`,
  `Hypermatrix.monic_charpoly`, `Hypermatrix.natDegree_charpoly`, `Hypermatrix.charpoly_ne_zero`,
  `Hypermatrix.mem_spectrumMultiset_iff_isEigenvalue`, `Hypermatrix.charpoly_reindex`,
  `Hypermatrix.charpoly_permute`, `Hypermatrix.spectrumMultiset_reindex`,
  `Hypermatrix.spectrumMultiset_permute`, `Hypermatrix.charpoly_ofMajorizationMatrix`.

## References

* Jiayu Shao, Lihua You, *On some properties of three different types of triangular blocked
  tensors*, arXiv:1604.08442 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hypermatrix

open scoped Matrix

/-! ### Private algebraic and tensor helpers -/

private lemma eq_C_of_isUnit_mvPolynomial {σ R : Type*} [CommRing R] [IsDomain R]
    {u : MvPolynomial σ R} (hu : IsUnit u) : ∃ c : R, u = MvPolynomial.C c := by
  rcases hu with ⟨u, rfl⟩
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹)
  rw [Units.mul_inv, MvPolynomial.totalDegree_one] at hdeg
  exact ⟨(u : MvPolynomial σ R).coeff 0,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_add_eq_zero_right hdeg.symm)⟩

private lemma eq_C_mul_of_associated_mvPolynomial {σ R : Type*} [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} (h : Associated f g) : ∃ c : R, f = MvPolynomial.C c * g := by
  obtain ⟨u, hu⟩ := h.symm; obtain ⟨c, hc⟩ := eq_C_of_isUnit_mvPolynomial u.isUnit
  exact ⟨c, by rw [← hu, hc, mul_comm]⟩

private lemma mem_radical_span_of_eval_eq_zero {σ : Type*} [Finite σ]
    {P Q : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℂ, MvPolynomial.eval x P = 0 → MvPolynomial.eval x Q = 0) :
    ∃ k : ℕ, P ∣ Q ^ k := by
  have hrad : Q ∈ (Ideal.span ({P} : Set (MvPolynomial σ ℂ))).radical := by
    rw [MvPolynomial.mem_radical_iff_forall_eval_eq_zero]
    intro x hx; rw [MvPolynomial.mem_zeroLocus_iff] at hx
    exact h x (by simpa [MvPolynomial.aeval_eq_eval] using hx P (Ideal.subset_span rfl))
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrad
  exact ⟨k, Ideal.mem_span_singleton.mp hk⟩

private lemma exists_pow_mul_dvd_of_dvd_prime_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {q B f : R} (hq : Prime q) (hf0 : f ≠ 0) {a : ℕ} (hdvd : f ∣ q ^ a * B) :
    ∃ (k : ℕ) (g : R), g ≠ 0 ∧ f = q ^ k * g ∧ g ∣ B := by
  induction a generalizing f with
  | zero => exact ⟨0, f, hf0, by simp, by simpa using hdvd⟩
  | succ a ih =>
    by_cases hqf : q ∣ f
    · obtain ⟨f', rfl⟩ := hqf
      rw [pow_succ', mul_assoc] at hdvd
      obtain ⟨k, g, hg0, hfeq, hgB⟩ := ih (right_ne_zero_of_mul hf0)
        ((mul_dvd_mul_iff_left hq.ne_zero).mp hdvd)
      exact ⟨k + 1, g, hg0, by rw [hfeq, pow_succ', mul_assoc], hgB⟩
    · obtain ⟨u, hu⟩ := hdvd
      have hqu : q ∣ u :=
        (hq.dvd_or_dvd ⟨q ^ a * B, by rw [← hu, pow_succ', mul_assoc]⟩).resolve_left hqf
      obtain ⟨u', rfl⟩ := hqu
      refine ih hf0 ⟨u', mul_left_cancel₀ hq.ne_zero ?_⟩
      calc q * (q ^ a * B) = q ^ (a + 1) * B := by rw [pow_succ', mul_assoc]
        _ = f * (q * u') := hu
        _ = q * (f * u') := by ring

private lemma associated_pow_of_dvd_prime_pow {R : Type*} [CommRing R] [IsDomain R]
    {p f : R} (hp : Prime p) (hf0 : f ≠ 0) {a : ℕ} (hdvd : f ∣ p ^ a) :
    ∃ N : ℕ, Associated f (p ^ N) := by
  obtain ⟨k, g, _, rfl, hg1⟩ := exists_pow_mul_dvd_of_dvd_prime_pow_mul (B := (1 : R)) hp hf0
    (by simpa only [mul_one] using hdvd)
  rcases isUnit_of_dvd_one hg1 with ⟨u, rfl⟩; exact ⟨k, ⟨u⁻¹, by simp⟩⟩

private lemma associated_prod_pow_of_dvd_prod_pow {ι R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) {p : ι → R} (hp : ∀ i, Prime (p i)) {f : R} (hf0 : f ≠ 0) {a : ℕ}
    (hdvd : f ∣ ∏ i ∈ s, p i ^ a) : ∃ r : ι → ℕ, Associated f (∏ i ∈ s, p i ^ r i) := by
  classical
  induction s using Finset.induction generalizing f with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    rcases isUnit_of_dvd_one hdvd with ⟨u, rfl⟩; exact ⟨fun _ ↦ 0, ⟨u⁻¹, by simp⟩⟩
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj] at hdvd
    obtain ⟨k, g, hg0, rfl, hg_dvd⟩ := exists_pow_mul_dvd_of_dvd_prime_pow_mul (hp j) hf0 hdvd
    obtain ⟨r, hr⟩ := ih hg0 hg_dvd
    let r' : ι → ℕ := fun i ↦ if i = j then k else r i
    refine ⟨r', ?_⟩
    have hprod : (∏ i ∈ insert j s, p i ^ r' i) = p j ^ k * ∏ i ∈ s, p i ^ r i := by
      rw [Finset.prod_insert hj]; simp only [r', ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun i his ↦ by simp [show i ≠ j from fun h ↦ hj (h ▸ his)]
    rw [hprod]; exact Associated.mul_left (p j ^ k) hr

private lemma eval_smul_of_isHomogeneous {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {d : ℕ} (hP : P.IsHomogeneous d) (c : R) (A : σ → R) :
    MvPolynomial.eval (c • A) P = c ^ d * MvPolynomial.eval A P := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff]
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : d = ∑ i ∈ s.support, s i := hP.degree_eq_sum_deg_support hs
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdeg]; ring

private lemma ofMajorizationMatrix_diagonal {m : ℕ} {V R : Type*} [DecidableEq V] [CommSemiring R]
    (hm : 2 ≤ m) (d : V → R) :
    ofMajorizationMatrix m (Matrix.diagonal d) = diagonalTensor m d := by
  classical
  funext idx
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  simp only [ofMajorizationMatrix_apply, diagonalTensor_apply_of_pos h0, h0, h1, ↓reduceDIte,
    Matrix.diagonal_apply]
  by_cases hall : ∀ j : Fin m, idx j = idx ⟨0, h0⟩
  · have htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k :=
      fun j k _ _ ↦ (hall j).trans (hall k).symm
    have h01 : idx ⟨0, h0⟩ = idx ⟨1, h1⟩ := (hall ⟨1, h1⟩).symm
    split_ifs; rfl
  · split_ifs with htail h01
    · exfalso; apply hall; intro j
      by_cases hj : (j : ℕ) = 0
      · exact congrArg idx (Fin.ext hj)
      · exact (htail j ⟨1, h1⟩ hj (by simp)).trans h01.symm
    · rfl
    · rfl

private lemma ofMajorizationMatrix_one {m : ℕ} {V R : Type*} [DecidableEq V] [CommSemiring R]
    (hm : 2 ≤ m) :
    (ofMajorizationMatrix m (1 : Matrix V V R) : Hypermatrix m V R) = unitTensor m V := by
  simpa [unitTensor_def, Matrix.diagonal_one] using
    ofMajorizationMatrix_diagonal (R := R) hm (fun _ ↦ 1)

private lemma ofMajorizationMatrix_smul {m : ℕ} {V R : Type*} [CommRing R] (c : R)
    (M : Matrix V V R) : ofMajorizationMatrix m (c • M) = c • ofMajorizationMatrix m M := by
  classical funext idx; simp only [ofMajorizationMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply]; split_ifs <;> simp

private lemma ofMajorizationMatrix_sub {m : ℕ} {V R : Type*} [CommRing R] (M N : Matrix V V R) :
    ofMajorizationMatrix m (M - N) = ofMajorizationMatrix m M - ofMajorizationMatrix m N := by
  classical funext idx; simp only [ofMajorizationMatrix_apply, Pi.sub_apply,
    Matrix.sub_apply]; split_ifs <;> simp

private lemma unitTensor_reindex {m : ℕ} {V W R : Type*} [DecidableEq V] [DecidableEq W]
    [Zero R] [One R] (e : W ≃ V) :
    (fun idx : Fin m → V ↦ (unitTensor m W : Hypermatrix m W R) (e.symm ∘ idx)) =
      unitTensor m V := by
  funext idx; by_cases hm : 0 < m <;> simp [unitTensor_apply, hm]

private lemma contract_reindex {m : ℕ} {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R]
    (e : W ≃ V) (B : Hypermatrix m W R) (y : W → R) :
    contract (fun idx : Fin m → V ↦ B (e.symm ∘ idx)) (y ∘ e.symm) = (contract B y) ∘ e.symm := by
  cases m with
  | zero => funext i; simp
  | succ k =>
    funext i; simp only [contract_apply_succ, Function.comp_apply]
    let eqv : (Fin k → W) ≃ (Fin k → V) := Equiv.arrowCongr (Equiv.refl (Fin k)) e
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcomp : e.symm ∘ Fin.cons i (eqv t) = Fin.cons (e.symm i) t :=
      funext fun l ↦ Fin.cases rfl (fun j ↦ by simp [eqv]) l
    have hprod : ∏ j : Fin k, y (e.symm (eqv t j)) = ∏ j : Fin k, y (t j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [eqv]
    rw [hcomp, hprod]

private lemma coeff_mul_add_eq_of_natDegree_le {R : Type*} [Semiring R] {p q : Polynomial R}
    {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    have hsum := Finset.mem_antidiagonal.mp hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : b < x.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal (n := a + b) |>.mpr rfl) h

private lemma natDegree_linear_le (a b : ℂ) :
    (Polynomial.X * Polynomial.C a - Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_mul_le).trans (by simp))
    (by simp))

private lemma natDegree_linear_pow_prod_le {ι : Type*} (s : Finset ι) (k : ι → ℕ) (u v : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X * Polynomial.C (u i) - Polynomial.C (v i)) ^ k i).natDegree ≤
      ∑ i ∈ s, k i := by
  classical
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Polynomial.natDegree_pow_le.trans
    (by simpa using Nat.mul_le_mul_left (k i) (natDegree_linear_le (u i) (v i)))

private lemma coeff_linear_pow_prod {ι : Type*} (s : Finset ι) (k : ι → ℕ) (u v : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.X * Polynomial.C (u i) - Polynomial.C (v i)) ^ k i).coeff
        (∑ i ∈ s, k i) = ∏ i ∈ s, u i ^ k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hdeg1 :
        ((Polynomial.X * Polynomial.C (u a) - Polynomial.C (v a)) ^ k a).natDegree ≤ k a :=
      Polynomial.natDegree_pow_le.trans
        (by simpa using Nat.mul_le_mul_left (k a) (natDegree_linear_le (u a) (v a)))
    rw [coeff_mul_add_eq_of_natDegree_le hdeg1 (natDegree_linear_pow_prod_le s k u v), ih]
    congr 1
    induction k a with
    | zero => simp
    | succ n ihn =>
      have hpow : ((Polynomial.X * Polynomial.C (u a) - Polynomial.C (v a)) ^ n).natDegree ≤ n :=
        Polynomial.natDegree_pow_le.trans
          (by simpa using Nat.mul_le_mul_left n (natDegree_linear_le (u a) (v a)))
      rw [pow_succ, coeff_mul_add_eq_of_natDegree_le hpow (natDegree_linear_le (u a) (v a)), ihn]
      simp [pow_succ]

private lemma pow_two_cast_cancel {n a b : ℕ} (hn : 0 < n)
    (h : (2 : ℂ) ^ (n * a) = (2 : ℂ) ^ (n * b)) : a = b := by
  have hnat : ((2 ^ (n * a) : ℕ) : ℂ) = ((2 ^ (n * b) : ℕ) : ℂ) := by simpa using h
  exact Nat.mul_left_cancel hn (Nat.pow_right_injective (by decide : 1 < 2)
    (Nat.cast_injective hnat))

/-! ### Section 1: Specification predicate, uniqueness, base cases, and sharpness -/

section Specification

/-- Specification predicate for the Hu–Huang–Ling–Qi hypermatrix determinant polynomial of order `m`
over `V`: `P ∈ ℂ[A_{i₁…iₘ}]` vanishes at `A` iff `contract A x = 0` has a nonzero complex solution,
normalizes to `1` on `unitTensor m V`, and is irreducible. -/
def IsHypermatrixDetPoly (m : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (P : MvPolynomial (Fin m → V) ℂ) : Prop :=
  (∀ A : Hypermatrix m V ℂ, MvPolynomial.eval A P = 0 ↔ ∃ x : V → ℂ, x ≠ 0 ∧ contract A x = 0) ∧
    MvPolynomial.eval (unitTensor m V) P = 1 ∧ Irreducible P

/-- Definitional unfolding of `Hypermatrix.IsHypermatrixDetPoly`. -/
theorem isHypermatrixDetPoly_def (m : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (P : MvPolynomial (Fin m → V) ℂ) :
    IsHypermatrixDetPoly m V P =
      ((∀ A : Hypermatrix m V ℂ,
        MvPolynomial.eval A P = 0 ↔ ∃ x : V → ℂ, x ≠ 0 ∧ contract A x = 0) ∧
        MvPolynomial.eval (unitTensor m V) P = 1 ∧ Irreducible P) := rfl

/-- Logical characterization of `Hypermatrix.IsHypermatrixDetPoly`. -/
@[simp, grind =]
theorem isHypermatrixDetPoly_iff (m : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (P : MvPolynomial (Fin m → V) ℂ) :
    IsHypermatrixDetPoly m V P ↔
      (∀ A : Hypermatrix m V ℂ,
        MvPolynomial.eval A P = 0 ↔ ∃ x : V → ℂ, x ≠ 0 ∧ contract A x = 0) ∧
        MvPolynomial.eval (unitTensor m V) P = 1 ∧ Irreducible P := Iff.rfl

/-- **Uniqueness of the hypermatrix determinant polynomial** (under standard Lean axioms): any
two polynomials satisfying `IsHypermatrixDetPoly m V` are equal, proved via Hilbert's
Nullstellensatz, UFD primality, and unit normalization on `unitTensor m V`. -/
theorem eq_of_isHypermatrixDetPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ P₂ : MvPolynomial (Fin m → V) ℂ}
    (h₁ : IsHypermatrixDetPoly m V P₁) (h₂ : IsHypermatrixDetPoly m V P₂) : P₁ = P₂ := by
  have hzero : ∀ A : (Fin m → V) → ℂ, MvPolynomial.eval A P₁ = 0 ↔ MvPolynomial.eval A P₂ = 0 :=
    fun A ↦ (h₁.1 A).trans (h₂.1 A).symm
  obtain ⟨k₁, hk₁⟩ := mem_radical_span_of_eval_eq_zero fun A hA ↦ (hzero A).mp hA
  obtain ⟨k₂, hk₂⟩ := mem_radical_span_of_eval_eq_zero fun A hA ↦ (hzero A).mpr hA
  have hp₁ : Prime P₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp h₁.2.2
  have hp₂ : Prime P₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp h₂.2.2
  obtain ⟨c, hc⟩ := eq_C_mul_of_associated_mvPolynomial
    (dvd_dvd_iff_associated.mp ⟨hp₁.dvd_of_dvd_pow hk₁, hp₂.dvd_of_dvd_pow hk₂⟩).symm
  have heval := congrArg (MvPolynomial.eval (unitTensor m V)) hc
  rw [map_mul, MvPolynomial.eval_C, h₁.2.1, h₂.2.1, mul_one] at heval
  rw [hc, ← heval, map_one, one_mul]

/-- **Singleton index base case** (under standard Lean axioms): when `[Unique V]` and `2 ≤ m`,
the coordinate variable `MvPolynomial.X (fun _ ↦ default)` satisfies `IsHypermatrixDetPoly m V`
and is homogeneous of degree `1 = Fintype.card V * (m - 1) ^ (Fintype.card V - 1)`. -/
theorem isHypermatrixDetPoly_unique {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (hm : 2 ≤ m) :
    IsHypermatrixDetPoly m V (MvPolynomial.X (fun _ : Fin m ↦ (default : V))) ∧
      (MvPolynomial.X (fun _ : Fin m ↦ (default : V)) :
        MvPolynomial (Fin m → V) ℂ).IsHomogeneous
        (Fintype.card V * (m - 1) ^ (Fintype.card V - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨⟨fun A ↦ ?_, ?_, (MvPolynomial.prime_X).irreducible⟩, ?_⟩
  · rw [MvPolynomial.eval_X]; constructor
    · intro hA0
      refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 default), funext fun i ↦ ?_⟩
      rw [Subsingleton.elim i default, contract_apply_succ]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [Subsingleton.elim (Fin.cons (default : V) t : Fin (k + 2) → V) (fun _ ↦ default),
          hA0, zero_mul]
    · rintro ⟨x, hx, hcon⟩
      have hxdef : x default ≠ 0 := fun h0 ↦
        hx (funext fun i ↦ by rw [Subsingleton.elim i default, h0]; rfl)
      have h0 := congrFun hcon default
      rw [contract_apply_succ, Finset.sum_eq_single (fun _ ↦ default)] at h0
      · rw [Subsingleton.elim (Fin.cons (default : V) (fun _ : Fin (k + 1) ↦ default) :
            Fin (k + 2) → V) (fun _ ↦ default),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h0
        exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero (k + 1) hxdef)
      · exact fun t _ ht ↦ absurd (Subsingleton.elim t _) ht
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [MvPolynomial.eval_X, unitTensor_apply_of_pos (by omega)]; simp
  · simp only [Fintype.card_unique, Nat.sub_self, pow_zero, mul_one]
    exact MvPolynomial.isHomogeneous_X ℂ _

/-- **Order-2 base case** (under standard Lean axioms): for any nonempty finite index type `V`,
renaming the generic `V × V` matrix determinant along `(i, j) ↦ ![i, j]` satisfies
`IsHypermatrixDetPoly 2 V` and is homogeneous of degree `Fintype.card V`. -/
theorem isHypermatrixDetPoly_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    IsHypermatrixDetPoly 2 V
      (MvPolynomial.rename (fun p : V × V ↦ ![p.1, p.2]) (Matrix.mvPolynomialX V V ℂ).det) ∧
      (MvPolynomial.rename (fun p : V × V ↦ ![p.1, p.2])
        (Matrix.mvPolynomialX V V ℂ).det).IsHomogeneous
        (Fintype.card V * (2 - 1) ^ (Fintype.card V - 1)) := by
  let ι : V × V → Fin 2 → V := fun p ↦ ![p.1, p.2]
  have hι : Function.Injective ι := fun p q h ↦ Prod.ext (congrFun h 0) (congrFun h 1)
  have heval (A : Hypermatrix 2 V ℂ) :
      MvPolynomial.eval A (MvPolynomial.rename ι (Matrix.mvPolynomialX V V ℂ).det) =
        (majorizationMatrix A).det := by
    rw [MvPolynomial.eval_rename, Matrix.eval_det_mvPolynomialX]
    congr 1; ext i j; simp only [Matrix.of_apply, Function.comp_apply, majorizationMatrix_apply, ι]
    congr 1; funext k; fin_cases k <;> rfl
  refine ⟨⟨fun A ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [heval, ← Matrix.exists_mulVec_eq_zero_iff]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
      rw [← ofMatrix_majorizationMatrix A, contract_ofMatrix, majorizationMatrix_ofMatrix]
  · rw [heval, majorizationMatrix_unitTensor (by decide), Matrix.det_one]
  · exact PaperLib.MvPolynomial.irreducible_rename_of_injective ι hι
      (PaperLib.Matrix.irreducible_det_mvPolynomialX (m := V) (R := ℂ))
  · simp only [Nat.reduceSub, one_pow, mul_one]
    refine MvPolynomial.IsHomogeneous.rename_isHomogeneous ?_; rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C (σ := V × V) (R := ℂ))]
    refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : V ↦ Matrix.mvPolynomialX V V ℂ (σ i) i) (fun _ ↦ 1)
      fun i _ ↦ MvPolynomial.isHomogeneous_X ℂ (σ i, i)

/-- **Sharpness of `2 ≤ m`** (under standard Lean axioms): at order `m = 1` over `Fin 2`, no
multivariate polynomial captures `∃ x ≠ 0, contract A x = 0` as its zero locus. -/
theorem not_exists_detPoly_order_one :
    ¬ ∃ P : MvPolynomial (Fin 1 → Fin 2) ℂ,
      ∀ A : Hypermatrix 1 (Fin 2) ℂ,
        MvPolynomial.eval A P = 0 ↔ ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ contract A x = 0 := by
  rintro ⟨P, hP⟩
  have hzero_iff (A : Hypermatrix 1 (Fin 2) ℂ) : MvPolynomial.eval A P = 0 ↔ A = 0 := by
    rw [hP A]
    have hcon (x : Fin 2 → ℂ) : contract A x = fun i ↦ A (fun _ ↦ i) := by
      funext i; rw [contract_apply_succ, Finset.sum_eq_single Fin.elim0]
      · simp only [Fin.prod_univ_zero, mul_one]; congr 1; funext k; fin_cases k; rfl
      · exact fun t _ ht ↦ absurd (Subsingleton.elim t Fin.elim0) ht
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    constructor
    · rintro ⟨x, _, hx⟩; funext idx
      rw [show idx = fun _ ↦ idx 0 from funext fun k ↦ by fin_cases k; rfl]
      exact congrFun (hcon x ▸ hx) (idx 0)
    · intro hA; exact ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), by rw [hcon, hA]; rfl⟩
  have hP0 : P ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun ((hzero_iff (fun _ ↦ 1)).mp (by simp [h0])) (fun _ ↦ 0))
  obtain ⟨k₀, hk₀⟩ := mem_radical_span_of_eval_eq_zero fun A hA ↦ by
    rw [MvPolynomial.eval_X, (hzero_iff A).mp hA]; rfl
  obtain ⟨k₁, hk₁⟩ := mem_radical_span_of_eval_eq_zero fun A hA ↦ by
    rw [MvPolynomial.eval_X, (hzero_iff A).mp hA]; rfl
  by_cases hu : IsUnit P
  · have hu0 := hu.map (MvPolynomial.eval (0 : Hypermatrix 1 (Fin 2) ℂ))
    rw [(hzero_iff 0).mpr rfl] at hu0; exact not_isUnit_zero hu0
  · obtain ⟨q, hq_irr, hqP⟩ := WfDvdMonoid.exists_irreducible_factor hu hP0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have h01 : MvPolynomial.X (fun _ : Fin 1 ↦ (0 : Fin 2)) ∣
        (MvPolynomial.X (fun _ : Fin 1 ↦ (1 : Fin 2)) : MvPolynomial (Fin 1 → Fin 2) ℂ) :=
      (hq_irr.dvd_symm (MvPolynomial.prime_X).irreducible
        (hq_prime.dvd_of_dvd_pow (hqP.trans hk₀))).trans
        (hq_prime.dvd_of_dvd_pow (hqP.trans hk₁))
    have heval := map_dvd
      (MvPolynomial.eval (fun idx : Fin 1 → Fin 2 ↦ if idx 0 = 0 then (0 : ℂ) else 1)) h01
    simp only [MvPolynomial.eval_X, ↓reduceIte, one_ne_zero, zero_dvd_iff] at heval

/-- **Sharpness of `ℂ` over `ℝ`** (under standard Lean axioms): over `ℝ` at order `3` on
`Fin 2`, no polynomial captures `∃ x ≠ 0, contract A x = 0` as its zero locus. -/
theorem not_exists_real_detPoly_order_three :
    ¬ ∃ P : MvPolynomial (Fin 3 → Fin 2) ℝ,
      ∀ A : Hypermatrix 3 (Fin 2) ℝ,
        MvPolynomial.eval A P = 0 ↔ ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ contract A x = 0 := by
  classical
  rintro ⟨P, hP⟩
  let A_of (t : ℝ) : Hypermatrix 3 (Fin 2) ℝ :=
    fun idx ↦ if idx = ![0, 0, 0] then t else if idx = ![0, 1, 1] then 1 else 0
  have hcon (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
      contract (A_of t) x i = if i = 0 then t * x 0 ^ 2 + x 1 ^ 2 else 0 := by
    fin_cases i
    · change (A_of t).contract x 0 = t * x 0 ^ 2 + x 1 ^ 2; rw [contract_apply_succ]
      have hne01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun h ↦ zero_ne_one (congrFun h 0)
      have hrest : ∑ m ∈ (Finset.univ.erase (![0, 0] : Fin 2 → Fin 2)).erase ![1, 1],
          A_of t (Fin.cons 0 m) * ∏ j : Fin 2, x (m j) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hm
          have h0 : Fin.cons (0 : Fin 2) m ≠ ![0, 0, 0] := fun h ↦
            hm.2.1 (funext fun k ↦ by fin_cases k <;> [exact congrFun h 1; exact congrFun h 2])
          have h1 : Fin.cons (0 : Fin 2) m ≠ ![0, 1, 1] := fun h ↦
            hm.1 (funext fun k ↦ by fin_cases k <;> [exact congrFun h 1; exact congrFun h 2])
          simp [A_of, h0, h1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (![0, 0] : Fin 2 → Fin 2)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩),
        hrest, add_zero,
        show (Fin.cons (0 : Fin 2) ![0, 0] : Fin 3 → Fin 2) = ![0, 0, 0] from
          funext fun k ↦ by fin_cases k <;> rfl,
        show (Fin.cons (0 : Fin 2) ![1, 1] : Fin 3 → Fin 2) = ![0, 1, 1] from
          funext fun k ↦ by fin_cases k <;> rfl, Fin.prod_univ_two, Fin.prod_univ_two]
      have hne : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 1] := fun h ↦ zero_ne_one (congrFun h 1)
      simp [A_of, hne.symm]; ring
    · change (A_of t).contract x 1 = 0; rw [contract_apply_succ]
      exact Finset.sum_eq_zero fun m _ ↦ by
        have h01 : ∀ v : Fin 3 → Fin 2, v 0 = 0 → Fin.cons (1 : Fin 2) m ≠ v :=
          fun v hv h ↦ one_ne_zero (hv ▸ congrFun h 0)
        simp [A_of, h01 ![0, 0, 0] rfl, h01 ![0, 1, 1] rfl]
  let g : (Fin 3 → Fin 2) → Polynomial ℝ :=
    fun idx ↦ if idx = ![0, 0, 0] then Polynomial.X else if idx = ![0, 1, 1] then 1 else 0
  let f : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C g P
  have heval_f (t : ℝ) : f.eval t = MvPolynomial.eval (A_of t) P := by
    rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
    have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext x; simp
    have h2 : (fun idx ↦ (Polynomial.evalRingHom t) (g idx)) = A_of t := by
      funext idx; dsimp only [g, A_of]; split_ifs <;> simp
    rw [h1, h2]; rfl
  have hf1 : f.eval 1 ≠ 0 := by
    rw [heval_f 1, ne_eq, hP (A_of 1)]; rintro ⟨x, hx, hcx⟩
    have h0 := congrFun hcx 0; rw [hcon] at h0; simp only [↓reduceIte, one_mul, Pi.zero_apply] at h0
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  have hf_ne : f ≠ 0 := fun h0 ↦ hf1 (by simp [h0])
  have hroot (n : ℕ) : -(n : ℝ) ∈ f.roots := by
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot, heval_f, hP]
    refine ⟨![1, Real.sqrt (n : ℝ)], fun h0 ↦ one_ne_zero (congrFun h0 0), funext fun i ↦ ?_⟩
    rw [hcon]; fin_cases i <;> simp [Real.sq_sqrt (Nat.cast_nonneg n)]
  let img := (Finset.univ : Finset (Fin (f.roots.card + 1))).image fun n ↦ -(n.val : ℝ)
  have hsub : img ⊆ f.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩; exact Multiset.mem_toFinset.mpr (hroot n.val)
  have hle : f.roots.card + 1 ≤ f.roots.card := by
    calc f.roots.card + 1 = img.card := by
          simp [img, Finset.card_image_of_injective _ fun a b h ↦
            Fin.ext (Nat.cast_injective (neg_inj.mp h))]
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
  omega

/-- **Sharpness of `[Nonempty V]`** (under standard Lean axioms): no polynomial satisfies
`IsHypermatrixDetPoly m V` when `V` is empty. -/
theorem not_isHypermatrixDetPoly_of_isEmpty {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [IsEmpty V] : ¬ ∃ P : MvPolynomial (Fin m → V) ℂ, IsHypermatrixDetPoly m V P := by
  rintro ⟨P, hP⟩
  obtain ⟨k, hk⟩ := mem_radical_span_of_eval_eq_zero (Q := (1 : MvPolynomial (Fin m → V) ℂ))
    fun A hA ↦ by obtain ⟨x, hx, _⟩ := (hP.1 A).mp hA; exact False.elim (hx (Subsingleton.elim x 0))
  rw [one_pow] at hk; exact hP.2.2.not_isUnit (isUnit_of_dvd_one hk)

end Specification

/-! ### Section 2: Hu–Huang–Ling–Qi / Macaulay resultant determinant existence -/

section Existence

private noncomputable def symmPullback {W U : Type*} [Fintype W] (π : W → U) :
    MvPolynomial U ℂ →ₐ[ℂ] MvPolynomial W ℂ := by
  classical
  exact MvPolynomial.aeval fun u ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ π w = u), MvPolynomial.X w

private lemma isHomogeneous_symmPullback {W U : Type*} [Fintype W] (π : W → U)
    {Q : MvPolynomial U ℂ} {D : ℕ} (hQ : Q.IsHomogeneous D) :
    (symmPullback π Q).IsHomogeneous D := by
  classical
  rw [symmPullback, Q.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : (∑ u ∈ s.support, s u) = D := (hQ.degree_eq_sum_deg_support hs).symm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hg (u : U) :
      (∑ w ∈ Finset.univ.filter (fun w ↦ π w = u),
        (MvPolynomial.X w : MvPolynomial W ℂ)).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ ↦ MvPolynomial.isHomogeneous_X ℂ w
  have hp := MvPolynomial.IsHomogeneous.prod s.support
    (fun u ↦ (∑ w ∈ Finset.univ.filter (fun w ↦ π w = u),
      (MvPolynomial.X w : MvPolynomial W ℂ)) ^ s u)
    (fun u ↦ 1 * s u) fun u _ ↦ (hg u).pow (s u)
  simp only [one_mul, hs_deg] at hp
  exact hp.C_mul _

private lemma irreducible_symmPullback {W U : Type*} [Fintype W]
    {π : W → U} (hπ : Function.Surjective π) {Q : MvPolynomial U ℂ} (hQ : Irreducible Q) :
    Irreducible (symmPullback π Q) := by
  classical
  let s : U → W := fun u ↦ (hπ u).choose
  have hs : ∀ u : U, π (s u) = u := fun u ↦ (hπ u).choose_spec
  have hs_inj : Function.Injective s := fun u₁ u₂ h ↦ by rw [← hs u₁, ← hs u₂, h]
  let fwd : W → MvPolynomial W ℂ := fun w ↦
    if w = s (π w) then ∑ w' ∈ Finset.univ.filter (fun w' ↦ π w' = π w), MvPolynomial.X w'
    else MvPolynomial.X w
  let bwd : W → MvPolynomial W ℂ := fun w ↦
    if w = s (π w) then
      MvPolynomial.X w -
        ∑ w' ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w, MvPolynomial.X w'
    else MvPolynomial.X w
  have hbwd_erase (w w' : W)
      (hw' : w' ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w) (hw : w = s (π w)) :
      bwd w' = MvPolynomial.X w' := by
    rcases Finset.mem_erase.mp hw' with ⟨hne, hfilt⟩
    have hπeq : π w' = π w := (Finset.mem_filter.mp hfilt).2
    have hns : w' ≠ s (π w') := by rw [hπeq, ← hw]; exact hne
    simp [bwd, hns]
  have hfwd_erase (w w' : W)
      (hw' : w' ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w) (hw : w = s (π w)) :
      fwd w' = MvPolynomial.X w' := by
    rcases Finset.mem_erase.mp hw' with ⟨hne, hfilt⟩
    have hπeq : π w' = π w := (Finset.mem_filter.mp hfilt).2
    have hns : w' ≠ s (π w') := by rw [hπeq, ← hw]; exact hne
    simp [fwd, hns]
  have hcomp₁ : (MvPolynomial.aeval bwd).comp (MvPolynomial.aeval fwd) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro w
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
    by_cases hw : w = s (π w)
    · have hmem : w ∈ Finset.univ.filter (fun w' ↦ π w' = π w) := by simp
      dsimp only [fwd]
      rw [ite_eq_left hw, ← Finset.add_sum_erase _ _ hmem, map_add, map_sum, MvPolynomial.aeval_X]
      dsimp only [bwd]; rw [ite_eq_left hw]
      have hsum : ∑ x ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w,
          (MvPolynomial.aeval bwd) (MvPolynomial.X x : MvPolynomial W ℂ) =
          ∑ x ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w, MvPolynomial.X x :=
        Finset.sum_congr rfl fun w' hw' ↦ by rw [MvPolynomial.aeval_X, hbwd_erase w w' hw' hw]
      rw [hsum, sub_add_cancel]
    · simp [fwd, bwd, hw]
  have hcomp₂ : (MvPolynomial.aeval fwd).comp (MvPolynomial.aeval bwd) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro w
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
    by_cases hw : w = s (π w)
    · have hmem : w ∈ Finset.univ.filter (fun w' ↦ π w' = π w) := by simp
      dsimp only [bwd]; rw [ite_eq_left hw, map_sub, map_sum, MvPolynomial.aeval_X]
      dsimp only [fwd]; rw [ite_eq_left hw, ← Finset.add_sum_erase _ _ hmem]
      have hsum : ∑ x ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w,
          (MvPolynomial.aeval fwd) (MvPolynomial.X x : MvPolynomial W ℂ) =
          ∑ x ∈ (Finset.univ.filter (fun w' ↦ π w' = π w)).erase w, MvPolynomial.X x :=
        Finset.sum_congr rfl fun w' hw' ↦ by rw [MvPolynomial.aeval_X, hfwd_erase w w' hw' hw]
      rw [hsum, add_sub_cancel_right]
    · simp [fwd, bwd, hw]
  let Φ : MvPolynomial W ℂ ≃* MvPolynomial W ℂ :=
    { toFun := MvPolynomial.aeval fwd
      invFun := MvPolynomial.aeval bwd
      left_inv := fun p ↦ AlgHom.congr_fun hcomp₁ p
      right_inv := fun p ↦ AlgHom.congr_fun hcomp₂ p
      map_mul' := map_mul _ }
  have hpull : symmPullback π Q = Φ (MvPolynomial.rename s Q) := by
    change symmPullback π Q = ((MvPolynomial.aeval fwd).comp (MvPolynomial.rename s)) Q
    congr 1; apply MvPolynomial.algHom_ext; intro u
    rw [symmPullback]
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, fwd, hs u,
      ↓reduceIte]
  rw [hpull]
  exact (MulEquiv.irreducible_iff Φ).mpr
    (PaperLib.MvPolynomial.irreducible_rename_of_injective s hs_inj hQ)

private lemma isHomogeneous_map_univResultant_const {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (MvPolynomial.map (Int.castRingHom ℂ)
      (PaperLib.MvPolynomial.univResultant hn (d := fun _ : Fin n ↦ r) (fun _ ↦ hr))).IsHomogeneous
      (n * r ^ (n - 1)) := by
  have hZ : (PaperLib.MvPolynomial.univResultant hn (d := fun _ : Fin n ↦ r)
      (fun _ ↦ hr)).IsHomogeneous (n * r ^ (n - 1)) := fun s hs ↦ by
    have hrow (i : Fin n) :
        (∑ v ∈ s.support, s v * PaperLib.MvPolynomial.resultantRowWeight i v) = r ^ (n - 1) := by
      have hw := PaperLib.MvPolynomial.isWeightedHomogeneous_row_univResultant hn
        (d := fun _ : Fin n ↦ r) (fun _ ↦ hr) i hs
      have hprod : (∏ _ ∈ (Finset.univ : Finset (Fin n)).erase i, r) = r ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      rw [← hprod]
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    have hsum_i := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun i _ ↦ hrow i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_comm] at hsum_i
    have hunit (v : PaperLib.MvPolynomial.ResultantVar n (fun _ ↦ r)) :
        (∑ i : Fin n, s v * PaperLib.MvPolynomial.resultantRowWeight i v) = s v := by
      rw [← Finset.mul_sum]
      have h1 : (∑ i : Fin n, PaperLib.MvPolynomial.resultantRowWeight i v) = 1 := by
        simp [PaperLib.MvPolynomial.resultantRowWeight_def]
      rw [h1, mul_one]
    have hlhs : (∑ v ∈ s.support, s v) = n * r ^ (n - 1) := by
      rwa [Finset.sum_congr rfl fun v _ ↦ hunit v] at hsum_i
    simpa [Finsupp.weight_apply, Finsupp.sum] using hlhs
  exact hZ.map (Int.castRingHom ℂ)

private noncomputable def tailFinsupp {n r : ℕ} (t : Fin r → Fin n) : Fin n →₀ ℕ :=
  ∑ j : Fin r, Finsupp.single (t j) 1

private lemma finsupp_degree_eq_sum_fin {n : ℕ} (α : Fin n →₀ ℕ) :
    α.degree = ∑ a : Fin n, α a := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ Finsupp.notMem_support_iff.mp h

private lemma sum_finsupp_single_one {n : ℕ} (x : Fin n) :
    (∑ a : Fin n, (Finsupp.single x 1 : Fin n →₀ ℕ) a) = 1 := by
  rw [Finset.sum_eq_single x]
  · simp
  · exact fun b _ hbx ↦ Finsupp.single_eq_of_ne hbx
  · exact fun habs ↦ absurd (Finset.mem_univ x) habs

private lemma tailFinsupp_degree {n r : ℕ} (t : Fin r → Fin n) :
    (tailFinsupp t).degree = r := by
  induction r with
  | zero => simp [tailFinsupp]
  | succ r ih =>
    have hprev := ih (fun j ↦ t j.succ)
    rw [finsupp_degree_eq_sum_fin] at hprev ⊢
    have hstep : tailFinsupp t = Finsupp.single (t 0) 1 + tailFinsupp (fun j ↦ t j.succ) := by
      simp [tailFinsupp, Fin.sum_univ_succ]
    rw [hstep]
    simp only [add_apply, Finset.sum_add_distrib, sum_finsupp_single_one, hprev]
    omega

private lemma exists_tailFinsupp_eq {n : ℕ} :
    ∀ {r : ℕ} (α : Fin n →₀ ℕ), α.degree = r → ∃ t : Fin r → Fin n, tailFinsupp t = α
  | 0, α, hα => by
    rw [finsupp_degree_eq_sum_fin] at hα
    have h0 : α = 0 := Finsupp.ext fun a ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a)).trans hα.le)
    exact ⟨Fin.elim0, by simp [tailFinsupp, h0]⟩
  | r + 1, α, hα => by
    rw [finsupp_degree_eq_sum_fin] at hα
    have ⟨a, ha⟩ : ∃ a : Fin n, α a ≠ 0 := by
      by_contra! hall; simp [hall] at hα
    let α' : Fin n →₀ ℕ := α - Finsupp.single a 1
    have hadd : α' + Finsupp.single a 1 = α := by
      ext b; simp only [α', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hab : b = a
      · subst hab; simp only [↓reduceIte]; omega
      · simp [hab]
    have hα'_deg : α'.degree = r := by
      rw [finsupp_degree_eq_sum_fin]
      have hsum : (∑ b : Fin n, α' b) + ∑ b : Fin n, (Finsupp.single a 1 : Fin n →₀ ℕ) b =
          r + 1 := by
        rw [← Finset.sum_add_distrib, ← hα]
        exact Finset.sum_congr rfl fun b _ ↦ by simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f b) hadd
      rw [sum_finsupp_single_one] at hsum
      omega
    obtain ⟨t', ht'⟩ := exists_tailFinsupp_eq α' hα'_deg
    refine ⟨Fin.cons a t', ?_⟩
    rw [tailFinsupp, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    change Finsupp.single a 1 + tailFinsupp t' = α
    rw [ht', add_comm, hadd]

private noncomputable def tailMonomial {n r : ℕ} (t : Fin r → Fin n) :
    PaperLib.MvPolynomial.HomogMonomial n r :=
  ⟨tailFinsupp t, tailFinsupp_degree t⟩

private noncomputable def tensorResultantProj (n r : ℕ) (idx : Fin (r + 1) → Fin n) :
    PaperLib.MvPolynomial.ResultantVar n (fun _ ↦ r) :=
  ⟨idx 0, tailMonomial (Fin.tail idx)⟩

private lemma surjective_tensorResultantProj (n r : ℕ) :
    Function.Surjective (tensorResultantProj n r) := by
  rintro ⟨i, β⟩
  obtain ⟨t, ht⟩ := exists_tailFinsupp_eq β.val β.property
  refine ⟨Fin.cons i t, Sigma.ext (by simp [tensorResultantProj]) ?_⟩
  rw [heq_iff_eq]
  exact Subtype.ext (by simpa [tensorResultantProj, tailMonomial] using ht)

private lemma prod_X_eq_monomial_tailFinsupp {n r : ℕ} (t : Fin r → Fin n) :
    (∏ j : Fin r, (MvPolynomial.X (t j) : MvPolynomial (Fin n) ℂ)) =
      MvPolynomial.monomial (tailFinsupp t) 1 := by
  induction r with
  | zero => simp [tailFinsupp]
  | succ r ih =>
    rw [Fin.prod_univ_succ, ih (fun j ↦ t j.succ), MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    simp [tailFinsupp, Fin.sum_univ_succ]

private noncomputable def tensorFormSystem {n r : ℕ} (A : Hypermatrix (r + 1) (Fin n) ℂ)
    (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ t : Fin r → Fin n, MvPolynomial.C (A (Fin.cons i t)) * ∏ j : Fin r, MvPolynomial.X (t j)

private lemma tensorFormSystem_eq_sum_monomial {n r : ℕ} (A : Hypermatrix (r + 1) (Fin n) ℂ)
    (i : Fin n) :
    tensorFormSystem A i =
      ∑ t : Fin r → Fin n, MvPolynomial.monomial (tailFinsupp t) (A (Fin.cons i t)) := by
  rw [tensorFormSystem]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [prod_X_eq_monomial_tailFinsupp, MvPolynomial.C_mul_monomial, mul_one]

private lemma isHomogeneous_tensorFormSystem {n r : ℕ} (A : Hypermatrix (r + 1) (Fin n) ℂ)
    (i : Fin n) : (tensorFormSystem A i).IsHomogeneous r := by
  rw [tensorFormSystem_eq_sum_monomial]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ ↦
    MvPolynomial.isHomogeneous_monomial _ (tailFinsupp_degree t)

private lemma eval_tensorFormSystem {n r : ℕ} (A : Hypermatrix (r + 1) (Fin n) ℂ)
    (x : Fin n → ℂ) (i : Fin n) :
    MvPolynomial.eval x (tensorFormSystem A i) = contract A x i := by
  simp [tensorFormSystem, contract_apply_succ]

private lemma tensorFormSystem_unitTensor {n r : ℕ} (i : Fin n) :
    tensorFormSystem (unitTensor (r + 1) (Fin n) : Hypermatrix (r + 1) (Fin n) ℂ) i =
      (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ r := by
  rw [tensorFormSystem, Finset.sum_eq_single (fun _ ↦ i)]
  · have hconst : (Fin.cons i (fun _ : Fin r ↦ i) : Fin (r + 1) → Fin n) = fun _ ↦ i :=
      funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
    rw [hconst, unitTensor_def, diagonalTensor_const (Nat.succ_pos r)]
    simp
  · intro t _ ht
    have ⟨j, hj⟩ : ∃ j : Fin r, t j ≠ i := by
      by_contra! hall; exact ht (funext hall)
    have h0 : (unitTensor (r + 1) (Fin n) : Hypermatrix (r + 1) (Fin n) ℂ) (Fin.cons i t) = 0 := by
      rw [unitTensor_def]
      exact diagonalTensor_apply_of_ne (fun _ ↦ 1) (j := j.succ) (k := 0) (by simpa using hj)
    rw [h0, map_zero, zero_mul]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma eval_symmPullback_univResultant {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : Hypermatrix (r + 1) (Fin n) ℂ) :
    MvPolynomial.eval A
        (symmPullback (tensorResultantProj n r)
          (MvPolynomial.map (Int.castRingHom ℂ)
            (PaperLib.MvPolynomial.univResultant hn (d := fun _ : Fin n ↦ r) (fun _ ↦ hr)))) =
      PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ : Fin n ↦ r) (fun _ ↦ hr)
        (tensorFormSystem A) := by
  classical
  rw [PaperLib.MvPolynomial.multivariateResultant_def]
  let R_C := MvPolynomial.map (Int.castRingHom ℂ)
    (PaperLib.MvPolynomial.univResultant hn (d := fun _ : Fin n ↦ r) (fun _ ↦ hr))
  let lhs := (MvPolynomial.eval A).comp (symmPullback (tensorResultantProj n r)).toRingHom
  let rhs := (PaperLib.MvPolynomial.evalResultantCoeffs (d := fun _ : Fin n ↦ r)
    (tensorFormSystem A)).toRingHom
  suffices lhs = rhs from RingHom.congr_fun this R_C
  apply MvPolynomial.ringHom_ext
  · intro c; simp [lhs, rhs, symmPullback]
  · rintro ⟨i, β⟩
    simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      symmPullback, MvPolynomial.aeval_X, map_sum, MvPolynomial.eval_X,
      PaperLib.MvPolynomial.evalResultantCoeffs_X]
    rw [Finset.sum_filter, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type,
      tensorFormSystem_eq_sum_monomial, MvPolynomial.coeff_sum]
    have hiff (j : Fin n) (t : Fin r → Fin n) :
        tensorResultantProj n r (equivCons (j, t)) = ⟨i, β⟩ ↔ j = i ∧ tailFinsupp t = β.val := by
      simp only [equivCons_apply, consIdx_def, tensorResultantProj, Fin.cons_zero, Fin.tail_cons,
        Sigma.mk.inj_iff, heq_iff_eq, Subtype.ext_iff, tailMonomial]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      by_cases h : tailFinsupp t = β.val
      · rw [ite_eq_left ((hiff i t).mpr ⟨rfl, h⟩), ite_eq_left h.symm]; rfl
      · rw [ite_eq_right (fun hp ↦ h ((hiff i t).mp hp).2), ite_eq_right (Ne.symm h)]
    · intro j _ hji
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      exact ite_eq_right fun h ↦ hji ((hiff j t).mp h).1
    · exact fun habs ↦ absurd (Finset.mem_univ i) habs

private lemma exists_hypermatrixDetPoly_fin {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ P₀ : MvPolynomial (Fin (r + 1) → Fin n) ℂ,
      IsHypermatrixDetPoly (r + 1) (Fin n) P₀ ∧
        P₀.IsHomogeneous (n * r ^ (n - 1)) := by
  let P₀ : MvPolynomial (Fin (r + 1) → Fin n) ℂ :=
    symmPullback (tensorResultantProj n r)
      (MvPolynomial.map (Int.castRingHom ℂ)
        (PaperLib.MvPolynomial.univResultant hn (d := fun _ : Fin n ↦ r) (fun _ ↦ hr)))
  refine ⟨P₀, ⟨fun A ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [eval_symmPullback_univResultant hn hr A,
      PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff hn (fun _ ↦ hr)
        (isHomogeneous_tensorFormSystem A)]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    simp [eval_tensorFormSystem, funext_iff]
  · rw [eval_symmPullback_univResultant hn hr,
      show tensorFormSystem (unitTensor (r + 1) (Fin n) : Hypermatrix (r + 1) (Fin n) ℂ) =
        fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ r from
        funext tensorFormSystem_unitTensor,
      PaperLib.MvPolynomial.multivariateResultant_X_pow]
  · exact irreducible_symmPullback (surjective_tensorResultantProj n r)
      (PaperLib.MvPolynomial.irreducible_map_univResultant hn (fun _ ↦ hr) ℂ)
  · exact isHomogeneous_symmPullback (tensorResultantProj n r)
      (isHomogeneous_map_univResultant_const hn hr)

/-- **Hu–Huang–Ling–Qi / Macaulay hypermatrix determinant existence** (Hu–Huang–Ling–Qi 2013;
Cox–Little–O'Shea 1998): for every order `m ≥ 2` and nonempty finite index type `V`, there
exists an irreducible homogeneous polynomial `P ∈ ℂ[A_{i₁…iₘ}]` of degree
`|V| (m - 1)^{|V| - 1}` characterizing solvability of `contract A x = 0` with `x ≠ 0` and
normalizing to `1` on `unitTensor m V`. -/
theorem exists_hypermatrixDetPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) :
    ∃ P : MvPolynomial (Fin m → V) ℂ,
      IsHypermatrixDetPoly m V P ∧
        P.IsHomogeneous (Fintype.card V * (m - 1) ^ (Fintype.card V - 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hr : 1 ≤ r := by omega
  let n : ℕ := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  let e : V ≃ Fin n := Fintype.equivFin V
  let f : (Fin (r + 1) → Fin n) → (Fin (r + 1) → V) := fun idx ↦ e.symm ∘ idx
  have hf : Function.Injective f := fun a b h ↦ funext fun k ↦ e.symm.injective (congrFun h k)
  obtain ⟨P₀, hP₀, hP₀_hom⟩ := exists_hypermatrixDetPoly_fin hn hr
  refine ⟨MvPolynomial.rename f P₀, ⟨fun A ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [MvPolynomial.eval_rename, hP₀.1]; constructor
    · rintro ⟨y, hy, hcon⟩
      refine ⟨y ∘ e, fun h0 ↦ hy (funext fun i ↦ by simpa using congrFun h0 (e.symm i)), ?_⟩
      have hce := contract_reindex e A (y ∘ e)
      rw [show (y ∘ e) ∘ e.symm = y from funext fun i ↦ by simp] at hce
      change contract (fun idx : Fin (r + 1) → Fin n ↦ A (e.symm ∘ idx)) y = 0 at hcon
      funext v; simpa using congrFun (hce.symm.trans hcon) (e v)
    · rintro ⟨x, hx, hcon⟩
      refine ⟨x ∘ e.symm, fun h0 ↦ hx (funext fun v ↦ by simpa using congrFun h0 (e v)), ?_⟩
      change contract (fun idx : Fin (r + 1) → Fin n ↦ A (e.symm ∘ idx)) (x ∘ e.symm) = 0
      rw [contract_reindex e A x, hcon]; rfl
  · rw [MvPolynomial.eval_rename]
    change MvPolynomial.eval
      (fun idx : Fin (r + 1) → Fin n ↦ (unitTensor (r + 1) V : Hypermatrix (r + 1) V ℂ)
        (e.symm ∘ idx)) P₀ = 1
    rw [unitTensor_reindex e]; exact hP₀.2.1
  · exact PaperLib.MvPolynomial.irreducible_rename_of_injective f hf hP₀.2.2
  · simpa [n] using hP₀_hom.rename_isHomogeneous

end Existence

/-! ### Section 3: Canonical hypermatrix determinant, characteristic polynomial, and spectrum -/

section DeterminantAPI

/-- Canonical Hu–Huang–Ling–Qi determinant polynomial `detPoly m V` in `MvPolynomial (Fin m → V) ℂ`,
defined under standard Lean axioms via the unique polynomial satisfying `IsHypermatrixDetPoly m V`
when `2 ≤ m` (and `1` otherwise). -/
noncomputable def detPoly (m : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    MvPolynomial (Fin m → V) ℂ := by
  classical exact if h : 2 ≤ m ∧ ∃ P : MvPolynomial (Fin m → V) ℂ, IsHypermatrixDetPoly m V P then
    h.2.choose else 1

/-- If `2 ≤ m` and `IsHypermatrixDetPoly m V P`, then `detPoly m V = P`. -/
theorem detPoly_eq_of_isHypermatrixDetPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {P : MvPolynomial (Fin m → V) ℂ} (hP : IsHypermatrixDetPoly m V P) :
    detPoly m V = P := by
  classical
  dsimp only [detPoly]
  split_ifs with h
  · exact eq_of_isHypermatrixDetPoly h.2.choose_spec hP
  · exact absurd ⟨hm, P, hP⟩ h

/-- When `V` is empty, `detPoly m V = 1`. -/
theorem detPoly_of_isEmpty {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V] :
    detPoly m V = 1 := by
  classical
  dsimp only [detPoly]
  split_ifs with h
  · exact absurd h.2 not_isHypermatrixDetPoly_of_isEmpty
  · rfl

/-- Canonical hypermatrix determinant `A.det := MvPolynomial.eval A (detPoly m V)`. -/
noncomputable def det {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A : Hypermatrix m V ℂ) : ℂ := MvPolynomial.eval A (detPoly m V)

/-- Definitional unfolding of `Hypermatrix.det`. -/
theorem det_def {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℂ) :
    A.det = MvPolynomial.eval A (detPoly m V) := rfl

/-- When `V` is empty, `A.det = 1`. -/
theorem det_of_isEmpty {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (A : Hypermatrix m V ℂ) : A.det = 1 := by rw [det_def, detPoly_of_isEmpty, map_one]

/-- For `2 ≤ m` and `[Nonempty V]`, `detPoly m V` satisfies `IsHypermatrixDetPoly m V`. -/
theorem isHypermatrixDetPoly_detPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) : IsHypermatrixDetPoly m V (detPoly m V) := by
  obtain ⟨P, hP, _⟩ := exists_hypermatrixDetPoly (V := V) hm
  rwa [detPoly_eq_of_isHypermatrixDetPoly hm hP]

/-- For `2 ≤ m` and `[Nonempty V]`, `detPoly m V` is homogeneous of degree
`Fintype.card V * (m - 1) ^ (Fintype.card V - 1)`. -/
theorem isHomogeneous_detPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) :
    (detPoly m V).IsHomogeneous (Fintype.card V * (m - 1) ^ (Fintype.card V - 1)) := by
  obtain ⟨P, hP, hhom⟩ := exists_hypermatrixDetPoly (V := V) hm
  rwa [detPoly_eq_of_isHypermatrixDetPoly hm hP]

/-- For `2 ≤ m` and `[Nonempty V]`, `detPoly m V` is irreducible. -/
theorem irreducible_detPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) : Irreducible (detPoly m V) :=
  (isHypermatrixDetPoly_detPoly hm).2.2

/-- For `2 ≤ m` and `[Nonempty V]`, `detPoly m V` is prime. -/
theorem prime_detPoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) : Prime (detPoly m V) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_detPoly hm)

/-- For `2 ≤ m`, `(unitTensor m V).det = 1` (including empty `V`). -/
theorem det_unitTensor {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m) :
    (unitTensor m V : Hypermatrix m V ℂ).det = 1 := by
  by_cases hV : Nonempty V
  · exact (isHypermatrixDetPoly_detPoly hm).2.1
  · have : IsEmpty V := not_nonempty_iff.mp hV; exact det_of_isEmpty _

/-- For `2 ≤ m` and `[Nonempty V]`, `A.det = 0` iff `contract A x = 0` has a nonzero complex
solution. -/
theorem det_eq_zero_iff {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hm : 2 ≤ m) (A : Hypermatrix m V ℂ) :
    A.det = 0 ↔ ∃ x : V → ℂ, x ≠ 0 ∧ contract A x = 0 :=
  (isHypermatrixDetPoly_detPoly hm).1 A

/-- Homogeneity of the hypermatrix determinant (`2 ≤ m`):
`(c • A).det = c ^ (Fintype.card V * (m - 1) ^ (Fintype.card V - 1)) * A.det`. -/
theorem det_smul {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (c : ℂ) (A : Hypermatrix m V ℂ) :
    (c • A).det = c ^ (Fintype.card V * (m - 1) ^ (Fintype.card V - 1)) * A.det := by
  by_cases hV : Nonempty V
  · exact eval_smul_of_isHomogeneous (isHomogeneous_detPoly hm) c A
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [det_of_isEmpty, det_of_isEmpty, Fintype.card_eq_zero, zero_mul, pow_zero, one_mul]

/-- At order `m = 2`, `A.det` coincides with the matrix determinant `(majorizationMatrix A).det`. -/
theorem det_eq_matrix_det_two {V : Type*} [Fintype V] [DecidableEq V]
    (A : Hypermatrix 2 V ℂ) : A.det = (majorizationMatrix A).det := by
  by_cases hV : Nonempty V
  · have hpoly : detPoly 2 V =
        MvPolynomial.rename (fun p : V × V ↦ ![p.1, p.2]) (Matrix.mvPolynomialX V V ℂ).det :=
      detPoly_eq_of_isHypermatrixDetPoly le_rfl isHypermatrixDetPoly_two.1
    rw [det_def, hpoly, MvPolynomial.eval_rename, Matrix.eval_det_mvPolynomialX]
    congr 1; ext i j; simp only [Matrix.of_apply, Function.comp_apply, majorizationMatrix_apply]
    congr 1; funext k; fin_cases k <;> rfl
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [det_of_isEmpty, Matrix.det_isEmpty]

/-- When `[Unique V]` and `2 ≤ m`, `A.det` equals the single entry `A (fun _ ↦ default)`. -/
theorem det_unique_index {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (hm : 2 ≤ m) (A : Hypermatrix m V ℂ) : A.det = A (fun _ ↦ default) := by
  have hpoly : detPoly m V = MvPolynomial.X (fun _ : Fin m ↦ (default : V)) :=
    detPoly_eq_of_isHypermatrixDetPoly hm (isHypermatrixDetPoly_unique hm).1
  rw [det_def, hpoly, MvPolynomial.eval_X]

/-- Reindexing invariance of `detPoly` (`2 ≤ m`) along any equivalence `e : W ≃ V`. -/
theorem detPoly_reindex {m : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (hm : 2 ≤ m) (e : W ≃ V) :
    detPoly m W = MvPolynomial.rename (fun idx : Fin m → V ↦ e.symm ∘ idx) (detPoly m V) := by
  by_cases hW : Nonempty W
  · obtain ⟨w₀⟩ := hW; have : Nonempty W := ⟨w₀⟩; have : Nonempty V := ⟨e w₀⟩
    let f : (Fin m → V) → (Fin m → W) := fun idx ↦ e.symm ∘ idx
    have hf : Function.Injective f := fun a b h ↦ funext fun k ↦ e.symm.injective (congrFun h k)
    refine eq_of_isHypermatrixDetPoly (isHypermatrixDetPoly_detPoly hm) ⟨fun B ↦ ?_, ?_, ?_⟩
    · rw [MvPolynomial.eval_rename, (isHypermatrixDetPoly_detPoly hm).1]; constructor
      · rintro ⟨x, hx, hcon⟩
        refine ⟨x ∘ e, fun h0 ↦ hx (funext fun i ↦ by simpa using congrFun h0 (e.symm i)), ?_⟩
        have hce := contract_reindex e B (x ∘ e)
        rw [show (x ∘ e) ∘ e.symm = x from funext fun i ↦ by simp] at hce
        change contract (fun idx : Fin m → V ↦ B (e.symm ∘ idx)) x = 0 at hcon
        funext w; simpa using congrFun (hce.symm.trans hcon) (e w)
      · rintro ⟨y, hy, hcon⟩
        refine ⟨y ∘ e.symm, fun h0 ↦ hy (funext fun w ↦ by simpa using congrFun h0 (e w)), ?_⟩
        change contract (fun idx : Fin m → V ↦ B (e.symm ∘ idx)) (y ∘ e.symm) = 0
        rw [contract_reindex e B y, hcon]; rfl
    · rw [MvPolynomial.eval_rename]
      change MvPolynomial.eval
        (fun idx : Fin m → V ↦ (unitTensor m W : Hypermatrix m W ℂ) (e.symm ∘ idx))
        (detPoly m V) = 1
      rw [unitTensor_reindex e]; exact (isHypermatrixDetPoly_detPoly hm).2.1
    · exact PaperLib.MvPolynomial.irreducible_rename_of_injective f hf (irreducible_detPoly hm)
  · have : IsEmpty W := not_nonempty_iff.mp hW; have : IsEmpty V := e.symm.isEmpty
    rw [detPoly_of_isEmpty, detPoly_of_isEmpty, map_one]

/-- Reindexing invariance of the hypermatrix determinant (`2 ≤ m`):
`det (fun idx ↦ A (e ∘ idx)) = A.det` for any `e : W ≃ V`. -/
theorem det_reindex {m : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (hm : 2 ≤ m) (e : W ≃ V) (A : Hypermatrix m V ℂ) :
    det (fun idx : Fin m → W ↦ A (e ∘ idx)) = A.det := by
  rw [det_def, detPoly_reindex hm e, MvPolynomial.eval_rename, det_def]
  congr 2; funext idx; exact congrArg A (funext fun k ↦ e.apply_symm_apply _)

/-- Permutation invariance of the determinant (`2 ≤ m`): `(permute σ A).det = A.det`. -/
theorem det_permute {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (σ : Equiv.Perm V) (A : Hypermatrix m V ℂ) : (permute σ A).det = A.det := det_reindex hm σ A

/-- **Diagonal hypermatrix determinant** (`2 ≤ m`):
`(diagonalTensor m d).det = ∏ i : V, d i ^ ((m - 1) ^ (Fintype.card V - 1))`. -/
theorem det_diagonalTensor {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) (d : V → ℂ) :
    (diagonalTensor m d).det = ∏ i : V, d i ^ ((m - 1) ^ (Fintype.card V - 1)) := by
  classical
  by_cases hV : Nonempty V
  · have hm0 : 0 < m := by omega
    let diagMap : (Fin m → V) → MvPolynomial V ℂ := fun idx ↦
      if ∀ j : Fin m, idx j = idx ⟨0, hm0⟩ then MvPolynomial.X (idx ⟨0, hm0⟩) else 0
    let G : MvPolynomial V ℂ := MvPolynomial.eval₂ MvPolynomial.C diagMap (detPoly m V)
    have hevalG (v : V → ℂ) : MvPolynomial.eval v G = (diagonalTensor m v).det := by
      rw [det_def, MvPolynomial.hom_eval₂]
      have hC : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℂ := by ext z; simp
      have hmap : (fun idx ↦ MvPolynomial.eval v (diagMap idx)) = diagonalTensor m v := by
        funext idx; dsimp only [diagMap]; rw [diagonalTensor_apply_of_pos hm0]; split_ifs <;> simp
      rw [hC, hmap]; rfl
    have hzeroG (v : V → ℂ) : MvPolynomial.eval v G = 0 ↔ ∃ i : V, v i = 0 := by
      rw [hevalG, det_eq_zero_iff hm]; constructor
      · rintro ⟨x, hx, hcon⟩
        have ⟨i₀, hi₀⟩ : ∃ i₀ : V, x i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (funext hall)
        have h0 := congrFun hcon i₀; rw [contract_diagonalTensor_apply (by omega)] at h0
        exact ⟨i₀, (mul_eq_zero.mp h0).resolve_right (pow_ne_zero (m - 1) hi₀)⟩
      · rintro ⟨i₀, hi₀⟩
        refine ⟨Pi.single i₀ (1 : ℂ),
          fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 i₀), funext fun i ↦ ?_⟩
        rw [contract_diagonalTensor_apply (by omega)]
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [Pi.single_eq_of_ne hi, zero_pow (by omega : m - 1 ≠ 0)]
    have hG_ne : G ≠ 0 := fun h0 ↦ by
      have h1 : MvPolynomial.eval (fun _ : V ↦ (1 : ℂ)) G = 1 := by
        rw [hevalG, ← unitTensor_def, det_unitTensor hm]
      simp [h0] at h1
    obtain ⟨a, ha⟩ := mem_radical_span_of_eval_eq_zero
      (Q := (∏ i : V, MvPolynomial.X i : MvPolynomial V ℂ)) fun v hv ↦ by
        obtain ⟨i, hi⟩ := (hzeroG v).mp hv; simpa using Finset.prod_eq_zero (Finset.mem_univ i) hi
    obtain ⟨r, hr_assoc⟩ := associated_prod_pow_of_dvd_prod_pow Finset.univ
      (fun _ ↦ MvPolynomial.prime_X) hG_ne (by simpa [Finset.prod_pow] using ha)
    obtain ⟨c, hG_eq⟩ := eq_C_mul_of_associated_mvPolynomial hr_assoc
    have hc1 : c = 1 := by
      have h1 := congrArg (MvPolynomial.eval (fun _ : V ↦ (1 : ℂ))) hG_eq
      rw [hevalG, ← unitTensor_def, det_unitTensor hm, map_mul, MvPolynomial.eval_C, map_prod] at h1
      simpa using h1.symm
    rw [hc1, map_one, one_mul] at hG_eq
    have hr_const : ∀ i j : V, r i = r j := fun i j ↦ by
      let v₀ : V → ℂ := fun k ↦ if k = j then 2 else 1
      have hperm : permute (Equiv.swap i j) (diagonalTensor m v₀) =
          diagonalTensor m (v₀ ∘ Equiv.swap i j) := by funext idx; simp [permute_apply, hm0]
      have hdet_eq := det_permute hm (Equiv.swap i j) (diagonalTensor m v₀)
      rw [hperm, ← hevalG, ← hevalG, hG_eq] at hdet_eq
      simp only [map_prod, map_pow, MvPolynomial.eval_X, Function.comp_apply] at hdet_eq
      have hlhs : (∏ k : V, v₀ (Equiv.swap i j k) ^ r k) = (2 : ℂ) ^ r i := by
        rw [Finset.prod_eq_single i (fun k _ hki ↦ by
          simp [v₀, show Equiv.swap i j k ≠ j from
            fun h ↦ hki ((Equiv.swap i j).injective (by simpa using h))])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [v₀]
      have hrhs : (∏ k : V, v₀ k ^ r k) = (2 : ℂ) ^ r j := by
        rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [v₀, hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [v₀]
      rw [hlhs, hrhs] at hdet_eq
      exact pow_two_cast_cancel (n := 1) one_pos (by simpa using hdet_eq)
    let i₀ : V := Classical.arbitrary V
    have hG_unif : G = ∏ i : V, MvPolynomial.X i ^ r i₀ :=
      hG_eq.trans (Finset.prod_congr rfl fun i _ ↦ by rw [hr_const i i₀])
    have hr_val : r i₀ = (m - 1) ^ (Fintype.card V - 1) := by
      have h2 := congrArg (MvPolynomial.eval (fun _ : V ↦ (2 : ℂ))) hG_unif
      have hdiag2 : diagonalTensor m (fun _ : V ↦ (2 : ℂ)) =
          (2 : ℂ) • (unitTensor m V : Hypermatrix m V ℂ) := by
        funext idx; simp only [diagonalTensor_apply_of_pos hm0, unitTensor_apply_of_pos hm0,
          Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      rw [hevalG, hdiag2, det_smul hm, det_unitTensor hm, mul_one] at h2
      simp only [map_prod, map_pow, MvPolynomial.eval_X, Finset.prod_const, Finset.card_univ,
        ← pow_mul, mul_comm (r i₀)] at h2
      exact (pow_two_cast_cancel Fintype.card_pos h2).symm
    rw [← hevalG, hG_unif]; simp only [map_prod, map_pow, MvPolynomial.eval_X, hr_val]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [det_of_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]

/-- **Majorization-supported tensor determinant** (`2 ≤ m`):
`(ofMajorizationMatrix m M).det = M.det ^ ((m - 1) ^ (Fintype.card V - 1))`. -/
theorem det_ofMajorizationMatrix {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) (M : Matrix V V ℂ) :
    (ofMajorizationMatrix m M).det = M.det ^ ((m - 1) ^ (Fintype.card V - 1)) := by
  classical
  by_cases hV : Nonempty V
  · have h0 : 0 < m := by omega
    have h1 : 1 < m := by omega
    let matMap : (Fin m → V) → MvPolynomial (V × V) ℂ := fun idx ↦
      if ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k then
        MvPolynomial.X (idx ⟨0, h0⟩, idx ⟨1, h1⟩)
      else 0
    let F : MvPolynomial (V × V) ℂ := MvPolynomial.eval₂ MvPolynomial.C matMap (detPoly m V)
    have hevalF (N : Matrix V V ℂ) :
        MvPolynomial.eval (fun p : V × V ↦ N p.1 p.2) F = (ofMajorizationMatrix m N).det := by
      rw [det_def, MvPolynomial.hom_eval₂]
      have hC : (MvPolynomial.eval (fun p : V × V ↦ N p.1 p.2)).comp MvPolynomial.C =
          RingHom.id ℂ := by ext z; simp
      have hmap : (fun idx ↦ MvPolynomial.eval (fun p : V × V ↦ N p.1 p.2) (matMap idx)) =
          ofMajorizationMatrix m N := by
        funext idx; dsimp only [matMap]; rw [ofMajorizationMatrix_apply]
        simp only [h0, h1, ↓reduceDIte]; split_ifs <;> simp
      rw [hC, hmap]; rfl
    have hzeroF (s : V × V → ℂ) :
        MvPolynomial.eval s F = 0 ↔ MvPolynomial.eval s (Matrix.mvPolynomialX V V ℂ).det = 0 := by
      let N : Matrix V V ℂ := Matrix.of fun i j ↦ s (i, j)
      have hs : (fun p : V × V ↦ N p.1 p.2) = s := funext fun ⟨_, _⟩ ↦ rfl
      rw [← hs, hevalF N, hs, Matrix.eval_det_mvPolynomialX]
      change (ofMajorizationMatrix m N).det = 0 ↔ N.det = 0
      rw [det_eq_zero_iff hm, ← Matrix.exists_mulVec_eq_zero_iff]
      have hcon (z : V → ℂ) : contract (ofMajorizationMatrix m N) z = N *ᵥ powVec (m - 1) z := by
        funext i
        rw [contract_eq_of_isMajorizationSupported hm
          (isMajorizationSupported_ofMajorizationMatrix m N),
          majorizationMatrix_ofMajorizationMatrix hm N, Matrix.mulVec, dotProduct]; rfl
      constructor
      · rintro ⟨z, hz, hcz⟩
        refine ⟨powVec (m - 1) z, fun h0 ↦ hz (funext fun i ↦ ?_), by rwa [← hcon z]⟩
        exact (pow_eq_zero_iff (by omega : m - 1 ≠ 0)).mp
          (by simpa [powVec_apply] using congrFun h0 i)
      · rintro ⟨w, hw, hMw⟩
        have hex : ∀ i : V, ∃ zi : ℂ, zi ^ (m - 1) = w i :=
          fun i ↦ IsAlgClosed.exists_pow_nat_eq (w i) (by omega)
        let z : V → ℂ := fun i ↦ (hex i).choose
        have hpow : powVec (m - 1) z = w := funext fun i ↦ (hex i).choose_spec
        refine ⟨z, fun hz ↦ hw ?_, by rw [hcon z, hpow, hMw]⟩
        rw [← hpow, hz, powVec_zero_vec (by omega)]
    have hF_ne : F ≠ 0 := fun h0 ↦ by
      have h1 : MvPolynomial.eval (fun p : V × V ↦ (1 : Matrix V V ℂ) p.1 p.2) F = 1 := by
        rw [hevalF 1, ofMajorizationMatrix_one hm, det_unitTensor hm]
      simp [h0] at h1
    obtain ⟨a, ha⟩ := mem_radical_span_of_eval_eq_zero
      (Q := (Matrix.mvPolynomialX V V ℂ).det) fun s hs ↦ (hzeroF s).mp hs
    obtain ⟨N, hN⟩ := associated_pow_of_dvd_prime_pow
      (PaperLib.Matrix.prime_det_mvPolynomialX (m := V) (R := ℂ)) hF_ne ha
    obtain ⟨c, hF_eq⟩ := eq_C_mul_of_associated_mvPolynomial hN
    have hc1 : c = 1 := by
      have h1 := congrArg (MvPolynomial.eval (fun p : V × V ↦ (1 : Matrix V V ℂ) p.1 p.2)) hF_eq
      rw [hevalF 1, ofMajorizationMatrix_one hm, det_unitTensor hm, map_mul, MvPolynomial.eval_C,
        map_pow, Matrix.eval_det_mvPolynomialX] at h1
      rw [show (Matrix.of fun i j : V ↦ (1 : Matrix V V ℂ) i j) = 1 from rfl,
        Matrix.det_one, one_pow, mul_one] at h1; exact h1.symm
    rw [hc1, map_one, one_mul] at hF_eq
    have hN_eq : N = (m - 1) ^ (Fintype.card V - 1) := by
      let d2 : V → ℂ := fun _ ↦ 2
      have h2 := congrArg (MvPolynomial.eval (fun p : V × V ↦ Matrix.diagonal d2 p.1 p.2)) hF_eq
      rw [hevalF (Matrix.diagonal d2), ofMajorizationMatrix_diagonal hm d2,
        det_diagonalTensor hm d2, map_pow, Matrix.eval_det_mvPolynomialX] at h2
      rw [show (Matrix.of fun i j : V ↦ Matrix.diagonal d2 i j) = Matrix.diagonal d2 from rfl,
        Matrix.det_diagonal] at h2
      simp only [d2, Finset.prod_const, Finset.card_univ, ← pow_mul,
        mul_comm ((m - 1) ^ (Fintype.card V - 1))] at h2
      exact (pow_two_cast_cancel Fintype.card_pos h2).symm
    have hevM := congrArg (MvPolynomial.eval (fun p : V × V ↦ M p.1 p.2)) hF_eq
    rw [hevalF M, map_pow, Matrix.eval_det_mvPolynomialX, hN_eq] at hevM; exact hevM
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [det_of_isEmpty, Matrix.det_isEmpty, one_pow]

/-! ### Characteristic polynomial and eigenvalue multiset spectrum -/

/-- Characteristic polynomial `φ_𝒜(λ) = Det(λ ℐ - 𝒜)` of an order-`m` complex hypermatrix. -/
noncomputable def charpoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A : Hypermatrix m V ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun idx ↦ Polynomial.X * Polynomial.C (unitTensor m V idx) - Polynomial.C (A idx))
    (detPoly m V)

/-- Algebraic eigenvalue spectrum multiset `A.charpoly.roots` of an order-`m` complex hypermatrix.
-/
noncomputable def spectrumMultiset {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A : Hypermatrix m V ℂ) : Multiset ℂ := A.charpoly.roots

/-- Evaluation formula for the characteristic polynomial:
`A.charpoly.eval μ = (μ • unitTensor m V - A).det`. -/
theorem charpoly_eval {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A : Hypermatrix m V ℂ) (μ : ℂ) :
    A.charpoly.eval μ = (μ • unitTensor m V - A).det := by
  rw [charpoly, det_def, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom μ).comp Polynomial.C = RingHom.id ℂ := by ext z; simp
  have hmap :
      (fun idx ↦ Polynomial.evalRingHom μ
        (Polynomial.X * Polynomial.C (unitTensor m V idx) - Polynomial.C (A idx))) =
        μ • (unitTensor m V : Hypermatrix m V ℂ) - A := by funext idx; simp
  rw [hC, hmap]; rfl

private lemma charpoly_natDegree_le_and_coeff_eq_one {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (hm : 2 ≤ m) (A : Hypermatrix m V ℂ) :
    A.charpoly.natDegree ≤ Fintype.card V * (m - 1) ^ (Fintype.card V - 1) ∧
      A.charpoly.coeff (Fintype.card V * (m - 1) ^ (Fintype.card V - 1)) = 1 := by
  classical
  let D : ℕ := Fintype.card V * (m - 1) ^ (Fintype.card V - 1)
  have hhom : (detPoly m V).IsHomogeneous D := isHomogeneous_detPoly hm
  let g : (Fin m → V) → Polynomial ℂ :=
    fun idx ↦ Polynomial.X * Polynomial.C (unitTensor m V idx) - Polynomial.C (A idx)
  have hchar : A.charpoly = ∑ s ∈ (detPoly m V).support,
      Polynomial.C ((detPoly m V).coeff s) * ∏ idx ∈ s.support, g idx ^ s idx := by
    change MvPolynomial.eval₂Hom Polynomial.C g (detPoly m V) = _
    conv_lhs => rw [← (detPoly m V).support_sum_monomial_coeff]
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    simp [MvPolynomial.coe_eval₂Hom, Finsupp.prod]
  have hdeg_term (s : (Fin m → V) →₀ ℕ) (hs : s ∈ (detPoly m V).support) :
      (Polynomial.C ((detPoly m V).coeff s) * ∏ idx ∈ s.support, g idx ^ s idx).natDegree ≤ D :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_linear_pow_prod_le s.support s (unitTensor m V) A).trans_eq
        (hhom.degree_eq_sum_deg_support hs).symm)
  refine ⟨?_, ?_⟩
  · rw [hchar]; exact Polynomial.natDegree_sum_le_of_forall_le _ _ hdeg_term
  · rw [hchar, ← Polynomial.lcoeff_apply, map_sum]
    have hunit := det_unitTensor (V := V) hm; rw [det_def] at hunit
    conv_rhs => rw [← hunit, ← (detPoly m V).support_sum_monomial_coeff, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hD : Fintype.card V * (m - 1) ^ (Fintype.card V - 1) = ∑ idx ∈ s.support, s idx :=
      hhom.degree_eq_sum_deg_support hs
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hD,
      coeff_linear_pow_prod s.support s (unitTensor m V) A, MvPolynomial.eval_monomial]; rfl

/-- For `2 ≤ m`, `A.charpoly` is monic. -/
theorem monic_charpoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℂ) : A.charpoly.Monic := by
  by_cases hV : Nonempty V
  · obtain ⟨hdeg, hcoeff⟩ := charpoly_natDegree_le_and_coeff_eq_one hm A
    have hle := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, le_antisymm hdeg hle, hcoeff]
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp [charpoly, detPoly_of_isEmpty]

/-- For `2 ≤ m`, `A.charpoly` has degree `Fintype.card V * (m - 1) ^ (Fintype.card V - 1)`. -/
theorem natDegree_charpoly {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℂ) :
    A.charpoly.natDegree = Fintype.card V * (m - 1) ^ (Fintype.card V - 1) := by
  by_cases hV : Nonempty V
  · obtain ⟨hdeg, hcoeff⟩ := charpoly_natDegree_le_and_coeff_eq_one hm A
    exact le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  · have : IsEmpty V := not_nonempty_iff.mp hV; simp [charpoly, detPoly_of_isEmpty]

/-- For `2 ≤ m`, `A.charpoly ≠ 0`. -/
theorem charpoly_ne_zero {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℂ) : A.charpoly ≠ 0 := (monic_charpoly hm A).ne_zero

/-- For `2 ≤ m` and `[Nonempty V]`, `μ ∈ A.spectrumMultiset` if and only if `μ` is an
eigenvalue of `A`. -/
theorem mem_spectrumMultiset_iff_isEigenvalue {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) (A : Hypermatrix m V ℂ) (μ : ℂ) :
    μ ∈ A.spectrumMultiset ↔ A.IsEigenvalue μ := by
  rw [spectrumMultiset, Polynomial.mem_roots (charpoly_ne_zero hm A), Polynomial.IsRoot,
    charpoly_eval, det_eq_zero_iff hm]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [contract_sub, contract_smul_left]
  have hcon : contract (unitTensor m V : Hypermatrix m V ℂ) x = powVec (m - 1) x :=
    funext fun i ↦ contract_unitTensor_apply (by omega) x i
  rw [hcon, sub_eq_zero, eq_comm]

/-- Reindexing invariance of `charpoly` (`2 ≤ m`). -/
theorem charpoly_reindex {m : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (hm : 2 ≤ m) (e : W ≃ V) (A : Hypermatrix m V ℂ) :
    charpoly (fun idx : Fin m → W ↦ A (e ∘ idx)) = A.charpoly := by
  rw [charpoly, detPoly_reindex hm e, MvPolynomial.eval₂_rename, charpoly]
  congr 1; funext idx
  have hunit := congrFun (unitTensor_reindex (m := m) (R := ℂ) e) idx
  simp only [Function.comp_apply] at hunit ⊢; rw [hunit]
  congr 3; funext k; exact e.apply_symm_apply _

/-- Permutation invariance of `charpoly` (`2 ≤ m`): `(permute σ A).charpoly = A.charpoly`. -/
theorem charpoly_permute {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (σ : Equiv.Perm V) (A : Hypermatrix m V ℂ) : (permute σ A).charpoly = A.charpoly :=
  charpoly_reindex hm σ A

/-- Reindexing invariance of `spectrumMultiset` (`2 ≤ m`). -/
theorem spectrumMultiset_reindex {m : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (hm : 2 ≤ m) (e : W ≃ V) (A : Hypermatrix m V ℂ) :
    spectrumMultiset (fun idx : Fin m → W ↦ A (e ∘ idx)) = A.spectrumMultiset := by
  simp only [spectrumMultiset]; rw [charpoly_reindex hm e A]

/-- Permutation invariance of `spectrumMultiset` (`2 ≤ m`). -/
theorem spectrumMultiset_permute {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (σ : Equiv.Perm V) (A : Hypermatrix m V ℂ) :
    (permute σ A).spectrumMultiset = A.spectrumMultiset := by
  simp only [spectrumMultiset, charpoly_permute hm σ A]

/-- Characteristic polynomial of a majorization-supported tensor (`2 ≤ m`):
`(ofMajorizationMatrix m M).charpoly = M.charpoly ^ ((m - 1) ^ (Fintype.card V - 1))`. -/
theorem charpoly_ofMajorizationMatrix {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) (M : Matrix V V ℂ) :
    (ofMajorizationMatrix m M).charpoly = M.charpoly ^ ((m - 1) ^ (Fintype.card V - 1)) := by
  refine Polynomial.funext fun μ ↦ ?_
  rw [charpoly_eval, Polynomial.eval_pow, Matrix.eval_charpoly]
  have hscal : Matrix.scalar V μ = μ • (1 : Matrix V V ℂ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hscal, ← ofMajorizationMatrix_one hm, ← ofMajorizationMatrix_smul,
    ← ofMajorizationMatrix_sub, det_ofMajorizationMatrix hm (μ • 1 - M)]

end DeterminantAPI

end Hypermatrix
