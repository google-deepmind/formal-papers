module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.Finsupp.Choose
import TauCeti.Data.Finsupp.Multiset

/-!
# Multi-Index Combinatorics and Algebraic Correlated Multivariate Hermite Polynomials

This module develops two foundational algebraic layers for correlated multivariate Hermite
polynomials over arbitrary commutative semirings and commutative rings:

1. **Multi-index combinatorics and Leibniz rule** (`namespace Finsupp`, `namespace MvPolynomial`):
   multi-index binomial coefficients `Finsupp.multiChoose`, multi-index factorials
   `Finsupp.multiFactorial`, subtraction of `Finsupp.degree`, total-degree bounds for
   `MvPolynomial.multiPDeriv`, and the multi-index Leibniz rule `MvPolynomial.multiPDeriv_mul`.
2. **Algebraic correlated multivariate Hermite polynomials** (`namespace MvPolynomial`):
   for any symmetric precision matrix `P : Matrix ι ι R` over a commutative ring `R`, the
   precision linear forms `precisionLinearForm P i = ∑ j, P i j • X j`, the pairwise-commuting
   raising operators `hermiteRaise P i = M_{L_i} - ∂_i`, their multi-index composition
   `hermiteRaiseOp P α`, and the correlated multivariate Hermite polynomials
   `correlatedHermite P α = hermiteRaiseOp P α 1`.

## Main declarations

* **Multi-index combinatorics**: `Finsupp.multiChoose`, `Finsupp.multiChoose_def`,
  `Finsupp.multiChoose_zero_right`, `Finsupp.multiChoose_self`, `Finsupp.multiChoose_eq_zero`,
  `Finsupp.multiChoose_add_single`, `Finsupp.multiChoose_sub_self`, `Finsupp.multiChoose_single`,
  `Finsupp.multiChoose_single_single`, `Finsupp.multiFactorial`, `Finsupp.multiFactorial_def`,
  `Finsupp.multiFactorial_zero`, `Finsupp.multiFactorial_single`, `Finsupp.multiFactorial_pos`,
  `Finsupp.multiChoose_mul_multiFactorial`, `Finsupp.degree_tsub`.
* **Multi-index partial derivatives and Leibniz rule**: `MvPolynomial.totalDegree_multiPDeriv_le`,
  `MvPolynomial.multiPDeriv_eq_zero_of_totalDegree_lt`, `MvPolynomial.multiPDeriv_C`,
  `MvPolynomial.multiPDeriv_eq_C_of_totalDegree_le`, `MvPolynomial.multiPDeriv_mul`.
* **Raising operators and correlated Hermite polynomials**: `MvPolynomial.precisionLinearForm`,
  `MvPolynomial.hermiteRaise`, `MvPolynomial.hermiteRaise_comm_sub`,
  `MvPolynomial.hermiteRaise_comm`, `MvPolynomial.commute_hermiteRaise`,
  `MvPolynomial.commute_hermiteRaise_iff_isSymm`, `MvPolynomial.pderiv_hermiteRaise`,
  `MvPolynomial.totalDegree_hermiteRaise_le`, `MvPolynomial.hermiteRaiseOp`,
  `MvPolynomial.correlatedHermite`.
* **Recurrence, derivatives, degree bounds, and sum-of-indices**:
  `MvPolynomial.correlatedHermite_zero`, `MvPolynomial.correlatedHermite_single_one`,
  `MvPolynomial.correlatedHermite_add_single`, `MvPolynomial.correlatedHermite_eq_sub_pderiv`,
  `MvPolynomial.pderiv_correlatedHermite`, `MvPolynomial.totalDegree_correlatedHermite_le`,
  `MvPolynomial.coeff_aeval_precisionLinearForm_inv_correlatedHermite`,
  `MvPolynomial.correlatedHermite_ne_zero`, `MvPolynomial.totalDegree_correlatedHermite`,
  `MvPolynomial.multiPDeriv_correlatedHermite_eq_zero_of_lt`,
  `MvPolynomial.multiPDeriv_correlatedHermite_eq_C_of_eq`,
  `MvPolynomial.correlatedHermite_single_two`, `MvPolynomial.correlatedHermite_single_add_single`,
  `MvPolynomial.correlatedHermite_add`.
* **Diagonal factorization and univariate reduction**:
  `MvPolynomial.correlatedHermite_diagonal`, `MvPolynomial.correlatedHermite_diagonal_sq_single`,
  `MvPolynomial.correlatedHermite_diagonal_sq`, `MvPolynomial.correlatedHermite_one`.
* **Witnesses**: `MvPolynomial.correlatedHermite_not_mul_of_offdiag_ne_zero`,
  `MvPolynomial.hermiteRaise_not_comm_of_not_isSymm`.

## References

* Laura Lyman, *Triple Products of Correlated Multivariate Hermite Polynomials*,
  arXiv:2610.30204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Part 1: Multi-Index Combinatorics -/

namespace Finsupp

section MultiIndexCombinatorics

variable {ι : Type*}

/-- The multi-index binomial coefficient `∏ j, (α j).choose (A j)` for multi-indices
`α A : ι →₀ ℕ`. -/
def multiChoose (α A : ι →₀ ℕ) : ℕ := A.prod fun j k ↦ (α j).choose k

theorem multiChoose_def (α A : ι →₀ ℕ) :
    multiChoose α A = A.prod fun j k ↦ (α j).choose k := rfl

@[simp, grind =] theorem multiChoose_zero_right (α : ι →₀ ℕ) : multiChoose α 0 = 1 := rfl

@[simp, grind =] theorem multiChoose_self (α : ι →₀ ℕ) : multiChoose α α = 1 :=
  Finset.prod_eq_one fun _ _ ↦ Nat.choose_self _

/-- The multi-index binomial coefficient `multiChoose α A` vanishes whenever `¬ A ≤ α`. -/
theorem multiChoose_eq_zero {α A : ι →₀ ℕ} (h : ¬ A ≤ α) : multiChoose α A = 0 :=
  prod_choose_eq_zero_iff.mpr h

/-- Pascal's rule in coordinate `i` for `multiChoose`. -/
theorem multiChoose_add_single (α A : ι →₀ ℕ) (i : ι) :
    multiChoose (α + single i 1) A =
      multiChoose α A + if A i = 0 then 0 else multiChoose α (A - single i 1) :=
  prod_choose_add_single α A i

/-- Symmetry of multi-index binomial coefficients: `multiChoose α (α - A) = multiChoose α A`
for `A ≤ α`. -/
theorem multiChoose_sub_self {α A : ι →₀ ℕ} (h : A ≤ α) :
    multiChoose α (α - A) = multiChoose α A := by
  rw [multiChoose_def, multiChoose_def,
    prod_of_support_subset _ support_tsub _ (fun _ _ ↦ Nat.choose_zero_right _),
    prod_of_support_subset _ (support_mono h) _ (fun _ _ ↦ Nat.choose_zero_right _)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [tsub_apply, Nat.choose_symm (h j)]

@[simp, grind =] theorem multiChoose_single (α : ι →₀ ℕ) (i : ι) (k : ℕ) :
    multiChoose α (single i k) = (α i).choose k :=
  prod_single_index (Nat.choose_zero_right _)

@[grind =] theorem multiChoose_single_single [DecidableEq ι] (i j : ι) (m k : ℕ) :
    multiChoose (single i m) (single j k) = (if i = j then m else 0).choose k := by
  simp [single_apply, eq_comm]

/-- The multi-index factorial `∏ j, (α j)!` of a finitely supported multi-index `α : ι →₀ ℕ`. -/
def multiFactorial (α : ι →₀ ℕ) : ℕ := α.prod fun _ k ↦ k.factorial

theorem multiFactorial_def (α : ι →₀ ℕ) :
    multiFactorial α = α.prod fun _ k ↦ k.factorial := rfl

@[simp, grind =] theorem multiFactorial_zero : multiFactorial (0 : ι →₀ ℕ) = 1 := rfl

@[simp, grind =] theorem multiFactorial_single (i : ι) (k : ℕ) :
    multiFactorial (single i k) = k.factorial :=
  prod_single_index Nat.factorial_zero

/-- Every multi-index factorial is strictly positive. -/
theorem multiFactorial_pos (α : ι →₀ ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Factorial identity for multi-index binomial coefficients: for `A ≤ α`,
`multiChoose α A * multiFactorial A * multiFactorial (α - A) = multiFactorial α`. -/
theorem multiChoose_mul_multiFactorial {α A : ι →₀ ℕ} (h : A ≤ α) :
    multiChoose α A * multiFactorial A * multiFactorial (α - A) = multiFactorial α := by
  rw [multiChoose_def, multiFactorial_def, multiFactorial_def, multiFactorial_def,
    prod_of_support_subset A (support_mono h) (fun j k ↦ (α j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    prod_of_support_subset A (support_mono h) (fun _ k ↦ k.factorial)
      (fun _ _ ↦ Nat.factorial_zero),
    prod_of_support_subset (α - A) support_tsub (fun _ k ↦ k.factorial)
      (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [tsub_apply, Nat.choose_mul_factorial_mul_factorial (h j)]

/-- Subtracting a smaller multi-index subtracts total degrees:
`(α - A).degree = α.degree - A.degree` for `A ≤ α`. -/
theorem degree_tsub {α A : ι →₀ ℕ} (h : A ≤ α) :
    (α - A).degree = α.degree - A.degree := by
  have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
  rw [map_add] at hdeg; omega

end MultiIndexCombinatorics

end Finsupp

/-! ### Part 1 (continued): Multi-Index Partial Derivatives and Leibniz Rule -/

namespace MvPolynomial

section MultiPDerivLeibniz

variable {ι R : Type*} [CommSemiring R]

/-- Applying `multiPDeriv α` lowers the total degree by at least `α.degree`. -/
theorem totalDegree_multiPDeriv_le (α : ι →₀ ℕ) (f : MvPolynomial ι R) :
    (multiPDeriv α f).totalDegree ≤ f.totalDegree - α.degree := by
  induction α using Finsupp.induction generalizing f with
  | zero => simp
  | single_add i k β _ _ ih =>
    rw [multiPDeriv_add, multiPDeriv_single, map_add, Finsupp.degree_single]
    have h1 := totalDegree_iterate_pderiv_le i k (multiPDeriv β f)
    have h2 := ih f; omega

/-- Any multi-index partial derivative of order strictly exceeding `f.totalDegree` vanishes. -/
theorem multiPDeriv_eq_zero_of_totalDegree_lt {α : ι →₀ ℕ} {f : MvPolynomial ι R}
    (h : f.totalDegree < α.degree) : multiPDeriv α f = 0 := by
  classical
  ext m; rw [coeff_multiPDeriv]
  have hcoeff : f.coeff (m + α) = 0 := by
    by_contra hne
    have hdeg : (m + α).degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
    rw [map_add] at hdeg; omega
  simp [hcoeff]

/-- Every nonzero multi-index partial derivative kills constant polynomials. -/
theorem multiPDeriv_C {α : ι →₀ ℕ} (hα : α ≠ 0) (c : R) : multiPDeriv α (C c) = 0 := by
  rw [multiPDeriv_apply, hasseDeriv_C hα, smul_zero]

/-- If `f.totalDegree ≤ α.degree`, then `multiPDeriv α f` is a constant polynomial equal to its
constant term `C ((multiPDeriv α f).coeff 0)`. -/
theorem multiPDeriv_eq_C_of_totalDegree_le {α : ι →₀ ℕ} {f : MvPolynomial ι R}
    (h : f.totalDegree ≤ α.degree) :
    multiPDeriv α f = C ((multiPDeriv α f).coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero ((totalDegree_multiPDeriv_le α f).trans (Nat.sub_eq_zero_of_le h).le))

private lemma finset_Iic_add_single_sum [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (α : ι →₀ ℕ) (i : ι) (g : (ι →₀ ℕ) → M) :
    (∑ A ∈ Finset.Iic (α + Finsupp.single i 1), g A) =
      (∑ A ∈ Finset.Iic α, g A) +
        ∑ B ∈ (Finset.Iic α).filter (fun B ↦ B i = α i), g (B + Finsupp.single i 1) := by
  have hdisj : Disjoint (Finset.Iic α)
      (((Finset.Iic α).filter (fun B ↦ B i = α i)).image (· + Finsupp.single i 1)) := by
    rw [Finset.disjoint_left]; intro A hA1 hA2
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA2
    have hi := (Finset.mem_Iic.mp hA1) i; simp [(Finset.mem_filter.mp hB).2] at hi
  have hunion : Finset.Iic (α + Finsupp.single i 1) = Finset.Iic α ∪
      ((Finset.Iic α).filter (fun B ↦ B i = α i)).image (· + Finsupp.single i 1) := by
    ext A; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · by_cases hi : A i ≤ α i
      · exact Or.inl fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · exact hi
          · simpa [Finsupp.single_eq_of_ne hji] using hA j
      · have hAi : A i = α i + 1 := by
          have h1 := hA i; simp only [add_apply, Finsupp.single_eq_same] at h1; omega
        refine Or.inr ⟨A - Finsupp.single i 1, ⟨fun j ↦ ?_, by simp [hAi]⟩,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))⟩
        rcases eq_or_ne j i with rfl | hji
        · simp [hAi]
        · simpa [Finsupp.single_eq_of_ne hji] using hA j
    · rintro (hA | ⟨B, ⟨hB, _⟩, rfl⟩)
      · exact hA.trans le_self_add
      · exact add_le_add_left hB _
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]

private lemma sum_Iic_shift_add_single [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (α : ι →₀ ℕ) (i : ι) (F : (ι →₀ ℕ) → M) :
    (∑ A ∈ Finset.Iic (α + Finsupp.single i 1), if A i = 0 then 0 else F (A - Finsupp.single i 1)) =
      ∑ B ∈ Finset.Iic α, F B := by
  have hite : (∑ A ∈ Finset.Iic (α + Finsupp.single i 1),
        if A i = 0 then 0 else F (A - Finsupp.single i 1)) =
      ∑ A ∈ Finset.Iic (α + Finsupp.single i 1),
        if A i ≠ 0 then F (A - Finsupp.single i 1) else 0 :=
    Finset.sum_congr rfl fun A _ ↦ by by_cases h : A i = 0 <;> simp [h]
  rw [hite, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun A ↦ A - Finsupp.single i 1)
    (fun A hA ↦ ?_) (fun A1 hA1 A2 hA2 heq ↦ ?_)
    (fun B hB ↦ ⟨B + Finsupp.single i 1, by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨add_le_add_left (Finset.mem_Iic.mp (Finset.mem_coe.mp hB)) _, by simp⟩, by simp⟩)
    (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter, Finset.mem_Iic] at hA
    refine Finset.mem_Iic.mpr fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · have := hA.1 j
      simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same] at this ⊢; omega
    · simpa [Finsupp.single_eq_of_ne hji] using hA.1 j
  · rw [Finset.mem_coe, Finset.mem_filter] at hA1 hA2; dsimp only at heq
    rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hA1.2)),
      ← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hA2.2)), heq]

private lemma finsupp_tsub_tsub_single {α A : ι →₀ ℕ} {i : ι} (hAi : A i ≠ 0) :
    α - (A - Finsupp.single i 1) = α + Finsupp.single i 1 - A := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same]; omega
  · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, add_apply,
      Finsupp.single_eq_of_ne hji, tsub_zero, add_zero]

private lemma sum_Iic_add_single_of_zero_above [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (α : ι →₀ ℕ) (i : ι) (g : (ι →₀ ℕ) → M) (h0 : ∀ A, ¬ A ≤ α → g A = 0) :
    ∑ A ∈ Finset.Iic (α + Finsupp.single i 1), g A = ∑ A ∈ Finset.Iic α, g A := by
  rw [finset_Iic_add_single_sum]
  suffices h : ∑ B ∈ (Finset.Iic α).filter (fun B ↦ B i = α i), g (B + Finsupp.single i 1) = 0 by
    rw [h, add_zero]
  refine Finset.sum_eq_zero fun B hB ↦ h0 _ fun hle ↦ ?_
  have := hle i; simp [(Finset.mem_filter.mp hB).2] at this

private lemma multiPDeriv_mul_add_single [DecidableEq ι] (α : ι →₀ ℕ) (i : ι)
    (f g : MvPolynomial ι R)
    (ih : multiPDeriv α (f * g) =
      ∑ A ∈ Finset.Iic α, Finsupp.multiChoose α A • (multiPDeriv A f * multiPDeriv (α - A) g)) :
    multiPDeriv (α + Finsupp.single i 1) (f * g) =
      ∑ A ∈ Finset.Iic (α + Finsupp.single i 1),
        Finsupp.multiChoose (α + Finsupp.single i 1) A •
          (multiPDeriv A f * multiPDeriv (α + Finsupp.single i 1 - A) g) := by
  rw [add_comm α (Finsupp.single i 1), multiPDeriv_add, multiPDeriv_single_one, ih, map_sum,
    add_comm (Finsupp.single i 1) α]
  have hterm : ∀ A ∈ Finset.Iic α,
      pderiv i (Finsupp.multiChoose α A • (multiPDeriv A f * multiPDeriv (α - A) g)) =
        Finsupp.multiChoose α A • (multiPDeriv (A + Finsupp.single i 1) f * multiPDeriv (α - A) g) +
        Finsupp.multiChoose α A •
          (multiPDeriv A f * multiPDeriv (α + Finsupp.single i 1 - A) g) := fun A hA ↦ by
    rw [map_nsmul, pderiv_mul, ← multiPDeriv_single_one i (multiPDeriv A f), ← multiPDeriv_add,
      add_comm (Finsupp.single i 1) A, ← multiPDeriv_single_one i (multiPDeriv (α - A) g),
      ← multiPDeriv_add, add_comm (Finsupp.single i 1) (α - A),
      tsub_add_eq_add_tsub (Finset.mem_Iic.mp hA), smul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hrhs : (∑ A ∈ Finset.Iic (α + Finsupp.single i 1),
        Finsupp.multiChoose (α + Finsupp.single i 1) A •
          (multiPDeriv A f * multiPDeriv (α + Finsupp.single i 1 - A) g)) =
      (∑ A ∈ Finset.Iic (α + Finsupp.single i 1), Finsupp.multiChoose α A •
          (multiPDeriv A f * multiPDeriv (α + Finsupp.single i 1 - A) g)) +
      (∑ A ∈ Finset.Iic (α + Finsupp.single i 1), if A i = 0 then 0 else
        Finsupp.multiChoose α (A - Finsupp.single i 1) •
          (multiPDeriv A f * multiPDeriv (α + Finsupp.single i 1 - A) g)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finsupp.multiChoose_add_single, add_smul]; split_ifs <;> simp
  rw [hrhs, add_comm]; congr 1
  · exact (sum_Iic_add_single_of_zero_above α i _ fun A hA ↦ by
      rw [Finsupp.multiChoose_eq_zero hA, zero_smul]).symm
  · rw [← sum_Iic_shift_add_single α i fun B ↦
      Finsupp.multiChoose α B • (multiPDeriv (B + Finsupp.single i 1) f * multiPDeriv (α - B) g)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs with hAi
    · rfl
    · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hAi)),
        finsupp_tsub_tsub_single hAi]

/-- **Multi-index Leibniz rule** for `MvPolynomial.multiPDeriv` over any commutative semiring `R`.
-/
theorem multiPDeriv_mul [DecidableEq ι] (α : ι →₀ ℕ) (f g : MvPolynomial ι R) :
    multiPDeriv α (f * g) =
      ∑ A ∈ Finset.Iic α,
        Finsupp.multiChoose α A • (multiPDeriv A f * multiPDeriv (α - A) g) := by
  refine Finsupp.induction_add_single_one α ?_ (fun i β ih ↦ multiPDeriv_mul_add_single β i f g ih)
  rw [show Finset.Iic (0 : ι →₀ ℕ) = {0} from by ext x; simp]; simp

end MultiPDerivLeibniz

/-! ### Part 2: Algebraic Correlated Multivariate Hermite Polynomials -/

section CorrelatedHermite

variable {ι R : Type*} [CommRing R]

/-- The `i`-th precision linear form `L_i(X) = ∑ j, P i j * X j` associated to a precision matrix
`P : Matrix ι ι R`. -/
noncomputable def precisionLinearForm [Fintype ι] (P : Matrix ι ι R) (i : ι) : MvPolynomial ι R :=
  ∑ j : ι, C (P i j) * X j

theorem precisionLinearForm_def [Fintype ι] (P : Matrix ι ι R) (i : ι) :
    precisionLinearForm P i = ∑ j : ι, C (P i j) * X j := rfl

@[simp, grind =] theorem eval_precisionLinearForm [Fintype ι] (P : Matrix ι ι R) (i : ι)
    (x : ι → R) : eval x (precisionLinearForm P i) = ∑ j : ι, P i j * x j := by
  simp [precisionLinearForm_def]

@[simp, grind =] theorem pderiv_precisionLinearForm [Fintype ι] (P : Matrix ι ι R) (i j : ι) :
    pderiv j (precisionLinearForm P i) = C (P i j) := by
  classical
  rw [precisionLinearForm_def, map_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; rw [pderiv_C_mul, pderiv_X_of_ne hkj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every precision linear form has total degree at most `1`. -/
theorem totalDegree_precisionLinearForm_le [Fintype ι] (P : Matrix ι ι R) (i : ι) :
    (precisionLinearForm P i).totalDegree ≤ 1 := by
  rw [precisionLinearForm_def]
  refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans ?_
  have hX : (X j : MvPolynomial ι R).totalDegree ≤ 1 := by
    rw [X]; exact (totalDegree_monomial_le (Finsupp.single j 1) (1 : R)).trans (by simp)
  simpa using hX

/-- The `i`-th Hermite raising operator `R_i(f) = L_i * f - ∂_i f` associated to a precision matrix
`P : Matrix ι ι R`, as an `R`-linear endomorphism of `MvPolynomial ι R`. -/
noncomputable def hermiteRaise [Fintype ι] (P : Matrix ι ι R) (i : ι) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  LinearMap.mulLeft R (precisionLinearForm P i) - (pderiv i).toLinearMap

theorem hermiteRaise_def [Fintype ι] (P : Matrix ι ι R) (i : ι) :
    hermiteRaise P i = LinearMap.mulLeft R (precisionLinearForm P i) - (pderiv i).toLinearMap :=
  rfl

@[simp, grind =] theorem hermiteRaise_apply [Fintype ι] (P : Matrix ι ι R) (i : ι)
    (f : MvPolynomial ι R) :
    hermiteRaise P i f = precisionLinearForm P i * f - pderiv i f := rfl

/-- Commutator of `pderiv j` with `hermiteRaise P i`: `[∂_j, R_i](f) = P i j * f`. -/
theorem pderiv_hermiteRaise [Fintype ι] (P : Matrix ι ι R) (i j : ι) (f : MvPolynomial ι R) :
    pderiv j (hermiteRaise P i f) = hermiteRaise P i (pderiv j f) + C (P i j) * f := by
  rw [hermiteRaise_apply, hermiteRaise_apply, map_sub, pderiv_mul, pderiv_precisionLinearForm,
    pderiv_comm j i f]; ring

/-- Commutator of two Hermite raising operators:
`[R_i(P), R_j(P)](f) = C (P i j - P j i) * f`. -/
theorem hermiteRaise_comm_sub [Fintype ι] (P : Matrix ι ι R) (i j : ι) (f : MvPolynomial ι R) :
    hermiteRaise P i (hermiteRaise P j f) - hermiteRaise P j (hermiteRaise P i f) =
      C (P i j - P j i) * f := by
  simp only [hermiteRaise_apply, map_sub, pderiv_mul, pderiv_precisionLinearForm]
  rw [pderiv_comm i j f]; ring

/-- For a symmetric precision matrix `P`, the raising operators `hermiteRaise P i` and
`hermiteRaise P j` commute pairwise on every polynomial. -/
theorem hermiteRaise_comm [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm) (i j : ι)
    (f : MvPolynomial ι R) :
    hermiteRaise P i (hermiteRaise P j f) = hermiteRaise P j (hermiteRaise P i f) :=
  sub_eq_zero.mp (by rw [hermiteRaise_comm_sub, hP.apply j i, sub_self, map_zero, zero_mul])

/-- For a symmetric precision matrix `P`, `hermiteRaise P i` and `hermiteRaise P j` commute in
`Module.End R (MvPolynomial ι R)`. -/
theorem commute_hermiteRaise [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm) (i j : ι) :
    Commute (hermiteRaise P i) (hermiteRaise P j) :=
  LinearMap.ext fun f ↦ hermiteRaise_comm hP i j f

/-- The Hermite raising operators `hermiteRaise P i` pairwise commute if and only if `P` is
symmetric. -/
theorem commute_hermiteRaise_iff_isSymm [Fintype ι] {P : Matrix ι ι R} :
    (∀ i j : ι, Commute (hermiteRaise P i) (hermiteRaise P j)) ↔ P.IsSymm := by
  refine ⟨fun h ↦ Matrix.IsSymm.ext fun i j ↦ ?_, fun hP i j ↦ commute_hermiteRaise hP i j⟩
  have h1 : hermiteRaise P j (hermiteRaise P i 1) = hermiteRaise P i (hermiteRaise P j 1) :=
    LinearMap.congr_fun (h j i) 1
  have hsub := hermiteRaise_comm_sub P j i 1
  rw [h1, sub_self, mul_one, ← C_0] at hsub
  exact sub_eq_zero.mp (C_injective ι R hsub.symm)

/-- Applying `hermiteRaise P i` increases `totalDegree` by at most `1`. -/
theorem totalDegree_hermiteRaise_le [Fintype ι] (P : Matrix ι ι R) (i : ι) (f : MvPolynomial ι R) :
    (hermiteRaise P i f).totalDegree ≤ f.totalDegree + 1 := by
  rw [hermiteRaise_apply]
  refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_pderiv_le i f).trans (by omega)))
  exact (totalDegree_mul _ _).trans (by linarith [totalDegree_precisionLinearForm_le P i])

/-- Multi-index raising operator `R^α = ∏_{i ∈ supp(α)} R_i^{α_i}` for a symmetric precision
matrix `P : Matrix ι ι R` (defined as `0` when `¬ P.IsSymm`). -/
noncomputable def hermiteRaiseOp [Fintype ι] (P : Matrix ι ι R) (α : ι →₀ ℕ) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  @dite _ P.IsSymm (Classical.propDecidable _)
    (fun hP ↦ α.support.noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i))
      (fun i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (α i) |>.pow_right (α j)))
    (fun _ ↦ 0)

theorem hermiteRaiseOp_def [Fintype ι] (P : Matrix ι ι R) (α : ι →₀ ℕ) :
    hermiteRaiseOp P α =
      @dite _ P.IsSymm (Classical.propDecidable _)
        (fun hP ↦ α.support.noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i))
          (fun i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (α i) |>.pow_right (α j)))
        (fun _ ↦ 0) := rfl

private lemma hermiteRaiseOp_eq_noncommProd_univ [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α : ι →₀ ℕ) :
    hermiteRaiseOp P α =
      Finset.univ.noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i))
        (fun i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (α i) |>.pow_right (α j)) := by
  classical
  rw [hermiteRaiseOp_def, dite_eq_left hP]
  have hcomm : ∀ s : Finset ι, (s : Set ι).Pairwise
      (Function.onFun Commute fun i ↦ (hermiteRaise P i) ^ (α i)) :=
    fun _ i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (α i) |>.pow_right (α j)
  have hrest : (Finset.univ \ α.support).noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i))
      (hcomm _) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ (hcomm _) 1 fun i hi ↦ by
      rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2, pow_zero]).trans (one_pow _)
  have hcongr := Finset.noncommProd_congr
    (Finset.union_sdiff_of_subset (Finset.subset_univ α.support)).symm
    (fun _ _ ↦ rfl) (hcomm Finset.univ)
  have hunion := Finset.noncommProd_union_of_disjoint
    (Finset.disjoint_sdiff (s := α.support) (t := Finset.univ))
    (fun i ↦ (hermiteRaise P i) ^ (α i)) (hcomm _)
  calc
    _ = α.support.noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i)) (hcomm _) * 1 := (mul_one _).symm
    _ = α.support.noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i)) (hcomm _) *
          (Finset.univ \ α.support).noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i)) (hcomm _) :=
        by rw [hrest]
    _ = Finset.univ.noncommProd (fun i ↦ (hermiteRaise P i) ^ (α i)) (hcomm _) :=
        hunion.symm.trans hcongr.symm

@[simp, grind =] theorem hermiteRaiseOp_zero [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm) :
    hermiteRaiseOp P 0 = 1 := by
  rw [hermiteRaiseOp_def, dite_eq_left hP]; simp

/-- Multi-index raising operators compose additively in the multi-index when `P` is symmetric. -/
theorem hermiteRaiseOp_add [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm) (α β : ι →₀ ℕ) :
    hermiteRaiseOp P (α + β) = (hermiteRaiseOp P α).comp (hermiteRaiseOp P β) := by
  change hermiteRaiseOp P (α + β) = hermiteRaiseOp P α * hermiteRaiseOp P β
  rw [hermiteRaiseOp_eq_noncommProd_univ hP (α + β), hermiteRaiseOp_eq_noncommProd_univ hP α,
    hermiteRaiseOp_eq_noncommProd_univ hP β]
  have hmul := Finset.noncommProd_mul_distrib (s := (Finset.univ : Finset ι))
    (f := fun i ↦ (hermiteRaise P i) ^ (α i)) (g := fun i ↦ (hermiteRaise P i) ^ (β i))
    (fun i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (α i) |>.pow_right (α j))
    (fun i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (β i) |>.pow_right (β j))
    (fun i _ j _ _ ↦ (commute_hermiteRaise hP i j).pow_left (β i) |>.pow_right (α j))
  exact (Finset.noncommProd_congr rfl
    (fun i _ ↦ by rw [Pi.mul_apply, add_apply, pow_add]) _).trans hmul

@[simp, grind =] theorem hermiteRaiseOp_single [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (i : ι) (k : ℕ) : hermiteRaiseOp P (Finsupp.single i k) = (hermiteRaise P i) ^ k := by
  rw [hermiteRaiseOp_def, dite_eq_left hP]
  by_cases hk : k = 0
  · subst hk; simp
  · have hcongr := Finset.noncommProd_congr (Finsupp.support_single i hk)
      (f := fun j ↦ (hermiteRaise P j) ^ (Finsupp.single i k j))
      (g := fun j ↦ (hermiteRaise P j) ^ (Finsupp.single i k j)) (fun _ _ ↦ rfl)
      (fun a _ b _ _ ↦ (commute_hermiteRaise hP a b).pow_left _ |>.pow_right _)
    exact hcongr.trans (by rw [Finset.noncommProd_singleton, Finsupp.single_eq_same])

/-- Algebraic correlated multivariate Hermite polynomial `H_α(X; P) := R^α(1)` associated to a
precision matrix `P : Matrix ι ι R` and multi-index `α : ι →₀ ℕ`. -/
noncomputable def correlatedHermite [Fintype ι] (P : Matrix ι ι R) (α : ι →₀ ℕ) :
    MvPolynomial ι R :=
  hermiteRaiseOp P α 1

theorem correlatedHermite_def [Fintype ι] (P : Matrix ι ι R) (α : ι →₀ ℕ) :
    correlatedHermite P α = hermiteRaiseOp P α 1 := rfl

@[simp, grind =] theorem correlatedHermite_zero [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm) :
    correlatedHermite P 0 = 1 := by
  rw [correlatedHermite_def, hermiteRaiseOp_zero hP]; rfl

@[simp, grind =] theorem correlatedHermite_single_one [Fintype ι] {P : Matrix ι ι R}
    (hP : P.IsSymm) (i : ι) :
    correlatedHermite P (Finsupp.single i 1) = precisionLinearForm P i := by
  rw [correlatedHermite_def, hermiteRaiseOp_single hP, pow_one, hermiteRaise_apply, mul_one,
    pderiv_one, sub_zero]

/-- Raising recurrence for correlated Hermite polynomials:
`H_{α + e_i} = L_i * H_α - ∂_i H_α`. -/
theorem correlatedHermite_add_single [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α : ι →₀ ℕ) (i : ι) :
    correlatedHermite P (α + Finsupp.single i 1) =
      precisionLinearForm P i * correlatedHermite P α - pderiv i (correlatedHermite P α) := by
  rw [correlatedHermite_def, add_comm, hermiteRaiseOp_add hP, LinearMap.comp_apply,
    hermiteRaiseOp_single hP, pow_one, hermiteRaise_apply, ← correlatedHermite_def]

/-- Lowered recurrence for correlated Hermite polynomials when `0 < α i`:
`H_α = H_{α - e_i} * H_{e_i} - ∂_i H_{α - e_i}`. -/
theorem correlatedHermite_eq_sub_pderiv [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    {α : ι →₀ ℕ} {i : ι} (hi : 0 < α i) :
    correlatedHermite P α =
      correlatedHermite P (α - Finsupp.single i 1) * correlatedHermite P (Finsupp.single i 1) -
        pderiv i (correlatedHermite P (α - Finsupp.single i 1)) := by
  have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hi
  conv_lhs => rw [← tsub_add_cancel_of_le hle]
  rw [correlatedHermite_add_single hP, correlatedHermite_single_one hP, mul_comm]

/-- Partial derivative identity for correlated Hermite polynomials:
`∂_j H_α = ∑ i, α_i • (C (P i j) * H_{α - e_i})`. -/
theorem pderiv_correlatedHermite [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α : ι →₀ ℕ) (j : ι) :
    pderiv j (correlatedHermite P α) =
      ∑ i : ι, (α i : R) • (C (P i j) * correlatedHermite P (α - Finsupp.single i 1)) := by
  classical
  induction α using Finsupp.induction_add_single_one with
  | zero => simp [correlatedHermite_zero hP]
  | add_single_one k γ ihm =>
    rw [correlatedHermite_add_single hP, ← hermiteRaise_apply, pderiv_hermiteRaise, ihm, map_sum]
    have hterm : ∀ i : ι,
        hermiteRaise P k ((γ i : R) • (C (P i j) * correlatedHermite P (γ - Finsupp.single i 1))) =
          (γ i : R) • (C (P i j) *
            correlatedHermite P (γ + Finsupp.single k 1 - Finsupp.single i 1)) := fun i ↦ by
      by_cases hγi : γ i = 0
      · simp [hγi]
      · have hle : Finsupp.single i 1 ≤ γ :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hγi)
        rw [map_smul, hermiteRaise_apply, pderiv_C_mul, ← mul_assoc,
          mul_comm (precisionLinearForm P k) (C (P i j)), mul_assoc, ← mul_sub,
          ← correlatedHermite_add_single hP, (tsub_add_eq_add_tsub hle).symm]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hsplit : ∀ i : ι,
        (((γ + Finsupp.single k 1 : ι →₀ ℕ) i : ℕ) : R) •
          (C (P i j) * correlatedHermite P (γ + Finsupp.single k 1 - Finsupp.single i 1)) =
        (γ i : R) •
          (C (P i j) * correlatedHermite P (γ + Finsupp.single k 1 - Finsupp.single i 1)) +
        (((Finsupp.single k 1 : ι →₀ ℕ) i : ℕ) : R) •
          (C (P i j) * correlatedHermite P (γ + Finsupp.single k 1 - Finsupp.single i 1)) :=
      fun i ↦ by rw [add_apply, Nat.cast_add, add_smul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; rw [Finsupp.single_eq_of_ne hik, Nat.cast_zero, zero_smul]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'

/-- Total degree bound: `(correlatedHermite P α).totalDegree ≤ α.degree`. -/
theorem totalDegree_correlatedHermite_le [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α : ι →₀ ℕ) :
    (correlatedHermite P α).totalDegree ≤ α.degree := by
  induction α using Finsupp.induction_add_single_one with
  | zero => simp [correlatedHermite_zero hP]
  | add_single_one i β ih =>
    rw [correlatedHermite_add_single hP, ← hermiteRaise_apply, map_add, Finsupp.degree_single]
    exact (totalDegree_hermiteRaise_le P i _).trans (Nat.add_le_add_right ih 1)

private lemma aeval_precisionLinearForm_inv [Fintype ι] [DecidableEq ι] {P : Matrix ι ι R}
    (hdet : IsUnit P.det) (i : ι) :
    aeval (precisionLinearForm P⁻¹) (precisionLinearForm P i) = X i := by
  rw [precisionLinearForm_def, map_sum]
  simp_rw [map_mul, aeval_C, algebraMap_eq, aeval_X, precisionLinearForm_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ l : ι, (∑ j : ι, C (P i j) * (C (P⁻¹ j l) * X l)) = C ((P * P⁻¹) i l) * X l :=
    fun l ↦ by simp_rw [← mul_assoc, ← map_mul]; rw [← Finset.sum_mul, ← map_sum]; rfl
  simp_rw [hterm, Matrix.mul_nonsing_inv P hdet, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli; simp [hli.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Leading-degree coefficients of `correlatedHermite P α` under the inverse linear change of
variables `X ↦ precisionLinearForm P⁻¹`: for every `β` with `α.degree ≤ β.degree`, the
`β`-coefficient equals `1` when `β = α` and `0` otherwise. -/
theorem coeff_aeval_precisionLinearForm_inv_correlatedHermite [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι R} (hP : P.IsSymm) (hdet : IsUnit P.det) (α : ι →₀ ℕ) {β : ι →₀ ℕ}
    (hdeg : α.degree ≤ β.degree) :
    (aeval (precisionLinearForm P⁻¹) (correlatedHermite P α)).coeff β =
      if β = α then 1 else 0 := by
  suffices h : ∀ d : ℕ, ∀ α : ι →₀ ℕ, α.degree = d → ∀ β : ι →₀ ℕ, α.degree ≤ β.degree →
      (aeval (precisionLinearForm P⁻¹) (correlatedHermite P α)).coeff β =
        if β = α then 1 else 0 from h α.degree α rfl β hdeg
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α hα β hdeg
    by_cases hα0 : α = 0
    · subst hα0; rw [correlatedHermite_zero hP, map_one, coeff_one]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
      have hle : Finsupp.single i 1 ≤ α :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      let γ : ι →₀ ℕ := α - Finsupp.single i 1
      have hγ_add : γ + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle
      have hγ_deg : γ.degree + 1 = α.degree := by
        simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hγ_add
      rw [← hγ_add, correlatedHermite_add_single hP, map_sub, map_mul,
        aeval_precisionLinearForm_inv hdet i, AddMonoidAlgebra.coeff_sub, FunLike.coe_sub,
        Pi.sub_apply]
      have hderiv0 :
          (aeval (precisionLinearForm P⁻¹) (pderiv i (correlatedHermite P γ))).coeff β = 0 := by
        rw [pderiv_correlatedHermite hP, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hγj : γ j = 0
        · simp [hγj]
        · have hle' : Finsupp.single j 1 ≤ γ :=
            Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hγj)
          have hsub_deg : (γ - Finsupp.single j 1).degree + 1 = γ.degree := by
            simpa only [map_add, Finsupp.degree_single] using
              congrArg Finsupp.degree (tsub_add_cancel_of_le hle')
          have hne : β ≠ γ - Finsupp.single j 1 := fun heq ↦ by rw [heq] at hdeg; omega
          rw [map_smul, map_mul, aeval_C, algebraMap_eq, AddMonoidAlgebra.coeff_smul,
            FunLike.coe_smul, Pi.smul_apply, coeff_C_mul,
            ih _ (by omega) (γ - Finsupp.single j 1) rfl β (by omega), ite_eq_right hne]
          simp
      rw [hderiv0, sub_zero, coeff_X_mul']
      by_cases hβi : i ∈ β.support
      · have hβle : Finsupp.single i 1 ≤ β :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hβi))
        have hβdeg : (β - Finsupp.single i 1).degree + 1 = β.degree := by
          simpa only [map_add, Finsupp.degree_single] using
            congrArg Finsupp.degree (tsub_add_cancel_of_le hβle)
        rw [ite_eq_left hβi, ih γ.degree (by omega) γ rfl (β - Finsupp.single i 1) (by omega)]
        have hiff : β - Finsupp.single i 1 = γ ↔ β = γ + Finsupp.single i 1 :=
          ⟨fun h ↦ by rw [← h, tsub_add_cancel_of_le hβle],
            fun h ↦ by rw [h, add_tsub_cancel_right]⟩
        simp [hiff]
      · have hne : β ≠ γ + Finsupp.single i 1 := fun heq ↦ by
          have h0 : β i = 0 := Finsupp.notMem_support_iff.mp hβi
          rw [heq] at h0; simp at h0
        rw [ite_eq_right hβi, ite_eq_right hne]

private lemma totalDegree_aeval_le_of_le_one {f : ι → MvPolynomial ι R}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (g : MvPolynomial ι R) :
    (aeval f g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree
      ≤ ∑ i ∈ m.support, m i * 1 := Finset.sum_le_sum fun i _ ↦
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = m.degree := by simp [Finsupp.degree_apply]
    _ ≤ g.totalDegree := le_totalDegree hm

/-- For a symmetric invertible precision matrix `P` over a nontrivial commutative ring, every
correlated multivariate Hermite polynomial `correlatedHermite P α` is nonzero. -/
theorem correlatedHermite_ne_zero [Fintype ι] [DecidableEq ι] [Nontrivial R]
    {P : Matrix ι ι R} (hP : P.IsSymm) (hdet : IsUnit P.det) (α : ι →₀ ℕ) :
    correlatedHermite P α ≠ 0 := fun h0 ↦ by
  have hc := coeff_aeval_precisionLinearForm_inv_correlatedHermite hP hdet α le_rfl
  simp [h0] at hc

/-- For a symmetric invertible precision matrix `P` over a nontrivial commutative ring,
`correlatedHermite P α` has exact total degree `α.degree`. -/
theorem totalDegree_correlatedHermite [Fintype ι] [DecidableEq ι] [Nontrivial R]
    {P : Matrix ι ι R} (hP : P.IsSymm) (hdet : IsUnit P.det) (α : ι →₀ ℕ) :
    (correlatedHermite P α).totalDegree = α.degree := by
  refine le_antisymm (totalDegree_correlatedHermite_le hP α) ?_
  have hmem : α ∈ (aeval (precisionLinearForm P⁻¹) (correlatedHermite P α)).support := by
    rw [mem_support_iff,
      coeff_aeval_precisionLinearForm_inv_correlatedHermite hP hdet α le_rfl, ite_eq_left rfl]
    exact one_ne_zero
  exact (le_totalDegree hmem).trans
    (totalDegree_aeval_le_of_le_one (totalDegree_precisionLinearForm_le P⁻¹) _)

/-- Any multi-index partial derivative of order strictly larger than `α.degree` annihilates
`correlatedHermite P α`. -/
theorem multiPDeriv_correlatedHermite_eq_zero_of_lt [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    {α β : ι →₀ ℕ} (h : α.degree < β.degree) :
    multiPDeriv β (correlatedHermite P α) = 0 :=
  multiPDeriv_eq_zero_of_totalDegree_lt ((totalDegree_correlatedHermite_le hP α).trans_lt h)

/-- Any multi-index partial derivative of order equal to `α.degree` sends `correlatedHermite P α`
to a constant polynomial. -/
theorem multiPDeriv_correlatedHermite_eq_C_of_eq [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    {α β : ι →₀ ℕ} (h : α.degree = β.degree) :
    multiPDeriv β (correlatedHermite P α) = C ((multiPDeriv β (correlatedHermite P α)).coeff 0) :=
  multiPDeriv_eq_C_of_totalDegree_le ((totalDegree_correlatedHermite_le hP α).trans h.le)

/-- Explicit quadratic formula on a repeated coordinate:
`H_{2 e_i} = L_i^2 - P_{i, i}`. -/
theorem correlatedHermite_single_two [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm) (i : ι) :
    correlatedHermite P (Finsupp.single i 2) = precisionLinearForm P i ^ 2 - C (P i i) := by
  rw [show Finsupp.single i 2 = Finsupp.single i 1 + Finsupp.single i 1 by
    rw [← Finsupp.single_add], correlatedHermite_add_single hP, correlatedHermite_single_one hP,
    pderiv_precisionLinearForm, sq]

/-- Explicit quadratic formula on two coordinates:
`H_{e_i + e_j} = L_i * L_j - P_{i, j}`. -/
theorem correlatedHermite_single_add_single [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (i j : ι) :
    correlatedHermite P (Finsupp.single i 1 + Finsupp.single j 1) =
      precisionLinearForm P i * precisionLinearForm P j - C (P i j) := by
  rw [add_comm, correlatedHermite_add_single hP, correlatedHermite_single_one hP,
    pderiv_precisionLinearForm, mul_comm, hP.apply i j]

/-- Evaluation formula for `correlatedHermite P (Finsupp.single i 1)`. -/
@[grind =] theorem eval_correlatedHermite_single_one [Fintype ι] {P : Matrix ι ι R}
    (hP : P.IsSymm) (i : ι) (x : ι → R) :
    eval x (correlatedHermite P (Finsupp.single i 1)) = ∑ j : ι, P i j * x j := by
  rw [correlatedHermite_single_one hP, eval_precisionLinearForm]

/-- Evaluation formula for `correlatedHermite P (Finsupp.single i 2)`. -/
theorem eval_correlatedHermite_single_two [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (i : ι) (x : ι → R) :
    eval x (correlatedHermite P (Finsupp.single i 2)) = (∑ j : ι, P i j * x j) ^ 2 - P i i := by
  rw [correlatedHermite_single_two hP, map_sub, map_pow, eval_precisionLinearForm, eval_C]

/-- Evaluation formula for `correlatedHermite P (Finsupp.single i 1 + Finsupp.single j 1)`. -/
theorem eval_correlatedHermite_single_add_single [Fintype ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (i j : ι) (x : ι → R) :
    eval x (correlatedHermite P (Finsupp.single i 1 + Finsupp.single j 1)) =
      (∑ k : ι, P i k * x k) * (∑ k : ι, P j k * x k) - P i j := by
  rw [correlatedHermite_single_add_single hP, map_sub, map_mul, eval_precisionLinearForm,
    eval_precisionLinearForm, eval_C]

private lemma hermiteRaiseOp_mul_step [Fintype ι] [DecidableEq ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α : ι →₀ ℕ) (i : ι) (f : MvPolynomial ι R)
    (ih : hermiteRaiseOp P α f =
      ∑ q ∈ Finset.Iic α,
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α - q) * multiPDeriv q f)) :
    hermiteRaiseOp P (α + Finsupp.single i 1) f =
      ∑ q ∈ Finset.Iic (α + Finsupp.single i 1),
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose (α + Finsupp.single i 1) q : R)) •
          (correlatedHermite P (α + Finsupp.single i 1 - q) * multiPDeriv q f) := by
  rw [add_comm α (Finsupp.single i 1), hermiteRaiseOp_add hP, LinearMap.comp_apply,
    hermiteRaiseOp_single hP, pow_one, ih, map_sum, add_comm (Finsupp.single i 1) α]
  have hterm : ∀ q ∈ Finset.Iic α,
      hermiteRaise P i (((-1 : R) ^ q.degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α - q) * multiPDeriv q f)) =
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α + Finsupp.single i 1 - q) * multiPDeriv q f) +
        ((-1 : R) ^ (q + Finsupp.single i 1).degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α - q) * multiPDeriv (q + Finsupp.single i 1) f) := fun q hq ↦ by
    rw [map_smul, hermiteRaise_apply, pderiv_mul, ← multiPDeriv_single_one i (multiPDeriv q f),
      ← multiPDeriv_add, add_comm (Finsupp.single i 1) q, map_add, Finsupp.degree_single,
      pow_succ, ← tsub_add_eq_add_tsub (Finset.mem_Iic.mp hq), correlatedHermite_add_single hP]
    simp only [← C_mul', map_mul, map_neg, map_one]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hrhs : (∑ q ∈ Finset.Iic (α + Finsupp.single i 1),
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose (α + Finsupp.single i 1) q : R)) •
          (correlatedHermite P (α + Finsupp.single i 1 - q) * multiPDeriv q f)) =
      (∑ q ∈ Finset.Iic (α + Finsupp.single i 1),
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α + Finsupp.single i 1 - q) * multiPDeriv q f)) +
      (∑ q ∈ Finset.Iic (α + Finsupp.single i 1), if q i = 0 then 0 else
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose α (q - Finsupp.single i 1) : R)) •
          (correlatedHermite P (α + Finsupp.single i 1 - q) * multiPDeriv q f)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finsupp.multiChoose_add_single]; split_ifs <;> simp [mul_add, add_smul]
  rw [hrhs]; congr 1
  · exact (sum_Iic_add_single_of_zero_above α i _ fun q hq ↦ by
      rw [Finsupp.multiChoose_eq_zero hq, Nat.cast_zero, mul_zero, zero_smul]).symm
  · have hshift := sum_Iic_shift_add_single α i fun B ↦
      ((-1 : R) ^ (B + Finsupp.single i 1).degree * (Finsupp.multiChoose α B : R)) •
        (correlatedHermite P (α - B) * multiPDeriv (B + Finsupp.single i 1) f)
    rw [← hshift]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hqi
    · rfl
    · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hqi)),
        finsupp_tsub_tsub_single hqi]

/-- Leibniz expansion of the multi-index raising operator `hermiteRaiseOp P α` applied to an
arbitrary polynomial `f`. -/
theorem hermiteRaiseOp_apply_eq_sum [Fintype ι] [DecidableEq ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α : ι →₀ ℕ) (f : MvPolynomial ι R) :
    hermiteRaiseOp P α f =
      ∑ q ∈ Finset.Iic α,
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α - q) * multiPDeriv q f) := by
  refine Finsupp.induction_add_single_one α ?_ (fun i β ih ↦ hermiteRaiseOp_mul_step hP β i f ih)
  rw [show Finset.Iic (0 : ι →₀ ℕ) = {0} from by ext x; simp]
  simp [hermiteRaiseOp_zero hP, correlatedHermite_zero hP]

/-- **Algebraic sum-of-indices formula** for correlated multivariate Hermite polynomials:
`H_{α + β} = ∑_{q ≤ α} (-1)^|q| * choose(α, q) • (H_{α - q} * ∂^q H_β)`. -/
theorem correlatedHermite_add [Fintype ι] [DecidableEq ι] {P : Matrix ι ι R} (hP : P.IsSymm)
    (α β : ι →₀ ℕ) :
    correlatedHermite P (α + β) =
      ∑ q ∈ Finset.Iic α,
        ((-1 : R) ^ q.degree * (Finsupp.multiChoose α q : R)) •
          (correlatedHermite P (α - q) * multiPDeriv q (correlatedHermite P β)) := by
  rw [correlatedHermite_def, hermiteRaiseOp_add hP, LinearMap.comp_apply,
    ← correlatedHermite_def, hermiteRaiseOp_apply_eq_sum hP]

/-! ### Diagonal Factorization and Univariate Reduction -/

private lemma precisionLinearForm_diagonal [Fintype ι] [DecidableEq ι] (d : ι → R) (i : ι) :
    precisionLinearForm (Matrix.diagonal d) i = C (d i) * X i := by
  rw [precisionLinearForm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne d hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pderiv_correlatedHermite_diagonal_ne [Fintype ι] [DecidableEq ι] (d : ι → R)
    {i j : ι} (hij : j ≠ i) (k : ℕ) :
    pderiv j (correlatedHermite (Matrix.diagonal d) (Finsupp.single i k)) = 0 := by
  rw [pderiv_correlatedHermite (Matrix.isSymm_diagonal d)]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases eq_or_ne l i with rfl | hli
  · rw [Matrix.diagonal_apply_ne d hij.symm, map_zero, zero_mul, smul_zero]
  · rw [Finsupp.single_eq_of_ne hli, Nat.cast_zero, zero_smul]

private lemma hermiteRaise_pow_mul_of_pderiv_zero [Fintype ι] (P : Matrix ι ι R) (i : ι) (k : ℕ)
    (f g : MvPolynomial ι R) (hg : pderiv i g = 0) :
    ((hermiteRaise P i) ^ k) (f * g) = ((hermiteRaise P i) ^ k) f * g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hermiteRaise_apply,
      hermiteRaise_apply, pderiv_mul, hg, mul_zero, add_zero]; ring

/-- For a diagonal precision matrix `Matrix.diagonal d`, the correlated multivariate Hermite
polynomial factors completely into a product of single-coordinate factors. -/
theorem correlatedHermite_diagonal [Fintype ι] [DecidableEq ι] (d : ι → R) (α : ι →₀ ℕ) :
    correlatedHermite (Matrix.diagonal d) α =
      ∏ i : ι, correlatedHermite (Matrix.diagonal d) (Finsupp.single i (α i)) := by
  have hP : (Matrix.diagonal d).IsSymm := Matrix.isSymm_diagonal d
  induction α using Finsupp.induction with
  | zero => simp [correlatedHermite_zero hP]
  | single_add i k β hi hk ih =>
    rw [correlatedHermite_def, hermiteRaiseOp_add hP, LinearMap.comp_apply,
      ← correlatedHermite_def, ih, hermiteRaiseOp_single hP]
    have hβi : β i = 0 := Finsupp.notMem_support_iff.mp hi
    have hprod_split : (∏ j : ι, correlatedHermite (Matrix.diagonal d) (Finsupp.single j (β j))) =
        ∏ j ∈ Finset.univ.erase i,
          correlatedHermite (Matrix.diagonal d) (Finsupp.single j (β j)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hβi, Finsupp.single_zero,
        correlatedHermite_zero hP, one_mul]
    have hpderiv0 : pderiv i (∏ j ∈ Finset.univ.erase i,
          correlatedHermite (Matrix.diagonal d) (Finsupp.single j (β j))) = 0 :=
      Finset.prod_induction _ (fun g ↦ pderiv i g = 0)
        (fun _ _ ha hb ↦ by rw [pderiv_mul, ha, hb, zero_mul, mul_zero, add_zero])
        pderiv_one fun j hj ↦
          pderiv_correlatedHermite_diagonal_ne d (Finset.ne_of_mem_erase hj).symm (β j)
    rw [hprod_split, ← one_mul (∏ j ∈ Finset.univ.erase i, _),
      hermiteRaise_pow_mul_of_pderiv_zero _ i k 1 _ hpderiv0, ← hermiteRaiseOp_single hP,
      ← correlatedHermite_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [add_apply, Finsupp.single_eq_same, hβi, add_zero]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_add])

private lemma pderiv_aeval_intPoly (i : ι) (a : MvPolynomial ι R) (p : Polynomial ℤ) :
    pderiv i (Polynomial.aeval a p) =
      Polynomial.aeval a (Polynomial.derivative p) * pderiv i a := by
  have hint : ∀ n : ℤ, pderiv i (algebraMap ℤ (MvPolynomial ι R) n) = 0 := fun n ↦ by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial ι R), pderiv_C]
  induction p using Polynomial.induction_on with
  | C n => simp only [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul, hint]
  | add _ _ hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n b _ =>
    simp only [map_mul, Polynomial.aeval_C, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, map_pow, Polynomial.aeval_X, pderiv_mul,
      pderiv_pow, hint, map_natCast]; ring

/-- Single-coordinate reduction for a diagonal precision matrix with squared diagonal entries
`c j ^ 2`: `H_{k e_i}(X; diag(c^2)) = c_i^k * He_k(c_i X_i)`. -/
theorem correlatedHermite_diagonal_sq_single [Fintype ι] [DecidableEq ι]
    (c : ι → R) (i : ι) (k : ℕ) :
    correlatedHermite (Matrix.diagonal fun j ↦ c j ^ 2) (Finsupp.single i k) =
      C (c i ^ k) * Polynomial.aeval (C (c i) * X i) (Polynomial.hermite k) := by
  have hP : (Matrix.diagonal fun j ↦ c j ^ 2).IsSymm := Matrix.isSymm_diagonal _
  induction k with
  | zero =>
    rw [Finsupp.single_zero, correlatedHermite_zero hP, pow_zero, map_one, one_mul,
      Polynomial.hermite_zero, Polynomial.aeval_C, map_one]
  | succ k ih =>
    rw [show Finsupp.single i (k + 1) = Finsupp.single i k + Finsupp.single i 1 by
      rw [← Finsupp.single_add], correlatedHermite_add_single hP, ih,
      precisionLinearForm_diagonal, pderiv_C_mul, Polynomial.hermite_succ, map_sub, map_mul,
      Polynomial.aeval_X, pderiv_aeval_intPoly, pderiv_C_mul, pderiv_X_self, mul_one,
      pow_succ', C_mul]
    simp only [map_pow]; ring

/-- Full-multi-index scaled diagonal product formula: for a diagonal precision matrix with squared
diagonal entries `c j ^ 2`, `H_α(X; diag(c^2)) = ∏ i, c_i^{α_i} * He_{α_i}(c_i X_i)`. -/
theorem correlatedHermite_diagonal_sq [Fintype ι] [DecidableEq ι] (c : ι → R) (α : ι →₀ ℕ) :
    correlatedHermite (Matrix.diagonal fun j ↦ c j ^ 2) α =
      ∏ i : ι, C (c i ^ α i) * Polynomial.aeval (C (c i) * X i) (Polynomial.hermite (α i)) := by
  rw [correlatedHermite_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ correlatedHermite_diagonal_sq_single c i (α i)

/-- For the identity precision matrix `1 : Matrix ι ι R`, `correlatedHermite 1 α` factors into the
product of univariate probabilists' Hermite polynomials `∏ i, He_{α_i}(X_i)`. -/
theorem correlatedHermite_one [Fintype ι] [DecidableEq ι] (α : ι →₀ ℕ) :
    correlatedHermite (1 : Matrix ι ι R) α =
      ∏ i : ι, Polynomial.aeval (X i) (Polynomial.hermite (α i)) := by
  have h1 : (1 : Matrix ι ι R) = Matrix.diagonal fun _ ↦ (1 : R) ^ 2 := by simp [one_pow]
  rw [h1, correlatedHermite_diagonal_sq]; simp

end CorrelatedHermite

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness showing that off-diagonal entries `P 0 1 = 1` break product
factorization: `H_{e_0 + e_1}(P) ≠ H_{e_0}(P) * H_{e_1}(P)`. -/
theorem correlatedHermite_not_mul_of_offdiag_ne_zero :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, P.IsSymm ∧
      correlatedHermite P (Finsupp.single 0 1 + Finsupp.single 1 1) ≠
        correlatedHermite P (Finsupp.single 0 1) * correlatedHermite P (Finsupp.single 1 1) := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hP : P.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  refine ⟨P, hP, fun heq ↦ ?_⟩
  rw [correlatedHermite_single_add_single hP, correlatedHermite_single_one hP,
    correlatedHermite_single_one hP] at heq
  have h0 := congrArg (eval (0 : Fin 2 → ℤ)) heq
  simp [P] at h0

/-- Concrete `Fin 2` witness showing that symmetry `P.IsSymm` is sharp for commutativity of the
Hermite raising operators: for an asymmetric `2 × 2` matrix `P`,
`hermiteRaise P 0 (hermiteRaise P 1 1) ≠ hermiteRaise P 1 (hermiteRaise P 0 1)`. -/
theorem hermiteRaise_not_comm_of_not_isSymm :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, ¬ P.IsSymm ∧
      hermiteRaise P 0 (hermiteRaise P 1 1) ≠ hermiteRaise P 1 (hermiteRaise P 0 1) := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨P, fun h ↦ by have h01 := h.apply 0 1; simp [P] at h01, fun heq ↦ ?_⟩
  have hsub := hermiteRaise_comm_sub P 0 1 1
  rw [heq, sub_self, mul_one] at hsub
  have h0 := congrArg (eval (0 : Fin 2 → ℤ)) hsub
  simp [P] at h0

end Witnesses

end MvPolynomial
