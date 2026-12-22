module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic

/-!
# Multi-Index Statistics, Graded-Lexicographic Order, and Faà di Bruno Partitions

This module develops multi-index statistics (degree $|\nu|$, isobaric weight $\|\nu\|$,
multi-factorials $\nu!$, and coordinate permutation orbits), the strict total graded-lexicographic
order $\prec$ on $\mathbb{N}^n$, the finite set $p(\nu, \lambda)$ of padded ordered Faà di Bruno
block decompositions, and its bijection onto active multiplicity tables supported on nonzero
$u \le \nu$, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Equiv.Perm.tupleAct`: left action of `Equiv.Perm α` on tuples `α → β`.
- `PaperLib.Fin.multiDegree`, `PaperLib.Fin.multiWeight`, `PaperLib.Fin.tupleMonomial`,
  `PaperLib.Fin.multiFactorial`, `PaperLib.Fin.PermEquiv`, `PaperLib.Fin.permSetoid`.
- `PaperLib.Fin.gradedLexLt`, `PaperLib.Fin.boundedDegreeMultiIndices`,
  `PaperLib.Fin.nonzeroSubMultiIndices`, `PaperLib.Fin.IsFaaPartition`,
  `PaperLib.Fin.faaPartitions`, `PaperLib.Fin.activeMultiplicityTables`,
  `PaperLib.Fin.faaPartitionToTable`, `PaperLib.Fin.faaPartitionsEquivActiveSupport`.

## Main results

- `PaperLib.Fin.exists_permEquiv_and_exists_not_permEquiv`: nontrivial positive and negative
  witnesses for coordinate-permutation equivalence.
- `PaperLib.Fin.multiFactorial_eq_one_of_le_one`,
  `PaperLib.Fin.multiFactorial_pow_eq_one_of_le_one`: unit multi-factorial identities on binary
  multi-indices.
- `PaperLib.Fin.faaPartitionToTable_injective`, `PaperLib.Fin.faaPartitionToTable_surjective`:
  bijection from padded Faà di Bruno block decompositions $p(\nu, \lambda)$ onto active
  multiplicity tables supported on nonzero $u \le \nu$.

## References

- G. M. Constantine and T. H. Savits (1996), *A Multivariate Faa di Bruno Formula with
  Applications*, Trans. Amer. Math. Soc. 348(2), 503--520, doi:10.1090/s0002-9947-96-01501-2.
- M. Hardy (2006), *Combinatorics of Partial Derivatives*, Electron. J. Combin. 13(1),
  doi:10.37236/1027.
- T.-W. Ma (2009), *Higher Chain Formula proved by Combinatorics*, Electron. J. Combin. 16(1),
  doi:10.37236/259.
- L. Comtet (1974), *Advanced Combinatorics*, Springer, doi:10.1007/978-94-010-2196-8.
- R. P. Stanley (2011), *Enumerative Combinatorics*, Vol. 1, Cambridge University Press,
  doi:10.1017/cbo9781139058520.
* Siegfried Van Hille, *The symmetric function theorem via the Fa\`a di Bruno formula*,
  arXiv:2207.11241 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Equiv.Perm

section TupleAct

variable {α β : Type*}

/-- Left action of a permutation `π` on tuples `x : α → β`, sending coordinate `i` to
`x (π⁻¹ i)`. -/
@[expose] def tupleAct (π : _root_.Equiv.Perm α) (x : α → β) : α → β :=
  fun i ↦ x (π⁻¹ i)

lemma tupleAct_def (π : _root_.Equiv.Perm α) (x : α → β) :
    tupleAct π x = fun i ↦ x (π⁻¹ i) :=
  rfl

@[simp]
lemma tupleAct_apply (π : _root_.Equiv.Perm α) (x : α → β) (i : α) :
    tupleAct π x i = x (π⁻¹ i) :=
  rfl

@[simp]
lemma tupleAct_one (x : α → β) : tupleAct (1 : _root_.Equiv.Perm α) x = x :=
  rfl

@[simp]
lemma tupleAct_mul (π₁ π₂ : _root_.Equiv.Perm α) (x : α → β) :
    tupleAct (π₁ * π₂) x = tupleAct π₁ (tupleAct π₂ x) := by
  ext i
  simp [tupleAct_apply, mul_inv_rev]

@[simp]
lemma tupleAct_inv_tupleAct (π : _root_.Equiv.Perm α) (x : α → β) :
    tupleAct (π⁻¹) (tupleAct π x) = x := by
  rw [← tupleAct_mul, inv_mul_cancel, tupleAct_one]

@[simp]
lemma tupleAct_tupleAct_inv (π : _root_.Equiv.Perm α) (x : α → β) :
    tupleAct π (tupleAct (π⁻¹) x) = x := by
  rw [← tupleAct_mul, mul_inv_cancel, tupleAct_one]

@[simp]
lemma tupleAct_zero [Zero β] (π : _root_.Equiv.Perm α) :
    tupleAct π (0 : α → β) = 0 :=
  rfl

@[simp]
lemma tupleAct_add [Add β] (π : _root_.Equiv.Perm α) (x y : α → β) :
    tupleAct π (x + y) = tupleAct π x + tupleAct π y :=
  rfl

@[simp]
lemma tupleAct_smul {R : Type*} [SMul R β] (π : _root_.Equiv.Perm α) (c : R) (x : α → β) :
    tupleAct π (c • x) = c • tupleAct π x :=
  rfl

end TupleAct

end PaperLib.Equiv.Perm

namespace PaperLib.Fin

open PaperLib.Equiv.Perm

section MultiIndex

variable {n : ℕ}

/-- Total degree $\lvert \nu \rvert = \sum_{i=0}^{n-1} \nu_i$ of a multi-index
`ν : Fin n → ℕ`. -/
@[expose] def multiDegree (ν : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, ν i

lemma multiDegree_def (ν : Fin n → ℕ) : multiDegree ν = ∑ i : Fin n, ν i :=
  rfl

@[simp]
lemma multiDegree_zero : multiDegree (0 : Fin n → ℕ) = 0 := by
  simp [multiDegree_def]

@[simp]
lemma multiDegree_add (ν μ : Fin n → ℕ) :
    multiDegree (ν + μ) = multiDegree ν + multiDegree μ := by
  simp [multiDegree_def, Finset.sum_add_distrib]

lemma multiDegree_nsmul (c : ℕ) (ν : Fin n → ℕ) :
    multiDegree (c • ν) = c * multiDegree ν := by
  simp [multiDegree_def, Finset.mul_sum]

@[simp]
lemma multiDegree_eq_zero_iff {ν : Fin n → ℕ} :
    multiDegree ν = 0 ↔ ν = 0 := by
  simp [multiDegree_def, funext_iff]

lemma multiDegree_pos_iff {ν : Fin n → ℕ} :
    0 < multiDegree ν ↔ ν ≠ 0 :=
  Nat.pos_iff_ne_zero.trans multiDegree_eq_zero_iff.not

@[simp]
lemma multiDegree_tupleAct (π : _root_.Equiv.Perm (Fin n)) (ν : Fin n → ℕ) :
    multiDegree (tupleAct π ν) = multiDegree ν := by
  simpa [multiDegree_def] using Equiv.sum_comp (π⁻¹) ν

/-- Isobaric weight $\lVert \nu \rVert = \sum_{i=0}^{n-1} (i + 1) \nu_i$ of a multi-index
`ν : Fin n → ℕ` using $1$-based variable weights $1, \dots, n$. -/
@[expose] def multiWeight (ν : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (i.val + 1) * ν i

lemma multiWeight_def (ν : Fin n → ℕ) :
    multiWeight ν = ∑ i : Fin n, (i.val + 1) * ν i :=
  rfl

@[simp]
lemma multiWeight_zero : multiWeight (0 : Fin n → ℕ) = 0 := by
  simp [multiWeight_def]

@[simp]
lemma multiWeight_add (ν μ : Fin n → ℕ) :
    multiWeight (ν + μ) = multiWeight ν + multiWeight μ := by
  simp [multiWeight_def, mul_add, Finset.sum_add_distrib]

lemma multiWeight_nsmul (c : ℕ) (ν : Fin n → ℕ) :
    multiWeight (c • ν) = c * multiWeight ν := by
  simp [multiWeight_def, Finset.mul_sum, mul_left_comm]

@[simp]
lemma multiWeight_eq_zero_iff {ν : Fin n → ℕ} :
    multiWeight ν = 0 ↔ ν = 0 := by
  simp [multiWeight_def, funext_iff]

/-- The degree $\lvert \nu \rvert$ never exceeds the weight $\lVert \nu \rVert$. -/
lemma multiDegree_le_multiWeight (ν : Fin n → ℕ) :
    multiDegree ν ≤ multiWeight ν := by
  rw [multiDegree_def, multiWeight_def]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (ν i) (Nat.succ_pos i.val)

/-- The weight $\lVert \nu \rVert$ is bounded above by $n \lvert \nu \rvert$. -/
lemma multiWeight_le_mul_multiDegree (ν : Fin n → ℕ) :
    multiWeight ν ≤ n * multiDegree ν := by
  rw [multiWeight_def, multiDegree_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (ν i) (Nat.succ_le_of_lt i.isLt)

/-- Coordinate-permutation equivalence $\nu \sim \mu$ on multi-indices in $\mathbb{N}^n$. -/
@[expose] def PermEquiv (ν μ : Fin n → ℕ) : Prop :=
  ∃ π : _root_.Equiv.Perm (Fin n), ν = tupleAct π μ

lemma permEquiv_def (ν μ : Fin n → ℕ) :
    PermEquiv ν μ ↔ ∃ π : _root_.Equiv.Perm (Fin n), ν = tupleAct π μ :=
  Iff.rfl

lemma permEquiv_iff (ν μ : Fin n → ℕ) :
    PermEquiv ν μ ↔ ∃ π : _root_.Equiv.Perm (Fin n), ∀ i, ν i = μ (π⁻¹ i) := by
  simp [permEquiv_def, funext_iff]

@[refl]
lemma PermEquiv.refl (ν : Fin n → ℕ) : PermEquiv ν ν :=
  ⟨1, rfl⟩

@[symm]
lemma PermEquiv.symm {ν μ : Fin n → ℕ} (h : PermEquiv ν μ) : PermEquiv μ ν := by
  rcases h with ⟨π, rfl⟩
  exact ⟨π⁻¹, (tupleAct_inv_tupleAct π μ).symm⟩

@[trans]
lemma PermEquiv.trans {ν μ η : Fin n → ℕ} (h₁ : PermEquiv ν μ) (h₂ : PermEquiv μ η) :
    PermEquiv ν η := by
  rcases h₁ with ⟨π₁, rfl⟩
  rcases h₂ with ⟨π₂, rfl⟩
  exact ⟨π₁ * π₂, (tupleAct_mul π₁ π₂ η).symm⟩

lemma PermEquiv.multiDegree_eq {ν μ : Fin n → ℕ} (h : PermEquiv ν μ) :
    multiDegree ν = multiDegree μ := by
  rcases h with ⟨π, rfl⟩
  exact multiDegree_tupleAct π μ

/-- The `Setoid` on `Fin n → ℕ` induced by coordinate permutations $\mathbb{S}_n$. -/
@[expose] def permSetoid (n : ℕ) : Setoid (Fin n → ℕ) where
  r := PermEquiv
  iseqv := ⟨PermEquiv.refl, PermEquiv.symm, PermEquiv.trans⟩

lemma permSetoid_r_eq (n : ℕ) : (permSetoid n).r = PermEquiv :=
  rfl

@[simp]
lemma permSetoid_rel_iff (ν μ : Fin n → ℕ) :
    permSetoid n ν μ ↔ PermEquiv ν μ :=
  Iff.rfl

/-- Nontrivial positive and negative witnesses for `PaperLib.Fin.PermEquiv` on `Fin 2 → ℕ`. -/
theorem exists_permEquiv_and_exists_not_permEquiv :
    (∃ ν μ : Fin 2 → ℕ, ν ≠ μ ∧ PermEquiv ν μ) ∧
      (∃ ν μ : Fin 2 → ℕ, multiDegree ν = multiDegree μ ∧ ¬ PermEquiv ν μ) := by
  refine ⟨⟨![2, 1], ![1, 2], ?_, ⟨Equiv.swap 0 1, ?_⟩⟩, ⟨![2, 0], ![1, 1], ?_, ?_⟩⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · ext i
    fin_cases i <;> simp [tupleAct_apply]
  · simp [multiDegree_def, Fin.sum_univ_two]
  · rintro ⟨π, hπ⟩
    have h0 := congr_fun hπ (π 0)
    simp only [tupleAct_apply, _root_.Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h0
    have h1 : (![1, 1] : Fin 2 → ℕ) 0 = 1 := rfl
    have h2 : ∀ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j ≠ 1 := by decide
    exact h2 (π 0) (h0.trans h1)

/-- Monomial evaluation $x^\nu = \prod_{i=0}^{n-1} x_i^{\nu_i}$ of a tuple `x : Fin n → R` at a
multi-index `ν : Fin n → ℕ`. -/
@[expose] def tupleMonomial {R : Type*} [CommSemiring R] (x : Fin n → R) (ν : Fin n → ℕ) : R :=
  ∏ i : Fin n, x i ^ ν i

lemma tupleMonomial_def {R : Type*} [CommSemiring R] (x : Fin n → R) (ν : Fin n → ℕ) :
    tupleMonomial x ν = ∏ i : Fin n, x i ^ ν i :=
  rfl

@[simp]
lemma tupleMonomial_zero {R : Type*} [CommSemiring R] (x : Fin n → R) :
    tupleMonomial x (0 : Fin n → ℕ) = 1 := by
  simp [tupleMonomial_def]

lemma tupleMonomial_add {R : Type*} [CommSemiring R] (x : Fin n → R) (ν μ : Fin n → ℕ) :
    tupleMonomial x (ν + μ) = tupleMonomial x ν * tupleMonomial x μ := by
  simp [tupleMonomial_def, pow_add, Finset.prod_mul_distrib]

/-- Multi-index factorial $\nu! = \prod_{i=0}^{n-1} \nu_i!$. -/
@[expose] def multiFactorial (ν : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (ν i).factorial

lemma multiFactorial_def (ν : Fin n → ℕ) :
    multiFactorial ν = ∏ i : Fin n, (ν i).factorial :=
  rfl

@[simp]
lemma multiFactorial_zero : multiFactorial (0 : Fin n → ℕ) = 1 := by
  simp [multiFactorial_def]

lemma multiFactorial_pos (ν : Fin n → ℕ) : 0 < multiFactorial ν :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (ν i)

lemma multiFactorial_ne_zero (ν : Fin n → ℕ) : multiFactorial ν ≠ 0 :=
  (multiFactorial_pos ν).ne'

@[simp]
lemma multiFactorial_tupleAct (π : _root_.Equiv.Perm (Fin n)) (ν : Fin n → ℕ) :
    multiFactorial (tupleAct π ν) = multiFactorial ν := by
  simpa [multiFactorial_def] using Equiv.prod_comp (π⁻¹) fun i ↦ (ν i).factorial

lemma PermEquiv.multiFactorial_eq {ν μ : Fin n → ℕ} (h : PermEquiv ν μ) :
    multiFactorial ν = multiFactorial μ := by
  rcases h with ⟨π, rfl⟩
  exact multiFactorial_tupleAct π μ

/-- For any binary multi-index $l \in \{0, 1\}^n$, its multi-factorial satisfies $l! = 1$. -/
lemma multiFactorial_eq_one_of_le_one {l : Fin n → ℕ} (hl : ∀ i, l i ≤ 1) :
    multiFactorial l = 1 := by
  rw [multiFactorial_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hli := hl i
  interval_cases l i <;> rfl

/-- For any binary multi-index $l \in \{0, 1\}^n$ and exponent $m \in \mathbb{N}$,
$(l!)^m = 1$. -/
lemma multiFactorial_pow_eq_one_of_le_one {l : Fin n → ℕ} (hl : ∀ i, l i ≤ 1) (m : ℕ) :
    multiFactorial l ^ m = 1 := by
  rw [multiFactorial_eq_one_of_le_one hl, one_pow]

/-- Graded-lexicographic strict order $\nu \prec \mu$ on $\mathbb{N}^n$: either
$\lvert \nu \rvert < \lvert \mu \rvert$, or $\lvert \nu \rvert = \lvert \mu \rvert$ and $\nu$
strictly precedes $\mu$ lexicographically. -/
@[expose] def gradedLexLt (ν μ : Fin n → ℕ) : Prop :=
  multiDegree ν < multiDegree μ ∨ (multiDegree ν = multiDegree μ ∧ toLex ν < toLex μ)

lemma gradedLexLt_def (ν μ : Fin n → ℕ) :
    gradedLexLt ν μ ↔
      multiDegree ν < multiDegree μ ∨ (multiDegree ν = multiDegree μ ∧ toLex ν < toLex μ) :=
  Iff.rfl

@[simp]
lemma gradedLexLt_iff (ν μ : Fin n → ℕ) :
    gradedLexLt ν μ ↔
      toLex (multiDegree ν, toLex ν) < toLex (multiDegree μ, toLex μ) := by
  rw [gradedLexLt_def, Prod.Lex.lt_iff]
  rfl

lemma gradedLexLt_irrefl (ν : Fin n → ℕ) : ¬ gradedLexLt ν ν := by
  rw [gradedLexLt_iff]
  exact lt_irrefl _

lemma gradedLexLt_trans {ν μ η : Fin n → ℕ} (h₁ : gradedLexLt ν μ) (h₂ : gradedLexLt μ η) :
    gradedLexLt ν η := by
  rw [gradedLexLt_iff] at h₁ h₂ ⊢
  exact lt_trans h₁ h₂

lemma gradedLexLt_trichotomy (ν μ : Fin n → ℕ) :
    gradedLexLt ν μ ∨ ν = μ ∨ gradedLexLt μ ν := by
  rcases lt_trichotomy (toLex (multiDegree ν, toLex ν)) (toLex (multiDegree μ, toLex μ)) with
    h | h | h
  · exact Or.inl ((gradedLexLt_iff ν μ).2 h)
  · exact Or.inr (Or.inl (ofLex_inj.1 (congr_arg Prod.snd (congr_arg ofLex h))))
  · exact Or.inr (Or.inr ((gradedLexLt_iff μ ν).2 h))

lemma zero_gradedLexLt_iff {l : Fin n → ℕ} :
    gradedLexLt 0 l ↔ l ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hl ↦ ?_⟩
  · rintro rfl
    exact gradedLexLt_irrefl 0 h
  · rw [gradedLexLt_def]
    exact Or.inl (by simpa [multiDegree_zero] using multiDegree_pos_iff.2 hl)

/-- Membership predicate for the Faà di Bruno decomposition set $p(\nu, \lambda)$, consisting of
tuples $(k_1, \dots, k_{\lvert \nu \rvert}; l_1, \dots, l_{\lvert \nu \rvert})$ with
$1 \le s \le \lvert \nu \rvert$ active tail blocks ordered by $0 \prec l_{\lvert \nu \rvert - s + 1}
\prec \dots \prec l_{\lvert \nu \rvert}$ satisfying $\sum_j k_j = \lambda$ and
$\sum_j \lvert k_j \rvert l_j = \nu$. -/
@[expose] def IsFaaPartition (ν lmb : Fin n → ℕ)
    (kl : (Fin (multiDegree ν) → Fin n → ℕ) × (Fin (multiDegree ν) → Fin n → ℕ)) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s ≤ multiDegree ν ∧
    (∀ i : Fin (multiDegree ν), i.val < multiDegree ν - s → kl.1 i = 0 ∧ kl.2 i = 0) ∧
    (∀ i : Fin (multiDegree ν), multiDegree ν - s ≤ i.val → 0 < multiDegree (kl.1 i)) ∧
    (∀ i : Fin (multiDegree ν), multiDegree ν - s ≤ i.val → gradedLexLt 0 (kl.2 i)) ∧
    (∀ i j : Fin (multiDegree ν),
      multiDegree ν - s ≤ i.val → i < j → gradedLexLt (kl.2 i) (kl.2 j)) ∧
    (∑ i : Fin (multiDegree ν), kl.1 i) = lmb ∧
    (∑ i : Fin (multiDegree ν), multiDegree (kl.1 i) • kl.2 i) = ν

lemma isFaaPartition_def (ν lmb : Fin n → ℕ)
    (kl : (Fin (multiDegree ν) → Fin n → ℕ) × (Fin (multiDegree ν) → Fin n → ℕ)) :
    IsFaaPartition ν lmb kl ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ multiDegree ν ∧
        (∀ i : Fin (multiDegree ν), i.val < multiDegree ν - s → kl.1 i = 0 ∧ kl.2 i = 0) ∧
        (∀ i : Fin (multiDegree ν), multiDegree ν - s ≤ i.val → 0 < multiDegree (kl.1 i)) ∧
        (∀ i : Fin (multiDegree ν), multiDegree ν - s ≤ i.val → gradedLexLt 0 (kl.2 i)) ∧
        (∀ i j : Fin (multiDegree ν),
          multiDegree ν - s ≤ i.val → i < j → gradedLexLt (kl.2 i) (kl.2 j)) ∧
        (∑ i : Fin (multiDegree ν), kl.1 i) = lmb ∧
        (∑ i : Fin (multiDegree ν), multiDegree (kl.1 i) • kl.2 i) = ν :=
  Iff.rfl

lemma isFaaPartition_bounds {ν lmb : Fin n → ℕ}
    {kl : (Fin (multiDegree ν) → Fin n → ℕ) × (Fin (multiDegree ν) → Fin n → ℕ)}
    (h : IsFaaPartition ν lmb kl) (i : Fin (multiDegree ν)) (r : Fin n) :
    kl.1 i r ≤ lmb r ∧ kl.2 i r ≤ ν r := by
  rcases h with ⟨s, _, _, hzero, hpos, _, _, hsumk, hsuml⟩
  refine ⟨?_, ?_⟩
  · have hsumr : (∑ j : Fin (multiDegree ν), kl.1 j r) = lmb r := by
      simpa using congr_fun hsumk r
    rw [← hsumr]
    exact Finset.single_le_sum (f := fun j ↦ kl.1 j r) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  · by_cases hi : i.val < multiDegree ν - s
    · simp [(hzero i hi).2]
    · have hkpos : 1 ≤ multiDegree (kl.1 i) := hpos i (Nat.le_of_not_lt hi)
      have hsumr : (∑ j : Fin (multiDegree ν), multiDegree (kl.1 j) * kl.2 j r) = ν r := by
        simpa using congr_fun hsuml r
      calc
        kl.2 i r = 1 * kl.2 i r := (one_mul _).symm
        _ ≤ multiDegree (kl.1 i) * kl.2 i r := Nat.mul_le_mul_right _ hkpos
        _ ≤ ∑ j : Fin (multiDegree ν), multiDegree (kl.1 j) * kl.2 j r :=
          Finset.single_le_sum (f := fun j ↦ multiDegree (kl.1 j) * kl.2 j r)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = ν r := hsumr

/-- The finite set $p(\nu, \lambda)$ of Faà di Bruno multiplicity-order decompositions of $\nu$
with multiplicity sum $\lambda$. -/
@[expose] noncomputable def faaPartitions (ν lmb : Fin n → ℕ) :
    Finset ((Fin (multiDegree ν) → Fin n → ℕ) × (Fin (multiDegree ν) → Fin n → ℕ)) :=
  @Finset.filter _ (IsFaaPartition ν lmb) (Classical.decPred _)
    ((Fintype.piFinset fun _ : Fin (multiDegree ν) ↦
        Fintype.piFinset fun r : Fin n ↦ Finset.Iic (lmb r)) ×ˢ
      (Fintype.piFinset fun _ : Fin (multiDegree ν) ↦
        Fintype.piFinset fun r : Fin n ↦ Finset.Iic (ν r)))

lemma faaPartitions_def (ν lmb : Fin n → ℕ) :
    faaPartitions ν lmb =
      @Finset.filter _ (IsFaaPartition ν lmb) (Classical.decPred _)
        ((Fintype.piFinset fun _ : Fin (multiDegree ν) ↦
            Fintype.piFinset fun r : Fin n ↦ Finset.Iic (lmb r)) ×ˢ
          (Fintype.piFinset fun _ : Fin (multiDegree ν) ↦
            Fintype.piFinset fun r : Fin n ↦ Finset.Iic (ν r))) :=
  rfl

@[simp]
lemma mem_faaPartitions_iff (ν lmb : Fin n → ℕ)
    (kl : (Fin (multiDegree ν) → Fin n → ℕ) × (Fin (multiDegree ν) → Fin n → ℕ)) :
    kl ∈ faaPartitions ν lmb ↔ IsFaaPartition ν lmb kl := by
  simp only [faaPartitions_def, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  exact ⟨fun i r ↦ (isFaaPartition_bounds h i r).1, fun i r ↦ (isFaaPartition_bounds h i r).2⟩

/-- Finite set of nonzero multi-indices $\lambda \in \mathbb{N}^n$ satisfying
$1 \le \lvert \lambda \rvert \le d$. -/
@[expose] def boundedDegreeMultiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic d).filter
    fun lmb ↦ 1 ≤ multiDegree lmb ∧ multiDegree lmb ≤ d

lemma boundedDegreeMultiIndices_def (n d : ℕ) :
    boundedDegreeMultiIndices n d =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic d).filter
        fun lmb ↦ 1 ≤ multiDegree lmb ∧ multiDegree lmb ≤ d :=
  rfl

@[simp]
lemma mem_boundedDegreeMultiIndices_iff {n d : ℕ} {lmb : Fin n → ℕ} :
    lmb ∈ boundedDegreeMultiIndices n d ↔ 1 ≤ multiDegree lmb ∧ multiDegree lmb ≤ d := by
  simp only [boundedDegreeMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  rintro ⟨_, hle⟩ i
  exact le_trans (Finset.single_le_sum (f := lmb) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hle

/-- Finite set of nonzero multi-indices $l \in \mathbb{N}^n$ bounded coordinatewise by $\nu$. -/
@[expose] def nonzeroSubMultiIndices (ν : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun r : Fin n ↦ Finset.Iic (ν r)).filter fun l ↦ l ≠ 0

lemma nonzeroSubMultiIndices_def (ν : Fin n → ℕ) :
    nonzeroSubMultiIndices ν =
      (Fintype.piFinset fun r : Fin n ↦ Finset.Iic (ν r)).filter fun l ↦ l ≠ 0 :=
  rfl

lemma mem_nonzeroSubMultiIndices_iff {ν l : Fin n → ℕ} :
    l ∈ nonzeroSubMultiIndices ν ↔ l ≠ 0 ∧ ∀ r, l r ≤ ν r := by
  simp [nonzeroSubMultiIndices, and_comm]

/-- Active multiplicity tables $\kappa : \mathrm{Fin}\,n \to (\mathrm{Fin}\,n \to \mathbb{N}) \to
\mathbb{N}$ supported on `nonzeroSubMultiIndices ν` with row sums $\lambda_i$ and weighted order sum
$\nu$. -/
@[expose] noncomputable def activeMultiplicityTables (ν lmb : Fin n → ℕ) :
    Finset (Fin n → (Fin n → ℕ) → ℕ) :=
  @Finset.filter _ (fun κ ↦ (∑ u ∈ nonzeroSubMultiIndices ν, (∑ i : Fin n, κ i u) • u) = ν)
    (Classical.decPred _)
    (Fintype.piFinset fun i : Fin n ↦ (nonzeroSubMultiIndices ν).piAntidiag (lmb i))

lemma activeMultiplicityTables_def (ν lmb : Fin n → ℕ) :
    activeMultiplicityTables ν lmb =
      @Finset.filter _ (fun κ ↦ (∑ u ∈ nonzeroSubMultiIndices ν, (∑ i : Fin n, κ i u) • u) = ν)
        (Classical.decPred _)
        (Fintype.piFinset fun i : Fin n ↦ (nonzeroSubMultiIndices ν).piAntidiag (lmb i)) :=
  rfl

lemma mem_activeMultiplicityTables_iff {ν lmb : Fin n → ℕ} {κ : Fin n → (Fin n → ℕ) → ℕ} :
    κ ∈ activeMultiplicityTables ν lmb ↔
      (∀ i, κ i ∈ (nonzeroSubMultiIndices ν).piAntidiag (lmb i)) ∧
        (∑ u ∈ nonzeroSubMultiIndices ν, (∑ i : Fin n, κ i u) • u) = ν := by
  simp [activeMultiplicityTables_def]

private def gradedLexCode (u : Fin n → ℕ) : ℕ ×ₗ Lex (Fin n → ℕ) :=
  toLex (multiDegree u, toLex u)

private lemma gradedLexCode_injective : Function.Injective (@gradedLexCode n) :=
  fun _ _ huv ↦ ofLex_inj.1 (congr_arg Prod.snd (congr_arg ofLex huv))

private def gradedLexEmbed : (Fin n → ℕ) ↪ ℕ ×ₗ Lex (Fin n → ℕ) :=
  ⟨gradedLexCode, gradedLexCode_injective⟩

private lemma card_filter_ge_sub (m s : ℕ) (hsm : s ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ m - s ≤ j.val).card = s := by
  have hmap : (Finset.univ.filter fun j : Fin m ↦ m - s ≤ j.val) =
      (Finset.Ico (m - s) m).attach.map
        ⟨fun x ↦ ⟨x.val, (Finset.mem_Ico.1 x.property).2⟩, fun a b h ↦ by
          ext; exact Fin.mk.inj h⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    refine ⟨fun hj ↦ ⟨⟨j.val, Finset.mem_Ico.2 ⟨hj, j.isLt⟩⟩, rfl⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, rfl⟩
    exact (Finset.mem_Ico.1 ha).1
  rw [hmap, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  omega

private lemma sum_tail_fin {M : Type*} [AddCommMonoid M] {m s : ℕ} (hsm : s ≤ m)
    (f : Fin m → M) (hz : ∀ j : Fin m, j.val < m - s → f j = 0) :
    (∑ j : Fin m, f j) = ∑ idx : Fin s, f ⟨m - s + idx.val, by omega⟩ := by
  have hsplit : (Finset.univ : Finset (Fin m)) =
      (Finset.univ.filter fun j : Fin m ↦ j.val < m - s) ∪
        (Finset.univ.filter fun j : Fin m ↦ m - s ≤ j.val) := by
    ext j; simp; omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ j.val < m - s)
      (Finset.univ.filter fun j : Fin m ↦ m - s ≤ j.val) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_eq_zero (fun j hj ↦ hz j (Finset.mem_filter.1 hj).2), zero_add]
  refine Finset.sum_bij
    (fun j hj ↦ (⟨j.val - (m - s), by have := (Finset.mem_filter.1 hj).2; omega⟩ : Fin s))
    (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb h ↦ ?_) (fun idx _ ↦ ?_) (fun j hj ↦ ?_)
  · have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    have hv := congr_arg Fin.val h
    ext; dsimp at hv; omega
  · have hidx := idx.isLt
    refine ⟨⟨m - s + idx.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp; omega
    · ext; dsimp; omega
  · have hj' := (Finset.mem_filter.1 hj).2
    congr 1; ext; dsimp; omega

lemma faaPartition_active_props {ν lmb : Fin n → ℕ}
    {kl : (Fin (multiDegree ν) → Fin n → ℕ) × (Fin (multiDegree ν) → Fin n → ℕ)}
    (hkl : kl ∈ faaPartitions ν lmb) :
    (∀ j : Fin (multiDegree ν), kl.2 j = 0 → kl.1 j = 0) ∧
    (∀ j : Fin (multiDegree ν), kl.2 j ≠ 0 → kl.2 j ∈ nonzeroSubMultiIndices ν) ∧
    (∀ a b : Fin (multiDegree ν), kl.2 a ≠ 0 → kl.2 b ≠ 0 → kl.2 a = kl.2 b → a = b) := by
  rcases (mem_faaPartitions_iff ν lmb kl).1 hkl with
    ⟨s, hs1, hsm, hzero, hpos, hl0, hlt, hsumk, hsuml⟩
  have hact : ∀ j : Fin (multiDegree ν), kl.2 j ≠ 0 ↔ multiDegree ν - s ≤ j.val := by
    intro j
    refine ⟨fun hj ↦ ?_, fun hj ↦ zero_gradedLexLt_iff.1 (hl0 j hj)⟩
    by_contra hltj
    exact hj (hzero j (Nat.lt_of_not_ge hltj)).2
  refine ⟨fun j hj0 ↦ ?_, fun j hj ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · by_contra hkne
    have hge : multiDegree ν - s ≤ j.val := by
      by_contra hltj
      exact hkne (hzero j (Nat.lt_of_not_ge hltj)).1
    exact (hact j).2 hge hj0
  · rw [mem_nonzeroSubMultiIndices_iff]
    exact ⟨hj, fun r ↦ (isFaaPartition_bounds
      ⟨s, hs1, hsm, hzero, hpos, hl0, hlt, hsumk, hsuml⟩ j r).2⟩
  · have ha' := (hact a).1 ha
    have hb' := (hact b).1 hb
    rcases lt_trichotomy a b with h | h | h
    · have hg := hlt a b ha' h
      rw [hab] at hg
      exact False.elim (gradedLexLt_irrefl _ hg)
    · exact h
    · have hg := hlt b a hb' h
      rw [← hab] at hg
      exact False.elim (gradedLexLt_irrefl _ hg)

/-- Map sending each padded decomposition $(k, l) \in p(\nu, \lambda)$ to its active multiplicity
table $\kappa_{i, u} = \sum_{l_j = u \ne 0} k_{j, i}$. -/
@[expose] noncomputable def faaPartitionToTable {ν lmb : Fin n → ℕ}
    (kl : { kl // kl ∈ faaPartitions ν lmb }) :
    { κ // κ ∈ activeMultiplicityTables ν lmb } :=
  ⟨fun i u ↦ ∑ j ∈ @Finset.filter _ (fun j : Fin (multiDegree ν) ↦ kl.val.2 j = u ∧ u ≠ 0)
      (Classical.decPred _) Finset.univ, kl.val.1 j i, by
    classical
    have hflt : ∀ u : Fin n → ℕ,
        @Finset.filter _ (fun j : Fin (multiDegree ν) ↦ kl.val.2 j = u ∧ u ≠ 0)
          (Classical.decPred _) Finset.univ =
          Finset.univ.filter fun j : Fin (multiDegree ν) ↦ kl.val.2 j = u ∧ u ≠ 0 := by
      intro u; ext j; simp
    simp_rw [hflt]
    rcases faaPartition_active_props kl.property with ⟨hz0, hmemS, _⟩
    rcases (mem_faaPartitions_iff ν lmb kl.val).1 kl.property with ⟨_, _, _, _, _, _, _, hsumk,
      hsuml⟩
    rw [mem_activeMultiplicityTables_iff]
    refine ⟨fun i ↦ Finset.mem_piAntidiag.2 ⟨?_, fun u hu ↦ ?_⟩, ?_⟩
    · trans ∑ j : Fin (multiDegree ν), kl.val.1 j i
      · symm
        rw [← Finset.sum_fiberwise_of_maps_to (g := kl.val.2)
          (t := insert 0 (nonzeroSubMultiIndices ν))
          (fun j _ ↦ by
            by_cases hj : kl.val.2 j = 0
            · simp [hj]
            · exact Finset.mem_insert_of_mem (hmemS j hj))]
        rw [Finset.sum_insert (by simp [mem_nonzeroSubMultiIndices_iff]),
          Finset.sum_eq_zero (fun j hj ↦ by simp [hz0 j (Finset.mem_filter.1 hj).2]), zero_add]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu0 := (mem_nonzeroSubMultiIndices_iff.1 hu).1
        congr 1; ext j; simp [hu0]
      · simpa using congr_fun hsumk i
    · obtain ⟨j, hj, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      rcases (Finset.mem_filter.1 hj).2 with ⟨rfl, hj0⟩
      exact hmemS j hj0
    · have hinner : ∀ u ∈ nonzeroSubMultiIndices ν,
          (∑ i : Fin n, ∑ j : Fin (multiDegree ν) with kl.val.2 j = u ∧ u ≠ 0, kl.val.1 j i) • u =
            ∑ j : Fin (multiDegree ν) with kl.val.2 j =
              u, multiDegree (kl.val.1 j) • kl.val.2 j := by
        intro u hu
        have hu0 := (mem_nonzeroSubMultiIndices_iff.1 hu).1
        rw [Finset.sum_comm]
        simp only [← multiDegree_def, Finset.sum_smul]
        refine Finset.sum_congr (by ext j; simp [hu0]) fun j hj ↦ ?_
        rw [(Finset.mem_filter.1 hj).2]
      rw [Finset.sum_congr rfl hinner]
      trans ∑ u ∈ insert 0 (nonzeroSubMultiIndices ν),
          ∑ j : Fin (multiDegree ν) with kl.val.2 j = u, multiDegree (kl.val.1 j) • kl.val.2 j
      · symm
        rw [Finset.sum_insert (by simp [mem_nonzeroSubMultiIndices_iff]),
          Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]), zero_add]
      · rw [Finset.sum_fiberwise_of_maps_to (fun j _ ↦ by
          by_cases hj : kl.val.2 j = 0
          · simp [hj]
          · exact Finset.mem_insert_of_mem (hmemS j hj))]
        exact hsuml⟩

lemma faaPartitionToTable_def {ν lmb : Fin n → ℕ}
    (kl : { kl // kl ∈ faaPartitions ν lmb }) (i : Fin n) (u : Fin n → ℕ) :
    (faaPartitionToTable kl).val i u =
      ∑ j ∈ @Finset.filter _ (fun j : Fin (multiDegree ν) ↦ kl.val.2 j = u ∧ u ≠ 0)
        (Classical.decPred _) Finset.univ, kl.val.1 j i :=
  rfl

/-- Distinct padded decompositions in $p(\nu, \lambda)$ induce distinct active multiplicity
tables. -/
lemma faaPartitionToTable_injective {ν lmb : Fin n → ℕ} :
    Function.Injective (faaPartitionToTable (ν := ν) (lmb := lmb)) := by
  classical
  let m := multiDegree ν
  have hflt : ∀ (l : Fin m → Fin n → ℕ) (u : Fin n → ℕ),
      @Finset.filter _ (fun j : Fin m ↦ l j = u ∧ u ≠ 0) (Classical.decPred _) Finset.univ =
        Finset.univ.filter fun j : Fin m ↦ l j = u ∧ u ≠ 0 := fun l u ↦ by ext j; simp
  rintro ⟨⟨k₁, l₁⟩, h₁⟩ ⟨⟨k₂, l₂⟩, h₂⟩ heq
  have htab : ∀ (i : Fin n) (u : Fin n → ℕ),
      (∑ j : Fin m with l₁ j = u ∧ u ≠ 0, k₁ j i) =
        ∑ j : Fin m with l₂ j = u ∧ u ≠ 0, k₂ j i := fun i u ↦ by
    simpa only [faaPartitionToTable_def, hflt] using
      congr_fun (congr_fun (Subtype.ext_iff.1 heq) i) u
  rcases faaPartition_active_props h₁ with ⟨_, _, hinj₁⟩
  rcases faaPartition_active_props h₂ with ⟨_, _, hinj₂⟩
  rcases (mem_faaPartitions_iff ν lmb (k₁, l₁)).1 h₁ with
    ⟨s₁, _, hs₁m, hz₁, hp₁, hl0₁, hlt₁, _, _⟩
  rcases (mem_faaPartitions_iff ν lmb (k₂, l₂)).1 h₂ with
    ⟨s₂, _, hs₂m, hz₂, hp₂, hl0₂, hlt₂, _, _⟩
  dsimp only at hz₁ hp₁ hl0₁ hlt₁ hz₂ hp₂ hl0₂ hlt₂ hinj₁ hinj₂
  have hset : (Finset.univ.filter fun j : Fin m ↦ m - s₁ ≤ j.val).image l₁ =
      (Finset.univ.filter fun j : Fin m ↦ m - s₂ ≤ j.val).image l₂ := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hu0 : l₁ j ≠ 0 := zero_gradedLexLt_iff.1 (hl0₁ j hj)
      obtain ⟨i, hi⟩ : ∃ i, k₁ j i ≠ 0 := by
        by_contra! hall; exact (hp₁ j hj).ne' (multiDegree_eq_zero_iff.2 (funext hall))
      have hpos_sum : (∑ a : Fin m with l₂ a = l₁ j ∧ l₁ j ≠ 0, k₂ a i) ≠ 0 := by
        rw [← htab i (l₁ j)]
        exact (lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (f := fun a ↦ k₁ a i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl, hu0⟩))).ne'
      obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum
      rcases (Finset.mem_filter.1 ha).2 with ⟨hala, _⟩
      refine ⟨a, ?_, hala⟩
      by_contra halt; exact hu0 (hala ▸ (hz₂ a (Nat.lt_of_not_ge halt)).2)
    · rintro ⟨j, hj, rfl⟩
      have hu0 : l₂ j ≠ 0 := zero_gradedLexLt_iff.1 (hl0₂ j hj)
      obtain ⟨i, hi⟩ : ∃ i, k₂ j i ≠ 0 := by
        by_contra! hall; exact (hp₂ j hj).ne' (multiDegree_eq_zero_iff.2 (funext hall))
      have hpos_sum : (∑ a : Fin m with l₁ a = l₂ j ∧ l₂ j ≠ 0, k₁ a i) ≠ 0 := by
        rw [htab i (l₂ j)]
        exact (lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (f := fun a ↦ k₂ a i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl, hu0⟩))).ne'
      obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum
      rcases (Finset.mem_filter.1 ha).2 with ⟨hala, _⟩
      refine ⟨a, ?_, hala⟩
      by_contra halt; exact hu0 (hala ▸ (hz₁ a (Nat.lt_of_not_ge halt)).2)
  have hs_eq : s₁ = s₂ := by
    have hc := congr_arg Finset.card hset
    rw [Finset.card_image_of_injOn (fun a ha b hb ↦ hinj₁ a b
        (zero_gradedLexLt_iff.1 (hl0₁ a (Finset.mem_filter.1 ha).2))
        (zero_gradedLexLt_iff.1 (hl0₁ b (Finset.mem_filter.1 hb).2))),
      Finset.card_image_of_injOn (fun a ha b hb ↦ hinj₂ a b
        (zero_gradedLexLt_iff.1 (hl0₂ a (Finset.mem_filter.1 ha).2))
        (zero_gradedLexLt_iff.1 (hl0₂ b (Finset.mem_filter.1 hb).2))),
      card_filter_ge_sub m s₁ hs₁m, card_filter_ge_sub m s₂ hs₂m] at hc
    exact hc
  subst hs_eq
  have hl_eq : l₁ = l₂ := by
    ext j r
    by_cases hj : j.val < m - s₁
    · rw [(hz₁ j hj).2, (hz₂ j hj).2]
    · have _hjge : m - s₁ ≤ j.val := Nat.le_of_not_lt hj
      have _hlt_m : j.val < m := j.isLt
      let F := Finset.univ.filter fun a : Fin m ↦ m - s₁ ≤ a.val
      let C := F.image (gradedLexEmbed ∘ l₁)
      have hC₂ : C = F.image (gradedLexEmbed ∘ l₂) := by
        dsimp only [C, F]; rw [← Finset.image_image, ← Finset.image_image, hset]
      have hmono₁ : StrictMono fun x : Fin s₁ ↦
          gradedLexEmbed (l₁ ⟨m - s₁ + x.val, by omega⟩) := fun a b hab ↦ by
        change toLex (multiDegree _, toLex _) < toLex (multiDegree _, toLex _)
        rw [← gradedLexLt_iff]
        exact hlt₁ ⟨m - s₁ + a.val, by omega⟩ ⟨m - s₁ + b.val, by omega⟩
          (Nat.le_add_right _ _) (Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) _))
      have hmono₂ : StrictMono fun x : Fin s₁ ↦
          gradedLexEmbed (l₂ ⟨m - s₁ + x.val, by omega⟩) := fun a b hab ↦ by
        change toLex (multiDegree _, toLex _) < toLex (multiDegree _, toLex _)
        rw [← gradedLexLt_iff]
        exact hlt₂ ⟨m - s₁ + a.val, by omega⟩ ⟨m - s₁ + b.val, by omega⟩
          (Nat.le_add_right _ _) (Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) _))
      have himg : ∀ (l : Fin m → Fin n → ℕ) (_hC : C = F.image (gradedLexEmbed ∘ l)),
          Finset.univ.image (fun x : Fin s₁ ↦
            gradedLexEmbed (l ⟨m - s₁ + x.val, by omega⟩)) = C := fun l hC ↦ by
        ext y
        simp only [hC, F, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          Function.comp_apply]
        refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨m - s₁ + x.val, by omega⟩, Nat.le_add_right _ _, hx⟩,
          fun ⟨a, ha, hay⟩ ↦ ?_⟩
        have _ha_lt : a.val < m := a.isLt
        refine ⟨⟨a.val - (m - s₁), by omega⟩, ?_⟩
        have ha' : (⟨m - s₁ + (a.val - (m - s₁)), by omega⟩ : Fin m) = a := by ext; dsimp; omega
        simpa [ha'] using hay
      have hcardC : C.card = s₁ := by
        rw [← himg l₁ rfl, Finset.card_image_of_injective _ hmono₁.injective, Finset.card_fin]
      have he₁ := Finset.orderEmbOfFin_unique hcardC
        (fun x ↦ by rw [← himg l₁ rfl]; simp) hmono₁
      have he₂ := Finset.orderEmbOfFin_unique hcardC
        (fun x ↦ by rw [← himg l₂ hC₂]; simp) hmono₂
      have hemb := gradedLexEmbed.injective
        (congr_fun (he₁.trans he₂.symm) ⟨j.val - (m - s₁), by omega⟩)
      have hidx : (⟨m - s₁ + (j.val - (m - s₁)), by omega⟩ : Fin m) = j := by ext; dsimp; omega
      rw [hidx] at hemb
      exact congr_fun hemb r
  subst hl_eq
  have hk_eq : k₁ = k₂ := by
    ext j i
    by_cases hj : j.val < m - s₁
    · rw [(hz₁ j hj).1, (hz₂ j hj).1]
    · have hjge : m - s₁ ≤ j.val := Nat.le_of_not_lt hj
      have hu0 : l₁ j ≠ 0 := zero_gradedLexLt_iff.1 (hl0₁ j hjge)
      have hsingle : ∀ k : Fin m → Fin n → ℕ,
          (∑ a : Fin m with l₁ a = l₁ j ∧ l₁ j ≠ 0, k a i) = k j i := fun k ↦
        Finset.sum_eq_single j (fun a ha haj ↦ by
          rcases (Finset.mem_filter.1 ha).2 with ⟨hala, _⟩
          exact False.elim (haj (hinj₁ a j (hala.symm ▸ hu0) hu0 hala)))
          (fun hnot ↦ False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl, hu0⟩)))
      have h := htab i (l₁ j)
      rw [hsingle k₁, hsingle k₂] at h
      exact h
  subst hk_eq; rfl

/-- Every active multiplicity table for $\lambda \ne 0$ arises from a padded decomposition in
$p(\nu, \lambda)$. -/
lemma faaPartitionToTable_surjective {ν lmb : Fin n → ℕ} (hlmb : lmb ≠ 0) :
    Function.Surjective (faaPartitionToTable (ν := ν) (lmb := lmb)) := by
  classical
  let m := multiDegree ν
  have hflt : ∀ (l : Fin m → Fin n → ℕ) (u : Fin n → ℕ),
      @Finset.filter _ (fun j : Fin m ↦ l j = u ∧ u ≠ 0) (Classical.decPred _) Finset.univ =
        Finset.univ.filter fun j : Fin m ↦ l j = u ∧ u ≠ 0 := fun l u ↦ by ext j; simp
  rintro ⟨κ, hκ⟩
  rcases mem_activeMultiplicityTables_iff.1 hκ with ⟨hanti, hsumν⟩
  let supp := (nonzeroSubMultiIndices ν).filter fun u ↦ (∑ i : Fin n, κ i u) ≠ 0
  have hsupp_lmb : ∀ i : Fin n, ∑ u ∈ supp, κ i u = lmb i := fun i ↦ by
    rw [← (Finset.mem_piAntidiag.1 (hanti i)).1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hunot ↦ ?_
    simp only [supp, Finset.mem_filter, hu, true_and, not_not] at hunot
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun r ↦ κ r u)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hunot.le)
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hlmb (funext fun i ↦ by rw [← hsupp_lmb i, hempty]; simp)
  let s := supp.card
  have hs1 : 1 ≤ s := Finset.Nonempty.card_pos hsupp_ne
  have hsumν_supp : (∑ u ∈ supp, (∑ i : Fin n, κ i u) • u) = ν := by
    rw [← hsumν]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hunot ↦ ?_
    simp only [supp, Finset.mem_filter, hu, true_and, not_not] at hunot; simp [hunot]
  have hsm : s ≤ m := by
    have hdeg_sum : ∀ t : Finset (Fin n → ℕ),
        multiDegree (∑ u ∈ t, (∑ i : Fin n, κ i u) • u) =
          ∑ u ∈ t, (∑ i : Fin n, κ i u) * multiDegree u := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert u t hut ih =>
        rw [Finset.sum_insert hut, multiDegree_add, multiDegree_nsmul, ih, Finset.sum_insert hut]
    have hm_eq : m = ∑ u ∈ supp, (∑ i : Fin n, κ i u) * multiDegree u := by
      change multiDegree ν = _; rw [← hsumν_supp, hdeg_sum]
    rw [hm_eq]
    calc
      s = ∑ _u ∈ supp, 1 := by simp [s]
      _ ≤ ∑ u ∈ supp, (∑ i : Fin n, κ i u) * multiDegree u :=
        Finset.sum_le_sum fun u hu ↦ Nat.mul_pos (Nat.pos_of_ne_zero (Finset.mem_filter.1 hu).2)
          (multiDegree_pos_iff.2 (mem_nonzeroSubMultiIndices_iff.1 (Finset.mem_filter.1 hu).1).1)
  let suppCode := supp.map gradedLexEmbed
  have hcardCode : suppCode.card = s := Finset.card_map _
  let emb := suppCode.orderEmbOfFin hcardCode
  have hemb_mem : ∀ idx : Fin s, ∃ u ∈ supp, gradedLexEmbed u = emb idx := fun idx ↦
    Finset.mem_map.1 (suppCode.orderEmbOfFin_mem hcardCode idx)
  let uOf : Fin s → Fin n → ℕ := fun idx ↦ Classical.choose (hemb_mem idx)
  have huOf_mem : ∀ idx : Fin s, uOf idx ∈ supp :=
    fun idx ↦ (Classical.choose_spec (hemb_mem idx)).1
  have huOf_code : ∀ idx : Fin s, gradedLexEmbed (uOf idx) = emb idx :=
    fun idx ↦ (Classical.choose_spec (hemb_mem idx)).2
  have huOf_strict : ∀ a b : Fin s, a < b → gradedLexLt (uOf a) (uOf b) := fun a b hab ↦ by
    rw [gradedLexLt_iff]; change gradedLexEmbed (uOf a) < gradedLexEmbed (uOf b)
    rw [huOf_code, huOf_code]; exact emb.strictMono hab
  have huOf_inj : Function.Injective uOf :=
    fun a b hab ↦ emb.injective (by rw [← huOf_code, ← huOf_code, hab])
  have huOf_img : Finset.univ.image uOf = supp :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun idx _ ↦ huOf_mem idx)
      (by rw [Finset.card_image_of_injective _ huOf_inj, Finset.card_fin])
  let lFun : Fin m → Fin n → ℕ := fun j ↦
    if hj : m - s ≤ j.val then uOf ⟨j.val - (m - s), by omega⟩ else 0
  let kFun : Fin m → Fin n → ℕ := fun j ↦
    if hj : m - s ≤ j.val then fun i ↦ κ i (uOf ⟨j.val - (m - s), by omega⟩) else 0
  have hlFun_pos : ∀ (j : Fin m) (hj : m - s ≤ j.val),
      lFun j = uOf ⟨j.val - (m - s), by omega⟩ := fun _ hj ↦ dite_eq_left hj
  have hkFun_pos : ∀ (j : Fin m) (hj : m - s ≤ j.val),
      kFun j = fun i ↦ κ i (uOf ⟨j.val - (m - s), by omega⟩) := fun _ hj ↦ dite_eq_left hj
  have hlFun_neg : ∀ (j : Fin m), j.val < m - s → lFun j = 0 :=
    fun _ hj ↦ dite_eq_right (Nat.not_le.2 hj)
  have hkFun_neg : ∀ (j : Fin m), j.val < m - s → kFun j = 0 :=
    fun _ hj ↦ dite_eq_right (Nat.not_le.2 hj)
  have hkl_mem : (kFun, lFun) ∈ faaPartitions ν lmb := by
    rw [mem_faaPartitions_iff, isFaaPartition_def]
    refine ⟨s, hs1, hsm, fun j hj ↦ ⟨hkFun_neg j hj, hlFun_neg j hj⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; dsimp only; rw [hkFun_pos j hj, multiDegree_def]
      exact Nat.pos_of_ne_zero (Finset.mem_filter.1 (huOf_mem ⟨j.val - (m - s), by omega⟩)).2
    · intro j hj; dsimp only; rw [hlFun_pos j hj, zero_gradedLexLt_iff]
      exact (mem_nonzeroSubMultiIndices_iff.1
        (Finset.mem_filter.1 (huOf_mem ⟨j.val - (m - s), by omega⟩)).1).1
    · intro a b ha hab; dsimp only; rw [hlFun_pos a ha, hlFun_pos b (le_trans ha hab.le)]
      exact huOf_strict ⟨a.val - (m - s), by omega⟩ ⟨b.val - (m - s), by omega⟩
        (by simp [Fin.lt_def]; omega)
    · dsimp only; ext i; simp only [Finset.sum_apply]
      rw [sum_tail_fin hsm (fun j ↦ kFun j i) (fun j hj ↦ by rw [hkFun_neg j hj]; rfl),
        ← hsupp_lmb i, ← huOf_img, Finset.sum_image (fun _ _ _ _ h ↦ huOf_inj h)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have _hidx_lt := idx.isLt
      rw [hkFun_pos _ (Nat.le_add_right (m - s) idx.val)]
      dsimp; congr 1; congr 1; ext; dsimp; omega
    · dsimp only
      rw [sum_tail_fin hsm (fun j ↦ multiDegree (kFun j) • lFun j) (fun j hj ↦ by
          rw [hlFun_neg j hj, smul_zero]),
        ← hsumν_supp, ← huOf_img, Finset.sum_image (fun _ _ _ _ h ↦ huOf_inj h)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hidx_lt := idx.isLt
      have hj : m - s ≤ (⟨m - s + idx.val, by omega⟩ : Fin m).val := Nat.le_add_right _ _
      rw [hkFun_pos _ hj, hlFun_pos _ hj, multiDegree_def]
      have hidx : (⟨m - s + idx.val - (m - s), by omega⟩ : Fin s) = idx := by ext; dsimp; omega
      rw [hidx]
  refine ⟨⟨(kFun, lFun), hkl_mem⟩, ?_⟩
  ext i u; rw [faaPartitionToTable_def]; dsimp only; rw [hflt]
  by_cases hu : u ∈ supp
  · rcases Finset.mem_image.1 (huOf_img.symm ▸ hu) with ⟨idx, _, rfl⟩
    have hidx_lt := idx.isLt
    have hu0 : uOf idx ≠ 0 :=
      (mem_nonzeroSubMultiIndices_iff.1 (Finset.mem_filter.1 (huOf_mem idx)).1).1
    let j₀ : Fin m := ⟨m - s + idx.val, by omega⟩
    have hj₀ : m - s ≤ j₀.val := Nat.le_add_right _ _
    have hl₀ : lFun j₀ = uOf idx := by rw [hlFun_pos j₀ hj₀]; congr 1; ext; dsimp [j₀]; omega
    rw [Finset.sum_eq_single j₀]
    · rw [hkFun_pos j₀ hj₀]; dsimp; congr 1; congr 1; ext; dsimp [j₀]; omega
    · intro j hj hne
      rcases (Finset.mem_filter.1 hj).2 with ⟨hlj, _⟩
      by_cases hjge : m - s ≤ j.val
      · rw [hlFun_pos j hjge] at hlj
        have hv := congr_arg Fin.val (huOf_inj hlj)
        exfalso; apply hne; ext; dsimp [j₀] at hv ⊢; omega
      · rw [hlFun_neg j (Nat.lt_of_not_ge hjge)] at hlj; exact False.elim (hu0 hlj.symm)
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hl₀, hu0⟩))
  · have hκ0 : κ i u = 0 := by
      by_cases huS : u ∈ nonzeroSubMultiIndices ν
      · have hsum0 : ∑ r : Fin n, κ r u = 0 :=
          by_contra fun hne ↦ hu (Finset.mem_filter.2 ⟨huS, hne⟩)
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun r ↦ κ r u)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum0.le)
      · by_contra hne; exact huS ((Finset.mem_piAntidiag.1 (hanti i)).2 u hne)
    rw [hκ0]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases (Finset.mem_filter.1 hj).2 with ⟨hlj, _⟩
    by_cases hjge : m - s ≤ j.val
    · rw [hlFun_pos j hjge] at hlj
      exact False.elim (hu (hlj ▸ huOf_mem ⟨j.val - (m - s), by omega⟩))
    · rw [hkFun_neg j (Nat.lt_of_not_ge hjge)]; rfl

/-- Equivalence reindexing padded Faà di Bruno decompositions $(k, l) \in p(\nu, \lambda)$
(for $\lambda \ne 0$) as active multiplicity tables supported on nonzero $l \le \nu$. -/
@[expose] noncomputable def faaPartitionsEquivActiveSupport {ν lmb : Fin n → ℕ} (hlmb : lmb ≠ 0) :
    { kl // kl ∈ faaPartitions ν lmb } ≃ { κ // κ ∈ activeMultiplicityTables ν lmb } :=
  Equiv.ofBijective faaPartitionToTable
    ⟨faaPartitionToTable_injective, faaPartitionToTable_surjective hlmb⟩

@[simp]
lemma faaPartitionsEquivActiveSupport_apply {ν lmb : Fin n → ℕ} (hlmb : lmb ≠ 0)
    (kl : { kl // kl ∈ faaPartitions ν lmb }) :
    faaPartitionsEquivActiveSupport hlmb kl = faaPartitionToTable kl :=
  rfl

end MultiIndex

end PaperLib.Fin
