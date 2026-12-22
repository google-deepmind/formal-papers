/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.SupIndep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Hook Weights, Berezinian and Odd-Root Shifts, and Weight-Space Truncation

This module develops the combinatorial and module-theoretic infrastructure for partition sequences,
$(m \mid n)$-hook weights, rectangle containment, Berezinian and odd-root shifts on the finite-rank
weight lattice $\mathrm{Fin}\,(m + n) \to \mathbb{Z}$ of $\mathrm{GL}(m \mid n)$, and general
weight-space truncation over arbitrary semirings, all proved under standard Lean axioms:

- Partition sequences (`PaperLib.SchurSuperalgebra.IsPartitionSeq`), $(m \mid n)$-hook weights
  (`PaperLib.SchurSuperalgebra.IsHookWeight`), rectangle containment
  (`PaperLib.SchurSuperalgebra.ContainsRectangle`), and rectangle $(m \mid n)$-hook weights
  (`PaperLib.SchurSuperalgebra.IsRectangleHookWeight`), with monotonicity, zero-row, and
  sub-one characterizations.
- Polynomial weights (`PaperLib.SchurSuperalgebra.IsPolynomialWeight`), decidability on finite
  weight lattices, the Berezinian character weight
  (`PaperLib.SchurSuperalgebra.berezinianWeight`) and shift
  (`PaperLib.SchurSuperalgebra.berezinianShift`), and the odd-root sum weight
  $2\rho_1 = (n^m \mid (-m)^n)$ (`PaperLib.SchurSuperalgebra.oddRootSumWeight`) and shift
  (`PaperLib.SchurSuperalgebra.oddRootShift`), together with coordinate-sum identities, additive
  $\mathbb{Z}$-action laws, and polynomiality criteria under rectangle containment.
- Weight-space truncation submodules (`PaperLib.SchurSuperalgebra.weightTruncationSubmodule`),
  polynomial truncation (`PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule`), shifted
  weight families (`PaperLib.SchurSuperalgebra.shiftWeights`), lattice-independence iff
  characterizations (`PaperLib.SchurSuperalgebra.weightTruncationSubmodule_eq_top_iff`), lower-bound
  exhaustiveness (`PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule_eq_top_of_lowerBound`),
  and character-shift covariance for Berezinian and odd-root twists.

## Main definitions

* `PaperLib.SchurSuperalgebra.IsPartitionSeq`, `PaperLib.SchurSuperalgebra.IsHookWeight`,
  `PaperLib.SchurSuperalgebra.ContainsRectangle`,
  `PaperLib.SchurSuperalgebra.IsRectangleHookWeight`: partition sequences, $(m \mid n)$-hook
  weights, rectangle containment, and rectangle $(m \mid n)$-hook weights on $\mathbb{N} \to
  \mathbb{N}$.
* `PaperLib.SchurSuperalgebra.IsPolynomialWeight`, `PaperLib.SchurSuperalgebra.berezinianWeight`,
  `PaperLib.SchurSuperalgebra.berezinianShift`, `PaperLib.SchurSuperalgebra.oddRootSumWeight`,
  `PaperLib.SchurSuperalgebra.oddRootShift`: polynomiality on $\iota \to \mathbb{Z}$, Berezinian
  weight and shift, and odd-root sum weight and shift on $\mathrm{Fin}\,(m + n) \to \mathbb{Z}$.
* `PaperLib.SchurSuperalgebra.weightTruncationSubmodule`,
  `PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule`,
  `PaperLib.SchurSuperalgebra.shiftWeights`: $P$-weight truncation, polynomial truncation, and
  character-shifted weight families over a semiring $R$.

## Main results

* `PaperLib.SchurSuperalgebra.containsRectangle_iff_sub_one`,
  `PaperLib.SchurSuperalgebra.isRectangleHookWeight_zero_left`,
  `PaperLib.SchurSuperalgebra.isRectangleHookWeight_iff_sub_one`: antitone and boundary
  characterizations of rectangle containment and rectangle hook weights.
* `PaperLib.SchurSuperalgebra.sum_berezinianWeight`,
  `PaperLib.SchurSuperalgebra.berezinianShift_eq_add_smul`,
  `PaperLib.SchurSuperalgebra.isPolynomialWeight_berezinianShift_neg_of_containsRectangle`:
  super-trace sum $m - n$, additive action, and rectangle-bounded Berezinian shift polynomiality.
* `PaperLib.SchurSuperalgebra.sum_oddRootSumWeight`,
  `PaperLib.SchurSuperalgebra.oddRootShift_eq_add_smul`,
  `PaperLib.SchurSuperalgebra.isPolynomialWeight_oddRootShift_neg_one_of_containsRectangle`:
  zero sum of $2\rho_1$, additive action, and rectangle-bounded inverse odd-root shift
  polynomiality.
* `PaperLib.SchurSuperalgebra.weightTruncationSubmodule_eq_top_iff`,
  `PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule_eq_top_of_lowerBound`,
  `PaperLib.SchurSuperalgebra.weightTruncationSubmodule_shiftWeights`,
  `PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule_shiftWeights_berezinian`,
  `PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule_shiftWeights_oddRoot`:
  exhaustiveness characterizations, polynomial lower-bound criterion, and shift covariance.

## References

* Allan Berele and Amitai Regev, *Hook Young diagrams with applications to combinatorics and to
  representations of Lie superalgebras*, Adv. Math. **64** (1987), 118–175,
  doi:10.1016/0001-8708(87)90007-7.
* Stephen Donkin, *Symmetric and exterior powers, linear source modules and representations of
  Schur superalgebras*, Proc. London Math. Soc. **83** (2001), 647–680,
  doi:10.1112/plms/83.3.647.
* Jonathan Brundan and Jonathan Kujawa, *A new proof of the Mullineux conjecture*, J. Algebraic
  Combin. **18** (2003), 13–39, doi:10.1023/A:1025113308552.
* Shun-Jen Cheng and Weiqiang Wang, *Dualities and Representations of Lie Superalgebras*, Grad.
  Stud. Math. **144**, Amer. Math. Soc., 2012, doi:10.1090/gsm/144.
* Stuart Martin, *Schur Algebras and Representation Theory*, Cambridge Univ. Press, 1993,
  doi:10.1017/CBO9780511470899.
* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).

## Tags

Schur superalgebra, hook weight, Berezinian weight, odd root sum, polynomial truncation
-/

public section

namespace PaperLib.SchurSuperalgebra

section HookWeights

/-- A sequence $w : \mathbb{N} \to \mathbb{N}$ is a partition sequence if it is antitone and
eventually zero. -/
def IsPartitionSeq (w : ℕ → ℕ) : Prop :=
  Antitone w ∧ ∃ N : ℕ, ∀ i, N ≤ i → w i = 0

/-- Equivalence characterizing `PaperLib.SchurSuperalgebra.IsPartitionSeq`. -/
theorem isPartitionSeq_iff {w : ℕ → ℕ} :
    IsPartitionSeq w ↔ Antitone w ∧ ∃ N : ℕ, ∀ i, N ≤ i → w i = 0 :=
  Iff.rfl

/-- A partition sequence is antitone. -/
theorem IsPartitionSeq.antitone {w : ℕ → ℕ} (h : IsPartitionSeq w) : Antitone w :=
  h.left

/-- A partition sequence is eventually zero. -/
theorem IsPartitionSeq.exists_eventually_zero {w : ℕ → ℕ} (h : IsPartitionSeq w) :
    ∃ N : ℕ, ∀ i, N ≤ i → w i = 0 :=
  h.right

/-- The constant zero sequence is a partition sequence. -/
theorem isPartitionSeq_zero : IsPartitionSeq (fun _ : ℕ ↦ 0) :=
  ⟨fun _ _ _ ↦ le_rfl, 0, fun _ _ ↦ rfl⟩

/-- A sequence $w : \mathbb{N} \to \mathbb{N}$ is an $(m \mid n)$-hook weight if it is a
partition sequence satisfying $w(m) \le n$. -/
def IsHookWeight (m n : ℕ) (w : ℕ → ℕ) : Prop :=
  IsPartitionSeq w ∧ w m ≤ n

/-- Equivalence characterizing `PaperLib.SchurSuperalgebra.IsHookWeight`. -/
theorem isHookWeight_iff {m n : ℕ} {w : ℕ → ℕ} :
    IsHookWeight m n w ↔ IsPartitionSeq w ∧ w m ≤ n :=
  Iff.rfl

/-- Every $(m \mid n)$-hook weight is a partition sequence. -/
theorem IsHookWeight.isPartitionSeq {m n : ℕ} {w : ℕ → ℕ} (h : IsHookWeight m n w) :
    IsPartitionSeq w :=
  h.left

/-- An $(m \mid n)$-hook weight satisfies $w(m) \le n$. -/
theorem IsHookWeight.row_le {m n : ℕ} {w : ℕ → ℕ} (h : IsHookWeight m n w) : w m ≤ n :=
  h.right

/-- If $w$ is an $(m \mid n)$-hook weight and $m \le i$, then $w(i) \le n$. -/
theorem IsHookWeight.le_of_le {m n i : ℕ} {w : ℕ → ℕ} (h : IsHookWeight m n w) (hi : m ≤ i) :
    w i ≤ n :=
  (h.isPartitionSeq.antitone hi).trans h.row_le

/-- Monotonicity of `PaperLib.SchurSuperalgebra.IsHookWeight` in the rank parameters $(m, n)$. -/
theorem IsHookWeight.mono {m₁ m₂ n₁ n₂ : ℕ} {w : ℕ → ℕ} (h : IsHookWeight m₁ n₁ w)
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) : IsHookWeight m₂ n₂ w :=
  ⟨h.isPartitionSeq, (h.le_of_le hm).trans hn⟩

/-- Every partition sequence with $w(0) \le n$ is an $(m \mid n)$-hook weight for all $m$. -/
theorem isHookWeight_of_row_zero_le {m n : ℕ} {w : ℕ → ℕ} (hw : IsPartitionSeq w)
    (h0 : w 0 ≤ n) : IsHookWeight m n w :=
  ⟨hw, (hw.antitone (Nat.zero_le m)).trans h0⟩

/-- A sequence $w : \mathbb{N} \to \mathbb{N}$ contains the $m \times n$ rectangle if $n \le w(i)$
for every $i < m$. -/
def ContainsRectangle (m n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i < m, n ≤ w i

/-- Equivalence characterizing `PaperLib.SchurSuperalgebra.ContainsRectangle`. -/
theorem containsRectangle_iff {m n : ℕ} {w : ℕ → ℕ} :
    ContainsRectangle m n w ↔ ∀ i < m, n ≤ w i :=
  Iff.rfl

/-- Every sequence contains the $0 \times n$ rectangle. -/
@[simp]
theorem containsRectangle_zero_left (n : ℕ) (w : ℕ → ℕ) : ContainsRectangle 0 n w :=
  fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

/-- Every sequence contains the $m \times 0$ rectangle. -/
@[simp]
theorem containsRectangle_zero_right (m : ℕ) (w : ℕ → ℕ) : ContainsRectangle m 0 w :=
  fun _ _ ↦ Nat.zero_le _

/-- For an antitone sequence $w : \mathbb{N} \to \mathbb{N}$, rectangle containment
`ContainsRectangle m n w` is equivalent to $1 \le m \to n \le w(m - 1)$. -/
theorem containsRectangle_iff_sub_one {m n : ℕ} {w : ℕ → ℕ} (hanti : Antitone w) :
    ContainsRectangle m n w ↔ (1 ≤ m → n ≤ w (m - 1)) := by
  refine ⟨fun h hm ↦ h (m - 1) (by omega), fun h i hi ↦ ?_⟩
  exact (h (by omega)).trans (hanti (by omega))

/-- Monotonicity (antitonicity in size) of `PaperLib.SchurSuperalgebra.ContainsRectangle`:
containing a larger $m_2 \times n_2$ rectangle implies containing a smaller $m_1 \times n_1$
rectangle. -/
theorem containsRectangle_mono {m₁ m₂ n₁ n₂ : ℕ} {w : ℕ → ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (h : ContainsRectangle m₂ n₂ w) : ContainsRectangle m₁ n₁ w :=
  fun i hi ↦ hn.trans (h i (lt_of_lt_of_le hi hm))

/-- A sequence $w : \mathbb{N} \to \mathbb{N}$ is a rectangle $(m \mid n)$-hook weight if it is an
$(m \mid n)$-hook weight containing the $m \times n$ rectangle. -/
def IsRectangleHookWeight (m n : ℕ) (w : ℕ → ℕ) : Prop :=
  IsHookWeight m n w ∧ ContainsRectangle m n w

/-- Equivalence characterizing `PaperLib.SchurSuperalgebra.IsRectangleHookWeight`. -/
theorem isRectangleHookWeight_iff {m n : ℕ} {w : ℕ → ℕ} :
    IsRectangleHookWeight m n w ↔ IsHookWeight m n w ∧ ContainsRectangle m n w :=
  Iff.rfl

/-- Every rectangle $(m \mid n)$-hook weight is an $(m \mid n)$-hook weight. -/
theorem IsRectangleHookWeight.isHookWeight {m n : ℕ} {w : ℕ → ℕ}
    (h : IsRectangleHookWeight m n w) : IsHookWeight m n w :=
  h.left

/-- Every rectangle $(m \mid n)$-hook weight contains the $m \times n$ rectangle. -/
theorem IsRectangleHookWeight.containsRectangle {m n : ℕ} {w : ℕ → ℕ}
    (h : IsRectangleHookWeight m n w) : ContainsRectangle m n w :=
  h.right

/-- At $m = 0$, a sequence is a rectangle $(0 \mid n)$-hook weight if and only if it is a
$(0 \mid n)$-hook weight. -/
theorem isRectangleHookWeight_zero_left (n : ℕ) (w : ℕ → ℕ) :
    IsRectangleHookWeight 0 n w ↔ IsHookWeight 0 n w := by
  simp [isRectangleHookWeight_iff]

/-- Equivalence between `IsRectangleHookWeight m n w` and `IsHookWeight m n w ∧ (1 ≤ m → n ≤
w (m - 1))`. -/
theorem isRectangleHookWeight_iff_sub_one {m n : ℕ} {w : ℕ → ℕ} :
    IsRectangleHookWeight m n w ↔ IsHookWeight m n w ∧ (1 ≤ m → n ≤ w (m - 1)) := by
  constructor
  · rintro ⟨hw, hrect⟩
    exact ⟨hw, (containsRectangle_iff_sub_one hw.isPartitionSeq.antitone).mp hrect⟩
  · rintro ⟨hw, hsub⟩
    exact ⟨hw, (containsRectangle_iff_sub_one hw.isPartitionSeq.antitone).mpr hsub⟩

end HookWeights

section BerezinianAndOddRootShifts

/-- An integral weight $\mu : \iota \to \mathbb{Z}$ is polynomial if $0 \le \mu(x)$ for all
$x \in \iota$. -/
def IsPolynomialWeight {ι : Type*} (μ : ι → ℤ) : Prop :=
  ∀ x : ι, 0 ≤ μ x

/-- Equivalence characterizing `PaperLib.SchurSuperalgebra.IsPolynomialWeight`. -/
theorem isPolynomialWeight_iff {ι : Type*} {μ : ι → ℤ} :
    IsPolynomialWeight μ ↔ ∀ x : ι, 0 ≤ μ x :=
  Iff.rfl

/-- Every $\mathbb{N}$-valued sequence casts to a polynomial integral weight. -/
theorem isPolynomialWeight_natCast {ι : Type*} (w : ι → ℕ) :
    IsPolynomialWeight (fun x ↦ (w x : ℤ)) :=
  fun x ↦ Int.natCast_nonneg (w x)

/-- Decidability of `PaperLib.SchurSuperalgebra.IsPolynomialWeight` over a finite index type. -/
instance instDecidablePredIsPolynomialWeight {ι : Type*} [Fintype ι] :
    DecidablePred (IsPolynomialWeight (ι := ι)) :=
  fun μ ↦ decidable_of_iff (∀ x : ι, 0 ≤ μ x) isPolynomialWeight_iff.symm

/-- The Berezinian character weight $\beta_{m, n} = (1^m \mid (-1)^n)$ on
$\mathrm{Fin}\,(m + n) \to \mathbb{Z}$. -/
@[expose]
def berezinianWeight (m n : ℕ) : Fin (m + n) → ℤ :=
  fun x ↦ if (x : ℕ) < m then 1 else -1

/-- Evaluation of `PaperLib.SchurSuperalgebra.berezinianWeight` on even coordinates $x < m$. -/
@[simp, grind =]
theorem berezinianWeight_of_lt {m n : ℕ} {x : Fin (m + n)} (hx : (x : ℕ) < m) :
    berezinianWeight m n x = 1 := by
  simp only [berezinianWeight, hx, ↓reduceIte]

/-- Evaluation of `PaperLib.SchurSuperalgebra.berezinianWeight` on odd coordinates $m \le x$. -/
@[simp, grind =]
theorem berezinianWeight_of_le {m n : ℕ} {x : Fin (m + n)} (hx : m ≤ (x : ℕ)) :
    berezinianWeight m n x = -1 := by
  simp only [berezinianWeight, Nat.not_lt.mpr hx, ↓reduceIte]

/-- The coordinate sum of `PaperLib.SchurSuperalgebra.berezinianWeight m n` equals $(m : \mathbb{Z})
- (n : \mathbb{Z})$. -/
theorem sum_berezinianWeight (m n : ℕ) :
    ∑ x : Fin (m + n), berezinianWeight m n x = (m : ℤ) - (n : ℤ) := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin m, berezinianWeight m n (Fin.castAdd n i) = (m : ℤ) := by
    simp [Fin.val_castAdd]
  have h2 : ∑ j : Fin n, berezinianWeight m n (Fin.natAdd m j) = -(n : ℤ) := by
    simp [berezinianWeight_of_le]
  rw [h1, h2, sub_eq_add_neg]

/-- Berezinian shift of $w : \mathrm{Fin}\,(m + n) \to \mathbb{Z}$ by $k \in \mathbb{Z}$, adding
$k$ on even coordinates $x < m$ and subtracting $k$ on odd coordinates $m \le x$. -/
@[expose]
def berezinianShift {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) : Fin (m + n) → ℤ :=
  fun x ↦ if (x : ℕ) < m then w x + k else w x - k

/-- Evaluation of `PaperLib.SchurSuperalgebra.berezinianShift` on even coordinates $x < m$. -/
@[simp, grind =]
theorem berezinianShift_of_lt {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) {x : Fin (m + n)}
    (hx : (x : ℕ) < m) : berezinianShift w k x = w x + k := by
  simp only [berezinianShift, hx, ↓reduceIte]

/-- Evaluation of `PaperLib.SchurSuperalgebra.berezinianShift` on odd coordinates $m \le x$. -/
@[simp, grind =]
theorem berezinianShift_of_le {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) {x : Fin (m + n)}
    (hx : m ≤ (x : ℕ)) : berezinianShift w k x = w x - k := by
  simp only [berezinianShift, Nat.not_lt.mpr hx, ↓reduceIte]

/-- `PaperLib.SchurSuperalgebra.berezinianShift w k` equals $w + k \cdot \beta_{m, n}$. -/
theorem berezinianShift_eq_add_smul {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) :
    berezinianShift w k = w + k • berezinianWeight m n := by
  ext x
  by_cases hx : (x : ℕ) < m
  · simp [berezinianShift_of_lt w k hx, berezinianWeight_of_lt hx]
  · have hle : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
    simp [berezinianShift_of_le w k hle, berezinianWeight_of_le hle, sub_eq_add_neg]

/-- Berezinian shift by $0$ acts as the identity. -/
@[simp]
theorem berezinianShift_zero {m n : ℕ} (w : Fin (m + n) → ℤ) : berezinianShift w 0 = w := by
  ext x
  simp [berezinianShift]

/-- Additivity of `PaperLib.SchurSuperalgebra.berezinianShift`: shifting by $k_1$ then $k_2$
equals shifting by $k_1 + k_2$. -/
@[simp]
theorem berezinianShift_add {m n : ℕ} (w : Fin (m + n) → ℤ) (k₁ k₂ : ℤ) :
    berezinianShift (berezinianShift w k₁) k₂ = berezinianShift w (k₁ + k₂) := by
  ext x
  by_cases hx : (x : ℕ) < m
  · simp [berezinianShift_of_lt, hx, add_assoc]
  · have hle : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
    simp [berezinianShift_of_le, hle]
    ring

/-- Coordinate characterization of polynomiality for a Berezinian shift. -/
theorem isPolynomialWeight_berezinianShift_iff {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) :
    IsPolynomialWeight (berezinianShift w k) ↔
      (∀ x : Fin (m + n), (x : ℕ) < m → 0 ≤ w x + k) ∧
        (∀ x : Fin (m + n), m ≤ (x : ℕ) → k ≤ w x) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [berezinianShift_of_lt w k hx] using h x
    · simpa [berezinianShift_of_le w k hx, sub_nonneg] using h x
  · rintro ⟨h₁, h₂⟩ x
    by_cases hx : (x : ℕ) < m
    · rw [berezinianShift_of_lt w k hx]
      exact h₁ x hx
    · have hle : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
      rw [berezinianShift_of_le w k hle, sub_nonneg]
      exact h₂ x hle

/-- Coordinate characterization of polynomiality for a negative Berezinian shift
`berezinianShift w (-k)`. -/
theorem isPolynomialWeight_berezinianShift_neg_iff {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) :
    IsPolynomialWeight (berezinianShift w (-k)) ↔
      (∀ x : Fin (m + n), (x : ℕ) < m → k ≤ w x) ∧
        (∀ x : Fin (m + n), m ≤ (x : ℕ) → 0 ≤ w x + k) := by
  rw [isPolynomialWeight_berezinianShift_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h₁ x hx
      omega
    · have := h₂ x hx
      omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h₁ x hx
      omega
    · have := h₂ x hx
      omega

/-- If $w : \mathbb{N} \to \mathbb{N}$ contains the $m \times n$ rectangle and $k \le n$, then
the negative Berezinian shift `berezinianShift (fun x ↦ (w x : ℤ)) (-k)` is polynomial. -/
theorem isPolynomialWeight_berezinianShift_neg_of_containsRectangle {m n : ℕ} {w : ℕ → ℕ}
    (hw : ContainsRectangle m n w) {k : ℕ} (hk : k ≤ n) :
    IsPolynomialWeight (berezinianShift (fun x : Fin (m + n) ↦ (w x : ℤ)) (-(k : ℤ))) := by
  rw [isPolynomialWeight_berezinianShift_neg_iff]
  refine ⟨fun x hx ↦ ?_, fun x _ ↦ by omega⟩
  exact Int.ofNat_le.mpr (hk.trans (hw (x : ℕ) hx))

/-- The odd-root sum weight $2\rho_1 = (n^m \mid (-m)^n)$ on $\mathrm{Fin}\,(m + n) \to \mathbb{Z}$.
-/
@[expose]
def oddRootSumWeight (m n : ℕ) : Fin (m + n) → ℤ :=
  fun x ↦ if (x : ℕ) < m then (n : ℤ) else -(m : ℤ)

/-- Evaluation of `PaperLib.SchurSuperalgebra.oddRootSumWeight` on even coordinates $x < m$. -/
@[simp, grind =]
theorem oddRootSumWeight_of_lt {m n : ℕ} {x : Fin (m + n)} (hx : (x : ℕ) < m) :
    oddRootSumWeight m n x = (n : ℤ) := by
  simp only [oddRootSumWeight, hx, ↓reduceIte]

/-- Evaluation of `PaperLib.SchurSuperalgebra.oddRootSumWeight` on odd coordinates $m \le x$. -/
@[simp, grind =]
theorem oddRootSumWeight_of_le {m n : ℕ} {x : Fin (m + n)} (hx : m ≤ (x : ℕ)) :
    oddRootSumWeight m n x = -(m : ℤ) := by
  simp only [oddRootSumWeight, Nat.not_lt.mpr hx, ↓reduceIte]

/-- The coordinate sum of `PaperLib.SchurSuperalgebra.oddRootSumWeight m n` equals $0$. -/
theorem sum_oddRootSumWeight (m n : ℕ) :
    ∑ x : Fin (m + n), oddRootSumWeight m n x = 0 := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin m, oddRootSumWeight m n (Fin.castAdd n i) = (m : ℤ) * (n : ℤ) := by
    simp [Fin.val_castAdd]
  have h2 : ∑ j : Fin n, oddRootSumWeight m n (Fin.natAdd m j) = -((n : ℤ) * (m : ℤ)) := by
    simp [oddRootSumWeight_of_le]
  rw [h1, h2]
  ring

/-- Odd-root shift of $w : \mathrm{Fin}\,(m + n) \to \mathbb{Z}$ by $k \in \mathbb{Z}$, adding
$k n$ on even coordinates $x < m$ and subtracting $k m$ on odd coordinates $m \le x$. -/
@[expose]
def oddRootShift {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) : Fin (m + n) → ℤ :=
  fun x ↦ if (x : ℕ) < m then w x + k * (n : ℤ) else w x - k * (m : ℤ)

/-- Evaluation of `PaperLib.SchurSuperalgebra.oddRootShift` on even coordinates $x < m$. -/
@[simp, grind =]
theorem oddRootShift_of_lt {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) {x : Fin (m + n)}
    (hx : (x : ℕ) < m) : oddRootShift w k x = w x + k * (n : ℤ) := by
  simp only [oddRootShift, hx, ↓reduceIte]

/-- Evaluation of `PaperLib.SchurSuperalgebra.oddRootShift` on odd coordinates $m \le x$. -/
@[simp, grind =]
theorem oddRootShift_of_le {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) {x : Fin (m + n)}
    (hx : m ≤ (x : ℕ)) : oddRootShift w k x = w x - k * (m : ℤ) := by
  simp only [oddRootShift, Nat.not_lt.mpr hx, ↓reduceIte]

/-- `PaperLib.SchurSuperalgebra.oddRootShift w k` equals $w + k \cdot 2\rho_1$. -/
theorem oddRootShift_eq_add_smul {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) :
    oddRootShift w k = w + k • oddRootSumWeight m n := by
  ext x
  by_cases hx : (x : ℕ) < m
  · simp [oddRootShift_of_lt w k hx, oddRootSumWeight_of_lt hx]
  · have hle : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
    simp [oddRootShift_of_le w k hle, oddRootSumWeight_of_le hle, sub_eq_add_neg]

/-- Odd-root shift by $0$ acts as the identity. -/
@[simp]
theorem oddRootShift_zero {m n : ℕ} (w : Fin (m + n) → ℤ) : oddRootShift w 0 = w := by
  ext x
  simp [oddRootShift]

/-- Additivity of `PaperLib.SchurSuperalgebra.oddRootShift`: shifting by $k_1$ then $k_2$ equals
shifting by $k_1 + k_2$. -/
@[simp]
theorem oddRootShift_add {m n : ℕ} (w : Fin (m + n) → ℤ) (k₁ k₂ : ℤ) :
    oddRootShift (oddRootShift w k₁) k₂ = oddRootShift w (k₁ + k₂) := by
  ext x
  by_cases hx : (x : ℕ) < m
  · simp [oddRootShift_of_lt, hx]
    ring
  · have hle : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
    simp [oddRootShift_of_le, hle]
    ring

/-- Coordinate characterization of polynomiality for an odd-root shift. -/
theorem isPolynomialWeight_oddRootShift_iff {m n : ℕ} (w : Fin (m + n) → ℤ) (k : ℤ) :
    IsPolynomialWeight (oddRootShift w k) ↔
      (∀ x : Fin (m + n), (x : ℕ) < m → 0 ≤ w x + k * (n : ℤ)) ∧
        (∀ x : Fin (m + n), m ≤ (x : ℕ) → k * (m : ℤ) ≤ w x) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [oddRootShift_of_lt w k hx] using h x
    · simpa [oddRootShift_of_le w k hx, sub_nonneg] using h x
  · rintro ⟨h₁, h₂⟩ x
    by_cases hx : (x : ℕ) < m
    · rw [oddRootShift_of_lt w k hx]
      exact h₁ x hx
    · have hle : m ≤ (x : ℕ) := Nat.le_of_not_lt hx
      rw [oddRootShift_of_le w k hle, sub_nonneg]
      exact h₂ x hle

/-- Coordinate characterization of polynomiality for the inverse odd-root shift
`oddRootShift w (-1)`. -/
theorem isPolynomialWeight_oddRootShift_neg_one_iff {m n : ℕ} (w : Fin (m + n) → ℤ) :
    IsPolynomialWeight (oddRootShift w (-1)) ↔
      (∀ x : Fin (m + n), (x : ℕ) < m → (n : ℤ) ≤ w x) ∧
        (∀ x : Fin (m + n), m ≤ (x : ℕ) → 0 ≤ w x + (m : ℤ)) := by
  rw [isPolynomialWeight_oddRootShift_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h₁ x hx
      omega
    · have := h₂ x hx
      omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h₁ x hx
      omega
    · have := h₂ x hx
      omega

/-- If $w : \mathbb{N} \to \mathbb{N}$ contains the $m \times n$ rectangle, then the inverse
odd-root shift `oddRootShift (fun x ↦ (w x : ℤ)) (-1)` is a polynomial weight. -/
theorem isPolynomialWeight_oddRootShift_neg_one_of_containsRectangle {m n : ℕ} {w : ℕ → ℕ}
    (hw : ContainsRectangle m n w) :
    IsPolynomialWeight (oddRootShift (fun x : Fin (m + n) ↦ (w x : ℤ)) (-1)) := by
  rw [isPolynomialWeight_oddRootShift_neg_one_iff]
  refine ⟨fun x hx ↦ ?_, fun x _ ↦ by omega⟩
  exact Int.ofNat_le.mpr (hw (x : ℕ) hx)

end BerezinianAndOddRootShifts

section WeightTruncation

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The $P$-weight truncation submodule $\tau_P(W)$ of a submodule family
$W : \iota \to \mathrm{Sub}_R(M)$, defined as the supremum over weights satisfying $P$. -/
@[expose]
def weightTruncationSubmodule {ι : Type*} (P : ι → Prop) (wt : ι → Submodule R M) :
    Submodule R M :=
  ⨆ μ : {μ : ι // P μ}, wt μ.val

/-- Every weight space at a weight satisfying $P$ lies inside
`PaperLib.SchurSuperalgebra.weightTruncationSubmodule P wt`. -/
theorem le_weightTruncationSubmodule {ι : Type*} (P : ι → Prop) (wt : ι → Submodule R M)
    {μ : ι} (hμ : P μ) : wt μ ≤ weightTruncationSubmodule P wt :=
  le_iSup (fun ν : {ν : ι // P ν} ↦ wt ν.val) ⟨μ, hμ⟩

/-- Monotonicity of `PaperLib.SchurSuperalgebra.weightTruncationSubmodule` with respect to
pointwise implication of predicates. -/
theorem weightTruncationSubmodule_mono_pred {ι : Type*} {P₁ P₂ : ι → Prop}
    (hP : ∀ μ : ι, P₁ μ → P₂ μ) (wt : ι → Submodule R M) :
    weightTruncationSubmodule P₁ wt ≤ weightTruncationSubmodule P₂ wt :=
  iSup_le fun μ ↦ le_weightTruncationSubmodule P₂ wt (hP μ.val μ.property)

/-- Monotonicity of `PaperLib.SchurSuperalgebra.weightTruncationSubmodule` with respect to
pointwise inclusion of weight spaces on $\{ \mu \mid P(\mu) \}$. -/
@[gcongr]
theorem weightTruncationSubmodule_mono {ι : Type*} (P : ι → Prop)
    {wt₁ wt₂ : ι → Submodule R M} (h : ∀ μ : ι, P μ → wt₁ μ ≤ wt₂ μ) :
    weightTruncationSubmodule P wt₁ ≤ weightTruncationSubmodule P wt₂ :=
  iSup_mono fun μ ↦ h μ.val μ.property

/-- If `wt` spans `⊤` and every nonzero weight space satisfies `P`, then
`weightTruncationSubmodule P wt = ⊤`. -/
theorem weightTruncationSubmodule_eq_top {ι : Type*} (P : ι → Prop) (wt : ι → Submodule R M)
    (hspan : (⨆ μ : ι, wt μ) = ⊤) (hP : ∀ μ : ι, wt μ ≠ ⊥ → P μ) :
    weightTruncationSubmodule P wt = ⊤ := by
  refine top_unique ?_
  rw [← hspan, iSup_le_iff]
  intro μ
  by_cases hμ : wt μ = ⊥
  · rw [hμ]
    exact bot_le
  · exact le_weightTruncationSubmodule P wt (hP μ hμ)

/-- For a spanning lattice-independent family `wt`, `weightTruncationSubmodule P wt = ⊤` if and
only if every nonzero weight space satisfies `P`. -/
theorem weightTruncationSubmodule_eq_top_iff {ι : Type*} (P : ι → Prop)
    (wt : ι → Submodule R M) (hind : iSupIndep wt) (hspan : (⨆ μ : ι, wt μ) = ⊤) :
    weightTruncationSubmodule P wt = ⊤ ↔ ∀ μ : ι, wt μ ≠ ⊥ → P μ := by
  refine ⟨fun htop μ hne ↦ by_contra fun hP ↦ hne ?_,
    fun hP ↦ weightTruncationSubmodule_eq_top P wt hspan hP⟩
  have hle : weightTruncationSubmodule P wt ≤ ⨆ ν : ι, ⨆ (_ : ν ≠ μ), wt ν :=
    iSup_le fun ν ↦ le_iSup_of_le ν.val (le_iSup_of_le (fun h ↦ hP (h ▸ ν.property)) le_rfl)
  have hdisj : Disjoint (wt μ) (weightTruncationSubmodule P wt) :=
    (iSupIndep_def.mp hind μ).mono_right hle
  rw [htop, disjoint_top] at hdisj
  exact hdisj

/-- The polynomial truncation submodule $\tau_{\ge 0}(W)$ of a weight-space family
$W : (\kappa \to \mathbb{Z}) \to \mathrm{Sub}_R(M)$. -/
@[expose]
def polynomialTruncationSubmodule {κ : Type*} (wt : (κ → ℤ) → Submodule R M) :
    Submodule R M :=
  weightTruncationSubmodule IsPolynomialWeight wt

/-- Every weight space at a polynomial weight is contained in
`PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule`. -/
theorem le_polynomialTruncationSubmodule_of_isPolynomialWeight {κ : Type*}
    (wt : (κ → ℤ) → Submodule R M) {μ : κ → ℤ} (hμ : IsPolynomialWeight μ) :
    wt μ ≤ polynomialTruncationSubmodule wt :=
  le_weightTruncationSubmodule IsPolynomialWeight wt hμ

/-- Monotonicity of `PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule` with respect to
pointwise inclusion on polynomial weights. -/
@[gcongr]
theorem polynomialTruncationSubmodule_mono {κ : Type*}
    {wt₁ wt₂ : (κ → ℤ) → Submodule R M}
    (h : ∀ μ : κ → ℤ, IsPolynomialWeight μ → wt₁ μ ≤ wt₂ μ) :
    polynomialTruncationSubmodule wt₁ ≤ polynomialTruncationSubmodule wt₂ :=
  weightTruncationSubmodule_mono IsPolynomialWeight h

/-- If `wt` spans `⊤` and every nonzero weight space is bounded below pointwise by a polynomial
weight `b`, then `polynomialTruncationSubmodule wt = ⊤`. -/
theorem polynomialTruncationSubmodule_eq_top_of_lowerBound {κ : Type*}
    (wt : (κ → ℤ) → Submodule R M) (hspan : (⨆ μ : κ → ℤ, wt μ) = ⊤) (b : κ → ℤ)
    (hb : IsPolynomialWeight b) (hlow : ∀ μ : κ → ℤ, wt μ ≠ ⊥ → ∀ x : κ, b x ≤ μ x) :
    polynomialTruncationSubmodule wt = ⊤ :=
  weightTruncationSubmodule_eq_top IsPolynomialWeight wt hspan fun μ hμ x ↦
    (hb x).trans (hlow μ hμ x)

/-- For any $w : \kappa \to \mathbb{N}$, the weight space at its integer cast lies in
`PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule`. -/
theorem natCast_le_polynomialTruncationSubmodule {κ : Type*}
    (wt : (κ → ℤ) → Submodule R M) (w : κ → ℕ) :
    wt (fun x ↦ (w x : ℤ)) ≤ polynomialTruncationSubmodule wt :=
  le_polynomialTruncationSubmodule_of_isPolynomialWeight wt (isPolynomialWeight_natCast w)

/-- If $w : \mathbb{N} \to \mathbb{N}$ contains the $m \times n$ rectangle and $k \le n$, then
the weight space at `berezinianShift (fun x ↦ (w x : ℤ)) (-k)` lies in
`PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule`. -/
theorem berezinianShift_neg_le_polynomialTruncationSubmodule_of_containsRectangle
    {m n k : ℕ} {w : ℕ → ℕ} (hw : ContainsRectangle m n w) (hk : k ≤ n)
    (wt : (Fin (m + n) → ℤ) → Submodule R M) :
    wt (berezinianShift (fun x : Fin (m + n) ↦ (w x : ℤ)) (-(k : ℤ))) ≤
      polynomialTruncationSubmodule wt :=
  le_polynomialTruncationSubmodule_of_isPolynomialWeight wt
    (isPolynomialWeight_berezinianShift_neg_of_containsRectangle hw hk)

/-- If $w : \mathbb{N} \to \mathbb{N}$ contains the $m \times n$ rectangle, then the weight space
at `oddRootShift (fun x ↦ (w x : ℤ)) (-1)` lies in
`PaperLib.SchurSuperalgebra.polynomialTruncationSubmodule`. -/
theorem oddRootShift_neg_one_le_polynomialTruncationSubmodule_of_containsRectangle
    {m n : ℕ} {w : ℕ → ℕ} (hw : ContainsRectangle m n w)
    (wt : (Fin (m + n) → ℤ) → Submodule R M) :
    wt (oddRootShift (fun x : Fin (m + n) ↦ (w x : ℤ)) (-1)) ≤
      polynomialTruncationSubmodule wt :=
  le_polynomialTruncationSubmodule_of_isPolynomialWeight wt
    (isPolynomialWeight_oddRootShift_neg_one_of_containsRectangle hw)

/-- Shift a weight-space family by $\delta : \kappa \to \mathbb{Z}$ via
$\mu \mapsto W(\mu - \delta)$, modeling tensoring with a $1$-dimensional character of weight
$\delta$. -/
@[expose]
def shiftWeights {κ : Type*} (δ : κ → ℤ) (wt : (κ → ℤ) → Submodule R M) :
    (κ → ℤ) → Submodule R M :=
  fun μ ↦ wt (μ - δ)

/-- Evaluation of `PaperLib.SchurSuperalgebra.shiftWeights`. -/
theorem shiftWeights_apply {κ : Type*} (δ : κ → ℤ) (wt : (κ → ℤ) → Submodule R M)
    (μ : κ → ℤ) : shiftWeights δ wt μ = wt (μ - δ) :=
  rfl

/-- Shifting a weight-space family by $0$ leaves it unchanged. -/
@[simp]
theorem shiftWeights_zero {κ : Type*} (wt : (κ → ℤ) → Submodule R M) :
    shiftWeights (0 : κ → ℤ) wt = wt := by
  ext1 μ
  simp [shiftWeights]

/-- Composition law for `PaperLib.SchurSuperalgebra.shiftWeights`: shifting by $\delta_1$ and then
by $\delta_2$ equals shifting by $\delta_1 + \delta_2$. -/
theorem shiftWeights_add {κ : Type*} (δ₁ δ₂ : κ → ℤ) (wt : (κ → ℤ) → Submodule R M) :
    shiftWeights δ₂ (shiftWeights δ₁ wt) = shiftWeights (δ₁ + δ₂) wt := by
  ext1 μ
  simp [shiftWeights, sub_sub, add_comm]

/-- Weight truncation of a $\delta$-shifted weight family coincides with truncating the original
family along the shifted predicate $\mu \mapsto P(\mu + \delta)$. -/
theorem weightTruncationSubmodule_shiftWeights {κ : Type*} (P : (κ → ℤ) → Prop) (δ : κ → ℤ)
    (wt : (κ → ℤ) → Submodule R M) :
    weightTruncationSubmodule P (shiftWeights δ wt) =
      weightTruncationSubmodule (fun μ ↦ P (μ + δ)) wt := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun μ ↦ ?_
    have hmem : P ((μ.val - δ) + δ) := by simpa [sub_add_cancel] using μ.property
    exact le_weightTruncationSubmodule (fun ν ↦ P (ν + δ)) wt hmem
  · refine iSup_le fun ν ↦ ?_
    have hle : wt ν.val ≤ shiftWeights δ wt (ν.val + δ) := by
      simp [shiftWeights, add_sub_cancel_right]
    exact hle.trans (le_weightTruncationSubmodule P (shiftWeights δ wt) ν.property)

/-- Polynomial truncation after shifting by $k \cdot \beta_{m, n}$ truncates the original weight
family along `fun μ ↦ IsPolynomialWeight (berezinianShift μ k)`. -/
theorem polynomialTruncationSubmodule_shiftWeights_berezinian {m n : ℕ} (k : ℤ)
    (wt : (Fin (m + n) → ℤ) → Submodule R M) :
    polynomialTruncationSubmodule (shiftWeights (k • berezinianWeight m n) wt) =
      weightTruncationSubmodule (fun μ ↦ IsPolynomialWeight (berezinianShift μ k)) wt := by
  rw [polynomialTruncationSubmodule, weightTruncationSubmodule_shiftWeights]
  simp_rw [← berezinianShift_eq_add_smul]

/-- Polynomial truncation after shifting by $k \cdot 2\rho_1$ truncates the original weight family
along `fun μ ↦ IsPolynomialWeight (oddRootShift μ k)`. -/
theorem polynomialTruncationSubmodule_shiftWeights_oddRoot {m n : ℕ} (k : ℤ)
    (wt : (Fin (m + n) → ℤ) → Submodule R M) :
    polynomialTruncationSubmodule (shiftWeights (k • oddRootSumWeight m n) wt) =
      weightTruncationSubmodule (fun μ ↦ IsPolynomialWeight (oddRootShift μ k)) wt := by
  rw [polynomialTruncationSubmodule, weightTruncationSubmodule_shiftWeights]
  simp_rw [← oddRootShift_eq_add_smul]

end WeightTruncation

section Examples

-- Non-vacuity and sharpness for `IsPartitionSeq`:
-- (1) `(2, 1, 0, ...)` is a partition sequence.
example : IsPartitionSeq (fun i ↦ 2 - i) :=
  ⟨fun _ _ hab ↦ Nat.sub_le_sub_left hab 2, 2, fun _ hi ↦ Nat.sub_eq_zero_of_le hi⟩

-- (2) Constant `1` is antitone yet not eventually zero, hence not a partition sequence.
example : Antitone (fun _ : ℕ ↦ 1) ∧ ¬ IsPartitionSeq (fun _ : ℕ ↦ 1) := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := h.exists_eventually_zero
  have h1 := hN N le_rfl
  omega

-- (3) A sequence supported at `{1}` is eventually zero yet not antitone.
example : (∃ N, ∀ i, N ≤ i → (if i = 1 then 1 else 0) = 0) ∧
    ¬ IsPartitionSeq (fun i ↦ if i = 1 then 1 else 0) := by
  refine ⟨⟨2, fun i hi ↦ ite_eq_right (by omega)⟩, fun h ↦ ?_⟩
  have hle := h.antitone (Nat.zero_le 1)
  simp at hle

-- Non-vacuity and sharpness for `IsHookWeight`, `ContainsRectangle`, and `IsRectangleHookWeight`:
-- `(2, 1, 0, ...)` is a rectangle `(1 | 1)`-hook weight; `(3, 2, 1, 0, ...)` is a partition
-- sequence that fails `IsHookWeight 1 1`; constant `0` is `(1 | 1)`-hook but fails
-- `ContainsRectangle 1 1` and `IsRectangleHookWeight 1 1`; constant `1` contains the `1 × 1`
-- rectangle yet fails `IsRectangleHookWeight 1 1`.
example : IsRectangleHookWeight 1 1 (fun i ↦ 2 - i) := by
  refine ⟨⟨⟨fun _ _ hab ↦ Nat.sub_le_sub_left hab 2, 2, fun _ hi ↦ Nat.sub_eq_zero_of_le hi⟩,
    by decide⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := by omega
  simp [hi0]

example : IsPartitionSeq (fun i ↦ 3 - i) ∧ ¬ IsHookWeight 1 1 (fun i ↦ 3 - i) := by
  refine ⟨⟨fun _ _ hab ↦ Nat.sub_le_sub_left hab 3, 3, fun _ hi ↦ Nat.sub_eq_zero_of_le hi⟩,
    fun h ↦ ?_⟩
  have hrow := h.row_le
  omega

example : IsHookWeight 1 1 (fun _ ↦ 0) ∧ ¬ ContainsRectangle 1 1 (fun _ ↦ 0) ∧
    ¬ IsRectangleHookWeight 1 1 (fun _ ↦ 0) := by
  refine ⟨⟨isPartitionSeq_zero, by decide⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h 0 (by decide)
    simp at h0
  · have h0 := h.containsRectangle 0 (by decide)
    simp at h0

example : ContainsRectangle 1 1 (fun _ ↦ 1) ∧ ¬ IsRectangleHookWeight 1 1 (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ le_rfl, fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := h.isHookWeight.isPartitionSeq.exists_eventually_zero
  have h1 := hN N le_rfl
  simp at h1

-- Non-vacuity and non-tautology for `IsPolynomialWeight`.
example : IsPolynomialWeight (![2, 0] : Fin 2 → ℤ) := by
  intro x
  fin_cases x <;> decide

example : ¬ IsPolynomialWeight (![-1, 2] : Fin 2 → ℤ) := by
  intro h
  have h0 := h 0
  simp at h0

-- Separation between `berezinianWeight` and `oddRootSumWeight` at `(m, n) = (2, 1)`:
-- `berezinianWeight 2 1` has sum `1`, while `oddRootSumWeight 2 1` has sum `0`.
example : berezinianWeight 2 1 ≠ oddRootSumWeight 2 1 ∧
    ∑ x : Fin (2 + 1), berezinianWeight 2 1 x ≠ ∑ x : Fin (2 + 1), oddRootSumWeight 2 1 x := by
  rw [sum_berezinianWeight, sum_oddRootSumWeight]
  refine ⟨fun h ↦ ?_, by decide⟩
  have h2 := congr_fun h 2
  have hb : berezinianWeight 2 1 2 = -1 := berezinianWeight_of_le (m := 2) (n := 1) le_rfl
  have ho : oddRootSumWeight 2 1 2 = -2 := oddRootSumWeight_of_le (m := 2) (n := 1) le_rfl
  omega

-- Nontrivial proper `polynomialTruncationSubmodule` and Berezinian shift recovery on `ℤ × ℤ`.
example :
    ∃ wt : (Fin (1 + 1) → ℤ) → Submodule ℤ (ℤ × ℤ),
      iSupIndep wt ∧ (⨆ μ, wt μ) = ⊤ ∧
        polynomialTruncationSubmodule wt ≠ ⊥ ∧
        polynomialTruncationSubmodule wt ≠ ⊤ ∧
        polynomialTruncationSubmodule (shiftWeights ((1 : ℤ) • berezinianWeight 1 1) wt) = ⊤ := by
  classical
  let μ₀ : Fin (1 + 1) → ℤ := ![2, 1]
  let μ₁ : Fin (1 + 1) → ℤ := ![-1, 1]
  let S₀ : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {((1 : ℤ), (0 : ℤ))}
  let S₁ : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {((0 : ℤ), (1 : ℤ))}
  let wt : (Fin (1 + 1) → ℤ) → Submodule ℤ (ℤ × ℤ) := fun μ ↦
    if μ = μ₀ then S₀ else if μ = μ₁ then S₁ else ⊥
  have hμ01 : μ₀ ≠ μ₁ := fun h ↦ by
    have := congr_fun h 0
    simp [μ₀, μ₁] at this
  have hS0_mem : ∀ x ∈ S₀, x.snd = 0 := by
    intro x hx
    dsimp only [S₀] at hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp
  have hS1_mem : ∀ x ∈ S₁, x.fst = 0 := by
    intro x hx
    dsimp only [S₁] at hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp
  have hind : iSupIndep wt := by
    rw [iSupIndep_def]
    intro μ
    by_cases h0 : μ = μ₀
    · subst h0
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hx0, hxrest⟩
      have hle : (⨆ ν, ⨆ (_ : ν ≠ μ₀), wt ν) ≤ S₁ := by
        refine iSup_le fun ν ↦ iSup_le fun hne ↦ ?_
        by_cases h1 : ν = μ₁
        · simp [wt, h1, hμ01.symm]
        · simp [wt, hne, h1]
      have hxS0 : x ∈ S₀ := by simpa [wt] using hx0
      have hxS1 : x ∈ S₁ := hle hxrest
      ext <;> [exact hS1_mem x hxS1; exact hS0_mem x hxS0]
    · by_cases h1 : μ = μ₁
      · subst h1
        rw [disjoint_iff, Submodule.eq_bot_iff]
        intro x ⟨hx1, hxrest⟩
        have hle : (⨆ ν, ⨆ (_ : ν ≠ μ₁), wt ν) ≤ S₀ := by
          refine iSup_le fun ν ↦ iSup_le fun hne ↦ ?_
          by_cases h0' : ν = μ₀
          · simp [wt, h0']
          · simp [wt, hne, h0']
        have hxS1 : x ∈ S₁ := by simpa [wt, h0] using hx1
        have hxS0 : x ∈ S₀ := hle hxrest
        ext <;> [exact hS1_mem x hxS1; exact hS0_mem x hxS0]
      · simp [wt, h0, h1]
  have hspan : (⨆ μ, wt μ) = ⊤ := by
    refine top_unique fun ⟨a, b⟩ _ ↦ ?_
    have ha : (a, (0 : ℤ)) ∈ ⨆ μ, wt μ := by
      refine Submodule.mem_iSup_of_mem μ₀ ?_
      simp only [wt, ↓reduceIte, S₀, Submodule.mem_span_singleton]
      exact ⟨a, by ext <;> simp⟩
    have hb : ((0 : ℤ), b) ∈ ⨆ μ, wt μ := by
      refine Submodule.mem_iSup_of_mem μ₁ ?_
      simp only [wt, hμ01.symm, ↓reduceIte, S₁, Submodule.mem_span_singleton]
      exact ⟨b, by ext <;> simp⟩
    simpa using Submodule.add_mem _ ha hb
  have hμ0_poly : IsPolynomialWeight μ₀ := fun x ↦ by fin_cases x <;> decide
  have hμ1_not_poly : ¬ IsPolynomialWeight μ₁ := fun h ↦ by have := h 0; simp [μ₁] at this
  have hne_bot : polynomialTruncationSubmodule wt ≠ ⊥ := by
    intro hbot
    have hle : S₀ ≤ ⊥ := by
      have : wt μ₀ ≤ polynomialTruncationSubmodule wt :=
        le_polynomialTruncationSubmodule_of_isPolynomialWeight wt hμ0_poly
      simpa [wt, hbot] using this
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ S₀ := Submodule.subset_span (Set.mem_singleton _)
    have : ((1 : ℤ), (0 : ℤ)) = 0 := hle hmem
    simp at this
  have hne_top : polynomialTruncationSubmodule wt ≠ ⊤ := by
    rw [ne_eq, polynomialTruncationSubmodule,
      weightTruncationSubmodule_eq_top_iff IsPolynomialWeight wt hind hspan]
    intro h
    apply hμ1_not_poly
    apply h μ₁
    intro hbot
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ S₁ := Submodule.subset_span (Set.mem_singleton _)
    have hmem' : ((0 : ℤ), (1 : ℤ)) ∈ wt μ₁ := by simpa [wt, hμ01.symm] using hmem
    rw [hbot] at hmem'
    simp at hmem'
  have hshift_top :
      polynomialTruncationSubmodule (shiftWeights ((1 : ℤ) • berezinianWeight 1 1) wt) = ⊤ := by
    rw [polynomialTruncationSubmodule_shiftWeights_berezinian]
    refine weightTruncationSubmodule_eq_top _ wt hspan fun μ hμ ↦ ?_
    by_cases h0 : μ = μ₀
    · subst h0
      intro x
      fin_cases x <;> decide
    · by_cases h1 : μ = μ₁
      · subst h1
        intro x
        fin_cases x <;> decide
      · exfalso
        apply hμ
        simp [wt, h0, h1]
  exact ⟨wt, hind, hspan, hne_bot, hne_top, hshift_top⟩

end Examples

end PaperLib.SchurSuperalgebra
