module

public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Algebra.Free
public import Mathlib.Data.Nat.Find

/-!
# Multifold Product-Free Sets, Strongly Product-Free Sets, and the Least Non-Divisor Threshold

This module develops the algebraic and extremal theory of multifold product-free and sum-free
subsets across magmas, semigroups, monoids, finite groups, and cyclic residue rings, together with
Łuczak and Schoen's arithmetic threshold separating `k`-sum-freeness from strong `k`-sum-freeness:

1. **Identity-free multifold products and `k`-product-free / strongly `k`-product-free sets**:
   Over any magma `M` (without requiring `[One M]`), we define `Set.mulFold` and `Set.addFold`. Over
   any semigroup `M`, we prove `Set.mulFold_add`, characterize `Set.mulFold` via `FreeSemigroup`
   evaluation (`Set.mem_mulFold_iff_exists_freeSemigroup`), define `Set.IsKMulFree` and
   `Set.IsStronglyMulFree` (with additive counterparts), prove monoid power and list bridges, and
   establish subsemigroup-restricted injective pushforward (`Set.IsKMulFree.image_of_injOn_mul`,
   `Set.IsStronglyMulFree.image_of_injOn_mul`).
2. **Unique products, divisor-freeness, iterated disjointness, and the sharp `1 / k` group bound**:
   We define `Set.HasUniqueMulProductsIn` and `Set.IsMulDivisorFreeIn`, prove iterated translate
   disjointness `Set.pairwiseDisjoint_iterate_mul_of_isStronglyMulFree`, and deduce the sharp finite
   group bound `k * #A ≤ Fintype.card G` (`Finset.mul_card_le_card_of_isStronglyMulFree`), attained
   on `ZMod k` (`k ≥ 2`) by `{1}` (`Finset.isStronglySumFree_singleton_one_zmod`,
   `Finset.mul_card_singleton_one_zmod_eq`).
3. **Łuczak–Schoen threshold `ρ(k)` and modular separation**: We define `Nat.leastNonDivisorPred`,
   establish `2 ≤ Nat.leastNonDivisorPred k ≤ k` and `Nat.leastNonDivisorPred_eq_iff`, and prove
   `Set.isKSumFree_singleton_one_zmod_leastNonDivisorPred` and
   `Set.not_isStronglySumFree_four_singleton_one_zmod_two`.

## Main declarations

- `Set.mulFold`, `Set.addFold`, `Set.mulFold_add`, `Set.mulFold_succ_eq_iterate`,
  `Set.mulFold_eq_pow`, `Set.mem_mulFold_iff_exists_freeSemigroup`: identity-free `k`-fold products
  and sums, semigroup addition law, iterate/power bridges, and `FreeSemigroup` word evaluation.
- `Set.IsKMulFree`, `Set.IsKSumFree`, `Set.IsStronglyMulFree`, `Set.IsStronglySumFree`,
  `Set.isKMulFree_iff_forall_freeSemigroup`, `Set.isKMulFree_iff_forall_list`,
  `Set.IsKMulFree.one_notMem`, `Set.IsKMulFree.image_of_injOn_mul`,
  `Set.IsStronglyMulFree.image_of_injOn_mul`: `k`-product-free and strongly `k`-product-free sets
  and restricted injective homomorphism transfer.
- `Set.HasUniqueMulProductsIn`, `Set.IsMulDivisorFreeIn`,
  `Set.pairwiseDisjoint_iterate_mul_of_isStronglyMulFree`,
  `Finset.mul_card_le_card_of_isStronglyMulFree`, `Finset.mul_card_le_card_of_isStronglySumFree`,
  `Finset.isStronglySumFree_singleton_one_zmod`, `Finset.mul_card_singleton_one_zmod_eq`: unique
  products, divisor-freeness, iterated disjointness, and the sharp `1 / k` finite-group bound.
- `Nat.leastNonDivisorPred`, `Nat.leastNonDivisorPred_eq_iff`,
  `Set.isKSumFree_singleton_one_zmod_leastNonDivisorPred`,
  `Set.not_isStronglySumFree_four_singleton_one_zmod_two`: Łuczak–Schoen threshold `ρ(k)` and
  modular separation of `k`-sum-freeness from strong `k`-sum-freeness.

## References

* Miquel Ortega, Juanjo Rué, Oriol Serra, *Product-free sets in the free group*,
  arXiv:2302.03748 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### 1. Identity-free multifold products and `k`-product-free / strongly `k`-product-free sets -/

namespace Set

/-- The `k`-fold right-associated pointwise sumset of `S ⊆ M` in an additive magma `M`, defined
without requiring `[Zero M]` by `0 ↦ ∅`, `1 ↦ S`, and `k + 2 ↦ S + addFold S (k + 1)`. -/
def addFold {M : Type*} [Add M] (S : Set M) : ℕ → Set M
  | 0 => ∅
  | 1 => S
  | k + 2 => S + addFold S (k + 1)

/-- The `k`-fold right-associated pointwise product set of `S ⊆ M` in a multiplicative magma `M`,
defined without requiring `[One M]` by `0 ↦ ∅`, `1 ↦ S`, and `k + 2 ↦ S * mulFold S (k + 1)`. -/
@[to_additive existing]
def mulFold {M : Type*} [Mul M] (S : Set M) : ℕ → Set M
  | 0 => ∅
  | 1 => S
  | k + 2 => S * mulFold S (k + 1)

section Magma

variable {M : Type*} [Mul M]

@[to_additive]
theorem mulFold_def (S : Set M) (k : ℕ) :
    mulFold S k = match k with | 0 => ∅ | 1 => S | k + 2 => S * mulFold S (k + 1) := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

@[to_additive (attr := simp, grind =)] theorem mulFold_zero (S : Set M) : mulFold S 0 = ∅ := rfl

@[to_additive (attr := simp, grind =) addFold_one]
theorem mulFold_one (S : Set M) : mulFold S 1 = S := rfl

@[to_additive (attr := grind =)]
theorem mulFold_succ_succ (S : Set M) (k : ℕ) : mulFold S (k + 2) = S * mulFold S (k + 1) := rfl

@[to_additive (attr := simp)] theorem mulFold_two (S : Set M) : mulFold S 2 = S * S := rfl

/-- Subset monotonicity of `Set.mulFold`. -/
@[to_additive /-- Subset monotonicity of `Set.addFold`. -/]
theorem mulFold_mono {S T : Set M} {k : ℕ} (hST : S ⊆ T) : mulFold S k ⊆ mulFold T k := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => cases k with | zero => exact hST | succ _ => exact mul_subset_mul hST ih

@[to_additive (attr := simp)]
theorem mulFold_empty (k : ℕ) : mulFold (∅ : Set M) k = ∅ := by
  cases k with | zero => rfl | succ k => cases k <;> simp [mulFold_succ_succ]

/-- Submagma closure of `Set.mulFold`: if `H * H ⊆ H` and `S ⊆ H`, then `mulFold S k ⊆ H`. -/
@[to_additive /-- Submagma closure of `Set.addFold`: if `H + H ⊆ H` and `S ⊆ H`, then
`addFold S k ⊆ H`. -/]
theorem mulFold_subset {H S : Set M} (hH : H * H ⊆ H) (hSH : S ⊆ H) (k : ℕ) :
    mulFold S k ⊆ H := by
  induction k with
  | zero => exact empty_subset H
  | succ k ih =>
    cases k with | zero => exact hSH | succ _ => exact (mul_subset_mul hSH ih).trans hH

/-- Iterate characterization `Set.mulFold S (k + 1) = (S * ·)^[k] S` over any magma. -/
@[to_additive /-- Iterate characterization `Set.addFold S (k + 1) = (S + ·)^[k] S` over any
additive magma. -/]
theorem mulFold_succ_eq_iterate (S : Set M) (k : ℕ) : mulFold S (k + 1) = (S * ·)^[k] S := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulFold_succ_succ, Function.iterate_succ_apply', ih]

/-- Submagma closure of iterated left pointwise multiplication `(W * ·)^[i] A`. -/
@[to_additive /-- Submagma closure of iterated left pointwise addition `(W + ·)^[i] A`. -/]
theorem iterate_mul_subset {W H A : Set M} (hH : H * H ⊆ H) (hWH : W ⊆ H) (hAH : A ⊆ H)
    (i : ℕ) : (W * ·)^[i] A ⊆ H := by
  induction i with
  | zero => exact hAH
  | succ _ ih => rw [Function.iterate_succ_apply']; exact (mul_subset_mul hWH ih).trans hH

end Magma

section Semigroup

variable {M : Type*} [Semigroup M]

/-- Addition law `mulFold S (m + n) = mulFold S m * mulFold S n` for `1 ≤ m` and `1 ≤ n`. -/
@[to_additive /-- Addition law `addFold S (m + n) = addFold S m + addFold S n` for `1 ≤ m` and
`1 ≤ n`. -/]
theorem mulFold_add {S : Set M} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mulFold S (m + n) = mulFold S m * mulFold S n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hm hn
  induction m with
  | zero => rw [show 0 + 1 + (n + 1) = n + 2 by omega, mulFold_succ_succ, Nat.zero_add, mulFold_one]
  | succ m ih =>
    rw [show m + 1 + 1 + (n + 1) = (m + 1 + n) + 2 by omega, mulFold_succ_succ,
      show m + 1 + n + 1 = m + 1 + (n + 1) by omega, ih, mulFold_succ_succ, mul_assoc]

/-- Word characterization of `Set.mulFold` via `FreeSemigroup` for `1 ≤ k`. -/
@[to_additive /-- Word characterization of `Set.addFold` via `FreeAddSemigroup` for `1 ≤ k`. -/]
theorem mem_mulFold_iff_exists_freeSemigroup {S : Set M} {k : ℕ} {z : M} (hk : 1 ≤ k) :
    z ∈ mulFold S k ↔
      ∃ w : FreeSemigroup M,
        w.length = k ∧ (∀ x ∈ w.head :: w.tail, x ∈ S) ∧ FreeSemigroup.lift id w = z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n generalizing z with
  | zero =>
    simp only [Nat.zero_add, mulFold_one]
    refine ⟨fun hz ↦ ⟨FreeSemigroup.of z, rfl, by simp [FreeSemigroup.of, hz], rfl⟩, ?_⟩
    rintro ⟨⟨a, tl⟩, hlen, hmem, rfl⟩
    have htl : tl = [] := List.length_eq_zero_iff.mp (by simpa [FreeSemigroup.length] using hlen)
    subst htl; exact hmem a List.mem_cons_self
  | succ n ih =>
    rw [mulFold_succ_succ, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      obtain ⟨w', hlen', hmem', rfl⟩ := ih.mp hy
      refine ⟨FreeSemigroup.of a * w',
        by rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, hlen', Nat.add_comm], ?_,
        by simp [FreeSemigroup.lift_of_mul]⟩
      intro x hx
      simp only [FreeSemigroup.of, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hmem' x hx'
    · rintro ⟨⟨a, tl⟩, hlen, hmem, rfl⟩
      have htl_len : tl.length = n + 1 := by simpa [FreeSemigroup.length] using hlen
      cases tl with
      | nil => simp at htl_len
      | cons b tl' =>
        have hw : (⟨a, b :: tl'⟩ : FreeSemigroup M) = FreeSemigroup.of a * ⟨b, tl'⟩ := rfl
        rw [hw, FreeSemigroup.lift_of_mul]
        exact ⟨a, hmem a List.mem_cons_self, FreeSemigroup.lift id ⟨b, tl'⟩,
          ih.mpr ⟨⟨b, tl'⟩, by simpa [FreeSemigroup.length] using htl_len,
            fun x hx ↦ hmem x (List.mem_cons_of_mem a hx), rfl⟩, rfl⟩

/-- A subset `S` of a semigroup `M` is *`k`-product-free* if `Disjoint (mulFold S k) S`. -/
@[to_additive IsKSumFree
/-- A subset `S` of an additive semigroup `M` is *`k`-sum-free* if `Disjoint (addFold S k) S`. -/]
def IsKMulFree (k : ℕ) (S : Set M) : Prop := Disjoint (mulFold S k) S

@[to_additive isKSumFree_def]
theorem isKMulFree_def (k : ℕ) (S : Set M) : IsKMulFree k S = Disjoint (mulFold S k) S := rfl

@[to_additive (attr := grind =) isKSumFree_iff_disjoint_addFold]
theorem isKMulFree_iff_disjoint_mulFold {k : ℕ} {S : Set M} :
    IsKMulFree k S ↔ Disjoint (mulFold S k) S := Iff.rfl

@[to_additive (attr := simp) isKSumFree_zero]
theorem isKMulFree_zero (S : Set M) : IsKMulFree 0 S := by simp [isKMulFree_iff_disjoint_mulFold]

@[to_additive (attr := simp, grind =) isKSumFree_one_iff]
theorem isKMulFree_one_iff {S : Set M} : IsKMulFree 1 S ↔ S = ∅ := by
  simp [isKMulFree_iff_disjoint_mulFold]

/-- `2`-product-freeness coincides with product-freeness (`Set.IsMulFree`). -/
@[to_additive (attr := simp, grind =) isKSumFree_two_iff
/-- `2`-sum-freeness coincides with sum-freeness (`Set.IsSumFree`). -/]
theorem isKMulFree_two_iff {S : Set M} : IsKMulFree 2 S ↔ S.IsMulFree := by
  rw [isKMulFree_iff_disjoint_mulFold, mulFold_two, isMulFree_iff_disjoint_mul]

@[to_additive (attr := simp) isKSumFree_empty]
theorem isKMulFree_empty (k : ℕ) : IsKMulFree k (∅ : Set M) := by
  simp [isKMulFree_iff_disjoint_mulFold]

/-- Word characterization of `Set.IsKMulFree` for `1 ≤ k` via `FreeSemigroup M`. -/
@[to_additive isKSumFree_iff_forall_freeAddSemigroup
/-- Word characterization of `Set.IsKSumFree` for `1 ≤ k` via `FreeAddSemigroup M`. -/]
theorem isKMulFree_iff_forall_freeSemigroup {k : ℕ} {S : Set M} (hk : 1 ≤ k) :
    IsKMulFree k S ↔
      ∀ w : FreeSemigroup M, w.length = k → (∀ x ∈ w.head :: w.tail, x ∈ S) →
        FreeSemigroup.lift id w ∉ S := by
  rw [isKMulFree_iff_disjoint_mulFold, Set.disjoint_left]
  refine ⟨fun h w hlen hmem ↦
    h ((mem_mulFold_iff_exists_freeSemigroup hk).mpr ⟨w, hlen, hmem, rfl⟩), fun h z hz ↦ ?_⟩
  obtain ⟨w, hlen, hmem, rfl⟩ := (mem_mulFold_iff_exists_freeSemigroup hk).mp hz
  exact h w hlen hmem

/-- `k`-product-freeness is hereditary under taking subsets. -/
@[to_additive /-- `k`-sum-freeness is hereditary under taking subsets. -/]
theorem IsKMulFree.mono {k : ℕ} {S T : Set M} (hTS : T ⊆ S) (hS : IsKMulFree k S) :
    IsKMulFree k T := Disjoint.mono (mulFold_mono hTS) hTS hS

/-- A subset `S` of a semigroup `M` is *strongly `k`-product-free* if it is `ℓ`-product-free for
all `2 ≤ ℓ ≤ k`. -/
@[to_additive IsStronglySumFree
/-- A subset `S` of an additive semigroup `M` is *strongly `k`-sum-free* if it is `ℓ`-sum-free for
all `2 ≤ ℓ ≤ k`. -/]
def IsStronglyMulFree (k : ℕ) (S : Set M) : Prop := ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → IsKMulFree ℓ S

@[to_additive isStronglySumFree_def]
theorem isStronglyMulFree_def (k : ℕ) (S : Set M) :
    IsStronglyMulFree k S = ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → IsKMulFree ℓ S := rfl

@[to_additive (attr := grind =) isStronglySumFree_iff]
theorem isStronglyMulFree_iff {k : ℕ} {S : Set M} :
    IsStronglyMulFree k S ↔ ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → IsKMulFree ℓ S := Iff.rfl

@[to_additive (attr := simp) isStronglySumFree_empty]
theorem isStronglyMulFree_empty (k : ℕ) : IsStronglyMulFree k (∅ : Set M) :=
  fun _ _ _ ↦ isKMulFree_empty _

@[to_additive isStronglySumFree_of_lt_two]
theorem isStronglyMulFree_of_lt_two {k : ℕ} {S : Set M} (hk : k < 2) : IsStronglyMulFree k S :=
  fun _ h2 hℓk ↦ absurd (h2.trans hℓk) (by omega)

/-- Strong `2`-product-freeness coincides with product-freeness (`Set.IsMulFree`). -/
@[to_additive (attr := simp, grind =) isStronglySumFree_two_iff
/-- Strong `2`-sum-freeness coincides with sum-freeness (`Set.IsSumFree`). -/]
theorem isStronglyMulFree_two_iff {S : Set M} : IsStronglyMulFree 2 S ↔ S.IsMulFree := by
  refine ⟨fun h ↦ isKMulFree_two_iff.mp (h le_rfl le_rfl), fun h ℓ h2 hℓ2 ↦ ?_⟩
  obtain rfl : ℓ = 2 := le_antisymm hℓ2 h2
  exact isKMulFree_two_iff.mpr h

/-- Extracting `ℓ`-product-freeness (`2 ≤ ℓ ≤ k`) from strong `k`-product-freeness. -/
@[to_additive IsStronglySumFree.isKSumFree
/-- Extracting `ℓ`-sum-freeness (`2 ≤ ℓ ≤ k`) from strong `k`-sum-freeness. -/]
theorem IsStronglyMulFree.isKMulFree {k ℓ : ℕ} {S : Set M} (h : IsStronglyMulFree k S)
    (h2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k) : IsKMulFree ℓ S := h h2 hℓk

/-- Every strongly `k`-product-free subset with `2 ≤ k` is product-free. -/
@[to_additive IsStronglySumFree.isSumFree
/-- Every strongly `k`-sum-free subset with `2 ≤ k` is sum-free. -/]
theorem IsStronglyMulFree.isMulFree {k : ℕ} {S : Set M} (hk : 2 ≤ k)
    (h : IsStronglyMulFree k S) : S.IsMulFree :=
  isKMulFree_two_iff.mp (h.isKMulFree le_rfl hk)

/-- Strong `k`-product-freeness is hereditary under taking subsets. -/
@[to_additive /-- Strong `k`-sum-freeness is hereditary under taking subsets. -/]
theorem IsStronglyMulFree.mono {k : ℕ} {S T : Set M} (hTS : T ⊆ S)
    (hS : IsStronglyMulFree k S) : IsStronglyMulFree k T :=
  fun _ h2 hℓk ↦ (hS h2 hℓk).mono hTS

/-- Strong `k`-product-freeness is antitone in the threshold `k`. -/
@[to_additive /-- Strong `k`-sum-freeness is antitone in the threshold `k`. -/]
theorem IsStronglyMulFree.anti_left {k₁ k₂ : ℕ} {S : Set M} (hk : k₁ ≤ k₂)
    (hS : IsStronglyMulFree k₂ S) : IsStronglyMulFree k₁ S :=
  fun _ h2 hℓ ↦ hS h2 (hℓ.trans hk)

end Semigroup

section Monoid

variable {M : Type*} [Monoid M]

/-- In a monoid `M`, `Set.mulFold S k = S ^ k` for all `1 ≤ k`. -/
@[to_additive /-- In an additive monoid `M`, `Set.addFold S k = k • S` for all `1 ≤ k`. -/]
theorem mulFold_eq_pow {S : Set M} {k : ℕ} (hk : 1 ≤ k) : mulFold S k = S ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n with | zero => simp | succ _ ih => rw [mulFold_succ_succ, ih, ← pow_succ']

/-- In a monoid `M`, `(W * ·)^[i] A = W ^ i * A` for every `i : ℕ`. -/
@[to_additive /-- In an additive monoid `M`, `(W + ·)^[i] A = i • W + A` for every `i : ℕ`. -/]
theorem iterate_mul_eq_pow_mul (W A : Set M) (i : ℕ) : (W * ·)^[i] A = W ^ i * A := by
  induction i with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', ih, ← mul_assoc, ← pow_succ']

@[to_additive]
private lemma mem_pow_iff_exists_list {S : Set M} {k : ℕ} {z : M} :
    z ∈ S ^ k ↔ ∃ l : List M, l.length = k ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = z := by
  induction k generalizing z with
  | zero =>
    simp only [pow_zero, Set.mem_one, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨[], rfl, by simp, h.symm⟩, fun ⟨l, hl, _, hp⟩ ↦ by subst hl; exact hp.symm⟩
  | succ k ih =>
    rw [pow_succ', Set.mem_mul]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      obtain ⟨l, hlen, hmem, rfl⟩ := ih.mp hy
      exact ⟨a :: l, by simp [hlen], List.forall_mem_cons.mpr ⟨ha, hmem⟩, List.prod_cons⟩
    · rintro ⟨l, hlen, hmem, rfl⟩
      cases l with
      | nil => simp at hlen
      | cons a l =>
        obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp hmem
        exact ⟨a, ha, l.prod, ih.mpr ⟨l, by simpa using hlen, hl, rfl⟩, List.prod_cons.symm⟩

/-- In a monoid `M`, for `1 ≤ k`, `S` is `k`-product-free iff `Disjoint (S ^ k) S`. -/
@[to_additive isKSumFree_iff_disjoint_nsmul
/-- In an additive monoid `M`, for `1 ≤ k`, `S` is `k`-sum-free iff `Disjoint (k • S) S`. -/]
theorem isKMulFree_iff_disjoint_pow {k : ℕ} {S : Set M} (hk : 1 ≤ k) :
    IsKMulFree k S ↔ Disjoint (S ^ k) S := by
  rw [isKMulFree_iff_disjoint_mulFold, mulFold_eq_pow hk]

/-- List-product characterization of `Set.IsKMulFree` in a monoid for `1 ≤ k`. -/
@[to_additive isKSumFree_iff_forall_list
/-- List-sum characterization of `Set.IsKSumFree` in an additive monoid for `1 ≤ k`. -/]
theorem isKMulFree_iff_forall_list {k : ℕ} {S : Set M} (hk : 1 ≤ k) :
    IsKMulFree k S ↔ ∀ l : List M, l.length = k → (∀ x ∈ l, x ∈ S) → l.prod ∉ S := by
  rw [isKMulFree_iff_disjoint_pow hk, Set.disjoint_left]
  refine ⟨fun h l hlen hmem ↦ h (mem_pow_iff_exists_list.mpr ⟨l, hlen, hmem, rfl⟩),
    fun h z hz ↦ ?_⟩
  obtain ⟨l, hlen, hmem, rfl⟩ := mem_pow_iff_exists_list.mp hz
  exact h l hlen hmem

/-- For `1 ≤ k`, every `k`-product-free subset of a monoid avoids `1`. -/
@[to_additive /-- For `1 ≤ k`, every `k`-sum-free subset of an additive monoid avoids `0`. -/]
theorem IsKMulFree.one_notMem {k : ℕ} {S : Set M} (hk : 1 ≤ k) (h : IsKMulFree k S) :
    (1 : M) ∉ S := fun h1 ↦
  (isKMulFree_iff_forall_list hk).mp h (List.replicate k 1) List.length_replicate
    (fun _ hx ↦ List.eq_of_mem_replicate hx ▸ h1) (by simpa using h1)

/-- For `2 ≤ k`, every strongly `k`-product-free subset of a monoid avoids `1`. -/
@[to_additive /-- For `2 ≤ k`, every strongly `k`-sum-free subset of an additive monoid avoids
`0`. -/]
theorem IsStronglyMulFree.one_notMem {k : ℕ} {S : Set M} (hk : 2 ≤ k)
    (h : IsStronglyMulFree k S) : (1 : M) ∉ S :=
  (h.isKMulFree le_rfl hk).one_notMem (by omega)

end Monoid

section HomTransfer

@[to_additive]
private lemma image_mulFold_of_mul {M N : Type*} [Mul M] [Mul N] {H S : Set M} {f : M → N}
    (hH : H * H ⊆ H) (hSH : S ⊆ H) (hmul : ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x * f y) :
    ∀ k : ℕ, mulFold (f '' S) k = f '' mulFold S k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [mulFold_succ_succ, mulFold_succ_succ, image_mulFold_of_mul hH hSH hmul (k + 1)]
    have hTK : mulFold S (k + 1) ⊆ H := mulFold_subset hH hSH (k + 1)
    ext z; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, Set.mul_mem_mul ha hb, hmul a (hSH ha) b (hTK hb)⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, Set.mem_image_of_mem f ha, f b, Set.mem_image_of_mem f hb,
        (hmul a (hSH ha) b (hTK hb)).symm⟩

/-- Pulling back a `k`-product-free subset along a semigroup homomorphism yields a `k`-product-free
subset. -/
@[to_additive /-- Pulling back a `k`-sum-free subset along an additive semigroup homomorphism yields
a `k`-sum-free subset. -/]
theorem IsKMulFree.preimage {M N F : Type*} [Semigroup M] [Semigroup N] [FunLike F M N]
    [MulHomClass F M N] (f : F) {k : ℕ} {S : Set N} (hS : IsKMulFree k S) :
    IsKMulFree k (f ⁻¹' S) := by
  rw [isKMulFree_iff_disjoint_mulFold, Set.disjoint_left] at hS ⊢
  intro x hxk hxS
  have himg : f x ∈ mulFold (f '' (f ⁻¹' S)) k := by
    rw [image_mulFold_of_mul (H := Set.univ) (Set.subset_univ _) (Set.subset_univ _)
      (fun a _ b _ ↦ map_mul f a b) k]
    exact Set.mem_image_of_mem f hxk
  exact hS (mulFold_mono (Set.image_preimage_subset f S) himg) hxS

/-- Pulling back a strongly `k`-product-free subset along a semigroup homomorphism yields a strongly
`k`-product-free subset. -/
@[to_additive /-- Pulling back a strongly `k`-sum-free subset along an additive semigroup
homomorphism yields a strongly `k`-sum-free subset. -/]
theorem IsStronglyMulFree.preimage {M N F : Type*} [Semigroup M] [Semigroup N] [FunLike F M N]
    [MulHomClass F M N] (f : F) {k : ℕ} {S : Set N} (hS : IsStronglyMulFree k S) :
    IsStronglyMulFree k (f ⁻¹' S) :=
  fun _ h2 hℓk ↦ (hS h2 hℓk).preimage f

/-- **Restricted injective product-preserving pushforward for `k`-product-free sets**: if
`H * H ⊆ H`, `S ⊆ H`, and `f : M → N` is injective and multiplicative on `H`, then
`S.IsKMulFree k` implies `(f '' S).IsKMulFree k`. -/
@[to_additive /-- **Restricted injective sum-preserving pushforward for `k`-sum-free sets**: if
`H + H ⊆ H`, `S ⊆ H`, and `f : M → N` is injective and additive on `H`, then `S.IsKSumFree k`
implies `(f '' S).IsKSumFree k`. -/]
theorem IsKMulFree.image_of_injOn_mul {M N : Type*} [Semigroup M] [Semigroup N] {H S : Set M}
    {f : M → N} {k : ℕ} (hH : H * H ⊆ H) (hSH : S ⊆ H) (hinj : Set.InjOn f H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x * f y) (hS : S.IsKMulFree k) :
    (f '' S).IsKMulFree k := by
  rw [isKMulFree_iff_disjoint_mulFold, image_mulFold_of_mul hH hSH hmul k, Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact Set.disjoint_left.mp hS hx (hinj (mulFold_subset hH hSH k hx) (hSH hy) hyx.symm ▸ hy)

/-- **Restricted injective product-preserving pushforward for strongly `k`-product-free sets**: if
`H * H ⊆ H`, `S ⊆ H`, and `f : M → N` is injective and multiplicative on `H`, then
`S.IsStronglyMulFree k` implies `(f '' S).IsStronglyMulFree k`. -/
@[to_additive
/-- **Restricted injective sum-preserving pushforward for strongly `k`-sum-free sets**: if
`H + H ⊆ H`, `S ⊆ H`, and `f : M → N` is injective and additive on `H`, then
`S.IsStronglySumFree k` implies `(f '' S).IsStronglySumFree k`. -/]
theorem IsStronglyMulFree.image_of_injOn_mul {M N : Type*} [Semigroup M] [Semigroup N]
    {H S : Set M} {f : M → N} {k : ℕ} (hH : H * H ⊆ H) (hSH : S ⊆ H) (hinj : Set.InjOn f H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x * f y) (hS : S.IsStronglyMulFree k) :
    (f '' S).IsStronglyMulFree k :=
  fun _ h2 hℓk ↦ (hS h2 hℓk).image_of_injOn_mul hH hSH hinj hmul

end HomTransfer

end Set

namespace MulEquiv

section Semigroup

variable {M N : Type*} [Semigroup M] [Semigroup N]

@[to_additive (attr := simp) isKSumFree_preimage_iff]
theorem isKMulFree_preimage_iff (e : M ≃* N) {k : ℕ} {S : Set N} :
    Set.IsKMulFree k (e ⁻¹' S) ↔ Set.IsKMulFree k S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  exact hpre ▸ h.preimage e.symm

/-- Image invariance of `Set.IsKMulFree` under a multiplicative equivalence. -/
@[to_additive (attr := simp) isKSumFree_image_iff
/-- Image invariance of `Set.IsKSumFree` under an additive equivalence. -/]
theorem isKMulFree_image_iff (e : M ≃* N) {k : ℕ} {S : Set M} :
    Set.IsKMulFree k (e '' S) ↔ Set.IsKMulFree k S := by
  have himg : e '' S = e.symm ⁻¹' S := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [himg, isKMulFree_preimage_iff]

@[to_additive (attr := simp) isStronglySumFree_preimage_iff]
theorem isStronglyMulFree_preimage_iff (e : M ≃* N) {k : ℕ} {S : Set N} :
    Set.IsStronglyMulFree k (e ⁻¹' S) ↔ Set.IsStronglyMulFree k S := by
  simp only [Set.isStronglyMulFree_iff, isKMulFree_preimage_iff]

/-- Image invariance of `Set.IsStronglyMulFree` under a multiplicative equivalence. -/
@[to_additive (attr := simp) isStronglySumFree_image_iff
/-- Image invariance of `Set.IsStronglySumFree` under an additive equivalence. -/]
theorem isStronglyMulFree_image_iff (e : M ≃* N) {k : ℕ} {S : Set M} :
    Set.IsStronglyMulFree k (e '' S) ↔ Set.IsStronglyMulFree k S := by
  simp only [Set.isStronglyMulFree_iff, isKMulFree_image_iff]

end Semigroup

end MulEquiv

/-! ### 2. Unique products, divisor-freeness, iterated disjointness, and sharp group bound -/

namespace Set

section UniqueProductsMagma

variable {M : Type*} [Mul M]

/-- A subset `W ⊆ M` has *unique products in `H ⊆ M`* if `w₁ * h₁ = w₂ * h₂` (`w₁, w₂ ∈ W`,
`h₁, h₂ ∈ H`) forces `w₁ = w₂` and `h₁ = h₂`. -/
@[to_additive HasUniqueAddSumsIn
/-- A subset `W ⊆ M` has *unique sums in `H ⊆ M`* if `w₁ + h₁ = w₂ + h₂` (`w₁, w₂ ∈ W`,
`h₁, h₂ ∈ H`) forces `w₁ = w₂` and `h₁ = h₂`. -/]
def HasUniqueMulProductsIn (W H : Set M) : Prop :=
  ∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃h₁⦄, h₁ ∈ H → ∀ ⦃w₂⦄, w₂ ∈ W → ∀ ⦃h₂⦄, h₂ ∈ H →
    w₁ * h₁ = w₂ * h₂ → w₁ = w₂ ∧ h₁ = h₂

@[to_additive hasUniqueAddSumsIn_def]
theorem hasUniqueMulProductsIn_def (W H : Set M) :
    HasUniqueMulProductsIn W H =
      (∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃h₁⦄, h₁ ∈ H → ∀ ⦃w₂⦄, w₂ ∈ W → ∀ ⦃h₂⦄, h₂ ∈ H →
        w₁ * h₁ = w₂ * h₂ → w₁ = w₂ ∧ h₁ = h₂) := rfl

@[to_additive (attr := grind =) hasUniqueAddSumsIn_iff]
theorem hasUniqueMulProductsIn_iff {W H : Set M} :
    HasUniqueMulProductsIn W H ↔
      ∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃h₁⦄, h₁ ∈ H → ∀ ⦃w₂⦄, w₂ ∈ W → ∀ ⦃h₂⦄, h₂ ∈ H →
        w₁ * h₁ = w₂ * h₂ → w₁ = w₂ ∧ h₁ = h₂ := Iff.rfl

@[to_additive (attr := simp) hasUniqueAddSumsIn_empty_left]
theorem hasUniqueMulProductsIn_empty_left (H : Set M) : HasUniqueMulProductsIn ∅ H :=
  fun _ hw ↦ False.elim hw

@[to_additive (attr := simp) hasUniqueAddSumsIn_empty_right]
theorem hasUniqueMulProductsIn_empty_right (W : Set M) : HasUniqueMulProductsIn W ∅ :=
  fun _ _ _ hh ↦ False.elim hh

/-- Every singleton `{g}` in a left-cancellative magma has unique products in any subset `H`. -/
@[to_additive (attr := simp) hasUniqueAddSumsIn_singleton_left
/-- Every singleton `{g}` in a left-cancellative additive magma has unique sums in `H`. -/]
theorem hasUniqueMulProductsIn_singleton_left [IsLeftCancelMul M] (g : M) (H : Set M) :
    HasUniqueMulProductsIn {g} H := by
  intro w₁ hw₁ _ _ w₂ hw₂ _ _ heq
  rcases Set.mem_singleton_iff.mp hw₁ with rfl
  rcases Set.mem_singleton_iff.mp hw₂ with rfl
  exact ⟨rfl, mul_left_cancel heq⟩

/-- Any subset `W` in a right-cancellative magma has unique products in every singleton `{h}`. -/
@[to_additive (attr := simp) hasUniqueAddSumsIn_singleton_right
/-- Any subset `W` in a right-cancellative additive magma has unique sums in `{h}`. -/]
theorem hasUniqueMulProductsIn_singleton_right [IsRightCancelMul M] (W : Set M) (h : M) :
    HasUniqueMulProductsIn W {h} := by
  intro _ _ h₁ hh₁ _ _ h₂ hh₂ heq
  rcases Set.mem_singleton_iff.mp hh₁ with rfl
  rcases Set.mem_singleton_iff.mp hh₂ with rfl
  exact ⟨mul_right_cancel heq, rfl⟩

@[to_additive]
theorem HasUniqueMulProductsIn.mono {W₁ W₂ H₁ H₂ : Set M} (hW : W₁ ⊆ W₂) (hH : H₁ ⊆ H₂)
    (h : HasUniqueMulProductsIn W₂ H₂) : HasUniqueMulProductsIn W₁ H₁ :=
  fun _ hw₁ _ hh₁ _ hw₂ _ hh₂ heq ↦ h (hW hw₁) (hH hh₁) (hW hw₂) (hH hh₂) heq

@[to_additive]
theorem HasUniqueMulProductsIn.mono_left {W₁ W₂ H : Set M} (hW : W₁ ⊆ W₂)
    (h : HasUniqueMulProductsIn W₂ H) : HasUniqueMulProductsIn W₁ H := h.mono hW subset_rfl

@[to_additive]
theorem HasUniqueMulProductsIn.mono_right {W H₁ H₂ : Set M} (hH : H₁ ⊆ H₂)
    (h : HasUniqueMulProductsIn W H₂) : HasUniqueMulProductsIn W H₁ := h.mono subset_rfl hH

/-- A subset `W ⊆ M` is *divisor-free in `H ⊆ M`* if `u * t ≠ v` for all `u, v ∈ W` and `t ∈ H`. -/
@[to_additive /-- A subset `W ⊆ M` is *additively divisor-free in `H ⊆ M`* if `u + t ≠ v` for all
`u, v ∈ W` and `t ∈ H`. -/]
def IsMulDivisorFreeIn (W H : Set M) : Prop :=
  ∀ ⦃u⦄, u ∈ W → ∀ ⦃v⦄, v ∈ W → ∀ ⦃t⦄, t ∈ H → u * t ≠ v

@[to_additive]
theorem isMulDivisorFreeIn_def (W H : Set M) :
    IsMulDivisorFreeIn W H = ∀ ⦃u⦄, u ∈ W → ∀ ⦃v⦄, v ∈ W → ∀ ⦃t⦄, t ∈ H → u * t ≠ v := rfl

@[to_additive (attr := grind =)]
theorem isMulDivisorFreeIn_iff {W H : Set M} :
    IsMulDivisorFreeIn W H ↔ ∀ ⦃u⦄, u ∈ W → ∀ ⦃v⦄, v ∈ W → ∀ ⦃t⦄, t ∈ H → u * t ≠ v := Iff.rfl

@[to_additive (attr := simp)]
theorem isMulDivisorFreeIn_empty_left (H : Set M) : IsMulDivisorFreeIn ∅ H :=
  fun _ hu ↦ False.elim hu

@[to_additive (attr := simp)]
theorem isMulDivisorFreeIn_empty_right (W : Set M) : IsMulDivisorFreeIn W ∅ :=
  fun _ _ _ _ _ ht ↦ False.elim ht

@[to_additive (attr := simp, grind =)]
theorem isMulDivisorFreeIn_singleton_left_iff {g : M} {H : Set M} :
    IsMulDivisorFreeIn {g} H ↔ ∀ t ∈ H, g * t ≠ g := by simp [isMulDivisorFreeIn_iff]

@[to_additive (attr := simp, grind =)]
theorem isMulDivisorFreeIn_singleton_right_iff {W : Set M} {t : M} :
    IsMulDivisorFreeIn W {t} ↔ ∀ u ∈ W, ∀ v ∈ W, u * t ≠ v := by simp [isMulDivisorFreeIn_iff]

/-- A subset `S` is divisor-free in itself iff `S` is product-free (`Set.IsMulFree`). -/
@[to_additive /-- A subset `S` is additively divisor-free in itself iff `S` is sum-free. -/]
theorem isMulDivisorFreeIn_self_iff {S : Set M} : IsMulDivisorFreeIn S S ↔ S.IsMulFree := by
  rw [isMulDivisorFreeIn_iff, isMulFree_iff]
  exact ⟨fun h a ha b hb hab ↦ h ha hab hb rfl, fun h u hu v hv t ht hut ↦ h hu ht (hut ▸ hv)⟩

@[to_additive]
theorem IsMulDivisorFreeIn.mono {W₁ W₂ H₁ H₂ : Set M} (hW : W₁ ⊆ W₂) (hH : H₁ ⊆ H₂)
    (h : IsMulDivisorFreeIn W₂ H₂) : IsMulDivisorFreeIn W₁ H₁ :=
  fun _ hu _ hv _ ht ↦ h (hW hu) (hW hv) (hH ht)

@[to_additive]
theorem IsMulDivisorFreeIn.mono_left {W₁ W₂ H : Set M} (hW : W₁ ⊆ W₂)
    (h : IsMulDivisorFreeIn W₂ H) : IsMulDivisorFreeIn W₁ H := h.mono hW subset_rfl

@[to_additive]
theorem IsMulDivisorFreeIn.mono_right {W H₁ H₂ : Set M} (hH : H₁ ⊆ H₂)
    (h : IsMulDivisorFreeIn W H₂) : IsMulDivisorFreeIn W H₁ := h.mono subset_rfl hH

@[to_additive]
private lemma disjoint_iterate_mul_of_hasUniqueMulProductsIn {W H A B : Set M} (hH : H * H ⊆ H)
    (hWH : W ⊆ H) (hAH : A ⊆ H) (hBH : B ⊆ H) (huniq : HasUniqueMulProductsIn W H)
    (hAB : Disjoint A B) : ∀ i : ℕ, Disjoint ((W * ·)^[i] A) ((W * ·)^[i] B)
  | 0 => hAB
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, a, ha, rfl⟩ ⟨w₂, hw₂, b, hb, heq⟩
    obtain ⟨-, rfl⟩ := huniq hw₁ (iterate_mul_subset hH hWH hAH i ha) hw₂
      (iterate_mul_subset hH hWH hBH i hb) heq.symm
    exact Set.disjoint_left.mp
      (disjoint_iterate_mul_of_hasUniqueMulProductsIn hH hWH hAH hBH huniq hAB i) ha hb

end UniqueProductsMagma

section UniqueProductsDivisorBridge

/-- In a unital magma with `1 ∈ H`, unique products in `H` imply divisor-freeness in `H \ {1}`. -/
@[to_additive /-- In an additive magma with zero and `0 ∈ H`, unique sums in `H` imply additive
divisor-freeness in `H \ {0}`. -/]
theorem HasUniqueMulProductsIn.isMulDivisorFreeIn_diff_singleton_one {M : Type*} [MulOneClass M]
    {W H : Set M} (h1 : (1 : M) ∈ H) (huniq : HasUniqueMulProductsIn W H) :
    IsMulDivisorFreeIn W (H \ {1}) := fun _ hu _ hv _ ⟨htH, ht1⟩ hut ↦
  ht1 (huniq hu htH hv h1 (by rw [hut, mul_one])).2

/-- In a group `G`, for `H ⊆ G` containing `1` and closed under `x * y⁻¹`, `W` has unique products
in `H` iff `W` is divisor-free in `H \ {1}`. -/
@[to_additive hasUniqueAddSumsIn_iff_isAddDivisorFreeIn_diff_singleton_zero
/-- In an additive group `G`, for `H ⊆ G` containing `0` and closed under `x - y`, `W` has unique
sums in `H` iff `W` is additively divisor-free in `H \ {0}`. -/]
theorem hasUniqueMulProductsIn_iff_isMulDivisorFreeIn_diff_singleton_one {G : Type*} [Group G]
    {W H : Set G} (h1 : (1 : G) ∈ H) (hdiv : ∀ x ∈ H, ∀ y ∈ H, x * y⁻¹ ∈ H) :
    HasUniqueMulProductsIn W H ↔ IsMulDivisorFreeIn W (H \ {1}) := by
  refine ⟨fun h ↦ h.isMulDivisorFreeIn_diff_singleton_one h1,
    fun h w₁ hw₁ h₁ hh₁ w₂ hw₂ h₂ hh₂ heq ↦ ?_⟩
  have hmul : w₁ * (h₁ * h₂⁻¹) = w₂ := by rw [← mul_assoc, heq, mul_inv_cancel_right]
  have hq1 : h₁ * h₂⁻¹ = 1 := by
    by_contra hne; exact h hw₁ hw₂ ⟨hdiv h₁ hh₁ h₂ hh₂, hne⟩ hmul
  obtain rfl : h₁ = h₂ := mul_inv_eq_one.mp hq1
  exact ⟨mul_right_cancel heq, rfl⟩

end UniqueProductsDivisorBridge

section IteratedDisjointness

variable {M : Type*} [Semigroup M]

@[to_additive]
private lemma iterate_mul_subset_mulFold {W S : Set M} (hWS : W ⊆ S) :
    ∀ d : ℕ, (W * ·)^[d] S ⊆ mulFold S (d + 1)
  | 0 => subset_rfl
  | d + 1 => by
    rw [Function.iterate_succ_apply', mulFold_succ_succ]
    exact mul_subset_mul hWS (iterate_mul_subset_mulFold hWS d)

/-- **Pairwise disjointness of iterated product sets from strong `k`-product-freeness**: if
`H * H ⊆ H`, `W ⊆ S ⊆ H`, `S.IsStronglyMulFree k`, and `HasUniqueMulProductsIn W H`, then
`(W * ·)^[i] S` (`0 ≤ i < k`) are pairwise disjoint. -/
@[to_additive pairwiseDisjoint_iterate_add_of_isStronglySumFree
/-- **Pairwise disjointness of iterated sumsets from strong `k`-sum-free sets**: if `H + H ⊆ H`,
`W ⊆ S ⊆ H`, `S.IsStronglySumFree k`, and `HasUniqueAddSumsIn W H`, then `(W + ·)^[i] S`
(`0 ≤ i < k`) are pairwise disjoint. -/]
theorem pairwiseDisjoint_iterate_mul_of_isStronglyMulFree {H S W : Set M} {k : ℕ}
    (hH : H * H ⊆ H) (hSH : S ⊆ H) (hWS : W ⊆ S) (hS : S.IsStronglyMulFree k)
    (huniq : HasUniqueMulProductsIn W H) :
    (Finset.range k : Set ℕ).PairwiseDisjoint (fun i ↦ (W * ·)^[i] S) := by
  have hWH : W ⊆ H := hWS.trans hSH
  have hlt : ∀ {i j : ℕ}, i < j → j < k → Disjoint ((W * ·)^[i] S) ((W * ·)^[j] S) := by
    intro i j hij hjk
    let d : ℕ := j - i
    have hj : j = i + d := (Nat.add_sub_of_le hij.le).symm
    have hdisj0 : Disjoint S ((W * ·)^[d] S) :=
      (hS.isKMulFree (by omega) (by omega)).symm.mono_right (iterate_mul_subset_mulFold hWS d)
    rw [hj, Function.iterate_add_apply]
    exact disjoint_iterate_mul_of_hasUniqueMulProductsIn hH hWH hSH
      (iterate_mul_subset hH hWH hSH d) huniq hdisj0 i
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h hj) (fun h ↦ (hlt h hi).symm)

/-- For `1 ≤ k` and `m : ℕ`, `{(1 : ZMod m)}` is `k`-sum-free in `ZMod m` iff `¬ m ∣ k - 1`. -/
theorem isKSumFree_singleton_one_zmod_iff {k m : ℕ} (hk : 1 ≤ k) :
    Set.IsKSumFree k ({(1 : ZMod m)} : Set (ZMod m)) ↔ ¬ m ∣ k - 1 := by
  rw [isKSumFree_iff_disjoint_nsmul hk, Set.nsmul_singleton, Set.disjoint_singleton, nsmul_one]
  have hk_eq : (k : ZMod m) = ((k - 1 : ℕ) : ZMod m) + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    push_cast; rfl
  rw [hk_eq, ← sub_ne_zero, add_sub_cancel_right, Ne, ZMod.natCast_eq_zero_iff]

end IteratedDisjointness

end Set

namespace Finset

section FiniteGroupBound

/-- **Sharp `1 / k` cardinality bound for strongly `k`-product-free subsets of finite groups**: in
any finite group `G`, `(A : Set G).IsStronglyMulFree k` implies `k * #A ≤ Fintype.card G`. -/
@[to_additive mul_card_le_card_of_isStronglySumFree
/-- **Sharp `1 / k` cardinality bound for strongly `k`-sum-free subsets of finite additive groups**:
in any finite additive group `G`, `(A : Set G).IsStronglySumFree k` implies
`k * #A ≤ Fintype.card G`. -/]
theorem mul_card_le_card_of_isStronglyMulFree {G : Type*} [Group G] [Fintype G] {A : Finset G}
    {k : ℕ} (hA : Set.IsStronglyMulFree k (A : Set G)) :
    k * #A ≤ Fintype.card G := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let B : ℕ → Finset G := fun i ↦ A.map ⟨(a₀ ^ i * ·), mul_right_injective (a₀ ^ i)⟩
    have hB_coe : ∀ i : ℕ, (B i : Set G) = ({a₀} * ·)^[i] (A : Set G) := fun i ↦ by
      rw [Set.iterate_mul_eq_pow_mul, Set.singleton_pow]; ext x; simp [B]
    have hdisj_set := Set.pairwiseDisjoint_iterate_mul_of_isStronglyMulFree
      (H := Set.univ) (S := (A : Set G)) (W := {a₀})
      (Set.subset_univ _) (Set.subset_univ _) (Set.singleton_subset_iff.mpr ha₀) hA
      (Set.hasUniqueMulProductsIn_singleton_left a₀ Set.univ)
    have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint B := fun i hi j hj hij ↦
      Finset.disjoint_coe.mp (by rw [hB_coe i, hB_coe j]; exact hdisj_set hi hj hij)
    have hcard : #((Finset.range k).biUnion B) ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_biUnion hdisj] at hcard
    simpa [B] using hcard
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- For every `k : ℕ`, `{(1 : ZMod k)}` is strongly `k`-sum-free in `ZMod k`. -/
theorem isStronglySumFree_singleton_one_zmod (k : ℕ) :
    Set.IsStronglySumFree k (({(1 : ZMod k)} : Finset (ZMod k)) : Set (ZMod k)) := by
  rw [Finset.coe_singleton]
  intro ℓ h2 hℓk
  rw [Set.isKSumFree_singleton_one_zmod_iff (by omega)]
  exact fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- Attainment equality `k * #({1} : Finset (ZMod k)) = Fintype.card (ZMod k)` in `ZMod k`. -/
theorem mul_card_singleton_one_zmod_eq (k : ℕ) [NeZero k] :
    k * #({(1 : ZMod k)} : Finset (ZMod k)) = Fintype.card (ZMod k) := by
  rw [Finset.card_singleton, mul_one, ZMod.card]

/-- Nontrivial attainment witness on `ZMod k` (`k ≥ 2`) for
`Finset.mul_card_le_card_of_isStronglySumFree`. -/
theorem nontrivial_and_isStronglySumFree_singleton_one_zmod {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    Nontrivial (ZMod k) ∧
      Set.IsStronglySumFree k (({(1 : ZMod k)} : Finset (ZMod k)) : Set (ZMod k)) ∧
      k * #({(1 : ZMod k)} : Finset (ZMod k)) = Fintype.card (ZMod k) := by
  have : Fact (1 < k) := ⟨hk⟩
  exact ⟨inferInstance, isStronglySumFree_singleton_one_zmod k, mul_card_singleton_one_zmod_eq k⟩

end FiniteGroupBound

end Finset

/-! ### 3. Łuczak–Schoen least non-divisor threshold `ρ(k)` and modular separation -/

namespace Nat

/-- For every `k ≥ 2`, there exists `ℓ ≥ 1` not dividing `k - 1` (witnessed by `ℓ = k`). -/
theorem exists_pos_not_dvd_pred {k : ℕ} (hk : 2 ≤ k) : ∃ ℓ, 1 ≤ ℓ ∧ ¬ ℓ ∣ k - 1 :=
  ⟨k, by omega, fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)⟩

/-- The **Łuczak–Schoen threshold** `Nat.leastNonDivisorPred k` (`ρ(k)`): the least positive integer
`ℓ ≥ 1` not dividing `k - 1` for `k ≥ 2` (and `0` for `k < 2`). -/
def leastNonDivisorPred (k : ℕ) : ℕ :=
  if hk : 2 ≤ k then Nat.find (exists_pos_not_dvd_pred hk) else 0

theorem leastNonDivisorPred_def (k : ℕ) :
    leastNonDivisorPred k =
      if hk : 2 ≤ k then Nat.find (exists_pos_not_dvd_pred hk) else 0 := rfl

theorem leastNonDivisorPred_of_lt_two {k : ℕ} (hk : k < 2) : leastNonDivisorPred k = 0 := by
  have hnot : ¬ 2 ≤ k := by omega
  simp only [leastNonDivisorPred_def, hnot, ↓reduceDIte]

@[simp, grind =] theorem leastNonDivisorPred_zero : leastNonDivisorPred 0 = 0 := rfl

@[simp, grind =] theorem leastNonDivisorPred_one : leastNonDivisorPred 1 = 0 := rfl

/-- Positivity `0 < Nat.leastNonDivisorPred k` for `k ≥ 2`. -/
theorem leastNonDivisorPred_pos {k : ℕ} (hk : 2 ≤ k) : 0 < leastNonDivisorPred k := by
  simp only [leastNonDivisorPred_def, hk, ↓reduceDIte]
  exact (Nat.find_spec (exists_pos_not_dvd_pred hk)).1

/-- Non-divisibility `¬ Nat.leastNonDivisorPred k ∣ k - 1` for `k ≥ 2`. -/
theorem not_dvd_pred_leastNonDivisorPred {k : ℕ} (hk : 2 ≤ k) :
    ¬ leastNonDivisorPred k ∣ k - 1 := by
  simp only [leastNonDivisorPred_def, hk, ↓reduceDIte]
  exact (Nat.find_spec (exists_pos_not_dvd_pred hk)).2

/-- Lower bound `2 ≤ Nat.leastNonDivisorPred k` for `k ≥ 2`. -/
theorem two_le_leastNonDivisorPred {k : ℕ} (hk : 2 ≤ k) : 2 ≤ leastNonDivisorPred k := by
  have hpos := leastNonDivisorPred_pos hk
  have hndvd := not_dvd_pred_leastNonDivisorPred hk
  by_contra hlt
  have h1 : leastNonDivisorPred k = 1 := by omega
  exact hndvd (h1 ▸ one_dvd (k - 1))

/-- Upper bound `Nat.leastNonDivisorPred k ≤ k` for `k ≥ 2`. -/
theorem leastNonDivisorPred_le {k : ℕ} (hk : 2 ≤ k) : leastNonDivisorPred k ≤ k := by
  simp only [leastNonDivisorPred_def, hk, ↓reduceDIte]
  exact Nat.find_min' (exists_pos_not_dvd_pred hk)
    ⟨by omega, fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)⟩

/-- Every positive integer strictly below `Nat.leastNonDivisorPred k` divides `k - 1`. -/
theorem dvd_pred_of_lt_leastNonDivisorPred {ℓ k : ℕ} (hk : 2 ≤ k) (h1 : 1 ≤ ℓ)
    (hlt : ℓ < leastNonDivisorPred k) : ℓ ∣ k - 1 := by
  simp only [leastNonDivisorPred_def, hk, ↓reduceDIte] at hlt
  have hnot := Nat.find_min (exists_pos_not_dvd_pred hk) hlt
  by_contra hndvd
  exact hnot ⟨h1, hndvd⟩

/-- Minimality characterization of `Nat.leastNonDivisorPred k = m` for `k ≥ 2`. -/
theorem leastNonDivisorPred_eq_iff {k m : ℕ} (hk : 2 ≤ k) :
    leastNonDivisorPred k = m ↔
      1 ≤ m ∧ ¬ m ∣ k - 1 ∧ ∀ ℓ, 1 ≤ ℓ → ℓ < m → ℓ ∣ k - 1 := by
  refine ⟨fun h ↦ h ▸ ⟨leastNonDivisorPred_pos hk, not_dvd_pred_leastNonDivisorPred hk,
    fun _ h1 hlt ↦ dvd_pred_of_lt_leastNonDivisorPred hk h1 hlt⟩, ?_⟩
  rintro ⟨hm1, hndvd, hmin⟩
  have hle : leastNonDivisorPred k ≤ m := by
    simp only [leastNonDivisorPred_def, hk, ↓reduceDIte]
    exact Nat.find_min' (exists_pos_not_dvd_pred hk) ⟨hm1, hndvd⟩
  have hge : m ≤ leastNonDivisorPred k := by
    by_contra hlt
    exact not_dvd_pred_leastNonDivisorPred hk (hmin _ (leastNonDivisorPred_pos hk) (by omega))
  omega

/-- For every even integer `k ≥ 2`, `Nat.leastNonDivisorPred k = 2`. -/
theorem leastNonDivisorPred_eq_two_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    leastNonDivisorPred k = 2 := by
  rw [leastNonDivisorPred_eq_iff hk]
  refine ⟨by omega, ?_, fun ℓ h1 hlt ↦ ?_⟩
  · rcases heven with ⟨r, rfl⟩; omega
  · obtain rfl : ℓ = 1 := by omega
    exact one_dvd (k - 1)

/-- Evaluation `Nat.leastNonDivisorPred 2 = 2`. -/
@[simp, grind =]
theorem leastNonDivisorPred_two : leastNonDivisorPred 2 = 2 :=
  leastNonDivisorPred_eq_two_of_even le_rfl ⟨1, rfl⟩

/-- Evaluation `Nat.leastNonDivisorPred 3 = 3`. -/
@[simp, grind =]
theorem leastNonDivisorPred_three : leastNonDivisorPred 3 = 3 := by
  rw [leastNonDivisorPred_eq_iff (by decide)]
  refine ⟨by decide, by decide, fun ℓ h1 hlt ↦ ?_⟩
  have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hcases with rfl | rfl <;> decide

/-- Evaluation `Nat.leastNonDivisorPred 4 = 2`. -/
@[simp, grind =]
theorem leastNonDivisorPred_four : leastNonDivisorPred 4 = 2 :=
  leastNonDivisorPred_eq_two_of_even (by decide) ⟨2, rfl⟩

end Nat

namespace Set

/-- Modular `k`-sum-free witness at the Łuczak–Schoen threshold: for every `k ≥ 2`,
`{(1 : ZMod (Nat.leastNonDivisorPred k))}` is `k`-sum-free in `ZMod (Nat.leastNonDivisorPred k)`. -/
theorem isKSumFree_singleton_one_zmod_leastNonDivisorPred {k : ℕ} (hk : 2 ≤ k) :
    Set.IsKSumFree k
      ({(1 : ZMod (Nat.leastNonDivisorPred k))} : Set (ZMod (Nat.leastNonDivisorPred k))) :=
  (isKSumFree_singleton_one_zmod_iff (by omega)).mpr (Nat.not_dvd_pred_leastNonDivisorPred hk)

/-- Separation witness at `k = 4`: `{(1 : ZMod 2)}` is `4`-sum-free yet not strongly
`4`-sum-free. -/
theorem not_isStronglySumFree_four_singleton_one_zmod_two :
    ¬ Set.IsStronglySumFree 4 ({(1 : ZMod 2)} : Set (ZMod 2)) := fun h ↦
  (isKSumFree_singleton_one_zmod_iff (by decide)).mp
    (h.isKSumFree (ℓ := 3) (by decide) (by decide)) (by decide)

/-- Nontrivial separation and hypothesis-sharpness witness on `ZMod 2` at `k = 4`. -/
theorem nontrivial_isKSumFree_and_not_isStronglySumFree_four_zmod_two :
    Nontrivial (ZMod 2) ∧
      Set.IsKSumFree 4 ({(1 : ZMod 2)} : Set (ZMod 2)) ∧
      ¬ Set.IsStronglySumFree 4 ({(1 : ZMod 2)} : Set (ZMod 2)) ∧
      Fintype.card (ZMod 2) < 4 * #({(1 : ZMod 2)} : Finset (ZMod 2)) := by
  refine ⟨inferInstance, (isKSumFree_singleton_one_zmod_iff (by decide)).mpr (by decide),
    not_isStronglySumFree_four_singleton_one_zmod_two, ?_⟩
  rw [Finset.card_singleton, ZMod.card]; decide

end Set
