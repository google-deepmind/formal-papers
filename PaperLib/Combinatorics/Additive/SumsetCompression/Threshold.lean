module

public import PaperLib.Combinatorics.Additive.SumsetSize.Threshold
public import PaperLib.Combinatorics.Additive.SumsetSizes

/-!
# Domain Equivalences, Extremals, and Complexity Thresholds on `Finset.sumsetSizeSet`

Bridges `Finset.sumsetSizeSet` (`PaperLib.Combinatorics.Additive.SumsetSizes`, for positive
orders `h : ℕ+`) with the domain equivalences, extremal evaluations, and canonical complexity
threshold `Finset.sumsetSizeThreshold` from
`PaperLib.Combinatorics.Additive.SumsetSize.{Basic,Extremal,Threshold}`:
1. **Invariance and domain equivalences**: `Finset.sumsetSizeSet_eq_nsmulSumsetSizeSet`,
   `Finset.sumsetSizeSet_subset_of_injective_pnat`, `Finset.finite_sumsetSizeSet_pnat`,
   `Finset.sumsetSizeSet_subset_Iic_pnat`,
   `Finset.sumsetSizeSet_subset_Icc_of_linearOrder_pnat`, `Finset.sumsetSizeSet_nat_eq_int_pnat`,
   `Finset.sumsetSizeSet_int_eq_rat_pnat`, `Finset.sumsetSizeSet_int_subset_real_pnat`,
   `Finset.sumsetSizeSet_pi_nat_eq_int_pnat`, `Finset.sumsetSizeSet_pi_int_eq_rat_pnat`,
   `Finset.sumsetSizeSet_pi_int_subset_real_pnat`.
2. **Extremals and small parameters**: `Finset.isLeast_sumsetSizeSet_int_pnat`,
   `Finset.isGreatest_sumsetSizeSet_int_pnat`, `Finset.isLeast_sumsetSizeSet_real_pnat`,
   `Finset.isGreatest_sumsetSizeSet_real_pnat`, `Finset.sumsetSizeSet_one_left_pnat`,
   `Finset.sumsetSizeSet_zero_right_pnat`, `Finset.sumsetSizeSet_one_right_pnat`,
   `Finset.sumsetSizeSet_two_right_of_linearOrder_pnat`, `Finset.sumsetSizeSet_int_two_right_pnat`.
3. **Complexity threshold bridge on `Finset.sumsetSizeThreshold`**:
   `Finset.sumsetSizeThreshold_spec_pnat`,
   `Finset.sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold_pnat`,
   `Finset.sumsetSizeThreshold_le_pnat`.

## Main declarations

* `Finset.sumsetSizeSet_eq_nsmulSumsetSizeSet`, `Finset.sumsetSizeSet_subset_of_injective_pnat`,
  `Finset.finite_sumsetSizeSet_pnat`, `Finset.sumsetSizeSet_subset_Iic_pnat`,
  `Finset.sumsetSizeSet_subset_Icc_of_linearOrder_pnat`.
* `Finset.sumsetSizeSet_nat_eq_int_pnat`, `Finset.sumsetSizeSet_int_eq_rat_pnat`,
  `Finset.sumsetSizeSet_int_subset_real_pnat`, `Finset.sumsetSizeSet_pi_nat_eq_int_pnat`,
  `Finset.sumsetSizeSet_pi_int_eq_rat_pnat`, `Finset.sumsetSizeSet_pi_int_subset_real_pnat`.
* `Finset.isLeast_sumsetSizeSet_int_pnat`, `Finset.isGreatest_sumsetSizeSet_int_pnat`,
  `Finset.isLeast_sumsetSizeSet_real_pnat`, `Finset.isGreatest_sumsetSizeSet_real_pnat`,
  `Finset.sumsetSizeSet_one_left_pnat`, `Finset.sumsetSizeSet_zero_right_pnat`,
  `Finset.sumsetSizeSet_one_right_pnat`, `Finset.sumsetSizeSet_two_right_of_linearOrder_pnat`,
  `Finset.sumsetSizeSet_int_two_right_pnat`.
* `Finset.sumsetSizeThreshold_spec_pnat`,
  `Finset.sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold_pnat`,
  `Finset.sumsetSizeThreshold_le_pnat`.

## References

* Melvyn B. Nathanson, *Compression and complexity for sumset sizes in additive number theory*,
  arXiv:2505.20998 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section SumsetSizeSetBridge

/-- Equality between `Finset.sumsetSizeSet X h k` and `Finset.nsmulSumsetSizeSet X (h : ℕ) k`. -/
theorem sumsetSizeSet_eq_nsmulSumsetSizeSet {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) (k : ℕ) : sumsetSizeSet X h k = nsmulSumsetSizeSet X (h : ℕ) k := by
  ext t
  simp only [mem_sumsetSizeSet_iff, mem_nsmulSumsetSizeSet_iff, pnatSumset_eq_nsmul]

/-- Injective additive monoid homomorphisms induce inclusions of `Finset.sumsetSizeSet`. -/
theorem sumsetSizeSet_subset_of_injective_pnat {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] {f : X →+ Y} (hf : Function.Injective f) (h : ℕ+) (k : ℕ) :
    sumsetSizeSet X h k ⊆ sumsetSizeSet Y h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_subset_of_injective hf (h : ℕ) k

/-- Upper interval containment `Finset.sumsetSizeSet X h k ⊆ Set.Iic ((k + h - 1).choose h)`. -/
theorem sumsetSizeSet_subset_Iic_pnat (X : Type*) [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) (k : ℕ) :
    sumsetSizeSet X h k ⊆ Set.Iic ((k + (h : ℕ) - 1).choose (h : ℕ)) := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_subset_Iic X (h : ℕ) k

/-- Finiteness of `Finset.sumsetSizeSet X h k` in any additive commutative monoid. -/
theorem finite_sumsetSizeSet_pnat (X : Type*) [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) (k : ℕ) : (sumsetSizeSet X h k).Finite := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact finite_sumsetSizeSet X (h : ℕ) k

/-- Universal interval containment in a linearly ordered cancellative additive monoid. -/
theorem sumsetSizeSet_subset_Icc_of_linearOrder_pnat (X : Type*) [AddCommMonoid X]
    [DecidableEq X] [LinearOrder X] [IsOrderedCancelAddMonoid X] (h : ℕ+) {k : ℕ}
    (hk : 1 ≤ k) :
    sumsetSizeSet X h k ⊆
      Set.Icc ((h : ℕ) * k - (h : ℕ) + 1) ((k + (h : ℕ) - 1).choose (h : ℕ)) := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_subset_Icc_of_linearOrder X hk

/-- Equality `Finset.sumsetSizeSet ℕ h k = Finset.sumsetSizeSet ℤ h k`. -/
theorem sumsetSizeSet_nat_eq_int_pnat (h : ℕ+) (k : ℕ) :
    sumsetSizeSet ℕ h k = sumsetSizeSet ℤ h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_nat_eq_int (h : ℕ) k

/-- Equality `Finset.sumsetSizeSet ℤ h k = Finset.sumsetSizeSet ℚ h k`. -/
theorem sumsetSizeSet_int_eq_rat_pnat (h : ℕ+) (k : ℕ) :
    sumsetSizeSet ℤ h k = sumsetSizeSet ℚ h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_int_eq_rat (h : ℕ) k

/-- Inclusion `Finset.sumsetSizeSet ℤ h k ⊆ Finset.sumsetSizeSet ℝ h k`. -/
theorem sumsetSizeSet_int_subset_real_pnat (h : ℕ+) (k : ℕ) :
    sumsetSizeSet ℤ h k ⊆ sumsetSizeSet ℝ h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_int_subset_real (h : ℕ) k

/-- Equality `Finset.sumsetSizeSet (Fin n → ℕ) h k = Finset.sumsetSizeSet (Fin n → ℤ) h k`. -/
theorem sumsetSizeSet_pi_nat_eq_int_pnat (n : ℕ) (h : ℕ+) (k : ℕ) :
    sumsetSizeSet (Fin n → ℕ) h k = sumsetSizeSet (Fin n → ℤ) h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_pi_nat_eq_int n (h : ℕ) k

/-- Equality `Finset.sumsetSizeSet (Fin n → ℤ) h k = Finset.sumsetSizeSet (Fin n → ℚ) h k`. -/
theorem sumsetSizeSet_pi_int_eq_rat_pnat (n : ℕ) (h : ℕ+) (k : ℕ) :
    sumsetSizeSet (Fin n → ℤ) h k = sumsetSizeSet (Fin n → ℚ) h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_pi_int_eq_rat n (h : ℕ) k

/-- Inclusion `Finset.sumsetSizeSet (Fin n → ℤ) h k ⊆ Finset.sumsetSizeSet (Fin n → ℝ) h k`. -/
theorem sumsetSizeSet_pi_int_subset_real_pnat (n : ℕ) (h : ℕ+) (k : ℕ) :
    sumsetSizeSet (Fin n → ℤ) h k ⊆ sumsetSizeSet (Fin n → ℝ) h k := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact sumsetSizeSet_pi_int_subset_real n (h : ℕ) k

/-- Minimum element of `Finset.sumsetSizeSet ℤ h k` for `1 ≤ k`. -/
theorem isLeast_sumsetSizeSet_int_pnat (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (sumsetSizeSet ℤ h k) ((h : ℕ) * k - (h : ℕ) + 1) := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact isLeast_sumsetSizeSet_int hk

/-- Maximum element of `Finset.sumsetSizeSet ℤ h k`. -/
theorem isGreatest_sumsetSizeSet_int_pnat (h : ℕ+) (k : ℕ) :
    IsGreatest (sumsetSizeSet ℤ h k) ((k + (h : ℕ) - 1).choose (h : ℕ)) := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact isGreatest_sumsetSizeSet_int (h : ℕ) k

/-- Minimum element of `Finset.sumsetSizeSet ℝ h k` for `1 ≤ k`. -/
theorem isLeast_sumsetSizeSet_real_pnat (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (sumsetSizeSet ℝ h k) ((h : ℕ) * k - (h : ℕ) + 1) := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact isLeast_sumsetSizeSet_real hk

/-- Maximum element of `Finset.sumsetSizeSet ℝ h k`. -/
theorem isGreatest_sumsetSizeSet_real_pnat (h : ℕ+) (k : ℕ) :
    IsGreatest (sumsetSizeSet ℝ h k) ((k + (h : ℕ) - 1).choose (h : ℕ)) := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet]
  exact isGreatest_sumsetSizeSet_real (h : ℕ) k

@[simp] theorem sumsetSizeSet_one_left_pnat (X : Type*) [AddCommMonoid X] [DecidableEq X]
    [Infinite X] (k : ℕ) : sumsetSizeSet X 1 k = {k} := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, PNat.one_coe, sumsetSizeSet_one_left]

@[simp] theorem sumsetSizeSet_zero_right_pnat (X : Type*) [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) : sumsetSizeSet X h 0 = {0} := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_zero_right]
  simp [Nat.ne_of_gt h.pos]

@[simp] theorem sumsetSizeSet_one_right_pnat (X : Type*) [AddCommMonoid X] [DecidableEq X]
    (h : ℕ+) : sumsetSizeSet X h 1 = {1} := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_one_right]

/-- Every `2`-element set in a nontrivial linearly ordered cancellative monoid satisfies
`#(pnatSumset h A) = h + 1`. -/
theorem sumsetSizeSet_two_right_of_linearOrder_pnat (X : Type*) [AddCommMonoid X] [DecidableEq X]
    [LinearOrder X] [IsOrderedCancelAddMonoid X] [Nontrivial X] (h : ℕ+) :
    sumsetSizeSet X h 2 = {(h : ℕ) + 1} := by
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet, sumsetSizeSet_two_right_of_linearOrder]

@[simp] theorem sumsetSizeSet_int_two_right_pnat (h : ℕ+) :
    sumsetSizeSet ℤ h 2 = {(h : ℕ) + 1} :=
  sumsetSizeSet_two_right_of_linearOrder_pnat ℤ h

end SumsetSizeSetBridge

section ComplexityThresholdBridge

/-- Realization property for canonical `Finset.sumsetSizeThreshold (h : ℕ) k` in terms of
`Finset.sumsetSizeSet ℤ h k` and `Finset.pnatSumset`. -/
theorem sumsetSizeThreshold_spec_pnat (h : ℕ+) (k : ℕ) : ∀ t ∈ sumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 (sumsetSizeThreshold (h : ℕ) k) ∧
      #A = k ∧ #(pnatSumset h A) = t := by
  intro t ht
  rw [sumsetSizeSet_eq_nsmulSumsetSizeSet] at ht
  simpa only [pnatSumset_eq_nsmul] using sumsetSizeThreshold_spec (h : ℕ) k t ht

/-- Equality between `Finset.sumsetSizeSet ℤ h k` and `pnatSumset` cardinalities of `k`-element
subsets of `Finset.Ico 0 (sumsetSizeThreshold (h : ℕ) k)`. -/
theorem sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold_pnat (h : ℕ+) (k : ℕ) :
    sumsetSizeSet ℤ h k = {t : ℕ | ∃ A : Finset ℤ,
      A ⊆ Finset.Ico 0 (sumsetSizeThreshold (h : ℕ) k) ∧
        #A = k ∧ #(pnatSumset h A) = t} :=
  Set.Subset.antisymm (sumsetSizeThreshold_spec_pnat h k)
    (fun _ ⟨A, _, hA, h⟩ ↦ mem_sumsetSizeSet_iff.mpr ⟨A, hA, h⟩)

/-- Upper bound criterion for `Finset.sumsetSizeThreshold (h : ℕ) k` via realization in
`Finset.sumsetSizeSet ℤ h k` on `Finset.Ico 0 N`. -/
theorem sumsetSizeThreshold_le_pnat {h : ℕ+} {k N : ℕ}
    (hN : ∀ t ∈ sumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(pnatSumset h A) = t) :
    sumsetSizeThreshold (h : ℕ) k ≤ N := by
  refine sumsetSizeThreshold_le fun t ht ↦ ?_
  rw [← sumsetSizeSet_eq_nsmulSumsetSizeSet] at ht
  simpa only [pnatSumset_eq_nsmul] using hN t ht

end ComplexityThresholdBridge

end Finset
