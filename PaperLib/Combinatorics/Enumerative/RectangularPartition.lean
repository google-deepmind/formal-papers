module

public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Data.Fin.StrictAnti

/-!
# Rectangular, Strict, and Two-Strict Integer Partitions

Finite combinatorics of rectangular, strict, and $2$-strict integer partitions represented as
weakly decreasing $k$-tuples $\lambda : \mathrm{Fin}\, k \to \mathbb{N}$ (allowing trailing zero
parts) inside a $k \times l$ bounding box:

- **Predicates and finite sets**: `IsRectPartition`, `IsStrictRectPartition`,
  `IsTwoStrictRectPartition` and their finsets `rectPartitions`, `strictRectPartitions`,
  `twoStrictRectPartitions`, with adjacent-step and index-gap characterizations, decidability,
  and subset inclusions.
- **Bridge to `Nat.Partition`**: `rectPartitionsEquivPartition` and
  `card_rectPartitions_eq_card_partition`, identifying `rectPartitions k l j` with partitions of
  `j` having at most `k` parts, each at most `l`.
- **Box-complement symmetry**: `rectPartitionsComplementEquiv` and `card_rectPartitions_sub`,
  sending $\lambda_i \mapsto l - \lambda_{k-1-i}$ for $j \le k l$ (plus strict and $2$-strict
  preservation).
- **Staircase shift bijections**: vanishing criteria, explicit shifts `strictRectPartitionsEquiv`,
  `twoStrictRectPartitionsToStrictEquiv`, `twoStrictRectPartitionsToRectEquiv`, unconditional
  cardinality formulas, and $k = 3$ specializations.
- **Separation witnesses**: explicit witnesses on `Fin 3 → ℕ` separating the three classes.
-/

public section

open scoped Finset

/-! ### Predicates and Finite Sets of Rectangular, Strict, and Two-Strict Partitions -/

section Predicates

private theorem forall_lt_add_le_iff_add_mul_sub_le {k d : ℕ} {f : Fin k → ℕ} :
    (∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → f i₂ + d ≤ f i₁) ↔
      ∀ ⦃i₁ i₂ : Fin k⦄, i₁ ≤ i₂ → f i₂ + d * ((i₂ : ℕ) - (i₁ : ℕ)) ≤ f i₁ := by
  constructor
  · intro h i₁ i₂ hij
    obtain ⟨j, hj⟩ := i₂; simp only [Fin.le_def] at hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep : f ⟨m + 1, hj⟩ + d ≤ f ⟨m, by omega⟩ :=
        h (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hj⟩ by simp)
      have hm' := ih (by omega); dsimp only at hm'
      have hsub : m + 1 - (i₁ : ℕ) = (m - (i₁ : ℕ)) + 1 := by omega
      rw [hsub, Nat.mul_succ]; omega
  · intro h i₁ i₂ hij
    have hle := h hij.le
    have := Nat.le_mul_of_pos_right d (Nat.sub_pos_of_lt (Fin.lt_def.mp hij)); omega

private theorem forall_lt_add_le_iff_succ {k d : ℕ} (hd : 1 ≤ d) {f : Fin k → ℕ} :
    (∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → f i₂ + d ≤ f i₁) ↔
      ∀ (i : ℕ) (h : i + 1 < k), f ⟨i + 1, h⟩ + d ≤ f ⟨i, Nat.lt_of_succ_lt h⟩ := by
  constructor
  · exact fun h i hi ↦ h (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) < ⟨i + 1, hi⟩ by simp)
  · intro h i₁ i₂ hij
    obtain ⟨j, hj⟩ := i₂; simp only [Fin.lt_def] at hij
    have hle : (i₁ : ℕ) + 1 ≤ j := hij
    induction j, hle using Nat.le_induction with
    | base => exact h (i₁ : ℕ) hj
    | succ m hm ih => have := ih (by omega); have := h m hj; omega

/-- A `k`-tuple `lam : Fin k → ℕ` (allowing trailing zeros) is a *rectangular partition* of `j`
fitting in a `k × l` rectangle if it is weakly decreasing, bounded by `l`, and sums to `j`. -/
@[expose] def IsRectPartition (k l j : ℕ) (lam : Fin k → ℕ) : Prop :=
  Antitone lam ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j

/-- Definitional unfolding of `IsRectPartition`. -/
theorem isRectPartition_def (k l j : ℕ) (lam : Fin k → ℕ) :
    IsRectPartition k l j lam = (Antitone lam ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j) := rfl

/-- Characterization of `IsRectPartition`. -/
@[simp, grind =]
theorem isRectPartition_iff {k l j : ℕ} {lam : Fin k → ℕ} :
    IsRectPartition k l j lam ↔ Antitone lam ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j := Iff.rfl

/-- Decidability of `IsRectPartition k l j`. -/
instance instDecidablePredIsRectPartition (k l j : ℕ) : DecidablePred (IsRectPartition k l j) :=
  fun lam ↦ decidable_of_iff
    ((∀ a b : Fin k, a ≤ b → lam b ≤ lam a) ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ hab ↦ h1 _ _ hab, h2, h3⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ hab ↦ h1 hab, h2, h3⟩⟩

/-- A `k`-tuple `lam : Fin k → ℕ` (allowing a final zero) is a *strict rectangular partition* of `j`
fitting in a `k × l` rectangle if it is strictly decreasing, bounded by `l`, and sums to `j`. -/
@[expose] def IsStrictRectPartition (k l j : ℕ) (lam : Fin k → ℕ) : Prop :=
  StrictAnti lam ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j

/-- Definitional unfolding of `IsStrictRectPartition`. -/
theorem isStrictRectPartition_def (k l j : ℕ) (lam : Fin k → ℕ) :
    IsStrictRectPartition k l j lam = (StrictAnti lam ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j) := rfl

/-- Characterization of `IsStrictRectPartition`. -/
@[simp, grind =]
theorem isStrictRectPartition_iff {k l j : ℕ} {lam : Fin k → ℕ} :
    IsStrictRectPartition k l j lam ↔ StrictAnti lam ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j :=
  Iff.rfl

/-- Decidability of `IsStrictRectPartition k l j`. -/
instance instDecidablePredIsStrictRectPartition (k l j : ℕ) :
    DecidablePred (IsStrictRectPartition k l j) :=
  fun lam ↦ decidable_of_iff
    ((∀ a b : Fin k, a < b → lam b < lam a) ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ hab ↦ h1 _ _ hab, h2, h3⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ hab ↦ h1 hab, h2, h3⟩⟩

/-- Adjacent-step characterization of `IsStrictRectPartition`. -/
theorem isStrictRectPartition_iff_succ {k l j : ℕ} {lam : Fin k → ℕ} :
    IsStrictRectPartition k l j lam ↔
      (∀ (i : ℕ) (h : i + 1 < k), lam ⟨i + 1, h⟩ + 1 ≤ lam ⟨i, Nat.lt_of_succ_lt h⟩) ∧
        (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j := by
  have hst : StrictAnti lam ↔
      ∀ (i : ℕ) (h : i + 1 < k), lam ⟨i + 1, h⟩ + 1 ≤ lam ⟨i, Nat.lt_of_succ_lt h⟩ := by
    rw [← forall_lt_add_le_iff_succ le_rfl]
    exact ⟨fun h _ _ hab ↦ Nat.succ_le_of_lt (h hab), fun h _ _ hab ↦ h hab⟩
  rw [isStrictRectPartition_iff, hst]

/-- Index-gap characterization of `IsStrictRectPartition`: `lam i₂ + (i₂ - i₁) ≤ lam i₁`. -/
theorem isStrictRectPartition_iff_add_sub_le {k l j : ℕ} {lam : Fin k → ℕ} :
    IsStrictRectPartition k l j lam ↔
      (∀ ⦃i₁ i₂ : Fin k⦄, i₁ ≤ i₂ → lam i₂ + ((i₂ : ℕ) - (i₁ : ℕ)) ≤ lam i₁) ∧
        (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j := by
  have hst : StrictAnti lam ↔
      ∀ ⦃i₁ i₂ : Fin k⦄, i₁ ≤ i₂ → lam i₂ + ((i₂ : ℕ) - (i₁ : ℕ)) ≤ lam i₁ :=
    ⟨fun h _ _ hij ↦ h.add_sub_le_nat hij, fun h i₁ i₂ hij ↦ by
      have := h hij.le; have := Nat.sub_pos_of_lt (Fin.lt_def.mp hij); omega⟩
  rw [isStrictRectPartition_iff, hst]

/-- Every strict rectangular partition is rectangular. -/
theorem IsStrictRectPartition.isRectPartition {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsStrictRectPartition k l j lam) : IsRectPartition k l j lam := ⟨h.1.antitone, h.2⟩

/-- A `k`-tuple `lam : Fin k → ℕ` (allowing a final zero) is a *$2$-strict rectangular partition*
of `j` fitting in a `k × l` rectangle if `lam i₂ + 2 ≤ lam i₁` whenever `i₁ < i₂`, `lam i ≤ l`,
and `∑ i, lam i = j`. -/
@[expose] def IsTwoStrictRectPartition (k l j : ℕ) (lam : Fin k → ℕ) : Prop :=
  (∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → lam i₂ + 2 ≤ lam i₁) ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j

/-- Definitional unfolding of `IsTwoStrictRectPartition`. -/
theorem isTwoStrictRectPartition_def (k l j : ℕ) (lam : Fin k → ℕ) :
    IsTwoStrictRectPartition k l j lam =
      ((∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → lam i₂ + 2 ≤ lam i₁) ∧
        (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j) := rfl

/-- Characterization of `IsTwoStrictRectPartition`. -/
@[simp, grind =]
theorem isTwoStrictRectPartition_iff {k l j : ℕ} {lam : Fin k → ℕ} :
    IsTwoStrictRectPartition k l j lam ↔
      (∀ ⦃i₁ i₂ : Fin k⦄, i₁ < i₂ → lam i₂ + 2 ≤ lam i₁) ∧
        (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j := Iff.rfl

/-- Decidability of `IsTwoStrictRectPartition k l j`. -/
instance instDecidablePredIsTwoStrictRectPartition (k l j : ℕ) :
    DecidablePred (IsTwoStrictRectPartition k l j) :=
  fun lam ↦ decidable_of_iff
    ((∀ a b : Fin k, a < b → lam b + 2 ≤ lam a) ∧ (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ hab ↦ h1 _ _ hab, h2, h3⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ hab ↦ h1 hab, h2, h3⟩⟩

/-- Adjacent-step characterization of `IsTwoStrictRectPartition`. -/
theorem isTwoStrictRectPartition_iff_succ {k l j : ℕ} {lam : Fin k → ℕ} :
    IsTwoStrictRectPartition k l j lam ↔
      (∀ (i : ℕ) (h : i + 1 < k), lam ⟨i + 1, h⟩ + 2 ≤ lam ⟨i, Nat.lt_of_succ_lt h⟩) ∧
        (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j := by
  rw [isTwoStrictRectPartition_iff, forall_lt_add_le_iff_succ (by decide)]

/-- Index-gap characterization of `IsTwoStrictRectPartition`: `lam i₂ + 2 * (i₂ - i₁) ≤ lam i₁`. -/
theorem isTwoStrictRectPartition_iff_add_two_mul_sub_le {k l j : ℕ} {lam : Fin k → ℕ} :
    IsTwoStrictRectPartition k l j lam ↔
      (∀ ⦃i₁ i₂ : Fin k⦄, i₁ ≤ i₂ → lam i₂ + 2 * ((i₂ : ℕ) - (i₁ : ℕ)) ≤ lam i₁) ∧
        (∀ i, lam i ≤ l) ∧ ∑ i, lam i = j := by
  rw [isTwoStrictRectPartition_iff, forall_lt_add_le_iff_add_mul_sub_le]

/-- Every $2$-strict rectangular partition is strict. -/
theorem IsTwoStrictRectPartition.isStrictRectPartition {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsTwoStrictRectPartition k l j lam) : IsStrictRectPartition k l j lam :=
  ⟨fun _ _ hij ↦ by have := h.1 hij; omega, h.2⟩

/-- Every $2$-strict rectangular partition is rectangular. -/
theorem IsTwoStrictRectPartition.isRectPartition {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsTwoStrictRectPartition k l j lam) : IsRectPartition k l j lam :=
  h.isStrictRectPartition.isRectPartition

/-- The finite set of rectangular partitions of `j` fitting in a `k × l` rectangle. -/
@[expose] def rectPartitions (k l j : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter (IsRectPartition k l j)

/-- Definitional unfolding of `rectPartitions`. -/
theorem rectPartitions_def (k l j : ℕ) : rectPartitions k l j =
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter (IsRectPartition k l j) := rfl

/-- Membership characterization for `rectPartitions`. -/
@[simp, grind =]
theorem mem_rectPartitions_iff {k l j : ℕ} {lam : Fin k → ℕ} :
    lam ∈ rectPartitions k l j ↔ IsRectPartition k l j lam := by
  simp only [rectPartitions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨And.right, fun h ↦ ⟨h.2.1, h⟩⟩

/-- The finite set of strict rectangular partitions of `j` fitting in a `k × l` rectangle. -/
@[expose] def strictRectPartitions (k l j : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter (IsStrictRectPartition k l j)

/-- Definitional unfolding of `strictRectPartitions`. -/
theorem strictRectPartitions_def (k l j : ℕ) : strictRectPartitions k l j =
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter (IsStrictRectPartition k l j) := rfl

/-- Membership characterization for `strictRectPartitions`. -/
@[simp, grind =]
theorem mem_strictRectPartitions_iff {k l j : ℕ} {lam : Fin k → ℕ} :
    lam ∈ strictRectPartitions k l j ↔ IsStrictRectPartition k l j lam := by
  simp only [strictRectPartitions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨And.right, fun h ↦ ⟨h.2.1, h⟩⟩

/-- The finite set of $2$-strict rectangular partitions of `j` fitting in a `k × l` rectangle. -/
@[expose] def twoStrictRectPartitions (k l j : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter (IsTwoStrictRectPartition k l j)

/-- Definitional unfolding of `twoStrictRectPartitions`. -/
theorem twoStrictRectPartitions_def (k l j : ℕ) : twoStrictRectPartitions k l j =
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter (IsTwoStrictRectPartition k l j) := rfl

/-- Membership characterization for `twoStrictRectPartitions`. -/
@[simp, grind =]
theorem mem_twoStrictRectPartitions_iff {k l j : ℕ} {lam : Fin k → ℕ} :
    lam ∈ twoStrictRectPartitions k l j ↔ IsTwoStrictRectPartition k l j lam := by
  simp only [twoStrictRectPartitions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨And.right, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Every strict rectangular partition belongs to `rectPartitions k l j`. -/
theorem strictRectPartitions_subset_rectPartitions (k l j : ℕ) :
    strictRectPartitions k l j ⊆ rectPartitions k l j :=
  fun _ h ↦ mem_rectPartitions_iff.mpr (mem_strictRectPartitions_iff.mp h).isRectPartition

/-- Every $2$-strict rectangular partition belongs to `strictRectPartitions k l j`. -/
theorem twoStrictRectPartitions_subset_strictRectPartitions (k l j : ℕ) :
    twoStrictRectPartitions k l j ⊆ strictRectPartitions k l j :=
  fun _ h ↦ mem_strictRectPartitions_iff.mpr
    (mem_twoStrictRectPartitions_iff.mp h).isStrictRectPartition

/-- Every $2$-strict rectangular partition belongs to `rectPartitions k l j`. -/
theorem twoStrictRectPartitions_subset_rectPartitions (k l j : ℕ) :
    twoStrictRectPartitions k l j ⊆ rectPartitions k l j :=
  (twoStrictRectPartitions_subset_strictRectPartitions k l j).trans
    (strictRectPartitions_subset_rectPartitions k l j)

end Predicates

/-! ### Bridge to Mathlib `Nat.Partition` -/

section NatPartitionBridge

private theorem rowLens_ofRowLensFin_eq_filter {k : ℕ} (lam : Fin k → ℕ) (hanti : Antitone lam) :
    ((YoungDiagram.ofRowLensFin lam hanti).rowLens : Multiset ℕ) =
      ↑((List.ofFn lam).filter (· != 0)) := by
  set D := YoungDiagram.ofRowLensFin lam hanti
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [List.count_eq_zero.mpr fun h0 ↦ (D.pos_of_mem_rowLens 0 h0).ne' rfl]
  · rw [YoungDiagram.coe_rowLens, Multiset.count_map, ← Finset.filter_val, Finset.card_val,
      Multiset.coe_count, List.count_filter (by simp [hx.ne']), List.count_ofFn]
    refine Finset.card_bij (i := fun i hi ↦ (⟨i,
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le
          (YoungDiagram.colLen_zero_ofRowLensFin_le lam hanti)⟩ : Fin k))
      (fun i hi ↦ ?_) (fun a _ b _ h ↦ congrArg Fin.val h) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
      have hlt : i < k := hi.1.trans_le (YoungDiagram.colLen_zero_ofRowLensFin_le lam hanti)
      exact (YoungDiagram.rowLen_ofRowLensFin lam hanti ⟨i, hlt⟩).symm.trans hi.2.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hcol : (b : ℕ) < D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa [D] using hb ▸ hx))
      exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcol, by simpa [D] using hb.symm⟩,
        rfl⟩

/-- Canonical bijection between `rectPartitions k l j` and partitions of `j` with at most `k`
parts, each of size at most `l`. -/
def rectPartitionsEquivPartition (k l j : ℕ) :
    rectPartitions k l j ≃
      {μ : Nat.Partition j // μ.parts.card ≤ k ∧ ∀ x ∈ μ.parts, x ≤ l} where
  toFun lam :=
    let hlam := mem_rectPartitions_iff.mp lam.property
    let D := YoungDiagram.ofRowLensFin lam.val hlam.1
    ⟨D.toPartition (by rw [YoungDiagram.card_ofRowLensFin, hlam.2.2]),
      ⟨by
        rw [YoungDiagram.toPartition_parts, Multiset.coe_card, YoungDiagram.length_rowLens]
        exact YoungDiagram.colLen_zero_ofRowLensFin_le lam.val hlam.1,
       fun x hx ↦ by
        rw [YoungDiagram.toPartition_parts, rowLens_ofRowLensFin_eq_filter] at hx
        simp only [Multiset.mem_coe, List.mem_filter, List.mem_ofFn, bne_iff_ne, ne_eq] at hx
        obtain ⟨⟨i, hi⟩, hix⟩ := hx.1; exact hix ▸ hlam.2.1 ⟨i, hi⟩⟩⟩
  invFun μ :=
    let D := YoungDiagram.ofPartition μ.val
    ⟨fun i : Fin k ↦ D.rowLen i, mem_rectPartitions_iff.mpr
      ⟨fun _ _ h ↦ D.rowLen_anti _ _ h,
       fun i ↦ by
        dsimp only
        rcases Nat.eq_zero_or_pos (D.rowLen i) with h0 | hpos
        · rw [h0]; exact Nat.zero_le l
        · have hcol : (i : ℕ) < D.colLen 0 :=
            YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
          have hmem : D.rowLen i ∈ μ.val.parts := by
            rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
              ← YoungDiagram.get_rowLens (h := by rwa [YoungDiagram.length_rowLens])]
            exact List.getElem_mem (by rwa [YoungDiagram.length_rowLens])
          exact μ.property.2 _ hmem,
       by
        have hcol : D.colLen 0 ≤ k := by
          rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.property.1
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ D.rowLen i) k,
          ← YoungDiagram.card_eq_sum_range_rowLen D hcol, YoungDiagram.card_ofPartition]⟩⟩
  left_inv lam := by
    ext1; funext i; dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLen_ofRowLensFin]
  right_inv μ := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only
    have hcol : (YoungDiagram.ofPartition μ.val).colLen 0 ≤ k := by
      rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.property.1
    rw [YoungDiagram.toPartition_parts,
      YoungDiagram.ofRowLensFin_rowLen (YoungDiagram.ofPartition μ.val) hcol,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- Forward evaluation of `rectPartitionsEquivPartition` on parts. -/
@[simp]
theorem rectPartitionsEquivPartition_apply_parts (k l j : ℕ) (lam : rectPartitions k l j) :
    (rectPartitionsEquivPartition k l j lam).val.parts =
      ↑((List.ofFn (lam : Fin k → ℕ)).filter (· != 0)) := by
  dsimp [rectPartitionsEquivPartition]
  rw [YoungDiagram.toPartition_parts, rowLens_ofRowLensFin_eq_filter]

/-- Inverse evaluation of `rectPartitionsEquivPartition`: sorted parts padded with zeros. -/
@[simp]
theorem rectPartitionsEquivPartition_symm_apply_coe (k l j : ℕ)
    (μ : {μ : Nat.Partition j // μ.parts.card ≤ k ∧ ∀ x ∈ μ.parts, x ≤ l}) (i : Fin k) :
    ((rectPartitionsEquivPartition k l j).symm μ : Fin k → ℕ) i =
      (μ.val.parts.sort (· ≥ ·)).getD (i : ℕ) 0 := by
  dsimp [rectPartitionsEquivPartition]
  exact YoungDiagram.rowLen_ofPartition μ.val i

/-- Cardinality equality between `rectPartitions k l j` and bounded integer partitions of `j`. -/
theorem card_rectPartitions_eq_card_partition (k l j : ℕ) :
    #(rectPartitions k l j) =
      #{μ : Nat.Partition j | μ.parts.card ≤ k ∧ ∀ x ∈ μ.parts, x ≤ l} := by
  classical
  rw [← Fintype.card_coe (rectPartitions k l j),
    Fintype.card_congr (rectPartitionsEquivPartition k l j), Fintype.card_subtype]

end NatPartitionBridge

/-! ### Box-Complement Symmetry -/

section ComplementSymmetry

private theorem sum_complement_of_le {k l j : ℕ} {lam : Fin k → ℕ}
    (hle : ∀ i, lam i ≤ l) (hsum : ∑ i, lam i = j) :
    ∑ i : Fin k, (l - lam (Fin.rev i)) = k * l - j := by
  have hadd : ∑ i : Fin k, (l - lam (Fin.rev i)) + ∑ i : Fin k, lam (Fin.rev i) = k * l := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin k, ((l - lam (Fin.rev i)) + lam (Fin.rev i)) = ∑ _ : Fin k, l :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle (Fin.rev i))
      _ = k * l := by simp
  have hrev : ∑ i : Fin k, lam (Fin.rev i) = j := by
    simpa [hsum] using
      Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ lam fun _ ↦ rfl
  omega

/-- Reversing and complementing `lam` in a `k × l` box preserves `IsRectPartition`. -/
theorem IsRectPartition.complement {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsRectPartition k l j lam) :
    IsRectPartition k l (k * l - j) (fun i ↦ l - lam (Fin.rev i)) :=
  ⟨fun _ _ hij ↦ Nat.sub_le_sub_left (h.1 (Fin.rev_le_rev.mpr hij)) l,
   fun _ ↦ Nat.sub_le _ _, sum_complement_of_le h.2.1 h.2.2⟩

/-- Reversing and complementing `lam` in a `k × l` box preserves `IsStrictRectPartition`. -/
theorem IsStrictRectPartition.complement {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsStrictRectPartition k l j lam) :
    IsStrictRectPartition k l (k * l - j) (fun i ↦ l - lam (Fin.rev i)) :=
  ⟨fun i₁ i₂ hij ↦ by
    dsimp only; have := h.1 (Fin.rev_lt_rev.mpr hij); have := h.2.1 (Fin.rev i₂); omega,
   fun _ ↦ Nat.sub_le _ _, sum_complement_of_le h.2.1 h.2.2⟩

/-- Reversing and complementing `lam` in a `k × l` box preserves `IsTwoStrictRectPartition`. -/
theorem IsTwoStrictRectPartition.complement {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsTwoStrictRectPartition k l j lam) :
    IsTwoStrictRectPartition k l (k * l - j) (fun i ↦ l - lam (Fin.rev i)) :=
  ⟨fun i₁ i₂ hij ↦ by
    dsimp only; have := h.1 (Fin.rev_lt_rev.mpr hij); have := h.2.1 (Fin.rev i₂); omega,
   fun _ ↦ Nat.sub_le _ _, sum_complement_of_le h.2.1 h.2.2⟩

private def complementFinsetEquiv {k l : ℕ} {S T : Finset (Fin k → ℕ)}
    (h1 : ∀ f ∈ S, (fun i ↦ l - f (Fin.rev i)) ∈ T ∧ ∀ i, f i ≤ l)
    (h2 : ∀ g ∈ T, (fun i ↦ l - g (Fin.rev i)) ∈ S ∧ ∀ i, g i ≤ l) : S ≃ T where
  toFun f := ⟨fun i ↦ l - f.val (Fin.rev i), (h1 f.val f.property).1⟩
  invFun g := ⟨fun i ↦ l - g.val (Fin.rev i), (h2 g.val g.property).1⟩
  left_inv f := Subtype.ext <| funext fun _ ↦ by simp [Nat.sub_sub_self ((h1 f.val f.property).2 _)]
  right_inv g :=
    Subtype.ext <| funext fun _ ↦ by simp [Nat.sub_sub_self ((h2 g.val g.property).2 _)]

/-- Box-complement bijection `rectPartitions k l j ≃ rectPartitions k l (k * l - j)` for
`j ≤ k * l`, sending `lam i ↦ l - lam (Fin.rev i)`. -/
def rectPartitionsComplementEquiv {k l j : ℕ} (hjk : j ≤ k * l) :
    rectPartitions k l j ≃ rectPartitions k l (k * l - j) :=
  complementFinsetEquiv
    (fun _ hf ↦ let h := mem_rectPartitions_iff.mp hf
      ⟨mem_rectPartitions_iff.mpr h.complement, h.2.1⟩)
    (fun _ hg ↦ let h := mem_rectPartitions_iff.mp hg
      ⟨mem_rectPartitions_iff.mpr (by simpa [Nat.sub_sub_self hjk] using h.complement), h.2.1⟩)

/-- Forward evaluation of `rectPartitionsComplementEquiv`. -/
@[simp] theorem rectPartitionsComplementEquiv_apply_coe {k l j : ℕ} (hjk : j ≤ k * l)
    (lam : rectPartitions k l j) (i : Fin k) :
    (rectPartitionsComplementEquiv hjk lam : Fin k → ℕ) i =
      l - (lam : Fin k → ℕ) (Fin.rev i) := by rfl

/-- Inverse evaluation of `rectPartitionsComplementEquiv`. -/
@[simp] theorem rectPartitionsComplementEquiv_symm_apply_coe {k l j : ℕ} (hjk : j ≤ k * l)
    (mu : rectPartitions k l (k * l - j)) (i : Fin k) :
    ((rectPartitionsComplementEquiv hjk).symm mu : Fin k → ℕ) i =
      l - (mu : Fin k → ℕ) (Fin.rev i) := by rfl

/-- Box-complement symmetry for rectangular partition counts. -/
theorem card_rectPartitions_sub {k l j : ℕ} (hjk : j ≤ k * l) :
    #(rectPartitions k l (k * l - j)) = #(rectPartitions k l j) := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (rectPartitionsComplementEquiv hjk)).symm

end ComplementSymmetry

/-! ### Parameter Bounds, Vanishing, and Staircase Shift Bijections -/

section StaircaseShifts

private theorem sum_staircase (k : ℕ) : ∑ i : Fin k, (k - 1 - (i : ℕ)) = k * (k - 1) / 2 := by
  cases k with
  | zero => simp
  | succ n =>
    have href := Finset.sum_range_reflect (fun i : ℕ ↦ i) (n + 1)
    simp only [Nat.add_one_sub_one] at href ⊢
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - i) (n + 1), href, Finset.sum_range_id,
      Nat.add_one_sub_one, Nat.mul_comm]

private theorem sum_two_mul_staircase (k : ℕ) :
    ∑ i : Fin k, 2 * (k - 1 - (i : ℕ)) = k * (k - 1) := by
  rw [← Finset.mul_sum, sum_staircase]
  have hdvd : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
    · cases m with | zero => simp | succ m => exact dvd_mul_of_dvd_right ⟨m + 1, by omega⟩ _
  exact Nat.mul_div_cancel' hdvd

/-- Any rectangular partition of `j` inside a `k × l` rectangle satisfies `j ≤ k * l`. -/
theorem IsRectPartition.sum_le_mul {k l j : ℕ} {lam : Fin k → ℕ} (h : IsRectPartition k l j lam) :
    j ≤ k * l := by
  calc j = ∑ i : Fin k, lam i := h.2.2.symm
    _ ≤ ∑ _ : Fin k, l := Finset.sum_le_sum fun i _ ↦ h.2.1 i
    _ = k * l := by simp

/-- If `k * l < j`, then `rectPartitions k l j` is empty. -/
theorem rectPartitions_eq_empty_of_mul_lt {k l j : ℕ} (h : k * l < j) :
    rectPartitions k l j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hm ↦ h.not_ge (mem_rectPartitions_iff.mp hm).sum_le_mul

/-- If `k * l < j`, then `#(rectPartitions k l j) = 0`. -/
theorem card_rectPartitions_eq_zero_of_mul_lt {k l j : ℕ} (h : k * l < j) :
    #(rectPartitions k l j) = 0 := by rw [rectPartitions_eq_empty_of_mul_lt h, Finset.card_empty]

/-- Every strict rectangular partition dominates the staircase `k - 1 - i` coordinatewise. -/
theorem IsStrictRectPartition.sub_le {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsStrictRectPartition k l j lam) (i : Fin k) : k - 1 - (i : ℕ) ≤ lam i := by
  have hlast : i ≤ ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) zero_lt_one⟩ :=
    Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt)
  have hgap := (isStrictRectPartition_iff_add_sub_le.mp h).1 hlast; dsimp only at hgap; omega

/-- Every strict rectangular partition in `k × l` forces `k - 1 ≤ l`. -/
theorem IsStrictRectPartition.pred_le_bound {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsStrictRectPartition k l j lam) : k - 1 ≤ l := by
  cases k with
  | zero => exact Nat.zero_le l
  | succ n =>
    have h0 := h.sub_le 0; simp only [Fin.val_zero, Nat.sub_zero, Nat.add_one_sub_one] at h0
    exact h0.trans (h.2.1 0)

/-- Every strict rectangular partition of `j` in `k × l` forces `k * (k - 1) / 2 ≤ j`. -/
theorem IsStrictRectPartition.tri_le_sum {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsStrictRectPartition k l j lam) : k * (k - 1) / 2 ≤ j := by
  calc k * (k - 1) / 2 = ∑ i : Fin k, (k - 1 - (i : ℕ)) := (sum_staircase k).symm
    _ ≤ ∑ i : Fin k, lam i := Finset.sum_le_sum fun i _ ↦ h.sub_le i
    _ = j := h.2.2

/-- If `l < k - 1`, then `strictRectPartitions k l j` is empty. -/
theorem strictRectPartitions_eq_empty_of_lt_pred {k l j : ℕ} (hl : l < k - 1) :
    strictRectPartitions k l j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hm ↦
    hl.not_ge (mem_strictRectPartitions_iff.mp hm).pred_le_bound

/-- If `j < k * (k - 1) / 2`, then `strictRectPartitions k l j` is empty. -/
theorem strictRectPartitions_eq_empty_of_lt_tri {k l j : ℕ} (hj : j < k * (k - 1) / 2) :
    strictRectPartitions k l j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hm ↦
    hj.not_ge (mem_strictRectPartitions_iff.mp hm).tri_le_sum

/-- If `l < k - 1`, then `#(strictRectPartitions k l j) = 0`. -/
theorem card_strictRectPartitions_eq_zero_of_lt_pred {k l j : ℕ} (hl : l < k - 1) :
    #(strictRectPartitions k l j) = 0 := by rw [strictRectPartitions_eq_empty_of_lt_pred hl]; rfl

/-- If `j < k * (k - 1) / 2`, then `#(strictRectPartitions k l j) = 0`. -/
theorem card_strictRectPartitions_eq_zero_of_lt_tri {k l j : ℕ} (hj : j < k * (k - 1) / 2) :
    #(strictRectPartitions k l j) = 0 := by rw [strictRectPartitions_eq_empty_of_lt_tri hj]; rfl

/-- Every $2$-strict rectangular partition dominates the double staircase `2 * (k - 1 - i)`. -/
theorem IsTwoStrictRectPartition.two_mul_sub_le {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsTwoStrictRectPartition k l j lam) (i : Fin k) : 2 * (k - 1 - (i : ℕ)) ≤ lam i := by
  have hlast : i ≤ ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) zero_lt_one⟩ :=
    Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt)
  have hgap := (isTwoStrictRectPartition_iff_add_two_mul_sub_le.mp h).1 hlast
  dsimp only at hgap; omega

/-- Every $2$-strict rectangular partition in `k × l` forces `2 * (k - 1) ≤ l`. -/
theorem IsTwoStrictRectPartition.two_mul_pred_le_bound {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsTwoStrictRectPartition k l j lam) : 2 * (k - 1) ≤ l := by
  cases k with
  | zero => exact Nat.zero_le l
  | succ n =>
    have h0 := h.two_mul_sub_le 0; simp only [Fin.val_zero, Nat.sub_zero, Nat.add_one_sub_one] at h0
    exact h0.trans (h.2.1 0)

/-- Every $2$-strict rectangular partition of `j` in `k × l` forces `k * (k - 1) ≤ j`. -/
theorem IsTwoStrictRectPartition.mul_pred_le_sum {k l j : ℕ} {lam : Fin k → ℕ}
    (h : IsTwoStrictRectPartition k l j lam) : k * (k - 1) ≤ j := by
  calc k * (k - 1) = ∑ i : Fin k, 2 * (k - 1 - (i : ℕ)) := (sum_two_mul_staircase k).symm
    _ ≤ ∑ i : Fin k, lam i := Finset.sum_le_sum fun i _ ↦ h.two_mul_sub_le i
    _ = j := h.2.2

/-- If `l < 2 * (k - 1)`, then `twoStrictRectPartitions k l j` is empty. -/
theorem twoStrictRectPartitions_eq_empty_of_lt_two_mul_pred {k l j : ℕ} (hl : l < 2 * (k - 1)) :
    twoStrictRectPartitions k l j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hm ↦
    hl.not_ge (mem_twoStrictRectPartitions_iff.mp hm).two_mul_pred_le_bound

/-- If `j < k * (k - 1)`, then `twoStrictRectPartitions k l j` is empty. -/
theorem twoStrictRectPartitions_eq_empty_of_lt_mul_pred {k l j : ℕ} (hj : j < k * (k - 1)) :
    twoStrictRectPartitions k l j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hm ↦
    hj.not_ge (mem_twoStrictRectPartitions_iff.mp hm).mul_pred_le_sum

/-- If `l < 2 * (k - 1)`, then `#(twoStrictRectPartitions k l j) = 0`. -/
theorem card_twoStrictRectPartitions_eq_zero_of_lt_two_mul_pred {k l j : ℕ}
    (hl : l < 2 * (k - 1)) : #(twoStrictRectPartitions k l j) = 0 := by
  rw [twoStrictRectPartitions_eq_empty_of_lt_two_mul_pred hl]; rfl

/-- If `j < k * (k - 1)`, then `#(twoStrictRectPartitions k l j) = 0`. -/
theorem card_twoStrictRectPartitions_eq_zero_of_lt_mul_pred {k l j : ℕ}
    (hj : j < k * (k - 1)) : #(twoStrictRectPartitions k l j) = 0 := by
  rw [twoStrictRectPartitions_eq_empty_of_lt_mul_pred hj]; rfl

private theorem sum_sub_staircase {k j s : ℕ} {f : Fin k → ℕ}
    (hsub : ∀ i : Fin k, s * (k - 1 - (i : ℕ)) ≤ f i) (hsum : ∑ i, f i = j) :
    ∑ i : Fin k, (f i - s * (k - 1 - (i : ℕ))) = j - s * (k * (k - 1) / 2) := by
  have hadd : ∑ i : Fin k, (f i - s * (k - 1 - (i : ℕ))) +
      ∑ i : Fin k, s * (k - 1 - (i : ℕ)) = j := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin k, (f i - s * (k - 1 - (i : ℕ)) + s * (k - 1 - (i : ℕ))) = ∑ i, f i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hsub i)
      _ = j := hsum
  have hst : ∑ i : Fin k, s * (k - 1 - (i : ℕ)) = s * (k * (k - 1) / 2) := by
    rw [← Finset.mul_sum, sum_staircase]
  omega

private theorem sub_staircase_le_bound {k l s : ℕ} {f : Fin k → ℕ}
    (hanti : Antitone fun i : Fin k ↦ f i - s * (k - 1 - (i : ℕ)))
    (hb : ∀ i, f i ≤ l) (i : Fin k) : f i - s * (k - 1 - (i : ℕ)) ≤ l - s * (k - 1) := by
  let z : Fin k := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have hi := hanti (Fin.le_def.mpr (Nat.zero_le (i : ℕ)) : z ≤ i)
  have h0 := hb z; dsimp only [z] at hi h0; simp only [Nat.sub_zero] at hi; omega

private def shiftFinsetEquiv {k : ℕ} {S T : Finset (Fin k → ℕ)} (c : Fin k → ℕ)
    (hsub : ∀ f ∈ S, (fun i ↦ f i - c i) ∈ T ∧ ∀ i, c i ≤ f i)
    (hadd : ∀ g ∈ T, (fun i ↦ g i + c i) ∈ S) : S ≃ T where
  toFun f := ⟨fun i ↦ f.val i - c i, (hsub f.val f.property).1⟩
  invFun g := ⟨fun i ↦ g.val i + c i, hadd g.val g.property⟩
  left_inv f := Subtype.ext <| funext fun i ↦ Nat.sub_add_cancel ((hsub f.val f.property).2 i)
  right_inv _ := Subtype.ext <| funext fun _ ↦ Nat.add_sub_cancel _ _

/-- Staircase-shift bijection `strictRectPartitions k l j ≃ rectPartitions k (l - (k - 1))
(j - k * (k - 1) / 2)` for `k - 1 ≤ l` and `k * (k - 1) / 2 ≤ j`. -/
def strictRectPartitionsEquiv {k l j : ℕ} (hk : k - 1 ≤ l) (hj : k * (k - 1) / 2 ≤ j) :
    strictRectPartitions k l j ≃ rectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2) :=
  shiftFinsetEquiv (fun i ↦ k - 1 - (i : ℕ))
    (fun lam hlam ↦
      let h := mem_strictRectPartitions_iff.mp hlam
      have hanti : Antitone fun i : Fin k ↦ lam i - (k - 1 - (i : ℕ)) := fun i₁ i₂ hij ↦ by
        dsimp only; have := (isStrictRectPartition_iff_add_sub_le.mp h).1 hij
        have := h.sub_le i₁; have := h.sub_le i₂; have : (i₁ : ℕ) ≤ i₂ := hij; have :=
          i₂.isLt; omega
      ⟨mem_rectPartitions_iff.mpr ⟨hanti,
        fun i ↦ by simpa using sub_staircase_le_bound (s := 1) (by simpa using hanti) h.2.1 i,
        by simpa using (sum_sub_staircase (s := 1) (fun i ↦ by simpa using h.sub_le i) h.2.2)⟩,
       h.sub_le⟩)
    (fun mu hmu ↦
      let h := mem_rectPartitions_iff.mp hmu
      mem_strictRectPartitions_iff.mpr
        ⟨fun i₁ i₂ hij ↦ by
          dsimp only; have := h.1 hij.le; have : (i₁ : ℕ) < i₂ := hij; have := i₂.isLt; omega,
         fun i ↦ by dsimp only; have := h.2.1 i; have := i.isLt; omega,
         by rw [Finset.sum_add_distrib, h.2.2, sum_staircase]; exact Nat.sub_add_cancel hj⟩)

/-- Forward evaluation of `strictRectPartitionsEquiv`. -/
@[simp] theorem strictRectPartitionsEquiv_apply_coe {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j) (lam : strictRectPartitions k l j) (i : Fin k) :
    (strictRectPartitionsEquiv hk hj lam : Fin k → ℕ) i =
      (lam : Fin k → ℕ) i - (k - 1 - (i : ℕ)) := by rfl

/-- Inverse evaluation of `strictRectPartitionsEquiv`. -/
@[simp] theorem strictRectPartitionsEquiv_symm_apply_coe {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j)
    (mu : rectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2)) (i : Fin k) :
    ((strictRectPartitionsEquiv hk hj).symm mu : Fin k → ℕ) i =
      (mu : Fin k → ℕ) i + (k - 1 - (i : ℕ)) := by rfl

/-- Counting identity for strict rectangular partitions under `k - 1 ≤ l` and
`k * (k - 1) / 2 ≤ j`. -/
theorem card_strictRectPartitions_eq_card_rectPartitions {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j) :
    #(strictRectPartitions k l j) = #(rectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2)) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (strictRectPartitionsEquiv hk hj)

/-- Unconditional counting formula for `strictRectPartitions k l j` across all `k, l, j : ℕ`. -/
theorem card_strictRectPartitions_eq_ite (k l j : ℕ) :
    #(strictRectPartitions k l j) =
      if k - 1 ≤ l ∧ k * (k - 1) / 2 ≤ j then
        #(rectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2))
      else 0 := by
  split_ifs with h
  · exact card_strictRectPartitions_eq_card_rectPartitions h.1 h.2
  · rw [not_and_or, not_le, not_le] at h
    rcases h with hl | hj
    · exact card_strictRectPartitions_eq_zero_of_lt_pred hl
    · exact card_strictRectPartitions_eq_zero_of_lt_tri hj

/-- Staircase-shift bijection `twoStrictRectPartitions k l j ≃ strictRectPartitions k (l - (k - 1))
(j - k * (k - 1) / 2)` for `k - 1 ≤ l` and `k * (k - 1) / 2 ≤ j`. -/
def twoStrictRectPartitionsToStrictEquiv {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j) :
    twoStrictRectPartitions k l j ≃
      strictRectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2) :=
  shiftFinsetEquiv (fun i ↦ k - 1 - (i : ℕ))
    (fun lam hlam ↦
      let h := mem_twoStrictRectPartitions_iff.mp hlam
      have hst : StrictAnti fun i : Fin k ↦ lam i - (k - 1 - (i : ℕ)) := fun i₁ i₂ hij ↦ by
        dsimp only; have := (isTwoStrictRectPartition_iff_add_two_mul_sub_le.mp h).1 hij.le
        have := h.isStrictRectPartition.sub_le i₁; have := h.isStrictRectPartition.sub_le i₂
        have : (i₁ : ℕ) < i₂ := hij; have := i₂.isLt; omega
      ⟨mem_strictRectPartitions_iff.mpr ⟨hst,
        fun i ↦ by
          simpa using sub_staircase_le_bound (s := 1) (by simpa using hst.antitone) h.2.1 i,
        by simpa using (sum_sub_staircase (s := 1)
          (fun i ↦ by simpa using h.isStrictRectPartition.sub_le i) h.2.2)⟩,
       h.isStrictRectPartition.sub_le⟩)
    (fun nu hnu ↦
      let h := mem_strictRectPartitions_iff.mp hnu
      mem_twoStrictRectPartitions_iff.mpr
        ⟨fun i₁ i₂ hij ↦ by
          dsimp only; have := (isStrictRectPartition_iff_add_sub_le.mp h).1 hij.le
          have : (i₁ : ℕ) < i₂ := hij; have := i₂.isLt; omega,
         fun i ↦ by dsimp only; have := h.2.1 i; have := i.isLt; omega,
         by rw [Finset.sum_add_distrib, h.2.2, sum_staircase]; exact Nat.sub_add_cancel hj⟩)

/-- Forward evaluation of `twoStrictRectPartitionsToStrictEquiv`. -/
@[simp] theorem twoStrictRectPartitionsToStrictEquiv_apply_coe {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j) (lam : twoStrictRectPartitions k l j) (i : Fin k) :
    (twoStrictRectPartitionsToStrictEquiv hk hj lam : Fin k → ℕ) i =
      (lam : Fin k → ℕ) i - (k - 1 - (i : ℕ)) := by rfl

/-- Inverse evaluation of `twoStrictRectPartitionsToStrictEquiv`. -/
@[simp] theorem twoStrictRectPartitionsToStrictEquiv_symm_apply_coe {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j)
    (nu : strictRectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2)) (i : Fin k) :
    ((twoStrictRectPartitionsToStrictEquiv hk hj).symm nu : Fin k → ℕ) i =
      (nu : Fin k → ℕ) i + (k - 1 - (i : ℕ)) := by rfl

/-- Counting identity relating $2$-strict and strict rectangular partitions. -/
theorem card_twoStrictRectPartitions_eq_card_strictRectPartitions {k l j : ℕ} (hk : k - 1 ≤ l)
    (hj : k * (k - 1) / 2 ≤ j) :
    #(twoStrictRectPartitions k l j) =
      #(strictRectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2)) := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (twoStrictRectPartitionsToStrictEquiv hk hj)

/-- Unconditional counting formula relating `twoStrictRectPartitions` and `strictRectPartitions`. -/
theorem card_twoStrictRectPartitions_eq_ite_strict (k l j : ℕ) :
    #(twoStrictRectPartitions k l j) =
      if k - 1 ≤ l ∧ k * (k - 1) / 2 ≤ j then
        #(strictRectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2))
      else 0 := by
  split_ifs with h
  · exact card_twoStrictRectPartitions_eq_card_strictRectPartitions h.1 h.2
  · rw [not_and_or, not_le, not_le] at h
    rcases h with hl | hj
    · exact card_twoStrictRectPartitions_eq_zero_of_lt_two_mul_pred (by omega)
    · have hmul : k * (k - 1) = 2 * (k * (k - 1) / 2) := by
        have hsum := sum_two_mul_staircase k; rw [← Finset.mul_sum, sum_staircase] at hsum
        exact hsum.symm
      exact card_twoStrictRectPartitions_eq_zero_of_lt_mul_pred (by omega)

/-- Double-staircase bijection `twoStrictRectPartitions k l j ≃ rectPartitions k (l - 2 * (k - 1))
(j - k * (k - 1))` for `2 * (k - 1) ≤ l` and `k * (k - 1) ≤ j`. -/
def twoStrictRectPartitionsToRectEquiv {k l j : ℕ} (hk : 2 * (k - 1) ≤ l)
    (hj : k * (k - 1) ≤ j) :
    twoStrictRectPartitions k l j ≃ rectPartitions k (l - 2 * (k - 1)) (j - k * (k - 1)) :=
  shiftFinsetEquiv (fun i ↦ 2 * (k - 1 - (i : ℕ)))
    (fun lam hlam ↦
      let h := mem_twoStrictRectPartitions_iff.mp hlam
      have hanti : Antitone fun i : Fin k ↦ lam i - 2 * (k - 1 - (i : ℕ)) := fun i₁ i₂ hij ↦ by
        dsimp only; have := (isTwoStrictRectPartition_iff_add_two_mul_sub_le.mp h).1 hij
        have := h.two_mul_sub_le i₁; have := h.two_mul_sub_le i₂
        have : (i₁ : ℕ) ≤ i₂ := hij; have := i₂.isLt; omega
      have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        have hsum := sum_two_mul_staircase k; rwa [← Finset.mul_sum, sum_staircase] at hsum
      ⟨mem_rectPartitions_iff.mpr ⟨hanti, fun i ↦ sub_staircase_le_bound hanti h.2.1 i,
        by simpa [hmul] using sum_sub_staircase (s := 2) h.two_mul_sub_le h.2.2⟩,
       h.two_mul_sub_le⟩)
    (fun mu hmu ↦
      let h := mem_rectPartitions_iff.mp hmu
      mem_twoStrictRectPartitions_iff.mpr
        ⟨fun i₁ i₂ hij ↦ by
          dsimp only; have := h.1 hij.le; have : (i₁ : ℕ) < i₂ := hij; have := i₂.isLt; omega,
         fun i ↦ by dsimp only; have := h.2.1 i; have := i.isLt; omega,
         by rw [Finset.sum_add_distrib, h.2.2, sum_two_mul_staircase]; exact Nat.sub_add_cancel hj⟩)

/-- Forward evaluation of `twoStrictRectPartitionsToRectEquiv`. -/
@[simp] theorem twoStrictRectPartitionsToRectEquiv_apply_coe {k l j : ℕ} (hk : 2 * (k - 1) ≤ l)
    (hj : k * (k - 1) ≤ j) (lam : twoStrictRectPartitions k l j) (i : Fin k) :
    (twoStrictRectPartitionsToRectEquiv hk hj lam : Fin k → ℕ) i =
      (lam : Fin k → ℕ) i - 2 * (k - 1 - (i : ℕ)) := by rfl

/-- Inverse evaluation of `twoStrictRectPartitionsToRectEquiv`. -/
@[simp] theorem twoStrictRectPartitionsToRectEquiv_symm_apply_coe {k l j : ℕ} (hk : 2 * (k - 1) ≤ l)
    (hj : k * (k - 1) ≤ j) (mu : rectPartitions k (l - 2 * (k - 1)) (j - k * (k - 1)))
    (i : Fin k) :
    ((twoStrictRectPartitionsToRectEquiv hk hj).symm mu : Fin k → ℕ) i =
      (mu : Fin k → ℕ) i + 2 * (k - 1 - (i : ℕ)) := by rfl

/-- Counting identity relating $2$-strict and rectangular partitions. -/
theorem card_twoStrictRectPartitions_eq_card_rectPartitions {k l j : ℕ} (hk : 2 * (k - 1) ≤ l)
    (hj : k * (k - 1) ≤ j) :
    #(twoStrictRectPartitions k l j) = #(rectPartitions k (l - 2 * (k - 1)) (j - k * (k - 1))) := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (twoStrictRectPartitionsToRectEquiv hk hj)

/-- Unconditional counting formula relating `twoStrictRectPartitions` and `rectPartitions`. -/
theorem card_twoStrictRectPartitions_eq_ite_rect (k l j : ℕ) :
    #(twoStrictRectPartitions k l j) =
      if 2 * (k - 1) ≤ l ∧ k * (k - 1) ≤ j then
        #(rectPartitions k (l - 2 * (k - 1)) (j - k * (k - 1)))
      else 0 := by
  split_ifs with h
  · exact card_twoStrictRectPartitions_eq_card_rectPartitions h.1 h.2
  · rw [not_and_or, not_le, not_le] at h
    rcases h with hl | hj
    · exact card_twoStrictRectPartitions_eq_zero_of_lt_two_mul_pred hl
    · exact card_twoStrictRectPartitions_eq_zero_of_lt_mul_pred hj

/-- Specialization at `k = 3`: `#(strictRectPartitions 3 l j)` equals
`#(rectPartitions 3 (l - 2) (j - 3))` when `2 ≤ l ∧ 3 ≤ j`, and `0` otherwise. -/
theorem card_strictRectPartitions_three (l j : ℕ) :
    #(strictRectPartitions 3 l j) =
      if 2 ≤ l ∧ 3 ≤ j then #(rectPartitions 3 (l - 2) (j - 3)) else 0 :=
  card_strictRectPartitions_eq_ite 3 l j

/-- Specialization at `k = 3`: `#(twoStrictRectPartitions 3 l j)` equals
`#(strictRectPartitions 3 (l - 2) (j - 3))` when `2 ≤ l ∧ 3 ≤ j`, and `0` otherwise. -/
theorem card_twoStrictRectPartitions_three_eq_strict (l j : ℕ) :
    #(twoStrictRectPartitions 3 l j) =
      if 2 ≤ l ∧ 3 ≤ j then #(strictRectPartitions 3 (l - 2) (j - 3)) else 0 :=
  card_twoStrictRectPartitions_eq_ite_strict 3 l j

/-- Specialization at `k = 3`: `#(twoStrictRectPartitions 3 l j)` equals
`#(rectPartitions 3 (l - 4) (j - 6))` when `4 ≤ l ∧ 6 ≤ j`, and `0` otherwise. -/
theorem card_twoStrictRectPartitions_three_eq_rect (l j : ℕ) :
    #(twoStrictRectPartitions 3 l j) =
      if 4 ≤ l ∧ 6 ≤ j then #(rectPartitions 3 (l - 4) (j - 6)) else 0 :=
  card_twoStrictRectPartitions_eq_ite_rect 3 l j

end StaircaseShifts

/-! ### Separation Witnesses on `Fin 3 → ℕ` -/

section Witnesses

/-- Witness separating rectangular and strict partitions on `Fin 3 → ℕ`: `![2, 2, 0]`. -/
theorem exists_isRectPartition_and_not_isStrictRectPartition :
    ∃ lam : Fin 3 → ℕ, IsRectPartition 3 4 4 lam ∧ ¬ IsStrictRectPartition 3 4 4 lam :=
  ⟨![2, 2, 0], by decide, by decide⟩

/-- Witness separating strict and $2$-strict partitions on `Fin 3 → ℕ`: `![3, 2, 0]`. -/
theorem exists_isStrictRectPartition_and_not_isTwoStrictRectPartition :
    ∃ lam : Fin 3 → ℕ,
      IsStrictRectPartition 3 4 5 lam ∧ ¬ IsTwoStrictRectPartition 3 4 5 lam :=
  ⟨![3, 2, 0], by decide, by decide⟩

/-- Non-vacuity witness for `IsTwoStrictRectPartition` on `Fin 3 → ℕ`: `![4, 2, 0]`. -/
theorem exists_isTwoStrictRectPartition :
    ∃ lam : Fin 3 → ℕ, IsTwoStrictRectPartition 3 4 6 lam := ⟨![4, 2, 0], by decide⟩

/-- Non-tautology witness for `IsRectPartition` on `Fin 3 → ℕ`: `![1, 3, 0]`. -/
theorem exists_not_isRectPartition : ∃ lam : Fin 3 → ℕ, ¬ IsRectPartition 3 4 4 lam :=
  ⟨![1, 3, 0], by decide⟩

/-- Strict inclusion `strictRectPartitions 3 4 4 ⊂ rectPartitions 3 4 4`. -/
theorem strictRectPartitions_ssubset_rectPartitions_three :
    strictRectPartitions 3 4 4 ⊂ rectPartitions 3 4 4 := by
  rw [Finset.ssubset_iff_of_subset (strictRectPartitions_subset_rectPartitions 3 4 4)]
  exact ⟨![2, 2, 0], by decide, by decide⟩

/-- Strict inclusion `twoStrictRectPartitions 3 4 5 ⊂ strictRectPartitions 3 4 5`. -/
theorem twoStrictRectPartitions_ssubset_strictRectPartitions_three :
    twoStrictRectPartitions 3 4 5 ⊂ strictRectPartitions 3 4 5 := by
  rw [Finset.ssubset_iff_of_subset (twoStrictRectPartitions_subset_strictRectPartitions 3 4 5)]
  exact ⟨![3, 2, 0], by decide, by decide⟩

end Witnesses
