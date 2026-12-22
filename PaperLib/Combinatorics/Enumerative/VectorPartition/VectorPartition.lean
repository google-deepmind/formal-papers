module

public import PaperLib.Combinatorics.Enumerative.VectorPartition.ScalarPartition
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Vector Integer Partitions and Multivariate Generating Series

This module develops nonnegative integer vector partitions
`PaperLib.Combinatorics.vectorPartitionCount c s` for an arbitrary finite generator family
`c : ι → κ → ℕ` of nonzero nonnegative column vectors and target vector `s : κ → ℤ`, together with
its multivariate generating series identity in `MvPowerSeries κ R`.

## Main declarations

- `PaperLib.Combinatorics.finite_vectorWeight_eq`: finiteness of the solution fiber
  `{x : ι →₀ ℕ | ∀ k, ∑ i, x i * c i k = s k}` when every column `c i` is nonzero.
- `PaperLib.Combinatorics.vectorPartitionCount`: vector partition count $W(\mathbf{s}, \mathbf{D})$
  counting solutions `x : ι → ℕ` with $\sum_i x_i \mathbf{c}_i = \mathbf{s}$ (guarded to `0`
  when any coordinate $s_k < 0$ or any column $\mathbf{c}_i = 0$).
- `PaperLib.Combinatorics.vectorPartitionCount_pos_iff`: positive vector partition count
  characterizes existence of a nonnegative integer solution.
- `PaperLib.Combinatorics.vectorPartitionCount_sub_add`: single-column deletion recurrence.
- `PaperLib.Combinatorics.vectorPartitionCount_unique_scalar`: reduction from one equation
  `[Unique κ]` to `PaperLib.Combinatorics.scalarPartitionCount`.
- `PaperLib.MvPowerSeries.rayGeomSeries`, `PaperLib.MvPowerSeries.vectorPartitionSeries`,
  `PaperLib.MvPowerSeries.vectorPartitionSeries_mul_prod_one_sub_monomial`: ray geometric series
  and multivariate generating series identity
  $(\sum_{\mathbf{s}} W(\mathbf{s}, \mathbf{D})\, \mathbf{t}^{\mathbf{s}})
    \prod_i (1 - \mathbf{t}^{\mathbf{c}_i}) = 1$.

## References

* Boris Y. Rubinstein, *Unbounded knapsack problem and double partitions*, arXiv:2506.23499
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Combinatorics

section VectorCount

private lemma totWeight_pos {ι κ : Type*} [Fintype κ] {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0)
    (i : ι) : 0 < ∑ k : κ, c i k := by
  by_contra h0
  rw [not_lt, Nat.le_zero, Finset.sum_eq_zero_iff] at h0
  exact hc i (funext fun k ↦ h0 k (mem_univ k))

/-- Finiteness of the nonnegative vector-partition solution set for a finite family of nonzero
nonnegative column vectors `c : ι → κ → ℕ`. -/
theorem finite_vectorWeight_eq {ι κ : Type*} [Fintype ι] {c : ι → κ → ℕ}
    (hc : ∀ i, c i ≠ 0) (s : κ → ℕ) :
    {x : ι →₀ ℕ | ∀ k, ∑ i : ι, x i * c i k = s k}.Finite := by
  classical
  have hcoord : ∀ i : ι, ∃ k : κ, c i k ≠ 0 := by
    intro i
    by_contra h0
    push Not at h0
    exact hc i (funext h0)
  let S : Finset κ := univ.image fun i : ι ↦ (hcoord i).choose
  let w : ι → ℕ := fun i ↦ ∑ k ∈ S, c i k
  have hw : ∀ i, 0 < w i := fun i ↦ by
    refine Nat.pos_of_ne_zero fun h0 ↦ (hcoord i).choose_spec ?_
    have hmem : (hcoord i).choose ∈ S := Finset.mem_image_of_mem _ (mem_univ i)
    exact (Finset.sum_eq_zero_iff.mp h0) _ hmem
  refine (finite_weight_eq w hw (∑ k ∈ S, s k)).subset ?_
  intro x hx
  change Finsupp.weight w x = ∑ k ∈ S, s k
  rw [Finsupp.weight_eq_sum]
  simp only [smul_eq_mul, w, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ hx k

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **vector partition function** $W(\mathbf{s}, \mathbf{D})$: the number of nonnegative
integer solutions `x : ι →₀ ℕ` to $\sum_i x_i \mathbf{c}_i = \mathbf{s}$, guarded to `0` when any
coordinate $s_k < 0$ or any generator column $\mathbf{c}_i = 0$. -/
noncomputable def vectorPartitionCount (c : ι → κ → ℕ) (s : κ → ℤ) : ℕ := by
  classical
  exact if (∀ k, 0 ≤ s k) ∧ (∀ i, c i ≠ 0) then
    Nat.card {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = (s k).toNat}
  else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.vectorPartitionCount`. -/
theorem vectorPartitionCount_def (c : ι → κ → ℕ) (s : κ → ℤ) :
    vectorPartitionCount c s = by
      classical
      exact if (∀ k, 0 ≤ s k) ∧ (∀ i, c i ≠ 0) then
        Nat.card {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = (s k).toNat}
      else 0 := by rfl

/-- Negative coordinates in the target vector force `PaperLib.Combinatorics.vectorPartitionCount`
to `0`. -/
theorem vectorPartitionCount_of_neg (c : ι → κ → ℕ) {s : κ → ℤ} {k : κ} (hk : s k < 0) :
    vectorPartitionCount c s = 0 := by
  classical
  rw [vectorPartitionCount_def, ite_eq_right fun h ↦ (not_le_of_gt hk (h.1 k)).elim]

/-- Any zero generator column forces `PaperLib.Combinatorics.vectorPartitionCount` to its
default `0`. -/
theorem vectorPartitionCount_of_zero_col {c : ι → κ → ℕ} {i : ι} (hi : c i = 0) (s : κ → ℤ) :
    vectorPartitionCount c s = 0 := by
  classical
  rw [vectorPartitionCount_def, ite_eq_right fun h ↦ h.2 i hi]

/-- Evaluation of `PaperLib.Combinatorics.vectorPartitionCount` for nonnegative targets and nonzero
columns. -/
theorem vectorPartitionCount_of_nonneg {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0) {s : κ → ℤ}
    (hs : ∀ k, 0 ≤ s k) :
    vectorPartitionCount c s =
      Nat.card {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = (s k).toNat} := by
  classical
  rw [vectorPartitionCount_def, ite_eq_left ⟨hs, hc⟩]

/-- Evaluation of `PaperLib.Combinatorics.vectorPartitionCount` at a natural-number target
vector. -/
theorem vectorPartitionCount_natCast {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0) (s : κ → ℕ) :
    vectorPartitionCount c (fun k ↦ (s k : ℤ)) =
      Nat.card {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = s k} := by
  simpa using vectorPartitionCount_of_nonneg hc fun k ↦ Int.natCast_nonneg (s k)

/-- The zero target vector has a unique vector partition (the zero solution) whenever every
generator column is nonzero. -/
@[simp, grind =] theorem vectorPartitionCount_zero {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0) :
    vectorPartitionCount c 0 = 1 := by
  rw [vectorPartitionCount_of_nonneg hc (s := (0 : κ → ℤ)) fun _ ↦ le_rfl]
  have huniq : Unique {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = ((0 : κ → ℤ) k).toNat} :=
    { default := ⟨0, fun _ ↦ by simp⟩
      uniq := fun ⟨x, hx⟩ ↦ by
        refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
        have hw : Finsupp.weight (fun j ↦ ∑ k : κ, c j k) x = 0 := by
          rw [Finsupp.weight_eq_sum]
          simp only [smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun k _ ↦ by simpa using hx k
        have hnt : Finsupp.NonTorsionWeight ℕ (fun j ↦ ∑ k : κ, c j k) :=
          Finsupp.nonTorsionWeight_of ℕ _ fun j ↦ (totWeight_pos hc j).ne'
        have hx0 := (Finsupp.weight_eq_zero_iff_eq_zero _).mp hw
        simp [hx0] }
  exact Nat.card_unique

/-- For an empty generator index type and nonnegative target `s`, the vector partition count is
`1` at `s = 0` and `0` otherwise. -/
theorem vectorPartitionCount_empty [IsEmpty ι] (c : ι → κ → ℕ) {s : κ → ℤ} (hs : ∀ k, 0 ≤ s k) :
    vectorPartitionCount c s = if s = 0 then 1 else 0 := by
  have hc : ∀ i, c i ≠ 0 := IsEmpty.elim inferInstance
  split_ifs with hs0
  · subst hs0; exact vectorPartitionCount_zero hc
  · rw [vectorPartitionCount_of_nonneg hc hs]
    have hempty : IsEmpty {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = (s k).toNat} :=
      ⟨fun ⟨x, hx⟩ ↦ hs0 (funext fun k ↦ by
        have hsk : (s k).toNat = 0 := by simpa using (hx k).symm
        have hk0 : 0 ≤ s k := hs k
        change s k = 0
        omega)⟩
    exact Nat.card_of_isEmpty

/-- Positive vector partition count characterizes feasibility: for `∀ k, 0 ≤ s k` and nonzero
columns `c i ≠ 0`, `0 < vectorPartitionCount c s` iff there exists `x : ι → ℕ` solving
`∑ i, x i * c i k = (s k).toNat` for all `k`. -/
theorem vectorPartitionCount_pos_iff {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0) {s : κ → ℤ}
    (hs : ∀ k, 0 ≤ s k) :
    0 < vectorPartitionCount c s ↔
      ∃ x : ι → ℕ, ∀ k, ∑ i : ι, x i * c i k = (s k).toNat := by
  rw [vectorPartitionCount_of_nonneg hc hs]
  have hfin : Finite {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = (s k).toNat} :=
    (finite_vectorWeight_eq hc (fun k ↦ (s k).toNat)).to_subtype
  rw [Nat.card_pos_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨⟨Finsupp.equivFunOnFinite.symm x, fun k ↦ by simpa using hx k⟩⟩, hfin⟩

/-- Reindexing generators and target coordinates along equivalences preserves
`PaperLib.Combinatorics.vectorPartitionCount`. -/
theorem vectorPartitionCount_congr_equiv {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e : ι ≃ ι') (f : κ ≃ κ') {c : ι → κ → ℕ} {c' : ι' → κ' → ℕ}
    (hc' : ∀ i k, c' (e i) (f k) = c i k) {s : κ → ℤ} {s' : κ' → ℤ}
    (hs' : ∀ k, s' (f k) = s k) :
    vectorPartitionCount c s = vectorPartitionCount c' s' := by
  classical
  have hs_iff : (∀ k, 0 ≤ s k) ↔ (∀ k', 0 ≤ s' k') :=
    ⟨fun h k' ↦ by
        have hk := hs' (f.symm k')
        rw [f.apply_symm_apply] at hk
        rw [hk]
        exact h (f.symm k'),
      fun h k ↦ by rw [← hs' k]; exact h (f k)⟩
  have hc_iff : (∀ i, c i ≠ 0) ↔ (∀ i', c' i' ≠ 0) := by
    refine ⟨fun h i' hi' ↦ h (e.symm i') (funext fun k ↦ ?_),
      fun h i hi ↦ h (e i) (funext fun k' ↦ ?_)⟩
    · have h1 := congrFun hi' (f k)
      simp only [Pi.zero_apply] at h1 ⊢
      rw [← hc' (e.symm i') k, e.apply_symm_apply]
      exact h1
    · have h1 := congrFun hi (f.symm k')
      simp only [Pi.zero_apply] at h1 ⊢
      rw [← hc' i (f.symm k'), f.apply_symm_apply] at h1
      exact h1
  by_cases hs : ∀ k, 0 ≤ s k
  · by_cases hc : ∀ i, c i ≠ 0
    · rw [vectorPartitionCount_of_nonneg hc hs,
        vectorPartitionCount_of_nonneg (hc_iff.mp hc) (hs_iff.mp hs)]
      refine Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨Finsupp.equivMapDomain e x, fun k' ↦ ?_⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨Finsupp.equivMapDomain e.symm y, fun k ↦ ?_⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i' ↦ by simp }
      · have h1 := hx (f.symm k')
        have hs1 := hs' (f.symm k')
        rw [f.apply_symm_apply] at hs1
        rw [hs1, ← h1]
        refine (Fintype.sum_equiv e (fun i ↦ x i * c i (f.symm k'))
          (fun i' ↦ (Finsupp.equivMapDomain e x) i' * c' i' k') fun i ↦ ?_).symm
        simp only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
        have hc1 := hc' i (f.symm k')
        rw [f.apply_symm_apply] at hc1
        rw [hc1]
      · have h1 := hy (f k)
        rw [hs' k] at h1
        rw [← h1]
        refine Fintype.sum_equiv e (fun i ↦ (Finsupp.equivMapDomain e.symm y) i * c i k)
          (fun i' ↦ y i' * c' i' (f k)) fun i ↦ ?_
        simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, hc' i k]
    · have hcn : ¬ ∀ i', c' i' ≠ 0 := mt hc_iff.mpr hc
      have hi : ∃ i, c i = 0 := by
        push Not at hc; exact hc
      have hi' : ∃ i', c' i' = 0 := by
        push Not at hcn; exact hcn
      rcases hi with ⟨i, hi⟩
      rcases hi' with ⟨i', hi'⟩
      rw [vectorPartitionCount_of_zero_col hi, vectorPartitionCount_of_zero_col hi']
  · have hsn : ¬ ∀ k', 0 ≤ s' k' := mt hs_iff.mpr hs
    push Not at hs hsn
    rcases hs with ⟨k, hk⟩
    rcases hsn with ⟨k', hk'⟩
    rw [vectorPartitionCount_of_neg c hk, vectorPartitionCount_of_neg c' hk']

/-- Deleting-or-using recurrence for `PaperLib.Combinatorics.vectorPartitionCount` at column `j`:
solutions satisfy either `x j = 0` or `x j ≥ 1`. -/
theorem vectorPartitionCount_sub_add [DecidableEq ι] {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0)
    (j : ι) {s : κ → ℤ} (hs : ∀ k, 0 ≤ s k) :
    vectorPartitionCount c s =
      vectorPartitionCount (fun i : {i : ι // i ≠ j} ↦ c i.val) s +
        vectorPartitionCount c (fun k ↦ s k - c j k) := by
  classical
  have hc' : ∀ i : {i : ι // i ≠ j}, c i.val ≠ 0 := fun i ↦ hc i.val
  rw [vectorPartitionCount_of_nonneg hc hs, vectorPartitionCount_of_nonneg hc' hs]
  let P0 : Set (ι →₀ ℕ) := {x | (∀ k, ∑ i : ι, x i * c i k = (s k).toNat) ∧ x j = 0}
  let P1 : Set (ι →₀ ℕ) := {x | (∀ k, ∑ i : ι, x i * c i k = (s k).toNat) ∧ x j ≠ 0}
  have hfin_all : {x : ι →₀ ℕ | ∀ k, ∑ i : ι, x i * c i k = (s k).toNat}.Finite :=
    finite_vectorWeight_eq hc (fun k ↦ (s k).toNat)
  have hfin0 : Finite P0 := (hfin_all.subset (by rintro _ ⟨h1, _⟩; exact h1)).to_subtype
  have hfin1 : Finite P1 := (hfin_all.subset (by rintro _ ⟨h1, _⟩; exact h1)).to_subtype
  have hsplit : {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = (s k).toNat} ≃ P0 ⊕ P1 :=
    { toFun := fun ⟨x, hx⟩ ↦ if hj : x j = 0 then .inl ⟨x, hx, hj⟩ else .inr ⟨x, hx, hj⟩
      invFun := Sum.elim (fun y ↦ ⟨y.val, y.property.1⟩) (fun y ↦ ⟨y.val, y.property.1⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by by_cases hj : x j = 0 <;> simp [hj]
      right_inv := fun y ↦ by rcases y with ⟨x, hx, hj⟩ | ⟨x, hx, hj⟩ <;> simp [hj] }
  rw [Nat.card_congr hsplit, Nat.card_sum]
  congr 1
  · refine Nat.card_congr
      { toFun := fun x ↦
          ⟨Finsupp.comapDomain Subtype.val x.val Subtype.val_injective.injOn, fun k ↦ by
            rw [← x.property.1 k, ← Finset.sum_filter_add_sum_filter_not (s := univ) (p :=
                fun i ↦ i = j)]
            have h0 : ∑ i ∈ univ.filter (fun i ↦ i = j), x.val i * c i k = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                rcases Finset.mem_filter.mp hi with ⟨_, rfl⟩
                simp [x.property.2]
            rw [h0, zero_add]
            refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ by simp [i.property])
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, mem_univ _, rfl⟩) fun i _ ↦ ?_
            rw [Finsupp.comapDomain_apply]⟩
        invFun := fun y ↦
          ⟨Finsupp.mapDomain Subtype.val y.val, fun k ↦ by
            rw [← y.property k, ← Finset.sum_filter_add_sum_filter_not (s := univ) (p :=
                fun i ↦ i = j)]
            have h0 : ∑ i ∈ univ.filter (fun i ↦ i = j),
                (Finsupp.mapDomain Subtype.val y.val) i * c i k = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                rcases Finset.mem_filter.mp hi with ⟨_, rfl⟩
                rw [Finsupp.mapDomain_of_notMem_range]
                · simp
                · rintro ⟨z, hz⟩; exact z.property hz
            rw [h0, zero_add]
            symm
            refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ by simp [i.property])
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, mem_univ _, rfl⟩) fun i _ ↦ ?_
            rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective], by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨z, hz⟩; exact z.property hz⟩
        left_inv := fun x ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
          change (Finsupp.mapDomain Subtype.val
            (Finsupp.comapDomain Subtype.val x.val Subtype.val_injective.injOn)) i = x.val i
          by_cases hi : i = j
          · subst hi
            rw [x.property.2, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨z, hz⟩; exact z.property hz
          · have hsub : i = (⟨i, hi⟩ : {k : ι // k ≠ j}).val := rfl
            conv_lhs => rw [hsub]
            rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
              Finsupp.comapDomain_apply]
        right_inv := fun y ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
          change (Finsupp.comapDomain Subtype.val (Finsupp.mapDomain Subtype.val y.val)
            Subtype.val_injective.injOn) i = y.val i
          rw [Finsupp.comapDomain_apply,
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective] }
  · by_cases hle : ∀ k, (c j k : ℤ) ≤ s k
    · have hsub_nonneg : ∀ k, 0 ≤ s k - c j k := fun k ↦ sub_nonneg.mpr (hle k)
      rw [vectorPartitionCount_of_nonneg hc hsub_nonneg]
      have hsum_single : ∀ (y : ι →₀ ℕ) (k : κ),
          ∑ i : ι, (y + Finsupp.single j (1 : ℕ)) i * c i k =
            ∑ i : ι, y i * c i k + c j k := fun y k ↦ by
        simp_rw [FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          Finsupp.single_apply, ite_mul, one_mul, zero_mul]
        congr 1
        simp [mem_univ]
      have heq : P1 ≃ {y : ι →₀ ℕ // ∀ k, ∑ i : ι, y i * c i k = (s k - c j k).toNat} :=
        { toFun := fun x ↦ ⟨(x.val : ι →₀ ℕ) - Finsupp.single j (1 : ℕ), fun k ↦ by
            have hadd := hsum_single ((x.val : ι →₀ ℕ) - Finsupp.single j (1 : ℕ)) k
            rw [Finsupp.sub_add_single_one_cancel x.property.2] at hadd
            have hk1 := x.property.1 k
            have hk2 := hs k
            have hk3 := hle k
            omega⟩
          invFun := fun y ↦ ⟨(y.val : ι →₀ ℕ) + Finsupp.single j (1 : ℕ), fun k ↦ by
            have hadd := hsum_single (y.val : ι →₀ ℕ) k
            rw [y.property k] at hadd
            have hk2 := hs k
            have hk3 := hle k
            omega, by simp⟩
          left_inv := fun x ↦ Subtype.ext (Finsupp.sub_add_single_one_cancel x.property.2)
          right_inv := fun y ↦ Subtype.ext (by
            ext i; by_cases hi : i = j <;> simp [hi]) }
      exact Nat.card_congr heq
    · push Not at hle
      rcases hle with ⟨k₀, hk₀⟩
      rw [vectorPartitionCount_of_neg c (sub_neg.mpr hk₀)]
      have hempty : IsEmpty P1 := ⟨fun x ↦ by
        have hle1 : (x.val : ι →₀ ℕ) j * c j k₀ ≤ ∑ i : ι, (x.val : ι →₀ ℕ) i * c i k₀ :=
          Finset.single_le_sum (f := fun i ↦ (x.val : ι →₀ ℕ) i * c i k₀)
            (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
        have hle2 : c j k₀ ≤ (x.val : ι →₀ ℕ) j * c j k₀ :=
          Nat.le_mul_of_pos_left (c j k₀) (Nat.pos_of_ne_zero x.property.2)
        have hx0 := x.property.1 k₀
        have hk0 := hs k₀
        omega⟩
      exact Nat.card_of_isEmpty

/-- Reduction from a single equation `[Unique κ]` to
`PaperLib.Combinatorics.scalarPartitionCount`. -/
theorem vectorPartitionCount_unique_scalar [Unique κ] (c : ι → κ → ℕ) (s : κ → ℤ) :
    vectorPartitionCount c s = scalarPartitionCount (fun i ↦ c i default) (s default) := by
  classical
  have hs_iff : (∀ k, 0 ≤ s k) ↔ 0 ≤ s default :=
    ⟨fun h ↦ h default, fun h k ↦ by rwa [Unique.eq_default k]⟩
  have hc_iff : (∀ i, c i ≠ 0) ↔ (∀ i, 0 < c i default) := by
    refine ⟨fun h i ↦ Nat.pos_of_ne_zero fun hi ↦ h i (funext fun k ↦ ?_),
      fun h i hi ↦ (h i).ne' (congrFun hi default)⟩
    rwa [Unique.eq_default k]
  by_cases hs : 0 ≤ s default
  · by_cases hc : ∀ i, 0 < c i default
    · rw [vectorPartitionCount_of_nonneg (hc_iff.mpr hc) (hs_iff.mpr hs),
        scalarPartitionCount_of_nonneg hc hs]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      simp only [Finsupp.weight_eq_sum, smul_eq_mul]
      refine ⟨fun h ↦ h default, fun h k ↦ ?_⟩
      rwa [Unique.eq_default k]
    · have hcn : ¬ ∀ i, c i ≠ 0 := mt hc_iff.mp hc
      push Not at hcn
      rcases hcn with ⟨i, hi⟩
      rw [vectorPartitionCount_of_zero_col hi, scalarPartitionCount_of_not_pos hc]
  · rw [not_le] at hs
    rw [vectorPartitionCount_of_neg c hs, scalarPartitionCount_of_neg _ hs]

/- Concrete 2×3 double-partition witness for `c = ![![1, 0], ![2, 1], ![3, 2]]`:
`vectorPartitionCount c ![4, 2] = 2` (exact solutions `(0, 2, 0)` and `(1, 0, 1)`) while the
infeasible target `![2, 2]` has count `0`. -/
example :
    let c : Fin 3 → Fin 2 → ℕ := ![![1, 0], ![2, 1], ![3, 2]]
    vectorPartitionCount c (![4, 2] : Fin 2 → ℤ) = 2 ∧
      vectorPartitionCount c (![2, 2] : Fin 2 → ℤ) = 0 := by
  let c : Fin 3 → Fin 2 → ℕ := ![![1, 0], ![2, 1], ![3, 2]]
  have hc : ∀ i : Fin 3, c i ≠ 0 := by
    intro i hi
    have h0 := congrFun hi 0
    fin_cases i <;> simp [c] at h0
  have hc00 : c 0 0 = 1 := rfl
  have hc01 : c 0 1 = 0 := rfl
  have hc10 : c 1 0 = 2 := rfl
  have hc11 : c 1 1 = 1 := rfl
  have hc20 : c 2 0 = 3 := rfl
  have hc21 : c 2 1 = 2 := rfl
  have h40 : ((![4, 2] : Fin 2 → ℤ) 0).toNat = 4 := rfl
  have h41 : ((![4, 2] : Fin 2 → ℤ) 1).toNat = 2 := rfl
  have h20 : ((![2, 2] : Fin 2 → ℤ) 0).toNat = 2 := rfl
  have h21 : ((![2, 2] : Fin 2 → ℤ) 1).toNat = 2 := rfl
  have hs1 : ∀ k : Fin 2, 0 ≤ (![4, 2] : Fin 2 → ℤ) k := by
    intro k; fin_cases k <;> decide
  have hs2 : ∀ k : Fin 2, 0 ≤ (![2, 2] : Fin 2 → ℤ) k := by
    intro k; fin_cases k <;> decide
  refine ⟨?_, ?_⟩
  · rw [vectorPartitionCount_of_nonneg hc hs1]
    have heq :
        {x : Fin 3 →₀ ℕ // ∀ k, ∑ i : Fin 3, x i * c i k = ((![4, 2] : Fin 2 → ℤ) k).toNat} ≃
          Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (x 2 = 0)
        invFun := fun b ↦ if b then
          ⟨Finsupp.equivFunOnFinite.symm ![0, 2, 0], fun k ↦ by
            fin_cases k
            · change ∑ i : Fin 3, (Finsupp.equivFunOnFinite.symm ![0, 2, 0]) i * c i 0 =
                  ((![4, 2] : Fin 2 → ℤ) 0).toNat
              rw [Fin.sum_univ_three, h40, hc00, hc10, hc20]
              simp
            · change ∑ i : Fin 3, (Finsupp.equivFunOnFinite.symm ![0, 2, 0]) i * c i 1 =
                  ((![4, 2] : Fin 2 → ℤ) 1).toNat
              rw [Fin.sum_univ_three, h41, hc01, hc11, hc21]
              simp⟩
        else
          ⟨Finsupp.equivFunOnFinite.symm ![1, 0, 1], fun k ↦ by
            fin_cases k
            · change ∑ i : Fin 3, (Finsupp.equivFunOnFinite.symm ![1, 0, 1]) i * c i 0 =
                  ((![4, 2] : Fin 2 → ℤ) 0).toNat
              rw [Fin.sum_univ_three, h40, hc00, hc10, hc20]
              simp
            · change ∑ i : Fin 3, (Finsupp.equivFunOnFinite.symm ![1, 0, 1]) i * c i 1 =
                  ((![4, 2] : Fin 2 → ℤ) 1).toNat
              rw [Fin.sum_univ_three, h41, hc01, hc11, hc21]
              simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          have h0 := hx 0
          have h1 := hx 1
          rw [Fin.sum_univ_three, h40] at h0
          rw [Fin.sum_univ_three, h41] at h1
          rw [hc00, hc10, hc20] at h0
          rw [hc01, hc11, hc21] at h1
          have hx_cases : (x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 0) ∨
              (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1) := by omega
          rcases hx_cases with ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩
          · have hdec : decide (x 2 = 0) = true := by simp [h2']
            simp only [hdec, ite_true]
            refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
            fin_cases i <;> simp [h0', h1', h2']
          · have hdec : decide (x 2 = 0) = false := by simp [h2']
            simp only [hdec, Bool.false_eq_true, ite_false]
            refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
            fin_cases i <;> simp [h0', h1', h2']
        right_inv := fun b ↦ by cases b <;> simp }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [vectorPartitionCount_of_nonneg hc hs2]
    have hempty :
        IsEmpty {x : Fin 3 →₀ ℕ //
          ∀ k, ∑ i : Fin 3, x i * c i k = ((![2, 2] : Fin 2 → ℤ) k).toNat} :=
      ⟨fun ⟨x, hx⟩ ↦ by
        have h0 := hx 0
        have h1 := hx 1
        rw [Fin.sum_univ_three, h20] at h0
        rw [Fin.sum_univ_three, h21] at h1
        rw [hc00, hc10, hc20] at h0
        rw [hc01, hc11, hc21] at h1
        omega⟩
    exact Nat.card_of_isEmpty

end VectorCount

end PaperLib.Combinatorics

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries

section RayGeomSeries

variable (R : Type*) [CommRing R] {κ : Type*}

/-- Multivariate geometric ray series $\sum_{n \ge 0} \mathbf{t}^{n \mathbf{v}}$ in
`MvPowerSeries κ R`. -/
noncomputable def rayGeomSeries (v : κ →₀ ℕ) : _root_.MvPowerSeries κ R := by
  classical
  exact fun e ↦ if ∃ n : ℕ, e = n • v then (1 : R) else 0

/-- Definitional unfolding of `PaperLib.MvPowerSeries.rayGeomSeries`. -/
theorem rayGeomSeries_def (v : κ →₀ ℕ) :
    rayGeomSeries R v = by
      classical
      exact fun e ↦ if ∃ n : ℕ, e = n • v then (1 : R) else 0 := by rfl

/-- Coefficient of `PaperLib.MvPowerSeries.rayGeomSeries` at a multiple of the ray generator
`v`. -/
theorem rayGeomSeries_coeff_of_mem (v : κ →₀ ℕ) {e : κ →₀ ℕ} (h : ∃ n : ℕ, e = n • v) :
    coeff e (rayGeomSeries R v) = 1 := by
  classical
  change (if ∃ n : ℕ, e = n • v then (1 : R) else 0) = 1
  exact ite_eq_left h

/-- Coefficient of `PaperLib.MvPowerSeries.rayGeomSeries` off the ray generated by `v`. -/
theorem rayGeomSeries_coeff_of_notMem (v : κ →₀ ℕ) {e : κ →₀ ℕ} (h : ¬ ∃ n : ℕ, e = n • v) :
    coeff e (rayGeomSeries R v) = 0 := by
  classical
  change (if ∃ n : ℕ, e = n • v then (1 : R) else 0) = 0
  exact ite_eq_right h

/-- The constant coefficient of `PaperLib.MvPowerSeries.rayGeomSeries` is `1`. -/
@[simp, grind =] theorem rayGeomSeries_coeff_zero (v : κ →₀ ℕ) :
    coeff 0 (rayGeomSeries R v) = 1 :=
  rayGeomSeries_coeff_of_mem R v ⟨0, by simp⟩

/-- Inversion identity $(1 - \mathbf{t}^{\mathbf{v}}) \sum_{n \ge 0} \mathbf{t}^{n \mathbf{v}} = 1$
in `MvPowerSeries κ R` for any nonzero exponent vector `v ≠ 0`. -/
theorem one_sub_monomial_mul_rayGeomSeries {v : κ →₀ ℕ} (hv : v ≠ 0) :
    (1 - monomial v (1 : R)) * rayGeomSeries R v = 1 := by
  classical
  ext e
  rw [sub_mul, one_mul, map_sub, coeff_monomial_mul, coeff_one]
  by_cases he0 : e = 0
  · subst he0
    simp only [nonpos_iff_eq_zero, ite_eq_right hv, ite_true, sub_zero, rayGeomSeries_coeff_zero]
  · simp only [ite_eq_right he0, sub_eq_zero]
    by_cases hve : v ≤ e
    · rw [ite_eq_left hve, one_mul]
      have hiff : (∃ n : ℕ, e = n • v) ↔ (∃ m : ℕ, e - v = m • v) := by
        constructor
        · rintro ⟨n, hn⟩
          cases n with
          | zero => exact absurd (by simpa using hn) he0
          | succ m =>
            refine ⟨m, ?_⟩
            rw [hn, succ_nsmul, add_tsub_cancel_right]
        · rintro ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          rw [succ_nsmul, ← hm]
          exact (tsub_add_cancel_of_le hve).symm
      by_cases h1 : ∃ n : ℕ, e = n • v
      · rw [rayGeomSeries_coeff_of_mem R v h1, rayGeomSeries_coeff_of_mem R v (hiff.mp h1)]
      · rw [rayGeomSeries_coeff_of_notMem R v h1,
          rayGeomSeries_coeff_of_notMem R v (mt hiff.mpr h1)]
    · rw [ite_eq_right hve]
      have hnot : ¬ ∃ n : ℕ, e = n • v := by
        rintro ⟨n, hn⟩
        cases n with
        | zero => exact he0 (by simpa using hn)
        | succ m =>
          apply hve
          rw [hn, succ_nsmul]
          exact le_add_self
      rw [rayGeomSeries_coeff_of_notMem R v hnot]

end RayGeomSeries

section GeneratingSeries

variable (R : Type*) [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The multivariate generating series $\sum_{\mathbf{s}} W(\mathbf{s}, \mathbf{D})\,
\mathbf{t}^{\mathbf{s}}$ in `MvPowerSeries κ R`. -/
noncomputable def vectorPartitionSeries (c : ι → κ → ℕ) : _root_.MvPowerSeries κ R :=
  fun e ↦ (PaperLib.Combinatorics.vectorPartitionCount c (fun k ↦ (e k : ℤ)) : R)

/-- Explicit definition of `PaperLib.MvPowerSeries.vectorPartitionSeries`. -/
theorem vectorPartitionSeries_def (c : ι → κ → ℕ) :
    vectorPartitionSeries R c =
      fun e ↦ (PaperLib.Combinatorics.vectorPartitionCount c (fun k ↦ (e k : ℤ)) : R) := by rfl

/-- Coefficient extraction for `PaperLib.MvPowerSeries.vectorPartitionSeries`. -/
@[simp, grind =] theorem vectorPartitionSeries_coeff (c : ι → κ → ℕ) (e : κ →₀ ℕ) :
    coeff e (vectorPartitionSeries R c) =
      (PaperLib.Combinatorics.vectorPartitionCount c (fun k ↦ (e k : ℤ)) : R) := by rfl

/-- Product-of-geometric-series representation of `PaperLib.MvPowerSeries.vectorPartitionSeries`:
$$\sum_{\mathbf{s}} W(\mathbf{s}, \mathbf{D})\, \mathbf{t}^{\mathbf{s}} =
  \prod_{i \in \iota} \sum_{n \ge 0} \mathbf{t}^{n \mathbf{c}_i}$$
for any finite family of nonzero columns `c : ι → κ → ℕ`. -/
theorem vectorPartitionSeries_eq_prod_geom {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0) :
    vectorPartitionSeries R c =
      ∏ i : ι, rayGeomSeries R (Finsupp.equivFunOnFinite.symm (c i)) := by
  classical
  let v : ι → κ →₀ ℕ := fun i ↦ Finsupp.equivFunOnFinite.symm (c i)
  have hv_ne : ∀ i, v i ≠ 0 := fun i h ↦ hc i (funext fun k ↦ by
    have := DFunLike.congr_fun h k
    simpa [v] using this)
  ext e
  rw [vectorPartitionSeries_coeff, PaperLib.Combinatorics.vectorPartitionCount_natCast hc,
    coeff_prod]
  let P : (ι →₀ (κ →₀ ℕ)) → Prop := fun l ↦ ∀ i, ∃ n : ℕ, l i = n • v i
  have hprod_val : ∀ l : ι →₀ (κ →₀ ℕ),
      (∏ i : ι, coeff (l i) (rayGeomSeries R (v i))) = if P l then (1 : R) else 0 := by
    intro l
    by_cases hP : P l
    · rw [ite_eq_left hP]
      exact Finset.prod_eq_one fun i _ ↦ rayGeomSeries_coeff_of_mem R (v i) (hP i)
    · rw [ite_eq_right hP]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hP
      refine Finset.prod_eq_zero (mem_univ i₀) ?_
      exact rayGeomSeries_coeff_of_notMem R (v i₀) hi₀
  have hsum_congr :
      ∑ l ∈ univ.finsuppAntidiag e, ∏ i : ι, coeff (l i) (rayGeomSeries R (v i)) =
        ∑ l ∈ univ.finsuppAntidiag e, if P l then (1 : R) else 0 :=
    Finset.sum_congr rfl fun l _ ↦ hprod_val l
  change _ = ∑ l ∈ univ.finsuppAntidiag e, ∏ i : ι, coeff (l i) (rayGeomSeries R (v i))
  rw [hsum_congr]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_finsetCard]
  congr 1
  have hinj_smul : ∀ i, Function.Injective (fun n : ℕ ↦ n • v i) := fun i a b hab ↦ by
    have hneq : ∃ k, v i k ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv_ne i (Finsupp.ext h0)
    rcases hneq with ⟨k, hk⟩
    have h1 := DFunLike.congr_fun hab k
    simp only [smul_apply, smul_eq_mul] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h1
  let S_sol := {x : ι →₀ ℕ // ∀ k, ∑ i : ι, x i * c i k = e k}
  let S_anti := {l : ι →₀ (κ →₀ ℕ) // l ∈ univ.finsuppAntidiag e ∧ P l}
  have hbij : S_sol ≃ S_anti :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨Finsupp.onFinset univ (fun i ↦ x i • v i) (fun _ _ ↦ mem_univ _), by
          rw [Finset.mem_finsuppAntidiag]
          refine ⟨⟨?_, fun _ _ ↦ mem_univ _⟩, fun i ↦ ⟨x i, by simp⟩⟩
          ext k
          rw [sum_apply]
          simp only [Finsupp.onFinset_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, v,
            Finsupp.equivFunOnFinite_symm_apply_apply]
          exact hx k⟩
      invFun := fun ⟨l, hl⟩ ↦
        ⟨Finsupp.onFinset univ (fun i ↦ (hl.2 i).choose) (fun _ _ ↦ mem_univ _), fun k ↦ by
          have hsum := (Finset.mem_finsuppAntidiag.mp hl.1).1
          have hsumk := DFunLike.congr_fun hsum k
          rw [sum_apply] at hsumk
          simp only [Finsupp.onFinset_apply]
          refine Eq.trans ?_ hsumk
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hli := (hl.2 i).choose_spec
          have hlik := DFunLike.congr_fun hli k
          simpa [v] using hlik.symm⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        simp only [Finsupp.onFinset_apply]
        exact (hinj_smul i)
          (Exists.choose_spec (⟨x i, by simp⟩ : ∃ n : ℕ, x i • v i = n • v i)).symm
      right_inv := fun ⟨l, hl⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        simp only [Finsupp.onFinset_apply]
        exact (hl.2 i).choose_spec.symm }
  rw [Nat.card_congr hbij]
  exact Nat.card_congr
    { toFun := fun ⟨l, hl⟩ ↦ ⟨l, Finset.mem_filter.mpr ⟨hl.1, hl.2⟩⟩
      invFun := fun ⟨l, hl⟩ ↦ ⟨l, (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- **Vector partition generating series identity**: over any commutative ring `R`,
$$\left(\sum_{\mathbf{s}} W(\mathbf{s}, \mathbf{D})\, \mathbf{t}^{\mathbf{s}}\right)
  \prod_{i \in \iota} \left(1 - \mathbf{t}^{\mathbf{c}_i}\right) = 1$$
in `MvPowerSeries κ R` for any finite family of nonzero nonnegative column vectors `c : ι → κ → ℕ`.
-/
theorem vectorPartitionSeries_mul_prod_one_sub_monomial {c : ι → κ → ℕ} (hc : ∀ i, c i ≠ 0) :
    vectorPartitionSeries R c *
      ∏ i : ι, (1 - monomial (Finsupp.equivFunOnFinite.symm (c i)) (1 : R)) = 1 := by
  let v : ι → κ →₀ ℕ := fun i ↦ Finsupp.equivFunOnFinite.symm (c i)
  have hv_ne : ∀ i, v i ≠ 0 := fun i h ↦ hc i (funext fun k ↦ by
    have h1 := DFunLike.congr_fun h k
    simpa [v] using h1)
  rw [vectorPartitionSeries_eq_prod_geom R hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [mul_comm]
  exact one_sub_monomial_mul_rayGeomSeries R (hv_ne i)

end GeneratingSeries

end PaperLib.MvPowerSeries
