module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Cylindric Partitions and Generating Functions

Foundational combinatorics and analytic generating functions for cylindric partitions of
rank `r ≥ 1` and profile `c : Fin r → ℕ` (Gessel–Krattenthaler).

## Main declarations

- `PaperLib.CylindricPartition.nextIdx`, `PaperLib.CylindricPartition.prevIdx`,
  `PaperLib.CylindricPartition.nextIdxEquiv`: cyclic successor/predecessor on `Fin r`.
- `PaperLib.CylindricPartition`, `PaperLib.CylindricPartition.empty`,
  `PaperLib.CylindricPartition.size`, `PaperLib.CylindricPartition.maxPart`,
  `PaperLib.CylindricPartition.rotateEquiv`, `PaperLib.CylindricPartition.finite_of_bounds`:
  cylindric partitions of profile `c`, cyclic shift symmetry, and fixed-size `Fintype` instances.
- `PaperLib.CylindricPartition.profileSum`, `PaperLib.CylindricPartition.profileTail`,
  `PaperLib.CylindricPartition.BoundedCylindricPartition`,
  `PaperLib.CylindricPartition.gkBoundedPoly`, `PaperLib.CylindricPartition.gkBoundedCount`,
  `PaperLib.CylindricPartition.gkCount`,
  `PaperLib.CylindricPartition.card_boundedCylindricPartition_size_eq`:
  skew shape `(L^r) / ν / d`, exact counts by size and maximum part, and truncation stabilization.
- `PaperLib.CylindricPartition.gkBounded`, `PaperLib.CylindricPartition.gkBivariate`,
  `PaperLib.CylindricPartition.summable_card_size_mul_pow`,
  `PaperLib.CylindricPartition.summable_norm_gkBounded`,
  `PaperLib.CylindricPartition.summable_norm_gkBivariate`,
  `PaperLib.CylindricPartition.hasSum_gkBounded`,
  `PaperLib.CylindricPartition.gkBounded_eq_tsum`,
  `PaperLib.CylindricPartition.hasSum_gkBivariate`,
  `PaperLib.CylindricPartition.gkBivariate_eq_tsum`,
  `PaperLib.CylindricPartition.gkBounded_rotate`,
  `PaperLib.CylindricPartition.gkBivariate_rotate`,
  `PaperLib.CylindricPartition.gkBivariate_eq_one_sub_mul_tsum`,
  `PaperLib.CylindricPartition.tendsto_gkBoundedPoly`:
  analytic generating functions on the unit bidisk, partition-indexed summation bridges, cyclic
  symmetry, telescoping identity, and `L → ∞` limit.
-/

public section

namespace PaperLib

namespace CylindricPartition

/-! ### Cyclic Index Shifts on `Fin r` -/

/-- Cyclic successor on `Fin r`: sends `i` to `(i + 1) mod r`. -/
@[expose] def nextIdx {r : ℕ} [NeZero r] (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩

/-- Cyclic predecessor on `Fin r`: sends `i` to `(i + r - 1) mod r`. -/
@[expose] def prevIdx {r : ℕ} [NeZero r] (i : Fin r) : Fin r :=
  ⟨(i.val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩

theorem nextIdx_def {r : ℕ} [NeZero r] (i : Fin r) :
    nextIdx i = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := rfl

theorem prevIdx_def {r : ℕ} [NeZero r] (i : Fin r) :
    prevIdx i = ⟨(i.val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := rfl

@[simp, grind =] theorem nextIdx_val {r : ℕ} [NeZero r] (i : Fin r) :
    (nextIdx i).val = (i.val + 1) % r := rfl

@[simp, grind =] theorem prevIdx_val {r : ℕ} [NeZero r] (i : Fin r) :
    (prevIdx i).val = (i.val + r - 1) % r := rfl

/-- When `i.val + 1 < r`, `nextIdx i` increments `i.val` by `1`. -/
theorem nextIdx_val_of_lt {r : ℕ} [NeZero r] {i : Fin r} (hi : i.val + 1 < r) :
    (nextIdx i).val = i.val + 1 := Nat.mod_eq_of_lt hi

/-- At the last index `i.val + 1 = r`, `nextIdx i` wraps around to `0`. -/
theorem nextIdx_val_last {r : ℕ} [NeZero r] {i : Fin r} (hi : i.val + 1 = r) :
    (nextIdx i).val = 0 := by simp [nextIdx_val, hi]

@[simp, grind =]
theorem prevIdx_nextIdx {r : ℕ} [NeZero r] (i : Fin r) : prevIdx (nextIdx i) = i := by
  ext; simp only [prevIdx_val, nextIdx_val]; have hr : 0 < r := NeZero.pos r
  by_cases h : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + r - 1 = i.val + r by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [show i.val + 1 = r by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

@[simp, grind =]
theorem nextIdx_prevIdx {r : ℕ} [NeZero r] (i : Fin r) : nextIdx (prevIdx i) = i := by
  ext; simp only [nextIdx_val, prevIdx_val]; have hr : 0 < r := NeZero.pos r
  by_cases h : i.val = 0
  · rw [h, zero_add, show (r - 1) % r = r - 1 from Nat.mod_eq_of_lt (by omega),
      Nat.sub_add_cancel hr, Nat.mod_self]
  · have hmod : (i.val - 1 + r) % r = i.val - 1 := by
      rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [show i.val + r - 1 = i.val - 1 + r by omega, hmod,
      Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]

/-- The cyclic shift equivalence `i ↦ nextIdx i` on `Fin r`. -/
@[expose] def nextIdxEquiv (r : ℕ) [NeZero r] : Fin r ≃ Fin r where
  toFun := nextIdx; invFun := prevIdx
  left_inv := prevIdx_nextIdx; right_inv := nextIdx_prevIdx

@[simp, grind =] theorem nextIdxEquiv_apply {r : ℕ} [NeZero r] (i : Fin r) :
    nextIdxEquiv r i = nextIdx i := rfl

@[simp, grind =] theorem nextIdxEquiv_symm_apply {r : ℕ} [NeZero r] (i : Fin r) :
    (nextIdxEquiv r).symm i = prevIdx i := rfl

end CylindricPartition

/-! ### Cylindric Partitions -/

/-- A cylindric partition of rank `r` and profile `c : Fin r → ℕ`: an `r`-tuple of weakly
decreasing, eventually zero sequences satisfying
`part (nextIdx i) (j + c (nextIdx i)) ≤ part i j`. -/
@[ext]
structure CylindricPartition {r : ℕ} [NeZero r] (c : Fin r → ℕ) where
  /-- The `j`-th part (0-indexed) of the `i`-th partition row. -/
  part : Fin r → ℕ → ℕ
  /-- Each row is weakly decreasing. -/
  antitone : ∀ i : Fin r, Antitone (part i)
  /-- Each row is eventually zero. -/
  eventually_zero : ∀ i : Fin r, ∃ L : ℕ, ∀ j ≥ L, part i j = 0
  /-- Cyclic profile inequality linking row `nextIdx i` shifted by `c (nextIdx i)` to row `i`. -/
  profile_le : ∀ i : Fin r, ∀ j : ℕ,
    part (CylindricPartition.nextIdx i) (j + c (CylindricPartition.nextIdx i)) ≤ part i j

namespace CylindricPartition

section Basic

variable {r : ℕ} [NeZero r] {c : Fin r → ℕ}

/-- Classical decidable equality on cylindric partitions of profile `c`. -/
noncomputable instance : DecidableEq (CylindricPartition c) := Classical.decEq _

/-- The empty cylindric partition of profile `c`, with all parts equal to zero. -/
@[expose] def empty (c : Fin r → ℕ) : CylindricPartition c where
  part _ _ := 0; antitone _ _ _ _ := le_rfl
  eventually_zero _ := ⟨0, fun _ _ ↦ rfl⟩; profile_le _ _ := le_rfl

/-- Default inhabitant of `CylindricPartition c`, given by `empty c`. -/
instance : Inhabited (CylindricPartition c) := ⟨empty c⟩

@[simp, grind =] theorem empty_part (i : Fin r) (j : ℕ) : (empty c).part i j = 0 := rfl

/-- Every cylindric partition admits a uniform length bound across all `r` rows. -/
theorem exists_bound (Λ : CylindricPartition c) :
    ∃ L : ℕ, ∀ i : Fin r, ∀ j ≥ L, Λ.part i j = 0 := by
  classical
  exact ⟨Finset.univ.sup (fun i : Fin r ↦ Classical.choose (Λ.eventually_zero i)),
    fun i j hj ↦ Classical.choose_spec (Λ.eventually_zero i) j
      (le_trans (Finset.le_sup (f := fun i : Fin r ↦ Classical.choose (Λ.eventually_zero i))
        (Finset.mem_univ i)) hj)⟩

/-- The size `|Λ|` of a cylindric partition: total sum of all parts across all rows. -/
@[expose] noncomputable def size (Λ : CylindricPartition c) : ℕ :=
  ∑ i : Fin r, ∑ᶠ j : ℕ, Λ.part i j

theorem size_def (Λ : CylindricPartition c) : Λ.size = ∑ i : Fin r, ∑ᶠ j : ℕ, Λ.part i j := rfl

/-- When all rows vanish from index `L` onward, `Λ.size` equals the finite double sum over
`Fin r` and `Finset.range L`. -/
theorem size_eq_sum (Λ : CylindricPartition c) {L : ℕ}
    (hL : ∀ i : Fin r, ∀ j ≥ L, Λ.part i j = 0) :
    Λ.size = ∑ i : Fin r, ∑ j ∈ Finset.range L, Λ.part i j := by
  rw [size_def]
  refine Finset.sum_congr rfl fun i _ ↦ finsum_eq_sum_of_support_subset (Λ.part i) fun j hj ↦ ?_
  simp only [Finset.coe_range, Set.mem_Iio]; by_contra h; exact hj (hL i j (Nat.le_of_not_lt h))

@[simp, grind =] theorem size_empty : (empty c).size = 0 := by
  rw [(empty c).size_eq_sum (L := 0) (fun _ _ _ ↦ rfl)]; simp

/-- A cylindric partition has size zero if and only if it is the empty cylindric partition. -/
theorem size_eq_zero_iff (Λ : CylindricPartition c) : Λ.size = 0 ↔ Λ = empty c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ size_empty⟩
  obtain ⟨L, hL⟩ := Λ.exists_bound
  rw [Λ.size_eq_sum hL, Finset.sum_eq_zero_iff] at h
  ext i j; rw [empty_part]
  by_cases hj : j < L
  · exact (Finset.sum_eq_zero_iff.mp (h i (Finset.mem_univ i))) j (Finset.mem_range.mpr hj)
  · exact hL i j (Nat.le_of_not_lt hj)

/-- Every individual part of `Λ` is bounded above by `Λ.size`. -/
theorem part_le_size (Λ : CylindricPartition c) (i : Fin r) (j : ℕ) : Λ.part i j ≤ Λ.size := by
  obtain ⟨L, hL⟩ := Λ.exists_bound
  let M := max L (j + 1)
  rw [Λ.size_eq_sum (L := M) (fun i' j' hj' ↦ hL i' j' (le_trans (le_max_left L (j + 1)) hj'))]
  exact le_trans (Finset.single_le_sum (f := fun k ↦ Λ.part i k) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right L (j + 1)))))
    (Finset.single_le_sum (f := fun i' ↦ ∑ k ∈ Finset.range M, Λ.part i' k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- Every row of `Λ` vanishes at indices `j ≥ Λ.size`. -/
theorem part_eq_zero_of_size_le (Λ : CylindricPartition c) (i : Fin r) {j : ℕ}
    (hj : Λ.size ≤ j) : Λ.part i j = 0 := by
  by_contra hne
  have hpos : 1 ≤ Λ.part i j := Nat.pos_of_ne_zero hne
  obtain ⟨L, hL⟩ := Λ.exists_bound
  let M := max L (j + 1)
  have h1 : j + 1 ≤ ∑ k ∈ Finset.range (j + 1), Λ.part i k :=
    (by simp : j + 1 = ∑ _k ∈ Finset.range (j + 1), 1).trans_le (Finset.sum_le_sum fun k hk ↦
      le_trans hpos (Λ.antitone i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have h2 : ∑ k ∈ Finset.range (j + 1), Λ.part i k ≤ ∑ k ∈ Finset.range M, Λ.part i k :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right L (j + 1)))
  have h3 : ∑ k ∈ Finset.range M, Λ.part i k ≤ Λ.size := by
    rw [Λ.size_eq_sum (L := M) (fun i' j' hj' ↦ hL i' j' (le_trans (le_max_left L (j + 1)) hj'))]
    exact Finset.single_le_sum (f := fun i' ↦ ∑ k ∈ Finset.range M, Λ.part i' k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- `Λ.size` equals the finite double sum truncated at `Λ.size`. -/
theorem size_eq_sum_size (Λ : CylindricPartition c) :
    Λ.size = ∑ i : Fin r, ∑ j ∈ Finset.range Λ.size, Λ.part i j :=
  Λ.size_eq_sum fun i _ hj ↦ Λ.part_eq_zero_of_size_le i hj

/-- The maximum part `max(Λ)` of a cylindric partition, attained at column `0`. -/
@[expose] def maxPart (Λ : CylindricPartition c) : ℕ :=
  Finset.univ.sup (fun i : Fin r ↦ Λ.part i 0)

theorem maxPart_def (Λ : CylindricPartition c) :
    Λ.maxPart = Finset.univ.sup (fun i : Fin r ↦ Λ.part i 0) := rfl

/-- Every part of `Λ` is bounded above by `Λ.maxPart`. -/
theorem part_le_maxPart (Λ : CylindricPartition c) (i : Fin r) (j : ℕ) :
    Λ.part i j ≤ Λ.maxPart :=
  le_trans (Λ.antitone i (Nat.zero_le j))
    (Finset.le_sup (f := fun i' : Fin r ↦ Λ.part i' 0) (Finset.mem_univ i))

/-- `Λ.maxPart ≤ N` if and only if every part of `Λ` is at most `N`. -/
theorem maxPart_le_iff (Λ : CylindricPartition c) (N : ℕ) :
    Λ.maxPart ≤ N ↔ ∀ i : Fin r, ∀ j : ℕ, Λ.part i j ≤ N :=
  ⟨fun h i j ↦ le_trans (Λ.part_le_maxPart i j) h, fun h ↦ Finset.sup_le fun i _ ↦ h i 0⟩

@[simp, grind =] theorem maxPart_empty : (empty c).maxPart = 0 := by simp [maxPart_def]

/-- A cylindric partition has maximum part zero if and only if it is empty. -/
theorem maxPart_eq_zero_iff (Λ : CylindricPartition c) : Λ.maxPart = 0 ↔ Λ = empty c :=
  ⟨fun h ↦ by ext i j; rw [empty_part]; exact Nat.eq_zero_of_le_zero (h ▸ Λ.part_le_maxPart i j),
   fun h ↦ h ▸ maxPart_empty⟩

/-- The maximum part of `Λ` does not exceed `Λ.size`. -/
theorem maxPart_le_size (Λ : CylindricPartition c) : Λ.maxPart ≤ Λ.size :=
  Finset.sup_le fun i _ ↦ Λ.part_le_size i 0

/-! ### Cyclic Shift Equivalence and Fixed-Size Finiteness -/

/-- Cyclic rotation equivalence mapping cylindric partitions of profile `c` to cylindric
partitions of the cyclically shifted profile `i ↦ c (nextIdx i)`. -/
@[expose] def rotateEquiv (c : Fin r → ℕ) :
    CylindricPartition c ≃ CylindricPartition (fun i ↦ c (nextIdx i)) where
  toFun Λ := ⟨fun i j ↦ Λ.part (nextIdx i) j, fun i ↦ Λ.antitone (nextIdx i),
    fun i ↦ Λ.eventually_zero (nextIdx i), fun i j ↦ Λ.profile_le (nextIdx i) j⟩
  invFun Λ := ⟨fun i j ↦ Λ.part (prevIdx i) j, fun i ↦ Λ.antitone (prevIdx i),
    fun i ↦ Λ.eventually_zero (prevIdx i), fun i j ↦ by
      have h := Λ.profile_le (prevIdx i) j
      simp only [nextIdx_prevIdx] at h; rwa [prevIdx_nextIdx]⟩
  left_inv Λ := by ext i j; simp
  right_inv Λ := by ext i j; simp

@[simp, grind =] theorem rotateEquiv_apply_part (Λ : CylindricPartition c) (i : Fin r) (j : ℕ) :
    (rotateEquiv c Λ).part i j = Λ.part (nextIdx i) j := rfl

@[simp, grind =] theorem rotateEquiv_symm_apply_part
    (Λ : CylindricPartition (fun i ↦ c (nextIdx i))) (i : Fin r) (j : ℕ) :
    ((rotateEquiv c).symm Λ).part i j = Λ.part (prevIdx i) j := rfl

@[simp, grind =] theorem size_rotateEquiv (Λ : CylindricPartition c) :
    (rotateEquiv c Λ).size = Λ.size :=
  Fintype.sum_equiv (nextIdxEquiv r) _ _ (fun _ ↦ rfl)

@[simp, grind =] theorem maxPart_rotateEquiv (Λ : CylindricPartition c) :
    (rotateEquiv c Λ).maxPart = Λ.maxPart :=
  le_antisymm (Finset.sup_le fun i _ ↦ Λ.part_le_maxPart (nextIdx i) 0)
    (Finset.sup_le fun i _ ↦ by
      simpa [rotateEquiv_apply_part] using (rotateEquiv c Λ).part_le_maxPart (prevIdx i) 0)

/-- Any subtype of `CylindricPartition c` with uniform upper bounds on parts and row lengths is
finite. -/
theorem finite_of_bounds {P : CylindricPartition c → Prop} (M L : ℕ)
    (hM : ∀ Λ, P Λ → Λ.maxPart ≤ M) (hL : ∀ Λ, P Λ → ∀ i : Fin r, ∀ j ≥ L, Λ.part i j = 0) :
    Finite {Λ : CylindricPartition c // P Λ} := by
  refine Finite.of_injective
    (fun Λ : {Λ : CylindricPartition c // P Λ} ↦ fun (i : Fin r) (j : Fin L) ↦
      (⟨Λ.val.part i j.val,
        Nat.lt_succ_of_le (le_trans (Λ.val.part_le_maxPart i j.val) (hM Λ.val Λ.property))⟩
          : Fin (M + 1))) ?_
  intro Λ₁ Λ₂ h; apply Subtype.ext; ext i j
  by_cases hj : j < L
  · exact congrArg Fin.val (congrFun (congrFun h i) ⟨j, hj⟩)
  · rw [hL Λ₁.val Λ₁.property i j (Nat.le_of_not_lt hj),
    hL Λ₂.val Λ₂.property i j (Nat.le_of_not_lt hj)]

/-- `Fintype` instance on cylindric partitions of size at most `n`. -/
noncomputable instance (n : ℕ) : Fintype {Λ : CylindricPartition c // Λ.size ≤ n} :=
  @Fintype.ofFinite _ (finite_of_bounds n n (fun Λ h ↦ le_trans Λ.maxPart_le_size h)
    (fun Λ h i _ hj ↦ Λ.part_eq_zero_of_size_le i (le_trans h hj)))

/-- `Fintype` instance on cylindric partitions of exact size `n`. -/
noncomputable instance (n : ℕ) : Fintype {Λ : CylindricPartition c // Λ.size = n} :=
  @Fintype.ofFinite _ (finite_of_bounds n n (fun Λ h ↦ h ▸ Λ.maxPart_le_size)
    (fun Λ h i _ hj ↦ Λ.part_eq_zero_of_size_le i (h ▸ hj)))

/-- `Fintype` instance on cylindric partitions of size `n` and maximum part at most `N`. -/
noncomputable instance (N n : ℕ) :
    Fintype {Λ : CylindricPartition c // Λ.size = n ∧ Λ.maxPart ≤ N} :=
  @Fintype.ofFinite _ (finite_of_bounds n n (fun Λ h ↦ h.1 ▸ Λ.maxPart_le_size)
    (fun Λ h i _ hj ↦ Λ.part_eq_zero_of_size_le i (h.1 ▸ hj)))

/-- `Fintype` instance on cylindric partitions of maximum part `m` and size `n`. -/
noncomputable instance (m n : ℕ) :
    Fintype {Λ : CylindricPartition c // Λ.maxPart = m ∧ Λ.size = n} :=
  @Fintype.ofFinite _ (finite_of_bounds n n (fun Λ h ↦ h.2 ▸ Λ.maxPart_le_size)
    (fun Λ h i _ hj ↦ Λ.part_eq_zero_of_size_le i (h.2 ▸ hj)))

end Basic

/-! ### Skew Shape Parameters and Finite-Length Cylindric Partitions -/

section ProfileParams

variable {r : ℕ}

/-- Total profile sum `d = ∑ i, c i`. -/
@[expose] def profileSum (c : Fin r → ℕ) : ℕ := ∑ i : Fin r, c i

theorem profileSum_def (c : Fin r → ℕ) : profileSum c = ∑ i : Fin r, c i := rfl

/-- Tail sum `ν_i = ∑_{m > i} c_m` defining the inner skew boundary of shape `(L^r) / ν / d`. -/
@[expose] def profileTail (c : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ i.val < m.val), c m

theorem profileTail_def (c : Fin r → ℕ) (i : Fin r) :
    profileTail c i = ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ i.val < m.val), c m := rfl

/-- The tail sum `profileTail c` is weakly decreasing with respect to the row index. -/
theorem profileTail_antitone (c : Fin r → ℕ) : Antitone (profileTail c) := fun _ _ hij ↦
  Finset.sum_le_sum_of_subset fun _ hm ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact lt_of_le_of_lt hij hm

/-- Step recurrence `profileTail c i = c (i + 1) + profileTail c (i + 1)` for `i + 1 < r`. -/
theorem profileTail_eq_add_succ (c : Fin r → ℕ) {i : Fin r} (hi : i.val + 1 < r) :
    profileTail c i = c ⟨i.val + 1, hi⟩ + profileTail c ⟨i.val + 1, hi⟩ := by
  rw [profileTail_def, profileTail_def]
  have hset : Finset.univ.filter (fun m : Fin r ↦ i.val < m.val) =
      insert ⟨i.val + 1, hi⟩ (Finset.univ.filter (fun m : Fin r ↦ i.val + 1 < m.val)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Successive difference `profileTail c i - profileTail c (i + 1) = c (i + 1)` for `i + 1 < r`. -/
theorem profileTail_sub_succ (c : Fin r → ℕ) {i : Fin r} (hi : i.val + 1 < r) :
    profileTail c i - profileTail c ⟨i.val + 1, hi⟩ = c ⟨i.val + 1, hi⟩ := by
  rw [profileTail_eq_add_succ c hi, Nat.add_sub_cancel]

end ProfileParams

section SkewShape

variable {r : ℕ} [NeZero r]

/-- Total profile sum is invariant under cyclic rotation of the profile. -/
theorem profileSum_rotate (c : Fin r → ℕ) :
    profileSum (fun i ↦ c (nextIdx i)) = profileSum c :=
  Fintype.sum_equiv (nextIdxEquiv r) _ _ (fun _ ↦ rfl)

@[simp, grind =] theorem profileTail_last (c : Fin r → ℕ) :
    profileTail c ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 := by
  rw [profileTail_def, show Finset.univ.filter (fun m : Fin r ↦ r - 1 < m.val) = ∅ by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega, Finset.sum_empty]

/-- Every tail sum `profileTail c i` is bounded above by `profileTail c 0`. -/
theorem profileTail_le_zero (c : Fin r → ℕ) (i : Fin r) :
    profileTail c i ≤ profileTail c ⟨0, NeZero.pos r⟩ := profileTail_antitone c (Nat.zero_le i.val)

/-- Decomposition `c 0 + profileTail c 0 = profileSum c` of the total profile sum. -/
theorem profileTail_zero_add_head (c : Fin r → ℕ) :
    c ⟨0, NeZero.pos r⟩ + profileTail c ⟨0, NeZero.pos r⟩ = profileSum c := by
  rw [profileTail_def, profileSum_def]
  have hset : (Finset.univ : Finset (Fin r)) =
      insert ⟨0, NeZero.pos r⟩ (Finset.univ.filter (fun m : Fin r ↦ 0 < m.val)) := by
    ext m; simp only [Finset.mem_univ, Finset.mem_insert, Fin.ext_iff, Finset.mem_filter,
      true_and, true_iff]; omega
  conv_rhs => rw [hset, Finset.sum_insert (by simp)]

/-- Every tail sum `profileTail c i` is bounded above by `profileSum c`. -/
theorem profileTail_le_profileSum (c : Fin r → ℕ) (i : Fin r) :
    profileTail c i ≤ profileSum c :=
  le_trans (profileTail_le_zero c i)
    (by rw [← profileTail_zero_add_head c]; exact Nat.le_add_left _ _)

/-- Cylindric partitions of profile `c` on `ℤ_{\ge 0}` of finite shape `(L^r) / ν / d` with
maximum part at most `N`: each row `i` has length at most `L - profileTail c i` and entries in
`{0, …, N}`. -/
abbrev BoundedCylindricPartition (c : Fin r → ℕ) (N L : ℕ) : Type :=
  {Λ : CylindricPartition c //
    Λ.maxPart ≤ N ∧ ∀ i : Fin r, ∀ j ≥ L - profileTail c i, Λ.part i j = 0}

/-- `Fintype` instance on bounded finite-length cylindric partitions. -/
noncomputable instance (c : Fin r → ℕ) (N L : ℕ) : Fintype (BoundedCylindricPartition c N L) :=
  @Fintype.ofFinite _ (finite_of_bounds N L (fun _ h ↦ h.1)
    (fun _ h i j hj ↦ h.2 i j (le_trans (Nat.sub_le L _) hj)))

private theorem size_le_of_bounded {c : Fin r → ℕ} {N L : ℕ}
    (Λ : BoundedCylindricPartition c N L) : Λ.val.size ≤ r * N * L := by
  rw [Λ.val.size_eq_sum (L := L) (fun i j hj ↦ Λ.property.2 i j (le_trans (Nat.sub_le L _) hj))]
  calc ∑ i : Fin r, ∑ j ∈ Finset.range L, Λ.val.part i j
      ≤ ∑ _i : Fin r, ∑ _j ∈ Finset.range L, N :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          le_trans (Λ.val.part_le_maxPart i j) Λ.property.1
    _ = r * N * L := by simp [mul_comm, mul_left_comm]

/-- Finite-length generating polynomial `∑ Λ, q ^ |Λ|` over cylindric partitions of shape
`(L^r) / ν / d` with maximum part at most `N`. -/
@[expose] noncomputable def gkBoundedPoly {R : Type*} [CommSemiring R] (c : Fin r → ℕ) (N L : ℕ)
    (q : R) : R := ∑ Λ : BoundedCylindricPartition c N L, q ^ Λ.val.size

theorem gkBoundedPoly_def {R : Type*} [CommSemiring R] (c : Fin r → ℕ) (N L : ℕ) (q : R) :
    gkBoundedPoly c N L q = ∑ Λ : BoundedCylindricPartition c N L, q ^ Λ.val.size := rfl

/-- Number of cylindric partitions of profile `c`, size `n`, and maximum part at most `N`. -/
@[expose] noncomputable def gkBoundedCount (c : Fin r → ℕ) (N n : ℕ) : ℕ :=
  Fintype.card {Λ : CylindricPartition c // Λ.size = n ∧ Λ.maxPart ≤ N}

theorem gkBoundedCount_def (c : Fin r → ℕ) (N n : ℕ) :
    gkBoundedCount c N n = Fintype.card {Λ : CylindricPartition c // Λ.size = n ∧ Λ.maxPart ≤ N} :=
  rfl

/-- Number of cylindric partitions of profile `c`, maximum part `m`, and size `n`. -/
@[expose] noncomputable def gkCount (c : Fin r → ℕ) (m n : ℕ) : ℕ :=
  Fintype.card {Λ : CylindricPartition c // Λ.maxPart = m ∧ Λ.size = n}

theorem gkCount_def (c : Fin r → ℕ) (m n : ℕ) :
    gkCount c m n = Fintype.card {Λ : CylindricPartition c // Λ.maxPart = m ∧ Λ.size = n} := rfl

/-- Decomposition of `gkBoundedCount c N n` by exact maximum part `0 ≤ m ≤ N`. -/
theorem gkBoundedCount_eq_sum_gkCount (c : Fin r → ℕ) (N n : ℕ) :
    gkBoundedCount c N n = ∑ m ∈ Finset.range (N + 1), gkCount c m n := by
  rw [gkBoundedCount_def]
  let e : {Λ : CylindricPartition c // Λ.size = n ∧ Λ.maxPart ≤ N} ≃
      (m : Fin (N + 1)) × {Λ : CylindricPartition c // Λ.maxPart = m.val ∧ Λ.size = n} :=
    { toFun := fun Λ ↦ ⟨⟨Λ.val.maxPart, Nat.lt_succ_of_le Λ.property.2⟩, ⟨Λ.val, rfl, Λ.property.1⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.2, by
        have := p.1.isLt
        have := p.2.property.1
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hmax, _⟩⟩ ↦ by dsimp only at hmax ⊢; subst hmax; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ gkCount c m n) (N + 1)

/-- Step recurrence `gkBoundedCount c (N + 1) n = gkBoundedCount c N n + gkCount c (N + 1) n`. -/
theorem gkBoundedCount_succ (c : Fin r → ℕ) (N n : ℕ) :
    gkBoundedCount c (N + 1) n = gkBoundedCount c N n + gkCount c (N + 1) n := by
  rw [gkBoundedCount_eq_sum_gkCount, gkBoundedCount_eq_sum_gkCount, Finset.sum_range_succ]

/-- At maximum part `0`, `gkCount c 0 n` equals `1` if `n = 0` and `0` otherwise. -/
theorem gkCount_zero_maxPart (c : Fin r → ℕ) (n : ℕ) :
    gkCount c 0 n = if n = 0 then 1 else 0 := by
  rw [gkCount_def]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨empty c, maxPart_empty, size_empty⟩,
      fun ⟨Λ, hmax, _⟩ ↦ Subtype.ext (Λ.maxPart_eq_zero_iff.mp hmax)⟩
  · simp only [hn, ↓reduceIte]
    exact @Fintype.card_eq_zero _ _ ⟨fun ⟨Λ, hmax, hsize⟩ ↦
      hn (by rw [Λ.maxPart_eq_zero_iff.mp hmax, size_empty] at hsize; exact hsize.symm)⟩

/-- At maximum part bound `0`, `gkBoundedCount c 0 n` equals `1` if `n = 0` and `0` otherwise. -/
theorem gkBoundedCount_zero_maxPart (c : Fin r → ℕ) (n : ℕ) :
    gkBoundedCount c 0 n = if n = 0 then 1 else 0 := by
  rw [gkBoundedCount_eq_sum_gkCount, Finset.sum_range_one, gkCount_zero_maxPart]

/-- `gkCount c m n = 0` whenever the total size `n` is strictly smaller than `m`. -/
theorem gkCount_eq_zero_of_size_lt_maxPart (c : Fin r → ℕ) {m n : ℕ} (h : n < m) :
    gkCount c m n = 0 :=
  @Fintype.card_eq_zero _ _ ⟨fun ⟨Λ, hmax, hsize⟩ ↦ by have := Λ.maxPart_le_size; omega⟩

/-- `gkBoundedCount c N n` is at most the total number of cylindric partitions of size `n`. -/
theorem gkBoundedCount_le_card_size (c : Fin r → ℕ) (N n : ℕ) :
    gkBoundedCount c N n ≤ Fintype.card {Λ : CylindricPartition c // Λ.size = n} :=
  Fintype.card_le_of_injective (fun Λ ↦ ⟨Λ.val, Λ.property.1⟩)
    (fun a b h ↦ by cases a; cases b; simpa using h)

private theorem card_rotate_subtype (c : Fin r → ℕ) (P : ℕ → ℕ → Prop)
    [Fintype {Λ : CylindricPartition (fun i ↦ c (nextIdx i)) // P Λ.size Λ.maxPart}]
    [Fintype {Λ : CylindricPartition c // P Λ.size Λ.maxPart}] :
    Fintype.card {Λ : CylindricPartition (fun i ↦ c (nextIdx i)) // P Λ.size Λ.maxPart} =
      Fintype.card {Λ : CylindricPartition c // P Λ.size Λ.maxPart} :=
  Fintype.card_congr
    { toFun := fun Λ ↦ ⟨(rotateEquiv c).symm Λ.val, by
        have hs := size_rotateEquiv ((rotateEquiv c).symm Λ.val)
        have hm := maxPart_rotateEquiv ((rotateEquiv c).symm Λ.val)
        simp only [Equiv.apply_symm_apply] at hs hm; rw [← hs, ← hm]; exact Λ.property⟩
      invFun := fun Λ ↦ ⟨rotateEquiv c Λ.val, by simpa using Λ.property⟩
      left_inv := fun Λ ↦ Subtype.ext ((rotateEquiv c).apply_symm_apply Λ.val)
      right_inv := fun Λ ↦ Subtype.ext ((rotateEquiv c).symm_apply_apply Λ.val) }

/-- `gkBoundedCount c N n` is invariant under cyclic rotation of the profile `c`. -/
theorem gkBoundedCount_rotate (c : Fin r → ℕ) (N n : ℕ) :
    gkBoundedCount (fun i ↦ c (nextIdx i)) N n = gkBoundedCount c N n :=
  card_rotate_subtype c (fun s m ↦ s = n ∧ m ≤ N)

/-- `gkCount c m n` is invariant under cyclic rotation of the profile `c`. -/
theorem gkCount_rotate (c : Fin r → ℕ) (m n : ℕ) :
    gkCount (fun i ↦ c (nextIdx i)) m n = gkCount c m n :=
  card_rotate_subtype c (fun s mx ↦ mx = m ∧ s = n)

/-- Truncation stabilization: once `L ≥ n + ν_0`, finite-length cylindric partitions of shape
`(L^r) / ν / d`, maximum part at most `N`, and size `n` are in exact bijection with all
cylindric partitions of profile `c`, maximum part at most `N`, and size `n`. -/
theorem card_boundedCylindricPartition_size_eq (c : Fin r → ℕ) (N L n : ℕ)
    (hL : n + profileTail c ⟨0, NeZero.pos r⟩ ≤ L) :
    Fintype.card {Λ : BoundedCylindricPartition c N L // Λ.val.size = n} = gkBoundedCount c N n :=
  Fintype.card_congr
    { toFun := fun Λ ↦ ⟨Λ.val.val, Λ.property, Λ.val.property.1⟩
      invFun := fun Λ ↦ ⟨⟨Λ.val, Λ.property.2, fun i _ hj ↦
        Λ.val.part_eq_zero_of_size_le i (by have := profileTail_le_zero c i; omega)⟩, Λ.property.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- For every truncation length `L`, the number of bounded cylindric partitions of shape
`(L^r) / ν / d`, maximum part at most `N`, and size `n` is at most `gkBoundedCount c N n`. -/
theorem card_boundedCylindricPartition_size_le (c : Fin r → ℕ) (N L n : ℕ) :
    Fintype.card {Λ : BoundedCylindricPartition c N L // Λ.val.size = n} ≤ gkBoundedCount c N n :=
  Fintype.card_le_of_injective (fun Λ ↦ ⟨Λ.val.val, Λ.property, Λ.val.property.1⟩) (fun a b h ↦ by
    cases a with | mk a _ => cases a; cases b with | mk b _ => cases b; simpa using h)

/-- Expansion of `gkBoundedPoly` by total size `n ≤ r * N * L`. -/
theorem gkBoundedPoly_eq_sum_size {R : Type*} [CommSemiring R] (c : Fin r → ℕ) (N L : ℕ) (q : R) :
    gkBoundedPoly c N L q = ∑ n ∈ Finset.range (r * N * L + 1),
      (Fintype.card {Λ : BoundedCylindricPartition c N L // Λ.val.size = n} : R) * q ^ n := by
  classical
  rw [gkBoundedPoly_def, ← Finset.sum_fiberwise_of_maps_to (g := fun Λ ↦ Λ.val.size)
    (t := Finset.range (r * N * L + 1))
    (fun Λ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (size_le_of_bounded Λ)))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_congr rfl (fun _ hΛ ↦ by rw [(Finset.mem_filter.mp hΛ).2]),
    Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]

end SkewShape

/-! ### Analytic Generating Functions on the Unit Bidisk -/

section Analytic

variable {r : ℕ} [NeZero r]

/-- Analytic generating function `GK_{c, N}(q) = ∑_{n ≥ 0} gkBoundedCount c N n * q^n`. -/
@[expose] noncomputable def gkBounded (c : Fin r → ℕ) (N : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (gkBoundedCount c N n : ℂ) * q ^ n

theorem gkBounded_def (c : Fin r → ℕ) (N : ℕ) (q : ℂ) :
    gkBounded c N q = ∑' n : ℕ, (gkBoundedCount c N n : ℂ) * q ^ n := rfl

/-- Bivariate analytic generating function `GK_c(z, q) = ∑_{m, n ≥ 0} gkCount c m n * z^m * q^n`. -/
@[expose] noncomputable def gkBivariate (c : Fin r → ℕ) (z q : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, (gkCount c p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2

theorem gkBivariate_def (c : Fin r → ℕ) (z q : ℂ) :
    gkBivariate c z q = ∑' p : ℕ × ℕ, (gkCount c p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2 := rfl

private def partMult {c : Fin r → ℕ} (M : ℕ)
    (Λ : {Λ : CylindricPartition c // Λ.size ≤ M}) (p : Fin r × Fin M) : Fin (M + 1) :=
  ⟨((Finset.range M).filter (fun j ↦ Λ.val.part p.1 j = p.2.val + 1)).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

private theorem partMult_size_eq {c : Fin r → ℕ} (M : ℕ)
    (Λ : {Λ : CylindricPartition c // Λ.size ≤ M}) :
    Λ.val.size = ∑ p : Fin r × Fin M, (p.2.val + 1) * (partMult M Λ p).val := by
  rw [Λ.val.size_eq_sum (L :=
    M) (fun i _ hj ↦ Λ.val.part_eq_zero_of_size_le i (le_trans Λ.property hj)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Λ.val.part i) (t := Finset.range (M + 1))
    (fun j _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Λ.val.part_le_size i j) Λ.property))),
    Finset.sum_range_succ', Finset.sum_eq_zero (fun j hj ↦ (Finset.mem_filter.mp hj).2), add_zero]
  dsimp only [partMult]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k + 1) *
    ((Finset.range M).filter (fun j ↦ Λ.val.part i j = k + 1)).card)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_congr rfl (fun _ hj ↦ (Finset.mem_filter.mp hj).2),
      Finset.sum_const, smul_eq_mul, mul_comm]

private theorem card_ge_eq_sum_partMult {c : Fin r → ℕ} (M : ℕ)
    (Λ : {Λ : CylindricPartition c // Λ.size ≤ M}) (i : Fin r) {x : ℕ} (hx : 1 ≤ x) :
    ((Finset.range M).filter (fun j ↦ x ≤ Λ.val.part i j)).card =
      ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ x ≤ k.val + 1), (partMult M Λ (i, k)).val := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.range M).filter (fun k ↦ x ≤ k + 1)) (g := fun j ↦ Λ.val.part i j - 1) (fun j hj ↦
      by have := (Finset.mem_filter.mp hj).2; have := le_trans (Λ.val.part_le_size i j) Λ.property
         simp only [Finset.mem_filter, Finset.mem_range]; omega)]
  conv_rhs =>
    rw [Finset.sum_filter]; dsimp only [partMult]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      if x ≤ k + 1 then ((Finset.range M).filter (fun j ↦ Λ.val.part i j = k + 1)).card else 0),
      ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.card_eq_sum_ones]; congr 1; ext j
  have := (Finset.mem_filter.mp hk).2; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, _⟩, _⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, _⟩ ↦ ⟨⟨h1, by omega⟩, by omega⟩⟩

private theorem partMult_injective {c : Fin r → ℕ} (M : ℕ) :
    Function.Injective (partMult (c := c) M) := by
  intro Λ₁ Λ₂ h; apply Subtype.ext; ext i j
  by_cases hj : j < M
  · have hiff (x : ℕ) (hx : 1 ≤ x) : x ≤ Λ₁.val.part i j ↔ x ≤ Λ₂.val.part i j := by
      have hchar (Λ : {Λ : CylindricPartition c // Λ.size ≤ M}) :
          x ≤ Λ.val.part i j ↔
            j < ((Finset.range M).filter (fun j' ↦ x ≤ Λ.val.part i j')).card :=
        ⟨fun hxj ↦ by
          have hc := Finset.card_le_card (s := Finset.range (j + 1))
            (t := (Finset.range M).filter (fun j' ↦ x ≤ Λ.val.part i j')) fun j' hj' ↦ by
            have hj'le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hj'le hj),
              le_trans hxj (Λ.val.antitone i hj'le)⟩
          simp only [Finset.card_range] at hc; omega,
         fun hlt ↦ by
          by_contra hnot
          have hc := Finset.card_le_card (t := Finset.range j)
            (s := (Finset.range M).filter (fun j' ↦ x ≤ Λ.val.part i j')) fun j' hj' ↦ by
            rw [Finset.mem_range]; by_contra hge
            have := Λ.val.antitone i (Nat.le_of_not_lt hge)
            have := (Finset.mem_filter.mp hj').2; omega
          simp only [Finset.card_range] at hc; omega⟩
      rw [hchar Λ₁, hchar Λ₂, card_ge_eq_sum_partMult M Λ₁ i hx,
        card_ge_eq_sum_partMult M Λ₂ i hx, h]
    exact le_antisymm
      (if h1 : Λ₁.val.part i j = 0 then by omega else (hiff _ (Nat.pos_of_ne_zero h1)).mp le_rfl)
      (if h2 : Λ₂.val.part i j = 0 then by omega else (hiff _ (Nat.pos_of_ne_zero h2)).mpr le_rfl)
  · rw [Λ₁.val.part_eq_zero_of_size_le i (le_trans Λ₁.property (Nat.le_of_not_lt hj)),
      Λ₂.val.part_eq_zero_of_size_le i (le_trans Λ₂.property (Nat.le_of_not_lt hj))]

private theorem geom_sum_le_inv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    ∑ a ∈ Finset.range N, u ^ a ≤ 1 / (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1.ne
  rw [geom_sum_eq hu1.ne, show (u ^ N - 1) / (u - 1) = (1 - u ^ N) / (1 - u) by
    have := h1u.ne'; field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hu0 N]) h1u.le

/-- Summability of the total cylindric partition generating series `∑_n (# {Λ | |Λ| = n}) * t^n`
for all `0 ≤ t < 1`. -/
theorem summable_card_size_mul_pow (c : Fin r → ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ ↦ (Fintype.card {Λ : CylindricPartition c // Λ.size = n} : ℝ) * t ^ n) := by
  classical
  refine summable_of_sum_range_le (c := (Real.exp (1 / (1 - t) ^ 2)) ^ r)
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 n)) fun M ↦ ?_
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hstep1 : ∑ n ∈ Finset.range M,
      (Fintype.card {Λ : CylindricPartition c // Λ.size = n} : ℝ) * t ^ n ≤
      ∑ Λ : {Λ : CylindricPartition c // Λ.size ≤ M}, t ^ Λ.val.size := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1))
      (fun (Λ : {Λ : CylindricPartition c // Λ.size ≤ M}) _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le Λ.property))]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn ↦ ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht0 _))
    rw [Finset.sum_congr rfl (fun _ hΛ ↦ by rw [(Finset.mem_filter.mp hΛ).2]),
      Finset.sum_const, nsmul_eq_mul]; congr 1; norm_cast; rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun Λ ↦ ⟨⟨Λ.val, le_of_eq_of_le Λ.property (le_of_lt (Finset.mem_range.mp hn))⟩,
        Λ.property⟩
        invFun := fun Λ ↦ ⟨Λ.val.val, Λ.property⟩, left_inv := fun _ ↦ rfl, right_inv :=
          fun _ ↦ rfl }
  let g : (Fin r × Fin M → Fin (M + 1)) → ℝ :=
    fun m ↦ ∏ p : Fin r × Fin M, (t ^ (p.2.val + 1)) ^ (m p).val
  have hstep2 : ∑ Λ : {Λ : CylindricPartition c // Λ.size ≤ M}, t ^ Λ.val.size ≤ ∑ m, g m := by
    calc ∑ Λ : {Λ : CylindricPartition c // Λ.size ≤ M}, t ^ Λ.val.size
        = ∑ Λ : {Λ : CylindricPartition c // Λ.size ≤ M}, g (partMult M Λ) :=
          Finset.sum_congr rfl fun Λ _ ↦ by
            rw [partMult_size_eq M Λ]; simp only [g]; simp_rw [← pow_mul]
            rw [Finset.prod_pow_eq_pow_sum]
      _ = ∑ m ∈ Finset.univ.image (partMult (c := c) M), g m :=
          (Finset.sum_image (f := g) fun _ _ _ _ h ↦ partMult_injective M h).symm
      _ ≤ ∑ m, g m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg ht0 _) _)
  have hrow : ∏ k : Fin M, ∑ a : Fin (M + 1), (t ^ (k.val + 1)) ^ a.val ≤
      Real.exp (1 / (1 - t) ^ 2) := by
    calc ∏ k : Fin M, ∑ a : Fin (M + 1), (t ^ (k.val + 1)) ^ a.val
        ≤ ∏ k : Fin M, Real.exp (t ^ (k.val + 1) / (1 - t)) := by
          gcongr with k _; rw [Fin.sum_univ_eq_sum_range]; set u := t ^ (k.val + 1)
          have hu0 : 0 ≤ u := pow_nonneg ht0 _
          have hut : u ≤ t := by
            nlinarith [pow_succ t k.val, pow_le_one₀ ht0 ht1.le (n := k.val)]
          have hu1 : u < 1 := lt_of_le_of_lt hut ht1
          have h1u : 0 < 1 - u := sub_pos.mpr hu1
          calc ∑ a ∈ Finset.range (M + 1), u ^ a ≤ 1 / (1 - u) := geom_sum_le_inv hu0 hu1 (M + 1)
            _ = u / (1 - u) + 1 := by have := h1u.ne'; field_simp; ring
            _ ≤ u / (1 - t) + 1 := by gcongr
            _ ≤ Real.exp (u / (1 - t)) := Real.add_one_le_exp _
      _ = Real.exp (∑ k : Fin M, t ^ (k.val + 1) / (1 - t)) := by rw [Real.exp_sum]
      _ ≤ Real.exp (1 / (1 - t) ^ 2) := by
          apply Real.exp_le_exp.mpr
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ t ^ (k + 1)) M]
          have hsum : ∑ k ∈ Finset.range M, t ^ (k + 1) ≤ 1 / (1 - t) := by
            rw [show (∑ k ∈ Finset.range M, t ^ (k + 1)) = t * ∑ k ∈ Finset.range M, t ^ k by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← one_mul (_ / _)]
            exact mul_le_mul ht1.le (geom_sum_le_inv ht0 ht1 M)
              (Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht0 _) zero_le_one
          rw [show 1 / (1 - t) ^ 2 = (1 / (1 - t)) / (1 - t) by rw [div_div, sq]]
          exact div_le_div_of_nonneg_right hsum h1t.le
  have hstep3 : ∑ m, g m ≤ (Real.exp (1 / (1 - t) ^ 2)) ^ r := by
    dsimp only [g]
    rw [← Fintype.prod_sum
      (fun (p : Fin r × Fin M) (a : Fin (M + 1)) ↦ (t ^ (p.2.val + 1)) ^ a.val),
      Fintype.prod_prod_type]
    calc ∏ _i : Fin r, ∏ k : Fin M, ∑ a : Fin (M + 1), (t ^ (k.val + 1)) ^ a.val
        ≤ ∏ _i : Fin r, Real.exp (1 / (1 - t) ^ 2) := by gcongr
      _ = (Real.exp (1 / (1 - t) ^ 2)) ^ r := by simp
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Absolute summability of `gkBounded c N q` on `‖q‖ < 1`. -/
theorem summable_norm_gkBounded (c : Fin r → ℕ) (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(gkBoundedCount c N n : ℂ) * q ^ n‖) := by
  refine (summable_card_size_mul_pow c (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gkBoundedCount_le_card_size c N n))
    (pow_nonneg (norm_nonneg q) n)

/-- Summability of the power series defining `gkBounded c N q` on `‖q‖ < 1`. -/
theorem summable_gkBounded (c : Fin r → ℕ) (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (gkBoundedCount c N n : ℂ) * q ^ n) :=
  (summable_norm_gkBounded c N hq).of_norm

/-- Absolute summability of `gkBivariate c z q` for all `‖z‖ ≤ 1` and `‖q‖ < 1`. -/
theorem summable_norm_gkBivariate (c : Fin r → ℕ) {z q : ℂ} (hz : ‖z‖ ≤ 1) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖(gkCount c p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2‖) := by
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  have hvan : ∀ n m : ℕ, m ∉ Finset.range (n + 1) →
      ‖(gkCount c m n : ℂ) * z ^ m * q ^ n‖ = 0 := fun n m hm ↦ by
    have hlt : n < m := by simp only [Finset.mem_range, not_lt] at hm; omega
    simp [gkCount_eq_zero_of_size_lt_maxPart c hlt]
  refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) (hvan n),
     (summable_card_size_mul_pow c (norm_nonneg q) hq).of_nonneg_of_le
       (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (hvan n)]
  calc ∑ m ∈ Finset.range (n + 1), ‖(gkCount c m n : ℂ) * z ^ m * q ^ n‖
      = ∑ m ∈ Finset.range (n + 1), (gkCount c m n : ℝ) * ‖z‖ ^ m * ‖q‖ ^ n :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    _ ≤ ∑ m ∈ Finset.range (n + 1), (gkCount c m n : ℝ) * 1 * ‖q‖ ^ n :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (Nat.cast_nonneg _))
          (pow_nonneg (norm_nonneg q) n)
    _ = (gkBoundedCount c n n : ℝ) * ‖q‖ ^ n := by
        simp_rw [mul_one]; rw [← Finset.sum_mul, ← Nat.cast_sum, ← gkBoundedCount_eq_sum_gkCount]
    _ ≤ (Fintype.card {Λ : CylindricPartition c // Λ.size = n} : ℝ) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gkBoundedCount_le_card_size c n n))
          (pow_nonneg (norm_nonneg q) n)

/-- Summability of the double series defining `gkBivariate c z q` for `‖z‖ ≤ 1` and `‖q‖ < 1`. -/
theorem summable_gkBivariate (c : Fin r → ℕ) {z q : ℂ} (hz : ‖z‖ ≤ 1) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ (gkCount c p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2) :=
  (summable_norm_gkBivariate c hz hq).of_norm

/-- Partition-indexed summation formula for `gkBounded c N q`: for `‖q‖ < 1`, the family
`Λ ↦ q ^ |Λ|` over `{Λ : CylindricPartition c // Λ.maxPart ≤ N}` sums to `gkBounded c N q`. -/
theorem hasSum_gkBounded (c : Fin r → ℕ) (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun Λ : {Λ : CylindricPartition c // Λ.maxPart ≤ N} ↦ q ^ Λ.val.size)
      (gkBounded c N q) := by
  let e : (Σ n : ℕ, {Λ : CylindricPartition c // Λ.size = n ∧ Λ.maxPart ≤ N}) ≃
      {Λ : CylindricPartition c // Λ.maxPart ≤ N} :=
    { toFun := fun ⟨_, Λ, _, hN⟩ ↦ ⟨Λ, hN⟩, invFun := fun ⟨Λ, hN⟩ ↦ ⟨Λ.size, ⟨Λ, rfl, hN⟩⟩
      left_inv := fun ⟨_, _, rfl, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.hasSum_iff, gkBounded_def]
  refine HasSum.sigma_of_hasSum (summable_gkBounded c N hq).hasSum (fun n ↦ ?_)
    (Summable.of_norm ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun n ↦ (hasSum_fintype _).summable, (summable_norm_gkBounded c N hq).congr fun n ↦ ?_⟩))
  · have hsum : (∑ x : {Λ : CylindricPartition c // Λ.size = n ∧ Λ.maxPart ≤ N},
        q ^ (e ⟨n, x⟩).val.size) = (gkBoundedCount c N n : ℂ) * q ^ n := by
      rw [Finset.sum_congr rfl (fun x _ ↦ congrArg (q ^ ·) x.property.1), Finset.sum_const,
        Finset.card_univ, ← gkBoundedCount_def, nsmul_eq_mul]
    exact hsum ▸ hasSum_fintype fun x ↦ q ^ (e ⟨n, x⟩).val.size
  · rw [tsum_fintype, Finset.sum_congr rfl (fun x _ ↦ by
      change ‖q ^ x.val.size‖ = ‖q‖ ^ n; rw [x.property.1, norm_pow]),
      Finset.sum_const, Finset.card_univ, ← gkBoundedCount_def, nsmul_eq_mul, norm_mul,
      Complex.norm_natCast, norm_pow]

/-- Partition-indexed `tsum` identity
`(∑' Λ : {Λ // Λ.maxPart ≤ N}, q ^ Λ.1.size) = gkBounded c N q` for `‖q‖ < 1`. -/
theorem gkBounded_eq_tsum (c : Fin r → ℕ) (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' Λ : {Λ : CylindricPartition c // Λ.maxPart ≤ N}, q ^ Λ.val.size) = gkBounded c N q :=
  (hasSum_gkBounded c N hq).tsum_eq

/-- Partition-indexed summation formula for `gkBivariate c z q`: for `‖z‖ ≤ 1` and `‖q‖ < 1`, the
family `Λ ↦ z ^ Λ.maxPart * q ^ Λ.size` over `CylindricPartition c` sums to `gkBivariate c z q`. -/
theorem hasSum_gkBivariate (c : Fin r → ℕ) {z q : ℂ} (hz : ‖z‖ ≤ 1) (hq : ‖q‖ < 1) :
    HasSum (fun Λ : CylindricPartition c ↦ z ^ Λ.maxPart * q ^ Λ.size) (gkBivariate c z q) := by
  let e : (Σ p : ℕ × ℕ, {Λ : CylindricPartition c // Λ.maxPart = p.1 ∧ Λ.size = p.2}) ≃
      CylindricPartition c :=
    { toFun := fun ⟨_, Λ, _, _⟩ ↦ Λ, invFun := fun Λ ↦ ⟨(Λ.maxPart, Λ.size), ⟨Λ, rfl, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _, rfl, rfl⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← e.hasSum_iff, gkBivariate_def]
  refine HasSum.sigma_of_hasSum (summable_gkBivariate c hz hq).hasSum (fun p ↦ ?_)
    (Summable.of_norm ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun p ↦ (hasSum_fintype _).summable, (summable_norm_gkBivariate c hz hq).congr fun p ↦ ?_⟩))
  · have hsum : (∑ x : {Λ : CylindricPartition c // Λ.maxPart = p.1 ∧ Λ.size = p.2},
        z ^ (e ⟨p, x⟩).maxPart * q ^ (e ⟨p, x⟩).size) =
        (gkCount c p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2 := by
      rw [Finset.sum_congr rfl (fun x _ ↦ by
        change z ^ x.val.maxPart * q ^ x.val.size =
          z ^ p.1 * q ^ p.2; rw [x.property.1, x.property.2]),
        Finset.sum_const, Finset.card_univ, ← gkCount_def, nsmul_eq_mul, mul_assoc]
    exact hsum ▸ hasSum_fintype fun x ↦ z ^ (e ⟨p, x⟩).maxPart * q ^ (e ⟨p, x⟩).size
  · rw [tsum_fintype, Finset.sum_congr rfl (fun x _ ↦ by
      change ‖z ^ x.val.maxPart * q ^ x.val.size‖ = ‖z‖ ^ p.1 * ‖q‖ ^ p.2
      rw [x.property.1, x.property.2, norm_mul, norm_pow, norm_pow]),
      Finset.sum_const, Finset.card_univ, ← gkCount_def, nsmul_eq_mul, ← mul_assoc, norm_mul,
      norm_mul, Complex.norm_natCast, norm_pow, norm_pow]

/-- Partition-indexed `tsum` identity `(∑' Λ : CylindricPartition c, z ^ Λ.maxPart * q ^ Λ.size) =
gkBivariate c z q` for `‖z‖ ≤ 1` and `‖q‖ < 1`. -/
theorem gkBivariate_eq_tsum (c : Fin r → ℕ) {z q : ℂ} (hz : ‖z‖ ≤ 1) (hq : ‖q‖ < 1) :
    (∑' Λ : CylindricPartition c, z ^ Λ.maxPart * q ^ Λ.size) = gkBivariate c z q :=
  (hasSum_gkBivariate c hz hq).tsum_eq

/-- Summability of `N ↦ gkBounded c N q * z ^ N` on the open unit bidisk `‖z‖ < 1`, `‖q‖ < 1`. -/
theorem summable_gkBounded_mul_pow (c : Fin r → ℕ) {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ ↦ gkBounded c N q * z ^ N) := by
  let C : ℝ := ∑' n : ℕ, (Fintype.card {Λ : CylindricPartition c // Λ.size = n} : ℝ) * ‖q‖ ^ n
  refine Summable.of_norm (((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
    C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (le_trans (norm_tsum_le_tsum_norm (summable_norm_gkBounded c N hq))
      ((summable_norm_gkBounded c N hq).tsum_le_tsum (fun n ↦ by
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (gkBoundedCount_le_card_size c N n))
          (pow_nonneg (norm_nonneg q) n))
        (summable_card_size_mul_pow c (norm_nonneg q) hq)))
    (pow_nonneg (norm_nonneg z) N)

/-- `gkBounded c N q` is invariant under cyclic rotation of the profile `c`. -/
theorem gkBounded_rotate (c : Fin r → ℕ) (N : ℕ) (q : ℂ) :
    gkBounded (fun i ↦ c (nextIdx i)) N q = gkBounded c N q := by
  simp [gkBounded_def, gkBoundedCount_rotate]

/-- `gkBivariate c z q` is invariant under cyclic rotation of the profile `c`. -/
theorem gkBivariate_rotate (c : Fin r → ℕ) (z q : ℂ) :
    gkBivariate (fun i ↦ c (nextIdx i)) z q = gkBivariate c z q := by
  simp [gkBivariate_def, gkCount_rotate]

/-- Telescoping relation `GK_c(z, q) = (1 - z) ∑_{N ≥ 0} GK_{c, N}(q) z^N` on the unit bidisk
`‖z‖ < 1`, `‖q‖ < 1`. -/
theorem gkBivariate_eq_one_sub_mul_tsum (c : Fin r → ℕ) {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    gkBivariate c z q = (1 - z) * ∑' N : ℕ, gkBounded c N q * z ^ N := by
  have hS := summable_gkBounded_mul_pow c hz hq
  have hSz : Summable (fun N : ℕ ↦ gkBounded c N q * z ^ (N + 1)) :=
    (hS.mul_right z).congr fun N ↦ by rw [mul_assoc, ← pow_succ]
  have hSshift : Summable (fun N : ℕ ↦ gkBounded c (N + 1) q * z ^ (N + 1)) :=
    (summable_nat_add_iff 1).mpr hS
  have hrhs : (1 - z) * ∑' N : ℕ, gkBounded c N q * z ^ N =
      gkBounded c 0 q + ∑' N : ℕ, (gkBounded c (N + 1) q - gkBounded c N q) * z ^ (N + 1) := by
    rw [sub_mul, one_mul, ← hS.tsum_mul_left,
      show (∑' N : ℕ, z * (gkBounded c N q * z ^ N)) =
        ∑' N : ℕ, gkBounded c N q * z ^ (N + 1) from
        tsum_congr fun N ↦ by rw [mul_left_comm, ← pow_succ'],
      hS.tsum_eq_zero_add, pow_zero, mul_one, add_sub_assoc, ← hSshift.tsum_sub hSz]
    exact congrArg (gkBounded c 0 q + ·) (tsum_congr fun N ↦ (sub_mul _ _ _).symm)
  have hrow0 : (∑' n : ℕ, (gkCount c 0 n : ℂ) * z ^ 0 * q ^ n) = gkBounded c 0 q := by
    simp only [pow_zero, mul_one, gkBounded_def]
    exact tsum_congr fun n ↦ by rw [gkBoundedCount_zero_maxPart, gkCount_zero_maxPart]
  have hrowS (N : ℕ) : (∑' n : ℕ, (gkCount c (N + 1) n : ℂ) * z ^ (N + 1) * q ^ n) =
      (gkBounded c (N + 1) q - gkBounded c N q) * z ^ (N + 1) := by
    rw [gkBounded_def, gkBounded_def,
      ← (summable_gkBounded c (N + 1) hq).tsum_sub (summable_gkBounded c N hq), ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rw [← sub_mul, show (gkBoundedCount c (N + 1) n : ℂ) - (gkBoundedCount c N n : ℂ) =
      (gkCount c (N + 1) n : ℂ) by rw [gkBoundedCount_succ, Nat.cast_add, add_sub_cancel_left],
      mul_right_comm]
  have hprod := summable_gkBivariate c (le_of_lt hz) hq
  have hinner (m : ℕ) : Summable (fun n : ℕ ↦ (gkCount c m n : ℂ) * z ^ m * q ^ n) :=
    hprod.comp_injective (i := fun n ↦ (m, n)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hhas := hprod.hasSum.prod_fiberwise fun m ↦ (hinner m).hasSum
  rw [gkBivariate_def, ← hhas.tsum_eq, hhas.summable.tsum_eq_zero_add, hrhs, hrow0]
  exact congrArg (gkBounded c 0 q + ·) (tsum_congr hrowS)

/-- Convergence of the finite-length generating polynomials `gkBoundedPoly c N L q` to
`gkBounded c N q` as `L → ∞` for every `‖q‖ < 1`. -/
theorem tendsto_gkBoundedPoly (c : Fin r → ℕ) (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun L : ℕ ↦ gkBoundedPoly c N L q) Filter.atTop
      (nhds (gkBounded c N q)) := by
  let f : ℕ → ℕ → ℂ := fun L n ↦
    (Fintype.card {Λ : BoundedCylindricPartition c N L // Λ.val.size = n} : ℂ) * q ^ n
  have hpoly (L : ℕ) : gkBoundedPoly c N L q = ∑' n : ℕ, f L n := by
    rw [gkBoundedPoly_eq_sum_size]
    refine (tsum_eq_sum (s := Finset.range (r * N * L + 1)) fun n hn ↦ ?_).symm
    have hgt : r * N * L < n :=
      Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)
    have : IsEmpty {Λ : BoundedCylindricPartition c N L // Λ.val.size = n} :=
      ⟨fun ⟨Λ, hsize⟩ ↦ by have := size_le_of_bounded Λ; omega⟩
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
  simp_rw [hpoly]; rw [gkBounded_def]
  refine tendsto_tsum_of_dominated_convergence (summable_norm_gkBounded c N hq) (fun n ↦ ?_)
    (Filter.Eventually.of_forall fun L n ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n + profileTail c ⟨0, NeZero.pos r⟩)] with L hL
    simp only [f, card_boundedCylindricPartition_size_eq c N L n hL]
  · simp only [f, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_boundedCylindricPartition_size_le c N L n))
      (pow_nonneg (norm_nonneg q) n)

end Analytic

/-! ### Non-Vacuity Witnesses and Small Evaluations -/

section Examples

variable {r : ℕ} [NeZero r]

/-- For every profile `c` and bound `N`, the empty partition is the unique cylindric partition of
size `0` and maximum part at most `N`. -/
theorem gkBoundedCount_zero_size (c : Fin r → ℕ) (N : ℕ) : gkBoundedCount c N 0 = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨empty c, size_empty, by simp⟩,
    fun ⟨Λ, hsize, _⟩ ↦ Subtype.ext (Λ.size_eq_zero_iff.mp hsize)⟩

/-- For every profile `c`, there is a unique cylindric partition of maximum part `0` and size `0`.
-/
theorem gkCount_zero_zero (c : Fin r → ℕ) : gkCount c 0 0 = 1 := by
  rw [gkCount_zero_maxPart]; simp

/-- Concrete non-empty cylindric partition of rank `3` and profile `(1, 1, 1)` with rows
`(2, 1)`, `(1)`, `(1)`, total size `5`, and maximum part `2`. -/
@[expose] def sampleRankThree : CylindricPartition (![1, 1, 1] : Fin 3 → ℕ) where
  part i j := match i.val, j with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 2, 0 => 1 | _, _ => 0
  antitone i a b hab := by
    fin_cases i <;> rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all
  eventually_zero i := ⟨2, fun j hj ↦ by
    fin_cases i <;> rcases j with _ | _ | j <;> first | omega | rfl⟩
  profile_le i j := by fin_cases i <;> rcases j with _ | _ | j <;> simp [nextIdx]

/-- The sample rank-`3` cylindric partition `sampleRankThree` is non-empty. -/
theorem sampleRankThree_ne_empty : sampleRankThree ≠ empty (![1, 1, 1] : Fin 3 → ℕ) := fun h ↦ by
  have h0 : sampleRankThree.part 0 0 = (empty (![1, 1, 1] : Fin 3 → ℕ)).part 0 0 := by rw [h]
  simp [sampleRankThree] at h0

/-- The total size of `sampleRankThree` equals `5`. -/
theorem sampleRankThree_size : sampleRankThree.size = 5 := by
  rw [sampleRankThree.size_eq_sum (L := 2) (fun i j hj ↦ by
    fin_cases i <;> rcases j with _ | _ | j <;> first | omega | rfl)]; decide

/-- The maximum part of `sampleRankThree` equals `2`. -/
theorem sampleRankThree_maxPart : sampleRankThree.maxPart = 2 := by rw [maxPart_def]; decide

/-- For any strictly positive profile (`∀ i, 1 ≤ c i`), there are exactly `r` cylindric
partitions of size `1` and maximum part `1`. -/
theorem gkCount_one_one_of_pos (c : Fin r → ℕ) (hc : ∀ i : Fin r, 1 ≤ c i) :
    gkCount c 1 1 = r := by
  classical
  rw [gkCount_def]
  let single : Fin r → CylindricPartition c := fun i₀ ↦
    { part := fun i j ↦ if i = i₀ ∧ j = 0 then 1 else 0
      antitone := fun i a b hab ↦ by
        dsimp only; split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 ⟨h1.1, Nat.eq_zero_of_le_zero (h1.2 ▸ hab)⟩)
        · exact Nat.zero_le _
        · exact le_rfl
      eventually_zero := fun _ ↦ ⟨1, fun j hj ↦ by simp [show j ≠ 0 by omega]⟩
      profile_le := fun i j ↦ by
        have hpos : j + c (nextIdx i) ≠ 0 := by have := hc (nextIdx i); omega
        simp only [hpos, and_false, ↓reduceIte, Nat.zero_le] }
  let f : Fin r → {Λ : CylindricPartition c // Λ.maxPart = 1 ∧ Λ.size = 1} := fun i₀ ↦
    ⟨single i₀,
      le_antisymm ((maxPart_le_iff _ 1).mpr fun _ _ ↦ by simp only [single]; split_ifs <;> omega)
        (by simpa [single] using (single i₀).part_le_maxPart i₀ 0),
      by
        rw [(single i₀).size_eq_sum (L := 1) (fun _ j hj ↦ by simp [single, show j ≠ 0 by omega])]
        simp only [single, Finset.sum_range_one, and_true, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i₁ i₂ h ↦ ?_, fun ⟨Λ, hmax, hsize⟩ ↦ ?_⟩
    · by_contra hne
      have hp : (single i₁).part i₁ 0 = (single i₂).part i₁ 0 :=
        congrArg (fun x ↦ x.val.part i₁ 0) h
      simp [single, hne] at hp
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, Λ.part i₀ 0 = 1 := by
        by_contra hall; push Not at hall
        have : Λ.maxPart ≤ 0 := (maxPart_le_iff _ 0).mpr fun i j ↦ by
          have := Λ.antitone i (Nat.zero_le j); have := Λ.part_le_maxPart i 0; have := hall i; omega
        omega
      refine ⟨i₀, Subtype.ext ?_⟩
      have hsum : ∑ i : Fin r, Λ.part i 0 = 1 := by
        have h := Λ.size_eq_sum_size; rw [hsize] at h; simpa using h.symm
      have hother (i : Fin r) (hne : i ≠ i₀) : Λ.part i 0 = 0 := by
        have hadd : Λ.part i₀ 0 + Λ.part i 0 ≤ ∑ i' : Fin r, Λ.part i' 0 :=
          (Finset.sum_pair (f := fun i' : Fin r ↦ Λ.part i' 0) hne.symm).symm.trans_le
            (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        omega
      ext i j; simp only [f, single]
      by_cases hj0 : j = 0
      · subst hj0; by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [hi, hother i hi]
      · simp only [hj0, and_false, ↓reduceIte]
        exact (Λ.part_eq_zero_of_size_le i (by rw [hsize]; omega)).symm
  exact (Fintype.card_congr (Equiv.ofBijective f hbij)).symm.trans (Fintype.card_fin r)

/-- There are `3` cylindric partitions of profile `(1, 1, 1)` with maximum part `1` and size `1`. -/
theorem gkCount_rankThree_ones_one_one : gkCount (![1, 1, 1] : Fin 3 → ℕ) 1 1 = 3 :=
  gkCount_one_one_of_pos ![1, 1, 1] (fun i ↦ by fin_cases i <;> decide)

/-- There are `3` cylindric partitions of profile `(1, 1, 1)` with size `1` and maximum part at
most `1`. -/
theorem gkBoundedCount_rankThree_ones_one_one :
    gkBoundedCount (![1, 1, 1] : Fin 3 → ℕ) 1 1 = 3 := by
  rw [gkBoundedCount_succ, gkBoundedCount_zero_maxPart]; simp [gkCount_rankThree_ones_one_one]

end Examples

end CylindricPartition

end PaperLib
