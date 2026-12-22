module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Zero-Sum Subsequence Enumeration, Ordered Extremal Bounds, and Bialostocki's Conjecture

Fixed-length and non-uniform zero-sum subsequence enumeration for finite sequences `Fin n → M` over
additive commutative monoids and linearly ordered additive commutative groups, together with the
canonical `Prop` formulation and unconditional special cases of Bialostocki's Conjecture (1989).

## Main declarations

* `PaperLib.AddCommMonoid.zeroSumSubseqs`, `PaperLib.AddCommMonoid.zeroSumSubseqCount`,
  `PaperLib.AddCommMonoid.allZeroSumSubseqs`, `PaperLib.AddCommMonoid.allZeroSumSubseqCount`,
  `PaperLib.AddCommMonoid.maxZeroSumSubseqCount`,
  `PaperLib.AddCommMonoid.maxAllZeroSumSubseqCount`.
* `PaperLib.AddCommMonoid.isGreatest_maxZeroSumSubseqCount`,
  `PaperLib.AddCommMonoid.isGreatest_maxAllZeroSumSubseqCount`,
  `PaperLib.AddCommMonoid.zeroSumSubseqCount_le_maxZeroSumSubseqCount`,
  `PaperLib.AddCommMonoid.maxZeroSumSubseqCount_le_iff`,
  `PaperLib.AddCommMonoid.zeroSumSubseqs_comp_of_injective`,
  `PaperLib.AddCommMonoid.zeroSumSubseqCount_comp_of_injective`,
  `PaperLib.AddCommMonoid.maxZeroSumSubseqCount_int_eq_rat`,
  `PaperLib.AddCommMonoid.maxAllZeroSumSubseqCount_int_eq_rat`.
* `PaperLib.AddCommGroup.allZeroSumSubseqCount_le_choose_half`,
  `PaperLib.AddCommGroup.maxAllZeroSumSubseqCount_eq_choose_half`,
  `PaperLib.AddCommGroup.zeroSumSubseqCount_two_le`,
  `PaperLib.AddCommGroup.maxZeroSumSubseqCount_two`,
  `PaperLib.AddCommGroup.zeroSumSubseqCount_three_le`,
  `PaperLib.AddCommGroup.maxZeroSumSubseqCount_three`.
* `PaperLib.Int.BialostockiConjectureAt`, `PaperLib.Int.BialostockiConjecture`,
  `PaperLib.Int.bialostockiConjectureAt_of_lt`, `PaperLib.Int.bialostockiConjectureAt_one`,
  `PaperLib.Int.bialostockiConjectureAt_two`,
  `PaperLib.Int.bialostockiConjectureAt_two_mul_sub_one`,
  `PaperLib.Int.exists_seq_zeroSumSubseqCount_zmod_eq`,
  `PaperLib.Int.not_bialostockiConjectureAt_zero`.

## References

* Benjamin Móricz, Zoltán Lóránt Nagy, *Maximizing the number of rational-value sums or
  zero-sums*, arXiv:2411.04449 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

private lemma fin_threshold_partition (n k : ℕ) (hk : k ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ i.val < k)) = k ∧
      #(Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)) = n - k ∧
      Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.val < k))
        (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)) ∧
      Finset.univ.filter (fun i : Fin n ↦ i.val < k) ∪
        Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) = Finset.univ := by
  have hlt : #(Finset.univ.filter (fun i : Fin n ↦ i.val < k)) = k :=
    (Finset.card_bij (fun (i : Fin n) _ ↦ i.val)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
      (Finset.card_range k)
  have hd : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.val < k))
      (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    not_lt_of_ge (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  have hu : Finset.univ.filter (fun i : Fin n ↦ i.val < k) ∪
      Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) = Finset.univ := by
        ext i; simp [lt_or_ge i.val k]
  have hsum := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd, hlt, Finset.card_fin] at hsum
  exact ⟨hlt, by omega, hd, hu⟩

private lemma sum_inter_of_partition {M : Type*} [AddCommMonoid M] {n : ℕ}
    {X Y : Finset (Fin n)} (hd : Disjoint X Y) (hu : X ∪ Y = Finset.univ)
    (f : Fin n → M) (I : Finset (Fin n)) :
    ∑ i ∈ I, f i = ∑ i ∈ I ∩ X, f i + ∑ i ∈ I ∩ Y, f i := by
  have hsplit : (I ∩ X) ∪ (I ∩ Y) = I := by
    rw [← Finset.inter_union_distrib_left, hu, Finset.inter_univ]
  calc
    ∑ i ∈ I, f i = ∑ i ∈ (I ∩ X) ∪ (I ∩ Y), f i := by rw [hsplit]
    _ = ∑ i ∈ I ∩ X, f i + ∑ i ∈ I ∩ Y, f i :=
      Finset.sum_union (hd.mono inf_le_right inf_le_right)

/-! ### 1. Zero-Sum Subsequence Families, Counts, Extremal Maxima, and Invariance -/

namespace PaperLib.AddCommMonoid

section SeqDefs
variable {M : Type*} [AddCommMonoid M] {n : ℕ}

/-- The family $\mathcal{Z}_k(a)$ of `k`-element index subsets `I ⊆ Fin n` with
$\sum_{i \in I} a_i = 0$. -/
noncomputable def zeroSumSubseqs (a : Fin n → M) (k : ℕ) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun I ↦ ∑ i ∈ I, a i = 0)
    (Classical.decPred _) (Finset.univ.powersetCard k)

theorem zeroSumSubseqs_def (a : Fin n → M) (k : ℕ) :
    zeroSumSubseqs a k = @Finset.filter (Finset (Fin n)) (fun I ↦ ∑ i ∈ I, a i = 0)
      (Classical.decPred _) (Finset.univ.powersetCard k) := by rfl

@[simp, grind =] theorem mem_zeroSumSubseqs {a : Fin n → M} {k : ℕ} {I : Finset (Fin n)} :
    I ∈ zeroSumSubseqs a k ↔ #I = k ∧ ∑ i ∈ I, a i = 0 := by simp [zeroSumSubseqs_def]

theorem zeroSumSubseqs_eq_filter [DecidableEq M] (a : Fin n → M) (k : ℕ) :
    zeroSumSubseqs a k = (Finset.univ.powersetCard k).filter (fun I ↦ ∑ i ∈ I, a i = 0) := by
  ext I; simp [mem_zeroSumSubseqs]

/-- The number $z_k(a) = |\mathcal{Z}_k(a)|$ of `k`-element zero-sum subsequences of `a`. -/
noncomputable def zeroSumSubseqCount (a : Fin n → M) (k : ℕ) : ℕ := #(zeroSumSubseqs a k)

theorem zeroSumSubseqCount_def (a : Fin n → M) (k : ℕ) :
    zeroSumSubseqCount a k = #(zeroSumSubseqs a k) := by rfl

/-- The family $\mathcal{Z}(a)$ of all index subsets `I ⊆ Fin n` with $\sum_{i \in I} a_i = 0$. -/
noncomputable def allZeroSumSubseqs (a : Fin n → M) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun I ↦ ∑ i ∈ I, a i = 0)
    (Classical.decPred _) (Finset.univ : Finset (Fin n)).powerset

theorem allZeroSumSubseqs_def (a : Fin n → M) :
    allZeroSumSubseqs a = @Finset.filter (Finset (Fin n)) (fun I ↦ ∑ i ∈ I, a i = 0)
      (Classical.decPred _) (Finset.univ : Finset (Fin n)).powerset := by rfl

@[simp, grind =] theorem mem_allZeroSumSubseqs {a : Fin n → M} {I : Finset (Fin n)} :
    I ∈ allZeroSumSubseqs a ↔ ∑ i ∈ I, a i = 0 := by simp [allZeroSumSubseqs_def]

theorem allZeroSumSubseqs_eq_filter [DecidableEq M] (a : Fin n → M) :
    allZeroSumSubseqs a =
      (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ ∑ i ∈ I, a i = 0) := by
  ext I; simp [mem_allZeroSumSubseqs]

/-- The total number $z(a) = |\mathcal{Z}(a)|$ of zero-sum subsequences of `a`. -/
noncomputable def allZeroSumSubseqCount (a : Fin n → M) : ℕ := #(allZeroSumSubseqs a)

theorem allZeroSumSubseqCount_def (a : Fin n → M) :
    allZeroSumSubseqCount a = #(allZeroSumSubseqs a) := by rfl

/-- Trivial binomial upper bound $z_k(a) \le \binom{n}{k}$. -/
theorem zeroSumSubseqCount_le_choose (a : Fin n → M) (k : ℕ) :
    zeroSumSubseqCount a k ≤ n.choose k := by
  classical
  rw [zeroSumSubseqCount_def, zeroSumSubseqs_eq_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Trivial power-set upper bound $z(a) \le 2^n$. -/
theorem allZeroSumSubseqCount_le_two_pow (a : Fin n → M) : allZeroSumSubseqCount a ≤ 2 ^ n := by
  classical
  rw [allZeroSumSubseqCount_def, allZeroSumSubseqs_eq_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Layer decomposition $z(a) = \sum_{k=0}^n z_k(a)$ across subset cardinalities. -/
theorem allZeroSumSubseqCount_eq_sum (a : Fin n → M) :
    allZeroSumSubseqCount a = ∑ k ∈ Finset.range (n + 1), zeroSumSubseqCount a k := by
  have hbij : allZeroSumSubseqs a = (Finset.range (n + 1)).biUnion (zeroSumSubseqs a) := by
    ext I
    simp only [mem_allZeroSumSubseqs, Finset.mem_biUnion, Finset.mem_range, mem_zeroSumSubseqs]
    exact ⟨fun h ↦ ⟨#I, Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin n)), rfl, h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  rw [allZeroSumSubseqCount_def, hbij, Finset.card_biUnion]
  · rfl
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_zeroSumSubseqs.mp h₁).1.symm.trans (mem_zeroSumSubseqs.mp h₂).1)

@[simp] theorem zeroSumSubseqs_zero (a : Fin n → M) : zeroSumSubseqs a 0 = {∅} := by
  ext I; simp +contextual [Finset.card_eq_zero]

/-- For every sequence `a`, the unique `0`-term zero-sum subsequence is `∅`, so $z_0(a) = 1$. -/
@[simp] theorem zeroSumSubseqCount_zero (a : Fin n → M) : zeroSumSubseqCount a 0 = 1 := by
  simp [zeroSumSubseqCount_def]

theorem zeroSumSubseqs_one_of_ne_zero {a : Fin n → M} (ha : ∀ i, a i ≠ 0) :
    zeroSumSubseqs a 1 = ∅ := by
  ext I; simp only [mem_zeroSumSubseqs, Finset.notMem_empty, iff_false, not_and]
  intro hcard hsum; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ha i (by simpa using hsum)

/-- A sequence of nonzero elements has zero `1`-term zero-sum subsequences. -/
theorem zeroSumSubseqCount_one_of_ne_zero {a : Fin n → M} (ha : ∀ i, a i ≠ 0) :
    zeroSumSubseqCount a 1 = 0 := by
  rw [zeroSumSubseqCount_def, zeroSumSubseqs_one_of_ne_zero ha, Finset.card_empty]

theorem zeroSumSubseqs_eq_empty_of_lt (a : Fin n → M) {k : ℕ} (h : n < k) :
    zeroSumSubseqs a k = ∅ := by
  ext I; simp only [mem_zeroSumSubseqs, Finset.notMem_empty, iff_false, not_and]
  intro hcard; have hle : #I ≤ n := I.card_le_univ.trans_eq (Fintype.card_fin n); omega

/-- When `n < k`, no subset of `Fin n` has size `k`, so $z_k(a) = 0$. -/
theorem zeroSumSubseqCount_eq_zero_of_lt (a : Fin n → M) {k : ℕ} (h : n < k) :
    zeroSumSubseqCount a k = 0 := by
  rw [zeroSumSubseqCount_def, zeroSumSubseqs_eq_empty_of_lt a h, Finset.card_empty]

end SeqDefs

/-- The extremal maximum $z_{\max}(M; n, k)$ of `k`-element zero-sum subsequence counts over all
sequences `a : Fin n → M` of nonzero elements of `M`. -/
noncomputable def maxZeroSumSubseqCount (M : Type*) [AddCommMonoid M] (n k : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c}

theorem maxZeroSumSubseqCount_def (M : Type*) [AddCommMonoid M] (n k : ℕ) :
    maxZeroSumSubseqCount M n k =
      sSup {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c} := by rfl

/-- The extremal maximum $z_{\max}(M; n)$ of total zero-sum subsequence counts over all sequences
`a : Fin n → M` of nonzero elements of `M`. -/
noncomputable def maxAllZeroSumSubseqCount (M : Type*) [AddCommMonoid M] (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ allZeroSumSubseqCount a = c}

theorem maxAllZeroSumSubseqCount_def (M : Type*) [AddCommMonoid M] (n : ℕ) :
    maxAllZeroSumSubseqCount M n =
      sSup {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ allZeroSumSubseqCount a = c} := by rfl

section ExtremalMaxima
variable {M : Type*} [AddCommMonoid M] {n : ℕ}

private lemma bddAbove_zeroSumSubseqCount_set (n k : ℕ) :
    BddAbove {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c} :=
  ⟨n.choose k, by rintro _ ⟨a, _, rfl⟩; exact zeroSumSubseqCount_le_choose a k⟩

private lemma bddAbove_allZeroSumSubseqCount_set (n : ℕ) :
    BddAbove {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ allZeroSumSubseqCount a = c} :=
  ⟨2 ^ n, by rintro _ ⟨a, _, rfl⟩; exact allZeroSumSubseqCount_le_two_pow a⟩

/-- Every nonzero sequence `a : Fin n → M` satisfies $z_k(a) \le z_{\max}(M; n, k)$. -/
theorem zeroSumSubseqCount_le_maxZeroSumSubseqCount {a : Fin n → M} (ha : ∀ i, a i ≠ 0) (k : ℕ) :
    zeroSumSubseqCount a k ≤ maxZeroSumSubseqCount M n k :=
  le_csSup (bddAbove_zeroSumSubseqCount_set n k) ⟨a, ha, rfl⟩

/-- Every nonzero sequence `a : Fin n → M` satisfies $z(a) \le z_{\max}(M; n)$. -/
theorem allZeroSumSubseqCount_le_maxAllZeroSumSubseqCount {a : Fin n → M} (ha : ∀ i, a i ≠ 0) :
    allZeroSumSubseqCount a ≤ maxAllZeroSumSubseqCount M n :=
  le_csSup (bddAbove_allZeroSumSubseqCount_set n) ⟨a, ha, rfl⟩

/-- Over `[Nontrivial M]`, `maxZeroSumSubseqCount M n k` is attained as the greatest element. -/
theorem isGreatest_maxZeroSumSubseqCount [Nontrivial M] (n k : ℕ) :
    IsGreatest {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c}
      (maxZeroSumSubseqCount M n k) := by
  obtain ⟨g, hg⟩ := exists_ne (0 : M)
  have hne : {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c}.Nonempty :=
    ⟨zeroSumSubseqCount (fun _ : Fin n ↦ g) k, fun _ ↦ g, fun _ ↦ hg, rfl⟩
  have hbdd := bddAbove_zeroSumSubseqCount_set (M := M) n k
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hc ↦ le_csSup hbdd hc⟩

/-- Over `[Nontrivial M]`, `maxAllZeroSumSubseqCount M n` is attained as the greatest element. -/
theorem isGreatest_maxAllZeroSumSubseqCount [Nontrivial M] (n : ℕ) :
    IsGreatest {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ allZeroSumSubseqCount a = c}
      (maxAllZeroSumSubseqCount M n) := by
  obtain ⟨g, hg⟩ := exists_ne (0 : M)
  have hne : {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ allZeroSumSubseqCount a = c}.Nonempty :=
    ⟨allZeroSumSubseqCount (fun _ : Fin n ↦ g), fun _ ↦ g, fun _ ↦ hg, rfl⟩
  have hbdd := bddAbove_allZeroSumSubseqCount_set (M := M) n
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hc ↦ le_csSup hbdd hc⟩

/-- Upper-bound characterization of `maxZeroSumSubseqCount` over `[Nontrivial M]`. -/
theorem maxZeroSumSubseqCount_le_iff [Nontrivial M] {k B : ℕ} :
    maxZeroSumSubseqCount M n k ≤ B ↔
      ∀ a : Fin n → M, (∀ i, a i ≠ 0) → zeroSumSubseqCount a k ≤ B := by
  refine ⟨fun h a ha ↦ (zeroSumSubseqCount_le_maxZeroSumSubseqCount ha k).trans h, fun h ↦ ?_⟩
  obtain ⟨a, ha, heq⟩ := (isGreatest_maxZeroSumSubseqCount (M := M) n k).1
  exact heq ▸ h a ha

/-- Upper-bound characterization of `maxAllZeroSumSubseqCount` over `[Nontrivial M]`. -/
theorem maxAllZeroSumSubseqCount_le_iff [Nontrivial M] {B : ℕ} :
    maxAllZeroSumSubseqCount M n ≤ B ↔
      ∀ a : Fin n → M, (∀ i, a i ≠ 0) → allZeroSumSubseqCount a ≤ B := by
  refine ⟨fun h a ha ↦ (allZeroSumSubseqCount_le_maxAllZeroSumSubseqCount ha).trans h, fun h ↦ ?_⟩
  obtain ⟨a, ha, heq⟩ := (isGreatest_maxAllZeroSumSubseqCount (M := M) n).1
  exact heq ▸ h a ha

@[simp] theorem maxZeroSumSubseqCount_zero [Nontrivial M] (n : ℕ) :
    maxZeroSumSubseqCount M n 0 = 1 := by
  obtain ⟨a, _, heq⟩ := (isGreatest_maxZeroSumSubseqCount (M := M) n 0).1
  rw [← heq, zeroSumSubseqCount_zero]

@[simp] theorem maxZeroSumSubseqCount_one (n : ℕ) : maxZeroSumSubseqCount M n 1 = 0 := by
  rw [maxZeroSumSubseqCount_def]; apply Nat.eq_zero_of_le_zero
  by_cases hne : {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a 1 = c}.Nonempty
  · refine csSup_le hne ?_; rintro _ ⟨a, ha, rfl⟩; simp [zeroSumSubseqCount_one_of_ne_zero ha]
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

theorem maxZeroSumSubseqCount_eq_zero_of_lt {k : ℕ} (h : n < k) :
    maxZeroSumSubseqCount M n k = 0 := by
  rw [maxZeroSumSubseqCount_def]; apply Nat.eq_zero_of_le_zero
  by_cases hne : {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c}.Nonempty
  · refine csSup_le hne ?_; rintro _ ⟨a, _, rfl⟩; simp [zeroSumSubseqCount_eq_zero_of_lt a h]
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

end ExtremalMaxima

section Invariance
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {m n : ℕ}

/-- If `f : M →+ N` has trivial kernel on all `k`-element subset sums of `a`, then `f ∘ a` has the
same family of `k`-term zero-sum subsequences as `a`. -/
theorem zeroSumSubseqs_comp_of_map_sum_eq_zero {f : M →+ N} {a : Fin n → M} {k : ℕ}
    (hf : ∀ I : Finset (Fin n), #I = k → f (∑ i ∈ I, a i) = 0 → ∑ i ∈ I, a i = 0) :
    zeroSumSubseqs (f ∘ a) k = zeroSumSubseqs a k := by
  ext I; simp only [mem_zeroSumSubseqs, Function.comp_apply, ← map_sum]
  exact ⟨fun ⟨hc, h0⟩ ↦ ⟨hc, hf I hc h0⟩, fun ⟨hc, h0⟩ ↦ ⟨hc, by rw [h0, map_zero]⟩⟩

theorem zeroSumSubseqCount_comp_of_map_sum_eq_zero {f : M →+ N} {a : Fin n → M} {k : ℕ}
    (hf : ∀ I : Finset (Fin n), #I = k → f (∑ i ∈ I, a i) = 0 → ∑ i ∈ I, a i = 0) :
    zeroSumSubseqCount (f ∘ a) k = zeroSumSubseqCount a k := by
  rw [zeroSumSubseqCount_def, zeroSumSubseqCount_def, zeroSumSubseqs_comp_of_map_sum_eq_zero hf]

/-- Injective additive monoid homomorphisms preserve `zeroSumSubseqs` exactly. -/
theorem zeroSumSubseqs_comp_of_injective {f : M →+ N} (hf : Function.Injective f)
    (a : Fin n → M) (k : ℕ) : zeroSumSubseqs (f ∘ a) k = zeroSumSubseqs a k :=
  zeroSumSubseqs_comp_of_map_sum_eq_zero fun _ _ h0 ↦ (map_eq_zero_iff f hf).mp h0

/-- Injective additive monoid homomorphisms preserve `zeroSumSubseqCount` exactly. -/
theorem zeroSumSubseqCount_comp_of_injective {f : M →+ N} (hf : Function.Injective f)
    (a : Fin n → M) (k : ℕ) : zeroSumSubseqCount (f ∘ a) k = zeroSumSubseqCount a k := by
  rw [zeroSumSubseqCount_def, zeroSumSubseqCount_def, zeroSumSubseqs_comp_of_injective hf]

theorem allZeroSumSubseqs_comp_of_injective {f : M →+ N} (hf : Function.Injective f)
    (a : Fin n → M) : allZeroSumSubseqs (f ∘ a) = allZeroSumSubseqs a := by
  ext I; simp [Function.comp_apply, ← map_sum, map_eq_zero_iff f hf]

theorem allZeroSumSubseqCount_comp_of_injective {f : M →+ N} (hf : Function.Injective f)
    (a : Fin n → M) : allZeroSumSubseqCount (f ∘ a) = allZeroSumSubseqCount a := by
  rw [allZeroSumSubseqCount_def, allZeroSumSubseqCount_def, allZeroSumSubseqs_comp_of_injective hf]

/-- Monotonicity of `maxZeroSumSubseqCount` along injective additive monoid homomorphisms. -/
theorem maxZeroSumSubseqCount_le_of_injective {f : M →+ N} (hf : Function.Injective f) (n k : ℕ) :
    maxZeroSumSubseqCount M n k ≤ maxZeroSumSubseqCount N n k := by
  rw [maxZeroSumSubseqCount_def]
  by_cases hne : {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ zeroSumSubseqCount a k = c}.Nonempty
  · refine csSup_le hne ?_; rintro _ ⟨a, ha, rfl⟩
    rw [← zeroSumSubseqCount_comp_of_injective hf a k]
    exact zeroSumSubseqCount_le_maxZeroSumSubseqCount
      (fun i ↦ (map_ne_zero_iff f hf).mpr (ha i)) k
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

theorem maxAllZeroSumSubseqCount_le_of_injective {f : M →+ N} (hf : Function.Injective f) (n : ℕ) :
    maxAllZeroSumSubseqCount M n ≤ maxAllZeroSumSubseqCount N n := by
  rw [maxAllZeroSumSubseqCount_def]
  by_cases hne : {c : ℕ | ∃ a : Fin n → M, (∀ i, a i ≠ 0) ∧ allZeroSumSubseqCount a = c}.Nonempty
  · refine csSup_le hne ?_; rintro _ ⟨a, ha, rfl⟩
    rw [← allZeroSumSubseqCount_comp_of_injective hf a]
    exact allZeroSumSubseqCount_le_maxAllZeroSumSubseqCount
      (fun i ↦ (map_ne_zero_iff f hf).mpr (ha i))
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Additive equivalences preserve `maxZeroSumSubseqCount`. -/
theorem maxZeroSumSubseqCount_congr (e : M ≃+ N) (n k : ℕ) :
    maxZeroSumSubseqCount M n k = maxZeroSumSubseqCount N n k :=
  le_antisymm (maxZeroSumSubseqCount_le_of_injective (f := e.toAddMonoidHom) e.injective n k)
    (maxZeroSumSubseqCount_le_of_injective (f := e.symm.toAddMonoidHom) e.symm.injective n k)

theorem maxAllZeroSumSubseqCount_congr (e : M ≃+ N) (n : ℕ) :
    maxAllZeroSumSubseqCount M n = maxAllZeroSumSubseqCount N n :=
  le_antisymm (maxAllZeroSumSubseqCount_le_of_injective (f := e.toAddMonoidHom) e.injective n)
    (maxAllZeroSumSubseqCount_le_of_injective (f := e.symm.toAddMonoidHom) e.symm.injective n)

/-- Reindexing a sequence along `σ : Fin m ≃ Fin n` preserves `zeroSumSubseqCount`. -/
theorem zeroSumSubseqCount_comp_equiv (a : Fin n → M) (σ : Fin m ≃ Fin n) (k : ℕ) :
    zeroSumSubseqCount (a ∘ σ) k = zeroSumSubseqCount a k := by
  rw [zeroSumSubseqCount_def, zeroSumSubseqCount_def]
  refine Finset.card_bij (fun I _ ↦ I.map σ.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) ?_
  · intro I hI; obtain ⟨hc, hsum⟩ := mem_zeroSumSubseqs.mp hI
    exact mem_zeroSumSubseqs.mpr ⟨by simpa using hc, by simpa [Finset.sum_map] using hsum⟩
  · intro J hJ; obtain ⟨hc, hsum⟩ := mem_zeroSumSubseqs.mp hJ
    refine ⟨J.map σ.symm.toEmbedding, mem_zeroSumSubseqs.mpr
      ⟨by simpa using hc, by simpa [Finset.sum_map] using hsum⟩, by ext x; simp⟩

theorem allZeroSumSubseqCount_comp_equiv (a : Fin n → M) (σ : Fin m ≃ Fin n) :
    allZeroSumSubseqCount (a ∘ σ) = allZeroSumSubseqCount a := by
  rw [allZeroSumSubseqCount_def, allZeroSumSubseqCount_def]
  refine Finset.card_bij (fun I _ ↦ I.map σ.toEmbedding)
    (fun _ hI ↦ mem_allZeroSumSubseqs.mpr
      (by simpa [Finset.sum_map] using mem_allZeroSumSubseqs.mp hI))
    (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) fun J hJ ↦
      ⟨J.map σ.symm.toEmbedding, mem_allZeroSumSubseqs.mpr
        (by simpa [Finset.sum_map] using mem_allZeroSumSubseqs.mp hJ), by ext x; simp⟩

end Invariance

section ClearingDenominators

private lemma exists_int_seq_sum_eq_zero_iff {n : ℕ} (q : Fin n → ℚ) (hq : ∀ i, q i ≠ 0) :
    ∃ b : Fin n → ℤ, (∀ i, b i ≠ 0) ∧
      ∀ I : Finset (Fin n), ∑ i ∈ I, b i = 0 ↔ ∑ i ∈ I, q i = 0 := by
  let D : ℕ := ∏ j : Fin n, (q j).den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).den_pos).ne'
  let c : Fin n → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (q j).den
  let b : Fin n → ℤ := fun i ↦ (q i).num * (c i : ℤ)
  have hb_cast : ∀ i : Fin n, (b i : ℚ) = (D : ℚ) * q i := fun i ↦ by
    have hmul : (q i).den * c i = D :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ i)
    calc
      (b i : ℚ) = q i * ((q i).den : ℚ) * (c i : ℚ) := by simp [b, ← Rat.mul_den_eq_num]
      _ = q i * (((q i).den * c i : ℕ) : ℚ) := by push_cast; ring
      _ = (D : ℚ) * q i := by rw [hmul, mul_comm]
  refine ⟨b, fun i hbi ↦ mul_ne_zero hD_ne (hq i) ((hb_cast i).symm.trans (by exact_mod_cast hbi)),
    fun I ↦ ?_⟩
  have hsum_cast : ((∑ i ∈ I, b i : ℤ) : ℚ) = (D : ℚ) * ∑ i ∈ I, q i := by
    rw [Int.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hb_cast i
  rw [← Int.cast_eq_zero (α := ℚ), hsum_cast, mul_eq_zero]; exact or_iff_right hD_ne

/-- Clearing denominators shows $z_{\max}(\mathbb{Z}; n, k) = z_{\max}(\mathbb{Q}; n, k)$. -/
theorem maxZeroSumSubseqCount_int_eq_rat (n k : ℕ) :
    maxZeroSumSubseqCount ℤ n k = maxZeroSumSubseqCount ℚ n k := by
  refine le_antisymm
    (maxZeroSumSubseqCount_le_of_injective (f := Int.castAddHom ℚ) Int.cast_injective n k) ?_
  rw [maxZeroSumSubseqCount_le_iff]; intro q hq
  obtain ⟨b, hb, hiff⟩ := exists_int_seq_sum_eq_zero_iff q hq
  have hsub : zeroSumSubseqs q k = zeroSumSubseqs b k := by ext I; simp [hiff I]
  rw [zeroSumSubseqCount_def, hsub, ← zeroSumSubseqCount_def]
  exact zeroSumSubseqCount_le_maxZeroSumSubseqCount hb k

/-- Clearing denominators shows $z_{\max}(\mathbb{Z}; n) = z_{\max}(\mathbb{Q}; n)$. -/
theorem maxAllZeroSumSubseqCount_int_eq_rat (n : ℕ) :
    maxAllZeroSumSubseqCount ℤ n = maxAllZeroSumSubseqCount ℚ n := by
  refine le_antisymm
    (maxAllZeroSumSubseqCount_le_of_injective (f := Int.castAddHom ℚ) Int.cast_injective n) ?_
  rw [maxAllZeroSumSubseqCount_le_iff]; intro q hq
  obtain ⟨b, hb, hiff⟩ := exists_int_seq_sum_eq_zero_iff q hq
  have hsub : allZeroSumSubseqs q = allZeroSumSubseqs b := by ext I; simp [hiff I]
  rw [allZeroSumSubseqCount_def, hsub, ← allZeroSumSubseqCount_def]
  exact allZeroSumSubseqCount_le_maxAllZeroSumSubseqCount hb

end ClearingDenominators
end PaperLib.AddCommMonoid

/-! ### 2. Negation Invariance and Linearly Ordered Abelian Group Extremal Bounds -/

namespace PaperLib.AddCommGroup

section Negation
variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- Negating a sequence in an additive commutative group preserves `zeroSumSubseqs`. -/
@[simp] theorem zeroSumSubseqs_neg (a : Fin n → G) (k : ℕ) :
    AddCommMonoid.zeroSumSubseqs (-a) k = AddCommMonoid.zeroSumSubseqs a k := by
  ext I; simp [Finset.sum_neg_distrib]

/-- Negating a sequence in an additive commutative group preserves `zeroSumSubseqCount`. -/
@[simp] theorem zeroSumSubseqCount_neg (a : Fin n → G) (k : ℕ) :
    AddCommMonoid.zeroSumSubseqCount (-a) k = AddCommMonoid.zeroSumSubseqCount a k := by
  rw [AddCommMonoid.zeroSumSubseqCount_def, zeroSumSubseqs_neg,
    ← AddCommMonoid.zeroSumSubseqCount_def]

@[simp] theorem allZeroSumSubseqs_neg (a : Fin n → G) :
    AddCommMonoid.allZeroSumSubseqs (-a) = AddCommMonoid.allZeroSumSubseqs a := by
  ext I; simp [Finset.sum_neg_distrib]

@[simp] theorem allZeroSumSubseqCount_neg (a : Fin n → G) :
    AddCommMonoid.allZeroSumSubseqCount (-a) = AddCommMonoid.allZeroSumSubseqCount a := by
  rw [AddCommMonoid.allZeroSumSubseqCount_def, allZeroSumSubseqs_neg,
    ← AddCommMonoid.allZeroSumSubseqCount_def]
end Negation

section PosNegPartition
variable {G : Type*} [Zero G] [LinearOrder G]

private lemma pos_neg_partition {n : ℕ} {a : Fin n → G} (ha : ∀ i, a i ≠ 0) :
    Disjoint (Finset.univ.filter (fun i : Fin n ↦ 0 < a i))
        (Finset.univ.filter (fun i : Fin n ↦ a i < 0)) ∧
      Finset.univ.filter (fun i : Fin n ↦ 0 < a i) ∪
        Finset.univ.filter (fun i : Fin n ↦ a i < 0) = Finset.univ :=
  ⟨Finset.disjoint_left.mpr fun _ hp hn ↦
      lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hn).2,
    by ext i; simp [(lt_or_gt_of_ne (ha i)).symm]⟩
end PosNegPartition

section OrderedGroup
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma exists_pos_elem [Nontrivial G] : ∃ g : G, 0 < g := by
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · exact ⟨-x, neg_pos.mpr hneg⟩
  · exact (hx rfl).elim
  · exact ⟨x, hpos⟩

private lemma nsmul_eq_iff_of_pos {g : G} (hg : 0 < g) (r s : ℕ) : r • g = s • g ↔ r = s := by
  have hlt : ∀ {u v : ℕ}, u < v → u • g < v • g := fun {u v} huv ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt huv; rw [Nat.add_assoc, add_nsmul]
    exact lt_add_of_pos_right (u • g) (nsmul_pos hg (Nat.succ_ne_zero d))
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy r s with h | h | h
  · exact ((hlt h).ne heq).elim
  · exact h
  · exact ((hlt h).ne heq.symm).elim

/-- **Erdős-type Sperner bound**: in any linearly ordered additive commutative group `G`, every
nonzero sequence `a : Fin n → G` satisfies $z(a) \le \binom{n}{\lfloor n/2 \rfloor}$. -/
theorem allZeroSumSubseqCount_le_choose_half {n : ℕ} {a : Fin n → G} (ha : ∀ i, a i ≠ 0) :
    AddCommMonoid.allZeroSumSubseqCount a ≤ n.choose (n / 2) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < a i)
  let N : Finset (Fin n) := Finset.univ.filter (fun i ↦ a i < 0)
  obtain ⟨hdisj, hunion⟩ := pos_neg_partition ha
  have hmemN : ∀ i : Fin n, i ∈ N ↔ i ∉ P := fun i ↦
    ⟨fun hiN hiP ↦ Finset.disjoint_left.mp hdisj hiP hiN,
      fun hiP ↦ (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)).resolve_left hiP⟩
  let φ : Finset (Fin n) → Finset (Fin n) := fun I ↦ (I ∩ P) ∪ (N \ I)
  have hφ_inv : ∀ I : Finset (Fin n), φ (φ I) = I := fun I ↦ by
    ext i; by_cases hiP : i ∈ P
    · simp [φ, hiP, show i ∉ N from fun hiN ↦ (hmemN i).mp hiN hiP]
    · simp [φ, hiP, (hmemN i).mpr hiP]
  let w : Fin n → G := fun i ↦ if 0 < a i then a i else -a i
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i ↦ by
    dsimp only [w]; split_ifs with hpos
    · exact hpos
    · exact neg_pos.mpr ((lt_or_gt_of_ne (ha i)).resolve_right hpos)
  have hsum_φ : ∀ U : Finset (Fin n), ∑ i ∈ φ U, a i = ∑ i ∈ N, a i + ∑ i ∈ U, w i := fun U ↦ by
    have hd1 : Disjoint (U ∩ P) (N \ U) := hdisj.mono inf_le_right Finset.sdiff_subset
    have hd2 : Disjoint (N \ U) (U ∩ N) := disjoint_sdiff_self_left.mono_right inf_le_left
    have hN_split : (N \ U) ∪ (U ∩ N) = N := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hwP : ∑ i ∈ U ∩ P, w i = ∑ i ∈ U ∩ P, a i := Finset.sum_congr rfl fun i hi ↦ by
      simp [w, (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2]
    have hwN : ∑ i ∈ U ∩ N, w i = -∑ i ∈ U ∩ N, a i := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [w, not_lt.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2.le]
    have hN_sum : ∑ i ∈ N, a i = ∑ i ∈ N \ U, a i + ∑ i ∈ U ∩ N, a i := by
      rw [← Finset.sum_union hd2, hN_split]
    have hU_sum : ∑ i ∈ U, w i = ∑ i ∈ U ∩ P, a i - ∑ i ∈ U ∩ N, a i := by
      rw [sum_inter_of_partition hdisj hunion w U, hwP, hwN, sub_eq_add_neg]
    rw [Finset.sum_union hd1, hN_sum, hU_sum]; abel
  let 𝒜 : Finset (Finset (Fin n)) := (AddCommMonoid.allZeroSumSubseqs a).image φ
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) := by
    intro S hS T hT hne hST
    rcases Finset.mem_image.mp hS with ⟨I, hI, rfl⟩
    rcases Finset.mem_image.mp hT with ⟨J, hJ, rfl⟩
    obtain ⟨x, hxJ, hxI⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hST hne)
    have hpos_diff : 0 < ∑ i ∈ φ J \ φ I, w i :=
      Finset.sum_pos (fun i _ ↦ hw_pos i) ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩⟩
    have hsplit : ∑ i ∈ φ J, w i = ∑ i ∈ φ I, w i + ∑ i ∈ φ J \ φ I, w i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hST]
    have hlt_sum : ∑ i ∈ I, a i < ∑ i ∈ J, a i := by
      calc
        ∑ i ∈ I, a i = ∑ i ∈ φ (φ I), a i := by rw [hφ_inv]
        _ = ∑ i ∈ N, a i + ∑ i ∈ φ I, w i := hsum_φ (φ I)
        _ < ∑ i ∈ N, a i + (∑ i ∈ φ I, w i + ∑ i ∈ φ J \ φ I, w i) :=
          add_lt_add_of_le_of_lt le_rfl (lt_add_of_pos_right _ hpos_diff)
        _ = ∑ i ∈ N, a i + ∑ i ∈ φ J, w i := by rw [← hsplit]
        _ = ∑ i ∈ φ (φ J), a i := (hsum_φ (φ J)).symm
        _ = ∑ i ∈ J, a i := by rw [hφ_inv]
    rw [AddCommMonoid.mem_allZeroSumSubseqs.mp hI,
      AddCommMonoid.mem_allZeroSumSubseqs.mp hJ] at hlt_sum
    exact lt_irrefl 0 hlt_sum
  rw [AddCommMonoid.allZeroSumSubseqCount_def,
    ← Finset.card_image_of_injective _ (Function.Involutive.injective hφ_inv)]
  simpa using hanti.sperner

/-- Over any nontrivial linearly ordered additive commutative group `G`,
$z_{\max}(G; n) = \binom{n}{\lfloor n/2 \rfloor}$. -/
theorem maxAllZeroSumSubseqCount_eq_choose_half [Nontrivial G] (n : ℕ) :
    AddCommMonoid.maxAllZeroSumSubseqCount G n = n.choose (n / 2) := by
  refine le_antisymm
    (AddCommMonoid.maxAllZeroSumSubseqCount_le_iff.mpr fun _ ha ↦
      allZeroSumSubseqCount_le_choose_half ha) ?_
  obtain ⟨g, hg⟩ := exists_pos_elem (G := G)
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < n / 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ n / 2 ≤ i.val)
  obtain ⟨hA_card, _, hdAB, huAB⟩ := fin_threshold_partition n (n / 2) (Nat.div_le_self n 2)
  have hA : #A = n / 2 := hA_card
  let a : Fin n → G := fun i ↦ if i.val < n / 2 then g else -g
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by
    dsimp only [a]; split_ifs
    · exact hg.ne'
    · exact neg_ne_zero.mpr hg.ne'
  have hsum_iff : ∀ I : Finset (Fin n), ∑ i ∈ I, a i = 0 ↔ #(I ∩ A) = #(I ∩ B) := fun I ↦ by
    have hIA : ∑ i ∈ I ∩ A, a i = #(I ∩ A) • g := by
      rw [← Finset.sum_const]; exact Finset.sum_congr rfl fun i hi ↦ by
        simp [a, (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2]
    have hIB : ∑ i ∈ I ∩ B, a i = -(#(I ∩ B) • g) := by
      rw [← Finset.sum_const, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [a, not_lt.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2]
    rw [sum_inter_of_partition hdAB huAB a I, hIA, hIB, add_neg_eq_zero, nsmul_eq_iff_of_pos hg]
  let ψ : Finset (Fin n) → Finset (Fin n) := fun I ↦ (A \ I) ∪ (I ∩ B)
  have hψ_inv : ∀ I : Finset (Fin n), ψ (ψ I) = I := fun I ↦ by
    ext i; have hi := Finset.mem_union.mp (huAB.symm ▸ Finset.mem_univ i)
    have hnb : ¬ (i ∈ A ∧ i ∈ B) := fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdAB h1 h2
    simp only [ψ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hψ_card : ∀ I : Finset (Fin n), #(ψ I) = #A - #(I ∩ A) + #(I ∩ B) := fun I ↦ by
    rw [Finset.card_union_of_disjoint (hdAB.mono Finset.sdiff_subset inf_le_right),
      Finset.card_sdiff]
  have hbij : #(AddCommMonoid.allZeroSumSubseqs a) =
      #((Finset.univ : Finset (Fin n)).powersetCard (n / 2)) := by
    refine Finset.card_bij (fun I _ ↦ ψ I) ?_ (fun _ _ _ _ h ↦ by simpa [hψ_inv] using congrArg ψ h)
      ?_
    · intro I hI
      have heq := (hsum_iff I).mp (AddCommMonoid.mem_allZeroSumSubseqs.mp hI)
      have hle : #(I ∩ A) ≤ #A := Finset.card_le_card inf_le_right
      rw [Finset.mem_powersetCard, hψ_card]; exact ⟨Finset.subset_univ _, by omega⟩
    · intro J hJ
      have hJcard : #J = #A := (Finset.mem_powersetCard.mp hJ).2.trans hA.symm
      refine ⟨ψ J, AddCommMonoid.mem_allZeroSumSubseqs.mpr ?_, hψ_inv J⟩
      rw [hsum_iff]; have hcardJ := hψ_card (ψ J); rw [hψ_inv J, hJcard] at hcardJ
      have hle : #(ψ J ∩ A) ≤ #A := Finset.card_le_card inf_le_right; omega
  have hcount : AddCommMonoid.allZeroSumSubseqCount a = n.choose (n / 2) := by
    rw [AddCommMonoid.allZeroSumSubseqCount_def, hbij, Finset.card_powersetCard, Finset.card_fin]
  exact hcount ▸ AddCommMonoid.allZeroSumSubseqCount_le_maxAllZeroSumSubseqCount ha

/-- **Ordered `2`-term zero-sum bound**: in any linearly ordered additive commutative group `G`,
every nonzero sequence `a : Fin n → G` satisfies $z_2(a) \le \lfloor n^2 / 4 \rfloor$. -/
theorem zeroSumSubseqCount_two_le {n : ℕ} {a : Fin n → G} (ha : ∀ i, a i ≠ 0) :
    AddCommMonoid.zeroSumSubseqCount a 2 ≤ n ^ 2 / 4 := by
  let P : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < a i)
  let N : Finset (Fin n) := Finset.univ.filter (fun i ↦ a i < 0)
  obtain ⟨hdisj, hunion⟩ := pos_neg_partition ha
  have hpq : #P + #N = n := by
    have h := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at h
  have hsub : AddCommMonoid.zeroSumSubseqs a 2 ⊆ (P ×ˢ N).image (fun x ↦ {x.1, x.2}) := by
    intro I hI; obtain ⟨hcard, hsum⟩ := AddCommMonoid.mem_zeroSumSubseqs.mp hI
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard; rw [Finset.sum_pair huv] at hsum
    rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ u) with huP | huN <;>
      rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ v) with hvP | hvN
    · exact ((add_pos (Finset.mem_filter.mp huP).2 (Finset.mem_filter.mp hvP).2).ne' hsum).elim
    · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huP, hvN⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hvP, huN⟩, Finset.pair_comm v u⟩
    · exact ((add_neg (Finset.mem_filter.mp huN).2 (Finset.mem_filter.mp hvN).2).ne hsum).elim
  have hle_prod : AddCommMonoid.zeroSumSubseqCount a 2 ≤ #P * #N := by
    rw [AddCommMonoid.zeroSumSubseqCount_def]
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_product]))
  have hmul : #P * #N * 4 ≤ n ^ 2 := by zify at hpq ⊢; nlinarith [sq_nonneg ((#P : ℤ) - #N)]
  exact hle_prod.trans ((Nat.le_div_iff_mul_le zero_lt_four).mpr hmul)

/-- Over any nontrivial linearly ordered additive commutative group `G`,
$z_{\max}(G; n, 2) = \lfloor n^2 / 4 \rfloor$. -/
theorem maxZeroSumSubseqCount_two [Nontrivial G] (n : ℕ) :
    AddCommMonoid.maxZeroSumSubseqCount G n 2 = n ^ 2 / 4 := by
  refine le_antisymm
    (AddCommMonoid.maxZeroSumSubseqCount_le_iff.mpr fun _ ha ↦ zeroSumSubseqCount_two_le ha) ?_
  obtain ⟨g, hg⟩ := exists_pos_elem (G := G)
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < n / 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ n / 2 ≤ i.val)
  obtain ⟨hA_card, hB_card, hdAB, _⟩ := fin_threshold_partition n (n / 2) (Nat.div_le_self n 2)
  let a : Fin n → G := fun i ↦ if i.val < n / 2 then g else -g
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by
    dsimp only [a]; split_ifs
    · exact hg.ne'
    · exact neg_ne_zero.mpr hg.ne'
  let emb : Fin n × Fin n → Finset (Fin n) := fun x ↦ {x.1, x.2}
  have himg : (A ×ˢ B).image emb ⊆ AddCommMonoid.zeroSumSubseqs a 2 := by
    intro I hI; rcases Finset.mem_image.mp hI with ⟨⟨i, j⟩, hij, rfl⟩
    obtain ⟨hiA, hjB⟩ := Finset.mem_product.mp hij
    have hij_ne : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdAB hiA (heq ▸ hjB)
    exact AddCommMonoid.mem_zeroSumSubseqs.mpr ⟨Finset.card_pair hij_ne,
      by simp [emb, Finset.sum_pair hij_ne, a, (Finset.mem_filter.mp hiA).2,
        not_lt.mpr (Finset.mem_filter.mp hjB).2]⟩
  have hinj : Set.InjOn emb ((A ×ˢ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    dsimp only [emb] at heq; dsimp only at hi₁ hj₁ hi₂ hj₂
    have hmem₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
    have hmem₂ : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    have hi_eq : i₁ = i₂ := (Finset.mem_insert.mp hmem₁).resolve_right fun h ↦
      Finset.disjoint_left.mp hdAB hi₁ (Finset.mem_singleton.mp h ▸ hj₂)
    have hj_eq : j₁ = j₂ := Finset.mem_singleton.mp <|
      (Finset.mem_insert.mp hmem₂).resolve_left fun h ↦
        Finset.disjoint_left.mp hdAB hi₂ (h ▸ hj₁)
    exact Prod.ext hi_eq hj_eq
  have hprod_eq : (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 = m by omega, show 2 * m - m = m by omega,
        show (2 * m) ^ 2 = 4 * (m * m) by ring]
      exact (Nat.mul_div_right (m * m) zero_lt_four).symm
    · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega,
        show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]
      generalize m * (m + 1) = k; omega
  have hA : #A = n / 2 := hA_card; have hB : #B = n - n / 2 := hB_card
  have hlow : n ^ 2 / 4 ≤ AddCommMonoid.zeroSumSubseqCount a 2 := by
    calc
      n ^ 2 / 4 = #(A ×ˢ B) := by rw [Finset.card_product, hA, hB, hprod_eq]
      _ = #((A ×ˢ B).image emb) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ AddCommMonoid.zeroSumSubseqCount a 2 := Finset.card_le_card himg
  exact hlow.trans (AddCommMonoid.zeroSumSubseqCount_le_maxZeroSumSubseqCount ha 2)

private lemma cubic_choose_le (n p : ℕ) (hp : p ≤ n) :
    p.choose 2 * (n - p) ≤ (n / 3) * (n - n / 3).choose 2 := by
  let h : ℕ → ℕ := fun x ↦ x * (x - 1) * (n - x)
  have h_eq : ∀ x : ℕ, 2 * (x.choose 2 * (n - x)) = h x := fun x ↦ by
    have hc : 2 * x.choose 2 = x * (x - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]
    calc
      2 * (x.choose 2 * (n - x)) = (2 * x.choose 2) * (n - x) := by ring
      _ = x * (x - 1) * (n - x) := by rw [hc]
  have hup : ∀ x : ℕ, x < n - n / 3 → h x ≤ h (x + 1) := by
    intro x hx; cases x with
    | zero => simp [h]
    | succ m =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m + 2 ≤ n)
      have hmd : m ≤ 2 * d := by omega
      simp only [h, Nat.add_sub_cancel, show n - (m + 1) = d + 1 by omega,
        show n - (m + 1 + 1) = d by omega]; nlinarith
  have hdown : ∀ x : ℕ, n - n / 3 ≤ x → x < n → h (x + 1) ≤ h x := by
    intro x hx₁ hx₂; cases x with
    | zero => omega
    | succ m =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hx₂)
      have hdm : 2 * d ≤ m := by omega
      simp only [h, Nat.add_sub_cancel, show n - (m + 1) = d + 1 by omega,
        show n - (m + 1 + 1) = d by omega]; nlinarith
  have hpeak : h p ≤ h (n - n / 3) := by
    by_cases hle : p ≤ n - n / 3
    · have hstep : ∀ k : ℕ, p + k ≤ n - n / 3 → h p ≤ h (p + k) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; rw [← Nat.add_assoc]; exact (ih (by omega)).trans (hup (p + k) (by omega))
      simpa [show p + (n - n / 3 - p) = n - n / 3 by omega] using hstep (n - n / 3 - p) (by omega)
    · have hstep : ∀ k : ℕ, n - n / 3 + k ≤ n → h (n - n / 3 + k) ≤ h (n - n / 3) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; rw [← Nat.add_assoc]
          exact (hdown (n - n / 3 + k) (by omega) (by omega)).trans (ih (by omega))
      simpa [show n - n / 3 + (p - (n - n / 3)) = p by omega] using
        hstep (p - (n - n / 3)) (by omega)
  have hsub : n - (n - n / 3) = n / 3 := by omega
  have h_rhs : 2 * ((n / 3) * (n - n / 3).choose 2) = h (n - n / 3) := by
    calc
      2 * ((n / 3) * (n - n / 3).choose 2) = 2 * ((n - n / 3).choose 2 * (n - (n - n / 3))) := by
        rw [hsub, mul_comm (n / 3)]
      _ = h (n - n / 3) := h_eq (n - n / 3)
  have hmul_le : 2 * (p.choose 2 * (n - p)) ≤ 2 * ((n / 3) * (n - n / 3).choose 2) := by
    rw [h_eq p, h_rhs]; exact hpeak
  omega

private lemma zeroSumSubseqCount_three_le_of_card_neg_le {n : ℕ} {a : Fin n → G}
    (ha : ∀ i, a i ≠ 0)
    (hq_le : #(Finset.univ.filter (fun i : Fin n ↦ a i < 0)) ≤
      #(Finset.univ.filter (fun i : Fin n ↦ 0 < a i))) :
    AddCommMonoid.zeroSumSubseqCount a 3 ≤ (n / 3) * (n - n / 3).choose 2 := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < a i)
  let N : Finset (Fin n) := Finset.univ.filter (fun i ↦ a i < 0)
  obtain ⟨hdisj, hunion⟩ := pos_neg_partition ha
  have hpq : #P + #N = n := by
    have h := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at h
  let 𝒵 : Finset (Finset (Fin n)) := AddCommMonoid.zeroSumSubseqs a 3
  have hcomm : ∑ I ∈ 𝒵, #((P ×ˢ N).filter (fun p ↦ p.1 ∈ I ∧ p.2 ∈ I)) =
      ∑ p ∈ P ×ˢ N, #(𝒵.filter (fun I ↦ p.1 ∈ I ∧ p.2 ∈ I)) := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hfib_left : ∀ I ∈ 𝒵, #((P ×ˢ N).filter (fun p ↦ p.1 ∈ I ∧ p.2 ∈ I)) = 2 := by
    intro I hI; obtain ⟨hIcard, hIsum⟩ := AddCommMonoid.mem_zeroSumSubseqs.mp hI
    have hf_eq : (P ×ˢ N).filter (fun p ↦ p.1 ∈ I ∧ p.2 ∈ I) = (I ∩ P) ×ˢ (I ∩ N) := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]; tauto
    rw [hf_eq, Finset.card_product]
    have hI_union : (I ∩ P) ∪ (I ∩ N) = I := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
    have hcard_sum : #(I ∩ P) + #(I ∩ N) = 3 := by
      rw [← Finset.card_union_of_disjoint (hdisj.mono inf_le_right inf_le_right), hI_union, hIcard]
    have hIP_pos : 1 ≤ #(I ∩ P) := by
      by_contra! h0
      rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0), Finset.empty_union] at hI_union
      refine (Finset.sum_neg (fun x hx ↦ ?_) (Finset.card_pos.mp (by omega))).ne hIsum
      rw [← hI_union] at hx; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    have hIN_pos : 1 ≤ #(I ∩ N) := by
      by_contra! h0
      rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0), Finset.union_empty] at hI_union
      refine (Finset.sum_pos (fun x hx ↦ ?_) (Finset.card_pos.mp (by omega))).ne' hIsum
      rw [← hI_union] at hx; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    rcases (by omega : #(I ∩ P) = 1 ∨ #(I ∩ P) = 2) with h1 | h2
    · rw [h1, show #(I ∩ N) = 2 by omega]
    · rw [h2, show #(I ∩ N) = 1 by omega]
  have hfib_right : ∀ p ∈ P ×ˢ N, #(𝒵.filter (fun I ↦ p.1 ∈ I ∧ p.2 ∈ I)) ≤ #P - 1 := by
    rintro ⟨i, j⟩ hp; obtain ⟨hiP, hjN⟩ := Finset.mem_product.mp hp
    have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisj hiP (heq ▸ hjN)
    let T : Finset (Fin n) := Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ a k = -(a i + a j))
    have hsub : 𝒵.filter (fun I ↦ i ∈ I ∧ j ∈ I) ⊆ T.image (fun k ↦ insert k {i, j}) := by
      intro I hI; obtain ⟨hI𝒵, hiI, hjI⟩ := Finset.mem_filter.mp hI
      obtain ⟨hIcard, hIsum⟩ := AddCommMonoid.mem_zeroSumSubseqs.mp hI𝒵
      have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ I := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hiI
        · exact Finset.mem_singleton.mp hx' ▸ hjI
      obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hpair_sub, hIcard, Finset.card_pair hij])
      have hk_not : k ∉ ({i, j} : Finset (Fin n)) :=
        (Finset.mem_sdiff.mp (hk_eq ▸ Finset.mem_singleton_self k)).2
      have hI_eq : insert k ({i, j} : Finset (Fin n)) = I := by
        calc
          insert k ({i, j} : Finset (Fin n)) = (I \ {i, j}) ∪ {i, j} := by rw [hk_eq]; rfl
          _ = I := Finset.sdiff_union_of_subset hpair_sub
      rw [← hI_eq, Finset.sum_insert hk_not, Finset.sum_pair hij] at hIsum
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, fun h ↦ hk_not (by simp [h]), fun h ↦ hk_not (by simp [h]),
          eq_neg_of_add_eq_zero_left hIsum⟩, hI_eq⟩
    have hT_le : #T ≤ #P - 1 := by
      rcases lt_trichotomy (-(a i + a j)) 0 with hneg | hzero | hpos
      · refine (Finset.card_le_card (t := N.erase j) fun k hk ↦ ?_).trans
          ((Finset.card_erase_of_mem hjN).le.trans (Nat.sub_le_sub_right hq_le 1))
        obtain ⟨_, _, hkj, hak⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak ▸ hneg⟩⟩
      · have hT_emp : T = ∅ := by
          ext k; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]; exact fun _ _ hak ↦ ha k (hak.trans hzero)
        simp [hT_emp]
      · refine (Finset.card_le_card (t := P.erase i) fun k hk ↦ ?_).trans
          (Finset.card_erase_of_mem hiP).le
        obtain ⟨_, hki, _, hak⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak ▸ hpos⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hT_le)
  have htwo_le : 2 * #𝒵 ≤ #P * #N * (#P - 1) := by
    have hlhs : ∑ I ∈ 𝒵, #((P ×ˢ N).filter (fun p ↦ p.1 ∈ I ∧ p.2 ∈ I)) = 2 * #𝒵 := by
      rw [Finset.sum_congr rfl hfib_left, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hlhs, hcomm]; exact (Finset.sum_le_sum hfib_right).trans (by simp [Finset.card_product])
  have htwo_choose : 2 * ((#P).choose 2 * (n - #P)) = #P * #N * (#P - 1) := by
    have hc : 2 * (#P).choose 2 = #P * (#P - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self #P).two_dvd]
    rw [show n - #P = #N by omega]
    calc
      2 * ((#P).choose 2 * #N) = (2 * (#P).choose 2) * #N := by ring
      _ = #P * #N * (#P - 1) := by rw [hc]; ring
  have h2 : 2 * AddCommMonoid.zeroSumSubseqCount a 3 ≤ 2 * ((#P).choose 2 * (n - #P)) := by
    rw [AddCommMonoid.zeroSumSubseqCount_def, htwo_choose]; exact htwo_le
  exact (by omega : AddCommMonoid.zeroSumSubseqCount a 3 ≤ (#P).choose 2 * (n - #P)).trans
    (cubic_choose_le n #P (by omega))

/-- **Ordered `3`-term zero-sum bound**: in any linearly ordered additive commutative group `G`,
every nonzero sequence `a : Fin n → G` satisfies
$z_3(a) \le \lfloor n/3 \rfloor \binom{n - \lfloor n/3 \rfloor}{2}$. -/
theorem zeroSumSubseqCount_three_le {n : ℕ} {a : Fin n → G} (ha : ∀ i, a i ≠ 0) :
    AddCommMonoid.zeroSumSubseqCount a 3 ≤ (n / 3) * (n - n / 3).choose 2 := by
  by_cases hle : #(Finset.univ.filter (fun i : Fin n ↦ a i < 0)) ≤
      #(Finset.univ.filter (fun i : Fin n ↦ 0 < a i))
  · exact zeroSumSubseqCount_three_le_of_card_neg_le ha hle
  · rw [← zeroSumSubseqCount_neg a 3]
    refine zeroSumSubseqCount_three_le_of_card_neg_le (fun i ↦ neg_ne_zero.mpr (ha i)) ?_
    have hneg_eq : Finset.univ.filter (fun i : Fin n ↦ (-a) i < 0) =
        Finset.univ.filter (fun i : Fin n ↦ 0 < a i) := by ext i; simp
    have hpos_eq : Finset.univ.filter (fun i : Fin n ↦ 0 < (-a) i) =
        Finset.univ.filter (fun i : Fin n ↦ a i < 0) := by ext i; simp
    rw [hneg_eq, hpos_eq]; omega

/-- Over any nontrivial linearly ordered additive commutative group `G`,
$z_{\max}(G; n, 3) = \lfloor n/3 \rfloor \binom{n - \lfloor n/3 \rfloor}{2}$. -/
theorem maxZeroSumSubseqCount_three [Nontrivial G] (n : ℕ) :
    AddCommMonoid.maxZeroSumSubseqCount G n 3 = (n / 3) * (n - n / 3).choose 2 := by
  refine le_antisymm
    (AddCommMonoid.maxZeroSumSubseqCount_le_iff.mpr fun _ ha ↦ zeroSumSubseqCount_three_le ha) ?_
  obtain ⟨g, hg⟩ := exists_pos_elem (G := G)
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < n / 3)
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ n / 3 ≤ i.val)
  obtain ⟨hB_card, hA_card, hdBA, _⟩ := fin_threshold_partition n (n / 3) (Nat.div_le_self n 3)
  let a : Fin n → G := fun i ↦ if i.val < n / 3 then -(g + g) else g
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by
    dsimp only [a]; split_ifs
    · exact neg_ne_zero.mpr (add_pos hg hg).ne'
    · exact hg.ne'
  let emb : Fin n × Finset (Fin n) → Finset (Fin n) := fun x ↦ insert x.1 x.2
  have himg : (B ×ˢ A.powersetCard 2).image emb ⊆ AddCommMonoid.zeroSumSubseqs a 3 := by
    intro I hI; rcases Finset.mem_image.mp hI with ⟨⟨j, S⟩, hjS, rfl⟩
    obtain ⟨hjB, hSA⟩ := Finset.mem_product.mp hjS
    obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hSA
    have hj_not : j ∉ S := fun hj_in ↦ Finset.disjoint_left.mp hdBA hjB (hS_sub hj_in)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS_card
    have hu_ge : ¬ u.val < n / 3 :=
      not_lt.mpr (Finset.mem_filter.mp (hS_sub (Finset.mem_insert_self u {v}))).2
    have hv_ge : ¬ v.val < n / 3 := not_lt.mpr
      (Finset.mem_filter.mp (hS_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
    refine AddCommMonoid.mem_zeroSumSubseqs.mpr
      ⟨by rw [Finset.card_insert_of_notMem hj_not, Finset.card_pair huv], ?_⟩
    rw [Finset.sum_insert hj_not, Finset.sum_pair huv]
    simp [a, (Finset.mem_filter.mp hjB).2, hu_ge, hv_ge]
  have hinj : Set.InjOn emb
      ((B ×ˢ A.powersetCard 2 : Finset (Fin n × Finset (Fin n))) :
        Set (Fin n × Finset (Fin n))) := by
    rintro ⟨j₁, S₁⟩ h₁ ⟨j₂, S₂⟩ h₂ heq
    obtain ⟨hj₁, hS₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hj₂, hS₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hsub₁ := (Finset.mem_powersetCard.mp hS₁).1
    have hsub₂ := (Finset.mem_powersetCard.mp hS₂).1
    dsimp only [emb] at heq; dsimp only at hj₁ hj₂ hsub₁ hsub₂
    have hinterB : ∀ {j : Fin n} {S : Finset (Fin n)},
        j ∈ B → S ⊆ A → (insert j S) ∩ B = {j} := fun hj hS ↦ by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_right
        (fun hxS ↦ Finset.disjoint_left.mp hdBA hxB (hS hxS)), fun hx ↦ ⟨Or.inl hx, hx ▸ hj⟩⟩
    have hinterA : ∀ {j : Fin n} {S : Finset (Fin n)},
        j ∈ B → S ⊆ A → (insert j S) ∩ A = S := fun hj hS ↦ by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_left
        (fun hxj ↦ Finset.disjoint_left.mp hdBA (hxj ▸ hj) hxA),
        fun hxS ↦ ⟨Or.inr hxS, hS hxS⟩⟩
    have hj_eq : ({j₁} : Finset (Fin n)) = {j₂} := by
      rw [← hinterB hj₁ hsub₁, ← hinterB hj₂ hsub₂, heq]
    have hS_eq : S₁ = S₂ := by rw [← hinterA hj₁ hsub₁, ← hinterA hj₂ hsub₂, heq]
    exact Prod.ext (Finset.singleton_injective hj_eq) hS_eq
  have hB : #B = n / 3 := hB_card; have hA : #A = n - n / 3 := hA_card
  have hlow : (n / 3) * (n - n / 3).choose 2 ≤ AddCommMonoid.zeroSumSubseqCount a 3 := by
    calc
      (n / 3) * (n - n / 3).choose 2 = #(B ×ˢ A.powersetCard 2) := by
        rw [Finset.card_product, hB, Finset.card_powersetCard, hA]
      _ = #((B ×ˢ A.powersetCard 2).image emb) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ AddCommMonoid.zeroSumSubseqCount a 3 := Finset.card_le_card himg
  exact hlow.trans (AddCommMonoid.zeroSumSubseqCount_le_maxZeroSumSubseqCount ha 3)

end OrderedGroup
end PaperLib.AddCommGroup

/-! ### 3. Bialostocki's Conjecture (1989), Special Cases, Tightness, and Sharpness -/

namespace PaperLib.Int

/-- **Bialostocki's Conjecture at `(n, m)`**: every integer sequence `a : Fin n → ℤ` has at least
$\binom{\lfloor n/2 \rfloor}{m} + \binom{\lceil n/2 \rceil}{m}$ subsequences of size `m` whose sum
is `0` in `ZMod m` (equivalently, divisible by `m` in `ℤ`). -/
def BialostockiConjectureAt (n m : ℕ) : Prop :=
  ∀ a : Fin n → ℤ, (n / 2).choose m + ((n + 1) / 2).choose m ≤
    AddCommMonoid.zeroSumSubseqCount (fun i ↦ (a i : ZMod m)) m

theorem bialostockiConjectureAt_def (n m : ℕ) :
    BialostockiConjectureAt n m = (∀ a : Fin n → ℤ, (n / 2).choose m + ((n + 1) / 2).choose m ≤
      AddCommMonoid.zeroSumSubseqCount (fun i ↦ (a i : ZMod m)) m) := by rfl

@[grind =] theorem bialostockiConjectureAt_iff {n m : ℕ} :
    BialostockiConjectureAt n m ↔ ∀ a : Fin n → ℤ, (n / 2).choose m + ((n + 1) / 2).choose m ≤
      AddCommMonoid.zeroSumSubseqCount (fun i ↦ (a i : ZMod m)) m := by rfl

/-- **Bialostocki's Conjecture (1989)**: `PaperLib.Int.BialostockiConjectureAt n m` holds for all
`n : ℕ` and all `m ≥ 1`. -/
def BialostockiConjecture : Prop := ∀ n m : ℕ, 1 ≤ m → BialostockiConjectureAt n m

theorem bialostockiConjecture_def :
    BialostockiConjecture = ∀ n m : ℕ, 1 ≤ m → BialostockiConjectureAt n m := by rfl

@[grind =] theorem bialostockiConjecture_iff :
    BialostockiConjecture ↔ ∀ n m : ℕ, 1 ≤ m → BialostockiConjectureAt n m := by rfl

/-- Divisibility characterization of modular zero-sum subsequences of an integer sequence:
`I ∈ zeroSumSubseqs (fun i ↦ (a i : ZMod m)) k` iff `#I = k` and `(m : ℤ) ∣ ∑ i ∈ I, a i`. -/
theorem mem_zeroSumSubseqs_zmod_iff {n m k : ℕ} {a : Fin n → ℤ} {I : Finset (Fin n)} :
    I ∈ AddCommMonoid.zeroSumSubseqs (fun i ↦ (a i : ZMod m)) k ↔
      #I = k ∧ (m : ℤ) ∣ ∑ i ∈ I, a i := by
  rw [AddCommMonoid.mem_zeroSumSubseqs, ← _root_.Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Equivalence of `PaperLib.Int.BialostockiConjectureAt n m` with quantifying over
`Fin n → ZMod m`. -/
theorem bialostockiConjectureAt_iff_zmod {n m : ℕ} :
    BialostockiConjectureAt n m ↔ ∀ b : Fin n → ZMod m,
      (n / 2).choose m + ((n + 1) / 2).choose m ≤ AddCommMonoid.zeroSumSubseqCount b m := by
  rw [bialostockiConjectureAt_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ h (fun i ↦ (a i : ZMod m))⟩
  choose a ha using fun i : Fin n ↦ ZMod.intCast_surjective (b i)
  exact funext ha ▸ h a

/-- Bialostocki's Conjecture holds unconditionally whenever `n < m`. -/
theorem bialostockiConjectureAt_of_lt {n m : ℕ} (hnm : n < m) : BialostockiConjectureAt n m := by
  rw [bialostockiConjectureAt_iff]; intro _
  rw [Nat.choose_eq_zero_of_lt (by omega : n / 2 < m),
    Nat.choose_eq_zero_of_lt (by omega : (n + 1) / 2 < m)]
  exact Nat.zero_le _

/-- Bialostocki's Conjecture holds unconditionally at modulus `m = 1` for every `n : ℕ`. -/
theorem bialostockiConjectureAt_one (n : ℕ) : BialostockiConjectureAt n 1 := by
  rw [bialostockiConjectureAt_iff]; intro a
  have hsub : AddCommMonoid.zeroSumSubseqs (fun i ↦ (a i : ZMod 1)) 1 =
      (Finset.univ : Finset (Fin n)).powersetCard 1 := by
    ext I; simp [Subsingleton.elim (∑ i ∈ I, (a i : ZMod 1)) 0]
  rw [AddCommMonoid.zeroSumSubseqCount_def, hsub, Finset.card_powersetCard, Finset.card_fin,
    Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right]; omega

/-- Bialostocki's Conjecture holds unconditionally at modulus `m = 2` for every `n : ℕ`. -/
theorem bialostockiConjectureAt_two (n : ℕ) : BialostockiConjectureAt n 2 := by
  rw [bialostockiConjectureAt_iff_zmod]; intro b
  let E : Finset (Fin n) := Finset.univ.filter (fun i ↦ b i = 0)
  let O : Finset (Fin n) := Finset.univ.filter (fun i ↦ b i = 1)
  have hdEO : Disjoint E O := Finset.disjoint_left.mpr fun _ hE hO ↦
    zero_ne_one ((Finset.mem_filter.mp hE).2.symm.trans (Finset.mem_filter.mp hO).2)
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have huEO : E ∪ O = Finset.univ := by ext i; simp [E, O, h01 (b i)]
  have hcardEO : #E + #O = n := by
    have h := congrArg Finset.card huEO
    rwa [Finset.card_union_of_disjoint hdEO, Finset.card_fin] at h
  have hdisj_pow : Disjoint (E.powersetCard 2) (O.powersetCard 2) := by
    refine Finset.disjoint_left.mpr fun I hIE hIO ↦ ?_
    obtain ⟨hsubE, hc⟩ := Finset.mem_powersetCard.mp hIE
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #I)
    exact Finset.disjoint_left.mp hdEO (hsubE hx) ((Finset.mem_powersetCard.mp hIO).1 hx)
  have hsub : E.powersetCard 2 ∪ O.powersetCard 2 ⊆ AddCommMonoid.zeroSumSubseqs b 2 := by
    intro I hI; rcases Finset.mem_union.mp hI with hIE | hIO
    · obtain ⟨hsubE, hc⟩ := Finset.mem_powersetCard.mp hIE
      exact AddCommMonoid.mem_zeroSumSubseqs.mpr ⟨hc, Finset.sum_eq_zero fun i hi ↦
        (Finset.mem_filter.mp (hsubE hi)).2⟩
    · obtain ⟨hsubO, hc⟩ := Finset.mem_powersetCard.mp hIO
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
      have hu1 : b u = 1 := (Finset.mem_filter.mp (hsubO (Finset.mem_insert_self u {v}))).2
      have hv1 : b v = 1 := (Finset.mem_filter.mp
        (hsubO (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
      refine AddCommMonoid.mem_zeroSumSubseqs.mpr ⟨Finset.card_pair huv, ?_⟩
      rw [Finset.sum_pair huv, hu1, hv1]; decide
  have hcount : (#E).choose 2 + (#O).choose 2 ≤ AddCommMonoid.zeroSumSubseqCount b 2 := by
    rw [AddCommMonoid.zeroSumSubseqCount_def, ← Finset.card_powersetCard,
      ← Finset.card_powersetCard, ← Finset.card_union_of_disjoint hdisj_pow]
    exact Finset.card_le_card hsub
  have hsq : ∀ k : ℕ, 2 * k.choose 2 + k = k ^ 2 := fun k ↦ by
    have hc : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    cases k with
    | zero => simp
    | succ m => rw [hc, Nat.add_sub_cancel]; ring
  have hsum_sq : (n / 2) ^ 2 + ((n + 1) / 2) ^ 2 ≤ #E ^ 2 + #O ^ 2 := by
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · rw [show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
      zify at hcardEO ⊢; nlinarith [sq_nonneg ((#E : ℤ) - q)]
    · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
      rcases (by omega : #E ≤ q ∨ q + 1 ≤ #E) with hle | hge
      · zify at hcardEO hle ⊢; nlinarith
      · zify at hcardEO hge ⊢; nlinarith
  have hl1 := hsq (n / 2); have hl2 := hsq ((n + 1) / 2)
  have hr1 := hsq #E; have hr2 := hsq #O
  exact (by omega : (n / 2).choose 2 + ((n + 1) / 2).choose 2 ≤ (#E).choose 2 + (#O).choose 2).trans
    hcount

/-- Bialostocki's Conjecture holds unconditionally at the Erdős–Ginzburg–Ziv threshold
`n = 2 * m - 1` for every `m ≥ 1`. -/
theorem bialostockiConjectureAt_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    BialostockiConjectureAt (2 * m - 1) m := by
  rw [bialostockiConjectureAt_iff]; intro a
  rw [show (2 * m - 1) / 2 = m - 1 by omega, show (2 * m - 1 + 1) / 2 = m by omega,
    Nat.choose_eq_zero_of_lt (Nat.sub_lt hm zero_lt_one), Nat.choose_self, zero_add]
  obtain ⟨t, _, ht_card, ht_sum⟩ :=
    ZMod.erdos_ginzburg_ziv (s := (Finset.univ : Finset (Fin (2 * m - 1))))
      (fun i ↦ (a i : ZMod m)) (by simp)
  rw [AddCommMonoid.zeroSumSubseqCount_def]
  exact Finset.card_pos.mpr ⟨t, AddCommMonoid.mem_zeroSumSubseqs.mpr ⟨ht_card, ht_sum⟩⟩

/-- **Tightness of Bialostocki's lower bound for `m ≥ 2`**: for every `n : ℕ` and every `m ≥ 2`,
the balanced `{0, 1}`-sequence achieves exact equality
$z_m(a \bmod m) = \binom{\lfloor n/2 \rfloor}{m} + \binom{\lceil n/2 \rceil}{m}$. -/
theorem exists_seq_zeroSumSubseqCount_zmod_eq (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ a : Fin n → ℤ, AddCommMonoid.zeroSumSubseqCount (fun i ↦ (a i : ZMod m)) m =
      (n / 2).choose m + ((n + 1) / 2).choose m := by
  let Z : Finset (Fin n) := Finset.univ.filter (fun i ↦ i.val < n / 2)
  let O : Finset (Fin n) := Finset.univ.filter (fun i ↦ n / 2 ≤ i.val)
  obtain ⟨hZ_card, hO_sub, hdZO, huZO⟩ := fin_threshold_partition n (n / 2) (Nat.div_le_self n 2)
  have hO_card : #O = (n + 1) / 2 := by rw [hO_sub]; omega
  let a : Fin n → ℤ := fun i ↦ if i.val < n / 2 then 0 else 1
  refine ⟨a, ?_⟩
  have hsum_a : ∀ I : Finset (Fin n), ∑ i ∈ I, a i = (#(I ∩ O) : ℤ) := fun I ↦ by
    have hIZ : ∑ i ∈ I ∩ Z, a i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [a, (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2]
    have hIO : ∑ i ∈ I ∩ O, a i = (#(I ∩ O) : ℤ) := by
      calc
        ∑ i ∈ I ∩ O, a i = ∑ _i ∈ I ∩ O, (1 : ℤ) := Finset.sum_congr rfl fun i hi ↦ by
          simp [a, not_lt.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2]
        _ = (#(I ∩ O) : ℤ) := by simp
    rw [sum_inter_of_partition hdZO huZO a I, hIZ, hIO, zero_add]
  have heq_sub : AddCommMonoid.zeroSumSubseqs (fun i ↦ (a i : ZMod m)) m =
      Z.powersetCard m ∪ O.powersetCard m := by
    ext I
    rw [mem_zeroSumSubseqs_zmod_iff, hsum_a, Int.natCast_dvd_natCast, Finset.mem_union,
      Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨fun ⟨hc, hdvd⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hle : #(I ∩ O) ≤ m := hc ▸ Finset.card_le_card inf_le_left
      rcases Nat.eq_zero_or_pos #(I ∩ O) with h0 | hpos
      · left; refine ⟨fun x hx ↦ (Finset.mem_union.mp (huZO.symm ▸ Finset.mem_univ x)).resolve_right
          fun hxO ↦ (Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxO⟩⟩).ne' h0, hc⟩
      · right; have hm_le : m ≤ #(I ∩ O) := Nat.le_of_dvd hpos hdvd
        have heq_set : I ∩ O = I :=
          Finset.eq_of_subset_of_card_le inf_le_left (by omega : #I ≤ #(I ∩ O))
        exact ⟨heq_set ▸ inf_le_right, hc⟩
    · rcases h with ⟨hsubZ, hc⟩ | ⟨hsubO, hc⟩
      · have hemp : I ∩ O = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          exact fun hxI hxO ↦ Finset.disjoint_left.mp hdZO (hsubZ hxI) hxO
        exact ⟨hc, by simp [hemp]⟩
      · exact ⟨hc, by simp [inf_eq_left.mpr hsubO, hc]⟩
  have hdisj_pow : Disjoint (Z.powersetCard m) (O.powersetCard m) := by
    refine Finset.disjoint_left.mpr fun I hIZ hIO ↦ ?_
    obtain ⟨hsubZ, hc⟩ := Finset.mem_powersetCard.mp hIZ
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #I by omega)
    exact Finset.disjoint_left.mp hdZO (hsubZ hx) ((Finset.mem_powersetCard.mp hIO).1 hx)
  rw [AddCommMonoid.zeroSumSubseqCount_def, heq_sub, Finset.card_union_of_disjoint hdisj_pow,
    Finset.card_powersetCard, Finset.card_powersetCard, hZ_card, hO_card]

/-- **Sharpness of `1 ≤ m` in Bialostocki's Conjecture**: at `m = 0`, `BialostockiConjectureAt n 0`
fails for every `n : ℕ`. -/
theorem not_bialostockiConjectureAt_zero (n : ℕ) : ¬ BialostockiConjectureAt n 0 := by
  rw [bialostockiConjectureAt_iff]; intro h
  have h0 := h (fun _ ↦ 0)
  simp only [Nat.choose_zero_right, AddCommMonoid.zeroSumSubseqCount_zero] at h0; omega

end PaperLib.Int
