module

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Zero-Sum-Free Sequences, Savchev–Chen–Yuan, and Lev's Subset-Sum Theorem

This module develops foundational zero-sum-free sequence theory over additive commutative monoids
and groups under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proves the
Savchev–Chen–Yuan structure theorem for zero-sum-free sequences with small subsequence sumsets in
arbitrary abelian groups, derives its finite abelian and `ZMod l` specializations, and proves Lev's
structure theorem for finite sequences of positive integers with fewer than `2 * u` subset sums.

## Main declarations

- `Multiset.IsZeroSumFree`, `Multiset.isZeroSumFree_def`, `Multiset.isZeroSumFree_iff`,
  `Multiset.isZeroSumFree_zero`, `Multiset.IsZeroSumFree.mono`,
  `Multiset.IsZeroSumFree.zero_notMem`, `Multiset.IsZeroSumFree.sum_ne_zero`,
  `Multiset.IsZeroSumFree.erase`, `Multiset.isZeroSumFree_map_fin_iff`,
  `Multiset.isZeroSumFree_map_univ_iff`: zero-sum-free multiset API and bridge to
  `AddCommMonoid.IsZeroSumFree`.
- `Multiset.subsumFinset`, `Multiset.subsumFinset_def`, `Multiset.nonemptySubsumFinset`,
  `Multiset.nonemptySubsumFinset_def`, `Multiset.mem_subsumFinset`,
  `Multiset.mem_nonemptySubsumFinset`, `Multiset.zero_mem_subsumFinset`,
  `Multiset.subsumFinset_cons`, `Multiset.subsumFinset_eq_insert_zero_nonemptySubsumFinset`,
  `Multiset.zero_notMem_nonemptySubsumFinset_of_isZeroSumFree`,
  `Multiset.card_subsumFinset_of_isZeroSumFree`,
  `Multiset.IsZeroSumFree.card_nonemptySubsumFinset_lt_card`,
  `Multiset.IsZeroSumFree.card_le_card_nonemptySubsumFinset`,
  `Multiset.IsZeroSumFree.card_lt_card`: subsequence sum finsets and cardinality bounds.
- `Multiset.exists_smul_eq_of_isZeroSumFree_card_le`, `AddCommGroup.savchevChen_yuan`,
  `AddCommGroup.savchevChen_yuan_of_isZeroSumFree`, `ZMod.savchevChen_yuan`,
  `ZMod.savchevChen_yuan_of_isZeroSumFree`, `ZMod.savchevChen_yuan_nat`,
  `ZMod.savchevChen_yuan_nat_of_isZeroSumFree`: Savchev–Chen–Yuan structure theorems.
- `Finset.lev_small_subset_sums`: Lev's small subset-sums structure theorem.

## References

* Vsevolod F. Lev, *The structure of higher sumsets*, arXiv:2110.03554 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise Finset

namespace Multiset

/-! ### Zero-sum-free multisets and subsequence sum sets -/

section ZeroSumFree

variable {G : Type*} [AddCommMonoid G] {S S' : Multiset G}

/-- A multiset `S` in an additive commutative monoid `G` is *zero-sum-free* if every nonempty
submultiset `T ≤ S` has nonzero sum. -/
@[expose]
def IsZeroSumFree (S : Multiset G) : Prop := ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0

lemma isZeroSumFree_def (S : Multiset G) :
    S.IsZeroSumFree = ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0 := rfl

lemma isZeroSumFree_iff : S.IsZeroSumFree ↔ ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0 := Iff.rfl

/-- The empty multiset is vacuously zero-sum-free. -/
lemma isZeroSumFree_zero : (0 : Multiset G).IsZeroSumFree :=
  fun _ hT hne ↦ (hne (le_zero.mp hT)).elim

/-- Every submultiset of a zero-sum-free multiset is zero-sum-free. -/
lemma IsZeroSumFree.mono (h : S.IsZeroSumFree) (h' : S' ≤ S) : S'.IsZeroSumFree :=
  fun T hT hne ↦ h T (hT.trans h') hne

/-- A zero-sum-free multiset does not contain `0`. -/
lemma IsZeroSumFree.zero_notMem (h : S.IsZeroSumFree) : (0 : G) ∉ S :=
  fun h0 ↦ h {0} (singleton_le.mpr h0) (singleton_ne_zero 0) (sum_singleton 0)

/-- A nonempty zero-sum-free multiset has nonzero total sum. -/
lemma IsZeroSumFree.sum_ne_zero (h : S.IsZeroSumFree) (hS : S ≠ 0) : S.sum ≠ 0 :=
  h S le_rfl hS

/-- Erasing an element preserves zero-sum-freeness. -/
lemma IsZeroSumFree.erase [DecidableEq G] (h : S.IsZeroSumFree) (x : G) :
    (S.erase x).IsZeroSumFree := h.mono (erase_le x S)

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {M : Multiset α} {T' : Multiset β}
    (h : T' ≤ M.map f) : ∃ T ≤ M, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing M with
  | empty => exact ⟨0, zero_le M, map_zero f⟩
  | cons b T' ih =>
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_of_le h (mem_cons_self b T'))
    obtain ⟨M₁, rfl⟩ := exists_cons_of_mem ha
    obtain ⟨T₁, hT₁, hmap⟩ := ih ((cons_le_cons_iff (f a)).mp (map_cons f a M₁ ▸ h))
    exact ⟨a ::ₘ T₁, cons_le_cons a hT₁, by simp [hmap]⟩

/-- A `Fin u`-indexed sequence `f : Fin u → G` gives a zero-sum-free multiset
`Finset.univ.val.map f` if and only if every nonempty subset `I ⊆ Fin u` has nonzero sum. -/
theorem isZeroSumFree_map_fin_iff {u : ℕ} (f : Fin u → G) :
    (Finset.univ.val.map f).IsZeroSumFree ↔
      ∀ I : Finset (Fin u), I.Nonempty → ∑ i ∈ I, f i ≠ 0 := by
  refine ⟨fun h I hI ↦ ?_, fun h T hT hne ↦ ?_⟩
  · rw [Finset.sum_eq_multiset_sum]
    exact h (I.val.map f) (map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I)))
      (by simpa using hI)
  · obtain ⟨T₀, hT₀, rfl⟩ := exists_le_of_le_map f hT
    let I : Finset (Fin u) := ⟨T₀, nodup_of_le hT₀ Finset.univ.nodup⟩
    have hI : I.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hI0 ↦
      hne (by simp [show T₀ = 0 from congrArg Finset.val hI0])
    have hsum := h I hI; rwa [Finset.sum_eq_multiset_sum] at hsum

/-- A `Fin u`-indexed sequence `f : Fin u → G` gives a zero-sum-free multiset
`Finset.univ.val.map f` if and only if `AddCommMonoid.IsZeroSumFree f`. -/
theorem isZeroSumFree_map_univ_iff {u : ℕ} (f : Fin u → G) :
    (Finset.univ.val.map f).IsZeroSumFree ↔ AddCommMonoid.IsZeroSumFree f :=
  (isZeroSumFree_map_fin_iff f).trans AddCommMonoid.isZeroSumFree_iff.symm

end ZeroSumFree

section SubsumFinset

variable {G : Type*} [AddCommMonoid G] [DecidableEq G] {S S' : Multiset G} {x : G}

/-- The finite set of all subsequence sums of `S`, including the empty sum `0`. -/
@[expose]
def subsumFinset (S : Multiset G) : Finset G := S.powerset.toFinset.image Multiset.sum

lemma subsumFinset_def (S : Multiset G) :
    S.subsumFinset = S.powerset.toFinset.image Multiset.sum := rfl

/-- The finite set of all nonempty subsequence sums of `S`. -/
@[expose]
def nonemptySubsumFinset (S : Multiset G) : Finset G :=
  (S.powerset.filter (· ≠ 0)).toFinset.image Multiset.sum

lemma nonemptySubsumFinset_def (S : Multiset G) :
    S.nonemptySubsumFinset = (S.powerset.filter (· ≠ 0)).toFinset.image Multiset.sum := rfl

@[simp, grind =]
lemma mem_subsumFinset : x ∈ S.subsumFinset ↔ ∃ T ≤ S, T.sum = x := by simp [subsumFinset_def]

@[simp, grind =]
lemma mem_nonemptySubsumFinset : x ∈ S.nonemptySubsumFinset ↔ ∃ T ≤ S, T ≠ 0 ∧ T.sum = x := by
  simp [nonemptySubsumFinset_def, and_assoc]

/-- The empty subsequence sum `0` always belongs to `S.subsumFinset`. -/
lemma zero_mem_subsumFinset (S : Multiset G) : (0 : G) ∈ S.subsumFinset :=
  mem_subsumFinset.mpr ⟨0, zero_le S, sum_zero⟩

@[simp] lemma subsumFinset_zero : (0 : Multiset G).subsumFinset = {0} := by ext y; simp [eq_comm]

@[simp] lemma nonemptySubsumFinset_zero : (0 : Multiset G).nonemptySubsumFinset = ∅ := by
  ext y; simp

lemma subsumFinset_mono (h : S' ≤ S) : S'.subsumFinset ⊆ S.subsumFinset := fun _ hy ↦
  let ⟨T, hT, hsum⟩ := mem_subsumFinset.mp hy; mem_subsumFinset.mpr ⟨T, hT.trans h, hsum⟩

lemma nonemptySubsumFinset_mono (h : S' ≤ S) : S'.nonemptySubsumFinset ⊆ S.nonemptySubsumFinset :=
  fun _ hy ↦ let ⟨T, hT, hne, hsum⟩ := mem_nonemptySubsumFinset.mp hy
    mem_nonemptySubsumFinset.mpr ⟨T, hT.trans h, hne, hsum⟩

/-- Inserting an element `x` into `S` replaces `S.subsumFinset` with its union with the translate
`x +ᵥ S.subsumFinset`. -/
@[simp]
lemma subsumFinset_cons (x : G) (S : Multiset G) :
    (x ::ₘ S).subsumFinset = S.subsumFinset ∪ (x +ᵥ S.subsumFinset) := by
  ext y; simp only [mem_subsumFinset, Finset.mem_union, Finset.mem_vadd_finset, vadd_eq_add]
  refine ⟨fun ⟨T, hT, hsum⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨T, hT, hsum⟩ ↦
    ⟨T, hT.trans (le_cons_self S x), hsum⟩) (fun ⟨_, ⟨T, hT, hsum⟩, hadd⟩ ↦
    ⟨x ::ₘ T, cons_le_cons x hT, by rw [sum_cons, hsum, hadd]⟩)⟩
  by_cases hx : x ∈ T
  · obtain ⟨T', rfl⟩ := exists_cons_of_mem hx
    exact Or.inr ⟨T'.sum, ⟨T', (cons_le_cons_iff x).mp hT, rfl⟩, (sum_cons x T').symm.trans hsum⟩
  · refine Or.inl ⟨T, le_iff_count.mpr fun z ↦ ?_, hsum⟩
    by_cases hzx : z = x
    · subst hzx; simp [count_eq_zero.mpr hx]
    · simpa [count_cons_of_ne hzx] using le_iff_count.mp hT z

/-- The full subsequence sum set is obtained by inserting `0` into the nonempty subsequence sum
set. -/
lemma subsumFinset_eq_insert_zero_nonemptySubsumFinset (S : Multiset G) :
    S.subsumFinset = insert 0 S.nonemptySubsumFinset := by
  ext y; simp only [mem_subsumFinset, Finset.mem_insert, mem_nonemptySubsumFinset]
  refine ⟨fun ⟨T, hT, hsum⟩ ↦ (eq_or_ne T 0).elim (fun h ↦ Or.inl (by simpa [h] using hsum.symm))
    (fun hne ↦ Or.inr ⟨T, hT, hne, hsum⟩), fun h ↦ h.elim (fun h0 ↦ ⟨0, zero_le S, h0 ▸ sum_zero⟩)
    (fun ⟨T, hT, _, hsum⟩ ↦ ⟨T, hT, hsum⟩)⟩

/-- A zero-sum-free multiset has `0 ∉ S.nonemptySubsumFinset`. -/
lemma zero_notMem_nonemptySubsumFinset_of_isZeroSumFree (h : S.IsZeroSumFree) :
    (0 : G) ∉ S.nonemptySubsumFinset := fun h0 ↦ by
  obtain ⟨T, hT, hne, hsum⟩ := mem_nonemptySubsumFinset.mp h0; exact h T hT hne hsum

/-- A multiset is zero-sum-free if and only if `0` is not a nonempty subsequence sum. -/
lemma isZeroSumFree_iff_zero_notMem_nonemptySubsumFinset :
    S.IsZeroSumFree ↔ (0 : G) ∉ S.nonemptySubsumFinset :=
  ⟨zero_notMem_nonemptySubsumFinset_of_isZeroSumFree,
    fun h T hT hne hsum ↦ h (mem_nonemptySubsumFinset.mpr ⟨T, hT, hne, hsum⟩)⟩

/-- For a zero-sum-free multiset `S`, `#S.subsumFinset = #S.nonemptySubsumFinset + 1`. -/
lemma card_subsumFinset_of_isZeroSumFree (h : S.IsZeroSumFree) :
    #S.subsumFinset = #S.nonemptySubsumFinset + 1 := by
  rw [subsumFinset_eq_insert_zero_nonemptySubsumFinset,
    Finset.card_insert_of_notMem (zero_notMem_nonemptySubsumFinset_of_isZeroSumFree h)]

/-- In a finite additive commutative monoid, a zero-sum-free multiset has strictly fewer than
`Fintype.card G` nonempty subsequence sums. -/
lemma IsZeroSumFree.card_nonemptySubsumFinset_lt_card [Fintype G] (h : S.IsZeroSumFree) :
    #S.nonemptySubsumFinset < Fintype.card G := by
  have hle := Finset.card_le_univ S.subsumFinset
  rw [card_subsumFinset_of_isZeroSumFree h] at hle; omega

/-- The subsequence sum finset of `Finset.univ.val.map f` coincides with the image of
`Finset.univ.powerset` under `I ↦ ∑ i ∈ I, f i`. -/
lemma subsumFinset_map_fin {u : ℕ} (f : Fin u → G) :
    (Finset.univ.val.map f).subsumFinset =
      Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, f i) := by
  ext y
  simp only [mem_subsumFinset, Finset.mem_image, Finset.mem_powerset, Finset.subset_univ, true_and]
  refine ⟨fun ⟨T, hT, hsum⟩ ↦ ?_, fun ⟨I, hsum⟩ ↦
    ⟨I.val.map f, map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I)),
      (Finset.sum_eq_multiset_sum _ _).symm.trans hsum⟩⟩
  obtain ⟨T₀, hT₀, rfl⟩ := exists_le_of_le_map f hT
  exact ⟨⟨T₀, nodup_of_le hT₀ Finset.univ.nodup⟩, (Finset.sum_eq_multiset_sum _ _).trans hsum⟩

end SubsumFinset

section GroupSubsum

variable {G : Type*} [AddCommGroup G]

/-- For a zero-sum-free multiset `S` in an abelian group and any `x ∈ S`, the total sum `S.sum`
cannot be achieved as a subsequence sum of `S.erase x`. -/
lemma IsZeroSumFree.sum_notMem_subsumFinset_erase [DecidableEq G] {S : Multiset G}
    (h : S.IsZeroSumFree) {x : G} (hx : x ∈ S) : S.sum ∉ (S.erase x).subsumFinset := fun hmem ↦ by
  obtain ⟨T, hT, hTsum⟩ := mem_subsumFinset.mp hmem
  have hle : x ::ₘ (S.erase x - T) ≤ S := (cons_le_cons x tsub_le_self).trans_eq (cons_erase hx)
  have hSsum : S.sum = x + (S.erase x).sum :=
    (congrArg sum (cons_erase hx)).symm.trans (sum_cons _ _)
  have hTadd : (S.erase x).sum = T.sum + (S.erase x - T).sum := by
    rw [← sum_add, add_tsub_cancel_of_le hT]
  have hzero : (x ::ₘ (S.erase x - T)).sum = 0 := by
    rw [sum_cons]
    have h1 : x + (T.sum + (S.erase x - T).sum) = T.sum := by rw [← hTadd, ← hSsum, hTsum]
    exact add_left_cancel (by simpa [add_comm, add_left_comm, add_assoc] using h1)
  exact h (x ::ₘ (S.erase x - T)) hle cons_ne_zero hzero

/-- In an abelian group, a zero-sum-free multiset `S` has at least `S.card` distinct nonempty
subsequence sums. -/
lemma IsZeroSumFree.card_le_card_nonemptySubsumFinset [DecidableEq G] {S : Multiset G}
    (h : S.IsZeroSumFree) : S.card ≤ #S.nonemptySubsumFinset := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S' ih =>
    have hih := ih (h.mono (le_cons_self S' x))
    have hnot : (x ::ₘ S').sum ∉ S'.nonemptySubsumFinset := fun hmem ↦ by
      have hsum := h.sum_notMem_subsumFinset_erase (mem_cons_self x S')
      rw [erase_cons_head, subsumFinset_eq_insert_zero_nonemptySubsumFinset] at hsum
      exact hsum (Finset.mem_insert_of_mem hmem)
    have hsub : insert (x ::ₘ S').sum S'.nonemptySubsumFinset ⊆ (x ::ₘ S').nonemptySubsumFinset :=
      Finset.insert_subset (mem_nonemptySubsumFinset.mpr ⟨x ::ₘ S', le_rfl, cons_ne_zero, rfl⟩)
        (nonemptySubsumFinset_mono (le_cons_self S' x))
    have hc := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at hc
    rw [card_cons]; omega

/-- In a finite abelian group `G`, every zero-sum-free multiset has cardinality strictly less than
`Fintype.card G`. -/
lemma IsZeroSumFree.card_lt_card [Fintype G] {S : Multiset G} (h : S.IsZeroSumFree) :
    S.card < Fintype.card G := by
  classical
  exact lt_of_le_of_lt h.card_le_card_nonemptySubsumFinset h.card_nonemptySubsumFinset_lt_card

end GroupSubsum

/-! ### Savchev–Chen–Yuan structure theorem in general abelian groups -/

section SavchevChenYuan

private lemma exists_le_card_eq {α : Type*} (M : Multiset α) {k : ℕ} (hk : k ≤ M.card) :
    ∃ T ≤ M, T.card = k := by
  induction M using Multiset.induction_on generalizing k with
  | empty => exact ⟨0, le_rfl, (Nat.eq_zero_of_le_zero hk).symm⟩
  | cons a M ih =>
    rcases k with _ | k
    · exact ⟨0, zero_le _, rfl⟩
    · obtain ⟨T, hT, hc⟩ := ih (Nat.le_of_succ_le_succ (by simpa using hk))
      exact ⟨a ::ₘ T, cons_le_cons a hT, by simp [hc]⟩

private lemma card_le_sum_of_forall_one_le {X : Multiset ℕ} (h : ∀ x ∈ X, 1 ≤ x) :
    X.card ≤ X.sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    have := h a (mem_cons_self a X); have := ih fun y hy ↦ h y (mem_cons_of_mem hy)
    rw [card_cons, sum_cons]; omega

private lemma injOn_nsmul_Icc {G : Type*} [AddCommGroup G] {a : G} {m : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 m, k • a ≠ 0) : Set.InjOn (· • a) (Finset.Icc 1 m : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (h (k₂ - k₁) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (add_left_cancel (a := k₁ • a)
      (by rw [← add_nsmul, Nat.add_sub_of_le hlt.le, heq, add_zero]))).elim
  · rfl
  · exact (h (k₁ - k₂) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (add_left_cancel (a := k₂ • a)
      (by rw [← add_nsmul, Nat.add_sub_of_le hgt.le, ← heq, add_zero]))).elim

private lemma savchevChen_yuan_replicate {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n : ℕ} {a : G} (hfree : (replicate n a).IsZeroSumFree) :
    ∃ (b : G) (X : Multiset ℕ),
      (∀ x ∈ X, 1 ≤ x) ∧ replicate n a = X.map (· • b) ∧
      (replicate n a).nonemptySubsumFinset = (Finset.Icc 1 X.sum).image (· • b) ∧
      X.sum = #(replicate n a).nonemptySubsumFinset ∧ ∀ k ∈ Finset.Icc 1 X.sum, k • b ≠ 0 := by
  have hka : ∀ k ∈ Finset.Icc 1 n, k • a ≠ 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hle : replicate k a ≤ replicate n a := by
      rw [← le_count_iff_replicate_le, count_replicate_self]; exact hk.2
    have hne : replicate k a ≠ 0 := fun h0 ↦ by have := congrArg card h0; simp at this; omega
    simpa using hfree (replicate k a) hle hne
  have hnonempty : (replicate n a).nonemptySubsumFinset = (Finset.Icc 1 n).image (· • a) := by
    ext y; simp only [mem_nonemptySubsumFinset, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨T, hT, hne, hsum⟩ ↦ ?_, fun ⟨k, ⟨hk1, hk2⟩, hsum⟩ ↦
      ⟨replicate k a, by rw [← le_count_iff_replicate_le, count_replicate_self]; exact hk2,
        fun h0 ↦ by have := congrArg card h0; simp at this; omega, by simpa using hsum⟩⟩
    have hle : T.card ≤ n := (card_le_card hT).trans_eq (card_replicate n a)
    have hpos : 1 ≤ T.card := by have : T.card ≠ 0 := fun hc ↦ hne (card_eq_zero.mp hc); omega
    have hTeq : T = replicate T.card a :=
      eq_replicate.mpr ⟨rfl, fun z hz ↦ eq_of_mem_replicate (mem_of_le hT hz)⟩
    exact ⟨T.card, ⟨hpos, hle⟩, by rw [← hsum, hTeq]; simp⟩
  refine ⟨a, replicate n 1, fun x hx ↦ (eq_of_mem_replicate hx).ge, by simp,
    by simpa using hnonempty, ?_, by simpa using hka⟩
  rw [hnonempty, Finset.card_image_of_injOn (injOn_nsmul_Icc hka), Nat.card_Icc]; simp

private lemma savchevChen_yuan_step_case1 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {u : ℕ} {S : Multiset G} (hfree : S.IsZeroSumFree) (hcard : S.card = u + 1)
    (hsum : #S.nonemptySubsumFinset ≤ 2 * u) {x : G} (hx : x ∈ S)
    {a : G} {X' : Multiset ℕ} (hX'_pos : ∀ y ∈ X', 1 ≤ y) (hS'_eq : S.erase x = X'.map (· • a))
    (hS'_nonempty : (S.erase x).nonemptySubsumFinset = (Finset.Icc 1 X'.sum).image (· • a))
    (hX'_sum : X'.sum = #(S.erase x).nonemptySubsumFinset)
    (hka : ∀ k ∈ Finset.Icc 1 X'.sum, k • a ≠ 0) :
    ∃ (b : G) (X : Multiset ℕ),
      (∀ y ∈ X, 1 ≤ y) ∧ S = X.map (· • b) ∧
      S.nonemptySubsumFinset = (Finset.Icc 1 X.sum).image (· • b) ∧
      X.sum = #S.nonemptySubsumFinset ∧ ∀ k ∈ Finset.Icc 1 X.sum, k • b ≠ 0 := by
  set S' := S.erase x; set s' := X'.sum with hs'_def
  have hcons : x ::ₘ S' = S := cons_erase hx
  have hS'_card : S'.card = u := by rw [card_erase_of_mem hx, hcard]; rfl
  have hu_le_s' : u ≤ s' :=
    (by have := congrArg card hS'_eq; rw [card_map, hS'_card] at this; exact this.symm :
      X'.card = u) ▸ card_le_sum_of_forall_one_le hX'_pos
  have hS'_sub : S'.subsumFinset = (Finset.Icc 0 s').image (· • a) := by
    rw [subsumFinset_eq_insert_zero_nonemptySubsumFinset, hS'_nonempty]
    ext y; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, fun ⟨k, ⟨_, hk2⟩, hy⟩ ↦ (Nat.eq_zero_or_pos k).elim
      (fun hk ↦ Or.inl (by rw [← hy, hk, zero_nsmul])) (fun hk ↦ Or.inr ⟨k, ⟨hk, hk2⟩, hy⟩)⟩
    rintro (rfl | ⟨k, ⟨_, hk2⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, Nat.zero_le s'⟩, zero_nsmul a⟩
    · exact ⟨k, ⟨Nat.zero_le k, hk2⟩, rfl⟩
  have hS_sub : S.subsumFinset = S'.subsumFinset ∪ (x +ᵥ S'.subsumFinset) :=
    hcons ▸ subsumFinset_cons x S'
  have hnot_disj : ¬ Disjoint S'.subsumFinset (x +ᵥ S'.subsumFinset) := fun hdisj ↦ by
    have hc := congrArg Finset.card hS_sub
    rw [Finset.card_union_of_disjoint hdisj, card_subsumFinset_of_isZeroSumFree hfree,
      Finset.card_vadd_finset, card_subsumFinset_of_isZeroSumFree (hfree.erase x), ← hX'_sum] at hc
    omega
  obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS'_sub ▸ hy1)
  obtain ⟨y', hy', hy'eq⟩ := Finset.mem_vadd_finset.mp hy2
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hS'_sub ▸ hy')
  rw [Finset.mem_Icc] at hi hj; rw [vadd_eq_add] at hy'eq
  have hji : j < i := by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exact hlt
    · exact (hfree.zero_notMem (add_right_cancel
        (by simpa using hy'eq : x + j • a = 0 + j • a) ▸ hx)).elim
    · obtain ⟨T, hT, _, hTsum⟩ := mem_nonemptySubsumFinset.mp
        (hS'_nonempty ▸ Finset.mem_image.mpr ⟨j - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      have hzero : (x ::ₘ T).sum = 0 := by
        rw [sum_cons, hTsum]; refine add_left_cancel (a := i • a) ?_
        calc i • a + (x + (j - i) • a) = x + (i • a + (j - i) • a) := add_left_comm _ _ _
          _ = i • a + 0 := by rw [← add_nsmul, Nat.add_sub_of_le hgt.le, hy'eq, add_zero]
      exact (hfree (x ::ₘ T) (hcons ▸ cons_le_cons x hT) cons_ne_zero hzero).elim
  set z := i - j
  have hxz : x = z • a := add_right_cancel
    (by rw [hy'eq, ← add_nsmul, Nat.sub_add_cancel hji.le] : x + j • a = z • a + j • a)
  have hka_new : ∀ k ∈ Finset.Icc 1 (z + s'), k • a ≠ 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    by_cases hks' : k ≤ s'
    · exact hka k (Finset.mem_Icc.mpr ⟨hk.1, hks'⟩)
    · obtain ⟨T, hT, _, hTsum⟩ := mem_nonemptySubsumFinset.mp
        (hS'_nonempty ▸ Finset.mem_image.mpr ⟨k - z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      have hTsum' : (x ::ₘ T).sum = k • a := by
        rw [sum_cons, hTsum, hxz, ← add_nsmul, Nat.add_sub_of_le (by omega)]
      exact hTsum' ▸ hfree (x ::ₘ T) (hcons ▸ cons_le_cons x hT) cons_ne_zero
  have hS_sub_new : S.subsumFinset = (Finset.Icc 0 (z + s')).image (· • a) := by
    rw [hS_sub, hS'_sub]; ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_vadd_finset,
      vadd_eq_add]
    refine ⟨?_, fun ⟨k, ⟨_, hk2⟩, hw⟩ ↦ ?_⟩
    · rintro (⟨k, ⟨_, hk2⟩, rfl⟩ | ⟨_, ⟨k, ⟨_, hk2⟩, rfl⟩, rfl⟩)
      · exact ⟨k, ⟨Nat.zero_le k, by omega⟩, rfl⟩
      · exact ⟨z + k, ⟨Nat.zero_le _, by omega⟩, by rw [hxz, add_nsmul]⟩
    · by_cases hks' : k ≤ s'
      · exact Or.inl ⟨k, ⟨Nat.zero_le k, hks'⟩, hw⟩
      · exact Or.inr ⟨(k - z) • a, ⟨k - z, ⟨Nat.zero_le _, by omega⟩, rfl⟩,
          by rw [← hw, hxz, ← add_nsmul, Nat.add_sub_of_le (by omega)]⟩
  have hS_nonempty_new : S.nonemptySubsumFinset = (Finset.Icc 1 (z + s')).image (· • a) := by
    have herase : S.nonemptySubsumFinset = S.subsumFinset.erase 0 := by
      rw [subsumFinset_eq_insert_zero_nonemptySubsumFinset,
        Finset.erase_insert (zero_notMem_nonemptySubsumFinset_of_isZeroSumFree hfree)]
    rw [herase, hS_sub_new]; ext w; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨hw0, k, ⟨_, hk2⟩, hw⟩ ↦ (Nat.eq_zero_or_pos k).elim
      (fun hk ↦ (hw0 (by rw [← hw, hk, zero_nsmul])).elim) (fun hk ↦ ⟨k, ⟨hk, hk2⟩, hw⟩),
      fun ⟨k, ⟨hk1, hk2⟩, hw⟩ ↦ ⟨hw ▸ hka_new k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩),
        k, ⟨Nat.zero_le k, hk2⟩, hw⟩⟩
  refine ⟨a, z ::ₘ X', fun y hy ↦ (mem_cons.mp hy).elim (fun _ ↦ by omega) (hX'_pos y),
    by rw [← hcons, map_cons, ← hxz, ← hS'_eq], by simpa [sum_cons, hs'_def] using hS_nonempty_new,
    ?_, by simpa [sum_cons, hs'_def] using hka_new⟩
  rw [sum_cons, ← hs'_def, hS_nonempty_new,
    Finset.card_image_of_injOn (injOn_nsmul_Icc hka_new), Nat.card_Icc]; omega

private lemma savchevChen_yuan_case2_contradiction {G : Type*} [AddCommGroup G] [DecidableEq G]
    {u : ℕ} {S : Multiset G} (hfree : S.IsZeroSumFree) (hcard : S.card = u + 1)
    (hsum : #S.nonemptySubsumFinset ≤ 2 * u) {a₀ a₁ : G} (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S)
    (hne : a₁ ≠ a₀)
    (hcase2 : ∀ x ∈ S, #S.nonemptySubsumFinset ≤ #(S.erase x).nonemptySubsumFinset + 1) :
    False := by
  set Y := S.subsumFinset.erase S.sum with hY_def
  have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, card_zero] at hcard; omega
  have hY_card : #Y = #S.nonemptySubsumFinset := by
    rw [hY_def, Finset.card_erase_of_mem (mem_subsumFinset.mpr ⟨S, le_rfl, rfl⟩),
      card_subsumFinset_of_isZeroSumFree hfree]; omega
  have h0Y : (0 : G) ∈ Y :=
    Finset.mem_erase.mpr ⟨(hfree.sum_ne_zero hS_ne).symm, zero_mem_subsumFinset S⟩
  have hY_ne : Y.Nonempty := ⟨0, h0Y⟩
  have herase_sub : ∀ x ∈ S, (S.erase x).subsumFinset = Y := fun x hx ↦
    Finset.eq_of_subset_of_card_le (fun y hy ↦ Finset.mem_erase.mpr
      ⟨fun hys ↦ hfree.sum_notMem_subsumFinset_erase hx (hys ▸ hy),
        subsumFinset_mono (erase_le x S) hy⟩)
      (by rw [hY_card, card_subsumFinset_of_isZeroSumFree (hfree.erase x)]; exact hcase2 x hx)
  have hvadd_eq : ∀ x ∈ S, x +ᵥ Y = S.nonemptySubsumFinset := fun x hx ↦
    Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hz
      obtain ⟨T, hT, rfl⟩ := mem_subsumFinset.mp (herase_sub x hx ▸ hy)
      exact mem_nonemptySubsumFinset.mpr
        ⟨x ::ₘ T, (cons_erase hx) ▸ cons_le_cons x hT, cons_ne_zero, sum_cons x T⟩)
      (by rw [Finset.card_vadd_finset, hY_card])
  set H := Y.addStabilizer with hH_def
  have hdiff_mem : ∀ x ∈ S, x - a₀ ∈ H := fun x hx ↦ by
    rw [hH_def, Finset.mem_addStabilizer_iff hY_ne, sub_eq_neg_add, add_vadd,
      (hvadd_eq x hx).trans (hvadd_eq a₀ ha₀).symm, ← add_vadd, neg_add_cancel, zero_vadd]
  have h2_le_H : 2 ≤ #H := by
    have hsub : ({0, a₁ - a₀} : Finset G) ⊆ H := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ Finset.zero_mem_addStabilizer hY_ne)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hdiff_mem a₁ ha₁)
    have hnot : (0 : G) ∉ ({a₁ - a₀} : Finset G) := fun h ↦
      hne (sub_eq_zero.mp (Finset.mem_singleton.mp h).symm)
    have hc : #({0, a₁ - a₀} : Finset G) = 2 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
    exact hc ▸ Finset.card_le_card hsub
  have hT_diff : ∀ T ≤ S.erase a₀, T.sum - T.card • a₀ ∈ H := fun T hT ↦ by
    induction T using Multiset.induction_on with
    | empty => simpa using Finset.zero_mem_addStabilizer hY_ne
    | cons t T' ih =>
      have ht : t ∈ S := mem_of_le (erase_le a₀ S) (mem_of_le hT (mem_cons_self t T'))
      have heq : (t ::ₘ T').sum - (t ::ₘ T').card • a₀ = (t - a₀) + (T'.sum - T'.card • a₀) := by
        rw [sum_cons, card_cons, add_nsmul, one_nsmul]; abel
      exact heq ▸ Finset.add_mem_addStabilizer hY_ne (hdiff_mem t ht)
        (ih ((le_cons_self T' t).trans hT))
  have herase_card : (S.erase a₀).card = u := by rw [card_erase_of_mem ha₀, hcard]; rfl
  have hY_biUnion : Y = (Finset.range (u + 1)).biUnion (fun k ↦ (k • a₀) +ᵥ H) := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_vadd_finset, vadd_eq_add]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk, h, hh, hyeq⟩ ↦ ?_⟩
    · obtain ⟨T, hT, rfl⟩ := mem_subsumFinset.mp (herase_sub a₀ ha₀ ▸ hy)
      exact ⟨T.card, Nat.lt_succ_of_le ((card_le_card hT).trans_eq herase_card),
        T.sum - T.card • a₀, hT_diff T hT, add_sub_cancel _ _⟩
    · obtain ⟨T, hT, hTcard⟩ := exists_le_card_eq (S.erase a₀)
        ((Nat.lt_succ_iff.mp hk).trans_eq herase_card.symm)
      have hhd : h + -(T.sum - k • a₀) ∈ H := Finset.add_mem_addStabilizer hY_ne hh
        (Finset.neg_mem_addStabilizer hY_ne (hTcard ▸ hT_diff T hT))
      rw [hH_def, Finset.mem_addStabilizer_iff hY_ne] at hhd
      rw [← hyeq, ← hhd, Finset.mem_vadd_finset]
      exact ⟨T.sum, herase_sub a₀ ha₀ ▸ mem_subsumFinset.mpr ⟨T, hT, rfl⟩,
        by simp only [vadd_eq_add]; abel⟩
  by_cases hpd : (Finset.range (u + 1) : Set ℕ).PairwiseDisjoint (fun k ↦ (k • a₀) +ᵥ H)
  · have hY_ge : (u + 1) * #H = #Y := by
      rw [hY_biUnion, Finset.card_biUnion hpd]; simp [Finset.card_vadd_finset]
    nlinarith
  · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, Finset.mem_range,
      not_forall] at hpd
    obtain ⟨i, hi, j, hj, hij, hnotd⟩ := hpd
    obtain ⟨i', j', hij', hj', hnd⟩ :
        ∃ i' j', i' < j' ∧ j' < u + 1 ∧ ¬ Disjoint ((i' • a₀) +ᵥ H) ((j' • a₀) +ᵥ H) :=
      (lt_or_gt_of_ne hij).elim (fun h ↦ ⟨i, j, h, hj, hnotd⟩)
        (fun h ↦ ⟨j, i, h, hi, fun hd ↦ hnotd hd.symm⟩)
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨h₁, hh₁, hz1eq⟩ := Finset.mem_vadd_finset.mp hz1
    obtain ⟨h₂, hh₂, hz2eq⟩ := Finset.mem_vadd_finset.mp hz2
    simp only [vadd_eq_add] at hz1eq hz2eq; set r := j' - i'
    have hra₀ : r • a₀ ∈ H := by
      have h1 : i' • a₀ + (r • a₀ + h₂) = i' • a₀ + h₁ := by
        rw [← add_assoc, ← add_nsmul, Nat.add_sub_of_le hij'.le, hz2eq, hz1eq]
      exact (show r • a₀ = h₁ + -h₂ by rw [← add_left_cancel h1]; abel) ▸
        Finset.add_mem_addStabilizer hY_ne hh₁ (Finset.neg_mem_addStabilizer hY_ne hh₂)
    have hqra₀ : ∀ q : ℕ, (q * r) • a₀ ∈ H := fun q ↦ by
      rw [mul_comm, mul_nsmul, hH_def, Finset.mem_addStabilizer_iff_mem_stabilizer hY_ne]
      exact (AddAction.stabilizer G Y).nsmul_mem
        ((Finset.mem_addStabilizer_iff_mem_stabilizer hY_ne).mp hra₀) q
    have ha₀_sub : a₀ +ᵥ Y ⊆ Y := fun w hw ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hw
      rw [hY_biUnion, Finset.mem_biUnion] at hy ⊢
      obtain ⟨k, _, hyk⟩ := hy; obtain ⟨h, hh, rfl⟩ := Finset.mem_vadd_finset.mp hyk
      refine ⟨(k + 1) % r, Finset.mem_range.mpr (lt_trans (Nat.mod_lt (k + 1) (by omega))
        (by omega)), Finset.mem_vadd_finset.mpr ⟨((k + 1) / r * r) • a₀ + h,
        Finset.add_mem_addStabilizer hY_ne (hqra₀ ((k + 1) / r)) hh, ?_⟩⟩
      simp only [vadd_eq_add]
      have hdiv : (k + 1) % r + (k + 1) / r * r = k + 1 := by
        have := Nat.div_add_mod (k + 1) r; linarith
      calc ((k + 1) % r) • a₀ + (((k + 1) / r * r) • a₀ + h)
          = ((k + 1) % r + (k + 1) / r * r) • a₀ + h := by rw [← add_assoc, ← add_nsmul]
        _ = a₀ + (k • a₀ + h) := by rw [hdiv, add_nsmul, one_nsmul]; abel
    have ha₀_eq : a₀ +ᵥ Y = Y :=
      Finset.eq_of_subset_of_card_le ha₀_sub (by rw [Finset.card_vadd_finset])
    exact zero_notMem_nonemptySubsumFinset_of_isZeroSumFree hfree
      (by rw [← hvadd_eq a₀ ha₀, ha₀_eq]; exact h0Y)

/-- **Savchev–Chen–Yuan structure theorem in general abelian groups**:
if `S` is a zero-sum-free multiset of cardinality `u ≥ 2` in an abelian group `G` with at most
`2 * u - 2` nonempty subsequence sums, then all elements of `S` are positive multiples of a single
element `a : G` whose multiples `k • a` (`1 ≤ k ≤ X.sum`) are nonzero and constitute the entire
set `S.nonemptySubsumFinset` with cardinality `X.sum`. -/
theorem exists_smul_eq_of_isZeroSumFree_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Multiset G} (hfree : S.IsZeroSumFree) (hcard : 2 ≤ S.card)
    (hsum : #S.nonemptySubsumFinset ≤ 2 * S.card - 2) :
    ∃ (a : G) (X : Multiset ℕ),
      (∀ x ∈ X, 1 ≤ x) ∧ S = X.map (· • a) ∧
      S.nonemptySubsumFinset = (Finset.Icc 1 X.sum).image (· • a) ∧
      X.sum = #S.nonemptySubsumFinset ∧ ∀ k ∈ Finset.Icc 1 X.sum, k • a ≠ 0 := by
  obtain ⟨u, hu, hcard_eq⟩ : ∃ u, 2 ≤ u ∧ S.card = u := ⟨S.card, hcard, rfl⟩
  induction u, hu using Nat.le_induction generalizing S with
  | base =>
    obtain ⟨a₁, a₂, rfl⟩ := card_eq_two.mp hcard_eq
    have ha₁ : a₁ ≠ 0 := by
      simpa using hfree {a₁} (singleton_le.mpr (mem_cons_self _ _)) (singleton_ne_zero _)
    have ha₂ : a₂ ≠ 0 := by
      simpa using hfree {a₂} (singleton_le.mpr (mem_cons_of_mem (mem_singleton_self _)))
        (singleton_ne_zero _)
    have heq : a₁ = a₂ := by
      by_contra hne
      have hsub : ({a₁, a₂, a₁ + a₂} : Finset G) ⊆ (a₁ ::ₘ {a₂}).nonemptySubsumFinset := by
        intro y hy; rw [mem_nonemptySubsumFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨{y}, singleton_le.mpr (mem_cons_self _ _), singleton_ne_zero _, sum_singleton _⟩
        · exact ⟨{y}, singleton_le.mpr (mem_cons_of_mem (mem_singleton_self _)),
            singleton_ne_zero _, sum_singleton _⟩
        · exact ⟨a₁ ::ₘ {a₂}, le_rfl, cons_ne_zero, by simp⟩
      have h1 : a₁ ≠ a₁ + a₂ := fun h ↦ ha₂ (add_left_cancel (a := a₁) (by simpa using h.symm))
      have h2 : a₂ ≠ a₁ + a₂ := fun h ↦ ha₁ (add_right_cancel (b := a₂) (by simpa using h.symm))
      have h3 : #({a₁, a₂, a₁ + a₂} : Finset G) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, h1]),
          Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
      have := Finset.card_le_card hsub; simp at hsum; omega
    subst heq; have hrep : ({a₁, a₁} : Multiset G) = replicate 2 a₁ := by simp [replicate_succ]
    rw [hrep] at hfree ⊢; exact savchevChen_yuan_replicate hfree
  | succ u hu ih =>
    have hsum' : #S.nonemptySubsumFinset ≤ 2 * u := by rw [hcard_eq] at hsum; omega
    by_cases hcase1 : ∃ x ∈ S, #(S.erase x).nonemptySubsumFinset + 2 ≤ #S.nonemptySubsumFinset
    · obtain ⟨x, hx, hdrop⟩ := hcase1
      have hS'_card : (S.erase x).card = u := by rw [card_erase_of_mem hx, hcard_eq]; rfl
      obtain ⟨a, X', hX'_pos, hS'_eq, hS'_nonempty, hX'_sum, hka⟩ :=
        ih (hfree.erase x) (hS'_card ▸ hu) (by rw [hS'_card]; omega) hS'_card
      exact savchevChen_yuan_step_case1 hfree hcard_eq hsum' hx hX'_pos hS'_eq
        hS'_nonempty hX'_sum hka
    · push Not at hcase1
      have hcase2 : ∀ x ∈ S, #S.nonemptySubsumFinset ≤ #(S.erase x).nonemptySubsumFinset + 1 :=
        fun x hx ↦ Nat.lt_succ_iff.mp (hcase1 x hx)
      obtain ⟨a₀, ha₀⟩ :=
        exists_mem_of_ne_zero (s := S) (fun h0 ↦ by rw [h0, card_zero] at hcard_eq; omega)
      by_cases hall : ∀ x ∈ S, x = a₀
      · have hrep : S = replicate (u + 1) a₀ := eq_replicate.mpr ⟨hcard_eq, hall⟩
        rw [hrep] at hfree ⊢; exact savchevChen_yuan_replicate hfree
      · push Not at hall; obtain ⟨a₁, ha₁, hne⟩ := hall
        exact (savchevChen_yuan_case2_contradiction hfree hcard_eq hsum' ha₀ ha₁ hne hcase2).elim

end SavchevChenYuan

end Multiset

/-! ### Savchev–Chen / Yuan theorem in finite abelian and cyclic groups -/

namespace AddCommGroup

private lemma multiset_eq_of_map_eq_of_injOn {α β : Type*} {f : α → β} {s : Set α}
    (hf : Set.InjOn f s) {A B : Multiset α}
    (hA : ∀ x ∈ A, x ∈ s) (hB : ∀ x ∈ B, x ∈ s) (hmap : A.map f = B.map f) : A = B := by
  classical
  ext x
  by_cases hxA : x ∈ A
  · have hxB : x ∈ B := by
      obtain ⟨y, hyB, hfy⟩ := Multiset.mem_map.mp (hmap ▸ Multiset.mem_map_of_mem f hxA)
      exact (hf (hB y hyB) (hA x hxA) hfy) ▸ hyB
    rw [← Multiset.count_map_eq_count f A (hf.mono hA) x hxA,
      ← Multiset.count_map_eq_count f B (hf.mono hB) x hxB, hmap]
  · have hxB : x ∉ B := fun hxB ↦ by
      obtain ⟨y, hyA, hfy⟩ := Multiset.mem_map.mp (hmap.symm ▸ Multiset.mem_map_of_mem f hxB)
      exact hxA ((hf (hA y hyA) (hB x hxB) hfy) ▸ hyA)
    rw [Multiset.count_eq_zero.mpr hxA, Multiset.count_eq_zero.mpr hxB]

/-- **Savchev–Chen / Yuan theorem in finite abelian groups**:
if `G` is a finite abelian group of cardinality `l < 2 * u` and `seq : Fin u → G` is zero-sum-free,
then there exist an element `a : G` of additive order `l` (in particular forcing `G` to be cyclic)
and positive integers `x : Fin u → ℕ` with `∑ i, x i < l` and `seq i = x i • a` for all `i`. -/
theorem savchevChen_yuan {G : Type*} [AddCommGroup G] [Fintype G] {u l : ℕ}
    (hl : Fintype.card G = l) (hu : l < 2 * u) {seq : Fin u → G}
    (hfree : ∀ I : Finset (Fin u), I.Nonempty → ∑ i ∈ I, seq i ≠ 0) :
    ∃ (a : G) (x : Fin u → ℕ),
      addOrderOf a = l ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i < l ∧ ∀ i, seq i = x i • a := by
  classical
  have hcard_pos : 0 < l := hl ▸ Fintype.card_pos
  have hu2 : 2 ≤ u := by
    by_contra hlt; have hu1 : u = 1 := by omega
    subst hu1; have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hfree {0} (Finset.singleton_nonempty 0) (by simp [Subsingleton.elim (seq 0) 0])
  set S : Multiset G := Finset.univ.val.map seq with hS_def
  have hS_free : S.IsZeroSumFree := (Multiset.isZeroSumFree_map_fin_iff seq).mpr hfree
  have hS_card : S.card = u := by simp [hS_def]
  have hS_lt : #S.nonemptySubsumFinset < l := hl ▸ hS_free.card_nonemptySubsumFinset_lt_card
  obtain ⟨a, X, hX_pos, hS_eq, _, hX_sum, hka⟩ :=
    Multiset.exists_smul_eq_of_isZeroSumFree_card_le hS_free (hS_card ▸ hu2)
      (by rw [hS_card]; omega)
  have hX_sum_lt : X.sum < l := hX_sum ▸ hS_lt
  have hu_le_Xsum : u ≤ X.sum :=
    (by simpa [hS_def] using (congrArg Multiset.card hS_eq).symm : X.card = u) ▸
      Multiset.card_le_sum_of_forall_one_le hX_pos
  have hord_pos : 0 < addOrderOf a := (isOfFinAddOrder_of_finite a).addOrderOf_pos
  have hXsum_lt_ord : X.sum < addOrderOf a := by
    by_contra hle
    exact hka (addOrderOf a) (Finset.mem_Icc.mpr ⟨hord_pos, by omega⟩) (addOrderOf_nsmul_eq_zero a)
  have hord_eq : addOrderOf a = l := by
    obtain ⟨q, hq⟩ : addOrderOf a ∣ l := hl ▸ addOrderOf_dvd_card
    have hq1 : q = 1 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq; omega
      · nlinarith
    rw [hq, hq1, mul_one]
  have hinj : Set.InjOn (· • a) (Finset.Icc 1 (l - 1) : Set ℕ) :=
    Multiset.injOn_nsmul_Icc fun k hk h0 ↦ by
      rw [Finset.mem_Icc] at hk
      have := Nat.le_of_dvd (by omega) (hord_eq ▸ addOrderOf_dvd_of_nsmul_eq_zero h0); omega
  have hex : ∀ i : Fin u, ∃ k ∈ X, k • a = seq i := fun i ↦
    Multiset.mem_map.mp (hS_eq ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  choose x hx_mem hx_eq using hex
  have hX_mem : ∀ k ∈ X, k ∈ (Finset.Icc 1 (l - 1) : Set ℕ) := fun k hk ↦ by
    have := Multiset.le_sum_of_mem hk; have := hX_pos k hk
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmap_x : Finset.univ.val.map x = X := by
    refine multiset_eq_of_map_eq_of_injOn hinj (fun k hk ↦ ?_) hX_mem ?_
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk; exact hX_mem (x i) (hx_mem i)
    · rw [Multiset.map_map]; change Finset.univ.val.map (fun i ↦ x i • a) = X.map (· • a)
      rw [show (fun i : Fin u ↦ x i • a) = seq from funext hx_eq]; exact hS_eq
  refine ⟨a, x, hord_eq, fun i ↦ hX_pos (x i) (hx_mem i), ?_, fun i ↦ (hx_eq i).symm⟩
  rw [Finset.sum_eq_multiset_sum, hmap_x]; exact hX_sum_lt

/-- **Savchev–Chen / Yuan theorem in finite abelian groups** (in terms of
`AddCommMonoid.IsZeroSumFree`): if `G` is a finite abelian group of cardinality `l < 2 * u` and
`seq : Fin u → G` satisfies `AddCommMonoid.IsZeroSumFree seq`, then there exist an element
`a : G` of additive order `l` and positive integers `x : Fin u → ℕ` with `∑ i, x i < l` and
`seq i = x i • a` for all `i`. -/
theorem savchevChen_yuan_of_isZeroSumFree {G : Type*} [AddCommGroup G] [Fintype G] {u l : ℕ}
    (hl : Fintype.card G = l) (hu : l < 2 * u) {seq : Fin u → G}
    (hfree : AddCommMonoid.IsZeroSumFree seq) :
    ∃ (a : G) (x : Fin u → ℕ),
      addOrderOf a = l ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i < l ∧ ∀ i, seq i = x i • a :=
  savchevChen_yuan hl hu (AddCommMonoid.isZeroSumFree_iff.mp hfree)

end AddCommGroup

namespace ZMod

/-- **Savchev–Chen / Yuan theorem in `ZMod l`**:
every zero-sum-free sequence `seq : Fin u → ZMod l` with `l < 2 * u` is of the form
`seq i = x i • a` for some generator `a : ZMod l` of additive order `l` and positive integers
`x : Fin u → ℕ` with `∑ i, x i < l`. -/
theorem savchevChen_yuan {l u : ℕ} [NeZero l] (hu : l < 2 * u) {seq : Fin u → ZMod l}
    (hfree : ∀ I : Finset (Fin u), I.Nonempty → ∑ i ∈ I, seq i ≠ 0) :
    ∃ (a : ZMod l) (x : Fin u → ℕ),
      addOrderOf a = l ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i < l ∧ ∀ i, seq i = x i • a :=
  AddCommGroup.savchevChen_yuan (ZMod.card l) hu hfree

/-- **Savchev–Chen / Yuan theorem in `ZMod l`** (in terms of `AddCommMonoid.IsZeroSumFree`). -/
theorem savchevChen_yuan_of_isZeroSumFree {l u : ℕ} [NeZero l] (hu : l < 2 * u)
    {seq : Fin u → ZMod l} (hfree : AddCommMonoid.IsZeroSumFree seq) :
    ∃ (a : ZMod l) (x : Fin u → ℕ),
      addOrderOf a = l ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i < l ∧ ∀ i, seq i = x i • a :=
  ZMod.savchevChen_yuan hu (AddCommMonoid.isZeroSumFree_iff.mp hfree)

/-- **Natural-number congruence form of Savchev–Chen / Yuan in `ZMod l`**:
every zero-sum-free sequence `seq : Fin u → ZMod l` with `l < 2 * u` admits an integer `a` with
`1 ≤ a < l` and `Nat.Coprime a l`, together with positive integers `x : Fin u → ℕ` summing to less
than `l`, such that `seq i = ((a * x i : ℕ) : ZMod l)` for every `i`. -/
theorem savchevChen_yuan_nat {l u : ℕ} [NeZero l] (hu : l < 2 * u) {seq : Fin u → ZMod l}
    (hfree : ∀ I : Finset (Fin u), I.Nonempty → ∑ i ∈ I, seq i ≠ 0) :
    ∃ (a : ℕ) (x : Fin u → ℕ),
      1 ≤ a ∧ a < l ∧ Nat.Coprime a l ∧ (∀ i, 1 ≤ x i) ∧
      ∑ i, x i < l ∧ ∀ i, seq i = ((a * x i : ℕ) : ZMod l) := by
  obtain ⟨g, x, hord, hx_pos, hx_sum, hseq⟩ := ZMod.savchevChen_yuan hu hfree
  have hl_pos : 0 < l := NeZero.pos l; have hu_pos : 0 < u := by omega
  have hl_ge2 : 2 ≤ l := by
    have := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hu_pos⟩ : Fin u))
    have := hx_pos ⟨0, hu_pos⟩; omega
  have hg_ord : l / l.gcd g.val = l := by
    rw [← ZMod.addOrderOf_coe g.val (NeZero.ne l), ZMod.natCast_zmod_val, hord]
  have hcop : Nat.Coprime g.val l := by
    rw [Nat.Coprime, Nat.gcd_comm]; by_contra hne1
    have := Nat.gcd_pos_of_pos_left g.val hl_pos
    have := Nat.div_lt_self hl_pos (show 2 ≤ l.gcd g.val by omega); omega
  have hval_pos : 1 ≤ g.val := by
    by_contra h0; rw [show g.val = 0 by omega, Nat.coprime_zero_left] at hcop; omega
  refine ⟨g.val, x, hval_pos, ZMod.val_lt g, hcop, hx_pos, hx_sum, fun i ↦ ?_⟩
  rw [hseq i, nsmul_eq_mul, Nat.cast_mul, mul_comm, ZMod.natCast_zmod_val]

/-- **Natural-number congruence form of Savchev–Chen / Yuan in `ZMod l`**
(in terms of `AddCommMonoid.IsZeroSumFree`). -/
theorem savchevChen_yuan_nat_of_isZeroSumFree {l u : ℕ} [NeZero l] (hu : l < 2 * u)
    {seq : Fin u → ZMod l} (hfree : AddCommMonoid.IsZeroSumFree seq) :
    ∃ (a : ℕ) (x : Fin u → ℕ),
      1 ≤ a ∧ a < l ∧ Nat.Coprime a l ∧ (∀ i, 1 ≤ x i) ∧
      ∑ i, x i < l ∧ ∀ i, seq i = ((a * x i : ℕ) : ZMod l) :=
  ZMod.savchevChen_yuan_nat hu (AddCommMonoid.isZeroSumFree_iff.mp hfree)

end ZMod

/-! ### Lev's structure theorem for small subset sums -/

namespace Finset

private def prefixSubsum {u : ℕ} (x : Fin u → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin u ↦ j.val < k)).powerset.image (fun I ↦ ∑ j ∈ I, x j)

private def prefixMax {u : ℕ} (x : Fin u → ℕ) (k : ℕ) : ℕ := ∑ j : Fin u with j.val < k, x j

private lemma prefixSubsum_succ {u : ℕ} (x : Fin u → ℕ) {k : ℕ} (hk : k < u) :
    prefixSubsum x (k + 1) = prefixSubsum x k ∪ (x ⟨k, hk⟩ +ᵥ prefixSubsum x k) := by
  ext y
  simp only [prefixSubsum, Finset.mem_union, Finset.mem_vadd_finset, Finset.mem_image,
    Finset.mem_powerset, vadd_eq_add]
  refine ⟨fun ⟨I, hI, hy⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨I, hI, hy⟩ ↦ ⟨I, fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_of_lt (Finset.mem_filter.mp (hI hj)).2⟩,
    hy⟩) (fun ⟨_, ⟨I, hI, hy⟩, hadd⟩ ↦ ?_)⟩
  · by_cases hmem : (⟨k, hk⟩ : Fin u) ∈ I
    · refine Or.inr ⟨∑ j ∈ I.erase ⟨k, hk⟩, x j, ⟨I.erase ⟨k, hk⟩, fun j hj ↦ ?_, rfl⟩,
        (Finset.add_sum_erase I x hmem).trans hy⟩
      have := (Finset.mem_filter.mp (hI (Finset.mem_of_mem_erase hj))).2
      have : j.val ≠ k := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    · refine Or.inl ⟨I, fun j hj ↦ ?_, hy⟩
      have := (Finset.mem_filter.mp (hI hj)).2
      have hjne : j ≠ ⟨k, hk⟩ := fun h ↦ hmem (h ▸ hj)
      have : j.val ≠ k := fun h ↦ hjne (Fin.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
  · have hnot : (⟨k, hk⟩ : Fin u) ∉ I := fun h ↦ by
      have := (Finset.mem_filter.mp (hI h)).2; dsimp at this; omega
    refine ⟨insert ⟨k, hk⟩ I, fun j hj ↦ (Finset.mem_insert.mp hj).elim
      (fun h ↦ h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun hjI ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, Nat.lt_succ_of_lt (Finset.mem_filter.mp (hI hjI)).2⟩),
      by rw [Finset.sum_insert hnot, hy, hadd]⟩

private lemma le_prefixMax_of_mem {u : ℕ} {x : Fin u → ℕ} {k y : ℕ}
    (hy : y ∈ prefixSubsum x k) : y ≤ prefixMax x k := by
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hI)

private lemma prefixMax_mem {u : ℕ} (x : Fin u → ℕ) (k : ℕ) : prefixMax x k ∈ prefixSubsum x k :=
  Finset.mem_image.mpr ⟨Finset.univ.filter (fun j : Fin u ↦ j.val < k),
    Finset.mem_powerset.mpr Subset.rfl, rfl⟩

private lemma card_prefixSubsum_ge {u : ℕ} {x : Fin u → ℕ} (hpos : ∀ i, 1 ≤ x i) :
    ∀ k ≤ u, k + 1 ≤ #(prefixSubsum x k) := fun k hk ↦ by
  induction k with
  | zero => exact Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hk)
    have hnot : prefixMax x k + x ⟨k, hk⟩ ∉ prefixSubsum x k := fun hmem ↦ by
      have := le_prefixMax_of_mem hmem; have := hpos ⟨k, hk⟩; omega
    have hmem : prefixMax x k + x ⟨k, hk⟩ ∈ prefixSubsum x (k + 1) := by
      rw [prefixSubsum_succ x hk, Finset.mem_union]
      exact Or.inr (Finset.mem_vadd_finset.mpr
        ⟨prefixMax x k, prefixMax_mem x k, by simp [add_comm]⟩)
    have hsub : insert (prefixMax x k + x ⟨k, hk⟩) (prefixSubsum x k) ⊆ prefixSubsum x (k + 1) :=
      Finset.insert_subset hmem (by rw [prefixSubsum_succ x hk]; exact Finset.subset_union_left)
    have hc := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at hc; omega

private lemma dvd_sum_nat {α : Type*} {d : ℕ} {I : Finset α} {f : α → ℕ}
    (h : ∀ j ∈ I, d ∣ f j) : d ∣ ∑ j ∈ I, f j := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dvd_add (h a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma lev_dvd_of_card_lt {u : ℕ} (hu : 1 ≤ u) {x : Fin u → ℕ} (hpos : ∀ i, 1 ≤ x i)
    (hmono : Monotone x)
    (hcard : #(Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, x i)) < 2 * u) :
    ∀ i : Fin u, x ⟨0, hu⟩ ∣ x i := by
  set S := Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, x i) with hS_def
  set d := x ⟨0, hu⟩ with hd_def
  by_contra hnot; push Not at hnot
  have hex : ∃ k : ℕ, ∃ hk : k < u, ¬ d ∣ x ⟨k, hk⟩ := let ⟨i, hi⟩ := hnot; ⟨i.val, i.isLt, hi⟩
  classical
  set r := Nat.find hex; obtain ⟨hr, hndvd⟩ := Nat.find_spec hex
  have hmin : ∀ k (hk : k < r), d ∣ x ⟨k, hk.trans hr⟩ := fun k hk ↦
    by_contra fun hnd ↦ Nat.find_min hex hk ⟨hk.trans hr, hnd⟩
  have hr_pos : 1 ≤ r := (Nat.eq_zero_or_pos r).elim (fun hr0 ↦
    (hndvd (by rw [show x ⟨r, hr⟩ = d by rw [hd_def]; congr 1; exact Fin.ext hr0])).elim) id
  have hd_lt_xr : d < x ⟨r, hr⟩ := by
    have hle : d ≤ x ⟨r, hr⟩ := hmono (Fin.mk_le_mk.mpr (Nat.zero_le r))
    have hne : d ≠ x ⟨r, hr⟩ := fun h ↦ hndvd (h ▸ dvd_refl d); omega
  have hPr_dvd : ∀ y ∈ prefixSubsum x r, d ∣ y := fun y hy ↦ by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hy
    exact dvd_sum_nat fun j hj ↦ hmin j.val (Finset.mem_filter.mp (Finset.mem_powerset.mp hI hj)).2
  have hdisj : Disjoint (prefixSubsum x r) (x ⟨r, hr⟩ +ᵥ prefixSubsum x r) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_vadd_finset.mp hy2
      exact hndvd ((Nat.dvd_add_left (hPr_dvd z hz)).mp (hPr_dvd _ hy1))
  have hbase : 2 * (r + 1) ≤ #(prefixSubsum x (r + 1)) := by
    rw [prefixSubsum_succ x hr, Finset.card_union_of_disjoint hdisj, Finset.card_vadd_finset]
    have := card_prefixSubsum_ge hpos r hr.le; omega
  have hstep : ∀ k, r + 1 ≤ k → k ≤ u → 2 * k ≤ #(prefixSubsum x k) := fun k hk1 hk2 ↦ by
    induction k, hk1 using Nat.le_induction with
    | base => exact hbase
    | succ k hk1 ih =>
      have hih := ih (Nat.le_of_succ_le hk2)
      let F := Finset.univ.filter (fun j : Fin u ↦ j.val < k)
      have h0_mem : (⟨0, hu⟩ : Fin u) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hd_le_Mk : d ≤ prefixMax x k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem
      have hMk_sub_mem : prefixMax x k - d ∈ prefixSubsum x k := by
        refine Finset.mem_image.mpr
          ⟨F.erase ⟨0, hu⟩, Finset.mem_powerset.mpr (Finset.erase_subset _ _), ?_⟩
        have hsum_eq := Finset.add_sum_erase F x h0_mem
        change d + ∑ j ∈ F.erase ⟨0, hu⟩, x j = prefixMax x k at hsum_eq; omega
      have hd_lt_xk : d < x ⟨k, hk2⟩ :=
        lt_of_lt_of_le hd_lt_xr (hmono (Fin.mk_le_mk.mpr (by omega)))
      set y₁ := x ⟨k, hk2⟩ + (prefixMax x k - d); set y₂ := x ⟨k, hk2⟩ + prefixMax x k
      have hy₂_gt : y₁ < y₂ := by have := hpos ⟨0, hu⟩; omega
      have hy₁_not : y₁ ∉ prefixSubsum x k := fun h ↦ by have := le_prefixMax_of_mem h; omega
      have hy₂_not : y₂ ∉ prefixSubsum x k := fun h ↦ by have := le_prefixMax_of_mem h; omega
      have hsub : insert y₂ (insert y₁ (prefixSubsum x k)) ⊆ prefixSubsum x (k + 1) := by
        rw [prefixSubsum_succ x hk2]
        exact Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_vadd_finset.mpr
          ⟨prefixMax x k, prefixMax_mem x k, rfl⟩)) (Finset.insert_subset
          (Finset.mem_union_right _ (Finset.mem_vadd_finset.mpr
            ⟨prefixMax x k - d, hMk_sub_mem, rfl⟩)) Finset.subset_union_left)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hy₂_not, Nat.ne_of_gt hy₂_gt]),
        Finset.card_insert_of_notMem hy₁_not] at hc; omega
  have hu_eq : prefixSubsum x u = S := by simp [prefixSubsum, hS_def]
  have := hstep u (Nat.succ_le_of_lt hr) le_rfl; rw [hu_eq] at this; omega

private lemma lev_le_prefix_sum_of_card_lt {u : ℕ} {x : Fin u → ℕ} (hpos : ∀ i, 1 ≤ x i)
    (hmono : Monotone x)
    (hcard : #(Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, x i)) < 2 * u) :
    ∀ (i : ℕ) (hi : i + 1 < u), x ⟨i + 1, hi⟩ ≤ ∑ j : Fin u with j.val ≤ i, x j := fun i hi ↦ by
  set S := Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, x i)
  have hsum_eq : ∑ j : Fin u with j.val ≤ i, x j = prefixMax x (i + 1) :=
    Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]; by_contra hlt; push Not at hlt
  set A := prefixSubsum x (i + 1)
  have hA_card : i + 2 ≤ #A := card_prefixSubsum_ge hpos (i + 1) hi.le
  let J : ℕ → Finset (Fin u) :=
      fun m ↦ Finset.univ.filter (fun j ↦ i + 1 ≤ j.val ∧ j.val < i + 1 + m)
  let t : ℕ → ℕ := fun m ↦ ∑ j ∈ J m, x j
  have ht_step : ∀ m₁ m₂, m₁ < m₂ → m₂ < u - i → t m₁ + prefixMax x (i + 1) < t m₂ :=
    fun m₁ m₂ hm₁₂ hm₂ ↦ by
      let j₀ : Fin u := ⟨i + 1 + m₁, by omega⟩
      have hj₀_in : j₀ ∈ J m₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j₀]; omega⟩
      have hj₀_not : j₀ ∉ J m₁ := fun h ↦ by have := (Finset.mem_filter.mp h).2; simp [j₀] at this
      have hsum_le : x j₀ + t m₁ ≤ t m₂ := by
        have hsub : insert j₀ (J m₁) ⊆ J m₂ := Finset.insert_subset hj₀_in fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1,
            by have := (Finset.mem_filter.mp hj).2.2; omega⟩
        have := Finset.sum_le_sum_of_subset (f := x) hsub; rwa [Finset.sum_insert hj₀_not] at this
      have hxj₀ : x ⟨i + 1, hi⟩ ≤ x j₀ := hmono (Fin.mk_le_mk.mpr (by simp)); omega
  have hbi_sub : (Finset.range (u - i)).biUnion (fun m ↦ t m +ᵥ A) ⊆ S := fun z hz ↦ by
    obtain ⟨m, _, hzm⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hzm
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ha
    have hdisj : Disjoint (J m) I := Finset.disjoint_left.mpr fun j hjJ hjI ↦ by
      have := (Finset.mem_filter.mp hjJ).2.1
      have := (Finset.mem_filter.mp (Finset.mem_powerset.mp hI hjI)).2; omega
    exact Finset.mem_image.mpr
      ⟨J m ∪ I, Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.sum_union hdisj⟩
  have hpd : (Finset.range (u - i) : Set ℕ).PairwiseDisjoint (fun m ↦ t m +ᵥ A) :=
    fun m₁ hm₁ m₂ hm₂ hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨a₁, ha₁, h1⟩ := Finset.mem_vadd_finset.mp hz1
      obtain ⟨a₂, ha₂, h2⟩ := Finset.mem_vadd_finset.mp hz2
      simp only [vadd_eq_add] at h1 h2
      have := le_prefixMax_of_mem ha₁; have := le_prefixMax_of_mem ha₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have := ht_step m₁ m₂ h12 hm₂; omega
      · have := ht_step m₂ m₁ h21 hm₁; omega
  have hge : (u - i) * (i + 2) ≤ #S := by
    have h1 := Finset.card_le_card hbi_sub; rw [Finset.card_biUnion hpd] at h1
    rw [show ∑ m ∈ Finset.range (u - i), #(t m +ᵥ A) = (u - i) * #A by
      simp [Finset.card_vadd_finset]] at h1
    exact le_trans (Nat.mul_le_mul_left (u - i) hA_card) h1
  have : u = (u - i) + i := (Nat.sub_add_cancel (by omega)).symm; nlinarith

/-- **Lev's small subset-sums structure theorem**:
if `x : Fin u → ℕ` (`u ≥ 1`) is a nondecreasing sequence of positive integers with strictly fewer
than `2 * u` distinct subset sums, then `x 0` divides every `x i` and each term `x (i + 1)` is at
most the prefix sum `∑_{j ≤ i} x j`. -/
theorem lev_small_subset_sums {u : ℕ} (hu : 1 ≤ u) {x : Fin u → ℕ} (hpos : ∀ i, 1 ≤ x i)
    (hmono : Monotone x)
    (hcard : #(Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, x i)) < 2 * u) :
    (∀ i : Fin u, x ⟨0, hu⟩ ∣ x i) ∧
      ∀ (i : ℕ) (hi : i + 1 < u), x ⟨i + 1, hi⟩ ≤ ∑ j : Fin u with j.val ≤ i, x j :=
  ⟨lev_dvd_of_card_lt hu hpos hmono hcard, lev_le_prefix_sum_of_card_lt hpos hmono hcard⟩

end Finset

/-! ### Concrete non-vacuity and sharpness witnesses -/

namespace ZMod

/-- Non-vacuity witness for `ZMod.savchevChen_yuan`: in `ZMod 7` (`l = 7 < 2 * 4`), the non-constant
sequence `![2, 2, 4, 2]` is zero-sum-free and admits `a = 2` of additive order `7` with
coefficients `x = ![1, 1, 2, 1]` summing to `5 < 7`. -/
private theorem savchevChen_yuan_witness_seven :
    (∀ I : Finset (Fin 4), I.Nonempty → ∑ i ∈ I, ![(2 : ZMod 7), 2, 4, 2] i ≠ 0) ∧
    ∃ (a : ZMod 7) (x : Fin 4 → ℕ),
      addOrderOf a = 7 ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i < 7 ∧
      ∀ i, ![(2 : ZMod 7), 2, 4, 2] i = x i • a :=
  let hfree : ∀ I : Finset (Fin 4), I.Nonempty → ∑ i ∈ I, ![(2 : ZMod 7), 2, 4, 2] i ≠ 0 := by
    decide
  ⟨hfree, ZMod.savchevChen_yuan (by omega : 7 < 2 * 4) hfree⟩

/-- Sharpness of Savchev–Chen–Yuan at `u = l / 2`: in `ZMod 6`, the length-`3` sequence
`![2, 2, 3]` is zero-sum-free, yet no `a : ZMod 6` admits positive integer coefficients
`x : Fin 3 → ℕ` with `∑ i, x i < 6` and `seq i = x i • a`. -/
theorem savchevChen_yuan_sharp_six :
    (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, ![(2 : ZMod 6), 2, 3] i ≠ 0) ∧
    ¬ ∃ (a : ZMod 6) (x : Fin 3 → ℕ),
      (∀ i, 1 ≤ x i) ∧ ∑ i, x i < 6 ∧ ∀ i, ![(2 : ZMod 6), 2, 3] i = x i • a := by
  refine ⟨by decide, fun ⟨a, x, hx_pos, hx_sum, hseq⟩ ↦ ?_⟩
  have hsum : x 0 + x 1 + x 2 < 6 := by simpa [Fin.sum_univ_three] using hx_sum
  have hx0 := hx_pos 0; have hx1 := hx_pos 1; have hx2 := hx_pos 2
  have hfin : ∃ (a : ZMod 6) (c₀ c₁ c₂ : Fin 3),
      (c₀.val + 1) + (c₁.val + 1) + (c₂.val + 1) < 6 ∧ (2 : ZMod 6) = (c₀.val + 1) • a ∧
      (2 : ZMod 6) = (c₁.val + 1) • a ∧ (3 : ZMod 6) = (c₂.val + 1) • a :=
    ⟨a, ⟨x 0 - 1, by omega⟩, ⟨x 1 - 1, by omega⟩, ⟨x 2 - 1, by omega⟩, by dsimp; omega,
      by dsimp; rw [Nat.sub_add_cancel hx0]; exact hseq 0,
      by dsimp; rw [Nat.sub_add_cancel hx1]; exact hseq 1,
      by dsimp; rw [Nat.sub_add_cancel hx2]; exact hseq 2⟩
  revert hfin; decide

end ZMod

namespace Finset

/-- Sharpness of Lev's theorem at `2 * u` subset sums: for `u = 2`, the sequence `![2, 3]` of
positive integers is nondecreasing, has `4 = 2 * 2` subset sums `{0, 2, 3, 5}`, and fails
`x 0 ∣ x 1`. -/
theorem lev_small_subset_sums_sharp_two :
    (∀ i : Fin 2, 1 ≤ ![(2 : ℕ), 3] i) ∧ Monotone (![(2 : ℕ), 3]) ∧
    #(Finset.univ.powerset.image (fun I : Finset (Fin 2) ↦ ∑ i ∈ I, ![(2 : ℕ), 3] i)) = 2 * 2 ∧
    ¬ (![(2 : ℕ), 3] (0 : Fin 2) ∣ ![(2 : ℕ), 3] (1 : Fin 2)) :=
  ⟨by decide, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, by decide, by decide⟩

end Finset

end
