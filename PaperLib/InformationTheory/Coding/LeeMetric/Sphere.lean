/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.LeeMetric.Basic

/-!
# Radius-1 Lee Spheres, Unit Lee Balls, and Close-Packing Tilings

This module develops unit Lee spheres, Lee-metric balls, integer-to-modular Lee weight bounds,
and Golomb–Welch single-error-correcting sphere-packing tilings on `ι → ZMod q` on top of
`ZMod.leeWeight`, `InformationTheory.Coding.leeNorm`, and `InformationTheory.Coding.leeDist`,
proved under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.Coding.leeSphereOne`: the radius-`1` Lee sphere
  `{0} ∪ {± Pi.single i 1}` in `ι → ZMod q`.
* `PaperLib.InformationTheory.Coding.leeBall'`: the closed Lee-metric ball of radius `r` centered
  at `x : ι → ZMod q`.
* `PaperLib.InformationTheory.Coding.leeSphereOneTilingEquiv`: the Golomb–Welch close-packing
  tiling bijection `C × leeSphereOne ι q ≃ (ι → ZMod q)` for a single-error-correcting additive
  code achieving the sphere-packing bound.

## Main results

* `PaperLib.ZMod.leeWeight_neg_one`, `PaperLib.ZMod.leeWeight_intCast_le_natAbs`,
  `PaperLib.InformationTheory.Coding.leeNorm_single`, and
  `PaperLib.InformationTheory.Coding.leeNorm_intCast_le`: coordinate and integer-reduction Lee
  weight bounds.
* `PaperLib.InformationTheory.Coding.mem_leeSphereOne_iff_leeNorm_le_one` and
  `PaperLib.InformationTheory.Coding.card_leeSphereOne`: exact weight characterization (`2 ≤ q`)
  and sphere volume `2 * Fintype.card ι + 1` (`3 ≤ q`).
* `PaperLib.InformationTheory.Coding.leeBall_one_eq_image_leeSphereOne` and
  `PaperLib.InformationTheory.Coding.disjoint_leeBall_one`: translation correspondence and
  disjointness of closed unit Lee balls at Lee distance at least `3`.
* `PaperLib.InformationTheory.Coding.exists_sdiff_leeSphereOne_of_leeNorm_le_two`,
  `PaperLib.InformationTheory.Coding.card_mul_leeSphereOne_le`, and
  `PaperLib.InformationTheory.Coding.three_le_leeNorm_of_leeSphereOne_add_injective`:
  Golomb–Welch radius-`1` sphere-packing bound and converse minimum-Lee-weight characterization.

## References

* S. W. Golomb and L. R. Welch, "Perfect codes in the Lee metric and the packing of polyominoes",
  *SIAM J. Appl. Math.* 18 (1970), no. 2, 302–317, doi:10.1137/0118025.
* C. Y. Lee, "Some properties of nonbinary error-correcting codes", *IRE Trans. Inform. Theory*
  4 (1958), no. 2, 77–82, doi:10.1109/TIT.1958.1057446.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, doi:10.1007/978-1-4757-6568-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.

## Tags

Lee metric, Lee sphere, Lee ball, Golomb-Welch bound, sphere packing, coding theory
-/

public section

open Finset

namespace PaperLib.ZMod

/-- For `2 ≤ q`, the residue `-1 : ZMod q` has Lee weight `1`. -/
@[simp]
theorem leeWeight_neg_one {q : ℕ} (hq : 2 ≤ q) :
    _root_.ZMod.leeWeight (-1 : _root_.ZMod q) = 1 := by
  have : NeZero q := ⟨by omega⟩
  rw [_root_.ZMod.leeWeight_neg, _root_.ZMod.leeWeight_one hq]

/-- Reduction modulo `q` never increases integer absolute value into Lee weight. -/
theorem leeWeight_intCast_le_natAbs (q : ℕ) (k : ℤ) :
    _root_.ZMod.leeWeight (k : _root_.ZMod q) ≤ k.natAbs := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [_root_.ZMod.leeWeight_def]
  · have : NeZero q := ⟨hq⟩
    have hnat (m : ℕ) : _root_.ZMod.leeWeight ((m : ℤ) : _root_.ZMod q) ≤ m := by
      rw [_root_.ZMod.leeWeight_def]
      exact (min_le_left _ _).trans
        (by simpa using (_root_.ZMod.val_natCast q m) ▸ Nat.mod_le m q)
    rcases Int.natAbs_eq k with hk | hk
    · conv_lhs => rw [hk]
      exact hnat k.natAbs
    · conv_lhs => rw [hk, Int.cast_neg, _root_.ZMod.leeWeight_neg]
      exact hnat k.natAbs

end PaperLib.ZMod

namespace PaperLib.InformationTheory.Coding

open _root_.InformationTheory.Coding

section SingleAndIntCast

/-- The Lee weight of a single-coordinate word `Pi.single i a` equals `ZMod.leeWeight a`. -/
@[simp]
theorem leeNorm_single {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : ZMod q) :
    leeNorm (Pi.single i a : ι → ZMod q) = ZMod.leeWeight a := by
  rw [leeNorm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Componentwise reduction modulo `q` never increases the `ℓ¹` integer norm into `leeNorm`. -/
theorem leeNorm_intCast_le (q : ℕ) {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    leeNorm (fun i ↦ (v i : ZMod q)) ≤ ∑ i : ι, (v i).natAbs := by
  rw [leeNorm_def]
  exact Finset.sum_le_sum fun i _ ↦ PaperLib.ZMod.leeWeight_intCast_le_natAbs q (v i)

end SingleAndIntCast

section LeeSphereAndBall

/-- The radius-`1` Lee sphere (unit Lee ball centered at `0`) in `ι → ZMod q`, defined explicitly
as `{0} ∪ {Pi.single i 1 | i ∈ ι} ∪ {-Pi.single i 1 | i ∈ ι}`. -/
@[expose] def leeSphereOne (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    Finset (ι → ZMod q) :=
  insert 0 ((Finset.univ.image fun i : ι ↦ Pi.single i (1 : ZMod q)) ∪
    (Finset.univ.image fun i : ι ↦ -Pi.single i (1 : ZMod q)))

/-- Definitional unfolding of `PaperLib.InformationTheory.Coding.leeSphereOne`. -/
theorem leeSphereOne_def (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    leeSphereOne ι q =
      insert 0 ((Finset.univ.image fun i : ι ↦ Pi.single i (1 : ZMod q)) ∪
        (Finset.univ.image fun i : ι ↦ -Pi.single i (1 : ZMod q))) :=
  rfl

/-- The zero word belongs to `PaperLib.InformationTheory.Coding.leeSphereOne`. -/
@[simp]
theorem zero_mem_leeSphereOne (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    (0 : ι → ZMod q) ∈ leeSphereOne ι q :=
  Finset.mem_insert_self 0 _

/-- Every positive standard basis vector `Pi.single i 1` belongs to `leeSphereOne`. -/
@[simp]
theorem piSingle_mem_leeSphereOne {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (i : ι) :
    Pi.single i (1 : ZMod q) ∈ leeSphereOne ι q :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Every negative standard basis vector `-Pi.single i 1` belongs to `leeSphereOne`. -/
@[simp]
theorem neg_piSingle_mem_leeSphereOne {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (i : ι) :
    -Pi.single i (1 : ZMod q) ∈ leeSphereOne ι q :=
  Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private lemma eq_one_or_neg_one_of_leeWeight_eq_one {q : ℕ} (hq : 2 ≤ q) {a : ZMod q}
    (ha : ZMod.leeWeight a = 1) : a = 1 ∨ a = -1 := by
  have : NeZero q := ⟨by omega⟩
  have hlt : a.val < q := ZMod.val_lt a
  rw [ZMod.leeWeight_def] at ha
  have hval : a.val = 1 ∨ a.val = q - 1 := by omega
  rcases hval with h1 | hm1
  · left
    apply ZMod.val_injective q
    rw [h1, ZMod.val_one'' (by omega)]
  · right
    apply ZMod.val_injective q
    have h1_ne : (1 : ZMod q) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
      omega
    have hneg1 : (-1 : ZMod q).val = q - 1 := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h h1_ne), ZMod.val_one'' (by omega)]
    rw [hm1, hneg1]

private lemma eq_two_or_neg_two_of_leeWeight_eq_two {q : ℕ} (hq : 2 ≤ q) {a : ZMod q}
    (ha : ZMod.leeWeight a = 2) : a = 2 ∨ a = -2 := by
  have : NeZero q := ⟨by omega⟩
  have hlt : a.val < q := ZMod.val_lt a
  rw [ZMod.leeWeight_def] at ha
  have hq4 : 4 ≤ q := by omega
  have hval : a.val = 2 ∨ a.val = q - 2 := by omega
  rcases hval with h2 | hm2
  · left
    apply ZMod.val_injective q
    rw [h2, show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl, ZMod.val_natCast_of_lt (by omega)]
  · right
    apply ZMod.val_injective q
    have h2_ne : ((2 : ℕ) : ZMod q) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    have hneg2 : (-((2 : ℕ) : ZMod q)).val = q - 2 := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h h2_ne),
        ZMod.val_natCast_of_lt (by omega)]
    simpa [hm2] using hneg2.symm

private lemma eq_piSingle_of_leeNorm_le_leeWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {v : ι → ZMod q} {i : ι}
    (hle : leeNorm v ≤ ZMod.leeWeight (v i)) :
    v = Pi.single i (v i) := by
  have hother : ∀ j : ι, j ≠ i → v j = 0 := by
    intro j hj
    have hsum_split : ZMod.leeWeight (v i) + ZMod.leeWeight (v j) ≤ leeNorm v := by
      rw [leeNorm_def]
      have := Finset.add_sum_erase Finset.univ (fun k ↦ ZMod.leeWeight (v k)) (Finset.mem_univ i)
      have hle2 : ZMod.leeWeight (v j) ≤ ∑ k ∈ Finset.univ.erase i, ZMod.leeWeight (v k) :=
        Finset.single_le_sum (f := fun k ↦ ZMod.leeWeight (v k))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      omega
    have hwj0 : ZMod.leeWeight (v j) = 0 := by omega
    exact ZMod.leeWeight_eq_zero_iff.mp hwj0
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj, hother j hj]

/-- For `2 ≤ q`, a word `v : ι → ZMod q` belongs to `leeSphereOne ι q` if and only if
`leeNorm v ≤ 1`. -/
@[simp]
theorem mem_leeSphereOne_iff_leeNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) (v : ι → ZMod q) :
    v ∈ leeSphereOne ι q ↔ leeNorm v ≤ 1 := by
  have : NeZero q := ⟨by omega⟩
  constructor
  · intro hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        rw [leeNorm_single, ZMod.leeWeight_one hq]
      · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        rw [leeNorm_neg, leeNorm_single, ZMod.leeWeight_one hq]
  · intro hw
    have hw01 : leeNorm v = 0 ∨ leeNorm v = 1 := by omega
    rcases hw01 with hw0 | hw1
    · rw [leeNorm_eq_zero_iff.mp hw0]
      exact zero_mem_leeSphereOne ι q
    · have hex : ∃ i ∈ Finset.univ, ZMod.leeWeight (v i) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum0 : leeNorm v = 0 := by
          rw [leeNorm_def]
          exact Finset.sum_eq_zero hall
        omega
      rcases hex with ⟨i, _, hi⟩
      have hle : ZMod.leeWeight (v i) ≤ leeNorm v := by
        rw [leeNorm_def]
        exact Finset.single_le_sum (f := fun j ↦ ZMod.leeWeight (v j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hwi : ZMod.leeWeight (v i) = 1 := by omega
      have hv_single : v = Pi.single i (v i) :=
        eq_piSingle_of_leeNorm_le_leeWeight (by omega)
      rcases eq_one_or_neg_one_of_leeWeight_eq_one hq hwi with hvi | hvi
      · rw [hv_single, hvi]
        exact piSingle_mem_leeSphereOne q i
      · rw [hv_single, hvi, Pi.single_neg]
        exact neg_piSingle_mem_leeSphereOne q i

/-- For `3 ≤ q`, the radius-`1` Lee sphere in `ι → ZMod q` has exact cardinality
`2 * Fintype.card ι + 1`. -/
theorem card_leeSphereOne (ι : Type*) [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 3 ≤ q) :
    (leeSphereOne ι q).card = 2 * Fintype.card ι + 1 := by
  have : NeZero q := ⟨by omega⟩
  have h1_ne_zero : (1 : ZMod q) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  have h1_ne_neg1 : (1 : ZMod q) ≠ -1 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.neg_val,
      ite_eq_right_iff.mpr (fun hz ↦ absurd hz h1_ne_zero), ZMod.val_one'' (by omega)] at this
    omega
  set sPos : Finset (ι → ZMod q) := Finset.univ.image fun i : ι ↦ Pi.single i (1 : ZMod q)
  set sNeg : Finset (ι → ZMod q) := Finset.univ.image fun i : ι ↦ -Pi.single i (1 : ZMod q)
  have h0_notMem : (0 : ι → ZMod q) ∉ sPos ∪ sNeg := by
    intro h0
    rcases Finset.mem_union.mp h0 with h0 | h0
    · rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
      have := congrFun hi i
      simp [h1_ne_zero] at this
    · rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
      have := congrFun hi i
      simp [h1_ne_zero] at this
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro v hvPos hvNeg
    rcases Finset.mem_image.mp hvPos with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hvNeg with ⟨j, _, hj⟩
    have := congrFun hj i
    rcases eq_or_ne i j with rfl | hij
    · simp [h1_ne_neg1.symm] at this
    · simp [hij, h1_ne_zero.symm] at this
  have hinjPos : Function.Injective (fun i : ι ↦ Pi.single i (1 : ZMod q)) := by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp [hne, h1_ne_zero] at this
  have hinjNeg : Function.Injective (fun i : ι ↦ -Pi.single i (1 : ZMod q)) := by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp [hne, h1_ne_zero] at this
  rw [leeSphereOne_def, Finset.card_insert_of_notMem h0_notMem,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinjPos,
    Finset.card_image_of_injective _ hinjNeg,
    Finset.card_univ]
  omega

/-- The closed Lee-metric ball of radius `r` centered at `x` in `ι → ZMod q` (`[NeZero q]`). -/
@[expose] def leeBall' (ι : Type*) [Fintype ι] [DecidableEq ι] (q r : ℕ) [NeZero q]
    (x : ι → ZMod q) : Finset (ι → ZMod q) :=
  Finset.univ.filter fun y ↦ leeDist x y ≤ r

private theorem leeBall_def (ι : Type*) [Fintype ι] [DecidableEq ι] (q r : ℕ) [NeZero q]
    (x : ι → ZMod q) :
    leeBall' ι q r x = Finset.univ.filter fun y ↦ leeDist x y ≤ r :=
  rfl

/-- Membership characterization for `PaperLib.InformationTheory.Coding.leeBall'`. -/
@[simp]
theorem mem_leeBall_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {q r : ℕ} [NeZero q]
    {x y : ι → ZMod q} :
    y ∈ leeBall' ι q r x ↔ leeDist x y ≤ r := by
  simp [leeBall_def]

/-- Every center `x` belongs to `leeBall' ι q r x`. -/
theorem mem_leeBall_self (ι : Type*) [Fintype ι] [DecidableEq ι] (q r : ℕ) [NeZero q]
    (x : ι → ZMod q) :
    x ∈ leeBall' ι q r x := by
  simp

/-- For `2 ≤ q`, the unit Lee ball centered at `x` is the translate `x + leeSphereOne ι q`. -/
theorem leeBall_one_eq_image_leeSphereOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (x : ι → ZMod q) :
    leeBall' ι q 1 x = (leeSphereOne ι q).image (x + ·) := by
  ext y
  rw [mem_leeBall_iff, Finset.mem_image, leeDist_comm, leeDist_def]
  constructor
  · intro hy
    refine ⟨y - x, (mem_leeSphereOne_iff_leeNorm_le_one hq _).mpr hy, add_sub_cancel x y⟩
  · rintro ⟨s, hs, rfl⟩
    simpa [add_sub_cancel_left] using (mem_leeSphereOne_iff_leeNorm_le_one hq s).mp hs

private theorem card_leeBall_one (ι : Type*) [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (x : ι → ZMod q) :
    (leeBall' ι q 1 x).card = 2 * Fintype.card ι + 1 := by
  rw [leeBall_one_eq_image_leeSphereOne (by omega) x,
    Finset.card_image_of_injective _ (add_right_injective x), card_leeSphereOne ι hq]

/-- Closed unit Lee balls centered at words at Lee distance at least `3` are disjoint. -/
theorem disjoint_leeBall_one {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    {x y : ι → ZMod q} (hxy : 3 ≤ leeDist x y) :
    Disjoint (leeBall' ι q 1 x) (leeBall' ι q 1 y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [mem_leeBall_iff] at hzx hzy
  rw [leeDist_comm] at hzy
  have htri := leeDist_triangle x z y
  omega

end LeeSphereAndBall

section SpherePacking

/-- For `2 ≤ q`, every word `v : ι → ZMod q` with `leeNorm v ≤ 2` is a difference `s₁ - s₂` of
two elements of `leeSphereOne ι q`. -/
theorem exists_sdiff_leeSphereOne_of_leeNorm_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) {v : ι → ZMod q} (hv : leeNorm v ≤ 2) :
    ∃ s₁ ∈ leeSphereOne ι q, ∃ s₂ ∈ leeSphereOne ι q, v = s₁ - s₂ := by
  have : NeZero q := ⟨by omega⟩
  -- Step 1: If some coordinate has Lee weight `2`, then `v` is supported at that coordinate alone.
  by_cases hex2 : ∃ i : ι, 2 ≤ ZMod.leeWeight (v i)
  · obtain ⟨i, hi2⟩ := hex2
    have hle_i : ZMod.leeWeight (v i) ≤ leeNorm v := by
      rw [leeNorm_def]
      exact Finset.single_le_sum (f := fun k ↦ ZMod.leeWeight (v k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hwi : ZMod.leeWeight (v i) = 2 := by omega
    have hv_single : v = Pi.single i (v i) :=
      eq_piSingle_of_leeNorm_le_leeWeight (by omega)
    rcases eq_two_or_neg_two_of_leeWeight_eq_two hq hwi with ha2 | ham2
    · refine ⟨Pi.single i 1, piSingle_mem_leeSphereOne q i,
        -Pi.single i 1, neg_piSingle_mem_leeSphereOne q i, ?_⟩
      rw [hv_single, ha2, sub_neg_eq_add, ← Pi.single_add, one_add_one_eq_two]
    · refine ⟨-Pi.single i 1, neg_piSingle_mem_leeSphereOne q i,
        Pi.single i 1, piSingle_mem_leeSphereOne q i, ?_⟩
      rw [hv_single, ham2, ← neg_add', ← Pi.single_add, one_add_one_eq_two, Pi.single_neg]
  -- Step 2: Otherwise every coordinate lies in `{0, 1, -1}` and the support has size at most `2`.
  · push Not at hex2
    have hunit : ∀ i : ι, v i = 0 ∨ v i = 1 ∨ v i = -1 := by
      intro i
      have hi1 : ZMod.leeWeight (v i) = 0 ∨ ZMod.leeWeight (v i) = 1 := by
        have := hex2 i; omega
      rcases hi1 with h0 | h1
      · exact Or.inl (ZMod.leeWeight_eq_zero_iff.mp h0)
      · exact Or.inr (eq_one_or_neg_one_of_leeWeight_eq_one hq h1)
    let S : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
    have hScard : S.card ≤ 2 := by
      have hle : S.card ≤ leeNorm v := by
        rw [leeNorm_def]
        calc
          S.card = ∑ _i ∈ S, 1 := by simp
          _ ≤ ∑ i ∈ S, ZMod.leeWeight (v i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
            exact Nat.succ_le_of_lt (ZMod.leeWeight_pos_iff.mpr hne)
          _ ≤ ∑ i : ι, ZMod.leeWeight (v i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
    have hsingle_mem : ∀ i : ι, (Pi.single i (v i) : ι → ZMod q) ∈ leeSphereOne ι q := by
      intro i
      rcases hunit i with h0 | h1 | hm1
      · simp [h0]
      · simp [h1]
      · rw [hm1, Pi.single_neg]
        exact neg_piSingle_mem_leeSphereOne q i
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · refine ⟨0, zero_mem_leeSphereOne ι q, 0, zero_mem_leeSphereOne ι q, ?_⟩
      ext i
      have hi : i ∉ S := by rw [Finset.card_eq_zero.mp h0]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    · obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp h1
      refine ⟨(Pi.single i (v i) : ι → ZMod q), hsingle_mem i, 0, zero_mem_leeSphereOne ι q, ?_⟩
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · have hjS : j ∉ S := by rw [hiS]; simp [hj]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
        simp [hj, hjS]
    · obtain ⟨i, j, hij, hijS⟩ := Finset.card_eq_two.mp h2
      have hneg_mem : (Pi.single j (-v j) : ι → ZMod q) ∈ leeSphereOne ι q := by
        rw [Pi.single_neg, mem_leeSphereOne_iff_leeNorm_le_one hq, leeNorm_neg,
          ← mem_leeSphereOne_iff_leeNorm_le_one hq]
        exact hsingle_mem j
      refine ⟨(Pi.single i (v i) : ι → ZMod q), hsingle_mem i,
        (Pi.single j (-v j) : ι → ZMod q), hneg_mem, ?_⟩
      ext k
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hij.symm]
        · have hkS : k ∉ S := by rw [hijS]; simp [hki, hkj]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkS
          simp [hki, hkj, hkS]

/-- Conversely, if `(c, s) ↦ c.1 + s.1` is injective on `C × leeSphereOne ι q` for `2 ≤ q`, then
every nonzero codeword of `C` has Lee weight at least `3`. -/
theorem three_le_leeNorm_of_leeSphereOne_add_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) (C : AddSubgroup (ι → ZMod q))
    (hinj : Function.Injective (fun p : C × leeSphereOne ι q ↦ p.1.val + p.2.val))
    {c : ι → ZMod q} (hc : c ∈ C) (hc0 : c ≠ 0) :
    3 ≤ leeNorm c := by
  by_contra hlt
  have hle : leeNorm c ≤ 2 := by omega
  obtain ⟨s₁, hs₁, s₂, hs₂, hcs⟩ := exists_sdiff_leeSphereOne_of_leeNorm_le_two hq hle
  have heq : ((⟨c, hc⟩ : C), (⟨s₂, hs₂⟩ : leeSphereOne ι q)) =
      ((0 : C), (⟨s₁, hs₁⟩ : leeSphereOne ι q)) := by
    apply hinj
    change c + s₂ = 0 + s₁
    rw [hcs, sub_add_cancel, zero_add]
  exact hc0 (congrArg Subtype.val (Prod.mk.inj heq).1)

private lemma leeSphereOne_add_injective_of_three_le_leeNorm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ℕ} (hq : 2 ≤ q) (C : AddSubgroup (ι → ZMod q))
    (hmin : ∀ c ∈ C, c ≠ 0 → 3 ≤ leeNorm c) :
    Function.Injective (fun p : C × leeSphereOne ι q ↦ p.1.val + p.2.val) := by
  have : NeZero q := ⟨by omega⟩
  rintro ⟨⟨c₁, hc1⟩, ⟨s₁, hs1⟩⟩ ⟨⟨c₂, hc2⟩, ⟨s₂, hs2⟩⟩ heq
  dsimp only at heq
  have hdiff_mem : c₁ - c₂ ∈ C := C.sub_mem hc1 hc2
  have hdiff_eq : c₁ - c₂ = s₂ - s₁ := by
    calc
      c₁ - c₂ = (c₁ + s₁) - (c₂ + s₁) := by abel
      _ = (c₂ + s₂) - (c₂ + s₁) := by rw [heq]
      _ = s₂ - s₁ := by abel
  have hw1 : leeNorm s₁ ≤ 1 := (mem_leeSphereOne_iff_leeNorm_le_one hq s₁).mp hs1
  have hw2 : leeNorm s₂ ≤ 1 := (mem_leeSphereOne_iff_leeNorm_le_one hq s₂).mp hs2
  have hw_le : leeNorm (c₁ - c₂) ≤ 2 := by
    rw [hdiff_eq, sub_eq_add_neg]
    calc
      leeNorm (s₂ + -s₁) ≤ leeNorm s₂ + leeNorm (-s₁) := leeNorm_add_le s₂ (-s₁)
      _ = leeNorm s₂ + leeNorm s₁ := by rw [leeNorm_neg]
      _ ≤ 1 + 1 := Nat.add_le_add hw2 hw1
      _ = 2 := rfl
  have hc_eq : c₁ = c₂ := by
    by_contra hne
    have hge := hmin (c₁ - c₂) hdiff_mem (sub_ne_zero.mpr hne)
    omega
  have hs_eq : s₁ = s₂ := by
    rw [hc_eq] at heq
    exact add_left_cancel heq
  ext i <;> simp [hc_eq, hs_eq]

/-- **Golomb–Welch sphere-packing bound**: if `2 ≤ q` and every nonzero word of an additive code
`C ≤ (ι → ZMod q)` has Lee weight at least `3`, then `Fintype.card C * (leeSphereOne ι q).card
≤ q ^ Fintype.card ι`. -/
theorem card_mul_leeSphereOne_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) (C : AddSubgroup (ι → ZMod q)) [Fintype C]
    (hmin : ∀ c ∈ C, c ≠ 0 → 3 ≤ leeNorm c) :
    Fintype.card C * (leeSphereOne ι q).card ≤ q ^ Fintype.card ι := by
  have : NeZero q := ⟨by omega⟩
  have hle := Fintype.card_le_of_injective _
    (leeSphereOne_add_injective_of_three_le_leeNorm hq C hmin)
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card] using hle

/-- **Golomb–Welch close-packing tiling equivalence**: when `2 ≤ q`, every nonzero word of
`C ≤ (ι → ZMod q)` has Lee weight at least `3`, and `Fintype.card C * (leeSphereOne ι q).card =
q ^ Fintype.card ι`, addition `(c, s) ↦ c.1 + s.1` defines a bijection
`C × leeSphereOne ι q ≃ (ι → ZMod q)`. -/
noncomputable def leeSphereOneTilingEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) (C : AddSubgroup (ι → ZMod q)) [Fintype C]
    (hmin : ∀ c ∈ C, c ≠ 0 → 3 ≤ leeNorm c)
    (hpack : Fintype.card C * (leeSphereOne ι q).card = q ^ Fintype.card ι) :
    C × leeSphereOne ι q ≃ (ι → ZMod q) :=
  have : NeZero q := ⟨by omega⟩
  Equiv.ofBijective (fun p : C × leeSphereOne ι q ↦ p.1.val + p.2.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨leeSphereOne_add_injective_of_three_le_leeNorm hq C hmin, by
        simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card] using hpack⟩)

/-- Evaluation of `PaperLib.InformationTheory.Coding.leeSphereOneTilingEquiv`. -/
@[simp]
theorem leeSphereOneTilingEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 2 ≤ q) (C : AddSubgroup (ι → ZMod q)) [Fintype C]
    (hmin : ∀ c ∈ C, c ≠ 0 → 3 ≤ leeNorm c)
    (hpack : Fintype.card C * (leeSphereOne ι q).card = q ^ Fintype.card ι)
    (p : C × leeSphereOne ι q) :
    leeSphereOneTilingEquiv hq C hmin hpack p = p.1.val + p.2.val := by
  rw [leeSphereOneTilingEquiv, Equiv.ofBijective_apply]

end SpherePacking

section ConcreteWitness

/-- Concrete Lee-ball volume check: the closed radius-`1` Lee ball in `Fin 3 → ZMod 5` centered at
`![1, 2, 3]` has cardinality `7`. -/
theorem card_leeBall_one_fin_three_zmod_five :
    (leeBall' (Fin 3) 5 1 ![1, 2, 3]).card = 7 := by
  simpa using card_leeBall_one (Fin 3) (by decide : 3 ≤ 5) ![1, 2, 3]

/-- Concrete comparison between integer `ℓ¹` weight and modular Lee weight modulo `5`. -/
theorem leeNorm_intCast_witness_zmod_five :
    leeNorm (fun i ↦ ((![4, -1, 7] : Fin 3 → ℤ) i : ZMod 5)) = 4 ∧
      4 ≤ ∑ i : Fin 3, ((![4, -1, 7] : Fin 3 → ℤ) i).natAbs := by
  refine ⟨?_, ?_⟩ <;> decide

end ConcreteWitness

end PaperLib.InformationTheory.Coding

end
