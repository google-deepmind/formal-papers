/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalChambers
import Mathlib.Tactic

/-!
# Classical Type $C$ / $C(m)$ and Type $D$ / $D(k, l)$ Chambers

This module proves unconditional arithmeticity (`GeneralizedDynkinDiagram.IsArithmetic`) under
standard Lean axioms for Heckenberger's classical Type $C$ / $C(m)$ and Type $D$ / $D(k, l)$
generalized Dynkin diagrams (Heckenberger, *Adv. Math.* **220**, 2009, Table C, Rows 7–10) at
arbitrary rank $m \ge 3$ over a field $K$ of characteristic zero.

Working on the even-coordinate-sum sublattice `evenSumSubgroup m ≤ (Fin m → ℤ)` inside `[-2, 2]^m`,
a single signed lattice bicharacter realizes both chain-type (Type $C$) and fork-type (Type $D$)
root bases whose permutation orbits close under Lusztig–Heckenberger reflections.

## Main results

* `PaperLib.NicholsAlgebra.isArithmetic_typeC_super`
* `PaperLib.NicholsAlgebra.isArithmetic_typeD_fork_even`
* `PaperLib.NicholsAlgebra.isArithmetic_typeD_fork_odd`

## References

* I. Heckenberger, *The Weyl groupoid of a Nichols algebra of diagonal type*,
  Invent. Math. **164** (2006), 175–188.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Table C, Rows 7–10.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Even-sum sublattice, signed bicharacter, and root vectors -/

section EvenSumLattice

private lemma bicharMatrix_eq {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i j : I) :
    bicharMatrix χ B i j = χ (B i) (B j) := rfl

private lemma reflectBasis_eq {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i j : I) :
    reflectBasis χ B i j = B j - braidedCartanInt (valMatrix (bicharMatrix χ B)) i j • B i := rfl

private def evenSumSubgroup (m : ℕ) : AddSubgroup (Fin m → ℤ) where
  carrier := {x | Even (∑ a : Fin m, x a)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Even (∑ a : Fin m, (x a + y a)); rw [Finset.sum_add_distrib]; exact hx.add hy
  neg_mem' {x} hx := by
    change Even (∑ a : Fin m, -x a); rw [Finset.sum_neg_distrib]; exact hx.neg

private def halfSum {m : ℕ} (x : evenSumSubgroup m) : ℤ := (∑ a : Fin m, x.val a) / 2

private lemma two_mul_halfSum {m : ℕ} (x : evenSumSubgroup m) :
    2 * halfSum x = ∑ a : Fin m, x.val a := by
  rcases x.property with ⟨k, hk⟩; have hsum : ∑ a : Fin m, x.val a = 2 * k := by omega
  simp only [halfSum, hsum]; omega

private lemma halfSum_add {m : ℕ} (x y : evenSumSubgroup m) :
    halfSum (x + y) = halfSum x + halfSum y := by
  have h1 := two_mul_halfSum (x + y); have h2 := two_mul_halfSum x; have h3 := two_mul_halfSum y
  have h4 : ∑ a : Fin m, (x + y).val a = (∑ a : Fin m, x.val a) + ∑ a : Fin m, y.val a := by
    simpa using Finset.sum_add_distrib (f := x.val) (g := y.val)
  omega

private def evenBox (m : ℕ) : Set (evenSumSubgroup m) :=
  Subtype.val ⁻¹' Set.pi Set.univ fun _ ↦ ({-2, -1, 0, 1, 2} : Set ℤ)

private lemma evenBox_finite (m : ℕ) : (evenBox m).Finite :=
  (Set.Finite.pi fun _ ↦ by simp).preimage Subtype.val_injective.injOn

private lemma mem_evenBox_of_bounds {m : ℕ} {x : evenSumSubgroup m}
    (hx : ∀ a : Fin m, -2 ≤ x.val a ∧ x.val a ≤ 2) : x ∈ evenBox m := by
  intro a _; have ⟨h1, h2⟩ := hx a
  change x.val a = -2 ∨ x.val a = -1 ∨ x.val a = 0 ∨ x.val a = 1 ∨ x.val a = 2; omega

private def signInt (b : Bool) : ℤ := if b then -1 else 1

@[simp] private lemma signInt_false : signInt false = 1 := rfl

@[simp] private lemma signInt_true : signInt true = -1 := rfl

private lemma signInt_not (b : Bool) : signInt (!b) = -signInt b := by cases b <;> rfl

private lemma signInt_mul_self (b : Bool) : signInt b * signInt b = 1 := by cases b <;> rfl

private def cdForm {m : ℕ} (s : Fin m → Bool) (x y : evenSumSubgroup m) : ℤ :=
  -(∑ a : Fin m, if s a then x.val a * y.val a else 0) + 2 * halfSum x * halfSum y -
    ∑ a : Fin m, ∑ b : Fin m, if a < b then x.val a * y.val b else 0

private def cdSign {m : ℕ} (s : Fin m → Bool) (x y : evenSumSubgroup m) : ℤ :=
  (∑ a : Fin m, if s a then x.val a else 0) * (∑ b : Fin m, if s b then y.val b else 0)

private def cdDot {m : ℕ} (s : Fin m → Bool) (x y : evenSumSubgroup m) : ℤ :=
  ∑ a : Fin m, signInt (s a) * (x.val a * y.val a)

private lemma sum_ite_add {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f g : ι → ℤ) :
    (∑ a, if p a then f a + g a else 0) =
      (∑ a, if p a then f a else 0) + ∑ a, if p a then g a else 0 := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

private lemma cdForm_add_left {m : ℕ} (s : Fin m → Bool) (x y z : evenSumSubgroup m) :
    cdForm s (x + y) z = cdForm s x z + cdForm s y z := by
  have h1 : (∑ a : Fin m, if s a then (x.val a + y.val a) * z.val a else 0) =
      (∑ a : Fin m, if s a then x.val a * z.val a else 0) +
      (∑ a : Fin m, if s a then y.val a * z.val a else 0) := by
          simp_rw [add_mul]; exact sum_ite_add ..
  have h2 : (∑ a : Fin m, ∑ b : Fin m, if a < b then (x.val a + y.val a) * z.val b else 0) =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then x.val a * z.val b else 0) +
      (∑ a : Fin m, ∑ b : Fin m, if a < b then y.val a * z.val b else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [add_mul]; exact sum_ite_add ..
  simp only [cdForm, AddSubgroup.coe_add, Pi.add_apply, halfSum_add, h1, h2]; ring

private lemma cdForm_add_right {m : ℕ} (s : Fin m → Bool) (x y z : evenSumSubgroup m) :
    cdForm s x (y + z) = cdForm s x y + cdForm s x z := by
  have h1 : (∑ a : Fin m, if s a then x.val a * (y.val a + z.val a) else 0) =
      (∑ a : Fin m, if s a then x.val a * y.val a else 0) +
      (∑ a : Fin m, if s a then x.val a * z.val a else 0) := by
          simp_rw [mul_add]; exact sum_ite_add ..
  have h2 : (∑ a : Fin m, ∑ b : Fin m, if a < b then x.val a * (y.val b + z.val b) else 0) =
      (∑ a : Fin m, ∑ b : Fin m, if a < b then x.val a * y.val b else 0) +
      (∑ a : Fin m, ∑ b : Fin m, if a < b then x.val a * z.val b else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [mul_add]; exact sum_ite_add ..
  simp only [cdForm, AddSubgroup.coe_add, Pi.add_apply, halfSum_add, h1, h2]; ring

private lemma cdSign_add_left {m : ℕ} (s : Fin m → Bool) (x y z : evenSumSubgroup m) :
    cdSign s (x + y) z = cdSign s x z + cdSign s y z := by
  simp only [cdSign, AddSubgroup.coe_add, Pi.add_apply, sum_ite_add]; ring

private lemma cdSign_add_right {m : ℕ} (s : Fin m → Bool) (x y z : evenSumSubgroup m) :
    cdSign s x (y + z) = cdSign s x y + cdSign s x z := by
  simp only [cdSign, AddSubgroup.coe_add, Pi.add_apply, sum_ite_add]; ring

private lemma cdForm_add_symm {m : ℕ} (s : Fin m → Bool) (x y : evenSumSubgroup m) :
    cdForm s x y + cdForm s y x = cdDot s x y := by
  have hprod : 4 * halfSum x * halfSum y = ∑ a : Fin m, ∑ b : Fin m, x.val a * y.val b := by
    calc 4 * halfSum x * halfSum y = (2 * halfSum x) * (2 * halfSum y) := by ring
      _ = (∑ a : Fin m, x.val a) * (∑ b : Fin m, y.val b) := by
          rw [two_mul_halfSum, two_mul_halfSum]
      _ = ∑ a : Fin m, ∑ b : Fin m, x.val a * y.val b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  have hswap : (∑ a : Fin m, ∑ b : Fin m, if a < b then y.val a * x.val b else 0) =
      ∑ a : Fin m, ∑ b : Fin m, if b < a then x.val a * y.val b else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  have hdiag : (∑ a : Fin m, ∑ b : Fin m, x.val a * y.val b) -
      (∑ a : Fin m, ∑ b : Fin m, if a < b then x.val a * y.val b else 0) -
      (∑ a : Fin m, ∑ b : Fin m, if b < a then x.val a * y.val b else 0) =
      ∑ a : Fin m, x.val a * y.val a := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; rcases lt_or_gt_of_ne hba with h | h <;> simp [h, not_lt.mpr h.le]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hcomm : (∑ a : Fin m, if s a then y.val a * x.val a else 0) =
      ∑ a : Fin m, if s a then x.val a * y.val a else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  have hdot : (∑ a : Fin m, x.val a * y.val a) -
      2 * (∑ a : Fin m, if s a then x.val a * y.val a else 0) = cdDot s x y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; cases s a; · simp [signInt]
    · simp [signInt]; ring
  unfold cdForm; rw [hcomm, hswap]; linarith

private lemma cdDot_comm {m : ℕ} (s : Fin m → Bool) (x y : evenSumSubgroup m) :
    cdDot s x y = cdDot s y x := Finset.sum_congr rfl fun a _ ↦ by ring

private def cdBichar {K : Type*} [CommRing K] {m : ℕ} (q : Kˣ) (s : Fin m → Bool) :
    LatticeBicharacter (evenSumSubgroup m) Kˣ where
  toFun x y := q ^ cdForm s x y * (-1 : Kˣ) ^ cdSign s x y
  map_add_left' x y z := by simp only [cdForm_add_left, cdSign_add_left, zpow_add]; ac_rfl
  map_add_right' x y z := by simp only [cdForm_add_right, cdSign_add_right, zpow_add]; ac_rfl

private lemma neg_one_zpow_two_mul {K : Type*} [CommRing K] (k : ℤ) :
    (-1 : Kˣ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : Kˣ) ^ (2 : ℤ) = 1 by simp [zpow_ofNat], one_zpow]

private lemma cdBichar_symm {K : Type*} [CommRing K] {m : ℕ} (q : Kˣ) (s : Fin m → Bool)
    (x y : evenSumSubgroup m) : cdBichar q s x y * cdBichar q s y x = q ^ cdDot s x y := by
  change (q ^ cdForm s x y * (-1 : Kˣ) ^ cdSign s x y) *
    (q ^ cdForm s y x * (-1 : Kˣ) ^ cdSign s y x) = q ^ cdDot s x y
  have hsc : cdSign s y x = cdSign s x y := by simp only [cdSign, mul_comm]
  calc (q ^ cdForm s x y * (-1 : Kˣ) ^ cdSign s x y) *
        (q ^ cdForm s y x * (-1 : Kˣ) ^ cdSign s y x)
      = (q ^ cdForm s x y * q ^ cdForm s y x) *
        ((-1 : Kˣ) ^ cdSign s x y * (-1 : Kˣ) ^ cdSign s y x) := by ac_rfl
    _ = q ^ (cdForm s x y + cdForm s y x) * (-1 : Kˣ) ^ (cdSign s x y + cdSign s y x) := by
        rw [← zpow_add, ← zpow_add]
    _ = q ^ cdDot s x y := by rw [cdForm_add_symm, hsc, ← two_mul, neg_one_zpow_two_mul, mul_one]

private lemma neg_one_ne_one_units {K : Type*} [Field K] [CharZero K] : (-1 : Kˣ) ≠ 1 := by
  intro h; have hval : (-1 : K) = 1 := by simpa using congrArg Units.val h
  exact two_ne_zero (by linear_combination -hval : (2 : K) = 0)

private lemma ne_one_of_sq_ne_one {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    q ≠ 1 := fun h ↦ hq2 (by simp [h])

private lemma sq_ne_one_units {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    q ^ 2 ≠ 1 := fun h ↦ hq2 (by simpa using congrArg Units.val h)

private lemma ne_inv_of_sq_ne_one {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    q ≠ q⁻¹ := fun h ↦ sq_ne_one_units hq2 (by simpa [sq] using (eq_inv_iff_mul_eq_one.mp h))

private def rootPair {m : ℕ} (a b : Fin m) (sa sb : Bool) : evenSumSubgroup m :=
  ⟨fun k ↦ (if k = a then signInt sa else 0) + (if k = b then signInt sb else 0), by
    change Even (∑ k : Fin m,
      ((if k = a then signInt sa else 0) + (if k = b then signInt sb else 0)))
    rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases sa <;> cases sb <;> decide⟩

private def rootDouble {m : ℕ} (a : Fin m) (sa : Bool) : evenSumSubgroup m :=
  ⟨fun k ↦ if k = a then 2 * signInt sa else 0, by
    change Even (∑ k : Fin m, if k = a then 2 * signInt sa else 0)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact ⟨signInt sa, by ring⟩⟩

section RootAlgebra
variable {m : ℕ}
private lemma rootPair_apply (a b : Fin m) (sa sb : Bool) (k : Fin m) :
    (rootPair a b sa sb).val k =
      (if k = a then signInt sa else 0) + (if k = b then signInt sb else 0) := rfl

private lemma rootDouble_apply (a : Fin m) (sa : Bool) (k : Fin m) :
    (rootDouble a sa).val k = if k = a then 2 * signInt sa else 0 := rfl

private lemma rootPair_mem_evenBox (a b : Fin m) (sa sb : Bool) :
    rootPair a b sa sb ∈ evenBox m := mem_evenBox_of_bounds fun k ↦ by
  rw [rootPair_apply]; cases sa <;> cases sb <;> simp only [signInt] <;> split_ifs <;> omega

private lemma rootDouble_mem_evenBox (a : Fin m) (sa : Bool) :
    rootDouble a sa ∈ evenBox m := mem_evenBox_of_bounds fun k ↦ by
  rw [rootDouble_apply]; cases sa <;> simp only [signInt] <;> split_ifs <;> omega

private lemma rootPair_sub_two_smul (a b : Fin m) (sa sb : Bool) :
    rootPair a b sa sb - (2 : ℤ) • rootPair a b sa sb = rootPair b a (!sb) (!sa) := by
  ext k; simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, rootPair_apply, signInt_not]; split_ifs <;> ring

private lemma rootPair_add_cancel (a b c : Fin m) (sa sb sc : Bool) :
    rootPair b c sb sc + rootPair a b sa (!sb) = rootPair a c sa sc := by
  ext k; simp only [AddSubgroup.coe_add, Pi.add_apply, rootPair_apply, signInt_not]
  split_ifs <;> ring

private lemma rootPair_add_cancel_left (a b c : Fin m) (sa sb sc : Bool) :
    rootPair a b sa (!sb) + rootPair b c sb sc = rootPair a c sa sc := by
  rw [add_comm]; exact rootPair_add_cancel a b c sa sb sc

private lemma rootPair_add_sym (a b : Fin m) (sa sb : Bool) :
    rootPair a b sa sb + rootPair a b sa (!sb) = rootDouble a sa := by
  ext k; simp only [AddSubgroup.coe_add, Pi.add_apply, rootPair_apply, rootDouble_apply,
    signInt_not]; split_ifs <;> ring

private lemma rootPair_add_double (a b : Fin m) (sa sb : Bool) :
    rootPair a b sa (!sb) + rootDouble b sb = rootPair a b sa sb := by
  ext k; simp only [AddSubgroup.coe_add, Pi.add_apply, rootPair_apply, rootDouble_apply,
    signInt_not]; split_ifs <;> ring

private lemma rootDouble_add_pair (a b : Fin m) (sa sb : Bool) :
    rootDouble b sb + rootPair a b sa (!sb) = rootPair b a sb sa := by
  ext k; simp only [AddSubgroup.coe_add, Pi.add_apply, rootPair_apply, rootDouble_apply,
    signInt_not]; split_ifs <;> ring

private lemma rootDouble_add_two_pair (a b : Fin m) (sa sb : Bool) :
    rootDouble b sb + (2 : ℤ) • rootPair a b sa (!sb) = rootDouble a sa := by
  ext k; simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, rootPair_apply, rootDouble_apply, signInt_not]; split_ifs <;> ring

private lemma rootDouble_sub_two_smul (a : Fin m) (sa : Bool) :
    rootDouble a sa - (2 : ℤ) • rootDouble a sa = rootDouble a (!sa) := by
  ext k; simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, rootDouble_apply, signInt_not]; split_ifs <;> ring

private lemma rootPair_comm (a b : Fin m) (sa sb : Bool) :
    rootPair a b sa sb = rootPair b a sb sa := by ext k; simp only [rootPair_apply]; ring
end RootAlgebra

private lemma sum_ite_mul_ite {m : ℕ} (f : Fin m → ℤ) (a b : Fin m) (u v : ℤ) :
    (∑ k : Fin m, f k * ((if k = a then u else 0) * (if k = b then v else 0))) =
      if a = b then f a * (u * v) else 0 := by
  rw [Finset.sum_eq_single a]; · simp
  · intro k _ hka; simp [hka]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma cdDot_rootPair_rootPair {m : ℕ} (s : Fin m → Bool)
    (a b c d : Fin m) (sa sb sc sd : Bool) :
    cdDot s (rootPair a b sa sb) (rootPair c d sc sd) =
      (if a = c then signInt (s a) * (signInt sa * signInt sc) else 0) +
      (if a = d then signInt (s a) * (signInt sa * signInt sd) else 0) +
      (if b = c then signInt (s b) * (signInt sb * signInt sc) else 0) +
      (if b = d then signInt (s b) * (signInt sb * signInt sd) else 0) := by
  unfold cdDot
  have hrew : ∀ k : Fin m,
      signInt (s k) * ((rootPair a b sa sb).val k * (rootPair c d sc sd).val k) =
      signInt (s k) * ((if k = a then signInt sa else 0) * (if k = c then signInt sc else 0)) +
      signInt (s k) * ((if k = a then signInt sa else 0) * (if k = d then signInt sd else 0)) +
      signInt (s k) * ((if k = b then signInt sb else 0) * (if k = c then signInt sc else 0)) +
      signInt (s k) * ((if k = b then signInt sb else 0) * (if k = d then signInt sd else 0)) :=
    fun k ↦ by rw [rootPair_apply, rootPair_apply]; ring
  simp_rw [hrew, Finset.sum_add_distrib, sum_ite_mul_ite]

private lemma cdDot_rootPair_rootDouble {m : ℕ} (s : Fin m → Bool)
    (a b c : Fin m) (sa sb sc : Bool) :
    cdDot s (rootPair a b sa sb) (rootDouble c sc) =
      (if a = c then signInt (s a) * (signInt sa * (2 * signInt sc)) else 0) +
      (if b = c then signInt (s b) * (signInt sb * (2 * signInt sc)) else 0) := by
  unfold cdDot
  have hrew : ∀ k : Fin m,
      signInt (s k) * ((rootPair a b sa sb).val k * (rootDouble c sc).val k) =
      signInt (s k) * ((if k = a then signInt sa else 0) * (if k = c then 2 * signInt sc else 0)) +
      signInt (s k) * ((if k = b then signInt sb else 0) * (if k = c then 2 * signInt sc else 0)) :=
    fun k ↦ by rw [rootPair_apply, rootDouble_apply]; ring
  simp_rw [hrew, Finset.sum_add_distrib, sum_ite_mul_ite]

section DotShort
variable {m : ℕ} (s : Fin m → Bool)
private lemma cdDot_pair_disj {a b c d : Fin m} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (sa sb sc sd : Bool) :
    cdDot s (rootPair a b sa sb) (rootPair c d sc sd) = 0 := by
  rw [cdDot_rootPair_rootPair]; simp [hac, had, hbc, hbd]

private lemma cdDot_pair_adj {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (sa sb sc : Bool) :
    cdDot s (rootPair a b sa (!sb)) (rootPair b c sb sc) = -signInt (s b) := by
  rw [cdDot_rootPair_rootPair]; simp [hab, hbc, hac, signInt_not, signInt_mul_self]

private lemma cdDot_pair_same {a b : Fin m} (hab : a ≠ b) (sa sb : Bool) :
    cdDot s (rootPair a b sa (!sb)) (rootPair a b sa sb) = signInt (s a) - signInt (s b) := by
  rw [cdDot_rootPair_rootPair]
  simp [hab, Ne.symm hab, signInt_not, signInt_mul_self, sub_eq_add_neg]

private lemma cdDot_pair_double_disj {a b c : Fin m} (hac : a ≠ c) (hbc : b ≠ c)
    (sa sb sc : Bool) : cdDot s (rootPair a b sa sb) (rootDouble c sc) = 0 := by
  rw [cdDot_rootPair_rootDouble]; simp [hac, hbc]

private lemma cdDot_pair_double_hit {a b : Fin m} (hab : a ≠ b) (sa sb : Bool) :
    cdDot s (rootPair a b sa (!sb)) (rootDouble b sb) = -2 * signInt (s b) := by
  rw [cdDot_rootPair_rootDouble]; simp only [hab, ↓reduceIte, zero_add, signInt_not]
  calc signInt (s b) * (-signInt sb * (2 * signInt sb))
      = -2 * signInt (s b) * (signInt sb * signInt sb) := by ring
    _ = -2 * signInt (s b) := by rw [signInt_mul_self, mul_one]
end DotShort

private lemma cdBichar_rootPair_self {K : Type*} [CommRing K] {m : ℕ} (q : Kˣ) (s : Fin m → Bool)
    {a b : Fin m} (hab : a ≠ b) (sa sb : Bool) :
    cdBichar q s (rootPair a b sa sb) (rootPair a b sa sb) =
      if s a = s b then (if s a then q⁻¹ else q) else -1 := by
  have hdot : cdDot s (rootPair a b sa sb) (rootPair a b sa sb) =
      signInt (s a) + signInt (s b) := by
    rw [cdDot_rootPair_rootPair]; simp [hab, Ne.symm hab, signInt_mul_self]
  have h2f : 2 * cdForm s (rootPair a b sa sb) (rootPair a b sa sb) =
      signInt (s a) + signInt (s b) := by
    have := cdForm_add_symm s (rootPair a b sa sb) (rootPair a b sa sb); omega
  have hsum : (∑ k : Fin m, if s k then (rootPair a b sa sb).val k else 0) =
      (if s a then signInt sa else 0) + (if s b then signInt sb else 0) := by
    have hsplit : ∀ k : Fin m, (if s k then (rootPair a b sa sb).val k else 0) =
        (if k = a then (if s a then signInt sa else 0) else 0) +
        (if k = b then (if s b then signInt sb else 0) else 0) := fun k ↦ by
      rw [rootPair_apply]; by_cases hka : k = a
      · subst hka; simp [hab]
      · by_cases hkb : k = b; · subst hkb; simp [hka]
        · simp [hka, hkb]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  change q ^ cdForm s (rootPair a b sa sb) (rootPair a b sa sb) *
      (-1 : Kˣ) ^ cdSign s (rootPair a b sa sb) (rootPair a b sa sb) = _
  simp only [cdSign, hsum]
  cases hsa : s a <;> cases hsb : s b
  · simp [(by simp [hsa, hsb] at h2f; omega : cdForm s _ _ = 1)]
  · simp [(by simp [hsa, hsb] at h2f; omega : cdForm s _ _ = 0), signInt_mul_self]
  · simp [(by simp [hsa, hsb] at h2f; omega : cdForm s _ _ = 0), signInt_mul_self]
  · have hev : ∃ k : ℤ, (signInt sa + signInt sb) * (signInt sa + signInt sb) = 2 * k := by
      cases sa <;> cases sb <;> [exact ⟨2, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨0, by decide⟩; exact ⟨2, by decide⟩]
    rcases hev with ⟨k, hk⟩
    have hf : cdForm s (rootPair a b sa sb) (rootPair a b sa sb) = -1 := by
      simp [hsa, hsb] at h2f; omega
    simp [hf, hk, neg_one_zpow_two_mul]

private lemma cdBichar_rootDouble_self {K : Type*} [CommRing K] {m : ℕ} (q : Kˣ) (s : Fin m → Bool)
    (a : Fin m) (sa : Bool) :
    cdBichar q s (rootDouble a sa) (rootDouble a sa) = if s a then q⁻¹ ^ 2 else q ^ 2 := by
  have hdot : cdDot s (rootDouble a sa) (rootDouble a sa) = 4 * signInt (s a) := by
    unfold cdDot; rw [Finset.sum_eq_single a]
    · rw [rootDouble_apply]; simp only [↓reduceIte]
      calc signInt (s a) * (2 * signInt sa * (2 * signInt sa))
          = 4 * signInt (s a) * (signInt sa * signInt sa) := by ring
        _ = 4 * signInt (s a) := by rw [signInt_mul_self, mul_one]
    · intro k _ hka; rw [rootDouble_apply]; simp [hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hf : cdForm s (rootDouble a sa) (rootDouble a sa) = 2 * signInt (s a) := by
    have := cdForm_add_symm s (rootDouble a sa) (rootDouble a sa); omega
  have hsum : (∑ k : Fin m, if s k then (rootDouble a sa).val k else 0) =
      if s a then 2 * signInt sa else 0 := by
    rw [Finset.sum_eq_single a]; · rw [rootDouble_apply]; simp
    · intro k _ hka; rw [rootDouble_apply]; simp [hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  change q ^ cdForm s (rootDouble a sa) (rootDouble a sa) *
      (-1 : Kˣ) ^ cdSign s (rootDouble a sa) (rootDouble a sa) = _
  simp only [cdSign, hsum, hf]
  cases s a; · simp
  · have h4 : (2 * signInt sa) * (2 * signInt sa) = 2 * (2 * (signInt sa * signInt sa)) := by ring
    simp [h4, neg_one_zpow_two_mul, zpow_neg, inv_pow]

private lemma isAdmissibleAt_bicharMatrix_comp {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (σ : I ≃ I) (i j : I) :
    IsAdmissibleAt (valMatrix (bicharMatrix χ (B ∘ σ))) i j ↔
      IsAdmissibleAt (valMatrix (bicharMatrix χ B)) (σ i) (σ j) := by
  have hsf : ∀ n : ℕ, serreFactor (valMatrix (bicharMatrix χ (B ∘ σ))) i j n =
      serreFactor (valMatrix (bicharMatrix χ B)) (σ i) (σ j) n := fun n ↦ by
    simp [serreFactor_def, mutualBraiding_def, valMatrix_apply, bicharMatrix_eq]
  simp only [isAdmissibleAt_iff, hsf, σ.injective.eq_iff]

end EvenSumLattice

/-! ### 2. Chain and fork chamber bases and reflection closure -/

section ChainAndForkChambers

private def idxLast {m : ℕ} (hm : 3 ≤ m) : Fin m := ⟨m - 1, by omega⟩

private def idxPen {m : ℕ} (hm : 3 ≤ m) : Fin m := ⟨m - 2, by omega⟩

private def idxBr {m : ℕ} (hm : 3 ≤ m) : Fin m := ⟨m - 3, by omega⟩

@[simp] private lemma idxLast_val {m : ℕ} (hm : 3 ≤ m) : (idxLast hm).val = m - 1 := rfl

@[simp] private lemma idxPen_val {m : ℕ} (hm : 3 ≤ m) : (idxPen hm).val = m - 2 := rfl

@[simp] private lemma idxBr_val {m : ℕ} (hm : 3 ≤ m) : (idxBr hm).val = m - 3 := rfl

private lemma idxPen_ne_idxLast {m : ℕ} (hm : 3 ≤ m) : idxPen hm ≠ idxLast hm := by
  simp [Fin.ext_iff]; omega

private def cdChainBasis {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    Fin m → evenSumSubgroup m := fun k ↦
  if hk : k.val < m - 1 then
    rootPair (π k) (π ⟨k.val + 1, by omega⟩) (τ k) (!(τ ⟨k.val + 1, by omega⟩))
  else rootDouble (π (idxLast hm)) (τ (idxLast hm))

private def cdForkBasis {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    Fin m → evenSumSubgroup m := fun k ↦
  if hk : k.val < m - 1 then
    rootPair (π k) (π ⟨k.val + 1, by omega⟩) (τ k) (!(τ ⟨k.val + 1, by omega⟩))
  else rootPair (π (idxPen hm)) (π (idxLast hm)) (τ (idxPen hm)) (τ (idxLast hm))

section BasisAccessors
variable {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
private lemma cdChainBasis_lt {k : Fin m} (hk : k.val < m - 1) : cdChainBasis hm π τ k =
    rootPair (π k) (π ⟨k.val + 1, by omega⟩) (τ k) (!(τ ⟨k.val + 1, by omega⟩)) := by
  simp [cdChainBasis, hk]

private lemma cdChainBasis_last :
    cdChainBasis hm π τ (idxLast hm) = rootDouble (π (idxLast hm)) (τ (idxLast hm)) := by
  simp [cdChainBasis]

private lemma cdChainBasis_pen : cdChainBasis hm π τ (idxPen hm) =
    rootPair (π (idxPen hm)) (π (idxLast hm)) (τ (idxPen hm)) (!(τ (idxLast hm))) := by
  rw [cdChainBasis_lt hm π τ (by simp; omega),
    show (⟨(idxPen hm).val + 1, by simp; omega⟩ : Fin m) = idxLast hm from Fin.ext (by simp; omega)]

private lemma cdForkBasis_lt {k : Fin m} (hk : k.val < m - 1) : cdForkBasis hm π τ k =
    rootPair (π k) (π ⟨k.val + 1, by omega⟩) (τ k) (!(τ ⟨k.val + 1, by omega⟩)) := by
  simp [cdForkBasis, hk]

private lemma cdForkBasis_last : cdForkBasis hm π τ (idxLast hm) =
    rootPair (π (idxPen hm)) (π (idxLast hm)) (τ (idxPen hm)) (τ (idxLast hm)) := by
  simp [cdForkBasis]

private lemma cdForkBasis_pen : cdForkBasis hm π τ (idxPen hm) =
    rootPair (π (idxPen hm)) (π (idxLast hm)) (τ (idxPen hm)) (!(τ (idxLast hm))) := by
  rw [cdForkBasis_lt hm π τ (by simp; omega),
    show (⟨(idxPen hm).val + 1, by simp; omega⟩ : Fin m) = idxLast hm from Fin.ext (by simp; omega)]

private lemma cdForkBasis_br : cdForkBasis hm π τ (idxBr hm) =
    rootPair (π (idxBr hm)) (π (idxPen hm)) (τ (idxBr hm)) (!(τ (idxPen hm))) := by
  rw [cdForkBasis_lt hm π τ (by simp; omega),
    show (⟨(idxBr hm).val + 1, by simp; omega⟩ : Fin m) = idxPen hm from Fin.ext (by simp; omega)]
end BasisAccessors

private lemma cdForkBasis_update_last {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) :
    cdForkBasis hm π (Function.update τ (idxLast hm) (!(τ (idxLast hm)))) =
      cdForkBasis hm π τ ∘ Equiv.swap (idxPen hm) (idxLast hm) := by
  funext k; have hab := idxPen_ne_idxLast hm
  by_cases hk : k.val < m - 2
  · have hka : k ≠ idxPen hm := by simp [Fin.ext_iff]; omega
    have hkb : k ≠ idxLast hm := by simp [Fin.ext_iff]; omega
    have hkn : (⟨k.val + 1, by omega⟩ : Fin m) ≠ idxLast hm := by simp [Fin.ext_iff]; omega
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hkb,
      cdForkBasis_lt hm _ _ (by omega : k.val < m - 1), Function.update_of_ne hkb,
      Function.update_of_ne hkn]
  · by_cases hkeq : k = idxPen hm
    · subst hkeq; rw [Function.comp_apply, Equiv.swap_apply_left, cdForkBasis_pen, cdForkBasis_last]
      simp [Function.update_of_ne hab]
    · have hkval : k.val ≠ m - 2 := fun h ↦ hkeq (Fin.ext h)
      have hkb : k = idxLast hm := Fin.ext (by have := k.isLt; simp; omega); subst hkb
      rw [Function.comp_apply, Equiv.swap_apply_right, cdForkBasis_last, cdForkBasis_pen]
      simp [Function.update_of_ne hab]

private lemma cdForkBasis_comp_swap_last {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) :
    cdForkBasis hm π τ =
      cdForkBasis hm π (Function.update τ (idxLast hm) (!(τ (idxLast hm)))) ∘
        Equiv.swap (idxPen hm) (idxLast hm) := by
  funext k
  simpa using (congrFun (cdForkBasis_update_last hm π τ)
    (Equiv.swap (idxPen hm) (idxLast hm) k)).symm

section ChamberProps
variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

private lemma cartan_neg_one_of_rootPair {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (B : Fin m → evenSumSubgroup m) {i j : Fin m} (hij : i ≠ j) {a b : Fin m} (hab : a ≠ b)
    (sa sb : Bool) (hBi : B i = rootPair a b sa sb)
    (hdot : cdDot s (B i) (B j) = -signInt (s a) ∨ cdDot s (B i) (B j) = -signInt (s b)) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) B)) i j ∧
      braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) B)) i j = -1 := by
  have hdi_eq : bicharMatrix (cdBichar q s) B i i =
      if s a = s b then (if s a then q⁻¹ else q) else -1 := by
    rw [bicharMatrix_eq, hBi, cdBichar_rootPair_self q s hab]
  have hdi : bicharMatrix (cdBichar q s) B i i ≠ 1 := by
    rw [hdi_eq]; split_ifs <;> [exact inv_ne_one.mpr hq; exact hq; exact neg_one_ne_one_units]
  have hedge : mutualBraiding (bicharMatrix (cdBichar q s) B) i j = q ^ cdDot s (B i) (B j) :=
    cdBichar_symm q s (B i) (B j)
  have hedge_ne : mutualBraiding (bicharMatrix (cdBichar q s) B) i j ≠ 1 := by
    rw [hedge]; rcases hdot with h | h <;> rw [h]
    · cases s a <;> simp [hq]
    · cases s b <;> simp [hq]
  cases hsa : s a <;> cases hsb : s b
  · refine cartan_neg_one_of_mul_eq_one hij hdi hedge_ne ?_
    rw [hdi_eq, hedge]; rcases hdot with h | h <;> simp [h, hsa, hsb]
  · refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_; rw [hdi_eq]; simp [hsa, hsb]
  · refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_; rw [hdi_eq]; simp [hsa, hsb]
  · refine cartan_neg_one_of_mul_eq_one hij hdi hedge_ne ?_
    rw [hdi_eq, hedge]; rcases hdot with h | h <;> simp [h, hsa, hsb]

omit [CharZero K] in
private lemma cartan_zero_of_dot_zero (q : Kˣ) (s : Fin m → Bool) (B : Fin m → evenSumSubgroup m)
    {i j : Fin m} (hij : i ≠ j) (hdi : bicharMatrix (cdBichar q s) B i i ≠ 1)
    (hdot : cdDot s (B i) (B j) = 0) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) B)) i j ∧
      braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) B)) i j = 0 := by
  refine cartan_zero_of_edge_one hij hdi ?_
  change cdBichar q s (B i) (B j) * cdBichar q s (B j) (B i) = 1
  rw [cdBichar_symm, hdot, zpow_zero]

private lemma prefix_cartan_of_lt {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool) (π : Equiv.Perm (Fin m))
    (τ : Fin m → Bool) (B : Fin m → evenSumSubgroup m)
    (hB_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      B k = rootPair (π k) (π ⟨k.val + 1, by omega⟩) (τ k) (!(τ ⟨k.val + 1, by omega⟩)))
    {i j : Fin m} (hi : i.val < m - 1) (hj : j.val < m - 1) (hij : i ≠ j) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) B)) i j ∧
      braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) B)) i j =
        if j.val = i.val + 1 ∨ i.val = j.val + 1 then -1 else 0 := by
  have hBi := hB_lt i hi
  have hab : π i ≠ π ⟨i.val + 1, by omega⟩ := by simp [π.injective.eq_iff, Fin.ext_iff]
  have hdi : bicharMatrix (cdBichar q s) B i i ≠ 1 := by
    rw [bicharMatrix_eq, hBi, cdBichar_rootPair_self q s hab]
    split_ifs <;> [exact inv_ne_one.mpr hq; exact hq; exact neg_one_ne_one_units]
  by_cases h1 : j.val = i.val + 1
  · simp only [h1, true_or, ↓reduceIte]
    refine cartan_neg_one_of_rootPair hq s B hij hab _ _ hBi (Or.inr ?_)
    rw [hBi, hB_lt j hj, show (⟨i.val + 1, by omega⟩ : Fin m) = j from Fin.ext h1.symm]
    exact cdDot_pair_adj s (π.injective.ne hij) (by simp [π.injective.eq_iff, Fin.ext_iff])
      (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _
  · by_cases h2 : i.val = j.val + 1
    · simp only [h2, or_true, ↓reduceIte]
      refine cartan_neg_one_of_rootPair hq s B hij hab _ _ hBi (Or.inl ?_)
      rw [cdDot_comm, hBi, hB_lt j hj,
        show (⟨j.val + 1, by omega⟩ : Fin m) = i from Fin.ext h2.symm]
      exact cdDot_pair_adj s (π.injective.ne (Ne.symm hij)) hab
        (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _
    · simp only [h1, h2, or_self, ↓reduceIte]
      have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
      refine cartan_zero_of_dot_zero q s B hij hdi ?_
      rw [hBi, hB_lt j hj]
      exact cdDot_pair_disj s (π.injective.ne hij)
        (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
        (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
        (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _ _

private lemma prefix_reflect_of_lt {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (B B' : Fin m → evenSumSubgroup m)
    {i j : Fin m} (hi : i.val < m - 1) (hj : j.val < m - 1)
    (hB_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      B k = rootPair (π k) (π ⟨k.val + 1, by omega⟩) (τ k) (!(τ ⟨k.val + 1, by omega⟩)))
    (hB'_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      B' k = rootPair ((π * Equiv.swap i ⟨i.val + 1, by omega⟩) k)
        ((π * Equiv.swap i ⟨i.val + 1, by omega⟩) ⟨k.val + 1, by omega⟩)
        ((τ ∘ Equiv.swap i ⟨i.val + 1, by omega⟩) k)
        (!((τ ∘ Equiv.swap i ⟨i.val + 1, by omega⟩) ⟨k.val + 1, by omega⟩))) :
    reflectBasis (cdBichar q s) B i j = B' j := by
  rw [reflectBasis_eq]
  by_cases hji : j = i
  · subst hji; rw [braidedCartanInt_self, hB_lt j hi, hB'_lt j hi]
    simp only [Equiv.Perm.mul_apply, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    simpa [Bool.not_not] using rootPair_sub_two_smul (π j) (π ⟨j.val + 1, by omega⟩)
      (τ j) (!(τ ⟨j.val + 1, by omega⟩))
  · rw [(prefix_cartan_of_lt hq s π τ B hB_lt hi hj (Ne.symm hji)).2]
    by_cases h1 : j.val = i.val + 1
    · have hjeq : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext h1.symm
      have hjn1 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ i := by simp [Fin.ext_iff]; omega
      have hjn2 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ j := by simp [Fin.ext_iff]
      simp only [h1, true_or, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add]
      rw [hB_lt j hj, hB_lt i hi, hB'_lt j hj]
      simp only [Equiv.Perm.mul_apply, Function.comp_apply, hjeq, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hjn1 hjn2]
      exact rootPair_add_cancel _ _ _ _ _ _
    · by_cases h2 : i.val = j.val + 1
      · have hjn : (⟨j.val + 1, by omega⟩ : Fin m) = i := Fin.ext h2.symm
        have hj2 : j ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        simp only [h2, or_true, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add]
        rw [hB_lt j hj, hB_lt i hi, hB'_lt j hj]
        simp only [Equiv.Perm.mul_apply, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hji hj2, hjn, Equiv.swap_apply_left]
        exact rootPair_add_cancel_left _ _ _ _ _ _
      · have hne_ij : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        have hj2 : j ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        have hjn1 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ i := by simp [Fin.ext_iff]; omega
        have hjn2 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        simp only [h1, h2, or_self, ↓reduceIte, zero_smul, sub_zero]
        rw [hB_lt j hj, hB'_lt j hj]
        simp only [Equiv.Perm.mul_apply, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hji hj2, Equiv.swap_apply_of_ne_of_ne hjn1 hjn2]

variable (hm : 3 ≤ m)

private lemma cdChainBasis_mem_evenBox (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m) :
    cdChainBasis hm π τ i ∈ evenBox m := by
  unfold cdChainBasis; split_ifs
  exacts [rootPair_mem_evenBox _ _ _ _, rootDouble_mem_evenBox _ _]

private lemma cdForkBasis_mem_evenBox (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m) :
    cdForkBasis hm π τ i ∈ evenBox m := by
  unfold cdForkBasis; split_ifs <;> exact rootPair_mem_evenBox _ _ _ _

private lemma cdChainBasis_diag_ne_one {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m) :
    cdBichar q s (cdChainBasis hm π τ i) (cdChainBasis hm π τ i) ≠ 1 := by
  have hq := ne_one_of_sq_ne_one hq2; have hq2u := sq_ne_one_units hq2
  unfold cdChainBasis; split_ifs with hi
  · rw [cdBichar_rootPair_self q s (by simp [π.injective.eq_iff, Fin.ext_iff])]
    split_ifs <;> [exact inv_ne_one.mpr hq; exact hq; exact neg_one_ne_one_units]
  · rw [cdBichar_rootDouble_self]; split_ifs
    · rw [inv_pow]; exact inv_ne_one.mpr hq2u
    · exact hq2u

private lemma cdForkBasis_diag_ne_one {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i : Fin m) :
    cdBichar q s (cdForkBasis hm π τ i) (cdForkBasis hm π τ i) ≠ 1 := by
  unfold cdForkBasis; split_ifs with hi
  · rw [cdBichar_rootPair_self q s (by simp [π.injective.eq_iff, Fin.ext_iff])]
    split_ifs <;> [exact inv_ne_one.mpr hq; exact hq; exact neg_one_ne_one_units]
  · rw [cdBichar_rootPair_self q s (π.injective.ne (idxPen_ne_idxLast hm))]
    split_ifs <;> [exact inv_ne_one.mpr hq; exact hq; exact neg_one_ne_one_units]

private lemma cdChainBasis_cartan_last {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (j : Fin m) (hij : idxLast hm ≠ j) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ)))
      (idxLast hm) j ∧
    braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ)))
      (idxLast hm) j = if j.val = m - 2 then -1 else 0 := by
  have hq2u := sq_ne_one_units hq2
  have hdi : bicharMatrix (cdBichar q s) (cdChainBasis hm π τ) (idxLast hm) (idxLast hm) ≠ 1 :=
    cdChainBasis_diag_ne_one hm hq2 s π τ (idxLast hm)
  have hj_lt : j.val < m - 1 := by
    have := j.isLt; have : j.val ≠ m - 1 := fun h ↦ hij (Fin.ext h.symm); omega
  by_cases hj : j.val = m - 2
  · simp only [hj, ↓reduceIte]
    have hdot : cdDot s (cdChainBasis hm π τ (idxLast hm)) (cdChainBasis hm π τ j) =
        -2 * signInt (s (π (idxLast hm))) := by
      rw [cdDot_comm, cdChainBasis_lt hm π τ hj_lt, cdChainBasis_last,
        show (⟨j.val + 1, by omega⟩ : Fin m) = idxLast hm from Fin.ext (by simp; omega)]
      exact cdDot_pair_double_hit s (π.injective.ne (Ne.symm hij)) _ _
    have hdi_eq : bicharMatrix (cdBichar q s) (cdChainBasis hm π τ) (idxLast hm) (idxLast hm) =
        if s (π (idxLast hm)) then q⁻¹ ^ 2 else q ^ 2 := by
      rw [bicharMatrix_eq, cdChainBasis_last, cdBichar_rootDouble_self]
    have hedge : mutualBraiding (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ))
        (idxLast hm) j = q ^ (-2 * signInt (s (π (idxLast hm)))) := by
      change cdBichar q s _ _ * cdBichar q s _ _ = _; rw [cdBichar_symm, hdot]
    refine cartan_neg_one_of_mul_eq_one hij hdi
      (by rw [hedge]; cases s (π (idxLast hm)) <;> simp [zpow_neg, hq2u])
      (by rw [hdi_eq, hedge]; cases s (π (idxLast hm)) <;> simp [zpow_neg, inv_pow])
  · simp only [hj, ↓reduceIte]
    refine cartan_zero_of_dot_zero q s _ hij hdi ?_
    rw [cdDot_comm, cdChainBasis_lt hm π τ hj_lt, cdChainBasis_last]
    exact cdDot_pair_double_disj s (π.injective.ne (Ne.symm hij))
      (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _

private lemma cdChainBasis_cartan_penult_last {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ)))
      (idxPen hm) (idxLast hm) ∧
    braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ)))
      (idxPen hm) (idxLast hm) = if s (π (idxPen hm)) = s (π (idxLast hm)) then -2 else -1 := by
  have hq := ne_one_of_sq_ne_one hq2; have hq2u := sq_ne_one_units hq2
  have hij := idxPen_ne_idxLast hm; have hab := π.injective.ne hij
  have hdi : bicharMatrix (cdBichar q s) (cdChainBasis hm π τ) (idxPen hm) (idxPen hm) ≠ 1 :=
    cdChainBasis_diag_ne_one hm hq2 s π τ (idxPen hm)
  have hdot : cdDot s (cdChainBasis hm π τ (idxPen hm)) (cdChainBasis hm π τ (idxLast hm)) =
      -2 * signInt (s (π (idxLast hm))) := by
    rw [cdChainBasis_pen, cdChainBasis_last]; exact cdDot_pair_double_hit s hab _ _
  have hdi_eq : bicharMatrix (cdBichar q s) (cdChainBasis hm π τ) (idxPen hm) (idxPen hm) =
      if s (π (idxPen hm)) = s (π (idxLast hm)) then
        (if s (π (idxPen hm)) then q⁻¹ else q)
      else -1 := by rw [bicharMatrix_eq, cdChainBasis_pen, cdBichar_rootPair_self q s hab]
  have hedge : mutualBraiding (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ))
      (idxPen hm) (idxLast hm) = q ^ (-2 * signInt (s (π (idxLast hm)))) := by
    change cdBichar q s _ _ * cdBichar q s _ _ = _; rw [cdBichar_symm, hdot]
  have hedge_ne : mutualBraiding (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ))
      (idxPen hm) (idxLast hm) ≠ 1 := by
    rw [hedge]; cases s (π (idxLast hm)) <;> simp [zpow_neg, hq2u]
  by_cases hseq : s (π (idxPen hm)) = s (π (idxLast hm))
  · simp only [hseq, ↓reduceIte]
    have hdi2 : bicharMatrix (cdBichar q s) (cdChainBasis hm π τ)
        (idxPen hm) (idxPen hm) ^ 2 ≠ 1 := by
      rw [hdi_eq, hseq]; cases s (π (idxLast hm)) <;> simp [inv_pow, hq2u]
    have hdie : bicharMatrix (cdBichar q s) (cdChainBasis hm π τ) (idxPen hm) (idxPen hm) *
        mutualBraiding (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ))
          (idxPen hm) (idxLast hm) ≠ 1 := by
      rw [hdi_eq, hseq, hedge]; cases s (π (idxLast hm))
      · simp only [Bool.false_eq_true, ↓reduceIte, signInt_false, mul_one, zpow_neg]
        intro h; exact inv_ne_one.mpr hq (by
          calc q⁻¹ = q * (q ^ (2 : ℤ))⁻¹ := by
                change q⁻¹ = q * (q ^ (2 : ℕ))⁻¹; rw [sq, mul_inv, mul_inv_cancel_left]
            _ = 1 := h)
      · simp only [↓reduceIte, signInt_true, mul_neg, mul_one, neg_neg]
        intro h; exact hq (by
          calc q = q⁻¹ * q ^ (2 : ℤ) := by
                change q = q⁻¹ * q ^ (2 : ℕ); rw [sq, inv_mul_cancel_left]
            _ = 1 := h)
    refine cartan_neg_two_of_sq_mul_or_cube hij hdi hdi2 hedge_ne hdie (Or.inr ?_)
    rw [hdi_eq, hseq, hedge]; cases s (π (idxLast hm)) <;> simp [zpow_neg, inv_pow]
  · simp only [hseq, ↓reduceIte]
    refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_; rw [hdi_eq]; simp [hseq]

private lemma cdForkBasis_cartan_branch_last {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ)))
      (idxBr hm) (idxLast hm) ∧
    braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ)))
      (idxBr hm) (idxLast hm) = -1 := by
  have hab : π (idxBr hm) ≠ π (idxPen hm) := by simp [π.injective.eq_iff, Fin.ext_iff]; omega
  refine cartan_neg_one_of_rootPair hq s _ (by simp [Fin.ext_iff]; omega) hab _ _
    (cdForkBasis_br hm π τ) (Or.inr ?_)
  rw [cdForkBasis_br, cdForkBasis_last]
  exact cdDot_pair_adj s hab (π.injective.ne (idxPen_ne_idxLast hm))
    (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _

private lemma cdForkBasis_cartan_penult_last {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    (hs2 : s (π (idxPen hm)) ≠ s (π (idxLast hm)) → (q : K) ^ 2 ≠ 1) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ)))
      (idxPen hm) (idxLast hm) ∧
    braidedCartanInt (valMatrix (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ)))
      (idxPen hm) (idxLast hm) = if s (π (idxPen hm)) = s (π (idxLast hm)) then 0 else -1 := by
  have hij := idxPen_ne_idxLast hm; have hab := π.injective.ne hij
  have hdi : bicharMatrix (cdBichar q s) (cdForkBasis hm π τ) (idxPen hm) (idxPen hm) ≠ 1 :=
    cdForkBasis_diag_ne_one hm hq s π τ (idxPen hm)
  have hdot : cdDot s (cdForkBasis hm π τ (idxPen hm)) (cdForkBasis hm π τ (idxLast hm)) =
      signInt (s (π (idxPen hm))) - signInt (s (π (idxLast hm))) := by
    rw [cdForkBasis_pen, cdForkBasis_last]; exact cdDot_pair_same s hab _ _
  by_cases hseq : s (π (idxPen hm)) = s (π (idxLast hm))
  · simp only [hseq, ↓reduceIte]
    refine cartan_zero_of_dot_zero q s _ hij hdi ?_; rw [hdot, hseq, sub_self]
  · simp only [hseq, ↓reduceIte]
    have hq2u := sq_ne_one_units (hs2 hseq)
    have hdi_eq : bicharMatrix (cdBichar q s) (cdForkBasis hm π τ)
        (idxPen hm) (idxPen hm) = -1 := by
      rw [bicharMatrix_eq, cdForkBasis_pen, cdBichar_rootPair_self q s hab]; simp [hseq]
    have hedge_ne : mutualBraiding (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ))
        (idxPen hm) (idxLast hm) ≠ 1 := by
      change cdBichar q s _ _ * cdBichar q s _ _ ≠ 1; rw [cdBichar_symm, hdot]
      cases h1 : s (π (idxPen hm)) <;> cases h2 : s (π (idxLast hm))
      · exact absurd (h1.trans h2.symm) hseq
      · simpa [zpow_ofNat] using hq2u
      · have hsub : (-1 - 1 : ℤ) = -2 := by decide
        simpa [signInt, hsub, zpow_neg, zpow_ofNat] using inv_ne_one.mpr hq2u
      · exact absurd (h1.trans h2.symm) hseq
    refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_; rw [hdi_eq]; simp

private lemma cdChainBasis_reflect_last {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    reflectBasis (cdBichar q s) (cdChainBasis hm π τ) (idxLast hm) =
      cdChainBasis hm π (Function.update τ (idxLast hm) (!(τ (idxLast hm)))) := by
  funext j; rw [reflectBasis_eq]
  by_cases hji : j = idxLast hm
  · subst hji; rw [braidedCartanInt_self, cdChainBasis_last, cdChainBasis_last,
      Function.update_self]; exact rootDouble_sub_two_smul _ _
  · rw [(cdChainBasis_cartan_last hm hq2 s π τ j (Ne.symm hji)).2]
    have hj_lt : j.val < m - 1 := by
      have := j.isLt; have : j.val ≠ m - 1 := fun h ↦ hji (Fin.ext h); omega
    by_cases hj2 : j.val = m - 2
    · have hjeq : j = idxPen hm := Fin.ext hj2; subst hjeq
      simp only [idxPen_val, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add]
      rw [cdChainBasis_pen, cdChainBasis_last, cdChainBasis_pen]
      simp only [Function.update_of_ne (idxPen_ne_idxLast hm), Function.update_self, Bool.not_not]
      exact rootPair_add_double _ _ _ _
    · have hjn : (⟨j.val + 1, by omega⟩ : Fin m) ≠ idxLast hm := by simp [Fin.ext_iff]; omega
      simp only [hj2, ↓reduceIte, zero_smul, sub_zero, cdChainBasis_lt hm _ _ hj_lt,
        Function.update_of_ne hji, Function.update_of_ne hjn]

private lemma cdChainBasis_reflect_penult {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    let sw := Equiv.swap (idxPen hm) (idxLast hm)
    reflectBasis (cdBichar q s) (cdChainBasis hm π τ) (idxPen hm) =
      if s (π (idxPen hm)) = s (π (idxLast hm)) then cdChainBasis hm (π * sw) (τ ∘ sw)
      else cdForkBasis hm (π * sw) (τ ∘ sw) := by
  have hq := ne_one_of_sq_ne_one hq2
  have hpen_next : (⟨(idxPen hm).val + 1, by simp; omega⟩ : Fin m) = idxLast hm :=
    Fin.ext (by simp; omega)
  dsimp only; split_ifs with hseq <;> (funext j; by_cases hj : j.val < m - 1)
  · exact prefix_reflect_of_lt hq s π τ _ _ (by simp; omega) hj
      (fun _ hk ↦ cdChainBasis_lt hm π τ hk)
      (fun _ hk ↦ by rw [cdChainBasis_lt hm _ _ hk, hpen_next])
  · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
    rw [reflectBasis_eq, (cdChainBasis_cartan_penult_last hm hq2 s π τ).2, cdChainBasis_last,
      cdChainBasis_pen, cdChainBasis_last]
    simp only [hseq, ↓reduceIte, neg_smul, sub_neg_eq_add, Equiv.Perm.mul_apply,
      Function.comp_apply, Equiv.swap_apply_right]; exact rootDouble_add_two_pair ..
  · exact prefix_reflect_of_lt hq s π τ _ _ (by simp; omega) hj
      (fun _ hk ↦ cdChainBasis_lt hm π τ hk)
      (fun _ hk ↦ by rw [cdForkBasis_lt hm _ _ hk, hpen_next])
  · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
    rw [reflectBasis_eq, (cdChainBasis_cartan_penult_last hm hq2 s π τ).2, cdChainBasis_last,
      cdChainBasis_pen, cdForkBasis_last]
    simp only [hseq, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add, Equiv.Perm.mul_apply,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact rootDouble_add_pair ..

private lemma cdForkBasis_reflect_branch {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) :
    let sw := Equiv.swap (idxBr hm) (idxPen hm)
    reflectBasis (cdBichar q s) (cdForkBasis hm π τ) (idxBr hm) =
      cdForkBasis hm (π * sw) (τ ∘ sw) := by
  dsimp only
  have hbr_next : (⟨(idxBr hm).val + 1, by simp; omega⟩ : Fin m) = idxPen hm :=
    Fin.ext (by simp; omega)
  have hl1 : idxLast hm ≠ idxBr hm := by simp [Fin.ext_iff]; omega
  have hl2 : idxLast hm ≠ idxPen hm := Ne.symm (idxPen_ne_idxLast hm)
  funext j; by_cases hj : j.val < m - 1
  · exact prefix_reflect_of_lt hq s π τ _ _ (by simp; omega) hj
      (fun _ hk ↦ cdForkBasis_lt hm π τ hk) (fun _ hk ↦ by rw [cdForkBasis_lt hm _ _ hk, hbr_next])
  · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
    rw [reflectBasis_eq, (cdForkBasis_cartan_branch_last hm hq s π τ).2, cdForkBasis_last,
      cdForkBasis_br, cdForkBasis_last]
    simp only [neg_smul, one_smul, sub_neg_eq_add, Equiv.Perm.mul_apply, Function.comp_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hl1 hl2]
    exact rootPair_add_cancel ..

private lemma cdForkBasis_reflect_penult {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    (hs2 : s (π (idxPen hm)) ≠ s (π (idxLast hm)) → (q : K) ^ 2 ≠ 1) :
    let sw := Equiv.swap (idxPen hm) (idxLast hm)
    reflectBasis (cdBichar q s) (cdForkBasis hm π τ) (idxPen hm) =
      if s (π (idxPen hm)) = s (π (idxLast hm)) then cdForkBasis hm (π * sw) (τ ∘ sw)
      else cdChainBasis hm (π * sw) (τ ∘ sw) := by
  have hpen_next : (⟨(idxPen hm).val + 1, by simp; omega⟩ : Fin m) = idxLast hm :=
    Fin.ext (by simp; omega)
  dsimp only; split_ifs with hseq <;> (funext j; by_cases hj : j.val < m - 1)
  · exact prefix_reflect_of_lt hq s π τ _ _ (by simp; omega) hj
      (fun _ hk ↦ cdForkBasis_lt hm π τ hk) (fun _ hk ↦ by rw [cdForkBasis_lt hm _ _ hk, hpen_next])
  · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
    rw [reflectBasis_eq, (cdForkBasis_cartan_penult_last hm hq s π τ hs2).2, cdForkBasis_last,
      cdForkBasis_last]
    simp only [hseq, ↓reduceIte, zero_smul, sub_zero, Equiv.Perm.mul_apply, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]; exact rootPair_comm ..
  · exact prefix_reflect_of_lt hq s π τ _ _ (by simp; omega) hj
      (fun _ hk ↦ cdForkBasis_lt hm π τ hk)
      (fun _ hk ↦ by rw [cdChainBasis_lt hm _ _ hk, hpen_next])
  · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
    rw [reflectBasis_eq, (cdForkBasis_cartan_penult_last hm hq s π τ hs2).2, cdForkBasis_last,
      cdForkBasis_pen, cdChainBasis_last]
    simp only [hseq, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add, Equiv.Perm.mul_apply,
      Function.comp_apply, Equiv.swap_apply_right]; exact rootPair_add_sym ..

private lemma cdChainBasis_admissible {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool) (i j : Fin m) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdChainBasis hm π τ))) i j := by
  by_cases hij : i = j; · subst hij; exact isAdmissibleAt_self _ _
  · by_cases hi : i.val < m - 1
    · by_cases hj : j.val < m - 1
      · exact (prefix_cartan_of_lt (ne_one_of_sq_ne_one hq2) s π τ _
          (fun _ hk ↦ cdChainBasis_lt hm π τ hk) hi hj hij).1
      · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
        by_cases hi2 : i.val = m - 2
        · have hieq : i = idxPen hm := Fin.ext hi2; subst hieq
          exact (cdChainBasis_cartan_penult_last hm hq2 s π τ).1
        · refine (cartan_zero_of_dot_zero q s _ hij
            (cdChainBasis_diag_ne_one hm hq2 s π τ i) ?_).1
          rw [cdChainBasis_lt hm π τ hi, cdChainBasis_last]
          exact cdDot_pair_double_disj s (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _
    · have hieq : i = idxLast hm := Fin.ext (by have := i.isLt; simp; omega); subst hieq
      exact (cdChainBasis_cartan_last hm hq2 s π τ j hij).1

private lemma cdForkBasis_admissible_lt {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    (hs2 : s (π (idxPen hm)) ≠ s (π (idxLast hm)) → (q : K) ^ 2 ≠ 1)
    {i : Fin m} (hi : i.val < m - 1) (j : Fin m) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ))) i j := by
  by_cases hij : i = j; · subst hij; exact isAdmissibleAt_self _ _
  · by_cases hj : j.val < m - 1
    · exact (prefix_cartan_of_lt hq s π τ _ (fun _ hk ↦ cdForkBasis_lt hm π τ hk) hi hj hij).1
    · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
      by_cases hi2 : i.val = m - 2
      · have hieq : i = idxPen hm := Fin.ext hi2; subst hieq
        exact (cdForkBasis_cartan_penult_last hm hq s π τ hs2).1
      · by_cases hi3 : i.val = m - 3
        · have hieq : i = idxBr hm := Fin.ext hi3; subst hieq
          exact (cdForkBasis_cartan_branch_last hm hq s π τ).1
        · refine (cartan_zero_of_dot_zero q s _ hij
            (cdForkBasis_diag_ne_one hm hq s π τ i) ?_).1
          rw [cdForkBasis_lt hm π τ hi, cdForkBasis_last]
          exact cdDot_pair_disj s (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _ _

private lemma cdForkBasis_admissible {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    (hs2 : s (π (idxPen hm)) ≠ s (π (idxLast hm)) → (q : K) ^ 2 ≠ 1) (i j : Fin m) :
    IsAdmissibleAt (valMatrix (bicharMatrix (cdBichar q s) (cdForkBasis hm π τ))) i j := by
  by_cases hi : i.val < m - 1
  · exact cdForkBasis_admissible_lt hm hq s π τ hs2 hi j
  · have hieq : i = idxLast hm := Fin.ext (by have := i.isLt; simp; omega); subst hieq
    rw [cdForkBasis_comp_swap_last hm π τ, isAdmissibleAt_bicharMatrix_comp,
      Equiv.swap_apply_right]
    exact cdForkBasis_admissible_lt hm hq s π _ hs2 (by simp; omega) _

end ChamberProps

/-! ### 3. Linear independence and arithmeticity of initial bases -/

private lemma partialSum_linearComb {m : ℕ} (B : Fin m → evenSumSubgroup m) (v : Fin m →₀ ℤ)
    (k : Fin m) :
    (∑ a : Fin m, if a.val ≤ k.val then (Finsupp.linearCombination ℤ B v).val a else 0) =
      ∑ j : Fin m, v j * ∑ a : Fin m, if a.val ≤ k.val then (B j).val a else 0 := by
  have hcoord : ∀ a : Fin m, (Finsupp.linearCombination ℤ B v).val a =
      ∑ j : Fin m, v j * (B j).val a :=
    fun a ↦ by
      rw [Finsupp.linearCombination_apply,
        show (v.sum fun i r ↦ r • B i) = ∑ j : Fin m, v j • B j from
          Finsupp.sum_fintype v _ (fun _ ↦ zero_smul ℤ _)]
      change ((evenSumSubgroup m).subtype (∑ j : Fin m, v j • B j)) a = _
      rw [map_sum, Finset.sum_apply]; simp
  have hstep : ∀ a : Fin m,
      (if a.val ≤ k.val then (Finsupp.linearCombination ℤ B v).val a else 0) =
        ∑ j : Fin m, if a.val ≤ k.val then v j * (B j).val a else 0 := fun a ↦ by
    rw [hcoord a]; split_ifs <;> simp
  simp_rw [hstep]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

private lemma partialSum_rootPair {m : ℕ} (a b k : Fin m) (sa sb : Bool) :
    (∑ c : Fin m, if c.val ≤ k.val then (rootPair a b sa sb).val c else 0) =
      (if a.val ≤ k.val then signInt sa else 0) + (if b.val ≤ k.val then signInt sb else 0) := by
  have hsplit : ∀ c : Fin m, (if c.val ≤ k.val then (rootPair a b sa sb).val c else 0) =
      (if c = a then (if a.val ≤ k.val then signInt sa else 0) else 0) +
      (if c = b then (if b.val ≤ k.val then signInt sb else 0) else 0) := fun c ↦ by
    rw [rootPair_apply]; by_cases h1 : c = a <;> by_cases h2 : c = b <;> subst_vars <;>
      split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]; simp

private lemma partialSum_rootDouble {m : ℕ} (a k : Fin m) (sa : Bool) :
    (∑ c : Fin m, if c.val ≤ k.val then (rootDouble a sa).val c else 0) =
      if a.val ≤ k.val then 2 * signInt sa else 0 := by
  have hsplit : ∀ c : Fin m, (if c.val ≤ k.val then (rootDouble a sa).val c else 0) =
      if c = a then (if a.val ≤ k.val then 2 * signInt sa else 0) else 0 := fun c ↦ by
    rw [rootDouble_apply]; by_cases h1 : c = a <;> subst_vars <;> split_ifs <;> ring
  simp_rw [hsplit]; simp

private lemma partialSum_stepPair {m : ℕ} (j k : Fin m) (hj : j.val < m - 1) :
    (∑ a : Fin m, if a.val ≤ k.val then
      (rootPair j ⟨j.val + 1, by omega⟩ false (!false)).val a else 0) =
      if j = k then 1 else 0 := by
  rw [partialSum_rootPair]; simp only [signInt_false, Bool.not_false, signInt_true, Fin.ext_iff]
  split_ifs <;> omega

private lemma cdBasis_id_injective {m : ℕ} (hm : 3 ≤ m) (B : Fin m → evenSumSubgroup m)
    (hB_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      B k = rootPair k ⟨k.val + 1, by omega⟩ false (!false))
    (hB_last : ∑ a : Fin m, (if a.val ≤ (idxLast hm).val then (B (idxLast hm)).val a else 0) = 2) :
    Function.Injective (Finsupp.linearCombination ℤ B) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hps : ∀ k : Fin m,
      ∑ j : Fin m, v j * ∑ a : Fin m, (if a.val ≤ k.val then (B j).val a else 0) = 0 := fun k ↦ by
    rw [← partialSum_linearComb, hv]; simp
  have hlast : v (idxLast hm) = 0 := by
    have hk := hps (idxLast hm)
    rw [Finset.sum_eq_single (idxLast hm)] at hk
    · rw [hB_last] at hk; omega
    · intro j _ hjl
      have hj_lt : j.val < m - 1 := by
        have := j.isLt; have : j.val ≠ m - 1 := fun h ↦ hjl (Fin.ext h); omega
      rw [hB_lt j hj_lt, partialSum_stepPair j (idxLast hm) hj_lt]; simp [hjl]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext k; simp only [FunLike.coe_zero, Pi.zero_apply]
  by_cases hkl : k.val < m - 1
  · have hk := hps k
    rw [Finset.sum_eq_single k] at hk
    · rw [hB_lt k hkl, partialSum_stepPair k k hkl] at hk; simpa using hk
    · intro j _ hjk
      by_cases hjl : j.val < m - 1
      · rw [hB_lt j hjl, partialSum_stepPair j k hjl]; simp [hjk]
      · rw [show j = idxLast hm from Fin.ext (by have := j.isLt; simp; omega), hlast, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [show k = idxLast hm from Fin.ext (by have := k.isLt; simp; omega)]; exact hlast

private lemma cdChainBasis_id_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (Finsupp.linearCombination ℤ (cdChainBasis hm 1 (fun _ ↦ false))) :=
  cdBasis_id_injective hm _ (fun k hk ↦ by rw [cdChainBasis_lt hm 1 _ hk]; rfl) (by
    rw [cdChainBasis_last, Equiv.Perm.one_apply, partialSum_rootDouble]; simp)

private lemma cdForkBasis_id_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (Finsupp.linearCombination ℤ (cdForkBasis hm 1 (fun _ ↦ false))) :=
  cdBasis_id_injective hm _ (fun k hk ↦ by rw [cdForkBasis_lt hm 1 _ hk]; rfl) (by
    rw [cdForkBasis_last, Equiv.Perm.one_apply, Equiv.Perm.one_apply, partialSum_rootPair]
    simp [(by omega : m - 2 ≤ m - 1)])

private def cdMixedPred {m : ℕ} (hm : 3 ≤ m) (B : Fin m → evenSumSubgroup m) : Prop :=
  ∃ (σ π : Equiv.Perm (Fin m)) (τ : Fin m → Bool),
    B = cdChainBasis hm π τ ∘ σ ∨ B = cdForkBasis hm π τ ∘ σ

private lemma cdForkBasis_reflect_step {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {q : Kˣ} (hq : q ≠ 1) (s : Fin m → Bool) (π : Equiv.Perm (Fin m)) (τ : Fin m → Bool)
    (hs2 : s (π (idxPen hm)) ≠ s (π (idxLast hm)) → (q : K) ^ 2 ≠ 1) (k : Fin m) :
    (∃ (σ' π' : Equiv.Perm (Fin m)) (τ' : Fin m → Bool),
      reflectBasis (cdBichar q s) (cdForkBasis hm π τ) k = cdForkBasis hm π' τ' ∘ σ') ∨
    (s (π (idxPen hm)) ≠ s (π (idxLast hm)) ∧
      ∃ (σ' π' : Equiv.Perm (Fin m)) (τ' : Fin m → Bool),
        reflectBasis (cdBichar q s) (cdForkBasis hm π τ) k = cdChainBasis hm π' τ' ∘ σ') := by
  by_cases hk1 : k.val < m - 3
  · let sw := Equiv.swap k ⟨k.val + 1, by omega⟩
    refine Or.inl ⟨1, π * sw, τ ∘ sw, funext fun j ↦ ?_⟩
    by_cases hj : j.val < m - 1
    · exact prefix_reflect_of_lt hq s π τ _ _ (by omega) hj
        (fun _ h ↦ cdForkBasis_lt hm π τ h) (fun _ h ↦ cdForkBasis_lt hm _ _ h)
    · have hjeq : j = idxLast hm := Fin.ext (by have := j.isLt; simp; omega); subst hjeq
      have hcz := (cartan_zero_of_dot_zero q s _ (show k ≠ idxLast hm by simp [Fin.ext_iff]; omega)
        (cdForkBasis_diag_ne_one hm hq s π τ k) (by
          rw [cdForkBasis_lt hm π τ (by omega), cdForkBasis_last]
          exact cdDot_pair_disj s (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
            (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _ _)).2
      rw [reflectBasis_eq, hcz, zero_smul, sub_zero]
      have hp1 : idxPen hm ≠ k := by simp [Fin.ext_iff]; omega
      have hp2 : idxPen hm ≠ ⟨k.val + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hl1 : idxLast hm ≠ k := by simp [Fin.ext_iff]; omega
      have hl2 : idxLast hm ≠ ⟨k.val + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      simp only [Function.comp_apply, Equiv.Perm.one_apply, cdForkBasis_last, Equiv.Perm.mul_apply,
        sw, Equiv.swap_apply_of_ne_of_ne hp1 hp2, Equiv.swap_apply_of_ne_of_ne hl1 hl2]
  · by_cases hk2 : k.val = m - 3
    · have hkeq : k = idxBr hm := Fin.ext hk2; subst hkeq
      rw [cdForkBasis_reflect_branch hm hq s π τ]; exact Or.inl ⟨1, _, _, rfl⟩
    · by_cases hk3 : k.val = m - 2
      · have hkeq : k = idxPen hm := Fin.ext hk3; subst hkeq
        rw [cdForkBasis_reflect_penult hm hq s π τ hs2]
        split_ifs with hseq; · exact Or.inl ⟨1, _, _, rfl⟩
        · exact Or.inr ⟨hseq, 1, _, _, rfl⟩
      · have hkeq : k = idxLast hm := Fin.ext (by have := k.isLt; simp; omega); subst hkeq
        let swl := Equiv.swap (idxPen hm) (idxLast hm)
        rw [cdForkBasis_comp_swap_last hm π τ, reflectBasis_comp_equiv,
          show swl (idxLast hm) = idxPen hm from Equiv.swap_apply_right _ _,
          cdForkBasis_reflect_penult hm hq s π _ hs2]
        split_ifs with hseq; · exact Or.inl ⟨swl, _, _, rfl⟩
        · exact Or.inr ⟨hseq, swl, _, _, rfl⟩

private lemma isArithmeticBraiding_cdMixed {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 3 ≤ m) {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (s : Fin m → Bool)
    (B₀ : Fin m → evenSumSubgroup m) (hB₀ : cdMixedPred hm B₀)
    (hinj : Function.Injective (Finsupp.linearCombination ℤ B₀)) :
    IsArithmeticBraiding (bicharMatrix (cdBichar q s) B₀) := by
  have hq := ne_one_of_sq_ne_one hq2
  refine isArithmeticBraiding_bicharMatrix (cdBichar q s) (evenBox m) (evenBox_finite m)
    (cdMixedPred hm) B₀ hB₀ hinj ?_ ?_ ?_ ?_
  · rintro _ ⟨σ, π, τ, rfl | rfl⟩ i
    · exact cdChainBasis_mem_evenBox hm π τ (σ i)
    · exact cdForkBasis_mem_evenBox hm π τ (σ i)
  · rintro _ ⟨σ, π, τ, rfl | rfl⟩ i
    · exact cdChainBasis_diag_ne_one hm hq2 s π τ (σ i)
    · exact cdForkBasis_diag_ne_one hm hq s π τ (σ i)
  · rintro _ ⟨σ, π, τ, rfl | rfl⟩ i j
    · rw [isAdmissibleAt_bicharMatrix_comp]; exact cdChainBasis_admissible hm hq2 s π τ (σ i) (σ j)
    · rw [isAdmissibleAt_bicharMatrix_comp]
      exact cdForkBasis_admissible hm hq s π τ (fun _ ↦ hq2) (σ i) (σ j)
  · rintro _ ⟨σ, π, τ, rfl | rfl⟩ i
    · rw [reflectBasis_comp_equiv]; set k := σ i
      by_cases hk1 : k.val < m - 2
      · let sw := Equiv.swap k ⟨k.val + 1, by omega⟩
        refine ⟨σ, π * sw, τ ∘ sw, Or.inl (funext fun x ↦ ?_)⟩
        simp only [Function.comp_apply]
        by_cases hj : (σ x).val < m - 1
        · exact prefix_reflect_of_lt hq s π τ _ _ (by omega) hj
            (fun _ h ↦ cdChainBasis_lt hm π τ h) (fun _ h ↦ cdChainBasis_lt hm _ _ h)
        · rw [show σ x = idxLast hm from Fin.ext (by have := (σ x).isLt; simp; omega)]
          have hcz := (cartan_zero_of_dot_zero q s _
            (show k ≠ idxLast hm by simp [Fin.ext_iff]; omega)
            (cdChainBasis_diag_ne_one hm hq2 s π τ k) (by
              rw [cdChainBasis_lt hm π τ (by omega), cdChainBasis_last]
              exact cdDot_pair_double_disj s (by simp [π.injective.eq_iff, Fin.ext_iff]; omega)
                (by simp [π.injective.eq_iff, Fin.ext_iff]; omega) _ _ _)).2
          rw [reflectBasis_eq, hcz, zero_smul, sub_zero]
          have hl1 : idxLast hm ≠ k := by simp [Fin.ext_iff]; omega
          have hl2 : idxLast hm ≠ ⟨k.val + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          simp only [cdChainBasis_last, Equiv.Perm.mul_apply, Function.comp_apply, sw,
            Equiv.swap_apply_of_ne_of_ne hl1 hl2]
      · by_cases hk2 : k.val = m - 2
        · rw [show k = idxPen hm from Fin.ext hk2, cdChainBasis_reflect_penult hm hq2 s π τ]
          split_ifs <;> [exact ⟨σ, _, _, Or.inl rfl⟩; exact ⟨σ, _, _, Or.inr rfl⟩]
        · rw [show k = idxLast hm from Fin.ext (by have := k.isLt; simp; omega),
            cdChainBasis_reflect_last hm hq2 s π τ]
          exact ⟨σ, _, _, Or.inl rfl⟩
    · rw [reflectBasis_comp_equiv]
      rcases cdForkBasis_reflect_step hm hq s π τ (fun _ ↦ hq2) (σ i) with
        ⟨σ', π', τ', h⟩ | ⟨_, σ', π', τ', h⟩
      · rw [h]; exact ⟨σ' * σ, π', τ', Or.inr rfl⟩
      · rw [h]; exact ⟨σ' * σ, π', τ', Or.inl rfl⟩

private lemma isArithmeticBraiding_pureFork {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 3 ≤ m) {q : Kˣ} (hq : q ≠ 1) :
    IsArithmeticBraiding
      (bicharMatrix (cdBichar q (fun _ : Fin m ↦ false)) (cdForkBasis hm 1 (fun _ ↦ false))) := by
  let s : Fin m → Bool := fun _ ↦ false
  let P : (Fin m → evenSumSubgroup m) → Prop :=
    fun B ↦ ∃ (σ π : Equiv.Perm (Fin m)) (τ : Fin m → Bool), B = cdForkBasis hm π τ ∘ σ
  refine isArithmeticBraiding_bicharMatrix (cdBichar q s) (evenBox m) (evenBox_finite m)
    P (cdForkBasis hm 1 (fun _ ↦ false)) ⟨1, 1, fun _ ↦ false, rfl⟩
    (cdForkBasis_id_injective hm) ?_ ?_ ?_ ?_
  · rintro _ ⟨σ, π, τ, rfl⟩ i; exact cdForkBasis_mem_evenBox hm π τ (σ i)
  · rintro _ ⟨σ, π, τ, rfl⟩ i; exact cdForkBasis_diag_ne_one hm hq s π τ (σ i)
  · rintro _ ⟨σ, π, τ, rfl⟩ i j
    rw [isAdmissibleAt_bicharMatrix_comp]
    exact cdForkBasis_admissible hm hq s π τ (fun h ↦ absurd rfl h) (σ i) (σ j)
  · rintro _ ⟨σ, π, τ, rfl⟩ i
    rw [reflectBasis_comp_equiv]
    rcases cdForkBasis_reflect_step hm hq s π τ (fun h ↦ absurd rfl h) (σ i) with
      ⟨σ', π', τ', h⟩ | ⟨hne, _⟩
    · rw [h]; exact ⟨σ' * σ, π', τ', rfl⟩
    · exact absurd rfl hne

end ChainAndForkChambers

/-! ### 4. Diagram realization and main arithmeticity theorems -/

section Realization

private lemma cdBichar_pair_eq_simpleChain_vertex {K : Type*} [Field K] {m n : ℕ} (hn : n < m)
    {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin n)) (s : Fin m → Bool)
    (hs_lt : ∀ a : Fin m, (ha : a.val < n) → s a = decide ((⟨a.val, ha⟩ : Fin n) ∈ S))
    (hs_n : s ⟨n, hn⟩ = false) {k : Fin m} (hk : k.val < n) :
    cdBichar q s (rootPair k ⟨k.val + 1, by omega⟩ false true)
      (rootPair k ⟨k.val + 1, by omega⟩ false true) =
      (simpleChainGDD n q S).vertexLabel ⟨k.val, hk⟩ := by
  classical
  have hqinv := ne_inv_of_sq_ne_one hq2
  rw [cdBichar_rootPair_self q s (by simp [Fin.ext_iff])]
  by_cases hkn : k.val + 1 < n
  · rw [simpleChainGDD_vertexLabel_of_lt q S hkn]
    have h1 := hs_lt k hk; have h2 := hs_lt ⟨k.val + 1, by omega⟩ hkn
    by_cases hm1 : (⟨k.val, hk⟩ : Fin n) ∈ S <;> by_cases hm2 : (⟨k.val + 1, hkn⟩ : Fin n) ∈ S <;>
      simp [h1, h2, hm1, hm2, hqinv, Ne.symm hqinv]
  · rw [simpleChainGDD_vertexLabel_of_not_lt q S hkn]
    have h1 := hs_lt k hk
    rw [show (⟨k.val + 1, by omega⟩ : Fin m) = ⟨n, hn⟩ from Fin.ext (by dsimp; omega), hs_n]
    by_cases hm1 : (⟨k.val, hk⟩ : Fin n) ∈ S <;> simp [h1, hm1]

private lemma cdBichar_pair_eq_simpleChain_edge {K : Type*} [Field K] {m n : ℕ} (hn : n < m)
    (q : Kˣ) (S : Finset (Fin n)) (s : Fin m → Bool)
    (hs_lt : ∀ a : Fin m, (ha : a.val < n) → s a = decide ((⟨a.val, ha⟩ : Fin n) ∈ S))
    {i j : Fin m} (hij : i ≠ j) (hi : i.val < n) (hj : j.val < n) :
    cdBichar q s (rootPair i ⟨i.val + 1, by omega⟩ false (!false))
      (rootPair j ⟨j.val + 1, by omega⟩ false (!false)) *
    cdBichar q s (rootPair j ⟨j.val + 1, by omega⟩ false (!false))
      (rootPair i ⟨i.val + 1, by omega⟩ false (!false)) =
      (simpleChainGDD n q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  classical
  rw [cdBichar_symm]
  by_cases h1 : j.val = i.val + 1
  · rw [simpleChainGDD_edgeLabel_succ q S (by dsimp; exact h1),
      show (⟨i.val + 1, by omega⟩ : Fin m) = j from Fin.ext h1.symm,
      cdDot_pair_adj s hij (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega), hs_lt j hj]
    by_cases hjm : (⟨j.val, hj⟩ : Fin n) ∈ S <;> simp [hjm]
  · by_cases h2 : i.val = j.val + 1
    · rw [(simpleChainGDD n q S).edgeLabel_symm,
        simpleChainGDD_edgeLabel_succ q S (by dsimp; exact h2), cdDot_comm,
        show (⟨j.val + 1, by omega⟩ : Fin m) = i from Fin.ext h2.symm,
        cdDot_pair_adj s (Ne.symm hij) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega),
        hs_lt i hi]
      by_cases him : (⟨i.val, hi⟩ : Fin n) ∈ S <;> simp [him]
    · have hne_ij : i.val ≠ j.val := Fin.val_ne_of_ne hij
      rw [simpleChainGDD_edgeLabel_of_not_adj q S (by dsimp; exact h1) (by dsimp; exact h2),
        cdDot_pair_disj s hij (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega), zpow_zero]

private lemma simpleChainGDD_neg_one_vertexLabel {K : Type*} [CommRing K] (n : ℕ)
    (S : Finset (Fin n)) (k : Fin n) : (simpleChainGDD n (-1 : Kˣ) S).vertexLabel k = -1 := by
  classical
  by_cases hk : k.val + 1 < n
  · simp [simpleChainGDD_vertexLabel_of_lt _ _ hk]
  · simp [simpleChainGDD_vertexLabel_of_not_lt _ _ hk]

private lemma simpleChainGDD_neg_one_edgeLabel {K : Type*} [CommRing K] (n : ℕ)
    (S : Finset (Fin n)) (i j : Fin n) :
    (simpleChainGDD n (-1 : Kˣ) S).edgeLabel i j =
      (simpleChainGDD n (-1 : Kˣ) ∅).edgeLabel i j := by
  classical
  by_cases h1 : j.val = i.val + 1; · simp [simpleChainGDD_edgeLabel_succ _ _ h1]
  · by_cases h2 : i.val = j.val + 1
    · rw [(simpleChainGDD n (-1 : Kˣ) S).edgeLabel_symm,
        (simpleChainGDD n (-1 : Kˣ) ∅).edgeLabel_symm]
      simp [simpleChainGDD_edgeLabel_succ _ _ h2]
    · simp [simpleChainGDD_edgeLabel_of_not_adj _ _ h1 h2]

/-- Unconditional arithmeticity of Type $C$ / $C(m)$ generalized Dynkin diagrams
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Rows 7, 9, 10) for $m \ge 3$ and $q^2 \neq 1$
over a field of characteristic zero, under standard Lean axioms. -/
theorem isArithmetic_typeC_super {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin (m - 1)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 1) →
      D.vertexLabel k = (simpleChainGDD (m - 1) q S).vertexLabel ⟨k.val, hk⟩)
    (hv_last : D.vertexLabel ⟨m - 1, by omega⟩ = q ^ 2)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 1) → (hj : j.val < m - 1) →
      D.edgeLabel i j = (simpleChainGDD (m - 1) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_attach : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = q⁻¹ ^ 2)
    (he_other : ∀ i : Fin m, i.val < m - 2 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic := by
  classical
  let s : Fin m → Bool := fun a ↦
    if ha : a.val < m - 1 then decide ((⟨a.val, ha⟩ : Fin (m - 1)) ∈ S) else false
  let B₀ := cdChainBasis hm 1 (fun _ ↦ false)
  have harith : IsArithmeticBraiding (bicharMatrix (cdBichar q s) B₀) :=
    isArithmeticBraiding_cdMixed hm hq2 s B₀ ⟨1, 1, fun _ ↦ false, Or.inl rfl⟩
      (cdChainBasis_id_injective hm)
  have hedge_lt : ∀ a b : Fin m, a ≠ b → a.val < b.val →
      cdBichar q s (B₀ a) (B₀ b) * cdBichar q s (B₀ b) (B₀ a) = D.edgeLabel a b := by
    intro a b hab hlt
    by_cases hb : b.val < m - 1
    · have ha : a.val < m - 1 := by omega
      rw [he_lt a b ha hb]
      simpa [B₀, cdChainBasis_lt hm 1 _ ha, cdChainBasis_lt hm 1 _ hb] using
        cdBichar_pair_eq_simpleChain_edge (by omega : m - 1 < m) q S s
          (fun c hc ↦ by simp [s, hc]) hab ha hb
    · have hbeq : b = idxLast hm := Fin.ext (by have := b.isLt; simp; omega); subst hbeq
      have ha : a.val < m - 1 := by simp at hlt; omega
      rw [cdBichar_symm]
      by_cases ha2 : a.val = m - 2
      · have haeq : a = idxPen hm := Fin.ext ha2; subst haeq
        rw [show D.edgeLabel (idxPen hm) (idxLast hm) = q⁻¹ ^ 2 from he_attach]
        simp only [B₀, cdChainBasis_pen, cdChainBasis_last, Equiv.Perm.one_apply,
          cdDot_pair_double_hit s (idxPen_ne_idxLast hm)]
        simp [s, zpow_neg, inv_pow]
      · rw [show D.edgeLabel a (idxLast hm) = 1 from he_other a (by omega)]
        dsimp only [B₀]; rw [cdChainBasis_lt hm 1 _ ha, cdChainBasis_last]
        simp only [Equiv.Perm.one_apply]
        rw [cdDot_pair_double_disj s hab (by simp [Fin.ext_iff]; omega), zpow_zero]
  have hdiag : ofBraiding (bicharMatrix (cdBichar q s) B₀) = D := by
    refine GeneralizedDynkinDiagram.ext (funext fun k ↦ ?_) (funext₂ fun i j ↦ ?_)
    · rw [ofBraiding_vertexLabel, bicharMatrix_eq]
      by_cases hk : k.val < m - 1
      · rw [hv_lt k hk]
        simpa [B₀, cdChainBasis_lt hm 1 _ hk] using
          cdBichar_pair_eq_simpleChain_vertex (m := m) (n := m - 1) (by omega) hq2 S s
            (fun a ha ↦ by simp [s, ha]) (by simp [s]) hk
      · have hkeq : k = idxLast hm := Fin.ext (by have := k.isLt; simp; omega); subst hkeq
        rw [show D.vertexLabel (idxLast hm) = q ^ 2 from hv_last]
        simp [B₀, cdChainBasis_last, cdBichar_rootDouble_self, s]
    · by_cases hij : i = j; · subst hij; simp
      · rw [ofBraiding_edgeLabel_of_ne _ hij]
        change cdBichar q s (B₀ i) (B₀ j) * cdBichar q s (B₀ j) (B₀ i) = D.edgeLabel i j
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact hedge_lt i j hij hlt
        · rw [mul_comm, D.edgeLabel_symm]; exact hedge_lt j i (Ne.symm hij) hgt
  exact hdiag ▸ (isArithmetic_ofBraiding_iff _).mpr harith

private lemma fork_edge_realize {K : Type*} [Field K] {m : ℕ} (hm : 3 ≤ m)
    (q : Kˣ) (S : Finset (Fin (m - 2))) (s : Fin m → Bool)
    (hs_lt : ∀ a : Fin m, (ha : a.val < m - 2) → s a = decide ((⟨a.val, ha⟩ : Fin (m - 2)) ∈ S))
    (hs_pen : s (idxPen hm) = false) (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 2) → (hj : j.val < m - 2) →
      D.edgeLabel i j = (simpleChainGDD (m - 2) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_f1 : D.edgeLabel (idxBr hm) (idxPen hm) = q⁻¹)
    (he_f2 : D.edgeLabel (idxBr hm) (idxLast hm) = q⁻¹)
    (he_leaves : D.edgeLabel (idxPen hm) (idxLast hm) = q ^ (1 - signInt (s (idxLast hm))))
    (he_other1 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i (idxPen hm) = 1)
    (he_other2 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i (idxLast hm) = 1)
    (i j : Fin m) (hij : i ≠ j) :
    cdBichar q s (cdForkBasis hm 1 (fun _ ↦ false) i) (cdForkBasis hm 1 (fun _ ↦ false) j) *
    cdBichar q s (cdForkBasis hm 1 (fun _ ↦ false) j) (cdForkBasis hm 1 (fun _ ↦ false) i) =
      D.edgeLabel i j := by
  let B₀ := cdForkBasis hm 1 (fun _ ↦ false)
  suffices hlt_or : ∀ a b : Fin m, a ≠ b → a.val < b.val →
      cdBichar q s (B₀ a) (B₀ b) * cdBichar q s (B₀ b) (B₀ a) = D.edgeLabel a b by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_or i j hij hlt
    · rw [mul_comm, D.edgeLabel_symm]; exact hlt_or j i (Ne.symm hij) hgt
  intro a b hab hlt
  by_cases hb : b.val < m - 2
  · have ha : a.val < m - 2 := by omega
    rw [he_lt a b ha hb]
    simpa [B₀, cdForkBasis_lt hm 1 _ (by omega : a.val < m - 1),
      cdForkBasis_lt hm 1 _ (by omega : b.val < m - 1)] using
      cdBichar_pair_eq_simpleChain_edge (by omega : m - 2 < m) q S s hs_lt hab ha hb
  · by_cases hb2 : b.val = m - 2
    · have hbeq : b = idxPen hm := Fin.ext hb2; subst hbeq; rw [cdBichar_symm]
      have ha_lt : a.val < m - 1 := by simp at hlt; omega
      by_cases ha3 : a.val = m - 3
      · have haeq : a = idxBr hm := Fin.ext ha3; subst haeq; rw [he_f1]
        simp only [B₀, cdForkBasis_br, cdForkBasis_pen, Equiv.Perm.one_apply]
        rw [cdDot_pair_adj s (by simp [Fin.ext_iff]; omega) (idxPen_ne_idxLast hm)
          (by simp [Fin.ext_iff]; omega), hs_pen]; simp
      · rw [he_other1 a (by simp at hlt; omega),
          show B₀ a = _ from cdForkBasis_lt hm 1 _ ha_lt,
          show B₀ (idxPen hm) = _ from cdForkBasis_pen hm 1 _]
        simp only [Equiv.Perm.one_apply]
        rw [cdDot_pair_disj s hab (by simp [Fin.ext_iff] at hlt ⊢; omega)
          (by simp [Fin.ext_iff] at hlt ⊢; omega) (by simp [Fin.ext_iff] at hlt ⊢; omega),
          zpow_zero]
    · have hbeq : b = idxLast hm := Fin.ext (by have := b.isLt; simp; omega); subst hbeq
      rw [cdBichar_symm]; have ha_lt : a.val < m - 1 := by simp at hlt; omega
      by_cases ha2 : a.val = m - 2
      · have haeq : a = idxPen hm := Fin.ext ha2; subst haeq; rw [he_leaves]
        simp only [B₀, cdForkBasis_pen, cdForkBasis_last, Equiv.Perm.one_apply,
          cdDot_pair_same s (idxPen_ne_idxLast hm), hs_pen, signInt_false]
      · by_cases ha3 : a.val = m - 3
        · have haeq : a = idxBr hm := Fin.ext ha3; subst haeq; rw [he_f2]
          simp only [B₀, cdForkBasis_br, cdForkBasis_last, Equiv.Perm.one_apply]
          rw [cdDot_pair_adj s (by simp [Fin.ext_iff]; omega) (idxPen_ne_idxLast hm)
            (by simp [Fin.ext_iff]; omega), hs_pen]; simp
        · rw [he_other2 a (by simp at hlt; omega),
            show B₀ a = _ from cdForkBasis_lt hm 1 _ ha_lt,
            show B₀ (idxLast hm) = _ from cdForkBasis_last hm 1 _]
          simp only [Equiv.Perm.one_apply]
          rw [cdDot_pair_disj s (by simp [Fin.ext_iff] at hlt ⊢; omega) hab
            (by simp [Fin.ext_iff] at hlt ⊢; omega) (by simp [Fin.ext_iff] at hlt ⊢; omega),
            zpow_zero]

private lemma isArithmetic_typeD_fork_of_sq_ne_one {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 3 ≤ m) {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin (m - 2))) (bLast : Bool)
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 2) →
      D.vertexLabel k = (simpleChainGDD (m - 2) q S).vertexLabel ⟨k.val, hk⟩)
    (hv_f1 : D.vertexLabel (idxPen hm) = if bLast then -1 else q)
    (hv_f2 : D.vertexLabel (idxLast hm) = if bLast then -1 else q)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 2) → (hj : j.val < m - 2) →
      D.edgeLabel i j = (simpleChainGDD (m - 2) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_f1 : D.edgeLabel (idxBr hm) (idxPen hm) = q⁻¹)
    (he_f2 : D.edgeLabel (idxBr hm) (idxLast hm) = q⁻¹)
    (he_leaves : D.edgeLabel (idxPen hm) (idxLast hm) = q ^ (1 - signInt bLast))
    (he_other1 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i (idxPen hm) = 1)
    (he_other2 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i (idxLast hm) = 1) :
    D.IsArithmetic := by
  classical
  let s : Fin m → Bool := fun a ↦
    if ha : a.val < m - 2 then decide ((⟨a.val, ha⟩ : Fin (m - 2)) ∈ S)
    else if a.val = m - 2 then false else bLast
  let B₀ := cdForkBasis hm 1 (fun _ ↦ false)
  have harith : IsArithmeticBraiding (bicharMatrix (cdBichar q s) B₀) :=
    isArithmeticBraiding_cdMixed hm hq2 s B₀ ⟨1, 1, fun _ ↦ false, Or.inr rfl⟩
      (cdForkBasis_id_injective hm)
  have hs_pen : s (idxPen hm) = false := by simp [s]
  have hs_last : s (idxLast hm) = bLast := by
    dsimp only [s]
    rw [dite_eq_right (fun h ↦ by simp at h; omega), ite_eq_right (fun h ↦ by simp at h; omega)]
  have hdiag : ofBraiding (bicharMatrix (cdBichar q s) B₀) = D := by
    refine GeneralizedDynkinDiagram.ext (funext fun k ↦ ?_) (funext₂ fun i j ↦ ?_)
    · rw [ofBraiding_vertexLabel, bicharMatrix_eq]
      by_cases hk : k.val < m - 2
      · rw [hv_lt k hk]
        simpa [B₀, cdForkBasis_lt hm 1 _ (by omega : k.val < m - 1)] using
          cdBichar_pair_eq_simpleChain_vertex (m := m) (n := m - 2) (by omega) hq2 S s
            (fun a ha ↦ by simp [s, ha]) (by simpa [idxPen] using hs_pen) hk
      · by_cases hk2 : k.val = m - 2
        · have hkeq : k = idxPen hm := Fin.ext hk2; subst hkeq; rw [hv_f1]
          simp only [B₀, cdForkBasis_pen, Equiv.Perm.one_apply,
            cdBichar_rootPair_self q s (idxPen_ne_idxLast hm), hs_pen, hs_last]
          cases bLast <;> simp
        · have hkeq : k = idxLast hm := Fin.ext (by have := k.isLt; simp; omega)
          subst hkeq; rw [hv_f2]
          simp only [B₀, cdForkBasis_last, Equiv.Perm.one_apply,
            cdBichar_rootPair_self q s (idxPen_ne_idxLast hm), hs_pen, hs_last]
          cases bLast <;> simp
    · by_cases hij : i = j; · subst hij; simp
      · rw [ofBraiding_edgeLabel_of_ne _ hij]
        exact fork_edge_realize hm q S s (fun a ha ↦ by simp [s, ha]) hs_pen D
          he_lt he_f1 he_f2 (by rw [hs_last]; exact he_leaves) he_other1 he_other2 i j hij
  exact hdiag ▸ (isArithmetic_ofBraiding_iff _).mpr harith

/-- Unconditional arithmeticity of Type $D$ / $D(k, l)$ even-fork generalized Dynkin diagrams
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Rows 8, 10) for $m \ge 3$ and $q \neq 1$ over a
field of characteristic zero, under standard Lean axioms. -/
theorem isArithmetic_typeD_fork_even {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin (m - 2)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 2) →
      D.vertexLabel k = (simpleChainGDD (m - 2) q S).vertexLabel ⟨k.val, hk⟩)
    (hv_f1 : D.vertexLabel ⟨m - 2, by omega⟩ = q)
    (hv_f2 : D.vertexLabel ⟨m - 1, by omega⟩ = q)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 2) → (hj : j.val < m - 2) →
      D.edgeLabel i j = (simpleChainGDD (m - 2) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_f1 : D.edgeLabel ⟨m - 3, by omega⟩ ⟨m - 2, by omega⟩ = q⁻¹)
    (he_f2 : D.edgeLabel ⟨m - 3, by omega⟩ ⟨m - 1, by omega⟩ = q⁻¹)
    (he_leaves : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = 1)
    (he_other1 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i ⟨m - 2, by omega⟩ = 1)
    (he_other2 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic := by
  by_cases hq2 : (q : K) ^ 2 = 1
  · have hqm1 : q = -1 := by
      rcases sq_eq_one_iff.mp hq2 with h1 | hm1
      · exact absurd (Units.ext h1) hq
      · exact Units.ext hm1
    subst hqm1
    let s : Fin m → Bool := fun _ ↦ false
    let B₀ := cdForkBasis hm 1 (fun _ ↦ false)
    have hdiag : ofBraiding (bicharMatrix (cdBichar (-1 : Kˣ) s) B₀) = D := by
      refine GeneralizedDynkinDiagram.ext (funext fun k ↦ ?_) (funext₂ fun i j ↦ ?_)
      · rw [ofBraiding_vertexLabel, bicharMatrix_eq]
        have hlhs : cdBichar (-1 : Kˣ) s (B₀ k) (B₀ k) = -1 := by
          dsimp only [B₀]; unfold cdForkBasis; split_ifs with hk
          · rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply,
              cdBichar_rootPair_self (-1 : Kˣ) s
                (show k ≠ ⟨k.val + 1, by omega⟩ by simp [Fin.ext_iff])]
            simp [s]
          · rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply,
              cdBichar_rootPair_self (-1 : Kˣ) s (idxPen_ne_idxLast hm)]; simp [s]
        rw [hlhs]
        by_cases hk : k.val < m - 2
        · rw [hv_lt k hk, simpleChainGDD_neg_one_vertexLabel]
        · by_cases hk2 : k.val = m - 2
          · rw [show k = idxPen hm from Fin.ext hk2]; exact hv_f1.symm
          · rw [show k = idxLast hm from Fin.ext (by have := k.isLt; simp; omega)]; exact hv_f2.symm
      · by_cases hij : i = j; · subst hij; simp
        · rw [ofBraiding_edgeLabel_of_ne _ hij]
          exact fork_edge_realize hm (-1 : Kˣ) ∅ s (fun _ _ ↦ by simp [s]) rfl D
            (fun a b ha hb ↦ by rw [he_lt a b ha hb, simpleChainGDD_neg_one_edgeLabel])
            he_f1 he_f2 (by simpa [s] using (show D.edgeLabel (idxPen hm) (idxLast hm) = 1
              from he_leaves)) he_other1 he_other2 i j hij
    exact hdiag ▸ (isArithmetic_ofBraiding_iff _).mpr (isArithmeticBraiding_pureFork hm hq)
  · exact isArithmetic_typeD_fork_of_sq_ne_one hm hq2 S false D hv_lt hv_f1 hv_f2 he_lt he_f1 he_f2
      (by simpa using (show D.edgeLabel (idxPen hm) (idxLast hm) = 1 from he_leaves))
      he_other1 he_other2

/-- Unconditional arithmeticity of Type $D$ / $D(k, l)$ odd-fork generalized Dynkin diagrams
(Heckenberger, *Adv. Math.* **220**, 2009, Table C, Rows 9–10) for $m \ge 3$ and $q^2 \neq 1$ over
a field of characteristic zero, under standard Lean axioms. -/
theorem isArithmetic_typeD_fork_odd {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) (S : Finset (Fin (m - 2)))
    (D : GeneralizedDynkinDiagram (Fin m) Kˣ)
    (hv_lt : ∀ k : Fin m, (hk : k.val < m - 2) →
      D.vertexLabel k = (simpleChainGDD (m - 2) q S).vertexLabel ⟨k.val, hk⟩)
    (hv_f1 : D.vertexLabel ⟨m - 2, by omega⟩ = -1)
    (hv_f2 : D.vertexLabel ⟨m - 1, by omega⟩ = -1)
    (he_lt : ∀ i j : Fin m, (hi : i.val < m - 2) → (hj : j.val < m - 2) →
      D.edgeLabel i j = (simpleChainGDD (m - 2) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (he_f1 : D.edgeLabel ⟨m - 3, by omega⟩ ⟨m - 2, by omega⟩ = q⁻¹)
    (he_f2 : D.edgeLabel ⟨m - 3, by omega⟩ ⟨m - 1, by omega⟩ = q⁻¹)
    (he_leaves : D.edgeLabel ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩ = q ^ 2)
    (he_other1 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i ⟨m - 2, by omega⟩ = 1)
    (he_other2 : ∀ i : Fin m, i.val < m - 3 → D.edgeLabel i ⟨m - 1, by omega⟩ = 1) :
    D.IsArithmetic :=
  isArithmetic_typeD_fork_of_sq_ne_one hm hq2 S true D hv_lt hv_f1 hv_f2 he_lt he_f1 he_f2
    (by simpa [zpow_ofNat] using (show D.edgeLabel (idxPen hm) (idxLast hm) = q ^ 2 from he_leaves))
    he_other1 he_other2

end Realization

end PaperLib.NicholsAlgebra
