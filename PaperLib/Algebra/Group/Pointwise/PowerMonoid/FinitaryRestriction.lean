/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Automorphism
public import Mathlib.Algebra.Regular.Defs

import Mathlib.Algebra.Regular.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finitary Restriction Theorems for Isomorphisms of Large and Reduced Power Semigroups

This module proves finiteness of left and right factor equations $X \cdot A = B$ and $A \cdot X = B$
when $A$ contains a regular element and $B$ is finite, establishes exponential and linear lower
bounds on solution counts for $X \cdot A = A^n$ ($n > 2$) in $\mathcal{P}_1(H)$ and
$A^{2n} = A^n \cdot X$ ($n > 1$) in $\mathcal{P}(H)$, and proves that every isomorphism between
reduced power monoids of monoids or between large power semigroups of cancellative commutative
semigroups restricts to an isomorphism between the corresponding finitary subobjects, all
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ReducedPowerMonoid.restrictFinMulEquiv`, `ReducedAddPowerMonoid.restrictFinAddEquiv`:
  restriction of a monoid isomorphism between reduced power monoids to reduced finitary power
  monoids.
- `PowerSemigroup.restrictFinMulEquiv`, `AddPowerSemigroup.restrictFinAddEquiv`:
  restriction of a semigroup isomorphism between large power semigroups of cancellative commutative
  semigroups to finitary power semigroups.
- `PowerSemigroup.restrictReducedFinMulEquivOfConjectureB`,
  `AddPowerSemigroup.restrictReducedFinAddEquivOfConjectureB`: conditional restriction of an
  automorphism of $\mathcal{P}(H)$ to $\mathcal{P}_{\mathrm{fin}, 1}(H)$ /
  $\mathcal{P}_{\mathrm{fin}, 0}(H)$ assuming `ConjectureB`.

## Main results

- `PowerSemigroup.finite_setOf_mul_eq`, `PowerSemigroup.finite_setOf_mul_eq_left` (and
  `@[to_additive]` counterparts `AddPowerSemigroup.finite_setOf_add_eq`,
  `AddPowerSemigroup.finite_setOf_add_eq_left`): finiteness of solution sets to $X \cdot A = B$
  and $A \cdot X = B$ when $B$ is finite and $A$ contains a regular element.
- `ReducedPowerMonoid.exists_injective_set_compl_one_to_mul_eq_pow`,
  `ReducedPowerMonoid.finite_of_finite_setOf_mul_eq_pow`,
  `ReducedPowerMonoid.two_pow_ncard_sub_one_le_ncard_mul_eq_pow`,
  `ReducedPowerMonoid.finite_map_iff_of_mulEquiv`,
  `ReducedPowerMonoid.toReducedPowerMonoid_restrictFinMulEquiv_apply` (and `@[to_additive]`
  counterparts): exponential lower bound $2^{|A|-1}$ on solutions to $X \cdot A = A^n$ ($n > 2$)
  and finiteness preservation for reduced power monoid isomorphisms.
- `PowerSemigroup.exists_injective_option_to_pow_two_mul_eq`,
  `PowerSemigroup.finite_of_finite_setOf_pow_two_mul_eq`,
  `PowerSemigroup.ncard_le_ncard_pow_two_mul_eq`, `PowerSemigroup.finite_map_iff_of_mulEquiv`,
  `PowerSemigroup.toPowerSemigroup_restrictFinMulEquiv_apply` (and `@[to_additive]` counterparts):
  linear lower bound $|A|$ on solutions to $A^{2n} = A^n \cdot X$ ($n > 1$) and finiteness
  preservation for large power semigroup isomorphisms of cancellative commutative semigroups.

## References

- S. Tringali and K. Wen, *On the automorphisms of the power semigroups of a numerical semigroup*,
  Transactions of the London Mathematical Society **13** (2026), no. 1, Art. ID e70030, 11 pp.,
  doi:10.1112/tlm3.70030.
- S. Tringali, *On the isomorphism problem for power semigroups*, in Recent Progress in Ring and
  Factorization Theory (Graz, Austria, July 10–14, 2023), Springer Proc. Math. Stat. **477**,
  Springer, 2025, pp. 429–437.

## Tags

power semigroup, reduced power monoid, finitary power monoid, finitary restriction
-/

public section

section FinitaryRestriction

open scoped Pointwise

namespace PowerSemigroup

/-- If $B \in \mathcal{P}(H)$ is finite and $A \in \mathcal{P}(H)$ contains a right-regular
element, then $\{X \in \mathcal{P}(H) \mid X \cdot A = B\}$ is finite. -/
@[to_additive
/-- If $B \in \mathcal{P}(H)$ is finite and $A \in \mathcal{P}(H)$ contains an add-right-regular
element, then $\{X \in \mathcal{P}(H) \mid X + A = B\}$ is finite. -/]
theorem finite_setOf_mul_eq {H : Type*} [Semigroup H] {A B : PowerSemigroup H}
    (hB : (B : Set H).Finite) (ha : ∃ a ∈ A, IsRightRegular a) :
    {X : PowerSemigroup H | X * A = B}.Finite := by
  obtain ⟨a, haA, haReg⟩ := ha
  have hpre : ((fun x ↦ x * a) ⁻¹' (B : Set H)).Finite := hB.preimage haReg.injOn
  have hsub : (fun X : PowerSemigroup H ↦ (X : Set H)) '' {X | X * A = B} ⊆
      ((fun x ↦ x * a) ⁻¹' (B : Set H)).powerset := by
    rintro _ ⟨X, hX : X * A = B, rfl⟩ x hx
    rw [Set.mem_preimage, SetLike.mem_coe, ← hX]
    exact mem_mul.mpr ⟨x, hx, a, haA, rfl⟩
  exact (hpre.powerset.subset hsub).of_finite_image SetLike.coe_injective.injOn

/-- If $B \in \mathcal{P}(H)$ is finite and $A \in \mathcal{P}(H)$ contains a left-regular
element, then $\{X \in \mathcal{P}(H) \mid A \cdot X = B\}$ is finite. -/
@[to_additive
/-- If $B \in \mathcal{P}(H)$ is finite and $A \in \mathcal{P}(H)$ contains an add-left-regular
element, then $\{X \in \mathcal{P}(H) \mid A + X = B\}$ is finite. -/]
theorem finite_setOf_mul_eq_left {H : Type*} [Semigroup H] {A B : PowerSemigroup H}
    (hB : (B : Set H).Finite) (ha : ∃ a ∈ A, IsLeftRegular a) :
    {X : PowerSemigroup H | A * X = B}.Finite := by
  obtain ⟨a, haA, haReg⟩ := ha
  have hpre : ((fun x ↦ a * x) ⁻¹' (B : Set H)).Finite := hB.preimage haReg.injOn
  have hsub : (fun X : PowerSemigroup H ↦ (X : Set H)) '' {X | A * X = B} ⊆
      ((fun x ↦ a * x) ⁻¹' (B : Set H)).powerset := by
    rintro _ ⟨X, hX : A * X = B, rfl⟩ x hx
    rw [Set.mem_preimage, SetLike.mem_coe, ← hX]
    exact mem_mul.mpr ⟨a, haA, x, hx, rfl⟩
  exact (hpre.powerset.subset hsub).of_finite_image SetLike.coe_injective.injOn

end PowerSemigroup

namespace ReducedPowerMonoid

@[to_additive]
private def complOneSubSet {H : Type*} [Monoid H] (A : ReducedPowerMonoid H) (n : ℕ)
    (B : Set ↥((A : Set H) \ {1})) : ReducedPowerMonoid H :=
  ⟨((A ^ (n - 1) : ReducedPowerMonoid H) : Set H) \ (Subtype.val '' B),
    ⟨(A ^ (n - 1)).property, by
      rintro ⟨x, _, hx1⟩
      exact x.property.2 (Set.mem_singleton_iff.mpr hx1)⟩⟩

@[to_additive]
private lemma complOneSubSet_mul_eq {H : Type*} [Monoid H] (A : ReducedPowerMonoid H)
    {n : ℕ} (hn : 2 < n) (B : Set ↥((A : Set H) \ {1})) :
    complOneSubSet A n B * A = A ^ n := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hsq_sub : ((A ^ 2 : ReducedPowerMonoid H) : Set H) ⊆
      ((A ^ (n - 1) : ReducedPowerMonoid H) : Set H) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n - 1)
    rw [hk, pow_add]
    exact left_subset_mul (A ^ 2) (A ^ k)
  apply le_antisymm
  · rw [← hn1, pow_succ_eq_mul]
    exact mul_subset_mul Set.sdiff_subset (Set.Subset.refl _)
  · rw [← hn1, pow_succ_eq_mul]
    rintro z hz
    obtain ⟨y, hy, a, ha, rfl⟩ := mem_mul.mp hz
    by_cases hyB : y ∈ Subtype.val '' B
    · obtain ⟨⟨y', hy'A, _⟩, _, rfl⟩ := hyB
      have hya_pow : y' * a ∈ ((A ^ (n - 1) : ReducedPowerMonoid H) : Set H) := by
        apply hsq_sub
        rw [sq']
        exact mem_mul.mpr ⟨y', hy'A, a, ha, rfl⟩
      by_cases hyaB : y' * a ∈ Subtype.val '' B
      · obtain ⟨⟨w, hwA, _⟩, _, hw_eq⟩ := hyaB
        exact mem_mul.mpr ⟨1, (complOneSubSet A n B).one_mem, y' * a, hw_eq ▸ hwA, one_mul _⟩
      · exact mem_mul.mpr ⟨y' * a, ⟨hya_pow, hyaB⟩, 1, A.one_mem, mul_one _⟩
    · exact mem_mul.mpr ⟨y, ⟨hy, hyB⟩, a, ha, rfl⟩

@[to_additive]
private lemma complOneSubSet_injective {H : Type*} [Monoid H] (A : ReducedPowerMonoid H)
    {n : ℕ} (hn : 2 < n) :
    Function.Injective (complOneSubSet A n) := by
  intro B₁ B₂ h
  have hset : ((A ^ (n - 1) : ReducedPowerMonoid H) : Set H) \ (Subtype.val '' B₁) =
      ((A ^ (n - 1) : ReducedPowerMonoid H) : Set H) \ (Subtype.val '' B₂) :=
    congrArg SetLike.coe h
  have himg (B : Set ↥((A : Set H) \ {1})) :
      Subtype.val '' B ⊆ ((A ^ (n - 1) : ReducedPowerMonoid H) : Set H) := by
    rintro _ ⟨x, _, rfl⟩
    exact subset_pow_of_ne_zero A (by omega : n - 1 ≠ 0) x.property.1
  have himg_eq : Subtype.val '' B₁ = Subtype.val '' B₂ := by
    rw [← Set.sdiff_sdiff_cancel_left (himg B₁), ← Set.sdiff_sdiff_cancel_left (himg B₂), hset]
  exact Subtype.val_injective.image_injective himg_eq

/-- For a monoid $H$, $A \in \mathcal{P}_1(H)$, and $n > 2$, sending
$B \subseteq A \setminus \{1\}$ to $A^{n-1} \setminus B$ defines an injective map into
$\{X \in \mathcal{P}_1(H) \mid X \cdot A = A^n\}$. -/
@[to_additive
/-- For an additive monoid $H$, $A \in \mathcal{P}_0(H)$, and $n > 2$, sending
$B \subseteq A \setminus \{0\}$ to $(n - 1) \cdot A \setminus B$ defines an injective map into
$\{X \in \mathcal{P}_0(H) \mid X + A = n \cdot A\}$. -/]
theorem exists_injective_set_compl_one_to_mul_eq_pow {H : Type*} [Monoid H]
    (A : ReducedPowerMonoid H) {n : ℕ} (hn : 2 < n) :
    ∃ f : Set ↥((A : Set H) \ {1}) → {X : ReducedPowerMonoid H // X * A = A ^ n},
      Function.Injective f :=
  ⟨fun B ↦ ⟨complOneSubSet A n B, complOneSubSet_mul_eq A hn B⟩,
   fun _ _ h ↦ complOneSubSet_injective A hn (congrArg Subtype.val h)⟩

/-- In a monoid $H$, if $n > 2$ and $\{X \in \mathcal{P}_1(H) \mid X \cdot A = A^n\}$ is finite,
then $A$ is finite. -/
@[to_additive
/-- In an additive monoid $H$, if $n > 2$ and $\{X \in \mathcal{P}_0(H) \mid X + A = n \cdot A\}$
is finite, then $A$ is finite. -/]
theorem finite_of_finite_setOf_mul_eq_pow {H : Type*} [Monoid H]
    {A : ReducedPowerMonoid H} {n : ℕ} (hn : 2 < n)
    (hfin : {X : ReducedPowerMonoid H | X * A = A ^ n}.Finite) :
    (A : Set H).Finite := by
  obtain ⟨f, hf⟩ := exists_injective_set_compl_one_to_mul_eq_pow A hn
  have : Finite {X : ReducedPowerMonoid H // X * A = A ^ n} := hfin.to_subtype
  have : Finite (Set ↥((A : Set H) \ {1})) := Finite.of_injective f hf
  have : Finite ↥((A : Set H) \ {1}) := Finite.of_injective Set.singleton Set.singleton_injective
  exact ((Set.toFinite ((A : Set H) \ {1})).insert 1).subset fun x hx ↦
    (eq_or_ne x 1).imp_right fun hne ↦ ⟨hx, hne⟩

/-- In a monoid $H$, if $n > 2$ and $\{X \in \mathcal{P}_1(H) \mid X \cdot A = A^n\}$ is finite,
then $2^{|A| - 1} \le |\{X \in \mathcal{P}_1(H) \mid X \cdot A = A^n\}|$. -/
@[to_additive
/-- In an additive monoid $H$, if $n > 2$ and $\{X \in \mathcal{P}_0(H) \mid X + A = n \cdot A\}$
is finite, then $2^{|A| - 1} \le |\{X \in \mathcal{P}_0(H) \mid X + A = n \cdot A\}|$. -/]
theorem two_pow_ncard_sub_one_le_ncard_mul_eq_pow {H : Type*} [Monoid H]
    {A : ReducedPowerMonoid H} {n : ℕ} (hn : 2 < n)
    (hfin : {X : ReducedPowerMonoid H | X * A = A ^ n}.Finite) :
    2 ^ ((A : Set H).ncard - 1) ≤ {X : ReducedPowerMonoid H | X * A = A ^ n}.ncard := by
  have hAfin : (A : Set H).Finite := finite_of_finite_setOf_mul_eq_pow hn hfin
  obtain ⟨f, hf⟩ := exists_injective_set_compl_one_to_mul_eq_pow A hn
  have : Finite {X : ReducedPowerMonoid H // X * A = A ^ n} := hfin.to_subtype
  have : Finite ↥((A : Set H) \ {1}) := (hAfin.sdiff).to_subtype
  let S : Set (ReducedPowerMonoid H) := {X | X * A = A ^ n}
  have hle : Nat.card (Set ↥((A : Set H) \ {1})) ≤ S.ncard := by
    rw [← Nat.card_coe_set_eq S]
    exact Nat.card_le_card_of_injective f hf
  have hset_card : Nat.card (Set ↥((A : Set H) \ {1})) = 2 ^ ((A : Set H).ncard - 1) := by
    classical
    cases nonempty_fintype ↥((A : Set H) \ {1})
    rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem A.one_mem]
  rwa [hset_card] at hle

@[to_additive]
private lemma finite_of_finite_map_of_mulEquiv {H K : Type*} [Monoid H]
    [Monoid K] (f : ReducedPowerMonoid H ≃* ReducedPowerMonoid K)
    {X : ReducedPowerMonoid H} (hfX : (f X : Set K).Finite) :
    (X : Set H).Finite := by
  have hfX3 : (((f X) ^ 3 : ReducedPowerMonoid K) : Set K).Finite := by
    rw [pow_succ, pow_two, coe_mul, coe_mul]
    exact (hfX.mul hfX).mul hfX
  have hsolK_ps :
      {Y : PowerSemigroup K | Y * toPowerSemigroup (f X) = toPowerSemigroup ((f X) ^ 3)}.Finite :=
    PowerSemigroup.finite_setOf_mul_eq hfX3 ⟨1, (f X).one_mem, isRegular_one.right⟩
  have hsolK : {Y : ReducedPowerMonoid K | Y * f X = (f X) ^ 3}.Finite := by
    refine (hsolK_ps.subset ?_).of_finite_image toPowerSemigroup_injective.injOn
    rintro _ ⟨Y, hY : Y * f X = (f X) ^ 3, rfl⟩
    change toPowerSemigroup Y * toPowerSemigroup (f X) = toPowerSemigroup ((f X) ^ 3)
    rw [← map_mul, hY]
  have hsolH : {Z : ReducedPowerMonoid H | Z * X = X ^ 3}.Finite := by
    refine (hsolK.subset ?_).of_finite_image f.injective.injOn
    rintro _ ⟨Z, hZ : Z * X = X ^ 3, rfl⟩
    change f Z * f X = (f X) ^ 3
    rw [← map_mul, ← map_pow, hZ]
  exact finite_of_finite_setOf_mul_eq_pow (by omega : 2 < 3) hsolH

/-- Any multiplicative isomorphism $f : \mathcal{P}_1(H) \simeq^* \mathcal{P}_1(K)$ between
reduced power monoids of monoids preserves and reflects finiteness. -/
@[to_additive
/-- Any additive isomorphism $f : \mathcal{P}_0(H) \simeq^+ \mathcal{P}_0(K)$ between reduced
additive power monoids of additive monoids preserves and reflects finiteness. -/]
theorem finite_map_iff_of_mulEquiv {H K : Type*} [Monoid H]
    [Monoid K] (f : ReducedPowerMonoid H ≃* ReducedPowerMonoid K)
    (X : ReducedPowerMonoid H) :
    (f X : Set K).Finite ↔ (X : Set H).Finite :=
  ⟨finite_of_finite_map_of_mulEquiv f, fun hX ↦ by
    have hsymm : (f.symm (f X) : Set H).Finite := by
      simpa only [MulEquiv.symm_apply_apply] using hX
    exact finite_of_finite_map_of_mulEquiv f.symm hsymm⟩

/-- Restricting a multiplicative isomorphism $f : \mathcal{P}_1(H) \simeq^* \mathcal{P}_1(K)$
between reduced power monoids of monoids to finite subsets yields an isomorphism
$\mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$. -/
@[expose, to_additive
/-- Restricting an additive isomorphism $f : \mathcal{P}_0(H) \simeq^+ \mathcal{P}_0(K)$ between
reduced additive power monoids of additive monoids to finite subsets yields
an additive isomorphism
$\mathcal{P}_{\mathrm{fin}, 0}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(K)$. -/]
def restrictFinMulEquiv {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedPowerMonoid H ≃* ReducedPowerMonoid K) :
    ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K where
  toFun X := ⟨(f (ReducedFinPowerMonoid.toReducedPowerMonoid X) : Set K),
    (finite_map_iff_of_mulEquiv f _).mpr X.coe_finite,
    (f (ReducedFinPowerMonoid.toReducedPowerMonoid X)).one_mem⟩
  invFun Y := ⟨(f.symm (ReducedFinPowerMonoid.toReducedPowerMonoid Y) : Set H),
    (finite_map_iff_of_mulEquiv f.symm _).mpr Y.coe_finite,
    (f.symm (ReducedFinPowerMonoid.toReducedPowerMonoid Y)).one_mem⟩
  left_inv X := ReducedFinPowerMonoid.toReducedPowerMonoid_injective (f.symm_apply_apply _)
  right_inv Y := ReducedFinPowerMonoid.toReducedPowerMonoid_injective (f.apply_symm_apply _)
  map_mul' X₁ X₂ := ReducedFinPowerMonoid.toReducedPowerMonoid_injective (by
    change f (ReducedFinPowerMonoid.toReducedPowerMonoid (X₁ * X₂)) =
      f (ReducedFinPowerMonoid.toReducedPowerMonoid X₁) *
        f (ReducedFinPowerMonoid.toReducedPowerMonoid X₂)
    rw [map_mul, map_mul])

/-- Forgetting finiteness commutes with `ReducedPowerMonoid.restrictFinMulEquiv`. -/
@[to_additive (attr := simp, grind =) toReducedAddPowerMonoid_restrictFinAddEquiv_apply
/-- Forgetting finiteness commutes with `ReducedAddPowerMonoid.restrictFinAddEquiv`. -/]
lemma toReducedPowerMonoid_restrictFinMulEquiv_apply {H K : Type*} [Monoid H]
    [Monoid K] (f : ReducedPowerMonoid H ≃* ReducedPowerMonoid K)
    (X : ReducedFinPowerMonoid H) :
    ReducedFinPowerMonoid.toReducedPowerMonoid (restrictFinMulEquiv f X) =
      f (ReducedFinPowerMonoid.toReducedPowerMonoid X) := rfl

end ReducedPowerMonoid

namespace PowerSemigroup

@[to_additive]
private def semigroupPow {S : Type*} [Semigroup S] (x : S) (n : ℕ+) : S :=
  Nat.rec x (fun _ acc ↦ acc * x) n.natPred

@[to_additive]
private lemma semigroupPow_one {S : Type*} [Semigroup S] (x : S) : semigroupPow x 1 = x := rfl

@[to_additive]
private lemma semigroupPow_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ+) :
    semigroupPow x (n + 1) = semigroupPow x n * x := by
  have hpred : (n + 1).natPred = n.natPred + 1 := by
    have hn : 0 < (n : ℕ) := n.pos
    simp only [PNat.natPred, PNat.add_coe, PNat.one_coe]
    omega
  simp only [semigroupPow, hpred]

@[to_additive]
private lemma semigroupPow_mem_ppow {H : Type*} [Semigroup H] {A : PowerSemigroup H} {x : H}
    (hx : x ∈ A) (n : ℕ+) : semigroupPow x n ∈ A ^ n := by
  induction n using PNat.recOn with
  | one => simpa only [semigroupPow_one, ppow_one] using hx
  | succ n ih =>
    rw [semigroupPow_succ, ppow_succ]
    exact mem_mul.mpr ⟨semigroupPow x n, ih, x, hx, rfl⟩

@[to_additive]
private lemma isRightRegular_semigroupPow {H : Type*} [Semigroup H] [IsCancelMul H] (x : H)
    (n : ℕ+) : IsRightRegular (semigroupPow x n) := by
  induction n using PNat.recOn with
  | one => exact mul_left_injective x
  | succ n ih => rw [semigroupPow_succ]; exact ih.mul (mul_left_injective x)

@[to_additive]
private lemma exists_mem_ppow_mul_semigroupPow_eq_sq {H : Type*} [CommSemigroup H]
    {A : PowerSemigroup H} {x₁ x : H} (hx₁ : x₁ ∈ A) (hx : x ∈ A) {n : ℕ+} (hn : 1 < n) :
    ∃ u ∈ ((A ^ n : PowerSemigroup H) : Set H),
      (semigroupPow x₁ (n - 1) * x) * (semigroupPow x₁ (n - 1) * x) =
        u * semigroupPow x₁ n := by
  have hn1 : (n - 1) + 1 = n := PNat.sub_add_of_lt hn
  by_cases hn2 : n - 1 = 1
  · refine ⟨x * x, ?_, ?_⟩
    · rw [← hn1, hn2, ppow_succ, ppow_one]
      exact mem_mul.mpr ⟨x, hx, x, hx, rfl⟩
    · rw [hn2, semigroupPow_one, ← hn1, hn2, semigroupPow_succ, semigroupPow_one]
      ac_rfl
  · obtain ⟨k, hk⟩ := PNat.exists_eq_succ_of_ne_one hn2
    refine ⟨semigroupPow x₁ k * (x * x), ?_, ?_⟩
    · have hn_k : (k + 1) + 1 = n := hk ▸ hn1
      rw [← hn_k, ppow_succ, ppow_succ]
      have hkx : semigroupPow x₁ k * x ∈ A ^ k * A :=
        mem_mul.mpr ⟨semigroupPow x₁ k, semigroupPow_mem_ppow hx₁ k, x, hx, rfl⟩
      have hkx2 : (semigroupPow x₁ k * x) * x ∈ (A ^ k * A) * A :=
        mem_mul.mpr ⟨semigroupPow x₁ k * x, hkx, x, hx, rfl⟩
      simpa only [mul_assoc] using SetLike.mem_coe.mpr hkx2
    · rw [hk, semigroupPow_succ, ← hn1, hk, semigroupPow_succ, semigroupPow_succ]
      ac_rfl

@[to_additive]
private noncomputable def optionToMulEqPow {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (A : PowerSemigroup H) (x₁ : H) (hx₁ : x₁ ∈ A) (n : ℕ+) (hn : 1 < n) :
    Option ↥((A : Set H) \ {x₁}) → PowerSemigroup H
  | none => A ^ n
  | some x =>
    ⟨((A ^ n : PowerSemigroup H) : Set H) \ {semigroupPow x₁ (n - 1) * x.val},
      ⟨semigroupPow x₁ n, semigroupPow_mem_ppow hx₁ n, fun hmem ↦ by
        have heq : semigroupPow x₁ n = semigroupPow x₁ (n - 1) * x.val :=
          Set.mem_singleton_iff.mp hmem
        rw [← PNat.sub_add_of_lt hn, semigroupPow_succ] at heq
        exact x.property.2 (Set.mem_singleton_iff.mpr (mul_left_cancel heq).symm)⟩⟩

@[to_additive]
private lemma optionToMulEqPow_spec {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (A : PowerSemigroup H) (x₁ : H) (hx₁ : x₁ ∈ A) (n : ℕ+) (hn : 1 < n)
    (u : Option ↥((A : Set H) \ {x₁})) :
    A ^ (2 * n) = A ^ n * optionToMulEqPow A x₁ hx₁ n hn u := by
  cases u with
  | none => exact ppow_two_mul A n
  | some x =>
    have hn1 : (n - 1) + 1 = n := PNat.sub_add_of_lt hn
    let w := semigroupPow x₁ (n - 1) * x.val
    rw [ppow_two_mul]
    -- Step 1: Inclusion `A ^ n * Y_x ⊆ A ^ n * A ^ n` is immediate from `Y_x ⊆ A ^ n`.
    apply le_antisymm _
      (SetLike.coe_subset_coe.mp (Set.mul_subset_mul (Set.Subset.refl _) Set.sdiff_subset))
    -- Step 2: For `a * b ∈ A ^ n * A ^ n`, handle `b ≠ w`, `a ≠ w` by commutativity, and `w * w`.
    rintro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
    by_cases hbw : b = w
    · by_cases haw : a = w
      · subst haw hbw
        have hv_mem : semigroupPow x₁ n ∈ optionToMulEqPow A x₁ hx₁ n hn (some x) := by
          refine ⟨semigroupPow_mem_ppow hx₁ n, fun hmem ↦ ?_⟩
          have heq : semigroupPow x₁ (n - 1) * x₁ = semigroupPow x₁ (n - 1) * x.val := by
            rw [← semigroupPow_succ, hn1]
            exact Set.mem_singleton_iff.mp hmem
          exact x.property.2 (Set.mem_singleton_iff.mpr (mul_left_cancel heq).symm)
        obtain ⟨u, hu, heq_ww⟩ := exists_mem_ppow_mul_semigroupPow_eq_sq hx₁ x.property.1 hn
        rw [show w * w = u * semigroupPow x₁ n from heq_ww]
        exact mem_mul.mpr ⟨u, hu, semigroupPow x₁ n, hv_mem, rfl⟩
      · rw [mul_comm]
        have ha' : a ∈ optionToMulEqPow A x₁ hx₁ n hn (some x) :=
          ⟨ha, Set.mem_singleton_iff.not.mpr haw⟩
        exact mem_mul.mpr ⟨a, ha', b, hb, rfl⟩
    · have hb' : b ∈ optionToMulEqPow A x₁ hx₁ n hn (some x) :=
        ⟨hb, Set.mem_singleton_iff.not.mpr hbw⟩
      exact mem_mul.mpr ⟨a, ha, b, hb', rfl⟩

@[to_additive]
private lemma optionToMulEqPow_injective {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (A : PowerSemigroup H) (x₁ : H) (hx₁ : x₁ ∈ A) (n : ℕ+) (hn : 1 < n) :
    Function.Injective (optionToMulEqPow A x₁ hx₁ n hn) := by
  have hn1 : (n - 1) + 1 = n := PNat.sub_add_of_lt hn
  have hw_mem (x : ↥((A : Set H) \ {x₁})) :
      semigroupPow x₁ (n - 1) * x.val ∈ ((A ^ n : PowerSemigroup H) : Set H) := by
    rw [← hn1, ppow_succ]
    exact mem_mul.mpr ⟨semigroupPow x₁ (n - 1), semigroupPow_mem_ppow hx₁ (n -
        1), x.val, x.property.1, rfl⟩
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y =>
      have hy : semigroupPow x₁ (n - 1) * y.val ∈ optionToMulEqPow A x₁ hx₁ n hn (some y) :=
        h ▸ hw_mem y
      exact False.elim (hy.2 (Set.mem_singleton_iff.mpr rfl))
  | some x =>
    cases v with
    | none =>
      have hx : semigroupPow x₁ (n - 1) * x.val ∈ optionToMulEqPow A x₁ hx₁ n hn (some x) :=
        h.symm ▸ hw_mem x
      exact False.elim (hx.2 (Set.mem_singleton_iff.mpr rfl))
    | some y =>
      have hset : ((A ^ n : PowerSemigroup H) : Set H) \ {semigroupPow x₁ (n - 1) * x.val} =
          ((A ^ n : PowerSemigroup H) : Set H) \ {semigroupPow x₁ (n - 1) * y.val} :=
        congrArg SetLike.coe h
      have hsing : ({semigroupPow x₁ (n - 1) * x.val} : Set H) =
          {semigroupPow x₁ (n - 1) * y.val} := by
        rw [← Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.mpr (hw_mem x)),
          ← Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.mpr (hw_mem y)), hset]
      exact congrArg some (Subtype.ext (mul_left_cancel (Set.singleton_eq_singleton_iff.mp hsing)))

/-- For a cancellative commutative semigroup $H$, $A \in \mathcal{P}(H)$, and $n > 1$, choosing
$x_1 \in A$ yields an injective map from `Option ↥((A : Set H) \ {x₁})` into
$\{X \in \mathcal{P}(H) \mid A^{2n} = A^n \cdot X\}$. -/
@[to_additive
/-- For a cancellative commutative additive semigroup $H$, $A \in \mathcal{P}(H)$, and $n > 1$,
choosing $x_1 \in A$ yields an injective map from `Option ↥((A : Set H) \ {x₁})` into
$\{X \in \mathcal{P}(H) \mid (2 n) \cdot A = n \cdot A + X\}$. -/]
theorem exists_injective_option_to_pow_two_mul_eq {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (A : PowerSemigroup H) {n : ℕ+} (hn : 1 < n) :
    ∃ x₁ ∈ A,
      ∃ f : Option ↥((A : Set H) \ {x₁}) → {X : PowerSemigroup H // A ^ (2 * n) = A ^ n * X},
        Function.Injective f := by
  obtain ⟨x₁, hx₁⟩ := A.coe_nonempty
  exact ⟨x₁, hx₁, fun u ↦ ⟨optionToMulEqPow A x₁ hx₁ n hn u, optionToMulEqPow_spec A x₁ hx₁ n hn u⟩,
    fun _ _ h ↦ optionToMulEqPow_injective A x₁ hx₁ n hn (congrArg Subtype.val h)⟩

/-- In a cancellative commutative semigroup $H$, if $n > 1$ and
$\{X \in \mathcal{P}(H) \mid A^{2n} = A^n \cdot X\}$ is finite, then $A$ is finite. -/
@[to_additive
/-- In a cancellative commutative additive semigroup $H$, if $n > 1$ and
$\{X \in \mathcal{P}(H) \mid (2 n) \cdot A = n \cdot A + X\}$ is finite, then $A$ is finite. -/]
theorem finite_of_finite_setOf_pow_two_mul_eq {H : Type*} [CommSemigroup H] [IsCancelMul H]
    {A : PowerSemigroup H} {n : ℕ+} (hn : 1 < n)
    (hfin : {X : PowerSemigroup H | A ^ (2 * n) = A ^ n * X}.Finite) :
    (A : Set H).Finite := by
  obtain ⟨x₁, _, f, hf⟩ := exists_injective_option_to_pow_two_mul_eq A hn
  have : Finite {X : PowerSemigroup H // A ^ (2 * n) = A ^ n * X} := hfin.to_subtype
  have : Finite (Option ↥((A : Set H) \ {x₁})) := Finite.of_injective f hf
  have : Finite ↥((A : Set H) \ {x₁}) := Finite.of_injective Option.some (Option.some_injective _)
  exact ((Set.toFinite ((A : Set H) \ {x₁})).insert x₁).subset fun x hx ↦
    (eq_or_ne x x₁).imp_right fun hne ↦ ⟨hx, hne⟩

/-- In a cancellative commutative semigroup $H$, if $n > 1$ and
$\{X \in \mathcal{P}(H) \mid A^{2n} = A^n \cdot X\}$ is finite, then
$|A| \le |\{X \in \mathcal{P}(H) \mid A^{2n} = A^n \cdot X\}|$. -/
@[to_additive
/-- In a cancellative commutative additive semigroup $H$, if $n > 1$ and
$\{X \in \mathcal{P}(H) \mid (2 n) \cdot A = n \cdot A + X\}$ is finite, then
$|A| \le |\{X \in \mathcal{P}(H) \mid (2 n) \cdot A = n \cdot A + X\}|$. -/]
theorem ncard_le_ncard_pow_two_mul_eq {H : Type*} [CommSemigroup H] [IsCancelMul H]
    {A : PowerSemigroup H} {n : ℕ+} (hn : 1 < n)
    (hfin : {X : PowerSemigroup H | A ^ (2 * n) = A ^ n * X}.Finite) :
    (A : Set H).ncard ≤ {X : PowerSemigroup H | A ^ (2 * n) = A ^ n * X}.ncard := by
  have hAfin : (A : Set H).Finite := finite_of_finite_setOf_pow_two_mul_eq hn hfin
  obtain ⟨x₁, hx₁, f, hf⟩ := exists_injective_option_to_pow_two_mul_eq A hn
  have : Finite {X : PowerSemigroup H // A ^ (2 * n) = A ^ n * X} := hfin.to_subtype
  have : Finite ↥((A : Set H) \ {x₁}) := (hAfin.sdiff).to_subtype
  let S : Set (PowerSemigroup H) := {X | A ^ (2 * n) = A ^ n * X}
  have hle : Nat.card (Option ↥((A : Set H) \ {x₁})) ≤ S.ncard := by
    rw [← Nat.card_coe_set_eq S]
    exact Nat.card_le_card_of_injective f hf
  rw [Finite.card_option, Nat.card_coe_set_eq,
    Set.ncard_sdiff_singleton_of_mem hx₁,
    Nat.sub_add_cancel ((Set.ncard_pos hAfin).mpr A.coe_nonempty)] at hle
  exact hle

@[to_additive]
private lemma finite_of_finite_map_of_mulEquiv {H K : Type*} [CommSemigroup H] [IsCancelMul H]
    [CommSemigroup K] [IsCancelMul K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    {X : PowerSemigroup H} (hfX : (f X : Set K).Finite) :
    (X : Set H).Finite := by
  have h2 : (2 : ℕ+) = 1 + 1 := rfl
  have h4 : (2 * (2 : ℕ+) : ℕ+) = 2 + 2 := rfl
  have hfX4 : (((f X) ^ (2 * (2 : ℕ+)) : PowerSemigroup K) : Set K).Finite := by
    rw [ppow_two_mul, h2, ppow_succ, ppow_one, coe_mul, coe_mul]
    exact (hfX.mul hfX).mul (hfX.mul hfX)
  obtain ⟨y, hy⟩ := (f X).coe_nonempty
  have hsolK :
      {Y : PowerSemigroup K | (f X) ^ (2 * (2 : ℕ+)) = (f X) ^ (2 : ℕ+) * Y}.Finite := by
    simpa only [eq_comm] using
      finite_setOf_mul_eq_left hfX4
        ⟨semigroupPow y (2 : ℕ+), semigroupPow_mem_ppow hy (2 : ℕ+),
          (isRightRegular_semigroupPow y (2 : ℕ+)).left_of_commute (fun _ ↦ mul_comm _ _)⟩
  have hsolH : {Z : PowerSemigroup H | X ^ (2 * (2 : ℕ+)) = X ^ (2 : ℕ+) * Z}.Finite := by
    refine (hsolK.subset ?_).of_finite_image f.injective.injOn
    rintro _ ⟨Z, hZ : X ^ (2 * (2 : ℕ+)) = X ^ (2 : ℕ+) * Z, rfl⟩
    change (f X) ^ (2 * (2 : ℕ+)) = (f X) ^ (2 : ℕ+) * f Z
    rw [h4, ppow_add, h2, ppow_succ, ppow_one, ← map_mul, ← map_mul, ← map_mul]
    rw [h4, ppow_add, h2, ppow_succ, ppow_one] at hZ
    exact congrArg f hZ
  exact finite_of_finite_setOf_pow_two_mul_eq (by decide : (1 : ℕ+) < 2) hsolH

/-- Any multiplicative isomorphism $f : \mathcal{P}(H) \simeq^* \mathcal{P}(K)$ between large power
semigroups of cancellative commutative semigroups preserves and reflects finiteness. -/
@[to_additive
/-- Any additive isomorphism $f : \mathcal{P}(H) \simeq^+ \mathcal{P}(K)$ between large additive
power semigroups of cancellative commutative additive semigroups preserves and reflects
finiteness. -/]
theorem finite_map_iff_of_mulEquiv {H K : Type*} [CommSemigroup H] [IsCancelMul H]
    [CommSemigroup K] [IsCancelMul K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    (X : PowerSemigroup H) :
    (f X : Set K).Finite ↔ (X : Set H).Finite :=
  ⟨finite_of_finite_map_of_mulEquiv f, fun hX ↦ by
    have hsymm : (f.symm (f X) : Set H).Finite := by
      simpa only [MulEquiv.symm_apply_apply] using hX
    exact finite_of_finite_map_of_mulEquiv f.symm hsymm⟩

/-- Restricting a multiplicative isomorphism $f : \mathcal{P}(H) \simeq^* \mathcal{P}(K)$ between
large power semigroups of cancellative commutative semigroups to finite subsets yields an
isomorphism $\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$. -/
@[expose, to_additive
/-- Restricting an additive isomorphism $f : \mathcal{P}(H) \simeq^+ \mathcal{P}(K)$ between large
additive power semigroups of cancellative commutative additive semigroups to finite subsets yields
an additive isomorphism $\mathcal{P}_{\mathrm{fin}}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}}(K)$. -/]
def restrictFinMulEquiv {H K : Type*} [CommSemigroup H] [IsCancelMul H]
    [CommSemigroup K] [IsCancelMul K] (f : PowerSemigroup H ≃* PowerSemigroup K) :
    FinPowerSemigroup H ≃* FinPowerSemigroup K where
  toFun X := ⟨(f (FinPowerSemigroup.toPowerSemigroup X) : Set K),
    (finite_map_iff_of_mulEquiv f _).mpr X.coe_finite,
    (f (FinPowerSemigroup.toPowerSemigroup X)).coe_nonempty⟩
  invFun Y := ⟨(f.symm (FinPowerSemigroup.toPowerSemigroup Y) : Set H),
    (finite_map_iff_of_mulEquiv f.symm _).mpr Y.coe_finite,
    (f.symm (FinPowerSemigroup.toPowerSemigroup Y)).coe_nonempty⟩
  left_inv X := FinPowerSemigroup.toPowerSemigroup_injective (f.symm_apply_apply _)
  right_inv Y := FinPowerSemigroup.toPowerSemigroup_injective (f.apply_symm_apply _)
  map_mul' X₁ X₂ := FinPowerSemigroup.toPowerSemigroup_injective (by
    change f (FinPowerSemigroup.toPowerSemigroup (X₁ * X₂)) =
      f (FinPowerSemigroup.toPowerSemigroup X₁) *
        f (FinPowerSemigroup.toPowerSemigroup X₂)
    rw [map_mul, map_mul])

/-- Forgetting finiteness commutes with `PowerSemigroup.restrictFinMulEquiv`. -/
@[to_additive (attr := simp, grind =) toAddPowerSemigroup_restrictFinAddEquiv_apply
/-- Forgetting finiteness commutes with `AddPowerSemigroup.restrictFinAddEquiv`. -/]
lemma toPowerSemigroup_restrictFinMulEquiv_apply {H K : Type*} [CommSemigroup H] [IsCancelMul H]
    [CommSemigroup K] [IsCancelMul K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    (X : FinPowerSemigroup H) :
    FinPowerSemigroup.toPowerSemigroup (restrictFinMulEquiv f X) =
      f (FinPowerSemigroup.toPowerSemigroup X) := rfl

/-- Under `ConjectureB`, every automorphism of $\mathcal{P}(H)$ for a cancellative monoid $H$
restricts to an automorphism of the reduced finitary power monoid $\mathcal{P}_{\mathrm{fin},1}(H)$
via `ReducedPowerMonoid.restrictFinMulEquiv`. -/
@[expose, to_additive
/-- Under `ConjectureB`, every additive automorphism of $\mathcal{P}(H)$ for a cancellative
additive monoid $H$ restricts to an additive automorphism of the reduced finitary additive power
monoid $\mathcal{P}_{\mathrm{fin},0}(H)$ via `ReducedAddPowerMonoid.restrictFinAddEquiv`. -/]
def restrictReducedFinMulEquivOfConjectureB.{u} (h : ConjectureB.{u}) {H : Type u} [Monoid H]
    [IsCancelMul H] (f : MulAut (PowerSemigroup H)) :
    MulAut (ReducedFinPowerMonoid H) :=
  ReducedPowerMonoid.restrictFinMulEquiv (restrictReducedMulEquivOfConjectureB h f)

end PowerSemigroup

end FinitaryRestriction
