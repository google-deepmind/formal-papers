/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Order.FrobeniusCount
public import PaperLib.GroupTheory.PGroup.CentralPower
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

import PaperLib.GroupTheory.PGroup.ExtraspecialClassification
import PaperLib.GroupTheory.SpecificGroups.PrimeCube

/-!
# Element Orders, Central-Power Models, and Exact Order Counts in Extraspecial $p$-Groups

This module develops exact element-order distributions and central-power model identifications
for finite extraspecial $p$-groups across both odd primes $p$ and $p = 2$:

1. **Element orders and $p = 2$ exponent**: every nontrivial element in an extraspecial
   $p$-group has order $p$ or $p^2$ (`IsExtraspecialPGroup.orderOf_eq_prime_or_sq`), and every
   extraspecial $2$-group has exponent $4$ (`IsExtraspecialPGroup.exponent_two`).
2. **Odd-prime central-power identifications and order counts**: iterated central powers of
   `TauCeti.HeisenbergGroup (ZMod p)` and `ModularMaximalCyclicGroup p 0` are identified with
   `Group.ExtraspecialPlus p (k - 1)` and `Group.ExtraspecialMinus p (k - 1)`
   (`Group.centralPow.heisenberg_mulEquiv_extraspecialPlus`,
   `Group.centralPow.modular_mulEquiv_extraspecialMinus`), and exact counts of elements of order
   $p$ and $p^2$ are established for arbitrary odd extraspecial $p$-groups and specialized to
   all canonical models.
3. **$p = 2$ exact order counts and central-power identifications**: exact counts of elements of
   order $2$ and $4$ are established for `ExtraspecialPlus 2 n`, `ExtraspecialMinusTwo n`, and
   general finite extraspecial $2$-groups; iterated central powers $D_8^{\circ k}$ and central
   products $Q_8 \circ D_8^{\circ m}$ are identified with `ExtraspecialPlus 2 k` and
   `ExtraspecialMinusTwo (m + 1)`, yielding exact order counts for $D_8^{\circ k}$, $Q_8$, and
   $Q_8 \circ D_8^{\circ m}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `IsExtraspecialPGroup.orderOf_eq_prime_or_sq`, `IsExtraspecialPGroup.exponent_two`:
  element-order dichotomy and exponent $4$ for $p = 2$.
* `Group.centralPow.heisenberg_mulEquiv_extraspecialPlus`,
  `Group.centralPow.modular_mulEquiv_extraspecialMinus`: odd-prime central-power model
  identifications.
* `IsExtraspecialPGroup.natCard_orderSlice_of_exponent_prime`,
  `IsExtraspecialPGroup.natCard_orderSlice_of_exponent_sq`,
  `IsExtraspecialPGroup.natCard_orderSlice_of_odd`, `Group.ExtraspecialPlus.natCard_orderSlice`,
  `Group.ExtraspecialMinus.natCard_orderSlice`,
  `Group.centralPow.heisenberg_natCard_orderSlice`,
  `Group.centralPow.modular_natCard_orderSlice`: exact order-$p$ and order-$p^2$ counts for odd
  extraspecial $p$-groups and canonical models.
* `ExtraspecialPlus.natCard_orderSlice_two`, `ExtraspecialMinusTwo.natCard_orderSlice_two`,
  `IsExtraspecialPGroup.natCard_orderSlice_two`: exact order-$2$ and order-$4$ counts at $p = 2$.
* `Group.centralPow.dihedralFour_mulEquiv_extraspecialPlus`,
  `Group.centralPow.quaternionTwo_centralProduct_dihedralFour_mulEquiv_extraspecialMinusTwo`,
  `Group.centralPow.dihedralFour_natCard_orderSlice`, `QuaternionGroup.natCard_orderSlice_two`,
  `Group.centralPow.quaternionTwo_centralProduct_dihedralFour_natCard_orderSlice`:
  $2$-group central-power identifications and order counts.

## References

* M. Lazorec, *Element orders in extraspecial groups*, Acta Math. Hungar. **173** (2024), no. 2,
  434–447, Theorems 2.5 and 2.7.
* D. Gorenstein, *Finite Groups*, 2nd ed., Chelsea, New York, 1980 (reprinted AMS Chelsea
  Publishing, Vol. 301, 2007, ISBN 978-0-8218-4342-0), Chapter 5, Section 5.5.
* B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer, Berlin, 1967, doi:10.1007/978-3-642-64981-3, Kapitel III, §13.
* Mihai-Silviu Lazorec, *A set theoretic version of equations on groups*, arXiv:2603.27026
  (2026) (source licensed under CC BY 4.0).

## Tags

p-group, extraspecial p-group, central product, central power, element order
-/

public section

/-! ### Private Counting and Structural Helpers -/

private lemma natCard_orderSlice_prime_and_sq_of_forall_pow_sq_eq_one
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hpow : ∀ x : G, x ^ (p ^ 2) = 1) :
    Nat.card (Monoid.orderSlice p G) = Nat.card (Monoid.powSolSet p G) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) G) = Nat.card G - Nat.card (Monoid.powSolSet p G) := by
  have hslice1 : Nat.card (Monoid.orderSlice 1 G) = 1 := by
    rw [Monoid.orderSlice_one]
    exact Nat.card_unique
  have hsol_p := Monoid.natCard_powSolSet_eq_sum_divisors (M := G) hp.ne_zero
  rw [Nat.Prime.sum_divisors hp, hslice1] at hsol_p
  have hsol_p2 := Monoid.natCard_powSolSet_eq_sum_divisors (M := G) (pow_ne_zero 2 hp.ne_zero)
  have huniv : Monoid.powSolSet (p ^ 2) G = Set.univ := Set.ext fun x ↦ by simp [hpow x]
  rw [huniv, Nat.card_congr (Equiv.Set.univ G), Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    hslice1] at hsol_p2
  omega

private lemma natCard_preimage_eq_mul_ker {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (S : Set B) :
    Nat.card {a : A // f a ∈ S} = Nat.card S * Nat.card f.ker := by
  classical
  let q : B → A := fun b ↦ Classical.choose (hf b)
  have hq : ∀ b : B, f (q b) = b := fun b ↦ Classical.choose_spec (hf b)
  let e : {a : A // f a ∈ S} ≃ S × f.ker :=
    { toFun := fun a ↦ (⟨f a.val, a.property⟩,
        ⟨(q (f a.val))⁻¹ * a.val, by simp [MonoidHom.mem_ker, hq]⟩)
      invFun := fun bk ↦ ⟨q bk.1.val * bk.2.val, by
        have hmem : f (bk.2 : A) = 1 := bk.2.property
        rw [map_mul, hq, hmem, mul_one]
        exact bk.1.property⟩
      left_inv := fun a ↦ Subtype.ext (mul_inv_cancel_left (q (f a.val)) a.val)
      right_inv := fun bk ↦ by
        have hmem : f (bk.2 : A) = 1 := bk.2.property
        have hfq : f (q bk.1.val * bk.2.val) = bk.1.val := by rw [map_mul, hq, hmem, mul_one]
        refine Prod.ext (Subtype.ext hfq) (Subtype.ext ?_)
        simp [hfq, inv_mul_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod]

private lemma card_two_unique_nontrivial {C : Type*} [Group C] (hC : Nat.card C = 2) :
    ∃ z : C, z ≠ 1 ∧ ∀ w : C, w = 1 ∨ w = z := by
  classical
  have _ : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have _ : Fintype C := Fintype.ofFinite C
  have _ : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, hz⟩ := exists_ne (1 : C)
  refine ⟨z, hz, fun w ↦ ?_⟩
  have hsub : ({1, z} : Finset C).card = 2 := Finset.card_pair hz.symm
  have huniv : ({1, z} : Finset C) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hsub, ← Nat.card_eq_fintype_card, hC])
  have hw : w ∈ ({1, z} : Finset C) := huniv ▸ Finset.mem_univ w
  simpa [Finset.mem_insert, Finset.mem_singleton] using hw

private lemma natCard_pow_ne_one {G : Type*} [Group G] [Finite G] (n : ℕ) :
    Nat.card {a : G // a ^ n ≠ 1} = Nat.card G - Nat.card (Monoid.powSolSet n G) := by
  classical
  have hs := Nat.card_congr (Equiv.sumCompl (fun a : G ↦ a ^ n = 1))
  rw [Nat.card_sum] at hs
  change Nat.card {a : G // a ^ n = 1} + Nat.card {a : G // a ^ n ≠ 1} = Nat.card G at hs
  have hsol : Nat.card {a : G // a ^ n = 1} = Nat.card (Monoid.powSolSet n G) := rfl
  omega

private lemma exponent_ne_one_of_not_isMulCommutative {G : Type*} [Group G]
    (hnc : ¬ IsMulCommutative G) : Monoid.exponent G ≠ 1 := fun h1 ↦
  hnc ⟨⟨fun a b ↦ by
    have hone (g : G) : g = 1 := by rw [← pow_one g, ← h1, Monoid.pow_exponent_eq_one]
    rw [hone a, hone b]⟩⟩

private lemma natCard_powSolSet_two_centralProduct_mul_two
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂)
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    Nat.card (Monoid.powSolSet 2
        (Group.CentralProduct (le_refl (Subgroup.center G₁))
          (le_refl (Subgroup.center G₂)) θ)) * 2 =
      Nat.card (Monoid.powSolSet 2 G₁) * Nat.card (Monoid.powSolSet 2 G₂) +
        (Nat.card G₁ - Nat.card (Monoid.powSolSet 2 G₁)) *
          (Nat.card G₂ - Nat.card (Monoid.powSolSet 2 G₂)) := by
  classical
  obtain ⟨hP₁, hΦ₁, hZ₁_comm, hZ₁_card⟩ := isExtraspecialPGroup_iff.mp hG₁
  obtain ⟨hP₂, hΦ₂, hZ₂_comm, _⟩ := isExtraspecialPGroup_iff.mp hG₂
  let P := Group.CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  let π := Group.CentralProduct.mkHom
    (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  -- Step 1: Relate the preimage cardinality under π to |S_2(P)| * 2.
  have hpre := natCard_preimage_eq_mul_ker π (Group.CentralProduct.mkHom_surjective _ _ θ)
    (Monoid.powSolSet 2 P)
  have hker : Nat.card π.ker = 2 := by
    rw [Group.CentralProduct.ker_mkHom, Subgroup.natCard_centralProductDiag, hZ₁_card]
  rw [hker] at hpre
  -- Step 2: Characterize pairs (a, b) whose image in P has square 1.
  obtain ⟨z₁, hz₁_ne, hZ₁_eq⟩ := card_two_unique_nontrivial hZ₁_card
  let z₂ : Subgroup.center G₂ := θ z₁
  have hz₂_ne : z₂ ≠ 1 := fun h ↦ hz₁_ne (θ.injective (h.trans (map_one θ).symm))
  have hZ₂_eq : ∀ w : Subgroup.center G₂, w = 1 ∨ w = z₂ := fun w ↦ by
    rcases hZ₁_eq (θ.symm w) with h | h
    · left; exact (θ.apply_symm_apply w).symm.trans (by rw [h, map_one])
    · right; exact (θ.apply_symm_apply w).symm.trans (congrArg θ h)
  have hz₂_inv : (z₂ : G₂)⁻¹ = (z₂ : G₂) := by
    have hsq : (z₂ : G₂) ^ 2 = 1 :=
      hP₂.pow_prime_eq_one_of_mem_center hΦ₂ hZ₂_comm z₂.property
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
  have hmem_iff : ∀ p : G₁ × G₂,
      π p ∈ Monoid.powSolSet 2 P ↔
        (p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1) ∨ (p.1 ^ 2 ≠ 1 ∧ p.2 ^ 2 ≠ 1) := by
    intro ⟨a, b⟩
    change π (a, b) ^ 2 = 1 ↔ (a ^ 2 = 1 ∧ b ^ 2 = 1) ∨ (a ^ 2 ≠ 1 ∧ b ^ 2 ≠ 1)
    rw [← map_pow, ← MonoidHom.mem_ker, Group.CentralProduct.ker_mkHom,
      Subgroup.mem_centralProductDiag_iff]
    constructor
    · rintro ⟨z, hz⟩
      rcases hZ₁_eq z with hz_eq | hz_eq
      · left
        rw [hz_eq] at hz
        have h1 : (1 : G₁) = a ^ 2 := by simpa using congrArg Prod.fst hz
        have h2 : (1 : G₂) = b ^ 2 := by simpa using congrArg Prod.snd hz
        exact ⟨h1.symm, h2.symm⟩
      · right
        rw [hz_eq] at hz
        have h1 : (z₁ : G₁) = a ^ 2 := congrArg Prod.fst hz
        have h2 : (z₂ : G₂)⁻¹ = b ^ 2 := congrArg Prod.snd hz
        rw [hz₂_inv] at h2
        exact ⟨fun ha ↦ hz₁_ne (Subtype.ext (h1.trans ha)),
          fun hb ↦ hz₂_ne (Subtype.ext (h2.trans hb))⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨1, Prod.ext (by simp [ha]) (by simp [hb])⟩
      · have haZ : a ^ 2 ∈ Subgroup.center G₁ :=
          hP₁.pow_prime_mem_center hΦ₁ hZ₁_comm a
        have hbZ : b ^ 2 ∈ Subgroup.center G₂ :=
          hP₂.pow_prime_mem_center hΦ₂ hZ₂_comm b
        have ha_eq : (⟨a ^ 2, haZ⟩ : Subgroup.center G₁) = z₁ :=
          (hZ₁_eq ⟨a ^ 2, haZ⟩).resolve_left fun h ↦ ha (congrArg Subtype.val h)
        have hb_eq : (⟨b ^ 2, hbZ⟩ : Subgroup.center G₂) = z₂ :=
          (hZ₂_eq ⟨b ^ 2, hbZ⟩).resolve_left fun h ↦ hb (congrArg Subtype.val h)
        refine ⟨z₁, Prod.ext (congrArg Subtype.val ha_eq).symm ?_⟩
        change (z₂ : G₂)⁻¹ = b ^ 2
        rw [hz₂_inv]
        exact (congrArg Subtype.val hb_eq).symm
  -- Step 3: Partition the preimage into the two product branches and count.
  let e : {p : G₁ × G₂ // π p ∈ Monoid.powSolSet 2 P} ≃
      ({a : G₁ // a ^ 2 = 1} × {b : G₂ // b ^ 2 = 1}) ⊕
        ({a : G₁ // a ^ 2 ≠ 1} × {b : G₂ // b ^ 2 ≠ 1}) :=
    { toFun := fun p ↦
        if ha : p.val.1 ^ 2 = 1 then
          Sum.inl (⟨p.val.1, ha⟩, ⟨p.val.2, ((hmem_iff p.val).mp p.property).resolve_right
            (fun h ↦ h.1 ha) |>.2⟩)
        else
          Sum.inr (⟨p.val.1, ha⟩, ⟨p.val.2, ((hmem_iff p.val).mp p.property).resolve_left
            (fun h ↦ ha h.1) |>.2⟩)
      invFun := Sum.elim
        (fun ab ↦ ⟨(ab.1.val, ab.2.val),
          (hmem_iff (ab.1.val, ab.2.val)).mpr (Or.inl ⟨ab.1.property, ab.2.property⟩)⟩)
        (fun ab ↦ ⟨(ab.1.val, ab.2.val),
          (hmem_iff (ab.1.val, ab.2.val)).mpr (Or.inr ⟨ab.1.property, ab.2.property⟩)⟩)
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨a, b⟩ | ⟨a, b⟩) <;> simp [a.property] }
  rw [← hpre, Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    natCard_pow_ne_one (G := G₁) 2, natCard_pow_ne_one (G := G₂) 2]
  rfl

private lemma natCard_center_extraspecialPlus_two (n : ℕ) :
    Nat.card ↥(Subgroup.center (ExtraspecialPlus 2 n)) = 2 := by
  have h : ↥(Subgroup.center (ExtraspecialPlus 2 n)) ≃ ZMod 2 :=
    { toFun := fun z ↦ z.val.z
      invFun := fun c ↦ ⟨⟨0, c⟩, (ExtraspecialPlus.mem_center_iff _).mpr rfl⟩
      left_inv := fun z ↦ Subtype.ext
        (ExtraspecialPlus.ext ((ExtraspecialPlus.mem_center_iff z.val).mp z.property).symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr h, Nat.card_zmod]

private lemma heisenberg_pow_prime_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hZ : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ x : Group.centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k, x ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  induction k, hk using Nat.le_induction with
  | base =>
      intro x
      let e := Group.centralPow.oneMulEquiv (TauCeti.HeisenbergGroup (ZMod p)) p hZ
      refine e.injective ?_
      rw [map_pow, map_one]
      exact TauCeti.HeisenbergGroup.pow_eq_one_of_odd hodd (e x)
  | succ m hm ih =>
      intro x
      let e := Group.centralPow.succMulEquiv (TauCeti.HeisenbergGroup (ZMod p)) p hZ hm
      obtain ⟨⟨a, b⟩, hab⟩ := Group.CentralProduct.mkHom_surjective _ _ _ (e x)
      refine e.injective ?_
      rw [map_pow, map_one, ← hab, ← map_pow]
      have ha : a ^ p = 1 := ih a
      have hb : b ^ p = 1 := TauCeti.HeisenbergGroup.pow_eq_one_of_odd hodd b
      rw [show (a, b) ^ p = 1 from Prod.ext ha hb, map_one]

private lemma modular_exists_pow_prime_ne_one {p : ℕ} [Fact p.Prime]
    (hZ : Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : Group.centralPow (ModularMaximalCyclicGroup p 0) p hZ k, x ^ p ≠ 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
      let e := Group.centralPow.oneMulEquiv (ModularMaximalCyclicGroup p 0) p hZ
      refine ⟨e.symm (ModularMaximalCyclicGroup.genU p), fun h ↦ ?_⟩
      apply ModularMaximalCyclicGroup.genU_pow_prime_ne_one (p := p)
      exact e.symm.injective (by rw [map_pow, h, map_one])
  | succ m hm ih =>
      obtain ⟨y, hy⟩ := ih
      let e := Group.centralPow.succMulEquiv (ModularMaximalCyclicGroup p 0) p hZ hm
      let ι := Group.CentralProduct.inl
        (le_refl (Subgroup.center (Group.centralPow (ModularMaximalCyclicGroup p 0) p hZ m)))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (Group.centerMulEquivOfCardEqPrime (Group.centralPow.natCard_center _ p hZ hm) hZ)
      refine ⟨e.symm (ι y), fun h ↦ hy ?_⟩
      have hι : (ι y) ^ p = 1 := by
        rw [← e.apply_symm_apply (ι y), ← map_pow, h, map_one]
      rw [← map_pow] at hι
      exact (Group.CentralProduct.inl_injective _ _ _) (hι.trans (map_one ι).symm)

/-! ### 1. Element Orders and $p = 2$ Exponent -/

namespace IsExtraspecialPGroup

/-- In an extraspecial $p$-group ($p$ prime), every nontrivial element has order $p$ or $p^2$. -/
theorem orderOf_eq_prime_or_sq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {x : G} (hx : x ≠ 1) :
    orderOf x = p ∨ orderOf x = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one (hG.pow_prime_sq_eq_one x))
  interval_cases k
  · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk_eq)) hx
  · exact Or.inl (by simpa using hk_eq)
  · exact Or.inr hk_eq

/-- Every extraspecial $2$-group (in particular, every finite extraspecial $2$-group of order
$2^{2k+1}$) has exponent $4$. -/
theorem exponent_two {G : Type*} [Group G] (hG : IsExtraspecialPGroup 2 G) :
    Monoid.exponent G = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow4 : ∀ g : G, g ^ 4 = 1 := fun g ↦ by
    simpa only [show (2 ^ 2 : ℕ) = 4 from rfl] using hG.pow_prime_sq_eq_one g
  have hdvd : Monoid.exponent G ∣ 2 ^ 2 := by
    simpa only [show (2 ^ 2 : ℕ) = 4 from rfl] using
      Monoid.exponent_dvd_of_forall_pow_eq_one hpow4
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  interval_cases j
  · exact absurd (by simpa using hj_eq)
      (exponent_ne_one_of_not_isMulCommutative hG.not_isMulCommutative)
  · exfalso
    have hpow2 : ∀ g : G, g ^ 2 = 1 := fun g ↦ by
      rw [show (2 : ℕ) = Monoid.exponent G by simpa using hj_eq.symm]
      exact Monoid.pow_exponent_eq_one g
    exact hG.not_isMulCommutative ⟨⟨fun a b ↦ by
      have hinv (g : G) : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by simpa [sq] using hpow2 g)
      calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [hinv b, hinv a]⟩⟩
  · exact hj_eq

end IsExtraspecialPGroup

/-! ### 2. Odd-Prime Central-Power Identifications and Exact Order Counts -/

namespace Group
namespace centralPow

/-- For every odd prime $p$ and $k \ge 1$, the $k$-fold central power of
`TauCeti.HeisenbergGroup (ZMod p)` is isomorphic to `Group.ExtraspecialPlus p (k - 1)`. -/
theorem heisenberg_mulEquiv_extraspecialPlus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hZ : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p)
    {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k ≃*
      ExtraspecialPlus p (k - 1)) := by
  have hp : p.Prime := Fact.out
  have h_es : IsExtraspecialPGroup p (centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k) :=
    isExtraspecialPGroup _ p hZ isExtraspecialPGroup_heisenbergGroup_zmod hk
  have hcard : Nat.card (centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k) =
      p ^ (2 * k + 1) :=
    natCard_of_card_eq_prime_cube _ p hZ
      (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]) hk
  have hexp : Monoid.exponent (centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k) = p :=
    (hp.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one
      (heisenberg_pow_prime_eq_one hp2 hZ hk))).resolve_left
      (exponent_ne_one_of_not_isMulCommutative h_es.not_isMulCommutative)
  exact IsExtraspecialPGroup.nonempty_mulEquiv_odd_plus hp2 h_es hk hcard hexp

/-- For every odd prime $p$ and $k \ge 1$, the $k$-fold central power of
`ModularMaximalCyclicGroup p 0` is isomorphic to `Group.ExtraspecialMinus p (k - 1)`. -/
theorem modular_mulEquiv_extraspecialMinus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hZ : Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p)
    {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (centralPow (ModularMaximalCyclicGroup p 0) p hZ k ≃*
      ExtraspecialMinus p (k - 1)) := by
  have hp : p.Prime := Fact.out
  have _ : Finite (ModularMaximalCyclicGroup p 0) :=
    ModularMaximalCyclicGroup.finite hp 0
  have h_es : IsExtraspecialPGroup p (centralPow (ModularMaximalCyclicGroup p 0) p hZ k) :=
    isExtraspecialPGroup _ p hZ (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p) hk
  have hcard : Nat.card (centralPow (ModularMaximalCyclicGroup p 0) p hZ k) =
      p ^ (2 * k + 1) :=
    natCard_of_card_eq_prime_cube _ p hZ (ModularMaximalCyclicGroup.nat_card p 0) hk
  have hexp : Monoid.exponent (centralPow (ModularMaximalCyclicGroup p 0) p hZ k) = p ^ 2 := by
    obtain ⟨x, hx⟩ := modular_exists_pow_prime_ne_one hZ hk
    rcases h_es.exponent_eq_prime_or_sq_of_odd hp2 with ⟨h1, _⟩ | ⟨hsq, _⟩
    · exact absurd (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (dvd_of_eq h1) x) hx
    · exact hsq
  exact IsExtraspecialPGroup.nonempty_mulEquiv_odd_minus hp2 h_es hk hcard hexp

end centralPow
end Group

namespace IsExtraspecialPGroup

/-- Exact counts of elements of orders $p$ and $p^2$ in an odd extraspecial $p$-group $G$ of
order $p^{2k+1}$ and exponent $p$: $|\Omega_p(G)| = p^{2k+1} - 1$ and $|\Omega_{p^2}(G)| = 0$.
-/
theorem natCard_orderSlice_of_exponent_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hcard : Nat.card G = p ^ (2 * k + 1)) (hexp : Monoid.exponent G = p) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k + 1) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) G) = 0 := by
  have hp : p.Prime := Fact.out
  have _ : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  have hohm : (⊤ : Subgroup G).ohm p 1 = ⊤ := by
    rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨_, htop⟩ | ⟨hsq, _⟩
    · exact htop
    · exfalso; have : p ^ 2 = p := hsq.symm.trans hexp; nlinarith [hp.two_le]
  have hsol : Nat.card (Monoid.powSolSet p G) = p ^ (2 * k + 1) := by
    have hset : Monoid.powSolSet p G = Set.univ := Set.ext fun x ↦ by
      rw [Monoid.mem_powSolSet_iff, ← hG.mem_top_ohm_one_iff_of_odd hp2, hohm]
      simp [Subgroup.mem_top]
    rw [hset, Nat.card_congr (Equiv.Set.univ G), hcard]
  have hcounts := natCard_orderSlice_prime_and_sq_of_forall_pow_sq_eq_one hp
    (fun x ↦ hG.pow_prime_sq_eq_one x)
  rw [hsol, hcard, Nat.sub_self] at hcounts
  exact hcounts

/-- Exact counts of elements of orders $p$ and $p^2$ in an odd extraspecial $p$-group $G$ of
order $p^{2k+1}$ and exponent $p^2$: $|\Omega_p(G)| = p^{2k} - 1$ and
$|\Omega_{p^2}(G)| = (p - 1) p^{2k}$. -/
theorem natCard_orderSlice_of_exponent_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hcard : Nat.card G = p ^ (2 * k + 1)) (hexp : Monoid.exponent G = p ^ 2) :
    Nat.card (Monoid.orderSlice p G) = p ^ (2 * k) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) G) = (p - 1) * p ^ (2 * k) := by
  have hp : p.Prime := Fact.out
  have _ : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  have hidx : ((⊤ : Subgroup G).ohm p 1).index = p := by
    rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hp1, _⟩ | ⟨_, hidx⟩
    · exfalso; have : p ^ 2 = p := hexp.symm.trans hp1; nlinarith [hp.two_le]
    · exact hidx
  have hohm_card : Nat.card ↥((⊤ : Subgroup G).ohm p 1) = p ^ (2 * k) := by
    have hm := ((⊤ : Subgroup G).ohm p 1).card_mul_index
    rw [hidx, hcard, pow_succ] at hm
    exact Nat.mul_right_cancel hp.pos hm
  have hsol_eq : (↑((⊤ : Subgroup G).ohm p 1) : Set G) = Monoid.powSolSet p G := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, hG.mem_top_ohm_one_iff_of_odd hp2, Monoid.mem_powSolSet_iff]
  have hsol : Nat.card (Monoid.powSolSet p G) = p ^ (2 * k) := by
    rw [← hsol_eq]; exact hohm_card
  have hcounts := natCard_orderSlice_prime_and_sq_of_forall_pow_sq_eq_one hp
    (fun x ↦ hG.pow_prime_sq_eq_one x)
  rw [hsol, hcard] at hcounts
  refine ⟨hcounts.1, hcounts.2.trans ?_⟩
  rw [pow_succ']
  nth_rw 2 [← one_mul (p ^ (2 * k))]
  exact (Nat.sub_mul p 1 (p ^ (2 * k))).symm

/-- Dichotomy of element-order counts for any odd extraspecial $p$-group $G$ of order
$p^{2k+1}$. -/
theorem natCard_orderSlice_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hcard : Nat.card G = p ^ (2 * k + 1)) :
    (Nat.card (Monoid.orderSlice p G) = p ^ (2 * k + 1) - 1 ∧
        Nat.card (Monoid.orderSlice (p ^ 2) G) = 0) ∨
      (Nat.card (Monoid.orderSlice p G) = p ^ (2 * k) - 1 ∧
        Nat.card (Monoid.orderSlice (p ^ 2) G) = (p - 1) * p ^ (2 * k)) := by
  rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hexp, _⟩ | ⟨hexp, _⟩
  · exact Or.inl (hG.natCard_orderSlice_of_exponent_prime hp2 hcard hexp)
  · exact Or.inr (hG.natCard_orderSlice_of_exponent_sq hp2 hcard hexp)

end IsExtraspecialPGroup

namespace Group
namespace ExtraspecialPlus

/-- Exact counts of elements of orders $p$ and $p^2$ in `Group.ExtraspecialPlus p n` ($p$ odd):
$p^{2n+3} - 1$ elements of order $p$ and $0$ elements of order $p^2$. -/
theorem natCard_orderSlice {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    Nat.card (Monoid.orderSlice p (ExtraspecialPlus p n)) = p ^ (2 * n + 3) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) (ExtraspecialPlus p n)) = 0 := by
  have h := (isExtraspecialPGroup n).natCard_orderSlice_of_exponent_prime hp2 (k := n + 1)
    (by rw [natCard, show 2 * n + 3 = 2 * (n + 1) + 1 from by omega]) (exponent hp2 n)
  simpa only [show 2 * (n + 1) + 1 = 2 * n + 3 from by omega] using h

end ExtraspecialPlus

namespace ExtraspecialMinus

/-- Exact counts of elements of orders $p$ and $p^2$ in `Group.ExtraspecialMinus p n` ($p$ odd):
$p^{2n+2} - 1$ elements of order $p$ and $(p - 1) p^{2n+2}$ elements of order $p^2$. -/
theorem natCard_orderSlice {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    Nat.card (Monoid.orderSlice p (ExtraspecialMinus p n)) = p ^ (2 * n + 2) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2) (ExtraspecialMinus p n)) =
        (p - 1) * p ^ (2 * n + 2) := by
  have h := (isExtraspecialPGroup n).natCard_orderSlice_of_exponent_sq hp2 (k := n + 1)
    (by rw [natCard, show 2 * n + 3 = 2 * (n + 1) + 1 from by omega]) (exponent hp2 n)
  simpa only [show 2 * (n + 1) = 2 * n + 2 from by omega] using h

end ExtraspecialMinus

namespace centralPow

/-- Exact counts of elements of orders $p$ and $p^2$ in the $k$-fold central power of
`TauCeti.HeisenbergGroup (ZMod p)` ($p$ odd, $k \ge 1$). -/
theorem heisenberg_natCard_orderSlice {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hZ : Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p)
    {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Monoid.orderSlice p
        (centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k)) = p ^ (2 * k + 1) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2)
        (centralPow (TauCeti.HeisenbergGroup (ZMod p)) p hZ k)) = 0 := by
  obtain ⟨e⟩ := heisenberg_mulEquiv_extraspecialPlus hp2 hZ hk
  rw [e.natCard_orderSlice_eq p, e.natCard_orderSlice_eq (p ^ 2)]
  have h := ExtraspecialPlus.natCard_orderSlice hp2 (k - 1)
  simpa only [show 2 * (k - 1) + 3 = 2 * k + 1 from by omega] using h

/-- Exact counts of elements of orders $p$ and $p^2$ in the $k$-fold central power of
`ModularMaximalCyclicGroup p 0` ($p$ odd, $k \ge 1$). -/
theorem modular_natCard_orderSlice {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hZ : Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p)
    {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Monoid.orderSlice p
        (centralPow (ModularMaximalCyclicGroup p 0) p hZ k)) = p ^ (2 * k) - 1 ∧
      Nat.card (Monoid.orderSlice (p ^ 2)
        (centralPow (ModularMaximalCyclicGroup p 0) p hZ k)) = (p - 1) * p ^ (2 * k) := by
  obtain ⟨e⟩ := modular_mulEquiv_extraspecialMinus hp2 hZ hk
  rw [e.natCard_orderSlice_eq p, e.natCard_orderSlice_eq (p ^ 2)]
  have h := ExtraspecialMinus.natCard_orderSlice hp2 (k - 1)
  simpa only [show 2 * (k - 1) + 2 = 2 * k from by omega] using h

end centralPow
end Group

/-! ### 3. $p = 2$ Exact Order Counts and Central-Power Identifications -/

namespace ExtraspecialPlus

/-- Exact counts of elements of orders $2$ and $4$ in `ExtraspecialPlus 2 n` ($n \in \mathbb{N}$):
$4^n + 2^n - 1$ elements of order $2$ and $4^n - 2^n$ elements of order $4$. -/
theorem natCard_orderSlice_two (n : ℕ) :
    Nat.card (Monoid.orderSlice 2 (ExtraspecialPlus 2 n)) = 4 ^ n + 2 ^ n - 1 ∧
      Nat.card (Monoid.orderSlice 4 (ExtraspecialPlus 2 n)) = 4 ^ n - 2 ^ n := by
  have hpow4 : ∀ g : ExtraspecialPlus 2 n, g ^ (2 ^ 2) = 1 := fun g ↦ by
    rw [show 2 ^ 2 = 2 * 2 from rfl, pow_mul, sq_eq_two, sq_eq_two]
    exact ExtraspecialPlus.ext rfl (symplecticCocycle_zero_left 2 n 0)
  have hcounts := natCard_orderSlice_prime_and_sq_of_forall_pow_sq_eq_one Nat.prime_two hpow4
  have hsol : Nat.card (Monoid.powSolSet 2 (ExtraspecialPlus 2 n)) = 4 ^ n + 2 ^ n :=
    natCard_sq_eq_one_two n
  have hcard : Nat.card (ExtraspecialPlus 2 n) = 2 * 4 ^ n := by
    rw [natCard_eq, pow_add, pow_mul]; ring
  rw [hsol, hcard, show (2 ^ 2 : ℕ) = 4 from rfl] at hcounts
  refine ⟨hcounts.1, hcounts.2.trans ?_⟩
  have hle : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
  omega

end ExtraspecialPlus

namespace ExtraspecialMinusTwo

/-- Exact counts of elements of orders $2$ and $4$ in `ExtraspecialMinusTwo n` ($n \ge 1$):
$4^n - 2^n - 1$ elements of order $2$ and $4^n + 2^n$ elements of order $4$. -/
theorem natCard_orderSlice_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Monoid.orderSlice 2 (ExtraspecialMinusTwo n)) = 4 ^ n - 2 ^ n - 1 ∧
      Nat.card (Monoid.orderSlice 4 (ExtraspecialMinusTwo n)) = 4 ^ n + 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcounts := natCard_orderSlice_prime_and_sq_of_forall_pow_sq_eq_one Nat.prime_two
    (fun g ↦ (isExtraspecialPGroup hn).pow_prime_sq_eq_one g)
  have hsol : Nat.card (Monoid.powSolSet 2 (ExtraspecialMinusTwo n)) = 4 ^ n - 2 ^ n :=
    natCard_sq_eq_one hn
  have hcard : Nat.card (ExtraspecialMinusTwo n) = 2 * 4 ^ n := by
    rw [natCard_eq, pow_add, pow_mul]; ring
  rw [hsol, hcard, show (2 ^ 2 : ℕ) = 4 from rfl] at hcounts
  refine ⟨hcounts.1, hcounts.2.trans ?_⟩
  have hle : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by omega) n
  have hle2 : 4 ^ n - 2 ^ n ≤ 2 * 4 ^ n :=
    le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left (4 ^ n) (by decide))
  zify [hle, hle2]; ring

end ExtraspecialMinusTwo

namespace IsExtraspecialPGroup

/-- Dichotomy of exact order-$2$ and order-$4$ element counts for any finite extraspecial
$2$-group $G$ of order $2^{2k+1}$ ($k \ge 1$). -/
theorem natCard_orderSlice_two {G : Type*} [Group G] (hG : IsExtraspecialPGroup 2 G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = 2 ^ (2 * k + 1)) :
    (Nat.card (Monoid.orderSlice 2 G) = 4 ^ k + 2 ^ k - 1 ∧
        Nat.card (Monoid.orderSlice 4 G) = 4 ^ k - 2 ^ k) ∨
      (Nat.card (Monoid.orderSlice 2 G) = 4 ^ k - 2 ^ k - 1 ∧
        Nat.card (Monoid.orderSlice 4 G) = 4 ^ k + 2 ^ k) := by
  have _ : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (by decide))
  rcases hG.nonempty_mulEquiv_two hk hcard with h | h
  · obtain ⟨e⟩ := h
    left
    rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
    exact ExtraspecialPlus.natCard_orderSlice_two k
  · obtain ⟨e⟩ := h
    right
    rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
    exact ExtraspecialMinusTwo.natCard_orderSlice_two hk

end IsExtraspecialPGroup

/-- For every $k \ge 1$, the $k$-fold central power `Group.centralPow (DihedralGroup 4) 2 hD k` is
isomorphic to `ExtraspecialPlus 2 k`. -/
theorem Group.centralPow.dihedralFour_mulEquiv_extraspecialPlus
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2) {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (Group.centralPow (DihedralGroup 4) 2 hD k ≃* _root_.ExtraspecialPlus 2 k) := by
  induction k, hk using Nat.le_induction with
  | base =>
      exact ⟨(Group.centralPow.oneMulEquiv (DihedralGroup 4) 2 hD).trans
        _root_.ExtraspecialPlus.mulEquivDihedralGroupFour.symm⟩
  | succ m hm ih =>
      obtain ⟨eK⟩ := ih
      let eSucc := Group.centralPow.succMulEquiv (DihedralGroup 4) 2 hD hm
      let eProd := Group.CentralProduct.congrCenterOfCardEqTwo
        (θ := Group.centerMulEquivOfCardEqPrime
          (Group.centralPow.natCard_center (DihedralGroup 4) 2 hD hm) hD)
        (θ' := _root_.ExtraspecialPlus.centerEquiv 2 m 1)
        (natCard_center_extraspecialPlus_two m) (natCard_center_extraspecialPlus_two 1)
        eK _root_.ExtraspecialPlus.mulEquivDihedralGroupFour.symm
      exact ⟨eSucc.trans
        (eProd.trans (_root_.ExtraspecialPlus.mulEquivCentralProductSucc 2 m).symm)⟩

/-- For every $m \ge 1$ and any center isomorphism $\theta : Z(Q_8) \simeq_* Z(D_8^{\circ m})$,
the central product $Q_8 \circ_\theta D_8^{\circ m}$ is isomorphic to
`ExtraspecialMinusTwo (m + 1)`. -/
theorem Group.centralPow.quaternionTwo_centralProduct_dihedralFour_mulEquiv_extraspecialMinusTwo
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2)
    {m : ℕ} (hm : 1 ≤ m)
    (θ : ↥(Subgroup.center (QuaternionGroup 2)) ≃*
      ↥(Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) :
    Nonempty (Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) θ ≃*
      ExtraspecialMinusTwo (m + 1)) := by
  let P := Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) θ
  -- Step 1: Verify that P is an extraspecial 2-group of order 2^(2(m+1)+1).
  have hDm_es : IsExtraspecialPGroup 2 (Group.centralPow (DihedralGroup 4) 2 hD m) :=
    Group.centralPow.isExtraspecialPGroup (DihedralGroup 4) 2 hD
      isExtraspecialPGroup_two_dihedralGroup_four hm
  have hP_es : IsExtraspecialPGroup 2 P :=
    Group.CentralProduct.isExtraspecialPGroup isExtraspecialPGroup_two_quaternionGroup_two
      hDm_es θ
  have hQ_card : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hDm_card : Nat.card (Group.centralPow (DihedralGroup 4) 2 hD m) = 2 ^ (2 * m + 1) :=
    Group.centralPow.natCard_of_card_eq_prime_cube (DihedralGroup 4) 2 hD
      (by rw [DihedralGroup.nat_card]; decide) hm
  have hP_card : Nat.card P = 2 ^ (2 * (m + 1) + 1) := by
    have hmul := Group.CentralProduct.natCard_mul_prime_of_isExtraspecialPGroup
      isExtraspecialPGroup_two_quaternionGroup_two θ
    rw [hQ_card, hDm_card] at hmul
    have hpow : 8 * 2 ^ (2 * m + 1) = 2 ^ (2 * (m + 1) + 1) * 2 := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, ← pow_succ]; congr 1; omega
    exact Nat.mul_right_cancel (by decide : 0 < 2) (hmul.trans hpow)
  -- Step 2: Compute |S_2(P)| = 4^(m+1) - 2^(m+1) from the central-product counting identity.
  have hmul2 := natCard_powSolSet_two_centralProduct_mul_two
    isExtraspecialPGroup_two_quaternionGroup_two hDm_es θ
  have hQ_sol : Nat.card (Monoid.powSolSet 2 (QuaternionGroup 2)) = 2 := by
    rw [ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo.symm.natCard_powSolSet_eq 2]
    exact ExtraspecialMinusTwo.natCard_sq_eq_one (le_refl 1)
  obtain ⟨eD⟩ := Group.centralPow.dihedralFour_mulEquiv_extraspecialPlus hD hm
  have hDm_sol :
      Nat.card (Monoid.powSolSet 2 (Group.centralPow (DihedralGroup 4) 2 hD m)) =
        4 ^ m + 2 ^ m := by
    rw [eD.natCard_powSolSet_eq 2]
    exact _root_.ExtraspecialPlus.natCard_sq_eq_one_two m
  have hDm_card4 : Nat.card (Group.centralPow (DihedralGroup 4) 2 hD m) = 2 * 4 ^ m := by
    rw [hDm_card, pow_add, pow_mul]; ring
  rw [hQ_sol, hDm_sol, hQ_card, hDm_card4] at hmul2
  have hle_sum : 4 ^ m + 2 ^ m ≤ 2 * 4 ^ m := by
    have hle_m : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
    omega
  have hle_m1 : 2 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
  have hP_sol : Nat.card (Monoid.powSolSet 2 P) = 4 ^ (m + 1) - 2 ^ (m + 1) := by
    have hpow_calc : 2 * (4 ^ m + 2 ^ m) + (8 - 2) * (2 * 4 ^ m - (4 ^ m + 2 ^ m)) =
        (4 ^ (m + 1) - 2 ^ (m + 1)) * 2 := by
      zify [hle_sum, hle_m1]; push_cast; ring
    exact Nat.mul_right_cancel (by decide : 0 < 2) (hmul2.trans hpow_calc)
  -- Step 3: Exclude the plus-type model using |S_2(P)| and apply the 2-group classification.
  rcases hP_es.nonempty_mulEquiv_two (by omega) hP_card with h | h
  · exfalso
    obtain ⟨e⟩ := h
    have heq := e.natCard_powSolSet_eq 2
    have hE_sol :
        Nat.card (Monoid.powSolSet 2 (_root_.ExtraspecialPlus 2 (m + 1))) =
          4 ^ (m + 1) + 2 ^ (m + 1) :=
      _root_.ExtraspecialPlus.natCard_sq_eq_one_two (m + 1)
    rw [hP_sol, hE_sol] at heq
    have hpos : 0 < 2 ^ (m + 1) := by positivity
    omega
  · exact h

/-- Exact counts of elements of orders $2$ and $4$ in `Group.centralPow (DihedralGroup 4) 2 hD k`
($k \ge 1$). -/
theorem Group.centralPow.dihedralFour_natCard_orderSlice
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Monoid.orderSlice 2 (Group.centralPow (DihedralGroup 4) 2 hD k)) =
        4 ^ k + 2 ^ k - 1 ∧
      Nat.card (Monoid.orderSlice 4 (Group.centralPow (DihedralGroup 4) 2 hD k)) =
        4 ^ k - 2 ^ k := by
  obtain ⟨e⟩ := Group.centralPow.dihedralFour_mulEquiv_extraspecialPlus hD hk
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact _root_.ExtraspecialPlus.natCard_orderSlice_two k

namespace QuaternionGroup

/-- Exact counts of elements of orders $2$ and $4$ in `QuaternionGroup 2` ($Q_8$): $1$ element
of order $2$ and $6$ elements of order $4$. -/
theorem natCard_orderSlice_two :
    Nat.card (Monoid.orderSlice 2 (QuaternionGroup 2)) = 1 ∧
      Nat.card (Monoid.orderSlice 4 (QuaternionGroup 2)) = 6 := by
  rw [ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo.symm.natCard_orderSlice_eq 2,
    ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo.symm.natCard_orderSlice_eq 4]
  simpa using ExtraspecialMinusTwo.natCard_orderSlice_two (le_refl 1)

end QuaternionGroup

/-- Exact counts of elements of orders $2$ and $4$ in the central product
$Q_8 \circ_\theta D_8^{\circ m}$ ($m \ge 1$). -/
theorem Group.centralPow.quaternionTwo_centralProduct_dihedralFour_natCard_orderSlice
    (hD : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2)
    {m : ℕ} (hm : 1 ≤ m)
    (θ : ↥(Subgroup.center (QuaternionGroup 2)) ≃*
      ↥(Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) :
    Nat.card (Monoid.orderSlice 2
        (Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
          (le_refl (Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) θ)) =
        4 ^ (m + 1) - 2 ^ (m + 1) - 1 ∧
      Nat.card (Monoid.orderSlice 4
        (Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
          (le_refl (Subgroup.center (Group.centralPow (DihedralGroup 4) 2 hD m))) θ)) =
        4 ^ (m + 1) + 2 ^ (m + 1) := by
  obtain ⟨e⟩ :=
    Group.centralPow.quaternionTwo_centralProduct_dihedralFour_mulEquiv_extraspecialMinusTwo
      hD hm θ
  rw [e.natCard_orderSlice_eq 2, e.natCard_orderSlice_eq 4]
  exact ExtraspecialMinusTwo.natCard_orderSlice_two (by omega)

end
