/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PGroup.MaximalClass

import PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Berkovich's Normal-Index Uniqueness Criterion for Maximal-Class $p$-Groups

This module proves Berkovich Theorem 12.9
(`IsPGroup.isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ`) together with two
standalone structural criteria used in its proof:

1. **Order-$p^4$ commutator-index criterion**: any group $H$ of order $p^4$ ($p$ prime) with
   $[H : [H, H]] = p^2$ is a maximal-class $p$-group.
2. **Order-$p$ monolith quotient criterion for $m \ge 5$**: a finite $p$-group $G$ of order
   $p^m$ ($m \ge 5$) having a unique normal subgroup $Z_0$ of order $p$ is of maximal class
   whenever $G / Z_0$ is of maximal class.
3. **Berkovich Theorem 12.9**: if a finite $p$-group $G$ has a unique normal subgroup
   $T \trianglelefteq G$ of index $p^{p+1}$ and $G / T$ is of maximal class, then $G$ is of
   maximal class.

## Main results

* `IsPGroup.isMaximalClassPGroup_of_card_pow_four_index_commutator`: any group $H$ of order $p^4$
  ($p$ prime) satisfying $[H : [H, H]] = p^2$ is a maximal-class $p$-group.
* `IsPGroup.isMaximalClassPGroup_of_quotient_prime_max_five`: a finite $p$-group $G$ of order
  $p^m$ ($m \ge 5$) with a unique normal subgroup $Z_0$ of order $p$ is of maximal class whenever
  $G / Z_0$ is of maximal class.
* `IsPGroup.isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ`: Berkovich Theorem 12.9,
  characterizing maximal-class finite $p$-groups via a unique normal subgroup of index $p^{p+1}$
  with maximal-class quotient.

## References

* Y. Berkovich and Z. Janko, *Groups of Prime Power Order, Volume 1*, De Gruyter, Berlin, 2008,
  doi:10.1515/9783110208221, Theorem 12.9.
* Y. Berkovich, *Counting theorems for finite $p$-groups*, Arch. Math. (1992),
  doi:10.1007/bf01197318.
* Noureddine Snanou, *On p-groups of maximal class*, arXiv:2006.15737 (2020) (source licensed
  under CC BY 4.0).

## Tags

p-group, maximal class, Berkovich theorem, normal subgroup, lower central series
-/

public section

open Subgroup
open scoped commutatorElement

universe u

namespace IsPGroup

section Helpers

private lemma natCard_sup_mul_natCard_inf {G : Type*} [Group G]
    (H K : Subgroup G) [K.Normal] :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K := by
  have hq := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient H K).toEquiv
  have hmulH := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)
  have hmulHK := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf (H ⊔ K))
  have hHK1 : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    have heq : K.subgroupOf H = (H ⊓ K).subgroupOf H := by ext ⟨x, _⟩; simp
    rw [heq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
  have hHK2 : Nat.card ↥(K.subgroupOf (H ⊔ K)) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  rw [hq] at hmulH
  rw [hHK1] at hmulH
  rw [hHK2] at hmulHK
  calc Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)
      = (Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) * Nat.card ↥K) * Nat.card ↥(H ⊓ K) := by
          rw [hmulHK]
    _ = (Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) * Nat.card ↥(H ⊓ K)) * Nat.card ↥K := by
          ring
    _ = Nat.card ↥H * Nat.card ↥K := by rw [hmulH]

private lemma natCard_map_mk'_mul_inf {G : Type*} [Group G]
    (H K : Subgroup G) [K.Normal] :
    Nat.card ↥(H.map (QuotientGroup.mk' K)) * Nat.card ↥(H ⊓ K) = Nat.card ↥H := by
  let q := QuotientGroup.mk' K
  let φ := q.comp H.subtype
  have hker : φ.ker = (H ⊓ K).subgroupOf H := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_subgroupOf, Subgroup.mem_inf, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have hrange : φ.range = H.map q := by ext y; simp [φ, q]
  have hquo := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [hrange, hker] at hquo
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ((H ⊓ K).subgroupOf H)
  rw [hquo, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv] at hmul
  exact hmul.symm

private lemma normal_card_prime_le_center {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] (hN : Nat.card ↥N = p) :
    N ≤ Subgroup.center G := by
  have hp : p.Prime := Fact.out
  have hN_ne : N ≠ ⊥ := fun hbot ↦ hp.ne_one <| by simpa [hbot] using hN.symm
  obtain ⟨Z₀, hZ₀_inf, -, hZ₀_card⟩ := hG.exists_le_inf_center_card_eq_prime hN_ne
  have hZ₀_eq : Z₀ = N := Subgroup.eq_of_le_of_card_ge (hZ₀_inf.trans inf_le_left)
    (by rw [hZ₀_card, hN])
  exact hZ₀_eq ▸ hZ₀_inf.trans inf_le_right

private lemma commutatorElement_pow_left_of_mem_center {G : Type*} [Group G] {x g : G}
    (hx : ⁅x, g⁆ ∈ Subgroup.center G) : ∀ n : ℕ, ⁅x ^ n, g⁆ = ⁅x, g⁆ ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_pow_left_of_mem_center hx n,
      Subgroup.mem_center_iff.mp hx (x ^ n), mul_inv_cancel_right, ← pow_succ']

private def centralExponentPrimeSubgroup (p : ℕ) (G : Type*) [Group G] : Subgroup G where
  carrier := {w : G | w ∈ Subgroup.center G ∧ w ^ p = 1}
  one_mem' := ⟨one_mem _, one_pow p⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [(Commute.symm (Subgroup.mem_center_iff.mp ha.1 b)).mul_pow, ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

private lemma inf_eq_bot_of_ne_of_natCard_eq_prime {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {N₁ N₂ : Subgroup G} (hne : N₁ ≠ N₂)
    (hN1 : Nat.card ↥N₁ = p) (hN2 : Nat.card ↥N₂ = p) : N₁ ⊓ N₂ = ⊥ := by
  rcases hp.eq_one_or_self_of_dvd _ (hN1 ▸ Subgroup.card_dvd_of_le inf_le_left) with h1 | hp'
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have h1' : N₁ ⊓ N₂ = N₁ := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hN1])
    have h2' : N₁ ⊓ N₂ = N₂ := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hN2])
    exact hne (h1'.symm.trans h2')

private lemma inf_eq_bot_of_not_le_of_natCard_eq_prime {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {N T : Subgroup G} (hnot : ¬ N ≤ T)
    (hN : Nat.card ↥N = p) : N ⊓ T = ⊥ := by
  rcases hp.eq_one_or_self_of_dvd _ (hN ▸ Subgroup.card_dvd_of_le inf_le_left) with h1 | hp'
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have heq : N ⊓ T = N := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hN])
    exact hnot (heq ▸ inf_le_right)

private lemma natCard_quotient_of_natCard_eq_prime {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ n)
    {N : Subgroup G} (hN : Nat.card ↥N = p) :
    Nat.card (G ⧸ N) = p ^ (n - 1) :=
  Nat.eq_of_mul_eq_mul_right hp.pos <| by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rwa [hN, hcard, show p ^ n = p ^ (n - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel hn], eq_comm] at hmul

private lemma isCyclic_of_natCard_eq_prime_sq_of_le_center_of_subsingleton {p : ℕ}
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {L : Subgroup G} (hL_card : Nat.card ↥L = p ^ 2) (hL_cent : L ≤ Subgroup.center G)
    (huniq1 : ∀ N₁ N₂ : Subgroup G,
      N₁.Normal → N₂.Normal → Nat.card ↥N₁ = p → Nat.card ↥N₂ = p → N₁ = N₂) :
    IsCyclic ↥L := by
  have hp : p.Prime := Fact.out
  by_contra hL_nc
  have : Nontrivial ↥L := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hL_card]; exact Nat.one_lt_pow (by decide) hp.one_lt)
  have : Group.IsNilpotent ↥L := (hG.to_subgroup L).isNilpotent
  obtain ⟨H₁, H₂, hne12, hi1, hi2⟩ :=
    ((hG.to_subgroup L).not_isCyclic_iff_exists_ne_index_eq_prime).mp hL_nc
  have hcard_idx : ∀ H : Subgroup ↥L, H.index = p → Nat.card ↥H = p := fun H hi ↦ by
    have hmul := H.card_mul_index
    rw [hi, hL_card, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have heqN := huniq1 (H₁.map L.subtype) (H₂.map L.subtype)
    (Subgroup.normal_of_le_center ((Subgroup.map_subtype_le H₁).trans hL_cent))
    (Subgroup.normal_of_le_center ((Subgroup.map_subtype_le H₂).trans hL_cent))
    (by rw [← Nat.card_congr (Subgroup.equivMapOfInjective H₁ _ L.subtype_injective).toEquiv,
      hcard_idx H₁ hi1])
    (by rw [← Nat.card_congr (Subgroup.equivMapOfInjective H₂ _ L.subtype_injective).toEquiv,
      hcard_idx H₂ hi2])
  exact hne12 (SetLike.ext fun x ↦ by
    simpa [Subgroup.mem_map] using SetLike.ext_iff.mp heqN (x : G))

private lemma false_of_isCyclic_of_natCard_eq_prime_sq_of_pow_prime_eq_one {p : ℕ}
    (hp : p.Prime) {G : Type*} [Group G] {L : Subgroup G} [IsCyclic ↥L]
    (hL_card : Nat.card ↥L = p ^ 2) (hpow : ∀ x ∈ L, x ^ p = 1) : False := by
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := ↥L)
  have hord_gen : orderOf gen = p ^ 2 := by
    rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hgen, Subgroup.card_top, hL_card]
  have hdvd : p ^ 2 ∣ p ^ 1 := by
    rw [pow_one, ← hord_gen]
    exact orderOf_dvd_of_pow_eq_one (Subtype.ext (hpow gen.val gen.property) : gen ^ p = 1)
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

private lemma false_of_quotient_maximalClass_sixteen_of_sq_mem {G : Type*} [Group G]
    (hcard : Nat.card G = 2 ^ 5) {N : Subgroup G} [N.Normal] (hN_card : Nat.card ↥N = 2)
    (hQN : IsMaximalClassPGroup 2 (G ⧸ N))
    (hsq : ∀ x ∈ commutator G, x ^ 2 ∈ N) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQN_card : Nat.card (G ⧸ N) = 2 ^ 4 :=
    natCard_quotient_of_natCard_eq_prime Nat.prime_two (by decide) hcard hN_card
  have : IsCyclic ↥(Group.firstTwoStepCentralizer (G ⧸ N)) :=
    hQN.isCyclic_firstTwoStepCentralizer_of_two hQN_card (by decide)
  let Csub : Subgroup ↥(Group.firstTwoStepCentralizer (G ⧸ N)) :=
    (commutator (G ⧸ N)).subgroupOf (Group.firstTwoStepCentralizer (G ⧸ N))
  have : IsCyclic ↥Csub := Subgroup.isCyclic Csub
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := ↥Csub)
  have hCsub_card : Nat.card ↥Csub = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (Group.commutator_le_firstTwoStepCentralizer (G ⧸ N))).toEquiv,
      hQN.natCard_commutator hQN_card]
    decide
  have hord : orderOf gen = 4 := by
    rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hgen, Subgroup.card_top, hCsub_card]
  have hmem_map : ((gen : ↥(Group.firstTwoStepCentralizer (G ⧸ N))) : G ⧸ N) ∈
      (commutator G).map (QuotientGroup.mk' N) := by
    have hmap_c : (commutator G).map (QuotientGroup.mk' N) = commutator (G ⧸ N) := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    rw [hmap_c]
    exact gen.property
  obtain ⟨x, hxG', hxq⟩ := Subgroup.mem_map.mp hmem_map
  have hgen_sq : gen ^ 2 = 1 := Subtype.ext <| Subtype.ext <| by
    change ((gen : ↥(Group.firstTwoStepCentralizer (G ⧸ N))) : G ⧸ N) ^ 2 = 1
    rw [← hxq, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hsq x hxG')
  have hdvd42 : 4 ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hgen_sq
  omega

end Helpers

/-- Order-$p^4$ commutator-index criterion: any group $H$ of order $p^4$ ($p$ prime) satisfying
$[H : [H, H]] = p^2$ is a maximal-class $p$-group. -/
theorem isMaximalClassPGroup_of_card_pow_four_index_commutator {p : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] (hcard : Nat.card H = p ^ 4) (hidx : (commutator H).index = p ^ 2) :
    IsMaximalClassPGroup p H := by
  -- Step 1: Rule out commutativity from `[H : [H, H]] = p^2`, then assume `cl(H) ≤ 2`.
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p H := IsPGroup.of_card hcard
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  have : Group.IsNilpotent H := hP.isNilpotent
  have hcomm_card : Nat.card ↥(commutator H) = p ^ 2 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) <| by
      have h := (commutator H).card_mul_index
      rwa [hcard, hidx, show p ^ 4 = p ^ 2 * p ^ 2 by ring] at h
  have hnonab : ¬ IsMulCommutative H := fun _ ↦ by
    rw [le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id H)), Subgroup.card_bot]
      at hcomm_card
    exact (Nat.one_lt_pow (by decide) hp.one_lt).ne hcomm_card
  have hcl_le3 := IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (by decide : 2 ≤ 4) hcard
  refine isMaximalClassPGroup_iff.mpr ⟨4, by decide, hcard, ?_⟩
  by_contra hne3
  -- Step 2: Deduce `|Z(H)| = |H / Z(H)| = p^2` and `exp(H / Z(H)) = p`, so `x^p ∈ Z(H)`.
  have hucs2 : upperCentralSeries H 2 = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr (by omega)
  have hcomm_le_Z : commutator H ≤ Subgroup.center H := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro x _ y _
    exact Subgroup.upperCentralSeries_one H ▸
      (Subgroup.mem_upperCentralSeries_succ_iff.mp (hucs2.symm ▸ Subgroup.mem_top x)) y
  have hZ_lt_top : Subgroup.center H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hnonab ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top b) a⟩⟩
  let q := QuotientGroup.mk' (Subgroup.center H)
  have hQ_nc : ¬ IsCyclic (H ⧸ Subgroup.center H) := fun hcyc ↦
    hnonab (q.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.ker_mk' _).le)
  have hZ_idx_ge : p ^ 2 ≤ (Subgroup.center H).index := by
    obtain ⟨r, hr⟩ := (hP.to_quotient (Subgroup.center H)).exists_card_eq
    rw [Subgroup.index_eq_card, hr]
    refine Nat.pow_le_pow_right hp.pos (by
      by_contra hr1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : r ≤ 1) with rfl | rfl
      · have : Subsingleton (H ⧸ Subgroup.center H) :=
          Finite.card_le_one_iff_subsingleton.mp (by simp [hr])
        exact hQ_nc inferInstance
      · exact hQ_nc (isCyclic_of_prime_card (by simpa using hr)))
  have hZ_card : Nat.card ↥(Subgroup.center H) = p ^ 2 := le_antisymm
    (Nat.le_of_mul_le_mul_right (by
      have hmul := (Subgroup.center H).card_mul_index
      rw [hcard, show p ^ 4 = p ^ 2 * p ^ 2 by ring] at hmul
      exact (Nat.mul_le_mul_left _ hZ_idx_ge).trans_eq hmul) (pow_pos hp.pos 2))
    (hcomm_card ▸ Subgroup.card_le_of_le hcomm_le_Z)
  have hQ_card : Nat.card (H ⧸ Subgroup.center H) = p ^ 2 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) <| by
      have hmul := (Subgroup.center H).card_mul_index
      rwa [Subgroup.index_eq_card, hZ_card, hcard, show p ^ 4 = p ^ 2 * p ^ 2 by ring, mul_comm]
        at hmul
  have hexp : Monoid.exponent (H ⧸ Subgroup.center H) = p :=
    (not_isCyclic_iff_exponent_eq_prime hp hQ_card).mp hQ_nc
  have hpow_Z : ∀ x : H, x ^ p ∈ Subgroup.center H := fun x ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change q (x ^ p) = 1
    rw [map_pow, ← hexp]
    exact Monoid.pow_exponent_eq_one (q x)
  -- Step 3: Pick two independent coset generators `a, b` so `H = ⟨Z(H), a, b⟩`.
  obtain ⟨a, -, haZ⟩ := exists_mem_notMem_of_lt hZ_lt_top
  let A := Subgroup.center H ⊔ Subgroup.zpowers a
  have hZ_lt_A : Subgroup.center H < A := lt_of_le_of_ne le_sup_left fun heq ↦
    haZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers a))
  have hA_lt : A < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hQ_nc <| by
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q a, eq_top_iff.mpr fun z _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) z
    have hxA : x ∈ A := htop.symm ▸ Subgroup.mem_top x
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hxA
    obtain ⟨z₀, hz₀, y, hy, rfl⟩ := Set.mem_mul.mp hxA
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hz₀_1 : q z₀ = 1 := (QuotientGroup.eq_one_iff z₀).mpr hz₀
    rw [map_mul, hz₀_1, one_mul, map_zpow]
    exact Subgroup.zpow_mem_zpowers (q a) k
  obtain ⟨b, -, hbA⟩ := exists_mem_notMem_of_lt hA_lt
  let B := A ⊔ Subgroup.zpowers b
  have hA_lt_B : A < B := lt_of_le_of_ne le_sup_left fun heq ↦
    hbA (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers b))
  have hcard_lt : ∀ {U V : Subgroup H}, U < V → Nat.card ↥U < Nat.card ↥V := fun {U V} hUV ↦
    lt_of_le_of_ne (Subgroup.card_le_of_le hUV.le) fun heq ↦
      hUV.ne (Subgroup.eq_of_le_of_card_ge hUV.le heq.symm.le)
  obtain ⟨r₁, hr₁⟩ := (hP.to_subgroup A).exists_card_eq
  obtain ⟨r₂, hr₂⟩ := (hP.to_subgroup B).exists_card_eq
  have hlt1 := hcard_lt hZ_lt_A
  have hlt2 := hcard_lt hA_lt_B
  have hle3 : Nat.card ↥B ≤ p ^ 4 := by
    rw [← hcard, ← Subgroup.card_top (G := H)]
    exact Subgroup.card_le_of_le le_top
  rw [hZ_card, hr₁] at hlt1
  rw [hr₁, hr₂] at hlt2
  rw [hr₂] at hle3
  have hr1_gt : 2 < r₁ := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt1
  have hr2_gt : r₁ < r₂ := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt2
  have hr2_le : r₂ ≤ 4 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle3
  have hB_top : B = ⊤ := Subgroup.eq_top_of_card_eq B (by rw [hr₂, hcard, show r₂ = 4 by omega])
  -- Step 4: Set `S = ⟨[a, b]⟩`; then `|S| ≤ p` yet `H / S` is abelian, contradicting
  -- `|[H, H]| = p^2`.
  let S := Subgroup.zpowers ⁅a, b⁆
  have hab_Z : ⁅a, b⁆ ∈ Subgroup.center H := hcomm_le_Z (_root_.commutator_def H ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have hS_le_Z : S ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hab_Z
  have hS_norm : S.Normal := Subgroup.normal_of_le_center hS_le_Z
  have hS_pow : ⁅a, b⁆ ^ p = 1 := by
    rw [← commutatorElement_pow_left_of_mem_center hab_Z p]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpow_Z a) b).symm
  have hS_card : Nat.card ↥S ≤ p := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hS_pow)
  let πS := QuotientGroup.mk' S
  have hK_top : Subgroup.closure ((Subgroup.center H : Set H) ∪ {a, b}) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hB_top]
    refine sup_le (sup_le ?_ (Subgroup.zpowers_le.mpr ?_)) (Subgroup.zpowers_le.mpr ?_)
    · exact fun z hz ↦ Subgroup.subset_closure (Or.inl hz)
    · exact Subgroup.subset_closure (Or.inr (Set.mem_insert a _))
    · exact Subgroup.subset_closure (Or.inr (Set.mem_insert_of_mem a rfl))
  have hgen_comm : ∀ x ∈ ((Subgroup.center H : Set H) ∪ {a, b}),
      ∀ y ∈ ((Subgroup.center H : Set H) ∪ {a, b}), Commute (πS x) (πS y) := by
    intro x hx y hy
    rcases hx with hxZ | hxa | hxb
    · rw [commute_iff_eq, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hxZ y]
    · rcases hy with hyZ | hya | hyb
      · rw [hxa, commute_iff_eq, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hyZ a]
      · rw [hxa, hya]
      · rw [Set.mem_singleton_iff] at hyb
        rw [hxa, hyb, commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm,
          ← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers ⁅a, b⁆)
    · rw [Set.mem_singleton_iff] at hxb
      rcases hy with hyZ | hya | hyb
      · rw [hxb, commute_iff_eq, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hyZ b]
      · rw [hxb, hya, commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm,
          ← map_commutatorElement, ← commutatorElement_inv a b, map_inv]
        have h1 : πS ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers ⁅a, b⁆)
        rw [h1, inv_one]
      · rw [Set.mem_singleton_iff] at hyb
        rw [hxb, hyb]
  have hHS_comm : IsMulCommutative (H ⧸ S) := ⟨⟨fun u v ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective S v
    have hxK : x ∈ Subgroup.closure ((Subgroup.center H : Set H) ∪ {a, b}) :=
      hK_top.symm ▸ Subgroup.mem_top x
    have hyK : y ∈ Subgroup.closure ((Subgroup.center H : Set H) ∪ {a, b}) :=
      hK_top.symm ▸ Subgroup.mem_top y
    induction hxK using Subgroup.closure_induction with
    | mem x hx =>
      induction hyK using Subgroup.closure_induction with
      | mem y hy => exact (hgen_comm x hx y hy).eq
      | one => simp
      | mul y₁ y₂ _ _ ihy1 ihy2 =>
        rw [map_mul]; exact (Commute.mul_right (by exact ihy1) (by exact ihy2)).eq
      | inv y _ ihy => rw [map_inv]; exact (Commute.inv_right (by exact ihy)).eq
    | one => simp
    | mul x₁ x₂ _ _ ihx1 ihx2 =>
      rw [map_mul]; exact (Commute.mul_left (by exact ihx1) (by exact ihx2)).eq
    | inv x _ ihx => rw [map_inv]; exact (Commute.inv_left (by exact ihx)).eq⟩⟩
  have hcomm_le_S : commutator H ≤ S :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hHS_comm
  have hle_card := Subgroup.card_le_of_le hcomm_le_S
  rw [hcomm_card] at hle_card
  have hlt_pow : p < p ^ 2 := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  omega

/-- Order-$p$ monolith quotient criterion for $m \ge 5$: if a finite $p$-group $G$ of order $p^m$
($m \ge 5$) has a unique normal subgroup $Z_0$ of order $p$ (so $Z_0 \le M$ for every nontrivial
normal subgroup $M \trianglelefteq G$) and $G / Z_0$ is of maximal class, then $G$ is of maximal
class. -/
theorem isMaximalClassPGroup_of_quotient_prime_max_five {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] [Group.IsNilpotent G] (hP : IsPGroup p G) {m : ℕ} (hm5 : 5 ≤ m)
    (hcard : Nat.card G = p ^ m) {Z₀ : Subgroup G} [Z₀.Normal] (hZ₀_card : Nat.card ↥Z₀ = p)
    (hZ₀_le : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → Z₀ ≤ M)
    (hQ_card : Nat.card (G ⧸ Z₀) = p ^ (m - 1)) (hQ_max : IsMaximalClassPGroup p (G ⧸ Z₀))
    (huniq1 : ∀ N₁ N₂ : Subgroup G,
      N₁.Normal → N₂.Normal → Nat.card ↥N₁ = p → Nat.card ↥N₂ = p → N₁ = N₂) :
    IsMaximalClassPGroup p G := by
  -- Step 1: Assume `cl(G) < m - 1`, so `L = γ_{m-3}(G) ≤ Z(G)` has order `p^2` and is cyclic.
  have hp : p.Prime := Fact.out
  let q := QuotientGroup.mk' Z₀
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective Z₀
  have hcl_le := IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (by omega) hcard
  refine isMaximalClassPGroup_iff.mpr ⟨m, by omega, hcard, ?_⟩
  by_contra hcl_ne
  have hlcs_bot : (⊤ : Subgroup G).lowerCentralSeries (m - 2) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  let L := (⊤ : Subgroup G).lowerCentralSeries (m - 3)
  let K := (⊤ : Subgroup G).lowerCentralSeries (m - 4)
  have hKL : ⁅K, (⊤ : Subgroup G)⁆ = L := by
    change ⁅(⊤ : Subgroup G).lowerCentralSeries (m - 4), ⊤⁆ = _
    rw [← Subgroup.lowerCentralSeries_succ, show m - 4 + 1 = m - 3 by omega]
  have hL_cent : L ≤ Subgroup.center G := fun x hx ↦
    Subgroup.mem_center_iff.mpr fun g ↦ (commutatorElement_eq_one_iff_mul_comm.mp <| by
      have hmem : ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (m - 2) := by
        rw [show m - 2 = (m - 3) + 1 by omega, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
      rwa [hlcs_bot, Subgroup.mem_bot] at hmem).symm
  have hmap_lcs : ∀ r : ℕ, ((⊤ : Subgroup G).lowerCentralSeries r).map q =
      (⊤ : Subgroup (G ⧸ Z₀)).lowerCentralSeries r := fun r ↦ by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq_surj]
  have hLQ_card : Nat.card ↥(L.map q) = p := by
    rw [hmap_lcs, hQ_max.natCard_lowerCentralSeries hQ_card (by omega) (by omega),
      show m - 1 - 1 - (m - 3) = 1 by omega, pow_one]
  have hZ_le_L : Z₀ ≤ L := hZ₀_le L inferInstance fun hbot ↦ hp.ne_one
    (by rw [hbot, Subgroup.map_bot, Subgroup.card_bot] at hLQ_card; exact hLQ_card.symm)
  have hL_card : Nat.card ↥L = p ^ 2 := by
    have hmul := natCard_map_mk'_mul_inf L Z₀
    rw [inf_of_le_right hZ_le_L, hLQ_card, hZ₀_card, ← sq] at hmul
    exact hmul.symm
  have hL_cyc : IsCyclic ↥L :=
    isCyclic_of_natCard_eq_prime_sq_of_le_center_of_subsingleton hP hL_card hL_cent huniq1
  -- Step 2: Analyze `K = γ_{m-4}(G)` (`|K| = p^3`), obtaining `K = L ⊔ ⟨u⟩` with `u^p ∈ L ≤ Z(G)`.
  have hLK : L ≤ K := (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hK_card : Nat.card ↥K = p ^ 3 := by
    have hmul := natCard_map_mk'_mul_inf K Z₀
    rw [inf_of_le_right (hZ_le_L.trans hLK), hmap_lcs,
      hQ_max.natCard_lowerCentralSeries hQ_card (by omega) (by omega),
      show m - 1 - 1 - (m - 4) = 2 by omega, hZ₀_card, show p ^ 2 * p = p ^ 3 by ring] at hmul
    exact hmul.symm
  have hKL_card : Nat.card (↥K ⧸ L.subgroupOf K) = p :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) <| by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (L.subgroupOf K)
      rwa [hK_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLK).toEquiv, hL_card,
        show p ^ 3 = p * p ^ 2 by ring, eq_comm] at hmul
  obtain ⟨u, huK, hu_not_L⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hLK fun heq ↦ by
    rw [heq] at hL_card
    exact (Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)).ne (hL_card.symm.trans hK_card))
  have hup_L : u ^ p ∈ L := by
    have hq_pow : (QuotientGroup.mk (s := L.subgroupOf K) ⟨u, huK⟩) ^ p = 1 :=
      hKL_card ▸ pow_card_eq_one'
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq_pow
  have hK_sup : K = L ⊔ Subgroup.zpowers u := by
    have hlt_s : L < L ⊔ Subgroup.zpowers u := lt_of_le_of_ne le_sup_left fun heq ↦
      hu_not_L (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers u))
    have hle_s : L ⊔ Subgroup.zpowers u ≤ K := sup_le hLK (Subgroup.zpowers_le.mpr huK)
    obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hlt_s.le
    obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hle_s
    have hab : a * b = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) <| by
      calc p ^ 2 * (a * b) = (Nat.card ↥L * a) * b := by rw [hL_card, mul_assoc]
        _ = p ^ 2 * p := by rw [← ha, ← hb, hK_card]; ring
    have ha1 : a ≠ 1 := fun h1 ↦
      hlt_s.ne (Subgroup.eq_of_le_of_card_ge hlt_s.le (by simp [ha, h1]))
    have hb1 : b = 1 := by
      rcases hp.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with h1 | hp_eq
      · exact absurd h1 ha1
      · rw [hp_eq] at hab
        exact Nat.eq_of_mul_eq_mul_left hp.pos (hab.trans (mul_one p).symm)
    exact (Subgroup.eq_of_le_of_card_ge hle_s (by simp [hb, hb1])).symm
  -- Step 3: Show `L = [K, G]` lies in `Ω_1(Z(G))`, contradicting cyclicity of `L` of order `p^2`.
  let E : Subgroup G := centralExponentPrimeSubgroup p G
  have hE_norm : E.Normal := Subgroup.normal_of_le_center fun _ hw ↦ hw.1
  have hug_E : ∀ g : G, ⁅u, g⁆ ∈ E := fun g ↦ by
    have hug_Z : ⁅u, g⁆ ∈ Subgroup.center G :=
      hL_cent (hKL ▸ Subgroup.commutator_mem_commutator huK (Subgroup.mem_top g))
    exact ⟨hug_Z, commutatorElement_pow_left_of_mem_center hug_Z p ▸
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hL_cent hup_L) g).symm⟩
  have hL_le_E : L ≤ E := by
    rw [← hKL, Subgroup.commutator_le]; intro x hx g _
    let S_g : Subgroup G :=
      { carrier := {v : G | ⁅v, g⁆ ∈ E}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change ⁅a * b, g⁆ ∈ E; rw [commutatorElement_mul_left_eq_conj_mul]
          exact mul_mem (hE_norm.conj_mem _ hb a) ha
        inv_mem' := fun {a} ha ↦ by
          change ⁅a⁻¹, g⁆ ∈ E
          have hid : ⁅a⁻¹, g⁆ = a⁻¹ * ⁅a, g⁆⁻¹ * a⁻¹⁻¹ := by
            simp [commutatorElement_def, mul_assoc]
          exact hid ▸ hE_norm.conj_mem _ (inv_mem ha) a⁻¹ }
    have hK_le : K ≤ S_g := hK_sup ▸ sup_le (fun l hl ↦ by
      change ⁅l, g⁆ ∈ E
      rw [commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hL_cent hl) g).symm]
      exact one_mem E) (Subgroup.zpowers_le.mpr (hug_E g))
    exact hK_le hx
  exact false_of_isCyclic_of_natCard_eq_prime_sq_of_pow_prime_eq_one hp hL_card
    fun x hx ↦ (hL_le_E hx).2

section BerkovichTwelveNine

private lemma normal_card_prime_le_unique_index {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {T : Subgroup G} [T.Normal] (hT : T.index = p ^ (p + 1))
    (huniq : ∀ N : Subgroup G, N.Normal → N.index = p ^ (p + 1) → N = T) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : p + 2 ≤ n) {N : Subgroup G} [N.Normal]
    (hN : Nat.card ↥N = p) : N ≤ T := by
  have hp : p.Prime := Fact.out
  have hT_card : Nat.card ↥T = p ^ (n - (p + 1)) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (p + 1)) <| by
      have hmul := T.card_mul_index
      rwa [hT, hcard, show p ^ n = p ^ (n - (p + 1)) * p ^ (p + 1) by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]] at hmul
  by_contra hnot
  have hNT_bot : N ⊓ T = ⊥ := inf_eq_bot_of_not_le_of_natCard_eq_prime hp hnot hN
  obtain ⟨R, hR_norm, -, hRT, hR_card⟩ := hG.exists_normal_between_card_eq_pow (M := ⊥) (N := T)
    bot_le (a := 0) (b := n - (p + 1)) (by simp) hT_card (Nat.zero_le (n - (p + 2))) (by omega)
  have hNR_bot : N ⊓ R = ⊥ := le_bot_iff.mp (hNT_bot ▸ inf_le_inf_left N hRT)
  have hNR_card : Nat.card ↥(N ⊔ R) = p ^ (n - (p + 1)) := by
    have hmul := natCard_sup_mul_natCard_inf N R
    rw [hNR_bot, Subgroup.card_bot, mul_one, hN, hR_card, ← pow_succ'] at hmul
    rwa [show n - (p + 2) + 1 = n - (p + 1) by omega] at hmul
  have hNR_idx : (N ⊔ R).index = p ^ (p + 1) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (n - (p + 1))) <| by
      have hmul := (N ⊔ R).card_mul_index
      rwa [hNR_card, hcard, show p ^ n = p ^ (n - (p + 1)) * p ^ (p + 1) by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]] at hmul
  have heq_T := huniq (N ⊔ R) inferInstance hNR_idx
  exact hnot (heq_T ▸ le_sup_left)

private lemma quotient_isMaximalClassPGroup_of_normal_card_prime {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hn : p + 2 ≤ n)
    (ih : ∀ {H : Type u} [Group H] [Finite H], IsPGroup p H → Nat.card H = p ^ (n - 1) →
      p + 1 ≤ n - 1 → ∀ {S : Subgroup H} [S.Normal], S.index = p ^ (p + 1) →
        (∀ M : Subgroup H, M.Normal → M.index = p ^ (p + 1) → M = S) →
        IsMaximalClassPGroup p (H ⧸ S) → IsMaximalClassPGroup p H)
    {T : Subgroup G} [T.Normal] (hT : T.index = p ^ (p + 1))
    (huniq : ∀ M : Subgroup G, M.Normal → M.index = p ^ (p + 1) → M = T)
    (hquot : IsMaximalClassPGroup p (G ⧸ T)) {N : Subgroup G} [N.Normal]
    (hN : Nat.card ↥N = p) (hNT : N ≤ T) :
    IsMaximalClassPGroup p (G ⧸ N) := by
  have hp : p.Prime := Fact.out
  let q := QuotientGroup.mk' N
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hQ_card : Nat.card (G ⧸ N) = p ^ (n - 1) :=
    natCard_quotient_of_natCard_eq_prime hp (by omega) hcard hN
  let TQ : Subgroup (G ⧸ N) := T.map q
  have hTQ_norm : TQ.Normal := Subgroup.Normal.map inferInstance q hq_surj
  have hTQ_comap : TQ.comap q = T := by
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNT]
  have hTQ_idx : TQ.index = p ^ (p + 1) := by
    rw [← TQ.index_comap_of_surjective hq_surj, hTQ_comap, hT]
  have hTQ_uniq : ∀ M : Subgroup (G ⧸ N), M.Normal → M.index = p ^ (p + 1) → M = TQ := by
    intro M _ hMi
    have hMc : (M.comap q).index = p ^ (p + 1) := (M.index_comap_of_surjective hq_surj).trans hMi
    have heq := huniq (M.comap q) inferInstance hMc
    rw [← Subgroup.map_comap_eq_self_of_surjective hq_surj M, heq]
  have hQT_max : IsMaximalClassPGroup p ((G ⧸ N) ⧸ TQ) :=
    hquot.of_mulEquiv (QuotientGroup.quotientQuotientEquivQuotient N T hNT).symm
  exact ih (hG.to_quotient N) hQ_card (by omega) hTQ_idx hTQ_uniq hQT_max

private lemma isMaximalClassPGroup_of_unique_index_add_two {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) {T : Subgroup G} [T.Normal]
    (hT : T.index = p ^ (p + 1))
    (huniq : ∀ N : Subgroup G, N.Normal → N.index = p ^ (p + 1) → N = T)
    (hquot : IsMaximalClassPGroup p (G ⧸ T)) (hcard : Nat.card G = p ^ (p + 2)) :
    IsMaximalClassPGroup p G := by
  -- Step 1: Show `|T| = p` is unique normal of order `p` and `L = γ_{p-1}(G) ≤ Z(G)`.
  have hp : p.Prime := Fact.out
  have hp_two_le : 2 ≤ p := hp.two_le
  have : Group.IsNilpotent G := hG.isNilpotent
  have hT_card : Nat.card ↥T = p := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (p + 1)) <| by
    have hmul := T.card_mul_index
    rwa [hT, hcard, show p ^ (p + 2) = p * p ^ (p + 1) by rw [pow_succ']] at hmul
  have hT_cent : T ≤ Subgroup.center G := normal_card_prime_le_center hG hT_card
  have hT_uniq : ∀ N : Subgroup G, N.Normal → Nat.card ↥N = p → N = T := fun N _ hN ↦
    huniq N inferInstance (Nat.eq_of_mul_eq_mul_left hp.pos <| by
      have hmul := N.card_mul_index
      rwa [hN, hcard, show p ^ (p + 2) = p * p ^ (p + 1) by rw [pow_succ']] at hmul)
  have hT_le_all : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → T ≤ M := fun M _ hM ↦ by
    obtain ⟨Z₀, hZ₀_inf, hZ₀_norm, hZ₀_card⟩ := hG.exists_le_inf_center_card_eq_prime hM
    exact (hT_uniq Z₀ hZ₀_norm hZ₀_card) ▸ hZ₀_inf.trans inf_le_left
  have hcl_le := IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (by omega : 2 ≤ p + 2) hcard
  refine isMaximalClassPGroup_iff.mpr ⟨p + 2, by omega, hcard, ?_⟩
  by_contra hcl_ne
  have hlcs_bot : (⊤ : Subgroup G).lowerCentralSeries p = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  let L := (⊤ : Subgroup G).lowerCentralSeries (p - 1)
  have hL_cent : L ≤ Subgroup.center G := fun x hx ↦
    Subgroup.mem_center_iff.mpr fun g ↦ (commutatorElement_eq_one_iff_mul_comm.mp <| by
      have hmem : ⁅x, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries p := by
        rw [show p = (p - 1) + 1 by omega, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)
      rwa [hlcs_bot, Subgroup.mem_bot] at hmem).symm
  let q := QuotientGroup.mk' T
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective T
  have hQ_card : Nat.card (G ⧸ T) = p ^ (p + 1) := T.index_eq_card.symm.trans hT
  have hmap_lcs : ∀ r : ℕ, ((⊤ : Subgroup G).lowerCentralSeries r).map q =
      (⊤ : Subgroup (G ⧸ T)).lowerCentralSeries r := fun r ↦ by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq_surj]
  have hLQ_card : Nat.card ↥(L.map q) = p := by
    rw [hmap_lcs, hquot.natCard_lowerCentralSeries hQ_card (by omega) (by omega),
      show p + 1 - 1 - (p - 1) = 1 by omega, pow_one]
  have hT_le_L : T ≤ L := hT_le_all L inferInstance fun hbot ↦ hp.ne_one
    (by rw [hbot, Subgroup.map_bot, Subgroup.card_bot] at hLQ_card; exact hLQ_card.symm)
  have hL_card : Nat.card ↥L = p ^ 2 := by
    have hmul := natCard_map_mk'_mul_inf L T
    rw [inf_of_le_right hT_le_L, hLQ_card, hT_card, ← sq] at hmul
    exact hmul.symm
  -- Step 2: Handle `p = 2` via commutator index; for `p > 2`, show `L ≃ C_{p^2}`
  -- lies in `Ω_1(Z(G))` by Blackburn's power filtration.
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · have hcomm_idx : (commutator G).index = 2 ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) 2) <| by
        have hmul := (commutator G).card_mul_index
        have hL_eq : L = commutator G := Subgroup.top_lowerCentralSeries_one
        rwa [← hL_eq, hL_card, hcard, show (2 : ℕ) ^ (2 + 2) = 2 ^ 2 * 2 ^ 2 by decide] at hmul
    have hG_max := isMaximalClassPGroup_of_card_pow_four_index_commutator hcard hcomm_idx
    exact hcl_ne (hG_max.nilpotencyClass_eq_of_natCard_eq_pow hcard)
  · have hL_cyc : IsCyclic ↥L :=
      isCyclic_of_natCard_eq_prime_sq_of_le_center_of_subsingleton hG hL_card hL_cent
        fun N₁ N₂ _ _ hN1 hN2 ↦ (hT_uniq N₁ inferInstance hN1).trans
          (hT_uniq N₂ inferInstance hN2).symm
    let K := (⊤ : Subgroup G).lowerCentralSeries (p - 2)
    have hKL : ⁅K, (⊤ : Subgroup G)⁆ = L := by
      change ⁅(⊤ : Subgroup G).lowerCentralSeries (p - 2), ⊤⁆ = _
      rw [← Subgroup.lowerCentralSeries_succ, show p - 2 + 1 = p - 1 by omega]
    have hQ_ag : ((⊤ : Subgroup (G ⧸ T)).lowerCentralSeries (p - 2)).agemo p 1 = ⊥ := by
      have hle := hquot.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp2 hQ_card (by omega)
        (k := p - 2) (by omega)
      have hbotQ : (⊤ : Subgroup (G ⧸ T)).lowerCentralSeries p = ⊥ := by
        have : Group.IsNilpotent (G ⧸ T) := hquot.isNilpotent
        rw [← show p + 1 - 1 = p by omega, ← hquot.nilpotencyClass_eq_of_natCard_eq_pow hQ_card,
          Subgroup.lowerCentralSeries_nilpotencyClass]
      rw [show min (p - 2 + p - 1) (p + 1 - 1) = p by omega, hbotQ] at hle
      exact le_bot_iff.mp hle
    have hx_pow_T : ∀ x ∈ K, x ^ p ∈ T := fun x hx ↦ by
      rw [← QuotientGroup.eq_one_iff]
      change (q x) ^ p = 1
      have hmem : q x ∈ (⊤ : Subgroup (G ⧸ T)).lowerCentralSeries (p - 2) := by
        rw [← hmap_lcs]
        exact Subgroup.mem_map_of_mem q hx
      have hpow := Subgroup.pow_mem_agemo (p := p) (k := 1) hmem
      rwa [hQ_ag, Subgroup.mem_bot, pow_one] at hpow
    let E : Subgroup G := centralExponentPrimeSubgroup p G
    have hL_le_E : L ≤ E := by
      rw [← hKL, Subgroup.commutator_le]; intro x hx g _
      have hxg_Z : ⁅x, g⁆ ∈ Subgroup.center G :=
        hL_cent (hKL ▸ Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g))
      exact ⟨hxg_Z, commutatorElement_pow_left_of_mem_center hxg_Z p ▸
        commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (hT_cent (hx_pow_T x hx)) g).symm⟩
    exact false_of_isCyclic_of_natCard_eq_prime_sq_of_pow_prime_eq_one hp hL_card
      fun x hx ↦ (hL_le_E hx).2

private lemma normal_map_characteristic_of_normal {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] {K : Subgroup H} (hK : K.Characteristic) : (K.map H.subtype).Normal :=
  ⟨fun _ hy g ↦ by
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
    exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g m,
      (SetLike.ext_iff.mp (hK.fixed (MulAut.conjNormal g)) m).mpr hm, rfl⟩⟩

private lemma not_isCyclic_sup_prime_subgroups {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {N₁ N₂ : Subgroup G} (hne : N₁ ≠ N₂)
    (hN1 : Nat.card ↥N₁ = p) (hN2 : Nat.card ↥N₂ = p) (hE_card : Nat.card ↥(N₁ ⊔ N₂) = p ^ 2) :
    ¬ IsCyclic ↥(N₁ ⊔ N₂) := by
  have hp : p.Prime := Fact.out
  let E := N₁ ⊔ N₂
  have hPE : IsPGroup p ↥E := hG.to_subgroup E
  have : Group.IsNilpotent ↥E := hPE.isNilpotent
  refine hPE.not_isCyclic_iff_exists_ne_index_eq_prime.mpr ⟨N₁.subgroupOf E, N₂.subgroupOf E, ?_,
    ?_, ?_⟩
  · intro heq
    apply hne
    ext x
    constructor <;> intro hx
    · have hmem : (⟨x, (le_sup_left : N₁ ≤ E) hx⟩ : ↥E) ∈ N₂.subgroupOf E := heq ▸ hx
      exact hmem
    · have hmem : (⟨x, (le_sup_right : N₂ ≤ E) hx⟩ : ↥E) ∈ N₁.subgroupOf E := heq.symm ▸ hx
      exact hmem
  · exact Nat.eq_of_mul_eq_mul_left hp.pos <| by
      have hmul := (N₁.subgroupOf E).card_mul_index
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, hN1, hE_card, sq]
        at hmul
  · exact Nat.eq_of_mul_eq_mul_left hp.pos <| by
      have hmul := (N₂.subgroupOf E).card_mul_index
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv, hN2, hE_card, sq]
        at hmul

private lemma subsingleton_normal_card_prime_of_two_five {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {T : Subgroup G} (hT : T.index = 2 ^ (2 + 1))
    (hcard : Nat.card G = 2 ^ 5)
    (hleT : ∀ N : Subgroup G, N.Normal → Nat.card ↥N = 2 → N ≤ T)
    (hQmax : ∀ (N : Subgroup G) [N.Normal], Nat.card ↥N = 2 → N ≤ T →
      IsMaximalClassPGroup 2 (G ⧸ N))
    {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
    (hN1 : Nat.card ↥N₁ = 2) (hN2 : Nat.card ↥N₂ = 2) : N₁ = N₂ := by
  -- Step 1: Assume `N₁ ≠ N₂`; then `E = N₁ ⊔ N₂ = T` is elementary abelian of order `4` in `Z(G)`.
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  have hT_card : Nat.card ↥T = 2 ^ 2 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2 ^ 3) <| by
    have hmul := T.card_mul_index
    rwa [hT, hcard] at hmul
  let E := N₁ ⊔ N₂
  have hN12_bot : N₁ ⊓ N₂ = ⊥ := inf_eq_bot_of_ne_of_natCard_eq_prime Nat.prime_two hne hN1 hN2
  have hE_card : Nat.card ↥E = 2 ^ 2 := by
    have hmul := natCard_sup_mul_natCard_inf N₁ N₂
    rw [hN12_bot, Subgroup.card_bot, mul_one, hN1, hN2, ← sq] at hmul
    exact hmul
  have hN1_T : N₁ ≤ T := hleT N₁ inferInstance hN1
  have hN2_T : N₂ ≤ T := hleT N₂ inferInstance hN2
  have hE_eq_T : E = T :=
    Subgroup.eq_of_le_of_card_ge (sup_le hN1_T hN2_T) (by rw [hE_card, hT_card])
  have hE_cent : E ≤ Subgroup.center G :=
    sup_le (normal_card_prime_le_center hG hN1) (normal_card_prime_le_center hG hN2)
  have hE_nc : ¬ IsCyclic ↥E := not_isCyclic_sup_prime_subgroups hG hne hN1 hN2 hE_card
  have hE_pow : ∀ e ∈ E, e ^ 2 = 1 := fun e he ↦ by
    have hexp : Monoid.exponent ↥E = 2 :=
      (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hE_card).mp hE_nc
    exact congrArg Subtype.val (hexp ▸ Monoid.pow_exponent_eq_one (⟨e, he⟩ : ↥E))
  -- Step 2: Deduce `|[G, G]| = 8`, `E ≤ [G, G]`, and `[G, G]` is abelian.
  have hQ1 : IsMaximalClassPGroup 2 (G ⧸ N₁) := hQmax N₁ hN1 hN1_T
  have hQ1_card : Nat.card (G ⧸ N₁) = 2 ^ 4 :=
    natCard_quotient_of_natCard_eq_prime Nat.prime_two (by decide) hcard hN1
  have hlcs2_ne : (⊤ : Subgroup G).lowerCentralSeries 2 ≠ ⊥ := fun hbot ↦ by
    have hmap : ((⊤ : Subgroup G).lowerCentralSeries 2).map (QuotientGroup.mk' N₁) =
        (⊤ : Subgroup (G ⧸ N₁)).lowerCentralSeries 2 := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N₁)]
    rw [hbot, Subgroup.map_bot] at hmap
    have hcard2 := hQ1.natCard_lowerCentralSeries hQ1_card (k := 2) (by decide) (by decide)
    rw [← hmap, Subgroup.card_bot] at hcard2
    omega
  obtain ⟨K, hK_inf, hK_norm, hK_card⟩ := hG.exists_le_inf_center_card_eq_prime hlcs2_ne
  have hK_comm : K ≤ commutator G := (hK_inf.trans inf_le_left).trans <| by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
  have hK_T : K ≤ T := hleT K hK_norm hK_card
  obtain ⟨N', hN'_norm, hN'_card, hN'_T, hN'_ne⟩ :
      ∃ N' : Subgroup G, N'.Normal ∧ Nat.card ↥N' = 2 ∧ N' ≤ T ∧ N' ≠ K := by
    by_cases hKN1 : K = N₁
    · exact ⟨N₂, inferInstance, hN2, hN2_T, fun h ↦ hne (hKN1.symm.trans h.symm)⟩
    · exact ⟨N₁, inferInstance, hN1, hN1_T, fun h ↦ hKN1 h.symm⟩
  have hcomm_quot_card : ∀ (N : Subgroup G) [N.Normal], Nat.card ↥N = 2 → N ≤ T →
      Nat.card ↥((commutator G).map (QuotientGroup.mk' N)) = 2 ^ 2 := by
    intro N _ hN_card hNT
    have hQN := hQmax N hN_card hNT
    have hQN_card : Nat.card (G ⧸ N) = 2 ^ 4 :=
      natCard_quotient_of_natCard_eq_prime Nat.prime_two (by decide) hcard hN_card
    have hmap_c : (commutator G).map (QuotientGroup.mk' N) = commutator (G ⧸ N) := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    rw [hmap_c, hQN.natCard_commutator hQN_card]
  have hcomm_card : Nat.card ↥(commutator G) = 8 := by
    have hmul := natCard_map_mk'_mul_inf (commutator G) K
    rw [inf_of_le_right hK_comm, hcomm_quot_card K hK_card hK_T, hK_card] at hmul
    exact hmul.symm
  have hN'_comm : N' ≤ commutator G := by
    have hmul := natCard_map_mk'_mul_inf (commutator G) N'
    rw [hcomm_quot_card N' hN'_card hN'_T, hcomm_card] at hmul
    have hcard_inf : Nat.card ↥(commutator G ⊓ N') = 2 := by omega
    exact (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcard_inf, hN'_card])).symm.le.trans
      inf_le_left
  have hKN'_bot : K ⊓ N' = ⊥ :=
    inf_eq_bot_of_ne_of_natCard_eq_prime Nat.prime_two hN'_ne.symm hK_card hN'_card
  have hKN'_eq_E : K ⊔ N' = E := by
    have hmul := natCard_sup_mul_natCard_inf K N'
    rw [hKN'_bot, Subgroup.card_bot, mul_one, hK_card, hN'_card] at hmul
    refine Subgroup.eq_of_le_of_card_ge (sup_le (hE_eq_T.symm ▸ hK_T) (hE_eq_T.symm ▸ hN'_T)) ?_
    rw [hE_card, hmul]
    decide
  have hE_le_comm : E ≤ commutator G := hKN'_eq_E ▸ sup_le hK_comm hN'_comm
  let G' := commutator G
  let E' : Subgroup ↥G' := E.subgroupOf G'
  have hE'_card : Nat.card ↥E' = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE_le_comm).toEquiv, hE_card]
    decide
  have hE'_cent : E' ≤ Subgroup.center ↥G' := fun ⟨e, _⟩ he ↦ Subgroup.mem_center_iff.mpr fun g ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (hE_cent he) (g : G))
  have hG'_ab : IsMulCommutative ↥G' := by
    have hQ_card : Nat.card (↥G' ⧸ E') = 2 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup E'
      rw [hE'_card, hcomm_card] at hmul
      omega
    have : IsCyclic (↥G' ⧸ E') := isCyclic_of_prime_card hQ_card
    exact (QuotientGroup.mk' E').isMulCommutative_of_isCyclic_of_ker_le_center
      ((QuotientGroup.ker_mk' E').le.trans hE'_cent)
  -- Step 3: Show `N₃ = ℧_1([G, G])` has order `2` and `G / N₃` violates cyclic `[G/N₃, G/N₃]`.
  have hE'_ohm : E' ≤ (⊤ : Subgroup ↥G').ohm 2 1 := fun x hx ↦
    Subgroup.mem_top_ohm_iff_pow_eq_one.mpr (Subtype.ext (by simpa using hE_pow (x : G) hx))
  have hohm_dvd : 4 ∣ Nat.card ↥((⊤ : Subgroup ↥G').ohm 2 1) :=
    hE'_card ▸ Subgroup.card_dvd_of_le hE'_ohm
  have hag_mul := Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := ↥G') 2 1
  rw [hcomm_card] at hag_mul
  have hag_dvd2 : Nat.card ↥((⊤ : Subgroup ↥G').agemo 2 1) ∣ 2 := by
    obtain ⟨k, hk⟩ := hohm_dvd
    rw [hk, show 4 * k * Nat.card ↥((⊤ : Subgroup ↥G').agemo 2 1) =
        4 * (k * Nat.card ↥((⊤ : Subgroup ↥G').agemo 2 1)) by ring,
      show (8 : ℕ) = 4 * 2 by rfl] at hag_mul
    have hk_ag := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hag_mul
    exact ⟨k, hk_ag.symm.trans (mul_comm k _)⟩
  have hag_ne_bot : (⊤ : Subgroup ↥G').agemo 2 1 ≠ ⊥ := by
    intro hbot
    refine false_of_quotient_maximalClass_sixteen_of_sq_mem hcard hK_card
      (hQmax K hK_card hK_T) fun x hxG' ↦ ?_
    have hx_ag : (⟨x, hxG'⟩ : ↥G') ^ (2 ^ 1) ∈ (⊤ : Subgroup ↥G').agemo 2 1 :=
      Subgroup.pow_mem_agemo (Subgroup.mem_top _)
    rw [hbot, Subgroup.mem_bot, pow_one] at hx_ag
    have hx_sq : x ^ 2 = 1 := congrArg Subtype.val hx_ag
    rw [hx_sq]
    exact one_mem K
  have hag_gt1 : 1 < Nat.card ↥((⊤ : Subgroup ↥G').agemo 2 1) :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hag_ne_bot)
  have hag_card : Nat.card ↥((⊤ : Subgroup ↥G').agemo 2 1) = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ hag_dvd2).resolve_left hag_gt1.ne'
  let M : Subgroup ↥G' := (⊤ : Subgroup ↥G').agemo 2 1
  let N₃ : Subgroup G := M.map G'.subtype
  have hN3_norm : N₃.Normal := normal_map_characteristic_of_normal inferInstance
  have hN3_card : Nat.card ↥N₃ = 2 := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective M _ G'.subtype_injective).toEquiv,
      hag_card]
  have hN3_T : N₃ ≤ T := hleT N₃ hN3_norm hN3_card
  exact false_of_quotient_maximalClass_sixteen_of_sq_mem hcard hN3_card
    (hQmax N₃ hN3_card hN3_T) fun y hyG' ↦ by
      have hmem : (⟨y, hyG'⟩ : ↥G') ^ (2 ^ 1) ∈ M := Subgroup.pow_mem_agemo (Subgroup.mem_top _)
      rw [pow_one] at hmem
      exact Subgroup.mem_map.mpr ⟨_, hmem, rfl⟩

private lemma subsingleton_normal_card_prime_of_six_le {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {T : Subgroup G} {n : ℕ} (hn6 : 6 ≤ n)
    (hnp : p + 3 ≤ n) (hcard : Nat.card G = p ^ n)
    (hleT : ∀ N : Subgroup G, N.Normal → Nat.card ↥N = p → N ≤ T)
    (hQmax : ∀ (N : Subgroup G) [N.Normal], Nat.card ↥N = p → N ≤ T →
      IsMaximalClassPGroup p (G ⧸ N))
    {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
    (hN1 : Nat.card ↥N₁ = p) (hN2 : Nat.card ↥N₂ = p) : N₁ = N₂ := by
  -- Step 1: Assume `N₁ ≠ N₂`, set `E = N₁ ⊔ N₂ ≤ Z(G) ⊓ T`, and find `γ_{n-3}(G) = E`.
  have hp : p.Prime := Fact.out
  by_contra hne
  have hN12_bot : N₁ ⊓ N₂ = ⊥ := inf_eq_bot_of_ne_of_natCard_eq_prime hp hne hN1 hN2
  let E := N₁ ⊔ N₂
  have hE_card : Nat.card ↥E = p ^ 2 := by
    have hmul := natCard_sup_mul_natCard_inf N₁ N₂
    rw [hN12_bot, Subgroup.card_bot, mul_one, hN1, hN2, ← sq] at hmul
    exact hmul
  have hE_cent : E ≤ Subgroup.center G :=
    sup_le (normal_card_prime_le_center hG hN1) (normal_card_prime_le_center hG hN2)
  have hE_T : E ≤ T := sup_le (hleT N₁ inferInstance hN1) (hleT N₂ inferInstance hN2)
  have hQ_card_fn : ∀ N : Subgroup G,
      Nat.card ↥N = p → Nat.card (G ⧸ N) = p ^ (n - 1) :=
    fun N hN ↦ natCard_quotient_of_natCard_eq_prime hp (by omega) hcard hN
  let L := (⊤ : Subgroup G).lowerCentralSeries (n - 3)
  have hL_map_card : ∀ (N : Subgroup G) [N.Normal], Nat.card ↥N = p → N ≤ T →
      Nat.card ↥(L.map (QuotientGroup.mk' N)) = p := fun N _ hN hNT ↦ by
    have hQN := hQmax N hN hNT
    have hQN_card := hQ_card_fn N hN
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      hQN.natCard_lowerCentralSeries hQN_card (by omega) (by omega),
      show n - 1 - 1 - (n - 3) = 1 by omega, pow_one]
  have hle_L : ∀ (N : Subgroup G) [N.Normal], Nat.card ↥N = p → N ≤ T → N ≤ L := by
    intro N _ hN hNT
    by_contra hnot
    have hLN_bot : L ⊓ N = ⊥ := by
      rcases hp.eq_one_or_self_of_dvd _ (hN ▸ Subgroup.card_dvd_of_le inf_le_right) with h1 | hp'
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · exfalso
        exact hnot ((Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp', hN])).symm.le.trans
          inf_le_left)
    have hL_card : Nat.card ↥L = p := by
      have hmul := natCard_map_mk'_mul_inf L N
      rw [hL_map_card N hN hNT, hLN_bot, Subgroup.card_bot, mul_one] at hmul
      exact hmul.symm
    have hcard_L : Nat.card ↥(L.map (QuotientGroup.mk' L)) = p :=
      hL_map_card L hL_card (hleT L inferInstance hL_card)
    have hbot_L : L.map (QuotientGroup.mk' L) = ⊥ :=
      eq_bot_iff.mpr (Subgroup.map_le_iff_le_comap.mpr fun x hx ↦
        (QuotientGroup.eq_one_iff x).mpr hx)
    rw [hbot_L, Subgroup.card_bot] at hcard_L
    exact hp.ne_one hcard_L.symm
  have hN1_L : N₁ ≤ L := hle_L N₁ hN1 (hleT N₁ inferInstance hN1)
  have hE_le_L : E ≤ L := sup_le hN1_L (hle_L N₂ hN2 (hleT N₂ inferInstance hN2))
  have hL_card : Nat.card ↥L = p ^ 2 := by
    have hmul := natCard_map_mk'_mul_inf L N₁
    rw [inf_of_le_right hN1_L, hL_map_card N₁ hN1 (hleT N₁ inferInstance hN1), hN1, ← sq] at hmul
    exact hmul.symm
  have hL_eq_E : L = E := (Subgroup.eq_of_le_of_card_ge hE_le_L (by rw [hL_card, hE_card])).symm
  let K := (⊤ : Subgroup G).lowerCentralSeries (n - 4)
  have hE_le_K : E ≤ K := hL_eq_E ▸ (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hK_card : Nat.card ↥K = p ^ 3 := by
    have hQ1 := hQmax N₁ hN1 (hleT N₁ inferInstance hN1)
    have hQ1_card := hQ_card_fn N₁ hN1
    have hmul := natCard_map_mk'_mul_inf K N₁
    rw [inf_of_le_right (le_sup_left.trans hE_le_K), Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N₁),
      hQ1.natCard_lowerCentralSeries hQ1_card (by omega) (by omega),
      show n - 1 - 1 - (n - 4) = 2 by omega, hN1, show p ^ 2 * p = p ^ 3 by ring] at hmul
    exact hmul.symm
  -- Step 2: Pick `y ∈ γ_{n-4}(G) \ E`; show `φ(g) = [y, g]` is a surjective homomorphism `G →* E`.
  have hE_lt_K : E < K := lt_of_le_of_ne hE_le_K fun heq ↦ by
    rw [heq, hK_card] at hE_card
    have := Nat.pow_right_injective hp.two_le hE_card
    omega
  obtain ⟨y, hyK, hyE⟩ := exists_mem_notMem_of_lt hE_lt_K
  have hy_comm_E : ∀ g : G, ⁅y, g⁆ ∈ E := fun g ↦ by
    rw [← hL_eq_E]
    change ⁅y, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (n - 3)
    rw [show n - 3 = (n - 4) + 1 by omega, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hyK (Subgroup.mem_top g)
  let φ : G →* ↥E :=
    { toFun := fun g ↦ ⟨⁅y, g⁆, hy_comm_E g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| by
        change ⁅y, g₁ * g₂⁆ = ⁅y, g₁⁆ * ⁅y, g₂⁆
        rw [commutatorElement_mul_right_eq_mul_conj]
        calc ⁅y, g₁⁆ * g₁ * ⁅y, g₂⁆ * g₁⁻¹
            = ⁅y, g₁⁆ * (g₁ * ⁅y, g₂⁆ * g₁⁻¹) := by group
          _ = ⁅y, g₁⁆ * ⁅y, g₂⁆ := by
              rw [Subgroup.mem_center_iff.mp (hE_cent (hy_comm_E g₂)) g₁, mul_inv_cancel_right] }
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    by_contra hne_top
    obtain ⟨M, hM_coatom, hrange_le⟩ :=
      (IsCoatomic.eq_top_or_exists_le_coatom φ.range).resolve_left hne_top
    have hPE : IsPGroup p ↥E := hG.to_subgroup E
    have : Group.IsNilpotent ↥E := hPE.isNilpotent
    obtain ⟨_, hM_idx⟩ := hPE.normal_and_index_eq_prime_of_isCoatom hM_coatom
    have hM_card : Nat.card ↥M = p := Nat.eq_of_mul_eq_mul_right hp.pos <| by
      have hmul := M.card_mul_index
      rwa [hM_idx, hE_card, sq] at hmul
    let N := M.map E.subtype
    have hN_le_E : N ≤ E := Subgroup.map_subtype_le M
    have hN_norm : N.Normal := Subgroup.normal_of_le_center (hN_le_E.trans hE_cent)
    have hN_card : Nat.card ↥N = p := by
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective M _ E.subtype_injective).toEquiv,
        hM_card]
    have hQN := hQmax N hN_card (hN_le_E.trans hE_T)
    have hQN_card := hQ_card_fn N hN_card
    let qN := QuotientGroup.mk' N
    have hy_cent : qN y ∈ Subgroup.center (G ⧸ N) := Subgroup.mem_center_iff.mpr fun w ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N w
      symm
      rw [← commutatorElement_eq_one_iff_mul_comm]
      change (QuotientGroup.mk' N) ⁅y, g⁆ = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hmemM : φ g ∈ M := hrange_le (MonoidHom.mem_range.mpr ⟨g, rfl⟩)
      exact Subgroup.mem_map.mpr ⟨φ g, hmemM, rfl⟩
    have hZ_eq : Subgroup.center (G ⧸ N) = E.map qN := by
      rw [← Subgroup.upperCentralSeries_one,
        hQN.upperCentralSeries_eq_lowerCentralSeries hQN_card (by omega),
        show n - 1 - 1 - 1 = n - 3 by omega, ← Subgroup.map_top_of_surjective qN
          (QuotientGroup.mk'_surjective N), ← Subgroup.map_lowerCentralSeries]
      change L.map qN = E.map qN
      rw [hL_eq_E]
    have hy_comap : y ∈ (E.map qN).comap qN := hZ_eq ▸ hy_cent
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hN_le_E] at hy_comap
    exact hyE hy_comap
  -- Step 3: Non-exceptionality in `G / N₁`, `G / N₂` puts `G₁(G) ≤ ker φ`, contradicting indices.
  have hE_lcs3 : E ≤ (⊤ : Subgroup G).lowerCentralSeries 3 := by
    rw [← hL_eq_E]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hG1_le_comap : ∀ (N : Subgroup G) [N.Normal], Nat.card ↥N = p → N ≤ E →
      Group.firstTwoStepCentralizer G ≤ (N.subgroupOf E).comap φ := by
    intro N _ hN hNE g hg
    have hN_T : N ≤ T := hNE.trans hE_T
    have hQN := hQmax N hN hN_T
    have hQN_card := hQ_card_fn N hN
    have hN_lcs3 : N ≤ (⊤ : Subgroup G).lowerCentralSeries 3 := hNE.trans hE_lcs3
    let qN := QuotientGroup.mk' N
    have hq_G1 : qN g ∈ Group.firstTwoStepCentralizer (G ⧸ N) := by
      rw [← Group.map_firstTwoStepCentralizer_mk' hN_lcs3]
      exact Subgroup.mem_map_of_mem qN hg
    have htwo_eq : Group.twoStepCentralizer (G ⧸ N) (n - 4) =
        Group.firstTwoStepCentralizer (G ⧸ N) := by
      rcases eq_or_lt_of_le hp.two_le with rfl | hp2
      · exact hQN.twoStepCentralizer_eq_firstTwoStepCentralizer_of_two hQN_card (by omega)
          (by omega) (by omega)
      · exact hQN.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt hp2 hQN_card
          (by omega) (by omega) (by omega)
    rw [← htwo_eq, Group.mem_twoStepCentralizer_iff] at hq_G1
    have hqy : qN y ∈ (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (n - 4) := by
      rw [← Subgroup.map_top_of_surjective qN (QuotientGroup.mk'_surjective N),
        ← Subgroup.map_lowerCentralSeries]
      exact Subgroup.mem_map_of_mem qN hyK
    have hcomm_mem := hq_G1 (qN y) hqy
    have : Group.IsNilpotent (G ⧸ N) := hQN.isNilpotent
    have hbotQ : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (n - 4 + 2) = ⊥ := by
      rw [show n - 4 + 2 = n - 2 by omega, ← show n - 1 - 1 = n - 2 by omega,
        ← hQN.nilpotencyClass_eq_of_natCard_eq_pow hQN_card,
        Subgroup.lowerCentralSeries_nilpotencyClass]
    rw [hbotQ, Subgroup.mem_bot, ← map_commutatorElement] at hcomm_mem
    dsimp only [qN] at hcomm_mem
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hcomm_mem
    exact hcomm_mem
  have hG1_le_ker : Group.firstTwoStepCentralizer G ≤ φ.ker := by
    intro g hg
    have h1 := hG1_le_comap N₁ hN1 le_sup_left hg
    have h2 := hG1_le_comap N₂ hN2 le_sup_right hg
    have hbot : ⁅y, g⁆ ∈ N₁ ⊓ N₂ := ⟨h1, h2⟩
    rw [hN12_bot, Subgroup.mem_bot] at hbot
    exact Subtype.ext hbot
  have hG1_idx : (Group.firstTwoStepCentralizer G).index = p := by
    have hQ1 := hQmax N₁ hN1 (hleT N₁ inferInstance hN1)
    have hQ1_card := hQ_card_fn N₁ hN1
    have hN1_lcs3 : N₁ ≤ (⊤ : Subgroup G).lowerCentralSeries 3 := le_sup_left.trans hE_lcs3
    rw [← Group.comap_firstTwoStepCentralizer_mk' hN1_lcs3,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N₁),
      hQ1.index_firstTwoStepCentralizer hQ1_card (by omega)]
  have hker_idx : φ.ker.index = p ^ 2 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv, hE_card]
  have hdvd := Subgroup.index_dvd_of_le hG1_le_ker
  rw [hG1_idx, hker_idx, sq] at hdvd
  have hle_p : p * p ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.one_lt]

end BerkovichTwelveNine

/-- **Berkovich Theorem 12.9**: if a finite $p$-group $G$ ($p$ prime) has a unique normal
subgroup $T \trianglelefteq G$ of index $p^{p+1}$ and $G / T$ is of maximal class, then $G$ is
of maximal class. -/
theorem isMaximalClassPGroup_of_unique_normal_index_pow_prime_succ {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {T : Subgroup G} [T.Normal]
    (hT : T.index = p ^ (p + 1))
    (huniq : ∀ N : Subgroup G, N.Normal → N.index = p ^ (p + 1) → N = T)
    (hquot : IsMaximalClassPGroup p (G ⧸ T)) :
    IsMaximalClassPGroup p G := by
  -- Step 1: Write `|G| = p^n` (`n ≥ p + 1`) and induct strongly on `m = n`.
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨n, hcard⟩ := hG.exists_card_eq
  have hn_ge : p + 1 ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hT ▸ hcard ▸ Subgroup.index_dvd_card T)
  suffices key : ∀ (m : ℕ) {H : Type u} [Group H] [Finite H], IsPGroup p H →
      Nat.card H = p ^ m → p + 1 ≤ m → ∀ {S : Subgroup H} [S.Normal],
        S.index = p ^ (p + 1) → (∀ M : Subgroup H, M.Normal → M.index = p ^ (p + 1) → M = S) →
        IsMaximalClassPGroup p (H ⧸ S) → IsMaximalClassPGroup p H from
    key n hG hcard hn_ge hT huniq hquot
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ _ hH hm_card hm_ge S _ hS hS_uniq hQS
    rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
    · -- Base case `m = p + 1`: `S = ⊥`, so `H ≃* H / S` is of maximal class.
      have hS_bot : S = ⊥ := (isMaximalClassPGroup_of_natCard_eq_pow_prime_succ hm_card).2.2.1 S
        inferInstance hS
      exact (isMaximalClassPGroup_of_natCard_eq_pow_prime_succ hm_card).2.2.2
        (hQS.of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hS_bot))
    · rcases eq_or_lt_of_le (show p + 2 ≤ m by omega) with rfl | hm_ge3
      · -- Step 2 (`m = p + 2`): Apply `isMaximalClassPGroup_of_unique_index_add_two`.
        exact isMaximalClassPGroup_of_unique_index_add_two hH hS hS_uniq hQS hm_card
      · -- Step 3 (`m ≥ p + 3`): Every order-`p` normal `N ◁ H` satisfies `N ≤ S` and `H / N`
        -- has maximal class; uniqueness of `N` closes via the monolith criterion.
        have hleS : ∀ N : Subgroup H, N.Normal → Nat.card ↥N = p → N ≤ S :=
          fun N _ hN ↦ normal_card_prime_le_unique_index hH hS hS_uniq hm_card (by omega) hN
        have hQmax : ∀ (N : Subgroup H) [N.Normal], Nat.card ↥N = p → N ≤ S →
            IsMaximalClassPGroup p (H ⧸ N) := fun N _ hN hNS ↦
          quotient_isMaximalClassPGroup_of_normal_card_prime hH hm_card (by omega)
            (fun hH' hc' hge' _ _ hSu' hQ' ↦ ih (m - 1) (by omega) hH' hc' hge' hSu' hQ')
            hS hS_uniq hQS hN hNS
        have huniq1 : ∀ N₁ N₂ : Subgroup H,
            N₁.Normal → N₂.Normal → Nat.card ↥N₁ = p → Nat.card ↥N₂ = p → N₁ = N₂ := by
          intro N₁ N₂ _ _ hN1 hN2
          by_cases hm6 : 6 ≤ m
          · exact subsingleton_normal_card_prime_of_six_le hH hm6 (by omega) hm_card hleS hQmax hN1
              hN2
          · have hm5 : m = 5 := by omega
            have hp_eq2 : p = 2 := by omega
            subst hp_eq2
            exact subsingleton_normal_card_prime_of_two_five hH hS (hm5 ▸ hm_card) hleS hQmax
              hN1 hN2
        have : Group.IsNilpotent H := hH.isNilpotent
        have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
          (by rw [hm_card]; exact Nat.one_lt_pow (by omega) hp.one_lt)
        obtain ⟨Z₀, -, hZ₀_norm, hZ₀_card⟩ :=
          hH.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
        have hZ₀_le : ∀ M : Subgroup H, M.Normal → M ≠ ⊥ → Z₀ ≤ M := fun M _ hM ↦ by
          obtain ⟨Z₁, hZ₁_inf, hZ₁_norm, hZ₁_card⟩ := hH.exists_le_inf_center_card_eq_prime hM
          exact (huniq1 Z₀ Z₁ hZ₀_norm hZ₁_norm hZ₀_card hZ₁_card) ▸ hZ₁_inf.trans inf_le_left
        have hQ_card : Nat.card (H ⧸ Z₀) = p ^ (m - 1) :=
          natCard_quotient_of_natCard_eq_prime hp (by omega) hm_card hZ₀_card
        exact isMaximalClassPGroup_of_quotient_prime_max_five hH (by omega) hm_card hZ₀_card hZ₀_le
          hQ_card (hQmax Z₀ hZ₀_card (hleS Z₀ hZ₀_norm hZ₀_card)) huniq1

end IsPGroup

end

