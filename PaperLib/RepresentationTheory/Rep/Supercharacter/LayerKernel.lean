module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.GaussPeriod

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Totient

/-!
# Layer Kernel-Radical Correspondence and Prime-Exponent Lowering

This module relates prime-order subgroups in the radical of an order-layer superclass on
`C_n = Multiplicative (ZMod n)` to unit reduction kernels, establishes prime-power lifting
congruences, and proves conditional automorphism-orbit and `Δ`-product reductions
(`LayerKernel.tex`, ).
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Kernel-Radical Correspondence on Order Layers -/

theorem mul_mem_orderLayer_of_prime_sq_dvd {n d p : ℕ} [NeZero n] (hd : d ∣ n)
    (hp : p.Prime) (hp2 : p ^ 2 ∣ d) {x h : Multiplicative (ZMod n)}
    (hx : x ∈ zmodOrderLayer n d) (hh : h ∈ zmodSubgroup n p) :
    x * h ∈ zmodOrderLayer n d := by
  rw [mem_zmodOrderLayer_iff] at hx ⊢
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  have hhp : h ^ p = 1 := (mem_zmodSubgroup_iff n p h).mp hh
  have hp_d : p ∣ d := dvd_trans (dvd_pow_self p (by decide)) hp2
  have hxh_pow_d : (x * h) ^ d = 1 := by
    have hxd : x ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hx)
    rw [mul_pow, hxd, one_mul]
    conv_lhs => rw [← Nat.mul_div_cancel' hp_d]
    rw [pow_mul, hhp, one_pow]
  have hdvd : orderOf (x * h) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hxh_pow_d
  by_contra hne
  have hlt : orderOf (x * h) < d := lt_of_le_of_ne (Nat.le_of_dvd hd0 hdvd) hne
  let m := d / orderOf (x * h)
  have hord_pos : 0 < orderOf (x * h) := orderOf_pos (x * h)
  have hm_mul : orderOf (x * h) * m = d := Nat.mul_div_cancel' hdvd
  have hm_gt1 : 1 < m := by nlinarith
  obtain ⟨q, hq_pr, hqm⟩ := Nat.exists_prime_and_dvd hm_gt1.ne'
  have hqd : q ∣ d := hm_mul ▸ dvd_mul_of_dvd_right hqm _
  have hord_dvd_dq : orderOf (x * h) ∣ d / q := by
    obtain ⟨t, ht⟩ := hqm
    refine ⟨t, ?_⟩
    have h1 : (d / q) * q = d := Nat.div_mul_cancel hqd
    have h2 : (orderOf (x * h) * t) * q = d := by rw [mul_assoc, mul_comm t q, ← ht, hm_mul]
    exact Nat.eq_of_mul_eq_mul_right hq_pr.pos (h1.trans h2.symm)
  have hxh_dq : (x * h) ^ (d / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_dq
  have hp_dvd_dq : p ∣ d / q := by
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨k, hk⟩ := hp2
      have hd_eq : (d / q) * q = (q * k) * q :=
        (Nat.div_mul_cancel hqd).trans (by rw [hk]; ring)
      exact ⟨k, Nat.eq_of_mul_eq_mul_right hq_pr.pos hd_eq⟩
    · have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun hdq ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hdq).symm
      have hp_prod : p ∣ (d / q) * q := (Nat.div_mul_cancel hqd).symm ▸ hp_d
      exact hcop.dvd_of_dvd_mul_right hp_prod
  have hh_dq : h ^ (d / q) = 1 := by
    conv_lhs => rw [← Nat.mul_div_cancel' hp_dvd_dq]
    rw [pow_mul, hhp, one_pow]
  rw [mul_pow, hh_dq, mul_one] at hxh_dq
  have hxdq : orderOf x ∣ d / q := orderOf_dvd_iff_pow_eq_one.mpr hxh_dq
  rw [hx] at hxdq
  exact not_lt_of_ge (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd0 hqd) hq_pr.pos) hxdq)
    (Nat.div_lt_self hd0 hq_pr.one_lt)

private theorem modEq_mul_right_iff {a b m p : ℕ} (hp : 0 < p) :
    a * p ≡ b * p [MOD m * p] ↔ a ≡ b [MOD m] := by
  simp only [Nat.modEq_iff_dvd]
  have hsub : ((b * p : ℕ) : ℤ) - ((a * p : ℕ) : ℤ) = (((b : ℤ) - (a : ℤ)) * (p : ℤ)) := by
    push_cast; ring
  rw [hsub, show ((m * p : ℕ) : ℤ) = (m : ℤ) * (p : ℤ) by push_cast; rfl]
  exact mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr hp.ne')

theorem pow_val_mul_inv_mem_prime_subgroup_iff {n d p : ℕ} [NeZero d]
    (hp : p.Prime) (hp_d : p ∣ d) {x₀ : Multiplicative (ZMod n)}
    (hx₀d : x₀ ∈ zmodOrderLayer n d) (u : (ZMod d)ˣ) :
    x₀ ^ (u : ZMod d).val * x₀⁻¹ ∈ zmodSubgroup n p ↔
      ZMod.unitsMap (Nat.div_dvd_of_dvd hp_d) u = 1 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have _ : NeZero (d / p) := ⟨(Nat.div_pos (Nat.le_of_dvd hd0 hp_d) hp.pos).ne'⟩
  rw [mem_zmodSubgroup_iff, mul_pow, inv_pow, mul_inv_eq_one, ← pow_mul]
  conv_lhs => rw [show x₀ ^ p = x₀ ^ (1 * p) by rw [one_mul]]
  rw [pow_eq_pow_iff_modEq, mem_zmodOrderLayer_iff.mp hx₀d]
  have hm : ∀ v : ℕ, v * p ≡ 1 * p [MOD d] ↔ v ≡ 1 [MOD d / p] := fun v ↦ by
    conv_lhs => rw [← Nat.div_mul_cancel hp_d]
    exact modEq_mul_right_iff hp.pos
  rw [hm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Units.ext_iff, Units.val_one,
    ZMod.unitsMap_val, ZMod.cast_eq_val]

/-- When `p ^ 2 ∣ d` (`p` prime), the kernel of `ZMod.unitsMap : (ZMod d)ˣ →* (ZMod (d / p))ˣ`
has prime cardinality `p`. -/
theorem unitsMap_ker_card_eq_prime {d p : ℕ} [NeZero d] (hp : p.Prime) (hp2 : p ^ 2 ∣ d) :
    Nat.card (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker = p := by
  have hp_d : p ∣ d := dvd_trans (dvd_pow_self p (by decide)) hp2
  let x₀ := zmodLayerGen d d
  have hx₀d : x₀ ∈ zmodOrderLayer d d := zmodLayerGen_mem_orderLayer (dvd_refl d)
  let K_ker := (ZMod.unitsMap (Nat.div_dvd_of_dvd hp_d)).ker
  let f : K_ker → zmodSubgroup d p := fun u ↦
    ⟨x₀ ^ (u.val : ZMod d).val * x₀⁻¹,
     (pow_val_mul_inv_mem_prime_subgroup_iff hp hp_d hx₀d u.val).mpr u.property⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ h ↦ Subtype.ext ?_, fun ⟨h, hh⟩ ↦ ?_⟩
    · have hmul := mul_right_cancel (congrArg Subtype.val h)
      exact pow_val_injOn_units (dvd_refl d) hx₀d hmul
    · have hxh : x₀ * h ∈ zmodOrderLayer d d :=
        mul_mem_orderLayer_of_prime_sq_dvd (dvd_refl d) hp hp2 hx₀d hh
      obtain ⟨u, hu⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer (dvd_refl d) hx₀d hxh
      have hdiff : x₀ ^ (u : ZMod d).val * x₀⁻¹ = h := by
        rw [hu, mul_comm x₀ h, mul_inv_cancel_right]
      have hu_ker : u ∈ K_ker :=
        (pow_val_mul_inv_mem_prime_subgroup_iff hp hp_d hx₀d u).mp (hdiff ▸ hh)
      exact ⟨⟨u, hu_ker⟩, Subtype.ext hdiff⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).trans (card_zmodSubgroup hp_d)

theorem unitsMap_ker_inf_eq_bot_or_le {d p : ℕ} [NeZero d] (hp : p.Prime) (hp2 : p ^ 2 ∣ d)
    (H : Subgroup (ZMod d)ˣ) :
    (∀ u ∈ H, ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2)) u = 1
      → u = 1) ∨
      (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker ≤
        H := by
  let K_ker := (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker
  have hK_card : Nat.card K_ker = p := unitsMap_ker_card_eq_prime hp hp2
  let I : Subgroup K_ker := H.subgroupOf K_ker
  rcases hp.eq_one_or_self_of_dvd _ (hK_card ▸ Subgroup.card_subgroup_dvd_card I) with h1 | hp_eq
  · left; intro u huH huK
    have hI_bot : I = ⊥ := Subgroup.card_eq_one.mp h1
    have hmem : (⟨u, huK⟩ : K_ker) ∈ I := huH
    rw [hI_bot] at hmem
    exact congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
  · right
    have hI_top : I = ⊤ := Subgroup.eq_top_of_card_eq I (hp_eq.trans hK_card.symm)
    intro u huK
    have hmem : (⟨u, huK⟩ : K_ker) ∈ I := by rw [hI_top]; exact Subgroup.mem_top _
    exact hmem

/-- **Layer kernel-radical correspondence**: for a pure-layer theory `𝒯`, divisor `d ∣ n`, and prime
`p ∣ n`, `zmodSubgroup n p ≤ radSubgroup (B_d(𝒯))` iff `p ^ 2 ∣ d` and `ker (d → d / p) ≤ H_d`. -/
theorem zmodSubgroup_prime_le_radSubgroup_iff {n d p : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    (hp : p.Prime) (hpn : p ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    zmodSubgroup n p ≤ radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n d)) ↔
      ∃ hp2 : p ^ 2 ∣ d,
        (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker ≤
          layerStab 𝒯 d hd := by
  let x₀ := zmodLayerGen n d
  have hx₀d : x₀ ∈ zmodOrderLayer n d := zmodLayerGen_mem_orderLayer hd
  let B_d := zmodSuperclassOf 𝒯 x₀
  have hBd_orb := h𝒯.superclass_eq_layerStab_orbit hd (zmodSuperclassOf_mem 𝒯 x₀)
    (self_mem_zmodSuperclassOf 𝒯 x₀) hx₀d
  have hBd_sub : B_d ⊆ zmodOrderLayer n d :=
    mem_zmodOrderLayer_iff.mp hx₀d ▸
      h𝒯.subset_orderLayer_of_mem (zmodSuperclassOf_mem 𝒯 x₀) (self_mem_zmodSuperclassOf 𝒯 x₀)
  constructor
  · intro hle
    have hpd : p ∣ d := by
      by_contra hnpd
      have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hnpd).symm
      let h₀ := zmodLayerGen n p
      have hh₀_ord : orderOf h₀ = p := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hpn)
      have hh₀_sub : h₀ ∈ zmodSubgroup n p :=
        (mem_zmodSubgroup_iff n p h₀).mpr (hh₀_ord ▸ pow_orderOf_eq_one h₀)
      have hxh_ord : orderOf (x₀ * h₀) = d := mem_zmodOrderLayer_iff.mp
        (hBd_sub (mem_radSubgroup_iff.mp (hle hh₀_sub) x₀ (self_mem_zmodSuperclassOf 𝒯 x₀)))
      have hmul_ord : orderOf (x₀ * h₀) = d * p := by
        rw [(Commute.all x₀ h₀).orderOf_mul_eq_mul_orderOf_of_coprime]
        · rw [mem_zmodOrderLayer_iff.mp hx₀d, hh₀_ord]
        · rw [mem_zmodOrderLayer_iff.mp hx₀d, hh₀_ord]; exact hcop
      have := Nat.pos_of_ne_zero (NeZero.ne d); have := hp.one_lt; nlinarith
    have hp2 : p ^ 2 ∣ d := by
      by_contra hnp2
      let q := d / p
      have hd_pq : d = p * q := (Nat.mul_div_cancel' hpd).symm
      have hcop_pq : p.Coprime q := hp.coprime_iff_not_dvd.mpr
        fun hpq ↦ hnp2 (by rw [sq, hd_pq]; exact Nat.mul_dvd_mul_left p hpq)
      have _ : NeZero p := ⟨hp.ne_zero⟩
      let q_inv : (ZMod p)ˣ := (ZMod.unitOfCoprime q hcop_pq.symm)⁻¹
      let t := (q_inv : ZMod p).val
      let h₁ := (x₀ ^ (q * t))⁻¹
      have hx₀q_pow : (x₀ ^ q) ^ p = 1 := by
        rw [← pow_mul, mul_comm q p, ← hd_pq]
        exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (mem_zmodOrderLayer_iff.mp hx₀d))
      have hh₁_sub : h₁ ∈ zmodSubgroup n p := by
        rw [mem_zmodSubgroup_iff, inv_pow, inv_eq_one, pow_mul, ← pow_mul, mul_comm _ p, pow_mul,
          hx₀q_pow, one_pow]
      have hxh₁_ord : orderOf (x₀ * h₁) = d := mem_zmodOrderLayer_iff.mp
        (hBd_sub (mem_radSubgroup_iff.mp (hle hh₁_sub) x₀ (self_mem_zmodSuperclassOf 𝒯 x₀)))
      have hqt_mod : q * t ≡ 1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
          ZMod.natCast_zmod_val (q_inv : ZMod p)]
        exact (ZMod.unitOfCoprime q hcop_pq.symm).mul_inv
      have hx₀q_qt : (x₀ ^ q) ^ (q * t) = x₀ ^ q := by
        have hmod1 : (q * t) % p = 1 := Eq.trans hqt_mod (Nat.mod_eq_of_lt hp.one_lt)
        conv_lhs =>
          rw [← Nat.mod_add_div (q * t) p, hmod1, pow_add, pow_one, pow_mul, hx₀q_pow, one_pow,
            mul_one]
      have hxh₁_pow_q : (x₀ * h₁) ^ q = 1 := by
        dsimp only [h₁]
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm _ q, pow_mul, hx₀q_qt, mul_inv_cancel]
      have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
        NeZero.ne d (by rw [h0, mul_zero] at hd_pq; exact hd_pq)
      have := Nat.le_of_dvd hq0 (hxh₁_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hxh₁_pow_q)
      have := hp.one_lt; nlinarith
    refine ⟨hp2, fun u huK ↦ ?_⟩
    have hh_sub := (pow_val_mul_inv_mem_prime_subgroup_iff hp hpd hx₀d u).mpr huK
    have hmem_B : x₀ ^ (u : ZMod d).val ∈ B_d := by
      rw [← mul_inv_cancel_left x₀ (x₀ ^ (u : ZMod d).val), mul_left_comm,
        show x₀⁻¹ * (x₀ * x₀ ^ (u : ZMod d).val) = x₀ * (x₀ ^ (u : ZMod d).val * x₀⁻¹) by group]
      exact mem_radSubgroup_iff.mp (hle hh_sub) x₀ (self_mem_zmodSuperclassOf 𝒯 x₀)
    dsimp only [B_d] at hmem_B; rw [hBd_orb] at hmem_B
    obtain ⟨v, hv, hvu⟩ := hmem_B
    exact pow_val_injOn_units hd hx₀d hvu ▸ hv
  · rintro ⟨hp2, hker_le⟩ h hh_sub
    have hp_d : p ∣ d := dvd_trans (dvd_pow_self p (by decide)) hp2
    rw [mem_radSubgroup_iff]; intro x hxB
    have hxd : x ∈ zmodOrderLayer n d := hBd_sub hxB
    obtain ⟨u, hu_eq⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer hd hxd
      (mul_mem_orderLayer_of_prime_sq_dvd hd hp hp2 hxd hh_sub)
    have hdiff : x ^ (u : ZMod d).val * x⁻¹ = h := by rw [hu_eq, mul_comm x h, mul_inv_cancel_right]
    have hu_stab := hker_le ((pow_val_mul_inv_mem_prime_subgroup_iff hp hp_d hxd u).mp
      (hdiff ▸ hh_sub))
    rw [h𝒯.superclass_eq_layerStab_orbit hd (zmodSuperclassOf_mem 𝒯 x₀) hxB hxd, ← hu_eq]
    exact ⟨u, hu_stab, rfl⟩

theorem prime_dvd_card_radSubgroup_iff {n d p : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    (hp : p.Prime) {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    p ∣ Nat.card (radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n d))) ↔
      ∃ hp2 : p ^ 2 ∣ d,
        (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker ≤
          layerStab 𝒯 d hd := by
  let R_sub := radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n d))
  obtain ⟨hr_dvd, hr_eq⟩ := eq_zmodSubgroup_card R_sub
  constructor
  · intro hp_card
    have hpn : p ∣ n := dvd_trans hp_card hr_dvd
    have hsub : zmodSubgroup n p ≤ R_sub := by
      rw [hr_eq]
      intro x hx
      rw [mem_zmodSubgroup_iff] at hx ⊢
      conv_lhs => rw [← Nat.mul_div_cancel' hp_card]
      rw [pow_mul, hx, one_pow]
    exact (zmodSubgroup_prime_le_radSubgroup_iff hd hp hpn h𝒯).mp hsub
  · rintro ⟨hp2, hker_le⟩
    have hpn : p ∣ n := dvd_trans (dvd_trans (dvd_pow_self p (by decide)) hp2) hd
    have hsub : zmodSubgroup n p ≤ R_sub :=
      (zmodSubgroup_prime_le_radSubgroup_iff hd hp hpn h𝒯).mpr ⟨hp2, hker_le⟩
    have hdvd_sub : Nat.card (zmodSubgroup n p) ∣ Nat.card R_sub :=
      Subgroup.card_dvd_of_le hsub
    rwa [card_zmodSubgroup hpn] at hdvd_sub

/-- `radSubgroup (B_n(𝒯)) = ⊥` if and only if `layerStab 𝒯 n (dvd_refl n)` is radical-free. -/
theorem radSubgroup_eq_bot_iff_ker_inf_bot {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n n)) = ⊥ ↔
      ∀ (p : ℕ), p.Prime → (hp2 : p ^ 2 ∣ n) →
        ∀ u ∈ layerStab 𝒯 n (dvd_refl n),
          ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2)) u = 1 →
            u = 1 := by
  let R_sub := radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n n))
  constructor
  · intro hbot p hp hp2
    rcases unitsMap_ker_inf_eq_bot_or_le hp hp2 (layerStab 𝒯 n (dvd_refl n)) with hinf | hle
    · exact hinf
    · have hcard : p ∣ Nat.card R_sub :=
        (prime_dvd_card_radSubgroup_iff (dvd_refl n) hp h𝒯).mpr ⟨hp2, hle⟩
      rw [show R_sub = ⊥ from hbot, Subgroup.card_bot] at hcard
      exact False.elim (not_le_of_gt hp.one_lt (Nat.le_of_dvd zero_lt_one hcard))
  · intro hrad
    by_contra hne_bot
    have hgt1 : 1 < Nat.card R_sub := by
      have hpos : 0 < Nat.card R_sub := Nat.card_pos
      have hne1 : Nat.card R_sub ≠ 1 := fun h1 ↦ hne_bot (Subgroup.card_eq_one.mp h1)
      omega
    obtain ⟨p, hp, hp_card⟩ := Nat.exists_prime_and_dvd hgt1.ne'
    obtain ⟨hp2, hker_le⟩ := (prime_dvd_card_radSubgroup_iff (dvd_refl n) hp h𝒯).mp hp_card
    obtain ⟨k, hk_ker, hk_ne1⟩ :
        ∃ k ∈ (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker,
          k ≠ 1 := by
      by_contra hall1
      push Not at hall1
      have hbot_ker :
          (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))).ker =
            ⊥ := by
        ext u; exact ⟨fun hu ↦ Subgroup.mem_bot.mpr (hall1 u hu), fun hu ↦ hu ▸ Subgroup.one_mem _⟩
      have hc := unitsMap_ker_card_eq_prime hp hp2
      rw [hbot_ker, Subgroup.card_bot] at hc
      exact hp.ne_one hc.symm
    exact hk_ne1 (hrad p hp hp2 k (hker_le hk_ker) hk_ker)

/-! ### 2. Prime-Power Lifting Congruences and Prime-Exponent Lowering -/

theorem one_add_mul_prime_pow_pow_prime {p k N : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpk : 3 ≤ p ∨ 2 ≤ k) (hN : p ^ (k + 2) = N) (s : ℕ) :
    (((1 + s * p ^ k : ℕ) : ZMod N) ^ p) = ((1 + s * p ^ (k + 1) : ℕ) : ZMod N) := by
  subst hN
  let N := p ^ (k + 2)
  let x : ZMod N := (s : ZMod N) * (p : ZMod N) ^ k
  push_cast
  rw [pow_succ (p : ZMod N) k]
  change (1 + x) ^ p = 1 + (s : ZMod N) * ((p : ZMod N) ^ k * (p : ZMod N))
  by_cases hp2 : p = 2
  · subst hp2
    have hk2 : 2 ≤ k := hpk.resolve_left (by omega)
    have hsq : x * x = 0 := by
      dsimp only [x]
      have h0 : (((2 : ℕ) : ZMod N) ^ (k + k)) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow 2 (by omega)
      calc (s : ZMod N) * (2 : ZMod N) ^ k * ((s : ZMod N) * (2 : ZMod N) ^ k)
          = (s : ZMod N) ^ 2 * (((2 : ℕ) : ZMod N) ^ k * ((2 : ℕ) : ZMod N) ^ k) := by
            push_cast; ring
        _ = (s : ZMod N) ^ 2 * (((2 : ℕ) : ZMod N) ^ (k + k)) := by rw [← pow_add]
        _ = 0 := by rw [h0, mul_zero]
    calc (1 + x) ^ 2 = 1 + 2 * x + x * x := by ring
      _ = 1 + 2 * x := by rw [hsq, add_zero]
      _ = 1 + (s : ZMod N) * ((2 : ZMod N) ^ k * 2) := by dsimp only [x]; ring
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    rw [add_comm (1 : ZMod N) x, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0_term : x ^ 0 * (1 : ZMod N) ^ (m + 2 - 0) * ((m + 2).choose 0 : ZMod N) = 1 := by simp
    have h1_term : x ^ 1 * (1 : ZMod N) ^ (m + 2 - 1) * ((m + 2).choose 1 : ZMod N) =
        (s : ZMod N) * ((m + 2 : ℕ) : ZMod N) ^ k * ((m + 2 : ℕ) : ZMod N) := by
      simp [x, mul_assoc]
    have htail : ∑ i ∈ Finset.range (m + 1),
        x ^ (i + 2) * (1 : ZMod N) ^ (m + 2 - (i + 2)) * ((m + 2).choose (i + 2) : ZMod N) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [one_pow, mul_one]
      by_cases hi0 : i = 0
      · subst hi0; simp only [zero_add]
        have hodd : ¬ 2 ∣ (m + 2) := fun hd ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
        obtain ⟨c, hc⟩ : (m + 2) ∣ (m + 2).choose 2 := by
          obtain ⟨t, ht⟩ : 2 ∣ (m + 1) := by omega
          exact ⟨t, by rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega, ht,
            mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]⟩
        dsimp only [x]
        have hp0 : (((m + 2 : ℕ) : ZMod N) ^ (2 * k + 1)) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow (m + 2) (by omega)
        rw [hc, Nat.cast_mul]
        calc ((s : ZMod N) * ((m + 2 : ℕ) : ZMod N) ^ k) ^ 2 *
              (((m + 2 : ℕ) : ZMod N) * (c : ZMod N))
            = (s : ZMod N) ^ 2 * (c : ZMod N) * (((m + 2 : ℕ) : ZMod N) ^ (2 * k + 1)) := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_succ]; ring
          _ = 0 := by rw [hp0, mul_zero]
      · have hj3 : 3 ≤ i + 2 := by omega
        have hjk : k + 2 ≤ (i + 2) * k := by nlinarith
        have hxj : x ^ (i + 2) = 0 := by
          dsimp only [x]
          rw [mul_pow, ← pow_mul, mul_comm k (i + 2), ← Nat.cast_pow (m + 2),
            (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow (m + 2) hjk), mul_zero]
        rw [hxj, zero_mul]
    rw [htail, zero_add, h1_term, h0_term, add_comm]
    push_cast; ring

theorem one_add_mul_prime_pow_pow_prime_pow {p c a : ℕ} (hp : p.Prime)
    (hc : 2 ≤ c) (hca : c ≤ a) (hpc : 3 ≤ p ∨ 3 ≤ c) {v : ZMod (p ^ a)} {t : ℕ}
    (hv : ZMod.castHom (pow_dvd_pow p hca) (ZMod (p ^ c)) v =
      1 + (t : ZMod (p ^ c)) * (p : ZMod (p ^ c)) ^ (c - 1)) :
    v ^ (p ^ (a - c)) = 1 + (t : ZMod (p ^ a)) * (p : ZMod (p ^ a)) ^ (a - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = c + e := ⟨a - c, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction e with
  | zero =>
    simp only [Nat.add_zero, pow_zero, pow_one] at hv ⊢
    rwa [ZMod.castHom_self, RingHom.id_apply] at hv
  | succ e ih =>
    have _ : NeZero (p ^ (c + e)) := ⟨(pow_pos hp.pos _).ne'⟩
    have _ : NeZero (p ^ (c + (e + 1))) := ⟨(pow_pos hp.pos _).ne'⟩
    let v' : ZMod (p ^ (c + e)) :=
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ (c + e))) (ZMod (p ^ (c + e))) v
    have hv' : ZMod.castHom (pow_dvd_pow p (Nat.le_add_right c e)) (ZMod (p ^ c)) v' =
        1 + (t : ZMod (p ^ c)) * (p : ZMod (p ^ c)) ^ (c - 1) := by
      dsimp only [v']; rw [← RingHom.comp_apply, ZMod.castHom_comp]; exact hv
    have ih_v' := ih (Nat.le_add_right c e) hv'
    set w : ZMod (p ^ (c + (e + 1))) := v ^ (p ^ e)
    have hw_mod : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (c + e)))
        (ZMod (p ^ (c + e))) w = ((1 + t * p ^ (c + e - 1) : ℕ) : ZMod (p ^ (c + e))) := by
      push_cast; rw [map_pow]; exact ih_v'
    have hw_cong : w.val ≡ 1 + t * p ^ (c + e - 1) [MOD p ^ (c + e)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      conv_lhs =>
        rw [show ((w.val : ℕ) : ZMod (p ^ (c + e))) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ (c + e))) (ZMod (p ^ (c + e))) w by
            conv_rhs => rw [← ZMod.natCast_zmod_val w, map_natCast]]
      exact hw_mod
    have hk_eq : c + e = (c + e - 1) + 1 := by omega
    have hk2_eq : c + (e + 1) = (c + e - 1) + 2 := by omega
    obtain ⟨m_z, hm_z⟩ : (p ^ (c + e) : ℤ) ∣ ((w.val : ℤ) - (1 + t * p ^ (c + e - 1) : ℕ)) :=
      Nat.modEq_iff_dvd.mp hw_cong.symm
    have hw_zmod : w = ((1 : ℤ) + ((t : ℤ) + m_z * p) * (p ^ (c + e - 1) : ℤ) :
        ZMod (p ^ (c + (e + 1)))) := by
      have hw_int : (w.val : ℤ) = 1 + ((t : ℤ) + m_z * p) * (p ^ (c + e - 1) : ℤ) := by
        have hpe : (p : ℤ) ^ (c + e) = (p : ℤ) * (p : ℤ) ^ (c + e - 1) := by
          conv_lhs => rw [hk_eq, pow_succ']
        push_cast at hm_z; rw [hpe] at hm_z; linarith
      conv_lhs => rw [← ZMod.natCast_zmod_val w, ← Int.cast_natCast w.val, hw_int]
      push_cast; rfl
    let s_mod : ZMod (p ^ (c + (e + 1))) := ((t : ℤ) + m_z * p : ℤ)
    let s₀ : ℕ := s_mod.val
    have hs₀_cast : (s₀ : ZMod (p ^ (c + (e + 1)))) = s_mod := ZMod.natCast_zmod_val s_mod
    have hw_s₀ : w = ((1 + s₀ * p ^ (c + e - 1) : ℕ) : ZMod (p ^ (c + (e + 1)))) := by
      have hs_eq : ((t : ZMod (p ^ (c + (e + 1)))) + (m_z : ZMod (p ^ (c + (e + 1)))) * p) =
          s_mod := by dsimp only [s_mod]; push_cast; rfl
      rw [hw_zmod]; push_cast; rw [hs_eq, ← hs₀_cast]
    have hs₀_p : (s₀ : ZMod (p ^ (c + (e + 1)))) * (p : ZMod (p ^ (c + (e + 1)))) ^ (c + e) =
        (t : ZMod (p ^ (c + (e + 1)))) * (p : ZMod (p ^ (c + (e + 1)))) ^ (c + e) := by
      rw [hs₀_cast]; dsimp only [s_mod]; push_cast
      have hp_zero : ((p : ZMod (p ^ (c + (e + 1)))) ^ (c + (e + 1))) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      calc ((t : ZMod (p ^ (c + (e + 1)))) + (m_z : ZMod (p ^ (c + (e + 1)))) * p) *
            (p : ZMod (p ^ (c + (e + 1)))) ^ (c + e)
          = (t : ZMod (p ^ (c + (e + 1)))) * (p : ZMod (p ^ (c + (e + 1)))) ^ (c + e) +
              (m_z : ZMod (p ^ (c + (e + 1)))) *
                (p : ZMod (p ^ (c + (e + 1)))) ^ (c + (e + 1)) := by
            rw [show c + (e + 1) = (c + e) + 1 by omega, pow_succ]; ring
        _ = (t : ZMod (p ^ (c + (e + 1)))) * (p : ZMod (p ^ (c + (e + 1)))) ^ (c + e) := by
          rw [hp_zero, mul_zero, add_zero]
    rw [pow_succ p e, pow_mul]
    change w ^ p = 1 + (t : ZMod (p ^ (c + (e + 1)))) *
      (p : ZMod (p ^ (c + (e + 1)))) ^ (c + (e + 1) - 1)
    rw [show c + (e + 1) - 1 = c + e by omega, hw_s₀,
      one_add_mul_prime_pow_pow_prime hp (by omega) (hpc.imp id fun _ ↦ by omega)
        (congrArg (p ^ ·) hk2_eq.symm) s₀,
      show c + e - 1 + 1 = c + e from hk_eq.symm]
    push_cast; rw [hs₀_p]

theorem one_add_prime_pow_pow_zmod_pure (p b k : ℕ) (hb : 1 ≤ b) :
    ((1 + (p ^ b : ZMod (p ^ (b + 1)))) ^ k : ZMod (p ^ (b + 1))) =
      1 + (k : ZMod (p ^ (b + 1))) * (p ^ b : ZMod (p ^ (b + 1))) := by
  let x : ZMod (p ^ (b + 1)) := (p ^ b : ZMod (p ^ (b + 1)))
  have hsq : x * x = 0 := by
    dsimp only [x]
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  change (1 + x) ^ k = 1 + (k : ZMod (p ^ (b + 1))) * x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + x) k, ih, Nat.cast_succ]
    calc
      (1 + (k : ZMod (p ^ (b + 1))) * x) * (1 + x)
        = 1 + ((k : ZMod (p ^ (b + 1))) + 1) * x +
            (k : ZMod (p ^ (b + 1))) * (x * x) := by ring
      _ = 1 + ((k : ZMod (p ^ (b + 1))) + 1) * x := by rw [hsq, mul_zero, add_zero]

theorem pow_div_eq_one_of_unitsMap_eq_one {R₁ R : ℕ} (hR₁ : 0 < R₁) (hdvd : R₁ ∣ R)
    (hrad : ∀ q : ℕ, q.Prime → q ∣ R → q ∣ R₁) (w : (ZMod R)ˣ)
    (hw : ZMod.unitsMap hdvd w = 1) :
    w ^ (R / R₁) = 1 := by
  suffices hrec : ∀ k : ℕ, ∀ {R₁ : ℕ} (hR₁ : 0 < R₁) (hdvd : R₁ ∣ R),
      (∀ q : ℕ, q.Prime → q ∣ R → q ∣ R₁) → ∀ (w : (ZMod R)ˣ),
      ZMod.unitsMap hdvd w = 1 → R / R₁ = k → w ^ k = 1 from
    hrec (R / R₁) hR₁ hdvd hrad w hw rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R₁ hR₁ hdvd hrad w hw hk_eq
    have hRk : k * R₁ = R := hk_eq ▸ Nat.div_mul_cancel hdvd
    rcases eq_or_ne k 0 with rfl | hk0_z
    · exact pow_zero w
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk0_z
    by_cases hk1 : k = 1
    · subst hk1
      have hEq : R₁ = R := by rw [← hRk, one_mul]
      cases hEq
      rw [pow_one]
      rwa [ZMod.unitsMap_self, MonoidHom.id_apply] at hw
    · obtain ⟨q, hq_pr, hqk⟩ := Nat.exists_prime_and_dvd hk1
      have hqR₁ : q ∣ R₁ := hrad q hq_pr (hRk ▸ dvd_mul_of_dvd_left hqk R₁)
      let R₂ := q * R₁
      have hR₂_R : R₂ ∣ R := by
        obtain ⟨k', hk'⟩ := hqk; exact ⟨k', by rw [← hRk, hk']; dsimp only [R₂]; ring⟩
      have hk_div : R / R₂ = k / q := by
        obtain ⟨k', hk'⟩ := hqk
        have h1 : R = k' * R₂ := by rw [← hRk, hk']; dsimp only [R₂]; ring
        rw [h1, hk', Nat.mul_div_cancel _ (mul_pos hq_pr.pos hR₁),
          Nat.mul_div_cancel_left _ hq_pr.pos]
      let w₂ : (ZMod R₂)ˣ := ZMod.unitsMap hR₂_R w
      have hw₂_1 : ZMod.unitsMap (dvd_mul_left R₁ q) w₂ = 1 := by
        dsimp only [w₂]; rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, hw]
      have hw₂_pow : w₂ ^ q = 1 := by
        have _ : NeZero R₁ := ⟨hR₁.ne'⟩
        have _ : NeZero R₂ := ⟨(mul_pos hq_pr.pos hR₁).ne'⟩
        have hv_mod : (w₂ : ZMod R₂).val % R₁ = 1 % R₁ := by
          have hc := congrArg Units.val hw₂_1
          rw [ZMod.unitsMap_val, ZMod.cast_eq_val, Units.val_one] at hc
          exact (ZMod.natCast_eq_natCast_iff _ 1 R₁).mp (by simpa only [Nat.cast_one] using hc)
        let t := (w₂ : ZMod R₂).val / R₁
        have hw₂_val : (w₂ : ZMod R₂) = 1 + (t : ZMod R₂) * (R₁ : ZMod R₂) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (w₂ : ZMod R₂),
            ← Nat.mod_add_div (w₂ : ZMod R₂).val R₁, hv_mod]
          by_cases hR₁_1 : R₁ = 1
          · exact False.elim (not_le_of_gt hq_pr.one_lt (hR₁_1 ▸ Nat.le_of_dvd hR₁ hqR₁))
          · rw [Nat.mod_eq_of_lt (by omega : 1 < R₁)]; push_cast; ring
        let x : ZMod R₂ := (t : ZMod R₂) * (R₁ : ZMod R₂)
        have hsq : x * x = 0 := by
          dsimp only [x]; obtain ⟨m₀, hm₀⟩ := hqR₁
          have h0 : ((R₁ : ZMod R₂) * (R₁ : ZMod R₂)) = 0 := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            exact ⟨m₀, by dsimp only [R₂]; rw [hm₀]; ring⟩
          calc (t : ZMod R₂) * (R₁ : ZMod R₂) * ((t : ZMod R₂) * (R₁ : ZMod R₂))
              = (t : ZMod R₂) ^ 2 * ((R₁ : ZMod R₂) * (R₁ : ZMod R₂)) := by ring
            _ = 0 := by rw [h0, mul_zero]
        have hpow_n : ∀ m : ℕ, (1 + x) ^ m = 1 + (m : ZMod R₂) * x := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ (1 + x) m, ihm, Nat.cast_succ]
            calc (1 + (m : ZMod R₂) * x) * (1 + x)
                = 1 + ((m : ZMod R₂) + 1) * x + (m : ZMod R₂) * (x * x) := by ring
              _ = 1 + ((m : ZMod R₂) + 1) * x := by rw [hsq, mul_zero, add_zero]
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, hw₂_val]
        change (1 + x) ^ q = 1; rw [hpow_n q]; dsimp only [x]
        have hqR₁_0 : ((q : ZMod R₂) * (R₁ : ZMod R₂)) = 0 := by
          rw [← Nat.cast_mul, show q * R₁ = R₂ from rfl, ZMod.natCast_self]
        calc 1 + (q : ZMod R₂) * ((t : ZMod R₂) * (R₁ : ZMod R₂))
            = 1 + (t : ZMod R₂) * ((q : ZMod R₂) * (R₁ : ZMod R₂)) := by ring
          _ = 1 := by rw [hqR₁_0, mul_zero, add_zero]
      have hw_q_1 : ZMod.unitsMap hR₂_R (w ^ q) = 1 := by rw [map_pow]; exact hw₂_pow
      have ih_step := ih (k / q) (Nat.div_lt_self hk0 hq_pr.one_lt)
        (mul_pos hq_pr.pos hR₁) hR₂_R
        (fun ℓ hℓ hℓR ↦ dvd_mul_of_dvd_right (hrad ℓ hℓ hℓR) q)
        (w ^ q) hw_q_1 hk_div
      rwa [← pow_mul, mul_comm q (k / q), Nat.div_mul_cancel hqk] at ih_step

theorem exists_prime_pow_mul_pure {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hdvd : q ∣ m) :
    ∃ a r : ℕ, 1 ≤ a ∧ 0 < r ∧ ¬ q ∣ r ∧ m = q ^ a * r := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨m', rfl⟩ := hdvd
    have hm'0 : 0 < m' := Nat.pos_of_mul_pos_left hm
    by_cases hqm' : q ∣ m'
    · obtain ⟨a', r, ha', hr0, hqr, rfl⟩ :=
        ih m' (lt_mul_of_one_lt_left hm'0 hq.one_lt) hm'0 hqm'
      exact ⟨a' + 1, r, by omega, hr0, hqr, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨1, m', le_rfl, hm'0, hqm', by rw [pow_one]⟩

theorem not_dvd_totient_of_primes_lt_pure {r q : ℕ} (hr : 0 < r) (hq : q.Prime)
    (hlt : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r → ℓ < q) : ¬ q ∣ r.totient := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr1 : r = 1
    · subst hr1
      rw [Nat.totient_one]
      exact fun hd ↦ not_le_of_gt hq.one_lt (Nat.le_of_dvd zero_lt_one hd)
    · obtain ⟨ℓ, hℓ_pr, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hr1
      obtain ⟨b, r', hb, hr'0, hℓr', rfl⟩ := exists_prime_pow_mul_pure hr hℓ_pr hℓ_dvd
      have hℓ_lt : ℓ < q := hlt ℓ hℓ_pr (dvd_trans (dvd_pow_self ℓ (by omega)) (dvd_mul_right _ _))
      have hcop : (ℓ ^ b).Coprime r' := (hℓ_pr.coprime_iff_not_dvd.mpr hℓr').pow_left b
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow hℓ_pr (by omega)]
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with hd1 | hd2
      · rcases hq.dvd_mul.mp hd1 with hd_pow | hd_sub
        · exact not_le_of_gt hℓ_lt (Nat.le_of_dvd hℓ_pr.pos (hq.dvd_of_dvd_pow hd_pow))
        · exact not_le_of_gt (lt_trans (Nat.sub_lt hℓ_pr.pos zero_lt_one) hℓ_lt)
            (Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ_pr.one_lt) hd_sub)
      · exact ih r' (lt_mul_of_one_lt_left hr'0 (one_lt_pow₀ hℓ_pr.one_lt (by omega))) hr'0
          (fun p hp hpr' ↦ hlt p hp (dvd_mul_of_dvd_right hpr' _)) hd2

theorem exists_coprime_split (P : ℕ → Prop) (N : ℕ) (hN : 0 < N) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A * B = N ∧ A.Coprime B ∧
      (∀ q : ℕ, q.Prime → q ∣ A → P q) ∧ (∀ q : ℕ, q.Prime → q ∣ B → ¬ P q) := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN1 : N = 1
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, hN1.symm, Nat.coprime_one_left 1,
        fun q hq hd ↦ absurd (Nat.dvd_one.mp hd) hq.ne_one,
        fun q hq hd ↦ absurd (Nat.dvd_one.mp hd) hq.ne_one⟩
    · obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hN1
      obtain ⟨a, r, ha, hr0, hqr, rfl⟩ := exists_prime_pow_mul_pure hN hq_pr hq_dvd
      have hqa_gt1 : 1 < q ^ a := one_lt_pow₀ hq_pr.one_lt (by omega)
      obtain ⟨A', B', hA'0, hB'0, hAB', hcop', hPA', hPB'⟩ :=
        ih r (lt_mul_of_one_lt_left hr0 hqa_gt1) hr0
      have hqB' : (q ^ a).Coprime B' :=
        (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ hqr (hAB' ▸ dvd_mul_of_dvd_right hd A')).pow_left a
      have hqA' : (q ^ a).Coprime A' :=
        (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ hqr (hAB' ▸ dvd_mul_of_dvd_left hd B')).pow_left a
      by_cases hPq : P q
      · refine ⟨q ^ a * A', B', mul_pos (pow_pos hq_pr.pos a) hA'0, hB'0,
          by rw [mul_assoc, hAB'], hqB'.mul_left hcop', ?_, hPB'⟩
        intro ℓ hℓ hℓ_dvd
        rcases hℓ.dvd_mul.mp hℓ_dvd with hd1 | hd2
        · exact ((Nat.prime_dvd_prime_iff_eq hℓ hq_pr).mp (hℓ.dvd_of_dvd_pow hd1)) ▸ hPq
        · exact hPA' ℓ hℓ hd2
      · refine ⟨A', q ^ a * B', hA'0, mul_pos (pow_pos hq_pr.pos a) hB'0,
          by rw [mul_left_comm, hAB'], hqA'.symm.mul_right hcop', hPA', ?_⟩
        intro ℓ hℓ hℓ_dvd
        rcases hℓ.dvd_mul.mp hℓ_dvd with hd1 | hd2
        · exact ((Nat.prime_dvd_prime_iff_eq hℓ hq_pr).mp (hℓ.dvd_of_dvd_pow hd1)) ▸ hPq
        · exact hPB' ℓ hℓ hd2

theorem coprime_of_disjoint_primes {A B : ℕ}
    (hdisj : ∀ q : ℕ, q.Prime → q ∣ A → q ∣ B → False) : A.Coprime B := by
  rw [Nat.Coprime]
  by_contra hne1
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  exact hdisj q hq_pr (dvd_trans hq_dvd (Nat.gcd_dvd_left A B))
    (dvd_trans hq_dvd (Nat.gcd_dvd_right A B))

private theorem exists_rad_cover_divisor {M d : ℕ} (hM : 0 < M) (hd : d ∣ M) :
    ∃ d_star : ℕ, d ∣ d_star ∧ d_star ∣ M ∧ (d_star / d).Coprime d ∧
      (∀ q : ℕ, q.Prime → q ∣ M → q ∣ d_star) := by
  classical
  suffices hrec : ∀ k : ℕ, ∀ {d : ℕ} (hd : d ∣ M), M / d = k →
      ∃ d_star : ℕ, d ∣ d_star ∧ d_star ∣ M ∧ (d_star / d).Coprime d ∧
        (∀ q : ℕ, q.Prime → q ∣ M → q ∣ d_star) from
    hrec (M / d) hd rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hd hk_eq
    have hMd : k * d = M := hk_eq ▸ Nat.div_mul_cancel hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hM.ne' (zero_dvd_iff.mp (h0 ▸ hd))
    by_cases hall : ∀ q : ℕ, q.Prime → q ∣ M → q ∣ d
    · exact ⟨d, dvd_refl d, hd, by rw [Nat.div_self hd0]; exact Nat.coprime_one_left d, hall⟩
    · push Not at hall
      obtain ⟨q, hq_pr, hqM, hnqd⟩ := hall
      have hqd_cop : q.Coprime d := hq_pr.coprime_iff_not_dvd.mpr hnqd
      have hqd_M : q * d ∣ M := hqd_cop.mul_dvd_of_dvd_of_dvd hqM hd
      have hqk : q ∣ k := hqd_cop.dvd_of_dvd_mul_right (hMd.symm ▸ hqM)
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hMd; omega
      have hdiv_eq : M / (q * d) = k / q := by
        obtain ⟨k', hk'⟩ := hqk
        have hM_eq : M = k' * (q * d) := by rw [← hMd, hk']; ring
        rw [hM_eq, hk', Nat.mul_div_cancel _ (mul_pos hq_pr.pos hd0),
          Nat.mul_div_cancel_left _ hq_pr.pos]
      obtain ⟨d_star, hqd_ds, hds_M, hcop_qd, hall_ds⟩ :=
        ih (k / q) (Nat.div_lt_self hk_pos hq_pr.one_lt) hqd_M hdiv_eq
      have hd_ds : d ∣ d_star := dvd_trans (dvd_mul_left d q) hqd_ds
      have hdiv_mul : d_star / d = (d_star / (q * d)) * q := by
        obtain ⟨c, hc⟩ := hqd_ds
        have hc' : d_star = (c * q) * d := by rw [hc]; ring
        have h1 : d_star / d = c * q := by rw [hc', Nat.mul_div_cancel _ hd0]
        have h2 : d_star / (q * d) = c := by
          rw [hc, mul_comm (q * d) c, Nat.mul_div_cancel _ (mul_pos hq_pr.pos hd0)]
        rw [h1, h2]
      refine ⟨d_star, hd_ds, hds_M, ?_, hall_ds⟩
      rw [hdiv_mul]
      exact (hcop_qd.coprime_dvd_right (dvd_mul_left d q)).mul_left hqd_cop

/-- Chinese remainder multiplicative equivalence on unit groups `(ZMod (a * b))ˣ`. -/
def zmodCrtUnits {a b : ℕ} (hcop : a.Coprime b) :
    (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

@[simp]
theorem zmodCrtUnits_def {a b : ℕ} (hcop : a.Coprime b) :
    zmodCrtUnits hcop =
      (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits := by
  rfl

theorem zmodCrtUnits_fst {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod (a * b))ˣ) :
    (zmodCrtUnits hcop u).1 = ZMod.unitsMap (dvd_mul_right a b) u := by
  apply Units.ext
  exact RingHom.congr_fun (Subsingleton.elim
    ((RingHom.fst (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hcop).toRingHom)
    (ZMod.castHom (dvd_mul_right a b) (ZMod a))) (u : ZMod (a * b))

theorem zmodCrtUnits_snd {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod (a * b))ˣ) :
    (zmodCrtUnits hcop u).2 = ZMod.unitsMap (dvd_mul_left b a) u := by
  apply Units.ext
  exact RingHom.congr_fun (Subsingleton.elim
    ((RingHom.snd (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hcop).toRingHom)
    (ZMod.castHom (dvd_mul_left b a) (ZMod b))) (u : ZMod (a * b))

theorem unitsMap_mul_eq_one_iff {a b a' b' : ℕ}
    (ha : a' ∣ a) (hb : b' ∣ b) (hcop : a'.Coprime b') (u : (ZMod (a * b))ˣ) :
    ZMod.unitsMap (Nat.mul_dvd_mul ha hb) u = 1 ↔
      ZMod.unitsMap (dvd_trans ha (dvd_mul_right a b)) u = 1 ∧
        ZMod.unitsMap (dvd_trans hb (dvd_mul_left b a)) u = 1 := by
  rw [← (zmodCrtUnits hcop).map_eq_one_iff, Prod.ext_iff, Prod.fst_one, Prod.snd_one,
    zmodCrtUnits_fst, zmodCrtUnits_snd, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ZMod.unitsMap_comp, ZMod.unitsMap_comp]

/-- Canonical generator `1 + p ^ (a - 1)` of `ker ((ZMod (p ^ a))ˣ →* (ZMod (p ^ (a - 1)))ˣ)`. -/
def primePowKerGen (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) : (ZMod (p ^ a))ˣ :=
  ZMod.unitOfCoprime (1 + p ^ (a - 1)) <| by
    have ha_ne : a - 1 ≠ 0 := by omega
    have hcop_p : p.Coprime (1 + p ^ (a - 1)) := hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p ha_ne)).mp hd)
    exact hcop_p.symm.pow_right a

@[simp]
theorem primePowKerGen_val {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    ((primePowKerGen p a hp ha : ZMod (p ^ a))) = ((1 + p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
  rfl

theorem primePowKerGen_proj_eq_one {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le a 1)) (primePowKerGen p a hp ha) = 1 := by
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero (p ^ (a - 1)) := ⟨(pow_pos hp.pos (a - 1)).ne'⟩
  have hlt : 1 + p ^ (a - 1) < p ^ a := by
    have ha_eq : a = (a - 1) + 1 := by omega
    conv_rhs => rw [ha_eq, pow_succ]
    have : 2 ≤ p := hp.two_le
    have : 1 < p ^ (a - 1) := one_lt_pow₀ hp.one_lt (by omega)
    nlinarith
  apply Units.ext
  rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val, primePowKerGen_val,
    ZMod.val_natCast_of_lt hlt, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero]

theorem primePowKerGen_pow_eq_one_iff {p a k : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    primePowKerGen p a hp ha ^ k = 1 ↔ p ∣ k := by
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hb1 : 1 ≤ b := by omega
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  have hval : ((primePowKerGen p (b + 1) hp ha : ZMod (p ^ (b + 1)))) =
      1 + (p ^ b : ZMod (p ^ (b + 1))) := by
    rw [primePowKerGen_val, Nat.add_sub_cancel]; push_cast; rfl
  rw [hval, one_add_prime_pow_pow_zmod_pure p b k hb1, add_eq_left, ← Nat.cast_pow,
    ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ']
  exact Nat.mul_dvd_mul_iff_right (pow_pos hp.pos b)

/-- Canonical order-`p` unit `(1 + p ^ (a - 1), 1) ∈ (ZMod (p ^ a * R))ˣ`. -/
def mkPrimeKerUnit {p a R : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hcop : (p ^ a).Coprime R) : (ZMod (p ^ a * R))ˣ :=
  (zmodCrtUnits hcop).symm (primePowKerGen p a hp ha, 1)

theorem zmodCrtUnits_mkPrimeKerUnit {p a R : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hcop : (p ^ a).Coprime R) :
    zmodCrtUnits hcop (mkPrimeKerUnit hp ha hcop) = (primePowKerGen p a hp ha, 1) :=
  MulEquiv.apply_symm_apply _ _

theorem mkPrimeKerUnit_mem_ker {p a R : ℕ} [NeZero R] (hp : p.Prime) (ha : 2 ≤ a)
    (hcop : (p ^ a).Coprime R)
    (hp2 : p ^ 2 ∣ p ^ a * R := dvd_mul_of_dvd_left (pow_dvd_pow p ha) R) :
    ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2))
      (mkPrimeKerUnit hp ha hcop) = 1 := by
  have _ : NeZero (p ^ a * R) := ⟨mul_ne_zero (pow_pos hp.pos a).ne' (NeZero.ne R)⟩
  have _ : NeZero (p ^ (a - 1)) := ⟨(pow_pos hp.pos (a - 1)).ne'⟩
  have hdiv : p ^ a * R / p = p ^ (a - 1) * R := by
    have ha_eq : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha_eq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hcop' : (p ^ (a - 1)).Coprime R := hcop.coprime_dvd_left (pow_dvd_pow p (Nat.sub_le a 1))
  have hprod1 : ZMod.unitsMap (Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le a 1)) (dvd_refl R))
      (mkPrimeKerUnit hp ha hcop) = 1 := by
    rw [unitsMap_mul_eq_one_iff (pow_dvd_pow p (Nat.sub_le a 1)) (dvd_refl R) hcop']
    refine ⟨?_, ?_⟩
    · rw [show ZMod.unitsMap
            (dvd_trans (pow_dvd_pow p (Nat.sub_le a 1)) (dvd_mul_right (p ^ a) R))
            (mkPrimeKerUnit hp ha hcop) =
          ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le a 1))
            ((zmodCrtUnits hcop (mkPrimeKerUnit hp ha hcop)).1) by
            rw [zmodCrtUnits_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp],
        zmodCrtUnits_mkPrimeKerUnit]
      exact primePowKerGen_proj_eq_one hp ha
    · rw [← zmodCrtUnits_snd hcop, zmodCrtUnits_mkPrimeKerUnit]
  have _ : NeZero (p ^ a * R / p) := ⟨by rw [hdiv]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne R)⟩
  apply Units.ext
  rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
  have hv := congrArg Units.val hprod1
  rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
  have hm : (mkPrimeKerUnit hp ha hcop : ZMod (p ^ a * R)).val ≡ 1 [MOD p ^ a * R / p] := by
    rw [hdiv]
    exact (ZMod.natCast_eq_natCast_iff _ 1 (p ^ (a - 1) * R)).mp
      (by simpa only [Nat.cast_one] using hv)
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 (p ^ a * R / p)).mpr hm

theorem mkPrimeKerUnit_pow_eq_one_iff {p a R k : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hcop : (p ^ a).Coprime R) :
    mkPrimeKerUnit hp ha hcop ^ k = 1 ↔ p ∣ k := by
  rw [← (zmodCrtUnits hcop).map_eq_one_iff, map_pow, zmodCrtUnits_mkPrimeKerUnit, Prod.pow_def,
    one_pow, Prod.ext_iff, Prod.fst_one, Prod.snd_one, and_iff_left rfl]
  exact primePowKerGen_pow_eq_one_iff hp ha

theorem mkPrimeKerUnit_unitsMap {p a R R' : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hcop : (p ^ a).Coprime R) (hcop' : (p ^ a).Coprime R') (hdvd : R' ∣ R) :
    ZMod.unitsMap (Nat.mul_dvd_mul_left (p ^ a) hdvd) (mkPrimeKerUnit hp ha hcop) =
      mkPrimeKerUnit hp ha hcop' := by
  apply (zmodCrtUnits hcop').injective
  rw [zmodCrtUnits_mkPrimeKerUnit]
  ext
  · rw [zmodCrtUnits_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      show ZMod.unitsMap (dvd_mul_right (p ^ a) R) (mkPrimeKerUnit hp ha hcop) =
        (zmodCrtUnits hcop (mkPrimeKerUnit hp ha hcop)).1 from (zmodCrtUnits_fst _ _).symm,
      zmodCrtUnits_mkPrimeKerUnit]
  · rw [zmodCrtUnits_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      show ZMod.unitsMap (dvd_trans hdvd (dvd_mul_left R (p ^ a))) (mkPrimeKerUnit hp ha hcop) =
        ZMod.unitsMap hdvd ((zmodCrtUnits hcop (mkPrimeKerUnit hp ha hcop)).2) by
          rw [zmodCrtUnits_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp],
      zmodCrtUnits_mkPrimeKerUnit, map_one]

theorem unitsMap_two_mul_odd_injective {r : ℕ} (hr : 0 < r) (hodd : ¬ 2 ∣ r) :
    Function.Injective (ZMod.unitsMap (dvd_mul_left r 2)) := by
  have _ : NeZero r := ⟨hr.ne'⟩
  have hcop : (2 : ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  intro u₁ u₂ h
  have heq_snd : (zmodCrtUnits hcop u₁).2 = (zmodCrtUnits hcop u₂).2 := by
    rw [zmodCrtUnits_snd, zmodCrtUnits_snd]; exact h
  have heq_fst : (zmodCrtUnits hcop u₁).1 = (zmodCrtUnits hcop u₂).1 := by
    have : Subsingleton (ZMod 2)ˣ := by
      rw [← Fintype.card_le_one_iff_subsingleton, ZMod.card_units_eq_totient]; decide
    exact Subsingleton.elim _ _
  exact (zmodCrtUnits hcop).injective (Prod.ext heq_fst heq_snd)

theorem unitsMap_layerStab_four_to_two_odd {n r : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (h4r : 4 * r ∣ n) (hodd : ¬ 2 ∣ r) :
    (layerStab 𝒯 (4 * r) h4r).map (ZMod.unitsMap (⟨2, by ring⟩ : 2 * r ∣ 4 * r)) =
      layerStab 𝒯 (2 * r) (dvd_trans ⟨2, by ring⟩ h4r) := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (zero_dvd_iff.mp (by rw [h0, mul_zero] at h4r; exact h4r))
  have hcop2 : (2 : ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have hcop4 : (4 : ℕ).Coprime r := hcop2.pow_left 2
  have h2r : 2 * r ∣ n := dvd_trans ⟨2, by ring⟩ h4r
  have hproj4 := unitsMap_layerStab_coprime h𝒯 h4r hcop4
  have hproj2 := unitsMap_layerStab_coprime h𝒯 h2r hcop2
  apply Subgroup.map_injective (unitsMap_two_mul_odd_injective hr_pos hodd)
  rw [Subgroup.map_map, ZMod.unitsMap_comp, hproj4, hproj2]

theorem unitsMap_layerStab_four_to_two_odd_eq {n r M4 M2 : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (h4_eq : 4 * r = M4) (h2_eq : 2 * r = M2) (h4r : M4 ∣ n) (h2_4 : M2 ∣ M4) (h2r : M2 ∣ n)
    (hodd : ¬ 2 ∣ r) :
    (layerStab 𝒯 M4 h4r).map (ZMod.unitsMap h2_4) = layerStab 𝒯 M2 h2r := by
  subst h4_eq; subst h2_eq
  exact unitsMap_layerStab_four_to_two_odd h𝒯 h4r hodd

theorem unitsMap_layerStab_coprime_eq {n a b ab : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hab_eq : a * b = ab) (hab : ab ∣ n) (hb : b ∣ ab) (hb_n : b ∣ n) (hcop : a.Coprime b) :
    (layerStab 𝒯 ab hab).map (ZMod.unitsMap hb) = layerStab 𝒯 b hb_n := by
  subst hab_eq
  exact unitsMap_layerStab_coprime h𝒯 hab hcop

theorem layerStab_deflate_map_eq {n m d d' : ℕ} [NeZero n] [NeZero m]
    (hm : m ∣ n) (hd : d ∣ m) (hd' : d' ∣ n) (hEq : d * (n / m) = d')
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    layerStab ((𝒯.deflate (zmodSubgroup n (n / m)) (isPureLayer_iff.mp h𝒯 _)).map
      (zmodQuotientMulEquiv hm)) d hd =
      (layerStab 𝒯 d' hd').map (ZMod.unitsMap (hEq ▸ dvd_mul_right d (n / m))) := by
  subst hEq
  exact layerStab_deflate_map hm hd h𝒯 hd'

theorem not_ker_le_map_of_rad_free {M M₁ p a c R_M R_M₁ : ℕ} [NeZero M] [NeZero M₁]
    (hp : p.Prime) (hc2 : 2 ≤ c) (hca : c ≤ a) (hpc : 3 ≤ p ∨ 3 ≤ c)
    (hRM₁0 : 0 < R_M₁) (hRM₁_RM : R_M₁ ∣ R_M) (hp_not_RM : ¬ p ∣ R_M)
    (hrad_RM : ∀ q : ℕ, q.Prime → q ∣ R_M → q ∣ R_M₁)
    (hM_eq : p ^ a * R_M = M) (hM₁_eq : p ^ c * R_M₁ = M₁)
    (hdvd_MM₁ : M₁ ∣ M) (hp2M : p ^ 2 ∣ M) (hp2M₁ : p ^ 2 ∣ M₁)
    (H_M : Subgroup (ZMod M)ˣ)
    (hker_M : ∀ u ∈ H_M,
      ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2M)) u = 1 →
        u = 1) :
    ¬ (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2M₁))).ker ≤
      H_M.map (ZMod.unitsMap hdvd_MM₁) := by
  subst hM_eq; subst hM₁_eq
  intro hker_le
  have hRM0 : 0 < R_M := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero (NeZero.ne (p ^ a * R_M)))
  have _ : NeZero R_M := ⟨hRM0.ne'⟩
  have _ : NeZero R_M₁ := ⟨hRM₁0.ne'⟩
  have hp_not_RM₁ : ¬ p ∣ R_M₁ := fun hd ↦ hp_not_RM (dvd_trans hd hRM₁_RM)
  have hcop_M : (p ^ a).Coprime R_M := (hp.coprime_iff_not_dvd.mpr hp_not_RM).pow_left a
  have hcop_M₁ : (p ^ c).Coprime R_M₁ := (hp.coprime_iff_not_dvd.mpr hp_not_RM₁).pow_left c
  let g₁ := mkPrimeKerUnit hp hc2 hcop_M₁
  have hg₁_ker : g₁ ∈ (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2M₁))).ker :=
    mkPrimeKerUnit_mem_ker hp hc2 hcop_M₁ hp2M₁
  obtain ⟨u, huH, hu_map⟩ := hker_le hg₁_ker
  let u_p := (zmodCrtUnits hcop_M u).1
  let u_R := (zmodCrtUnits hcop_M u).2
  have hu_p_cast : ZMod.castHom (pow_dvd_pow p hca) (ZMod (p ^ c)) (u_p : ZMod (p ^ a)) =
      1 + ((1 : ℕ) : ZMod (p ^ c)) * (p : ZMod (p ^ c)) ^ (c - 1) := by
    have h1 : ZMod.unitsMap (pow_dvd_pow p hca) u_p = primePowKerGen p c hp hc2 := by
      dsimp only [u_p]
      rw [zmodCrtUnits_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
        show ZMod.unitsMap (dvd_trans (pow_dvd_pow p hca) (dvd_mul_right (p ^ a) R_M)) u =
          ZMod.unitsMap (dvd_mul_right (p ^ c) R_M₁) (ZMod.unitsMap hdvd_MM₁ u) by
            rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp],
        hu_map, ← zmodCrtUnits_fst hcop_M₁, zmodCrtUnits_mkPrimeKerUnit]
    have hv := congrArg Units.val h1
    rw [ZMod.unitsMap_val, primePowKerGen_val] at hv
    rw [ZMod.castHom_apply, hv]; push_cast; ring
  have hu_R_proj : ZMod.unitsMap hRM₁_RM u_R = 1 := by
    dsimp only [u_R]
    rw [zmodCrtUnits_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      show ZMod.unitsMap (dvd_trans hRM₁_RM (dvd_mul_left R_M (p ^ a))) u =
        ZMod.unitsMap (dvd_mul_left R_M₁ (p ^ c)) (ZMod.unitsMap hdvd_MM₁ u) by
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp],
      hu_map, ← zmodCrtUnits_snd hcop_M₁, zmodCrtUnits_mkPrimeKerUnit]
  have hu_R_pow : u_R ^ (R_M / R_M₁) = 1 :=
    pow_div_eq_one_of_unitsMap_eq_one hRM₁0 hRM₁_RM hrad_RM u_R hu_R_proj
  have hu_p_pow : u_p ^ (p ^ (a - c)) = primePowKerGen p a hp (le_trans hc2 hca) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, one_add_mul_prime_pow_pow_prime_pow hp hc2 hca hpc hu_p_cast,
      primePowKerGen_val]
    push_cast; ring
  have hu_eq_gen : u ^ (p ^ (a - c) * (R_M / R_M₁)) =
      mkPrimeKerUnit hp (le_trans hc2 hca) hcop_M ^ (R_M / R_M₁) := by
    apply (zmodCrtUnits hcop_M).injective
    rw [map_pow, map_pow, zmodCrtUnits_mkPrimeKerUnit, Prod.pow_def, Prod.pow_def]
    apply Prod.ext
    · change u_p ^ (p ^ (a - c) * (R_M / R_M₁)) = _
      rw [pow_mul, hu_p_pow]
    · change u_R ^ (p ^ (a - c) * (R_M / R_M₁)) = _
      rw [mul_comm, pow_mul, hu_R_pow, one_pow, one_pow]
  let u' := u ^ (p ^ (a - c) * (R_M / R_M₁))
  have hu'_H : u' ∈ H_M := H_M.pow_mem huH _
  have hu'_ker : ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2M)) u' = 1 := by
    dsimp only [u']
    rw [hu_eq_gen, map_pow, mkPrimeKerUnit_mem_ker hp (le_trans hc2 hca) hcop_M hp2M, one_pow]
  have hu'1 : u' = 1 := hker_M u' hu'_H hu'_ker
  dsimp only [u'] at hu'1
  rw [hu_eq_gen, mkPrimeKerUnit_pow_eq_one_iff] at hu'1
  exact hp_not_RM (dvd_trans hu'1 (Nat.div_dvd_of_dvd hRM₁_RM))

private theorem lower_prime_exponents_layerStab {M A B A' : ℕ} [NeZero M]
    {𝒮 : SupercharacterTheory (Multiplicative (ZMod M))} (h𝒮 : IsPureLayer 𝒮)
    (hM_eq : A * B = M) (hcop_AB : A.Coprime B) (hA'_dvd : A' ∣ A)
    (hrad_A : ∀ q : ℕ, q.Prime → q ∣ A → q ∣ A')
    (hker_A : ∀ q : ℕ, q.Prime → q ∣ A → ∀ (hq2 : q ^ 2 ∣ M),
      ∀ u ∈ layerStab 𝒮 M (dvd_refl M),
        ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
          u = 1)
    (hproj : ∀ (p m : ℕ), p.Prime → p ∣ m → (hdvd : p * m ∣ M) →
      (∀ u ∈ layerStab 𝒮 (p * m) hdvd, ZMod.unitsMap (dvd_mul_left m p) u = 1 → u = 1) →
      (layerStab 𝒮 (p * m) hdvd).map (ZMod.unitsMap (dvd_mul_left m p)) =
        layerStab 𝒮 m (dvd_trans (dvd_mul_left m p) hdvd)) :
    layerStab 𝒮 (A' * B) (hM_eq ▸ Nat.mul_dvd_mul_right hA'_dvd B) =
      (layerStab 𝒮 M (dvd_refl M)).map
        (ZMod.unitsMap (hM_eq ▸ Nat.mul_dvd_mul_right hA'_dvd B)) := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hA0 : 0 < A := Nat.pos_of_mul_pos_right (hM_eq ▸ hM0)
  have hB0 : 0 < B := Nat.pos_of_mul_pos_left (hM_eq ▸ hM0)
  suffices hrec : ∀ k : ℕ, ∀ {A' : ℕ} (hA'_dvd : A' ∣ A),
      (∀ q : ℕ, q.Prime → q ∣ A → q ∣ A') → A / A' = k →
      layerStab 𝒮 (A' * B) (hM_eq ▸ Nat.mul_dvd_mul_right hA'_dvd B) =
        (layerStab 𝒮 M (dvd_refl M)).map
          (ZMod.unitsMap (hM_eq ▸ Nat.mul_dvd_mul_right hA'_dvd B)) from
    hrec (A / A') hA'_dvd hrad_A rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A' hA'_dvd hrad_A hk_eq
    have hkA' : k * A' = A := hk_eq ▸ Nat.div_mul_cancel hA'_dvd
    have hA'0 : 0 < A' := Nat.pos_of_ne_zero fun h0 ↦ hA0.ne' (zero_dvd_iff.mp (h0 ▸ hA'_dvd))
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hkA'; omega
    by_cases hk1 : k = 1
    · have hEq : A' * B = M := by rw [← hM_eq, ← hkA', hk1, one_mul]
      cases hEq
      rw [ZMod.unitsMap_self, Subgroup.map_id]
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      have hpA : p ∣ A := hkA' ▸ dvd_mul_of_dvd_left hpk A'
      have hpA' : p ∣ A' := hrad_A p hp hpA
      let A₁ := p * A'
      have hA₁_A : A₁ ∣ A := by
        obtain ⟨k', hk'⟩ := hpk
        exact ⟨k', by rw [← hkA', hk']; dsimp only [A₁]; ring⟩
      have hdiv_A₁ : A / A₁ = k / p := by
        obtain ⟨k', hk'⟩ := hpk
        have h1 : A = k' * A₁ := by rw [← hkA', hk']; dsimp only [A₁]; ring
        rw [h1, hk', Nat.mul_div_cancel _ (mul_pos hp.pos hA'0),
          Nat.mul_div_cancel_left _ hp.pos]
      have hrad_A₁ : ∀ q : ℕ, q.Prime → q ∣ A → q ∣ A₁ :=
        fun q hq hqA ↦ dvd_mul_of_dvd_right (hrad_A q hq hqA) p
      have ih_A₁ := ih (k / p) (Nat.div_lt_self hk0 hp.one_lt) hA₁_A hrad_A₁ hdiv_A₁
      have hM₁_dvd : p * (A' * B) ∣ M := by
        rw [← mul_assoc]
        exact hM_eq ▸ Nat.mul_dvd_mul_right hA₁_A B
      have hA₁B_eq : A₁ * B = p * (A' * B) := mul_assoc p A' B
      have ih_A₁' : layerStab 𝒮 (p * (A' * B)) hM₁_dvd =
          (layerStab 𝒮 M (dvd_refl M)).map (ZMod.unitsMap hM₁_dvd) := by
        have hA₁B_dvd : A₁ * B ∣ M := hM_eq ▸ Nat.mul_dvd_mul_right hA₁_A B
        have hEq_lhs : layerStab 𝒮 (A₁ * B) hA₁B_dvd =
            (layerStab 𝒮 M (dvd_refl M)).map (ZMod.unitsMap hA₁B_dvd) := ih_A₁
        clear ih ih_A₁
        revert hM₁_dvd hA₁B_dvd hEq_lhs
        generalize A₁ * B = M₁ at hA₁B_eq ⊢
        subst hA₁B_eq
        intro _ _ hEq; exact hEq
      have hstep : (layerStab 𝒮 (p * (A' * B)) hM₁_dvd).map
          (ZMod.unitsMap (dvd_mul_left (A' * B) p)) =
          layerStab 𝒮 (A' * B) (hM_eq ▸ Nat.mul_dvd_mul_right hA'_dvd B) := by
        have hp_not_B : ¬ p ∣ B :=
          hp.coprime_iff_not_dvd.mp (hcop_AB.coprime_dvd_left hpA)
        by_cases hp2_c2 : p = 2 ∧ ¬ 2 ∣ (A' / 2)
        · obtain ⟨rfl, hodd_A'⟩ := hp2_c2
          let r := (A' / 2) * B
          have hA'_2 : A' = 2 * (A' / 2) := (Nat.mul_div_cancel' hpA').symm
          have hodd_r : ¬ 2 ∣ r := fun hd ↦ by
            rcases Nat.prime_two.dvd_mul.mp hd with hd1 | hd2
            · exact hodd_A' hd1
            · exact hp_not_B hd2
          have hEq2 : A' * B = 2 * r := by dsimp only [r]; conv_lhs => rw [hA'_2, mul_assoc]
          have hEq4 : 2 * (A' * B) = 4 * r := by rw [hEq2]; ring
          exact unitsMap_layerStab_four_to_two_odd_eq h𝒮 hEq4.symm hEq2.symm hM₁_dvd
            (dvd_mul_left (A' * B) 2) (hM_eq ▸ Nat.mul_dvd_mul_right hA'_dvd B) hodd_r
        · refine hproj p (A' * B) hp (dvd_mul_of_dvd_left hpA' B) hM₁_dvd ?_
          obtain ⟨c', R₁, _, hR₁0, hpR₁, hA'_fac⟩ := exists_prime_pow_mul_pure hA'0 hp hpA'
          obtain ⟨a, R_A, _, _, hpRA, hA_fac⟩ := exists_prime_pow_mul_pure hA0 hp hpA
          let c := c' + 1
          have hc2 : 2 ≤ c := by omega
          have hpc : 3 ≤ p ∨ 3 ≤ c := by
            by_cases hp2 : p = 2
            · subst hp2
              obtain ⟨m₀, hm₀⟩ : 2 ∣ A' / 2 := by tauto
              have h4 : 4 ∣ A' := ⟨m₀, by
                have h1 : A' = 2 * (A' / 2) := (Nat.mul_div_cancel' hpA').symm
                rw [h1, hm₀]; ring⟩
              have h4_c' : 4 ∣ 2 ^ c' :=
                ((Nat.prime_two.coprime_iff_not_dvd.mpr hpR₁).pow_left 2).dvd_of_dvd_mul_right
                  (hA'_fac ▸ h4)
              have hc'2 : 2 ≤ c' := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h4_c'
              exact Or.inr (by omega)
            · exact Or.inl (by have := hp.two_le; omega)
          have hA₁_fac : A₁ = p ^ c * R₁ := by
            dsimp only [A₁, c]; rw [hA'_fac, pow_succ', mul_assoc]
          have hca : c ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
            (((hp.coprime_iff_not_dvd.mpr hpRA).pow_left c).dvd_of_dvd_mul_right
              (hA_fac ▸ dvd_trans (hA₁_fac ▸ dvd_mul_right (p ^ c) R₁) hA₁_A))
          have hR₁_RA : R₁ ∣ R_A :=
            (((hp.coprime_iff_not_dvd.mpr hpR₁).pow_left a).symm).dvd_of_dvd_mul_left
              (hA_fac ▸ dvd_trans (hA'_fac ▸ dvd_mul_left R₁ (p ^ c')) hA'_dvd)
          let R_M := R_A * B
          let R_M₁ := R₁ * B
          have hRM₁0 : 0 < R_M₁ := mul_pos hR₁0 hB0
          have hRM₁_RM : R_M₁ ∣ R_M := Nat.mul_dvd_mul_right hR₁_RA B
          have hrad_RM : ∀ q : ℕ, q.Prime → q ∣ R_M → q ∣ R_M₁ := fun q hq hqRM ↦ by
            rcases hq.dvd_mul.mp hqRM with hqRA | hqB
            · have hqA' : q ∣ p ^ c' * R₁ :=
                hA'_fac ▸ hrad_A q hq (hA_fac ▸ dvd_mul_of_dvd_right hqRA (p ^ a))
              rcases hq.dvd_mul.mp hqA' with hqp | hqR₁
              · exact absurd (((Nat.prime_dvd_prime_iff_eq hq hp).mp
                  (hq.dvd_of_dvd_pow hqp)) ▸ hqRA) hpRA
              · exact dvd_mul_of_dvd_left hqR₁ B
            · exact dvd_mul_of_dvd_right hqB R₁
          have hp_not_RM : ¬ p ∣ R_M := fun hd ↦
            (hp.dvd_mul.mp hd).elim hpRA hp_not_B
          have hp2M : p ^ 2 ∣ M :=
            hM_eq ▸ hA_fac ▸ dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) R_A) B
          have hp2M₁ : p ^ 2 ∣ p * (A' * B) := by
            rw [← mul_assoc]
            change p ^ 2 ∣ A₁ * B
            rw [hA₁_fac]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p hc2) R₁) B
          have hM₁_split : p ^ c * R_M₁ = p * (A' * B) := by
            dsimp only [R_M₁]; rw [← mul_assoc (p ^ c), ← hA₁_fac, mul_assoc]
          have hM_split : p ^ a * R_M = M := by
            dsimp only [R_M]; rw [← mul_assoc (p ^ a), ← hA_fac, hM_eq]
          have _ : NeZero (p * (A' * B)) := ⟨(mul_pos hp.pos (mul_pos hA'0 hB0)).ne'⟩
          rcases unitsMap_ker_inf_eq_bot_or_le hp hp2M₁ (layerStab 𝒮 (p * (A' * B)) hM₁_dvd)
            with hinf | hker_le
          · intro u₁ hu₁ hu₁_1
            refine hinf u₁ hu₁ ?_
            have hd_eq : (p * (A' * B)) / p = A' * B := Nat.mul_div_cancel_left _ hp.pos
            have _ : NeZero ((p * (A' * B)) / p) := ⟨by rw [hd_eq]; positivity⟩
            apply Units.ext
            rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
            have hv := congrArg Units.val hu₁_1
            rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
            have hm : (u₁ : ZMod (p * (A' * B))).val ≡ 1 [MOD (p * (A' * B)) / p] := by
              rw [hd_eq]
              exact (ZMod.natCast_eq_natCast_iff _ 1 (A' * B)).mp
                (by simpa only [Nat.cast_one] using hv)
            simpa only [Nat.cast_one] using
              (ZMod.natCast_eq_natCast_iff _ 1 ((p * (A' * B)) / p)).mpr hm
          · exfalso
            rw [ih_A₁'] at hker_le
            exact not_ker_le_map_of_rad_free hp hc2 hca hpc hRM₁0 hRM₁_RM hp_not_RM hrad_RM
              hM_split hM₁_split hM₁_dvd hp2M hp2M₁ (layerStab 𝒮 M (dvd_refl M))
              (hker_A p hp hpA hp2M) hker_le
      rw [← hstep, ih_A₁', Subgroup.map_map, ZMod.unitsMap_comp]

/-- Conditional automorphism-orbit deduction from non-periodic prime-square projections when
`radSubgroup (B_M(𝒮)) = ⊥`. -/
theorem pureLayer_autOrbit_of_prime_mul {M : ℕ} [NeZero M]
    {𝒮 : SupercharacterTheory (Multiplicative (ZMod M))} (h𝒮 : IsPureLayer 𝒮)
    (hproj : ∀ (p m : ℕ), p.Prime → p ∣ m → (hdvd : p * m ∣ M) →
      (∀ u ∈ layerStab 𝒮 (p * m) hdvd, ZMod.unitsMap (dvd_mul_left m p) u = 1 → u = 1) →
      (layerStab 𝒮 (p * m) hdvd).map (ZMod.unitsMap (dvd_mul_left m p)) =
        layerStab 𝒮 m (dvd_trans (dvd_mul_left m p) hdvd))
    (hrad : radSubgroup (zmodSuperclassOf 𝒮 (zmodLayerGen M M)) = ⊥) :
    𝒮 = autOrbitTheory (layerStab 𝒮 M (dvd_refl M)) := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hker_M := (radSubgroup_eq_bot_iff_ker_inf_bot h𝒮).mp hrad
  refine eq_of_isPureLayer_of_layerStab_eq h𝒮 (isPureLayer_autOrbitTheory _) fun d hd ↦ ?_
  rw [layerStab_autOrbitTheory hd]
  obtain ⟨ds, hd_ds, hds_M, hcop_ds, hall_ds⟩ := exists_rad_cover_divisor hM0 hd
  have hlow := lower_prime_exponents_layerStab h𝒮 (mul_one M) (Nat.coprime_one_right M) hds_M
    hall_ds (fun q hq _ hq2 ↦ hker_M q hq hq2) hproj
  have hds1 : ds * 1 = ds := mul_one ds
  have hlow' : layerStab 𝒮 ds hds_M = (layerStab 𝒮 M (dvd_refl M)).map (ZMod.unitsMap hds_M) := by
    have hds1_M : ds * 1 ∣ M := hds1.symm ▸ hds_M
    have hEq_lhs : layerStab 𝒮 (ds * 1) hds1_M =
        (layerStab 𝒮 M (dvd_refl M)).map (ZMod.unitsMap hds1_M) := hlow
    clear hlow
    revert hds_M hds1_M hEq_lhs
    generalize ds * 1 = ds₀ at hds1 ⊢
    subst hds1
    intro _ _ hEq; exact hEq
  have hmul_ds : (ds / d) * d = ds := Nat.div_mul_cancel hd_ds
  have hcop_proj : (layerStab 𝒮 ds hds_M).map (ZMod.unitsMap hd_ds) = layerStab 𝒮 d hd :=
    unitsMap_layerStab_coprime_eq h𝒮 hmul_ds hds_M hd_ds hd hcop_ds
  rw [← hcop_proj, hlow', Subgroup.map_map, ZMod.unitsMap_comp]

/-- If `zmodSubgroup m q ≤ radSubgroup K` for every superclass `K` of `ℬ` outside
`zmodSubgroup m (m / q)` (`q ^ 2 ∣ m`), then `ℬ` is a nontrivial `Δ`-product and
`zmodSubgroup m q ≤ radSubgroup (B_m(dualTheory ℬ))`. -/
theorem le_radSubgroup_dualTheory_of_delta_pair {m q : ℕ} [NeZero m]
    (hq : q.Prime) (hq2 : q ^ 2 ∣ m)
    {ℬ : SupercharacterTheory (Multiplicative (ZMod m))} (hℬ : IsPureLayer ℬ)
    (hdelta : ∀ K ∈ ℬ.superclasses,
      ¬ K ⊆ (zmodSubgroup m (m / q) : Set (Multiplicative (ZMod m))) →
        zmodSubgroup m q ≤ radSubgroup K) :
    ℬ.IsNontrivialDeltaProduct ∧
      zmodSubgroup m q ≤ radSubgroup (zmodSuperclassOf (dualTheory ℬ) (zmodLayerGen m m)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : q ∣ m := dvd_trans (dvd_pow_self q (by decide)) hq2
  have hq_mq : q ∣ m / q := by
    obtain ⟨k, hk⟩ := hq2
    have h1 : (m / q) * q = (q * k) * q := (Nat.div_mul_cancel hqm).trans (by rw [hk]; ring)
    exact ⟨k, Nat.eq_of_mul_eq_mul_right hq.pos h1⟩
  have hPq_le : zmodSubgroup m q ≤ zmodSubgroup m (m / q) := fun x hx ↦ by
    rw [mem_zmodSubgroup_iff] at hx ⊢
    conv_lhs => rw [← Nat.mul_div_cancel' hq_mq]
    rw [pow_mul, hx, one_pow]
  have hPq_ne : zmodSubgroup m q ≠ ⊥ := fun hb ↦ by
    have hc := congrArg (fun H : Subgroup _ ↦ Nat.card H) hb
    rw [card_zmodSubgroup hqm, Subgroup.card_bot] at hc
    exact hq.ne_one hc
  have hMq_ne : zmodSubgroup m (m / q) ≠ ⊤ := fun ht ↦ by
    have hc := congrArg (fun H : Subgroup _ ↦ Nat.card H) ht
    have hCn : Nat.card (Multiplicative (ZMod m)) = m := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    rw [card_zmodSubgroup (Nat.div_dvd_of_dvd hqm), Subgroup.card_top, hCn] at hc
    exact (Nat.div_lt_self hm0 hq.one_lt).ne hc
  refine ⟨isNontrivialDeltaProduct_of_forall_le_radSubgroup (isPureLayer_iff.mp hℬ _)
    hMq_ne hPq_le hPq_ne hdelta, fun h hh ↦ ?_⟩
  rw [mem_radSubgroup_iff]
  intro y hyB
  have hBm_sub : zmodSuperclassOf (dualTheory ℬ) (zmodLayerGen m m) ⊆ zmodOrderLayer m m := by
    have hord := mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer (dvd_refl m))
    have hsub := hℬ.dual.subset_orderLayer_of_mem (zmodSuperclassOf_mem _ (zmodLayerGen m m))
      (self_mem_zmodSuperclassOf _ (zmodLayerGen m m))
    rwa [hord] at hsub
  have hy_ord : y ∈ zmodOrderLayer m m := hBm_sub hyB
  have hyh_ord : y * h ∈ zmodOrderLayer m m :=
    mul_mem_orderLayer_of_prime_sq_dvd (dvd_refl m) hq hq2 hy_ord hh
  have hnot_Mq : ∀ z ∈ zmodOrderLayer m m, z ∉ zmodSubgroup m (m / q) := fun z hz hsub ↦ by
    have hord := mem_zmodOrderLayer_iff.mp hz
    have hdvd : orderOf z ∣ m / q :=
      orderOf_dvd_iff_pow_eq_one.mpr ((mem_zmodSubgroup_iff m (m / q) z).mp hsub)
    rw [hord] at hdvd
    exact not_le_of_gt (Nat.div_lt_self hm0 hq.one_lt)
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm0 hqm) hq.pos) hdvd)
  have hAnn_Mq : zmodAnnihilator (zmodSubgroup m (m / q)) = zmodSubgroup m q := by
    rw [zmodAnnihilator_zmodSubgroup (Nat.div_dvd_of_dvd hqm)]
    have hdiv2 : m / (m / q) = q :=
      Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hm0 hqm) hq.pos)
        ((Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hqm)).trans (Nat.div_mul_cancel hqm).symm)
    rw [hdiv2]
  have hAnn_Pq : zmodAnnihilator (zmodSubgroup m q) = zmodSubgroup m (m / q) :=
    zmodAnnihilator_zmodSubgroup hqm
  have hsame : ∃ L ∈ (dualTheory ℬ).superclasses,
      Multiplicative.ofAdd (Multiplicative.toAdd y) ∈ L ∧
      Multiplicative.ofAdd (Multiplicative.toAdd (y * h)) ∈ L := by
    rw [same_dualTheory_superclass_iff]
    intro K hK
    classical
    let _ : Fintype K := Fintype.ofFinite K
    let hζ := isPrimitiveRoot_zmodPrimRoot m
    by_cases hK_sub : K ⊆ (zmodSubgroup m (m / q) : Set (Multiplicative (ZMod m)))
    · rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum, toAdd_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have h0 : Multiplicative.toAdd h * Multiplicative.toAdd x = 0 :=
        mem_zmodAnnihilator_iff.mp (hAnn_Mq.symm ▸ hh) x (hK_sub (Set.mem_toFinset.mp hx))
      rw [add_mul, h0, add_zero]
    · have hrad_K := hdelta K hK hK_sub
      have hvanish : ∀ z : Multiplicative (ZMod m), z ∉ zmodSubgroup m (m / q) →
          zmodFourierAlgEquiv hζ (setSum ℂ K) (Multiplicative.toAdd z) = 0 := fun z hz ↦ by
        have hz_not_ann : z ∉ zmodAnnihilator (zmodSubgroup m q) := hAnn_Pq ▸ hz
        rw [mem_zmodAnnihilator_iff] at hz_not_ann
        push Not at hz_not_ann
        obtain ⟨u_q, hu_q, huz_ne⟩ := hz_not_ann
        rw [zmodFourierAlgEquiv_setSum]
        set S := ∑ x ∈ K.toFinset, zmodPrimRoot m ^ (Multiplicative.toAdd z *
          Multiplicative.toAdd x).val
        have hshift : S = zmodPrimRoot m ^ (Multiplicative.toAdd z *
            Multiplicative.toAdd u_q).val * S := by
          dsimp only [S]
          rw [Finset.mul_sum]
          refine (Finset.sum_bij (fun x _ ↦ x * u_q)
            (fun x hx ↦ Set.mem_toFinset.mpr
              (mem_radSubgroup_iff.mp (hrad_K hu_q) x (Set.mem_toFinset.mp hx)))
            (fun _ _ _ _ hmul ↦ mul_right_cancel hmul)
            (fun x hx ↦ ⟨x * u_q⁻¹, Set.mem_toFinset.mpr
              (mem_radSubgroup_iff.mp (hrad_K ((zmodSubgroup m q).inv_mem hu_q)) x
                (Set.mem_toFinset.mp hx)), inv_mul_cancel_right x u_q⟩)
            fun x _ ↦ ?_).symm
          have hmod : ∀ k : ℕ, zmodPrimRoot m ^ (k % m) = zmodPrimRoot m ^ k := fun k ↦ by
            conv_rhs =>
              rw [← Nat.mod_add_div k m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
          rw [toAdd_mul, mul_add, add_comm (Multiplicative.toAdd z * Multiplicative.toAdd x),
            ← pow_add, ← hmod ((Multiplicative.toAdd z * Multiplicative.toAdd u_q).val +
              (Multiplicative.toAdd z * Multiplicative.toAdd x).val),
            ← ZMod.val_add]
        have hζ_ne : zmodPrimRoot m ^ (Multiplicative.toAdd z *
            Multiplicative.toAdd u_q).val ≠ 1 := fun h1 ↦ by
          have hval0 := Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ h1) (ZMod.val_lt _)
          exact huz_ne (ZMod.val_injective m (by simp [hval0]))
        have hsub : (zmodPrimRoot m ^ (Multiplicative.toAdd z *
            Multiplicative.toAdd u_q).val - 1) * S = 0 := by
          rw [sub_mul, one_mul, ← hshift, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ_ne)
      rw [hvanish y (hnot_Mq y hy_ord), hvanish (y * h) (hnot_Mq (y * h) hyh_ord)]
  obtain ⟨L, hL, hyL, hyhL⟩ := hsame
  rw [ofAdd_toAdd] at hyL hyhL
  exact Setoid.eq_of_mem_eqv_class (dualTheory ℬ).isPartition_superclasses.2 hL hyL
    (zmodSuperclassOf_mem _ _) hyB ▸ hyhL

theorem ker_le_pullback_coprime_lt {d M₂ p a Rd_gt Rd_lt : ℕ} [NeZero d]
    (hp : p.Prime) (ha2 : 2 ≤ a) (hRdgt0 : 0 < Rd_gt) (hRdlt0 : 0 < Rd_lt)
    (hp_not_Rdgt : ¬ p ∣ Rd_gt) (hcop_d : Rd_lt.Coprime M₂)
    (hlt_Rdlt : ∀ q : ℕ, q.Prime → q ∣ Rd_lt → q < p)
    (hM₂_eq : p ^ a * Rd_gt = M₂) (hd_eq : Rd_lt * M₂ = d) (hd_M₂ : M₂ ∣ d) (hp2d : p ^ 2 ∣ d)
    (H_d : Subgroup (ZMod d)ˣ) (H_M₂ : Subgroup (ZMod M₂)ˣ)
    (hmap_eq : H_d.map (ZMod.unitsMap hd_M₂) = H_M₂)
    (hg_in : mkPrimeKerUnit hp ha2 ((hp.coprime_iff_not_dvd.mpr hp_not_Rdgt).pow_left a) ∈
      (hM₂_eq ▸ H_M₂ : Subgroup (ZMod (p ^ a * Rd_gt))ˣ)) :
    (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2d))).ker ≤
      H_d := by
  subst hM₂_eq; subst hd_eq
  have _ : NeZero Rd_gt := ⟨hRdgt0.ne'⟩
  have _ : NeZero Rd_lt := ⟨hRdlt0.ne'⟩
  have _ : NeZero (p ^ a * Rd_gt) := ⟨(mul_pos (pow_pos hp.pos a) hRdgt0).ne'⟩
  let hcop_pa : (p ^ a).Coprime Rd_gt := (hp.coprime_iff_not_dvd.mpr hp_not_Rdgt).pow_left a
  let g₂ := mkPrimeKerUnit hp ha2 hcop_pa
  have hg₂_mem : g₂ ∈ H_d.map (ZMod.unitsMap hd_M₂) := hmap_eq.symm ▸ hg_in
  obtain ⟨u, huH, hu_map⟩ := hg₂_mem
  let N_lt := Fintype.card (ZMod Rd_lt)ˣ
  have hp_not_Nlt : ¬ p ∣ N_lt := by
    dsimp only [N_lt]
    rw [ZMod.card_units_eq_totient]
    exact not_dvd_totient_of_primes_lt_pure hRdlt0 hp hlt_Rdlt
  let u' := u ^ N_lt
  have hu'_H : u' ∈ H_d := H_d.pow_mem huH N_lt
  have hu'_crt : zmodCrtUnits hcop_d u' = (1, g₂ ^ N_lt) := by
    dsimp only [u']
    rw [map_pow]
    apply Prod.ext
    · change (zmodCrtUnits hcop_d u).1 ^ N_lt = 1
      exact pow_card_eq_one
    · change (zmodCrtUnits hcop_d u).2 ^ N_lt = g₂ ^ N_lt
      rw [zmodCrtUnits_snd, hu_map]
  have hu'_ne1 : u' ≠ 1 := fun h1 ↦ by
    have hc := congrArg (fun x ↦ (zmodCrtUnits hcop_d x).2) h1
    rw [hu'_crt, map_one, Prod.snd_one, mkPrimeKerUnit_pow_eq_one_iff] at hc
    exact hp_not_Nlt hc
  have hu'_ker : ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2d)) u' = 1 := by
    have hp_M₂ : p ∣ p ^ a * Rd_gt := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) Rd_gt
    have hp2_M₂ : p ^ 2 ∣ p ^ a * Rd_gt := dvd_mul_of_dvd_left (pow_dvd_pow p ha2) Rd_gt
    have hdiv_d : Rd_lt * (p ^ a * Rd_gt) / p = Rd_lt * (p ^ a * Rd_gt / p) :=
      Nat.mul_div_assoc Rd_lt hp_M₂
    have _ : NeZero (p ^ a * Rd_gt / p) :=
      ⟨(Nat.div_pos (Nat.le_of_dvd (mul_pos (pow_pos hp.pos a) hRdgt0) hp_M₂) hp.pos).ne'⟩
    have hcop_div : Rd_lt.Coprime (p ^ a * Rd_gt / p) :=
      hcop_d.coprime_dvd_right (Nat.div_dvd_of_dvd hp_M₂)
    have hprod1 : ZMod.unitsMap (Nat.mul_dvd_mul (dvd_refl Rd_lt) (Nat.div_dvd_of_dvd hp_M₂)) u' =
        1 := by
      rw [unitsMap_mul_eq_one_iff (dvd_refl Rd_lt) (Nat.div_dvd_of_dvd hp_M₂) hcop_div]
      refine ⟨?_, ?_⟩
      · rw [← zmodCrtUnits_fst hcop_d, hu'_crt]
      · rw [show ZMod.unitsMap
            (dvd_trans (Nat.div_dvd_of_dvd hp_M₂) (dvd_mul_left (p ^ a * Rd_gt) Rd_lt)) u' =
          ZMod.unitsMap (Nat.div_dvd_of_dvd hp_M₂) ((zmodCrtUnits hcop_d u').2) by
            rw [zmodCrtUnits_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp],
          hu'_crt, map_pow, mkPrimeKerUnit_mem_ker hp ha2 hcop_pa hp2_M₂, one_pow]
    have _ : NeZero (Rd_lt * (p ^ a * Rd_gt) / p) :=
      ⟨by rw [hdiv_d]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    apply Units.ext
    rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
    have hv := congrArg Units.val hprod1
    rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
    have hm : (u' : ZMod (Rd_lt * (p ^ a * Rd_gt))).val ≡
        1 [MOD Rd_lt * (p ^ a * Rd_gt) / p] := by
      rw [hdiv_d]
      exact (ZMod.natCast_eq_natCast_iff _ 1 (Rd_lt * (p ^ a * Rd_gt / p))).mp
        (by simpa only [Nat.cast_one] using hv)
    simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ 1 (Rd_lt * (p ^ a * Rd_gt) / p)).mpr hm
  rcases unitsMap_ker_inf_eq_bot_or_le hp hp2d H_d with hinf | hle
  · exact False.elim (hu'_ne1 (hinf u' hu'_H hu'_ker))
  · exact hle

theorem mkPrimeKerUnit_mem_map_of_ker_le {M M₂ p a R Rd_gt : ℕ} [NeZero M] [NeZero M₂]
    (hp : p.Prime) (ha2 : 2 ≤ a) (hR0 : 0 < R) (hpR : ¬ p ∣ R) (hRdgt_R : Rd_gt ∣ R)
    (hM_eq : p ^ a * R = M) (hM₂_eq : p ^ a * Rd_gt = M₂) (hM₂_M : M₂ ∣ M) (hp2M : p ^ 2 ∣ M)
    (H_M : Subgroup (ZMod M)ˣ)
    (hker_le : (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2M))).ker ≤ H_M) :
    mkPrimeKerUnit hp ha2
      ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpR (dvd_trans hd hRdgt_R)).pow_left a) ∈
      (hM₂_eq ▸ H_M.map (ZMod.unitsMap hM₂_M) : Subgroup (ZMod (p ^ a * Rd_gt))ˣ) := by
  subst hM_eq; subst hM₂_eq
  have _ : NeZero R := ⟨hR0.ne'⟩
  have hcop_M : (p ^ a).Coprime R := (hp.coprime_iff_not_dvd.mpr hpR).pow_left a
  have hcop_M₂ : (p ^ a).Coprime Rd_gt :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hpR (dvd_trans hd hRdgt_R)).pow_left a
  refine ⟨mkPrimeKerUnit hp ha2 hcop_M, hker_le (mkPrimeKerUnit_mem_ker hp ha2 hcop_M hp2M), ?_⟩
  exact mkPrimeKerUnit_unitsMap hp ha2 hcop_M hcop_M₂ hRdgt_R

/-- Conditional `Δ`-product pair deduction from non-periodic prime-square projections when
`radSubgroup (B_M(𝒮)) ≠ ⊥`. -/
theorem pureLayer_delta_pair_of_prime_mul {M : ℕ} [NeZero M]
    {𝒮 : SupercharacterTheory (Multiplicative (ZMod M))} (h𝒮 : IsPureLayer 𝒮)
    (hproj : ∀ (p m : ℕ), p.Prime → p ∣ m → (hdvd : p * m ∣ M) →
      (∀ u ∈ layerStab 𝒮 (p * m) hdvd, ZMod.unitsMap (dvd_mul_left m p) u = 1 → u = 1) →
      (layerStab 𝒮 (p * m) hdvd).map (ZMod.unitsMap (dvd_mul_left m p)) =
        layerStab 𝒮 m (dvd_trans (dvd_mul_left m p) hdvd))
    (hrad_ne : radSubgroup (zmodSuperclassOf 𝒮 (zmodLayerGen M M)) ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ M ∧
      p ∣ Nat.card (radSubgroup (zmodSuperclassOf 𝒮 (zmodLayerGen M M))) ∧
      (∀ K ∈ 𝒮.superclasses,
        ¬ K ⊆ (zmodSubgroup M (M / p) : Set (Multiplicative (ZMod M))) →
          zmodSubgroup M p ≤ radSubgroup K) := by
  classical
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let R_sub := radSubgroup (zmodSuperclassOf 𝒮 (zmodLayerGen M M))
  have hcard_gt1 : 1 < Nat.card R_sub := by
    have hpos : 0 < Nat.card R_sub := Nat.card_pos
    have hne1 : Nat.card R_sub ≠ 1 := fun h1 ↦ hrad_ne (Subgroup.card_eq_one.mp h1)
    omega
  obtain ⟨p₀, hp₀, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hcard_gt1.ne'
  have hpf_ne : (Nat.card R_sub).primeFactors.Nonempty :=
    ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_dvd, by omega⟩⟩
  set p := (Nat.card R_sub).primeFactors.max' hpf_ne with hp_def
  have hp_mem : p ∈ (Nat.card R_sub).primeFactors := hp_def ▸ Finset.max'_mem _ hpf_ne
  obtain ⟨hp, hp_card, -⟩ := Nat.mem_primeFactors.mp hp_mem
  obtain ⟨hp2M, hker_p_M⟩ := (prime_dvd_card_radSubgroup_iff (dvd_refl M) hp h𝒮).mp hp_card
  have hker_gt_M : ∀ q : ℕ, q.Prime → p < q → ∀ (hq2 : q ^ 2 ∣ M),
      ∀ u ∈ layerStab 𝒮 M (dvd_refl M),
        ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
          u = 1 := fun q hq hpq hq2 ↦ by
    rcases unitsMap_ker_inf_eq_bot_or_le hq hq2 (layerStab 𝒮 M (dvd_refl M)) with hinf | hle
    · exact hinf
    · have hq_card := (prime_dvd_card_radSubgroup_iff (dvd_refl M) hq h𝒮).mpr ⟨hq2, hle⟩
      have hq_mem : q ∈ (Nat.card R_sub).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hq_card, Nat.card_pos.ne'⟩
      have hq_le : q ≤ p := by rw [hp_def]; exact Finset.le_max' _ q hq_mem
      exact False.elim (not_lt_of_ge hq_le hpq)
  refine ⟨p, hp, hp2M, hp_card, fun K hK hK_nsub ↦ ?_⟩
  obtain ⟨d, hd, hKd⟩ := isPureLayer_iff_forall_subset_orderLayer.mp h𝒮 K hK
  obtain ⟨x_K, hx_K⟩ := 𝒮.nonempty_of_mem_superclasses hK
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hM0.ne' (zero_dvd_iff.mp (h0 ▸ hd))
  have _ : NeZero d := ⟨hd0.ne'⟩
  have hnd_Mp : ¬ d ∣ M / p := fun hd_Mp ↦ hK_nsub fun x hx ↦ by
    have hord := mem_zmodOrderLayer_iff.mp (hKd hx)
    change x ∈ zmodSubgroup M (M / p)
    rw [mem_zmodSubgroup_iff]
    exact orderOf_dvd_iff_pow_eq_one.mp (hord.symm ▸ hd_Mp)
  suffices hBd : zmodSubgroup M p ≤ radSubgroup (zmodSuperclassOf 𝒮 (zmodLayerGen M d)) by
    obtain ⟨v_d, hv_eq⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer hd
      (zmodLayerGen_mem_orderLayer hd) (hKd hx_K)
    obtain ⟨u_M, rfl⟩ := ZMod.unitsMap_surjective hd v_d
    have hgen_pow : (zmodLayerGen M d) ^ d = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp
        (dvd_of_eq (mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hd)))
    have hu_x : zmodMulAutHom M u_M (zmodLayerGen M d) = x_K :=
      (zmodMulAutHom_eq_pow_unitsMap hd u_M hgen_pow).trans hv_eq
    have hK_img : zmodMulAutHom M u_M '' zmodSuperclassOf 𝒮 (zmodLayerGen M d) = K :=
      Setoid.eq_of_mem_eqv_class 𝒮.isPartition_superclasses.2
        (image_zmodMulAutHom_mem_superclasses (zmodSuperclassOf_mem 𝒮 _) u_M)
        ⟨_, self_mem_zmodSuperclassOf 𝒮 _, hu_x⟩ hK hx_K
    intro h hh
    rw [mem_radSubgroup_iff]
    intro z hz
    rw [← hK_img] at hz ⊢
    obtain ⟨w, hw, rfl⟩ := hz
    have hh' : (zmodMulAutHom M u_M).symm h ∈ zmodSubgroup M p := by
      rw [mem_zmodSubgroup_iff, ← map_pow, (mem_zmodSubgroup_iff M p h).mp hh, map_one]
    refine ⟨w * (zmodMulAutHom M u_M).symm h, mem_radSubgroup_iff.mp (hBd hh') w hw, ?_⟩
    rw [map_mul, MulEquiv.apply_symm_apply]
  have hpM : p ∣ M := dvd_trans (dvd_pow_self p (by decide)) hp2M
  obtain ⟨a, R, _, hR0, hpR, hM_pa⟩ := exists_prime_pow_mul_pure hM0 hp hpM
  have ha2 : 2 ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (((hp.coprime_iff_not_dvd.mpr hpR).pow_left 2).dvd_of_dvd_mul_right (hM_pa ▸ hp2M))
  have hpd : p ^ a ∣ d := by
    by_contra hnpd
    have hd_Mp : d ∣ p ^ (a - 1) * R := by
      by_cases hp_d : p ∣ d
      · obtain ⟨ad, Rd, _, _, hpRd, hd_fac⟩ := exists_prime_pow_mul_pure hd0 hp hp_d
        have had_a : ad ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
          (((hp.coprime_iff_not_dvd.mpr hpR).pow_left ad).dvd_of_dvd_mul_right
            (hM_pa ▸ dvd_trans (hd_fac ▸ dvd_mul_right (p ^ ad) Rd) hd))
        have had_lt : ad < a := lt_of_le_of_ne had_a fun hEq ↦
          hnpd (hEq ▸ hd_fac ▸ dvd_mul_right _ _)
        have hRd_R : Rd ∣ R :=
          (((hp.coprime_iff_not_dvd.mpr hpRd).pow_left a).symm).dvd_of_dvd_mul_left
            (hM_pa ▸ dvd_trans (hd_fac ▸ dvd_mul_left Rd (p ^ ad)) hd)
        exact hd_fac ▸ Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) hRd_R
      · exact dvd_mul_of_dvd_right
          ((((hp.coprime_iff_not_dvd.mpr hp_d).pow_left a).symm).dvd_of_dvd_mul_left (hM_pa ▸ hd)) _
    have hMp_eq : M / p = p ^ (a - 1) * R := by
      have ha_eq : a = (a - 1) + 1 := by omega
      conv_lhs => rw [hM_pa, ha_eq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact hnd_Mp (hMp_eq ▸ hd_Mp)
  let R_d := d / p ^ a
  have hd_pa : d = p ^ a * R_d := (Nat.mul_div_cancel' hpd).symm
  have hRd_R : R_d ∣ R :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp (hd_pa ▸ hM_pa ▸ hd)
  have hRd0 : 0 < R_d := Nat.pos_of_ne_zero fun h0 ↦
    hd0.ne' (by rw [h0, mul_zero] at hd_pa; exact hd_pa)
  obtain ⟨R_gt, R_lt, hRgt0, _, hR_split, _, hgt_R, hle_R⟩ :=
    exists_coprime_split (fun q ↦ p < q) R hR0
  obtain ⟨Rd_gt, Rd_lt, hRdgt0, hRdlt0, hRd_split, _, hgt_Rd, hle_Rd⟩ :=
    exists_coprime_split (fun q ↦ p < q) R_d hRd0
  have hRdgt_Rgt : Rd_gt ∣ R_gt := by
    have hd1 : Rd_gt ∣ R_gt * R_lt := hR_split ▸ dvd_trans (hRd_split ▸ dvd_mul_right _ _) hRd_R
    refine (coprime_of_disjoint_primes fun q hq h1 h2 ↦ ?_).dvd_of_dvd_mul_right hd1
    exact hle_R q hq h2 (hgt_Rd q hq h1)
  have hlt_Rdlt : ∀ q : ℕ, q.Prime → q ∣ Rd_lt → q < p := fun q hq hqd ↦ by
    have hle : q ≤ p := not_lt.mp (hle_Rd q hq hqd)
    exact lt_of_le_of_ne hle fun hEq ↦
      hpR (dvd_trans (hRd_split ▸ dvd_mul_of_dvd_right (hEq ▸ hqd) Rd_gt) hRd_R)
  obtain ⟨ds, hRdgt_ds, hds_Rgt, hcop_ds, hall_ds⟩ := exists_rad_cover_divisor hRgt0 hRdgt_Rgt
  have hM_AB : R_gt * (p ^ a * R_lt) = M := by rw [hM_pa, ← hR_split]; ring
  have hcop_AB : R_gt.Coprime (p ^ a * R_lt) := by
    refine coprime_of_disjoint_primes fun q hq h1 h2 ↦ ?_
    have hpq : p < q := hgt_R q hq h1
    rcases hq.dvd_mul.mp h2 with hqp | hqlt
    · exact hpq.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))
    · exact hle_R q hq hqlt hpq
  have hlow := lower_prime_exponents_layerStab h𝒮 hM_AB hcop_AB hds_Rgt hall_ds
    (fun q hq hqRgt hq2 ↦ hker_gt_M q hq (hgt_R q hq hqRgt) hq2) hproj
  let M₁ := ds * (p ^ a * R_lt)
  let M₂ := p ^ a * Rd_gt
  have hM₂_M₁ : ((ds / Rd_gt) * R_lt) * M₂ = M₁ := by
    dsimp only [M₁, M₂]
    have h1 : (ds / Rd_gt) * Rd_gt = ds := Nat.div_mul_cancel hRdgt_ds
    calc
      (ds / Rd_gt) * R_lt * (p ^ a * Rd_gt) = ((ds / Rd_gt) * Rd_gt) * (p ^ a * R_lt) := by ring
      _ = ds * (p ^ a * R_lt) := by rw [h1]
  have hcop_M₂ : ((ds / Rd_gt) * R_lt).Coprime M₂ := by
    refine coprime_of_disjoint_primes fun q hq h1 h2 ↦ ?_
    rcases hq.dvd_mul.mp h2 with hqp | hqRdgt
    · have hqp_eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
      rcases hq.dvd_mul.mp h1 with hd_ds | hd_Rlt
      · exact (hgt_R q hq
          (dvd_trans (dvd_trans hd_ds (Nat.div_dvd_of_dvd hRdgt_ds)) hds_Rgt)).ne hqp_eq.symm
      · exact hpR (hR_split ▸ dvd_mul_of_dvd_right (hqp_eq ▸ hd_Rlt) R_gt)
    · rcases hq.dvd_mul.mp h1 with hd_ds | hd_Rlt
      · exact hq.not_dvd_one (hcop_ds.gcd_eq_one ▸ Nat.dvd_gcd hd_ds hqRdgt)
      · exact hle_R q hq hd_Rlt (hgt_Rd q hq hqRdgt)
  have hM₁_M : M₁ ∣ M := hM_AB ▸ Nat.mul_dvd_mul_right hds_Rgt (p ^ a * R_lt)
  have hM₂_M₁_dvd : M₂ ∣ M₁ := hM₂_M₁ ▸ dvd_mul_left M₂ ((ds / Rd_gt) * R_lt)
  have hM₂_M : M₂ ∣ M := dvd_trans hM₂_M₁_dvd hM₁_M
  have hproj_M₂ : (layerStab 𝒮 M₁ hM₁_M).map (ZMod.unitsMap hM₂_M₁_dvd) = layerStab 𝒮 M₂ hM₂_M :=
    unitsMap_layerStab_coprime_eq h𝒮 hM₂_M₁ hM₁_M hM₂_M₁_dvd hM₂_M hcop_M₂
  have hHM₂_eq : layerStab 𝒮 M₂ hM₂_M =
      (layerStab 𝒮 M (dvd_refl M)).map (ZMod.unitsMap hM₂_M) := by
    rw [← hproj_M₂, hlow, Subgroup.map_map, ZMod.unitsMap_comp]
  have hp_not_Rdgt : ¬ p ∣ Rd_gt := fun hd_p ↦ (hgt_Rd p hp hd_p).ne rfl
  have _ : NeZero M₂ := ⟨(mul_pos (pow_pos hp.pos a) hRdgt0).ne'⟩
  have hg_in_M₂ : mkPrimeKerUnit hp ha2 ((hp.coprime_iff_not_dvd.mpr hp_not_Rdgt).pow_left a) ∈
      layerStab 𝒮 M₂ hM₂_M := by
    rw [hHM₂_eq]
    exact mkPrimeKerUnit_mem_map_of_ker_le hp ha2 hR0 hpR
      (dvd_trans (hRd_split ▸ dvd_mul_right Rd_gt Rd_lt) hRd_R)
      hM_pa.symm rfl hM₂_M hp2M (layerStab 𝒮 M (dvd_refl M)) hker_p_M
  have hd_M₂_eq : Rd_lt * M₂ = d := by dsimp only [M₂]; rw [← hRd_split] at hd_pa; linarith [
    show Rd_lt * (p ^ a * Rd_gt) = p ^ a * (Rd_gt * Rd_lt) by ring]
  have hcop_d_lt : Rd_lt.Coprime M₂ := by
    refine coprime_of_disjoint_primes fun q hq h1 h2 ↦ ?_
    have hqp : q < p := hlt_Rdlt q hq h1
    rcases hq.dvd_mul.mp h2 with hd_pa | hd_gt
    · exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd_pa))
    · exact (lt_trans hqp (hgt_Rd q hq hd_gt)).ne rfl
  have hM₂_d : M₂ ∣ d := hd_M₂_eq ▸ dvd_mul_left M₂ Rd_lt
  have hproj_d : (layerStab 𝒮 d hd).map (ZMod.unitsMap hM₂_d) = layerStab 𝒮 M₂ hM₂_M :=
    unitsMap_layerStab_coprime_eq h𝒮 hd_M₂_eq hd hM₂_d hM₂_M hcop_d_lt
  have hp2d : p ^ 2 ∣ d := dvd_trans (pow_dvd_pow p ha2) hpd
  exact (zmodSubgroup_prime_le_radSubgroup_iff hd hp hpM h𝒮).mpr
    ⟨hp2d, ker_le_pullback_coprime_lt hp ha2 hRdgt0 hRdlt0 hp_not_Rdgt hcop_d_lt hlt_Rdlt
      rfl hd_M₂_eq hM₂_d hp2d (layerStab 𝒮 d hd) (layerStab 𝒮 M₂ hM₂_M) hproj_d hg_in_M₂⟩

end PaperLib.RepresentationTheory.Rep.Supercharacter
