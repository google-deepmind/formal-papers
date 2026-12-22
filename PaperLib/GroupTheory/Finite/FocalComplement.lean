module

public import PaperLib.GroupTheory.Finite.PCriterion

import PaperLib.GroupTheory.Finite.Carter
import Mathlib.GroupTheory.Focal
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Frobenius's Normal $p$-Complement Theorem

This module develops the normalizer-over-centralizer quotient $N_G(H) / C_G(H)$ of a subgroup
$H \le G$, proves that $O_{p'}(L)$ centralizes every normal $p$-subgroup $H \trianglelefteq L$
(so $L / C_L(H)$ is a $p$-group whenever $L$ is $p$-nilpotent), proves extension closure of
$p$-nilpotency under $p$-group quotients, establishes **Frobenius's normal $p$-complement theorem**
(`Group.isPNilpotent_frobenius_tfae`) under standard Lean axioms, and provides `[Nontrivial]`
positive ($p = 2$) and negative ($p = 3$) separation witnesses on $\mathrm{Sym}(3)$.

## Main declarations

- `Subgroup.normalizerQuotientCentralizer`, `Subgroup.normalizerQuotientCentralizerEquivRange`,
  `Subgroup.subsingleton_normalizerQuotientCentralizer_of_normalizer_le_centralizer`,
  `Subgroup.normalizerQuotientCentralizerCongr`,
  `Subgroup.isPGroup_normalizerQuotientCentralizer_of_map_subtype`.
- `Subgroup.piCore_compl_singleton_le_centralizer_of_normal_of_isPGroup`,
  `Subgroup.isPGroup_quotient_centralizer_of_isPNilpotent`,
  `Subgroup.isPGroup_normalizerQuotientCentralizer_of_isPNilpotent_normalizer`.
- `Group.isPNilpotent_of_normal_of_isPGroup_quotient`, `Group.isPNilpotent_frobenius_tfae`,
  `Group.isPNilpotent_iff_forall_isPNilpotent_normalizer`,
  `Group.isPNilpotent_of_forall_isPNilpotent_normalizer`,
  `Group.isPNilpotent_iff_forall_isPGroup_normalizer_quotient_centralizer`,
  `Group.isPNilpotent_of_forall_isPGroup_normalizer_quotient_centralizer`,
  `Group.isPNilpotent_of_sylow_forall_isPGroup_normalizer_quotient_centralizer`.
- `Subgroup.natCard_normalizerQuotientCentralizer_alternatingGroup_fin_three`,
  `Group.frobenius_two_witness_perm_fin_three`, `Group.frobenius_three_witness_perm_fin_three`.

## References

* Jiangtao Shi, Fanjie Xu, Na Li, *On an extension of Shlyk's theorem*, arXiv:2506.02885 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise IsMulCommutative

/-! ### 1. Normalizer-over-centralizer quotients and $O_{p'}$-centralization -/

namespace Subgroup

section NormalizerQuotientCentralizer

variable {G G' : Type*} [Group G] [Group G']

/-- The normalizer-over-centralizer quotient $N_G(H) / C_G(H)$ of a subgroup $H \le G$. -/
abbrev normalizerQuotientCentralizer (H : Subgroup G) : Type _ :=
  ↥(normalizer (H : Set G)) ⧸ (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))

/-- When $N_G(H) \le C_G(H)$, the quotient $N_G(H) / C_G(H)$ is a subsingleton. -/
theorem subsingleton_normalizerQuotientCentralizer_of_normalizer_le_centralizer {H : Subgroup G}
    (hle : normalizer (H : Set G) ≤ centralizer (H : Set G)) :
    Subsingleton H.normalizerQuotientCentralizer := by
  have htop : (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hle x.property
  change Subsingleton
    (↥(normalizer (H : Set G)) ⧸ (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)))
  rw [htop]
  exact QuotientGroup.subsingleton_quotient_top

/-- Canonical isomorphism identifying $N_G(H) / C_G(H)$ with `H.normalizerMonoidHom.range`. -/
@[expose] noncomputable def normalizerQuotientCentralizerEquivRange (H : Subgroup G) :
    H.normalizerQuotientCentralizer ≃* H.normalizerMonoidHom.range :=
  (QuotientGroup.quotientMulEquivOfEq H.normalizerMonoidHom_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange H.normalizerMonoidHom)

/-- Definitional expansion of `Subgroup.normalizerQuotientCentralizerEquivRange`. -/
theorem normalizerQuotientCentralizerEquivRange_def (H : Subgroup G) :
    H.normalizerQuotientCentralizerEquivRange =
      (QuotientGroup.quotientMulEquivOfEq H.normalizerMonoidHom_ker.symm).trans
        (QuotientGroup.quotientKerEquivRange H.normalizerMonoidHom) := rfl

@[simp, grind =]
theorem coe_normalizerQuotientCentralizerEquivRange_mk (H : Subgroup G)
    (n : normalizer (H : Set G)) :
    (H.normalizerQuotientCentralizerEquivRange (QuotientGroup.mk n) : MulAut H) =
      H.normalizerMonoidHom n := rfl

/-- Any group isomorphism $e : G \simeq_* G'$ induces $N_G(H) / C_G(H) \simeq_*
N_{G'}(e(H)) / C_{G'}(e(H))$. -/
noncomputable def normalizerQuotientCentralizerCongr (H : Subgroup G) (e : G ≃* G') :
    H.normalizerQuotientCentralizer ≃* (H.map e.toMonoidHom).normalizerQuotientCentralizer := by
  let H' : Subgroup G' := H.map e.toMonoidHom
  let eN : ↥(normalizer (H : Set G)) ≃* ↥(normalizer (H' : Set G')) :=
    (e.subgroupMap _).trans (MulEquiv.subgroupCongr (map_equiv_normalizer_eq H e))
  refine QuotientGroup.congr ((centralizer (H : Set G)).subgroupOf _)
    ((centralizer (H' : Set G')).subgroupOf _) eN ?_
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; refine mem_subgroupOf.mpr (mem_centralizer_iff.mpr fun h' hh' ↦ ?_)
    obtain ⟨h, hh, rfl⟩ := mem_map.mp hh'; change e h * e (x : G) = e (x : G) * e h
    rw [← map_mul, ← map_mul, mem_centralizer_iff.mp (mem_subgroupOf.mp hx) h hh]
  · intro hy; refine ⟨eN.symm y, mem_subgroupOf.mpr (mem_centralizer_iff.mpr fun h hh ↦ ?_),
      eN.apply_symm_apply y⟩
    have hyC := mem_centralizer_iff.mp (mem_subgroupOf.mp hy) (e h) (mem_map_of_mem _ hh)
    have hval : e (eN.symm y : G) = (y : G') := congrArg Subtype.val (eN.apply_symm_apply y)
    exact e.injective (by rw [map_mul, map_mul, hval, hyC])

/-- If $N_G(H) / C_G(H)$ is a $p$-group for $H \le K \le G$, then $N_K(H) / C_K(H)$ is a $p$-group.
-/
theorem isPGroup_normalizerQuotientCentralizer_of_map_subtype {p : ℕ} {K : Subgroup G}
    {H : Subgroup K} (h : IsPGroup p (H.map K.subtype).normalizerQuotientCentralizer) :
    IsPGroup p H.normalizerQuotientCentralizer := by
  let f : ↥(normalizer (H : Set K)) →* ↥(normalizer (H.map K.subtype : Set G)) :=
    { toFun := fun n ↦ ⟨(n : K), mem_normalizer_iff.mpr fun s ↦ ⟨fun hs ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hs
        exact ⟨(n : K) * x * (n : K)⁻¹,
            (mem_normalizer_iff.mp n.property x).mp hx, rfl⟩, fun hs ↦ by
          obtain ⟨y, hy, hy_eq⟩ := mem_map.mp hs; change (y : G) = (n : G) * s * (n : G)⁻¹ at hy_eq
          let x : K := (n : K)⁻¹ * y * (n : K)
          have hx_conj : (n : K) * x * (n : K)⁻¹ = y := by simp [x, mul_assoc]
          refine ⟨x, (mem_normalizer_iff.mp n.property x).mpr (hx_conj ▸ hy), ?_⟩
          change (n : G)⁻¹ * (y : G) * (n : G) = s; rw [hy_eq]; group⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let φ : H.normalizerQuotientCentralizer →* (H.map K.subtype).normalizerQuotientCentralizer :=
    QuotientGroup.lift _ ((QuotientGroup.mk' _).comp f) fun n hn ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, mem_subgroupOf, mem_centralizer_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg Subtype.val (mem_centralizer_iff.mp (mem_subgroupOf.mp hn) x hx)
  refine h.of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp (eq_bot_iff.mpr fun q hq ↦ ?_))
  obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rw [mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_subgroupOf,
    mem_centralizer_iff]
  have hq' : (f n : G) ∈ centralizer (H.map K.subtype : Set G) := by
    rw [← mem_subgroupOf, ← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply]
    exact MonoidHom.mem_ker.mp hq
  exact fun x hx ↦ Subtype.ext (mem_centralizer_iff.mp hq' (x : G) (mem_map_of_mem K.subtype hx))

end NormalizerQuotientCentralizer

section PiCoreCentralizer

variable {p : ℕ} {L G : Type*} [Group L] [Group G]

/-- For prime $p$ and normal $p$-subgroup $H \trianglelefteq L$, $O_{p'}(L) \le C_L(H)$. -/
theorem piCore_compl_singleton_le_centralizer_of_normal_of_isPGroup (hp : p.Prime)
    {H : Subgroup L} [hH_norm : H.Normal] (hH : IsPGroup p H) :
    piCore ({p}ᶜ : Set ℕ) L ≤ centralizer (H : Set L) := by
  have : Fact p.Prime := ⟨hp⟩; rw [piCore_def, sSup_le_iff]; rintro N ⟨hN_norm, hN_pi⟩ n hn
  have hdisj : Disjoint H N := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
    (isPiGroup_singleton_iff_isPGroup.mpr hH) hN_pi
  refine mem_centralizer_iff.mpr fun h hh ↦ ?_
  have hcomm_H : ⁅h, n⁆ ∈ H :=
    (show ⁅h, n⁆ = h * (n * h⁻¹ * n⁻¹) by rw [commutatorElement_def]; group) ▸
      H.mul_mem hh (hH_norm.conj_mem h⁻¹ (H.inv_mem hh) n)
  have hcomm_N : ⁅h, n⁆ ∈ N := by
    rw [commutatorElement_def]; exact N.mul_mem (hN_norm.conj_mem n hn h) (N.inv_mem hn)
  exact commutatorElement_eq_one_iff_mul_comm.mp (disjoint_def.mp hdisj hcomm_H hcomm_N)

/-- In any $p$-nilpotent group $L$ ($p$ prime), $L / C_L(H)$ is a $p$-group for every normal
$p$-subgroup $H \trianglelefteq L$. -/
theorem isPGroup_quotient_centralizer_of_isPNilpotent (hp : p.Prime) (hL : Group.IsPNilpotent p L)
    {H : Subgroup L} [H.Normal] (hH : IsPGroup p H) : IsPGroup p (L ⧸ centralizer (H : Set L)) := by
  let O := piCore ({p}ᶜ : Set ℕ) L; let C := centralizer (H : Set L)
  have hle : O ≤ C := piCore_compl_singleton_le_centralizer_of_normal_of_isPGroup hp hH
  refine (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hL).of_surjective
    (QuotientGroup.map O C (MonoidHom.id L) (show O ≤ _ from hle)) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C q; exact ⟨QuotientGroup.mk' O x, rfl⟩

/-- For prime $p$ and any $p$-subgroup $H \le G$ with $N_G(H)$ $p$-nilpotent, $N_G(H) / C_G(H)$ is
a $p$-group. -/
theorem isPGroup_normalizerQuotientCentralizer_of_isPNilpotent_normalizer (hp : p.Prime)
    {H : Subgroup G} (hH : IsPGroup p H) (hN : Group.IsPNilpotent p ↥(normalizer (H : Set G))) :
    IsPGroup p H.normalizerQuotientCentralizer := by
  let N := normalizer (H : Set G); let H₀ : Subgroup N := H.subgroupOf N
  have hH₀_p : IsPGroup p H₀ := hH.of_equiv (subgroupOfEquivOfLe le_normalizer).symm
  have hC_eq : centralizer (H₀ : Set N) = (centralizer (H : Set G)).subgroupOf N := by
    ext n; simp only [mem_centralizer_iff, mem_subgroupOf, SetLike.mem_coe, Subtype.ext_iff,
      MulMemClass.coe_mul]
    exact ⟨fun h x hx ↦ h ⟨x, le_normalizer hx⟩ hx, fun h x hx ↦ h x.val hx⟩
  exact (isPGroup_quotient_centralizer_of_isPNilpotent hp hN hH₀_p).of_equiv
    (QuotientGroup.quotientMulEquivOfEq hC_eq)

end PiCoreCentralizer

end Subgroup

/-! ### 2. Frobenius's normal $p$-complement theorem -/

section FrobeniusHelpers

universe u

private lemma sylow_sup_eq_top_of_isPGroup_quotient {p : ℕ} [hp : Fact p.Prime]
    {L : Type*} [Group L] [Finite L] {C : Subgroup L} [C.Normal]
    (hQ : IsPGroup p (L ⧸ C)) (S : Sylow p L) : (S : Subgroup L) ⊔ C = ⊤ := by
  let M : Subgroup L := (S : Subgroup L) ⊔ C; apply Subgroup.index_eq_one.mp; by_contra hne1
  let r := M.index.minFac; have hr : r.Prime := Nat.minFac_prime hne1
  have hr_dvd_M : r ∣ M.index := Nat.minFac_dvd M.index; let q := QuotientGroup.mk' C
  have hM_idx : M.index = (M.map q).index := by
    conv_lhs => rw [← (show (M.map q).comap q = M by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left le_sup_right])]
    exact Subgroup.index_comap_of_surjective (M.map q) (QuotientGroup.mk'_surjective C)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ
  have hr_dvd_pk : r ∣ p ^ k :=
    hr_dvd_M.trans (hM_idx ▸ (Subgroup.index_dvd_card (M.map q)).trans (hk ▸ dvd_rfl))
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp.out).mp (hr.dvd_of_dvd_pow hr_dvd_pk)
  exact S.not_dvd_index ((hrp ▸ hr_dvd_M).trans (Subgroup.index_dvd_of_le le_sup_left))

private lemma exists_le_sylow_normalizer_and_conj_le {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (P : Sylow p G) (D : Subgroup G) :
    ∃ (S : Sylow p ↥(Subgroup.normalizer (D : Set G))) (a : G),
      (P : Subgroup G) ⊓ Subgroup.normalizer (D : Set G) ≤
        (S : Subgroup ↥(Subgroup.normalizer (D : Set G))).map
          (Subgroup.normalizer (D : Set G)).subtype ∧
      MulAut.conj a • ((S : Subgroup ↥(Subgroup.normalizer (D : Set G))).map
        (Subgroup.normalizer (D : Set G)).subtype) ≤ (P : Subgroup G) := by
  let ND := Subgroup.normalizer (D : Set G)
  have hsub_p : IsPGroup p ↥(((P : Subgroup G) ⊓ ND).subgroupOf ND) :=
    (P.isPGroup.to_le (inf_le_left : (P : Subgroup G) ⊓ ND ≤ P)).of_equiv
      (Subgroup.subgroupOfEquivOfLe (inf_le_right : (P : Subgroup G) ⊓ ND ≤ ND)).symm
  obtain ⟨S, hS⟩ := hsub_p.exists_le_sylow
  obtain ⟨R, hQR⟩ := (S.isPGroup.map ND.subtype).exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G R P
  exact ⟨S, a, fun x hx ↦ ⟨⟨x, hx.2⟩, hS hx, rfl⟩,
    (Subgroup.map_mono hQR).trans_eq (congrArg Sylow.toSubgroup ha)⟩

private lemma commutator_lt_self_of_isNilpotent {G : Type*} [Group G] {S : Subgroup G}
    [Group.IsNilpotent S] (hSne : S ≠ ⊥) : ⁅S, S⁆ < S := by
  have hle : ⁅S, S⁆ ≤ S := Subgroup.commutator_le.mpr fun a ha b hb ↦ by
    rw [commutatorElement_def]
    exact S.mul_mem (S.mul_mem (S.mul_mem ha hb) (S.inv_mem ha)) (S.inv_mem hb)
  refine lt_of_le_of_ne hle fun heq ↦ hSne ?_
  have hconst : ∀ k : ℕ, S.lowerCentralSeries k = S := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Subgroup.lowerCentralSeries_succ, ih, heq]
  exact (hconst (Group.nilpotencyClass S)).symm.trans
    (Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl)

/-- Extension closure of finite $p$-nilpotency under $p$-group quotients: if $K \trianglelefteq G$
is $p$-nilpotent and $G / K$ is a $p$-group ($p$ prime, $G$ finite), then $G$ is $p$-nilpotent. -/
theorem Group.isPNilpotent_of_normal_of_isPGroup_quotient {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) {K : Subgroup G} [K.Normal] (hK : Group.IsPNilpotent p K)
    (hQ : IsPGroup p (G ⧸ K)) : Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  let O₁ : Subgroup K := Subgroup.piCore ({p}ᶜ : Set ℕ) K; let N : Subgroup G := O₁.map K.subtype
  have : N.Normal := ConjAct.normal_of_characteristic_of_normal
  have hN_le : N ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
    Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) K).map K.subtype)
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hK)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQ
  have hGN_p : IsPGroup p (G ⧸ N) := IsPGroup.iff_card.mpr ⟨a + b, by
    rw [← N.index_eq_card, Subgroup.index_map_subtype, O₁.index_eq_card, K.index_eq_card,
      ha, hb, pow_add]⟩
  refine Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hGN_p.of_surjective (QuotientGroup.map N (Subgroup.piCore ({p}ᶜ : Set ℕ) G)
      (MonoidHom.id G) (show N ≤ _ from hN_le)) fun q ↦ ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q; exact ⟨QuotientGroup.mk' N g, rfl⟩

private lemma conj_smul_inf_conj_inv_le {G : Type*} [Group G] (P : Subgroup G) (u : G) :
    MulAut.conj u • (P ⊓ MulAut.conj u⁻¹ • P) ≤ P := by
  rintro _ ⟨x, ⟨_, q, hq, hqx⟩, rfl⟩
  exact (show MulAut.conj u x = q by
    rw [← hqx]; change u * (u⁻¹ * q * (u⁻¹)⁻¹) * u⁻¹ = q; group) ▸ hq

private lemma conj_inv_mul_mem_commutator_of_mem_normalizer {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (P : Sylow p G)
    (hP_NC : IsPGroup p P.toSubgroup.normalizerQuotientCentralizer)
    {u y : G} (huN : u ∈ Subgroup.normalizer (P : Set G)) (hyP : y ∈ (P : Subgroup G)) :
    y⁻¹ * (u * y * u⁻¹) ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
  let NP := Subgroup.normalizer (P : Set G)
  have hsup := sylow_sup_eq_top_of_isPGroup_quotient hP_NC (P.subtype Subgroup.le_normalizer)
  obtain ⟨z₀, hz₀, c₀, hc₀, hzc⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top (⟨u, huN⟩ : NP))
  have hz₀P : (z₀ : G) ∈ (P : Subgroup G) := by rwa [P.coe_subtype, Subgroup.mem_subgroupOf] at hz₀
  have hc₀C : (c₀ : G) ∈ Subgroup.centralizer (P : Set G) := Subgroup.mem_subgroupOf.mp hc₀
  have hu_eq : u = (z₀ : G) * (c₀ : G) := congrArg Subtype.val hzc.symm
  have hcy : (c₀ : G) * y * (c₀ : G)⁻¹ = y := by
    rw [← Subgroup.mem_centralizer_iff.mp hc₀C y hyP, mul_inv_cancel_right]
  have hconj_eq : y⁻¹ * (u * y * u⁻¹) = ⁅y⁻¹, (z₀ : G)⁆ := by
    rw [hu_eq, commutatorElement_def]
    calc y⁻¹ * ((z₀ : G) * (c₀ : G) * y * ((z₀ : G) * (c₀ : G))⁻¹)
        = y⁻¹ * ((z₀ : G) * ((c₀ : G) * y * (c₀ : G)⁻¹) * (z₀ : G)⁻¹) := by group
      _ = y⁻¹ * (z₀ : G) * (y⁻¹)⁻¹ * (z₀ : G)⁻¹ := by rw [hcy]; group
  exact hconj_eq ▸ Subgroup.commutator_mem_commutator (P.inv_mem hyP) hz₀P

private lemma focalSubgroup_le_commutator_of_forall_isPGroup_normalizerQuotientCentralizer
    {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G] (P : Sylow p G)
    (hNC : ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ → IsPGroup p H.normalizerQuotientCentralizer) :
    (P : Subgroup G).focalSubgroup ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
  have : Fact p.Prime := ⟨hp⟩; have : Group.IsNilpotent P := P.isPGroup.isNilpotent
  have hfusion : ∀ (d : ℕ) (u : G),
      Nat.card ↥(P : Subgroup G) -
        Nat.card ↥((P : Subgroup G) ⊓ MulAut.conj u⁻¹ • (P : Subgroup G)) = d →
      ∀ y ∈ (P : Subgroup G), u * y * u⁻¹ ∈ (P : Subgroup G) →
        y⁻¹ * (u * y * u⁻¹) ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd y hyP huyP; rcases eq_or_ne y 1 with rfl | hy1
      · simp
      set D : Subgroup G := (P : Subgroup G) ⊓ MulAut.conj u⁻¹ • (P : Subgroup G)
      have hyD : y ∈ D :=
        ⟨hyP, ⟨u * y * u⁻¹, huyP, by change u⁻¹ * (u * y * u⁻¹) * (u⁻¹)⁻¹ = y; group⟩⟩
      have hDne : D ≠ ⊥ := fun hbot ↦ hy1 (Subgroup.mem_bot.mp (hbot ▸ hyD))
      have hcard_le : Nat.card D ≤ Nat.card ↥(P : Subgroup G) := Subgroup.card_le_of_le inf_le_left
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have hDP : D = (P : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
        have huP_le : MulAut.conj u • (P : Subgroup G) ≤ (P : Subgroup G) :=
          (Subgroup.map_mono hDP.symm.le).trans (conj_smul_inf_conj_inv_le (P : Subgroup G) u)
        have huN : u ∈ Subgroup.normalizer (P : Set G) :=
          Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge huP_le
            (Subgroup.card_map_of_injective (MulAut.conj u).injective).ge)
        have hPne : (P : Subgroup G) ≠ ⊥ := ne_bot_of_le_ne_bot hDne inf_le_left
        exact conj_inv_mul_mem_commutator_of_mem_normalizer P (hNC P P.isPGroup hPne) huN hyP
      · have hD_lt : D < (P : Subgroup G) := lt_of_le_of_ne inf_le_left fun heq ↦ by
          have hc := congrArg (fun K : Subgroup G ↦ Nat.card K) heq; omega
        let D' : Subgroup G := MulAut.conj u • D
        have hD'_le_P : D' ≤ (P : Subgroup G) := conj_smul_inf_conj_inv_le (P : Subgroup G) u
        have hcard_D' : Nat.card D' = Nat.card D :=
          Subgroup.card_map_of_injective (MulAut.conj u).injective
        have hD'_lt : D' < (P : Subgroup G) := lt_of_le_of_ne hD'_le_P fun heq ↦ by
          have hc := congrArg (fun K : Subgroup G ↦ Nat.card K) heq; omega
        let z : G := u * y * u⁻¹; have hzD' : z ∈ D' := ⟨y, hyD, rfl⟩
        have hD'ne : D' ≠ ⊥ := fun hbot ↦ hy1 <| by
          have hz1 : z = 1 := Subgroup.mem_bot.mp (hbot ▸ hzD')
          calc y = u⁻¹ * z * u := by simp [z, mul_assoc]
            _ = 1 := by rw [hz1]; group
        let ND := Subgroup.normalizer (D : Set G); let ND' := Subgroup.normalizer (D' : Set G)
        have hNPD_gt : Nat.card D < Nat.card ↥((P : Subgroup G) ⊓ ND) :=
          Subgroup.card_lt_of_lt (Subgroup.lt_inf_normalizer_of_isNilpotent hD_lt)
        have hNPD'_gt : Nat.card D < Nat.card ↥((P : Subgroup G) ⊓ ND') :=
          hcard_D' ▸ Subgroup.card_lt_of_lt (Subgroup.lt_inf_normalizer_of_isNilpotent hD'_lt)
        obtain ⟨S₁, a, hle_Q₁, haQ₁⟩ := exists_le_sylow_normalizer_and_conj_le P D
        obtain ⟨S₂, b, hle_Q₂, hbQ₂⟩ := exists_le_sylow_normalizer_and_conj_le P D'
        let Q₁ : Subgroup G := (S₁ : Subgroup ND).map ND.subtype
        have hQ₁_gt : Nat.card D < Nat.card Q₁ := hNPD_gt.trans_le (Subgroup.card_le_of_le hle_Q₁)
        let y₁ : G := a * y * a⁻¹
        have hy₁P : y₁ ∈ (P : Subgroup G) :=
          haQ₁ ⟨y, hle_Q₁ ⟨hyP, Subgroup.le_normalizer hyD⟩, rfl⟩
        have ha_inter : (P : Subgroup G) ⊓ ND ≤
            (P : Subgroup G) ⊓ MulAut.conj a⁻¹ • (P : Subgroup G) :=
          le_inf inf_le_left fun x hx ↦ ⟨a * x * a⁻¹, haQ₁ ⟨x, hle_Q₁ hx, rfl⟩,
            by change a⁻¹ * (a * x * a⁻¹) * (a⁻¹)⁻¹ = x; group⟩
        have ha_card_gt := hNPD_gt.trans_le (Subgroup.card_le_of_le ha_inter)
        have hy₁_comm : y⁻¹ * y₁ ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ :=
          ih _ (by omega) a rfl y hyP hy₁P
        let y₂ : G := b * z * b⁻¹
        have hy₂P : y₂ ∈ (P : Subgroup G) :=
          hbQ₂ ⟨z, hle_Q₂ ⟨huyP, Subgroup.le_normalizer hzD'⟩, rfl⟩
        have hb_inter : MulAut.conj b • ((P : Subgroup G) ⊓ ND') ≤
            (P : Subgroup G) ⊓ MulAut.conj (b⁻¹)⁻¹ • (P : Subgroup G) := by
          rw [inv_inv]
          exact le_inf ((Subgroup.map_mono hle_Q₂).trans hbQ₂) (Subgroup.map_mono inf_le_left)
        have hb_card_gt := (hNPD'_gt.trans_eq
          (Subgroup.card_map_of_injective (MulAut.conj b).injective).symm).trans_le
          (Subgroup.card_le_of_le hb_inter)
        have hy₂_comm : y₂⁻¹ * z ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
          have hb_conj : b⁻¹ * y₂ * (b⁻¹)⁻¹ = z := by simp [y₂, mul_assoc]
          have hstep := ih _ (by omega) b⁻¹ rfl y₂ hy₂P (hb_conj.symm ▸ huyP)
          rwa [hb_conj] at hstep
        let e_u : ND ≃* ND' := ((MulAut.conj u).subgroupMap ND).trans
          (MulEquiv.subgroupCongr (Subgroup.map_equiv_normalizer_eq D (MulAut.conj u)))
        let S₁' : Sylow p ND' := S₁.mapSurjective (f := e_u.toMonoidHom) e_u.surjective
        obtain ⟨n, hn⟩ := MulAction.exists_smul_eq ND' S₁' S₂
        have hsup' := sylow_sup_eq_top_of_isPGroup_quotient
          (hNC D' (P.isPGroup.to_le hD'_le_P) hD'ne) S₂
        obtain ⟨s₂, hs₂, c₀, hc₀, hsc⟩ :=
          Subgroup.mem_sup_of_normal_right.mp (hsup' ▸ Subgroup.mem_top n)
        have hc₀_S : c₀ • S₁' = S₂ := by
          have hs₂_inv : s₂⁻¹ • S₂ = S₂ :=
            Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (S₂.inv_mem hs₂))
          calc c₀ • S₁' = s₂⁻¹ • ((s₂ * c₀) • S₁') := by rw [← mul_smul, inv_mul_cancel_left]
            _ = S₂ := by rw [hsc, hn, hs₂_inv]
        let c : G := (c₀ : G); let w : G := b * c * u * a⁻¹
        have hcC : c ∈ Subgroup.centralizer (D' : Set G) := Subgroup.mem_subgroupOf.mp hc₀
        have hwy₁ : w * y₁ * w⁻¹ = y₂ := by
          have hcz : c * z * c⁻¹ = z := by
            rw [← Subgroup.mem_centralizer_iff.mp hcC z hzD', mul_inv_cancel_right]
          calc w * y₁ * w⁻¹ = b * (c * z * c⁻¹) * b⁻¹ := by simp [w, y₁, z, mul_assoc]
            _ = y₂ := by rw [hcz]
        have hw_inter : MulAut.conj a • Q₁ ≤
            (P : Subgroup G) ⊓ MulAut.conj w⁻¹ • (P : Subgroup G) := by
          refine le_inf haQ₁ ?_; rintro _ ⟨q, hqQ₁, rfl⟩
          obtain ⟨q₀, hq₀S₁, rfl⟩ := Subgroup.mem_map.mp hqQ₁
          have hc_mem : c₀ * e_u q₀ * c₀⁻¹ ∈ (S₂ : Subgroup ND') := by
            rw [← hc₀_S, Sylow.coe_subgroup_smul]
            exact ⟨e_u q₀, Sylow.coe_mapSurjective (f := e_u.toMonoidHom) e_u.surjective S₁ ▸
              Subgroup.mem_map_of_mem _ hq₀S₁, rfl⟩
          have hwq : w * (a * (q₀ : G) * a⁻¹) * w⁻¹ ∈ (P : Subgroup G) :=
            (show w * (a * (q₀ : G) * a⁻¹) * w⁻¹ = b * (c * (u * (q₀ : G) * u⁻¹) * c⁻¹) * b⁻¹ by
              simp [w, mul_assoc]) ▸ hbQ₂ ⟨_, ⟨_, hc_mem, rfl⟩, rfl⟩
          exact ⟨_, hwq, by
            change w⁻¹ * (w * (a * (q₀ : G) * a⁻¹) * w⁻¹) * (w⁻¹)⁻¹ = MulAut.conj a (q₀ : G)
            simp [MulAut.conj_apply, mul_assoc]⟩
        have hw_card_gt := (hQ₁_gt.trans_eq
          (Subgroup.card_map_of_injective (MulAut.conj a).injective).symm).trans_le
          (Subgroup.card_le_of_le hw_inter)
        have hw_comm : y₁⁻¹ * y₂ ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
          have hstep := ih _ (by omega) w rfl y₁ hy₁P (hwy₁.symm ▸ hy₂P); rwa [hwy₁] at hstep
        have hprod := ⁅(P : Subgroup G), (P : Subgroup G)⁆.mul_mem
          (⁅(P : Subgroup G), (P : Subgroup G)⁆.mul_mem hy₁_comm hw_comm) hy₂_comm
        have hprod_eq : (y⁻¹ * y₁) * (y₁⁻¹ * y₂) * (y₂⁻¹ * z) = y⁻¹ * (u * y * u⁻¹) := by
          change (y⁻¹ * y₁) * (y₁⁻¹ * y₂) * (y₂⁻¹ * (u * y * u⁻¹)) = y⁻¹ * (u * y * u⁻¹); group
        rwa [hprod_eq] at hprod
  rw [Subgroup.focalSubgroup_def, Subgroup.closure_le]; rintro g ⟨hgP, x, hxP, u, rfl⟩
  have hux : u * x⁻¹ * u⁻¹ ∈ (P : Subgroup G) :=
    (show u * x⁻¹ * u⁻¹ = x⁻¹ * ⁅x, u⁆ by rw [commutatorElement_def]; group) ▸
      P.mul_mem (P.inv_mem hxP) hgP
  have hcomm := hfusion _ u rfl x⁻¹ (P.inv_mem hxP) hux
  rwa [show (x⁻¹)⁻¹ * (u * x⁻¹ * u⁻¹) = ⁅x, u⁆ by rw [commutatorElement_def]; group] at hcomm

private theorem frobenius_inductive_step {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      (∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ → IsPGroup p H.normalizerQuotientCentralizer) →
      Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hNC; obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    rcases eq_or_ne (P : Subgroup G) ⊥ with hP_bot | hP_ne
    · have hidx : (P : Subgroup G).index = Nat.card G := by simp [hP_bot]
      have hndvd : ¬ p ∣ Nat.card G := hidx ▸ P.not_dvd_index
      exact (isPiGroup_iff_prime_dvd_card.mpr fun q _ hqG hqp ↦
        hndvd (by rwa [Set.mem_singleton_iff.mp hqp] at hqG)).isPNilpotent
    · have : Group.IsNilpotent ↥(P : Subgroup G) := P.isPGroup.isNilpotent
      have hfoc_lt : (P : Subgroup G).focalSubgroup < (P : Subgroup G) :=
        (focalSubgroup_le_commutator_of_forall_isPGroup_normalizerQuotientCentralizer
          hp P hNC).trans_lt (commutator_lt_self_of_isNilpotent hP_ne)
      let K₁ : Subgroup G := P.transferFocal.ker
      have hinf_eq : K₁ ⊓ (P : Subgroup G) = (P : Subgroup G).focalSubgroup :=
        Subgroup.ker_transferFocal_inf_eq_focalSubgroup P
      have hK₁_lt : K₁ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, top_inf_eq] at hinf_eq; exact hfoc_lt.ne hinf_eq.symm
      have hK₁_card_lt : Nat.card K₁ < n :=
        hcard ▸ (Subgroup.card_lt_of_lt hK₁_lt).trans_eq Subgroup.card_top
      have hK₁_NC : ∀ H : Subgroup K₁, IsPGroup p H → H ≠ ⊥ →
          IsPGroup p H.normalizerQuotientCentralizer := fun H hHp hHne ↦
        Subgroup.isPGroup_normalizerQuotientCentralizer_of_map_subtype
          (hNC (H.map K₁.subtype) (hHp.map K₁.subtype) fun hbot ↦
            hHne ((Subgroup.map_eq_bot_iff_of_injective H K₁.subtype_injective).mp hbot))
      have hQ_p : IsPGroup p (G ⧸ K₁) :=
        (P.isPGroup.to_quotient P.focalSubgroupOf).of_equiv
          (Subgroup.transferFocal.quotientKerMulEquivQuotientFocalSubgroupOf P).symm
      exact Group.isPNilpotent_of_normal_of_isPGroup_quotient hp
        (ih (Nat.card K₁) hK₁_card_lt K₁ rfl hK₁_NC) hQ_p

end FrobeniusHelpers

namespace Group

section FrobeniusTheorem

variable {p : ℕ} {G : Type*} [Group G] [Finite G]

/-- **Frobenius's Normal $p$-Complement Theorem** (four-way characterization): for finite $G$ and
prime $p$, $G$ is $p$-nilpotent iff every nontrivial $p$-subgroup has $p$-nilpotent normalizer, iff
$N_G(H) / C_G(H)$ is a $p$-group for all nontrivial $p$-subgroups $H \le G$, iff $N_G(H) / C_G(H)$
is a $p$-group for all nontrivial subgroups $H \le P$ of some $P \in \mathrm{Syl}_p(G)$. -/
theorem isPNilpotent_frobenius_tfae (hp : p.Prime) :
    List.TFAE
      [IsPNilpotent p G,
       ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
         IsPNilpotent p ↥(Subgroup.normalizer (H : Set G)),
       ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
         IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
           (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))),
       ∃ P : Sylow p G, ∀ H : Subgroup G, H ≤ P → H ≠ ⊥ →
         IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
           (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))] := by
  have : Fact p.Prime := ⟨hp⟩
  tfae_have 1 → 2 := fun hG H _ _ ↦ hG.subgroup (Subgroup.normalizer (H : Set G))
  tfae_have 2 → 3 := fun h2 H hHp hHne ↦
    Subgroup.isPGroup_normalizerQuotientCentralizer_of_isPNilpotent_normalizer hp hHp
      (h2 H hHp hHne)
  tfae_have 3 → 4 := fun h3 ↦
    let ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    ⟨P₀, fun H hHP hHne ↦ h3 H (P₀.isPGroup.to_le hHP) hHne⟩
  tfae_have 4 → 3 := by
    rintro ⟨P, hP⟩ H hHp hHne
    obtain ⟨Q, hHQ⟩ := hHp.exists_le_sylow; obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
    let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom
    have hH'P : H' ≤ (P : Subgroup G) :=
      (Subgroup.map_mono hHQ).trans_eq (congrArg Sylow.toSubgroup hg)
    have hH'ne : H' ≠ ⊥ := fun hbot ↦
      hHne ((Subgroup.map_eq_bot_iff_of_injective H (MulAut.conj g).injective).mp hbot)
    exact (hP H' hH'P hH'ne).of_equiv
      (Subgroup.normalizerQuotientCentralizerCongr H (MulAut.conj g)).symm
  tfae_have 3 → 1 := fun h3 ↦ frobenius_inductive_step hp (Nat.card G) G rfl h3
  tfae_finish

/-- Finite $G$ is $p$-nilpotent ($p$ prime) iff $N_G(H)$ is $p$-nilpotent for all nontrivial
$p$-subgroups $H \le G$. -/
theorem isPNilpotent_iff_forall_isPNilpotent_normalizer (hp : p.Prime) :
    IsPNilpotent p G ↔ ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
      IsPNilpotent p ↥(Subgroup.normalizer (H : Set G)) :=
  (isPNilpotent_frobenius_tfae (G := G) hp).out 1 2

/-- If $N_G(H)$ is $p$-nilpotent for all nontrivial $p$-subgroups $H \le G$ ($p$ prime), then $G$
is $p$-nilpotent. -/
theorem isPNilpotent_of_forall_isPNilpotent_normalizer (hp : p.Prime)
    (h : ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
      IsPNilpotent p ↥(Subgroup.normalizer (H : Set G))) : IsPNilpotent p G :=
  (isPNilpotent_iff_forall_isPNilpotent_normalizer hp).mpr h

/-- **Frobenius's normalizer-centralizer criterion**: finite $G$ is $p$-nilpotent ($p$ prime) iff
$N_G(H) / C_G(H)$ is a $p$-group for all nontrivial $p$-subgroups $H \le G$. -/
theorem isPNilpotent_iff_forall_isPGroup_normalizer_quotient_centralizer (hp : p.Prime) :
    IsPNilpotent p G ↔ ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
      IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
        (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G))) :=
  (isPNilpotent_frobenius_tfae (G := G) hp).out 1 3

/-- If $N_G(H) / C_G(H)$ is a $p$-group for all nontrivial $p$-subgroups $H \le G$ ($p$ prime),
then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_forall_isPGroup_normalizer_quotient_centralizer (hp : p.Prime)
    (h : ∀ H : Subgroup G, IsPGroup p H → H ≠ ⊥ →
      IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
        (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))) :
    IsPNilpotent p G :=
  (isPNilpotent_iff_forall_isPGroup_normalizer_quotient_centralizer hp).mpr h

/-- **Frobenius's single-Sylow criterion**: if finite $G$ ($p$ prime) has $P \in \mathrm{Syl}_p(G)$
with $N_G(H) / C_G(H)$ a $p$-group for all nontrivial $H \le P$, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_sylow_forall_isPGroup_normalizer_quotient_centralizer (hp : p.Prime)
    (h : ∃ P : Sylow p G, ∀ H : Subgroup G, H ≤ P → H ≠ ⊥ →
      IsPGroup p (↥(Subgroup.normalizer (H : Set G)) ⧸
        (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))) :
    IsPNilpotent p G :=
  ((isPNilpotent_frobenius_tfae (G := G) hp).out 4 1).mp h

end FrobeniusTheorem

end Group

/-! ### 3. Domain-authentic `[Nontrivial]` separation witnesses on $\mathrm{Sym}(3)$ -/

section ConcreteWitnesses

/-- In $\mathrm{Sym}(3)$, $|N_{\mathrm{Sym}(3)}(A_3) / C_{\mathrm{Sym}(3)}(A_3)| = 2$. -/
theorem Subgroup.natCard_normalizerQuotientCentralizer_alternatingGroup_fin_three :
    Nat.card (alternatingGroup (Fin 3)).normalizerQuotientCentralizer = 2 := by
  let A := alternatingGroup (Fin 3); let N := Subgroup.normalizer (A : Set (Equiv.Perm (Fin 3)))
  let C := (Subgroup.centralizer (A : Set (Equiv.Perm (Fin 3)))).subgroupOf N
  have : IsCyclic A := isCyclic_of_prime_card TauCeti.card_alternatingGroup_fin_three
  have hCA : Subgroup.centralizer (A : Set (Equiv.Perm (Fin 3))) = A :=
    le_antisymm TauCeti.centralizer_alternatingGroup_fin_three_le fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦
        congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : A) ⟨x, hx⟩)
  have hcardN : Nat.card N = 6 := by
    change Nat.card ↥(Subgroup.normalizer (A : Set (Equiv.Perm (Fin 3)))) = 6
    rw [Subgroup.normalizer_eq_top A, Subgroup.card_top, Nat.card_perm, Nat.card_fin]; rfl
  have hcardC : Nat.card C = 3 := by
    have heq : C.map N.subtype = A := by
      change ((Subgroup.centralizer (A : Set (Equiv.Perm (Fin 3)))).subgroupOf N).map N.subtype = A
      rw [hCA, Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer]
    rw [Nat.card_congr (C.equivMapOfInjective N.subtype N.subtype_injective).toEquiv, heq,
      TauCeti.card_alternatingGroup_fin_three]
  have hm := C.card_mul_index; rw [C.index_eq_card, hcardC, hcardN] at hm
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hm

/-- **Positive Frobenius normal $p$-complement witness at $p = 2$ on $\mathrm{Sym}(3)$**. -/
theorem Group.frobenius_two_witness_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), IsPGroup 2 H → H ≠ ⊥ →
        IsPGroup 2 H.normalizerQuotientCentralizer) ∧
      Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) := by
  have hpnil2 := Group.isPClosed_three_and_isPNilpotent_two_perm_fin_three.2.2.1
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, fun hnil ↦ Group.not_isPClosed_two_perm_fin_three
    ((Group.isNilpotent_iff_forall_isPClosed.mp hnil) 2 Nat.prime_two),
    (Group.isPNilpotent_iff_forall_isPGroup_normalizer_quotient_centralizer Nat.prime_two).mp
      hpnil2, hpnil2⟩

/-- **Negative Frobenius normal $p$-complement witness at $p = 3$ on $\mathrm{Sym}(3)$**. -/
theorem Group.frobenius_three_witness_perm_fin_three :
    ∃ P : Sylow 3 (Equiv.Perm (Fin 3)), (P : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊥ ∧
      Nat.card P.toSubgroup.normalizerQuotientCentralizer = 2 ∧
      ¬ IsPGroup 3 P.toSubgroup.normalizerQuotientCentralizer ∧
      ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (Equiv.Perm (Fin 3)) :=
    (IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, TauCeti.card_alternatingGroup_fin_three]⟩ :
      IsPGroup 3 (alternatingGroup (Fin 3))).toSylow (by rw [alternatingGroup.index_eq_two]; decide)
  have hPne : (P : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊥ := fun hbot ↦ by
    have hc : Nat.card ↥(P : Subgroup (Equiv.Perm (Fin 3))) = 3 :=
      TauCeti.card_alternatingGroup_fin_three
    rw [hbot, Subgroup.card_bot] at hc; omega
  have hcardQ := Subgroup.natCard_normalizerQuotientCentralizer_alternatingGroup_fin_three
  refine ⟨P, hPne, hcardQ, fun h3 ↦ ?_, Group.not_isPNilpotent_three_perm_fin_three⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h3
  have hdvd : 2 ∣ 3 ^ k := (hcardQ.symm.trans hk) ▸ dvd_rfl
  exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
    (Nat.prime_two.dvd_of_dvd_pow hdvd)) (by decide)

end ConcreteWitnesses
