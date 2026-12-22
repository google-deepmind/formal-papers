module

public import PaperLib.GroupTheory.Centralizer.Invariant
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.Centralizer.Counting
import PaperLib.GroupTheory.Centralizer.SmallCount
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.Sylow

/-!
# Central Quotients of Orders $p q$, $p^3$, $12$, and $A_4$

Structural, centralizer-counting, and commutator-order theorems for groups whose central quotient
$G / Z(G)$ has prime-product order $p q$ ($p \le q$ primes), prime-cube order $p^3$ ($p$ prime),
order $12$, or is isomorphic to the alternating group $A_4$:

1. **Order $p q$ ($p \le q$ primes)**: if $|G / Z(G)| = p q$, then $G$ is a $(q + 2)$-centralizer
   CA-group with cyclic commutator subgroup $G'$ of order $q$.
2. **Order $p^3$ ($p$ prime)**: if $|G / Z(G)| = p^3$, then $G$ is a CA-group, and either $G$ is a
   $(p^2 + 2)$-centralizer group with $|G'| = p^2$ or $G$ is a $(p^2 + p + 2)$-centralizer group.
3. **Order $12$ and $A_4$**: if $|G / Z(G)| = 12$, then $G$ is a CA-group; if
   $G / Z(G) \cong A_4$ and $G$ is $6$-centralizer, then $|G'| = 4$.

## Main declarations

* `Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime`:
  CA-property, $(q + 2)$-centralizer count, and cyclic order-$q$ commutator subgroup when
  $|G / Z(G)| = p q$ ($p \le q$ primes).
* `Group.isCAGroup_of_natCard_quotient_center_eq_prime_cube`,
  `Group.hasCentralizerCount_of_natCard_quotient_center_eq_prime_cube`:
  CA-property and $(p^2 + 2)$ vs. $(p^2 + p + 2)$ centralizer-count dichotomy when
  $|G / Z(G)| = p^3$.
* `Group.isCAGroup_of_natCard_quotient_center_eq_twelve`,
  `Group.natCard_commutator_eq_four_of_quotient_center_alternatingGroup_four`:
  CA-property when $|G / Z(G)| = 12$ and $|G'| = 4$ for $6$-centralizer groups with
  $G / Z(G) \cong A_4$.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace Group

/-! ### Private Helpers -/

section PrivateHelpers

private lemma finite_centSet_of_finite_quotient_center {G : Type*} [Group G]
    [Finite (G ⧸ Subgroup.center G)] : (centSet G).Finite := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  let _ := Fintype.ofFinite (G ⧸ Subgroup.center G)
  let s : Finset (Subgroup G) :=
    Finset.univ.image (fun H : Subgroup (G ⧸ Subgroup.center G) ↦ H.comap π)
  refine (Finset.finite_toSet s).subset ?_
  rintro C ⟨x, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(Subgroup.centralizer {x}).map π,
    Finset.mem_univ _, Subgroup.comap_map_eq_self
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)⟩)

private lemma not_isCyclic_quotient_center_of_one_lt {G : Type*} [Group G]
    (hgt : 1 < Nat.card (G ⧸ Subgroup.center G)) :
    ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦ by
  have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
  have hsub : Subsingleton (G ⧸ Subgroup.center G) :=
    QuotientGroup.subsingleton_iff.mpr (@Subgroup.center_eq_top G _ hcomm)
  have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 := Nat.card_unique
  omega

private lemma natCard_map_quotientCenter {G : Type*} [Group G] (C : Subgroup G) :
    Nat.card ↥(C.map (QuotientGroup.mk' (Subgroup.center G))) =
      Nat.card (C ⧸ (Subgroup.center G).subgroupOf C) := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hsub := Nat.card_congr (QuotientGroup.quotientKerEquivRange (π.comp C.subtype)).toEquiv
  have hker : (π.comp C.subtype).ker = (Subgroup.center G).subgroupOf C := by
    ext ⟨c, _⟩; dsimp only [π]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.mem_subgroupOf,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hrange : (π.comp C.subtype).range = C.map π := by ext q; simp [π, Subgroup.mem_map]
  rw [hker, hrange] at hsub; exact hsub.symm

private lemma isMulCommutative_of_isCyclic_quotient_subgroupOf_center {G : Type*} [Group G]
    (C : Subgroup G) (hcyc : IsCyclic (C ⧸ (Subgroup.center G).subgroupOf C)) :
    IsMulCommutative C := by
  have hleZ : (Subgroup.center G).subgroupOf C ≤ Subgroup.center C := fun ⟨c, _⟩ hc ↦
    Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hc y)
  let q := QuotientGroup.mk' ((Subgroup.center G).subgroupOf C)
  exact q.isMulCommutative_of_isCyclic_of_ker_le_center ((QuotientGroup.ker_mk' _).le.trans hleZ)

private lemma isMulCommutative_centralizer_of_quotient_card_le {G : Type*} [Group G] {x : G}
    (hxZ : x ∉ Subgroup.center G) {b : ℕ} (hb : b ≤ 3)
    (hcard_le :
      Nat.card ↥((Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' (Subgroup.center G)))
        ≤ 2 * b)
    (hne_bot :
      (Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' (Subgroup.center G)) ≠ ⊥)
    [Finite (G ⧸ Subgroup.center G)] :
    IsMulCommutative (Subgroup.centralizer ({x} : Set G)) := by
  let C := Subgroup.centralizer ({x} : Set G)
  let x_C : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let Z_sub := (Subgroup.center G).subgroupOf C
  have hCZ_card : Nat.card (C ⧸ Z_sub) =
      Nat.card ↥(C.map (QuotientGroup.mk' (Subgroup.center G))) :=
    (natCard_map_quotientCenter C).symm
  have hx_ZC : x_C ∈ Subgroup.center C :=
    Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.property)
  have hleZ : Z_sub ≤ Subgroup.center C := fun ⟨z, _⟩ hz ↦
    Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hz y)
  let φ : C ⧸ Z_sub →* C ⧸ Subgroup.center C := QuotientGroup.map Z_sub (Subgroup.center C)
    (MonoidHom.id C) hleZ
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨c, rfl⟩
  have hx_ker : (x_C : C ⧸ Z_sub) ∈ φ.ker :=
    MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff x_C).mpr hx_ZC)
  have hx_ne1 : (x_C : C ⧸ Z_sub) ≠ 1 := fun h1 ↦ hxZ ((QuotientGroup.eq_one_iff x_C).mp h1)
  have h1lt_map : 1 < Nat.card ↥(C.map (QuotientGroup.mk' (Subgroup.center G))) :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hne_bot)
  have hfin_CZ : Finite (C ⧸ Z_sub) := Nat.finite_of_card_ne_zero (by rw [hCZ_card]; omega)
  have h1lt_ker : 1 < Nat.card ↥φ.ker :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨x_C, hx_ker⟩, 1, Subtype.coe_ne_coe.mp hx_ne1⟩
  have hmul_ker := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
    hCZ_card] at hmul_ker
  have hCC_le3 : Nat.card (C ⧸ Subgroup.center C) ≤ 3 := by nlinarith
  have hfin_CC : Finite (C ⧸ Subgroup.center C) := Finite.of_surjective φ hφ_surj
  have hCC_pos : 1 ≤ Nat.card (C ⧸ Subgroup.center C) := Nat.card_pos
  have hcyc_CC : IsCyclic (C ⧸ Subgroup.center C) := by
    interval_cases hq : Nat.card (C ⧸ Subgroup.center C)
    · have : Subsingleton (C ⧸ Subgroup.center C) := Finite.card_le_one_iff_subsingleton.mp hq.le
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card hq
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact isCyclic_of_prime_card hq
  exact isMulCommutative_of_isCyclic_quotient_center_self ↥C

private lemma natCard_commutator_eq_of_normal_quotient_cyclic {G : Type*} [Group G] [Finite G]
    {N : Subgroup (G ⧸ Subgroup.center G)} [N.Normal]
    (hN_cyc : IsCyclic ((G ⧸ Subgroup.center G) ⧸ N))
    (hK_comm : IsMulCommutative ↥(N.comap (QuotientGroup.mk' (Subgroup.center G)))) :
    Nat.card (_root_.commutator G) = Nat.card N := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  let K : Subgroup G := N.comap π
  have hK_norm : K.Normal := Subgroup.Normal.comap inferInstance π
  have hZK : Subgroup.center G ≤ K := fun z hz ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).mpr hz]
    exact one_mem N
  let φ : G →* (G ⧸ Subgroup.center G) ⧸ N := (QuotientGroup.mk' N).comp π
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective N).comp (QuotientGroup.mk'_surjective (Subgroup.center G))
  have hφ_ker : φ.ker = K := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rfl
  let eGK : G ⧸ K ≃* (G ⧸ Subgroup.center G) ⧸ N :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have hGK_cyc : IsCyclic (G ⧸ K) := isCyclic_of_injective eGK.toMonoidHom eGK.injective
  have hisaacs := Subgroup.natCard_eq_natCard_commutator_mul_inf_center K hK_comm hGK_cyc
  rw [inf_of_le_right hZK] at hisaacs
  have hK_map : K.map π = N := Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective (Subgroup.center G)) N
  have hcard_KZ : Nat.card (K ⧸ (Subgroup.center G).subgroupOf K) = Nat.card N := by
    rw [← natCard_map_quotientCenter K, hK_map]
  have hcard_K : Nat.card K = Nat.card N * Nat.card ↥(Subgroup.center G) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ((Subgroup.center G).subgroupOf K)
    rwa [hcard_KZ, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv] at hlag
  rw [hcard_K] at hisaacs
  exact Nat.mul_right_cancel Nat.card_pos hisaacs.symm

private noncomputable def semidirectProductEquivOfNormalCompl {Q : Type*} [Group Q]
    (N P : Subgroup Q) [N.Normal] (hinf : N ⊓ P = ⊥) (hsup : N ⊔ P = ⊤) :
    Q ≃* N ⋊[(MulAut.conjNormal (H := N)).comp P.subtype] P := by
  let θ : P →* MulAut N := (MulAut.conjNormal (H := N)).comp P.subtype
  let ψ : N ⋊[θ] P →* Q :=
    { toFun := fun x ↦ (x.left : Q) * (x.right : Q)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul]
        change (a.left : Q) * ((a.right : Q) * (b.left : Q) * (a.right : Q)⁻¹) *
          ((a.right : Q) * (b.right : Q)) =
          ((a.left : Q) * (a.right : Q)) * ((b.left : Q) * (b.right : Q))
        group }
  have hψ_inj : Function.Injective ψ :=
    (injective_iff_map_eq_one ψ).mpr fun ⟨n, p⟩ h1 ↦ by
      change (n : Q) * (p : Q) = 1 at h1
      have hp_eq : (p : Q) = (n : Q)⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hp_mem : (p : Q) ∈ N ⊓ P := ⟨hp_eq ▸ N.inv_mem n.property, p.property⟩
      rw [hinf, Subgroup.mem_bot] at hp_mem
      have hn1 : (n : Q) = 1 := by simpa [hp_mem] using h1
      exact SemidirectProduct.ext (Subtype.ext hn1) (Subtype.ext hp_mem)
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    have hq : q ∈ (N : Set Q) * (P : Set Q) := (Subgroup.normal_mul N P).symm ▸
      (hsup.symm ▸ Subgroup.mem_top q)
    obtain ⟨n, hn, p, hp, rfl⟩ := Set.mem_mul.mp hq
    exact ⟨⟨⟨n, hn⟩, ⟨p, hp⟩⟩, rfl⟩
  exact (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

end PrivateHelpers

/-! ### 1. Central Quotients of Order $p q$ ($p \le q$ Primes) -/

section PrimeMulPrime

/-- If `G ⧸ Subgroup.center G` has cardinality $p q$ for primes $p \le q$, then $G$ is a
$(q + 2)$-centralizer CA-group whose commutator subgroup `_root_.commutator G` is cyclic of
order $q$. -/
theorem isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
    {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hcard : Nat.card (G ⧸ Subgroup.center G) = p * q) :
    IsCAGroup G ∧ HasCentralizerCount G (q + 2) ∧
      IsCyclic (_root_.commutator G) ∧ Nat.card (_root_.commutator G) = q := by
  have hfinQ : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  have hgt1 : 1 < Nat.card (G ⧸ Subgroup.center G) := by
    rw [hcard]; nlinarith [hp.two_le, hq.two_le]
  have hncycQ : ¬ IsCyclic (G ⧸ Subgroup.center G) := not_isCyclic_quotient_center_of_one_lt hgt1
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · have hsq : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by rw [hcard, sq]
    obtain ⟨hCA, hcnt⟩ :=
      isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_sq hp hsq
    obtain ⟨H, instH, hfinH, hiso⟩ :=
      exists_finite_isIsoclinic_of_finite_centSet hcnt.finite_centSet
    obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
    have hcardQH : Nat.card (H ⧸ Subgroup.center H) = p ^ 2 := by
      rw [← Nat.card_congr eIso.quotCenterEquiv.toEquiv, hsq]
    have : Fact p.Prime := ⟨hp⟩
    have hcommQ : IsMulCommutative (H ⧸ Subgroup.center H) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hcardQH
    have hfinQH : Finite (H ⧸ Subgroup.center H) :=
      Finite.of_equiv _ eIso.quotCenterEquiv.toEquiv
    obtain ⟨g, hgp⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ Subgroup.center H) p
      (by rw [hcardQH]; exact dvd_pow_self p (by decide))
    let N : Subgroup (H ⧸ Subgroup.center H) := Subgroup.zpowers g
    have hN_norm : N.Normal := ⟨fun x hx y ↦ by rw [mul_comm' y x, mul_inv_cancel_right]; exact hx⟩
    have hN_card : Nat.card ↥N = p := (Nat.card_zpowers g).trans hgp
    have hQN_card : Nat.card ((H ⧸ Subgroup.center H) ⧸ N) = p := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [hcardQH, hN_card, sq] at hlag
      exact Nat.mul_right_cancel hp.pos hlag.symm
    have hQN_cyc : IsCyclic ((H ⧸ Subgroup.center H) ⧸ N) := isCyclic_of_prime_card hQN_card
    let K : Subgroup H := N.comap (QuotientGroup.mk' (Subgroup.center H))
    have hK_map : K.map (QuotientGroup.mk' (Subgroup.center H)) = N :=
      Subgroup.map_comap_eq_self_of_surjective
        (QuotientGroup.mk'_surjective (Subgroup.center H)) N
    have hKZ_card : Nat.card (K ⧸ (Subgroup.center H).subgroupOf K) = p := by
      rw [← natCard_map_quotientCenter K, hK_map, hN_card]
    have hK_comm : IsMulCommutative ↥K :=
      isMulCommutative_of_isCyclic_quotient_subgroupOf_center K (isCyclic_of_prime_card hKZ_card)
    have hcommH_card : Nat.card (_root_.commutator H) = p :=
      (natCard_commutator_eq_of_normal_quotient_cyclic hQN_cyc hK_comm).trans hN_card
    have hcommG_card : Nat.card (_root_.commutator G) = p :=
      (Nat.card_congr eIso.commutatorEquiv.toEquiv).trans hcommH_card
    exact ⟨hCA, hcnt, isCyclic_of_prime_card hcommG_card, hcommG_card⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    let Q := G ⧸ Subgroup.center G
    obtain ⟨Sq⟩ := (inferInstance : Nonempty (Sylow q Q))
    obtain ⟨Sp⟩ := (inferInstance : Nonempty (Sylow p Q))
    have hcard_pow : Nat.card Q = p ^ 1 * q ^ 1 := by rw [pow_one, pow_one]; exact hcard
    have hfact_q : (Nat.card Q).factorization q = 1 := by
      rw [hcard_pow, Nat.factorization_mul (pow_ne_zero 1 hp.ne_zero) (pow_ne_zero 1 hq.ne_zero),
        add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hlt.ne',
        hq.factorization_pow, Finsupp.single_eq_same, zero_add]
    have hfact_p : (Nat.card Q).factorization p = 1 := by
      rw [hcard_pow, Nat.factorization_mul (pow_ne_zero 1 hp.ne_zero) (pow_ne_zero 1 hq.ne_zero),
        add_apply, hp.factorization_pow, Finsupp.single_eq_same,
        hq.factorization_pow, Finsupp.single_eq_of_ne hlt.ne, add_zero]
    have hSq_card : Nat.card ↥(Sq : Subgroup Q) = q := by
      simpa [hfact_q] using Sq.card_eq_multiplicity
    have hSp_card : Nat.card ↥(Sp : Subgroup Q) = p := by
      simpa [hfact_p] using Sp.card_eq_multiplicity
    have hSq_idx : (Sq : Subgroup Q).index = p := by
      have hmul := (Sq : Subgroup Q).card_mul_index
      rw [hSq_card, hcard, mul_comm p q] at hmul
      exact Nat.mul_left_cancel hq.pos hmul
    have hdvd_sylow : Nat.card (Sylow q Q) ∣ p := by
      simpa [hSq_idx] using Sq.card_dvd_index
    have hmod_sylow : Nat.card (Sylow q Q) ≡ 1 [MOD q] := card_sylow_modEq_one q Q
    have hsylow_one : Nat.card (Sylow q Q) = 1 := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd_sylow with h1 | hp_eq
      · exact h1
      · exfalso
        rw [hp_eq] at hmod_sylow
        have hq_dvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod_sylow.symm
        have hq_le : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hq_dvd
        omega
    have : Subsingleton (Sylow q Q) := (Nat.card_eq_one_iff_unique.mp hsylow_one).1
    have hSq_norm : (Sq : Subgroup Q).Normal := Sq.normal_of_subsingleton
    have hinf_bot : (Sq : Subgroup Q) ⊓ (Sp : Subgroup Q) = ⊥ := by
      have hd1 : Nat.card ↥((Sq : Subgroup Q) ⊓ (Sp : Subgroup Q)) ∣ q := by
        have h := Subgroup.card_dvd_of_le (inf_le_left : (Sq : Subgroup Q) ⊓ Sp ≤ Sq)
        rwa [hSq_card] at h
      have hd2 : Nat.card ↥((Sq : Subgroup Q) ⊓ (Sp : Subgroup Q)) ∣ p := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : (Sq : Subgroup Q) ⊓ Sp ≤ Sp)
        rwa [hSp_card] at h
      have hcop : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun h ↦ by
        have hle := Nat.le_of_dvd hp.pos h; omega
      have hc1 : Nat.card ↥((Sq : Subgroup Q) ⊓ (Sp : Subgroup Q)) = 1 :=
        Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      exact Subgroup.eq_bot_of_card_eq _ hc1
    have hsup_top : (Sq : Subgroup Q) ⊔ (Sp : Subgroup Q) = ⊤ := by
      have hcoatom : IsCoatom (Sq : Subgroup Q) :=
        Subgroup.isCoatom_of_index_prime (hSq_idx ▸ hp)
      refine (hcoatom.le_iff.mp le_sup_left).resolve_right fun heq ↦ ?_
      have hle : (Sp : Subgroup Q) ≤ (Sq : Subgroup Q) := le_sup_right.trans heq.le
      have hinf_eq : (Sq : Subgroup Q) ⊓ (Sp : Subgroup Q) = (Sp : Subgroup Q) :=
        inf_of_le_right hle
      rw [hinf_bot] at hinf_eq
      have hbot_p : Nat.card ↥(⊥ : Subgroup Q) = p := by rw [hinf_eq, hSp_card]
      rw [Subgroup.card_bot] at hbot_p
      exact hp.ne_one hbot_p.symm
    have hSq_cyc : IsCyclic ↥(Sq : Subgroup Q) := isCyclic_of_prime_card hSq_card
    have hQ_noncomm : ¬ IsMulCommutative Q := fun hcomm ↦ hncycQ <| by
      obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := ↥(Sq : Subgroup Q))
      have hSp_cyc : IsCyclic ↥(Sp : Subgroup Q) := isCyclic_of_prime_card hSp_card
      obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := ↥(Sp : Subgroup Q))
      have hx_ord : orderOf (x : Q) = q := by
        rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hx, hSq_card]
      have hy_ord : orderOf (y : Q) = p := by
        rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hy, hSp_card]
      have hcop : (orderOf (x : Q)).Coprime (orderOf (y : Q)) := by
        rw [hx_ord, hy_ord]
        exact hq.coprime_iff_not_dvd.mpr fun h ↦ by
          have hle := Nat.le_of_dvd hp.pos h; omega
      have hxy_ord : orderOf ((x : Q) * (y : Q)) = q * p := by
        rw [(Commute.all (x : Q) (y : Q)).orderOf_mul_eq_mul_orderOf_of_coprime hcop,
          hx_ord, hy_ord]
      have htop_zpow : Subgroup.zpowers ((x : Q) * (y : Q)) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hxy_ord, hcard, mul_comm])
      exact ⟨(x : Q) * (y : Q), fun z ↦ Subgroup.mem_zpowers_iff.mp
        (htop_zpow.symm ▸ Subgroup.mem_top z)⟩
    let eSemi := semidirectProductEquivOfNormalCompl (Sq : Subgroup Q) (Sp : Subgroup Q)
      hinf_bot hsup_top
    obtain ⟨hCA, hcnt⟩ :=
      isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect_cyclic_prime
        ((MulAut.conjNormal (H := (Sq : Subgroup Q))).comp (Sp : Subgroup Q).subtype)
        hq.one_lt.le hp hSq_card hSp_card hQ_noncomm eSemi
    obtain ⟨H, instH, hfinH, hiso⟩ :=
      exists_finite_isIsoclinic_of_finite_centSet hcnt.finite_centSet
    obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
    let N_H : Subgroup (H ⧸ Subgroup.center H) :=
      (Sq : Subgroup Q).map eIso.quotCenterEquiv.toMonoidHom
    have hNH_norm : N_H.Normal :=
      Subgroup.Normal.map hSq_norm _ eIso.quotCenterEquiv.surjective
    have hNH_card : Nat.card ↥N_H = q :=
      (Nat.card_congr (Subgroup.equivMapOfInjective (Sq : Subgroup Q)
        eIso.quotCenterEquiv.toMonoidHom
        eIso.quotCenterEquiv.injective).symm.toEquiv).trans hSq_card
    have hQNH_card : Nat.card ((H ⧸ Subgroup.center H) ⧸ N_H) = p := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N_H
      have hcardQH : Nat.card (H ⧸ Subgroup.center H) = p * q :=
        (Nat.card_congr eIso.quotCenterEquiv.symm.toEquiv).trans hcard
      rw [hcardQH, hNH_card] at hlag
      exact Nat.mul_right_cancel hq.pos hlag.symm
    have hQNH_cyc : IsCyclic ((H ⧸ Subgroup.center H) ⧸ N_H) := isCyclic_of_prime_card hQNH_card
    let K : Subgroup H := N_H.comap (QuotientGroup.mk' (Subgroup.center H))
    have hK_map : K.map (QuotientGroup.mk' (Subgroup.center H)) = N_H :=
      Subgroup.map_comap_eq_self_of_surjective
        (QuotientGroup.mk'_surjective (Subgroup.center H)) N_H
    have hKZ_card : Nat.card (K ⧸ (Subgroup.center H).subgroupOf K) = q := by
      rw [← natCard_map_quotientCenter K, hK_map, hNH_card]
    have hK_comm : IsMulCommutative ↥K :=
      isMulCommutative_of_isCyclic_quotient_subgroupOf_center K (isCyclic_of_prime_card hKZ_card)
    have hcommH_card : Nat.card (_root_.commutator H) = q :=
      (natCard_commutator_eq_of_normal_quotient_cyclic hQNH_cyc hK_comm).trans hNH_card
    have hcommG_card : Nat.card (_root_.commutator G) = q :=
      (Nat.card_congr eIso.commutatorEquiv.toEquiv).trans hcommH_card
    exact ⟨hCA, hcnt, isCyclic_of_prime_card hcommG_card, hcommG_card⟩

end PrimeMulPrime

/-! ### 2. Central Quotients of Order $p^3$ ($p$ Prime) -/

section PrimeCube

private lemma card_filter_mem_subgroup_ne_one {Q : Type*} [Group Q] [Fintype Q]
    (H : Subgroup Q) [DecidablePred fun q : Q ↦ q ∈ H ∧ q ≠ 1] {m : ℕ} (hcard : Nat.card H = m) :
    (Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1).card = m - 1 := by
  classical
  have h1 : (Finset.univ.filter fun q : Q ↦ q ∈ H).card = m := by
    rw [← hcard, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter])
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Q ↦ q ∈ H) (p := fun q ↦ q ≠ 1)
  have heq : (Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q ↦ q ≠ 1) =
      Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1 := by ext q; simp [Finset.mem_filter]
  have hones : ((Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q ↦ ¬ q ≠ 1)).card = 1 := by
    have hsingleton : (Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q ↦ ¬ q ≠ 1) = {1} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
      exact ⟨fun ⟨_, hq⟩ ↦ hq, fun h ↦ ⟨h ▸ one_mem _, h⟩⟩
    rw [hsingleton, Finset.card_singleton]
  rw [heq, hones, h1] at hpart; omega

private lemma lift_mem_of_center_le {G : Type*} [Group G] {C : Subgroup G}
    (hZC : Subgroup.center G ≤ C) {g : G}
    (hg : (g : G ⧸ Subgroup.center G) ∈ C.map (QuotientGroup.mk' (Subgroup.center G))) :
    g ∈ C := by
  obtain ⟨c, hc, hce⟩ := Subgroup.mem_map.mp hg
  have hzc : c⁻¹ * g ∈ Subgroup.center G := QuotientGroup.eq.mp hce
  rw [show g = c * (c⁻¹ * g) from (mul_inv_cancel_left c g).symm]
  exact C.mul_mem hc (hZC hzc)

private lemma isCAGroup_proper_centralizer_eq {G : Type*} [Group G] (hCA : IsCAGroup G)
    {x y : G} (hxZ : x ∉ Subgroup.center G) (hyZ : y ∉ Subgroup.center G)
    (hyC : y ∈ Subgroup.centralizer ({x} : Set G)) :
    Subgroup.centralizer ({y} : Set G) = Subgroup.centralizer ({x} : Set G) := by
  have hF : PaperLib.Group.IsFGroup G := IsFGroup.of_isCAGroup hCA
  have hC_comm : IsMulCommutative (Subgroup.centralizer ({x} : Set G)) := hCA x hxZ
  have hle : Subgroup.centralizer ({x} : Set G) ≤ Subgroup.centralizer ({y} : Set G) :=
    fun z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (@mul_comm' _ _ hC_comm ⟨z, hz⟩ ⟨y, hyC⟩))
  exact (hF.centralizer_eq_of_le hxZ hyZ hle).symm

/-- If `G ⧸ Subgroup.center G` has prime-cube cardinality $p^3$, then $G$ is a CA-group. -/
theorem isCAGroup_of_natCard_quotient_center_eq_prime_cube {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 3) :
    IsCAGroup G := by
  have hfinQ : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  intro x hxZ
  let π := QuotientGroup.mk' (Subgroup.center G)
  let C := Subgroup.centralizer ({x} : Set G)
  let Cbar := C.map π
  have hCbar_ne_bot : Cbar ≠ ⊥ := fun hbot ↦ hxZ <| by
    have hmem : π x ∈ (⊥ : Subgroup (G ⧸ Subgroup.center G)) :=
      hbot ▸ Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hmem)
  have hCbar_ne_top : Cbar ≠ ⊤ := fun htop ↦ hxZ <| by
    have hcomap := congrArg (Subgroup.comap π) htop
    rw [Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _),
      Subgroup.comap_top] at hcomap
    exact (Subgroup.centralizer_eq_top_iff_subset.mp hcomap) (Set.mem_singleton x)
  have h1lt : 1 < Nat.card ↥Cbar := Finite.one_lt_card_iff_nontrivial.mpr
    ((Subgroup.nontrivial_iff_ne_bot Cbar).mpr hCbar_ne_bot)
  have hdvd : Nat.card ↥Cbar ∣ p ^ 3 := by
    have h := Subgroup.card_dvd_of_le (le_top : Cbar ≤ ⊤)
    rwa [Subgroup.card_top, hcard] at h
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk_eq; exact h1lt.ne' hk_eq
  have hk3 : k ≠ 3 := fun h3 ↦ hCbar_ne_top
    (Subgroup.eq_top_of_card_eq Cbar (hk_eq.trans (h3 ▸ hcard.symm)))
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le2 : k ≤ 2 := by omega
  have hCZ_card : Nat.card (C ⧸ (Subgroup.center G).subgroupOf C) = p ^ k :=
    (natCard_map_quotientCenter C).symm.trans hk_eq
  have : Fact p.Prime := ⟨hp⟩
  interval_cases k
  · exact isMulCommutative_of_isCyclic_quotient_subgroupOf_center C
      (isCyclic_of_prime_card (hCZ_card.trans (pow_one p)))
  · let x_C : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
    let Z_sub := (Subgroup.center G).subgroupOf C
    have hx_ZC : x_C ∈ Subgroup.center C :=
      Subgroup.mem_center_iff.mpr fun y ↦
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.property)
    have hleZ : Z_sub ≤ Subgroup.center C := fun ⟨z, _⟩ hz ↦
      Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hz y)
    let φ : C ⧸ Z_sub →* C ⧸ Subgroup.center C := QuotientGroup.map Z_sub (Subgroup.center C)
      (MonoidHom.id C) hleZ
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨c, rfl⟩
    have hx_ker : (x_C : C ⧸ Z_sub) ∈ φ.ker :=
      MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff x_C).mpr hx_ZC)
    have hx_ne1 : (x_C : C ⧸ Z_sub) ≠ 1 := fun h1 ↦ hxZ ((QuotientGroup.eq_one_iff x_C).mp h1)
    have hfin_CZ : Finite (C ⧸ Z_sub) :=
      Nat.finite_of_card_ne_zero (by rw [hCZ_card]; exact pow_ne_zero 2 hp.ne_zero)
    have h1lt_ker : 1 < Nat.card ↥φ.ker :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨x_C, hx_ker⟩, 1, Subtype.coe_ne_coe.mp hx_ne1⟩
    have hmul_ker := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
      hCZ_card] at hmul_ker
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, hmul_ker⟩
    have hj_le1 : j ≤ 1 := by
      by_contra hgt
      have hj2 : j = 2 := by omega
      rw [hj2] at hj_eq; rw [hj_eq] at hmul_ker
      have hker1 : Nat.card ↥φ.ker = 1 :=
        Nat.mul_left_cancel (pow_pos hp.pos 2) (hmul_ker.symm.trans (mul_one _).symm)
      omega
    have hfin_CC : Finite (C ⧸ Subgroup.center C) := Finite.of_surjective φ hφ_surj
    have hcyc_CC : IsCyclic (C ⧸ Subgroup.center C) := by
      interval_cases j
      · have : Subsingleton (C ⧸ Subgroup.center C) :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [hj_eq, pow_zero])
        infer_instance
      · exact isCyclic_of_prime_card (hj_eq.trans (pow_one p))
    exact isMulCommutative_of_isCyclic_quotient_center_self ↥C

/-- If `G ⧸ Subgroup.center G` has prime-cube cardinality $p^3$, then either $G$ is a
$(p^2 + 2)$-centralizer group with `Nat.card (_root_.commutator G) = p ^ 2`, or $G$ is a
$(p^2 + p + 2)$-centralizer group. -/
theorem hasCentralizerCount_of_natCard_quotient_center_eq_prime_cube {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 3) :
    (HasCentralizerCount G (p ^ 2 + 2) ∧ Nat.card (_root_.commutator G) = p ^ 2) ∨
      HasCentralizerCount G (p ^ 2 + p + 2) := by
  classical
  have hCA : IsCAGroup G := isCAGroup_of_natCard_quotient_center_eq_prime_cube hp hcard
  let π := QuotientGroup.mk' (Subgroup.center G)
  let Q := G ⧸ Subgroup.center G
  have hfinQ : Finite Q :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  let _ := Fintype.ofFinite Q
  have hcent_fin : (centSet G).Finite := finite_centSet_of_finite_quotient_center
  let propCent : Set (Subgroup G) := centSet G \ {⊤}
  have hprop_fin : propCent.Finite := hcent_fin.sdiff
  let _ : Fintype propCent := hprop_fin.fintype
  have hprop_witness : ∀ C : propCent,
      ∃ x : G, x ∉ Subgroup.center G ∧ Subgroup.centralizer {x} = C.val := by
    rintro ⟨C, ⟨x, hx⟩, hne⟩
    exact ⟨x, fun hz ↦ hne (hx ▸ Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr hz)), hx⟩
  have hCbar_dichot : ∀ C : propCent,
      Nat.card ↥(C.val.map π) = p ∨ Nat.card ↥(C.val.map π) = p ^ 2 := fun C ↦ by
    obtain ⟨x, hxZ, hxC⟩ := hprop_witness C
    have hmem_qcent : C.val.map π ∈ quotientCentSet G :=
      mem_quotientCentSet_iff.mpr ⟨C.val, C.property.1, C.property.2, rfl⟩
    obtain ⟨hge2, hlt, hdvd⟩ := card_bounds_of_mem_quotientCentSet hmem_qcent
    rw [hcard] at hlt hdvd
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk_eq; omega
    have hk3 : k ≠ 3 := fun h3 ↦ by rw [h3] at hk_eq; omega
    have hk_ge1 : 1 ≤ k := by omega
    have hk_le2 : k ≤ 2 := by omega
    interval_cases k
    · exact Or.inl (hk_eq.trans (pow_one p))
    · exact Or.inr hk_eq
  let fib (C : propCent) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ C.val.map π ∧ q ≠ 1
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset propCent) fib :=
    fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqC₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      obtain ⟨hqC₂, _⟩ := (Finset.mem_filter.mp hq₂).2
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq1 ((QuotientGroup.eq_one_iff g).mpr hz)
      obtain ⟨x₁, hx₁Z, hx₁C⟩ := hprop_witness C₁
      obtain ⟨x₂, hx₂Z, hx₂C⟩ := hprop_witness C₂
      have hgC₁ : g ∈ Subgroup.centralizer ({x₁} : Set G) :=
        hx₁C.symm ▸ lift_mem_of_center_le (hx₁C ▸ Subgroup.center_le_centralizer _) hqC₁
      have hgC₂ : g ∈ Subgroup.centralizer ({x₂} : Set G) :=
        hx₂C.symm ▸ lift_mem_of_center_le (hx₂C ▸ Subgroup.center_le_centralizer _) hqC₂
      have heq₁ := isCAGroup_proper_centralizer_eq hCA hx₁Z hgZ hgC₁
      have heq₂ := isCAGroup_proper_centralizer_eq hCA hx₂Z hgZ hgC₂
      exact hne (Subtype.ext (hx₁C.symm.trans (heq₁.symm.trans (heq₂.trans hx₂C))))
  have hbiU : (Finset.univ : Finset propCent).biUnion fib =
      Finset.univ.filter fun q : Q ↦ q ≠ 1 := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, fib]
    refine ⟨fun ⟨_, _, hq1⟩ ↦ hq1, fun hq1 ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq1 ((QuotientGroup.eq_one_iff g).mpr hz)
    have hne_top : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := fun htop ↦
      hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))
    exact ⟨⟨Subgroup.centralizer {g}, ⟨g, rfl⟩, hne_top⟩,
      Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl), hq1⟩
  have hne1_card : (Finset.univ.filter fun q : Q ↦ q ≠ 1).card = p ^ 3 - 1 := by
    simpa [Subgroup.mem_top, true_and] using card_filter_mem_subgroup_ne_one (⊤ : Subgroup Q)
      (by simpa [Subgroup.card_top] using hcard)
  have hsum := congrArg Finset.card hbiU
  rw [Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne ↦ hfib_disj h₁ h₂ hne), hne1_card] at hsum
  have hsplit : centSet G = insert (⊤ : Subgroup G) propCent := by
    ext C; simp only [propCent, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ⟨h, hne⟩,
      fun h ↦ h.elim (· ▸ top_mem_centSet) And.left⟩
  by_cases hex_sq : ∃ C₀ : propCent, Nat.card ↥(C₀.val.map π) = p ^ 2
  · left
    obtain ⟨C₀, hC₀⟩ := hex_sq
    have hunique : ∀ C : propCent, C ≠ C₀ → Nat.card ↥(C.val.map π) = p := fun C hne ↦ by
      rcases hCbar_dichot C with hp_eq | hsq_eq
      · exact hp_eq
      · exfalso
        have hdisj_inf : (C.val.map π) ⊓ (C₀.val.map π) = ⊥ :=
          le_bot_iff.mp fun q ⟨hq₁, hq₂⟩ ↦ by
            by_contra hq1
            exact Finset.disjoint_left.mp (hfib_disj (Finset.mem_univ C) (Finset.mem_univ C₀) hne)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq₁, hq1⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq₂, hq1⟩)
        let fprod : ↥(C.val.map π) × ↥(C₀.val.map π) → Q := fun uv ↦ uv.1.val * uv.2.val
        have hfinj : Function.Injective fprod := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq ↦ by
          change (u₁ : Q) * v₁ = (u₂ : Q) * v₂ at heq
          have hu_eq : (u₂ : Q)⁻¹ * u₁ = v₂ * (v₁ : Q)⁻¹ := by
            calc (u₂ : Q)⁻¹ * u₁ = (u₂ : Q)⁻¹ * (u₁ * v₁) * (v₁ : Q)⁻¹ := by group
              _ = (u₂ : Q)⁻¹ * (u₂ * v₂) * (v₁ : Q)⁻¹ := by rw [heq]
              _ = v₂ * (v₁ : Q)⁻¹ := by group
          have hmem_inf : (u₂ : Q)⁻¹ * u₁ ∈ (C.val.map π) ⊓ (C₀.val.map π) :=
            ⟨(C.val.map π).mul_mem ((C.val.map π).inv_mem u₂.property) u₁.property,
              hu_eq ▸ (C₀.val.map π).mul_mem v₂.property ((C₀.val.map π).inv_mem v₁.property)⟩
          rw [hdisj_inf, Subgroup.mem_bot] at hmem_inf
          have hu12 : u₁ = u₂ := Subtype.ext (inv_mul_eq_one.mp hmem_inf).symm
          subst hu12; exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
        have hle_card := Nat.card_le_card_of_injective fprod hfinj
        rw [Nat.card_prod, hsq_eq, hC₀, hcard] at hle_card
        have hp2 : 2 ≤ p := hp.two_le
        have hgt : p ^ 3 < p ^ 2 * p ^ 2 := by
          calc p ^ 3 = p ^ 2 * p := by ring
            _ < p ^ 2 * p ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (pow_pos hp.pos 2)
        omega
    have hsum_erase := Finset.add_sum_erase (Finset.univ : Finset propCent)
      (fun C ↦ (fib C).card) (Finset.mem_univ C₀)
    have hfib_C₀ : (fib C₀).card = p ^ 2 - 1 := card_filter_mem_subgroup_ne_one _ hC₀
    have hfib_rest : ∀ C ∈ (Finset.univ : Finset propCent).erase C₀, (fib C).card = p - 1 :=
      fun C hC ↦ card_filter_mem_subgroup_ne_one _ (hunique C (Finset.ne_of_mem_erase hC))
    rw [Finset.sum_congr rfl hfib_rest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ, hfib_C₀, hsum] at hsum_erase
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hp3_ge : p ^ 2 ≤ p ^ 3 := by
      calc p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
        _ ≤ p ^ 2 * p := Nat.mul_le_mul_left _ hp1
        _ = p ^ 3 := by ring
    have hrest_eq : (Fintype.card propCent - 1) * (p - 1) = p ^ 2 * (p - 1) := by
      have hid : (p ^ 2 - 1) + p ^ 2 * (p - 1) = p ^ 3 - 1 := by
        zify [hp1, hp2_ge, hp3_ge.trans' hp2_ge]; ring
      omega
    have hcard_sub1 : Fintype.card propCent - 1 = p ^ 2 :=
      Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt) hrest_eq
    have hpos_prop : 1 ≤ Fintype.card propCent := Finset.card_pos.mpr ⟨C₀, Finset.mem_univ C₀⟩
    have hprop_card : Fintype.card propCent = p ^ 2 + 1 := by omega
    have hcntG : HasCentralizerCount G (p ^ 2 + 2) := by
      refine ⟨hcent_fin, ?_⟩
      rw [hsplit, Set.ncard_insert_of_notMem (by simp [propCent]), ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card, hprop_card]
    obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hcent_fin
    obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
    let A₀ : Subgroup Q := C₀.val.map π
    have hA₀_idx : A₀.index = p := by
      have hmul := A₀.card_mul_index; rw [hC₀, hcard] at hmul
      exact Nat.mul_left_cancel (pow_pos hp.pos 2) (hmul.trans (by ring))
    have hminFac : (Nat.card Q).minFac = p := by
      have hne1 : p ^ 3 ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by decide))
      have hm_prime : (p ^ 3).minFac.Prime := Nat.minFac_prime hne1
      rw [hcard]
      exact (Nat.prime_dvd_prime_iff_eq hm_prime hp).mp
        (hm_prime.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ 3)))
    have hA₀_norm : A₀.Normal :=
      Subgroup.normal_of_index_eq_minFac_card (hA₀_idx.trans hminFac.symm)
    let N_H : Subgroup (H ⧸ Subgroup.center H) := A₀.map eIso.quotCenterEquiv.toMonoidHom
    have hNH_norm : N_H.Normal := Subgroup.Normal.map hA₀_norm _ eIso.quotCenterEquiv.surjective
    have hNH_card : Nat.card ↥N_H = p ^ 2 :=
      (Nat.card_congr (Subgroup.equivMapOfInjective A₀
        eIso.quotCenterEquiv.toMonoidHom eIso.quotCenterEquiv.injective).symm.toEquiv).trans hC₀
    have hQNH_card : Nat.card ((H ⧸ Subgroup.center H) ⧸ N_H) = p := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N_H
      have hcardQH : Nat.card (H ⧸ Subgroup.center H) = p ^ 3 :=
        (Nat.card_congr eIso.quotCenterEquiv.symm.toEquiv).trans hcard
      rw [hcardQH, hNH_card] at hlag
      exact Nat.mul_right_cancel (pow_pos hp.pos 2) (hlag.symm.trans (by ring))
    have : Fact p.Prime := ⟨hp⟩
    have hQNH_cyc : IsCyclic ((H ⧸ Subgroup.center H) ⧸ N_H) := isCyclic_of_prime_card hQNH_card
    obtain ⟨x₀, hx₀Z, hx₀C⟩ := hprop_witness C₀
    let C₀_cent : centSet G := ⟨C₀.val, C₀.property.1⟩
    have hK_comm : IsMulCommutative ↥(N_H.comap (QuotientGroup.mk' (Subgroup.center H))) := by
      rw [(Isoclinism.coe_centSetOrderIso_apply eIso C₀_cent).symm]
      exact (eIso.isMulCommutative_centSetOrderIso_iff C₀_cent).mpr (hx₀C ▸ hCA x₀ hx₀Z)
    have hcommH_card : Nat.card (_root_.commutator H) = p ^ 2 :=
      (natCard_commutator_eq_of_normal_quotient_cyclic hQNH_cyc hK_comm).trans hNH_card
    exact ⟨hcntG, (Nat.card_congr eIso.commutatorEquiv.toEquiv).trans hcommH_card⟩
  · right
    push Not at hex_sq
    have hfib_all : ∀ C : propCent, (fib C).card = p - 1 := fun C ↦
      card_filter_mem_subgroup_ne_one _ ((hCbar_dichot C).resolve_right (hex_sq C))
    have hsum2 : ∑ C : propCent, (fib C).card = Fintype.card propCent * (p - 1) := by
      simp only [hfib_all, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hsum2] at hsum
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hp3_ge : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    have hmul_id : (p ^ 2 + p + 1) * (p - 1) = p ^ 3 - 1 := by zify [hp1, hp3_ge]; ring
    have hprop_card : Fintype.card propCent = p ^ 2 + p + 1 :=
      Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt) (hsum.trans hmul_id.symm)
    refine ⟨hcent_fin, ?_⟩
    rw [hsplit, Set.ncard_insert_of_notMem (by simp [propCent]), ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, hprop_card]

end PrimeCube

/-! ### 3. Central Quotients of Order $12$ and $A_4$ -/

section TwelveAndAlternatingFour

/-- If `G ⧸ Subgroup.center G` has cardinality $12$, then $G$ is a CA-group. -/
theorem isCAGroup_of_natCard_quotient_center_eq_twelve {G : Type*} [Group G]
    (hcard : Nat.card (G ⧸ Subgroup.center G) = 12) : IsCAGroup G := by
  have hfinQ : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  intro x hxZ
  let π := QuotientGroup.mk' (Subgroup.center G)
  let Cbar := (Subgroup.centralizer ({x} : Set G)).map π
  have hCbar_ne_bot : Cbar ≠ ⊥ := fun hbot ↦ hxZ <| by
    have hmem : π x ∈ (⊥ : Subgroup (G ⧸ Subgroup.center G)) :=
      hbot ▸ Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hmem)
  have hCbar_ne_top : Cbar ≠ ⊤ := fun htop ↦ hxZ <| by
    have hcomap := congrArg (Subgroup.comap π) htop
    rw [Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _),
      Subgroup.comap_top] at hcomap
    exact (Subgroup.centralizer_eq_top_iff_subset.mp hcomap) (Set.mem_singleton x)
  have hdvd : Nat.card ↥Cbar ∣ 12 := by
    have h := Subgroup.card_dvd_of_le (le_top : Cbar ≤ ⊤)
    rwa [Subgroup.card_top, hcard] at h
  have hlt12 : Nat.card ↥Cbar < 12 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd)
    fun heq ↦ hCbar_ne_top (Subgroup.eq_top_of_card_eq Cbar (heq.trans hcard.symm))
  have hle6 : Nat.card ↥Cbar ≤ 2 * 3 := by
    by_contra hgt6
    interval_cases hc : Nat.card ↥Cbar <;> exact (by decide : ¬ _ ∣ 12) hdvd
  exact isMulCommutative_centralizer_of_quotient_card_le hxZ le_rfl hle6 hCbar_ne_bot

private lemma mem_centralizer_singleton_commute {G : Type*} [Group G] (a b : G) :
    b ∈ Subgroup.centralizer ({a} : Set G) ↔ Commute a b :=
  Subgroup.mem_centralizer_singleton_iff.trans eq_comm

/-- If `G ⧸ Subgroup.center G` is isomorphic to the alternating group `alternatingGroup (Fin 4)`
and $G$ has $6$ element centralizers, then `Nat.card (_root_.commutator G) = 4`. -/
theorem natCard_commutator_eq_four_of_quotient_center_alternatingGroup_four
    {G : Type*} [Group G]
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃* alternatingGroup (Fin 4)))
    (hcnt : HasCentralizerCount G 6) :
    Nat.card (_root_.commutator G) = 4 := by
  classical
  obtain ⟨eG⟩ := hQ
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hcnt.finite_centSet
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  let eA4 : H ⧸ Subgroup.center H ≃* alternatingGroup (Fin 4) :=
    eIso.quotCenterEquiv.symm.trans eG
  have hcntH : HasCentralizerCount H 6 := hiso.hasCentralizerCount_iff.mp hcnt
  have hCA_H : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hcntH (by decide)
  let π := QuotientGroup.mk' (Subgroup.center H)
  let V4 : Subgroup (alternatingGroup (Fin 4)) := alternatingGroup.kleinFour (Fin 4)
  have hfin4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hV4_norm : V4.Normal := alternatingGroup.normal_kleinFour hfin4
  have hV4_card : Nat.card ↥V4 = 4 := alternatingGroup.kleinFour_card_of_card_eq_four hfin4
  have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four hfin4
  let N_H : Subgroup (H ⧸ Subgroup.center H) := V4.map eA4.symm.toMonoidHom
  have hNH_norm : N_H.Normal := Subgroup.Normal.map hV4_norm _ eA4.symm.surjective
  have hNH_card : Nat.card ↥N_H = 4 :=
    (Nat.card_congr (Subgroup.equivMapOfInjective V4 eA4.symm.toMonoidHom
      eA4.symm.injective).symm.toEquiv).trans hV4_card
  have hQNH_card : Nat.card ((H ⧸ Subgroup.center H) ⧸ N_H) = 3 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N_H
    have hcardQH : Nat.card (H ⧸ Subgroup.center H) = 12 :=
      (Nat.card_congr eA4.toEquiv).trans hA4_card
    rw [hcardQH, hNH_card] at hlag; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQNH_cyc : IsCyclic ((H ⧸ Subgroup.center H) ⧸ N_H) := isCyclic_of_prime_card hQNH_card
  let K : Subgroup H := N_H.comap π
  have hK_map : K.map π = N_H :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center H)) N_H
  have hK_comm : IsMulCommutative ↥K := by
    by_contra hK_non
    have eKZ := quotientCenterMulEquivOfIsCAGroup hCA_H hK_non
    have hKZ_card : Nat.card (K ⧸ Subgroup.center K) = 2 ^ 2 := by
      rw [Nat.card_congr eKZ.toEquiv, hK_map, hNH_card]; rfl
    have hcntK := (isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_sq
      Nat.prime_two hKZ_card).2
    have hwitK : ∀ D : centSet K, ∃ k : K, Subgroup.centralizer ({k} : Set K) = D.val :=
      fun D ↦ mem_centSet_iff.mp D.property
    let fK : centSet K → Subgroup H := fun D ↦
      Subgroup.centralizer ({((hwitK D).choose : H)} : Set H)
    have hfK_sub : Set.range fK ⊆ centSetIn H K := by
      rintro _ ⟨D, rfl⟩; exact ⟨(hwitK D).choose, ((hwitK D).choose).property, rfl⟩
    have hfK_inj : Function.Injective fK := fun D₁ D₂ heq ↦ Subtype.ext <| by
      have hsub := congrArg (fun C : Subgroup H ↦ C.subgroupOf K) heq
      have hsub_eq : ∀ D : centSet K, (fK D).subgroupOf K = D.val := fun D ↦ by
        refine (?_ : (fK D).subgroupOf K =
          Subgroup.centralizer ({(hwitK D).choose} : Set K)).trans (hwitK D).choose_spec
        ext k; simp [fK, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
      exact (hsub_eq D₁).symm.trans (hsub.trans (hsub_eq D₂))
    have hfin_inK : (centSetIn H K).Finite :=
      hcntH.finite_centSet.subset (centSetIn_subset_centSet K)
    have h4_inK : 4 ≤ (centSetIn H K).ncard := by
      have hrange_eq : (Set.range fK).ncard = (centSet K).ncard := by
        rw [Set.ncard_range_of_injective hfK_inj, ← Nat.card_coe_set_eq]
      have hle := Set.ncard_le_ncard hfK_sub hfin_inK
      rwa [hrange_eq, hcntK.ncard_centSet] at hle
    let outK : Set (Subgroup H) :=
      {C | ∃ y : H, y ∉ K ∧ Subgroup.centralizer ({y} : Set H) = C}
    have houtK_fin : outK.Finite := hcntH.finite_centSet.subset fun _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩
    have hKF : IsKleinFour V4 := alternatingGroup.kleinFour_isKleinFour hfin4
    have hdisj_K : Disjoint (centSetIn H K) outK :=
      Set.disjoint_left.mpr fun C ⟨x, hxK, hxC⟩ ⟨y, hy_notK, hyC⟩ ↦ by
        have htop_ne : C ≠ ⊤ := fun htop ↦ hy_notK <| by
          have hyZ : y ∈ Subgroup.center H :=
            (Subgroup.centralizer_eq_top_iff_subset.mp (hyC.trans htop)) (Set.mem_singleton y)
          rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hyZ]
          exact one_mem N_H
        have hxZ : x ∉ Subgroup.center H := fun hz ↦ htop_ne <|
          hxC ▸ Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hz)
        let Cx_bar := C.map π
        have hx_bar : π x ∈ Cx_bar :=
          Subgroup.mem_map_of_mem π (hxC ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
        have hy_bar : π y ∈ Cx_bar :=
          Subgroup.mem_map_of_mem π (hyC ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
        have hx_ord2 : (eA4 (π x)) ^ 2 = 1 := by
          have hmemV : eA4 (π x) ∈ V4 := by
            have h1 : π x ∈ N_H := hxK
            rw [Subgroup.mem_map_equiv] at h1; simpa using h1
          have hsq : (⟨eA4 (π x), hmemV⟩ : V4) ^ 2 = 1 := by rw [sq]; exact IsKleinFour.mul_self _
          exact congrArg Subtype.val hsq
        have hx_ne1 : eA4 (π x) ≠ 1 := fun h1 ↦ hxZ <|
          (QuotientGroup.eq_one_iff x).mp (eA4.injective (h1.trans (map_one eA4).symm))
        have hord_x : orderOf (π x) = 2 :=
          (MulEquiv.orderOf_eq eA4 (π x)).symm.trans (orderOf_eq_prime hx_ord2 hx_ne1)
        have h2_dvd : 2 ∣ Nat.card ↥Cx_bar := by
          have hord_sub : orderOf (⟨π x, hx_bar⟩ : Cx_bar) = 2 :=
            (Subgroup.orderOf_coe (⟨π x, hx_bar⟩ : Cx_bar)).symm.trans hord_x
          exact hord_sub ▸ orderOf_dvd_natCard (⟨π x, hx_bar⟩ : Cx_bar)
        have hy_not_NH : π y ∉ N_H := hy_notK
        have h3_dvd : 3 ∣ Nat.card ↥Cx_bar := by
          let qN : H ⧸ Subgroup.center H →* (H ⧸ Subgroup.center H) ⧸ N_H := QuotientGroup.mk' N_H
          have hy_qN_ne1 : qN (π y) ≠ 1 := fun h1 ↦ hy_not_NH ((QuotientGroup.eq_one_iff _).mp h1)
          have hord_qN : orderOf (qN (π y)) = 3 :=
            (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _
              (hQNH_card ▸ orderOf_dvd_natCard _)).resolve_left
              (fun h1 ↦ hy_qN_ne1 (orderOf_eq_one_iff.mp h1))
          exact (hord_qN ▸ orderOf_map_dvd qN (π y)).trans
            ((Subgroup.orderOf_coe (⟨π y, hy_bar⟩ : Cx_bar)) ▸
              orderOf_dvd_natCard (⟨π y, hy_bar⟩ : Cx_bar))
        have h6_dvd : 6 ∣ Nat.card ↥Cx_bar :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2_dvd h3_dvd
        have hdvd12 : Nat.card ↥Cx_bar ∣ 12 := by
          have h := Subgroup.card_dvd_of_le (le_top : Cx_bar ≤ ⊤)
          rwa [Subgroup.card_top, Nat.card_congr eA4.toEquiv, hA4_card] at h
        have hlt12 : Nat.card ↥Cx_bar < 12 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd12)
          fun heq ↦ htop_ne <| by
            have htop_bar : Cx_bar = ⊤ := Subgroup.eq_top_of_card_eq Cx_bar
              (heq.trans ((Nat.card_congr eA4.toEquiv).trans hA4_card).symm)
            have hcomap := congrArg (Subgroup.comap π) htop_bar
            rwa [Subgroup.comap_map_eq_self
              (by rw [QuotientGroup.ker_mk']; exact hxC ▸ Subgroup.center_le_centralizer _),
              Subgroup.comap_top] at hcomap
        have hcard6 : Nat.card ↥Cx_bar = 6 := by
          obtain ⟨m, hm⟩ := h6_dvd
          have hc_pos : 0 < Nat.card ↥Cx_bar := Nat.card_pos; omega
        set S6 : Subgroup (alternatingGroup (Fin 4)) := Cx_bar.map eA4.toMonoidHom
        have hS6 : Nat.card ↥S6 = 6 :=
          (Nat.card_congr (Subgroup.equivMapOfInjective Cx_bar eA4.toMonoidHom
            eA4.injective).symm.toEquiv).trans hcard6
        have hS6_idx : S6.index = 2 := by
          have hmul := S6.card_mul_index; rw [hS6, hA4_card] at hmul; omega
        have hS6_norm : S6.Normal := Subgroup.normal_of_index_eq_two hS6_idx
        have hall_sq : ∀ a : alternatingGroup (Fin 4), a ^ 2 ∈ S6 := fun a ↦ by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          have hq2 : Nat.card (alternatingGroup (Fin 4) ⧸ S6) = 2 :=
            S6.index_eq_card.symm.trans hS6_idx
          exact orderOf_dvd_iff_pow_eq_one.mp (hq2 ▸ orderOf_dvd_natCard _)
        have h3cyc_mem : ∀ c : alternatingGroup (Fin 4), c ^ 3 = 1 → c ∈ S6 := fun c hc3 ↦ by
          have hc4 : (c ^ 2) ^ 2 = c := by calc (c ^ 2) ^ 2 = c ^ 3 * c := by group
            _ = c := by rw [hc3, one_mul]
          exact hc4 ▸ S6.pow_mem (hall_sq c) 2
        let mk3 (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) : alternatingGroup (Fin 4) :=
          ⟨Equiv.swap i j * Equiv.swap j k, Equiv.Perm.mem_alternatingGroup.mpr (by
            rw [map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hjk]; rfl)⟩
        let c₁ := mk3 0 1 2 (by decide) (by decide)
        let c₂ := mk3 0 1 3 (by decide) (by decide)
        let c₃ := mk3 0 2 3 (by decide) (by decide)
        let c₄ := mk3 1 2 3 (by decide) (by decide)
        have hcube : ∀ c ∈ ({c₁, c₂, c₃, c₄} : Set (alternatingGroup (Fin 4))), c ^ 3 = 1 := by
          rintro c (rfl | rfl | rfl | rfl) <;> exact Subtype.ext (by ext z; fin_cases z <;> rfl)
        let S7 : Finset (alternatingGroup (Fin 4)) := {1, c₁, c₁ ^ 2, c₂, c₂ ^ 2, c₃, c₄}
        have hS7_sub : S7 ⊆ Finset.univ.filter (fun a ↦ a ∈ S6) := fun a ha ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
          simp only [S7, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact one_mem S6
          · exact h3cyc_mem c₁ (hcube c₁ (by simp))
          · exact S6.pow_mem (h3cyc_mem c₁ (hcube c₁ (by simp))) 2
          · exact h3cyc_mem c₂ (hcube c₂ (by simp))
          · exact S6.pow_mem (h3cyc_mem c₂ (hcube c₂ (by simp))) 2
          · exact h3cyc_mem c₃ (hcube c₃ (by simp))
          · exact h3cyc_mem c₄ (hcube c₄ (by simp))
        have hS7_card : S7.card = 7 := by
          have hn {u v : alternatingGroup (Fin 4)} (i : Fin 4)
              (h : (u : Equiv.Perm (Fin 4)) i ≠ (v : Equiv.Perm (Fin 4)) i) :
              u ≠ v := fun heq ↦ h (by rw [heq])
          have d := Finset.card_insert_of_notMem (a := (1 : alternatingGroup (Fin 4)))
            (s := {c₁, c₁ ^ 2, c₂, c₂ ^ 2, c₃, c₄})
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
              ⟨hn 0 (by decide), hn 0 (by decide), hn 0 (by decide),
                hn 0 (by decide), hn 0 (by decide), hn 1 (by decide)⟩)
          have d1 := Finset.card_insert_of_notMem (a := c₁) (s := {c₁ ^ 2, c₂, c₂ ^ 2, c₃, c₄})
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
              ⟨hn 0 (by decide), hn 1 (by decide), hn 0 (by decide),
                hn 0 (by decide), hn 0 (by decide)⟩)
          have d2 := Finset.card_insert_of_notMem (a := c₁ ^ 2) (s := {c₂, c₂ ^ 2, c₃, c₄})
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
              ⟨hn 0 (by decide), hn 0 (by decide), hn 2 (by decide), hn 0 (by decide)⟩)
          have d3 := Finset.card_insert_of_notMem (a := c₂) (s := {c₂ ^ 2, c₃, c₄})
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
              ⟨hn 0 (by decide), hn 0 (by decide), hn 0 (by decide)⟩)
          have d4 := Finset.card_insert_of_notMem (a := c₂ ^ 2) (s := {c₃, c₄})
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
              ⟨hn 0 (by decide), hn 0 (by decide)⟩)
          have d5 := Finset.card_pair (hn (u := c₃) (v := c₄) 0 (by decide))
          dsimp only [S7]; omega
        have hS7_le : S7.card ≤ Fintype.card ↥S6 := by
          refine (Finset.card_le_card hS7_sub).trans (le_of_eq ?_)
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter])
        rw [hS7_card, ← Nat.card_eq_fintype_card, hS6] at hS7_le; omega
    let mk3 (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap i j * Equiv.swap j k, Equiv.Perm.mem_alternatingGroup.mpr (by
        rw [map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hjk]; rfl)⟩
    let a₁ := mk3 0 1 2 (by decide) (by decide)
    let a₂ := mk3 0 1 3 (by decide) (by decide)
    let a₃ := mk3 0 2 3 (by decide) (by decide)
    have hnotV : ∀ {a : alternatingGroup (Fin 4)}, (a : Equiv.Perm (Fin 4)) ^ 2 ≠ 1 → a ∉ V4 :=
      fun {a} hsq hmem ↦ hsq <| by
        have hsq' : (⟨a, hmem⟩ : V4) ^ 2 = 1 := by rw [sq]; exact IsKleinFour.mul_self _
        exact congrArg (fun x : alternatingGroup (Fin 4) ↦ (x : Equiv.Perm (Fin 4)))
          (congrArg Subtype.val hsq')
    have ha₁_notV : a₁ ∉ V4 := hnotV fun h ↦ by
      have := Equiv.Perm.ext_iff.mp h 0; revert this; decide
    have ha₂_notV : a₂ ∉ V4 := hnotV fun h ↦ by
      have := Equiv.Perm.ext_iff.mp h 0; revert this; decide
    have ha₃_notV : a₃ ∉ V4 := hnotV fun h ↦ by
      have := Equiv.Perm.ext_iff.mp h 0; revert this; decide
    have ha₁₂_nc : ¬ Commute a₁ a₂ := fun h ↦ by
      have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h.eq) 2; revert this; decide
    have ha₁₃_nc : ¬ Commute a₁ a₃ := fun h ↦ by
      have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h.eq) 1; revert this; decide
    have ha₂₃_nc : ¬ Commute a₂ a₃ := fun h ↦ by
      have := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h.eq) 1; revert this; decide
    obtain ⟨y₁, hy₁⟩ := QuotientGroup.mk_surjective (eA4.symm a₁)
    obtain ⟨y₂, hy₂⟩ := QuotientGroup.mk_surjective (eA4.symm a₂)
    obtain ⟨y₃, hy₃⟩ := QuotientGroup.mk_surjective (eA4.symm a₃)
    have hy_map : ∀ {y : H} {a : alternatingGroup (Fin 4)},
        π y = eA4.symm a → a ∉ V4 → y ∉ K := fun {y a} hy ha hmem ↦ ha <| by
      have h1 : π y ∈ N_H := hmem; rw [hy, Subgroup.mem_map_equiv] at h1; simpa using h1
    have hy_nc : ∀ {u v : H} {a b : alternatingGroup (Fin 4)},
        π u = eA4.symm a → π v = eA4.symm b → ¬ Commute a b →
        Subgroup.centralizer ({u} : Set H) ≠ Subgroup.centralizer ({v} : Set H) :=
      fun {u v a b} hu hv hab heq ↦ hab <| by
        have hu_v : u ∈ Subgroup.centralizer ({v} : Set H) := by
          rw [← heq]; exact (mem_centralizer_singleton_commute u u).mpr rfl
        have hcomm : Commute v u := (mem_centralizer_singleton_commute v u).mp hu_v
        simpa [hu, hv] using ((hcomm.symm.map π).map eA4.toMonoidHom)
    let U : Finset (Subgroup H) :=
      {Subgroup.centralizer ({y₁} : Set H), Subgroup.centralizer ({y₂} : Set H),
        Subgroup.centralizer ({y₃} : Set H)}
    have hU_sub : (U : Set (Subgroup H)) ⊆ outK := by
      rintro C hC
      simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hC
      rcases hC with rfl | rfl | rfl
      · exact ⟨y₁, hy_map hy₁ ha₁_notV, rfl⟩
      · exact ⟨y₂, hy_map hy₂ ha₂_notV, rfl⟩
      · exact ⟨y₃, hy_map hy₃ ha₃_notV, rfl⟩
    have hU_card : U.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy_nc hy₁ hy₂ ha₁₂_nc, hy_nc hy₁ hy₃ ha₁₃_nc]),
        Finset.card_insert_of_notMem (by simp [hy_nc hy₂ hy₃ ha₂₃_nc]), Finset.card_singleton]
    have h3_out : 3 ≤ outK.ncard := by
      have hle := Set.ncard_le_ncard hU_sub houtK_fin
      rwa [Set.ncard_coe_finset, hU_card] at hle
    have hunion_sub : centSetIn H K ∪ outK ⊆ centSet H :=
      Set.union_subset (centSetIn_subset_centSet K) fun _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩
    have hle_tot := Set.ncard_le_ncard hunion_sub hcntH.finite_centSet
    rw [Set.ncard_union_eq hdisj_K hfin_inK houtK_fin, hcntH.ncard_centSet] at hle_tot
    omega
  have hcommH_card : Nat.card (_root_.commutator H) = 4 :=
    (natCard_commutator_eq_of_normal_quotient_cyclic hQNH_cyc hK_comm).trans hNH_card
  exact (Nat.card_congr eIso.commutatorEquiv.toEquiv).trans hcommH_card

end TwelveAndAlternatingFour

end Group

end
