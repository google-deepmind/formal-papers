/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Platonic Subgroup Recognition (`A_4`, `S_4`, `A_5`)

This module develops pure finite group-theoretic recognition theorems for the three non-abelian
Platonic rotation groups $A_4$, $S_4$, and $A_5$:

1. **Index-`2` recognition in `S_4` and `S_5`**: every subgroup of `Equiv.Perm (Fin 4)` of order
   `12` is isomorphic to `alternatingGroup (Fin 4)`, and every subgroup of `Equiv.Perm (Fin 5)` of
   order `60` is isomorphic to `alternatingGroup (Fin 5)`.
2. **Tetrahedral recognition (`A_4`)**: a finite group of cardinality `12` admitting an orbit of
   cardinality `4` in which every nontrivial element fixes at most `2` points is isomorphic to
   `alternatingGroup (Fin 4)`.
3. **Octahedral recognition (`S_4`)**: a finite group of cardinality `24` with `4` Sylow
   `3`-subgroups and no central involutions is isomorphic to `Equiv.Perm (Fin 4)`.
4. **Icosahedral recognition (`A_5`)**: a finite group of cardinality `60` whose nontrivial elements
   all have prime order `2`, `3`, or `5` is isomorphic to `alternatingGroup (Fin 5)`.

## Main declarations

* `Subgroup.mulEquiv_alternating_fin_four_of_card_twelve`.
* `Subgroup.mulEquiv_alternating_fin_five_of_card_sixty`.
* `Equiv.Perm.mulEquiv_alternating_fin_four_of_card_twelve_orbit_four`.
* `Equiv.Perm.mulEquiv_perm_fin_four_of_card_twenty_four_sylow_three`.
* `Equiv.Perm.mulEquiv_alternating_fin_five_of_card_sixty_prime_orders`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace Subgroup

/-- Every subgroup `G ≤ Equiv.Perm (Fin 4)` of cardinality `12` equals `alternatingGroup (Fin 4)`
and is therefore isomorphic to `alternatingGroup (Fin 4)`. -/
theorem mulEquiv_alternating_fin_four_of_card_twelve
    (G : Subgroup (Equiv.Perm (Fin 4))) (hcard : Nat.card G = 12) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have hidx : G.index = 2 := by
    have hm := G.card_mul_index
    rw [hcard, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at hm
    omega
  exact ⟨MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx)⟩

/-- Every subgroup `G ≤ Equiv.Perm (Fin 5)` of cardinality `60` equals `alternatingGroup (Fin 5)`
and is therefore isomorphic to `alternatingGroup (Fin 5)`. -/
theorem mulEquiv_alternating_fin_five_of_card_sixty
    (G : Subgroup (Equiv.Perm (Fin 5))) (hcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hidx : G.index = 2 := by
    have hm := G.card_mul_index
    rw [hcard, Nat.card_perm, Nat.card_fin, show Nat.factorial 5 = 120 by decide] at hm
    omega
  exact ⟨MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx)⟩

end Subgroup

namespace Equiv.Perm

section PlatonicRecognition

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

private lemma eq_bot_of_natCard_eq_one {G : Type*} [Group G] (K : Subgroup G)
    (h1 : Nat.card K = 1) : K = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ K.one_mem⟩
  have hdvd : orderOf (⟨g, hg⟩ : K) ∣ 1 := h1 ▸ orderOf_dvd_natCard (⟨g, hg⟩ : K)
  exact congrArg Subtype.val (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))

/-- **Tetrahedral recognition (`A_4`).** If a finite group `G` of cardinality `12` acts on `X` with
an orbit `MulAction.orbit G x` of cardinality `4` such that every nontrivial element of `G` fixes
at most `2` points of that orbit, then `G ≃* alternatingGroup (Fin 4)`. -/
theorem mulEquiv_alternating_fin_four_of_card_twelve_orbit_four {G X : Type*} [Group G]
    [MulAction G X] (hcard : Nat.card G = 12) {x : X}
    (horb : Nat.card (MulAction.orbit G x) = 4)
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (MulAction.orbit G x) g) ≤ 2) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have hfin_orb : Finite (MulAction.orbit G x) :=
    Nat.finite_of_card_ne_zero (by rw [horb]; decide)
  let e : MulAction.orbit G x ≃ Fin 4 := Finite.equivFinOfCardEq horb
  let φ : G →* Equiv.Perm (Fin 4) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (MulAction.orbit G x))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro g hg; by_contra hg1
    have hperm1 : MulAction.toPermHom G (MulAction.orbit G x) g = 1 :=
      e.permCongrHom.injective (by rw [map_one]; exact hg)
    have huniv : MulAction.fixedBy (MulAction.orbit G x) g = _root_.Set.univ := by
      ext y; simp only [MulAction.mem_fixedBy, Set.mem_univ, iff_true]
      exact Equiv.congr_fun hperm1 y
    have h4 : Nat.card (MulAction.fixedBy (MulAction.orbit G x) g) = 4 := by
      rw [huniv, ← horb]; exact Nat.card_congr (Equiv.Set.univ _)
    have hle2 := hfix g hg1; omega
  let eG := mulEquivRangeOfInjective φ hφ_inj
  obtain ⟨eA⟩ := Subgroup.mulEquiv_alternating_fin_four_of_card_twelve φ.range
    (by rw [← Nat.card_congr eG.toEquiv, hcard])
  exact ⟨eG.trans eA⟩

/-- **Octahedral recognition (`S_4`).** If a finite group `G` of cardinality `24` has `4` Sylow
`3`-subgroups and no central elements of order `2`, then `G ≃* Equiv.Perm (Fin 4)`. -/
theorem mulEquiv_perm_fin_four_of_card_twenty_four_sylow_three {G : Type*} [Group G]
    [Finite G] (hcard : Nat.card G = 24) (hsyl : Nat.card (Sylow 3 G) = 4)
    (hcent : ∀ z : G, orderOf z = 2 → z ∉ Subgroup.center G) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ₀ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
  set K := φ₀.ker
  have hK_norm : K.Normal := φ₀.normal_ker
  let P₀ : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
  have hP₀_card : Nat.card P₀ = 3 := by
    rw [P₀.card_eq_multiplicity, hcard]
    have hf : (24 : ℕ).factorization 3 = 1 := by
      rw [show (24 : ℕ) = 3 ^ 1 * 8 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rw [hf, pow_one]
  have hN_card : Nat.card (Subgroup.normalizer (P₀ : Set G)) = 6 := by
    have hm := (Subgroup.normalizer (P₀ : Set G)).card_mul_index
    rw [← P₀.card_eq_index_normalizer, hsyl, hcard] at hm; omega
  have hK_le_N : K ≤ Subgroup.normalizer (P₀ : Set G) := fun g hg ↦
    Sylow.smul_eq_iff_mem_normalizer.mp (Equiv.congr_fun hg P₀)
  have hK_dvd6 : Nat.card K ∣ 6 := by
    rw [← hN_card, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le_N).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  have hn3_K : ¬ 3 ∣ Nat.card K := by
    intro hd3
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 hd3
    have hxG : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    let H₃ : Subgroup G := Subgroup.zpowers (x : G)
    have hH₃_card : Nat.card H₃ = 3 := by rw [Nat.card_zpowers, hxG]
    have hH₃_p : IsPGroup 3 H₃ := IsPGroup.of_card (n := 1) (by rw [hH₃_card, pow_one])
    have hall_eq : ∀ Q : Sylow 3 G, (Q : Subgroup G) = H₃ := fun Q ↦ by
      have hfixQ : Q ∈ MulAction.fixedPoints H₃ (Sylow 3 G) := fun g ↦
        Equiv.congr_fun ((Subgroup.zpowers_le.mpr x.property) g.property) Q
      have hleQ : H₃ ≤ (Q : Subgroup G) := hH₃_p.sylow_mem_fixedPoints_iff.mp hfixQ
      have hQ_card : Nat.card Q = 3 :=
        (Nat.card_congr (P₀.equiv Q).toEquiv.symm).trans hP₀_card
      exact (Subgroup.eq_of_le_of_card_ge hleQ (by rw [hQ_card, hH₃_card])).symm
    have hsub : Subsingleton (Sylow 3 G) :=
      ⟨fun Q₁ Q₂ ↦ Sylow.ext ((hall_eq Q₁).trans (hall_eq Q₂).symm)⟩
    have hnt : Nontrivial (Sylow 3 G) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hsyl]; decide)
    obtain ⟨Q₁, Q₂, hne⟩ := hnt
    exact hne (Subsingleton.elim Q₁ Q₂)
  have hn2_K : Nat.card K ≠ 2 := by
    intro hK2
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 ⟨1, by omega⟩
    have hzG : orderOf (z : G) = 2 := by rw [Subgroup.orderOf_coe, hz]
    have hz_ne1 : (z : G) ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hzG; omega
    have hz_cent : (z : G) ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]; intro g
      have hconj_mem : g * (z : G) * g⁻¹ ∈ K := hK_norm.conj_mem _ z.property g
      have hconj_ne1 : g * (z : G) * g⁻¹ ≠ 1 := fun h1 ↦ hz_ne1 <| by
        calc (z : G) = g⁻¹ * (g * (z : G) * g⁻¹) * g := by group
          _ = 1 := by rw [h1]; group
      have hz_gen : Subgroup.zpowers z = ⊤ :=
        Subgroup.eq_of_le_of_card_ge le_top (by rw [Nat.card_zpowers, hz, Subgroup.card_top, hK2])
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
        (show (⟨g * (z : G) * g⁻¹, hconj_mem⟩ : K) ∈ Subgroup.zpowers z by rw [hz_gen]; trivial)
      have hmod : z ^ n = z ^ (n % (2 : ℤ)) := by
        rw [← zpow_mod_orderOf, hz]; rfl
      rw [hmod] at hn
      rcases Int.emod_two_eq_zero_or_one n with hm0 | hm1
      · rw [hm0, zpow_zero] at hn
        exact absurd (congrArg Subtype.val hn).symm hconj_ne1
      · rw [hm1, zpow_one] at hn
        have hEq : (z : G) = g * (z : G) * g⁻¹ := congrArg Subtype.val hn
        calc g * (z : G) = (g * (z : G) * g⁻¹) * g := by group
          _ = (z : G) * g := by rw [← hEq]
    exact hcent (z : G) hzG hz_cent
  have hK1 : Nat.card K = 1 := by
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hle6 : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hK_dvd6
    interval_cases Nat.card K <;>
      first | rfl | exact absurd rfl hn2_K | (exfalso; revert hK_dvd6 hn3_K; decide)
  have hφ₀_inj : Function.Injective φ₀ :=
    (MonoidHom.ker_eq_bot_iff φ₀).mp (eq_bot_of_natCard_eq_one K hK1)
  let e : Sylow 3 G ≃ Fin 4 := Finite.equivFinOfCardEq hsyl
  let ψ : G →* Equiv.Perm (Fin 4) := e.permCongrHom.toMonoidHom.comp φ₀
  have hψ_inj : Function.Injective ψ := e.permCongrHom.injective.comp hφ₀_inj
  have hψ_bij : Function.Bijective ψ := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    refine (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_perm, Fintype.card_fin]; decide
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩

private lemma not_commute_of_prime_orders {G : Type*} [Group G]
    (hord : ∀ g : G, g ≠ 1 → orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    {x y : G} (hcomm : Commute x y) {p q : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hq : q = 2 ∨ q = 3 ∨ q = 5) (hpq : p ≠ q)
    (hx : orderOf x = p) (hy : orderOf y = q) : False := by
  have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
    rw [hx, hy]
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | decide
  have hmul_ord : orderOf (x * y) = p * q := by
    rw [← hx, ← hy]; exact hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
  have hgt5 : 5 < orderOf (x * y) := by
    rw [hmul_ord]
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | omega
  have hne1 : x * y ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hgt5; omega
  rcases hord (x * y) hne1 with h2 | h3 | h5 <;> omega

private lemma card_orderOf_prime_sylow {G : Type*} [Group G] [Finite G]
    (p : ℕ) [hp : Fact p.Prime] (hSyl_card : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card {g : G // orderOf g = p} = Nat.card (Sylow p G) * (p - 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  have hfact : (Nat.card G).factorization p = 1 := by
    let P₀ : Sylow p G := Classical.arbitrary (Sylow p G)
    have h1 := P₀.card_eq_multiplicity
    rw [hSyl_card P₀] at h1
    exact Nat.pow_right_injective hp.out.one_lt ((pow_one p).trans h1).symm
  let S := {g : G // orderOf g = p}
  let T := Σ P : Sylow p G, ↥((Finset.univ : Finset P).erase 1)
  have hequiv : S ≃ T :=
    { toFun := fun ⟨g, hgp⟩ ↦
        let P : Sylow p G := Sylow.ofCard (Subgroup.zpowers g)
          (by rw [Nat.card_zpowers, hgp, hfact, pow_one])
        ⟨P, ⟨⟨g, Subgroup.mem_zpowers g⟩, Finset.mem_erase.mpr
          ⟨fun h1 ↦ hp.out.ne_one <| by
              have hg1 : g = 1 := congrArg Subtype.val h1
              rw [hg1, orderOf_one] at hgp
              exact hgp.symm,
            Finset.mem_univ _⟩⟩⟩
      invFun := fun ⟨P, ⟨g, hg1⟩⟩ ↦ ⟨g.val, by
        have hdvd : orderOf g ∣ p := by
          have hd := orderOf_dvd_natCard g; rwa [hSyl_card P] at hd
        rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) (Finset.mem_erase.mp hg1).1
        · rw [Subgroup.orderOf_coe, hp_eq]⟩
      left_inv := fun ⟨g, _⟩ ↦ rfl
      right_inv := fun ⟨P, ⟨g, hg1⟩⟩ ↦ by
        have hdvd : orderOf g ∣ p := by
          have hd := orderOf_dvd_natCard g; rwa [hSyl_card P] at hd
        have hgp : orderOf (g : G) = p := by
          rw [Subgroup.orderOf_coe]
          exact (hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left
            fun h1 ↦ (Finset.mem_erase.mp hg1).1 (orderOf_eq_one_iff.mp h1)
        have hcard_zp :
            Nat.card (Subgroup.zpowers (g : G)) = p ^ (Nat.card G).factorization p := by
          rw [Nat.card_zpowers, hgp, hfact, pow_one]
        have hP_eq : Sylow.ofCard (Subgroup.zpowers (g : G)) hcard_zp = P := by
          apply Sylow.ext
          refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.property) ?_
          change Nat.card P ≤ Nat.card (Subgroup.zpowers (g : G))
          rw [Nat.card_zpowers, hgp, hSyl_card P]
        refine Sigma.ext hP_eq ?_
        have hheq : ∀ (Q₁ Q₂ : Sylow p G) (_ : Q₁ = Q₂)
            (a : ↥((Finset.univ : Finset Q₁).erase 1))
            (b : ↥((Finset.univ : Finset Q₂).erase 1)),
            (a.val : G) = (b.val : G) → HEq a b := by
          rintro Q _ rfl a b hab
          exact heq_of_eq (Subtype.ext (Subtype.ext hab))
        exact hheq _ _ hP_eq _ _ rfl }
  calc Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
    _ = Fintype.card T := Fintype.card_congr hequiv
    _ = ∑ P : Sylow p G, Fintype.card ↥((Finset.univ : Finset P).erase 1) := Fintype.card_sigma
    _ = ∑ _P : Sylow p G, (p - 1) := Finset.sum_congr rfl fun P _ ↦ by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hSyl_card P]
    _ = Nat.card (Sylow p G) * (p - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

private lemma not_dvd_normalizer_prime_sylow {G : Type*} [Group G] [Finite G]
    (hord : ∀ g : G, g ≠ 1 → orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp_mem : p = 2 ∨ p = 3 ∨ p = 5) (hq_mem : q = 2 ∨ q = 3 ∨ q = 5) (hpq : p ≠ q)
    (P : Sylow p G) (hP_card : Nat.card P = p) (hq_ndvd : ¬ q ∣ Nat.totient p) :
    ¬ q ∣ Nat.card (Subgroup.normalizer (P : Set G)) := by
  intro hqdvd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.normalizer (P : Set G)) q hqdvd
  have hgG : orderOf (g : G) = q := by rw [Subgroup.orderOf_coe, hg]
  have hP_cyc : IsCyclic P := isCyclic_of_prime_card hP_card
  let φ : Subgroup.normalizer (P : Set G) →* MulAut P :=
    { toFun := fun n ↦
        { toFun := fun x ↦ ⟨(n : G) * x.val * (n : G)⁻¹,
            (Subgroup.mem_normalizer_iff.mp n.property x.val).mp x.property⟩
          invFun := fun x ↦ ⟨(n : G)⁻¹ * x.val * (n : G), by
            have hinv := (Subgroup.normalizer (P : Set G)).inv_mem n.property
            simpa using (Subgroup.mem_normalizer_iff.mp hinv x.val).mp x.property⟩
          left_inv := fun x ↦ Subtype.ext (by dsimp only; group)
          right_inv := fun x ↦ Subtype.ext (by dsimp only; group)
          map_mul' := fun x y ↦ Subtype.ext (by dsimp only [Subgroup.coe_mul]; group) }
      map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by simp)
      map_mul' := fun a b ↦ MulEquiv.ext fun x ↦ Subtype.ext (by
        change ((a * b : Subgroup.normalizer (P : Set G)) : G) * x.val *
            ((a * b : Subgroup.normalizer (P : Set G)) : G)⁻¹ =
          (a : G) * ((b : G) * x.val * (b : G)⁻¹) * (a : G)⁻¹
        simp only [Subgroup.coe_mul]; group) }
  have hφg_pow : (φ g) ^ q = 1 := by
    rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hφg1 : φ g = 1 := by
    rcases hq.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hφg_pow) with h1 | hq_eq
    · exact orderOf_eq_one_iff.mp h1
    · exfalso
      have hdvd_aut : orderOf (φ g) ∣ Nat.card (MulAut P) := orderOf_dvd_natCard (φ g)
      rw [hq_eq, IsCyclic.card_mulAut P, hP_card] at hdvd_aut
      exact hq_ndvd hdvd_aut
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card' (G := P) p ⟨1, by rw [hP_card, mul_one]⟩
  have hx₀G : orderOf (x₀ : G) = p := by rw [Subgroup.orderOf_coe, hx₀]
  have hfix_x₀ : (g : G) * x₀.val * (g : G)⁻¹ = x₀.val :=
    congrArg Subtype.val (MulEquiv.congr_fun hφg1 x₀)
  exact not_commute_of_prime_orders hord (mul_inv_eq_iff_eq_mul.mp hfix_x₀)
    hq_mem hp_mem hpq.symm hgG hx₀G

/-- **Icosahedral recognition (`A_5`).** If a finite group `G` of cardinality `60` has the property
that every nontrivial element has prime order `2`, `3`, or `5`, then
`G ≃* alternatingGroup (Fin 5)`. -/
theorem mulEquiv_alternating_fin_five_of_card_sixty_prime_orders {G : Type*} [Group G]
    [Finite G] (hcard : Nat.card G = 60)
    (hord : ∀ g : G, g ≠ 1 → orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hSyl5_card : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P ↦ by
    rw [P.card_eq_multiplicity, hcard]
    have hf : (60 : ℕ).factorization 5 = 1 := by
      rw [show (60 : ℕ) = 5 ^ 1 * 12 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_five, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rw [hf, pow_one]
  have hSyl3_card : ∀ P : Sylow 3 G, Nat.card P = 3 := fun P ↦ by
    rw [P.card_eq_multiplicity, hcard]
    have hf : (60 : ℕ).factorization 3 = 1 := by
      rw [show (60 : ℕ) = 3 ^ 1 * 20 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rw [hf, pow_one]
  have hn5 : Nat.card (Sylow 5 G) = 6 := by
    let P₅ : Sylow 5 G := Classical.arbitrary (Sylow 5 G)
    have hidx5 : (P₅ : Subgroup G).index = 12 := by
      have hm := (P₅ : Subgroup G).card_mul_index; rw [hSyl5_card P₅, hcard] at hm; omega
    have hdvd12 : Nat.card (Sylow 5 G) ∣ 12 := hidx5 ▸ P₅.card_dvd_index
    have hmod5 : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
    have hpos5 : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    have hle12 : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd12
    have hne1 : Nat.card (Sylow 5 G) ≠ 1 := fun h1 ↦ by
      have hm := (Subgroup.normalizer (P₅ : Set G)).card_mul_index
      rw [← P₅.card_eq_index_normalizer, h1, mul_one, hcard] at hm
      exact not_dvd_normalizer_prime_sylow hord (p := 5) (q := 3)
        (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by decide) P₅ (hSyl5_card P₅)
        (by decide) ⟨20, hm⟩
    interval_cases Nat.card (Sylow 5 G) <;>
      first | rfl | exact absurd rfl hne1 | (exfalso; revert hdvd12 hmod5; decide)
  have hn3 : Nat.card (Sylow 3 G) = 10 := by
    let P₃ : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
    have hidx3 : (P₃ : Subgroup G).index = 20 := by
      have hm := (P₃ : Subgroup G).card_mul_index; rw [hSyl3_card P₃, hcard] at hm; omega
    have hdvd20 : Nat.card (Sylow 3 G) ∣ 20 := hidx3 ▸ P₃.card_dvd_index
    have hmod3 : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have hpos3 : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    have hle20 : Nat.card (Sylow 3 G) ≤ 20 := Nat.le_of_dvd (by decide) hdvd20
    have hn5N := not_dvd_normalizer_prime_sylow hord (p := 3) (q := 5)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) P₃ (hSyl3_card P₃) (by decide)
    have hne1 : Nat.card (Sylow 3 G) ≠ 1 := fun h1 ↦ by
      have hm := (Subgroup.normalizer (P₃ : Set G)).card_mul_index
      rw [← P₃.card_eq_index_normalizer, h1, mul_one, hcard] at hm
      exact hn5N ⟨12, hm⟩
    have hne4 : Nat.card (Sylow 3 G) ≠ 4 := fun h4 ↦ by
      have hm := (Subgroup.normalizer (P₃ : Set G)).card_mul_index
      rw [← P₃.card_eq_index_normalizer, h4, hcard] at hm
      exact hn5N ⟨3, by omega⟩
    interval_cases Nat.card (Sylow 3 G) <;>
      first | rfl | exact absurd rfl hne1 | exact absurd rfl hne4 |
        (exfalso; revert hdvd20 hmod3; decide)
  let S₂ := Finset.univ.filter fun g : G ↦ orderOf g = 2
  let S₃ := Finset.univ.filter fun g : G ↦ orderOf g = 3
  let S₅ := Finset.univ.filter fun g : G ↦ orderOf g = 5
  have hcnt5 : S₅.card = 24 := by
    have hc := card_orderOf_prime_sylow 5 hSyl5_card
    rw [hn5, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact hc
  have hcnt3 : S₃.card = 20 := by
    have hc := card_orderOf_prime_sylow 3 hSyl3_card
    rw [hn3, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact hc
  have hcnt2 : S₂.card = 15 := by
    have hunion : ({1} : Finset G) ∪ (S₂ ∪ (S₃ ∪ S₅)) = Finset.univ := by
      ext g
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, S₂, S₃, S₅]
      exact if hg1 : g = 1 then Or.inl hg1 else Or.inr (hord g hg1)
    have hd1 : _root_.Disjoint ({1} : Finset G) (S₂ ∪ (S₃ ∪ S₅)) := by
      rw [Finset.disjoint_singleton_left]; simp [S₂, S₃, S₅]
    have hd2 : _root_.Disjoint S₂ (S₃ ∪ S₅) := Finset.disjoint_left.mpr fun g hg2 hg35 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, S₂, S₃, S₅] at hg2 hg35
      rcases hg35 with hg3 | hg5 <;> omega
    have hd3 : _root_.Disjoint S₃ S₅ := Finset.disjoint_left.mpr fun g hg3 hg5 ↦ by
      simp only [Finset.mem_filter, S₃, S₅] at hg3 hg5; omega
    have hsum : (Finset.univ : Finset G).card = 1 + (S₂.card + (S₃.card + S₅.card)) := by
      rw [← hunion, Finset.card_union_of_disjoint hd1, Finset.card_singleton,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, hcnt3, hcnt5] at hsum; omega
  have hSyl2_card : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P ↦ by
    rw [P.card_eq_multiplicity, hcard]
    have hf : (60 : ℕ).factorization 2 = 2 := by
      rw [show (60 : ℕ) = 2 ^ 2 * 15 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rw [hf]; decide
  have hord2_of_mem_syl2 : ∀ (P : Sylow 2 G) {z : G}, z ∈ P → z ≠ 1 → orderOf z = 2 := by
    intro P z hzP hz1
    have hdvd4 : orderOf z ∣ 4 := by
      have h : orderOf (⟨z, hzP⟩ : (P : Subgroup G)) ∣ Nat.card (P : Subgroup G) :=
        orderOf_dvd_natCard (⟨z, hzP⟩ : (P : Subgroup G))
      rwa [hSyl2_card P, ← Subgroup.orderOf_coe] at h
    rcases hord z hz1 with h2 | h3 | h5
    · exact h2
    · exfalso; revert hdvd4; rw [h3]; decide
    · exfalso; revert hdvd4; rw [h5]; decide
  have hSyl2_eq_cent : ∀ (P : Sylow 2 G) {z : G}, z ∈ P → z ≠ 1 →
      (P : Subgroup G) = Subgroup.centralizer ({z} : Set G) := by
    intro P z hzP hz1
    have hexp2 : Monoid.exponent P = 2 := by
      apply Nat.dvd_antisymm
      · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
        by_cases hx1 : x = 1
        · rw [hx1, one_pow]
        · have hx2 : orderOf x = 2 := by
            rw [← Subgroup.orderOf_coe]
            exact hord2_of_mem_syl2 P x.property fun h ↦ hx1 (Subtype.ext h)
          have h := pow_orderOf_eq_one x
          rwa [hx2] at h
      · have hz_ord : orderOf (⟨z, hzP⟩ : P) = 2 := by
          rw [← Subgroup.orderOf_coe]; exact hord2_of_mem_syl2 P hzP hz1
        have h := Monoid.order_dvd_exponent (⟨z, hzP⟩ : P)
        rwa [hz_ord] at h
    have hP_comm : ∀ a b : P, a * b = b * a := mul_comm_of_exponent_two hexp2
    have hP_le : (P : Subgroup G) ≤ Subgroup.centralizer ({z} : Set G) := fun g hg ↦
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hP_comm ⟨z, hzP⟩ ⟨g, hg⟩)
    set Cz := Subgroup.centralizer ({z} : Set G)
    have hz2 : orderOf z = 2 := hord2_of_mem_syl2 P hzP hz1
    have hn3_Cz : ¬ 3 ∣ Nat.card Cz := fun hd3 ↦ by
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Cz) 3 hd3
      exact not_commute_of_prime_orders hord (Subgroup.mem_centralizer_iff.mp y.property z rfl)
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) hz2 (by rw [Subgroup.orderOf_coe, hy])
    have hn5_Cz : ¬ 5 ∣ Nat.card Cz := fun hd5 ↦ by
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Cz) 5 hd5
      exact not_commute_of_prime_orders hord (Subgroup.mem_centralizer_iff.mp y.property z rfl)
        (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) hz2 (by rw [Subgroup.orderOf_coe, hy])
    have hdvd60 : Nat.card Cz ∣ 60 := hcard ▸ Cz.card_subgroup_dvd_card
    have h4_dvd_Cz : 4 ∣ Nat.card Cz := by
      rw [← hSyl2_card P, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    have hCz_card : Nat.card Cz = 4 := by
      obtain ⟨c, hc⟩ := h4_dvd_Cz
      have hpos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hc; exact Nat.card_pos.ne' hc
      have hle15 : c ≤ 15 := by
        have hle60 : Nat.card Cz ≤ 60 := Nat.le_of_dvd (by decide) hdvd60; omega
      interval_cases c <;>
        first | omega | (exfalso; revert hdvd60 hn3_Cz hn5_Cz; rw [hc]; decide)
    exact Subgroup.eq_of_le_of_card_ge hP_le (by rw [hCz_card, hSyl2_card P])
  have hn2 : Nat.card (Sylow 2 G) = 5 := by
    let _ : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
    let T₂ := Σ P : Sylow 2 G, ↥((Finset.univ : Finset P).erase 1)
    let f : T₂ → S₂ := fun ⟨P, ⟨z, hz1⟩⟩ ↦ ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hord2_of_mem_syl2 P z.property fun h ↦ (Finset.mem_erase.mp hz1).1 (Subtype.ext h)⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨P₁, ⟨z₁, hz₁⟩⟩ ⟨P₂, ⟨z₂, hz₂⟩⟩ hEq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · have hz_eq : (z₁ : G) = (z₂ : G) := congrArg Subtype.val hEq
        have hz₁_ne : (z₁ : G) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hz₁).1 (Subtype.ext h)
        have hP_eq : P₁ = P₂ := Sylow.ext <|
          (hSyl2_eq_cent P₁ z₁.property hz₁_ne).trans
            (hz_eq ▸ (hSyl2_eq_cent P₂ z₂.property (hz_eq ▸ hz₁_ne)).symm)
        subst hP_eq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hz_eq)))
      · have hz2 : orderOf z = 2 := (Finset.mem_filter.mp hz).2
        obtain ⟨P, hle⟩ :=
          (IsPGroup.of_card (G := Subgroup.zpowers z) (n := 1)
            (by rw [Nat.card_zpowers, hz2, pow_one])).exists_le_sylow
        refine ⟨⟨P, ⟨⟨z, hle (Subgroup.mem_zpowers z)⟩, Finset.mem_erase.mpr
          ⟨fun h1 ↦ by
              have hz1 : z = 1 := congrArg Subtype.val h1
              rw [hz1, orderOf_one] at hz2; omega,
            Finset.mem_univ _⟩⟩⟩, rfl⟩
    have hcard_eq : Fintype.card T₂ = S₂.card := by
      rw [← Fintype.card_coe S₂]; exact Fintype.card_of_bijective hf_bij
    have hT₂_sum : Fintype.card T₂ = Nat.card (Sylow 2 G) * 3 := by
      calc Fintype.card T₂
          = ∑ P : Sylow 2 G, Fintype.card ↥((Finset.univ : Finset P).erase 1) :=
              Fintype.card_sigma
        _ = ∑ _P : Sylow 2 G, 3 := Finset.sum_congr rfl fun P _ ↦ by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ← Nat.card_eq_fintype_card, hSyl2_card P]
        _ = Nat.card (Sylow 2 G) * 3 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    omega
  let φ₀ : G →* Equiv.Perm (Sylow 2 G) := MulAction.toPermHom G (Sylow 2 G)
  set K := φ₀.ker
  have hK_norm : K.Normal := φ₀.normal_ker
  let P₀ : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have hN_card : Nat.card (Subgroup.normalizer (P₀ : Set G)) = 12 := by
    have hm := (Subgroup.normalizer (P₀ : Set G)).card_mul_index
    rw [← P₀.card_eq_index_normalizer, hn2, hcard] at hm; omega
  have hK_le_N : K ≤ Subgroup.normalizer (P₀ : Set G) := fun g hg ↦
    Sylow.smul_eq_iff_mem_normalizer.mp (Equiv.congr_fun hg P₀)
  have hK_dvd12 : Nat.card K ∣ 12 := by
    rw [← hN_card, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le_N).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  have hn2_K : ¬ 2 ∣ Nat.card K := by
    intro hd2
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 hd2
    have hzG : orderOf (z : G) = 2 := by rw [Subgroup.orderOf_coe, hz]
    have hz1 : (z : G) ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hzG; omega
    let H₂ : Subgroup G := Subgroup.zpowers (z : G)
    have hH₂_p : IsPGroup 2 H₂ := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hzG, pow_one])
    have hall : ∀ Q : Sylow 2 G, (Q : Subgroup G) = Subgroup.centralizer ({(z : G)} : Set G) :=
      fun Q ↦ hSyl2_eq_cent Q
        ((hH₂_p.sylow_mem_fixedPoints_iff.mp fun g ↦
          Equiv.congr_fun ((Subgroup.zpowers_le.mpr z.property) g.property) Q)
            (Subgroup.mem_zpowers (z : G)))
        hz1
    have hsub : Subsingleton (Sylow 2 G) :=
      ⟨fun Q₁ Q₂ ↦ Sylow.ext ((hall Q₁).trans (hall Q₂).symm)⟩
    obtain ⟨Q₁, Q₂, hne⟩ := Finite.one_lt_card_iff_nontrivial.mp (by rw [hn2]; decide)
    exact hne (Subsingleton.elim Q₁ Q₂)
  have hn3_K : ¬ 3 ∣ Nat.card K := by
    intro hd3
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 hd3
    have hxG : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    have hfact3 : (Nat.card G).factorization 3 = 1 := by
      rw [hcard, show (60 : ℕ) = 3 ^ 1 * 20 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    let Q₀ : Sylow 3 G := Sylow.ofCard (Subgroup.zpowers (x : G))
      (by rw [Nat.card_zpowers, hxG, hfact3, pow_one])
    have hQ₀_le_K : (Q₀ : Subgroup G) ≤ K := Subgroup.zpowers_le.mpr x.property
    have hS₃_sub : S₃ ⊆ Finset.univ.filter fun g : G ↦ g ∈ K := fun g hg ↦ by
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      let Q : Sylow 3 G := Sylow.ofCard (Subgroup.zpowers g)
        (by rw [Nat.card_zpowers, hg.2, hfact3, pow_one])
      obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G Q₀ Q
      have hgQ : g ∈ (Q : Set G) := Subgroup.mem_zpowers g
      rw [← hc, Sylow.coe_smul] at hgQ
      obtain ⟨y, hy, rfl⟩ := hgQ
      exact hK_norm.conj_mem y (hQ₀_le_K hy) c
    have h20_le : 20 ≤ Nat.card K := by
      rw [← hcnt3, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_le_card hS₃_sub
    have hle12 : Nat.card K ≤ 12 := Nat.le_of_dvd (by decide) hK_dvd12
    omega
  have hK1 : Nat.card K = 1 := by
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hle12 : Nat.card K ≤ 12 := Nat.le_of_dvd (by decide) hK_dvd12
    interval_cases Nat.card K <;>
      first | rfl | (exfalso; revert hK_dvd12 hn2_K hn3_K; decide)
  have hφ₀_inj : Function.Injective φ₀ :=
    (MonoidHom.ker_eq_bot_iff φ₀).mp (eq_bot_of_natCard_eq_one K hK1)
  let e : Sylow 2 G ≃ Fin 5 := Finite.equivFinOfCardEq hn2
  let ψ : G →* Equiv.Perm (Fin 5) := e.permCongrHom.toMonoidHom.comp φ₀
  have hψ_inj : Function.Injective ψ := e.permCongrHom.injective.comp hφ₀_inj
  let eG := mulEquivRangeOfInjective ψ hψ_inj
  obtain ⟨eA⟩ := Subgroup.mulEquiv_alternating_fin_five_of_card_sixty ψ.range
    (by rw [← Nat.card_congr eG.toEquiv, hcard])
  exact ⟨eG.trans eA⟩

end PlatonicRecognition

end Equiv.Perm

end
