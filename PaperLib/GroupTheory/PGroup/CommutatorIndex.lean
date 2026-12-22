module

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Taussky's Abelianization Index Criterion for Maximal-Class $2$-Groups

Olga Taussky proved in 1937 that a finite $2$-group $G$ of order $2^n$ ($n \ge 3$) has maximal
nilpotency class if and only if its commutator subgroup $[G, G]$ has index $4$ in $G$ (i.e., its
abelianization $G / [G, G]$ has order $4$). Since every maximal-class $2$-group already satisfies
$[G : [G, G]] = 4$ by `IsMaximalClassPGroup.index_commutator`, the substantive content of
Taussky's criterion is the converse implication.

Building on `PaperLib.GroupTheory.PGroup.MaximalClass` and
`PaperLib.GroupTheory.PGroup.MaximalClassTwo`, we prove:

1. **Taussky's commutator-index criterion** (`IsMaximalClassPGroup.of_index_commutator_eq_four`
   and `IsMaximalClassPGroup.two_iff_index_commutator_eq_four`): by induction on $n \ge 3$,
   descending along a central order-$2$ subgroup $K \le Z(G) \cap [G, G]$ produces an abelian
   index-$2$ normal subgroup $M \trianglelefteq G$ whose commutator-map kernel equals
   $Z(G) \cap M = Z(G)$ of order $2$, forcing $\mathrm{cl}(G) = n - 1$.
2. **Concrete positive, separation, and sharpness witnesses**: $[G : [G, G]] = 4$ holds on
   `DihedralGroup 4`, `QuaternionGroup 2`, and `SemidihedralGroup 0`, fails on the order-$16$
   modular separation group `ModularMaximalCyclicGroup 2 1`, and holds on the Klein four-group
   `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` of order $4 < 8$, proving sharpness of the
   hypothesis $3 \le n$.

## Main declarations

* `IsMaximalClassPGroup.of_index_commutator_eq_four`: converse commutator-index criterion for
  $|G| = 2^n$ ($n \ge 3$).
* `IsMaximalClassPGroup.two_iff_index_commutator_eq_four`: Taussky's abelianization
  characterization `IsMaximalClassPGroup 2 G ↔ (commutator G).index = 4`.
* `IsMaximalClassPGroup.index_commutator_dihedralGroup_four`,
  `IsMaximalClassPGroup.index_commutator_quaternionGroup_two`,
  `IsMaximalClassPGroup.index_commutator_semidihedralGroup_zero`,
  `IsMaximalClassPGroup.index_commutator_modular_two_one_ne_four`,
  `IsMaximalClassPGroup.index_commutator_kleinFour`: positive, separation, and $n \ge 3$
  sharpness witnesses.

## References

* Iulia Cătălina Pleşca, Marius Tărnăuceanu, *Finite groups with integer harmonic mean of
  element orders*, arXiv:2310.00181 (2023) (source licensed under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

namespace IsMaximalClassPGroup

section CommutatorIndex

private lemma of_index_commutator_eq_four_aux :
    ∀ n : ℕ, 3 ≤ n → ∀ (G : Type*) [Group G],
      Nat.card G = 2 ^ n → (commutator G).index = 4 → IsMaximalClassPGroup 2 G := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn G _ hcard hidx
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    have hG2 : IsPGroup 2 G := IsPGroup.of_card hcard
    have hcomm_card : Nat.card (commutator G) = 2 ^ (m - 1) := by
      have hmul := (commutator G).card_mul_index
      rw [hidx, hcard, show 2 ^ (m + 1) = 2 ^ (m - 1) * 4 by
        conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
        norm_num] at hmul
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hmul
    have hnc : ¬ IsMulCommutative G := by
      intro hcomm
      have hbot : commutator G = ⊥ := by
        rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro x _ y _
        exact (mul_comm' x y).symm
      rw [hbot, Subgroup.card_bot] at hcomm_card
      have h2 : 2 ≤ 2 ^ (m - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 1)
      omega
    by_cases hm : m = 2
    · subst hm
      exact (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr hnc
    · have hm3 : 3 ≤ m := by omega
      have hcomm_ne : commutator G ≠ ⊥ := by
        intro hbot; rw [hbot, Subgroup.card_bot] at hcomm_card
        have h2 : 2 ≤ 2 ^ (m - 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 1)
        omega
      obtain ⟨z, ⟨hzG', hzZ⟩, hord_z⟩ :=
        hG2.exists_mem_inf_center_orderOf_eq_prime (N := commutator G) hcomm_ne
      let K : Subgroup G := Subgroup.zpowers z
      have hKZ : K ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hzZ
      have hKG' : K ≤ commutator G := Subgroup.zpowers_le.mpr hzG'
      have hKnorm : K.Normal := Subgroup.normal_of_le_center hKZ
      have hKcard : Nat.card K = 2 := by rw [Nat.card_zpowers, hord_z]
      have hQcard : Nat.card (G ⧸ K) = 2 ^ m := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
        rw [hcard, hKcard, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul.symm
      have hQcomm_map : commutator (G ⧸ K) = (commutator G).map (QuotientGroup.mk' K) := by
        rw [_root_.commutator_def, _root_.commutator_def,
          ← Subgroup.map_top_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K),
          Subgroup.map_commutator]
      have hQidx : (commutator (G ⧸ K)).index = 4 := by
        rw [hQcomm_map, Subgroup.index_eq_card]
        have hcomap : ((commutator G).map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) =
            commutator G := Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])
        have hrel := Subgroup.index_comap_of_surjective ((commutator G).map (QuotientGroup.mk' K))
          (QuotientGroup.mk'_surjective K)
        rw [hcomap, hidx, Subgroup.index_eq_card] at hrel
        exact hrel.symm
      have hQmax : IsMaximalClassPGroup 2 (G ⧸ K) := ih hm3 (G ⧸ K) hQcard hQidx
      obtain ⟨C, hCcyc, hCidx⟩ := hQmax.exists_isCyclic_index_eq_two
      let f := QuotientGroup.mk' K
      let M : Subgroup G := C.comap f
      have hMidx : M.index = 2 := by
        rw [Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective K), hCidx]
      have hMnorm : M.Normal := Subgroup.normal_of_index_eq_two hMidx
      have hMcard : Nat.card M = 2 ^ m := by
        have hmul := M.card_mul_index
        rw [hMidx, hcard, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
      let gM : M →* C := (f.comp M.subtype).codRestrict C fun x ↦ x.property
      have hgM_ker : gM.ker ≤ Subgroup.center M := by
        intro ⟨x, hx⟩ hker
        have hfx : f x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hker)
        have hxZ : x ∈ Subgroup.center G := hKZ ((QuotientGroup.eq_one_iff x).mp hfx)
        rw [Subgroup.mem_center_iff]
        intro ⟨y, _⟩
        exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y)
      have hMcomm : IsMulCommutative M :=
        gM.isMulCommutative_of_isCyclic_of_ker_le_center hgM_ker
      have hcommM : ∀ {x y : G}, x ∈ M → y ∈ M → x * y = y * x := fun {x y} hx hy ↦
        congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : M) ⟨y, hy⟩)
      have hcoset_of_notMem : ∀ {u : G}, u ∉ M → ∀ g : G, g ∈ M ∨ ∃ x ∈ M, g = x * u := by
        classical
        intro u hu g
        by_cases hg : g ∈ M
        · exact Or.inl hg
        · right
          have hcardQ : Nat.card (G ⧸ M) = 2 := M.index_eq_card.symm.trans hMidx
          have hgu : QuotientGroup.mk' M g = QuotientGroup.mk' M u := by
            have hne_g : QuotientGroup.mk' M g ≠ 1 := fun h1 ↦
              hg ((QuotientGroup.eq_one_iff g).mp h1)
            have hne_u : QuotientGroup.mk' M u ≠ 1 := fun h1 ↦
              hu ((QuotientGroup.eq_one_iff u).mp h1)
            by_contra hne
            have h3 : 3 ≤ Nat.card (G ⧸ M) := by
              let _ := Fintype.ofFinite (G ⧸ M)
              rw [Nat.card_eq_fintype_card]
              have hsub : ({1, QuotientGroup.mk' M g, QuotientGroup.mk' M u} :
                  Finset (G ⧸ M)).card ≤ Fintype.card (G ⧸ M) := Finset.card_le_univ _
              have hcard3 : ({1, QuotientGroup.mk' M g, QuotientGroup.mk' M u} :
                  Finset (G ⧸ M)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hne_g.symm, hne_u.symm⟩
              omega
            omega
          have hmem : g * u⁻¹ ∈ M := by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' M (g * u⁻¹) = 1
            rw [map_mul, map_inv, hgu, mul_inv_cancel]
          exact ⟨g * u⁻¹, hmem, by group⟩
      obtain ⟨b, hb⟩ : ∃ b : G, b ∉ M := by
        by_contra hall; push Not at hall
        have htop : M = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
        rw [htop, Subgroup.index_top] at hMidx
        omega
      let ψ : M →* G :=
        { toFun := fun x ↦ (x : G)⁻¹ * (b⁻¹ * (x : G) * b)
          map_one' := by simp
          map_mul' := fun x y ↦ by
            have hbx : b⁻¹ * (x : G) * b ∈ M := hMnorm.conj_mem' x.val x.property b
            have hcomm1 : (y : G)⁻¹ * (x : G)⁻¹ = (x : G)⁻¹ * (y : G)⁻¹ :=
              hcommM (M.inv_mem y.property) (M.inv_mem x.property)
            have hcomm2 : (y : G)⁻¹ * (b⁻¹ * (x : G) * b) = (b⁻¹ * (x : G) * b) * (y : G)⁻¹ :=
              hcommM (M.inv_mem y.property) hbx
            calc ((x * y : M) : G)⁻¹ * (b⁻¹ * ((x * y : M) : G) * b)
                = ((y : G)⁻¹ * (x : G)⁻¹) * ((b⁻¹ * (x : G) * b) * (b⁻¹ * (y : G) * b)) := by
                  simp only [Subgroup.coe_mul, mul_inv_rev]; group
              _ = (x : G)⁻¹ * ((y : G)⁻¹ * (b⁻¹ * (x : G) * b)) * (b⁻¹ * (y : G) * b) := by
                  rw [hcomm1]; group
              _ = (x : G)⁻¹ * ((b⁻¹ * (x : G) * b) * (y : G)⁻¹) * (b⁻¹ * (y : G) * b) := by
                  rw [hcomm2]
              _ = ((x : G)⁻¹ * (b⁻¹ * (x : G) * b)) * ((y : G)⁻¹ * (b⁻¹ * (y : G) * b)) := by
                  group }
      have hψ_range_le : ψ.range ≤ commutator G := by
        rintro _ ⟨x, rfl⟩
        change (x : G)⁻¹ * (b⁻¹ * (x : G) * b) ∈ commutator G
        have : (x : G)⁻¹ * (b⁻¹ * (x : G) * b) = ⁅(x : G)⁻¹, b⁻¹⁆ := by
          rw [commutatorElement_def]; group
        rw [this]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hψ_range_norm : ψ.range.Normal := by
        have hconj_M : ∀ y ∈ M, ∀ x : M, y * ψ x * y⁻¹ = ψ x := fun y hy x ↦ by
          have hψM : ψ x ∈ M :=
              M.mul_mem (M.inv_mem x.property) (hMnorm.conj_mem' x.val x.property b)
          exact mul_inv_eq_iff_eq_mul.mpr (hcommM hy hψM)
        have hconj_b : ∀ x : M, b * ψ x * b⁻¹ ∈ ψ.range := fun x ↦ by
          refine ⟨⟨b * (x : G) * b⁻¹, hMnorm.conj_mem x.val x.property b⟩, ?_⟩
          change (b * (x : G) * b⁻¹)⁻¹ * (b⁻¹ * (b * (x : G) * b⁻¹) * b) =
            b * ((x : G)⁻¹ * (b⁻¹ * (x : G) * b)) * b⁻¹
          group
        refine ⟨fun u hu g ↦ ?_⟩
        obtain ⟨x, rfl⟩ := hu
        rcases hcoset_of_notMem hb g with hgM | ⟨y, hyM, rfl⟩
        · rw [hconj_M g hgM x]; exact ⟨x, rfl⟩
        · obtain ⟨x₁, hx₁⟩ := hconj_b x
          have heq : (y * b) * ψ x * (y * b)⁻¹ = ψ x₁ := by
            calc (y * b) * ψ x * (y * b)⁻¹ = y * (b * ψ x * b⁻¹) * y⁻¹ := by group
              _ = y * ψ x₁ * y⁻¹ := by rw [← hx₁]
              _ = ψ x₁ := hconj_M y hyM x₁
          rw [heq]; exact ⟨x₁, rfl⟩
      have hψ_range_eq : ψ.range = commutator G := by
        refine le_antisymm hψ_range_le ?_
        let π := QuotientGroup.mk' ψ.range
        have hcomm_mb : ∀ x ∈ M, π x * π b = π b * π x := fun x hxM ↦ by
          have h1 : π (ψ ⟨x, hxM⟩) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨⟨x, hxM⟩, rfl⟩
          change π (x⁻¹ * (b⁻¹ * x * b)) = 1 at h1
          simp only [map_mul, map_inv] at h1
          calc π x * π b = (π b * π x) * ((π x)⁻¹ * ((π b)⁻¹ * π x * π b)) := by group
            _ = π b * π x * 1 := by rw [h1]
            _ = π b * π x := mul_one _
        have hcomm_mm : ∀ x ∈ M, ∀ y ∈ M, π x * π y = π y * π x := fun x hx y hy ↦ by
          rw [← map_mul, ← map_mul, hcommM hx hy]
        have hQ_comm : ∀ g₁ g₂ : G, π g₁ * π g₂ = π g₂ * π g₁ := by
          intro g₁ g₂
          rcases hcoset_of_notMem hb g₁ with hg₁ | ⟨x₁, hx₁, rfl⟩ <;>
            rcases hcoset_of_notMem hb g₂ with hg₂ | ⟨x₂, hx₂, rfl⟩
          · exact hcomm_mm g₁ hg₁ g₂ hg₂
          · simp only [map_mul]
            rw [← mul_assoc, hcomm_mm g₁ hg₁ x₂ hx₂, mul_assoc, hcomm_mb g₁ hg₁, ← mul_assoc]
          · simp only [map_mul]
            rw [mul_assoc, ← hcomm_mb g₂ hg₂, ← mul_assoc, hcomm_mm x₁ hx₁ g₂ hg₂, mul_assoc]
          · simp only [map_mul]
            calc π x₁ * π b * (π x₂ * π b) = π x₁ * (π b * π x₂) * π b := by group
              _ = π x₁ * (π x₂ * π b) * π b := by rw [← hcomm_mb x₂ hx₂]
              _ = (π x₁ * π x₂) * (π b * π b) := by group
              _ = (π x₂ * π x₁) * (π b * π b) := by rw [hcomm_mm x₁ hx₁ x₂ hx₂]
              _ = π x₂ * (π x₁ * π b) * π b := by group
              _ = π x₂ * (π b * π x₁) * π b := by rw [hcomm_mb x₁ hx₁]
              _ = π x₂ * π b * (π x₁ * π b) := by group
        rw [_root_.commutator_def, Subgroup.commutator_le]
        intro x _ y _
        rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
        change π (x * y * x⁻¹ * y⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [hQ_comm x y]
        group
      have hZ_le_M : Subgroup.center G ≤ M := by
        intro u hu
        by_contra huM
        have hG_comm : IsMulCommutative G := ⟨⟨fun g₁ g₂ ↦ by
          have hu_c : ∀ x : G, x * u = u * x := Subgroup.mem_center_iff.mp hu
          rcases hcoset_of_notMem huM g₁ with hg₁ | ⟨x₁, hx₁, rfl⟩ <;>
            rcases hcoset_of_notMem huM g₂ with hg₂ | ⟨x₂, hx₂, rfl⟩
          · exact hcommM hg₁ hg₂
          · calc g₁ * (x₂ * u) = (g₁ * x₂) * u := by group
              _ = (x₂ * g₁) * u := by rw [hcommM hg₁ hx₂]
              _ = x₂ * (g₁ * u) := by group
              _ = x₂ * (u * g₁) := by rw [hu_c g₁]
              _ = x₂ * u * g₁ := by group
          · calc x₁ * u * g₂ = x₁ * (u * g₂) := by group
              _ = x₁ * (g₂ * u) := by rw [← hu_c g₂]
              _ = (x₁ * g₂) * u := by group
              _ = (g₂ * x₁) * u := by rw [hcommM hx₁ hg₂]
              _ = g₂ * (x₁ * u) := by group
          · calc x₁ * u * (x₂ * u) = x₁ * (u * x₂) * u := by group
              _ = x₁ * (x₂ * u) * u := by rw [← hu_c x₂]
              _ = (x₁ * x₂) * (u * u) := by group
              _ = (x₂ * x₁) * (u * u) := by rw [hcommM hx₁ hx₂]
              _ = x₂ * (x₁ * u) * u := by group
              _ = x₂ * (u * x₁) * u := by rw [hu_c x₁]
              _ = x₂ * u * (x₁ * u) := by group⟩⟩
        exact hnc hG_comm
      have hker_eq : ψ.ker = (Subgroup.center G).subgroupOf M := by
        ext ⟨x, hxM⟩
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
        constructor
        · intro hψx g
          have hxb : x * b = b * x := by
            change x⁻¹ * (b⁻¹ * x * b) = 1 at hψx
            calc x * b = b * (b⁻¹ * x * b) := by group
              _ = b * (x * (x⁻¹ * (b⁻¹ * x * b))) := by group
              _ = b * (x * 1) := by rw [hψx]
              _ = b * x := by simp
          rcases hcoset_of_notMem hb g with hgM | ⟨y, hyM, rfl⟩
          · exact hcommM hgM hxM
          · calc y * b * x = y * (b * x) := by group
              _ = y * (x * b) := by rw [← hxb]
              _ = (y * x) * b := by group
              _ = (x * y) * b := by rw [hcommM hyM hxM]
              _ = x * (y * b) := by group
        · intro hZ
          change x⁻¹ * (b⁻¹ * x * b) = 1
          have hbx : b * x = x * b := hZ b
          calc x⁻¹ * (b⁻¹ * x * b) = x⁻¹ * b⁻¹ * (x * b) := by group
            _ = x⁻¹ * b⁻¹ * (b * x) := by rw [hbx]
            _ = 1 := by group
      have hZ_card : Nat.card (Subgroup.center G) = 2 := by
        have hmul := ψ.ker.card_mul_index
        rw [Subgroup.index_ker, hψ_range_eq, hcomm_card, hMcard, hker_eq,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_M).toEquiv,
          show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) hmul
      have hK_eq_Z : K = Subgroup.center G :=
        Subgroup.eq_of_le_of_card_ge hKZ (by rw [hKcard, hZ_card])
      have hclQ : Group.nilpotencyClass (G ⧸ Subgroup.center G) = m - 1 := by
        have hQmax' : IsMaximalClassPGroup 2 (G ⧸ Subgroup.center G) :=
          hQmax.of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hK_eq_Z)
        have hQcard' : Nat.card (G ⧸ Subgroup.center G) = 2 ^ m := by
          rw [← Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hK_eq_Z).toEquiv, hQcard]
        exact hQmax'.nilpotencyClass_eq_of_natCard_eq_pow hQcard'
      have hnilp : Group.IsNilpotent G := hG2.isNilpotent
      have hclG : Group.nilpotencyClass G = m := by
        have h1 := Group.nilpotencyClass_quotient_center (G := G)
        have hpos : 0 < Group.nilpotencyClass G := by
          by_contra h0
          have hle1 : Group.nilpotencyClass G ≤ 1 := by omega
          exact hnc (Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hle1)
        omega
      exact isMaximalClassPGroup_iff.mpr ⟨m + 1, by omega, hcard, hclG⟩

/-- **Taussky's commutator-index criterion (1937)**: a finite $2$-group $G$ of order $2^n$
($n \ge 3$) whose commutator subgroup has index $4$ (`[G : G'] = 4`) has maximal nilpotency
class. -/
theorem of_index_commutator_eq_four {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    (hcard : Nat.card G = 2 ^ n) (hidx : (commutator G).index = 4) :
    IsMaximalClassPGroup 2 G :=
  of_index_commutator_eq_four_aux n hn G hcard hidx

/-- **Taussky's abelianization characterization of maximal-class $2$-groups**: a group $G$ of order
$2^n$ ($n \ge 3$) has maximal nilpotency class if and only if $[G : [G, G]] = 4$. -/
theorem two_iff_index_commutator_eq_four {G : Type*} [Group G] {n : ℕ}
    (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n) :
    IsMaximalClassPGroup 2 G ↔ (commutator G).index = 4 :=
  ⟨fun hG ↦ hG.index_commutator, fun hidx ↦ of_index_commutator_eq_four hn hcard hidx⟩

end CommutatorIndex

/-! ### Concrete Positive, Separation, and Sharpness Witnesses -/

section Witnesses

/-- Dihedral witness: `[DihedralGroup 4 : [DihedralGroup 4, DihedralGroup 4]] = 4`. -/
theorem index_commutator_dihedralGroup_four :
    (commutator (DihedralGroup 4)).index = 4 :=
  (isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 2) le_rfl).index_commutator

/-- Quaternion witness: `[QuaternionGroup 2 : [QuaternionGroup 2, QuaternionGroup 2]] = 4`. -/
theorem index_commutator_quaternionGroup_two :
    (commutator (QuaternionGroup 2)).index = 4 :=
  (QuaternionGroup.isMaximalClassPGroup_two_pow (k := 1) le_rfl).index_commutator

/-- Semidihedral witness:
`[SemidihedralGroup 0 : [SemidihedralGroup 0, SemidihedralGroup 0]] = 4`. -/
theorem index_commutator_semidihedralGroup_zero :
    (commutator (SemidihedralGroup 0)).index = 4 :=
  (SemidihedralGroup.isMaximalClassPGroup 0).index_commutator

/-- Separation witness at order $16$: `ModularMaximalCyclicGroup 2 1` fails `[G : [G, G]] = 4`. -/
theorem index_commutator_modular_two_one_ne_four :
    (commutator (ModularMaximalCyclicGroup 2 1)).index ≠ 4 := by
  have hiff := two_iff_index_commutator_eq_four
    (G := ModularMaximalCyclicGroup 2 1) (n := 4) (by decide)
    (ModularMaximalCyclicGroup.nat_card 2 1)
  exact mt hiff.mpr (ModularMaximalCyclicGroup.not_isMaximalClassPGroup_two le_rfl)

/-- Sharpness witness for $3 \le n$: the Klein four-group `C₂ × C₂` of order $2^2 = 4$ satisfies
`[G : [G, G]] = 4` yet does not have maximal class. -/
theorem index_commutator_kleinFour :
    (commutator (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).index = 4 ∧
      ¬ IsMaximalClassPGroup 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hbot : commutator (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = ⊥ := by
    rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _ y _
    exact (mul_comm x y).symm
  refine ⟨?_, fun h ↦ h.not_isMulCommutative inferInstance⟩
  rw [hbot, Subgroup.index_bot, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Witnesses

end IsMaximalClassPGroup

end
