module

public import PaperLib.GroupTheory.Order.CyclicSubgroups
public import Mathlib.GroupTheory.PGroup

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Odd-Prime Cyclic Subgroup Congruences in Finite $p$-Groups (Hall, Kulakoff, Miller)

This module develops Philip Hall's maximal-subgroup inclusion-exclusion congruence for cyclic
subgroups of finite $p$-groups and proves the odd-prime cyclic-subgroup congruences of Miller and
Kulakoff (Berkovich, *Groups of Prime Power Order*, Vol. 1, Theorem 1.10):

1. **Maximal-subgroup containment congruence** (`IsPGroup.natCard_isCoatom_ge_modEq_one`): in any
   finite $p$-group $G$ ($p$ prime), every proper subgroup $H < \top$ lies in a number of maximal
   subgroups congruent to $1 \pmod p$.
2. **Hall's cyclic-subgroup counting identity**
   (`IsPGroup.natCard_cyclicSubgroupsOfOrder_modEq_sum_maximal`): in any non-cyclic finite
   $p$-group $G$, $|C_d(G)| \equiv \sum_{M \lessdot G} |C_d(M)| \pmod p$ for all $d \in \mathbb{N}$.
3. **Odd-prime congruences**: for an odd prime $p$ and any non-cyclic finite $p$-group $G$:
   - $|C_p(G)| \equiv 1 \pmod p$ (`IsPGroup.natCard_cyclicSubgroupsOfOrder_prime_modEq_one`),
   - $p \mid |C_{p^k}(G)|$ for all $k \ge 2$
     (`IsPGroup.dvd_natCard_cyclicSubgroupsOfOrder_pow_of_odd`), and
   - $|C(G)| \equiv 2 \pmod p$ (`IsPGroup.natCard_cyclicSubgroups_modEq_two_of_odd`).
4. **Witness**: $|C(C_3 \times C_3)| \equiv 2 \pmod 3$.

## Main declarations

* `IsPGroup.natCard_isCoatom_ge_modEq_one`: proper subgroups lie in $\equiv 1 \pmod p$ maximal
  subgroups.
* `IsPGroup.natCard_cyclicSubgroupsOfOrder_modEq_sum_maximal`: Hall modulo-$p$ cyclic-subgroup
  summation identity over maximal subgroups.
* `IsPGroup.natCard_cyclicSubgroupsOfOrder_prime_modEq_one`,
  `IsPGroup.dvd_natCard_cyclicSubgroupsOfOrder_pow_of_odd`,
  `IsPGroup.natCard_cyclicSubgroups_modEq_two_of_odd`: Miller / Kulakoff odd-prime congruences.
* `IsPGroup.natCard_cyclicSubgroups_zmod_three_prod`: odd-prime witness $C_3 \times C_3$.

## References

* Iulia Cătălina Pleşca, Marius Tărnăuceanu, *Finite groups with integer harmonic mean of
  element orders*, arXiv:2310.00181 (2023) (source licensed under CC BY 4.0).
-/

public section

open Subgroup

namespace IsPGroup

/-! ### 1. Hall Maximal-Subgroup Counting Congruence for Cyclic Subgroups -/

section HallCongruence

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

private lemma sum_nat_modEq {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- In any finite $p$-group $G$ ($p$ prime), the number of maximal subgroups containing a proper
subgroup $H < \top$ is congruent to $1 \pmod p$. -/
theorem natCard_isCoatom_ge_modEq_one (hG : IsPGroup p G) {H : Subgroup G} (hH : H < ⊤) :
    Nat.card {M : Subgroup G | IsCoatom M ∧ H ≤ M} ≡ 1 [MOD p] := by
  classical
  have _ := hp
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G ↦ (K : Set G)) SetLike.coe_injective
  let f := QuotientGroup.mk' (frattini G)
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective (frattini G)
  have hQ_comm : IsMulCommutative (G ⧸ frattini G) := hG.isMulCommutative_quotient_frattini
  let K : Subgroup (G ⧸ frattini G) := H.map f
  have hK_norm : K.Normal := Subgroup.normal_of_isMulCommutative K
  let g := QuotientGroup.mk' K
  let q : G →* (G ⧸ frattini G) ⧸ K := g.comp f
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective K).comp hf
  have hker : q.ker = H ⊔ frattini G := by
    ext x
    constructor
    · intro hx
      have hx' : f x ∈ K := by
        rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply] at hx
        exact (QuotientGroup.eq_one_iff (f x)).mp hx
      obtain ⟨y, hyH, hyx⟩ := Subgroup.mem_map.mp hx'
      have hdiff : y⁻¹ * x ∈ frattini G := QuotientGroup.eq.mp hyx
      rw [show x = y * (y⁻¹ * x) by group]
      exact Subgroup.mul_mem _ (le_sup_left (b := frattini G) hyH)
        (le_sup_right (a := H) hdiff)
    · intro hx
      have hle : H ⊔ frattini G ≤ q.ker := sup_le
        (fun y hyH ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply]
          exact (QuotientGroup.eq_one_iff (f y)).mpr (Subgroup.mem_map_of_mem f hyH))
        (fun z hzF ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply]
          have hfz : f z = 1 := (QuotientGroup.eq_one_iff z).mpr hzF
          rw [hfz, map_one])
      exact hle hx
  have hq_pg : IsPGroup p ((G ⧸ frattini G) ⧸ K) := (hG.to_quotient (frattini G)).to_quotient K
  have hq_nt : Nontrivial ((G ⧸ frattini G) ⧸ K) := by
    rw [nontrivial_iff_exists_ne (1 : (G ⧸ frattini G) ⧸ K)]
    have hHPhi_lt : H ⊔ frattini G < ⊤ := by
      obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH.ne
      exact lt_of_le_of_lt (sup_le hHM (frattini_le_coatom hM)) hM.lt_top
    obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H ⊔ frattini G := by
      by_contra hall; push Not at hall
      exact hHPhi_lt.ne (eq_top_iff.mpr fun x _ ↦ hall x)
    refine ⟨q x, fun h1 ↦ hx ?_⟩
    rw [← hker]; exact MonoidHom.mem_ker.mpr h1
  let e : {M : Subgroup G | IsCoatom M ∧ H ≤ M} ≃
      {L : Subgroup ((G ⧸ frattini G) ⧸ K) | IsCoatom L} :=
    { toFun := fun ⟨M, hM, hHM⟩ ↦
        ⟨M.map q, by
          have hkerM : q.ker ≤ M := hker ▸ sup_le hHM (frattini_le_coatom hM)
          have hne : M.map q ≠ ⊤ := fun htop ↦ hM.1 <| by
            rw [← Subgroup.comap_map_eq_self hkerM, htop, Subgroup.comap_top]
          refine ⟨hne, fun L hL ↦ ?_⟩
          have hML : M < L.comap q := by
            refine lt_of_le_of_ne ?_ ?_
            · rw [← Subgroup.comap_map_eq_self hkerM]
              exact Subgroup.comap_mono hL.le
            · intro heq
              exact hL.ne (by rw [← Subgroup.map_comap_eq_self_of_surjective hq L, ← heq])
          have htop := hM.2 _ hML
          rw [← Subgroup.map_comap_eq_self_of_surjective hq L, htop,
            Subgroup.map_top_of_surjective q hq]⟩
      invFun := fun ⟨L, hL⟩ ↦
        ⟨L.comap q, by
          have hne : L.comap q ≠ ⊤ := fun htop ↦ hL.1 <| by
            rw [← Subgroup.map_comap_eq_self_of_surjective hq L, htop,
              Subgroup.map_top_of_surjective q hq]
          refine ⟨⟨hne, fun M hM ↦ ?_⟩, ?_⟩
          · have hkerM : q.ker ≤ M := le_trans (Subgroup.ker_le_comap q L) hM.le
            have hLM : L < M.map q := by
              refine lt_of_le_of_ne ?_ ?_
              · rw [← Subgroup.map_comap_eq_self_of_surjective hq L]
                exact Subgroup.map_mono hM.le
              · intro heq
                exact hM.ne (by rw [← Subgroup.comap_map_eq_self hkerM, ← heq])
            have htop := hL.2 _ hLM
            rw [← Subgroup.comap_map_eq_self hkerM, htop, Subgroup.comap_top]
          · exact le_trans (hker ▸ le_sup_left) (Subgroup.ker_le_comap q L)⟩
      left_inv := fun ⟨M, hM, hHM⟩ ↦ Subtype.ext <|
        Subgroup.comap_map_eq_self (hker ▸ sup_le hHM (frattini_le_coatom hM))
      right_inv := fun ⟨L, _⟩ ↦ Subtype.ext <|
        Subgroup.map_comap_eq_self_of_surjective hq L }
  rw [Nat.card_congr e, hq_pg.natCard_isCoatom_eq_geom_sum]
  have hr_pos : 1 ≤ Group.rank ((G ⧸ frattini G) ⧸ K) := by
    by_contra h0
    have hr0 : Group.rank ((G ⧸ frattini G) ⧸ K) = 0 := by omega
    obtain ⟨S, hScard, hScl⟩ := Group.rank_spec ((G ⧸ frattini G) ⧸ K)
    rw [hr0, Finset.card_eq_zero] at hScard
    rw [hScard, Finset.coe_empty, Subgroup.closure_empty] at hScl
    obtain ⟨x, hx⟩ := exists_ne (1 : (G ⧸ frattini G) ⧸ K)
    have : x ∈ (⊥ : Subgroup ((G ⧸ frattini G) ⧸ K)) := hScl.symm ▸ Subgroup.mem_top x
    exact hx (Subgroup.mem_bot.mp this)
  obtain ⟨r, hr⟩ : ∃ r, Group.rank ((G ⧸ frattini G) ⧸ K) = r + 1 :=
    ⟨Group.rank ((G ⧸ frattini G) ⧸ K) - 1, by omega⟩
  rw [hr, Finset.sum_range_succ', pow_zero]
  obtain ⟨t, ht⟩ := Finset.dvd_sum (s := Finset.range r) (f := fun i ↦ p ^ (i + 1))
    (fun i _ ↦ dvd_pow_self p (Nat.succ_ne_zero i))
  rw [ht, Nat.ModEq, Nat.mul_add_mod]

/-- **Hall's modulo-$p$ cyclic-subgroup counting identity**: in any non-cyclic finite $p$-group $G$
($p$ prime) and for every $d \in \mathbb{N}$,
$|C_d(G)| \equiv \sum_{M \lessdot G} |C_d(M)| \pmod p$. -/
theorem natCard_cyclicSubgroupsOfOrder_modEq_sum_maximal (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) (d : ℕ) :
    Nat.card (Group.cyclicSubgroupsOfOrder d G) ≡
      ∑ M ∈ (Set.toFinite {M : Subgroup G | IsCoatom M}).toFinset,
        Nat.card (Group.cyclicSubgroupsOfOrder d M) [MOD p] := by
  classical
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G ↦ (K : Set G)) SetLike.coe_injective
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let C := (Set.toFinite (Group.cyclicSubgroupsOfOrder d G)).toFinset
  let Ms := (Set.toFinite {M : Subgroup G | IsCoatom M}).toFinset
  have hM_card : ∀ M : Subgroup G,
      Nat.card (Group.cyclicSubgroupsOfOrder d M) = (C.filter fun H ↦ H ≤ M).card := by
    intro M
    let eM : Group.cyclicSubgroupsOfOrder d M ≃ {H : Subgroup G // H ∈ C.filter fun H ↦ H ≤ M} :=
      { toFun := fun ⟨K, hK⟩ ↦
          ⟨K.map M.subtype, Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr
              (Group.mem_cyclicSubgroupsOfOrder_iff.mpr ⟨by
                have : IsCyclic K := (Group.mem_cyclicSubgroupsOfOrder_iff.mp hK).1
                let eK := Subgroup.equivMapOfInjective K M.subtype M.subtype_injective
                exact isCyclic_of_surjective eK eK.surjective, by
                let eK := Subgroup.equivMapOfInjective K M.subtype M.subtype_injective
                rw [← Nat.card_congr eK.toEquiv,
                  (Group.mem_cyclicSubgroupsOfOrder_iff.mp hK).2]⟩),
              Subgroup.map_subtype_le K⟩⟩
        invFun := fun ⟨H, hH⟩ ↦
          have hHmem := Group.mem_cyclicSubgroupsOfOrder_iff.mp
            ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hH).1)
          have hHle : H ≤ M := (Finset.mem_filter.mp hH).2
          ⟨H.subgroupOf M, Group.mem_cyclicSubgroupsOfOrder_iff.mpr (by
            have : IsCyclic H := hHmem.1
            let eH := Subgroup.subgroupOfEquivOfLe hHle
            exact ⟨isCyclic_of_surjective eH.symm eH.symm.surjective, by
              rw [Nat.card_congr eH.toEquiv, hHmem.2]⟩)⟩
        left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (by
          change (K.map M.subtype).subgroupOf M = K
          rw [← Subgroup.comap_subtype]
          exact Subgroup.comap_map_eq_self_of_injective M.subtype_injective K)
        right_inv := fun ⟨H, hH⟩ ↦
          Subtype.ext (Subgroup.map_subgroupOf_eq_of_le (Finset.mem_filter.mp hH).2) }
    rw [Nat.card_congr eM, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp_rw [hM_card]
  have hswap : ∑ M ∈ Ms, (C.filter fun H ↦ H ≤ M).card =
      ∑ H ∈ C, (Ms.filter fun M ↦ H ≤ M).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hCcard : Nat.card (Group.cyclicSubgroupsOfOrder d G) = ∑ _H ∈ C, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨H, hH⟩ ↦ ⟨H, (Set.Finite.mem_toFinset _).mpr hH⟩
        invFun := fun ⟨H, hH⟩ ↦ ⟨H, (Set.Finite.mem_toFinset _).mp hH⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hCcard]
  refine Nat.ModEq.symm ?_
  have hterm : ∀ H ∈ C, (Ms.filter fun M ↦ H ≤ M).card ≡ 1 [MOD p] := by
    intro H hH
    have hHcyc : IsCyclic H :=
      (Group.mem_cyclicSubgroupsOfOrder_iff.mp ((Set.Finite.mem_toFinset _).mp hH)).1
    have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have : IsCyclic (⊤ : Subgroup G) := htop ▸ hHcyc
      exact hnc (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
    have hcard_eq : (Ms.filter fun M ↦ H ≤ M).card =
        Nat.card {M : Subgroup G | IsCoatom M ∧ H ≤ M} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun ⟨M, hM⟩ ↦ ⟨M, (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hM).1,
            (Finset.mem_filter.mp hM).2⟩
          invFun := fun ⟨M, hM1, hM2⟩ ↦ ⟨M, Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr hM1, hM2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq]
    exact hG.natCard_isCoatom_ge_modEq_one hHlt
  exact sum_nat_modEq hterm

end HallCongruence

/-! ### 2. Odd-Prime Cyclic Subgroup Congruences (Kulakoff / Miller / Berkovich Theorem 1.10) -/

section OddPrime

variable {p : ℕ} [hp : Fact p.Prime]

private lemma odd_prime_power_lift {r m : ℕ} (hp2 : p ≠ 2) (hm1 : 1 ≤ m)
    (hr_pow : r ^ p ≡ 1 [MOD p ^ m]) : r ≡ 1 [MOD p ^ (m - 1)] := by
  have hr_mod_p : r ≡ 1 [MOD p] := by
    have h1 : r ^ p ≡ 1 [MOD p] := hr_pow.of_dvd (dvd_pow_self p (by omega))
    have hfermat : r ^ p ≡ r [MOD p] := by
      rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, ZMod.pow_card]
    exact hfermat.symm.trans h1
  have hr_ge : 1 ≤ r := by
    by_contra h0
    have hr0' : r = 0 := by omega
    rw [hr0'] at hr_mod_p
    exact hp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hr_mod_p.symm)
  suffices ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → r ≡ 1 [MOD p ^ j] by
    by_cases hm2 : m = 1
    · subst hm2; simp [Nat.ModEq, Nat.mod_one]
    · exact this (m - 1) (by omega) le_rfl
  intro j hj1 hjm
  induction j with
  | zero => omega
  | succ j ihj =>
    by_cases hj0 : j = 0
    · subst hj0; simpa using hr_mod_p
    · have hj_prev : r ≡ 1 [MOD p ^ j] := ihj (by omega) (by omega)
      obtain ⟨c, hc⟩ : p ^ j ∣ r - 1 := (Nat.modEq_iff_dvd' hr_ge).mp hj_prev.symm
      have hr_eq : r = 1 + p ^ j * c := by omega
      have hdvd_pow : p ^ (j + 2) ∣ r ^ p - 1 := by
        have hmod2 : r ^ p ≡ 1 [MOD p ^ (j + 2)] :=
          hr_pow.of_dvd (Nat.pow_dvd_pow p (by omega))
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow p r hr_ge)).mp hmod2.symm
      have hsplit : r ^ p = 1 + p ^ (j + 1) * c +
          ∑ i ∈ (Finset.range (p + 1)).filter (2 ≤ ·), (p ^ j * c) ^ i * p.choose i := by
        rw [hr_eq, add_comm, add_pow]
        have h01 : Finset.range (p + 1) = {0, 1} ∪ (Finset.range (p + 1)).filter (2 ≤ ·) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_filter]
          have := hp.out.two_le; omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (p + 1)).filter (2 ≤ ·)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
          simp only [Finset.mem_filter] at hi2; omega
        calc ∑ m ∈ Finset.range (p + 1), (p ^ j * c) ^ m * 1 ^ (p - m) * p.choose m
            = ∑ m ∈ {0, 1} ∪ (Finset.range (p + 1)).filter (2 ≤ ·),
                (p ^ j * c) ^ m * 1 ^ (p - m) * p.choose m := by rw [← h01]
          _ = (∑ m ∈ ({0, 1} : Finset ℕ), (p ^ j * c) ^ m * 1 ^ (p - m) * p.choose m) +
              ∑ m ∈ (Finset.range (p + 1)).filter (2 ≤ ·),
                (p ^ j * c) ^ m * 1 ^ (p - m) * p.choose m := Finset.sum_union hdisj
          _ = 1 + p ^ (j + 1) * c +
              ∑ i ∈ (Finset.range (p + 1)).filter (2 ≤ ·), (p ^ j * c) ^ i * p.choose i := by
            rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
            simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one,
              Nat.choose_one_right, one_pow]
            rw [show p ^ j * c * p = p ^ (j + 1) * c by rw [pow_succ]; ring]
      have htail_dvd : p ^ (j + 2) ∣
          ∑ i ∈ (Finset.range (p + 1)).filter (2 ≤ ·), (p ^ j * c) ^ i * p.choose i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
        have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        rw [mul_pow, ← pow_mul]
        by_cases hip : i = p
        · rw [hip]
          have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
          have hj1' : 1 ≤ j := by omega
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by nlinarith)) _) _
        · have hchoose : p ∣ p.choose i :=
            hp.out.dvd_choose_self (by omega) (by omega)
          have hj1' : 1 ≤ j := by omega
          have hmul_dvd : p ^ (j + 1) * p ∣ p ^ (j * i) * p.choose i :=
            mul_dvd_mul (Nat.pow_dvd_pow p (by nlinarith)) hchoose
          rw [← pow_succ] at hmul_dvd
          rw [show p ^ (j * i) * c ^ i * p.choose i = p ^ (j * i) * p.choose i * c ^ i by ring]
          exact dvd_mul_of_dvd_left hmul_dvd _
      have hmid_dvd : p ^ (j + 2) ∣ p ^ (j + 1) * c := by
        rw [show r ^ p - 1 = p ^ (j + 1) * c +
            ∑ i ∈ (Finset.range (p + 1)).filter (2 ≤ ·), (p ^ j * c) ^ i * p.choose i by
          omega] at hdvd_pow
        exact (Nat.dvd_add_left htail_dvd).mp hdvd_pow
      rw [pow_succ] at hmid_dvd
      obtain ⟨c', rfl⟩ := (mul_dvd_mul_iff_left (pow_ne_zero (j + 1) hp.out.ne_zero)).mp hmid_dvd
      rw [hr_eq, show p ^ j * (p * c') = p ^ (j + 1) * c' by rw [pow_succ]; ring,
        Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma mul_pow_eq_of_commutator_central_pow {G : Type*} [Group G] (hp2 : p ≠ 2)
    {Z₀ : Subgroup G} (hZ₀_c : Z₀ ≤ Subgroup.center G) (hZ₀_p : ∀ z ∈ Z₀, z ^ p = 1)
    (hcomm : ∀ x y : G, (x * y)⁻¹ * (y * x) ∈ Z₀) (x y : G) : (x * y) ^ p = x ^ p * y ^ p := by
  have hcomm_mem := hcomm x y
  set c := (x * y)⁻¹ * (y * x)
  have hyx : y * x = x * y * c := by simp only [c]; group
  have hc_comm : ∀ g : G, Commute c g := fun g ↦
    (Subgroup.mem_center_iff.mp (hZ₀_c hcomm_mem) g).symm
  have hyjx : ∀ j : ℕ, y ^ j * x = x * y ^ j * c ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ s ihs =>
      have hcy : c ^ s * y = y * c ^ s := (hc_comm y).pow_left s
      calc y ^ (s + 1) * x = y ^ s * (y * x) := by rw [pow_succ]; group
        _ = (y ^ s * x) * y * c := by rw [hyx]; group
        _ = x * y ^ s * (c ^ s * y) * c := by rw [ihs]; group
        _ = x * y ^ s * (y * c ^ s) * c := by rw [hcy]
        _ = x * y ^ (s + 1) * c ^ (s + 1) := by rw [pow_succ, pow_succ]; group
  have hpow_j : ∀ j : ℕ, (x * y) ^ j = x ^ j * y ^ j * c ^ (j * (j - 1) / 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have htri : j + j * (j - 1) / 2 = (j + 1) * (j + 1 - 1) / 2 := by
        rw [Nat.add_sub_cancel]
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · cases t with
          | zero => simp
          | succ t =>
            have h1 : (t + 1 + (t + 1)) * (t + 1 + (t + 1) - 1) =
                2 * ((t + 1) * (2 * t + 1)) := by
              rw [show t + 1 + (t + 1) - 1 = 2 * t + 1 by omega]; ring
            have h2 : (t + 1 + (t + 1) + 1) * (t + 1 + (t + 1)) =
                2 * ((2 * t + 3) * (t + 1)) := by ring
            rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]; ring
        · have h1 : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
            rw [Nat.add_sub_cancel]; ring
          have h2 : (2 * t + 1 + 1) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) := by ring
          rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]; ring
      have hcx := (hc_comm (x * y)).pow_left (j * (j - 1) / 2)
      have hcy := (hc_comm y).pow_left j
      calc (x * y) ^ (j + 1) = x ^ j * y ^ j * (c ^ (j * (j - 1) / 2) * (x * y)) := by
            rw [pow_succ, ih]; group
        _ = x ^ j * (y ^ j * x) * y * c ^ (j * (j - 1) / 2) := by rw [hcx]; group
        _ = x ^ j * x * y ^ j * (c ^ j * y) * c ^ (j * (j - 1) / 2) := by rw [hyjx j]; group
        _ = (x ^ j * x) * (y ^ j * y) * (c ^ j * c ^ (j * (j - 1) / 2)) := by rw [hcy]; group
        _ = x ^ (j + 1) * y ^ (j + 1) * c ^ ((j + 1) * (j + 1 - 1) / 2) := by
            rw [← pow_succ, ← pow_succ, ← pow_add, htri]
  rw [hpow_j p]
  obtain ⟨q, hq⟩ := hp.out.odd_of_ne_two hp2
  have hdiv : p * (p - 1) / 2 = p * q := by
    have hmul : p * (p - 1) = 2 * (p * q) := by
      rw [show p - 1 = 2 * q by omega]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [hdiv, pow_mul, hZ₀_p c hcomm_mem, one_pow, mul_one]

/-- When an odd-prime non-cyclic $p$-group $G$ of order $p^{m+1}$ ($m \ge 2$) possesses a cyclic
maximal subgroup $M_0$, the $p$-th power map is a homomorphism with kernel of order $p^2$, giving
$p \mid |C_{p^k}(G)|$ for all $k \ge 2$. -/
private lemma dvd_cyclicSubgroupsOfOrder_of_odd_cyclic_maximal {G : Type*} [Group G] [Finite G]
    {m : ℕ} (hp2 : p ≠ 2) (hm2 : 2 ≤ m) (hG : IsPGroup p G) (hcard : Nat.card G = p ^ (m + 1))
    (hnc : ¬ IsCyclic G) {M₀ : Subgroup G} (hM₀co : IsCoatom M₀) (hM₀cyc : IsCyclic M₀)
    {k : ℕ} (hk : 2 ≤ k) : p ∣ Nat.card (Group.cyclicSubgroupsOfOrder (p ^ k) G) := by
  classical
  have : Group.IsNilpotent G := hG.isNilpotent
  have hM₀norm : M₀.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hM₀co).1
  have hM₀idx : M₀.index = p := (hG.normal_and_index_eq_prime_of_isCoatom hM₀co).2
  have hM₀card : Nat.card M₀ = p ^ m := by
    have hmul := M₀.card_mul_index
    rw [hM₀idx, hcard, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos hmul
  obtain ⟨a, ha⟩ := hM₀cyc.exists_generator
  have ha_ord : orderOf (a : G) = p ^ m := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers,
      show Subgroup.zpowers a = ⊤ from eq_top_iff.mpr fun y _ ↦ ha y,
      Nat.card_congr Subgroup.topEquiv.toEquiv, hM₀card]
  have hM₀_eq : M₀ = Subgroup.zpowers (a : G) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.property)
      (by rw [Nat.card_zpowers, ha_ord, hM₀card])).symm
  obtain ⟨b, hb⟩ : ∃ b : G, b ∉ M₀ := by
    by_contra hall; push Not at hall
    exact hM₀co.1 (eq_top_iff.mpr fun x _ ↦ hall x)
  have hconj_mem : b * (a : G) * b⁻¹ ∈ Subgroup.zpowers (a : G) := by
    have hmem : b * (a : G) * b⁻¹ ∈ M₀ := hM₀norm.conj_mem a.val a.property b
    exact hM₀_eq ▸ hmem
  rw [Subgroup.mem_zpowers_iff] at hconj_mem
  obtain ⟨r0, hr0⟩ := hconj_mem
  set r : ℕ := (r0 % ((p ^ m : ℕ) : ℤ)).toNat
  have hpm_ne : ((p ^ m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero m hp.out.ne_zero
  have hr_conj : b * (a : G) * b⁻¹ = (a : G) ^ r := by
    have hmod : (a : G) ^ (r0 % ((p ^ m : ℕ) : ℤ)) = (a : G) ^ r0 := by
      have hpow : (a : G) ^ ((p ^ m : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, ← ha_ord, pow_orderOf_eq_one]
      have hdiv : r0 = ((p ^ m : ℕ) : ℤ) * (r0 / ((p ^ m : ℕ) : ℤ)) + r0 % ((p ^ m : ℕ) : ℤ) :=
        (Int.mul_ediv_add_emod r0 ((p ^ m : ℕ) : ℤ)).symm
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, hpow, one_zpow, one_mul]
    rw [← hr0, ← hmod, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r0 hpm_ne)]
  have hpow_mem_M₀ : ∀ x : G, x ^ p ∈ M₀ := fun x ↦ by
    rw [← QuotientGroup.eq_one_iff]
    have hcardQ : Nat.card (G ⧸ M₀) = p := M₀.index_eq_card.symm.trans hM₀idx
    simpa [map_pow] using (hcardQ ▸ pow_card_eq_one' (x := QuotientGroup.mk' M₀ x))
  have hconj_pow : ∀ j : ℕ, b ^ j * (a : G) * (b ^ j)⁻¹ = (a : G) ^ (r ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc b ^ (j + 1) * (a : G) * (b ^ (j + 1))⁻¹
          = b * (b ^ j * (a : G) * (b ^ j)⁻¹) * b⁻¹ := by rw [pow_succ']; group
        _ = (b * (a : G) * b⁻¹) ^ (r ^ j) := by rw [ih, conj_pow]
        _ = (a : G) ^ (r ^ (j + 1)) := by rw [hr_conj, ← pow_mul, pow_succ']
  have hr_pow_p : r ^ p ≡ 1 [MOD p ^ m] := by
    have hM₀comm : IsMulCommutative M₀ := hM₀cyc.isMulCommutative
    have hcomm_bp : b ^ p * (a : G) * (b ^ p)⁻¹ = a :=
      mul_inv_eq_iff_eq_mul.mpr (congrArg Subtype.val (mul_comm' (⟨b ^ p, hpow_mem_M₀ b⟩ : M₀) a))
    have h1 : (a : G) ^ (r ^ p) = (a : G) ^ 1 := by rw [← hconj_pow p, hcomm_bp, pow_one]
    rwa [pow_eq_pow_iff_modEq, ha_ord] at h1
  have hr_mod_pred : r ≡ 1 [MOD p ^ (m - 1)] := odd_prime_power_lift hp2 (by omega) hr_pow_p
  have hr_mod_p : r ≡ 1 [MOD p] := hr_mod_pred.of_dvd (dvd_pow_self p (by omega))
  have hcoset : ∀ g : G, ∃ x ∈ M₀, ∃ j : ℕ, g = x * b ^ j := by
    intro g
    have hcardQ : Nat.card (G ⧸ M₀) = p := M₀.index_eq_card.symm.trans hM₀idx
    have hQb_ord : orderOf (QuotientGroup.mk' M₀ b) = p := by
      have hdvd := orderOf_dvd_natCard (QuotientGroup.mk' M₀ b)
      rw [hcardQ] at hdvd
      refine (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left fun h1 ↦ hb ?_
      exact (QuotientGroup.eq_one_iff b).mp (orderOf_eq_one_iff.mp h1)
    have htop : Subgroup.zpowers (QuotientGroup.mk' M₀ b) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hQb_ord, hcardQ])
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
      (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk' M₀ g))
    set j : ℕ := (t % (p : ℤ)).toNat
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hj_eq : QuotientGroup.mk' M₀ (b ^ j) = QuotientGroup.mk' M₀ g := by
      have hpow : (QuotientGroup.mk' M₀ b) ^ (p : ℤ) = 1 := by
        rw [zpow_natCast, ← hQb_ord, pow_orderOf_eq_one]
      have hdiv : t = (p : ℤ) * (t / (p : ℤ)) + t % (p : ℤ) :=
        (Int.mul_ediv_add_emod t (p : ℤ)).symm
      have hmod : (QuotientGroup.mk' M₀ b) ^ (t % (p : ℤ)) = QuotientGroup.mk' M₀ g := by
        rw [← ht]; conv_rhs => rw [hdiv, zpow_add, zpow_mul, hpow, one_zpow, one_mul]
      rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg t hp_ne), hmod]
    have hmem : g * (b ^ j)⁻¹ ∈ M₀ := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' M₀ (g * (b ^ j)⁻¹) = 1
      rw [map_mul, map_inv, hj_eq, mul_inv_cancel]
    exact ⟨g * (b ^ j)⁻¹, hmem, j, by group⟩
  set Z₀ : Subgroup G := Subgroup.zpowers ((a : G) ^ (p ^ (m - 1)))
  have hba_Z₀ : b * (a : G) * b⁻¹ * (a : G)⁻¹ ∈ Z₀ := by
    have hr_ge : 1 ≤ r := by
      by_contra h0
      have hr0' : r = 0 := by omega
      rw [hr0'] at hr_mod_p
      exact hp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hr_mod_p.symm)
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hr_ge).mp hr_mod_pred.symm
    rw [hr_conj, show r = p ^ (m - 1) * t + 1 by omega, pow_add, pow_one,
      mul_inv_cancel_right, pow_mul]
    exact Subgroup.npow_mem_zpowers _ t
  have hap_central : (a : G) ^ (p ^ (m - 1)) ∈ Subgroup.center G := by
    have hconj_ap : b * (a : G) ^ (p ^ (m - 1)) * b⁻¹ = (a : G) ^ (p ^ (m - 1)) := by
      rw [← conj_pow, hr_conj, ← pow_mul]
      have hmod : r * p ^ (m - 1) ≡ p ^ (m - 1) [MOD p ^ m] := by
        have h1 := hr_mod_p.mul_right' (p ^ (m - 1))
        rwa [one_mul, ← pow_succ', Nat.sub_add_cancel (by omega)] at h1
      rw [pow_eq_pow_iff_modEq, ha_ord]; exact hmod
    have hcb : Commute b ((a : G) ^ (p ^ (m - 1))) := mul_inv_eq_iff_eq_mul.mp hconj_ap
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨x, hxM, j, rfl⟩ := hcoset g
    have hM₀comm : IsMulCommutative M₀ := hM₀cyc.isMulCommutative
    have hcx : x * (a : G) ^ (p ^ (m - 1)) = (a : G) ^ (p ^ (m - 1)) * x :=
      congrArg Subtype.val (mul_comm' (⟨x, hxM⟩ : M₀) ⟨_, M₀.pow_mem a.property _⟩)
    calc (x * b ^ j) * (a : G) ^ (p ^ (m - 1))
        = x * (b ^ j * (a : G) ^ (p ^ (m - 1))) := by group
      _ = x * ((a : G) ^ (p ^ (m - 1)) * b ^ j) := by rw [(hcb.pow_left j).eq]
      _ = (x * (a : G) ^ (p ^ (m - 1))) * b ^ j := by group
      _ = ((a : G) ^ (p ^ (m - 1)) * x) * b ^ j := by rw [hcx]
      _ = (a : G) ^ (p ^ (m - 1)) * (x * b ^ j) := by group
  have hZ₀_center : Z₀ ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hap_central
  have hZ₀_norm : Z₀.Normal := Subgroup.normal_of_le_center hZ₀_center
  have hZ₀_pow : ∀ z ∈ Z₀, z ^ p = 1 := fun z hz ↦ by
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul,
      ← pow_succ, Nat.sub_add_cancel (by omega), ← ha_ord, pow_orderOf_eq_one, one_zpow]
  have hcomm_Z₀ : ∀ x y : G, (x * y)⁻¹ * (y * x) ∈ Z₀ := by
    let π := QuotientGroup.mk' Z₀
    have hba_Q : Commute (π b) (π a) := by
      have h1 : π (b * (a : G) * b⁻¹ * (a : G)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hba_Z₀
      simp only [map_mul, map_inv] at h1
      change π b * π (a : G) = π (a : G) * π b
      calc π b * π (a : G) = (π b * π (a : G) * (π b)⁻¹ * (π (a : G))⁻¹) * (π (a : G) * π b) := by
            group
        _ = 1 * (π (a : G) * π b) := by rw [h1]
        _ = π (a : G) * π b := one_mul _
    have hcomm_ma : ∀ x ∈ M₀, Commute (π x) (π b) := fun x hxM ↦ by
      rw [hM₀_eq, Subgroup.mem_zpowers_iff] at hxM
      obtain ⟨s, rfl⟩ := hxM
      rw [map_zpow]
      exact hba_Q.symm.zpow_left s
    have hcomm_mm : ∀ x ∈ M₀, ∀ y ∈ M₀, Commute (π x) (π y) := fun x hx y hy ↦ by
      have hM₀comm : IsMulCommutative M₀ := hM₀cyc.isMulCommutative
      change π x * π y = π y * π x
      have hxy : x * y = y * x := congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : M₀) ⟨y, hy⟩)
      rw [← map_mul, ← map_mul, hxy]
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    change π ((x * y)⁻¹ * (y * x)) = 1
    obtain ⟨x₁, hx₁, i, rfl⟩ := hcoset x
    obtain ⟨y₁, hy₁, j, rfl⟩ := hcoset y
    have hxy_comm : π (x₁ * b ^ i) * π (y₁ * b ^ j) = π (y₁ * b ^ j) * π (x₁ * b ^ i) := by
      simp only [map_mul, map_pow]
      have h1 : (π b) ^ i * π y₁ = π y₁ * (π b) ^ i := ((hcomm_ma y₁ hy₁).symm.pow_left i).eq
      have h2 : π x₁ * (π b) ^ j = (π b) ^ j * π x₁ := ((hcomm_ma x₁ hx₁).pow_right j).eq
      have h3 : (π b) ^ i * (π b) ^ j = (π b) ^ j * (π b) ^ i := by
        rw [← pow_add, ← pow_add, add_comm]
      calc π x₁ * (π b) ^ i * (π y₁ * (π b) ^ j)
          = π x₁ * ((π b) ^ i * π y₁) * (π b) ^ j := by group
        _ = (π x₁ * π y₁) * ((π b) ^ i * (π b) ^ j) := by rw [h1]; group
        _ = (π y₁ * π x₁) * ((π b) ^ j * (π b) ^ i) := by rw [(hcomm_mm x₁ hx₁ y₁ hy₁).eq, h3]
        _ = π y₁ * (π x₁ * (π b) ^ j) * (π b) ^ i := by group
        _ = π y₁ * (π b) ^ j * (π x₁ * (π b) ^ i) := by rw [h2]; group
    calc π ((x₁ * b ^ i * (y₁ * b ^ j))⁻¹ * (y₁ * b ^ j * (x₁ * b ^ i)))
        = (π (x₁ * b ^ i) * π (y₁ * b ^ j))⁻¹ * (π (y₁ * b ^ j) * π (x₁ * b ^ i)) := by
          simp only [map_mul, map_inv]
      _ = 1 := by rw [hxy_comm, inv_mul_cancel]
  let φ : G →* G :=
    { toFun := fun x ↦ x ^ p
      map_one' := one_pow p
      map_mul' := mul_pow_eq_of_commutator_central_pow hp2 hZ₀_center hZ₀_pow hcomm_Z₀ }
  have hrange_le : φ.range ≤ Subgroup.zpowers ((a : G) ^ p) := by
    rintro _ ⟨x, rfl⟩
    have hxp : x ^ p ∈ M₀ := hpow_mem_M₀ x
    rw [hM₀_eq, Subgroup.mem_zpowers_iff] at hxp
    obtain ⟨t, ht⟩ := hxp
    by_cases hpdvd : (p : ℤ) ∣ t
    · obtain ⟨s, rfl⟩ := hpdvd
      change x ^ p ∈ Subgroup.zpowers ((a : G) ^ p)
      rw [← ht, zpow_mul, zpow_natCast]
      exact Subgroup.zpow_mem_zpowers _ s
    · exfalso
      have hcop : Nat.Coprime t.natAbs (p ^ m) := Nat.Coprime.pow_right m <| by
        rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
        exact fun hdvd ↦ hpdvd (Int.natCast_dvd.mpr hdvd)
      have hord_xp : orderOf (x ^ p) = p ^ m := by
        rw [← ht, orderOf_zpow, ha_ord, hcop.symm.gcd_eq_one, Nat.div_one]
      obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp.out).mp (hcard ▸ orderOf_dvd_natCard x)
      have hs0 : s ≠ 0 := fun h0 ↦ by
        have hx1 : x = 1 := orderOf_eq_one_iff.mp (by rw [hs, h0, pow_zero])
        rw [hx1, one_pow, orderOf_one] at hord_xp
        have := Nat.one_lt_pow (by omega : m ≠ 0) hp.out.one_lt
        omega
      have hord_xp2 : orderOf (x ^ p) = p ^ (s - 1) := by
        rw [orderOf_pow, hs, Nat.gcd_eq_right (dvd_pow_self p hs0)]
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_cancel _ hp.out.pos
      have hs_eq : s - 1 = m := Nat.pow_right_injective hp.out.two_le (hord_xp2.symm.trans hord_xp)
      exact hnc (isCyclic_of_orderOf_eq_card x (by rw [hs, show s = m + 1 by omega, hcard]))
  have hrange_eq : φ.range = Subgroup.zpowers ((a : G) ^ p) :=
    le_antisymm hrange_le (Subgroup.zpowers_le.mpr ⟨a.val, rfl⟩)
  have hrange_card : Nat.card φ.range = p ^ (m - 1) := by
    rw [hrange_eq, Nat.card_zpowers, orderOf_pow, ha_ord,
      Nat.gcd_eq_right (dvd_pow_self p (by omega)),
      show p ^ m / p = p ^ (m - 1) by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_cancel _ hp.out.pos]
  have hker_card : Nat.card φ.ker = p ^ 2 := by
    have hmul := φ.ker.card_mul_index
    rw [Subgroup.index_ker, hrange_card, hcard,
      show p ^ (m + 1) = p ^ 2 * p ^ (m - 1) by rw [← pow_add]; congr 1; omega] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) hmul
  have hslice_eq : ∀ x : G, orderOf x = p ^ k ↔ orderOf (φ x) = p ^ (k - 1) := by
    intro x
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp.out).mp (hcard ▸ orderOf_dvd_natCard x)
    have hord_fx : orderOf (φ x) = p ^ (s - 1) := by
      change orderOf (x ^ p) = p ^ (s - 1)
      rw [orderOf_pow, hs]
      cases s with
      | zero => simp
      | succ s =>
        rw [Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero s)), pow_succ,
          Nat.mul_div_cancel _ hp.out.pos, Nat.add_sub_cancel]
    rw [hs, hord_fx]
    exact ⟨fun h ↦ by rw [Nat.pow_right_injective hp.out.two_le h],
      fun h ↦ by have := Nat.pow_right_injective hp.out.two_le h; congr 1; omega⟩
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite φ.range
  have hcard_slice : Nat.card (Monoid.orderSlice (p ^ k) G) =
      p ^ 2 * Nat.card (Monoid.orderSlice (p ^ (k - 1)) φ.range) := by
    let ψ : G → φ.range := fun x ↦ ⟨φ x, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩
    have hbij : (Finset.univ.filter fun x : G ↦ orderOf x = p ^ k).card =
        ∑ y ∈ Finset.univ.filter (fun y : φ.range ↦ orderOf y = p ^ (k - 1)),
          (Finset.univ.filter fun x : G ↦ ψ x = y).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := Finset.univ.filter fun y : φ.range ↦
          orderOf y = p ^ (k - 1))]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun hxy ↦ ⟨(hslice_eq x).mpr ?_, hxy⟩⟩
        have hy_ord : orderOf y = p ^ (k - 1) := (Finset.mem_filter.mp hy).2
        have hval : φ x = y.val := congrArg Subtype.val hxy
        rw [hval, Subgroup.orderOf_coe, hy_ord]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← Subgroup.orderOf_coe]
        exact (hslice_eq x).mp hx
    have hfib : ∀ y : φ.range, (Finset.univ.filter fun x : G ↦ ψ x = y).card = p ^ 2 := by
      rintro ⟨y₀, hy₀⟩
      obtain ⟨x₀, rfl⟩ := MonoidHom.mem_range.mp hy₀
      rw [← hker_card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦
            ⟨x * x₀⁻¹, by
              have hfx : φ x = φ x₀ := congrArg Subtype.val (Finset.mem_filter.mp hx).2
              rw [MonoidHom.mem_ker, map_mul, map_inv, hfx, mul_inv_cancel]⟩
          invFun := fun ⟨u, hu⟩ ↦
            ⟨u * x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext <| by
              change φ (u * x₀) = φ x₀
              rw [map_mul, MonoidHom.mem_ker.mp hu, one_mul]⟩⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by group)
          right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by group) }
    have hL : Nat.card (Monoid.orderSlice (p ^ k) G) =
        (Finset.univ.filter fun x : G ↦ orderOf x = p ^ k).card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext x; simp
    have hR : Nat.card (Monoid.orderSlice (p ^ (k - 1)) φ.range) =
        (Finset.univ.filter fun y : φ.range ↦ orderOf y = p ^ (k - 1)).card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext y; simp
    rw [hL, hbij, Finset.sum_congr rfl (fun y _ ↦ hfib y), Finset.sum_const, smul_eq_mul,
      mul_comm, ← hR]
  rw [Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder,
    Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder,
    Nat.totient_prime_pow hp.out (by omega : 0 < k),
    Nat.totient_prime_pow hp.out (by omega : 0 < k - 1)] at hcard_slice
  have htot : p ^ (k - 1) * (p - 1) = p * (p ^ (k - 1 - 1) * (p - 1)) := by
    conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega, pow_succ']
    ring
  rw [htot] at hcard_slice
  have hpos : 0 < p * (p ^ (k - 1 - 1) * (p - 1)) :=
    mul_pos hp.out.pos (mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt))
  have hcancel : Nat.card (Group.cyclicSubgroupsOfOrder (p ^ k) G) =
      p * Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (k - 1)) φ.range) := by
    refine Nat.mul_left_cancel hpos ?_
    calc p * (p ^ (k - 1 - 1) * (p - 1)) * Nat.card (Group.cyclicSubgroupsOfOrder (p ^ k) G)
        = p ^ 2 * (p ^ (k - 1 - 1) * (p - 1) *
            Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (k - 1)) φ.range)) := hcard_slice
      _ = p * (p ^ (k - 1 - 1) * (p - 1)) *
            (p * Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (k - 1)) φ.range)) := by ring
  rw [hcancel]
  exact dvd_mul_right p _

private lemma odd_prime_congruences_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G],
      p ≠ 2 → IsPGroup p G → Nat.card G = p ^ n → ¬ IsCyclic G →
        Nat.card (Group.cyclicSubgroupsOfOrder p G) ≡ 1 [MOD p] ∧
        ∀ k : ℕ, 2 ≤ k → p ∣ Nat.card (Group.cyclicSubgroupsOfOrder (p ^ k) G) := by
  have _ := hp
  intro n
  induction n with
  | zero =>
    intro G _ _ _ _ hcard hnc
    exfalso
    rw [pow_zero] at hcard
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
    exact hnc inferInstance
  | succ m ih =>
    intro G _ _ hp2 hG hcard hnc
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_add, pow_one] at hcard
      exact hnc (isCyclic_of_prime_card hcard)
    by_cases hm : m = 1
    · subst hm
      have hcard2 : Nat.card G = p ^ 2 := hcard
      have hexp : ∀ x : G, x ^ p = 1 := fun x ↦ by
        obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow hp.out).mp (hcard2 ▸ orderOf_dvd_natCard x)
        have hr2 : r ≠ 2 := fun h2 ↦
          hnc (isCyclic_of_orderOf_eq_card x (by rw [hord, h2, hcard2]))
        have hdvd : p ^ r ∣ p ^ 1 := pow_dvd_pow p (by omega)
        rw [pow_one, ← hord] at hdvd
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hC1 : Nat.card (Group.cyclicSubgroupsOfOrder p G) = p + 1 := by
        have hpart := Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder (G := G)
        rw [hcard2, Nat.divisors_prime_pow hp.out, Finset.sum_map] at hpart
        simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, pow_zero, pow_one, Nat.totient_one, one_mul,
          Group.natCard_cyclicSubgroupsOfOrder_one, Nat.totient_prime hp.out] at hpart
        have h2zero : Nat.card (Group.cyclicSubgroupsOfOrder (p ^ 2) G) = 0 := by
          have hemp : Group.cyclicSubgroupsOfOrder (p ^ 2) G = ∅ := by
            ext H
            simp only [Group.mem_cyclicSubgroupsOfOrder_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hHcyc, hHcard⟩
            have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (hHcard.trans hcard2.symm)
            have : IsCyclic (⊤ : Subgroup G) := htop ▸ hHcyc
            exact hnc (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
          rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]
        rw [h2zero, mul_zero, add_zero] at hpart
        have hp1 : 1 ≤ p := hp.out.pos
        have hsub : (p - 1) * (p + 1) = p ^ 2 - 1 := by
          zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp1]; ring
        have hmul : (p - 1) * Nat.card (Group.cyclicSubgroupsOfOrder p G) = (p - 1) * (p + 1) := by
          omega
        exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.out.one_lt) hmul
      refine ⟨by rw [hC1, Nat.ModEq, Nat.add_mod_left], fun k hk ↦ ?_⟩
      have hemp : Group.cyclicSubgroupsOfOrder (p ^ k) G = ∅ := by
        ext H
        simp only [Group.mem_cyclicSubgroupsOfOrder_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hHcyc, hHcard⟩
        obtain ⟨g, hg⟩ := hHcyc.exists_generator
        have hord : orderOf g.val = p ^ k := by
          rw [Subgroup.orderOf_coe, ← Nat.card_zpowers,
            show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun y _ ↦ hg y,
            Nat.card_congr Subgroup.topEquiv.toEquiv, hHcard]
        have hdvd : p ^ k ∣ p ^ 1 := by
          rw [pow_one, ← hord]; exact orderOf_dvd_of_pow_eq_one (hexp g.val)
        have hle := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
        omega
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]
      exact dvd_zero p
    · classical
      have : Group.IsNilpotent G := hG.isNilpotent
      have hfinSub : Finite (Subgroup G) :=
        Finite.of_injective (fun K : Subgroup G ↦ (K : Set G)) SetLike.coe_injective
      let Ms := (Set.toFinite {M : Subgroup G | IsCoatom M}).toFinset
      have hM_info : ∀ M ∈ Ms, IsPGroup p M ∧ Nat.card M = p ^ m := fun M hM ↦ by
        have hMco : IsCoatom M := (Set.Finite.mem_toFinset _).mp hM
        have hMidx : M.index = p := (hG.normal_and_index_eq_prime_of_isCoatom hMco).2
        have hmul := M.card_mul_index
        rw [hMidx, hcard, pow_succ] at hmul
        exact ⟨hG.to_subgroup M, Nat.eq_of_mul_eq_mul_right hp.out.pos hmul⟩
      have hMs_mod : Ms.card ≡ 1 [MOD p] := by
        have hcard_eq : Ms.card = Nat.card {M : Subgroup G | IsCoatom M} := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            { toFun := fun ⟨M, hM⟩ ↦ ⟨M, (Set.Finite.mem_toFinset _).mp hM⟩
              invFun := fun ⟨M, hM⟩ ↦ ⟨M, (Set.Finite.mem_toFinset _).mpr hM⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [hcard_eq, hG.natCard_isCoatom_eq_geom_sum]
        have hr_ge : 2 ≤ Group.rank G := by
          by_contra hlt
          exact hnc (Group.isCyclic_iff_rank_le_one.mpr (by omega))
        obtain ⟨r, hr⟩ : ∃ r, Group.rank G = r + 1 := ⟨Group.rank G - 1, by omega⟩
        rw [hr, Finset.sum_range_succ', pow_zero]
        obtain ⟨t, ht⟩ := Finset.dvd_sum (s := Finset.range r) (f := fun i ↦ p ^ (i + 1))
          (fun i _ ↦ dvd_pow_self p (Nat.succ_ne_zero i))
        rw [ht, Nat.ModEq, Nat.mul_add_mod]
      have hC1 : Nat.card (Group.cyclicSubgroupsOfOrder p G) ≡ 1 [MOD p] := by
        have hhall := hG.natCard_cyclicSubgroupsOfOrder_modEq_sum_maximal hnc p
        have hterm : ∀ M ∈ Ms, Nat.card (Group.cyclicSubgroupsOfOrder p M) ≡ 1 [MOD p] := by
          intro M hM
          obtain ⟨hMp, hMcard⟩ := hM_info M hM
          by_cases hMcyc : IsCyclic M
          · have h1 : Nat.card (Group.cyclicSubgroupsOfOrder p M) = 1 := by
              have hord := Group.natCard_orderSlice_eq_totient_mul_natCard_cyclicSubgroupsOfOrder
                (G := M) p
              have hslice : Nat.card (Monoid.orderSlice p M) = p.totient := by
                let _ := Fintype.ofFinite M
                rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice p M)]
                have heq : (Monoid.orderSlice p M).toFinset =
                    Finset.univ.filter fun x : M ↦ orderOf x = p := by ext; simp
                rw [heq]
                exact IsCyclic.card_orderOf_eq_totient
                  (by rw [← Nat.card_eq_fintype_card, hMcard]; exact dvd_pow_self p (by omega))
              rw [hslice] at hord
              exact Nat.mul_left_cancel (Nat.totient_pos.mpr hp.out.pos)
                (hord.symm.trans (mul_one _).symm)
            rw [h1]
          · exact (ih M hp2 hMp hMcard hMcyc).1
        have hsum := sum_nat_modEq hterm
        rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum
        exact hhall.trans (hsum.trans hMs_mod)
      refine ⟨hC1, fun k hk ↦ ?_⟩
      by_cases hcycM : ∃ M ∈ Ms, IsCyclic M
      · obtain ⟨M₀, hM₀s, hM₀cyc⟩ := hcycM
        exact dvd_cyclicSubgroupsOfOrder_of_odd_cyclic_maximal hp2 (by omega) hG hcard hnc
          ((Set.Finite.mem_toFinset _).mp hM₀s) hM₀cyc hk
      · push Not at hcycM
        have hhall := hG.natCard_cyclicSubgroupsOfOrder_modEq_sum_maximal hnc (p ^ k)
        have hsum_zero : ∑ M ∈ Ms, Nat.card (Group.cyclicSubgroupsOfOrder (p ^ k) M) ≡
            0 [MOD p] := by
          rw [Nat.modEq_zero_iff_dvd]
          refine Finset.dvd_sum fun M hM ↦ ?_
          obtain ⟨hMp, hMcard⟩ := hM_info M hM
          exact (ih M hp2 hMp hMcard (hcycM M hM)).2 k hk
        exact Nat.modEq_zero_iff_dvd.mp (hhall.trans hsum_zero)

/-- **Kulakoff / Miller / Berkovich Theorem 1.10 (order-$p$ subgroups)**: for any odd prime $p$ and
any non-cyclic finite $p$-group $G$, $|C_p(G)| \equiv 1 \pmod p$. -/
theorem natCard_cyclicSubgroupsOfOrder_prime_modEq_one {G : Type*} [Group G] [Finite G]
    (hp2 : p ≠ 2) (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    Nat.card (Group.cyclicSubgroupsOfOrder p G) ≡ 1 [MOD p] := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  exact (odd_prime_congruences_aux n G hp2 hG hcard hnc).1

/-- **Kulakoff / Miller / Berkovich Theorem 1.10 (higher-order cyclic subgroups)**: for any odd
prime $p$, any non-cyclic finite $p$-group $G$, and every $k \ge 2$,
$p \mid |C_{p^k}(G)|$. -/
theorem dvd_natCard_cyclicSubgroupsOfOrder_pow_of_odd {G : Type*} [Group G] [Finite G]
    (hp2 : p ≠ 2) (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) {k : ℕ} (hk : 2 ≤ k) :
    p ∣ Nat.card (Group.cyclicSubgroupsOfOrder (p ^ k) G) := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  exact (odd_prime_congruences_aux n G hp2 hG hcard hnc).2 k hk

/-- **Total cyclic-subgroup congruence for odd-prime non-cyclic $p$-groups**: for any odd prime $p$
and any non-cyclic finite $p$-group $G$, $|C(G)| \equiv 2 \pmod p$. -/
theorem natCard_cyclicSubgroups_modEq_two_of_odd {G : Type*} [Group G] [Finite G]
    (hp2 : p ≠ 2) (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    Nat.card (Group.cyclicSubgroups G) ≡ 2 [MOD p] := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  have hn2 : 2 ≤ n := by
    by_contra hlt
    interval_cases n
    · rw [pow_zero] at hcard
      have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
      exact hnc inferInstance
    · rw [pow_one] at hcard
      exact hnc (isCyclic_of_prime_card hcard)
  rw [Group.natCard_cyclicSubgroups_eq_sum_range_of_card_prime_pow hp.out hcard]
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = r + 2 := ⟨n - 1, by omega⟩
  rw [hr, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
    Group.natCard_cyclicSubgroupsOfOrder_one]
  have htail : ∑ i ∈ Finset.range r, Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (i + 2)) G) ≡
      0 [MOD p] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact Finset.dvd_sum fun i _ ↦
      hG.dvd_natCard_cyclicSubgroupsOfOrder_pow_of_odd hp2 hnc (by omega)
  have h1 := hG.natCard_cyclicSubgroupsOfOrder_prime_modEq_one hp2 hnc
  simpa using (htail.add h1).add_right 1

end OddPrime

/-! ### 3. Concrete Witness -/

section Witnesses

/-- Odd-prime witness: $C_3 \times C_3$ is a non-cyclic $3$-group with
$|C(C_3 \times C_3)| \equiv 2 \pmod 3$. -/
theorem natCard_cyclicSubgroups_zmod_three_prod :
    Nat.card (Group.cyclicSubgroups (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) ≡
      2 [MOD 3] := by
  have hcard : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) = 3 ^ 2 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  have hG : IsPGroup 3 (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := IsPGroup.of_card hcard
  have hnc : ¬ IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
    intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hpow3 : ∀ u : Multiplicative (ZMod 3), u ^ 3 = 1 := fun u ↦ by
      have h : (3 : ℕ) • Multiplicative.toAdd u = 0 := by
        rw [nsmul_eq_mul, Nat.cast_ofNat]; exact ZMod.natCast_self 3 ▸ zero_mul _
      exact Multiplicative.toAdd.injective (by rw [toAdd_pow, h, toAdd_one])
    have hpow : g ^ 3 = 1 := Prod.ext (hpow3 g.1) (hpow3 g.2)
    have hord : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
    have hcard_g : Nat.card (Subgroup.zpowers g) = 3 ^ 2 := by
      rw [show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ ↦ hg x,
        Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    rw [Nat.card_zpowers] at hcard_g
    have hle := Nat.le_of_dvd (by decide) hord
    omega
  exact hG.natCard_cyclicSubgroups_modEq_two_of_odd (by decide) hnc

end Witnesses

end IsPGroup

end
