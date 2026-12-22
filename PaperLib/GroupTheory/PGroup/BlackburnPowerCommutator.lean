module

public import PaperLib.GroupTheory.PGroup.MaximalClassFundamental

import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.Commutator.PowerCommutatorPrime
import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Int.Basic

/-!
# Power-Commutator Structure and Non-Exceptionality for Odd-Prime Maximal-Class $p$-Groups

This module proves Blackburn's fundamental power-commutator theorems for maximal-class $p$-groups
at odd primes $p > 2$ strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with their structural corollaries:

1. **Power filtration of the lower central series**:
   `IsMaximalClassPGroup.agemo_lowerCentralSeries_le_lowerCentralSeries_min` establishes
   $\mho_1(\gamma_k(G)) \le \gamma_{\min(k + p - 1,\, m - 1)}(G)$ for all $p > 2$, $m \ge 4$,
   and $k \ge 1$.
2. **Blackburn–Huppert–Berkovich non-exceptionality theorem (Theorem 9.6(a))**:
   `IsMaximalClassPGroup.twoStepCentralizer_pred_three_eq_firstTwoStepCentralizer` proves
   $C_G(\gamma_{m-3}(G)) = G_1$ for $p > 2$ and $|G| = p^m > p^{p+1}$, implying uniformity of
   all two-step centralizers (`twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt`),
   non-exceptionality (`not_isExceptionalMaximalClassPGroup_of_prime_add_one_lt`),
   prime-square centralizer orders outside $G_1$ for all primes $p$
   (`natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer`), and Berkovich
   Theorem 9.6(e) (`isMaximalClassPGroup_of_isCoatom_ne_firstTwoStepCentralizer`).
3. **Blackburn–Huppert–Berkovich power-commutator theorem (Theorem 9.6(b))**:
   `IsMaximalClassPGroup.agemo_lowerCentralSeries_one_eq_lowerCentralSeries_prime` proves
   $\mho_1([G, G]) = \gamma_p(G)$ for $p > 2$ and $|G| = p^m > p^{p+1}$, whence $p^2 \mid \exp(G_1)$
   (`prime_sq_dvd_exponent_firstTwoStepCentralizer`).

## Main declarations

* `IsMaximalClassPGroup.agemo_lowerCentralSeries_le_lowerCentralSeries_min`.
* `IsMaximalClassPGroup.twoStepCentralizer_pred_three_eq_firstTwoStepCentralizer`,
  `IsMaximalClassPGroup.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt`,
  `IsMaximalClassPGroup.not_isExceptionalMaximalClassPGroup_of_prime_add_one_lt`,
  `IsMaximalClassPGroup.natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer`,
  `IsMaximalClassPGroup.isMaximalClassPGroup_of_isCoatom_ne_firstTwoStepCentralizer`.
* `IsMaximalClassPGroup.agemo_lowerCentralSeries_one_eq_lowerCentralSeries_prime`,
  `IsMaximalClassPGroup.prime_sq_dvd_exponent_firstTwoStepCentralizer`.

## References

* Noureddine Snanou, *On p-groups of maximal class*, arXiv:2006.15737 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

universe u

namespace IsMaximalClassPGroup

section PowerCommutatorHelpers

private lemma eq_sup_zpowers_of_prime_card_aux {q : ℕ} {G : Type*} [Group G] [Finite G]
    (hq : q.Prime) {K H : Subgroup G} {x : G} (hKH : K ≤ H) (hx : x ∈ H) (hx_not : x ∉ K)
    (hcard : Nat.card ↥H = q * Nat.card ↥K) : H = K ⊔ Subgroup.zpowers x := by
  have hlt : K < K ⊔ Subgroup.zpowers x :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hx_not (heq ▸ Subgroup.mem_sup_right (mem_zpowers x))
  have hMH : K ⊔ Subgroup.zpowers x ≤ H := sup_le hKH (Subgroup.zpowers_le.mpr hx)
  obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hlt.le
  obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hMH
  have hab : a * b = q := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥K)) <| by
    calc Nat.card ↥K * (a * b) = (Nat.card ↥K * a) * b := (mul_assoc _ _ _).symm
      _ = Nat.card ↥H := by rw [← ha, ← hb]
      _ = Nat.card ↥K * q := by rw [hcard, mul_comm]
  have ha1 : a ≠ 1 := fun h ↦ hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by simp [ha, h]))
  have hb1 : b = 1 := by
    rcases hq.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with h | h
    · exact absurd h ha1
    · rw [h] at hab; exact Nat.eq_of_mul_eq_mul_left hq.pos (hab.trans (mul_one q).symm)
  exact (Subgroup.eq_of_le_of_card_ge hMH (by simp [hb, hb1])).symm

private lemma top_lowerCentralSeries_characteristic (H : Type*) [Group H] (k : ℕ) :
    ((⊤ : Subgroup H).lowerCentralSeries k).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ φ.surjective]

private lemma normal_map_characteristic_of_normal {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] {K : Subgroup H} (hK : K.Characteristic) : (K.map H.subtype).Normal :=
  ⟨fun _ hy g ↦ by
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
    exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g m,
      (SetLike.ext_iff.mp (hK.fixed (MulAut.conjNormal g)) m).mpr hm, rfl⟩⟩

private lemma subgroup_lowerCentralSeries_le_mul_add {G : Type*} [Group G] {H : Subgroup G}
    {k : ℕ} (hH : H ≤ (⊤ : Subgroup G).lowerCentralSeries k) :
    ∀ j : ℕ, H.lowerCentralSeries j ≤ (⊤ : Subgroup G).lowerCentralSeries ((j + 1) * k + j)
  | 0 => by simpa using hH
  | j + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono (subgroup_lowerCentralSeries_le_mul_add hH j) hH).trans ?_
    refine (Subgroup.commutator_lowerCentralSeries_le ⊤ ((j + 1) * k + j) k).trans ?_
    have hidx : ((j + 1) * k + j) + k + 1 = ((j + 1) + 1) * k + (j + 1) := by ring
    rw [hidx]

private lemma closure_pair_lowerCentralSeries_le_add {G : Type*} [Group G] {x y : G} {k : ℕ}
    (hxy : ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    ∀ j : ℕ, 1 ≤ j →
      (Subgroup.closure ({x, y} : Set G)).lowerCentralSeries j ≤
        (⊤ : Subgroup G).lowerCentralSeries (k + j) := by
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base => exact Subgroup.commutator_closure_pair_le_of_normal hxy
  | succ j _ ih =>
    rw [Subgroup.lowerCentralSeries_succ, show k + (j + 1) = (k + j) + 1 by omega,
      Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_top

private lemma prod_range_choose_eq_one_of_pow_prime_eq_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] (hp3 : 3 ≤ p) {c : ℕ → G}
    (hpow : ∀ j, 2 ≤ j → j < p → c j ^ p = 1) (hlast : c p = 1) :
    ((List.range' 2 (p - 1)).map fun j ↦ c j ^ p.choose j).prod = 1 := by
  have hrange : List.range' 2 (p - 1) = List.range' 2 (p - 2) ++ [p] := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range'_concat]
    congr 2
    omega
  have hmid : ((List.range' 2 (p - 2)).map fun j ↦ c j ^ p.choose j).prod = 1 := by
    refine List.prod_eq_one fun g hg ↦ ?_
    rw [List.mem_map] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hj
    have hj2 : 2 ≤ 2 + 1 * i := by omega
    have hjp : 2 + 1 * i < p := by omega
    obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega : 2 + 1 * i ≠ 0) hjp
    rw [hq, pow_mul, hpow (2 + 1 * i) hj2 hjp, one_pow]
  rw [hrange, List.map_append, List.prod_append, hmid, one_mul, List.map_singleton,
    List.prod_singleton, Nat.choose_self, pow_one, hlast]

private lemma pow_prime_mem_center_of_notMem {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : 4 ≤ m) {s : G} (hs1 : s ∉ Group.firstTwoStepCentralizer G)
    (hs2 : s ∉ Group.twoStepCentralizer G (m - 3)) : s ^ p ∈ Subgroup.center G := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Finite G := hG.finite
  let C := Subgroup.centralizer ({s} : Set G)
  have hC_card : Nat.card ↥C = p ^ 2 := by
    refine hG.natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer hcard hm
      fun k hk1 hkm ↦ ?_
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact hs2
    · rw [hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard hm hk1 (by omega)]
      exact hs1
  have hZ_le_C : Subgroup.center G ≤ C := fun z hz ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact Subgroup.mem_center_iff.mp hz s
  have hZ_le_comm : Subgroup.center G ≤ commutator G := by
    rw [← Subgroup.upperCentralSeries_one,
      hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
      show m - 1 - 1 = m - 2 by omega, ← Subgroup.top_lowerCentralSeries_one]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hinf_lt : C ⊓ commutator G < C := lt_of_le_of_ne inf_le_left fun heq ↦ hs1 <|
    Group.commutator_le_firstTwoStepCentralizer G <| by
      have hsC : s ∈ C := Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
      exact (heq ▸ hsC).2
  have hsp_C : s ^ p ∈ C := Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
    exact ((Commute.refl s).pow_right p).eq
  have hsp_comm : s ^ p ∈ commutator G := by
    rw [← hG.frattini_eq_commutator]
    exact hG.isPGroup.top_agemo_one_le_frattini
      (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top s))
  have hZ_eq_inf : Subgroup.center G = C ⊓ commutator G := by
    obtain ⟨r, hr⟩ := (hG.isPGroup.to_subgroup (C ⊓ commutator G)).exists_card_eq
    have hr_lt : r < 2 := by
      have hcard_lt : Nat.card ↥(C ⊓ commutator G) < Nat.card ↥C :=
        lt_of_le_of_ne (Subgroup.card_le_of_le hinf_lt.le) fun heq ↦
          hinf_lt.ne (Subgroup.eq_of_le_of_card_ge hinf_lt.le heq.symm.le)
      rw [hr, hC_card] at hcard_lt
      exact (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp hcard_lt
    have hr_ge : 1 ≤ r := by
      have hcard_le := Subgroup.card_le_of_le (le_inf hZ_le_C hZ_le_comm)
      rw [hG.natCard_center, hr, ← pow_one p] at hcard_le
      exact (Nat.pow_le_pow_iff_right hp_prime.one_lt).mp (by simpa using hcard_le)
    have hcard_eq : Nat.card ↥(C ⊓ commutator G) = Nat.card ↥(Subgroup.center G) := by
      rw [hr, show r = 1 by omega, pow_one, hG.natCard_center]
    exact Subgroup.eq_of_le_of_card_ge (le_inf hZ_le_C hZ_le_comm) hcard_eq.le
  rw [hZ_eq_inf]
  exact ⟨hsp_C, hsp_comm⟩

private lemma agemo_lowerCentralSeries_eq_bot_of_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : 4 ≤ m) :
    ∀ d k : ℕ, 1 ≤ k → m - 1 - k ≤ d → m ≤ k + p →
      ((⊤ : Subgroup G).lowerCentralSeries k).agemo p 1 = ⊥ := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Group.IsNilpotent G := hG.isNilpotent
  have hbot : (⊤ : Subgroup G).lowerCentralSeries (m - 1) = ⊥ := by
    rw [← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
      Subgroup.lowerCentralSeries_nilpotencyClass]
  obtain ⟨s, s₁, -, hs₁_G1, hs₁_not, hs_G1, hs_2, hu, -⟩ :=
    hG.exists_blackburn_generators hp_odd hcard hm
  have hsp_cent : s ^ p ∈ Subgroup.center G :=
    pow_prime_mem_center_of_notMem hp hG hcard hm hs_G1 hs_2
  intro d
  induction d with
  | zero =>
    intro k hk1 hdk _
    have hmk : m - 1 ≤ k := by omega
    have hle : (⊤ : Subgroup G).lowerCentralSeries k ≤ ⊥ :=
      ((⊤ : Subgroup G).lowerCentralSeries_antitone hmk).trans_eq hbot
    exact le_bot_iff.mp ((Subgroup.agemo_le_self).trans hle)
  | succ d ih =>
    intro k hk1 hdk hmk
    rcases le_or_gt (m - 1) k with hmk1 | hk_lt
    · have hle : (⊤ : Subgroup G).lowerCentralSeries k ≤ ⊥ :=
        ((⊤ : Subgroup G).lowerCentralSeries_antitone hmk1).trans_eq hbot
      exact le_bot_iff.mp ((Subgroup.agemo_le_self).trans hle)
    · have hk_le : k ≤ m - 2 := by omega
      have hnext : ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).agemo p 1 = ⊥ :=
        ih (k + 1) (by omega) (by omega) (by omega)
      have hnext_pow : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1), z ^ p = 1 := by
        intro z hz
        have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1) hz
        rw [hnext, Subgroup.mem_bot, pow_one] at hmem
        exact hmem
      let u := Group.blackburnSeq s s₁
      have hu_k := (hu k hk1 hk_le).1
      have hu_k_not := (hu k hk1 hk_le).2
      have hu_pow : u k ^ p = 1 := by
        obtain ⟨c, hc_mem, hhp⟩ := Group.exists_hallPetrescu (u k) s p
        have hcomm_us : ⁅u k, s⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
          rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator hu_k (Subgroup.mem_top s)
        have hcs : ∀ j, 2 ≤ j → j ≤ p →
            c j ∈ (⊤ : Subgroup G).lowerCentralSeries (k + (j - 1)) := by
          intro j hj2 hjp
          have hsub := closure_pair_lowerCentralSeries_le_add hcomm_us (j - 1) (by omega)
          exact hsub (hc_mem j hj2 hjp)
        have hkill : ((List.range' 2 (p - 1)).map fun j ↦ c j ^ p.choose j).prod = 1 := by
          refine prod_range_choose_eq_one_of_pow_prime_eq_one hp_prime (by omega) ?_ ?_
          · intro j hj2 hjp
            exact hnext_pow _
              (((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : k + 1 ≤ k + (j - 1)))
                (hcs j hj2 hjp.le))
          · have hcp := hcs p (by omega) le_rfl
            rw [← Subgroup.mem_bot, ← hbot]
            exact ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : m - 1 ≤ k + (p - 1)))
              hcp
        have hus_eq : u k * s = u (k - 1) * s * (u (k - 1))⁻¹ := by
          change Group.blackburnSeq s s₁ k * s =
            Group.blackburnSeq s s₁ (k - 1) * s * (Group.blackburnSeq s s₁ (k - 1))⁻¹
          conv_lhs =>
            rw [show k = (k - 1) + 1 by omega, Group.blackburnSeq_succ, commutatorElement_def]
          group
        have hus_pow : (u k * s) ^ p = s ^ p := by
          rw [hus_eq, conj_pow, Subgroup.mem_center_iff.mp hsp_cent (u (k - 1)),
            mul_inv_cancel_right]
        rw [hkill, mul_one, hus_pow] at hhp
        exact mul_right_cancel (b := s ^ p) (by simpa [one_mul] using hhp)
      refine le_bot_iff.mp (Subgroup.agemo_le_iff.mpr fun g hg ↦ ?_)
      have hgen := hG.lowerCentralSeries_eq_sup_zpowers hcard hk1 hk_le hu_k hu_k_not
      rw [hgen, ← SetLike.mem_coe, Subgroup.normal_mul] at hg
      obtain ⟨z, hz, w, hw, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      obtain ⟨c, hc_mem, hhp⟩ := Group.exists_hallPetrescu z (u k ^ a) p
      let H := Subgroup.closure ({z, u k ^ a} : Set G)
      have hH_le : H ≤ (⊤ : Subgroup G).lowerCentralSeries k := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k) hz
        · exact zpow_mem hu_k a
      have hkill : ((List.range' 2 (p - 1)).map fun j ↦ c j ^ p.choose j).prod = 1 := by
        refine prod_range_choose_eq_one_of_pow_prime_eq_one hp_prime (by omega) ?_ ?_
        · intro j hj2 hjp
          have hsub := subgroup_lowerCentralSeries_le_mul_add hH_le (j - 1)
          have hj_ge : k + 1 ≤ ((j - 1) + 1) * k + (j - 1) := by
            have h1 : 1 * k ≤ ((j - 1) + 1) * k := Nat.mul_le_mul_right k (by omega)
            omega
          exact hnext_pow _
            (((⊤ : Subgroup G).lowerCentralSeries_antitone hj_ge) (hsub (hc_mem j hj2 hjp.le)))
        · have hsub := subgroup_lowerCentralSeries_le_mul_add hH_le (p - 1)
          have hp_ge : m - 1 ≤ ((p - 1) + 1) * k + (p - 1) := by
            have h1 : 1 * k ≤ ((p - 1) + 1) * k := Nat.mul_le_mul_right k (by omega)
            omega
          rw [← Subgroup.mem_bot, ← hbot]
          have hcp := hsub (hc_mem p (by omega) le_rfl)
          exact ((⊤ : Subgroup G).lowerCentralSeries_antitone hp_ge) hcp
      have hz_pow : z ^ p = 1 := hnext_pow z hz
      have hua_pow : (u k ^ a) ^ p = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm a (p : ℤ), zpow_mul, zpow_natCast, hu_pow,
          one_zpow]
      rw [hz_pow, hua_pow, one_mul, hkill, mul_one] at hhp
      rw [Subgroup.mem_bot, pow_one]
      exact hhp.symm

/-- **Odd-prime power filtration of the lower central series**: in any maximal-class $p$-group $G$
of order $p^m$ ($p > 2$, $m \ge 4$) and for any $k \ge 1$,
$\mho_1(\gamma_k(G)) \le \gamma_{\min(k + p - 1,\, m - 1)}(G)$. -/
theorem agemo_lowerCentralSeries_le_lowerCentralSeries_min
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : 4 ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) :
    ((⊤ : Subgroup G).lowerCentralSeries k).agemo p 1 ≤
      (⊤ : Subgroup G).lowerCentralSeries (min (k + p - 1) (m - 1)) := by
  by_cases hmk : m ≤ k + p
  · rw [min_eq_right (by omega),
      agemo_lowerCentralSeries_eq_bot_of_le hp hG hcard hm (m - 1 - k) k hk1 le_rfl hmk]
    exact bot_le
  · have hlt : k + p < m := by omega
    rw [min_eq_left (by omega)]
    let N := (⊤ : Subgroup G).lowerCentralSeries (k + p - 1)
    let q := QuotientGroup.mk' N
    have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
    have hQ := hG.quotient_lowerCentralSeries hcard (by omega) (by omega : k + p - 1 ≤ m - 1)
    have hQ_card :=
      hG.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega : k + p - 1 ≤ m - 1)
    have hQ_ag := agemo_lowerCentralSeries_eq_bot_of_le hp hQ hQ_card (by omega)
      ((k + p - 1 + 1) - 1 - k) k hk1 le_rfl (by omega)
    change ((⊤ : Subgroup G).lowerCentralSeries k).agemo p 1 ≤ N
    rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, Subgroup.map_agemo,
      Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq_surj]
    exact hQ_ag

end PowerCommutatorHelpers

section BlackburnNonexceptionalityAndPowerCommutator

private def modSuccCommutatorHom {H : Type*} [Group H] (y : H) (r : ℕ) (_hr : 1 ≤ r) :
    ↥((⊤ : Subgroup H).lowerCentralSeries r) →*
      (H ⧸ (⊤ : Subgroup H).lowerCentralSeries (r + 2)) where
  toFun a := QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries (r + 2)) ⁅y, (a : H)⁆
  map_one' := by simp only [OneMemClass.coe_one, commutatorElement_one_right, map_one]
  map_mul' a b := by
    let K := (⊤ : Subgroup H).lowerCentralSeries (r + 2)
    let π := QuotientGroup.mk' K
    change π ⁅y, (a : H) * (b : H)⁆ = π ⁅y, (a : H)⁆ * π ⁅y, (b : H)⁆
    have hcomm_ab : ⁅(a : H), ⁅y, (b : H)⁆⁆ ∈ K := by
      have hyb : ⁅y, (b : H)⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (r + 1) := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) b.property
      have hmem := Subgroup.commutator_lowerCentralSeries_le ⊤ r (r + 1)
        (Subgroup.commutator_mem_commutator a.property hyb)
      exact ((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega : r + 2 ≤ r + (r + 1) + 1))
        hmem
    have hq_comm : π (a : H) * π ⁅y, (b : H)⁆ = π ⁅y, (b : H)⁆ * π (a : H) := by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr hcomm_ab
    rw [commutatorElement_mul_right_eq_mul_conj, map_mul, map_mul, map_mul, map_inv]
    calc π ⁅y, (a : H)⁆ * π (a : H) * π ⁅y, (b : H)⁆ * (π (a : H))⁻¹
        = π ⁅y, (a : H)⁆ * (π (a : H) * π ⁅y, (b : H)⁆) * (π (a : H))⁻¹ := by
          rw [mul_assoc (π ⁅y, (a : H)⁆)]
      _ = π ⁅y, (a : H)⁆ * (π ⁅y, (b : H)⁆ * π (a : H)) * (π (a : H))⁻¹ := by rw [hq_comm]
      _ = π ⁅y, (a : H)⁆ * π ⁅y, (b : H)⁆ := by simp [mul_assoc]

private lemma modSuccCommutatorHom_apply {H : Type*} [Group H] (y : H) (r : ℕ) (hr : 1 ≤ r)
    (a : ↥((⊤ : Subgroup H).lowerCentralSeries r)) :
    modSuccCommutatorHom y r hr a =
      QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries (r + 2)) ⁅y, (a : H)⁆ := rfl

private lemma iteratedCommutator_replicate_mem {K : Type*} [Group K] (y : K) :
    ∀ (k : ℕ) {z : K} (r : ℕ), z ∈ (⊤ : Subgroup K).lowerCentralSeries r →
      Group.iteratedCommutator (List.replicate k y ++ [z]) ∈
        (⊤ : Subgroup K).lowerCentralSeries (r + k)
  | 0, z, r, hz => by simpa using hz
  | k + 1, z, r, hz => by
    have hne : ∃ u us, List.replicate k y ++ [z] = u :: us :=
      match k with
      | 0 => ⟨z, [], rfl⟩
      | _ + 1 => ⟨y, _, rfl⟩
    obtain ⟨u, us, hu⟩ := hne
    rw [List.replicate_succ, List.cons_append, hu, Group.iteratedCommutator_cons_cons, ← hu,
      ← add_assoc, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y)
      (iteratedCommutator_replicate_mem y k r hz)

private lemma iteratedCommutator_append_two_eq {K : Type*} [Group K] (a b : K) :
    ∀ as : List K,
      Group.iteratedCommutator (as ++ [a, b]) = Group.iteratedCommutator (as ++ [⁅a, b⁆])
  | [] => by simp
  | c :: cs => by
    have h1 : cs ++ [a, b] ≠ [] := by simp
    have h2 : cs ++ [⁅a, b⁆] ≠ [] := by simp
    cases hc1 : cs ++ [a, b] with
    | nil => exact absurd hc1 h1
    | cons u1 us1 =>
      cases hc2 : cs ++ [⁅a, b⁆] with
      | nil => exact absurd hc2 h2
      | cons u2 us2 =>
        rw [List.cons_append, List.cons_append, hc1, hc2, Group.iteratedCommutator_cons_cons,
          Group.iteratedCommutator_cons_cons, ← hc1, ← hc2,
          iteratedCommutator_append_two_eq a b cs]

private lemma commutator_replicate_congr {H : Type*} [Group H] (y : H) :
    ∀ (d r : ℕ), 1 ≤ r → ∀ {w z : H},
      w ∈ (⊤ : Subgroup H).lowerCentralSeries r →
      z ∈ (⊤ : Subgroup H).lowerCentralSeries r →
      ∀ c : ℤ,
        w⁻¹ * z ^ c ∈ (⊤ : Subgroup H).lowerCentralSeries (r + 1) →
        (Group.iteratedCommutator (List.replicate d y ++ [w]))⁻¹ *
            (Group.iteratedCommutator (List.replicate d y ++ [z])) ^ c ∈
          (⊤ : Subgroup H).lowerCentralSeries (r + d + 1)
  | 0, r, _, w, z, _, _, c, hmod => by simpa using hmod
  | d + 1, r, hr, w, z, hw, hz, c, hmod => by
    have hnonnil : ∀ u : H, ∃ a as, List.replicate d y ++ [u] = a :: as := fun u ↦
      match d with
      | 0 => ⟨u, [], rfl⟩
      | _ + 1 => ⟨y, _, rfl⟩
    obtain ⟨aw, asw, haw⟩ := hnonnil w
    obtain ⟨az, asz, haz⟩ := hnonnil z
    have hcons : ∀ u a as, List.replicate d y ++ [u] = a :: as →
        Group.iteratedCommutator (List.replicate (d + 1) y ++ [u]) =
          ⁅y, Group.iteratedCommutator (List.replicate d y ++ [u])⁆ := fun u a as h ↦ by
      rw [List.replicate_succ, List.cons_append, h, Group.iteratedCommutator_cons_cons]
    rw [hcons w aw asw haw, hcons z az asz haz]
    let A := Group.iteratedCommutator (List.replicate d y ++ [w])
    let B := Group.iteratedCommutator (List.replicate d y ++ [z])
    have hA_mem : A ∈ (⊤ : Subgroup H).lowerCentralSeries (r + d) :=
      iteratedCommutator_replicate_mem y d r hw
    have hB_mem : B ∈ (⊤ : Subgroup H).lowerCentralSeries (r + d) :=
      iteratedCommutator_replicate_mem y d r hz
    have ih := commutator_replicate_congr y d r hr hw hz c hmod
    let e : ↥((⊤ : Subgroup H).lowerCentralSeries (r + d)) :=
      ⟨A⁻¹ * B ^ c, ((⊤ : Subgroup H).lowerCentralSeries_antitone (Nat.le_succ (r + d))) ih⟩
    have he_eq : (⟨B, hB_mem⟩ : ↥((⊤ : Subgroup H).lowerCentralSeries (r + d))) ^ c =
        ⟨A, hA_mem⟩ * e := Subtype.ext (by simp [e, A, B])
    let φ := modSuccCommutatorHom y (r + d) (by omega)
    have hmap := congrArg φ he_eq
    rw [map_zpow, map_mul] at hmap
    have hfe : φ e = 1 := by
      rw [modSuccCommutatorHom_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [show r + d + 2 = (r + d + 1) + 1 by omega, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) ih
    rw [hfe, mul_one] at hmap
    have hq_inv : QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries (r + d + 2))
        (⁅y, A⁆⁻¹ * ⁅y, B⁆ ^ c) = 1 := by
      rw [map_mul, map_inv, map_zpow,
        ← modSuccCommutatorHom_apply y (r + d) (by omega) ⟨A, hA_mem⟩,
        ← modSuccCommutatorHom_apply y (r + d) (by omega) ⟨B, hB_mem⟩, ← hmap, inv_mul_cancel]
    rw [show r + (d + 1) + 1 = r + d + 2 by omega]
    exact (QuotientGroup.eq_one_iff _).mp hq_inv

private lemma iteratedCommutator_replicate_blackburnSeq_mod {H : Type*} [Group H] (s s₁ : H) :
    ∀ d : ℕ,
      (Group.iteratedCommutator (List.replicate d s ++ [Group.blackburnSeq s s₁ 1]))⁻¹ *
          (Group.blackburnSeq s s₁ (d + 1)) ^ ((-1 : ℤ) ^ d) ∈
        (⊤ : Subgroup H).lowerCentralSeries (d + 2)
  | 0 => by
    rw [List.replicate_zero, List.nil_append, Group.iteratedCommutator_singleton, pow_zero,
      zpow_one, inv_mul_cancel]
    exact one_mem _
  | d + 1 => by
    have hnonnil : ∃ a as, List.replicate d s ++ [Group.blackburnSeq s s₁ 1] = a :: as :=
      match d with
      | 0 => ⟨Group.blackburnSeq s s₁ 1, [], rfl⟩
      | _ + 1 => ⟨s, _, rfl⟩
    obtain ⟨a, as, ha⟩ := hnonnil
    have hcons : Group.iteratedCommutator
        (List.replicate (d + 1) s ++ [Group.blackburnSeq s s₁ 1]) =
        ⁅s, Group.iteratedCommutator (List.replicate d s ++ [Group.blackburnSeq s s₁ 1])⁆ := by
      rw [List.replicate_succ, List.cons_append, ha, Group.iteratedCommutator_cons_cons]
    have hcong := commutator_replicate_congr s 1 (d + 1) (by omega)
      (Nat.add_comm 1 d ▸
        iteratedCommutator_replicate_mem s d 1 (Group.blackburnSeq_mem_lowerCentralSeries s s₁ 1))
      (Group.blackburnSeq_mem_lowerCentralSeries s s₁ (d + 1)) ((-1 : ℤ) ^ d)
      (iteratedCommutator_replicate_blackburnSeq_mod s s₁ d)
    simp only [List.replicate_one, List.cons_append, List.nil_append,
      Group.iteratedCommutator_pair] at hcong
    rw [hcons, show d + 1 + 1 + 1 = d + 1 + 2 by omega]
    have hswap : ⁅s, Group.blackburnSeq s s₁ (d + 1)⁆ =
        (Group.blackburnSeq s s₁ (d + 2)) ^ (-1 : ℤ) := by
      conv_rhs => rw [Group.blackburnSeq_succ]
      rw [zpow_neg_one, commutatorElement_inv]
    rw [hswap, ← zpow_mul, show (-1 : ℤ) * (-1 : ℤ) ^ d = (-1 : ℤ) ^ (d + 1) by
      rw [pow_succ']] at hcong
    exact hcong

private lemma commutator_pow_mod_two {G : Type*} [Group G] (s₁ s : G) (i : ℕ) :
    ⁅s₁ ^ i, s⁆⁻¹ * ⁅s₁, s⁆ ^ (i : ℤ) ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  let K := (⊤ : Subgroup G).lowerCentralSeries 2
  let π := QuotientGroup.mk' K
  let φ : G →* (G ⧸ K) :=
    { toFun := fun a ↦ π ⁅a, s⁆
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hcomm : ⁅a, ⁅b, s⁆⁆ ∈ K := by
          have hbs : ⁅b, s⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
            rw [Subgroup.top_lowerCentralSeries_one]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top s)
          exact Subgroup.commutator_lowerCentralSeries_le ⊤ 0 1
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hbs)
        have hq_comm : π a * π ⁅b, s⁆ = π ⁅b, s⁆ * π a := by
          rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
          exact (QuotientGroup.eq_one_iff _).mpr hcomm
        have hq_ab : π ⁅b, s⁆ * π ⁅a, s⁆ = π ⁅a, s⁆ * π ⁅b, s⁆ := by
          rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
          refine (QuotientGroup.eq_one_iff _).mpr ?_
          have hbs : ⁅b, s⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
            rw [Subgroup.top_lowerCentralSeries_one]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top s)
          change ⁅⁅b, s⁆, ⁅a, s⁆⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (1 + 1)
          rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator hbs (Subgroup.mem_top ⁅a, s⁆)
        rw [commutatorElement_mul_left_eq_conj_mul, map_mul, map_mul, map_mul, map_inv, hq_comm,
          mul_inv_cancel_right, hq_ab] }
  have hpow : φ (s₁ ^ i) = (φ s₁) ^ i := map_pow φ s₁ i
  have h1 : π (⁅s₁ ^ i, s⁆⁻¹ * ⁅s₁, s⁆ ^ (i : ℤ)) = 1 := by
    change (φ (s₁ ^ i))⁻¹ * (φ s₁) ^ (i : ℤ) = 1
    rw [hpow, zpow_natCast, inv_mul_cancel]
  exact (QuotientGroup.eq_one_iff _).mp h1

private lemma pow_prime_firstTwoStepCentralizer_notMem_lcs {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G)
    (hcard : Nat.card G = p ^ (p + 2)) {s s₁ : G}
    (hs₁_G1 : s₁ ∈ Group.firstTwoStepCentralizer G) (hs₁_not : s₁ ∉ commutator G)
    (hs_G1 : s ∉ Group.firstTwoStepCentralizer G)
    (hs_2 : s ∉ Group.twoStepCentralizer G (p - 1))
    {i : ℕ} (hi_cop : ¬ p ∣ i) (hs_sp : s ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries p)
    (hsi_sp : (s₁ ^ i * s) ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries p) :
    s₁ ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries (p - 1) ∧
      s₁ ^ p ∉ (⊤ : Subgroup G).lowerCentralSeries p := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Finite G := hG.finite
  let N := (⊤ : Subgroup G).lowerCentralSeries p
  let H := G ⧸ N
  let q := QuotientGroup.mk' N
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hH_lcs : (⊤ : Subgroup H).lowerCentralSeries p = ⊥ := by
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hG_ag : ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 ≤ N := by
    simpa [N, show min (1 + p - 1) (p + 2 - 1) = p by omega] using
      hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hcard (by omega) le_rfl
  have hH_ag : ((⊤ : Subgroup H).lowerCentralSeries 1).agemo p 1 = ⊥ := by
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries,
      ← Subgroup.map_agemo, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hG_ag
  obtain ⟨M, hM_not_dvd, hHP⟩ := Group.hallPetrescu_pow_prime_of_nilpotencyClass_le.{u} hp
  let x : H := q (s₁ ^ i)
  let y : H := q s
  have hx_step : ∀ j, 1 ≤ j → j ≤ p - 2 → ∀ z ∈ (⊤ : Subgroup H).lowerCentralSeries j,
      ⁅x, z⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2) := by
    intro j hj1 hjp z hz
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← map_commutatorElement, ← Subgroup.map_top_of_surjective q hq_surj,
      ← Subgroup.map_lowerCentralSeries]
    refine Subgroup.mem_map_of_mem q ?_
    have hstep := hG.commutator_firstTwoStepCentralizer_lowerCentralSeries_le hp_odd hcard
      (by omega) hj1 (by omega : j ≤ (p + 2) - 4)
    exact hstep (Subgroup.commutator_mem_commutator (pow_mem hs₁_G1 i) hw)
  have heval := hHP hH_lcs hH_ag (y := y) hx_step
  have hy_pow : y ^ p = 1 := by
    dsimp only [y]
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hs_sp
  have hxy_pow : (x * y) ^ p = 1 := by
    dsimp only [x, y]
    rw [← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hsi_sp
  rw [hy_pow, mul_one, hxy_pow, one_mul] at heval
  let u₁ : G := Group.blackburnSeq s s₁ 1
  have hu₁_eq : u₁ = ⁅s₁, s⁆ := by
    rw [show u₁ = Group.blackburnSeq s s₁ (0 + 1) from rfl, Group.blackburnSeq_succ,
      Group.blackburnSeq_zero]
  have hu₁_G : u₁ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
    Group.blackburnSeq_mem_lowerCentralSeries s s₁ 1
  have hmod1 : (q ⁅s₁ ^ i, s⁆)⁻¹ * (q u₁) ^ (i : ℤ) ∈ (⊤ : Subgroup H).lowerCentralSeries 2 := by
    have hcom := commutator_pow_mod_two s₁ s i
    have hm := Subgroup.mem_map_of_mem q hcom
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq_surj] at hm
    rw [hu₁_eq]
    simpa [map_mul, map_inv, map_zpow, map_commutatorElement] using hm
  have hcomm_xy_eq : Group.iteratedCommutator (List.replicate (p - 2) y ++ [x, y]) =
      (Group.iteratedCommutator (List.replicate (p - 2) y ++ [q u₁])) ^ (i : ℤ) := by
    rw [iteratedCommutator_append_two_eq x y (List.replicate (p - 2) y)]
    have hcon := commutator_replicate_congr y (p - 2) 1 le_rfl
      (by
        rw [Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
      (by
        rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries]
        exact Subgroup.mem_map_of_mem q hu₁_G)
      (i : ℤ)
      (by simpa [x, y, map_commutatorElement] using hmod1)
    rw [show 1 + (p - 2) + 1 = p by omega, hH_lcs, Subgroup.mem_bot, inv_mul_eq_one] at hcon
    exact hcon
  have hrep_eq : Group.iteratedCommutator (List.replicate (p - 2) y ++ [q u₁]) =
      (q (Group.blackburnSeq s s₁ (p - 1))) ^ ((-1 : ℤ) ^ (p - 2)) := by
    have hcon := iteratedCommutator_replicate_blackburnSeq_mod y (q s₁) (p - 2)
    rw [show p - 2 + 2 = p by omega, hH_lcs, Subgroup.mem_bot, inv_mul_eq_one] at hcon
    have hq_u1 : Group.blackburnSeq y (q s₁) 1 = q u₁ := by
      rw [Group.blackburnSeq_succ, Group.blackburnSeq_zero, ← map_commutatorElement, ← hu₁_eq]
    have hq_up1 : Group.blackburnSeq y (q s₁) (p - 2 + 1) =
        q (Group.blackburnSeq s s₁ (p - 1)) := by
      rw [show p - 2 + 1 = p - 1 by omega, ← MonoidHom.map_blackburnSeq]
    rwa [hq_u1, hq_up1] at hcon
  rw [hcomm_xy_eq, hrep_eq, ← zpow_mul, ← zpow_mul] at heval
  have hup_mem : q (Group.blackburnSeq s s₁ (p - 1)) ∈
      (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries]
    exact Subgroup.mem_map_of_mem q (Group.blackburnSeq_mem_lowerCentralSeries s s₁ (p - 1))
  have hup_not : Group.blackburnSeq s s₁ (p - 1) ∉ N := by
    have hbb := hG.blackburnSeq_mem_and_notMem_lowerCentralSeries hp_odd hcard (by omega)
      hs₁_G1 hs₁_not hs_G1 (by simpa [show p + 2 - 3 = p - 1 by omega] using hs_2)
      (by omega : 1 ≤ p - 1) (by omega : p - 1 ≤ p)
    simpa [N, show p - 1 + 1 = p by omega] using hbb.2
  have hup_ne1 : q (Group.blackburnSeq s s₁ (p - 1)) ≠ 1 := fun h1 ↦
    hup_not ((QuotientGroup.eq_one_iff _).mp h1)
  have hup_ord : orderOf (q (Group.blackburnSeq s s₁ (p - 1))) = p := by
    have hQ := hG.quotient_lowerCentralSeries hcard (by omega) (by omega : p ≤ p + 2 - 1)
    have hQ_card :=
      hG.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega : p ≤ p + 2 - 1)
    have hcard_p1 : Nat.card ↥((⊤ : Subgroup H).lowerCentralSeries (p - 1)) = p := by
      rw [hQ.natCard_lowerCentralSeries hQ_card (by omega) (by omega),
        show p + 1 - 1 - (p - 1) = 1 by omega, pow_one]
    have hdvd : orderOf (q (Group.blackburnSeq s s₁ (p - 1))) ∣ p :=
      (Subgroup.orderOf_dvd_natCard _ hup_mem).trans (dvd_of_eq hcard_p1)
    exact (hp_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
      hup_ne1 (orderOf_eq_one_iff.mp h1)
  have hexp_not_dvd : ¬ (p : ℤ) ∣ ((-1 : ℤ) ^ (p - 2) * (i : ℤ) * M) := by
    intro hdvd
    have hdvd1 : (p : ℤ) ∣ (i : ℤ) * M := by
      rcases neg_one_pow_eq_or (R := ℤ) (p - 2) with hpos | hneg
      · rwa [hpos, one_mul] at hdvd
      · rwa [hneg, neg_one_mul, neg_mul, dvd_neg] at hdvd
    rcases Int.Prime.dvd_mul' hp_prime hdvd1 with hi_dvd | hM_dvd
    · exact hi_cop (Int.natCast_dvd_natCast.mp hi_dvd)
    · exact hM_not_dvd hM_dvd
  have hxp_ne1 : x ^ p ≠ 1 := by
    rw [heval]
    intro h1
    rw [← orderOf_dvd_iff_zpow_eq_one, hup_ord, ← mul_assoc] at h1
    exact hexp_not_dvd h1
  have hsp_not_N : s₁ ^ p ∉ N := by
    intro hmem
    apply hxp_ne1
    dsimp only [x]
    rw [← map_pow, ← pow_mul, mul_comm i p, pow_mul, map_pow]
    have hq1 : q (s₁ ^ p) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rw [hq1, one_pow]
  have hs1p_comm : s₁ ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one, ← hG.frattini_eq_commutator]
    exact hG.isPGroup.top_agemo_one_le_frattini
      (by simpa using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top s₁))
  have hs1p_q_pow : (q (s₁ ^ p)) ^ p = 1 := by
    have hmem : (q (s₁ ^ p)) ^ (p ^ 1) ∈ ((⊤ : Subgroup H).lowerCentralSeries 1).agemo p 1 := by
      refine Subgroup.pow_mem_agemo ?_
      rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries]
      exact Subgroup.mem_map_of_mem q hs1p_comm
    rwa [hH_ag, Subgroup.mem_bot, pow_one] at hmem
  have hq_sp_i_mem : (q (s₁ ^ p)) ^ (i : ℤ) ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
    have hpow_eq : (q (s₁ ^ p)) ^ (i : ℤ) = x ^ p := by
      dsimp only [x]
      rw [zpow_natCast, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm p i]
    rw [hpow_eq, heval]
    exact zpow_mem hup_mem _
  have hcop : Nat.Coprime i p := (hp_prime.coprime_iff_not_dvd.mpr hi_cop).symm
  have his : IsCoprime (i : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  obtain ⟨a, b, hab⟩ := his
  have hq_sp_mem : q (s₁ ^ p) ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
    have heq : q (s₁ ^ p) =
        ((q (s₁ ^ p)) ^ (i : ℤ)) ^ a * ((q (s₁ ^ p)) ^ (p : ℤ)) ^ b := by
      calc q (s₁ ^ p) = (q (s₁ ^ p)) ^ (a * (i : ℤ) + b * (p : ℤ)) := by rw [hab, zpow_one]
        _ = ((q (s₁ ^ p)) ^ (i : ℤ)) ^ a * ((q (s₁ ^ p)) ^ (p : ℤ)) ^ b := by
            rw [zpow_add, mul_comm a _, zpow_mul, mul_comm b _, zpow_mul]
    rw [heq]
    refine mul_mem (zpow_mem hq_sp_i_mem a) ?_
    rw [zpow_natCast, hs1p_q_pow, one_zpow]
    exact one_mem _
  have hs1p_mem : s₁ ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries (p - 1) := by
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.mem_map] at hq_sp_mem
    obtain ⟨w, hw, hwq⟩ := hq_sp_mem
    have hker : w⁻¹ * s₁ ^ p ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hwq, inv_mul_cancel]
    have hN_le : N ≤ (⊤ : Subgroup G).lowerCentralSeries (p - 1) :=
      (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.sub_le p 1)
    simpa using mul_mem hw (hN_le hker)
  exact ⟨hs1p_mem, hsp_not_N⟩

private lemma mem_twoStepCentralizer_of_commute {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 2) {x y : G}
    (hx_mem : x ∈ (⊤ : Subgroup G).lowerCentralSeries k)
    (hx_not : x ∉ (⊤ : Subgroup G).lowerCentralSeries (k + 1))
    (hcomm : ⁅x, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) :
    y ∈ Group.twoStepCentralizer G k := by
  have hgen := hG.lowerCentralSeries_eq_sup_zpowers hcard hk1 hkm hx_mem hx_not
  rw [Group.mem_twoStepCentralizer_iff]
  intro w hw
  rw [hgen, ← SetLike.mem_coe, Subgroup.normal_mul] at hw
  obtain ⟨z, hz, u, hu, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hzs : ⁅z, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top y)
  have hxa : ⁅x ^ a, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
    let N := (⊤ : Subgroup G).lowerCentralSeries (k + 2)
    let q := QuotientGroup.mk' N
    have hq_comm : q x * q y = q y * q x := by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr hcomm
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change q ⁅x ^ a, y⁆ = 1
    rw [map_commutatorElement, map_zpow, commutatorElement_eq_one_iff_mul_comm]
    exact (Commute.zpow_left hq_comm a).eq
  rw [commutatorElement_mul_left_eq_conj_mul]
  exact mul_mem (((⊤ : Subgroup G).lowerCentralSeries_normal (k + 2)).conj_mem _ hxa z) hzs

private lemma twoStepCentralizer_eq_firstTwoStepCentralizer_of_mem {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : 4 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 3) {s₁ : G}
    (hs₁_G1 : s₁ ∈ Group.firstTwoStepCentralizer G) (hs₁_not : s₁ ∉ commutator G)
    (hs₁_mem2 : s₁ ∈ Group.twoStepCentralizer G k) :
    Group.twoStepCentralizer G k = Group.firstTwoStepCentralizer G := by
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hG1_eq : Group.firstTwoStepCentralizer G = commutator G ⊔ Subgroup.zpowers s₁ := by
    refine eq_sup_zpowers_of_prime_card_aux hp_prime (Group.commutator_le_firstTwoStepCentralizer G)
      hs₁_G1 hs₁_not ?_
    rw [hG.natCard_firstTwoStepCentralizer hcard hm, hG.natCard_commutator hcard, ← pow_succ',
      show m - 2 + 1 = m - 1 by omega]
  have hG1_le : Group.firstTwoStepCentralizer G ≤ Group.twoStepCentralizer G k := by
    rw [hG1_eq]
    exact sup_le (Group.commutator_le_twoStepCentralizer G k) (Subgroup.zpowers_le.mpr hs₁_mem2)
  refine (Subgroup.eq_of_le_of_card_ge hG1_le ?_).symm
  rw [hG.natCard_twoStepCentralizer hcard hm hk1 hkm, hG.natCard_firstTwoStepCentralizer hcard hm]

private lemma twoStepCentralizer_pred_three_eq_of_add_two {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G)
    (hcard : Nat.card G = p ^ (p + 2)) :
    Group.twoStepCentralizer G (p - 1) = Group.firstTwoStepCentralizer G := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Finite G := hG.finite
  obtain ⟨s, s₁, -, hs₁_G1, hs₁_not, hs_G1, hs_2, -, -⟩ :=
    hG.exists_blackburn_generators hp_odd hcard (by omega)
  have hs_2' : s ∉ Group.twoStepCentralizer G (p - 1) := by
    simpa [show p + 2 - 3 = p - 1 by omega] using hs_2
  have hs₁_mem2 : s₁ ∈ Group.twoStepCentralizer G (p - 1) := by
    by_contra hs₁_not2
    have hex_i : ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ s₁ ^ i * s ∉ Group.twoStepCentralizer G (p - 1) := by
      by_cases h1 : s₁ ^ 1 * s ∈ Group.twoStepCentralizer G (p - 1)
      · refine ⟨2, Or.inr rfl, fun h2 ↦ hs₁_not2 ?_⟩
        have heq : s₁ = (s₁ ^ 2 * s) * (s₁ ^ 1 * s)⁻¹ := by group
        rw [heq]
        exact mul_mem h2 (inv_mem h1)
      · exact ⟨1, Or.inl rfl, h1⟩
    obtain ⟨i, hi_or, hsi_not2⟩ := hex_i
    have hsi_not_G1 : s₁ ^ i * s ∉ Group.firstTwoStepCentralizer G := fun hmem ↦ hs_G1 <| by
      have heq : s = (s₁ ^ i)⁻¹ * (s₁ ^ i * s) := by group
      rw [heq]
      exact mul_mem (inv_mem (pow_mem hs₁_G1 i)) hmem
    have hi_cop : ¬ p ∣ i := by
      rcases hi_or with rfl | rfl
      · exact hp_prime.not_dvd_one
      · intro h2
        have := Nat.le_of_dvd (by decide) h2
        omega
    have hZ_eq : Subgroup.center G = (⊤ : Subgroup G).lowerCentralSeries p := by
      rw [← Subgroup.upperCentralSeries_one,
        hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
        show p + 2 - 1 - 1 = p by omega]
    have hs_sp : s ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries p := by
      rw [← hZ_eq]
      exact pow_prime_mem_center_of_notMem hp hG hcard (by omega) hs_G1 hs_2
    have hsi_sp : (s₁ ^ i * s) ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries p := by
      rw [← hZ_eq]
      exact pow_prime_mem_center_of_notMem hp hG hcard (by omega) hsi_not_G1
        (by simpa [show p + 2 - 3 = p - 1 by omega] using hsi_not2)
    obtain ⟨hs1p_mem, hs1p_not⟩ := pow_prime_firstTwoStepCentralizer_notMem_lcs hp hG hcard
      hs₁_G1 hs₁_not hs_G1 hs_2' hi_cop hs_sp hsi_sp
    have hs₁_in := mem_twoStepCentralizer_of_commute hG hcard (by omega : 1 ≤ p - 1)
      (by omega : p - 1 ≤ p + 2 - 2) hs1p_mem
      (by simpa [show p - 1 + 1 = p by omega] using hs1p_not)
      (by
        rw [commutatorElement_eq_one_iff_mul_comm.mpr
          ((Commute.refl s₁).pow_left p).eq]
        exact one_mem _)
    exact hs₁_not2 hs₁_in
  exact twoStepCentralizer_eq_firstTwoStepCentralizer_of_mem hG hcard (by omega)
    (by omega) le_rfl hs₁_G1 hs₁_not hs₁_mem2

private lemma commutator_firstTwoStepCentralizer_self_le {p : ℕ} [Fact p.Prime] {Q : Type*}
    [Group Q] (hQ : IsMaximalClassPGroup p Q) {n : ℕ} (hcard : Nat.card Q = p ^ n)
    (hn : 4 ≤ n) :
    ⁅Group.firstTwoStepCentralizer Q, Group.firstTwoStepCentralizer Q⁆ ≤
      (⊤ : Subgroup Q).lowerCentralSeries 3 := by
  have hp : p.Prime := Fact.out
  have : Finite Q := hQ.finite
  let G₁ := Group.firstTwoStepCentralizer Q
  let G₂ := (⊤ : Subgroup Q).lowerCentralSeries 1
  let K₃ := (⊤ : Subgroup Q).lowerCentralSeries 3
  have hG2_le_G1 : G₂ ≤ G₁ := by
    change (⊤ : Subgroup Q).lowerCentralSeries 1 ≤ G₁
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Group.commutator_le_firstTwoStepCentralizer Q
  let N : Subgroup ↥G₁ := K₃.subgroupOf G₁
  let H₂ : Subgroup ↥G₁ := G₂.subgroupOf G₁
  have hG1_card : Nat.card ↥G₁ = p ^ (n - 1) := hQ.natCard_firstTwoStepCentralizer hcard hn
  have hH2_idx : H₂.index = p := by
    have hmul := H₂.card_mul_index
    have hG2_eq : G₂ = commutator Q := Subgroup.top_lowerCentralSeries_one
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hG2_le_G1).toEquiv, hG2_eq,
      hQ.natCard_commutator hcard, hG1_card,
      show p ^ (n - 1) = p ^ (n - 2) * p by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
      at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul
  have hmap_cent : H₂.map (QuotientGroup.mk' N) ≤ Subgroup.center (↥G₁ ⧸ N) := by
    rintro _ ⟨y, hy, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun w ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N w
    have hq1 : QuotientGroup.mk' N ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr <|
      Group.le_firstTwoStepCentralizer_iff.mp le_rfl
          (Subgroup.commutator_mem_commutator x.property hy)
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq1
  have hZ_idx_dvd : (Subgroup.center (↥G₁ ⧸ N)).index ∣ p := by
    have hK3_le : K₃ ≤ G₂ := (⊤ : Subgroup Q).lowerCentralSeries_antitone (by decide)
    have hcomap : (H₂.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H₂ := by
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr (Subgroup.subgroupOf_mono G₁ hK3_le)]
    have hmap_idx : (H₂.map (QuotientGroup.mk' N)).index = p := by
      rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hcomap,
        hH2_idx]
    exact hmap_idx ▸ Subgroup.index_dvd_of_le hmap_cent
  have hQ_ab : IsMulCommutative (↥G₁ ⧸ N) := by
    have : IsCyclic ((↥G₁ ⧸ N) ⧸ Subgroup.center (↥G₁ ⧸ N)) := by
      rw [Subgroup.index_eq_card] at hZ_idx_dvd
      rcases hp.eq_one_or_self_of_dvd _ hZ_idx_dvd with h1 | hp'
      · have := Finite.card_le_one_iff_subsingleton.mp h1.le
        infer_instance
      · exact isCyclic_of_prime_card hp'
    exact isMulCommutative_of_isCyclic_quotient_center_self (↥G₁ ⧸ N)
  have hcomm_le : commutator ↥G₁ ≤ N := by
    simpa [QuotientGroup.ker_mk'] using Group.Abelianization.commutator_le_ker (QuotientGroup.mk' N)
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have h1 : ⁅(⟨a, ha⟩ : ↥G₁), ⟨b, hb⟩⁆ ∈ commutator ↥G₁ := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact hcomm_le h1

private lemma firstTwoStepCentralizer_lowerCentralSeries_le_add_two {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) {Q : Type u} [Group Q] (hQ : IsMaximalClassPGroup p Q)
    (hcard : Nat.card Q = p ^ (p + 2)) :
    ∀ j : ℕ, 1 ≤ j →
      (Group.firstTwoStepCentralizer Q).lowerCentralSeries j ≤
        (⊤ : Subgroup Q).lowerCentralSeries (2 * j + 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hcl : Group.nilpotencyClass Q = p + 1 := by
    simpa [show p + 2 - 1 = p + 1 by omega] using hQ.nilpotencyClass_eq_of_natCard_eq_pow hcard
  have hbot : (⊤ : Subgroup Q).lowerCentralSeries (p + 1) = ⊥ := by
    rw [← hcl, Subgroup.lowerCentralSeries_nilpotencyClass]
  have hZ_eq : Subgroup.center Q = (⊤ : Subgroup Q).lowerCentralSeries p := by
    rw [← Subgroup.upperCentralSeries_one,
      hQ.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
      show p + 2 - 1 - 1 = p by omega]
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact commutator_firstTwoStepCentralizer_self_le hQ hcard (by omega)
  | succ j hj1 ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono ih le_rfl).trans ?_
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
    by_cases hlt : 2 * j + 1 ≤ p - 2
    · rw [← Group.le_twoStepCentralizer_iff,
        hQ.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard (by omega) (by omega) hlt]
    · by_cases heq : 2 * j + 1 = p - 1
      · rw [heq, ← Group.le_twoStepCentralizer_iff,
          twoStepCentralizer_pred_three_eq_of_add_two hp hQ hcard]
      · have hge : p ≤ 2 * j + 1 := by omega
        have hle_Z : (⊤ : Subgroup Q).lowerCentralSeries (2 * j + 1) ≤ Subgroup.center Q := by
          rw [hZ_eq]
          exact (⊤ : Subgroup Q).lowerCentralSeries_antitone hge
        have hbot_comm :
            ⁅(⊤ : Subgroup Q).lowerCentralSeries (2 * j + 1),
              Group.firstTwoStepCentralizer Q⁆ ≤ ⊥ := by
          rw [Subgroup.commutator_le]
          intro a ha b _
          rw [commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp (hle_Z ha) b).symm]
          exact one_mem _
        exact hbot_comm.trans bot_le

private lemma blackburnSeq_one_pow_prime_notMem {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    (hm : p + 1 < m) {s s₁ : G} (hs₁_G1 : s₁ ∈ Group.firstTwoStepCentralizer G)
    (hs₁_not : s₁ ∉ commutator G) (hs_G1 : s ∉ Group.firstTwoStepCentralizer G) :
    Group.blackburnSeq s s₁ 1 ^ p ∉ (⊤ : Subgroup G).lowerCentralSeries (p + 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  let N := (⊤ : Subgroup G).lowerCentralSeries (p + 1)
  let Q := G ⧸ N
  let q := QuotientGroup.mk' N
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hQ := hG.quotient_lowerCentralSeries hcard (by omega) (by omega : p + 1 ≤ m - 1)
  have hQ_card :=
    hG.natCard_quotient_lowerCentralSeries hcard (by omega) (by omega : p + 1 ≤ m - 1)
  have hN_le3 : N ≤ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hqs1_G1 : q s₁ ∈ Group.firstTwoStepCentralizer Q := by
    rw [← Group.map_firstTwoStepCentralizer_mk' hN_le3]
    exact Subgroup.mem_map_of_mem q hs₁_G1
  have hqs1_not : q s₁ ∉ commutator Q := by
    intro hmem
    rw [← Subgroup.top_lowerCentralSeries_one, ← Subgroup.map_top_of_surjective q hq_surj,
      ← Subgroup.map_lowerCentralSeries, Subgroup.top_lowerCentralSeries_one,
      Subgroup.mem_map] at hmem
    obtain ⟨w, hw, hwq⟩ := hmem
    have hker : w⁻¹ * s₁ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hwq, inv_mul_cancel]
    have hN_comm : N ≤ commutator G := by
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
    exact hs₁_not (by simpa using mul_mem hw (hN_comm hker))
  have hqs_G1 : q s ∉ Group.firstTwoStepCentralizer Q := by
    intro hmem
    have hc : s ∈ (Group.firstTwoStepCentralizer Q).comap q := hmem
    rw [Group.comap_firstTwoStepCentralizer_mk' hN_le3] at hc
    exact hs_G1 hc
  have hQ_2step : Group.twoStepCentralizer Q (p - 1) = Group.firstTwoStepCentralizer Q :=
    twoStepCentralizer_pred_three_eq_of_add_two hp hQ hQ_card
  have hqs_2 : q s ∉ Group.twoStepCentralizer Q (p - 1) := by
    rwa [hQ_2step]
  have hqs1s_G1 : q s₁ ^ 1 * q s ∉ Group.firstTwoStepCentralizer Q := fun hmem ↦ hqs_G1 <| by
    have heq : q s = (q s₁ ^ 1)⁻¹ * (q s₁ ^ 1 * q s) := by group
    rw [heq]
    exact mul_mem (inv_mem (pow_mem hqs1_G1 1)) hmem
  have hqs1s_2 : q s₁ ^ 1 * q s ∉ Group.twoStepCentralizer Q (p - 1) := by
    rwa [hQ_2step]
  have hZ_Q : Subgroup.center Q = (⊤ : Subgroup Q).lowerCentralSeries p := by
    rw [← Subgroup.upperCentralSeries_one,
      hQ.upperCentralSeries_eq_lowerCentralSeries hQ_card (by omega),
      show p + 1 + 1 - 1 - 1 = p by omega]
  have hqsp : q s ^ p ∈ (⊤ : Subgroup Q).lowerCentralSeries p := by
    rw [← hZ_Q]
    exact pow_prime_mem_center_of_notMem hp hQ hQ_card (by omega) hqs_G1 hqs_2
  have hqs1sp : (q s₁ ^ 1 * q s) ^ p ∈ (⊤ : Subgroup Q).lowerCentralSeries p := by
    rw [← hZ_Q]
    exact pow_prime_mem_center_of_notMem hp hQ hQ_card (by omega) hqs1s_G1 hqs1s_2
  obtain ⟨hqp_mem, hqp_not⟩ := pow_prime_firstTwoStepCentralizer_notMem_lcs hp hQ hQ_card
    hqs1_G1 hqs1_not hqs_G1 hqs_2 hp_prime.not_dvd_one hqsp hqs1sp
  let a : Q := q s₁
  let b : Q := q s * (q s₁)⁻¹ * (q s)⁻¹
  have ha_G1 : a ∈ Group.firstTwoStepCentralizer Q := hqs1_G1
  have hb_G1 : b ∈ Group.firstTwoStepCentralizer Q :=
    (Group.firstTwoStepCentralizer_normal Q).conj_mem _ (inv_mem hqs1_G1) (q s)
  obtain ⟨c, hc_mem, hhp⟩ := Group.exists_hallPetrescu a b p
  have hbot_Q : (⊤ : Subgroup Q).lowerCentralSeries (p + 1) = ⊥ := by
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hkill : ((List.range' 2 (p - 1)).map fun j ↦ c j ^ p.choose j).prod = 1 := by
    have hH_le : Subgroup.closure ({a, b} : Set Q) ≤ Group.firstTwoStepCentralizer Q := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl) <;> assumption
    have hQ_ag3 : ((⊤ : Subgroup Q).lowerCentralSeries 3).agemo p 1 = ⊥ := by
      have hle := hQ.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hQ_card (by omega)
        (k := 3) (by decide)
      rw [show min (3 + p - 1) (p + 1 + 1 - 1) = p + 1 by omega, hbot_Q] at hle
      exact le_bot_iff.mp hle
    refine prod_range_choose_eq_one_of_pow_prime_eq_one hp_prime (by omega) ?_ ?_
    · intro j hj2 hjp
      have hsub := Subgroup.lowerCentralSeries_mono (j - 1) hH_le
      have hle3 := (firstTwoStepCentralizer_lowerCentralSeries_le_add_two hp hQ hQ_card (j - 1)
        (by omega)).trans' hsub
      have hc3 : c j ∈ (⊤ : Subgroup Q).lowerCentralSeries 3 :=
        ((⊤ : Subgroup Q).lowerCentralSeries_antitone (by omega : 3 ≤ 2 * (j - 1) + 1))
          (hle3 (hc_mem j hj2 hjp.le))
      have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1) hc3
      rwa [hQ_ag3, Subgroup.mem_bot, pow_one] at hmem
    · have hsub := Subgroup.lowerCentralSeries_mono (p - 1) hH_le
      have hle_fin := (firstTwoStepCentralizer_lowerCentralSeries_le_add_two hp hQ hQ_card (p - 1)
        (by omega)).trans' hsub
      rw [← Subgroup.mem_bot, ← hbot_Q]
      exact ((⊤ : Subgroup Q).lowerCentralSeries_antitone (by omega : p + 1 ≤ 2 * (p - 1) + 1))
        (hle_fin (hc_mem p (by omega) le_rfl))
  have hb_pow : b ^ p = q s * (a ^ p)⁻¹ * (q s)⁻¹ := by
    dsimp only [b]
    rw [conj_pow, inv_pow]
  have hab_eq : a * b = q (Group.blackburnSeq s s₁ 1) := by
    dsimp only [a, b]
    rw [Group.blackburnSeq_succ, Group.blackburnSeq_zero, map_commutatorElement,
      commutatorElement_def]
    group
  rw [hkill, mul_one, hab_eq, hb_pow] at hhp
  have hcomm_eq : q (Group.blackburnSeq s s₁ 1 ^ p) = ⁅a ^ p, q s⁆ := by
    rw [map_pow, ← hhp]
    simp [commutatorElement_def, mul_assoc]
  intro hmem
  have h1 : q (Group.blackburnSeq s s₁ 1 ^ p) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
  rw [hcomm_eq, commutatorElement_eq_one_iff_mul_comm] at h1
  have hqs_mem2 := mem_twoStepCentralizer_of_commute hQ hQ_card (by omega : 1 ≤ p - 1)
    (by omega : p - 1 ≤ p + 1 + 1 - 2) hqp_mem
    (by simpa [show p - 1 + 1 = p by omega] using hqp_not)
    (by rw [commutatorElement_eq_one_iff_mul_comm.mpr h1]; exact one_mem _)
  exact hqs_2 hqs_mem2

/-- **Blackburn–Huppert–Berkovich power-commutator theorem** (Blackburn 1958, Theorem 3.2;
Huppert III.14.22(b); Berkovich Vol. 1, Theorem 9.6(b)): for any odd prime $p > 2$ and any
maximal-class $p$-group $G$ of order $p^m > p^{p+1}$, $\mho_1([G, G]) = \gamma_p(G)$ (in
$0$-indexed `lowerCentralSeries`, i.e. `((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 =
(⊤ : Subgroup G).lowerCentralSeries p`). -/
theorem agemo_lowerCentralSeries_one_eq_lowerCentralSeries_prime
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m) :
    ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 =
      (⊤ : Subgroup G).lowerCentralSeries p := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Finite G := hG.finite
  have hle : ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 ≤
      (⊤ : Subgroup G).lowerCentralSeries p := by
    have hle' := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hcard (by omega)
      (k := 1) le_rfl
    rwa [show min (1 + p - 1) (m - 1) = p by omega] at hle'
  obtain ⟨s, s₁, -, hs₁_G1, hs₁_not, hs_G1, -, -, -⟩ :=
    hG.exists_blackburn_generators hp_odd hcard (by omega)
  have hu1_not := blackburnSeq_one_pow_prime_notMem hp hG hcard hm hs₁_G1 hs₁_not hs_G1
  have hu1_ag :
      Group.blackburnSeq s s₁ 1 ^ p ∈ ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 := by
    simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1)
      (Group.blackburnSeq_mem_lowerCentralSeries s s₁ 1)
  have _ : (((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1).Normal := inferInstance
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  by_contra hlt_card
  push Not at hlt_card
  obtain ⟨r, hr⟩ :=
    (hG.isPGroup.to_subgroup (((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1)).exists_card_eq
  have hr_lt : r < m - 1 - p := by
    rw [hr, hG.natCard_lowerCentralSeries hcard (by omega) (by omega)] at hlt_card
    exact (Nat.pow_lt_pow_iff_right hp_prime.one_lt).mp hlt_card
  have heq_r := hG.eq_lowerCentralSeries_of_normal_natCard_eq_pow hcard (by omega : r < m - 1) hr
  have hle_p1 : ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 ≤
      (⊤ : Subgroup G).lowerCentralSeries (p + 1) := by
    rw [heq_r]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  exact hu1_not (hle_p1 hu1_ag)

/-- In any maximal-class $p$-group $G$ of order $p^m > p^{p+1}$ ($p > 2$), $p^2$ divides the
exponent of the fundamental subgroup `Group.firstTwoStepCentralizer G`. -/
theorem prime_sq_dvd_exponent_firstTwoStepCentralizer
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m) :
    p ^ 2 ∣ Monoid.exponent (Group.firstTwoStepCentralizer G) := by
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hag := hG.agemo_lowerCentralSeries_one_eq_lowerCentralSeries_prime hp hcard hm
  have hne_bot : (⊤ : Subgroup G).lowerCentralSeries p ≠ ⊥ := by
    intro hbot
    have hcard_1 : Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries p) = 1 := by
      rw [hbot, Subgroup.card_bot]
    rw [hG.natCard_lowerCentralSeries hcard (by omega) (by omega)] at hcard_1
    have hgt : 1 < p ^ (m - 1 - p) := Nat.one_lt_pow (by omega) hp_prime.one_lt
    omega
  have hex : ∃ x ∈ (⊤ : Subgroup G).lowerCentralSeries 1, x ^ p ≠ 1 := by
    by_contra! hall
    have hle : ((⊤ : Subgroup G).lowerCentralSeries 1).agemo p 1 ≤ ⊥ :=
      Subgroup.agemo_le_iff.mpr fun x hx ↦ by simpa [pow_one] using hall x hx
    exact hne_bot (hag ▸ le_bot_iff.mp hle)
  obtain ⟨x, hx_mem, hx_pow⟩ := hex
  have hxG1 : x ∈ Group.firstTwoStepCentralizer G :=
    Group.commutator_le_firstTwoStepCentralizer G (by rwa [← Subgroup.top_lowerCentralSeries_one])
  let y : ↥(Group.firstTwoStepCentralizer G) := ⟨x, hxG1⟩
  have hy_pow : y ^ p ≠ 1 := fun h1 ↦ hx_pow (congrArg Subtype.val h1)
  obtain ⟨r, hr⟩ := hG.isPGroup.to_subgroup (Group.firstTwoStepCentralizer G) y
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp_prime).mp (orderOf_dvd_of_pow_eq_one hr)
  have hk_ge : 2 ≤ k := by
    by_contra hk1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
    · have hy1 : y = 1 := orderOf_eq_one_iff.mp (by simpa using hk)
      exact hy_pow (by simp [hy1])
    · have hyp : y ^ p = 1 := by
        rw [← pow_one p, ← hk]
        exact pow_orderOf_eq_one y
      exact hy_pow hyp
  have hord_dvd : p ^ 2 ∣ orderOf y := by
    rw [hk]
    exact Nat.pow_dvd_pow p hk_ge
  exact dvd_trans hord_dvd (Monoid.order_dvd_exponent y)

/-- **Blackburn–Huppert–Berkovich non-exceptionality theorem** (Blackburn 1958, Theorem 3.2;
Huppert III.14.14; Berkovich Vol. 1, Theorem 9.6(a)): if $p > 2$ is an odd prime and $G$ is a
maximal-class $p$-group of order $p^m > p^{p+1}$, then the last two-step centralizer
`Group.twoStepCentralizer G (m - 3)` coincides with the fundamental subgroup
`Group.firstTwoStepCentralizer G`. -/
theorem twoStepCentralizer_pred_three_eq_firstTwoStepCentralizer
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m) :
    Group.twoStepCentralizer G (m - 3) = Group.firstTwoStepCentralizer G := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : Finite G := hG.finite
  have : Group.IsNilpotent G := hG.isNilpotent
  rcases eq_or_lt_of_le (show p + 2 ≤ m by omega) with rfl | hm3
  · exact twoStepCentralizer_pred_three_eq_of_add_two hp hG hcard
  · obtain ⟨s, s₁, -, hs₁_G1, hs₁_not, hs_G1, hs_2, -, -⟩ :=
      hG.exists_blackburn_generators hp_odd hcard (by omega)
    let u := Group.blackburnSeq s s₁
    have hu1_not : u 1 ^ p ∉ (⊤ : Subgroup G).lowerCentralSeries (p + 1) :=
      blackburnSeq_one_pow_prime_notMem hp hG hcard hm hs₁_G1 hs₁_not hs_G1
    have hu1_mem : u 1 ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries p := by
      have hle := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hcard (by omega)
        (k := 1) le_rfl
      rw [show min (1 + p - 1) (m - 1) = p by omega] at hle
      have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1)
        (Group.blackburnSeq_mem_lowerCentralSeries s s₁ 1)
      rw [pow_one] at hmem
      exact hle hmem
    have hpow_step : ∀ k, 1 ≤ k → k ≤ m - p - 2 →
        u k ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries (k + p - 1) ∧
          u k ^ p ∉ (⊤ : Subgroup G).lowerCentralSeries (k + p) := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base =>
        intro _
        exact ⟨by rwa [show 1 + p - 1 = p by omega], by rwa [add_comm 1 p]⟩
      | succ k hk1 ih =>
        intro hkm
        obtain ⟨huk_mem, huk_not⟩ := ih (by omega)
        have hsucc_mem : u (k + 1) ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries (k + p) := by
          have hle := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hcard (by omega)
            (k := k + 1) (by omega)
          rw [show min (k + 1 + p - 1) (m - 1) = k + p by omega] at hle
          have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1)
            (Group.blackburnSeq_mem_lowerCentralSeries s s₁ (k + 1))
          rw [pow_one] at hmem
          exact hle hmem
        refine ⟨by rwa [show k + 1 + p - 1 = k + p by omega], fun hsucc_not ↦ ?_⟩
        obtain ⟨c, hc_mem, hhp⟩ := Group.exists_commutator_pow_hallPetrescu s (u k) p
        let H := Subgroup.closure ({⁅s, u k⁆, (u k)⁻¹} : Set G)
        have hH_le : H ≤ (⊤ : Subgroup G).lowerCentralSeries k := by
          rw [Subgroup.closure_le]
          rintro x (rfl | rfl)
          · rw [← commutatorElement_inv, ← Group.blackburnSeq_succ s s₁ k]
            exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k)
              (inv_mem (Group.blackburnSeq_mem_lowerCentralSeries s s₁ (k + 1)))
          · exact inv_mem (Group.blackburnSeq_mem_lowerCentralSeries s s₁ k)
        have hag_2k : ((⊤ : Subgroup G).lowerCentralSeries (2 * k + 1)).agemo p 1 ≤
            (⊤ : Subgroup G).lowerCentralSeries (k + p + 1) := by
          have hle := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hcard (by omega)
            (k := 2 * k + 1) (by omega)
          have hmin_ge : k + p + 1 ≤ min (2 * k + 1 + p - 1) (m - 1) := by omega
          exact hle.trans ((⊤ : Subgroup G).lowerCentralSeries_antitone hmin_ge)
        have hE_mem : ((List.range' 2 (p - 1)).map fun j ↦ c j ^ p.choose j).prod ∈
            (⊤ : Subgroup G).lowerCentralSeries (k + p + 1) := by
          have hrange : List.range' 2 (p - 1) = List.range' 2 (p - 2) ++ [p] := by
            rw [show p - 1 = (p - 2) + 1 by omega, List.range'_concat]
            congr 2
            omega
          rw [hrange, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            Nat.choose_self, pow_one]
          refine mul_mem (Subgroup.list_prod_mem _ fun g hg ↦ ?_) ?_
          · rw [List.mem_map] at hg
            obtain ⟨j, hj, rfl⟩ := hg
            obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hj
            have hj2 : 2 ≤ 2 + 1 * i := by omega
            have hjp : 2 + 1 * i < p := by omega
            obtain ⟨q, hq⟩ := hp_prime.dvd_choose_self (by omega : 2 + 1 * i ≠ 0) hjp
            have hsub := subgroup_lowerCentralSeries_le_mul_add hH_le ((2 + 1 * i) - 1)
            have hj_ge : 2 * k + 1 ≤ ((2 + 1 * i - 1) + 1) * k + (2 + 1 * i - 1) := by
              have h1 : 2 * k ≤ ((2 + 1 * i - 1) + 1) * k := Nat.mul_le_mul_right k (by omega)
              omega
            have hcj_2k : c (2 + 1 * i) ∈ (⊤ : Subgroup G).lowerCentralSeries (2 * k + 1) :=
              ((⊤ : Subgroup G).lowerCentralSeries_antitone hj_ge) (hsub (hc_mem _ hj2 hjp.le))
            have hmem_ag : c (2 + 1 * i) ^ p ∈
                ((⊤ : Subgroup G).lowerCentralSeries (2 * k + 1)).agemo p 1 := by
              simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) hcj_2k
            rw [hq, pow_mul]
            exact pow_mem (hag_2k hmem_ag) q
          · have hsub := subgroup_lowerCentralSeries_le_mul_add hH_le (p - 1)
            have hp_ge : k + p + 1 ≤ ((p - 1) + 1) * k + (p - 1) := by
              have h1 : 3 * k ≤ ((p - 1) + 1) * k := Nat.mul_le_mul_right k (by omega)
              omega
            exact ((⊤ : Subgroup G).lowerCentralSeries_antitone hp_ge)
              (hsub (hc_mem p (by omega) le_rfl))
        have hsu_mem : ⁅s, u k ^ p⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + p + 1) := by
          have hsu_pow : ⁅s, u k⁆ ^ p = (u (k + 1) ^ p)⁻¹ := by
            rw [← inv_pow]
            change ⁅s, Group.blackburnSeq s s₁ k⁆ ^ p = (Group.blackburnSeq s s₁ (k + 1))⁻¹ ^ p
            rw [Group.blackburnSeq_succ, commutatorElement_inv]
          have hsucc_not' : u (k + 1) ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries (k + p + 1) := by
            rwa [show k + 1 + p = k + p + 1 by omega] at hsucc_not
          rw [hhp, hsu_pow]
          exact mul_mem (inv_mem hsucc_not') hE_mem
        have hs_mem_2 := mem_twoStepCentralizer_of_commute hG hcard (by omega : 1 ≤ k + p - 1)
          (by omega : k + p - 1 ≤ m - 2) huk_mem
          (by simpa [show k + p - 1 + 1 = k + p by omega] using huk_not)
          (by
            rw [show k + p - 1 + 2 = k + p + 1 by omega, ← commutatorElement_inv]
            exact inv_mem hsu_mem)
        rw [hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard (by omega)
          (by omega : 1 ≤ k + p - 1) (by omega : k + p - 1 ≤ m - 4)] at hs_mem_2
        exact hs_G1 hs_mem_2
    let k₀ := m - p - 2
    have hk0_ge : 1 ≤ k₀ := by omega
    obtain ⟨hu0_mem, hu0_not⟩ := hpow_step k₀ hk0_ge le_rfl
    have hu0_mem' : u k₀ ^ p ∈ (⊤ : Subgroup G).lowerCentralSeries (m - 3) := by
      simpa [k₀, show m - p - 2 + p - 1 = m - 3 by omega] using hu0_mem
    have hu0_not' : u k₀ ^ p ∉ (⊤ : Subgroup G).lowerCentralSeries (m - 2) := by
      simpa [k₀, show m - p - 2 + p = m - 2 by omega] using hu0_not
    have hbot : (⊤ : Subgroup G).lowerCentralSeries (m - 1) = ⊥ := by
      rw [← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
        Subgroup.lowerCentralSeries_nilpotencyClass]
    have hcomm_s1_u0 : ⁅s₁, u k₀ ^ p⁆ = 1 := by
      obtain ⟨c, hc_mem, hhp⟩ := Group.exists_commutator_pow_hallPetrescu s₁ (u k₀) p
      have hs1_uk : ⁅s₁, u k₀⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k₀ + 2) :=
        hG.commutator_firstTwoStepCentralizer_lowerCentralSeries_le hp_odd hcard (by omega) hk0_ge
          (by omega : k₀ ≤ m - 4)
          (Subgroup.commutator_mem_commutator hs₁_G1
            (Group.blackburnSeq_mem_lowerCentralSeries s s₁ k₀))
      have hag_k2 : ((⊤ : Subgroup G).lowerCentralSeries (k₀ + 2)).agemo p 1 = ⊥ := by
        have hle := hG.agemo_lowerCentralSeries_le_lowerCentralSeries_min hp hcard (by omega)
          (k := k₀ + 2) (by omega)
        rw [show min (k₀ + 2 + p - 1) (m - 1) = m - 1 by omega, hbot] at hle
        exact le_bot_iff.mp hle
      have hs1_uk_pow : ⁅s₁, u k₀⁆ ^ p = 1 := by
        have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1) hs1_uk
        rwa [hag_k2, Subgroup.mem_bot, pow_one] at hmem
      let H₀ := Subgroup.closure ({⁅s₁, u k₀⁆, (u k₀)⁻¹} : Set G)
      have hH0_le : H₀ ≤ (⊤ : Subgroup G).lowerCentralSeries k₀ := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : k₀ ≤ k₀ + 2)) hs1_uk
        · exact inv_mem (Group.blackburnSeq_mem_lowerCentralSeries s s₁ k₀)
      have hkill : ((List.range' 2 (p - 1)).map fun j ↦ c j ^ p.choose j).prod = 1 := by
        refine prod_range_choose_eq_one_of_pow_prime_eq_one hp_prime (by omega) ?_ ?_
        · intro j hj2 hjp
          have hsub := subgroup_lowerCentralSeries_le_mul_add hH0_le (j - 1)
          have hj_ge : k₀ + 2 ≤ ((j - 1) + 1) * k₀ + (j - 1) := by
            have h1 : 2 * k₀ ≤ ((j - 1) + 1) * k₀ := Nat.mul_le_mul_right k₀ (by omega)
            omega
          have hcj_k2 : c j ∈ (⊤ : Subgroup G).lowerCentralSeries (k₀ + 2) :=
            ((⊤ : Subgroup G).lowerCentralSeries_antitone hj_ge) (hsub (hc_mem j hj2 hjp.le))
          have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1) hcj_k2
          rwa [hag_k2, Subgroup.mem_bot, pow_one] at hmem
        · have hsub := subgroup_lowerCentralSeries_le_mul_add hH0_le (p - 1)
          have hp_ge : m - 1 ≤ ((p - 1) + 1) * k₀ + (p - 1) := by
            have h1 : 3 * k₀ ≤ ((p - 1) + 1) * k₀ := Nat.mul_le_mul_right k₀ (by omega)
            omega
          rw [← Subgroup.mem_bot, ← hbot]
          exact ((⊤ : Subgroup G).lowerCentralSeries_antitone hp_ge)
            (hsub (hc_mem p (by omega) le_rfl))
      rw [hhp, hs1_uk_pow, hkill, mul_one]
    have hs₁_mem2 := mem_twoStepCentralizer_of_commute hG hcard (by omega : 1 ≤ m - 3)
      (by omega : m - 3 ≤ m - 2) hu0_mem'
      (by simpa [show m - 3 + 1 = m - 2 by omega] using hu0_not')
      (by rw [← commutatorElement_inv, hcomm_s1_u0, inv_one]; exact one_mem _)
    exact twoStepCentralizer_eq_firstTwoStepCentralizer_of_mem hG hcard (by omega)
      (by omega) le_rfl hs₁_G1 hs₁_not hs₁_mem2

/-- For $p > 2$ and $|G| = p^m > p^{p+1}$, every two-step centralizer
`Group.twoStepCentralizer G k` ($1 \le k \le m - 3$) coincides with
`Group.firstTwoStepCentralizer G`. -/
theorem twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 3) :
    Group.twoStepCentralizer G k = Group.firstTwoStepCentralizer G := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · exact hG.twoStepCentralizer_pred_three_eq_firstTwoStepCentralizer hp hcard hm
  · exact hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard (by omega) hk1 (by omega)

/-- Every maximal-class $p$-group ($p > 2$) of order $p^m > p^{p+1}$ is non-exceptional. -/
theorem not_isExceptionalMaximalClassPGroup_of_prime_add_one_lt
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p G := by
  rintro ⟨-, n, -, hcard', -, k₁, k₂, hk11, hk1n, hk21, hk2n, hne⟩
  have hn : n = m := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard'.symm.trans hcard)
  subst hn
  rw [hG.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt hp hcard hm hk11 hk1n,
    hG.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt hp hcard hm hk21 hk2n]
    at hne
  exact hne rfl

/-- **Berkovich Theorem 9.6(c)**: in any maximal-class $p$-group $G$ of order $p^m > p^{p+1}$ (all
primes $p$), every element $x \notin \mathrm{firstTwoStepCentralizer}(G)$ has centralizer
$C_G(x)$ of exact order $p^2$. -/
theorem natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m)
    {x : G} (hx : x ∉ Group.firstTwoStepCentralizer G) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · exact hG.natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer_of_two hcard
      (by omega) hx
  · refine hG.natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer hcard (by omega)
      fun k hk1 hkm ↦ ?_
    rwa [hG.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt hp2 hcard hm hk1 hkm]

private lemma normal_le_lowerCentralSeries_succ_of_lt {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m)
    {H : Subgroup G} [H.Normal] {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m - 1)
    (hlt : H < (⊤ : Subgroup G).lowerCentralSeries r) :
    H ≤ (⊤ : Subgroup G).lowerCentralSeries (r + 1) := by
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hG.finite
  by_cases hbot : H = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨k, hk⟩ := (hG.isPGroup.to_subgroup H).exists_card_eq
    have hcard_lt : Nat.card ↥H < Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries r) :=
      lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun heq ↦
        hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le heq.symm.le)
    rw [hk, hG.natCard_lowerCentralSeries hcard hr1 (by omega)] at hcard_lt
    have hk_lt : k < m - 1 - r := by
      by_contra hk_ge
      have hpow := Nat.pow_le_pow_right hp_prime.pos (by omega : m - 1 - r ≤ k)
      omega
    rw [hG.eq_lowerCentralSeries_of_normal_natCard_eq_pow hcard (by omega : k < m - 1) hk]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)

/-- **Berkovich Theorem 9.6(e)**: in a maximal-class $p$-group $G$ of order $p^m > p^{p+1}$ with
$p > 2$, every maximal subgroup $M \neq G_1$ is itself of maximal class. -/
theorem isMaximalClassPGroup_of_isCoatom_ne_firstTwoStepCentralizer
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {G : Type u} [Group G]
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : p + 1 < m)
    {M : Subgroup G} (hM : IsCoatom M) (hM_ne : M ≠ Group.firstTwoStepCentralizer G) :
    IsMaximalClassPGroup p M := by
  have hp_prime : p.Prime := Fact.out
  have : Finite G := hG.finite
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨hM_norm, hM_idx⟩ := hG.isPGroup.normal_and_index_eq_prime_of_isCoatom hM
  have hM_card : Nat.card ↥M = p ^ (m - 1) := by
    have hmul := M.card_mul_index
    rw [hcard, hM_idx, show p ^ m = p ^ (m - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
  have hm5 : 5 ≤ m := by omega
  have hM_le_cl : Group.nilpotencyClass ↥M ≤ m - 2 := by
    have h := IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow (p := p) (by omega : 2 ≤ m - 1)
      hM_card
    rwa [show m - 1 - 1 = m - 2 by omega] at h
  let N : ℕ → Subgroup G := fun j ↦ ((⊤ : Subgroup M).lowerCentralSeries j).map M.subtype
  have hN_norm : ∀ j, (N j).Normal := fun j ↦
    normal_map_characteristic_of_normal (top_lowerCentralSeries_characteristic ↥M j)
  have hN1_le : N 1 ≤ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    let K₂ := (⊤ : Subgroup G).lowerCentralSeries 2
    let q := QuotientGroup.mk' K₂
    have hK2_le_M : K₂ ≤ M := by
      have hK2_frat : K₂ ≤ frattini G := by
        rw [hG.frattini_eq_commutator, ← Subgroup.top_lowerCentralSeries_one]
        exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
      exact hK2_frat.trans (frattini_le_coatom hM)
    have hMQ_card : Nat.card ↥(M.map q) = p ^ 2 := by
      have hker : (q.comp M.subtype).ker = K₂.subgroupOf M := by
        ext ⟨x, _⟩
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.mem_subgroupOf]
        exact QuotientGroup.eq_one_iff _
      have hrange : (q.comp M.subtype).range = M.map q := by ext y; simp [q]
      have hquo := Nat.card_congr (QuotientGroup.quotientKerEquivRange (q.comp M.subtype)).toEquiv
      rw [hrange, hker] at hquo
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (K₂.subgroupOf M)
      rw [hquo, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK2_le_M).toEquiv,
        hM_card, hG.natCard_lowerCentralSeries hcard (k := 2) (by decide) (by omega),
        show m - 1 - 2 = m - 3 by omega,
        show p ^ (m - 1) = p ^ 2 * p ^ (m - 3) by rw [← pow_add, show 2 + (m - 3) = m - 1 by omega]]
        at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos _) hmul.symm
    have hMQ_ab : IsMulCommutative ↥(M.map q) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq hMQ_card
    have hcomm_M : commutator (M.map q) = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id _))
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← QuotientGroup.eq_one_iff]
    have hy' : y ∈ commutator ↥M := by rwa [← Subgroup.top_lowerCentralSeries_one]
    have hmap_bot : (commutator ↥M).map (q.comp M.subtype).rangeRestrict ≤ ⊥ := by
      have : (commutator ↥M).map (q.comp M.subtype).rangeRestrict =
          commutator ↥(q.comp M.subtype).range := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective _ (q.comp M.subtype).rangeRestrict_surjective]
      rw [this, show (q.comp M.subtype).range = M.map q from by ext z; simp [q], hcomm_M]
    have h1 := hmap_bot (Subgroup.mem_map_of_mem _ hy')
    rw [Subgroup.mem_bot, Subtype.ext_iff, OneMemClass.coe_one] at h1
    exact h1
  have hN_eq : ∀ j, 1 ≤ j → j ≤ m - 3 →
      N j = (⊤ : Subgroup G).lowerCentralSeries (j + 1) := by
    intro j hj1
    refine Nat.le_induction ?_ (fun i hi1 ih hi_le ↦ ?_) j hj1
    · intro _
      have _ := hN_norm 1
      by_contra hne
      have hN1_le_K3 := normal_le_lowerCentralSeries_succ_of_lt hG hcard (by decide) (by omega)
        (lt_of_le_of_ne hN1_le hne)
      have hM_le_G1 : M ≤ Group.firstTwoStepCentralizer G := by
        rw [Group.le_firstTwoStepCentralizer_iff, Subgroup.commutator_le]
        intro a ha x hx
        have hK1_le_M : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ M := by
          rw [Subgroup.top_lowerCentralSeries_one, ← hG.frattini_eq_commutator]
          exact frattini_le_coatom hM
        have hcomm : ⁅(⟨a, ha⟩ : ↥M), ⟨x, hK1_le_M hx⟩⁆ ∈
            (⊤ : Subgroup ↥M).lowerCentralSeries 1 := by
          rw [Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        exact hN1_le_K3 (Subgroup.mem_map.mpr ⟨_, hcomm, rfl⟩)
      exact hG.firstTwoStepCentralizer_ne_top hcard (by omega)
        (hM.2 (Group.firstTwoStepCentralizer G) (lt_of_le_of_ne hM_le_G1 hM_ne))
    · have ih' := ih (by omega)
      have _ := hN_norm (i + 1)
      have hsucc_le : N (i + 1) ≤ (⊤ : Subgroup G).lowerCentralSeries (i + 2) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
        rw [Subgroup.lowerCentralSeries_succ] at hy ⊢
        have hmap_sub : M.subtype y ∈ (⁅(⊤ : Subgroup ↥M).lowerCentralSeries i,
            (⊤ : Subgroup ↥M)⁆).map M.subtype := Subgroup.mem_map_of_mem _ hy
        rw [Subgroup.map_commutator,
          (by ext z; simp : (⊤ : Subgroup ↥M).map M.subtype = M)] at hmap_sub
        change N i = (⊤ : Subgroup G).lowerCentralSeries (i + 1) at ih'
        rw [show ((⊤ : Subgroup ↥M).lowerCentralSeries i).map M.subtype = N i from rfl, ih']
          at hmap_sub
        exact Subgroup.commutator_mono le_rfl le_top hmap_sub
      by_contra hne
      have hsucc_le_next := normal_le_lowerCentralSeries_succ_of_lt hG hcard (by omega) (by omega)
        (lt_of_le_of_ne hsucc_le hne)
      have hM_le_step : M ≤ Group.twoStepCentralizer G (i + 1) := by
        rw [Group.le_twoStepCentralizer_iff_commutator_le, Subgroup.commutator_le]
        intro a ha x hx
        change N i = (⊤ : Subgroup G).lowerCentralSeries (i + 1) at ih'
        rw [← ih'] at hx
        obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
        have hcomm : ⁅(⟨a, ha⟩ : ↥M), y⁆ ∈ (⊤ : Subgroup ↥M).lowerCentralSeries (i + 1) := by
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy
        exact hsucc_le_next (Subgroup.mem_map.mpr ⟨_, hcomm, rfl⟩)
      rw [hG.twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt hp hcard hm
        (by omega) (by omega)] at hM_le_step
      exact hG.firstTwoStepCentralizer_ne_top hcard (by omega)
        (hM.2 (Group.firstTwoStepCentralizer G) (lt_of_le_of_ne hM_le_step hM_ne))
  have hN_last := hN_eq (m - 3) (by omega) le_rfl
  rw [show m - 3 + 1 = m - 2 by omega] at hN_last
  have hN_ne_bot : N (m - 3) ≠ ⊥ := by
    intro hbot
    have hcard_1 : Nat.card ↥(N (m - 3)) = 1 := by rw [hbot, Subgroup.card_bot]
    rw [hN_last, hG.natCard_lowerCentralSeries hcard (by omega) (by omega),
      show m - 1 - (m - 2) = 1 by omega, pow_one] at hcard_1
    exact hp_prime.ne_one hcard_1
  have hM_lcs_ne : (⊤ : Subgroup ↥M).lowerCentralSeries (m - 3) ≠ ⊥ := by
    intro hbot
    apply hN_ne_bot
    change ((⊤ : Subgroup ↥M).lowerCentralSeries (m - 3)).map M.subtype = ⊥
    rw [hbot, Subgroup.map_bot]
  have hM_cl_gt : ¬ Group.nilpotencyClass ↥M ≤ m - 3 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
    exact hM_lcs_ne
  refine isMaximalClassPGroup_iff.mpr ⟨m - 1, by omega, hM_card, ?_⟩
  omega

end BlackburnNonexceptionalityAndPowerCommutator

end IsMaximalClassPGroup

end
