module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
public import PaperLib.GroupTheory.PGroup.TwoStepCentralizer

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-!
# Fundamental Subgroup Foundations, Normal-Subgroup Rigidity, and Suzuki's Criterion

This module develops the foundational structural theory of maximal-class $p$-groups under
standard Lean axioms:

1. **Unmarked foundational results (standard Lean axioms)**:
   * Exact normal-subgroup rigidity
     (`IsMaximalClassPGroup.eq_lowerCentralSeries_of_normal_index_eq_pow` and
     `IsMaximalClassPGroup.eq_lowerCentralSeries_of_normal_natCard_eq_pow`): every normal
     subgroup of index $p^i \ge p^2$ equals $\gamma_{i-1}(G)$.
   * Centralizer order rigidity for elements outside all two-step centralizers
     (`IsMaximalClassPGroup.natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer`).
   * $2$-group fundamental-subgroup cyclicity
     (`IsMaximalClassPGroup.isCyclic_firstTwoStepCentralizer_of_two`), commutativity, and
     uniformity of two-step centralizers for $p = 2$.
   * Suzuki's self-centralizing order-$p^2$ criterion
     (`IsPGroup.isMaximalClassPGroup_of_centralizer_eq_self` and
     `IsPGroup.isMaximalClassPGroup_of_natCard_centralizer_eq_prime_sq`).
2. **Unmarked base-case theorems (standard Lean axioms)** (see
   `PaperLib.GroupTheory.PGroup.BlackburnPowerCommutator` for Blackburn 9.6(a)–(b) and
   corollaries, `PaperLib.GroupTheory.PGroup.UniqueNormalIndex` for Berkovich Theorem 12.9,
   and `PaperLib.GroupTheory.PGroup.MaximalClassWitnesses` for sharpness witnesses):
   * `IsPGroup.isMaximalClassPGroup_of_natCard_eq_pow_prime_succ`: $|G| = p^{p+1}$ base case
     for Berkovich Theorem 12.9 (`IsPGroup p G`, uniqueness of `⊥` at index $p^{p+1}$, and
     lifting `IsMaximalClassPGroup p (G ⧸ ⊥)` to `IsMaximalClassPGroup p G`).
   * `Group.blackburn_9_6_a_base_order_prime_pow_four`: $m = 4$ base case on
     `U := Group.UnipotentShiftFiveThree` proving `IsMaximalClassPGroup 5 U`,
     `Nat.card U = 5 ^ 4`, $\gamma_3(U) = \bot$, and $C_U(\gamma_1(U)) = G_1(U)$.

## Main declarations

* `IsMaximalClassPGroup.eq_lowerCentralSeries_of_normal_index_eq_pow`,
  `IsMaximalClassPGroup.eq_lowerCentralSeries_of_normal_natCard_eq_pow`.
* `IsMaximalClassPGroup.natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer`.
* `IsMaximalClassPGroup.isCyclic_firstTwoStepCentralizer_of_two`,
  `IsMaximalClassPGroup.isMulCommutative_firstTwoStepCentralizer_of_two`,
  `IsMaximalClassPGroup.twoStepCentralizer_eq_firstTwoStepCentralizer_of_two`,
  `IsMaximalClassPGroup.natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer_of_two`.
* `IsPGroup.isMaximalClassPGroup_of_centralizer_eq_self`,
  `IsPGroup.isMaximalClassPGroup_of_natCard_centralizer_eq_prime_sq`.
* `IsPGroup.isMaximalClassPGroup_of_natCard_eq_pow_prime_succ`,
  `Group.blackburn_9_6_a_base_order_prime_pow_four`.

## References

* Noureddine Snanou, *On p-groups of maximal class*, arXiv:2006.15737 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Unmarked Maximal-Class Structural Theorems (Standard Lean Axioms) -/

section UnmarkedFoundations

namespace IsMaximalClassPGroup

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma eq_sup_zpowers_of_prime_card_aux {q : ℕ} [Finite G]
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

private lemma normal_map_characteristic_of_normal {H : Subgroup G} [H.Normal]
    {K : Subgroup H} (hK : K.Characteristic) : (K.map H.subtype).Normal := by
  refine ⟨fun y hy g ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hy
  let ψ : MulAut H :=
    { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, ‹H.Normal›.conj_mem _ x.property g⟩
      invFun := fun x ↦ ⟨g⁻¹ * (x : G) * g, by
        simpa [mul_assoc] using ‹H.Normal›.conj_mem _ x.property g⁻¹⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  have hm' : ψ m ∈ K := (SetLike.ext_iff.mp (hK.fixed ψ) m).mpr hm
  exact Subgroup.mem_map.mpr ⟨ψ m, hm', rfl⟩

/-- In a maximal-class $p$-group $G$ of order $p^m$, every normal subgroup $N \trianglelefteq G$
of index $p^i \ge p^2$ ($2 \le i \le m$) coincides with $\gamma_{i-1}(G)$. -/
theorem eq_lowerCentralSeries_of_normal_index_eq_pow (hG : IsMaximalClassPGroup p G) {m : ℕ}
    (hcard : Nat.card G = p ^ m) {N : Subgroup G} [N.Normal] {i : ℕ} (hi : 2 ≤ i) (him : i ≤ m)
    (hidx : N.index = p ^ i) :
    N = (⊤ : Subgroup G).lowerCentralSeries (i - 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have : Group.IsNilpotent (G ⧸ N) := (hG.isPGroup.to_quotient N).isNilpotent
  have hqcard : Nat.card (G ⧸ N) = p ^ i := N.index_eq_card.symm.trans hidx
  have hcl : Group.nilpotencyClass (G ⧸ N) ≤ i - 1 :=
    IsPGroup.nilpotencyClass_le_pred_of_natCard_eq_pow hi hqcard
  have hbot : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries (i - 1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl
  let q := QuotientGroup.mk' N
  have hle : (⊤ : Subgroup G).lowerCentralSeries (i - 1) ≤ N := by
    rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N), hbot]
  have hN_card : Nat.card ↥N = p ^ (m - i) := by
    have hmul := N.card_mul_index
    rw [hcard, hidx, show p ^ m = p ^ (m - i) * p ^ i by
      rw [← pow_add, Nat.sub_add_cancel him]] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i) hmul
  have hL_card : Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (i - 1)) = p ^ (m - i) := by
    rcases eq_or_lt_of_le him with rfl | hlt
    · have : Group.IsNilpotent G := hG.isNilpotent
      rw [← hG.nilpotencyClass_eq_of_natCard_eq_pow hcard,
        Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.card_bot, Nat.sub_self, pow_zero]
    · have hm3 := hG.three_le_of_natCard_eq_pow hcard
      rw [hG.natCard_lowerCentralSeries hcard (by omega) (by omega),
        show m - 1 - (i - 1) = m - i by omega]
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hN_card, hL_card])).symm

/-- In a maximal-class $p$-group $G$ of order $p^m$, every normal subgroup $N \trianglelefteq G$
of order $p^i$ with $0 \le i < m - 1$ coincides with $\gamma_{m - 1 - i}(G)$. -/
theorem eq_lowerCentralSeries_of_normal_natCard_eq_pow (hG : IsMaximalClassPGroup p G) {m : ℕ}
    (hcard : Nat.card G = p ^ m) {N : Subgroup G} [N.Normal] {i : ℕ} (hi : i < m - 1)
    (hN : Nat.card ↥N = p ^ i) :
    N = (⊤ : Subgroup G).lowerCentralSeries (m - 1 - i) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  have hidx : N.index = p ^ (m - i) := by
    have hmul := N.card_mul_index
    rw [hN, hcard, show p ^ m = p ^ i * p ^ (m - i) by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul
  have heq := hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard (i := m - i)
    (by omega) (by omega) hidx
  rwa [show m - i - 1 = m - 1 - i by omega] at heq

private lemma subgroup_eq_top_of_sup_commutator_eq_top
    (hG : IsMaximalClassPGroup p G) {H : Subgroup G} (h : H ⊔ commutator G = ⊤) : H = ⊤ := by
  have : Finite G := hG.finite
  have hfrat : H ⊔ frattini G = ⊤ := by
    rw [hG.frattini_eq_commutator]
    exact h
  by_contra hne
  obtain ⟨M, hM, hleM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hne
  exact hM.1 (top_le_iff.mp (hfrat ▸ sup_le hleM (frattini_le_coatom hM)))

/-- In a maximal-class $p$-group $G$ of order $p^m$ ($m \ge 4$), any element $x \in G$ lying outside
every two-step centralizer `Group.twoStepCentralizer G k` for $1 \le k \le m - 3$ has centralizer
$C_G(x)$ of exact order $p^2$. -/
theorem natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer
    (hG : IsMaximalClassPGroup p G) {m : ℕ} (hcard : Nat.card G = p ^ m) (hm : 4 ≤ m)
    {x : G} (hx : ∀ k, 1 ≤ k → k ≤ m - 3 → x ∉ Group.twoStepCentralizer G k) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  let C := Subgroup.centralizer ({x} : Set G)
  have hZ_le_C : Subgroup.center G ≤ C := fun z hz ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact Subgroup.mem_center_iff.mp hz x
  have hx_not_G1 : x ∉ Group.firstTwoStepCentralizer G := by
    rw [Group.firstTwoStepCentralizer_def]
    exact hx 1 le_rfl (by omega)
  have hx_not_Z : x ∉ Subgroup.center G := fun hxz ↦ hx_not_G1 <| by
    have hZ_le_comm : Subgroup.center G ≤ commutator G := by
      rw [← Subgroup.upperCentralSeries_one,
        hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
        show m - 1 - 1 = m - 2 by omega, ← Subgroup.top_lowerCentralSeries_one]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
    exact Group.commutator_le_firstTwoStepCentralizer G (hZ_le_comm hxz)
  have hC_ge_p2 : p ^ 2 ≤ Nat.card ↥C := by
    have hlt : Subgroup.center G < Subgroup.center G ⊔ Subgroup.zpowers x :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hx_not_Z (heq ▸ Subgroup.mem_sup_right (mem_zpowers x))
    have hle : Subgroup.center G ⊔ Subgroup.zpowers x ≤ C :=
      sup_le hZ_le_C (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]))
    obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hlt.le
    obtain ⟨k, hk⟩ :=
      (hG.isPGroup.to_subgroup (Subgroup.center G ⊔ Subgroup.zpowers x)).exists_card_eq
    have ha_gt : 1 < a := by
      by_contra ha1
      have ha0 : a ≠ 0 := by
        intro h0
        have hpos : 0 < Nat.card ↥(Subgroup.center G ⊔ Subgroup.zpowers x) := Nat.card_pos
        rw [ha, h0, mul_zero] at hpos
        omega
      have ha_eq : a = 1 := by omega
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by simp [ha, ha_eq]))
    rw [hk, hG.natCard_center] at ha
    have ha_ge : p ≤ a := by
      have hdvd : a ∣ p ^ k := ⟨p, by linarith⟩
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨j, _, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at ha_gt
      · exact Nat.le_self_pow hj.ne' p
    have hsup_ge : p ^ 2 ≤ Nat.card ↥(Subgroup.center G ⊔ Subgroup.zpowers x) := by
      rw [hk, ← ha.symm]
      calc p ^ 2 = p * p := sq p
        _ ≤ p * a := Nat.mul_le_mul_left p ha_ge
    exact hsup_ge.trans (Subgroup.card_le_of_le hle)
  have hC_inf_lcs : ∀ k, 1 ≤ k → k ≤ m - 2 →
      C ⊓ (⊤ : Subgroup G).lowerCentralSeries k ≤ Subgroup.center G := by
    intro k hk1 hkm
    have hd : ∀ d, 1 ≤ m - 2 - d → m - 2 - d ≤ m - 2 →
        C ⊓ (⊤ : Subgroup G).lowerCentralSeries (m - 2 - d) ≤ Subgroup.center G := by
      intro d
      induction d with
      | zero =>
        intro _ _
        rw [Nat.sub_zero, ← show m - 1 - 1 = m - 2 by omega,
          ← hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
          Subgroup.upperCentralSeries_one]
        exact inf_le_right
      | succ d ih =>
        intro h1 _
        let r := m - 2 - (d + 1)
        have hr1 : 1 ≤ r := h1
        have hr3 : r ≤ m - 3 := by omega
        have hr_succ : r + 1 = m - 2 - d := by omega
        have hle_succ : C ⊓ (⊤ : Subgroup G).lowerCentralSeries r ≤
            (⊤ : Subgroup G).lowerCentralSeries (r + 1) := by
          intro y ⟨hyC, hyr⟩
          by_contra hy_not
          have hgen := hG.lowerCentralSeries_eq_sup_zpowers hcard hr1 (by omega) hyr hy_not
          have hx_mem : x ∈ Group.twoStepCentralizer G r := by
            rw [Group.mem_twoStepCentralizer_iff]
            intro w hw
            let S : Subgroup G :=
              { carrier := { v | ⁅v, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (r + 2) }
                one_mem' := by simp
                mul_mem' := by
                  intro u v hu hv
                  change ⁅u * v, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (r + 2)
                  rw [commutatorElement_mul_left_eq_conj_mul]
                  refine mul_mem ?_ hu
                  exact ((⊤ : Subgroup G).lowerCentralSeries_normal (r + 2)).conj_mem _ hv u
                inv_mem' := by
                  intro u hu
                  change ⁅u⁻¹, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (r + 2)
                  have hid : ⁅u⁻¹, x⁆ = u⁻¹ * ⁅u, x⁆⁻¹ * u := by
                    simp [commutatorElement_def, mul_assoc]
                  rw [hid]
                  have hconj : u⁻¹ * ⁅u, x⁆⁻¹ * u = u⁻¹ * ⁅u, x⁆⁻¹ * u⁻¹⁻¹ := by simp
                  rw [hconj]
                  exact ((⊤ : Subgroup G).lowerCentralSeries_normal (r + 2)).conj_mem _
                    (inv_mem hu) u⁻¹ }
            have hleS : (⊤ : Subgroup G).lowerCentralSeries r ≤ S := by
              rw [hgen]
              refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
              · intro u hu
                change ⁅u, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (r + 2)
                rw [Subgroup.lowerCentralSeries_succ]
                exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top x)
              · change ⁅y, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (r + 2)
                have hyx : y * x = x * y :=
                  (Subgroup.mem_centralizer_iff.mp hyC x (Set.mem_singleton x)).symm
                rw [commutatorElement_eq_one_iff_mul_comm.mpr hyx]
                exact one_mem _
            exact hleS hw
          exact hx r hr1 hr3 hx_mem
        intro y hy
        refine ih (by omega) (by omega) ⟨hy.1, ?_⟩
        rw [← hr_succ]
        exact hle_succ hy
    have hk_eq : k = m - 2 - (m - 2 - k) := by omega
    rw [hk_eq]
    exact hd (m - 2 - k) (by omega) (by omega)
  have hC_inf_comm : C ⊓ commutator G = Subgroup.center G := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    refine le_antisymm (hC_inf_lcs 1 le_rfl (by omega)) (le_inf hZ_le_C ?_)
    rw [← Subgroup.upperCentralSeries_one,
      hG.upperCentralSeries_eq_lowerCentralSeries hcard (by omega),
      show m - 1 - 1 = m - 2 by omega]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  have hC_sup_ne_top : C ⊔ commutator G ≠ ⊤ := by
    intro htop
    have hlt_comm : commutator G < Group.firstTwoStepCentralizer G :=
      lt_of_le_of_ne (Group.commutator_le_firstTwoStepCentralizer G) fun heq ↦ by
        have hidx1 := hG.index_firstTwoStepCentralizer hcard hm
        rw [← heq, hG.index_commutator] at hidx1
        have hp_gt : 1 < p := hp.one_lt
        have hsq : p ^ 2 = p * p := sq p
        nlinarith
    obtain ⟨s₁, hs₁_G1, hs₁_not⟩ := exists_mem_notMem_of_lt hlt_comm
    have hs₁_mem : s₁ ∈ commutator G ⊔ C := by
      rw [sup_comm, htop]
      exact Subgroup.mem_top s₁
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hs₁_mem
    obtain ⟨w, hw_comm, c, hcC, hwcs⟩ := Set.mem_mul.mp hs₁_mem
    have hc_G1 : c ∈ Group.firstTwoStepCentralizer G := by
      have heq : c = w⁻¹ * s₁ := eq_inv_mul_of_mul_eq hwcs
      rw [heq]
      exact mul_mem (inv_mem (Group.commutator_le_firstTwoStepCentralizer G hw_comm)) hs₁_G1
    have hc_not_comm : c ∉ commutator G := fun hc_comm ↦ hs₁_not <| by
      rw [← hwcs]
      exact mul_mem hw_comm hc_comm
    have hsup_cx : Subgroup.closure ({c, x} : Set G) ⊔ commutator G = ⊤ := by
      have hG1_eq : Group.firstTwoStepCentralizer G = commutator G ⊔ Subgroup.zpowers c := by
        refine eq_sup_zpowers_of_prime_card_aux hp (Group.commutator_le_firstTwoStepCentralizer G)
          hc_G1 hc_not_comm ?_
        rw [hG.natCard_firstTwoStepCentralizer hcard hm, hG.natCard_commutator hcard,
          ← pow_succ', show m - 2 + 1 = m - 1 by omega]
      have hG_eq : (⊤ : Subgroup G) = Group.firstTwoStepCentralizer G ⊔ Subgroup.zpowers x := by
        refine eq_sup_zpowers_of_prime_card_aux hp le_top (mem_top x) hx_not_G1 ?_
        rw [Subgroup.card_top, hcard, hG.natCard_firstTwoStepCentralizer hcard hm,
          ← pow_succ', show m - 1 + 1 = m by omega]
      have hzc : Subgroup.zpowers c ≤ Subgroup.closure ({c, x} : Set G) :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
      have hzx : Subgroup.zpowers x ≤ Subgroup.closure ({c, x} : Set G) :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
      refine eq_top_iff.mpr ?_
      conv_lhs => rw [hG_eq, hG1_eq]
      exact sup_le (sup_le le_sup_right (le_sup_of_le_left hzc)) (le_sup_of_le_left hzx)
    have hcl_top : Subgroup.closure ({c, x} : Set G) = ⊤ :=
      subgroup_eq_top_of_sup_commutator_eq_top hG hsup_cx
    have hcx_comm : c * x = x * c :=
      (Subgroup.mem_centralizer_iff.mp hcC x (Set.mem_singleton x)).symm
    have hab : IsMulCommutative G := by
      refine ⟨⟨fun g₁ g₂ ↦ ?_⟩⟩
      have hc_z : c ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
        have hg : g ∈ Subgroup.closure ({c, x} : Set G) := hcl_top.symm ▸ mem_top g
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl
          · rfl
          · exact hcx_comm.symm
        | one => simp
        | mul a b _ _ ih1 ih2 => rw [mul_assoc a b c, ih2, ← mul_assoc a c b, ih1, mul_assoc c a b]
        | inv u _ ih =>
          calc u⁻¹ * c = u⁻¹ * (c * u) * u⁻¹ := by group
            _ = u⁻¹ * (u * c) * u⁻¹ := by rw [← ih]
            _ = c * u⁻¹ := by group
      have hx_z : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
        have hg : g ∈ Subgroup.closure ({c, x} : Set G) := hcl_top.symm ▸ mem_top g
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl
          · exact hcx_comm
          · rfl
        | one => simp
        | mul a b _ _ ih1 ih2 => rw [mul_assoc a b x, ih2, ← mul_assoc a x b, ih1, mul_assoc x a b]
        | inv u _ ih =>
          calc u⁻¹ * x = u⁻¹ * (x * u) * u⁻¹ := by group
            _ = u⁻¹ * (u * x) * u⁻¹ := by rw [← ih]
            _ = x * u⁻¹ := by group
      have htop_z : Subgroup.center G = ⊤ := eq_top_iff.mpr fun g _ ↦
        (Subgroup.closure_le (K := Subgroup.center G)).mpr
          (by rintro u (rfl | rfl) <;> assumption) (hcl_top.symm ▸ mem_top g)
      exact (Subgroup.mem_center_iff.mp (htop_z.symm ▸ mem_top g₁) g₂).symm
    exact hG.not_isMulCommutative hab
  have hquot_eq : Nat.card (↥C ⧸ (commutator G).subgroupOf C) =
      Nat.card (↥(C ⊔ commutator G) ⧸ (commutator G).subgroupOf (C ⊔ commutator G)) :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient C (commutator G)).toEquiv
  have hcard_sup_lt : Nat.card ↥(C ⊔ commutator G) < Nat.card G := by
    have hle := Subgroup.card_le_of_le (le_top : C ⊔ commutator G ≤ ⊤)
    rw [Subgroup.card_top] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hC_sup_ne_top ?_
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, heq])
  have hdvd_C : Nat.card ↥C ∣ p ^ 2 := by
    have hdvd_sup : Nat.card ↥(C ⊔ commutator G) ∣ Nat.card G :=
      Subgroup.card_subgroup_dvd_card _
    have hmul_sup := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((commutator G).subgroupOf (C ⊔ commutator G))
    have hmul_C := Subgroup.card_eq_card_quotient_mul_card_subgroup ((commutator G).subgroupOf C)
    have hcard_inf_eq : Nat.card ↥((commutator G).subgroupOf C) = p := by
      have heq : (commutator G).subgroupOf C = (C ⊓ commutator G).subgroupOf C := by
        ext ⟨u, _⟩; simp
      rw [heq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv,
        hC_inf_comm, hG.natCard_center]
    have hcard_comm_sub : Nat.card ↥((commutator G).subgroupOf (C ⊔ commutator G)) =
        Nat.card ↥(commutator G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
    have hq_lt_p2 : Nat.card (↥C ⧸ (commutator G).subgroupOf C) < p ^ 2 := by
      rw [hquot_eq]
      have hmul_G := (commutator G).card_mul_index
      rw [hG.index_commutator] at hmul_G
      rw [hcard_comm_sub] at hmul_sup
      nlinarith [Nat.card_pos (α := ↥(commutator G))]
    obtain ⟨k, hk⟩ :=
      ((hG.isPGroup.to_subgroup C).to_quotient ((commutator G).subgroupOf C)).exists_card_eq
    have hk_le : k ≤ 1 := by
      rw [hk] at hq_lt_p2
      by_contra h2
      have hge : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    rw [hk, hcard_inf_eq] at hmul_C
    rw [hmul_C, sq]
    exact mul_dvd_mul (by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl <;> simp) dvd_rfl
  exact le_antisymm (Nat.le_of_dvd (pow_pos hp.pos 2) hdvd_C) hC_ge_p2

/-- In any maximal-class $2$-group $G$ of order $2^m$ ($m \ge 4$), the fundamental subgroup
$G_1 = \mathrm{firstTwoStepCentralizer}(G)$ is cyclic of order $2^{m-1}$. -/
theorem isCyclic_firstTwoStepCentralizer_of_two (hG : IsMaximalClassPGroup 2 G) {m : ℕ}
    (hcard : Nat.card G = 2 ^ m) (hm : 4 ≤ m) :
    IsCyclic (Group.firstTwoStepCentralizer G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := hG.finite
  let G₁ := Group.firstTwoStepCentralizer G
  have hG1_p : IsPGroup 2 G₁ := hG.isPGroup.to_subgroup G₁
  have hG1_card : Nat.card ↥G₁ = 2 ^ (m - 1) := hG.natCard_firstTwoStepCentralizer hcard hm
  have hG1_nt : Nontrivial G₁ :=
    Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hG1_card]; exact Nat.one_lt_pow (by omega) (by decide))
  by_contra hnot_cyc
  have hfrat_gt : 2 < (frattini G₁).index := by
    have hnot := mt hG1_p.isCyclic_iff_index_frattini_le.mpr hnot_cyc
    omega
  obtain ⟨k, hk⟩ := (hG1_p.to_quotient (frattini G₁)).exists_card_eq
  rw [← Subgroup.index_eq_card] at hk
  have hk_ge : 2 ≤ k := by
    rw [hk] at hfrat_gt
    by_contra hk1
    have hpow : 2 ^ k ≤ 2 := by
      calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 := pow_one 2
    omega
  let F : Subgroup G := (frattini G₁).map G₁.subtype
  have hF_norm : F.Normal := normal_map_characteristic_of_normal inferInstance
  have hF_card : Nat.card ↥F = Nat.card ↥(frattini G₁) :=
    Nat.card_congr
      (Subgroup.equivMapOfInjective (frattini G₁) G₁.subtype G₁.subtype_injective).toEquiv.symm
  have hF_idx : F.index = 2 ^ (k + 1) := by
    have hmul_G := F.card_mul_index
    have hmul_G1 := (frattini G₁).card_mul_index
    rw [hG1_card, hk] at hmul_G1
    rw [hcard, hF_card] at hmul_G
    have heq2 : Nat.card ↥(frattini G₁) * (2 * 2 ^ k) = 2 ^ m := by
      calc Nat.card ↥(frattini G₁) * (2 * 2 ^ k)
          = 2 * (Nat.card ↥(frattini G₁) * 2 ^ k) := by ring
        _ = 2 * 2 ^ (m - 1) := by rw [hmul_G1]
        _ = 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [← heq2] at hmul_G
    have hposF : 0 < Nat.card ↥(frattini G₁) := Nat.card_pos
    have hfin := Nat.eq_of_mul_eq_mul_left hposF hmul_G
    rw [pow_succ']
    exact hfin
  have hk1_le : k + 1 ≤ m := by
    have hdvd : F.index ∣ Nat.card G := Subgroup.index_dvd_card F
    rw [hF_idx, hcard] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
  have hF_eq := hG.eq_lowerCentralSeries_of_normal_index_eq_pow hcard (i := k + 1)
    (by omega) hk1_le hF_idx
  have hF_le_K3 : F ≤ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    rw [hF_eq]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
  let K₃ := (⊤ : Subgroup G).lowerCentralSeries 3
  have hQ := hG.quotient_lowerCentralSeries hcard (m := 3) (by decide) (by omega)
  have hQ_card := hG.natCard_quotient_lowerCentralSeries hcard (m := 3) (by decide) (by omega)
  let q := QuotientGroup.mk' K₃
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective K₃
  have hQ_bot : (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 3 = ⊥ := by
    have : Group.IsNilpotent (G ⧸ K₃) := hQ.isNilpotent
    have hclQ := hQ.nilpotencyClass_eq_of_natCard_eq_pow hQ_card
    rw [show 3 + 1 - 1 = 3 by decide] at hclQ
    have hnil : (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries
        (Group.nilpotencyClass (G ⧸ K₃)) = ⊥ :=
      Subgroup.lowerCentralSeries_nilpotencyClass
    rwa [hclQ] at hnil
  have hlt_comm : commutator G < G₁ :=
    lt_of_le_of_ne (Group.commutator_le_firstTwoStepCentralizer G) fun heq ↦ by
      have h1 : G₁.index = 2 := hG.index_firstTwoStepCentralizer hcard hm
      rw [← heq, hG.index_commutator] at h1
      omega
  obtain ⟨s₁, hs₁_G1, hs₁_not⟩ := exists_mem_notMem_of_lt hlt_comm
  obtain ⟨s, hs_not⟩ : ∃ s : G, s ∉ G₁ := by
    by_contra! hall
    exact hG.firstTwoStepCentralizer_ne_top hcard hm (eq_top_iff.mpr fun g _ ↦ hall g)
  let hs₁ : G ⧸ K₃ := q s₁
  let hs : G ⧸ K₃ := q s
  have hs1_mem : hs₁ ∈ Group.firstTwoStepCentralizer (G ⧸ K₃) := by
    rw [← Group.map_firstTwoStepCentralizer_mk' (G := G) (N := K₃) le_rfl]
    exact Subgroup.mem_map_of_mem q hs₁_G1
  have hs_not_mem : hs ∉ Group.firstTwoStepCentralizer (G ⧸ K₃) := by
    intro hmem
    have hcomap : s ∈ (Group.firstTwoStepCentralizer (G ⧸ K₃)).comap q := hmem
    rw [Group.comap_firstTwoStepCentralizer_mk' (G := G) (N := K₃) le_rfl] at hcomap
    exact hs_not hcomap
  have hs1_not_comm : hs₁ ∉ commutator (G ⧸ K₃) := by
    intro hmem
    rw [← Subgroup.top_lowerCentralSeries_one, ← Subgroup.map_top_of_surjective q hq_surj,
      ← Subgroup.map_lowerCentralSeries, Subgroup.top_lowerCentralSeries_one,
      Subgroup.mem_map] at hmem
    obtain ⟨w, hw, hwq⟩ := hmem
    have hker : w⁻¹ * s₁ ∈ K₃ := by
      rw [← QuotientGroup.ker_mk' K₃, MonoidHom.mem_ker, map_mul, map_inv, hwq, inv_mul_cancel]
    have hK3_comm : K₃ ≤ commutator G := by
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
    exact hs₁_not (by simpa using mul_mem hw (hK3_comm hker))
  have hs1_cent : ∀ y ∈ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 1, y * hs₁ = hs₁ * y := by
    intro y hy
    have hc := Group.mem_firstTwoStepCentralizer_iff.mp hs1_mem y hy
    rw [hQ_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
    exact hc
  let u₁ : G ⧸ K₃ := ⁅hs₁, hs⁆
  have hu1_mem : u₁ ∈ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hu1_not : u₁ ∉ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 2 := by
    intro hu2
    have hcl_top : Subgroup.closure ({hs, hs₁} : Set (G ⧸ K₃)) = ⊤ :=
      hQ.closure_pair_eq_top_of_firstTwoStepCentralizer hQ_card le_rfl hs1_mem hs1_not_comm
        hs_not_mem
    have hle2 : (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 1 ≤
        (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 2 := by
      let L₂ := (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 2
      let q₂ := QuotientGroup.mk' L₂
      have hcomm_q : Commute (q₂ hs) (q₂ hs₁) := by
        rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr (by rw [← commutatorElement_inv]; exact inv_mem hu2)
      have hcl_comm : ∀ a ∈ Subgroup.closure ({hs, hs₁} : Set (G ⧸ K₃)),
          ∀ b ∈ Subgroup.closure ({hs, hs₁} : Set (G ⧸ K₃)), Commute (q₂ a) (q₂ b) := by
        intro a ha b hb
        induction ha using Subgroup.closure_induction with
        | mem x hx =>
          induction hb using Subgroup.closure_induction with
          | mem y hy =>
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact Commute.refl _
            · exact hcomm_q
            · exact hcomm_q.symm
            · exact Commute.refl _
          | one => simp
          | mul y₁ y₂ _ _ ihy1 ihy2 => rw [map_mul]; exact ihy1.mul_right ihy2
          | inv y _ ihy => rw [map_inv]; exact ihy.inv_right
        | one => simp
        | mul x₁ x₂ _ _ ihx1 ihx2 => rw [map_mul]; exact ihx1.mul_left ihx2
        | inv x _ ihx => rw [map_inv]; exact ihx.inv_left
      rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
      intro a _ b _
      have hc := hcl_comm a (hcl_top.symm ▸ mem_top a) b (hcl_top.symm ▸ mem_top b)
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change q₂ ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hc.eq
    have hle_card := Subgroup.card_le_of_le hle2
    rw [hQ.natCard_lowerCentralSeries hQ_card le_rfl (by decide),
      hQ.natCard_lowerCentralSeries hQ_card (by decide) (by decide)] at hle_card
    norm_num at hle_card
  let u₂ : G ⧸ K₃ := ⁅u₁, hs⁆
  have hu2_mem : u₂ ∈ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 2 := by
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hu1_mem (Subgroup.mem_top _)
  have hu2_ne : u₂ ≠ 1 := by
    intro h1
    have hgen := hQ.lowerCentralSeries_eq_sup_zpowers hQ_card le_rfl (by decide) hu1_mem hu1_not
    have hs_mem : hs ∈ Group.firstTwoStepCentralizer (G ⧸ K₃) := by
      rw [Group.mem_firstTwoStepCentralizer_iff]
      intro y hy
      rw [hQ_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      have hcomm_u1 : hs * u₁ = u₁ * hs :=
        (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
      have hle_cent : (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 1 ≤
          Subgroup.centralizer ({hs} : Set (G ⧸ K₃)) := by
        rw [hgen]
        refine sup_le ?_ (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]; exact hcomm_u1))
        intro a ha
        refine Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_
        rw [Set.mem_singleton_iff.mp hz]
        have hmem3 : ⁅a, hs⁆ ∈ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 3 := by
          rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top _)
        rw [hQ_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem3
        exact hmem3.symm
      exact (Subgroup.mem_centralizer_iff.mp (hle_cent hy) hs (Set.mem_singleton hs)).symm
    exact hs_not_mem hs_mem
  have hu2_cent : u₂ ∈ Subgroup.center (G ⧸ K₃) := by
    rw [← Subgroup.upperCentralSeries_one,
      hQ.upperCentralSeries_eq_lowerCentralSeries hQ_card (by decide)]
    exact hu2_mem
  have hu2_sq : u₂ ^ 2 = 1 := by
    have hord : orderOf (⟨u₂, hu2_cent⟩ : Subgroup.center (G ⧸ K₃)) ∣ 2 :=
      hQ.natCard_center ▸ orderOf_dvd_natCard (⟨u₂, hu2_cent⟩ : Subgroup.center (G ⧸ K₃))
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hord)
  have hu2_inv : u₂⁻¹ = u₂ := inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using hu2_sq)
  have hs_sq_comm : hs ^ 2 ∈ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one, ← hQ.frattini_eq_commutator]
    have hpow : hs ^ (2 ^ 1) ∈ (⊤ : Subgroup (G ⧸ K₃)).agemo 2 1 :=
      Subgroup.pow_mem_agemo (Subgroup.mem_top hs)
    rw [pow_one] at hpow
    exact hQ.isPGroup.top_agemo_one_le_frattini hpow
  have hconj1 : hs₁ * hs * hs₁⁻¹ = u₁ * hs := by
    simp [u₁, commutatorElement_def, mul_assoc]
  have hconj2 : hs * u₁ * hs⁻¹ = u₂ * u₁ := by
    have hinv : u₂⁻¹ = hs * u₁ * hs⁻¹ * u₁⁻¹ := by
      simp [u₂, commutatorElement_def, mul_assoc]
    rw [hu2_inv] at hinv
    calc hs * u₁ * hs⁻¹ = (hs * u₁ * hs⁻¹ * u₁⁻¹) * u₁ := by group
      _ = u₂ * u₁ := by rw [← hinv]
  have hcomm_u1_s1 : u₁ * hs₁ = hs₁ * u₁ := hs1_cent u₁ hu1_mem
  have hcomm_s2_s1 : hs ^ 2 * hs₁ = hs₁ * hs ^ 2 := hs1_cent (hs ^ 2) hs_sq_comm
  have hu1_sq_eq : u₁ ^ 2 = u₂ := by
    have hconj_s2 : hs₁ * hs ^ 2 * hs₁⁻¹ = (hs₁ * hs * hs₁⁻¹) ^ 2 := by
      rw [sq, sq]; group
    have hcalc : hs ^ 2 = u₂ * u₁ ^ 2 * hs ^ 2 := by
      calc hs ^ 2 = hs₁ * hs ^ 2 * hs₁⁻¹ := by
              rw [← hcomm_s2_s1, mul_inv_cancel_right]
        _ = (u₁ * hs) ^ 2 := by rw [hconj_s2, hconj1]
        _ = u₁ * (hs * u₁ * hs⁻¹) * hs ^ 2 := by rw [sq, sq]; group
        _ = u₁ * (u₂ * u₁) * hs ^ 2 := by rw [hconj2]
        _ = (u₁ * u₂) * u₁ * hs ^ 2 := by group
        _ = (u₂ * u₁) * u₁ * hs ^ 2 := by rw [Subgroup.mem_center_iff.mp hu2_cent u₁]
        _ = u₂ * (u₁ * u₁) * hs ^ 2 := by group
        _ = u₂ * u₁ ^ 2 * hs ^ 2 := by rw [← sq]
    have h1 : 1 = u₂ * u₁ ^ 2 := mul_right_cancel (b := hs ^ 2) (by simpa using hcalc)
    have hmul : u₂ * (u₁ ^ 2) = 1 := h1.symm
    calc u₁ ^ 2 = u₂⁻¹ * 1 := eq_inv_mul_iff_mul_eq.mpr hmul
      _ = u₂ := by rw [hu2_inv, mul_one]
  have hs1_sq_not_cent : hs₁ ^ 2 ∉ Subgroup.center (G ⧸ K₃) := by
    intro hc
    have hcomm_s12_s : hs₁ ^ 2 * hs = hs * hs₁ ^ 2 := (Subgroup.mem_center_iff.mp hc hs).symm
    have hcalc : hs₁ ^ 2 * hs * hs₁⁻¹ ^ 2 = u₂ * hs := by
      calc hs₁ ^ 2 * hs * hs₁⁻¹ ^ 2
          = hs₁ * (hs₁ * hs * hs₁⁻¹) * hs₁⁻¹ := by rw [sq, sq]; group
        _ = hs₁ * (u₁ * hs) * hs₁⁻¹ := by rw [hconj1]
        _ = u₁ * (hs₁ * hs * hs₁⁻¹) := by rw [← mul_assoc, ← hcomm_u1_s1]; group
        _ = u₁ * (u₁ * hs) := by rw [hconj1]
        _ = u₁ ^ 2 * hs := by rw [sq, mul_assoc]
        _ = u₂ * hs := by rw [hu1_sq_eq]
    have hleft : hs₁ ^ 2 * hs * hs₁⁻¹ ^ 2 = hs := by
      calc hs₁ ^ 2 * hs * hs₁⁻¹ ^ 2 = (hs * hs₁ ^ 2) * hs₁⁻¹ ^ 2 := by rw [hcomm_s12_s]
        _ = hs := by group
    have h1 : 1 = u₂ := mul_right_cancel (by rw [one_mul, ← hcalc, hleft])
    exact hu2_ne h1.symm
  have hs1_sq_F : s₁ ^ 2 ∈ F := by
    have hpow : (⟨s₁, hs₁_G1⟩ : ↥G₁) ^ (2 ^ 1) ∈ (⊤ : Subgroup ↥G₁).agemo 2 1 :=
      Subgroup.pow_mem_agemo (Subgroup.mem_top _)
    rw [pow_one] at hpow
    have hsq_frat : (⟨s₁, hs₁_G1⟩ : ↥G₁) ^ 2 ∈ frattini G₁ :=
      hG1_p.top_agemo_one_le_frattini hpow
    exact Subgroup.mem_map.mpr ⟨_, hsq_frat, by simp⟩
  have hs1_sq_K2 : s₁ ^ 2 ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := hF_le_K3 hs1_sq_F
  have hq_K2 : hs₁ ^ 2 ∈ (⊤ : Subgroup (G ⧸ K₃)).lowerCentralSeries 2 := by
    rw [← Subgroup.map_top_of_surjective q hq_surj, ← Subgroup.map_lowerCentralSeries]
    exact Subgroup.mem_map.mpr ⟨s₁ ^ 2, hs1_sq_K2, map_pow q s₁ 2⟩
  rw [← show 4 - 1 - 1 = 2 by decide,
    ← hQ.upperCentralSeries_eq_lowerCentralSeries hQ_card (by decide),
    Subgroup.upperCentralSeries_one] at hq_K2
  exact hs1_sq_not_cent hq_K2

/-- In any maximal-class $2$-group $G$ of order $2^m$ ($m \ge 4$), the fundamental subgroup
$G_1 = \mathrm{firstTwoStepCentralizer}(G)$ is abelian. -/
theorem isMulCommutative_firstTwoStepCentralizer_of_two (hG : IsMaximalClassPGroup 2 G) {m : ℕ}
    (hcard : Nat.card G = 2 ^ m) (hm : 4 ≤ m) :
    IsMulCommutative ↥(Group.firstTwoStepCentralizer G) := by
  have : IsCyclic ↥(Group.firstTwoStepCentralizer G) :=
    hG.isCyclic_firstTwoStepCentralizer_of_two hcard hm
  exact ⟨⟨(IsCyclic.commGroup (α := ↥(Group.firstTwoStepCentralizer G))).mul_comm⟩⟩

/-- In any maximal-class $2$-group $G$ of order $2^m$ ($m \ge 4$), every two-step centralizer
`Group.twoStepCentralizer G k` ($1 \le k \le m - 3$) coincides with
`Group.firstTwoStepCentralizer G`. -/
theorem twoStepCentralizer_eq_firstTwoStepCentralizer_of_two (hG : IsMaximalClassPGroup 2 G)
    {m : ℕ} (hcard : Nat.card G = 2 ^ m) (hm : 4 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 3) :
    Group.twoStepCentralizer G k = Group.firstTwoStepCentralizer G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := hG.finite
  have hcomm := hG.isMulCommutative_firstTwoStepCentralizer_of_two hcard hm
  have hle : Group.firstTwoStepCentralizer G ≤ Group.twoStepCentralizer G k := by
    rw [Group.le_twoStepCentralizer_iff_commutator_le, Subgroup.commutator_le]
    intro a ha x hx
    have hxG1 : x ∈ Group.firstTwoStepCentralizer G :=
      Group.commutator_le_firstTwoStepCentralizer G <| by
        rw [← Subgroup.top_lowerCentralSeries_one]
        exact (⊤ : Subgroup G).lowerCentralSeries_antitone hk1 hx
    have hax : a * x = x * a := by
      simpa only [Subgroup.coe_mul] using
        congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : ↥(Group.firstTwoStepCentralizer G)) ⟨x, hxG1⟩)
    rw [commutatorElement_eq_one_iff_mul_comm.mpr hax]
    exact one_mem _
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hG.natCard_twoStepCentralizer hcard hm hk1 hkm, hG.natCard_firstTwoStepCentralizer hcard hm]

/-- In any maximal-class $2$-group $G$ of order $2^m$ ($m \ge 4$), any element
$x \notin \mathrm{firstTwoStepCentralizer}(G)$ has centralizer $C_G(x)$ of exact order $4$. -/
theorem natCard_centralizer_eq_prime_sq_of_notMem_firstTwoStepCentralizer_of_two
    (hG : IsMaximalClassPGroup 2 G) {m : ℕ} (hcard : Nat.card G = 2 ^ m) (hm : 4 ≤ m)
    {x : G} (hx : x ∉ Group.firstTwoStepCentralizer G) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = 2 ^ 2 := by
  refine hG.natCard_centralizer_eq_prime_sq_of_notMem_twoStepCentralizer hcard hm fun k hk1 hkm ↦ ?_
  rwa [hG.twoStepCentralizer_eq_firstTwoStepCentralizer_of_two hcard hm hk1 hkm]

end IsMaximalClassPGroup

namespace IsPGroup

private lemma not_prime_sq_dvd_mulAut_card_of_prime_sq {p : ℕ} [Fact p.Prime] {A : Type*}
    [Group A] (hcard : Nat.card A = p ^ 2) : ¬ p ^ 2 ∣ Nat.card (MulAut A) := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p A := IsPGroup.of_card hcard
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  have : IsMulCommutative A := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  have hdvd := hP.natCard_mulAut_dvd
  have hrank_le : Group.rank A ≤ 2 := by
    have hpow : p ^ Group.rank A ≤ p ^ 2 := by
      calc p ^ Group.rank A = (frattini A).index := hP.index_frattini_eq_pow_rank.symm
        _ ≤ Nat.card A := Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card (frattini A))
        _ = p ^ 2 := hcard
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow
  have hrank_pos : 0 < Group.rank A := by
    have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hcard]; exact Nat.one_lt_pow (by decide) hp.one_lt)
    exact Group.rank_pos A
  interval_cases hr : Group.rank A
  · have hfrat_card : Nat.card (frattini A) = p := by
      have hmul := (frattini A).card_mul_index
      rw [hP.index_frattini_eq_pow_rank, hr, pow_one, hcard, show p ^ 2 = p * p by ring] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
    rw [hfrat_card, pow_one, Matrix.card_GL_field,
      show (∏ i : Fin 1, (Fintype.card (ZMod p) ^ 1 - Fintype.card (ZMod p) ^ (i : ℕ))) =
        p - 1 by simp] at hdvd
    intro h2
    have hdvd' : p ^ 2 ∣ p * (p - 1) := dvd_trans h2 hdvd
    rw [sq] at hdvd'
    have hp_dvd : p ∣ p - 1 := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd'
    have hp_le : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_dvd
    have hp_gt : 1 < p := hp.one_lt
    omega
  · have hfrat_card : Nat.card (frattini A) = 1 := by
      have hmul := (frattini A).card_mul_index
      rw [hP.index_frattini_eq_pow_rank, hr, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (hmul.trans (one_mul _).symm)
    rw [hfrat_card, one_pow, one_mul, Matrix.card_GL_field,
      show (∏ i : Fin 2, (Fintype.card (ZMod p) ^ 2 - Fintype.card (ZMod p) ^ (i : ℕ))) =
        (p ^ 2 - 1) * (p ^ 2 - p) by simp [Fin.prod_univ_two]] at hdvd
    intro h2
    have hdvd' : p ^ 2 ∣ (p ^ 2 - 1) * (p ^ 2 - p) := dvd_trans h2 hdvd
    have hcop : Nat.Coprime (p ^ 2) (p ^ 2 - 1) :=
      (Nat.coprime_self_sub_right (Nat.one_le_pow 2 p hp.pos)).mpr (Nat.coprime_one_right _)
    have hp2_dvd : p ^ 2 ∣ p ^ 2 - p := hcop.dvd_of_dvd_mul_left hdvd'
    have hsub : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
    rw [hsub, sq] at hp2_dvd
    have hp_dvd : p ∣ p - 1 := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2_dvd
    have hp_le : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_dvd
    have hp_gt : 1 < p := hp.one_lt
    omega

private lemma isMaximalClassPGroup_of_centralizer_eq_self_aux :
    ∀ (N : ℕ) {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G],
      Nat.card G = N → IsPGroup p G → ¬ IsMulCommutative G →
        ∀ A : Subgroup G, A < ⊤ → Nat.card ↥A = p ^ 2 →
          Subgroup.centralizer (A : Set G) = A → IsMaximalClassPGroup p G := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p _ G _ _ rfl hG hnonab A hA_lt hA_card hCA
    have hp : p.Prime := Fact.out
    have : Group.IsNilpotent G := hG.isNilpotent
    have hA_le_norm : A ≤ Subgroup.normalizer (A : Set G) := Subgroup.le_normalizer
    have hA_lt_norm : A < Subgroup.normalizer (A : Set G) :=
      Group.normalizerCondition_of_isNilpotent A hA_lt
    have hC_le_norm : Subgroup.centralizer (A : Set G) ≤ Subgroup.normalizer (A : Set G) :=
      hCA.symm ▸ hA_le_norm
    let N_A := Subgroup.normalizer (A : Set G)
    let _ : (A.subgroupOf N_A).Normal := Subgroup.normal_in_normalizer
    let φ : N_A →* MulAut A :=
      (MulAut.congr (Subgroup.subgroupOfEquivOfLe hA_le_norm)).toMonoidHom.comp
        (MulAut.conjNormal (G := N_A) (H := A.subgroupOf N_A))
    have hker : φ.ker = A.subgroupOf N_A := by
      ext ⟨g, hg⟩
      simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        map_eq_one_iff _ (MulEquiv.injective _), MulEquiv.ext_iff, Subgroup.mem_subgroupOf]
      constructor
      · intro h
        have hgC : g ∈ Subgroup.centralizer (A : Set G) :=
          Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
            have h1 := congrArg (fun u : ↥(A.subgroupOf N_A) ↦ ((u : N_A) : G))
              (h ⟨⟨a, hA_le_norm ha⟩, ha⟩)
            simp only [MulAut.conjNormal_apply, MulAut.one_apply, Subgroup.coe_mul,
              InvMemClass.coe_inv] at h1
            exact eq_mul_inv_iff_mul_eq.mp h1.symm
        exact hCA ▸ hgC
      · intro hgA ⟨⟨a, _⟩, ha⟩
        ext
        simp only [MulAut.conjNormal_apply, MulAut.one_apply, Subgroup.coe_mul,
          InvMemClass.coe_inv]
        rw [← hCA] at hgA
        have hc : a * g = g * a := Subgroup.mem_centralizer_iff.mp hgA a ha
        exact mul_inv_eq_iff_eq_mul.mpr hc.symm
    have hdvd_aut : Nat.card (N_A ⧸ A.subgroupOf N_A) ∣ Nat.card (MulAut A) := by
      let e := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange φ)
      rw [Nat.card_congr e.toEquiv]
      exact Subgroup.card_subgroup_dvd_card φ.range
    have hquot_p : IsPGroup p (N_A ⧸ A.subgroupOf N_A) :=
      (hG.to_subgroup N_A).to_quotient _
    obtain ⟨r, hr⟩ := hquot_p.exists_card_eq
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_zero : r = 0 := by omega
      rw [hr_zero, pow_zero] at hr
      have : Subsingleton (N_A ⧸ A.subgroupOf N_A) :=
        Finite.card_le_one_iff_subsingleton.mp hr.le
      refine hA_lt_norm.not_ge fun x hx ↦ ?_
      have h1 : (⟨x, hx⟩ : N_A) ∈ A.subgroupOf N_A := by
        rw [← QuotientGroup.eq_one_iff]
        exact Subsingleton.elim _ 1
      exact h1
    have hr_lt2 : r < 2 := by
      by_contra hr2
      have hdvd_p2 : p ^ 2 ∣ Nat.card (MulAut A) :=
        dvd_trans (Nat.pow_dvd_pow p (by omega : 2 ≤ r)) (hr ▸ hdvd_aut)
      exact not_prime_sq_dvd_mulAut_card_of_prime_sq hA_card hdvd_p2
    have hr1 : r = 1 := by omega
    rw [hr1, pow_one] at hr
    have hNA_card : Nat.card ↥N_A = p ^ 3 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf N_A)
      rw [hr, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA_le_norm).toEquiv, hA_card] at hmul
      linarith
    have hNA_nonab : ¬ IsMulCommutative ↥N_A := by
      intro hcomm
      refine hA_lt_norm.not_ge fun x hx ↦ ?_
      rw [← hCA, Subgroup.mem_centralizer_iff]
      intro a ha
      have h := congrArg Subtype.val
        (mul_comm' (⟨a, hA_le_norm ha⟩ : ↥N_A) ⟨x, hx⟩)
      exact h
    by_cases hNA_top : N_A = ⊤
    · have hG_card : Nat.card G = p ^ 3 := by
        rw [← Subgroup.card_top (G := G), ← hNA_top, hNA_card]
      exact (isMaximalClassPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hG_card).mpr
        hnonab
    · have hNA_lt : N_A < ⊤ := lt_top_iff_ne_top.mpr hNA_top
      have hZ_le_A : Subgroup.center G ≤ A := by
        rw [← hCA]
        exact fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun a _ ↦
          Subgroup.mem_center_iff.mp hz a
      have hZ_ne_A : Subgroup.center G ≠ A := fun heq ↦ by
        have htop : Subgroup.centralizer (A : Set G) = ⊤ := eq_top_iff.mpr fun g _ ↦
          Subgroup.mem_centralizer_iff.mpr fun a ha ↦
            (Subgroup.mem_center_iff.mp (heq ▸ ha) g).symm
        rw [htop] at hCA
        exact hA_lt.ne hCA.symm
      have hZ_lt_A : Subgroup.center G < A := lt_of_le_of_ne hZ_le_A hZ_ne_A
      have hnt : Nontrivial G :=
        (Finite.one_lt_card_iff_nontrivial (α := G)).mp (lt_of_lt_of_le
          (by rw [hA_card]; exact Nat.one_lt_pow (by decide) hp.one_lt)
          ((Subgroup.card_le_of_le hA_lt.le).trans_eq Subgroup.card_top))
      have hZ_nt : Nontrivial (Subgroup.center G) := hG.center_nontrivial
      obtain ⟨c, hc⟩ := (hG.to_subgroup (Subgroup.center G)).exists_card_eq
      have hc_gt0 : 0 < c := by
        by_contra hc0
        have hc_eq : c = 0 := by omega
        rw [hc_eq, pow_zero] at hc
        exact absurd hc (Finite.one_lt_card_iff_nontrivial.mpr hZ_nt).ne'
      have hc_lt2 : c < 2 := by
        by_contra hc2
        have hcard_ge := Subgroup.card_le_of_le hZ_lt_A.le
        rw [hc, hA_card] at hcard_ge
        have hlt_pow := Nat.pow_lt_pow_right hp.one_lt (by omega : 2 ≤ c)
        have : p ^ 2 = p ^ c := le_antisymm
          (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ c)) hcard_ge
        have hc_eq2 : c = 2 := (Nat.pow_right_injective hp.two_le this).symm
        rw [hc_eq2] at hc
        exact hZ_lt_A.ne (Subgroup.eq_of_le_of_card_ge hZ_lt_A.le (by rw [hc, hA_card]))
      have hZ_card : Nat.card ↥(Subgroup.center G) = p := by
        have hc1 : c = 1 := by omega
        simpa [hc1] using hc
      let q := QuotientGroup.mk' (Subgroup.center G)
      let B : Subgroup (G ⧸ Subgroup.center G) := N_A.map q
      have hZ_le_NA : Subgroup.center G ≤ N_A := hZ_le_A.trans hA_le_norm
      have hB_card : Nat.card ↥B = p ^ 2 := by
        have hker_B : (q.comp N_A.subtype).ker = (Subgroup.center G).subgroupOf N_A := by
          ext ⟨x, _⟩
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
            Subgroup.mem_subgroupOf]
          exact QuotientGroup.eq_one_iff _
        have hrange_B : (q.comp N_A.subtype).range = B := by
          ext y; simp [B, q]
        have hquo := Nat.card_congr
          (QuotientGroup.quotientKerEquivRange (q.comp N_A.subtype)).toEquiv
        rw [hrange_B, hker_B] at hquo
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
          ((Subgroup.center G).subgroupOf N_A)
        rw [hquo, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_NA).toEquiv,
          hZ_card, hNA_card, show p ^ 3 = p ^ 2 * p by ring] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.pos hmul.symm
      have hB_lt : B < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun htop ↦ hNA_top ?_
        have hcomap := congrArg (Subgroup.comap q) htop
        change (N_A.map q).comap q = (⊤ : Subgroup (G ⧸ Subgroup.center G)).comap q at hcomap
        rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hZ_le_NA, Subgroup.comap_top] at hcomap
        exact hcomap
      have hQ_nonab : ¬ IsMulCommutative (G ⧸ Subgroup.center G) := by
        intro hQcomm
        have hA_norm : A.Normal := by
          have hA_map_norm : (A.map q).Normal :=
            ⟨fun n hn g ↦ by
              have hc := hQcomm.is_comm.comm g n
              rwa [hc, mul_inv_cancel_right]⟩
          have hcomap : (A.map q).comap q = A := by
            rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hZ_le_A]
          rw [← hcomap]
          exact inferInstance
        exact hNA_top (Subgroup.normalizer_eq_top_iff.mpr hA_norm)
      have hCB : Subgroup.centralizer (B : Set (G ⧸ Subgroup.center G)) = B := by
        refine le_antisymm (fun y hy ↦ ?_)
          (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_)
        · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
          refine Subgroup.mem_map_of_mem q ?_
          rw [Subgroup.mem_normalizer_iff]
          intro a
          constructor
          · intro ha
            have hza : q a ∈ B := Subgroup.mem_map_of_mem q (hA_le_norm ha)
            have hcomm := Subgroup.mem_centralizer_iff.mp hy (q a) hza
            have hker : ⁅x, a⁆ ∈ Subgroup.center G := by
              rw [← QuotientGroup.eq_one_iff]
              change q ⁅x, a⁆ = 1
              rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
              exact hcomm.symm
            have hconj : x * a * x⁻¹ = ⁅x, a⁆ * a := by simp [commutatorElement_def, mul_assoc]
            rw [hconj]
            exact mul_mem (hZ_le_A hker) ha
          · intro hxax
            have hza : q (x * a * x⁻¹) ∈ B := Subgroup.mem_map_of_mem q (hA_le_norm hxax)
            have hcomm := Subgroup.mem_centralizer_iff.mp hy (q (x * a * x⁻¹)) hza
            have hker : ⁅x⁻¹, x * a * x⁻¹⁆ ∈ Subgroup.center G := by
              rw [← QuotientGroup.eq_one_iff]
              change q ⁅x⁻¹, x * a * x⁻¹⁆ = 1
              rw [map_commutatorElement, map_inv, commutatorElement_eq_one_iff_mul_comm]
              exact (Commute.inv_left_iff.mpr hcomm.symm).eq
            have hconj : a = ⁅x⁻¹, x * a * x⁻¹⁆ * (x * a * x⁻¹) := by
              simp [commutatorElement_def, mul_assoc]
            rw [hconj]
            exact mul_mem (hZ_le_A hker) hxax
        · have hB_ab : IsMulCommutative ↥B :=
            IsPGroup.isMulCommutative_of_card_eq_prime_sq hB_card
          simpa only [Subgroup.coe_mul] using
            congrArg Subtype.val (mul_comm' (⟨z, hz⟩ : ↥B) ⟨b, hb⟩)
      have hQ_card_lt : Nat.card (G ⧸ Subgroup.center G) < Nat.card G := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
        rw [hZ_card] at hmul
        have hpos : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
        nlinarith [hp.one_lt]
      have hQ_max : IsMaximalClassPGroup p (G ⧸ Subgroup.center G) :=
        ih (Nat.card (G ⧸ Subgroup.center G)) hQ_card_lt rfl (hG.to_quotient _) hQ_nonab B hB_lt
          hB_card hCB
      obtain ⟨k, hk3, hQk_card, hQk_cl⟩ := isMaximalClassPGroup_iff.mp hQ_max
      have hG_card : Nat.card G = p ^ (k + 1) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
        rw [hQk_card, hZ_card, ← pow_succ] at hmul
        exact hmul
      refine isMaximalClassPGroup_iff.mpr ⟨k + 1, by omega, hG_card, ?_⟩
      rw [Group.nilpotencyClass_eq_quotient_center_add_one, hQk_cl]
      omega

/-- **Suzuki's criterion**: if a finite nonabelian $p$-group $G$ ($p$ prime) has a proper subgroup
$A < G$ of order $p^2$ with $C_G(A) = A$, then $G$ is of maximal class. -/
theorem isMaximalClassPGroup_of_centralizer_eq_self {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) (hnonab : ¬ IsMulCommutative G) {A : Subgroup G}
    (hA_lt : A < ⊤) (hA_card : Nat.card ↥A = p ^ 2)
    (hCA : Subgroup.centralizer (A : Set G) = A) :
    IsMaximalClassPGroup p G :=
  isMaximalClassPGroup_of_centralizer_eq_self_aux (Nat.card G) rfl hG hnonab A hA_lt hA_card hCA

/-- **Centralizer order-$p^2$ criterion**: if a finite $p$-group $G$ of order $\ge p^3$ ($p$ prime)
contains an element $x \in G$ whose centralizer $C_G(x)$ has order $p^2$, then $G$ is of maximal
class. -/
theorem isMaximalClassPGroup_of_natCard_centralizer_eq_prime_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (hcard_ge : p ^ 3 ≤ Nat.card G)
    {x : G} (hx : Nat.card ↥(Subgroup.centralizer ({x} : Set G)) = p ^ 2) :
    IsMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  let A := Subgroup.centralizer ({x} : Set G)
  have hlt_card : Nat.card ↥A < Nat.card G := by
    have hlt_pow : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
    rw [hx]
    omega
  have hA_lt : A < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, Subgroup.card_top] at hlt_card
    omega
  have hnonab : ¬ IsMulCommutative G := fun hcomm ↦ by
    have htop : A = ⊤ := eq_top_iff.mpr fun g _ ↦
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact mul_comm' x g
    exact hA_lt.ne htop
  have hA_ab : IsMulCommutative ↥A := IsPGroup.isMulCommutative_of_card_eq_prime_sq hx
  have hxA : x ∈ A := Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
  have hCA : Subgroup.centralizer (A : Set G) = A := by
    refine le_antisymm ?_ (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun b hb ↦ ?_)
    · exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hxA)
    · simpa only [Subgroup.coe_mul] using
        congrArg Subtype.val (mul_comm' (⟨b, hb⟩ : ↥A) ⟨a, ha⟩)
  exact hG.isMaximalClassPGroup_of_centralizer_eq_self hnonab hA_lt hx hCA

end IsPGroup

end UnmarkedFoundations

/-! ### 2. Unmarked Base-Case Theorems (Standard Lean Axioms) -/

section UnmarkedBaseCases

/-- Base case (under standard Lean axioms) for Berkovich Theorem 12.9 at $|G| = p^{p+1}$:
$G$ is a $p$-group, the trivial subgroup $\bot$ is the unique normal subgroup of index $p^{p+1}$,
and if $G / \bot$ is of maximal class then $G$ is of maximal class. -/
theorem IsPGroup.isMaximalClassPGroup_of_natCard_eq_pow_prime_succ {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ (p + 1)) :
    IsPGroup p G ∧
      (⊥ : Subgroup G).index = p ^ (p + 1) ∧
      (∀ N : Subgroup G, N.Normal → N.index = p ^ (p + 1) → N = ⊥) ∧
      (IsMaximalClassPGroup p (G ⧸ (⊥ : Subgroup G)) → IsMaximalClassPGroup p G) := by
  have hp : p.Prime := Fact.out
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero (p + 1) hp.ne_zero)
  refine ⟨IsPGroup.of_card hcard, by rw [Subgroup.index_bot, hcard], fun N _ hN ↦ ?_,
    fun hquot ↦ hquot.of_mulEquiv (QuotientGroup.quotientBot (G := G))⟩
  refine Subgroup.eq_bot_of_card_eq N ?_
  have hmul := N.card_mul_index
  rw [hN, hcard] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (p + 1)) (hmul.trans (one_mul _).symm)

/-- Unconditional $m = 4$ base case (under standard Lean axioms): on `U := UnipotentShiftFiveThree`
(order $5^4$), $U$ is of maximal class, $\gamma_3(U) = \bot$, and the ordinary centralizer
$C_U(\gamma_1(U))$ coincides with `Group.firstTwoStepCentralizer U`. -/
theorem Group.blackburn_9_6_a_base_order_prime_pow_four :
    let U := Group.UnipotentShiftFiveThree
    IsMaximalClassPGroup 5 U ∧
      Nat.card U = 5 ^ 4 ∧
      (⊤ : Subgroup U).lowerCentralSeries 3 = ⊥ ∧
      Subgroup.centralizer (((⊤ : Subgroup U).lowerCentralSeries 1) : Set U) =
        Group.firstTwoStepCentralizer U := by
  intro U
  have hmax : IsMaximalClassPGroup 5 U := Group.isMaximalClassPGroup_five_unipotentShiftFiveThree
  have : Group.IsNilpotent U := hmax.isNilpotent
  have hcl : Group.nilpotencyClass U = 3 := Group.nilpotencyClass_unipotentShiftFiveThree
  have hlcs3 : (⊤ : Subgroup U).lowerCentralSeries 3 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
  refine ⟨hmax, Group.natCard_unipotentShiftFiveThree, hlcs3, ?_⟩
  rw [Group.firstTwoStepCentralizer_def]
  ext x
  rw [Subgroup.mem_centralizer_iff, Group.mem_twoStepCentralizer_iff, hlcs3]
  refine ⟨fun hx y hy ↦ Subgroup.mem_bot.mpr ?_, fun hx y hy ↦ ?_⟩
  · have hyx := hx y hy
    rw [commutatorElement_def]
    calc y * x * y⁻¹ * x⁻¹ = (x * y) * y⁻¹ * x⁻¹ := by rw [hyx]
      _ = 1 := by group
  · have h1 := Subgroup.mem_bot.mp (hx y hy)
    rw [commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1

end UnmarkedBaseCases

end
