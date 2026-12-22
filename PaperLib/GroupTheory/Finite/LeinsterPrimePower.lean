module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

/-!
# Prime-Power Non-Existence, Odd Dicyclic Groups, and Order-$p^3 q$ Leinster Classification

Non-existence and classification results for finite Leinster groups of prime-power and
two-prime-power order, proved
using standard Lean axioms:

1. No finite $p$-group (`Group.not_isLeinster_of_isPGroup`,
   `Group.not_isLeinster_of_card_eq_prime_pow`) or group of order $p^2 q^2$
   (`Group.not_isLeinster_of_card_eq_prime_sq_mul_prime_sq`) is Leinster.
2. For odd prime $q$, `QuaternionGroup q` satisfies $\tau(Q_q) = 5$ and $\sigma(Q_q) = 3 + 7q$
   (`QuaternionGroup.normalSubgroupCount_of_prime_odd`,
   `QuaternionGroup.normalSubgroupOrderSum_of_prime_odd`).
3. Every Leinster group of order $p^3 q$ is isomorphic to `Group.leinsterFiftySix`
   ($C_7 \rtimes C_8$; `Group.isLeinster_leinsterFiftySix`,
   `Group.isMulEquiv_leinsterFiftySix_of_isLeinster_of_card_eq_prime_cube_mul_prime`).

## References

* Sekhar Jyoti Baishya, *On Leinster groups of order pqrs*, arXiv:1911.04829 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Subgroup
open scoped commutatorElement Pointwise

/-! ### 1. No Finite $p$-Group is Leinster -/

namespace Group

section PGroupNonExistence

private lemma sum_range_pow_mul_pred_add_one (p k : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih, pow_succ]
    zify [hp]; ring

/-- No $p$-group (for $p$ prime) is a Leinster group. -/
theorem not_isLeinster_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G) : ¬ Group.IsLeinster G := by
  intro hL; have : Finite G := hL.finite; have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hcard⟩ := hP.exists_card_eq
  have hcyc : IsCyclic G := hP.isCyclic_of_isCyclic_quotient_commutator
    (isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le)
  have : IsMulCommutative G := hcyc.isMulCommutative
  have hperf : Nat.Perfect (p ^ k) :=
    hcard ▸ (isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).2
  have hsum : ∑ i ∈ Finset.range (k + 1), p ^ i = 2 * p ^ k := by
    simpa [Nat.sum_divisors_prime_pow hp] using
      (Nat.perfect_iff_sum_divisors_eq_two_mul (pow_pos hp.pos k)).mp hperf
  have hid := sum_range_pow_mul_pred_add_one p k hp.one_lt.le
  rw [hsum] at hid
  rcases hp.eq_two_or_odd with rfl | _
  · rw [show (2 - 1 : ℕ) = 1 by decide, mul_one, ← pow_succ'] at hid; omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpow_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have h2p := Nat.mul_le_mul_right (p ^ k) (by omega : p + 1 ≤ 2 * (p - 1))
    rw [add_mul, one_mul, mul_assoc] at h2p; rw [pow_succ', mul_right_comm] at hid; linarith

/-- No finite group of prime-power order $p^k$ ($p$ prime) is a Leinster group. -/
theorem not_isLeinster_of_card_eq_prime_pow {G : Type*} [Group G] {p k : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ k) : ¬ Group.IsLeinster G :=
  not_isLeinster_of_isPGroup hp (IsPGroup.of_card hcard)

end PGroupNonExistence

/-! ### 2. No Group of Order $p^2 q^2$ is Leinster -/

section Helpers

@[instance_reducible] private noncomputable def fintypeNormalSublattice
    (G : Type*) [Group G] [Finite G] : Fintype (Subgroup.normalSublattice G) :=
  let _ := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let _ := Subtype.finite (p := fun H : Subgroup G ↦ H ∈ Subgroup.normalSublattice G)
  Fintype.ofFinite _

private lemma card_sup_mul_card_inf {G : Type*} [Group G] [Finite G]
    (M N : Subgroup G) [N.Normal] :
    Nat.card ↥(M ⊔ N) * Nat.card ↥(M ⊓ N) = Nat.card M * Nat.card N :=
  ((Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff M N).mpr
    (Subgroup.mul_normal M N).symm).symm

private lemma card_subgroupOf_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

private lemma card_sylow_of_mul_pow {G : Type*} [Group G] [Finite G] {p q k m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p ^ k * q ^ m) (P : Sylow p G) : Nat.card P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero)
    (pow_ne_zero m hq.ne_zero), add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)), add_zero]

private lemma card_quotient_of_mul_eq {G : Type*} [Group G] {N : Subgroup G} {a b : ℕ}
    (hb : b ≠ 0) (hG : Nat.card G = a * b) (hN : Nat.card N = b) :
    Nat.card (G ⧸ N) = a := mul_right_cancel₀ hb (by
  have hm := N.card_eq_card_quotient_mul_card_subgroup; rw [hG, hN] at hm; exact hm.symm)

private lemma normal_of_le_center {G : Type*} [Group G] {K : Subgroup G}
    (hK : K ≤ Subgroup.center G) : K.Normal :=
  ⟨fun _ hx g ↦ by rw [Subgroup.mem_center_iff.mp (hK hx) g, mul_inv_cancel_right]; exact hx⟩

private lemma normal_map_subtype_of_characteristic {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (H : Subgroup N) [H.Characteristic] :
    (H.map N.subtype).Normal := ⟨fun _ hx g ↦ by
  rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
  exact Subgroup.mem_map.mpr ⟨MulAut.conjNormal g y, (Subgroup.characteristic_iff_map_eq.mp
    ‹H.Characteristic› (MulAut.conjNormal g)) ▸ Subgroup.mem_map_of_mem _ hy,
    MulAut.conjNormal_apply g y⟩⟩

private lemma le_centralizer_of_inf_eq_bot {G : Type*} [Group G] (N K : Subgroup G)
    [N.Normal] [K.Normal] (hinf : N ⊓ K = ⊥) : N ≤ Subgroup.centralizer (K : Set G) :=
  fun n hn ↦ Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr fun k hk ↦ Subgroup.mem_bot.mp
    (hinf ▸ ⟨by rw [commutatorElement_def, mul_assoc n k, mul_assoc n _ k⁻¹]
                exact Subgroup.mul_mem N hn (‹N.Normal›.conj_mem n⁻¹ (Subgroup.inv_mem N hn) k),
      by rw [commutatorElement_def]
         exact Subgroup.mul_mem K (‹K.Normal›.conj_mem k hk n) (Subgroup.inv_mem K hk)⟩)

private lemma inf_eq_bot_of_not_le_of_prime_card {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : q.Prime) {M K : Subgroup G} (hnot : ¬ K ≤ M) (hK : Nat.card K = q) : M ⊓ K = ⊥ := by
  have hltc := hK ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne inf_le_right fun he ↦
    hnot (le_trans (le_of_eq he.symm) inf_le_left))
  exact (M ⊓ K).eq_bot_iff_card.mpr (((Nat.dvd_prime hq).mp
    (hK ▸ Subgroup.card_dvd_of_le (inf_le_right : M ⊓ K ≤ K))).elim id fun h ↦
      absurd (h ▸ hltc) (lt_irrefl _))

private lemma zpowers_coe_eq_of_forall_mem_zpowers {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) {a₀ : K} (ha₀ : ∀ z : K, z ∈ Subgroup.zpowers a₀) :
    Subgroup.zpowers (a₀ : G) = K :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a₀.property)
  (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, ← Nat.card_zpowers,
    (eq_top_iff.mpr fun z _ ↦ ha₀ z : Subgroup.zpowers a₀ = ⊤), Subgroup.card_top])

private lemma not_le_of_card_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (h : Nat.card B < Nat.card A) : ¬ A ≤ B := fun hle ↦ (Subgroup.card_le_of_le hle).not_gt h

private lemma card_and_sum_filter_normalSublattice_ge_eq {G : Type*} [Group G] [Finite G]
    [Fintype (Subgroup.normalSublattice G)] (N : Subgroup G) [N.Normal]
    [DecidablePred (fun M : Subgroup.normalSublattice G ↦ N ≤ (M : Subgroup G))] :
    (Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ N ≤ (M : Subgroup G))).card =
      normalSubgroupCount (G ⧸ N) ∧
    ∑ M ∈ Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ N ≤ (M : Subgroup G)),
      Nat.card (M : Subgroup G) = Nat.card N * normalSubgroupOrderSum (G ⧸ N) := by
  classical
  let _ := fintypeNormalSublattice (G ⧸ N)
  let e := QuotientGroup.normalSublatticeOrderIsoIci N
  let eqv : Subgroup.normalSublattice (G ⧸ N) ≃
      ↥(Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ N ≤ (M : Subgroup G))) :=
    { toFun := fun K ↦ ⟨(e K).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_Ici.mp
        (e K).property⟩⟩
      invFun := fun M ↦ e.symm ⟨M.val, Set.mem_Ici.mpr (Finset.mem_filter.mp M.property).2⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  refine ⟨by rw [← Fintype.card_coe, normalSubgroupCount_def, Nat.card_eq_fintype_card]
             exact (Fintype.card_congr eqv).symm, ?_⟩
  rw [normalSubgroupOrderSum_eq_sum, Finset.mul_sum, ← Finset.sum_coe_sort _
    (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G))]
  refine (Fintype.sum_equiv eqv _ _ fun K ↦ ?_).symm
  have hidx : ((eqv K).val : Subgroup G).index = (K : Subgroup (G ⧸ N)).index :=
    (QuotientGroup.coe_normalSublatticeOrderIsoIci_apply N K) ▸
      (K : Subgroup (G ⧸ N)).index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  exact mul_right_cancel₀ (K : Subgroup (G ⧸ N)).index_ne_zero_of_finite (by
    rw [mul_assoc, (K : Subgroup (G ⧸ N)).card_mul_index, ← Subgroup.index_eq_card,
      N.card_mul_index, ← ((eqv K).val : Subgroup G).card_mul_index, hidx])

private lemma card_and_sum_filter_normalSublattice_not_le_of_le_center {G : Type*} [Group G]
    [Finite G] [Fintype (Subgroup.normalSublattice G)] (A C : Subgroup G)
    [DecidablePred (fun M : Subgroup.normalSublattice G ↦ A ≤ (M : Subgroup G))]
    (hCZ : C ≤ Subgroup.center G) (hnotAC : ¬ A ≤ C)
    (h_le_C : ∀ M : Subgroup.normalSublattice G, ¬ A ≤ (M : Subgroup G) → (M : Subgroup G) ≤ C) :
    (Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ ¬ A ≤ (M : Subgroup G))).card =
      normalSubgroupCount C ∧
    ∑ M ∈ Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ ¬ A ≤ (M : Subgroup G)),
      Nat.card (M : Subgroup G) = normalSubgroupOrderSum C := by
  let _ := fintypeNormalSublattice C
  have : IsMulCommutative C :=
    ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hCZ x.property) y).symm⟩⟩
  let S_out := Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ ¬ A ≤ (M : Subgroup G))
  have hmem {M : ↥S_out} : ¬ A ≤ (M.val : Subgroup G) :=
    (Finset.mem_filter.mp (show M.val ∈ Finset.univ.filter _ from M.property)).2
  let heqv : ↥S_out ≃ Subgroup.normalSublattice C :=
    { toFun := fun M ↦ ⟨(M.val : Subgroup G).subgroupOf C,
        Subgroup.mem_normalSublattice_iff.mpr (Subgroup.normal_of_isMulCommutative _)⟩
      invFun := fun K ↦ ⟨⟨(K : Subgroup C).map C.subtype, Subgroup.mem_normalSublattice_iff.mpr
        (normal_of_le_center ((Subgroup.map_subtype_le _).trans hCZ))⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun hle ↦ hnotAC (hle.trans (Subgroup.map_subtype_le _))⟩⟩
      left_inv := fun M ↦
        Subtype.ext (Subtype.ext (by simp [Subgroup.map_subgroupOf_eq_of_le (h_le_C M.val hmem)]))
      right_inv := fun K ↦ Subtype.ext (by
        ext ⟨x, hx⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ (show y = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hy,
          fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩) }
  exact ⟨by rw [← Fintype.card_coe, Fintype.card_congr heqv, ← Nat.card_eq_fintype_card,
      ← normalSubgroupCount_def],
    by rw [← Finset.sum_coe_sort S_out (fun M ↦ Nat.card (M : Subgroup G)),
      Finset.sum_congr rfl (fun M _ ↦ (card_subgroupOf_le (h_le_C M.val hmem)).symm),
      Fintype.sum_equiv heqv (fun M ↦ Nat.card ((M.val : Subgroup G).subgroupOf C))
        (fun K ↦ Nat.card (K : Subgroup C)) (fun _ ↦ rfl), ← normalSubgroupOrderSum_eq_sum]⟩

private lemma normalSubgroupCount_and_sum_split_center {G : Type*} [Group G] [Finite G]
    (A C : Subgroup G) [A.Normal] (hCZ : C ≤ Subgroup.center G) (hnotAC : ¬ A ≤ C)
    (h_le_C : ∀ M : Subgroup.normalSublattice G, ¬ A ≤ (M : Subgroup G) → (M : Subgroup G) ≤ C) :
    normalSubgroupCount G = normalSubgroupCount (G ⧸ A) + normalSubgroupCount C ∧
      normalSubgroupOrderSum G =
        Nat.card A * normalSubgroupOrderSum (G ⧸ A) + normalSubgroupOrderSum C := by
  classical
  let _ := fintypeNormalSublattice G
  have ⟨h1, h2⟩ := card_and_sum_filter_normalSublattice_ge_eq A
  have ⟨h3, h4⟩ := card_and_sum_filter_normalSublattice_not_le_of_le_center A C hCZ hnotAC h_le_C
  exact ⟨by rw [normalSubgroupCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun M : Subgroup.normalSublattice G ↦ A ≤ (M : Subgroup G)), h1, h3],
    by rw [normalSubgroupOrderSum_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun M : Subgroup.normalSublattice G ↦ A ≤ (M : Subgroup G)), h2, h4]⟩

private lemma normalSubgroupCount_and_sum_of_isCyclic {H : Type*} [Group H] [Finite H]
    [IsCyclic H] : normalSubgroupCount H = (Nat.card H).divisors.card ∧
      normalSubgroupOrderSum H = ∑ d ∈ (Nat.card H).divisors, d := by
  classical
  let _ := fintypeNormalSublattice H
  have : IsMulCommutative H := (inferInstance : IsCyclic H).isMulCommutative
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let f : Subgroup.normalSublattice H → ℕ := fun K ↦ Nat.card (K : Subgroup H)
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr h)
  have himg : Finset.univ.image f = (Nat.card H).divisors := by
    ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.mem_divisors, f]
    exact ⟨fun ⟨_, hK⟩ ↦ ⟨hK ▸ Subgroup.card_subgroup_dvd_card _, Nat.card_pos.ne'⟩, fun hd ↦
      ⟨⟨Subgroup.zpowers (g ^ (orderOf g / d)), Subgroup.mem_normalSublattice_iff.mpr
        (Subgroup.normal_of_isMulCommutative _)⟩,
        by rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg ▸ hd.1)]⟩⟩
  exact ⟨by rw [normalSubgroupCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_image_of_injective Finset.univ hinj, himg],
    by rw [normalSubgroupOrderSum_eq_sum, ← himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]⟩

private lemma normalSubgroupOrderSum_split_ge {G : Type*} [Group G] [Finite G]
    [Fintype (Subgroup.normalSublattice G)] (A : Subgroup G) [A.Normal] [IsCyclic (G ⧸ A)]
    [DecidablePred (fun M : Subgroup.normalSublattice G ↦ A ≤ (M : Subgroup G))] :
    normalSubgroupOrderSum G = Nat.card A * ∑ d ∈ (Nat.card (G ⧸ A)).divisors, d +
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ ¬ A ≤ (M : Subgroup G)),
        Nat.card (M : Subgroup G) := by
  rw [normalSubgroupOrderSum_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun M : Subgroup.normalSublattice G ↦ A ≤ (M : Subgroup G)),
    (card_and_sum_filter_normalSublattice_ge_eq A).2,
    (normalSubgroupCount_and_sum_of_isCyclic (H := G ⧸ A)).2]

private lemma sum_filter_normalSublattice_le_of_inj_card {G : Type*} [Group G]
    (S : Finset (Subgroup.normalSublattice G)) (T : Finset ℕ)
    (himg : ∀ N ∈ S, Nat.card (N : Subgroup G) ∈ T)
    (hinj : ∀ N₁ ∈ S, ∀ N₂ ∈ S,
      Nat.card (N₁ : Subgroup G) = Nat.card (N₂ : Subgroup G) → N₁ = N₂) :
    ∑ N ∈ S, Nat.card (N : Subgroup G) ≤ ∑ d ∈ T, d :=
  (Finset.sum_image (f := id) (g := fun N : Subgroup.normalSublattice G ↦
    Nat.card (N : Subgroup G)) hinj).symm ▸ Finset.sum_le_sum_of_subset fun _ hd ↦ by
      rcases Finset.mem_image.mp hd with ⟨N, hN, rfl⟩; exact himg N hN

private lemma dvd_prime_mul_prime_of_not_sq_dvd {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p ^ 2 * q ^ 2) (hnp : ¬ p ^ 2 ∣ d) (hnq : ¬ q ^ 2 ∣ d) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hb
  have hi2 : i ≤ 1 := by by_contra; exact hnp ⟨q ^ j, by rw [show i = 2 by omega]⟩
  have hj2 : j ≤ 1 := by by_contra; exact hnq ⟨p ^ i, by rw [show j = 2 by omega]; ring⟩
  interval_cases i <;> interval_cases j <;> simp

private lemma card_inf_eq_one_of_ne_of_card_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {M₁ M₂ : Subgroup G} (hne : M₁ ≠ M₂) (h1 : Nat.card M₁ = p)
    (h2 : Nat.card M₂ = p) : Nat.card ↥(M₁ ⊓ M₂) = 1 := by
  have hltc := h1 ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne inf_le_left fun he ↦ hne
    (Subgroup.eq_of_le_of_card_ge (le_trans (le_of_eq he.symm) inf_le_right) (by rw [h1, h2])))
  rcases (Nat.dvd_prime hp).mp (h1 ▸ Subgroup.card_dvd_of_le (inf_le_left : M₁ ⊓ M₂ ≤ M₁)) with
    h | h <;> omega

private lemma card_sup_sq_of_ne_of_card_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {M₁ M₂ : Subgroup G} [M₂.Normal] (hne : M₁ ≠ M₂)
    (h1 : Nat.card M₁ = p) (h2 : Nat.card M₂ = p) : Nat.card ↥(M₁ ⊔ M₂) = p ^ 2 := by
  have hm := card_sup_mul_card_inf M₁ M₂
  rw [h1, h2, card_inf_eq_one_of_ne_of_card_prime hp hne h1 h2, mul_one, ← sq] at hm; exact hm

private lemma exists_subgroup_sq_of_dvd {G : Type*} [Group G] [Finite G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (M : Subgroup G)
    (hMdvd : Nat.card M ∣ r ^ 2 * s ^ 2) (hr2 : r ^ 2 ∣ Nat.card M) :
    ∃ K : Subgroup G, K ≤ M ∧ Nat.card K = r ^ 2 := by
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨m, hm⟩ := hr2
  have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, mul_zero] at hm; exact Nat.card_pos.ne' hm
  have hndr : ¬ r ∣ m := fun hrm ↦ hrs ((Nat.prime_dvd_prime_iff_eq hr hs).mp (hr.dvd_of_dvd_pow
    (hrm.trans ((Nat.mul_dvd_mul_iff_left (pow_pos hr.pos 2)).mp (hm ▸ hMdvd)))))
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r M))
  exact ⟨R.toSubgroup.map M.subtype, Subgroup.map_subtype_le _, by
    rw [Subgroup.card_map_of_injective M.subtype_injective, R.card_eq_multiplicity, hm,
      Nat.factorization_mul (pow_ne_zero 2 hr.ne_zero) hm_ne, add_apply,
      hr.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndr,
      add_zero]⟩

end Helpers

section PrimeSqMulPrimeSq

private lemma two_mul_sq_mul_sq_gt_of_three_le {p q : ℕ} (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) :
    (p ^ 2 + 2 * p + 2) * q ^ 2 + p * q + p + q + 1 < 2 * (p ^ 2 * q ^ 2) := by
  have hpq : 15 ≤ p * q := by nlinarith
  have hmain := Nat.mul_le_mul_right (25 * q ^ 2)
    (by nlinarith : 9 * (p ^ 2 + 2 * p + 2) ≤ 17 * p ^ 2)
  nlinarith [show 75 ≤ p * q ^ 2 by nlinarith, show 45 ≤ p ^ 2 * q by nlinarith]

private lemma not_isLeinster_of_isMulCommutative_card_eq_prime_sq_mul_prime_sq
    {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcard : Nat.card G = p ^ 2 * q ^ 2) [IsMulCommutative G] : ¬ Group.IsLeinster G := by
  intro hL; have : Finite G := hL.finite
  have hdiv := (Nat.perfect_iff_sum_divisors_eq_two_mul
    (mul_pos (sq_pos_of_pos hp.pos) (sq_pos_of_pos hq.pos))).mp
    (hcard ▸ (isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).2)
  rw [(((Nat.coprime_primes hp hq).mpr hpq.ne).pow 2 2).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hq] at hdiv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hdiv
  rcases hp.eq_two_or_odd with rfl | _
  · rcases le_or_gt q 7 with _ | _ <;> nlinarith
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd; omega
    have := Nat.mul_le_mul (by nlinarith : 9 * (1 + p + p ^ 2) ≤ 13 * p ^ 2)
      (by nlinarith : 25 * (1 + q + q ^ 2) ≤ 31 * q ^ 2); nlinarith

private lemma no_normal_order_prime_sq_of_normal_sylow {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p ^ 2 * q ^ 2) (hnc : ¬ IsMulCommutative G)
    (Q : Sylow q G) [Q.Normal] {N : Subgroup G} [N.Normal] : Nat.card N ≠ p ^ 2 := by
  intro hN; have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hPc := card_sylow_of_mul_pow hp hq hpq hcard P
  have hQc := card_sylow_of_mul_pow hq hp hpq.symm (by rw [hcard, mul_comm]) Q
  have : P.toSubgroup.Normal := (Subgroup.eq_of_le_of_card_ge
    ((IsPGroup.of_card hN).le_sylow_of_normal P) (by rw [hN, hPc])) ▸ ‹N.Normal›
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hPc
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQc
  have e := Subgroup.mulEquivProdOfNormalIsComplement (A := P.toSubgroup) (B := Q.toSubgroup)
    (Subgroup.isComplement'_of_coprime (by rw [hPc, hQc, hcard])
      (by rw [hPc, hQc]; exact ((Nat.coprime_primes hp hq).mpr hpq).pow 2 2))
  exact hnc ⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private lemma subsingleton_sylow_three_of_card_eq_six_or_eighteen {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 18 ∨ Nat.card H = 6) :
    Subsingleton (Sylow 3 H) ∧ ∀ T : Sylow 3 H, T.toSubgroup.index = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hidx (T : Sylow 3 H) : T.toSubgroup.index = 2 := by
    have hm := T.toSubgroup.card_mul_index
    rcases hH with h | h
    · rw [card_sylow_of_mul_pow (by decide) Nat.prime_two (by decide)
        (show Nat.card H = 3 ^ 2 * 2 ^ 1 by omega) T, h] at hm; omega
    · rw [card_sylow_of_mul_pow (by decide) Nat.prime_two (by decide)
        (show Nat.card H = 3 ^ 1 * 2 ^ 1 by omega) T, h] at hm; omega
  refine ⟨?_, hidx⟩
  obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow 3 H))
  have hmod : Nat.card (Sylow 3 H) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 H
  rcases (Nat.dvd_prime Nat.prime_two).mp (hidx T ▸ T.card_dvd_index) with h1 | h2
  · exact (Nat.card_eq_one_iff_unique.mp h1).1
  · exfalso; rw [h2] at hmod; revert hmod; decide

private lemma not_isLeinster_thirtySix_of_not_normal_sylow {G : Type*} [Group G]
    (hcard : Nat.card G = 36) (Q : Sylow 3 G) (hQn : ¬ Q.Normal) : ¬ Group.IsLeinster G := by
  intro hL; have : Finite G := hL.finite
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ_card : Nat.card Q = 9 := (card_sylow_of_mul_pow (by decide) Nat.prime_two (by decide)
    (show Nat.card G = 3 ^ 2 * 2 ^ 2 by rw [hcard]; decide) Q).trans (by decide)
  have hno9 (N : Subgroup G) [N.Normal] (hN : Nat.card N = 9) : False := hQn
    ((Subgroup.eq_of_le_of_card_ge ((IsPGroup.of_card (by rw [hN]; decide :
      Nat.card N = 3 ^ 2)).le_sylow_of_normal Q) (by rw [hN, hQ_card])) ▸ ‹N.Normal›)
  have hno18 (N : Subgroup G) [N.Normal] (hN : Nat.card N = 18) : False := by
    obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow 3 N))
    have := (subsingleton_sylow_three_of_card_eq_six_or_eighteen (Or.inl hN)).1
    have := Sylow.characteristic_of_subsingleton T
    have := normal_map_subtype_of_characteristic N T.toSubgroup
    exact hno9 _ (by rw [Subgroup.card_map_of_injective N.subtype_injective,
      card_sylow_of_mul_pow (by decide) Nat.prime_two (by decide)
        (show Nat.card N = 3 ^ 2 * 2 ^ 1 by omega) T]; decide)
  have hno26 (N : Subgroup G) [N.Normal] (h26 : Nat.card N = 2 ∨ Nat.card N = 6) : False := by
    have hm := N.card_eq_card_quotient_mul_card_subgroup; rw [hcard] at hm
    obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ N)))
    have ⟨_, hidx⟩ := subsingleton_sylow_three_of_card_eq_six_or_eighteen (H := G ⧸ N)
      (by rcases h26 with h | h <;> rw [h] at hm <;> [left; right] <;> omega)
    have := Sylow.normal_of_subsingleton T
    let M : Subgroup G := T.toSubgroup.comap (QuotientGroup.mk' N)
    exact hno18 M (by have := M.card_mul_index; rw [(T.toSubgroup.index_comap_of_surjective
      (QuotientGroup.mk'_surjective N)).trans (hidx T), hcard] at this; omega)
  have h1_4 (K : Subgroup G) [K.Normal] (hK : Nat.card K = 4) :
      K = (Classical.arbitrary (Sylow 2 G)).toSubgroup :=
    let P : Sylow 2 G := Classical.arbitrary _
    Subgroup.eq_of_le_of_card_ge ((IsPGroup.of_card (by rw [hK]; decide :
      Nat.card K = 2 ^ 2)).le_sylow_of_normal P) (by rw [hK, card_sylow_of_mul_pow Nat.prime_two
        (by decide) (by decide) (show Nat.card G = 2 ^ 2 * 3 ^ 2 by rw [hcard]; decide) P]; decide)
  have h1_12 (M₁ M₂ : Subgroup G) [M₁.Normal] [M₂.Normal] (h1 : Nat.card M₁ = 12)
      (h2 : Nat.card M₂ = 12) : M₁ = M₂ := by
    by_contra hne
    have hsup36 : Nat.card ↥(M₁ ⊔ M₂) = 36 := by
      have hlt : 12 < Nat.card ↥(M₁ ⊔ M₂) := h1 ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne
        le_sup_left fun heq ↦ hne (Subgroup.eq_of_le_of_card_ge (heq ▸ le_sup_right)
          (by rw [h1, h2])).symm)
      obtain ⟨k, hk⟩ := h1 ▸ Subgroup.card_dvd_of_le (le_sup_left : M₁ ≤ M₁ ⊔ M₂)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ((Nat.mul_dvd_mul_iff_left
        (by decide : 0 < 12)).mp (hk ▸ hcard ▸ Subgroup.card_subgroup_dvd_card _)) with
        rfl | rfl <;> omega
    let M : Subgroup G := M₁ ⊓ M₂
    have hinf4 : Nat.card M = 4 := by
      have hm := card_sup_mul_card_inf M₁ M₂; rw [h1, h2, hsup36] at hm; dsimp only [M]; omega
    have hQ9 : Nat.card (G ⧸ M) = 9 :=
      card_quotient_of_mul_eq (by decide : 4 ≠ 0) (by rw [hcard]) hinf4
    have : IsMulCommutative (G ⧸ M) :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by simpa using hQ9)
    have := isCyclic_quotient_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le M
    have hcom (K : Subgroup G) (hMK : M ≤ K) :
        (K.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) = K :=
      Subgroup.comap_map_eq_self (by simpa [QuotientGroup.ker_mk'] using hMK)
    have hmap (K : Subgroup G) (hMK : M ≤ K) (hKc : Nat.card K = 12) :
        Nat.card ↥(K.map (QuotientGroup.mk' M)) = 3 := by
      have hidx := (hcom K hMK ▸ ((K.map (QuotientGroup.mk' M)).index_comap_of_surjective
        (QuotientGroup.mk'_surjective M))).symm
      have hm1 := K.card_mul_index; have hm2 := (K.map (QuotientGroup.mk' M)).card_mul_index
      rw [hKc, hcard] at hm1; rw [hQ9, hidx, show K.index = 3 by omega] at hm2; omega
    exact hne ((hcom M₁ inf_le_left).symm.trans ((congrArg (Subgroup.comap (QuotientGroup.mk' M))
      (IsCyclic.subgroup_eq_iff_card_eq.mpr ((hmap M₁ inf_le_left h1).trans
        (hmap M₂ inf_le_right h2).symm))).trans (hcom M₂ inf_le_right)))
  classical
  let _ := fintypeNormalSublattice G
  have himg (N : Subgroup.normalSublattice G) (_ : N ∈ Finset.univ) :
      Nat.card (N : Subgroup G) ∈ ({1, 3, 4, 12, 36} : Finset ℕ) := by
    have : (N : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp N.property
    have hmem : Nat.card (N : Subgroup G) ∈ (36 : ℕ).divisors :=
      Nat.mem_divisors.mpr ⟨hcard ▸ Subgroup.card_subgroup_dvd_card _, by decide⟩
    rw [show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h | h | h | h <;> first
      | (simp [h]; done) | exact absurd (Or.inl h) (hno26 _)
      | exact absurd (Or.inr h) (hno26 _) | exact absurd h (hno9 _) | exact absurd h (hno18 _)
  have hle := sum_filter_normalSublattice_le_of_inj_card Finset.univ {1, 3, 4, 12, 36} himg
    fun N₁ _ N₂ _ heq ↦ by
      have hmem1 := himg N₁ (Finset.mem_univ _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      have : (N₁ : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp N₁.property
      have : (N₂ : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp N₂.property
      refine Subtype.ext ?_
      rcases hmem1 with h1 | h3 | h4 | h12 | h36 <;>
        [exact ((N₁ : Subgroup G).eq_bot_iff_card.mpr h1).trans
          ((N₂ : Subgroup G).eq_bot_iff_card.mpr (heq.symm.trans h1)).symm;
         exact by_contra fun hne ↦ hno9 _
           (card_sup_sq_of_ne_of_card_prime (by decide) hne h3 (heq.symm.trans h3));
         exact (h1_4 _ h4).trans (h1_4 _ (heq.symm.trans h4)).symm;
         exact h1_12 _ _ h12 (heq.symm.trans h12);
         exact ((N₁ : Subgroup G).card_eq_iff_eq_top.mp (h36 ▸ hcard.symm)).trans
           ((N₂ : Subgroup G).card_eq_iff_eq_top.mp ((heq.symm.trans h36) ▸ hcard.symm)).symm]
  rw [← normalSubgroupOrderSum_eq_sum, hL.normalSubgroupOrderSum_eq, hcard,
    show ∑ d ∈ ({1, 3, 4, 12, 36} : Finset ℕ), d = 56 by decide] at hle; omega

private lemma le_center_of_inf_commutator_eq_bot {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (hinf : N ⊓ commutator G = ⊥) : N ≤ Subgroup.center G := fun n hn ↦
  Subgroup.mem_center_iff.mpr fun g ↦ by
    have hmem : ⁅g, n⁆ ∈ N ⊓ commutator G :=
      ⟨by rw [commutatorElement_def, mul_assoc g n g⁻¹, ← mul_assoc]
          exact Subgroup.mul_mem N (‹N.Normal›.conj_mem n hn g) (Subgroup.inv_mem N hn),
       Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n)⟩
    rw [hinf, Subgroup.mem_bot, commutatorElement_def] at hmem
    exact mul_inv_eq_one.mp (by simpa [mul_assoc, mul_inv_rev] using hmem)

private lemma commutator_le_of_isMulCommutative_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)] : commutator G ≤ N :=
  Subgroup.commutator_le.mpr fun a _ b _ ↦ (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' N) ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_def,
      (mul_comm' (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))]; group)

private lemma isMulCommutative_of_sylow_le_center {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hL : Group.IsLeinster G) (Q : Sylow q G) [Q.Normal]
    [IsMulCommutative (G ⧸ Q.toSubgroup)] (hQZ : Q.toSubgroup ≤ Subgroup.center G) :
    IsMulCommutative G :=
  have : IsCyclic (G ⧸ Q.toSubgroup) :=
    isCyclic_quotient_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le Q.toSubgroup
  MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' Q.toSubgroup)
    (by simpa [QuotientGroup.ker_mk'] using hQZ)

private lemma sylow_le_of_normal_of_sq_dvd {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (Q : Sylow q G) [Q.Normal]
    (hQ_card : Nat.card Q = q ^ 2) (M : Subgroup G) (hMdvd : Nat.card M ∣ p ^ 2 * q ^ 2)
    (hq2 : q ^ 2 ∣ Nat.card M) : Q.toSubgroup ≤ M := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨K, hKM, hKc⟩ := exists_subgroup_sq_of_dvd hq hp hpq.symm M (by rwa [mul_comm]) hq2
  obtain ⟨Q₁, hKQ₁⟩ := (IsPGroup.of_card hKc).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q Q₁; rw [Sylow.smul_eq_of_normal] at hg
  exact (Subgroup.eq_of_le_of_card_ge (hg ▸ hKQ₁) (by rw [hKc, hQ_card])) ▸ hKM

private lemma false_of_le_center_of_sq_dvd {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p ^ 2 * q ^ 2)
    (hnc : ¬ IsMulCommutative G) (Q : Sylow q G) [Q.Normal] (M : Subgroup G)
    (hMZ : M ≤ Subgroup.center G) (hMdvd : Nat.card M ∣ p ^ 2 * q ^ 2)
    (hp2 : p ^ 2 ∣ Nat.card M) : False := by
  obtain ⟨K, hKM, hKc⟩ := exists_subgroup_sq_of_dvd hp hq hpq M hMdvd hp2
  exact @no_normal_order_prime_sq_of_normal_sylow G _ ‹Finite G› p q hp hq hpq hcard hnc Q
    ‹Q.Normal› K (normal_of_le_center (hKM.trans hMZ)) hKc

private lemma not_isLeinster_of_normal_sylow_of_card_commutator_eq_prime {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcard : Nat.card G = p ^ 2 * q ^ 2) (hnc : ¬ IsMulCommutative G)
    (Q : Sylow q G) [Q.Normal] (hcomm : Nat.card (commutator G) = q) :
    ¬ Group.IsLeinster G := by
  intro hL; have : Finite G := hL.finite; have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hQ_card := card_sylow_of_mul_pow hq hp hpq.ne' (by rw [hcard, mul_comm]) Q
  have : IsMulCommutative (G ⧸ Q.toSubgroup) := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (card_quotient_of_mul_eq (pow_ne_zero 2 hq.ne_zero) hcard hQ_card)
  have hcomm_le_Q := commutator_le_of_isMulCommutative_quotient Q.toSubgroup
  have hGc_card := card_quotient_of_mul_eq hq.ne_zero
    (show Nat.card G = (p ^ 2 * q) * q by rw [hcard]; ring) hcomm
  have : IsCyclic (G ⧸ commutator G) :=
    isCyclic_abelianization_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le
  classical
  let _ := fintypeNormalSublattice G
  let S_out :=
    Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ ¬ commutator G ≤ (M : Subgroup G))
  have hsplit := normalSubgroupOrderSum_split_ge (commutator G)
  rw [hcomm, hGc_card, (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left 2).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, show q = q ^ 1 by ring,
    Nat.sum_divisors_prime_pow hq] at hsplit
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsplit
  have hLeq := hL.normalSubgroupOrderSum_eq; rw [hcard, hsplit] at hLeq
  by_cases h27 : p = 2 ∧ q ≤ 7
  · rcases h27 with ⟨rfl, hq7⟩
    have hbot : (⊥ : Subgroup.normalSublattice G) ∈ S_out := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, not_le_of_card_lt (by
        rw [show Nat.card ((⊥ : Subgroup.normalSublattice G) : Subgroup G) = 1 from
          Subgroup.card_bot, hcomm]; exact hq.one_lt)⟩
    have hge1 : 1 ≤ ∑ M ∈ S_out, Nat.card (M : Subgroup G) :=
      le_trans (by simp) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hbot)
    have hq3 : 3 ≤ q := by omega
    nlinarith only [hLeq, hge1, show q ^ 2 < 7 * q + 1 by nlinarith only [hq7, hq3]]
  · have hsub_Z (M) (hM : M ∈ S_out) : (M : Subgroup G) ≤ Subgroup.center G :=
      le_center_of_inf_commutator_eq_bot (M : Subgroup G)
        (inf_eq_bot_of_not_le_of_prime_card hq (Finset.mem_filter.mp hM).2 hcomm)
    have himg (M) (hM : M ∈ S_out) :
        Nat.card (M : Subgroup G) ∈ ({1, p, q, p * q} : Finset ℕ) := by
      have hMdvd : Nat.card (M : Subgroup G) ∣ p ^ 2 * q ^ 2 :=
        hcard ▸ Subgroup.card_subgroup_dvd_card _
      rcases dvd_prime_mul_prime_of_not_sq_dvd hp hq hMdvd
        (false_of_le_center_of_sq_dvd hp hq hpq.ne hcard hnc Q _ (hsub_Z M hM) hMdvd)
        fun hq2 ↦ (Finset.mem_filter.mp hM).2 (hcomm_le_Q.trans
          (sylow_le_of_normal_of_sq_dvd hp hq hpq.ne Q hQ_card _ hMdvd hq2)) with
        h | h | h | h <;> simp [h]
    have hle_out := sum_filter_normalSublattice_le_of_inj_card S_out {1, p, q, p * q} himg
      fun M₁ h₁ M₂ h₂ heq ↦ by_contra fun hne ↦ by
        have hne' : (M₁ : Subgroup G) ≠ (M₂ : Subgroup G) := fun h ↦ hne (Subtype.ext h)
        have hsup_Z : (M₁ : Subgroup G) ⊔ M₂ ≤ Subgroup.center G :=
          sup_le (hsub_Z M₁ h₁) (hsub_Z M₂ h₂)
        have : ((M₁ : Subgroup G) ⊔ M₂).Normal := normal_of_le_center hsup_Z
        have hmem := himg M₁ h₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | hp1 | hq1 | hpq1
        · exact hne' (((M₁ : Subgroup G).eq_bot_iff_card.mpr h1).trans
            ((M₂ : Subgroup G).eq_bot_iff_card.mpr (heq.symm.trans h1)).symm)
        · exact no_normal_order_prime_sq_of_normal_sylow hp hq hpq.ne hcard hnc Q
            (card_sup_sq_of_ne_of_card_prime hp hne' hp1 (heq.symm.trans hp1))
        · have hsup_q2 := card_sup_sq_of_ne_of_card_prime hq hne' hq1 (heq.symm.trans hq1)
          exact hnc (isMulCommutative_of_sylow_le_center hL Q ((Subgroup.eq_of_le_of_card_ge
            ((IsPGroup.of_card hsup_q2).le_sylow_of_normal Q)
            (by rw [hsup_q2, hQ_card])) ▸ hsup_Z))
        · have hinf_ltc := hpq1 ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne inf_le_left fun he ↦
            hne' (Subgroup.eq_of_le_of_card_ge (le_trans (le_of_eq he.symm) inf_le_right)
              (by rw [heq])))
          have hm := card_sup_mul_card_inf (M₁ : Subgroup G) (M₂ : Subgroup G)
          rw [hpq1, heq.symm.trans hpq1] at hm
          by_cases hqd : q ∣ Nat.card ↥((M₁ : Subgroup G) ⊓ M₂)
          · have hnpd : ¬ p ∣ Nat.card ↥((M₁ : Subgroup G) ⊓ M₂) := fun hpd ↦ absurd
              (Nat.le_of_dvd Nat.card_pos (((Nat.coprime_primes hp hq).mpr
                hpq.ne).mul_dvd_of_dvd_of_dvd hpd hqd)) (not_le_of_gt hinf_ltc)
            exact false_of_le_center_of_sq_dvd hp hq hpq.ne hcard hnc Q _ hsup_Z
              (hcard ▸ Subgroup.card_subgroup_dvd_card _)
              (((hp.coprime_iff_not_dvd.mpr hnpd).pow_left 2).dvd_of_dvd_mul_right
                ⟨q ^ 2, by rw [hm]; ring⟩)
          · exact hnc (isMulCommutative_of_sylow_le_center hL Q
              ((sylow_le_of_normal_of_sq_dvd hp hq hpq.ne Q hQ_card _
                (hcard ▸ Subgroup.card_subgroup_dvd_card _)
                (((hq.coprime_iff_not_dvd.mpr hqd).pow_left 2).dvd_of_dvd_mul_right
                  ⟨p ^ 2, by rw [hm]; ring⟩)).trans hsup_Z))
    have hT : ∑ d ∈ ({1, p, q, p * q} : Finset ℕ), d = 1 + p + q + p * q := by
      have hp1 := hp.one_lt; have hppq := lt_mul_of_one_lt_right hp.pos hq.one_lt
      have hqpq := lt_mul_of_one_lt_left hq.pos hp1
      simp [Finset.sum_insert, hp1.ne, (hp1.trans hpq).ne, (hp1.trans hppq).ne, hpq.ne,
        hppq.ne, hqpq.ne]; ring
    rcases hp.eq_two_or_odd with rfl | _
    · have hq11 : 11 ≤ q := by_contra fun _ ↦ by
        have : 7 < q := by_contra fun _ ↦ h27 ⟨rfl, by omega⟩
        interval_cases q <;> exact absurd hq (by decide)
      nlinarith only [hle_out, hT, hLeq,
        show 7 * q ^ 2 + 10 * q + 3 < 8 * q ^ 2 by nlinarith only [hq11]]
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd; omega
      have h1 : p ^ 2 * q ≤ p * q ^ 2 := by have := Nat.mul_le_mul_left (p * q) hpq.le; linarith
      nlinarith only [hle_out, hT, hLeq, h1, (by nlinarith only [hpq] : (p + 1) * q ≤ q ^ 2),
        two_mul_sq_mul_sq_gt_of_three_le hp3 hq5]

private lemma card_order_q_normalSubgroups_eq_succ_of_three_le {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (Q : Sylow q G) (hQ_card : Nat.card Q = q ^ 2)
    (S_q : Finset (Subgroup.normalSublattice G))
    (hS_q : ∀ M ∈ S_q, Nat.card (M : Subgroup G) = q ∧ (M : Subgroup G) ≤ Q.toSubgroup)
    (hS_q_in : ∀ (H : Subgroup Q) (hN : (H.map Q.toSubgroup.subtype).Normal), Nat.card H = q →
      ⟨H.map Q.toSubgroup.subtype, Subgroup.mem_normalSublattice_iff.mpr hN⟩ ∈ S_q)
    (hSq3 : 2 < S_q.card) : S_q.card = q + 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let _ := fintypeNormalSublattice G
  obtain ⟨K₁, hK₁, K₂, hK₂, K₃, hK₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hSq3
  obtain ⟨hK₁_c, hK₁Q⟩ := hS_q K₁ hK₁; obtain ⟨hK₂_c, hK₂Q⟩ := hS_q K₂ hK₂
  obtain ⟨hK₃_c, hK₃Q⟩ := hS_q K₃ hK₃
  have hQ_comm : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_card
  have hQ_exp : Monoid.exponent Q = q := (not_isCyclic_iff_exponent_eq_prime hq hQ_card).mp
    fun _ ↦ h12 (Subtype.ext (inf_of_le_left hK₁Q ▸ inf_of_le_left hK₂Q ▸
      Subgroup.subgroupOf_inj.mp (IsCyclic.subgroup_eq_iff_card_eq.mpr
        (by rw [card_subgroupOf_le hK₁Q, card_subgroupOf_le hK₂Q, hK₁_c, hK₂_c]))))
  have h12_inf : (K₁ : Subgroup G) ⊓ K₂ = ⊥ := ((K₁ : Subgroup G) ⊓ K₂).eq_bot_iff_card.mpr
    (card_inf_eq_one_of_ne_of_card_prime hq (fun h ↦ h12 (Subtype.ext h)) hK₁_c hK₂_c)
  have : (K₁ : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp K₁.property
  have h12_sup : (K₁ : Subgroup G) ⊔ K₂ = Q.toSubgroup := Subgroup.eq_of_le_of_card_ge
    (sup_le hK₁Q hK₂Q) (by rw [card_sup_sq_of_ne_of_card_prime hq
      (fun h ↦ h12 (Subtype.ext h)) hK₁_c hK₂_c, hQ_card])
  have hz_eq {K : Subgroup G} {u : G} (hKc : Nat.card K = q) (hu : u ∈ K) (hune : u ≠ 1) :
      Subgroup.zpowers u = K := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu) (by
    have hord : orderOf (⟨u, hu⟩ : K) = q := ((Nat.dvd_prime hq).mp
      (hKc ▸ _root_.orderOf_dvd_natCard _)).resolve_left fun h ↦
        hune (congrArg Subtype.val (orderOf_eq_one_iff.mp h))
    rw [Nat.card_zpowers, Subgroup.orderOf_coe ⟨u, hu⟩, hord, hKc])
  obtain ⟨x₃', hx₃'⟩ := exists_prime_orderOf_dvd_card' q (by rw [hK₃_c])
  let x₃ : G := x₃'
  obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁₂⟩ := Subgroup.mem_sup_of_normal_left.mp
    (h12_sup ▸ hK₃Q x₃'.property : x₃ ∈ (K₁ : Subgroup G) ⊔ K₂)
  have hz₃ := hz_eq hK₃_c x₃'.property fun h1 ↦
    hq.ne_one (by rw [← hx₃', show x₃' = 1 from Subtype.ext h1, orderOf_one])
  have hneq {K : Subgroup G} {u : G} (hKc : Nat.card K = q) (hu : u ∈ K) (he : u = x₃) :
      K = K₃ := (Subgroup.eq_of_le_of_card_ge
    (hz₃ ▸ Subgroup.zpowers_le.mpr (by rwa [he] at hu : x₃ ∈ K)) (by rw [hKc, hK₃_c])).symm
  have hz₁ := hz_eq hK₁_c hu₁_mem fun h ↦
    h23 (Subtype.ext (hneq hK₂_c hu₂_mem (by rw [← hu₁₂, h, one_mul])))
  have hz₂ := hz_eq hK₂_c hu₂_mem fun h ↦
    h13 (Subtype.ext (hneq hK₁_c hu₁_mem (by rw [← hu₁₂, h, mul_one])))
  have hcomm12 : Commute u₁ u₂ :=
    Subtype.ext_iff.mp (mul_comm' (⟨u₁, hK₁Q hu₁_mem⟩ : Q) ⟨u₂, hK₂Q hu₂_mem⟩)
  have hscalar (g : G) : ∃ c : ℤ, ∀ y ∈ Q.toSubgroup, g * y * g⁻¹ = y ^ c := by
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp
      (hz₁ ▸ (Subgroup.mem_normalSublattice_iff.mp K₁.property).conj_mem u₁ hu₁_mem g)
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp
      (hz₂ ▸ (Subgroup.mem_normalSublattice_iff.mp K₂.property).conj_mem u₂ hu₂_mem g)
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp
      (hz₃ ▸ (Subgroup.mem_normalSublattice_iff.mp K₃.property).conj_mem x₃ x₃'.property g)
    have hconj : u₁ ^ a * u₂ ^ b = u₁ ^ c * u₂ ^ c := by
      rw [ha, hb, show g * u₁ * g⁻¹ * (g * u₂ * g⁻¹) = g * (u₁ * u₂) * g⁻¹ by group, hu₁₂, ← hc]
      exact (show x₃ ^ c = u₁ ^ c * u₂ ^ c by rw [← hu₁₂, hcomm12.mul_zpow c])
    have hdiff : u₁ ^ (a - c) = u₂ ^ (c - b) := by
      rw [zpow_sub, zpow_sub, mul_inv_eq_iff_eq_mul,
        show u₁ ^ a = (u₁ ^ a * u₂ ^ b) * (u₂ ^ b)⁻¹ by group, hconj, mul_assoc]
      exact (((hcomm12.zpow_left c).zpow_right c).mul_right
        (((hcomm12.zpow_left c).zpow_right b).inv_right)).eq
    have hbot : u₁ ^ (a - c) = 1 := Subgroup.mem_bot.mp (h12_inf ▸
      ⟨hz₁ ▸ Subgroup.zpow_mem_zpowers u₁ _, hdiff ▸ hz₂ ▸ Subgroup.zpow_mem_zpowers u₂ _⟩)
    have hua : u₁ ^ a = u₁ ^ c := mul_inv_eq_one.mp (zpow_sub u₁ a c ▸ hbot)
    have hub : u₂ ^ b = u₂ ^ c :=
      (mul_inv_eq_one.mp (zpow_sub u₂ c b ▸ hdiff.symm.trans hbot)).symm
    refine ⟨c, fun y hy ↦ ?_⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (h12_sup ▸ hy)
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz₁ ▸ hv₁)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz₂ ▸ hv₂)
    change (MulAut.conj g) (u₁ ^ i * u₂ ^ j) = _
    rw [map_mul, map_zpow, map_zpow]; change (g * u₁ * g⁻¹) ^ i * (g * u₂ * g⁻¹) ^ j = _
    rw [← ha, ← hb, hua, hub, ← zpow_mul, ← zpow_mul, mul_comm c i, mul_comm c j, zpow_mul,
      zpow_mul, ← ((hcomm12.zpow_left i).zpow_right j).mul_zpow c]
  have hall_n (H : Subgroup Q) : (H.map Q.toSubgroup.subtype).Normal := ⟨fun _ hx g ↦ by
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩; obtain ⟨c, hc⟩ := hscalar g
    exact Subgroup.mem_map.mpr ⟨y ^ c, H.zpow_mem hy c, (hc (y : G) y.property).symm⟩⟩
  have := Finite.of_injective (fun H : Subgroup Q ↦ (H : Set Q)) SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup Q)
  let T : Finset (Subgroup Q) := Finset.univ.filter (fun H : Subgroup Q ↦ Nat.card H = q)
  have hSq_T : S_q.card = T.card := Finset.card_bij
    (fun M _ ↦ (M : Subgroup G).subgroupOf Q.toSubgroup)
    (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [card_subgroupOf_le (hS_q M hM).2, (hS_q M hM).1]⟩)
    (fun M₁ h₁ M₂ h₂ heq ↦ Subtype.ext (inf_of_le_left (hS_q M₁ h₁).2 ▸
      inf_of_le_left (hS_q M₂ h₂).2 ▸ Subgroup.subgroupOf_inj.mp heq))
    (fun H hH ↦ ⟨⟨H.map Q.toSubgroup.subtype, Subgroup.mem_normalSublattice_iff.mpr (hall_n H)⟩,
      hS_q_in H (hall_n H) (Finset.mem_filter.mp hH).2, by
      ext ⟨x, hx⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ (show y = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hy,
        fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩⟩)
  have hT_card : T.card = q + 1 := by
    let _ := Fintype.ofFinite Q; let S : Finset Q := Finset.univ.erase 1
    have hord_eq (y : Q) (hy : y ≠ 1) : orderOf y = q := ((Nat.dvd_prime hq).mp
      (dvd_trans (Monoid.order_dvd_exponent y) (dvd_of_eq hQ_exp))).elim
        (fun h ↦ absurd (orderOf_eq_one_iff.mp h) hy) id
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := T)
      (f := Subgroup.zpowers (G := Q)) fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Nat.card_zpowers]; exact hord_eq y (Finset.mem_erase.mp hy).1⟩
    have hfib_eq (H : Subgroup Q) (hH : H ∈ T) :
        (S.filter (fun y ↦ Subgroup.zpowers y = H)).card = q - 1 := by
      have hHc : Nat.card H = q := (Finset.mem_filter.mp hH).2
      have heq : S.filter (fun y ↦ Subgroup.zpowers y = H) =
          (Finset.univ.filter (fun y : Q ↦ y ∈ H)).erase 1 := by
        ext y; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true, true_and]
        exact ⟨fun ⟨hy1, hyH⟩ ↦ ⟨hy1, hyH ▸ Subgroup.mem_zpowers y⟩, fun ⟨hy1, hyH⟩ ↦
          ⟨hy1, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyH)
            (by rw [Nat.card_zpowers, hord_eq y hy1, hHc])⟩⟩
      rw [heq, Finset.card_erase_of_mem (by simp : (1 : Q) ∈ _), ← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card]; exact congrArg (· - 1) hHc
    have hfib' : (q + 1) * (q - 1) = T.card * (q - 1) := by
      rw [show (q + 1) * (q - 1) = q ^ 2 - 1 by zify [hq.pos, sq_pos_of_pos hq.pos]; ring,
        ← (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hQ_card] : S.card = q ^ 2 - 1), hfib,
        Finset.sum_congr rfl fun H hH ↦ by convert hfib_eq H hH, Finset.sum_const, smul_eq_mul]
    exact mul_right_cancel₀ (Nat.sub_pos_of_lt hq.one_lt).ne' hfib'.symm
  exact hSq_T.trans hT_card

private lemma not_isLeinster_of_normal_sylow_of_commutator_eq_sylow {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcard : Nat.card G = p ^ 2 * q ^ 2) (hnc : ¬ IsMulCommutative G)
    (Q : Sylow q G) [Q.Normal] (hcomm : commutator G = Q.toSubgroup) : ¬ Group.IsLeinster G := by
  intro hL; have : Finite G := hL.finite; have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hQ_card := card_sylow_of_mul_pow hq hp hpq.ne' (by rw [hcard, mul_comm]) Q
  have hGQ_card := card_quotient_of_mul_eq (pow_ne_zero 2 hq.ne_zero) hcard hQ_card
  have : IsMulCommutative (G ⧸ Q.toSubgroup) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hGQ_card
  have : IsCyclic (G ⧸ Q.toSubgroup) :=
    isCyclic_quotient_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le Q.toSubgroup
  classical
  let _ := fintypeNormalSublattice G
  let S_out :=
    Finset.univ.filter (fun M : Subgroup.normalSublattice G ↦ ¬ Q.toSubgroup ≤ (M : Subgroup G))
  have hsplit := normalSubgroupOrderSum_split_ge Q.toSubgroup
  rw [hQ_card, hGQ_card, Nat.sum_divisors_prime_pow hp] at hsplit
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsplit
  have hQ_le_of_p2q (K : Subgroup G) [K.Normal] (hK : Nat.card K = p ^ 2 * q) :
      Q.toSubgroup ≤ K :=
    have : IsCyclic (G ⧸ K) := isCyclic_of_prime_card (card_quotient_of_mul_eq
      (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero)
      (show Nat.card G = q * (p ^ 2 * q) by rw [hcard]; ring) hK)
    hcomm ▸ commutator_le_of_isMulCommutative_quotient K
  have hnotq2 (M) (hM : M ∈ S_out) (hq2 : q ^ 2 ∣ Nat.card (M : Subgroup G)) : False :=
    (Finset.mem_filter.mp hM).2 (sylow_le_of_normal_of_sq_dvd hp hq hpq.ne Q hQ_card
      (M : Subgroup G) (hcard ▸ Subgroup.card_subgroup_dvd_card _) hq2)
  have hnotp2 (M) (hM : M ∈ S_out) (hp2 : p ^ 2 ∣ Nat.card (M : Subgroup G)) : False := by
    obtain ⟨m, hm⟩ := hp2
    rcases (Nat.dvd_prime_pow hq).mp ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp
      (hm ▸ hcard ▸ Subgroup.card_subgroup_dvd_card (M : Subgroup G))) with ⟨j, _, rfl⟩
    interval_cases j
    · exact no_normal_order_prime_sq_of_normal_sylow hp hq hpq.ne hcard hnc Q (by simpa using hm)
    · exact (Finset.mem_filter.mp hM).2 (hQ_le_of_p2q _ (by simpa using hm))
    · exact hnotq2 M hM ⟨p ^ 2, by rw [hm, mul_comm]⟩
  have himg (M) (hM : M ∈ S_out) : Nat.card (M : Subgroup G) ∈ ({1, p, q, p * q} : Finset ℕ) := by
    rcases dvd_prime_mul_prime_of_not_sq_dvd hp hq (hcard ▸ Subgroup.card_subgroup_dvd_card _)
      (hnotp2 M hM) (hnotq2 M hM) with h | h | h | h <;> simp [h]
  let S_p := S_out.filter (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G) = p)
  let S_q := S_out.filter (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G) = q)
  let S_pq :=
    S_out.filter (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G) = p * q)
  have hS1 : S_out.filter (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G) = 1) =
      {⊥} := Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_card_lt (by
      rw [show Nat.card ((⊥ : Subgroup.normalSublattice G) : Subgroup G) = 1 from
        Subgroup.card_bot, hQ_card]; nlinarith only [hq.one_lt])⟩, Subgroup.card_bot⟩,
    fun M hM ↦ Subtype.ext ((M : Subgroup G).eq_bot_iff_card.mpr (Finset.mem_filter.mp hM).2)⟩
  have hS_out_sum : ∑ M ∈ S_out, Nat.card (M : Subgroup G) =
      1 + S_p.card * p + S_q.card * q + S_pq.card * (p * q) := by
    have hp1 := hp.one_lt; have hppq := lt_mul_of_one_lt_right hp.pos hq.one_lt
    have hqpq := lt_mul_of_one_lt_left hq.pos hp1
    have hfc (d : ℕ) :
        ∑ M ∈ S_out.filter (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G) = d),
          Nat.card (M : Subgroup G) =
        (S_out.filter (fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G) = d)).card *
          d := by
      rw [Finset.sum_congr rfl fun M hM ↦ (Finset.mem_filter.mp hM).2,
        Finset.sum_const, smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (t := ({1, p, q, p * q} : Finset ℕ)) himg,
      Finset.sum_insert (by simp [hp1.ne, (hp1.trans hpq).ne, (hp1.trans hppq).ne]),
      Finset.sum_insert (by simp [hpq.ne, hppq.ne]),
      Finset.sum_insert (by simp [hqpq.ne]), Finset.sum_singleton,
      hfc 1, hfc p, hfc q, hfc (p * q), hS1, Finset.card_singleton, one_mul]; ring
  have hS_p_le : S_p.card ≤ 1 := Finset.card_le_one.mpr fun M₁ h₁ M₂ h₂ ↦ by_contra fun hne ↦
    no_normal_order_prime_sq_of_normal_sylow hp hq hpq.ne hcard hnc Q
      (card_sup_sq_of_ne_of_card_prime hp (fun h ↦ hne (Subtype.ext h))
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have hS_pq_le : S_pq.card ≤ S_q.card := by
    let f : Subgroup.normalSublattice G → Subgroup.normalSublattice G := fun M ↦
      ⟨(M : Subgroup G) ⊓ Q.toSubgroup, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
    have hinfQ_q (M) (hM : M ∈ S_pq) : Nat.card ↥((M : Subgroup G) ⊓ Q.toSubgroup) = q := by
      have hMp := (Finset.mem_filter.mp hM).2
      have hnp : ¬ p ∣ Nat.card ↥((M : Subgroup G) ⊓ Q.toSubgroup) := fun hpd ↦ hpq.ne
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp
          (hp.dvd_of_dvd_pow (hpd.trans (hQ_card ▸ Subgroup.card_dvd_of_le inf_le_right))))
      refine ((Nat.dvd_prime hq).mp ((hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left
        (hMp ▸ Subgroup.card_dvd_of_le inf_le_left))).resolve_left fun hbot ↦ ?_
      have hm := card_sup_mul_card_inf (M : Subgroup G) Q.toSubgroup
      rw [hMp, hQ_card, hbot, mul_one] at hm
      have hd : q ^ 2 * q ∣ q ^ 2 * p ^ 2 := by
        rw [mul_comm (q ^ 2) (p ^ 2), ← hcard]
        exact dvd_trans ⟨p, by rw [hm]; ring⟩
          (Subgroup.card_subgroup_dvd_card ((M : Subgroup G) ⊔ Q.toSubgroup))
      exact hpq.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left (sq_pos_of_pos hq.pos)).mp hd)))
    refine Finset.card_le_card_of_injOn f (fun M hM ↦ ?_) (fun M₁ h₁ M₂ h₂ heq ↦ ?_)
    · have hq_eq := hinfQ_q M hM
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_q, S_out, f]
      exact ⟨not_le_of_card_lt (by rw [hq_eq, hQ_card]; nlinarith only [hq.one_lt]), hq_eq⟩
    · by_contra hne
      have h1 := (Finset.mem_filter.mp h₁).2; have h2 := (Finset.mem_filter.mp h₂).2
      have hinf_eq : (M₁ : Subgroup G) ⊓ Q.toSubgroup = (M₂ : Subgroup G) ⊓ Q.toSubgroup :=
        congrArg (fun X : Subgroup.normalSublattice G ↦ (X : Subgroup G)) heq
      have hinf_ltc := h1 ▸ Subgroup.card_lt_of_lt (lt_of_le_of_ne inf_le_left fun he ↦ hne
        (Subtype.ext (Subgroup.eq_of_le_of_card_ge (le_trans (le_of_eq he.symm) inf_le_right)
          (by rw [h1, h2]))))
      obtain ⟨m, hm⟩ : q ∣ Nat.card ↥((M₁ : Subgroup G) ⊓ M₂) := hinfQ_q M₁ h₁ ▸
        Subgroup.card_dvd_of_le (le_inf inf_le_left (hinf_eq ▸ inf_le_left))
      have hm1 : m = 1 := ((Nat.dvd_prime hp).mp ((Nat.mul_dvd_mul_iff_left hq.pos).mp
        ((hm ▸ h1 ▸ Subgroup.card_dvd_of_le (inf_le_left : (M₁ : Subgroup G) ⊓ M₂ ≤ M₁)).trans
          (by rw [mul_comm])))).resolve_right fun hmp ↦ by
        rw [hm, hmp, mul_comm] at hinf_ltc; exact (lt_irrefl _) hinf_ltc
      have hsup_p2q : Nat.card ↥((M₁ : Subgroup G) ⊔ M₂) = p ^ 2 * q := mul_right_cancel₀
        hq.ne_zero (by have hmc := card_sup_mul_card_inf (M₁ : Subgroup G) (M₂ : Subgroup G)
                       rw [h1, h2, hm, hm1, mul_one] at hmc; nlinarith only [hmc])
      have hdvd := Subgroup.card_dvd_of_le (hQ_le_of_p2q _ hsup_p2q)
      rw [hQ_card, hsup_p2q, sq] at hdvd
      exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_right hq.pos).mp hdvd))).symm
  have hLeq := hL.normalSubgroupOrderSum_eq; rw [hcard, hsplit, hS_out_sum] at hLeq
  have hSq_cases : S_q.card ≤ 2 ∨ S_q.card = q + 1 := (le_or_gt S_q.card 2).imp_right fun h ↦
    card_order_q_normalSubgroups_eq_succ_of_three_le hq Q hQ_card S_q
      (fun M hM ↦ have hMc := (Finset.mem_filter.mp hM).2
        have : (M : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp M.property
        ⟨hMc, (IsPGroup.of_card (by rw [hMc, pow_one] :
          Nat.card (M : Subgroup G) = q ^ 1)).le_sylow_of_normal Q⟩)
      (fun H _ hHc ↦ by
        have hMc : Nat.card ↥(H.map Q.toSubgroup.subtype) = q := by
          rw [Subgroup.card_map_of_injective Q.toSubgroup.subtype_injective, hHc]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          not_le_of_card_lt (by rw [hMc, hQ_card]; nlinarith only [hq.one_lt])⟩, hMc⟩) h
  rcases hp.eq_two_or_odd with rfl | _
  · rcases hSq_cases with hSq2 | hSq_eq
    · have hS_eq : S_p.card * 2 + S_q.card * q + S_pq.card * (2 * q) + 1 = q ^ 2 := by
        linarith only [hLeq]
      rcases le_or_gt q 6 with hq6 | hq7
      · rcases hq.eq_two_or_odd with rfl | _; · omega
        rcases (show q = 3 ∨ q = 5 by omega) with rfl | rfl
        · obtain ⟨M₂, hM₂⟩ := Finset.card_pos.mp (by omega : 0 < S_p.card)
          obtain ⟨M₃, hM₃⟩ := Finset.card_pos.mp (by omega : 0 < S_q.card)
          have hM₂c := (Finset.mem_filter.mp hM₂).2; have hM₃c := (Finset.mem_filter.mp hM₃).2
          have hinf1 : Nat.card ↥((M₂ : Subgroup G) ⊓ M₃) = 1 := Nat.dvd_one.mp
            ((by decide : Nat.Coprime 2 3).gcd_eq_one ▸ Nat.dvd_gcd
              (hM₂c ▸ Subgroup.card_dvd_of_le inf_le_left)
              (hM₃c ▸ Subgroup.card_dvd_of_le inf_le_right))
          have hsup6 : Nat.card ↥((M₂ : Subgroup G) ⊔ M₃) = 6 := by
            have hm := card_sup_mul_card_inf (M₂ : Subgroup G) (M₃ : Subgroup G)
            rwa [hM₂c, hM₃c, hinf1, mul_one] at hm
          have : 0 < S_pq.card := Finset.card_pos.mpr ⟨⟨(M₂ : Subgroup G) ⊔ M₃,
            Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_le_of_card_lt (by rw [hsup6, hQ_card]; decide)⟩, hsup6⟩⟩; omega
        · omega
      · have h1 := Nat.mul_le_mul_right (2 * q) (hS_pq_le.trans hSq2)
        have h2 := Nat.mul_le_mul_right q hSq2; nlinarith only [hq7, hS_eq, hS_p_le, h1, h2]
    · rw [hSq_eq] at hLeq; nlinarith only [hLeq, hq.pos]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd; omega
    have hSq_le : S_q.card ≤ q + 1 := hSq_cases.elim (fun h ↦ by omega) le_of_eq
    have hexp : q ^ 2 * (1 + p + p ^ 2) + 1 + p + (q + 1) * q + (q + 1) * (p * q) =
        (p ^ 2 + 2 * p + 2) * q ^ 2 + p * q + p + q + 1 := by ring
    linarith only [hLeq, (by nlinarith only [hS_p_le] : S_p.card * p ≤ p),
      Nat.mul_le_mul_right q hSq_le, Nat.mul_le_mul_right (p * q) (hS_pq_le.trans hSq_le), hexp,
      two_mul_sq_mul_sq_gt_of_three_le hp3 hq5]

private lemma not_isLeinster_of_card_eq_prime_sq_mul_prime_sq_lt {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcard : Nat.card G = p ^ 2 * q ^ 2) : ¬ Group.IsLeinster G := by
  intro hL; have : Finite G := hL.finite
  by_cases hcomm : IsMulCommutative G
  · exact not_isLeinster_of_isMulCommutative_card_eq_prime_sq_mul_prime_sq hp hq hpq hcard hL
  · have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
    have hQ_card := card_sylow_of_mul_pow hq hp hpq.ne' (by rw [hcard, mul_comm]) Q
    by_cases hQn : Q.Normal
    · have : IsMulCommutative (G ⧸ Q.toSubgroup) := IsPGroup.isMulCommutative_of_card_eq_prime_sq
        (card_quotient_of_mul_eq (pow_ne_zero 2 hq.ne_zero) hcard hQ_card)
      have hcomm_le := commutator_le_of_isMulCommutative_quotient Q.toSubgroup
      obtain ⟨k, _, hck⟩ := (Nat.dvd_prime_pow hq).mp (hQ_card ▸ Subgroup.card_dvd_of_le hcomm_le)
      interval_cases k
      · have hbot : commutator G = ⊥ := (commutator G).eq_bot_iff_card.mpr (by simpa using hck)
        exact hcomm ⟨⟨fun a b ↦ mul_inv_eq_one.mp (by
          have hm : ⁅a, b⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hbot, Subgroup.mem_bot, commutatorElement_def] at hm
          simpa [mul_assoc, mul_inv_rev] using hm)⟩⟩
      · exact not_isLeinster_of_normal_sylow_of_card_commutator_eq_prime hp hq hpq hcard hcomm Q
          (by simpa using hck) hL
      · exact not_isLeinster_of_normal_sylow_of_commutator_eq_sylow hp hq hpq hcard hcomm Q
          (Subgroup.eq_of_le_of_card_ge hcomm_le (by rw [hck, hQ_card])) hL
    · have hnq_gt : 1 < Nat.card (Sylow q G) := by_contra fun hle ↦ by
        have := Nat.card_pos (α := Sylow q G)
        have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp (by omega)).1
        exact hQn (Sylow.normal_of_subsingleton Q)
      have hQ_idx : Q.toSubgroup.index = p ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) (by
        have hm := Q.toSubgroup.card_mul_index; rwa [hQ_card, hcard, mul_comm (p ^ 2)] at hm)
      have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
      obtain ⟨k, _, hnk⟩ := (Nat.dvd_prime_pow hp).mp (hQ_idx ▸ Q.card_dvd_index)
      interval_cases k
      · rw [pow_zero] at hnk; omega
      · rw [pow_one] at hnk; rw [hnk, Nat.ModEq, Nat.mod_eq_of_lt hpq,
          Nat.mod_eq_of_lt hq.one_lt] at hmod; exact hp.ne_one hmod
      · rw [hnk] at hmod; have h1p2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
        have hq_dvd : q ∣ (p - 1) * (p + 1) := by
          rw [← show p ^ 2 - 1 = (p - 1) * (p + 1) by zify [h1p2, hp.pos]; ring]
          exact (Nat.modEq_iff_dvd' h1p2).mp hmod.symm
        rcases hq.dvd_mul.mp hq_dvd with h1 | h2
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h1; omega
        · have := Nat.le_of_dvd (by omega) h2
          rcases hp.eq_two_or_odd with rfl | _
          · obtain rfl : q = 3 := by omega
            exact not_isLeinster_thirtySix_of_not_normal_sylow (by rw [hcard]; decide) Q hQn hL
          · have := hp.two_le; rcases hq.eq_two_or_odd with rfl | _ <;> omega

/-- No finite group of order $p^2 q^2$ ($p, q$ primes) is a Leinster group. -/
theorem not_isLeinster_of_card_eq_prime_sq_mul_prime_sq {G : Type*} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p ^ 2 * q ^ 2) :
    ¬ Group.IsLeinster G := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact not_isLeinster_of_card_eq_prime_sq_mul_prime_sq_lt hp hq hpq hcard
  · exact not_isLeinster_of_card_eq_prime_pow (k := 4) hp (by rw [hcard]; ring)
  · exact not_isLeinster_of_card_eq_prime_sq_mul_prime_sq_lt hq hp hqp (by rw [hcard, mul_comm])

end PrimeSqMulPrimeSq

end Group

/-! ### 3. Normal Subgroup Count and Order Sum of `QuaternionGroup q` (Odd Prime $q$) -/

namespace QuaternionGroup

section OddPrime

private lemma orderOf_a_two_of_prime {q : ℕ} (hq : q.Prime) :
    orderOf (a 2 : QuaternionGroup q) = q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [QuaternionGroup.orderOf_a, show (2 : ZMod (2 * q)).val = 2 by
      rw [show (2 : ZMod (2 * q)) = ((2 : ℕ) : ZMod (2 * q)) by norm_num, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by have := hq.two_le; omega)],
    Nat.gcd_eq_right (dvd_mul_right 2 q), Nat.mul_div_cancel_left q (by decide)]

private lemma commutator_a_one_xa {n : ℕ} (i : ZMod (2 * n)) :
    ⁅(a 1 : QuaternionGroup n), xa i⁆ = a 2 := by
  rw [commutatorElement_def,
    inv_eq_of_mul_eq_one_right (by rw [a_mul_a, add_neg_cancel, a_zero] :
      (a 1 : QuaternionGroup n) * a (-1) = 1),
    inv_eq_of_mul_eq_one_right (by
      rw [xa_mul_xa, show (n : ZMod (2 * n)) + (n + i) - i = (2 * n : ℕ) by push_cast; ring,
        ZMod.natCast_self, a_zero] : xa i * xa ((n : ZMod (2 * n)) + i) = 1),
    a_mul_xa, xa_mul_a, xa_mul_xa]; congr 1
  rw [show (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + i) - (i - 1 + -1) =
    ((2 * n : ℕ) : ZMod (2 * n)) + 2 by push_cast; ring, ZMod.natCast_self, zero_add]

private lemma normalSublattice_eq_of_prime_odd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (N : Subgroup.normalSublattice (QuaternionGroup q)) :
    (N : Subgroup (QuaternionGroup q)) = ⊥ ∨ (N : Subgroup (QuaternionGroup q)) =
      Subgroup.zpowers (a q) ∨ (N : Subgroup (QuaternionGroup q)) = Subgroup.zpowers (a 2) ∨
      (N : Subgroup (QuaternionGroup q)) = TauCeti.quaternionRotations q ∨
      (N : Subgroup (QuaternionGroup q)) = ⊤ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hNn : (N : Subgroup (QuaternionGroup q)).Normal :=
      Subgroup.mem_normalSublattice_iff.mp N.property
  by_cases hle : (N : Subgroup (QuaternionGroup q)) ≤ TauCeti.quaternionRotations q
  · obtain ⟨c, d, hc, hd, heq⟩ := Nat.dvd_mul.mp (QuaternionGroup.card_quaternionRotations q ▸
      Subgroup.card_dvd_of_le hle)
    rcases (Nat.dvd_prime Nat.prime_two).mp hc with hc1 | hc2 <;>
      rcases (Nat.dvd_prime hq).mp hd with hd1 | hdq
    · exact Or.inl ((N : Subgroup (QuaternionGroup q)).eq_bot_iff_card.mpr
        (by rw [← heq, hc1, hd1]))
    · have hle2 : Subgroup.zpowers (a 2 : QuaternionGroup q) ≤ TauCeti.quaternionRotations q :=
        Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 2)
      exact Or.inr (Or.inr (Or.inl (inf_of_le_left hle ▸ inf_of_le_left hle2 ▸
        Subgroup.subgroupOf_inj.mp (IsCyclic.subgroup_eq_iff_card_eq.mpr (by
          rw [Group.card_subgroupOf_le hle, Group.card_subgroupOf_le hle2, ← heq, hc1, hdq,
            one_mul, Nat.card_zpowers, orderOf_a_two_of_prime hq])))))
    · exact Or.inr (Or.inl ((QuaternionGroup.natCard_subgroup_eq_two_iff hq.ne_zero).mp
        (by rw [← heq, hc2, hd1, mul_one])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge hle
        (by rw [QuaternionGroup.card_quaternionRotations, ← heq, hc2, hdq])))))
  · rw [not_le_iff_exists_mem_notMem] at hle; obtain ⟨x, hxN, hxrot⟩ := hle
    rcases x with i | i; · exact absurd (TauCeti.a_mem_quaternionRotations i) hxrot
    have h4 : 4 ∣ Nat.card (N : Subgroup (QuaternionGroup q)) :=
      ((Subgroup.orderOf_coe (⟨xa i, hxN⟩ : _)).symm.trans (QuaternionGroup.orderOf_xa i)) ▸
        _root_.orderOf_dvd_natCard (⟨xa i, hxN⟩ : (N : Subgroup (QuaternionGroup q)))
    have ha2 : (a 2 : QuaternionGroup q) ∈ (N : Subgroup (QuaternionGroup q)) := by
      rw [← commutator_a_one_xa i, commutatorElement_def]
      exact Subgroup.mul_mem _ (hNn.conj_mem (xa i) hxN (a 1)) (Subgroup.inv_mem _ hxN)
    have hq_dvd : q ∣ Nat.card (N : Subgroup (QuaternionGroup q)) := dvd_trans (dvd_of_eq
      ((Subgroup.orderOf_coe (⟨a 2, ha2⟩ : _)).symm.trans (orderOf_a_two_of_prime hq)).symm)
      (_root_.orderOf_dvd_natCard _)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Subgroup.eq_of_le_of_card_ge le_top (by
      rw [Subgroup.card_top, QuaternionGroup.nat_card]
      exact Nat.le_of_dvd Nat.card_pos ((((Nat.prime_two.coprime_iff_not_dvd).mpr fun h ↦
        hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left
        2).mul_dvd_of_dvd_of_dvd h4 hq_dvd))))))

private lemma normalSubgroupCount_and_sum_of_prime_odd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Group.normalSubgroupCount (QuaternionGroup q) = 5 ∧
      Group.normalSubgroupOrderSum (QuaternionGroup q) = 3 + 7 * q := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let f : Fin 5 → Subgroup.normalSublattice (QuaternionGroup q) :=
    ![⊥, ⟨Subgroup.zpowers (a q), Subgroup.mem_normalSublattice_iff.mpr (normal_zpowers_a_n q)⟩,
      ⟨Subgroup.zpowers (a 2), Subgroup.mem_normalSublattice_iff.mpr
        (commutator_eq_zpowers_a_two q ▸ inferInstance)⟩,
      ⟨TauCeti.quaternionRotations q, Subgroup.mem_normalSublattice_iff.mpr
        (TauCeti.quaternionRotations_normal q)⟩, ⊤]
  let c : Fin 5 → ℕ := ![1, 2, q, 2 * q, 4 * q]
  have hc (i : Fin 5) : Nat.card (f i : Subgroup (QuaternionGroup q)) = c i := by
    fin_cases i <;> [exact Subgroup.card_bot;
      exact (natCard_subgroup_eq_two_iff hq.ne_zero).mpr rfl;
      simpa [f, c] using (Nat.card_zpowers (a 2 : QuaternionGroup q)).trans
        (orderOf_a_two_of_prime hq);
      exact card_quaternionRotations q;
      simpa [f, c, Subgroup.card_top] using nat_card (n := q)]
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hinj : Function.Injective f := fun i j h ↦ by
    have hcij : c i = c j := by rw [← hc i, ← hc j, h]
    fin_cases i <;> fin_cases j <;> simp [c] at hcij <;> first | rfl | omega
  have hsurj : Function.Surjective f := fun N ↦ by
    rcases normalSublattice_eq_of_prime_odd hq hq2 N with h | h | h | h | h <;>
      [exact ⟨0, Subtype.ext h.symm⟩; exact ⟨1, Subtype.ext h.symm⟩; exact ⟨2, Subtype.ext h.symm⟩;
       exact ⟨3, Subtype.ext h.symm⟩; exact ⟨4, Subtype.ext h.symm⟩]
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨by rw [Group.normalSubgroupCount_def, Nat.card_congr e.symm, Nat.card_eq_fintype_card,
      Fintype.card_fin], ?_⟩
  rw [Group.normalSubgroupOrderSum_eq_sum, (Fintype.sum_equiv e (fun i ↦ c i)
      (fun N ↦ Nat.card (N : Subgroup (QuaternionGroup q))) (fun i ↦ (hc i).symm)).symm,
    Fin.sum_univ_five]; simp [c]; ring

/-- For an odd prime $q$, the normal subgroup count of `QuaternionGroup q` is $5$. -/
theorem normalSubgroupCount_of_prime_odd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Group.normalSubgroupCount (QuaternionGroup q) = 5 :=
  (normalSubgroupCount_and_sum_of_prime_odd hq hq2).1

/-- For an odd prime $q$, the normal subgroup order sum of `QuaternionGroup q` is $3 + 7q$. -/
theorem normalSubgroupOrderSum_of_prime_odd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Group.normalSubgroupOrderSum (QuaternionGroup q) = 3 + 7 * q :=
  (normalSubgroupCount_and_sum_of_prime_odd hq hq2).2

end OddPrime

end QuaternionGroup

/-! ### 4. The Canonical Leinster Group of Order $56$ and Classification of Order $p^3 q$ -/

namespace Group

section LeinsterFiftySix

/-- Action homomorphism from `Multiplicative (ZMod 8)` to `MulAut (Multiplicative (ZMod 7))`
sending odd residue classes modulo $8$ to inversion and even residue classes to the identity. -/
@[expose] def leinsterFiftySixHom :
    Multiplicative (ZMod 8) →* MulAut (Multiplicative (ZMod 7)) where
  toFun g := if (Multiplicative.toAdd g).val % 2 = 0 then 1
    else MulEquiv.inv (Multiplicative (ZMod 7))
  map_one' := ite_eq_left_iff.mpr fun h ↦
    absurd (by decide : (Multiplicative.toAdd (1 : Multiplicative (ZMod 8))).val % 2 = 0) h
  map_mul' x y := DFunLike.ext _ _ fun z ↦ by
    have hsum : (Multiplicative.toAdd (x * y)).val % 2 =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % 2 := by
      rw [toAdd_mul, ZMod.val_add, Nat.mod_mod_of_dvd _ (by decide)]
    rw [MulAut.mul_apply]; split_ifs with hxy hx hy <;>
      first | rfl | exact (inv_inv z).symm | omega

/-- Formula for `Group.leinsterFiftySixHom` at any element of `Multiplicative (ZMod 8)`. -/
theorem leinsterFiftySixHom_def (g : Multiplicative (ZMod 8)) :
    leinsterFiftySixHom g = if (Multiplicative.toAdd g).val % 2 = 0 then 1
      else MulEquiv.inv (Multiplicative (ZMod 7)) := rfl

/-- Evaluation formula for `Group.leinsterFiftySixHom g x`. -/
@[simp, grind =] theorem leinsterFiftySixHom_apply (g : Multiplicative (ZMod 8))
    (x : Multiplicative (ZMod 7)) :
    leinsterFiftySixHom g x = if (Multiplicative.toAdd g).val % 2 = 0 then x else x⁻¹ := by
  rw [leinsterFiftySixHom_def]; split_ifs <;> rfl

/-- The canonical Leinster group $C_7 \rtimes C_8$ of order $56$, where a generator of $C_8$ acts
on $C_7$ by inversion. -/
abbrev leinsterFiftySix : Type :=
  Multiplicative (ZMod 7) ⋊[leinsterFiftySixHom] Multiplicative (ZMod 8)

/-- The cardinality of `Group.leinsterFiftySix` is $56$. -/
theorem card_leinsterFiftySix : Nat.card leinsterFiftySix = 56 := by
  rw [SemidirectProduct.card, Nat.card_congr (Multiplicative.toAdd (α := ZMod 7)),
    Nat.card_congr (Multiplicative.toAdd (α := ZMod 8)), Nat.card_zmod, Nat.card_zmod]

private lemma normalSubgroupCount_and_sum_leinsterFiftySix :
    normalSubgroupCount leinsterFiftySix = 7 ∧ normalSubgroupOrderSum leinsterFiftySix = 112 := by
  classical
  have : Finite leinsterFiftySix := Nat.finite_of_card_ne_zero (card_leinsterFiftySix ▸ by decide)
  let A : Subgroup leinsterFiftySix :=
    (SemidirectProduct.inl : Multiplicative (ZMod 7) →* leinsterFiftySix).range
  have hA_eq : A = SemidirectProduct.rightHom.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have hAn : A.Normal := hA_eq ▸ MonoidHom.normal_ker _
  have hA_card : Nat.card A = 7 := by
    rw [show A = Subgroup.map SemidirectProduct.inl ⊤ from MonoidHom.range_eq_map _,
      Subgroup.card_map_of_injective SemidirectProduct.inl_injective, Subgroup.card_top,
      Nat.card_congr (Multiplicative.toAdd (α := ZMod 7)), Nat.card_zmod]
  have hGA : (leinsterFiftySix ⧸ A) ≃* Multiplicative (ZMod 8) :=
    (QuotientGroup.quotientMulEquivOfEq hA_eq).trans (QuotientGroup.quotientKerEquivOfSurjective
      SemidirectProduct.rightHom fun y ↦
        ⟨SemidirectProduct.inr y, SemidirectProduct.rightHom_inr y⟩)
  let _ := fintypeNormalSublattice leinsterFiftySix
  have hcyc8 : normalSubgroupCount (leinsterFiftySix ⧸ A) = 4 ∧
      normalSubgroupOrderSum (leinsterFiftySix ⧸ A) = 15 := by
    have hc := normalSubgroupCount_and_sum_of_isCyclic (H := Multiplicative (ZMod 8))
    rw [normalSubgroupCount_congr hGA, normalSubgroupOrderSum_congr hGA, hc.1, hc.2,
      Nat.card_congr (Multiplicative.toAdd (α := ZMod 8)), Nat.card_zmod]; decide
  have h_even_mem (u : Multiplicative (ZMod 8)) (h1 : leinsterFiftySixHom u
      (Multiplicative.ofAdd (1 : ZMod 7)) = Multiplicative.ofAdd (1 : ZMod 7)) :
      leinsterFiftySixHom u = 1 ∧ u ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 8)) := by
    have he : (Multiplicative.toAdd u).val % 2 = 0 := by
      rw [leinsterFiftySixHom_apply] at h1; split_ifs at h1 with h; · exact h
      exact absurd (congrArg Multiplicative.toAdd h1) (by rw [toAdd_inv, toAdd_ofAdd]; decide)
    refine ⟨DFunLike.ext _ _ fun z ↦ by
        rw [leinsterFiftySixHom_apply, MulAut.one_apply, ite_eq_left_iff.mpr fun h ↦ absurd he h],
      Subgroup.mem_zpowers_iff.mpr ⟨(((Multiplicative.toAdd u).val / 2 : ℕ) : ℤ),
        Multiplicative.toAdd.injective (by
          rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_comm,
            show (2 : ZMod 8) = ((2 : ℕ) : ZMod 8) by norm_num, ← Nat.cast_mul,
            show 2 * ((Multiplicative.toAdd u).val / 2) = (Multiplicative.toAdd u).val by omega,
            ZMod.natCast_zmod_val])⟩⟩
  let z₂ : leinsterFiftySix := SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 8))
  let C : Subgroup leinsterFiftySix := Subgroup.zpowers z₂
  have : IsCyclic C := isCyclic_zpowers z₂
  have hC_card : Nat.card C = 4 := by
    rw [Nat.card_zpowers, orderOf_injective _ SemidirectProduct.inr_injective,
      orderOf_ofAdd_eq_addOrderOf, show (2 : ZMod 8) = ((2 : ℕ) : ZMod 8) by norm_num,
      ZMod.addOrderOf_coe 2 (by decide)]; decide
  have hcomm_ker (k : Multiplicative (ZMod 8)) (hk : leinsterFiftySixHom k = 1)
      (a : Multiplicative (ZMod 7)) : Commute (SemidirectProduct.inl a : leinsterFiftySix)
        (SemidirectProduct.inr k : leinsterFiftySix) := eq_mul_inv_iff_mul_eq.mp (by
    have h := SemidirectProduct.inl_aut (φ := leinsterFiftySixHom) k a
    rwa [hk, MulAut.one_apply, map_inv] at h)
  have hC_Z : C ≤ Subgroup.center leinsterFiftySix := Subgroup.zpowers_le.mpr
    (Subgroup.mem_center_iff.mpr fun g ↦ by
      have h2 := (h_even_mem (Multiplicative.ofAdd (2 : ZMod 8))
        (by rw [leinsterFiftySixHom_apply, toAdd_ofAdd]; decide)).1
      dsimp only [z₂]; rw [← SemidirectProduct.inl_left_mul_inr_right g]
      exact ((hcomm_ker _ h2 g.left).symm.mul_right (by
        rw [commute_iff_eq, ← map_mul, mul_comm _ g.right, map_mul])).symm.eq)
  have h_le_C (M : Subgroup.normalSublattice leinsterFiftySix)
      (hnot : ¬ A ≤ (M : Subgroup leinsterFiftySix)) : (M : Subgroup leinsterFiftySix) ≤ C :=
    fun x hxM ↦ by
      have : (M : Subgroup leinsterFiftySix).Normal :=
          Subgroup.mem_normalSublattice_iff.mp M.property
      have hinf_bot := inf_eq_bot_of_not_le_of_prime_card (by decide : Nat.Prime 7) hnot hA_card
      have hl := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_iff.mp
        (le_centralizer_of_inf_eq_bot (M : Subgroup leinsterFiftySix) A hinf_bot hxM)
        (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))) ⟨_, rfl⟩)
      change Multiplicative.ofAdd (1 : ZMod 7) * leinsterFiftySixHom 1 x.left =
        x.left * leinsterFiftySixHom x.right (Multiplicative.ofAdd (1 : ZMod 7)) at hl
      rw [leinsterFiftySixHom.map_one, MulAut.one_apply, mul_comm _ x.left] at hl
      obtain ⟨hker_r, k, hk⟩ := And.imp_right Subgroup.mem_zpowers_iff.mp
        (h_even_mem x.right (mul_left_cancel hl.symm))
      have hxr4 : x.right ^ 4 = 1 := by
        rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          show (Multiplicative.ofAdd (2 : ZMod 8)) ^ 4 = 1 by decide, one_zpow]
      have hx4 : x ^ 4 = SemidirectProduct.inl (x.left ^ 4) := by
        conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
        rw [(hcomm_ker _ hker_r x.left).mul_pow, ← map_pow, ← map_pow, hxr4, map_one, mul_one]
      have h4 : x.left ^ 4 = 1 := SemidirectProduct.inl_injective (by
        have hb : x ^ 4 ∈ (M : Subgroup leinsterFiftySix) ⊓ A :=
          ⟨Subgroup.pow_mem _ hxM 4, hx4 ▸ ⟨_, rfl⟩⟩
        rwa [hinf_bot, Subgroup.mem_bot, hx4] at hb)
      have h7 : x.left ^ 7 = 1 := Multiplicative.toAdd.injective
        (by rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one])
      rw [← SemidirectProduct.inl_left_mul_inr_right x,
        show x.left = (x.left ^ 4) ^ 2 * (x.left ^ 7)⁻¹ by group, h4, h7,
        one_pow, inv_one, mul_one, map_one, one_mul, ← hk, map_zpow]
      exact Subgroup.zpow_mem_zpowers z₂ k
  have hnotAC := not_le_of_card_lt (by rw [hA_card, hC_card]; decide : Nat.card C < Nat.card A)
  obtain ⟨hcnt, hsum⟩ := normalSubgroupCount_and_sum_split_center A C hC_Z hnotAC h_le_C
  have hC_sc : normalSubgroupCount C = 3 ∧ normalSubgroupOrderSum C = 7 := by
    have hcycC := normalSubgroupCount_and_sum_of_isCyclic (H := C)
    rw [hC_card, show (4 : ℕ).divisors = {1, 2, 4} by decide] at hcycC; simpa using hcycC
  exact ⟨by rw [hcnt, hcyc8.1, hC_sc.1], by rw [hsum, hA_card, hcyc8.2, hC_sc.2]⟩

/-- `Group.leinsterFiftySix` has exactly $7$ normal subgroups. -/
theorem normalSubgroupCount_leinsterFiftySix : normalSubgroupCount leinsterFiftySix = 7 :=
  normalSubgroupCount_and_sum_leinsterFiftySix.1

/-- The sum of the orders of all normal subgroups of `Group.leinsterFiftySix` is $112$. -/
theorem normalSubgroupOrderSum_leinsterFiftySix : normalSubgroupOrderSum leinsterFiftySix = 112 :=
  normalSubgroupCount_and_sum_leinsterFiftySix.2

/-- `Group.leinsterFiftySix` ($C_7 \rtimes C_8$) is a Leinster group. -/
theorem isLeinster_leinsterFiftySix : Group.IsLeinster leinsterFiftySix := by
  have : Finite leinsterFiftySix := Nat.finite_of_card_ne_zero (card_leinsterFiftySix ▸ by decide)
  rw [isLeinster_iff, normalSubgroupOrderSum_leinsterFiftySix, card_leinsterFiftySix]

end LeinsterFiftySix

section PrimeCubeMulPrime

private lemma normal_sylow_of_isLeinster_of_card_eq_prime_cube_mul_prime {G : Type*} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p ^ 3 * q)
    (hL : Group.IsLeinster G) (Q : Sylow q G) : Q.Normal := by
  classical
  have : Finite G := hL.finite; have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hQ_card : Nat.card Q = q := by
    simpa using card_sylow_of_mul_pow hq hp hpq.symm (k := 1) (m := 3)
      (by rw [hcard, pow_one, mul_comm]) Q
  by_contra hQn
  have hdvd_p (N : Subgroup.normalSublattice G) (hNne : N ≠ ⊥) :
      p ∣ Nat.card (N : Subgroup G) := by
    have : (N : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp N.property
    obtain ⟨a, b, ha, hb, heq⟩ := Nat.dvd_mul.mp (hcard ▸ Subgroup.card_subgroup_dvd_card _)
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    rcases i with _ | i
    · rw [pow_zero, one_mul] at heq
      rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
      · exact absurd (Subtype.ext ((N : Subgroup G).eq_bot_iff_card.mpr heq.symm)) hNne
      · exact absurd ((Subgroup.eq_of_le_of_card_ge ((IsPGroup.of_card (n := 1)
          (by rw [← heq, pow_one])).le_sylow_of_normal Q) (by rw [← heq, hQ_card])) ▸ ‹_›) hQn
    · rw [← heq, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right p _) b
  let _ := fintypeNormalSublattice G
  have hsum := hL.normalSubgroupOrderSum_eq
  rw [normalSubgroupOrderSum_eq_sum, ← Finset.add_sum_erase Finset.univ
    (fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G)) (Finset.mem_univ ⊥),
    show Nat.card ((⊥ : Subgroup.normalSublattice G) : Subgroup G) = 1 from Subgroup.card_bot]
    at hsum
  have hdvd_rhs : p ∣ 2 * Nat.card G := hcard ▸ ⟨2 * p ^ 2 * q, by ring⟩
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left (Finset.dvd_sum fun N hN ↦
    hdvd_p N (Finset.mem_erase.mp hN).1)).mp (hsum ▸ hdvd_rhs)))

private lemma not_isMulCommutative_of_isLeinster_of_card_eq_prime_cube_mul_prime {G : Type*}
    [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p ^ 3 * q) (hL : Group.IsLeinster G) : ¬ IsMulCommutative G := by
  intro _; have : Finite G := hL.finite
  have hdiv := (Nat.perfect_iff_sum_divisors_eq_two_mul (mul_pos (pow_pos hp.pos 3) hq.pos)).mp
    (hcard ▸ (isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).2)
  rw [(((Nat.coprime_primes hp hq).mpr hpq).pow_left 3).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, show q = q ^ 1 by ring, Nat.sum_divisors_prime_pow hq] at hdiv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hdiv
  rcases hp.eq_two_or_odd with rfl | _
  · exact absurd ((show q = 15 by linarith) ▸ hq) (by decide)
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases hq.eq_two_or_odd with rfl | _
    · have : 5 ≤ p := by rcases eq_or_ne p 3 with rfl | _ <;> omega
      linarith [show 3 * (1 + p + p ^ 2 + p ^ 3) < 4 * p ^ 3 by nlinarith]
    · rcases eq_or_ne q 3 with rfl | _
      · have : 5 ≤ p := by omega
        nlinarith [show 4 * (1 + p + p ^ 2 + p ^ 3) < 6 * p ^ 3 by nlinarith [pow_pos hp.pos 3]]
      · have : 5 ≤ q := by have := hq.two_le; omega
        have := Nat.mul_le_mul (by nlinarith : 27 * (1 + p + p ^ 2 + p ^ 3) ≤ 40 * p ^ 3)
          (by omega : 5 * (1 + q) ≤ 6 * q); nlinarith

/-- Any Leinster group of order $p^3 q$ ($p, q$ primes) is isomorphic to `Group.leinsterFiftySix`
($C_7 \rtimes C_8$). -/
theorem isMulEquiv_leinsterFiftySix_of_isLeinster_of_card_eq_prime_cube_mul_prime
    {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p ^ 3 * q) (hL : Group.IsLeinster G) :
    Nonempty (G ≃* Group.leinsterFiftySix) := by
  classical
  have : Finite G := hL.finite; have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hpq : p ≠ q := fun h ↦
    not_isLeinster_of_card_eq_prime_pow (k := 4) hp (by rw [hcard, h]; ring) hL
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have : Q.Normal := normal_sylow_of_isLeinster_of_card_eq_prime_cube_mul_prime hp hq hpq hcard hL Q
  have hQ_card : Nat.card Q = q := by
    simpa using card_sylow_of_mul_pow hq hp hpq.symm (k := 1) (m := 3)
      (by rw [hcard, pow_one, mul_comm]) Q
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_prime_cube_mul_prime hp hq hpq hcard hL
  let H := G ⧸ Q.toSubgroup
  have hH_card : Nat.card H = p ^ 3 := card_quotient_of_mul_eq hq.ne_zero (by rw [hcard]) hQ_card
  have hH_cyc : IsCyclic H := by
    let π := (QuotientGroup.mk' (commutator H)).comp (QuotientGroup.mk' Q.toSubgroup)
    have heπ := QuotientGroup.quotientKerEquivOfSurjective π
      ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _))
    have : IsMulCommutative (G ⧸ π.ker) :=
      ⟨⟨fun u v ↦ heπ.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
    have := isCyclic_quotient_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le π.ker
    exact (IsPGroup.of_card hH_card).isCyclic_of_isCyclic_quotient_commutator
      (isCyclic_of_surjective heπ heπ.surjective)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hP_card : Nat.card P = p ^ 3 :=
    card_sylow_of_mul_pow hp hq hpq (k := 3) (m := 1) (by rw [hcard, pow_one]) P
  have hPQ_inf : P.toSubgroup ⊓ Q.toSubgroup = ⊥ :=
    (P.toSubgroup ⊓ Q.toSubgroup).eq_bot_iff_card.mpr (Nat.dvd_one.mp
      ((((by rw [hP_card, hQ_card]; exact ((Nat.coprime_primes hp hq).mpr hpq).pow_left 3 :
        Nat.Coprime (Nat.card P) (Nat.card Q)).gcd_eq_one) ▸ Nat.dvd_gcd
          (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right))))
  have hQP_sup : Q.toSubgroup ⊔ P.toSubgroup = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    have hm := card_sup_mul_card_inf P.toSubgroup Q.toSubgroup
    rw [sup_comm, hPQ_inf, Subgroup.card_bot, mul_one, hP_card, hQ_card] at hm
    rw [Subgroup.card_top, hcard, hm])
  let fPH : P →* H := (QuotientGroup.mk' Q.toSubgroup).comp P.toSubgroup.subtype
  have hfPH_inj : Function.Injective fPH := (MonoidHom.ker_eq_bot_iff fPH).mp (by
    ext ⟨x, hx⟩; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_bot, Subtype.ext_iff,
      Subgroup.coe_one]
    exact ⟨fun hxQ ↦ Subgroup.mem_bot.mp (hPQ_inf ▸ ⟨hx, hxQ⟩), fun h ↦ h ▸ Subgroup.one_mem _⟩)
  let ePH := MulEquiv.ofBijective fPH
    ((Nat.bijective_iff_injective_and_card fPH).mpr ⟨hfPH_inj, by rw [hP_card, hH_card]⟩)
  have hP_cyc : IsCyclic P := isCyclic_of_surjective ePH.symm ePH.symm.surjective
  have : IsMulCommutative P := hP_cyc.isMulCommutative
  have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card
  have : IsMulCommutative Q := hQ_cyc.isMulCommutative
  let C : Subgroup G := Subgroup.centralizer (Q.toSubgroup : Set G)
  let P₀ : Subgroup G := C ⊓ P.toSubgroup
  have hsplit_g (g : G) : ∃ y ∈ Q.toSubgroup, ∃ z ∈ P.toSubgroup, y * z = g :=
    Subgroup.mem_sup_of_normal_left.mp (hQP_sup ▸ Subgroup.mem_top g)
  have hP₀_Z : P₀ ≤ Subgroup.center G := fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦ by
    obtain ⟨y, hyQ, z, hzP, rfl⟩ := hsplit_g g
    have hxz : x * z = z * x := congrArg Subtype.val (mul_comm' (⟨x, hx.2⟩ : P) ⟨z, hzP⟩)
    rw [mul_assoc, ← hxz, ← mul_assoc, Subgroup.mem_centralizer_iff.mp hx.1 y hyQ, mul_assoc]
  have hP₀_lt : P₀ < P.toSubgroup := lt_of_le_of_ne inf_le_right fun he ↦ hnc ⟨⟨fun u v ↦ by
    have hP_le_C : P.toSubgroup ≤ C := he ▸ inf_le_left
    obtain ⟨y₁, hy₁, z₁, hz₁, rfl⟩ := hsplit_g u; obtain ⟨y₂, hy₂, z₂, hz₂, rfl⟩ := hsplit_g v
    have h1 : Commute y₁ y₂ := Subtype.ext_iff.mp (mul_comm' (⟨y₁, hy₁⟩ : Q) ⟨y₂, hy₂⟩)
    have h2 : Commute z₁ z₂ := Subtype.ext_iff.mp (mul_comm' (⟨z₁, hz₁⟩ : P) ⟨z₂, hz₂⟩)
    have h3 : Commute y₁ z₂ := Subgroup.mem_centralizer_iff.mp (hP_le_C hz₂) y₁ hy₁
    have h4 : Commute z₁ y₂ := (Subgroup.mem_centralizer_iff.mp (hP_le_C hz₁) y₂ hy₂).symm
    exact ((h1.mul_right h3).mul_left (h4.mul_right h2)).eq⟩⟩
  obtain ⟨r, _, hP₀_card⟩ := (Nat.dvd_prime_pow hp).mp
    (hP_card ▸ Subgroup.card_dvd_of_le (inf_le_right : P₀ ≤ P.toSubgroup))
  change Nat.card P₀ = p ^ r at hP₀_card
  have hr3 : r < 3 := by_contra fun hge ↦ (Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ r)).not_gt
    (hP₀_card ▸ hP_card ▸ Subgroup.card_lt_of_lt hP₀_lt)
  have : IsCyclic P₀ := Subgroup.isCyclic_of_le (inf_le_right : P₀ ≤ P.toSubgroup)
  have h_le_P₀ (M : Subgroup.normalSublattice G) (hnot : ¬ Q.toSubgroup ≤ (M : Subgroup G)) :
      (M : Subgroup G) ≤ P₀ := by
    have : (M : Subgroup G).Normal := Subgroup.mem_normalSublattice_iff.mp M.property
    have hnq : ¬ q ∣ Nat.card (M : Subgroup G) := fun hqm ↦ by
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqm
      have hMy_c : Nat.card (Subgroup.zpowers (y : G)) = q := by
        rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy]
      obtain ⟨Q₁, hQ₁⟩ := (IsPGroup.of_card (n := 1) (by rw [hMy_c, pow_one])).exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q Q₁; rw [Sylow.smul_eq_of_normal] at hg
      exact hnot ((Subgroup.eq_of_le_of_card_ge (hg ▸ hQ₁) (by rw [hMy_c, hQ_card])) ▸
        Subgroup.zpowers_le.mpr y.property)
    obtain ⟨k, _, hmk⟩ := (Nat.dvd_prime_pow hp).mp ((hq.coprime_iff_not_dvd.mpr
      hnq).symm.dvd_of_dvd_mul_right (hcard ▸ Subgroup.card_subgroup_dvd_card _))
    exact le_inf (le_centralizer_of_inf_eq_bot (M : Subgroup G) Q.toSubgroup
      (inf_eq_bot_of_not_le_of_prime_card hq hnot hQ_card))
      ((IsPGroup.of_card hmk).le_sylow_of_normal P)
  let _ := fintypeNormalSublattice G
  have hnotQP₀ : ¬ Q.toSubgroup ≤ P₀ := fun hle ↦ hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (hQ_card ▸ hP₀_card ▸ Subgroup.card_dvd_of_le hle)))
  have hsum := (normalSubgroupCount_and_sum_split_center Q.toSubgroup P₀ hP₀_Z hnotQP₀ h_le_P₀).2
  rw [hL.normalSubgroupOrderSum_eq, hQ_card,
    (normalSubgroupCount_and_sum_of_isCyclic (H := G ⧸ Q.toSubgroup)).2,
    (normalSubgroupCount_and_sum_of_isCyclic (H := P₀)).2, hH_card, hP₀_card,
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, hcard,
    show ∑ i ∈ Finset.range 4, p ^ i = 1 + p + p ^ 2 + p ^ 3 by simp [Finset.sum_range_succ]]
    at hsum
  have hr_sum_le : ∑ i ∈ Finset.range (r + 1), p ^ i ≤ 1 + p + p ^ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono hr3)).trans (by simp [Finset.sum_range_succ])
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd with rfl | _; · rfl
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have := hq.two_le; nlinarith [show 2 * (1 + p + p ^ 2) < p ^ 3 by nlinarith]
  subst hp2
  have hq_eq : q = ∑ i ∈ Finset.range (r + 1), 2 ^ i := by linarith only [hsum]
  obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_generator (α := Q); let a : G := a₀
  obtain ⟨x₀, hx₀⟩ := IsCyclic.exists_generator (α := P); let x : G := x₀
  have hQa := zpowers_coe_eq_of_forall_mem_zpowers Q.toSubgroup ha₀
  have hPx := zpowers_coe_eq_of_forall_mem_zpowers P.toSubgroup hx₀
  have ha_ord : orderOf a = q := by rw [← Nat.card_zpowers, hQa, hQ_card]
  have hx_ord : orderOf x = 8 := by rw [← Nat.card_zpowers, hPx, hP_card]; norm_num
  have hx2_ord : orderOf (x ^ 2) = 4 := by rw [orderOf_pow' x (by decide), hx_ord]; decide
  have hcentral_a (w : G) (hw : w * a * w⁻¹ = a) : w ∈ C := Subgroup.mem_centralizer_iff.mpr
    fun y hy ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hQa ▸ hy)
      exact ((show Commute a w from eq_mul_inv_iff_mul_eq.mp hw.symm).zpow_left k).eq
  obtain ⟨k₀, hk₀⟩ :=
    Subgroup.mem_zpowers_iff.mp (ha₀ ⟨x * a * x⁻¹, ‹Q.Normal›.conj_mem a a₀.property x⟩)
  let m : ℕ := (k₀ % (q : ℤ)).toNat
  have hm_cast : (m : ℤ) = k₀ % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k₀ (Nat.cast_ne_zero.mpr hq.ne_zero))
  have hm_lt : m < q := by have := Int.emod_lt_of_pos k₀ (Nat.cast_pos.mpr hq.pos); omega
  have hconj_m : x * a * x⁻¹ = a ^ m := by
    have h1 : a ^ k₀ = x * a * x⁻¹ := congrArg Subtype.val hk₀
    have haq : a ^ (q : ℤ) = 1 := by rw [zpow_natCast, ← ha_ord, pow_orderOf_eq_one]
    rw [← h1, ← Int.mul_ediv_add_emod k₀ q, zpow_add, zpow_mul, haq, one_zpow, one_mul,
      ← hm_cast, zpow_natCast]
  have hx2_conj_m : x ^ 2 * a * (x ^ 2)⁻¹ = a ^ (m * m) := by
    rw [show x ^ 2 * a * (x ^ 2)⁻¹ = (MulAut.conj x) (x * a * x⁻¹) by
        rw [sq, mul_inv_rev]; simp [MulAut.conj_apply, mul_assoc],
      hconj_m, map_pow]; change (x * a * x⁻¹) ^ m = _; rw [hconj_m, ← pow_mul]
  have hr2 : r = 2 := by
    interval_cases r
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero] at hq_eq
      exact absurd hq_eq hq.ne_one
    · have hq3 : q = 3 := by simp [Finset.sum_range_succ] at hq_eq; omega
      subst hq3
      have hx2_a : x ^ 2 * a * (x ^ 2)⁻¹ = a := by
        interval_cases m
        · exact absurd (by simpa [pow_zero] using hconj_m : a = 1)
            fun h ↦ by simp [h] at ha_ord
        · rw [hx2_conj_m]; simp
        · rw [hx2_conj_m, show (2 * 2 : ℕ) = 3 + 1 by decide, pow_add, ← ha_ord,
            pow_orderOf_eq_one, one_mul, pow_one]
      have hdvd4 : 4 ∣ Nat.card P₀ := by
        rw [← hx2_ord, ← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le
          (Subgroup.zpowers_le.mpr ⟨hcentral_a _ hx2_a, Subgroup.pow_mem _ x₀.property 2⟩)
      rw [hP₀_card] at hdvd4; revert hdvd4; decide
    · rfl
  subst hr2; have hq7 : q = 7 := by simp [Finset.sum_range_succ] at hq_eq; omega
  subst hq7
  have hP₀_sub : P₀.subgroupOf P.toSubgroup = Subgroup.zpowers (x₀ ^ 2) :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by
      rw [card_subgroupOf_le (inf_le_right : P₀ ≤ P.toSubgroup), hP₀_card, Nat.card_zpowers,
        ← Subgroup.orderOf_coe (x₀ ^ 2), Subgroup.coe_pow, hx2_ord]; decide)
  have hx2_a : x ^ 2 * a * (x ^ 2)⁻¹ = a := by
    have hx2_P₀ := Subgroup.mem_subgroupOf.mp (hP₀_sub ▸ Subgroup.mem_zpowers (x₀ ^ 2))
    rw [Subgroup.coe_pow] at hx2_P₀
    rw [← Subgroup.mem_centralizer_iff.mp hx2_P₀.1 a a₀.property, mul_inv_cancel_right]
  have hx_not_a : x * a * x⁻¹ ≠ a := fun hxa ↦
    hP₀_lt.not_ge (hPx ▸ Subgroup.zpowers_le.mpr ⟨hcentral_a _ hxa, x₀.property⟩)
  have hmod7 : m * m ≡ 1 [MOD 7] := by
    have hp1 : a ^ (m * m) = a ^ 1 := by rw [← hx2_conj_m, hx2_a, pow_one]
    rwa [pow_eq_pow_iff_modEq, ha_ord] at hp1
  have hm6 : m = 6 := by
    interval_cases m <;>
      first
      | exact absurd hmod7 (by decide)
      | (exfalso; rw [pow_one] at hconj_m; exact hx_not_a hconj_m)
      | rfl
  have hconj_xa : x * a * x⁻¹ = a⁻¹ := (hm6 ▸ hconj_m).trans (eq_inv_of_mul_eq_one_left
    (by rw [← pow_succ, show (6 + 1 : ℕ) = 7 by decide, ← ha_ord, pow_orderOf_eq_one]))
  let fA : Multiplicative (ZMod 7) →* G :=
    Q.toSubgroup.subtype.comp (zmodMulEquivOfGenerator ha₀ hQ_card).toMonoidHom
  let fP : Multiplicative (ZMod 8) →* G :=
    P.toSubgroup.subtype.comp (zmodMulEquivOfGenerator hx₀ hP_card).toMonoidHom
  have hfA1 : fA (Multiplicative.ofAdd (1 : ZMod 7)) = a := by
    simp [fA, zmodMulEquivOfGenerator_apply_ofAdd_one]; rfl
  have hfP1 : fP (Multiplicative.ofAdd (1 : ZMod 8)) = x := by
    simp [fP, zmodMulEquivOfGenerator_apply_ofAdd_one]; rfl
  have hconj_n (n : ℕ) : x ^ n * a * (x ^ n)⁻¹ = if n % 2 = 0 then a else a⁻¹ := by
    induction n with | zero => simp | succ n ih =>
    rw [show x ^ (n + 1) * a * (x ^ (n + 1))⁻¹ = x * (x ^ n * a * (x ^ n)⁻¹) * x⁻¹ by
      rw [pow_succ', mul_inv_rev]; simp only [mul_assoc], ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod, hconj_xa,
      show x * a⁻¹ * x⁻¹ = a by
        rw [show x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ by group, hconj_xa, inv_inv]]
  have hz_pow {k : ℕ} [NeZero k] (z : Multiplicative (ZMod k)) :
      z = (Multiplicative.ofAdd (1 : ZMod k)) ^ (Multiplicative.toAdd z).val :=
    Multiplicative.toAdd.injective
      (by rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
  have hcompat : ∀ b : Multiplicative (ZMod 8),
      fA.comp (leinsterFiftySixHom b).toMonoidHom = (MulAut.conj (fP b)).toMonoidHom.comp fA :=
    fun b ↦ MonoidHom.ext fun y ↦ by
      change fA ((leinsterFiftySixHom b) y) = MulAut.conj (fP b) (fA y)
      rw [hz_pow y]; simp only [map_pow]; congr 1; rw [leinsterFiftySixHom_apply]
      conv_rhs => rw [MulAut.conj_apply, hz_pow b, map_pow, hfP1, hfA1, hconj_n]
      split_ifs <;> simp [hfA1]
  let φ : leinsterFiftySix →* G := SemidirectProduct.lift fA fP hcompat
  have hφ_surj : Function.Surjective φ := MonoidHom.range_eq_top.mp (Subgroup.eq_of_le_of_card_ge
    le_top (Subgroup.card_le_of_le (hQP_sup ▸ sup_le
      (hQa ▸ Subgroup.zpowers_le.mpr ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7)),
        by simp [φ, SemidirectProduct.lift_inl, hfA1]; rfl⟩)
      (hPx ▸ Subgroup.zpowers_le.mpr ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 8)),
        by simp [φ, SemidirectProduct.lift_inr, hfP1]; rfl⟩))))
  have : Finite leinsterFiftySix := Nat.finite_of_card_ne_zero (card_leinsterFiftySix ▸ by decide)
  exact ⟨(MulEquiv.ofBijective φ ((Nat.bijective_iff_surjective_and_card φ).mpr
    ⟨hφ_surj, by rw [card_leinsterFiftySix, hcard]; norm_num⟩)).symm⟩

end PrimeCubeMulPrime

end Group
