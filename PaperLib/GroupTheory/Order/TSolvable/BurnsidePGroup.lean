module

public import PaperLib.GroupTheory.Order.TSolvable.Core
public import Mathlib.GroupTheory.PGroup

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Burnside's Unique-Subgroup-of-Order-$p$ Theorem and Coprime Actions

This module establishes Burnside's classification of finite $p$-groups without a subgroup
isomorphic to $C_p \times C_p$ and the resulting fixed-point-free coprime action obstruction:

1. **Burnside's odd-prime theorem** (`IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq`): every
   finite $p$-group ($p$ an odd prime) with no subgroup isomorphic to $C_p \times C_p$ is cyclic.
2. **Burnside's $p = 2$ theorem** (`IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq`):
   every finite $2$-group with no subgroup isomorphic to $C_2 \times C_2$ is either cyclic or
   generalized quaternion $Q_{2^k}$ ($k \ge 1$).
3. **Frobenius criterion and coprime actions**: every finite $p$-group without a $C_p \times C_p$
   subgroup satisfies `Group.SatisfiesFrobeniusCriterion`
   (`IsPGroup.satisfiesFrobeniusCriterion_of_no_elemAbelian_sq`); in particular, any finite
   $r$-group acting fixed-point-freely by automorphisms on a nontrivial finite $q$-group
   ($r \neq q$) satisfies `Group.SatisfiesFrobeniusCriterion`
   (`IsPGroup.satisfiesFrobeniusCriterion_of_fixedPointFree_act`).

## Main declarations

- `IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq`
- `IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq`
- `IsPGroup.satisfiesFrobeniusCriterion_of_no_elemAbelian_sq`
- `IsPGroup.satisfiesFrobeniusCriterion_of_fixedPointFree_act`
- `IsPGroup.existsUnique_subgroup_card_eq_prime_iff`
- `IsPGroup.not_existsUnique_subgroup_card_eq_prime_multiplicative_zmod_one`
- `IsPGroup.existsUnique_subgroup_card_eq_two_quaternion_two`
- `IsPGroup.not_existsUnique_subgroup_card_eq_three_zmod_three_prod`

## References

* Marius Tărnăuceanu, *On a group-theoretical generalization of the Euler's totient function*,
  arXiv:2110.13320 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IsMulCommutative

namespace IsPGroup

section BurnsideUniqueOrderP

variable {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [Finite P]

/-- If a finite $p$-group $P$ contains no subgroup isomorphic to $C_p \times C_p$, then any two
elements of order $p$ generate the same subgroup. -/
private lemma zpowers_eq_of_no_elemAbelian_sq (hP : IsPGroup p P)
    (hno : ∀ H : Subgroup P, ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)))
    {x y : P} (hx : orderOf x = p) (hy : orderOf y = p) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  have hnt : Nontrivial P := ⟨⟨x, 1, fun h ↦ by simp [h] at hx; exact hp.out.ne_one hx.symm⟩⟩
  obtain ⟨z, hz, hz_ord⟩ := hP.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
  have hunique : ∀ u : P, orderOf u = p → Subgroup.zpowers u = Subgroup.zpowers z := fun u hu ↦ by
    by_contra hne
    have hcomm : Commute z u := (Subgroup.mem_center_iff.mp hz.2 u).symm
    have hinf : Subgroup.zpowers z ⊓ Subgroup.zpowers u = ⊥ := by
      have hcard_z : Nat.card (Subgroup.zpowers z) = p := by rw [Nat.card_zpowers, hz_ord]
      have hdvd : Nat.card ↥(Subgroup.zpowers z ⊓ Subgroup.zpowers u) ∣ p := by
        rw [← hcard_z]; exact Subgroup.card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp_eq
      · exact Subgroup.card_eq_one.mp h1
      · exfalso
        have hle_z : Subgroup.zpowers z ⊓ Subgroup.zpowers u = Subgroup.zpowers z :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcard_z, hp_eq])
        have hle_u : Subgroup.zpowers z ≤ Subgroup.zpowers u := hle_z ▸ inf_le_right
        have hcard_u : Nat.card (Subgroup.zpowers u) = p := by rw [Nat.card_zpowers, hu]
        exact hne (Subgroup.eq_of_le_of_card_ge hle_u (by rw [hcard_z, hcard_u])).symm
    let H : Subgroup P := Subgroup.zpowers z ⊔ Subgroup.zpowers u
    let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* H :=
      { toFun := fun q ↦
          ⟨z ^ (Multiplicative.toAdd q.1).val * u ^ (Multiplicative.toAdd q.2).val,
            mul_mem ((le_sup_left : Subgroup.zpowers z ≤ H) (Subgroup.npow_mem_zpowers z _))
              ((le_sup_right : Subgroup.zpowers u ≤ H) (Subgroup.npow_mem_zpowers u _))⟩
        map_one' := by simp
        map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
          apply Subtype.ext
          have hz_mod : ∀ n : ℕ, z ^ (n % p) = z ^ n := fun n ↦ by
            rw [← hz_ord, pow_mod_orderOf]
          have hu_mod : ∀ n : ℕ, u ^ (n % p) = u ^ n := fun n ↦ by
            rw [← hu, pow_mod_orderOf]
          change z ^ (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂).val *
              u ^ (Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂).val =
            (z ^ (Multiplicative.toAdd a₁).val * u ^ (Multiplicative.toAdd b₁).val) *
              (z ^ (Multiplicative.toAdd a₂).val * u ^ (Multiplicative.toAdd b₂).val)
          rw [ZMod.val_add, ZMod.val_add, hz_mod, hu_mod, pow_add, pow_add]
          have hc : Commute (u ^ (Multiplicative.toAdd b₁).val)
              (z ^ (Multiplicative.toAdd a₂).val) := (hcomm.symm.pow_left _).pow_right _
          calc z ^ (Multiplicative.toAdd a₁).val * z ^ (Multiplicative.toAdd a₂).val *
                (u ^ (Multiplicative.toAdd b₁).val * u ^ (Multiplicative.toAdd b₂).val)
              = z ^ (Multiplicative.toAdd a₁).val *
                  (z ^ (Multiplicative.toAdd a₂).val * u ^ (Multiplicative.toAdd b₁).val) *
                  u ^ (Multiplicative.toAdd b₂).val := by group
            _ = z ^ (Multiplicative.toAdd a₁).val *
                  (u ^ (Multiplicative.toAdd b₁).val * z ^ (Multiplicative.toAdd a₂).val) *
                  u ^ (Multiplicative.toAdd b₂).val := by rw [hc.eq]
            _ = _ := by group }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ hab
      have hval : z ^ (Multiplicative.toAdd a).val * u ^ (Multiplicative.toAdd b).val = 1 :=
        congrArg Subtype.val hab
      have hinv : z ^ (Multiplicative.toAdd a).val = (u ^ (Multiplicative.toAdd b).val)⁻¹ :=
        eq_inv_of_mul_eq_one_left hval
      have hmem : z ^ (Multiplicative.toAdd a).val ∈ Subgroup.zpowers z ⊓ Subgroup.zpowers u :=
        ⟨Subgroup.npow_mem_zpowers z _,
          hinv ▸ (Subgroup.zpowers u).inv_mem (Subgroup.npow_mem_zpowers u _)⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have ha0 : (Multiplicative.toAdd a).val = 0 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hmem
        rw [hz_ord] at hdvd
        exact Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd a).val_lt
      have hu1 : u ^ (Multiplicative.toAdd b).val = 1 := by simpa [hmem] using hval
      have hb0 : (Multiplicative.toAdd b).val = 0 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu1
        rw [hu] at hdvd
        exact Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd b).val_lt
      have : NeZero p := ⟨hp.out.ne_zero⟩
      exact Prod.ext (Multiplicative.toAdd.injective (ZMod.val_injective p (by simpa using ha0)))
        (Multiplicative.toAdd.injective (ZMod.val_injective p (by simpa using hb0)))
    have hφ_surj : Function.Surjective φ := by
      intro ⟨g, hg⟩
      have hsub_le : H ≤ φ.range.map H.subtype := by
        rw [sup_le_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
        have : NeZero p := ⟨hp.out.ne_zero⟩
        have : Fact (1 < p) := ⟨hp.out.one_lt⟩
        constructor
        · refine ⟨φ (Multiplicative.ofAdd 1, 1), ⟨_, rfl⟩, ?_⟩
          change z ^ (1 : ZMod p).val * u ^ (0 : ZMod p).val = z
          rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
        · refine ⟨φ (1, Multiplicative.ofAdd 1), ⟨_, rfl⟩, ?_⟩
          change z ^ (0 : ZMod p).val * u ^ (1 : ZMod p).val = u
          rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul]
      obtain ⟨y, ⟨q, rfl⟩, hq⟩ := hsub_le hg
      exact ⟨q, Subtype.ext hq⟩
    exact hno H ⟨(MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩
  exact (hunique x hx).trans (hunique y hy).symm

/-- A finite abelian $p$-group with at most one subgroup of order $p$ is cyclic. -/
private lemma isCyclic_of_isMulCommutative_of_unique_order_p {A : Type*} [Group A] [Finite A]
    [hAcomm : IsMulCommutative A] (hA : IsPGroup p A)
    (huniq : ∀ x y : A, orderOf x = p → orderOf y = p → Subgroup.zpowers x = Subgroup.zpowers y) :
    IsCyclic A := by
  classical
  let _ : CommGroup A := { mul_comm := hAcomm.is_comm.comm }
  let _ := Fintype.ofFinite A
  have hker_le : ∀ n : ℕ, (Finset.univ.filter fun a : A ↦ a ^ p ^ n = 1).card ≤ p ^ n := by
    intro n
    induction n with
    | zero =>
      have : (Finset.univ.filter fun a : A ↦ a ^ p ^ 0 = 1) = {1} := by ext; simp
      rw [this, Finset.card_singleton, pow_zero]
    | succ n ih =>
      let f : A →* A := powMonoidHom p
      have hker : Nat.card f.ker ≤ p := by
        by_cases hbot : f.ker = ⊥
        · rw [hbot, Subgroup.card_bot]; exact hp.out.one_lt.le
        · have hnt : Nontrivial f.ker := (Subgroup.nontrivial_iff_ne_bot f.ker).mpr hbot
          obtain ⟨x, hx⟩ := exists_ne (1 : f.ker)
          have hxp : x.val ^ p = 1 := x.property
          have hx_ord : orderOf x.val = p :=
            orderOf_eq_prime_iff.mpr ⟨hxp, fun h ↦ hx (Subtype.ext h)⟩
          have hle : f.ker ≤ Subgroup.zpowers x.val := by
            intro y hy
            by_cases hy1 : y = 1
            · rw [hy1]; exact one_mem _
            · have hy_ord : orderOf y = p := orderOf_eq_prime_iff.mpr ⟨hy, hy1⟩
              rw [← huniq y x.val hy_ord hx_ord]; exact Subgroup.mem_zpowers y
          calc Nat.card f.ker ≤ Nat.card (Subgroup.zpowers x.val) := Subgroup.card_le_of_le hle
            _ = p := by rw [Nat.card_zpowers, hx_ord]
      let S := Finset.univ.filter fun a : A ↦ a ^ p ^ (n + 1) = 1
      let T := Finset.univ.filter fun a : A ↦ a ^ p ^ n = 1
      have hmaps : ∀ a ∈ S, f a ∈ T := fun a ha ↦ by
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, f,
          powMonoidHom_apply] at ha ⊢
        rw [← pow_mul, ← pow_succ']; exact ha
      have hfib : ∀ b ∈ T, (S.filter fun a ↦ f a = b).card ≤ p := fun b _ ↦ by
        by_cases hne : (S.filter fun a ↦ f a = b).Nonempty
        · obtain ⟨a₀, ha₀⟩ := hne
          have ha₀_eq : f a₀ = b := (Finset.mem_filter.mp ha₀).2
          have hcard_le : (S.filter fun a ↦ f a = b).card ≤ Nat.card f.ker := by
            let _ := Fintype.ofFinite f.ker
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
            refine Fintype.card_le_of_injective (fun x : ↥(S.filter fun a ↦ f a = b) ↦
              (⟨x.val * a₀⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_inv,
                    (Finset.mem_filter.mp x.property).2, ha₀_eq,
                  mul_inv_cancel]⟩ : f.ker)) fun x y h ↦ ?_
            exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
          exact hcard_le.trans hker
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le p
      calc S.card = ∑ b ∈ T, (S.filter fun a ↦ f a = b).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _b ∈ T, p := Finset.sum_le_sum hfib
        _ = T.card * p := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ p ^ n * p := Nat.mul_le_mul_right p ih
        _ = p ^ (n + 1) := (pow_succ p n).symm
  refine isCyclic_of_card_pow_eq_one_le (α := A) fun d hd ↦ ?_
  have hd_pos : 0 < d := hd
  let n := Nat.factorization d p
  have hsub : (Finset.univ.filter fun a : A ↦ a ^ d = 1) ⊆
      Finset.univ.filter fun a : A ↦ a ^ p ^ n = 1 := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨j, hj⟩ := hA a
    have hdvd_d : orderOf a ∣ d := orderOf_dvd_of_pow_eq_one ha
    have hdvd_p : orderOf a ∣ p ^ j := orderOf_dvd_of_pow_eq_one hj
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd_p
    rw [hk] at hdvd_d
    have hkn : k ≤ n := (hp.out.pow_dvd_iff_le_factorization hd_pos.ne').mp hdvd_d
    have hpow_dvd : orderOf a ∣ p ^ n := hk ▸ pow_dvd_pow p hkn
    exact orderOf_dvd_iff_pow_eq_one.mp hpow_dvd
  have hpn_le : p ^ n ≤ d :=
    Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)
  exact (Finset.card_le_card hsub).trans ((hker_le n).trans hpn_le)

/-- Elementary congruence: for an odd prime $p$ and $k \ge 1$, any $r \in \mathbb{Z}$ with
$p^k \mid r^p - 1$ satisfies $p^{k-1} \mid r - 1$. -/
private lemma prime_pow_pred_dvd_sub_one_of_odd {k : ℕ} (hp_odd : p ≠ 2) (hk : 1 ≤ k)
    {r : ℤ} (hr : ((p : ℤ) ^ k) ∣ r ^ p - 1) : ((p : ℤ) ^ (k - 1)) ∣ r - 1 := by
  have hp_ge3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hdvd_p : (p : ℤ) ∣ r - 1 := by
    have h1 : (p : ℤ) ∣ r ^ p - 1 := dvd_trans (dvd_pow_self _ (by omega)) hr
    have hflt : (r : ZMod p) ^ p = (r : ZMod p) := ZMod.pow_card (r : ZMod p)
    have h0 : ((r - 1 : ℤ) : ZMod p) = 0 := by
      have hrp : ((r ^ p - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
      push_cast at hrp ⊢; rw [hflt] at hrp; exact hrp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  suffices ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 → ((p : ℤ) ^ m) ∣ r - 1 by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · exact this (k - 1) (by omega) le_rfl
  intro m hm_pos hm_le
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos'
    · simpa using hdvd_p
    · have ihm : ((p : ℤ) ^ m) ∣ r - 1 := ih (by omega) (by omega)
      obtain ⟨c, hc⟩ := ihm
      have hr_eq : r = 1 + c * (p : ℤ) ^ m := by linarith
      have hexp : r ^ p - 1 = ∑ j ∈ Finset.Ico 1 (p + 1),
          (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := by
        rw [hr_eq, add_comm, add_pow]
        have hrange : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp), pow_zero, one_pow, mul_one, Nat.choose_zero_right,
          Nat.cast_one, mul_one, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]
      have hterm : ∀ j ∈ Finset.Ico 2 (p + 1),
          ((p : ℤ) ^ (m + 2)) ∣ (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [mul_pow, ← pow_mul]
        by_cases hj2 : j = 2
        · subst hj2
          have hp_ch : (p : ℤ) ∣ (p.choose 2 : ℤ) := by
            have : p ∣ p.choose 2 := hp.out.dvd_choose_self (by omega) (by omega)
            exact_mod_cast this
          obtain ⟨q, hq⟩ := hp_ch
          refine ⟨c ^ 2 * q * (p : ℤ) ^ (m - 1), ?_⟩
          rw [hq, show (p : ℤ) ^ (m * 2) = (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1) by
            rw [← pow_add]; congr 1; omega]
          rw [show (p : ℤ) ^ (m + 2) = (p : ℤ) ^ (m + 1) * p by rw [pow_succ]]
          ring
        · have hj3 : 3 ≤ j := by omega
          have hle : m + 2 ≤ m * j := by nlinarith
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _) _
      have hsum_split : ∑ j ∈ Finset.Ico 1 (p + 1),
            (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) =
          c * (p : ℤ) ^ (m + 1) + ∑ j ∈ Finset.Ico 2 (p + 1),
            (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := by
        have hIco : Finset.Ico 1 (p + 1) = insert 1 (Finset.Ico 2 (p + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), pow_one, Nat.choose_one_right, pow_succ]; ring
      have hdvd_m2 : ((p : ℤ) ^ (m + 2)) ∣ r ^ p - 1 :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega : m + 2 ≤ k)) hr
      have hdvd_tail : ((p : ℤ) ^ (m + 2)) ∣ ∑ j ∈ Finset.Ico 2 (p + 1),
          (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := Finset.dvd_sum hterm
      have hdvd_lead : ((p : ℤ) ^ (m + 2)) ∣ c * (p : ℤ) ^ (m + 1) := by
        rw [hexp, hsum_split] at hdvd_m2
        exact (dvd_add_left hdvd_tail).mp hdvd_m2
      obtain ⟨d, hd⟩ := hdvd_lead
      have hc_dvd : (p : ℤ) ∣ c := ⟨d, by
        have hpow_ne : ((p : ℤ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
        have : c * (p : ℤ) ^ (m + 1) = (p : ℤ) * d * (p : ℤ) ^ (m + 1) := by
          rw [hd, pow_succ]; ring
        exact mul_right_cancel₀ hpow_ne this⟩
      obtain ⟨d', rfl⟩ := hc_dvd
      exact ⟨d', by rw [hc, pow_succ]; ring⟩

private lemma isCyclic_subgroup_of_unique_order_p {A : Subgroup P} [IsMulCommutative A]
    (hP : IsPGroup p P)
    (huniq : ∀ x y : P, orderOf x = p → orderOf y = p → Subgroup.zpowers x = Subgroup.zpowers y) :
    IsCyclic A :=
  isCyclic_of_isMulCommutative_of_unique_order_p (hP.to_subgroup A) fun x y hx hy ↦ by
    have heq := huniq x.val y.val ((Subgroup.orderOf_coe x).trans hx)
      ((Subgroup.orderOf_coe y).trans hy)
    ext z; simp only [Subgroup.mem_zpowers_iff]
    constructor <;> rintro ⟨m, hm⟩
    · obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers x.val)
      refine ⟨m' * m, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, zpow_mul, hm', ← Subgroup.coe_zpow, hm]
    · obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.mp (heq.symm ▸ Subgroup.mem_zpowers y.val)
      refine ⟨m' * m, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, zpow_mul, hm', ← Subgroup.coe_zpow, hm]

/-- **Burnside's theorem (odd-prime case)**: every finite $p$-group ($p$ an odd prime) containing
no subgroup isomorphic to $C_p \times C_p$ is cyclic. -/
theorem isCyclic_of_odd_of_no_elemAbelian_sq (hp_odd : p ≠ 2) (hP : IsPGroup p P)
    (hno : ∀ H : Subgroup P, ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    IsCyclic P := by
  have huniq : ∀ x y : P, orderOf x = p → orderOf y = p → Subgroup.zpowers x = Subgroup.zpowers y :=
    fun x y hx hy ↦ zpowers_eq_of_no_elemAbelian_sq hP hno hx hy
  obtain ⟨A, hAnorm, hAcomm, hAcent⟩ := hP.exists_normal_isMulCommutative_centralizer_eq_self
  have hAcyc : IsCyclic A := isCyclic_subgroup_of_unique_order_p hP huniq
  by_cases htop : A = ⊤
  · let e : A ≃* P := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact isCyclic_of_surjective e e.surjective
  · exfalso
    have hQnt : Nontrivial (P ⧸ A) := QuotientGroup.nontrivial_iff.mpr htop
    obtain ⟨q, _, hq_ord⟩ :=
      (hP.to_quotient A).exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx_notMem : x ∉ A := fun h ↦ by
      have h1 : (QuotientGroup.mk x : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff x).mpr h
      rw [h1, orderOf_one] at hq_ord
      exact hp.out.ne_one hq_ord.symm
    have hxp_mem : x ^ p ∈ A := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
    obtain ⟨k, hk_card⟩ := (hP.to_subgroup A).exists_card_eq
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hle_aut := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hAcent
      rw [IsCyclic.card_mulAut, hk_card] at hle_aut
      have hcop : Nat.Coprime (Nat.card (P ⧸ A)) (Nat.totient (p ^ k)) := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp
        · rw [pow_one, Nat.totient_prime hp.out]
          obtain ⟨m, hm⟩ := (hP.to_quotient A).exists_card_eq
          rw [hm]
          refine ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun hd ↦ ?_).pow_left m
          have hpos' : 0 < p - 1 := by have := hp.out.two_le; omega
          have := Nat.le_of_dvd hpos' hd; omega
      have hcardQ1 : Nat.card (P ⧸ A) = 1 :=
        Nat.eq_one_of_dvd_one (Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa using hle_aut))
      have hsub : Subsingleton (P ⧸ A) := (Nat.card_eq_one_iff_unique.mp hcardQ1).1
      exact not_nontrivial (P ⧸ A) hQnt
    obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
    have ha₀_ord : orderOf a₀.val = p ^ k := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, ha₀, Subgroup.card_top, hk_card]
    have hconj_mem : x * a₀.val * x⁻¹ ∈ A := hAnorm.conj_mem a₀.val a₀.property x
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨_, hconj_mem⟩ : A))
    have hconj : x * a₀.val * x⁻¹ = a₀.val ^ r := (congrArg Subtype.val hr).symm
    have hconj_pow : ∀ n : ℕ, x ^ n * a₀.val * (x ^ n)⁻¹ = a₀.val ^ (r ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc x ^ (n + 1) * a₀.val * (x ^ (n + 1))⁻¹
            = x * (x ^ n * a₀.val * (x ^ n)⁻¹) * x⁻¹ := by rw [pow_succ', mul_inv_rev]; group
          _ = x * a₀.val ^ (r ^ n) * x⁻¹ := by rw [ih]
          _ = (x * a₀.val * x⁻¹) ^ (r ^ n) := by rw [conj_zpow]
          _ = a₀.val ^ (r ^ (n + 1)) := by rw [hconj, ← zpow_mul, pow_succ']
    have hrp_dvd : ((p : ℤ) ^ k) ∣ r ^ p - 1 := by
      have hcomm_xp : x ^ p * a₀.val * (x ^ p)⁻¹ = a₀.val := by
        have hc' : x ^ p * a₀.val = a₀.val * x ^ p :=
          congrArg Subtype.val (hAcomm.is_comm.comm (⟨x ^ p, hxp_mem⟩ : A) a₀)
        rw [hc', mul_inv_cancel_right]
      have hpow1 : a₀.val ^ (r ^ p - 1) = 1 := by
        rw [zpow_sub, zpow_one, ← hconj_pow p, hcomm_xp, mul_inv_cancel]
      have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
      rwa [ha₀_ord, Nat.cast_pow] at hdvd
    have hr_sub : ((p : ℤ) ^ (k - 1)) ∣ r - 1 :=
      prime_pow_pred_dvd_sub_one_of_odd hp_odd (by omega) hrp_dvd
    obtain ⟨c, hc⟩ := hr_sub
    have hr_eq : r = 1 + c * (p : ℤ) ^ (k - 1) := by linarith
    have hc_not_dvd : ¬ (p : ℤ) ∣ c := by
      intro ⟨c', hc'⟩
      have hpk_dvd : ((p : ℤ) ^ k) ∣ r - 1 := ⟨c', by
        rw [hc, hc', show (p : ℤ) ^ k = (p : ℤ) ^ (k - 1) * p by rw [← pow_succ]; congr 1; omega]
        ring⟩
      have hfix : x * a₀.val * x⁻¹ = a₀.val := by
        have h1 : a₀.val ^ (r - 1) = 1 := by
          obtain ⟨d, hd⟩ := hpk_dvd
          rw [hd, zpow_mul, show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl,
            zpow_natCast, ← ha₀_ord, pow_orderOf_eq_one, one_zpow]
        calc x * a₀.val * x⁻¹ = a₀.val ^ r := hconj
          _ = a₀.val ^ (1 + (r - 1)) := by congr 1; ring
          _ = a₀.val * a₀.val ^ (r - 1) := by rw [zpow_add, zpow_one]
          _ = a₀.val := by rw [h1, mul_one]
      have hx_cent : x ∈ Subgroup.centralizer (A : Set P) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨y, hy⟩ : A))
        have hy_eq : a₀.val ^ m = y := congrArg Subtype.val hm
        rw [← hy_eq]
        have hcomm_a : Commute a₀.val x := by
          rw [Commute, SemiconjBy]; exact (eq_mul_inv_iff_mul_eq.mp hfix.symm)
        exact hcomm_a.zpow_left m
      exact hx_notMem (hAcent ▸ hx_cent)
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp
      (ha₀.symm ▸ Subgroup.mem_top (⟨x ^ p, hxp_mem⟩ : A))
    have hxp_eq : x ^ p = a₀.val ^ s := (congrArg Subtype.val hs).symm
    have hp_dvd_s : (p : ℤ) ∣ s := by
      have hcomm_s : x * a₀.val ^ s * x⁻¹ = a₀.val ^ s := by rw [← hxp_eq]; group
      have hpow1 : a₀.val ^ (s * (r - 1)) = 1 := by
        calc a₀.val ^ (s * (r - 1)) = (a₀.val ^ r) ^ s * (a₀.val ^ s)⁻¹ := by
              rw [mul_sub, mul_one, zpow_sub, mul_comm s r, zpow_mul]
          _ = (x * a₀.val * x⁻¹) ^ s * (a₀.val ^ s)⁻¹ := by rw [hconj]
          _ = x * a₀.val ^ s * x⁻¹ * (a₀.val ^ s)⁻¹ := by rw [conj_zpow]
          _ = 1 := by rw [hcomm_s, mul_inv_cancel]
      have hdvd : ((p : ℤ) ^ k) ∣ s * (c * (p : ℤ) ^ (k - 1)) := by
        have := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
        rwa [ha₀_ord, Nat.cast_pow, hc, mul_comm ((p : ℤ) ^ (k - 1)) c] at this
      have hp_dvd_sc : (p : ℤ) ∣ s * c := by
        obtain ⟨d, hd⟩ := hdvd
        refine ⟨d, ?_⟩
        have hne : ((p : ℤ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
        have : s * c * (p : ℤ) ^ (k - 1) = (p : ℤ) * d * (p : ℤ) ^ (k - 1) := by
          rw [show s * c * (p : ℤ) ^ (k - 1) = s * (c * (p : ℤ) ^ (k - 1)) by ring, hd,
            show (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) by rw [← pow_succ']; congr 1; omega]
          ring
        exact mul_right_cancel₀ hne this
      exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).dvd_or_dvd
        hp_dvd_sc).resolve_right hc_not_dvd
    obtain ⟨t, ht⟩ := hp_dvd_s
    let y : P := a₀.val ^ (-t) * x
    have hy_notMem : y ∉ A := fun h ↦
      hx_notMem (by simpa [y, mul_assoc] using mul_mem (inv_mem (A.zpow_mem a₀.property (-t))) h)
    have hpow_y : ∀ m : ℕ, (a₀.val ^ (-t) * x) ^ m =
        a₀.val ^ ((-t) * ∑ j ∈ Finset.range m, r ^ j) * x ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hshift : x ^ m * a₀.val ^ (-t) = a₀.val ^ ((-t) * r ^ m) * x ^ m := by
          have h2 : x ^ m * a₀.val ^ (-t) * (x ^ m)⁻¹ = a₀.val ^ ((-t) * r ^ m) := by
            rw [← conj_zpow, hconj_pow m, ← zpow_mul, mul_comm (r ^ m)]
          exact eq_mul_inv_iff_mul_eq.mp h2.symm |>.symm
        calc (a₀.val ^ (-t) * x) ^ (m + 1)
            = (a₀.val ^ (-t) * x) ^ m * (a₀.val ^ (-t) * x) := pow_succ _ m
          _ = a₀.val ^ ((-t) * ∑ j ∈ Finset.range m, r ^ j) * (x ^ m * a₀.val ^ (-t)) * x := by
              rw [ih]; group
          _ = a₀.val ^ ((-t) * ∑ j ∈ Finset.range m, r ^ j) * a₀.val ^ ((-t) * r ^ m) *
                (x ^ m * x) := by rw [hshift]; group
          _ = a₀.val ^ ((-t) * ∑ j ∈ Finset.range (m + 1), r ^ j) * x ^ (m + 1) := by
              rw [← zpow_add, ← pow_succ, Finset.sum_range_succ]; congr 2; ring
    have hsum_mod : ((p : ℤ) ^ k) ∣ (∑ j ∈ Finset.range p, r ^ j) - (p : ℤ) := by
      have hterm_mod : ∀ j : ℕ,
          ((p : ℤ) ^ k) ∣ r ^ j - (1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1)) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨q, hq⟩ := ih
          have hrj : r ^ j = 1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1) + q * (p : ℤ) ^ k := by linarith
          have hsq : ((p : ℤ) ^ k) ∣ ((p : ℤ) ^ (k - 1)) ^ 2 := by
            rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by omega)
          obtain ⟨u, hu⟩ := hsq
          refine ⟨q * r + (j : ℤ) * c ^ 2 * u, ?_⟩
          rw [pow_succ, hrj, hr_eq]
          push_cast
          have h1 : ((p : ℤ) ^ (k - 1)) * ((p : ℤ) ^ (k - 1)) = (p : ℤ) ^ k * u := by
            rw [← sq, hu]
          linear_combination ((j : ℤ) * c ^ 2) * h1
      have hsum_sub : (∑ j ∈ Finset.range p, r ^ j) -
          ∑ j ∈ Finset.range p, (1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1)) =
          ∑ j ∈ Finset.range p, (r ^ j - (1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1))) := by
        rw [Finset.sum_sub_distrib]
      have hdvd1 : ((p : ℤ) ^ k) ∣ (∑ j ∈ Finset.range p, r ^ j) -
          ∑ j ∈ Finset.range p, (1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1)) := by
        rw [hsum_sub]; exact Finset.dvd_sum fun j _ ↦ hterm_mod j
      have hsum_eval : ∑ j ∈ Finset.range p, (1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1)) =
          (p : ℤ) + ((∑ j ∈ Finset.range p, (j : ℤ)) * c) * (p : ℤ) ^ (k - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.sum_mul, ← Finset.sum_mul]
      have hgauss : (p : ℤ) ∣ ∑ j ∈ Finset.range p, (j : ℤ) := by
        have hnat : ∑ j ∈ Finset.range p, j = p * (p - 1) / 2 := by
          rw [Finset.sum_range_id, mul_comm]
        obtain ⟨m, hm⟩ : 2 ∣ p - 1 := by
          obtain ⟨m, rfl⟩ := hp.out.odd_of_ne_two hp_odd
          exact ⟨m, by omega⟩
        have hnat' : ∑ j ∈ Finset.range p, j = p * m := by
          rw [hnat, hm, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
        refine ⟨(m : ℤ), ?_⟩
        have := congrArg (Nat.cast (R := ℤ)) hnat'
        simpa [Nat.cast_sum] using this
      obtain ⟨m, hm⟩ := hgauss
      have hdvd2 : ((p : ℤ) ^ k) ∣ ((∑ j ∈ Finset.range p, (j : ℤ)) * c) * (p : ℤ) ^ (k - 1) := by
        refine ⟨m * c, ?_⟩
        rw [hm, show (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) by rw [← pow_succ']; congr 1; omega]
        ring
      have hgoal : (∑ j ∈ Finset.range p, r ^ j) - (p : ℤ) =
          ((∑ j ∈ Finset.range p, r ^ j) -
            ∑ j ∈ Finset.range p, (1 + (j : ℤ) * c * (p : ℤ) ^ (k - 1))) +
          ((∑ j ∈ Finset.range p, (j : ℤ)) * c) * (p : ℤ) ^ (k - 1) := by
        rw [hsum_eval]; ring
      rw [hgoal]; exact dvd_add hdvd1 hdvd2
    have hyp : y ^ p = 1 := by
      rw [hpow_y p, hxp_eq, ← zpow_add]
      obtain ⟨w, hw⟩ := hsum_mod
      have hexp_eq : (-t) * (∑ j ∈ Finset.range p, r ^ j) + s = ((p : ℤ) ^ k) * ((-t) * w) := by
        have : ∑ j ∈ Finset.range p, r ^ j = (p : ℤ) + (p : ℤ) ^ k * w := by linarith
        rw [ht, this]; ring
      rw [hexp_eq, zpow_mul, show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, ← ha₀_ord, pow_orderOf_eq_one, one_zpow]
    have hy_ord : orderOf y = p := orderOf_eq_prime_iff.mpr ⟨hyp, fun h ↦ hy_notMem (h ▸ one_mem A)⟩
    have ha_elem_ord : orderOf (a₀.val ^ (p ^ (k - 1))) = p := by
      rw [orderOf_pow, ha₀_ord, Nat.gcd_eq_right (pow_dvd_pow p (by omega : k - 1 ≤ k)),
        Nat.pow_div (by omega) hp.out.pos, show k - (k - 1) = 1 by omega, pow_one]
    have hmem_A : y ∈ A := by
      have hy_in := huniq y (a₀.val ^ (p ^ (k - 1))) hy_ord ha_elem_ord ▸ Subgroup.mem_zpowers y
      exact Subgroup.zpowers_le.mpr (A.pow_mem a₀.property _) hy_in
    exact hy_notMem hmem_A

/-- **Burnside's theorem ($p = 2$ case)**: every finite $2$-group containing no subgroup isomorphic
to $C_2 \times C_2$ is either cyclic or generalized quaternion $Q_{2^k}$ ($k \ge 1$). -/
theorem isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq (hP : IsPGroup 2 P)
    (hno : ∀ H : Subgroup P, ¬ Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :
    IsCyclic P ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have huniq : ∀ x y : P, orderOf x = 2 → orderOf y = 2 → Subgroup.zpowers x = Subgroup.zpowers y :=
    fun x y hx hy ↦ zpowers_eq_of_no_elemAbelian_sq hP hno hx hy
  by_cases hcyc : IsCyclic P
  · exact Or.inl hcyc
  · right
    obtain ⟨A, hAnorm, hAcomm, hAcent⟩ := hP.exists_normal_isMulCommutative_centralizer_eq_self
    have hAcyc : IsCyclic A := isCyclic_subgroup_of_unique_order_p hP huniq
    have hA_ne_top : A ≠ ⊤ := fun htop ↦ by
      let e : A ≃* P := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      exact hcyc (isCyclic_of_surjective e e.surjective)
    obtain ⟨k, hk_card⟩ := (hP.to_subgroup A).exists_card_eq
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hcard_aut : Nat.card (MulAut A) = 1 := by
        rw [IsCyclic.card_mulAut, hk_card]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
      have hdvd := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hAcent
      rw [hcard_aut] at hdvd
      have hsub : Subsingleton (P ⧸ A) :=
        (Nat.card_eq_one_iff_unique.mp (Nat.eq_one_of_dvd_one hdvd)).1
      exact not_nontrivial (P ⧸ A) (QuotientGroup.nontrivial_iff.mpr hA_ne_top)
    obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
    have ha₀_ord : orderOf a₀.val = 2 ^ k := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, ha₀, Subgroup.card_top, hk_card]
    have hinv_A : orderOf (a₀.val ^ (2 ^ (k - 1))) = 2 := by
      rw [orderOf_pow, ha₀_ord, Nat.gcd_eq_right (pow_dvd_pow 2 (by omega : k - 1 ≤ k)),
        Nat.pow_div (by omega) (by decide), show k - (k - 1) = 1 by omega, pow_one]
    have hidx2 : A.index = 2 := by
      have hconj_eq_inv : ∀ x : P, x ∉ A → x ^ 2 ∈ A → x * a₀.val * x⁻¹ = a₀.val⁻¹ := by
        intro x hx_notMem hx2_mem
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp
          (ha₀.symm ▸ Subgroup.mem_top (⟨x * a₀.val * x⁻¹, hAnorm.conj_mem _ a₀.property x⟩ : A))
        have hconj : x * a₀.val * x⁻¹ = a₀.val ^ r := (congrArg Subtype.val hr).symm
        have hconj2 : x * (x * a₀.val * x⁻¹) * x⁻¹ = a₀.val := by
          have hc' : x ^ 2 * a₀.val = a₀.val * x ^ 2 :=
            congrArg Subtype.val (hAcomm.is_comm.comm (⟨x ^ 2, hx2_mem⟩ : A) a₀)
          calc x * (x * a₀.val * x⁻¹) * x⁻¹ = x ^ 2 * a₀.val * (x ^ 2)⁻¹ := by rw [sq]; group
            _ = a₀.val := by rw [hc', mul_inv_cancel_right]
        have hsq_r : (r : ZMod (2 ^ k)) ^ 2 = 1 := by
          have h1 : a₀.val ^ (r ^ 2 - 1) = 1 := by
            calc a₀.val ^ (r ^ 2 - 1) = (a₀.val ^ r) ^ r * a₀.val⁻¹ := by
                  rw [zpow_sub, zpow_one, sq, zpow_mul]
              _ = (x * a₀.val * x⁻¹) ^ r * a₀.val⁻¹ := by rw [hconj]
              _ = x * a₀.val ^ r * x⁻¹ * a₀.val⁻¹ := by rw [conj_zpow]
              _ = x * (x * a₀.val * x⁻¹) * x⁻¹ * a₀.val⁻¹ := by rw [hconj]
              _ = 1 := by rw [hconj2, mul_inv_cancel]
          have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr h1
          rw [ha₀_ord, Nat.cast_pow] at hdvd
          have h0 : ((r ^ 2 - 1 : ℤ) : ZMod (2 ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hdvd)
          push_cast at h0; exact sub_eq_zero.mp h0
        have hr_ne1 : (r : ZMod (2 ^ k)) ≠ 1 := fun h1 ↦ by
          have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ r - 1 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr h1)
          obtain ⟨d, hd⟩ := hdvd
          have hfix : x * a₀.val * x⁻¹ = a₀.val := by
            have h1' : a₀.val ^ (r - 1) = 1 := by
              rw [hd, zpow_mul, zpow_natCast, ← ha₀_ord, pow_orderOf_eq_one, one_zpow]
            calc x * a₀.val * x⁻¹ = a₀.val ^ r := hconj
              _ = a₀.val ^ (1 + (r - 1)) := by congr 1; ring
              _ = a₀.val * a₀.val ^ (r - 1) := by rw [zpow_add, zpow_one]
              _ = a₀.val := by rw [h1', mul_one]
          have hx_cent : x ∈ Subgroup.centralizer (A : Set P) := by
            rw [Subgroup.mem_centralizer_iff]; intro y hy
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
              (ha₀.symm ▸ Subgroup.mem_top (⟨y, hy⟩ : A))
            have hy_eq : a₀.val ^ m = y := congrArg Subtype.val hm
            rw [← hy_eq]
            have hca : Commute a₀.val x := by
              rw [Commute, SemiconjBy]; exact eq_mul_inv_iff_mul_eq.mp hfix.symm
            exact hca.zpow_left m
          exact hx_notMem (hAcent ▸ hx_cent)
        suffices hneg : (r : ZMod (2 ^ k)) = -1 by
          have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ r + 1 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [hneg, neg_add_cancel])
          obtain ⟨d, hd⟩ := hdvd
          have h1' : a₀.val ^ (r + 1) = 1 := by
            rw [hd, zpow_mul, zpow_natCast, ← ha₀_ord, pow_orderOf_eq_one, one_zpow]
          rw [hconj]; exact eq_inv_of_mul_eq_one_left (by simpa [zpow_add] using h1')
        by_cases hk2 : k = 2
        · subst hk2
          exact ((ZMod.sq_eq_one_four_iff (r : ZMod (2 ^ 2))).mp hsq_r).resolve_left hr_ne1
        · have hk3 : 3 ≤ k := by omega
          rcases (ZMod.sq_eq_one_two_pow_iff hk3 (r : ZMod (2 ^ k))).mp hsq_r with
            h1 | hneg | hr_case | hr_case
          · exact absurd h1 hr_ne1
          · exact hneg
          all_goals
            exfalso
            obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp
              (ha₀.symm ▸ Subgroup.mem_top (⟨x ^ 2, hx2_mem⟩ : A))
            have hx2_eq : x ^ 2 = a₀.val ^ s := (congrArg Subtype.val hs).symm
            have hcomm_s : x * a₀.val ^ s * x⁻¹ = a₀.val ^ s := by rw [← hx2_eq]; group
            have hpow_sr : a₀.val ^ (s * (r - 1)) = 1 := by
              calc a₀.val ^ (s * (r - 1)) = (a₀.val ^ r) ^ s * (a₀.val ^ s)⁻¹ := by
                    rw [mul_sub, mul_one, zpow_sub, mul_comm s r, zpow_mul]
                _ = (x * a₀.val * x⁻¹) ^ s * (a₀.val ^ s)⁻¹ := by rw [hconj]
                _ = x * a₀.val ^ s * x⁻¹ * (a₀.val ^ s)⁻¹ := by rw [conj_zpow]
                _ = 1 := by rw [hcomm_s, mul_inv_cancel]
            have hdvd_sr : ((2 ^ k : ℕ) : ℤ) ∣ s * (r - 1) := by
              have := orderOf_dvd_iff_zpow_eq_one.mpr hpow_sr; rwa [ha₀_ord] at this
            have hsq_m : ∀ m : ℤ, (x * a₀.val ^ m) ^ 2 = a₀.val ^ (s + m * (r + 1)) := fun m ↦ by
              have hconj_inv : x⁻¹ * a₀.val * x = a₀.val ^ r := by
                calc x⁻¹ * a₀.val * x = x⁻¹ * (x * (x * a₀.val * x⁻¹) * x⁻¹) * x := by rw [hconj2]
                  _ = x * a₀.val * x⁻¹ := by group
                  _ = a₀.val ^ r := hconj
              calc (x * a₀.val ^ m) ^ 2 = x ^ 2 * (x⁻¹ * a₀.val ^ m * x) * a₀.val ^ m := by
                    rw [sq]; group
                _ = x ^ 2 * (x⁻¹ * a₀.val * x) ^ m * a₀.val ^ m := by
                    have hci : (x⁻¹ * a₀.val * x) ^ m = x⁻¹ * a₀.val ^ m * x := by
                      simpa using conj_zpow (a := x⁻¹) (b := a₀.val) (i := m)
                    rw [hci]
                _ = a₀.val ^ (s + m * (r + 1)) := by
                    rw [hconj_inv, ← zpow_mul, hx2_eq, ← zpow_add, ← zpow_add]; congr 1; ring
            have hcontra_of_inv : ∀ m : ℤ, (x * a₀.val ^ m) ^ 2 = 1 → False := fun m hm ↦ by
              have hy_notMem : x * a₀.val ^ m ∉ A := fun h ↦
                hx_notMem (by simpa [mul_assoc] using mul_mem h (inv_mem
                    (A.zpow_mem a₀.property m)))
              have hy_ord : orderOf (x * a₀.val ^ m) = 2 :=
                orderOf_eq_prime_iff.mpr ⟨hm, fun h ↦ hy_notMem (h ▸ one_mem A)⟩
              have hmem_A : x * a₀.val ^ m ∈ A := by
                have := huniq (x * a₀.val ^ m) (a₀.val ^ (2 ^ (k - 1))) hy_ord hinv_A ▸
                  Subgroup.mem_zpowers (x * a₀.val ^ m)
                exact Subgroup.zpowers_le.mpr (A.pow_mem a₀.property _) this
              exact hy_notMem hmem_A
            have h2k_dvd_z : ∀ z : ℤ, (z : ZMod (2 ^ k)) = 0 → a₀.val ^ z = 1 := fun z hz ↦ by
              obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
              rw [hd, zpow_mul, zpow_natCast, ← ha₀_ord, pow_orderOf_eq_one, one_zpow]
          · have h0 : ((s : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ (k - 1))) = 0 := by
              have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_sr
              push_cast at this; rw [hr_case, add_sub_cancel_right] at this; exact this
            obtain ⟨d, hd⟩ : ((2 ^ k : ℕ) : ℤ) ∣ s * (2 ^ (k - 1) : ℤ) :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact h0)
            have hs_even : ∃ t : ℤ, s = 2 * t := ⟨d, by
              have hne : ((2 : ℤ) ^ (k - 1)) ≠ 0 := by positivity
              have : s * (2 : ℤ) ^ (k - 1) = 2 * d * (2 : ℤ) ^ (k - 1) := by
                rw [hd, Nat.cast_pow, Nat.cast_ofNat,
                  show (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) by rw [← pow_succ']; congr 1; omega]
                ring
              exact mul_right_cancel₀ hne this⟩
            obtain ⟨t, ht⟩ := hs_even
            have hcop : Nat.Coprime (2 ^ (k - 2) + 1) (2 ^ (k - 1)) := by
              refine (Nat.coprime_pow_right_iff (by omega : 0 < k - 1) _ _).mpr ?_
              refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd2 ↦ ?_).symm
              have h2d : 2 ∣ 2 ^ (k - 2) := dvd_pow_self 2 (by omega)
              have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hd2; omega
            obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
            let uinv : ZMod (2 ^ (k - 1)) := (u⁻¹ : (ZMod (2 ^ (k - 1)))ˣ)
            let m : ℤ := -(t * (ZMod.cast uinv : ℤ))
            refine hcontra_of_inv m (by
              rw [hsq_m]; refine h2k_dvd_z _ ?_
              push_cast; rw [hr_case, ht]
              have hprod : (2 : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ (k - 2) + 1) =
                  (2 : ZMod (2 ^ k)) ^ (k - 1) + 1 + 1 := by
                rw [mul_add, mul_one, ← pow_succ', show k - 2 + 1 = k - 1 by omega]; ring
              have hinv_z : ((2 ^ (k - 1) : ℕ) : ℤ) ∣
                  (2 ^ (k - 2) + 1 : ℤ) * (ZMod.cast uinv : ℤ) - 1 := by
                refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
                push_cast
                have hcast : ((2 : ZMod (2 ^ (k - 1))) ^ (k - 2) + 1) =
                    (u : ZMod (2 ^ (k - 1))) := by simpa using hu_eq.symm
                rw [hcast]; exact sub_eq_zero.mpr (Units.mul_inv u)
              obtain ⟨q, hq⟩ := hinv_z
              have h2k_eq : (2 : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ (k - 1)) = 0 := by
                rw [← pow_succ', show k - 1 + 1 = k by omega,
                  show (2 : ZMod (2 ^ k)) ^ k = ((2 ^ k : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
                  ZMod.natCast_self]
              have hmul_mod : (2 : ZMod (2 ^ k)) *
                  (((2 : ZMod (2 ^ k)) ^ (k - 2) + 1) *
                    ((ZMod.cast uinv : ℤ) : ZMod (2 ^ k))) = 2 := by
                have hq' := congrArg (Int.cast (R := ZMod (2 ^ k))) hq
                push_cast at hq'
                have : ((2 : ZMod (2 ^ k)) ^ (k - 2) + 1) *
                    ((ZMod.cast uinv : ℤ) : ZMod (2 ^ k)) =
                    1 + (2 : ZMod (2 ^ k)) ^ (k - 1) * (q : ZMod (2 ^ k)) := by
                  linear_combination hq'
                rw [this, mul_add, mul_one, ← mul_assoc, h2k_eq, zero_mul, add_zero]
              have hm_cast : (m : ZMod (2 ^ k)) =
                  -((t : ZMod (2 ^ k)) * ((ZMod.cast uinv : ℤ) : ZMod (2 ^ k))) := by
                simp only [m, Int.cast_neg, Int.cast_mul]
              rw [hm_cast, Int.cast_mul, Int.cast_ofNat]
              linear_combination
                ((t : ZMod (2 ^ k)) * ((ZMod.cast uinv : ℤ) : ZMod (2 ^ k))) * hprod -
                  (t : ZMod (2 ^ k)) * hmul_mod)
          · have h0 : ((s : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ (k - 1) - 2)) = 0 := by
              have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_sr
              push_cast at this; rw [hr_case] at this; linear_combination this
            have h2k_dvd : ((2 ^ k : ℕ) : ℤ) ∣ s * (2 ^ (k - 1) - 2 : ℤ) :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact h0)
            have h2km1_dvd : (2 ^ (k - 1) : ℤ) ∣ s * ((2 : ℤ) ^ (k - 2) - 1) := by
              obtain ⟨d, hd⟩ := h2k_dvd
              refine ⟨d, ?_⟩
              have hfac1 : (2 : ℤ) ^ (k - 1) - 2 = 2 * ((2 : ℤ) ^ (k - 2) - 1) := by
                rw [show (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) by
                  rw [← pow_succ']; congr 1; omega]; ring
              have hfac2 : ((2 ^ k : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (k - 1) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) by
                  rw [← pow_succ']; congr 1; omega]
              rw [hfac1, hfac2] at hd; linarith
            have hcop_odd : IsCoprime ((2 : ℤ) ^ (k - 1)) ((2 : ℤ) ^ (k - 2) - 1) := by
              have hnat : Nat.Coprime (2 ^ (k - 1)) (2 ^ (k - 2) - 1) := by
                refine (Nat.coprime_pow_left_iff (by omega : 0 < k - 1) _ _).mpr ?_
                refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd2 ↦ ?_
                have h2d : 2 ∣ 2 ^ (k - 2) := dvd_pow_self 2 (by omega)
                have hge1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
                have hsub : 2 ∣ 2 ^ (k - 2) - (2 ^ (k - 2) - 1) := Nat.dvd_sub h2d hd2
                rw [Nat.sub_sub_self hge1] at hsub; omega
              have hge1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
              simpa [Int.ofNat_sub hge1] using hnat.isCoprime
            have h2km1_s : (2 ^ (k - 1) : ℤ) ∣ s := hcop_odd.dvd_of_dvd_mul_right h2km1_dvd
            obtain ⟨t, ht⟩ := h2km1_s
            refine hcontra_of_inv (-t) (by
              rw [hsq_m]; refine h2k_dvd_z _ ?_
              push_cast; rw [hr_case, ht, sub_add_cancel]; push_cast; ring)
      have hcardQ : Nat.card (P ⧸ A) = 2 := by
        let invAut : MulAut A :=
          { toFun := fun y ↦ y⁻¹
            invFun := fun y ↦ y⁻¹
            left_inv := inv_inv
            right_inv := inv_inv
            map_mul' := fun x y ↦ by rw [mul_inv_rev, hAcomm.is_comm.comm] }
        have huniq_inv_Q : ∀ q : P ⧸ A, orderOf q = 2 →
            Subgroup.quotientConjNormalHom A q = invAut := by
          intro q hq_ord
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          have hx_notMem : x ∉ A := fun h ↦ by
            have h1 : (QuotientGroup.mk x : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff x).mpr h
            rw [h1, orderOf_one] at hq_ord; omega
          have hx2_mem : x ^ 2 ∈ A := by
            rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
          have hinv0 := hconj_eq_inv x hx_notMem hx2_mem
          ext y
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top y)
          rw [Subgroup.quotientConjNormalHom_mk, MulAut.conjNormal_apply, ← hm]
          change x * a₀.val ^ m * x⁻¹ = (a₀.val ^ m)⁻¹
          rw [← conj_zpow, hinv0, inv_zpow]
        have hno4 : ∀ q : P ⧸ A, orderOf q ≠ 4 := fun q hq4 ↦ by
          have hq2 : orderOf (q ^ 2) = 2 := by rw [orderOf_pow, hq4]; decide
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp
            (ha₀.symm ▸ Subgroup.mem_top (⟨x * a₀.val * x⁻¹, hAnorm.conj_mem _ a₀.property x⟩ : A))
          have hconj : x * a₀.val * x⁻¹ = a₀.val ^ r := (congrArg Subtype.val hr).symm
          have hsq_act := congrArg (fun α : MulAut A ↦ (α a₀).val) (huniq_inv_Q _ hq2)
          rw [← QuotientGroup.mk_pow, Subgroup.quotientConjNormalHom_mk,
            MulAut.conjNormal_apply] at hsq_act
          have hx2_conj : x ^ 2 * a₀.val * (x ^ 2)⁻¹ = a₀.val ^ (r ^ 2) := by
            calc x ^ 2 * a₀.val * (x ^ 2)⁻¹ = x * (x * a₀.val * x⁻¹) * x⁻¹ := by rw [sq]; group
              _ = x * a₀.val ^ r * x⁻¹ := by rw [hconj]
              _ = (x * a₀.val * x⁻¹) ^ r := by rw [conj_zpow]
              _ = a₀.val ^ (r ^ 2) := by rw [hconj, ← zpow_mul, sq]
          have hpow_eq : a₀.val ^ (r ^ 2 + 1) = 1 := by
            rw [zpow_add, zpow_one, ← hx2_conj, hsq_act]; exact inv_mul_cancel _
          have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hpow_eq
          rw [ha₀_ord] at hdvd
          have h4_dvd : (4 : ℤ) ∣ r ^ 2 + 1 := dvd_trans (show (4 : ℤ) ∣ (2 ^ k : ℕ) by
            have : 4 ∣ 2 ^ k := by rw [show 4 = 2 ^ 2 by decide]; exact pow_dvd_pow 2 hk_ge2
            exact_mod_cast this) hdvd
          have hmod4 : ((r : ZMod 4)) ^ 2 + 1 = 0 := by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4_dvd
            push_cast at this; exact this
          exact absurd hmod4 (by
            have : ∀ u : ZMod 4, u ^ 2 + 1 ≠ 0 := by decide
            exact this _)
        have hpow2 : ∀ q : P ⧸ A, q ^ 2 = 1 := fun q ↦ by
          obtain ⟨m, hm⟩ := (hP.to_quotient A) q
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hm)
          by_cases hj2 : 2 ≤ j
          · exfalso
            have hord4 : orderOf (q ^ (2 ^ (j - 2))) = 4 := by
              rw [orderOf_pow, hj, Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)),
                Nat.pow_div (by omega) (by decide), show j - (j - 2) = 2 by omega]
            exact hno4 _ hord4
          · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · rw [pow_zero] at hj; rw [orderOf_eq_one_iff.mp hj, one_pow]
            · rw [pow_one] at hj; rw [← hj, pow_orderOf_eq_one]
        have hQnt : Nontrivial (P ⧸ A) := QuotientGroup.nontrivial_iff.mpr hA_ne_top
        obtain ⟨q₀, hq₀1⟩ := exists_ne (1 : P ⧸ A)
        have hq₀_ord : orderOf q₀ = 2 := orderOf_eq_prime_iff.mpr ⟨hpow2 q₀, hq₀1⟩
        have hcard_le : Nat.card (P ⧸ A) ≤ 2 := by
          classical
          let _ := Fintype.ofFinite (P ⧸ A)
          rw [Nat.card_eq_fintype_card]
          have huniv : (Finset.univ : Finset (P ⧸ A)) ⊆ {1, q₀} := fun q _ ↦ by
            by_cases hq1 : q = 1
            · simp [hq1]
            · have hq_ord : orderOf q = 2 := orderOf_eq_prime_iff.mpr ⟨hpow2 q, hq1⟩
              have hq_eq : q = q₀ := Subgroup.quotientConjNormalHom_injective hAcent
                ((huniq_inv_Q q hq_ord).trans (huniq_inv_Q q₀ hq₀_ord).symm)
              simp [hq_eq]
          exact (Finset.card_le_card huniv).trans Finset.card_le_two
        have hcard_ge : 2 ≤ Nat.card (P ⧸ A) := by
          rw [← hq₀_ord]; exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard q₀)
        omega
      rwa [Subgroup.index_eq_card]
    obtain ⟨n, hn_card⟩ := hP.exists_card_eq
    rcases nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hn_card hcyc hidx2 with
      ⟨e⟩ | ⟨hn4, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn4, ⟨e⟩⟩
    · exfalso
      obtain ⟨e⟩ := e
      have hn2 : 2 ≤ n := by
        have hlt : 2 < 2 ^ n := by
          have hmul := A.card_mul_index
          rw [hk_card, hidx2, hn_card] at hmul
          have : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge2
          omega
        by_contra h; interval_cases n <;> norm_num at hlt
      let x₁ : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1))) :=
        (Multiplicative.ofAdd 1, 1)
      let x₂ : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1))) :=
        (1, Multiplicative.ofAdd ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))))
      have hx₁ : orderOf (e.symm x₁) = 2 := by
        rw [MulEquiv.orderOf_eq]; refine orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩
        · ext
          · change Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1
            rw [← ofAdd_nsmul, two_smul, ← Nat.cast_one, ← Nat.cast_add,
              show (1 + 1 : ℕ) = 2 by rfl, ZMod.natCast_self]; rfl
          · simp [x₁]
        · intro h; have := congrArg (fun p ↦ Multiplicative.toAdd p.1) h; simp [x₁] at this
      have hx₂ : orderOf (e.symm x₂) = 2 := by
        rw [MulEquiv.orderOf_eq]; refine orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩
        · ext
          · simp [x₂]
          · change Multiplicative.ofAdd ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) ^ 2 = 1
            rw [← ofAdd_nsmul, two_smul, ← Nat.cast_add, ← two_mul, ← pow_succ',
              show n - 2 + 1 = n - 1 by omega, ZMod.natCast_self]; rfl
        · intro h
          have h0 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
            simpa [x₂] using congrArg (fun p ↦ Multiplicative.toAdd p.2) h
          have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
          have hlt : 2 ^ (n - 2) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          exact absurd (Nat.le_of_dvd (by positivity) hd) (by omega)
      have heq := huniq (e.symm x₁) (e.symm x₂) hx₁ hx₂
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers (e.symm x₁))
      have hval : x₂ ^ m = x₁ := by
        have := congrArg e hm; rwa [map_zpow, e.apply_symm_apply, e.apply_symm_apply] at this
      have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
        simpa [x₁, x₂] using congrArg Prod.fst hval
      exact one_ne_zero (congrArg Multiplicative.toAdd h1).symm
    · exfalso
      let x₁ : ModularMaximalCyclicGroup 2 (n - 3) := SplitMetacyclicGroup.s _ _ _ _
      let x₂ : ModularMaximalCyclicGroup 2 (n - 3) :=
        SemidirectProduct.inl (Multiplicative.ofAdd ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 3 + 2))))
      have hx₁ : orderOf (e.symm x₁) = 2 := by
        rw [MulEquiv.orderOf_eq]; refine orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩
        · dsimp only [x₁]; rw [SplitMetacyclicGroup.s_def, ← map_pow]
          have : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
            rw [← ofAdd_nsmul, two_smul]; change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
            rw [← Nat.cast_one, ← Nat.cast_add, show (1 + 1 : ℕ) = 2 by rfl, ZMod.natCast_self]; rfl
          rw [this, map_one]
        · intro h; have := congrArg (fun g ↦ Multiplicative.toAdd g.right) h; simp [x₁] at this
      have hx₂ : orderOf (e.symm x₂) = 2 := by
        rw [MulEquiv.orderOf_eq]; refine orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩
        · dsimp only [x₂]
          rw [← map_pow, ← ofAdd_nsmul, two_smul, ← Nat.cast_add, ← two_mul, ← pow_succ',
            show n - 2 + 1 = n - 3 + 2 by omega, ZMod.natCast_self]; rfl
        · intro h
          have h0 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 3 + 2))) = 0 := by
            simpa [x₂] using congrArg (fun g ↦ Multiplicative.toAdd g.left) h
          have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
          have hlt : 2 ^ (n - 2) < 2 ^ (n - 3 + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          exact absurd (Nat.le_of_dvd (by positivity) hd) (by omega)
      have heq := huniq (e.symm x₁) (e.symm x₂) hx₁ hx₂
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers (e.symm x₁))
      have hval : x₂ ^ m = x₁ := by
        have := congrArg e hm; rwa [map_zpow, e.apply_symm_apply, e.apply_symm_apply] at this
      have h1 := congrArg SemidirectProduct.rightHom hval
      rw [map_zpow] at h1
      have h2 : SemidirectProduct.rightHom x₂ = 1 :=
        SemidirectProduct.rightHom_inl _
      rw [h2, one_zpow] at h1
      have h1' : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
        simpa [x₁, SplitMetacyclicGroup.s_def] using h1
      exact one_ne_zero (congrArg Multiplicative.toAdd h1').symm
    · exfalso
      have : NeZero (2 ^ (n - 1)) := ⟨by positivity⟩
      have hx₁ : orderOf (e.symm (DihedralGroup.sr (0 : ZMod (2 ^ (n - 1))))) = 2 := by
        rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_sr]
      have hx₂ : orderOf (e.symm (DihedralGroup.sr (1 : ZMod (2 ^ (n - 1))))) = 2 := by
        rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_sr]
      have heq := huniq _ _ hx₁ hx₂
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers _)
      have hval : (DihedralGroup.sr (1 : ZMod (2 ^ (n - 1)))) ^ m = DihedralGroup.sr 0 := by
        have := congrArg e hm; rwa [map_zpow, e.apply_symm_apply, e.apply_symm_apply] at this
      have hsq1 : (DihedralGroup.sr (1 : ZMod (2 ^ (n - 1)))) ^ 2 = 1 := by
        rw [sq, DihedralGroup.sr_mul_self]
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul, zpow_mul, zpow_two, ← sq, hsq1, one_zpow] at hval
        exact TauCeti.dihedralSr_ne_one 0 hval.symm
      · rw [zpow_add, zpow_mul, zpow_two, ← sq, hsq1, one_zpow, one_mul, zpow_one] at hval
        have h10 : (1 : ZMod (2 ^ (n - 1))) = 0 := DihedralGroup.sr.inj hval
        have : Fact (1 < 2 ^ (n - 1)) := ⟨by
          calc 1 < 2 ^ 2 := by decide
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)⟩
        exact absurd (congrArg ZMod.val h10) (by rw [ZMod.val_one, ZMod.val_zero]; decide)
    · exact ⟨n - 2, by omega, ⟨e⟩⟩
    · exfalso
      let x₁ : SemidihedralGroup (n - 4) := SplitMetacyclicGroup.s _ _ _ _
      let x₂ : SemidihedralGroup (n - 4) :=
        SemidirectProduct.inl (Multiplicative.ofAdd ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 4 + 3))))
      have hx₁ : orderOf (e.symm x₁) = 2 := by
        rw [MulEquiv.orderOf_eq]; refine orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩
        · dsimp only [x₁]; rw [SplitMetacyclicGroup.s_def, ← map_pow]
          have : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
            rw [← ofAdd_nsmul, two_smul]; change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
            rw [← Nat.cast_one, ← Nat.cast_add, show (1 + 1 : ℕ) = 2 by rfl, ZMod.natCast_self]; rfl
          rw [this, map_one]
        · intro h; have := congrArg (fun g ↦ Multiplicative.toAdd g.right) h; simp [x₁] at this
      have hx₂ : orderOf (e.symm x₂) = 2 := by
        rw [MulEquiv.orderOf_eq]; refine orderOf_eq_prime_iff.mpr ⟨?_, ?_⟩
        · dsimp only [x₂]
          rw [← map_pow, ← ofAdd_nsmul, two_smul, ← Nat.cast_add, ← two_mul, ← pow_succ',
            show n - 2 + 1 = n - 4 + 3 by omega, ZMod.natCast_self]; rfl
        · intro h
          have h0 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 4 + 3))) = 0 := by
            simpa [x₂] using congrArg (fun g ↦ Multiplicative.toAdd g.left) h
          have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
          have hlt : 2 ^ (n - 2) < 2 ^ (n - 4 + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
          exact absurd (Nat.le_of_dvd (by positivity) hd) (by omega)
      have heq := huniq (e.symm x₁) (e.symm x₂) hx₁ hx₂
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers (e.symm x₁))
      have hval : x₂ ^ m = x₁ := by
        have := congrArg e hm; rwa [map_zpow, e.apply_symm_apply, e.apply_symm_apply] at this
      have h1 := congrArg SemidirectProduct.rightHom hval
      rw [map_zpow] at h1
      have h2 : SemidirectProduct.rightHom x₂ = 1 :=
        SemidirectProduct.rightHom_inl _
      rw [h2, one_zpow] at h1
      have h1' : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
        simpa [x₁, SplitMetacyclicGroup.s_def] using h1
      exact one_ne_zero (congrArg Multiplicative.toAdd h1').symm

/-- Every finite $p$-group containing no subgroup isomorphic to $C_p \times C_p$ satisfies the
Frobenius criterion. -/
theorem satisfiesFrobeniusCriterion_of_no_elemAbelian_sq (hP : IsPGroup p P)
    (hno : ∀ H : Subgroup P, ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    Group.SatisfiesFrobeniusCriterion P := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hP hno with hcyc | ⟨k, hk, ⟨e⟩⟩
    · exact Or.inl hcyc
    · exact Or.inr (Or.inr ⟨2 ^ k, by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk, ⟨e⟩⟩)
  · exact Or.inl (isCyclic_of_odd_of_no_elemAbelian_sq hp2 hP hno)

/-- **Coprime fixed-point-free action obstruction**: if a finite $r$-group $R$ acts on a nontrivial
finite $q$-group $N$ ($r, q$ distinct primes) with no nonidentity fixed points (i.e., for every
$g \in R \setminus \{1\}$ and $x \in N \setminus \{1\}$, $\varphi(g)(x) \neq x$), then $R$ contains
no subgroup isomorphic to $C_r \times C_r$ and hence satisfies the Frobenius criterion. -/
theorem satisfiesFrobeniusCriterion_of_fixedPointFree_act {r q : ℕ} [hr : Fact r.Prime]
    [hq : Fact q.Prime] (hrq : r ≠ q) {R N : Type*} [Group R] [Finite R] [Group N] [Finite N]
    [Nontrivial N] (hR : IsPGroup r R) (hN : IsPGroup q N) (φ : R →* MulAut N)
    (hfpf : ∀ g : R, g ≠ 1 → ∀ x : N, φ g x = x → x = 1) :
    Group.SatisfiesFrobeniusCriterion R := by
  classical
  have : NeZero r := ⟨hr.out.ne_zero⟩
  refine satisfiesFrobeniusCriterion_of_no_elemAbelian_sq hR fun H ⟨e⟩ ↦ ?_
  let E := Multiplicative (ZMod r) × Multiplicative (ZMod r)
  let ψ : E →* MulAut N := φ.comp (H.subtype.comp e.symm.toMonoidHom)
  have hψ_fpf : ∀ g : E, g ≠ 1 → ∀ x : N, ψ g x = x → x = 1 := fun g hg x hx ↦
    hfpf (e.symm g).val (fun h1 ↦ hg (e.symm.injective (Subtype.ext (by simpa using h1)))) x hx
  obtain ⟨v, hv_mem, hv_ord⟩ := hN.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
  let Z := Subgroup.center N
  have hZ_inv : ∀ g : E, ∀ z ∈ Z, ψ g z ∈ Z := fun g z hz ↦ by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro y
    obtain ⟨w, rfl⟩ := (ψ g).surjective y
    rw [← map_mul, hz w, map_mul]
  let vz : Z := ⟨v, hv_mem.2⟩
  let actZ : E → Z → Z := fun g z ↦ ⟨ψ g z.val, hZ_inv g z.val z.property⟩
  have hactZ_one : ∀ z : Z, actZ 1 z = z := fun z ↦ Subtype.ext (by simp [actZ])
  have hactZ_mul : ∀ g h : E, ∀ z : Z, actZ (g * h) z = actZ g (actZ h z) := fun g h z ↦
    Subtype.ext (by simp [actZ])
  have hactZ_hom : ∀ g : E, ∀ x y : Z, actZ g (x * y) = actZ g x * actZ g y := fun g x y ↦
    Subtype.ext (map_mul (ψ g) x.val y.val)
  have hactZ_prod : ∀ (g : E) (s : Finset E) (f : E → Z),
      actZ g (∏ i ∈ s, f i) = ∏ i ∈ s, actZ g (f i) := by
    intro g s f
    induction s using Finset.induction_on with
    | empty => exact Subtype.ext (map_one (ψ g))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hactZ_hom, ih]
  have hprod_sub_eq_one : ∀ U : Subgroup E, U ≠ ⊥ →
      ∏ g ∈ (Finset.univ.filter fun g : E ↦ g ∈ U), actZ g vz = 1 := by
    intro U hU
    have hntU : Nontrivial U := (Subgroup.nontrivial_iff_ne_bot U).mpr hU
    obtain ⟨h, hh⟩ := exists_ne (1 : U)
    have hh1 : h.val ≠ 1 := fun h1 ↦ hh (Subtype.ext h1)
    let P := ∏ g ∈ (Finset.univ.filter fun g : E ↦ g ∈ U), actZ g vz
    have hfix : actZ h.val P = P := by
      dsimp only [P]
      rw [hactZ_prod]
      refine Finset.prod_bij (fun g _ ↦ h.val * g) ?_ ?_ ?_ ?_
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact mul_mem h.property hg
      · intro a _ b _ hab; exact mul_left_cancel hab
      · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact ⟨h.val⁻¹ * g, by simp [mul_mem (inv_mem h.property) hg], by group⟩
      · intro g _; exact (hactZ_mul h.val g vz).symm
    exact Subtype.ext (hψ_fpf h.val hh1 P.val (congrArg Subtype.val hfix))
  let L : Option (ZMod r) → Subgroup E
    | none => Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod r), (1 : Multiplicative (ZMod r)))
    | some a => Subgroup.zpowers (Multiplicative.ofAdd a, Multiplicative.ofAdd (1 : ZMod r))
  have hL_ne_bot : ∀ i : Option (ZMod r), L i ≠ ⊥ := by
    rintro (_ | a) h
    · have hmem : (Multiplicative.ofAdd (1 : ZMod r), (1 : Multiplicative (ZMod r))) ∈
          (⊥ : Subgroup E) := h ▸ Subgroup.mem_zpowers _
      rw [Subgroup.mem_bot] at hmem
      exact one_ne_zero (congrArg (fun p : E ↦ Multiplicative.toAdd p.1) hmem)
    · have hmem : (Multiplicative.ofAdd a, Multiplicative.ofAdd (1 : ZMod r)) ∈
          (⊥ : Subgroup E) := h ▸ Subgroup.mem_zpowers _
      rw [Subgroup.mem_bot] at hmem
      exact one_ne_zero (congrArg (fun p : E ↦ Multiplicative.toAdd p.2) hmem)
  have hzpow_pair : ∀ (u v : ZMod r) (m : ℤ),
      ((Multiplicative.ofAdd u, Multiplicative.ofAdd v) : E) ^ m =
        (Multiplicative.ofAdd ((m : ZMod r) * u), Multiplicative.ofAdd ((m : ZMod r) * v)) := by
    intro u v m
    ext
    · change (Multiplicative.ofAdd u) ^ m = Multiplicative.ofAdd ((m : ZMod r) * u)
      rw [← ofAdd_zsmul, zsmul_eq_mul]
    · change (Multiplicative.ofAdd v) ^ m = Multiplicative.ofAdd ((m : ZMod r) * v)
      rw [← ofAdd_zsmul, zsmul_eq_mul]
  have hmem_L_iff : ∀ g : E, g ≠ 1 → ∃! i : Option (ZMod r), g ∈ L i := by
    intro ⟨a, b⟩ hne
    by_cases hb : Multiplicative.toAdd b = 0
    · have ha : Multiplicative.toAdd a ≠ 0 := fun ha0 ↦
        hne (Prod.ext (Multiplicative.toAdd.injective ha0) (Multiplicative.toAdd.injective hb))
      refine ⟨none, ?_, ?_⟩
      · change (a, b) ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod r),
          (1 : Multiplicative (ZMod r)))
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨((Multiplicative.toAdd a).val : ℤ), ?_⟩
        have h10 : ((1 : Multiplicative (ZMod r))) = Multiplicative.ofAdd (0 : ZMod r) := rfl
        rw [h10, hzpow_pair, mul_one, mul_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact Prod.ext rfl (Multiplicative.toAdd.injective hb.symm)
      · rintro (_ | c) hc
        · rfl
        · exfalso
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hc
          rw [hzpow_pair, mul_one] at hm
          have hb0 : (m : ZMod r) = 0 := by
            have := congrArg (fun p : E ↦ Multiplicative.toAdd p.2) hm
            simpa [hb] using this
          have ha0 : Multiplicative.toAdd a = 0 := by
            have := congrArg (fun p : E ↦ Multiplicative.toAdd p.1) hm
            have h1 : (m : ZMod r) * c = Multiplicative.toAdd a := by simpa using this
            rw [hb0, zero_mul] at h1; exact h1.symm
          exact ha ha0
    · let c : ZMod r := Multiplicative.toAdd a * (Multiplicative.toAdd b)⁻¹
      refine ⟨some c, ?_, ?_⟩
      · change (a, b) ∈ Subgroup.zpowers (Multiplicative.ofAdd c, Multiplicative.ofAdd (1 : ZMod r))
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨((Multiplicative.toAdd b).val : ℤ), ?_⟩
        rw [hzpow_pair, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
        refine Prod.ext (Multiplicative.toAdd.injective ?_) rfl
        simp only [toAdd_ofAdd, c]
        rw [mul_comm (Multiplicative.toAdd b), mul_assoc, inv_mul_cancel₀ hb, mul_one]
      · rintro (_ | c') hc'
        · exfalso
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hc'
          have h10 : ((1 : Multiplicative (ZMod r))) = Multiplicative.ofAdd (0 : ZMod r) := rfl
          rw [h10, hzpow_pair, mul_zero] at hm
          exact hb (congrArg (fun p : E ↦ Multiplicative.toAdd p.2) hm).symm
        · congr 1
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hc'
          rw [hzpow_pair, mul_one] at hm
          have hm_b : (m : ZMod r) = Multiplicative.toAdd b := by
            simpa using congrArg (fun p : E ↦ Multiplicative.toAdd p.2) hm
          have hm_a : (m : ZMod r) * c' = Multiplicative.toAdd a := by
            simpa using congrArg (fun p : E ↦ Multiplicative.toAdd p.1) hm
          rw [hm_b] at hm_a
          calc c' = (Multiplicative.toAdd b)⁻¹ * (Multiplicative.toAdd b * c') := by
                rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
            _ = c := by rw [hm_a, mul_comm]
  have hprod_all : (∏ g : E, actZ g vz) = 1 := by
    have h1 := hprod_sub_eq_one ⊤ (by
      intro hbot
      have : (Multiplicative.ofAdd (1 : ZMod r), (1 : Multiplicative (ZMod r))) = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top _)
      exact one_ne_zero (congrArg (fun p : E ↦ Multiplicative.toAdd p.1) this))
    simpa using h1
  have hprod_lines : ∏ i : Option (ZMod r), ∏ g ∈ (Finset.univ.filter fun g : E ↦ g ∈ L i),
      actZ g vz = 1 :=
    Finset.prod_eq_one fun i _ ↦ hprod_sub_eq_one (L i) (hL_ne_bot i)
  have hsplit_line : ∀ i : Option (ZMod r),
      ∏ g ∈ (Finset.univ.filter fun g : E ↦ g ∈ L i), actZ g vz =
        vz * ∏ g ∈ (Finset.univ.filter fun g : E ↦ g ∈ L i ∧ g ≠ 1), actZ g vz := fun i ↦ by
    have hEq : (Finset.univ.filter fun g : E ↦ g ∈ L i) =
        insert 1 (Finset.univ.filter fun g : E ↦ g ∈ L i ∧ g ≠ 1) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hg1 : g = 1
      · simp [hg1, one_mem]
      · simp [hg1]
    rw [hEq, Finset.prod_insert (by simp), hactZ_one]
  have hbiUnion : (Finset.univ : Finset (Option (ZMod r))).biUnion
      (fun i ↦ Finset.univ.filter fun g : E ↦ g ∈ L i ∧ g ≠ 1) = Finset.univ.erase 1 := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hne⟩ ↦ ⟨hne, trivial⟩,
      fun ⟨hne, _⟩ ↦ let ⟨i, hi, _⟩ := hmem_L_iff g hne; ⟨i, hi, hne⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (ZMod r))))
      (fun i ↦ Finset.univ.filter fun g : E ↦ g ∈ L i ∧ g ≠ 1) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgi hgj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
    obtain ⟨k, _, hk⟩ := hmem_L_iff g hgi.2
    exact hij ((hk i hgi.1).trans (hk j hgj.1).symm)
  have hprod_non1 : ∏ i : Option (ZMod r),
      ∏ g ∈ (Finset.univ.filter fun g : E ↦ g ∈ L i ∧ g ≠ 1), actZ g vz =
      ∏ g ∈ Finset.univ.erase (1 : E), actZ g vz := by
    rw [← Finset.prod_biUnion hdisj, hbiUnion]
  have hvr : vz ^ r = 1 := by
    have hcalc : (1 : Z) = vz ^ (r + 1) * ∏ g ∈ Finset.univ.erase (1 : E), actZ g vz := by
      rw [← hprod_lines]
      simp_rw [hsplit_line]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hprod_non1]
      congr 1
      rw [Finset.card_univ, Fintype.card_option, ZMod.card]
    have hall_split : vz * ∏ g ∈ Finset.univ.erase (1 : E), actZ g vz = 1 := by
      have h1 := Finset.mul_prod_erase (Finset.univ : Finset E) (fun g : E ↦ actZ g vz)
        (Finset.mem_univ 1)
      rw [hactZ_one, hprod_all] at h1
      exact h1
    rw [pow_succ, mul_assoc, hall_split, mul_one] at hcalc
    exact hcalc.symm
  have hv_r : v ^ r = 1 := congrArg Subtype.val hvr
  have hdvd : q ∣ r := hv_ord ▸ orderOf_dvd_of_pow_eq_one hv_r
  rcases (Nat.dvd_prime hr.out).mp hdvd with hq1 | hqr
  · exact hq.out.ne_one hq1
  · exact hrq hqr.symm

private lemma exists_two_subgroups_card_eq_of_prod_zmod :
    ∃ H₁ H₂ : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)),
      H₁ ≠ H₂ ∧ Nat.card H₁ = p ∧ Nat.card H₂ = p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  let a₁ : Multiplicative (ZMod p) × Multiplicative (ZMod p) := (Multiplicative.ofAdd 1, 1)
  let a₂ : Multiplicative (ZMod p) × Multiplicative (ZMod p) := (1, Multiplicative.ofAdd 1)
  have h1p : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl
  have ha₁ : orderOf a₁ = p := orderOf_eq_prime_iff.mpr
    ⟨Prod.ext h1p (one_pow p), fun h ↦ one_ne_zero (α := ZMod p)
      (by simpa [a₁] using congrArg (fun q ↦ Multiplicative.toAdd q.1) h)⟩
  have ha₂ : orderOf a₂ = p := orderOf_eq_prime_iff.mpr
    ⟨Prod.ext (one_pow p) h1p, fun h ↦ one_ne_zero (α := ZMod p)
      (by simpa [a₂] using congrArg (fun q ↦ Multiplicative.toAdd q.2) h)⟩
  refine ⟨Subgroup.zpowers a₁, Subgroup.zpowers a₂, fun heq ↦ ?_,
    by rw [Nat.card_zpowers, ha₁], by rw [Nat.card_zpowers, ha₂]⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers a₁)
  have hfst : (1 : Multiplicative (ZMod p)) = Multiplicative.ofAdd 1 := by
    simpa [a₁, a₂] using congrArg Prod.fst hm
  exact one_ne_zero (congrArg Multiplicative.toAdd hfst).symm

/-- **Burnside's Unique-Subgroup-of-Order-$p$ Theorem**: a nontrivial finite $p$-group $P$ has a
unique subgroup of order $p$ if and only if $P$ is either cyclic or a generalized quaternion
$2$-group $Q_{2^{k+2}}$ ($k \ge 1$). -/
theorem existsUnique_subgroup_card_eq_prime_iff [Nontrivial P] (hP : IsPGroup p P) :
    (∃! H : Subgroup P, Nat.card H = p) ↔
      IsCyclic P ∨ (p = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k))) := by
  refine ⟨fun ⟨_, _, huniq⟩ ↦ ?_, fun hcls ↦ ?_⟩
  · have hno : ∀ K : Subgroup P,
        ¬ Nonempty (K ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
      rintro K ⟨e⟩
      obtain ⟨H₁, H₂, hne, h1, h2⟩ := exists_two_subgroups_card_eq_of_prod_zmod (p := p)
      let f := K.subtype.comp e.symm.toMonoidHom
      have hf : Function.Injective f := K.subtype_injective.comp e.symm.injective
      have hm₁ : Nat.card (H₁.map f) = p := by rwa [Subgroup.card_map_of_injective hf]
      have hm₂ : Nat.card (H₂.map f) = p := by rwa [Subgroup.card_map_of_injective hf]
      exact hne (Subgroup.map_injective hf ((huniq _ hm₁).trans (huniq _ hm₂).symm))
    by_cases hp2 : p = 2
    · rcases isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq (hp2 ▸ hP) (hp2 ▸ hno) with
        hcyc | hquat
      · exact Or.inl hcyc
      · exact Or.inr ⟨hp2, hquat⟩
    · exact Or.inl (isCyclic_of_odd_of_no_elemAbelian_sq hp2 hP hno)
  · rcases hcls with hcyc | ⟨rfl, k, -, ⟨e⟩⟩
    · obtain ⟨r, hr⟩ := hP.exists_card_eq
      have hr_pos : 1 ≤ r := by
        have hlt : 1 < p ^ r := hr ▸ Finite.one_lt_card
        by_contra h; rw [show r = 0 by omega, pow_zero] at hlt; omega
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
      let H₀ := Subgroup.zpowers (g ^ (p ^ (r - 1)))
      have hcard₀ : Nat.card H₀ = p := by
        rw [Nat.card_zpowers, orderOf_pow, hg, hr,
          Nat.gcd_eq_right (pow_dvd_pow p (by omega)),
          Nat.pow_div (by omega) hp.out.pos, Nat.sub_sub_self hr_pos, pow_one]
      exact ⟨H₀, hcard₀, fun H hH ↦ IsCyclic.subgroup_eq_iff_card_eq.mpr (hH.trans hcard₀.symm)⟩
    · have hne0 : (2 ^ k : ℕ) ≠ 0 := pow_ne_zero k (by decide)
      let H₀ : Subgroup P :=
        (Subgroup.zpowers (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)))).comap
          e.toMonoidHom
      have hmap₀ :
          H₀.map e.toMonoidHom =
            Subgroup.zpowers (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))) :=
        Subgroup.map_comap_eq_self_of_surjective e.surjective _
      have hcard₀ : Nat.card H₀ = 2 := by
        rw [← Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective, hmap₀,
          (QuaternionGroup.natCard_subgroup_eq_two_iff hne0).mpr rfl]
      refine ⟨H₀, hcard₀, fun H hH ↦ ?_⟩
      have hmap :
          H.map e.toMonoidHom =
            Subgroup.zpowers (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))) :=
        (QuaternionGroup.natCard_subgroup_eq_two_iff hne0).mp
          (by rw [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective, hH])
      rw [← Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective H, hmap]

/-- Sharpness of `[Nontrivial P]` in `IsPGroup.existsUnique_subgroup_card_eq_prime_iff`:
the trivial cyclic $p$-group `Multiplicative (ZMod 1)` has no subgroup of order $p$. -/
theorem not_existsUnique_subgroup_card_eq_prime_multiplicative_zmod_one :
    ¬ ∃! H : Subgroup (Multiplicative (ZMod 1)), Nat.card H = p := by
  rintro ⟨H, hH, -⟩
  have hd := H.card_subgroup_dvd_card
  rw [hH, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
  exact hp.out.ne_one (Nat.eq_one_of_dvd_one hd)

end BurnsideUniqueOrderP

section Witnesses

/-- Positive non-cyclic witness for `IsPGroup.existsUnique_subgroup_card_eq_prime_iff`:
`QuaternionGroup 2` ($Q_8$) has a unique subgroup of order $2$. -/
theorem existsUnique_subgroup_card_eq_two_quaternion_two :
    ∃! H : Subgroup (QuaternionGroup 2), Nat.card H = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by rw [QuaternionGroup.nat_card]; decide
  have hP : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card hcard
  have : Nontrivial (QuaternionGroup 2) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  exact (existsUnique_subgroup_card_eq_prime_iff hP).mpr
    (Or.inr ⟨rfl, 1, le_rfl, ⟨MulEquiv.refl _⟩⟩)

/-- Negative witness for `IsPGroup.existsUnique_subgroup_card_eq_prime_iff`: the non-cyclic
elementary abelian $3$-group $C_3 \times C_3$ does not have a unique subgroup of order $3$. -/
theorem not_existsUnique_subgroup_card_eq_three_zmod_three_prod :
    ¬ ∃! H : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)), Nat.card H = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨H₁, H₂, hne, h1, h2⟩ := exists_two_subgroups_card_eq_of_prod_zmod (p := 3)
  exact fun ⟨_, _, huniq⟩ ↦ hne ((huniq H₁ h1).trans (huniq H₂ h2).symm)

end Witnesses

end IsPGroup
