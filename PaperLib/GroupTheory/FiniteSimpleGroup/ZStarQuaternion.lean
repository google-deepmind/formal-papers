module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.PGroup.NormalAbelian
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Transfer

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic $2$-Nilpotency and Unique-Involution Finite $2$-Groups

This module supplies two structural finite-group ingredients needed in the reduction of
Glauberman's $Z^*$-Theorem to Brauer–Suzuki:

1. **Burnside $2$-nilpotency for cyclic Sylow $2$-subgroups**: a finite group whose Sylow
   $2$-subgroup is cyclic is $2$-nilpotent (`isPNilpotent_two_of_isCyclic_sylow`).
2. **Unique-involution classification of finite $2$-groups**: a finite $2$-group with at most
   one element of order $2$ is either cyclic or isomorphic to a generalized quaternion group
   `QuaternionGroup (2 ^ (m - 1))` with $m \ge 2$ (`isCyclic_or_quaternion_of_unique_involution`).

## Main declarations

- `PraegerSocle.isPNilpotent_two_of_isCyclic_sylow`
- `PraegerSocle.isCyclic_of_comm_unique_involution`
- `PraegerSocle.isCyclic_or_quaternion_of_unique_involution`
-/

@[expose] public section

namespace PraegerSocle

section CyclicTwoNilpotent

/-- A finite group with a cyclic Sylow $2$-subgroup is $2$-nilpotent (Burnside transfer). -/
theorem isPNilpotent_two_of_isCyclic_sylow {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hP : IsCyclic P) : Group.IsPNilpotent 2 G := by
  by_cases h2 : 2 ∣ Nat.card G
  · have hmin : (Nat.card G).minFac = 2 := by
      have hge : 2 ≤ (Nat.card G).minFac := (Nat.minFac_prime (by
        intro h1; rw [h1] at h2; omega)).two_le
      have hle : (Nat.card G).minFac ≤ 2 :=
        Nat.minFac_le_of_dvd (by decide) h2
      omega
    have hcomp := hP.isComplement' hmin
    set N := (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hmin)).ker
    have hN_ndvd : ¬ 2 ∣ Nat.card N := by
      rw [← hcomp.index_eq_card]
      exact P.not_dvd_index
    have hN_pi : IsPiGroup ({2}ᶜ : Set ℕ) N := by
      rw [isPiGroup_iff_prime_dvd_card]
      intro q _ hqdvd hq2
      rw [Set.mem_singleton_iff] at hq2
      exact hN_ndvd (hq2 ▸ hqdvd)
    rw [Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two]
    refine ⟨N, inferInstance, hN_pi, fun Q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
    have hN_norm : N.Normal := inferInstance
    have hconj : N.map (MulAut.conj g).toMonoidHom = N := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hN_norm.conj_mem y hy g
      · intro hx
        refine ⟨g⁻¹ * x * g, by simpa using hN_norm.conj_mem x hx g⁻¹, by group⟩
    have hQ : ((g • P : Sylow 2 G) : Subgroup G) =
        (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
      ext x
      simp only [Subgroup.mem_map]
      rfl
    rw [hQ, ← hconj]
    have hmap : Subgroup.IsComplement' (N.map (MulAut.conj g).toMonoidHom)
        ((P : Subgroup G).map (MulAut.conj g).toMonoidHom) := by
      let f := MulAut.conj g
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
          ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
        rcases ha₁ with ⟨x₁, hx₁, rfl⟩; rcases hb₁ with ⟨y₁, hy₁, rfl⟩
        rcases ha₂ with ⟨x₂, hx₂, rfl⟩; rcases hb₂ with ⟨y₂, hy₂, rfl⟩
        have hmul : f (x₁ * y₁) = f (x₂ * y₂) := by simpa [f] using heq
        have hxy : x₁ * y₁ = x₂ * y₂ := f.injective hmul
        have hpair :=
          hcomp.1 (a₁ := (⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)) (a₂ := (⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩)) hxy
        have hx : x₁ = x₂ := congrArg (fun p ↦ p.1.val) hpair
        have hy : y₁ = y₂ := congrArg (fun p ↦ p.2.val) hpair
        ext <;> simp [hx, hy]
      · intro z
        obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ := hcomp.2 (f.symm z)
        refine ⟨(⟨f x, ⟨x, hx, rfl⟩⟩, ⟨f y, ⟨y, hy, rfl⟩⟩), ?_⟩
        change f x * f y = z
        dsimp only at hxy
        rw [← map_mul, hxy, MulEquiv.apply_symm_apply]
    exact hmap
  · rw [Group.isPNilpotent_iff_exists_normal_isComplement'_sylow Nat.prime_two]
    have htop_pi : IsPiGroup ({2}ᶜ : Set ℕ) (⊤ : Subgroup G) := by
      rw [isPiGroup_iff_prime_dvd_card]
      intro q _ hqdvd hq2
      rw [Set.mem_singleton_iff] at hq2
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv] at hqdvd
      exact h2 (hq2 ▸ hqdvd)
    refine ⟨⊤, inferInstance, htop_pi, fun Q ↦ ?_⟩
    have hQ_bot : (Q : Subgroup G) = ⊥ := by
      obtain ⟨k, hk⟩ := Q.isPGroup.exists_card_eq
      have hk0 : k = 0 := by
        by_contra hne
        have h2Q : 2 ∣ Nat.card Q := hk ▸ dvd_pow_self 2 hne
        exact h2 (dvd_trans h2Q (Subgroup.card_subgroup_dvd_card _))
      exact Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
    rw [hQ_bot]
    exact Subgroup.isComplement'_top_bot

end CyclicTwoNilpotent

section UniqueInvolution

private lemma exists_orderOf_eq_two_pow {P : Type*} [Group P] (hP : IsPGroup 2 P) (x : P) :
    ∃ k : ℕ, orderOf x = 2 ^ k := by
  obtain ⟨k, hk⟩ := hP x
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨j, hj⟩

private lemma zmod_two_pow_sq_eq_one {m : ℕ} (hm : 2 ≤ m) {u : ZMod (2 ^ m)}
    (hu : u ^ 2 = 1) :
    u = 1 ∨ u = -1 ∨ u = 1 + (2 ^ (m - 1) : ℕ) ∨ u = -1 + (2 ^ (m - 1) : ℕ) := by
  have _ : NeZero (2 ^ m) := ⟨by positivity⟩
  set k := u.val
  have hk_lt : k < 2 ^ m := ZMod.val_lt u
  have h4_le : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h1le : 1 ≤ k + 2 ^ m := by omega
  have hdvd : 2 ^ m ∣ (k + 1) * (k + 2 ^ m - 1) := by
    have h1 : ((k : ZMod (2 ^ m)) - 1) * ((k : ZMod (2 ^ m)) + 1) = 0 := by
      have : (k : ZMod (2 ^ m)) ^ 2 = 1 := by simpa [k] using hu
      linear_combination this
    have hcast : (((k + 1) * (k + 2 ^ m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h1le, Nat.cast_add,
        Nat.cast_one, ZMod.natCast_self, add_zero]
      linear_combination h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hk_odd : Odd k := by
    by_contra hnot
    have hev : Even k := Nat.not_odd_iff_even.mp hnot
    obtain ⟨r, hr⟩ := hev
    have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have h2u : (2 : ℕ) ∣ k * k := ⟨r * k, by rw [hr]; ring⟩
    have hmod : (k * k : ℕ) % 2 ^ m = 1 := by
      have hcast : ((k * k : ℕ) : ZMod (2 ^ m)) = 1 := by
        push_cast; simpa [k, sq] using hu
      have hval := congrArg ZMod.val hcast
      have _ : Fact (1 < 2 ^ m) := ⟨by omega⟩
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have h21 : 2 ∣ 1 := by
      have hq : k * k = 2 ^ m * (k * k / 2 ^ m) + 1 := by
        have := (Nat.div_add_mod (k * k) (2 ^ m)).symm
        rwa [hmod] at this
      have hdiv : 2 ∣ 2 ^ m * (k * k / 2 ^ m) := dvd_mul_of_dvd_left h2dvd _
      rw [hq] at h2u
      exact (Nat.dvd_add_right hdiv).mp h2u
    omega
  have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hdiff : (k + 1) + (2 ^ m - 2) = k + 2 ^ m - 1 := by omega
  have hcases : 2 ^ (m - 1) ∣ (k + 1) ∨ 2 ^ (m - 1) ∣ (k + 2 ^ m - 1) := by
    by_cases h4a : 4 ∣ k + 1
    · have h4b : ¬ 4 ∣ k + 2 ^ m - 1 := by
        intro h4b
        have h4m : 4 ∣ 2 ^ m := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.pow_dvd_pow 2 hm
        have h4d : 4 ∣ 2 ^ m - 2 := (Nat.dvd_add_right h4a).mp (hdiff ▸ h4b)
        have h42 : 4 ∣ 2 := by
          have hsplit : 2 ^ m = (2 ^ m - 2) + 2 := by omega
          rw [hsplit] at h4m
          exact (Nat.dvd_add_right h4d).mp h4m
        omega
      have h2b : 2 ∣ k + 2 ^ m - 1 := by
        obtain ⟨r, hr⟩ := hk_odd
        obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : m ≠ 0)
        exact ⟨r + t, by omega⟩
      obtain ⟨s, hs⟩ := h2b
      have hs_odd : ¬ 2 ∣ s := fun ⟨q, hq⟩ ↦ h4b ⟨q, by omega⟩
      have hdvd' : 2 ^ (m - 1) ∣ (k + 1) * s := by
        have hmul : 2 * 2 ^ (m - 1) ∣ 2 * ((k + 1) * s) := by
          rw [← hpow_m, show 2 * ((k + 1) * s) = (k + 1) * (2 * s) by ring, ← hs]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hmul
      have hcop : Nat.Coprime (2 ^ (m - 1)) s :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hs_odd).pow_left _
      exact Or.inl (hcop.dvd_of_dvd_mul_right hdvd')
    · have h2a : 2 ∣ k + 1 := by obtain ⟨r, hr⟩ := hk_odd; exact ⟨r + 1, by omega⟩
      obtain ⟨s, hs⟩ := h2a
      have hs_odd : ¬ 2 ∣ s := fun ⟨q, hq⟩ ↦ h4a ⟨q, by omega⟩
      have hdvd' : 2 ^ (m - 1) ∣ s * (k + 2 ^ m - 1) := by
        have hmul : 2 * 2 ^ (m - 1) ∣ 2 * (s * (k + 2 ^ m - 1)) := by
          rw [← hpow_m,
            show 2 * (s * (k + 2 ^ m - 1)) = (2 * s) * (k + 2 ^ m - 1) by ring, ← hs]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hmul
      have hcop : Nat.Coprime (2 ^ (m - 1)) s :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hs_odd).pow_left _
      exact Or.inr (hcop.dvd_of_dvd_mul_left hdvd')
  rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos _
    have hq_le : q ≤ 2 := by nlinarith
    have hq_pos : 1 ≤ q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hq_cases : q = 1 ∨ q = 2 := by omega
    rcases hq_cases with rfl | rfl
    · right; right; right
      have hk_eq : k + 1 = 2 ^ (m - 1) := by omega
      have hu_eq : u + 1 = (2 ^ (m - 1) : ℕ) := by
        have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ m))) hk_eq
        simpa [k] using hcast
      linear_combination hu_eq
    · right; left
      have hk_eq : k + 1 = 2 ^ m := by omega
      have hu_eq : u + 1 = 0 := by
        have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ m))) hk_eq
        rw [ZMod.natCast_self] at hcast
        simpa [k] using hcast
      linear_combination hu_eq
  · have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos _
    have hk_ge1 : 1 ≤ k := by obtain ⟨r, hr⟩ := hk_odd; omega
    have hq_le : q ≤ 3 := by
      have hlt : k + 2 ^ m - 1 < 4 * 2 ^ (m - 1) := by omega
      nlinarith
    have hq_ge : 2 ≤ q := by
      have hge : 2 * 2 ^ (m - 1) ≤ k + 2 ^ m - 1 := by omega
      nlinarith
    have hq_cases : q = 2 ∨ q = 3 := by omega
    rcases hq_cases with rfl | rfl
    · left
      have hk_eq : k = 1 := by omega
      rw [← ZMod.natCast_zmod_val u, show u.val = 1 from hk_eq]; simp
    · right; right; left
      have hk_eq : k = 1 + 2 ^ (m - 1) := by omega
      rw [← ZMod.natCast_zmod_val u, show u.val = 1 + 2 ^ (m - 1) from hk_eq]; simp

/-- A finite abelian $2$-group with at most one involution is cyclic. -/
theorem isCyclic_of_comm_unique_involution {P : Type*} [Group P] [Finite P]
    [hPcomm : IsMulCommutative P] (hP : IsPGroup 2 P)
    (huniq : ∀ x y : P, orderOf x = 2 → orderOf y = 2 → x = y) :
    IsCyclic P := by
  classical
  have _ : Fintype P := Fintype.ofFinite P
  obtain ⟨a, -, ha_max⟩ := Finset.exists_max_image Finset.univ (fun x : P ↦ orderOf x)
    Finset.univ_nonempty
  have ha_ge : ∀ x : P, orderOf x ≤ orderOf a := fun x ↦ ha_max x (Finset.mem_univ x)
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨a, ?_⟩
  by_contra hne
  set A : Subgroup P := Subgroup.zpowers a
  have _ : A.Normal := ⟨fun n hn g ↦ by
    rw [hPcomm.is_comm.comm g n, mul_inv_cancel_right]; exact hn⟩
  have hnt : Nontrivial (P ⧸ A) := by
    have ⟨x, hx⟩ : ∃ x : P, x ∉ A := by
      by_contra h; push Not at h
      exact hne (eq_top_iff.mpr fun x _ ↦ h x)
    exact ⟨⟨(x : P ⧸ A), 1, fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  have hQ2 : IsPGroup 2 (P ⧸ A) := hP.to_quotient A
  have h2dvd : 2 ∣ Nat.card (P ⧸ A) := by
    obtain ⟨k, hk⟩ := hQ2.exists_card_eq
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      exact absurd (Nat.card_eq_one_iff_unique.mp hk).1 (not_subsingleton_iff_nontrivial.mpr hnt)
    rw [hk]
    exact dvd_pow_self 2 hk_ne
  have _ : Fintype (P ⧸ A) := Fintype.ofFinite (P ⧸ A)
  have h2dvd' : 2 ∣ Fintype.card (P ⧸ A) := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card (G := P ⧸ A) 2 h2dvd'
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  have hb_not : b ∉ A := by
    intro hbA
    have hq1 : (b : P ⧸ A) = 1 := (QuotientGroup.eq_one_iff b).mpr hbA
    rw [hq1, orderOf_one] at hq_ord
    omega
  have hb2_mem : b ^ 2 ∈ A := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hb2_mem
  have ha_pos : 0 < orderOf a := orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, a ^ k = b ^ 2 := by
    refine ⟨(r % (orderOf a : ℤ)).toNat, ?_⟩
    have hmod_nonneg : 0 ≤ r % (orderOf a : ℤ) :=
      Int.emod_nonneg r (Int.natCast_ne_zero.mpr ha_pos.ne')
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg, zpow_mod_orderOf, hr]
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    have hb_ord : orderOf b ≤ 1 := by
      calc orderOf b ≤ orderOf a := ha_ge b
        _ = 1 := by rw [ha1, orderOf_one]
    have hb1 : b = 1 := orderOf_eq_one_iff.mp (by
      have := orderOf_pos_iff.mpr (isOfFinOrder_of_finite b); omega)
    exact hb_not (hb1 ▸ A.one_mem)
  have h2_ord_a : 2 ∣ orderOf a := by
    obtain ⟨m, hm⟩ := exists_orderOf_eq_two_pow hP a
    have hm_ne : m ≠ 0 := fun h0 ↦ ha_ne1 (orderOf_eq_one_iff.mp (by rw [hm, h0, pow_zero]))
    rw [hm]; exact dvd_pow_self 2 hm_ne
  have hk_even : Even k := by
    by_contra hodd
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp hodd
    obtain ⟨m, hm⟩ := exists_orderOf_eq_two_pow hP a
    have hcop : Nat.Coprime (orderOf a) k := by
      rw [hm]
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2k ↦ by obtain ⟨t, ht⟩ := hk_odd; omega)).pow_left _
    have hord_b2 : orderOf (b ^ 2) = orderOf a := by
      have hk_ne : k ≠ 0 := by obtain ⟨t, ht⟩ := hk_odd; omega
      rw [← hk_eq, orderOf_pow' a hk_ne, hcop.gcd_eq_one, Nat.div_one]
    have hb2_ne1 : b ^ 2 ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord_b2
      exact ha_ne1 (orderOf_eq_one_iff.mp hord_b2.symm)
    have hord_b_even : 2 ∣ orderOf b := by
      obtain ⟨j, hj⟩ := exists_orderOf_eq_two_pow hP b
      have hj_ne : j ≠ 0 := fun h0 ↦ hb2_ne1 (by
        have hb1 : b = 1 := orderOf_eq_one_iff.mp (by rw [hj, h0, pow_zero])
        simp [hb1])
      rw [hj]; exact dvd_pow_self 2 hj_ne
    have hord_b : orderOf b = 2 * orderOf (b ^ 2) := by
      rw [orderOf_pow' b (by norm_num : 2 ≠ 0), Nat.gcd_eq_right hord_b_even]
      exact (Nat.mul_div_cancel' hord_b_even).symm
    have hle := ha_ge b
    rw [hord_b, hord_b2] at hle
    omega
  obtain ⟨s, hs⟩ := hk_even
  set u : P := b * (a ^ s)⁻¹
  have hu2 : u ^ 2 = 1 := by
    change (b * (a ^ s)⁻¹) ^ 2 = 1
    rw [Commute.mul_pow (hPcomm.is_comm.comm b (a ^ s)⁻¹), inv_pow, ← pow_mul,
      show s * 2 = k by omega, hk_eq, mul_inv_cancel]
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have : b = a ^ s := mul_inv_eq_one.mp hu1
    exact hb_not (this ▸ Subgroup.pow_mem A (Subgroup.mem_zpowers a) s)
  have hu_ord : orderOf u = 2 :=
    orderOf_eq_prime hu2 hu_ne1
  set t : P := a ^ (orderOf a / 2)
  have ht_ord : orderOf t = 2 := by
    rw [orderOf_pow' a (Nat.div_pos (Nat.le_of_dvd ha_pos h2_ord_a) (by norm_num)).ne']
    obtain ⟨c, hc⟩ := h2_ord_a
    have hc_pos : 0 < c := by omega
    have hdiv : orderOf a / 2 = c := by omega
    rw [hdiv, hc, Nat.gcd_eq_right (dvd_mul_left c 2), Nat.mul_div_cancel _ hc_pos]
  have hut : u = t := huniq u t hu_ord ht_ord
  have hb_mem : b ∈ A := by
    have : b = t * a ^ s := by
      calc b = u * a ^ s := by simp [u]
        _ = t * a ^ s := by rw [hut]
    rw [this]
    exact A.mul_mem (Subgroup.pow_mem A (Subgroup.mem_zpowers a) _)
      (Subgroup.pow_mem A (Subgroup.mem_zpowers a) _)
  exact hb_not hb_mem

/-- **Unique-involution classification of finite $2$-groups**: a finite $2$-group with at most
one element of order $2$ is either cyclic or isomorphic to a generalized quaternion group
`QuaternionGroup (2 ^ (m - 1))` with $m \ge 2$. -/
theorem isCyclic_or_quaternion_of_unique_involution {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P)
    (huniq : ∀ x y : P, orderOf x = 2 → orderOf y = 2 → x = y) :
    IsCyclic P ∨ ∃ m : ℕ, 2 ≤ m ∧ Nonempty (QuaternionGroup (2 ^ (m - 1)) ≃* P) := by
  by_cases hcomm : IsMulCommutative P
  · exact Or.inl (isCyclic_of_comm_unique_involution hP huniq)
  right
  obtain ⟨A, hAnorm, hAcomm, hAcent⟩ :=
    hP.exists_normal_isMulCommutative_centralizer_eq_self
  have hA2 : IsPGroup 2 A := hP.to_subgroup A
  have hAuniq : ∀ x y : A, orderOf x = 2 → orderOf y = 2 → x = y := fun x y hx hy ↦
    Subtype.ext (huniq x.val y.val (by rwa [Subgroup.orderOf_coe]) (by rwa [Subgroup.orderOf_coe]))
  have hAcyc : IsCyclic A := isCyclic_of_comm_unique_involution hA2 hAuniq
  obtain ⟨a₀, ha₀⟩ := hAcyc.exists_generator
  set a : P := a₀.val
  have hAzp : A = Subgroup.zpowers a := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := ha₀ ⟨x, hx⟩
      exact ⟨n, by simpa [a] using congrArg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact A.zpow_mem a₀.property n
  have ha_mem : a ∈ A := a₀.property
  obtain ⟨m, hm⟩ := exists_orderOf_eq_two_pow hP a
  have hAcard : Nat.card A = 2 ^ m := by
    rw [hAzp, Nat.card_zpowers, hm]
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    push Not at hm_lt
    have hAleZ : A ≤ Subgroup.center P := by
      intro x hx
      have hcard_le : Nat.card A ≤ 2 := by
        rw [hAcard]
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl <;> norm_num
      rw [Subgroup.mem_center_iff]
      intro g
      have hgx : g * x * g⁻¹ ∈ A := hAnorm.conj_mem x hx g
      by_cases hx1 : x = 1
      · simp [hx1]
      · have hA2card : Nat.card A = 2 := by
          have hntA : Nontrivial A :=
            ⟨⟨1, ⟨x, hx⟩, fun h ↦ hx1 (congrArg Subtype.val h).symm⟩⟩
          have hgt1 : 1 < Nat.card A := Finite.one_lt_card
          omega
        have hord_x : orderOf x = 2 := by
          have h1 : orderOf x ∣ 2 := by
            rw [← hA2card]
            have h := orderOf_dvd_natCard (⟨x, hx⟩ : A)
            rwa [← Subgroup.orderOf_coe] at h
          have h2 : orderOf x ≠ 1 := fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
          have := Nat.le_of_dvd (by norm_num) h1
          have := orderOf_pos_iff.mpr (isOfFinOrder_of_finite x)
          omega
        have hord_gx : orderOf (g * x * g⁻¹) = 2 := by
          rwa [show g * x * g⁻¹ = MulAut.conj g x from rfl, MulEquiv.orderOf_eq]
        have heq : g * x * g⁻¹ = x := huniq _ _ hord_gx hord_x
        calc g * x = (g * x * g⁻¹) * g := by group
          _ = x * g := by rw [heq]
    have hCtop : Subgroup.centralizer (A : Set P) = ⊤ :=
      eq_top_iff.mpr fun g _ x hx ↦ (Subgroup.mem_center_iff.mp (hAleZ hx) g).symm
    have hAtop : A = ⊤ := hAcent.symm.trans hCtop
    exact hcomm <| .of_comm fun x y ↦ by
      have hx : x ∈ A := hAtop ▸ trivial
      have hy : y ∈ A := hAtop ▸ trivial
      exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have _ : NeZero (2 ^ m) := ⟨by positivity⟩
  have h1_lt_2m : 1 < 2 ^ m := by
    calc 1 < 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge2
  have _ : Fact (1 < 2 ^ m) := ⟨h1_lt_2m⟩
  set t : P := a ^ (2 ^ (m - 1))
  have ht_ord : orderOf t = 2 := by
    rw [orderOf_pow' a (Nat.two_pow_pos _).ne', hm]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow, Nat.gcd_eq_right (dvd_mul_left _ 2), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have ht_sq : t ^ 2 = 1 := by
    rw [← ht_ord, pow_orderOf_eq_one]
  -- Conjugation of `P` on `A = ⟨a⟩` yields `ψ : P →* (ZMod (2 ^ m))ˣ`.
  have hconj_ex : ∀ g : P,
      ∃! u : (ZMod (2 ^ m))ˣ, g * a * g⁻¹ = a ^ (u : ZMod (2 ^ m)).val := by
    intro g
    have hmem : g * a * g⁻¹ ∈ Subgroup.zpowers a := hAzp ▸ hAnorm.conj_mem a ha_mem g
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmem
    set k : ℕ := (r % (2 ^ m : ℤ)).toNat
    have hk_eq : a ^ k = g * a * g⁻¹ := by
      have hnn : 0 ≤ r % (2 ^ m : ℤ) := Int.emod_nonneg r (by positivity)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hcast_hm : (2 ^ m : ℤ) = (orderOf a : ℤ) := by exact_mod_cast hm.symm
      rw [hcast_hm, zpow_mod_orderOf, hr]
    have hord_k : orderOf (a ^ k) = 2 ^ m := by
      rw [hk_eq, show g * a * g⁻¹ = MulAut.conj g a from rfl, MulEquiv.orderOf_eq, hm]
    have hcop : Nat.Coprime k (2 ^ m) := by
      have hodd : ¬ 2 ∣ k := by
        intro h2k
        obtain ⟨q, hq⟩ := h2k
        have hpow_half : (a ^ k) ^ (2 ^ (m - 1)) = 1 := by
          have hexp : 2 * q * 2 ^ (m - 1) = q * 2 ^ m := by
            have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
              conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            calc 2 * q * 2 ^ (m - 1) = q * (2 * 2 ^ (m - 1)) := by ring
              _ = q * 2 ^ m := by rw [h2m]
          rw [← pow_mul, hq, hexp, pow_mul', ← hm, pow_orderOf_eq_one, one_pow]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow_half
        rw [hord_k] at hdvd
        have hle := Nat.le_of_dvd (Nat.two_pow_pos _) hdvd
        have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm.pow_right _
    set u : (ZMod (2 ^ m))ˣ := ZMod.unitOfCoprime k hcop
    have hu_val : (u : ZMod (2 ^ m)).val = k := by
      simp only [u, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      have hlt : k < 2 ^ m := by
        have h1 : r % (2 ^ m : ℤ) < (2 ^ m : ℤ) :=
          Int.emod_lt_of_pos r (by positivity)
        have hnn : 0 ≤ r % (2 ^ m : ℤ) := Int.emod_nonneg r (by positivity)
        have hk_cast : (k : ℤ) = r % (2 ^ m : ℤ) := Int.toNat_of_nonneg hnn
        exact_mod_cast (hk_cast.symm ▸ h1 : (k : ℤ) < (2 ^ m : ℤ))
      exact Nat.mod_eq_of_lt hlt
    refine ⟨u, by dsimp only; rw [hu_val, hk_eq], fun v hv ↦ ?_⟩
    apply Units.ext
    have heq_pow : a ^ (v : ZMod (2 ^ m)).val = a ^ (u : ZMod (2 ^ m)).val :=
      hv.symm.trans (by rw [hu_val, hk_eq])
    have hmod := pow_eq_pow_iff_modEq.mp heq_pow
    rw [hm] at hmod
    have hval_eq : (v : ZMod (2 ^ m)).val = (u : ZMod (2 ^ m)).val := by
      rw [← Nat.mod_eq_of_lt (ZMod.val_lt (v : ZMod (2 ^ m))),
        ← Nat.mod_eq_of_lt (ZMod.val_lt (u : ZMod (2 ^ m)))]
      exact hmod
    exact ZMod.val_injective (2 ^ m) hval_eq
  let ψFun : P → (ZMod (2 ^ m))ˣ := fun g ↦ (hconj_ex g).choose
  have hψ_spec : ∀ g : P, g * a * g⁻¹ = a ^ (ψFun g : ZMod (2 ^ m)).val :=
    fun g ↦ (hconj_ex g).choose_spec.1
  have hψ_uniq : ∀ (g : P) (u : (ZMod (2 ^ m))ˣ),
      g * a * g⁻¹ = a ^ (u : ZMod (2 ^ m)).val → u = ψFun g :=
    fun g u hu ↦ (hconj_ex g).choose_spec.2 u hu
  let ψ : P →* (ZMod (2 ^ m))ˣ :=
    { toFun := ψFun
      map_one' := (hψ_uniq 1 1 (by simp [ZMod.val_one])).symm
      map_mul' := fun g h ↦ by
        refine (hψ_uniq (g * h) (ψFun g * ψFun h) ?_).symm
        have h1 : (g * h) * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹ := by group
        rw [h1, hψ_spec h, ← conj_pow, hψ_spec g, ← pow_mul]
        have hmod : (ψFun g : ZMod (2 ^ m)).val * (ψFun h : ZMod (2 ^ m)).val ≡
            ((ψFun g * ψFun h : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)).val [MOD 2 ^ m] := by
          rw [Units.val_mul, ZMod.val_mul]
          exact (Nat.mod_modEq _ _).symm
        rw [pow_eq_pow_iff_modEq, hm]
        exact hmod }
  have hψ_apply : ∀ g : P, g * a * g⁻¹ = a ^ (ψ g : ZMod (2 ^ m)).val := hψ_spec
  have hker_ψ : ψ.ker = A := by
    ext g
    rw [MonoidHom.mem_ker, ← hAcent, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg x hx
      rw [hAzp] at hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hga : g * a * g⁻¹ = a := by
        have := hψ_apply g
        rw [hg, Units.val_one, ZMod.val_one, pow_one] at this
        exact this
      have hcomm_ga : g * a = a * g := by
        calc g * a = (g * a * g⁻¹) * g := by group
          _ = a * g := by rw [hga]
      exact (Commute.zpow_left hcomm_ga.symm n)
    · intro hg
      have hga : g * a * g⁻¹ = a := by
        have := hg a ha_mem
        calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [this]
          _ = a := by group
      exact (hψ_uniq g 1 (by rw [Units.val_one, ZMod.val_one, pow_one]; exact hga)).symm
  -- Every involution in `ψ.range` equals `-1`.
  have hrange_inv : ∀ u : ψ.range, orderOf u = 2 → (u.val : ZMod (2 ^ m)) = -1 := by
    rintro ⟨u, ⟨x, rfl⟩⟩ hu_ord
    have hψx_sq : (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ 2 = 1 := by
      calc (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ 2
          = (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ orderOf (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) :=
            congrArg _ hu_ord.symm
        _ = 1 := pow_orderOf_eq_one _
    have hψx_val_sq : (ψ x) ^ 2 = 1 := congrArg Subtype.val hψx_sq
    have hx_notA : x ∉ A := by
      intro hxA
      have hx1 : ψ x = 1 := (MonoidHom.mem_ker (f := ψ)).mp (hker_ψ.symm ▸ hxA)
      have : (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) = 1 := Subtype.ext hx1
      rw [this, orderOf_one] at hu_ord
      omega
    have hu_sq : (ψ x : ZMod (2 ^ m)) ^ 2 = 1 := by
      simpa using congrArg (fun v : (ZMod (2 ^ m))ˣ ↦ (v : ZMod (2 ^ m))) hψx_val_sq
    have hu_ne1 : (ψ x : ZMod (2 ^ m)) ≠ 1 := by
      intro h1
      have : ψ x = 1 := Units.ext h1
      exact hx_notA (hker_ψ ▸ this)
    have hx2_mem : x ^ 2 ∈ A := by
      rw [← hker_ψ, MonoidHom.mem_ker, map_pow]
      exact hψx_val_sq
    obtain ⟨r_int, hr_int⟩ := Subgroup.mem_zpowers_iff.mp (hAzp ▸ hx2_mem)
    set r : ℕ := (r_int % (2 ^ m : ℤ)).toNat
    have hr_eq : a ^ r = x ^ 2 := by
      have hnn : 0 ≤ r_int % (2 ^ m : ℤ) := Int.emod_nonneg r_int (by positivity)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hcast_hm : (2 ^ m : ℤ) = (orderOf a : ℤ) := by exact_mod_cast hm.symm
      rw [hcast_hm, zpow_mod_orderOf, hr_int]
    have hr_fixed : a ^ r = a ^ ((ψ x : ZMod (2 ^ m)).val * r) := by
      have h1 : x * (x ^ 2) * x⁻¹ = x ^ 2 := by group
      rw [← hr_eq] at h1
      calc a ^ r = x * a ^ r * x⁻¹ := h1.symm
        _ = (x * a * x⁻¹) ^ r := by rw [conj_pow]
        _ = (a ^ (ψ x : ZMod (2 ^ m)).val) ^ r := by rw [hψ_apply x]
        _ = a ^ ((ψ x : ZMod (2 ^ m)).val * r) := by rw [← pow_mul]
    have hx_inv_conj : x⁻¹ * a * x = a ^ (ψ x : ZMod (2 ^ m)).val := by
      have hinv : ψ x⁻¹ = ψ x := by
        rw [map_inv, inv_eq_iff_mul_eq_one, ← sq]
        exact hψx_val_sq
      have h := hψ_apply x⁻¹
      rwa [inv_inv, hinv] at h
    rcases eq_or_lt_of_le hm_ge2 with rfl | hm_gt2
    · -- Case `m = 2`: in `ZMod 4`, the only non-trivial square root of `1` is `-1`.
      rcases zmod_two_pow_sq_eq_one (by norm_num) hu_sq with h1 | hm1 | hplus | hminus
      · exact absurd h1 hu_ne1
      · exact hm1
      · exact hplus.trans (by decide)
      · exact absurd (hminus.trans (by decide)) hu_ne1
    have hm_ge3 : 3 ≤ m := hm_gt2
    have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpow_half : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    rcases zmod_two_pow_sq_eq_one hm_ge2 hu_sq with h1 | hm1 | hplus | hminus
    · exact absurd h1 hu_ne1
    · exact hm1
    · -- Case `ψ x = 1 + 2^(m-1)` (`m ≥ 3`): yields an involution outside `A`.
      exfalso
      have hval_x : (ψ x : ZMod (2 ^ m)).val = 1 + 2 ^ (m - 1) := by
        rw [hplus]
        have hlt : 1 + 2 ^ (m - 1) < 2 ^ m := by
          have : 2 ≤ 2 ^ (m - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hcast : ((1 + 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 1 + (2 ^ (m - 1) : ℕ) := by
          push_cast; rfl
        rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hmod_r := pow_eq_pow_iff_modEq.mp hr_fixed
      rw [hm, hval_x] at hmod_r
      have hr_even : 2 ∣ r := by
        have hdvd : 2 ^ m ∣ (1 + 2 ^ (m - 1)) * r - r := by
          have hle : r ≤ (1 + 2 ^ (m - 1)) * r := Nat.le_mul_of_pos_left r (by positivity)
          exact (Nat.modEq_iff_dvd' hle).mp hmod_r
        have heq : (1 + 2 ^ (m - 1)) * r - r = 2 ^ (m - 1) * r := by
          rw [add_mul, one_mul, Nat.add_sub_cancel_left]
        rw [heq, hpow_m, mul_comm 2] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (m - 1))).mp hdvd
      obtain ⟨s, hs⟩ := hr_even
      set y : P := x * (a ^ s)⁻¹
      have hy_notA : y ∉ A := by
        intro hyA
        exact hx_notA (by
          have : x = y * a ^ s := by simp [y]
          rw [this]; exact A.mul_mem hyA (A.pow_mem ha_mem s))
      have hx_conj_as : x⁻¹ * (a ^ s)⁻¹ * x = (a ^ (s * (1 + 2 ^ (m - 1))))⁻¹ := by
        calc x⁻¹ * (a ^ s)⁻¹ * x = (x⁻¹ * a ^ s * x)⁻¹ := by group
          _ = ((x⁻¹ * a * x) ^ s)⁻¹ := by
            rw [show x⁻¹ * a ^ s * x = (x⁻¹ * a * x) ^ s by
              simpa [MulAut.conj_apply] using map_pow (MulAut.conj x⁻¹) a s]
          _ = ((a ^ (1 + 2 ^ (m - 1))) ^ s)⁻¹ := by rw [hx_inv_conj, hval_x]
          _ = (a ^ (s * (1 + 2 ^ (m - 1))))⁻¹ := by rw [← pow_mul, mul_comm]
      have hy_sq : y ^ 2 = t ^ s := by
        have hpow_ts : a ^ (2 ^ (m - 1) * s) = t ^ s := by rw [← pow_mul]
        have hinv_t : (t ^ s)⁻¹ = t ^ s := by
          rw [inv_eq_iff_mul_eq_one, ← sq, ← pow_mul, mul_comm, pow_mul, ht_sq, one_pow]
        have hcalc : y ^ 2 = x ^ 2 * (x⁻¹ * (a ^ s)⁻¹ * x) * (a ^ s)⁻¹ := by
          simp only [y, sq]; group
        rw [hcalc, ← hr_eq, hs, hx_conj_as]
        calc a ^ (2 * s) * (a ^ (s * (1 + 2 ^ (m - 1))))⁻¹ * (a ^ s)⁻¹
            = a ^ (2 * s) * (a ^ s * a ^ (s * (1 + 2 ^ (m - 1))))⁻¹ := by
              rw [mul_inv_rev, mul_assoc]
          _ = a ^ (2 * s) * (a ^ (2 * s + 2 ^ (m - 1) * s))⁻¹ := by
              rw [← pow_add, show s + s * (1 + 2 ^ (m - 1)) = 2 * s + 2 ^ (m - 1) * s by ring]
          _ = a ^ (2 * s) * ((a ^ (2 ^ (m - 1) * s))⁻¹ * (a ^ (2 * s))⁻¹) := by
              rw [pow_add, mul_inv_rev]
          _ = a ^ (2 * s) * ((a ^ (2 * s))⁻¹ * (a ^ (2 ^ (m - 1) * s))⁻¹) := by
              congr 1
              exact (Commute.inv_right (Commute.inv_left (Commute.pow_pow_self a _ _))).symm
          _ = (a ^ (2 ^ (m - 1) * s))⁻¹ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = t ^ s := by rw [hpow_ts, hinv_t]
      by_cases hs_even : Even s
      · obtain ⟨q, hq⟩ := hs_even
        have hy_sq1 : y ^ 2 = 1 := by
          rw [hy_sq, hq, ← two_mul, pow_mul, ht_sq, one_pow]
        have hy_ne1 : y ≠ 1 := fun h ↦ hy_notA (h ▸ A.one_mem)
        have hyt : y = t := huniq y t (orderOf_eq_prime hy_sq1 hy_ne1) ht_ord
        exact hy_notA (hyt ▸ A.pow_mem ha_mem _)
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hs_even
        have hy_sqt : y ^ 2 = t := by
          rw [hy_sq, hq, pow_succ, pow_mul, ht_sq, one_pow, one_mul]
        set c : P := a ^ (2 ^ (m - 2))
        have hc_mem : c ∈ A := A.pow_mem ha_mem _
        have hc_sq : c ^ 2 = t := by
          change (a ^ (2 ^ (m - 2))) ^ 2 = a ^ (2 ^ (m - 1))
          rw [← pow_mul, mul_comm, ← hpow_half]
        have hxc : x * c * x⁻¹ = c := by
          change x * a ^ (2 ^ (m - 2)) * x⁻¹ = a ^ (2 ^ (m - 2))
          rw [← conj_pow, hψ_apply x, hval_x, ← pow_mul]
          have hmod_c : (1 + 2 ^ (m - 1)) * 2 ^ (m - 2) ≡ 2 ^ (m - 2) [MOD 2 ^ m] := by
            symm
            rw [add_mul, one_mul, Nat.modEq_iff_dvd' (Nat.le_add_right _ _)]
            rw [Nat.add_sub_cancel_left]
            have hexp : 2 ^ (m - 1) * 2 ^ (m - 2) = 2 ^ m * 2 ^ (m - 3) := by
              rw [← pow_add, ← pow_add]
              congr 1; omega
            exact ⟨2 ^ (m - 3), hexp⟩
          exact pow_eq_pow_iff_modEq.mpr (hm ▸ hmod_c)
        have hyc_comm : y * c = c * y := by
          have h1 : x * c = c * x := by
            calc x * c = (x * c * x⁻¹) * x := by group
              _ = c * x := by rw [hxc]
          have h2 : (a ^ s)⁻¹ * c = c * (a ^ s)⁻¹ := by
            have has : (a ^ s)⁻¹ ∈ A := A.inv_mem (A.pow_mem ha_mem s)
            exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨(a ^ s)⁻¹, has⟩ ⟨c, hc_mem⟩)
          calc y * c = x * ((a ^ s)⁻¹ * c) := by simp only [y, mul_assoc]
            _ = x * (c * (a ^ s)⁻¹) := by rw [h2]
            _ = (x * c) * (a ^ s)⁻¹ := by simp only [mul_assoc]
            _ = (c * x) * (a ^ s)⁻¹ := by rw [h1]
            _ = c * y := by simp only [y, mul_assoc]
        have hyc_sq : (y * c) ^ 2 = 1 := by
          rw [Commute.mul_pow hyc_comm, hy_sqt, hc_sq, ← sq, ht_sq]
        have hyc_notA : y * c ∉ A := by
          intro hmem
          exact hy_notA (by
            have : y = (y * c) * c⁻¹ := by group
            rw [this]; exact A.mul_mem hmem (A.inv_mem hc_mem))
        have hyc_ne1 : y * c ≠ 1 := fun h ↦ hyc_notA (h ▸ A.one_mem)
        have heq : y * c = t := huniq (y * c) t (orderOf_eq_prime hyc_sq hyc_ne1) ht_ord
        exact hyc_notA (heq ▸ A.pow_mem ha_mem _)
    · -- Case `ψ x = -1 + 2^(m-1)` (`m ≥ 3`): yields `x * a` as an involution outside `A`.
      exfalso
      have hval_x : (ψ x : ZMod (2 ^ m)).val = 2 ^ (m - 1) - 1 := by
        rw [hminus]
        have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
        have hlt : 2 ^ (m - 1) - 1 < 2 ^ m := by
          have : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        have hcast : ((2 ^ (m - 1) - 1 : ℕ) : ZMod (2 ^ m)) = -1 + (2 ^ (m - 1) : ℕ) := by
          rw [Nat.cast_sub hpos, Nat.cast_one]; ring
        rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hmod_r := pow_eq_pow_iff_modEq.mp hr_fixed
      rw [hm, hval_x] at hmod_r
      have hr_dvd : 2 ^ (m - 1) ∣ r := by
        have h1 : r ≡ (2 ^ (m - 1) - 1) * r [MOD 2 ^ m] := hmod_r
        have hge2 : 4 ≤ 2 ^ (m - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hle : r ≤ (2 ^ (m - 1) - 1) * r := Nat.le_mul_of_pos_left r (by omega)
        have hdvd := (Nat.modEq_iff_dvd' hle).mp h1
        have heq : (2 ^ (m - 1) - 1) * r - r = 2 * ((2 ^ (m - 2) - 1) * r) := by
          have hsub : (2 ^ (m - 1) - 1) * r - r = (2 ^ (m - 1) - 2) * r := by
            rw [Nat.sub_mul, one_mul]
            have : 2 * r ≤ 2 ^ (m - 1) * r := Nat.mul_le_mul_right r (by omega)
            rw [Nat.sub_mul]
            omega
          rw [hsub, hpow_half]
          have : 2 * 2 ^ (m - 2) - 2 = 2 * (2 ^ (m - 2) - 1) := by omega
          rw [this, mul_assoc]
        rw [heq, hpow_m] at hdvd
        have hdvd' : 2 ^ (m - 1) ∣ (2 ^ (m - 2) - 1) * r :=
          (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd
        have hodd_factor : ¬ 2 ∣ (2 ^ (m - 2) - 1) := by
          have h2div : 2 ∣ 2 ^ (m - 2) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := h2div
          intro ⟨k, hk⟩
          have hpos2 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
          omega
        have hcop : Nat.Coprime (2 ^ (m - 1)) (2 ^ (m - 2) - 1) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd_factor).pow_left _
        exact hcop.dvd_of_dvd_mul_left hdvd'
      obtain ⟨q, hq⟩ := hr_dvd
      have hx2_eq_t : x ^ 2 = t := by
        rw [← hr_eq, hq, pow_mul]
        by_cases hq_even : Even q
        · exfalso
          obtain ⟨k, hk⟩ := hq_even
          have hx_sq1 : x ^ 2 = 1 := by
            rw [← hr_eq, hq, pow_mul, hk, ← two_mul, pow_mul, ht_sq, one_pow]
          have hx_ne1 : x ≠ 1 := fun h ↦ hx_notA (h ▸ A.one_mem)
          have hxt : x = t := huniq x t (orderOf_eq_prime hx_sq1 hx_ne1) ht_ord
          exact hx_notA (hxt ▸ A.pow_mem ha_mem _)
        · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hq_even
          rw [hk, pow_succ, pow_mul, ht_sq, one_pow, one_mul]
      have hxa_sq : (x * a) ^ 2 = 1 := by
        have hcalc : (x * a) ^ 2 = x ^ 2 * (x⁻¹ * a * x) * a := by simp only [sq]; group
        rw [hcalc, hx2_eq_t, hx_inv_conj, hval_x]
        change a ^ (2 ^ (m - 1)) * a ^ (2 ^ (m - 1) - 1) * a = 1
        rw [← pow_add, ← pow_succ]
        have hexp : 2 ^ (m - 1) + (2 ^ (m - 1) - 1) + 1 = 2 ^ m := by
          have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
          omega
        rw [hexp, ← hm, pow_orderOf_eq_one]
      have hxa_notA : x * a ∉ A := by
        intro hmem
        exact hx_notA (by
          have : x = (x * a) * a⁻¹ := by group
          rw [this]; exact A.mul_mem hmem (A.inv_mem ha_mem))
      have hxa_ne1 : x * a ≠ 1 := fun h ↦ hxa_notA (h ▸ A.one_mem)
      have hxat : x * a = t := huniq (x * a) t (orderOf_eq_prime hxa_sq hxa_ne1) ht_ord
      exact hxa_notA (hxat ▸ A.pow_mem ha_mem _)
  -- Hence `ψ.range` is a nontrivial finite abelian `2`-group with unique involution `-1`,
  -- and `-1` is not a square mod `2 ^ m` (since `4 ∣ 2 ^ m`), so `|ψ.range| = 2`.
  have hrange_2 : IsPGroup 2 ψ.range := fun ⟨u, ⟨g, hg⟩⟩ ↦ by
    obtain ⟨k, hk⟩ := hP g
    exact ⟨k, Subtype.ext (by change u ^ 2 ^ k = 1; rw [← hg, ← map_pow, hk, map_one])⟩
  have hrange_uniq : ∀ u v : ψ.range, orderOf u = 2 → orderOf v = 2 → u = v :=
    fun u v hu hv ↦ Subtype.ext (Units.ext ((hrange_inv u hu).trans (hrange_inv v hv).symm))
  have hrange_cyc : IsCyclic ψ.range := isCyclic_of_comm_unique_involution hrange_2 hrange_uniq
  have hrange_nt : Nontrivial ψ.range := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hAtop : A = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      rw [← hker_ψ, MonoidHom.mem_ker]
      have : (⟨ψ g, ⟨g, rfl⟩⟩ : ψ.range) = 1 := Subsingleton.elim _ _
      exact congrArg Subtype.val this
    exact hcomm <| .of_comm fun x y ↦ by
      have hx : x ∈ A := hAtop ▸ trivial
      have hy : y ∈ A := hAtop ▸ trivial
      exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  obtain ⟨k_exp, hk_exp⟩ := hrange_2.exists_card_eq
  have hk_ne0 : k_exp ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk_exp
    exact absurd (Nat.card_eq_one_iff_unique.mp hk_exp).1
      (not_subsingleton_iff_nontrivial.mpr hrange_nt)
  have hk_eq1 : k_exp = 1 := by
    by_contra hne1
    have hk_ge2 : 2 ≤ k_exp := by omega
    obtain ⟨w, hw_gen⟩ := hrange_cyc.exists_generator
    have hw_ord : orderOf w = 2 ^ k_exp := by
      rw [← hk_exp, ← orderOf_eq_card_of_forall_mem_zpowers hw_gen]
    set u : ψ.range := w ^ (2 ^ (k_exp - 1))
    have hu_ord : orderOf u = 2 := by
      rw [orderOf_pow' w (Nat.two_pow_pos _).ne', hw_ord]
      have hpow : 2 ^ k_exp = 2 * 2 ^ (k_exp - 1) := by
        conv_lhs => rw [show k_exp = (k_exp - 1) + 1 by omega, pow_succ']
      rw [hpow, Nat.gcd_eq_right (dvd_mul_left _ 2), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have hu_neg1 : (u.val : ZMod (2 ^ m)) = -1 := hrange_inv u hu_ord
    set v : ψ.range := w ^ (2 ^ (k_exp - 2))
    have hv_sq : v ^ 2 = u := by
      dsimp only [v, u]
      rw [← pow_mul, mul_comm]
      congr 1
      conv_rhs => rw [show k_exp - 1 = (k_exp - 2) + 1 by omega, pow_succ']
    have hsq_neg1 : ((v.val : ZMod (2 ^ m)) : ZMod (2 ^ m)) ^ 2 = -1 := by
      rw [← hu_neg1, ← hv_sq]
      simp
    have h4dvd : 4 ∣ 2 ^ m := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.pow_dvd_pow 2 hm_ge2
    let φ : ZMod (2 ^ m) →+* ZMod 4 := ZMod.castHom h4dvd (ZMod 4)
    have hsq4 : (φ (v.val : ZMod (2 ^ m))) ^ 2 = -1 := by
      rw [← map_pow, hsq_neg1, map_neg, map_one]
    have hno4 : ∀ z : ZMod 4, z ^ 2 ≠ -1 := by decide
    exact hno4 (φ (v.val : ZMod (2 ^ m))) hsq4
  have hrange_card : Nat.card ψ.range = 2 := by rw [hk_exp, hk_eq1, pow_one]
  -- Pick `x ∈ P \ A`; then `ψ x = -1`, `x * a * x⁻¹ = a⁻¹`, `x ^ 2 = t`, `⟨a, x⟩ = ⊤`.
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have hsub : Subsingleton ψ.range := ⟨fun u v ↦ by
      obtain ⟨g, hg⟩ := u.property; obtain ⟨h, hh⟩ := v.property
      have hg1 : ψ g = 1 :=
        (MonoidHom.mem_ker (f := ψ)).mp (hker_ψ.symm ▸ (htop ▸ trivial : g ∈ A))
      have hh1 : ψ h = 1 :=
        (MonoidHom.mem_ker (f := ψ)).mp (hker_ψ.symm ▸ (htop ▸ trivial : h ∈ A))
      exact Subtype.ext (by rw [← hg, ← hh, hg1, hh1])⟩
    exact not_subsingleton_iff_nontrivial.mpr hrange_nt hsub
  obtain ⟨x, hx_notA⟩ : ∃ x : P, x ∉ A := by
    by_contra h
    push Not at h
    exact hA_ne_top (eq_top_iff.mpr fun g _ ↦ h g)
  have hψx_ne1 : (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ≠ 1 := by
    intro h1
    exact hx_notA (hker_ψ ▸ congrArg Subtype.val h1)
  have hψx_ord : orderOf (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) = 2 := by
    have hdvd : orderOf (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ∣ 2 := by
      have h := orderOf_dvd_natCard (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range)
      rwa [hrange_card] at h
    have hpos : 0 < orderOf (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) :=
      orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
    have hne1 : orderOf (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ≠ 1 :=
      fun h ↦ hψx_ne1 (orderOf_eq_one_iff.mp h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hψx_neg1 : (ψ x : ZMod (2 ^ m)) = -1 := hrange_inv ⟨ψ x, ⟨x, rfl⟩⟩ hψx_ord
  have hx_conj_a : x * a * x⁻¹ = a⁻¹ := by
    rw [hψ_apply x, hψx_neg1]
    have hval_neg1 : (-1 : ZMod (2 ^ m)).val = 2 ^ m - 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hcast : ((2 ^ m - 1 : ℕ) : ZMod (2 ^ m)) = -1 := by
        rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval_neg1]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 ^ m - 1 + 1 = 2 ^ m by
      have := Nat.one_le_two_pow (n := m); omega, ← hm, pow_orderOf_eq_one]
  have hx2_mem : x ^ 2 ∈ A := by
    rw [← hker_ψ, MonoidHom.mem_ker, map_pow]
    have h1 : (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ 2 = 1 := by
      calc (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ 2
          = (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) ^ orderOf (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range) :=
            congrArg _ hψx_ord.symm
        _ = 1 := pow_orderOf_eq_one _
    exact congrArg Subtype.val h1
  have hx2_eq_t : x ^ 2 = t := by
    obtain ⟨r_int, hr_int⟩ := Subgroup.mem_zpowers_iff.mp (hAzp ▸ hx2_mem)
    set r : ℕ := (r_int % (2 ^ m : ℤ)).toNat
    have hr_eq : a ^ r = x ^ 2 := by
      have hnn : 0 ≤ r_int % (2 ^ m : ℤ) := Int.emod_nonneg r_int (by positivity)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hcast_hm : (2 ^ m : ℤ) = (orderOf a : ℤ) := by exact_mod_cast hm.symm
      rw [hcast_hm, zpow_mod_orderOf, hr_int]
    have hinv_eq : a ^ r = (a ^ r)⁻¹ := by
      have h1 : x * (x ^ 2) * x⁻¹ = x ^ 2 := by group
      rw [← hr_eq] at h1
      calc a ^ r = x * a ^ r * x⁻¹ := h1.symm
        _ = (x * a * x⁻¹) ^ r := by rw [conj_pow]
        _ = (a⁻¹) ^ r := by rw [hx_conj_a]
        _ = (a ^ r)⁻¹ := inv_pow a r
    have hsq1 : (x ^ 2) ^ 2 = 1 := by
      rw [← hr_eq, sq]
      calc a ^ r * a ^ r = a ^ r * (a ^ r)⁻¹ := congrArg (a ^ r * ·) hinv_eq
        _ = 1 := mul_inv_cancel _
    by_cases hx2_1 : x ^ 2 = 1
    · exfalso
      have hx_ne1 : x ≠ 1 := fun h ↦ hx_notA (h ▸ A.one_mem)
      have hxt : x = t := huniq x t (orderOf_eq_prime hx2_1 hx_ne1) ht_ord
      exact hx_notA (hxt ▸ A.pow_mem ha_mem _)
    · exact huniq (x ^ 2) t (orderOf_eq_prime hsq1 hx2_1) ht_ord
  have hgen : Subgroup.closure ({a, x} : Set P) = ⊤ := by
    set H : Subgroup P := Subgroup.closure ({a, x} : Set P)
    have hAH : A ≤ H := by
      rw [hAzp, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert a _)
    have hAH_lt : A < H := lt_of_le_of_ne hAH fun heq ↦
      hx_notA (heq ▸ Subgroup.subset_closure (Set.mem_insert_of_mem a rfl))
    have hA_idx : A.index = 2 := by
      rw [← hker_ψ, Subgroup.index_ker, hrange_card]
    have hmul := Subgroup.relIndex_mul_index hAH
    rw [hA_idx] at hmul
    have hrel_gt1 : 1 < A.relIndex H := by
      by_contra hle
      have hrel1 : A.relIndex H = 1 := by
        have hne0 : A.relIndex H ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; omega
        omega
      have hHA : H ≤ A := Subgroup.relIndex_eq_one.mp hrel1
      exact hAH_lt.not_ge hHA
    have hH_idx : H.index = 1 := by
      have hne0 : H.index ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; omega
      nlinarith
    exact Subgroup.index_eq_one.mp hH_idx
  refine ⟨m, hm_ge2, ?_⟩
  have hord_a : orderOf a = 2 * 2 ^ (m - 1) := by
    rw [hm]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  exact QuaternionGroup.nonempty_liftMulEquiv hord_a hx2_eq_t hx_conj_a (hAzp ▸ hx_notA) hgen

end UniqueInvolution

end PraegerSocle
