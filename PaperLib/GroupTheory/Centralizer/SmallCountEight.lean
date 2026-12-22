module

public import PaperLib.GroupTheory.Centralizer.SmallCount

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.Centralizer.Counting

/-!
# Small Centralizer Counts: Central-Quotient Order Restriction for $n = 8$

Building on `PaperLib.GroupTheory.Centralizer.SmallCount`, this module proves that every group
$G$ (finite or infinite) with exactly $8$ element centralizers has central quotient $G / Z(G)$ of
order $8$ or $12$ (`Group.natCard_quotient_center_of_hasCentralizerCount_eight`). All arithmetic
candidates $|G / Z(G)| \in \{9, 15, 16, 18, 20, 24, 25, 30, 36\}$ permitted by the CA-group
partition bounds are unconditionally ruled out (including the $q = 16$ partition $(4^4, 2^3)$ via
the alternating commutator pairing on four pairwise disjoint $2$-planes in $\mathbb{F}_2^4$).

## Main declarations

* `Group.natCard_quotient_center_of_hasCentralizerCount_eight`.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace Group

/-! ### 1. Private Group Recognition and Elimination Helpers -/

section PrivateHelpers

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma not_isCyclic_quotient_center_of_hasCentralizerCount {G : Type*} [Group G] {n : ℕ}
    (hG : HasCentralizerCount G n) (hn : 2 ≤ n) : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦ by
  have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
  have h1 := hasCentralizerCount_one_iff_isMulCommutative.mpr hcomm
  have heq : n = 1 := hG.2.symm.trans h1.2
  omega

private lemma exists_mem_quotientCentSet_of_ne_one {G : Type*} [Group G]
    {q : G ⧸ Subgroup.center G} (hq : q ≠ 1) : ∃ H ∈ quotientCentSet G, q ∈ H := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq ((QuotientGroup.eq_one_iff g).mpr hz)
  have hne : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := fun htop ↦
    hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))
  exact ⟨(Subgroup.centralizer {g}).map (QuotientGroup.mk' (Subgroup.center G)),
    mem_quotientCentSet_iff.mpr ⟨_, ⟨g, rfl⟩, hne, rfl⟩,
    Subgroup.mem_map_of_mem _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl)⟩

private lemma factorization_eq_of_mul_not_dvd {n p k m : ℕ} (hp : p.Prime) (hn : n = p ^ k * m)
    (hm0 : m ≠ 0) (hndvd : ¬ p ∣ m) : n.factorization p = k := by
  rw [hn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd,
    add_zero]

private lemma sylow_card_of_mul_not_dvd {Q : Type*} [Group Q] [Finite Q] {p k m : ℕ}
    [Fact p.Prime] (P : Sylow p Q) (hcardQ : Nat.card Q = p ^ k * m) (hndvd : ¬ p ∣ m) :
    Nat.card ↥(P : Subgroup Q) = p ^ k := by
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcardQ; exact Nat.card_pos.ne' hcardQ
  rw [P.card_eq_multiplicity, factorization_eq_of_mul_not_dvd Fact.out hcardQ hm0 hndvd]

private lemma commute_of_normal_inf_eq_bot {Q : Type*} [Group Q] {A B : Subgroup Q} [A.Normal]
    [B.Normal] (hbot : A ⊓ B = ⊥) {x y : Q} (hx : x ∈ A) (hy : y ∈ B) : Commute x y := by
  have h1 : x * y * x⁻¹ * y⁻¹ ∈ A := by
    have hconj : y * x⁻¹ * y⁻¹ ∈ A := ‹A.Normal›.conj_mem _ (A.inv_mem hx) y
    simpa [mul_assoc] using A.mul_mem hx hconj
  have h2 : x * y * x⁻¹ * y⁻¹ ∈ B := B.mul_mem (‹B.Normal›.conj_mem _ hy x) (B.inv_mem hy)
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hbot ▸ ⟨h1, h2⟩))

private lemma isCyclic_of_natCard_eq_fifteen {Q : Type*} [Group Q] [Finite Q]
    (hcard : Nat.card Q = 15) : IsCyclic Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 Q))
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 5 Q))
  have hPcard : Nat.card ↥(P : Subgroup Q) = 3 := by
    simpa using sylow_card_of_mul_not_dvd P (k := 1) (m := 5) (by rw [hcard]; norm_num) (by decide)
  have hRcard : Nat.card ↥(R : Subgroup Q) = 5 := by
    simpa using sylow_card_of_mul_not_dvd R (k := 1) (m := 3) (by rw [hcard]; norm_num) (by decide)
  have hPidx : (P : Subgroup Q).index = 5 := by
    have hm := (P : Subgroup Q).card_mul_index; rw [hPcard, hcard] at hm; omega
  have hRidx : (R : Subgroup Q).index = 3 := by
    have hm := (R : Subgroup Q).card_mul_index; rw [hRcard, hcard] at hm; omega
  have hP_one : Nat.card (Sylow 3 Q) = 1 := by
    rcases Nat.prime_five.eq_one_or_self_of_dvd _ (hPidx ▸ P.card_dvd_index) with h1 | h5
    · exact h1
    · exfalso; have hmod := card_sylow_modEq_one 3 Q; rw [h5] at hmod; exact absurd hmod (by decide)
  have hR_one : Nat.card (Sylow 5 Q) = 1 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (hRidx ▸ R.card_dvd_index) with h1 | h3
    · exact h1
    · exfalso; have hmod := card_sylow_modEq_one 5 Q; rw [h3] at hmod; exact absurd hmod (by decide)
  have : Subsingleton (Sylow 3 Q) := (Nat.card_eq_one_iff_unique.mp hP_one).1
  have : Subsingleton (Sylow 5 Q) := (Nat.card_eq_one_iff_unique.mp hR_one).1
  have : (P : Subgroup Q).Normal := P.normal_of_subsingleton
  have : (R : Subgroup Q).Normal := R.normal_of_subsingleton
  have hdvd3 : Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ 3 :=
    @Eq.ndrec ℕ (Nat.card ↥(P : Subgroup Q)) (fun m ↦ Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ m)
      (Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup Q) ⊓ R ≤ P)) 3 hPcard
  have hdvd5 : Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ 5 :=
    @Eq.ndrec ℕ (Nat.card ↥(R : Subgroup Q)) (fun m ↦ Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ m)
      (Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup Q) ⊓ R ≤ R)) 5 hRcard
  have hPR_bot : (P : Subgroup Q) ⊓ R = ⊥ := Subgroup.eq_bot_of_card_eq _ <|
    Nat.dvd_one.mp (Nat.dvd_gcd hdvd3 hdvd5)
  obtain ⟨⟨x, hxP⟩, hx3⟩ :=
    exists_prime_orderOf_dvd_card' (G := (P : Subgroup Q)) 3 (by rw [hPcard])
  obtain ⟨⟨y, hyR⟩, hy5⟩ :=
    exists_prime_orderOf_dvd_card' (G := (R : Subgroup Q)) 5 (by rw [hRcard])
  have hox : orderOf x = 3 := (Subgroup.orderOf_coe (⟨x, hxP⟩ : (P : Subgroup Q))).trans hx3
  have hoy : orderOf y = 5 := (Subgroup.orderOf_coe (⟨y, hyR⟩ : (R : Subgroup Q))).trans hy5
  have hoxy : orderOf (x * y) = 15 := by
    rw [(commute_of_normal_inf_eq_bot hPR_bot hxP hyR).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hox, hoy]; decide), hox, hoy]
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨x * y, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hoxy, hcard])⟩

private lemma exists_ne_one_commute_of_card_six {Q : Type*} [Group Q] [Finite Q]
    {N H : Subgroup Q} [N.Normal] [IsMulCommutative N] (hN6 : Nat.card ↥N = 6)
    (hH_gt : 2 < Nat.card ↥H) : ∃ h ∈ H, h ≠ 1 ∧ ∀ n ∈ N, Commute n h := by
  classical
  let _ := Fintype.ofFinite ↥N
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu2⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN6]; decide)
  obtain ⟨v, hv3⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hN6]; decide)
  have huv_ord : orderOf (u * v) = 6 := by
    rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hu2, hv3]; decide),
      hu2, hv3]
  have huv_top : Subgroup.zpowers (u * v) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, huv_ord, hN6])
  let conjH : H →* MulAut N :=
    { toFun := fun h ↦ MulAut.conjNormal (h : Q)
      map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun h₁ h₂ ↦ MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hu_sq : u ^ 2 = 1 := hu2 ▸ pow_orderOf_eq_one u
  have hv_cub : v ^ 3 = 1 := hv3 ▸ pow_orderOf_eq_one v
  have hu_ne1 : u ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hu2; omega
  have hv_ne1 : v ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hv3; omega
  have hv2_ne1 : v ^ 2 ≠ 1 := fun h1 ↦ by
    have := orderOf_dvd_of_pow_eq_one h1; rw [hv3] at this; exact absurd this (by decide)
  have hcover : ∀ w : ↥N, w = 1 ∨ w = v ∨ w = v ^ 2 ∨ w = u ∨ w = u * v ∨ w = u * v ^ 2 :=
    fun w ↦ by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (huv_top ▸ Subgroup.mem_top w)
      have hmod : (u * v) ^ m = (u * v) ^ (m % 6).toNat := by
        have hnn : 0 ≤ m % 6 := Int.emod_nonneg m (by decide)
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_eq_zpow_iff_modEq, huv_ord]
        exact (Int.mod_modEq m 6).symm
      rw [← hm, hmod, (Commute.all u v).mul_pow]
      have hm6 : (m % 6).toNat = 0 ∨ (m % 6).toNat = 1 ∨ (m % 6).toNat = 2 ∨
          (m % 6).toNat = 3 ∨ (m % 6).toNat = 4 ∨ (m % 6).toNat = 5 := by omega
      have hu3 : u ^ 3 = u := by rw [pow_succ, hu_sq, one_mul]
      have hu4 : u ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hu_sq, one_pow]
      have hu5 : u ^ 5 = u := by rw [pow_succ, hu4, one_mul]
      have hv4 : v ^ 4 = v := by rw [pow_succ, hv_cub, one_mul]
      have hv5 : v ^ 5 = v ^ 2 := by rw [show 5 = 3 + 2 by rfl, pow_add, hv_cub, one_mul]
      rcases hm6 with h | h | h | h | h | h <;> rw [h]
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
      · exact Or.inr (Or.inr (Or.inl (by rw [hu_sq, one_mul])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hu3, hv_cub, mul_one]))))
      · exact Or.inr (Or.inl (by rw [hu4, hv4, one_mul]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hu5, hv5])))))
  let S : Finset ↥N := {v, v ^ 2}
  have hv_mem : ∀ w : ↥N, orderOf w = 3 → w ∈ S := fun w hw3 ↦ by
    have hw_cub : w ^ 3 = 1 := hw3 ▸ pow_orderOf_eq_one w
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hw3; omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hcover w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw_ne1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rw [pow_succ, hu_sq, one_mul] at hw_cub; exact hu_ne1 hw_cub
    · exfalso; rw [(Commute.all u v).mul_pow, pow_succ u 2, hu_sq, one_mul, hv_cub, mul_one]
        at hw_cub; exact hu_ne1 hw_cub
    · exfalso; rw [(Commute.all u (v ^ 2)).mul_pow, pow_succ u 2, hu_sq, one_mul, ← pow_mul,
        mul_comm 2 3, pow_mul, hv_cub, one_pow, mul_one] at hw_cub; exact hu_ne1 hw_cub
  have hu_uniq : ∀ w : ↥N, orderOf w = 2 → w = u := fun w hw2 ↦ by
    have hw_sq : w ^ 2 = 1 := hw2 ▸ pow_orderOf_eq_one w
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hw2; omega
    rcases hcover w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hw_ne1
    · exact absurd hw_sq hv2_ne1
    · exfalso; rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hv_cub, one_mul, pow_one] at hw_sq
      exact hv_ne1 hw_sq
    · rfl
    · exfalso; rw [(Commute.all u v).mul_pow, hu_sq, one_mul] at hw_sq; exact hv2_ne1 hw_sq
    · exfalso; rw [(Commute.all u (v ^ 2)).mul_pow, hu_sq, one_mul, ← pow_mul,
        show 2 * 2 = 3 + 1 by rfl, pow_add, hv_cub, one_mul, pow_one] at hw_sq; exact hv_ne1 hw_sq
  have hS_le2 : Nat.card ↥S ≤ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Finset.card_insert_le v {v ^ 2}).trans (by simp)
  have hninj : ¬ Function.Injective (fun h : H ↦ (⟨conjH h v,
      hv_mem _ ((MulEquiv.orderOf_eq (conjH h) v).trans hv3)⟩ : ↥S)) := fun hinj ↦ by
    have := (Nat.card_le_card_of_injective _ hinj).trans hS_le2; omega
  rw [Function.not_injective_iff] at hninj
  obtain ⟨h₁, h₂, heq, hne⟩ := hninj
  have hh_ne1 : h₁⁻¹ * h₂ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
  refine ⟨(h₁⁻¹ * h₂ : H), (h₁⁻¹ * h₂).property, fun h1 ↦ hh_ne1 (Subtype.ext h1), fun n hn ↦ ?_⟩
  set h := h₁⁻¹ * h₂
  have hfix_v : conjH h v = v := by
    have hv12 : conjH h₁ v = conjH h₂ v := congrArg Subtype.val heq
    calc conjH h v = (conjH h₁)⁻¹ (conjH h₂ v) := by simp [h, map_mul, map_inv, MulAut.mul_apply]
      _ = (conjH h₁)⁻¹ (conjH h₁ v) := by rw [← hv12]
      _ = v := (conjH h₁).symm_apply_apply v
  have hfix_u : conjH h u = u := hu_uniq _ ((MulEquiv.orderOf_eq (conjH h) u).trans hu2)
  have hfix_gen : conjH h (u * v) = u * v := by rw [map_mul, hfix_u, hfix_v]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (huv_top ▸ Subgroup.mem_top (⟨n, hn⟩ : N))
  have hfix_n : conjH h ⟨n, hn⟩ = ⟨n, hn⟩ := by rw [← hm, map_zpow, hfix_gen]
  have hconj : (h : Q) * n * (h : Q)⁻¹ = n := by simpa [conjH] using congrArg Subtype.val hfix_n
  exact (show n * (h : Q) = (h : Q) * n by
    calc n * (h : Q) = ((h : Q) * n * (h : Q)⁻¹) * (h : Q) := congrArg (· * (h : Q)) hconj.symm
      _ = (h : Q) * n := by group)

private lemma forall_eq_of_sum_eq_card_mul {α : Type*} {s : Finset α} {f : α → ℕ} {M : ℕ}
    (hle : ∀ x ∈ s, f x ≤ M) (hsum : ∑ x ∈ s, f x = s.card * M) :
    ∀ x ∈ s, f x = M := fun x hx ↦ by
  classical
  by_contra hne
  have hlt : f x < M := lt_of_le_of_ne (hle x hx) hne
  have hrest : ∑ y ∈ s.erase x, f y ≤ (s.erase x).card * M :=
    (Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsplit := Finset.add_sum_erase s f hx
  have hcard : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
  nlinarith

private lemma sum_two_values_card_filter {α : Type*} {s : Finset α} {f : α → ℕ}
    {a b : ℕ} (hmem : ∀ x ∈ s, f x = a ∨ f x = b) :
    ∑ x ∈ s, f x = (s.filter fun x ↦ f x = a).card * a +
      (s.card - (s.filter fun x ↦ f x = a).card) * b := by
  have hpart := (Finset.sum_filter_add_sum_filter_not s (fun x ↦ f x = a) f).symm
  have h1 : ∑ x ∈ s.filter (fun x ↦ f x = a), f x = (s.filter fun x ↦ f x = a).card * a := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ x ∈ s.filter (fun x ↦ ¬ f x = a), f x =
      (s.filter fun x ↦ ¬ f x = a).card * b := by
    rw [Finset.sum_congr rfl fun x hx ↦
      (hmem x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := s) (p := fun x ↦ f x = a)
  rw [hpart, h1, h2, show (s.filter fun x ↦ ¬ f x = a).card =
    s.card - (s.filter fun x ↦ f x = a).card by omega]

private lemma card_filter_mem_subgroup_ne_one {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (K : Subgroup Q) [DecidablePred (· ∈ K)] {m : ℕ} (hm : Nat.card ↥K = m) :
    (Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1).card = m - 1 := by
  have h1 : (Finset.univ.filter fun q : Q ↦ q ∈ K).card = m := by
    rw [← hm, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter])
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Q ↦ q ∈ K) (p := fun q : Q ↦ q ≠ 1)
  have hones : (Finset.univ.filter fun q : Q ↦ q ∈ K).filter (fun q : Q ↦ ¬ q ≠ 1) = {1} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ one_mem _, h⟩⟩
  have heq : (Finset.univ.filter fun q : Q ↦ q ∈ K).filter (fun q : Q ↦ q ≠ 1) =
      Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1 := by ext q; simp [Finset.mem_filter]
  rw [heq, hones, Finset.card_singleton, h1] at hpart; omega

private lemma not_five_order_three_of_natCard_eighteen {H : Type*} [Group H] [Finite H]
    (hCA : IsCAGroup H) (hq18 : Nat.card (H ⧸ Subgroup.center H) = 18)
    (S3 : Finset (Subgroup (H ⧸ Subgroup.center H)))
    (hS3 : ∀ K ∈ S3, K ∈ quotientCentSet H ∧ Nat.card ↥K = 3) (hc3 : 5 ≤ S3.card) : False := by
  classical
  let Q := H ⧸ Subgroup.center H
  let _ := Fintype.ofFinite Q
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 Q))
  have hP9 : Nat.card ↥(P : Subgroup Q) = 9 := by
    simpa using sylow_card_of_mul_not_dvd P (k := 2) (m := 2) (by rw [hq18]; norm_num) (by decide)
  have : P.Normal := Subgroup.normal_of_index_eq_two
    (by have hm := (P : Subgroup Q).card_mul_index; rw [hP9, hq18] at hm; omega)
  let fib (K : Subgroup Q) := Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1
  have hdisj : (S3 : Set (Subgroup Q)).PairwiseDisjoint fib :=
    fun K₁ h₁ K₂ h₂ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦
      (Finset.mem_filter.mp hq₁).2.2 (Subgroup.mem_bot.mp
        (pairwise_inf_eq_bot_quotientCentSet hCA (hS3 K₁ h₁).1 (hS3 K₂ h₂).1 hne ▸
          ⟨(Finset.mem_filter.mp hq₁).2.1, (Finset.mem_filter.mp hq₂).2.1⟩))
  have hsub : S3.biUnion fib ⊆ fib (P : Subgroup Q) := fun q hq ↦ by
    obtain ⟨K, hKS, hqf⟩ := Finset.mem_biUnion.mp hq
    have hKp : IsPGroup 3 K := IsPGroup.of_card (by rw [(hS3 K hKS).2, pow_one])
    obtain ⟨S, hKS'⟩ := hKp.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q P S
    have hSeq : g • P = P := Sylow.smul_eq_of_normal
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSeq ▸ hKS') (Finset.mem_filter.mp hqf).2.1,
      (Finset.mem_filter.mp hqf).2.2⟩
  have hle8 :=
    (Finset.card_le_card hsub).trans (card_filter_mem_subgroup_ne_one (P : Subgroup Q) hP9).le
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun K hK ↦
      card_filter_mem_subgroup_ne_one K (hS3 K hK).2, Finset.sum_const, smul_eq_mul] at hle8
  omega

private lemma four_elem_cover {Q : Type*} [Group Q] [Finite Q] (hsq : ∀ x : Q, x ^ 2 = 1)
    {K : Subgroup Q} (hK4 : Nat.card ↥K = 4) {a b : Q} (ha : a ∈ K) (hb : b ∈ K)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) :
    ∀ u ∈ K, u = 1 ∨ u = a ∨ u = b ∨ u = a * b := fun u hu ↦ by
  classical
  let _ := Fintype.ofFinite ↥K
  let s : Finset ↥K := {1, ⟨a, ha⟩, ⟨b, hb⟩, ⟨a * b, K.mul_mem ha hb⟩}
  have hab_ne1 : a * b ≠ 1 := fun h ↦ hab (by
    calc a = (a * b) * b := by rw [mul_assoc, ← sq, hsq b, mul_one]
      _ = b := by rw [h, one_mul])
  have hab_nea : a * b ≠ a := fun h ↦ hb1 (mul_left_cancel (a := a) (h.trans (mul_one a).symm))
  have hab_neb : a * b ≠ b := fun h ↦ ha1 (mul_right_cancel (b := b) (h.trans (one_mul b).symm))
  have hsc : s.card = 4 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [Subtype.ext_iff, hab_neb.symm]
    · simp [Subtype.ext_iff, hab, hab_nea.symm]
    · simp [Subtype.ext_iff, ha1.symm, hb1.symm, hab_ne1.symm]
  have htop : s = Finset.univ := Finset.eq_univ_of_card s
    (by rw [hsc, ← Nat.card_eq_fintype_card, hK4])
  have hmem : (⟨u, hu⟩ : ↥K) ∈ s := htop.symm ▸ Finset.mem_univ _
  simpa [s, Subtype.ext_iff] using hmem

end PrivateHelpers

/-! ### 2. Classification of $|G / Z(G)|$ for $n = 8$ -/

section SmallCountEight

private lemma not_hasCentralizerCount_eight_card_sixteen {H : Type*} [Group H] [Finite H]
    (hH : HasCentralizerCount H 8) (hCA : IsCAGroup H)
    (hq16 : Nat.card (H ⧸ Subgroup.center H) = 16)
    (hc4 : ((ncard_quotientCentSet_eq_sub_one hH).1.toFinset.filter
      fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 4).card = 4)
    (hc2 : ((ncard_quotientCentSet_eq_sub_one hH).1.toFinset.filter
      fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 2).card = 3) : False := by
  classical
  let _ := Fintype.ofFinite H
  let π := QuotientGroup.mk' (Subgroup.center H)
  let Q := H ⧸ Subgroup.center H
  let A := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  let S2 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 2
  let S4 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 4
  have hS2_conj : ∀ (g : Q) (K : Subgroup Q), K ∈ S2 → MulAut.conj g • K ∈ S2 := fun g K hK ↦ by
    obtain ⟨hKA, hK2⟩ := Finset.mem_filter.mp hK
    have hsmul : MulAut.conj g • K = K.map (MulAut.conj g).toMonoidHom := by
      ext y; simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        MulAut.smul_def, MulAut.conj_inv_apply]
      exact ⟨fun h ↦ ⟨g⁻¹ * y * g, h, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩,
        fun ⟨u, hu, huy⟩ ↦ huy ▸ by simpa [mul_assoc] using hu⟩
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
      (conj_smul_mem_quotientCentSet g ((Set.Finite.mem_toFinset _).mp hKA)), ?_⟩
    rw [hsmul]
    exact ((Nat.card_congr
      (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).toEquiv).symm).trans hK2
  let instAct : MulAction Q ↥S2 :=
    { smul := fun g K ↦ ⟨MulAut.conj g • K.val, hS2_conj g K.val K.property⟩
      one_smul := fun K ↦ Subtype.ext (by change MulAut.conj (1 : Q) • K.val = K.val; simp)
      mul_smul := fun g₁ g₂ K ↦ Subtype.ext (by
        change MulAut.conj (g₁ * g₂) • K.val = MulAut.conj g₁ • (MulAut.conj g₂ • K.val)
        rw [map_mul, mul_smul]) }
  let _ : MulAction Q ↥S2 := instAct
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2grp : IsPGroup 2 Q :=
    IsPGroup.of_card (by change Nat.card (H ⧸ Subgroup.center H) = 2 ^ 4; rw [hq16]; norm_num)
  have hmod : Nat.card ↥S2 ≡ Nat.card (MulAction.fixedPoints Q ↥S2) [MOD 2] :=
    h2grp.card_modEq_card_fixedPoints ↥S2
  have hS2_nat : Nat.card ↥S2 = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hc2
  have hfix_pos : 0 < Nat.card (MulAction.fixedPoints Q ↥S2) := by
    by_contra h0; rw [show Nat.card (MulAction.fixedPoints Q ↥S2) = 0 by omega, hS2_nat] at hmod
    exact absurd hmod (by decide)
  obtain ⟨⟨⟨K₀, hK₀S2⟩, hK₀fix⟩⟩ := Finite.card_pos_iff.mp hfix_pos
  have hK₀_mem : K₀ ∈ quotientCentSet H :=
    (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hK₀S2).1
  have hK₀2 : Nat.card ↥K₀ = 2 := (Finset.mem_filter.mp hK₀S2).2
  have hK₀norm : K₀.Normal := ⟨fun x hx g ↦ by
    have hfixg : MulAut.conj g • K₀ = K₀ := congrArg Subtype.val (hK₀fix g)
    rw [← hfixg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply]
    simpa [mul_assoc] using hx⟩
  obtain ⟨⟨tbar, htbarK₀⟩, htbar_ord⟩ := exists_prime_orderOf_dvd_card' (G := K₀) 2 (by rw [hK₀2])
  have hotbar : orderOf tbar = 2 := (Subgroup.orderOf_coe (⟨tbar, htbarK₀⟩ : K₀)).trans htbar_ord
  have htbar1 : tbar ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hotbar; omega
  have hK₀_eq : ∀ y ∈ K₀, y = 1 ∨ y = tbar := fun y hy ↦ by
    have hgen : K₀ = Subgroup.zpowers tbar :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htbarK₀)
        (by rw [Nat.card_zpowers, hotbar, hK₀2])).symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ hy)
    have hmod2 : tbar ^ k = tbar ^ (k % 2) := by
      rw [zpow_eq_zpow_iff_modEq, hotbar]; exact (Int.mod_modEq k 2).symm
    rw [hmod2] at hk
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h0 | h1
    · left; rw [← hk, h0, zpow_zero]
    · right; rw [← hk, h1, zpow_one]
  have htbar_cent : ∀ g : Q, g * tbar * g⁻¹ = tbar := fun g ↦
    (hK₀_eq _ (hK₀norm.conj_mem tbar htbarK₀ g)).resolve_left fun h1 ↦ htbar1 <| by
      calc tbar = g⁻¹ * (g * tbar * g⁻¹) * g := by group
        _ = 1 := by rw [h1]; group
  obtain ⟨t, ht_eq⟩ := QuotientGroup.mk_surjective tbar
  have htZ : t ∉ Subgroup.center H := fun hz ↦ htbar1 (ht_eq ▸ (QuotientGroup.eq_one_iff t).mpr hz)
  have hcomm_t_Z : ∀ g : H, ⁅g, t⁆ ∈ Subgroup.center H := fun g ↦ by
    refine (QuotientGroup.eq_one_iff ⁅g, t⁆).mp ?_
    change π (g * t * g⁻¹ * t⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, ht_eq, htbar_cent (g : Q), mul_inv_cancel]
  have ht_sq_Z : t * t ∈ Subgroup.center H := by
    refine (QuotientGroup.eq_one_iff (t * t)).mp ?_
    change π (t * t) = 1
    rw [map_mul, QuotientGroup.mk'_apply, ht_eq, ← sq, ← hotbar, pow_orderOf_eq_one]
  let φ : H →* H :=
    { toFun := fun g ↦ ⁅g, t⁆
      map_one' := commutatorElement_one_left t
      map_mul' := fun g₁ g₂ ↦ by
        have hZ1 := Subgroup.mem_center_iff.mp (hcomm_t_Z g₁)
        have hZ2 := Subgroup.mem_center_iff.mp (hcomm_t_Z g₂)
        simp only [commutatorElement_def] at hZ1 hZ2 ⊢
        calc g₁ * g₂ * t * (g₁ * g₂)⁻¹ * t⁻¹
            = g₁ * (g₂ * t * g₂⁻¹ * t⁻¹) * (t * g₁⁻¹ * t⁻¹) := by group
          _ = (g₂ * t * g₂⁻¹ * t⁻¹) * g₁ * (t * g₁⁻¹ * t⁻¹) := by rw [hZ2 g₁]
          _ = (g₂ * t * g₂⁻¹ * t⁻¹) * (g₁ * t * g₁⁻¹ * t⁻¹) := by group
          _ = (g₁ * t * g₁⁻¹ * t⁻¹) * (g₂ * t * g₂⁻¹ * t⁻¹) := hZ1 _ }
  have hφ_ker : φ.ker = Subgroup.centralizer ({t} : Set H) := by
    ext g; simp [φ, MonoidHom.mem_ker, Subgroup.mem_centralizer_singleton_iff,
      commutatorElement_eq_one_iff_commute]
  have hCt_map : (Subgroup.centralizer ({t} : Set H)).map π = K₀ := by
    have hmem : (Subgroup.centralizer ({t} : Set H)).map π ∈ quotientCentSet H :=
      mem_quotientCentSet_iff.mpr ⟨_, ⟨t, rfl⟩, fun htop ↦ htZ
        ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton t)), rfl⟩
    by_contra hne
    have hbot := pairwise_inf_eq_bot_quotientCentSet hCA hmem hK₀_mem hne
    have ht_in : tbar ∈ (Subgroup.centralizer ({t} : Set H)).map π :=
      ht_eq ▸ Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    exact htbar1 (Subgroup.mem_bot.mp (hbot ▸ ⟨ht_in, htbarK₀⟩))
  have hCt_idx : (Subgroup.centralizer ({t} : Set H)).index = 8 := by
    have hidx := Subgroup.index_map_eq (Subgroup.centralizer ({t} : Set H))
      (QuotientGroup.mk'_surjective (Subgroup.center H))
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)
    rw [hCt_map] at hidx
    have hm := K₀.card_mul_index
    change Nat.card ↥K₀ * K₀.index = Nat.card (H ⧸ Subgroup.center H) at hm
    rw [hK₀2, hq16] at hm; omega
  have hcomm_ge8 : 8 ≤ Nat.card ↥(_root_.commutator H) := by
    have hle : φ.range ≤ _root_.commutator H := by
      rintro _ ⟨g, rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top t)
    have hcard_range : Nat.card ↥φ.range = 8 := by
      have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [← hq, ← Subgroup.index_eq_card, hφ_ker, hCt_idx]
    rw [← hcard_range]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
  have hφ_sq : ∀ g : H, φ g * φ g = 1 := fun g ↦ by
    have hZg : ∀ u : H, u * φ g = φ g * u := Subgroup.mem_center_iff.mp (hcomm_t_Z g)
    have hgt : g * t * g⁻¹ = φ g * t := by change g * t * g⁻¹ = g * t * g⁻¹ * t⁻¹ * t; group
    have h1 : g * (t * t) * g⁻¹ = (φ g * φ g) * (t * t) := by
      calc g * (t * t) * g⁻¹ = (g * t * g⁻¹) * (g * t * g⁻¹) := by group
        _ = (φ g * t) * (φ g * t) := by rw [hgt]
        _ = φ g * (t * φ g) * t := by group
        _ = φ g * (φ g * t) * t := by rw [hZg t]
        _ = (φ g * φ g) * (t * t) := by group
    have h2 : g * (t * t) * g⁻¹ = t * t := by
      calc g * (t * t) * g⁻¹ = (t * t) * g * g⁻¹ := by
            rw [Subgroup.mem_center_iff.mp ht_sq_Z g]
        _ = t * t := by group
    exact mul_right_cancel (by rw [← h1, h2, one_mul] : (φ g * φ g) * (t * t) = 1 * (t * t))
  have hQ_sq : ∀ x : Q, x ^ 2 = 1 := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg2_ker : g * g ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, hφ_sq g]
    have hx2_K₀ : (g : Q) ^ 2 ∈ K₀ := by
      rw [sq, ← QuotientGroup.mk_mul, ← hCt_map]
      exact Subgroup.mem_map_of_mem π (hφ_ker ▸ hg2_ker)
    by_cases hxK₀ : (g : Q) ∈ K₀
    · rcases hK₀_eq _ hxK₀ with h1 | ht'
      · rw [h1, one_pow]
      · rw [ht', ← hotbar, pow_orderOf_eq_one]
    · obtain ⟨K, hKA, hxK⟩ :=
        exists_mem_quotientCentSet_of_ne_one (fun h1 : (g : Q) = 1 ↦ hxK₀ (h1 ▸ one_mem K₀))
      have hbot := pairwise_inf_eq_bot_quotientCentSet hCA hKA hK₀_mem (fun heq ↦ hxK₀ (heq ▸ hxK))
      exact Subgroup.mem_bot.mp (hbot ▸ ⟨K.pow_mem hxK 2, hx2_K₀⟩)
  have hQ_comm : ∀ x y : Q, x * y = y * x := fun x y ↦ by
    have hinv : ∀ z : Q, z⁻¹ = z := fun z ↦
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hQ_sq z)
    calc x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv, hinv]
  have hmul_cancel : ∀ x y z : Q, (x * z) * (y * z) = x * y := fun x y z ↦ by
    calc (x * z) * (y * z) = x * (z * y) * z := by group
      _ = x * (y * z) * z := by rw [hQ_comm z y]
      _ = x * y * (z ^ 2) := by rw [sq]; group
      _ = x * y := by rw [hQ_sq z, mul_one]
  have hcomm_Z : ∀ a b : H, ⁅a, b⁆ ∈ Subgroup.center H := fun a b ↦ by
    refine (QuotientGroup.eq_one_iff ⁅a, b⁆).mp ?_
    change π (a * b * a⁻¹ * b⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hQ_comm (π a) (π b)]; group
  have hcomm_eq_of_mk : ∀ a₁ a₂ b₁ b₂ : H, (a₁ : Q) = (a₂ : Q) → (b₁ : Q) = (b₂ : Q) →
      ⁅a₁, b₁⁆ = ⁅a₂, b₂⁆ := fun a₁ a₂ b₁ b₂ ha hb ↦ by
    have hza : a₂⁻¹ * a₁ ∈ Subgroup.center H := QuotientGroup.eq.mp ha.symm
    have hzb : b₂⁻¹ * b₁ ∈ Subgroup.center H := QuotientGroup.eq.mp hb.symm
    have ha' : a₁ = a₂ * (a₂⁻¹ * a₁) := (mul_inv_cancel_left a₂ a₁).symm
    have hb' : b₁ = b₂ * (b₂⁻¹ * b₁) := (mul_inv_cancel_left b₂ b₁).symm
    set za := a₂⁻¹ * a₁; set zb := b₂⁻¹ * b₁
    have hza_c := Subgroup.mem_center_iff.mp hza
    have hzb_c := Subgroup.mem_center_iff.mp hzb
    rw [ha', hb']
    change (a₂ * za) * (b₂ * zb) * (a₂ * za)⁻¹ * (b₂ * zb)⁻¹ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹
    have h1 : (a₂ * za) * (b₂ * zb) = (a₂ * b₂) * (za * zb) := by
      calc a₂ * za * (b₂ * zb) = a₂ * (za * b₂) * zb := by group
        _ = a₂ * (b₂ * za) * zb := by rw [← hza_c b₂]
        _ = a₂ * b₂ * (za * zb) := by group
    have h4 : za⁻¹ ∈ Subgroup.center H := Subgroup.inv_mem _ hza
    calc (a₂ * za) * (b₂ * zb) * (a₂ * za)⁻¹ * (b₂ * zb)⁻¹
        = (a₂ * b₂) * (za * zb) * (za⁻¹ * a₂⁻¹) * (zb⁻¹ * b₂⁻¹) := by
          rw [h1, mul_inv_rev a₂ za, mul_inv_rev b₂ zb]
      _ = (a₂ * b₂) * za * (zb * za⁻¹) * a₂⁻¹ * zb⁻¹ * b₂⁻¹ := by group
      _ = (a₂ * b₂) * za * (za⁻¹ * zb) * a₂⁻¹ * zb⁻¹ * b₂⁻¹ := by
          rw [Subgroup.mem_center_iff.mp h4 zb]
      _ = (a₂ * b₂) * (zb * a₂⁻¹) * zb⁻¹ * b₂⁻¹ := by group
      _ = (a₂ * b₂) * (a₂⁻¹ * zb) * zb⁻¹ * b₂⁻¹ := by rw [← hzb_c a₂⁻¹]
      _ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹ := by group
  let B : Q → Q → H := fun x y ↦ ⁅Quotient.out x, Quotient.out y⁆
  have hB_mk : ∀ a b : H, B (a : Q) (b : Q) = ⁅a, b⁆ := fun a b ↦
    hcomm_eq_of_mk _ a _ b (Quotient.out_eq (a : Q)) (Quotient.out_eq (b : Q))
  have hB_Z : ∀ x y : Q, B x y ∈ Subgroup.center H := fun x y ↦ hcomm_Z _ _
  have hB_mul_left : ∀ x₁ x₂ y : Q, B (x₁ * x₂) y = B x₁ y * B x₂ y := fun x₁ x₂ y ↦ by
    obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective x₁
    obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective x₂
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, hB_mk, hB_mk, hB_mk]
    have hZ1 := Subgroup.mem_center_iff.mp (hcomm_Z a₁ b)
    have hZ2 := Subgroup.mem_center_iff.mp (hcomm_Z a₂ b)
    simp only [commutatorElement_def] at hZ1 hZ2 ⊢
    calc a₁ * a₂ * b * (a₁ * a₂)⁻¹ * b⁻¹
        = a₁ * (a₂ * b * a₂⁻¹ * b⁻¹) * (b * a₁⁻¹ * b⁻¹) := by group
      _ = (a₂ * b * a₂⁻¹ * b⁻¹) * a₁ * (b * a₁⁻¹ * b⁻¹) := by rw [hZ2 a₁]
      _ = (a₂ * b * a₂⁻¹ * b⁻¹) * (a₁ * b * a₁⁻¹ * b⁻¹) := by group
      _ = (a₁ * b * a₁⁻¹ * b⁻¹) * (a₂ * b * a₂⁻¹ * b⁻¹) := hZ1 _
  have hB_inv : ∀ x y : Q, B y x = (B x y)⁻¹ := fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hB_mk, hB_mk]; change b * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹; group
  have hB_mul_right : ∀ x y₁ y₂ : Q, B x (y₁ * y₂) = B x y₁ * B x y₂ := fun x y₁ y₂ ↦ by
    have hZ1 := Subgroup.mem_center_iff.mp (hB_Z x y₁)
    rw [← inv_inv (B x (y₁ * y₂)), ← hB_inv, hB_mul_left, mul_inv_rev, ← hB_inv, ← hB_inv,
      hZ1 (B x y₂)]
  have hB_one_left : ∀ y : Q, B 1 y = 1 := fun y ↦ by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change B ((1 : H) : Q) (b : Q) = 1; rw [hB_mk]; exact commutatorElement_one_left b
  have hB_one_right : ∀ x : Q, B x 1 = 1 := fun x ↦ by
    rw [← inv_inv (B x 1), ← hB_inv, hB_one_left, inv_one]
  have hB_sq : ∀ x y : Q, B x y * B x y = 1 := fun x y ↦ by
    rw [← hB_mul_left, ← sq, hQ_sq x, hB_one_left]
  have hB_symm : ∀ x y : Q, B y x = B x y := fun x y ↦ by
    rw [hB_inv, inv_eq_of_mul_eq_one_right (hB_sq x y)]
  have hB_vanish : ∀ K ∈ quotientCentSet H, ∀ x ∈ K, ∀ y ∈ K, B x y = 1 := fun K hK x hx y hy ↦ by
    obtain ⟨C, ⟨a, rfl⟩, hne, rfl⟩ := mem_quotientCentSet_iff.mp hK
    have haZ : a ∉ Subgroup.center H := fun hz ↦ hne
      (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hz))
    have hCab := hCA a haZ
    obtain ⟨u, huC, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨v, hvC, rfl⟩ := Subgroup.mem_map.mp hy
    change B (u : Q) (v : Q) = 1
    rw [hB_mk, commutatorElement_eq_one_iff_mul_comm]
    exact congrArg Subtype.val (@mul_comm' _ _ hCab ⟨u, huC⟩ ⟨v, hvC⟩)
  have hS4_card : S4.card = 4 := hc4
  obtain ⟨H₁, hH₁S4⟩ := Finset.card_pos.mp (by omega : 0 < S4.card)
  obtain ⟨H₂, hH₂S4⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hH₁S4]; omega : 0 < (S4.erase H₁).card)
  obtain ⟨H₃, hH₃S4⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hH₂S4, Finset.card_erase_of_mem hH₁S4]; omega :
      0 < ((S4.erase H₁).erase H₂).card)
  obtain ⟨H₄, hH₄S4⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hH₃S4, Finset.card_erase_of_mem hH₂S4,
        Finset.card_erase_of_mem hH₁S4]; omega :
      0 < (((S4.erase H₁).erase H₂).erase H₃).card)
  have hmemS4 : ∀ K ∈ S4, K ∈ quotientCentSet H ∧ Nat.card ↥K = 4 := fun K hK ↦
    ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hK).1, (Finset.mem_filter.mp hK).2⟩
  have hH₂_mem : H₂ ∈ S4 := Finset.mem_of_mem_erase hH₂S4
  have hH₃_mem : H₃ ∈ S4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH₃S4)
  have hH₄_mem : H₄ ∈ S4 :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH₄S4))
  have hne12 : H₁ ≠ H₂ := (Finset.ne_of_mem_erase hH₂S4).symm
  have hne13 : H₁ ≠ H₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hH₃S4)).symm
  have hne23 : H₂ ≠ H₃ := (Finset.ne_of_mem_erase hH₃S4).symm
  have hne14 : H₁ ≠ H₄ :=
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hH₄S4))).symm
  have hne24 : H₂ ≠ H₄ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hH₄S4)).symm
  have hne34 : H₃ ≠ H₄ := (Finset.ne_of_mem_erase hH₄S4).symm
  have hprod_surj : ∀ {U V : Subgroup Q}, U ∈ S4 → V ∈ S4 → U ≠ V →
      ∀ q : Q, ∃ u ∈ U, ∃ v ∈ V, u * v = q := fun {U V} hU hV hne q ↦ by
    have hinf := pairwise_inf_eq_bot_quotientCentSet hCA (hmemS4 U hU).1 (hmemS4 V hV).1 hne
    let f : ↥U × ↥V → Q := fun p ↦ (p.1 : Q) * (p.2 : Q)
    have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      change (a₁ : Q) * (b₁ : Q) = (a₂ : Q) * (b₂ : Q) at h
      have hrel : (a₂ : Q)⁻¹ * (a₁ : Q) = (b₂ : Q) * (b₁ : Q)⁻¹ := by
        calc (a₂ : Q)⁻¹ * (a₁ : Q) = (a₂ : Q)⁻¹ * ((a₁ : Q) * (b₁ : Q)) * (b₁ : Q)⁻¹ := by group
          _ = (a₂ : Q)⁻¹ * ((a₂ : Q) * (b₂ : Q)) * (b₁ : Q)⁻¹ := by rw [h]
          _ = (b₂ : Q) * (b₁ : Q)⁻¹ := by group
      have hm : (a₂ : Q)⁻¹ * (a₁ : Q) ∈ (⊥ : Subgroup Q) := hinf ▸
        ⟨U.mul_mem (U.inv_mem a₂.property) a₁.property, hrel.symm ▸ V.mul_mem b₂.property
            (V.inv_mem b₁.property)⟩
      have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hm)).symm
      subst ha; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    have hbij := bijective_of_injective_of_natCard_eq hinj
      (by change Nat.card (↥U × ↥V) = Nat.card (H ⧸ Subgroup.center H)
          rw [Nat.card_prod, (hmemS4 U hU).2, (hmemS4 V hV).2, hq16])
    obtain ⟨⟨u, v⟩, huv⟩ := hbij.2 q
    exact ⟨u.val, u.property, v.val, v.property, huv⟩
  have hproj : ∀ {K : Subgroup Q}, K ∈ S4 → K ≠ H₂ →
      ∀ u : Q, ∃ v ∈ H₂, u * v ∈ K := fun {K} hK hneK2 u ↦ by
    obtain ⟨w, hwK, v, hvH₂, hwv⟩ := hprod_surj hK hH₂_mem hneK2 u
    exact ⟨v, hvH₂, (show u * v = w by rw [← hwv, mul_assoc, ← sq, hQ_sq v, mul_one]) ▸ hwK⟩
  have he_exists : ∃ e₁ ∈ H₁, ∃ e₂ ∈ H₁, e₁ ≠ 1 ∧ e₂ ≠ 1 ∧ e₁ ≠ e₂ := by
    let _ := Fintype.ofFinite ↥H₁
    have hc : (Finset.univ.erase (1 : ↥H₁)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, (hmemS4 H₁ hH₁S4).2]
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase (1 : ↥H₁)).card)
    exact ⟨a.val, a.property, b.val, b.property, fun h ↦ (Finset.ne_of_mem_erase ha)
        (Subtype.ext h),
      fun h ↦ (Finset.ne_of_mem_erase hb) (Subtype.ext h), fun h ↦ hab (Subtype.ext h)⟩
  obtain ⟨e₁, he₁, e₂, he₂, he₁1, he₂1, he₁₂⟩ := he_exists
  have hH₁_cov := four_elem_cover hQ_sq (hmemS4 H₁ hH₁S4).2 he₁ he₂ he₁1 he₂1 he₁₂
  obtain ⟨f₁, hf₁, h13⟩ := hproj hH₃_mem hne23.symm e₁
  obtain ⟨f₂, hf₂, h23⟩ := hproj hH₃_mem hne23.symm e₂
  obtain ⟨g₁, hg₁, h14⟩ := hproj hH₄_mem hne24.symm e₁
  obtain ⟨g₂, hg₂, h24⟩ := hproj hH₄_mem hne24.symm e₂
  have hdisj_ne1 : ∀ {K : Subgroup Q}, K ∈ S4 → H₁ ≠ K → ∀ {e x : Q}, e ∈ H₁ → e ≠ 1 →
      e * x ∈ K → x ≠ 1 := fun {K} hK hne {e x} he he1 hex h1 ↦
    he1 (Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA
      (hmemS4 H₁ hH₁S4).1 (hmemS4 K hK).1 hne ▸ ⟨he, by simpa [h1] using hex⟩))
  have hdisj_inj : ∀ {K : Subgroup Q}, K ∈ S4 → H₁ ≠ K → ∀ {x y : Q},
      e₁ * x ∈ K → e₂ * y ∈ K → x ≠ y := fun {K} hK hne {x y} hx hy h ↦ he₁₂ <| by
    have hprod : e₁ * e₂ ∈ K := by
      have hm := K.mul_mem hx hy; rw [h, hmul_cancel] at hm; exact hm
    have he12_1 : e₁ * e₂ = 1 := Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA
      (hmemS4 H₁ hH₁S4).1 (hmemS4 K hK).1 hne ▸ ⟨H₁.mul_mem he₁ he₂, hprod⟩)
    calc e₁ = (e₁ * e₂) * e₂ := by rw [mul_assoc, ← sq, hQ_sq e₂, mul_one]
      _ = e₂ := by rw [he12_1, one_mul]
  have hf₁1 : f₁ ≠ 1 := hdisj_ne1 hH₃_mem hne13 he₁ he₁1 h13
  have hf₂1 : f₂ ≠ 1 := hdisj_ne1 hH₃_mem hne13 he₂ he₂1 h23
  have hf₁₂ : f₁ ≠ f₂ := hdisj_inj hH₃_mem hne13 h13 h23
  have hH₂_cov := four_elem_cover hQ_sq (hmemS4 H₂ hH₂_mem).2 hf₁ hf₂ hf₁1 hf₂1 hf₁₂
  have hg₁1 : g₁ ≠ 1 := hdisj_ne1 hH₄_mem hne14 he₁ he₁1 h14
  have hg₂1 : g₂ ≠ 1 := hdisj_ne1 hH₄_mem hne14 he₂ he₂1 h24
  have hg₁₂ : g₁ ≠ g₂ := hdisj_inj hH₄_mem hne14 h14 h24
  have h34_ne : ∀ {e u v : Q}, e ∈ H₁ → e ≠ 1 → u ∈ H₂ → e * u ∈ H₃ → e * v ∈ H₄ → v ≠ u :=
    fun {e u v} he he1 hu hu3 hv4 h ↦ by
      have h1 : e * u = 1 := Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA
        (hmemS4 H₃ hH₃_mem).1 (hmemS4 H₄ hH₄_mem).1 hne34 ▸ ⟨hu3, h ▸ hv4⟩)
      have heu : e = u := by rw [← mul_one e, ← hQ_sq u, sq, ← mul_assoc, h1, one_mul]
      exact he1 (Subgroup.mem_bot.mp (pairwise_inf_eq_bot_quotientCentSet hCA
        (hmemS4 H₁ hH₁S4).1 (hmemS4 H₂ hH₂_mem).1 hne12 ▸ ⟨he, heu ▸ hu⟩))
  have hg₁_ne_f₁ : g₁ ≠ f₁ := h34_ne he₁ he₁1 hf₁ h13 h14
  have hg₂_ne_f₂ : g₂ ≠ f₂ := h34_ne he₂ he₂1 hf₂ h23 h24
  have hgprod_ne : g₁ * g₂ ≠ f₁ * f₂ := fun h ↦ by
    have h3 : (e₁ * e₂) * (f₁ * f₂) ∈ H₃ := by
      have : (e₁ * f₁) * (e₂ * f₂) = (e₁ * e₂) * (f₁ * f₂) := by
        rw [mul_assoc e₁, ← mul_assoc f₁, hQ_comm f₁ e₂, mul_assoc e₂, ← mul_assoc e₁]
      exact this ▸ H₃.mul_mem h13 h23
    have h4 : (e₁ * e₂) * (f₁ * f₂) ∈ H₄ := by
      have : (e₁ * g₁) * (e₂ * g₂) = (e₁ * e₂) * (f₁ * f₂) := by
        rw [← h, mul_assoc e₁, ← mul_assoc g₁, hQ_comm g₁ e₂, mul_assoc e₂, ← mul_assoc e₁]
      exact this ▸ H₄.mul_mem h14 h24
    have h1 : (e₁ * e₂) * (f₁ * f₂) = 1 := Subgroup.mem_bot.mp
      (pairwise_inf_eq_bot_quotientCentSet hCA (hmemS4 H₃ hH₃_mem).1 (hmemS4 H₄ hH₄_mem).1 hne34 ▸
        ⟨h3, h4⟩)
    have heq : e₁ * e₂ = f₁ * f₂ := by
      rw [← mul_one (e₁ * e₂), ← hQ_sq (f₁ * f₂), sq, ← mul_assoc, h1, one_mul]
    have hbot : e₁ * e₂ = 1 := Subgroup.mem_bot.mp
      (pairwise_inf_eq_bot_quotientCentSet hCA (hmemS4 H₁ hH₁S4).1 (hmemS4 H₂ hH₂_mem).1 hne12 ▸
        ⟨H₁.mul_mem he₁ he₂, heq ▸ H₂.mul_mem hf₁ hf₂⟩)
    exact he₁₂ (by calc e₁ = (e₁ * e₂) * e₂ := by rw [mul_assoc, ← sq, hQ_sq e₂, mul_one]
      _ = e₂ := by rw [hbot, one_mul])
  have hB_e1f2_eq : B e₁ f₂ = B e₂ f₁ := by
    have hv : B (e₁ * f₁) (e₂ * f₂) = 1 := hB_vanish H₃ (hmemS4 H₃ hH₃_mem).1 _ h13 _ h23
    rw [hB_mul_left, hB_mul_right, hB_mul_right,
      hB_vanish H₁ (hmemS4 H₁ hH₁S4).1 e₁ he₁ e₂ he₂,
      hB_vanish H₂ (hmemS4 H₂ hH₂_mem).1 f₁ hf₁ f₂ hf₂, one_mul, mul_one, hB_symm e₂ f₁] at hv
    calc B e₁ f₂ = (B e₁ f₂ * B e₂ f₁) * B e₂ f₁ := by rw [mul_assoc, hB_sq, mul_one]
      _ = B e₂ f₁ := by rw [hv, one_mul]
  have hB_e2f2_eq : B e₂ f₂ = B e₁ f₁ * B e₁ f₂ := by
    have hv : B (e₁ * g₁) (e₂ * g₂) = 1 := hB_vanish H₄ (hmemS4 H₄ hH₄_mem).1 _ h14 _ h24
    have hcases : (g₁ = f₂ ∧ g₂ = f₁ * f₂) ∨ (g₁ = f₁ * f₂ ∧ g₂ = f₁) := by
      rcases hH₂_cov g₁ hg₁ with h | h | h | h
      · exact absurd h hg₁1
      · exact absurd h hg₁_ne_f₁
      · rcases hH₂_cov g₂ hg₂ with h' | h' | h' | h'
        · exact absurd h' hg₂1
        · exfalso; exact hgprod_ne (by rw [h, h', hQ_comm])
        · exact absurd h' hg₂_ne_f₂
        · exact Or.inl ⟨h, h'⟩
      · rcases hH₂_cov g₂ hg₂ with h' | h' | h' | h'
        · exact absurd h' hg₂1
        · exact Or.inr ⟨h, h'⟩
        · exact absurd h' hg₂_ne_f₂
        · exact absurd (h.trans h'.symm) hg₁₂
    have hsolve : (B e₁ f₁ * B e₁ f₂) * B e₂ f₂ = 1 → B e₂ f₂ = B e₁ f₁ * B e₁ f₂ := fun h ↦ by
      have hZ1 := Subgroup.mem_center_iff.mp (hB_Z e₁ f₁)
      calc B e₂ f₂ = 1 * (1 * B e₂ f₂) := by group
        _ = (B e₁ f₁ * B e₁ f₁) * ((B e₁ f₂ * B e₁ f₂) * B e₂ f₂) := by rw [hB_sq, hB_sq]
        _ = B e₁ f₁ * (B e₁ f₁ * B e₁ f₂) * B e₁ f₂ * B e₂ f₂ := by group
        _ = B e₁ f₁ * (B e₁ f₂ * B e₁ f₁) * B e₁ f₂ * B e₂ f₂ := by rw [hZ1 (B e₁ f₂)]
        _ = (B e₁ f₁ * B e₁ f₂) * ((B e₁ f₁ * B e₁ f₂) * B e₂ f₂) := by group
        _ = B e₁ f₁ * B e₁ f₂ := by rw [h, mul_one]
    rcases hcases with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
    · rw [hg1, hg2, hB_mul_left, hB_mul_right, hB_mul_right,
        hB_vanish H₁ (hmemS4 H₁ hH₁S4).1 e₁ he₁ e₂ he₂, one_mul, hB_mul_right,
        hB_vanish H₂ (hmemS4 H₂ hH₂_mem).1 f₂ hf₂ (f₁ * f₂) (H₂.mul_mem hf₁ hf₂), mul_one,
        hB_symm e₂ f₂] at hv
      exact hsolve (by simpa [mul_assoc] using hv)
    · rw [hg1, hg2, hB_mul_left, hB_mul_right, hB_mul_right,
        hB_vanish H₁ (hmemS4 H₁ hH₁S4).1 e₁ he₁ e₂ he₂,
        hB_vanish H₂ (hmemS4 H₂ hH₂_mem).1 (f₁ * f₂) (H₂.mul_mem hf₁ hf₂) f₁ hf₁,
        one_mul, mul_one, hB_mul_left, hB_symm e₂ f₁, hB_symm e₂ f₂, ← hB_e1f2_eq] at hv
      exact hsolve (by simpa [mul_assoc] using hv)
  set c₁ := B e₁ f₁; set c₂ := B e₁ f₂
  have hc1_sq : c₁ * c₁ = 1 := hB_sq e₁ f₁
  have hc2_sq : c₂ * c₂ = 1 := hB_sq e₁ f₂
  have hc12 : c₁ * c₂ = c₂ * c₁ := (Subgroup.mem_center_iff.mp (hB_Z e₁ f₁) c₂).symm
  let Wset : Finset H := {1, c₁, c₂, c₁ * c₂}
  have hW_mul : ∀ x ∈ Wset, ∀ y ∈ Wset, x * y ∈ Wset := by
    intro x hx y hy
    simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals try (simp [hc1_sq, hc2_sq]; done)
    · right; right; left; rw [← mul_assoc, hc1_sq, one_mul]
    · right; right; right; exact hc12.symm
    · right; left; rw [← mul_assoc, ← hc12, mul_assoc, hc2_sq, mul_one]
    · right; right; left; rw [mul_assoc, ← hc12, ← mul_assoc, hc1_sq, one_mul]
    · right; left; rw [mul_assoc, hc2_sq, mul_one]
    · left
      rw [mul_assoc, ← mul_assoc c₂ c₁ c₂, ← hc12, mul_assoc c₁ c₂ c₂, hc2_sq, mul_one, hc1_sq]
  have hW_inv : ∀ x ∈ Wset, x⁻¹ ∈ Wset := fun x hx ↦ by
    have hsq : x * x = 1 := by
      simp only [Wset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · exact hc1_sq
      · exact hc2_sq
      · rw [mul_assoc, ← mul_assoc c₂ c₁ c₂, ← hc12, mul_assoc c₁ c₂ c₂, hc2_sq, mul_one, hc1_sq]
    rwa [inv_eq_of_mul_eq_one_right hsq]
  let W : Subgroup H :=
    { carrier := (Wset : Set H), one_mem' := by simp [Wset],
      mul_mem' := fun hx hy ↦ hW_mul _ hx _ hy, inv_mem' := fun hx ↦ hW_inv _ hx }
  have hB_in_W : ∀ x y : Q, B x y ∈ W := fun x y ↦ by
    have hB_H₁H₂ : ∀ a ∈ H₁, ∀ b ∈ H₂, B a b ∈ W := fun a ha b hb ↦ by
      have hm1 : c₁ ∈ W := by simp [W, Wset]
      have hm2 : c₂ ∈ W := by simp [W, Wset]
      have hm12 : c₁ * c₂ ∈ W := by simp [W, Wset]
      rcases hH₁_cov a ha with ha' | ha' | ha' | ha' <;>
        rcases hH₂_cov b hb with hb' | hb' | hb' | hb' <;> rw [ha', hb']
      all_goals try (rw [hB_one_left]; exact W.one_mem)
      all_goals try (rw [hB_one_right]; exact W.one_mem)
      · exact hm1
      · exact hm2
      · rw [hB_mul_right]; exact hm12
      · rw [← hB_e1f2_eq]; exact hm2
      · rw [hB_e2f2_eq]; exact hm12
      · rw [hB_mul_right, ← hB_e1f2_eq, hB_e2f2_eq]; exact W.mul_mem hm2 hm12
      · rw [hB_mul_left, ← hB_e1f2_eq]; exact hm12
      · rw [hB_mul_left, hB_e2f2_eq]; exact W.mul_mem hm2 hm12
      · rw [hB_mul_left, hB_mul_right, hB_mul_right, ← hB_e1f2_eq, hB_e2f2_eq]
        exact W.mul_mem (W.mul_mem hm1 hm2) (W.mul_mem hm2 hm12)
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hprod_surj hH₁S4 hH₂_mem hne12 x
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hprod_surj hH₁S4 hH₂_mem hne12 y
    rw [hB_mul_left, hB_mul_right, hB_mul_right,
      hB_vanish H₁ (hmemS4 H₁ hH₁S4).1 a₁ ha₁ a₂ ha₂,
      hB_vanish H₂ (hmemS4 H₂ hH₂_mem).1 b₁ hb₁ b₂ hb₂, one_mul, mul_one, hB_symm a₂ b₁]
    exact W.mul_mem (hB_H₁H₂ a₁ ha₁ b₂ hb₂) (hB_H₁H₂ a₂ ha₂ b₁ hb₁)
  have hcomm_le_W : _root_.commutator H ≤ W := by
    rw [commutator_eq_closure]
    refine (Subgroup.closure_le W).mpr ?_
    rintro _ ⟨a, b, rfl⟩
    rw [← hB_mk a b]; exact hB_in_W (a : Q) (b : Q)
  have hW_card : Nat.card ↥W ≤ 4 := by
    have heq : Nat.card ↥W = Wset.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)
    have c1 := Finset.card_insert_le (1 : H) {c₁, c₂, c₁ * c₂}
    have c2 := Finset.card_insert_le c₁ ({c₂, c₁ * c₂} : Finset H)
    have c3 := Finset.card_insert_le c₂ ({c₁ * c₂} : Finset H)
    have c4 : ({c₁ * c₂} : Finset H).card = 1 := Finset.card_singleton _
    change Wset.card ≤ ({c₁, c₂, c₁ * c₂} : Finset H).card + 1 at c1
    omega
  have hcomm_le4 : Nat.card ↥(_root_.commutator H) ≤ 4 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hcomm_le_W)).trans hW_card
  omega

/-- **8-centralizer central-quotient order restriction**: for every group `G` (finite or infinite)
with `HasCentralizerCount G 8`, `Nat.card (G ⧸ Subgroup.center G) ∈ {8, 12}`. -/
theorem natCard_quotient_center_of_hasCentralizerCount_eight {G : Type*} [Group G]
    (hG : HasCentralizerCount G 8) :
    Nat.card (G ⧸ Subgroup.center G) = 8 ∨ Nat.card (G ⧸ Subgroup.center G) = 12 := by
  classical
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  have hH : HasCentralizerCount H 8 := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hcard_eq : Nat.card (G ⧸ Subgroup.center G) = Nat.card (H ⧸ Subgroup.center H) :=
    Nat.card_congr eIso.quotCenterEquiv.toEquiv
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hH (by decide)
  have hnc := not_isCyclic_quotient_center_of_hasCentralizerCount hH (by decide)
  obtain ⟨H₁, hH₁, hq, ha2, hr2, ha_le, hr_le, hle_a₁, hle_r₁, hsum_le⟩ :=
    exists_max_natCard_quotientCentSet hCA hH (by decide)
  set q := Nat.card (H ⧸ Subgroup.center H)
  set a₁ := Nat.card ↥H₁
  set r₁ := q / a₁
  change q = a₁ * r₁ at hq; change 2 ≤ r₁ at hr2
  change a₁ ≤ 8 - 2 at ha_le; change r₁ ≤ 8 - 2 at hr_le
  change q + (8 - 2) ≤ (8 - 1) * a₁ at hsum_le
  let A := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA7 : A.card = 7 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hH).2
  have hH₁A : H₁ ∈ A := (Set.Finite.mem_toFinset _).mpr hH₁
  have herase6 : (A.erase H₁).card = 6 := by rw [Finset.card_erase_of_mem hH₁A, hA7]
  have hsum : q + 6 = ∑ K ∈ A, Nat.card ↥K := sum_natCard_quotientCentSet_eq hCA hH (by decide)
  have hsum_split : q + 6 = a₁ + ∑ K ∈ A.erase H₁, Nat.card ↥K := by
    rw [hsum, ← Finset.add_sum_erase _ _ hH₁A]
  have hsum_ge : a₁ + 12 ≤ ∑ K ∈ A, Nat.card ↥K := by
    rw [← Finset.add_sum_erase _ _ hH₁A]
    have h12 : 12 ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := by
      calc 12 = ∑ _K ∈ A.erase H₁, 2 := by rw [Finset.sum_const, herase6]; decide
        _ ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦
            (card_bounds_of_mem_quotientCentSet
              ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))).1
    omega
  have hsum_ub : q + 6 ≤ a₁ + 6 * r₁ := by
    have hle : ∑ K ∈ A.erase H₁, Nat.card ↥K ≤ 6 * r₁ := by
      calc ∑ K ∈ A.erase H₁, Nat.card ↥K
          ≤ ∑ _K ∈ A.erase H₁, r₁ := Finset.sum_le_sum fun K hK ↦
              hle_r₁ K ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
                (Finset.ne_of_mem_erase hK)
        _ = 6 * r₁ := by rw [Finset.sum_const, herase6, smul_eq_mul]
    omega
  have har : q = 8 ∨ q = 12 ∨
      (a₁ = 3 ∧ r₁ = 3) ∨ (a₁ = 3 ∧ r₁ = 5) ∨
      (a₁ = 4 ∧ r₁ = 4) ∨ (a₁ = 4 ∧ r₁ = 5) ∨
      (a₁ = 5 ∧ r₁ = 3) ∨ (a₁ = 5 ∧ r₁ = 4) ∨ (a₁ = 5 ∧ r₁ = 5) ∨
      (a₁ = 6 ∧ r₁ = 3) ∨ (a₁ = 6 ∧ r₁ = 4) ∨ (a₁ = 6 ∧ r₁ = 5) ∨ (a₁ = 6 ∧ r₁ = 6) := by
    have hmul : a₁ * r₁ + 6 ≤ 7 * a₁ := hq ▸ hsum_le
    have hlow : a₁ + 12 ≤ a₁ * r₁ + 6 := by omega
    have hub : a₁ * r₁ + 6 ≤ a₁ + 6 * r₁ := by omega
    have h1 : a₁ = 2 ∨ a₁ = 3 ∨ a₁ = 4 ∨ a₁ = 5 ∨ a₁ = 6 := by omega
    rcases h1 with h | h | h | h | h <;> (rw [h] at hmul hlow hub hq ⊢; omega)
  have hkill6 : ∀ (m p : ℕ) [Fact p.Prime], 2 < m → m < 6 → p ∣ 6 → Nat.Coprime p m →
      (m = 4 ∧ p = 3 ∨ m = 5 ∧ p = 2) → a₁ = 6 → (∀ K ∈ A.erase H₁, Nat.card ↥K = m) → False :=
    fun m p _ hm2 hm6 hp6 hcop hmp ha6 hrest ↦ by
      have : H₁.Normal := normal_of_unique_natCard_quotientCentSet hH₁ fun K hK hc ↦
        by_contra fun hne ↦ by
          have hk := hrest K (Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr hK⟩)
          have h6 : Nat.card ↥H₁ = 6 := ha6
          have := hc.symm.trans hk
          omega
      have : IsMulCommutative H₁ := isMulCommutative_of_mem_quotientCentSet hCA hH₁
      obtain ⟨H₂, hH₂e⟩ := Finset.card_pos.mp (by rw [herase6]; decide : 0 < (A.erase H₁).card)
      obtain ⟨y, hyH₂, hy1, hcent⟩ := exists_ne_one_commute_of_card_six (N := H₁) (H := H₂) ha6
        (by rw [hrest H₂ hH₂e]; exact hm2)
      obtain ⟨⟨x, hxH₁⟩, hxp⟩ := exists_prime_orderOf_dvd_card' (G := H₁) p
        (by change p ∣ a₁; rwa [ha6])
      have hox : orderOf x = p := (Subgroup.orderOf_coe (⟨x, hxH₁⟩ : H₁)).trans hxp
      have hoy_dvd : orderOf y ∣ m := by
        rw [Subgroup.orderOf_coe (⟨y, hyH₂⟩ : H₂), ← hrest H₂ hH₂e]; exact orderOf_dvd_natCard _
      exact not_coprime_commute_of_mem_quotientCentSet hCA hH₁
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hH₂e))
        (Finset.ne_of_mem_erase hH₂e).symm hxH₁ hyH₂ hy1 (hcent x hxH₁)
        (by rw [hox]; exact Nat.Coprime.coprime_dvd_right hoy_dvd hcop)
        fun K hK hKne hdvd ↦ by
          have := orderOf_pos y; have : orderOf y ≠ 1 := fun h1 ↦ hy1 (orderOf_eq_one_iff.mp h1)
          have hKm := hrest K (Finset.mem_erase.mpr ⟨hKne, (Set.Finite.mem_toFinset _).mpr hK⟩)
          rcases hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h6 : 3 * 2 ≤ Nat.card ↥K := (Nat.mul_le_mul_left 3 (by omega)).trans
              (hox ▸ Nat.le_of_dvd (by omega : 0 < Nat.card ↥K) hdvd)
            omega
          · have hoy5 : orderOf y = 5 :=
              (Nat.prime_five.eq_one_or_self_of_dvd _ hoy_dvd).resolve_left (by omega)
            have := Nat.le_of_dvd (by omega : 0 < Nat.card ↥K) hdvd
            rw [hox, hoy5, hKm] at this; omega
  rcases har with hq8 | hq12 | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ |
    ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩
  · exact Or.inl (hcard_eq.trans hq8)
  · exact Or.inr (hcard_eq.trans hq12)
  · exfalso
    have hq9 : q = 9 := by rw [hq, hr, ha]
    have hall3 : ∀ K ∈ A, Nat.card ↥K = 3 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge : 2 ≤ Nat.card ↥K := hb.1
      have hle : Nat.card ↥K ≤ 3 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 9 := hq9 ▸ hb.2.2
      have hne2 : Nat.card ↥K ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; exact absurd hdvd (by decide)
      omega
    have h21 : ∑ K ∈ A, Nat.card ↥K = 21 := by
      rw [Finset.sum_congr rfl fun K hK ↦ hall3 K hK, Finset.sum_const, hA7]; decide
    omega
  · exfalso; exact hnc (isCyclic_of_natCard_eq_fifteen (by change q = 15; rw [hq, hr, ha]))
  · exfalso
    have hq16 : q = 16 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A, Nat.card ↥K = 4 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge : 2 ≤ Nat.card ↥K := hb.1; have hle : Nat.card ↥K ≤ 4 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 16 := hq16 ▸ hb.2.2
      have hne3 : Nat.card ↥K ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
      omega
    have hs := sum_two_values_card_filter hmem
    have hc4 : (A.filter fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 4).card = 4 := by
      rw [← hsum, hq16, hA7] at hs; omega
    have hfilt2 : A.filter (fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 2) =
        A.filter (fun K : Subgroup (H ⧸ Subgroup.center H) ↦ ¬ Nat.card ↥K = 4) := by
      ext K; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hKA, h2⟩ ↦ ⟨hKA, by omega⟩,
        fun ⟨hKA, hne4⟩ ↦ ⟨hKA, (hmem K hKA).resolve_left hne4⟩⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := A)
      (p := fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 4)
    have hc2 : (A.filter fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 2).card = 3 := by
      rw [hfilt2]; omega
    exact not_hasCentralizerCount_eight_card_sixteen hH hCA hq16 hc4 hc2
  · exfalso
    have hq20 : q = 20 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A, Nat.card ↥K = 4 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge : 2 ≤ Nat.card ↥K := hb.1; have hle : Nat.card ↥K ≤ 4 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 20 := hq20 ▸ hb.2.2
      have hne3 : Nat.card ↥K ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
      omega
    have hs := sum_two_values_card_filter hmem
    have hc6 :
        (A.filter fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 2 ^ 2).card = 6 := by
      simp only [show 2 ^ 2 = 4 by rfl]; rw [← hsum, hq20, hA7] at hs; omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hn2 := card_filter_sylow_quotientCentSet_eq (p := 2) (k := 2) (m := 5) hH
      (by change q = 2 ^ 2 * 5; rw [hq20]; norm_num) (by decide)
      (Finset.card_pos.mp (by rw [hc6]; decide))
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (H ⧸ Subgroup.center H)))
    have hP4 : Nat.card ↥(P : Subgroup (H ⧸ Subgroup.center H)) = 4 := by
      simpa using sylow_card_of_mul_not_dvd P (k := 2) (m := 5)
        (by change q = 2 ^ 2 * 5; rw [hq20]; norm_num) (by decide)
    have hPidx : (P : Subgroup (H ⧸ Subgroup.center H)).index = 5 := by
      have hm := (P : Subgroup (H ⧸ Subgroup.center H)).card_mul_index
      change Nat.card ↥(P : Subgroup (H ⧸ Subgroup.center H)) *
        (P : Subgroup (H ⧸ Subgroup.center H)).index = q at hm
      rw [hP4, hq20] at hm; omega
    have hdvd : 6 ∣ 5 := by rw [← hc6, hn2, ← hPidx]; exact P.card_dvd_index
    exact absurd hdvd (by decide)
  · exfalso; exact hnc (isCyclic_of_natCard_eq_fifteen (by change q = 15; rw [hq, hr, ha]))
  · exfalso
    have hq20 : q = 20 := by rw [hq, hr, ha]
    have heven : ∀ K ∈ A.erase H₁, 2 ∣ Nat.card ↥K := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK)
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge : 2 ≤ Nat.card ↥K := hb.1
      have hle : Nat.card ↥K ≤ 4 := hr ▸ hle_r₁ K hK_mem (Finset.ne_of_mem_erase hK)
      have hdvd : Nat.card ↥K ∣ 20 := hq20 ▸ hb.2.2
      have hne3 : Nat.card ↥K ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
      omega
    have h2dvd : 2 ∣ ∑ K ∈ A.erase H₁, Nat.card ↥K := Finset.dvd_sum heven
    rw [show ∑ K ∈ A.erase H₁, Nat.card ↥K = 21 by omega] at h2dvd
    exact absurd h2dvd (by decide)
  · exfalso
    have hq25 : q = 25 := by rw [hq, hr, ha]
    have hall5 : ∀ K ∈ A, Nat.card ↥K = 5 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge : 2 ≤ Nat.card ↥K := hb.1; have hle : Nat.card ↥K ≤ 5 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 25 := hq25 ▸ hb.2.2
      have h2 : Nat.card ↥K ≠ 2 := fun h ↦ by rw [h] at hdvd; exact absurd hdvd (by decide)
      have h3 : Nat.card ↥K ≠ 3 := fun h ↦ by rw [h] at hdvd; exact absurd hdvd (by decide)
      have h4 : Nat.card ↥K ≠ 4 := fun h ↦ by rw [h] at hdvd; exact absurd hdvd (by decide)
      omega
    have h35 : ∑ K ∈ A, Nat.card ↥K = 35 := by
      rw [Finset.sum_congr rfl fun K hK ↦ hall5 K hK, Finset.sum_const, hA7]; decide
    omega
  · exfalso
    have hq18 : q = 18 := by rw [hq, hr, ha]
    have hrest3 : ∀ K ∈ A.erase H₁, Nat.card ↥K = 3 :=
      forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase6]; omega)
    exact not_five_order_three_of_natCard_eighteen hCA hq18 (A.erase H₁)
      (fun K hK ↦ ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK), hrest3 K hK⟩)
      (by rw [herase6]; decide)
  · exfalso
    have hq24 : q = 24 := by rw [hq, hr, ha]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact hkill6 4 3 (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) ha
      (forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase6]; omega))
  · exfalso
    have hq30 : q = 30 := by rw [hq, hr, ha]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hkill6 5 2 (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) ha
      (forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase6]; omega))
  · exfalso
    have hq36 : q = 36 := by rw [hq, hr, ha]
    have hall6 : ∀ K ∈ quotientCentSet H, Nat.card ↥K = 6 := fun K hK ↦
      forall_eq_of_sum_eq_card_mul (M := 6)
        (fun M hM ↦ ha ▸ hle_a₁ M ((Set.Finite.mem_toFinset _).mp hM))
        (by rw [← hsum, hq36, hA7]) K ((Set.Finite.mem_toFinset _).mpr hK)
    obtain ⟨_, p, hp, hpow⟩ :=
      isMulCommutative_and_exists_prime_pow_eq_one_of_quotientCentSet_card_eq_sqrt
        hCA hH (by decide) (by change q = 6 * 6; rw [hq36]) hall6
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx2⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ Subgroup.center H) 2
      (by change 2 ∣ q; rw [hq36]; decide)
    obtain ⟨y, hy3⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ Subgroup.center H) 3
      (by change 3 ∣ q; rw [hq36]; decide)
    have hp2 : p = 2 :=
      ((hp.eq_one_or_self_of_dvd 2 (hx2 ▸ orderOf_dvd_of_pow_eq_one (hpow x))).resolve_left
        (by decide)).symm
    have hp3 : p = 3 :=
      ((hp.eq_one_or_self_of_dvd 3 (hy3 ▸ orderOf_dvd_of_pow_eq_one (hpow y))).resolve_left
        (by decide)).symm
    omega

end SmallCountEight

end Group
