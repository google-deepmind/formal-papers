module

public import PaperLib.GroupTheory.PGroup.MaximalClassDegree
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic

/-!
# Power Structure of Maximal-Class $p$-Groups (Blackburn; Leedham-Green--McKay 3.3.4--3.3.5)

This module develops Blackburn's power-commutator structure for finite $p$-groups of maximal
nilpotency class, proving Leedham-Green--McKay (2002), Theorem 3.3.5 and Corollary 3.3.4(i):

1. **Universal Hall--Petrescu leading-term identity** (`Group.exists_hallPetrescu_leading_term`):
   for every prime $p$, there exists $C \in \mathbb{Z}$ with $p \nmid C$ such that in any group
   $H$ with a normal filtration $W_1 \ge \dots \ge W_{p+1} = \bot$ satisfying
   $[W_m, H] \le W_{m+1}$, $[W_a, W_b] \le W_{a+b+1}$, $x \in W_1$, and $y^p = 1$ for $y \in W_2$,
   $$s^p x^p = (s x)^p \, \mathrm{blackburnSeq}(s, x, p - 1)^C.$$
2. **Regular generators and $p$-th power bounds**: for odd prime $p$ and maximal-class $p$-group
   $G$ of order $p^n$ ($n \ge 4$), any $s \notin G_1 \cup P_{n-3}(G)$ maps
   $G_j \setminus G_{j+1}$ into $G_{j+1} \setminus G_{j+2}$ under $[\,\cdot\,, s]$ for
   $1 \le j \le n - 2$ and satisfies $s^p \in Z(G)$; every $x \in G_i$ with
   $\max(2, n - p + 1) \le i$ satisfies $x^p = 1$; and $x \in G_j$ ($j \ge 2$) implies
   $x^p \in G_{j + p - 1}$.
3. **Leedham-Green--McKay, Theorem 3.3.5**
   (`IsMaximalClassPGroup.degreeOfCommutativity_pos_of_gt_add_one`): every maximal-class $p$-group
   of order $p^n$ with $p + 1 < n$ has positive degree of commutativity (equivalently, is
   non-exceptional), sharp at $p = 5$, $n = 6 = p + 1$.
4. **Leedham-Green--McKay, Corollary 3.3.4(i)**
   (`IsMaximalClassPGroup.ohm_one_firstTwoStepCentralizer`): for every prime $p$ and maximal-class
   $p$-group of order $p^n$ with $p + 1 < n$, $\Omega_1(G_1) = G_{n - p + 1} = \gamma_{n - p}(G)$.
5. **Concrete witnesses**: $\Omega_1(G_1) = Z(G)$ on $D_{2^m}$ ($m \ge 3$) and $D_8$.

All results are proved under standard Lean axioms.

## References

* Jingjing Duan, Lijian An, *On quadratic conjecture*, arXiv:2309.10474 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped commutatorElement

/-! ### Private General Helpers -/

private lemma pow_eq_one_of_natCard_eq {G : Type*} [Group G] {k : ℕ}
    (hk : Nat.card G = k) (x : G) : x ^ k = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (hk ▸ orderOf_dvd_natCard x)

private lemma exists_mem_notMem_succ {G : Type*} [Group G] {F : ℕ → Subgroup G}
    {a b : ℕ} (hab : a ≤ b) {x : G} (ha : x ∈ F a) (hb : x ∉ F b) :
    ∃ j : ℕ, a ≤ j ∧ j < b ∧ x ∈ F j ∧ x ∉ F (j + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha hb
  | succ m hm ih =>
    by_cases hxm : x ∈ F m
    · exact ⟨m, hm, Nat.lt_succ_self m, hxm, hb⟩
    · obtain ⟨j, haj, hjm, hj1, hj2⟩ := ih hxm
      exact ⟨j, haj, Nat.lt_succ_of_lt hjm, hj1, hj2⟩

private lemma mem_of_pow_prime_mem_of_zpow_mem {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {N : Subgroup G} {y : G} {C : ℤ} (hndvd : ¬ (p : ℤ) ∣ C) (hp_mem : y ^ p ∈ N)
    (hC_mem : y ^ C ∈ N) : y ∈ N := by
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
  have hy : y = (y ^ p) ^ a * (y ^ C) ^ b := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (p : ℤ), mul_comm C, hab,
      zpow_one]
  exact hy ▸ mul_mem (zpow_mem hp_mem a) (zpow_mem hC_mem b)

private lemma exists_zpow_inv_mem_of_mem_sup {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {e x : G} (hx : x ∈ N ⊔ Subgroup.zpowers e) : ∃ k : ℤ, x * (e ^ k)⁻¹ ∈ N := by
  let π := QuotientGroup.mk' N
  have hmap : π x ∈ Subgroup.zpowers (π e) :=
    (sup_le (fun u hu ↦ by
        have h1 : π u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
        rw [Subgroup.mem_comap, h1]; exact one_mem _)
      (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _)) :
      N ⊔ Subgroup.zpowers e ≤ (Subgroup.zpowers (π e)).comap π) hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmap
  refine ⟨k, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change π (x * (e ^ k)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hk, mul_inv_cancel]

private lemma eq_sup_zpowers_of_prime_card {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {K H : Subgroup G} (hKH : K ≤ H) {x : G} (hx : x ∈ H) (hx_not : x ∉ K)
    (hcard : Nat.card H = p * Nat.card K) : H = K ⊔ Subgroup.zpowers x := by
  have hle : K ⊔ Subgroup.zpowers x ≤ H := sup_le hKH (Subgroup.zpowers_le.mpr hx)
  have hK_lt : Nat.card K < Nat.card ↥(K ⊔ Subgroup.zpowers x) :=
    lt_of_le_of_ne (Subgroup.card_le_of_le le_sup_left) fun heq ↦ hx_not
      ((Subgroup.eq_of_le_of_card_ge le_sup_left heq.ge) ▸
        Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le (le_sup_left : K ≤ K ⊔ Subgroup.zpowers x)
  have hm_dvd : m ∣ p := (mul_dvd_mul_iff_left Nat.card_pos.ne').mp <| by
    have h := Subgroup.card_dvd_of_le hle; rw [hm, hcard] at h; simpa [mul_comm] using h
  rcases hp.eq_one_or_self_of_dvd m hm_dvd with rfl | rfl
  · rw [mul_one] at hm; exact absurd hm.symm hK_lt.ne
  · exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, hm, mul_comm])).symm

private lemma commutator_le_of_quotient_comm {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hQ : IsMulCommutative (G ⧸ N)) : commutator G ≤ N := by
  change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ N; rw [Subgroup.commutator_le]; intro a _ b _
  refine (QuotientGroup.eq_one_iff ⁅a, b⁆).mp ?_; change QuotientGroup.mk' N ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact hQ.is_comm.comm _ _

private lemma isMulCommutative_of_closure_pair_commute {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hab : Commute a b) :
    IsMulCommutative G := by
  have hcent : ∀ u v : G, Subgroup.closure ({u, v} : Set G) = ⊤ → Commute u v →
      u ∈ Subgroup.center G := fun u v hguv huv ↦ by
    have hle : Subgroup.closure ({u, v} : Set G) ≤ Subgroup.centralizer ({u} : Set G) := by
      rw [Subgroup.closure_le]; rintro x (rfl | rfl) <;> simp [Subgroup.mem_centralizer_iff, huv.eq]
    exact Subgroup.mem_center_iff.mpr fun g ↦ (hle (hguv.symm ▸ Subgroup.mem_top g) u rfl).symm
  have htop : Subgroup.center G = ⊤ := eq_top_iff.mpr <| by
    rw [← hgen, Subgroup.closure_le]; rintro x (hx | hx)
    · exact hx ▸ hcent a b hgen hab
    · exact hx ▸ hcent b a (by simpa [Set.pair_comm] using hgen) hab.symm
  exact ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top y) x⟩⟩

private lemma mem_twoStepCentralizer_of_commutator_mem_sup {G : Type*} [Group G] {k : ℕ}
    {x s : G}
    (hsup : (⊤ : Subgroup G).lowerCentralSeries k =
      (⊤ : Subgroup G).lowerCentralSeries (k + 1) ⊔ Subgroup.zpowers x)
    (hxs : ⁅x, s⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) :
    s ∈ Group.twoStepCentralizer G k := by
  rw [Group.mem_twoStepCentralizer_iff]
  let L2 := (⊤ : Subgroup G).lowerCentralSeries (k + 2); let φ := QuotientGroup.mk' L2
  have hiff : ∀ u : G, φ u ∈ Subgroup.centralizer ({φ s} : Set (G ⧸ L2)) ↔ ⁅u, s⁆ ∈ L2 := fun u ↦ by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    rw [← QuotientGroup.eq_one_iff ⁅u, s⁆]; change _ ↔ φ ⁅u, s⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact ⟨Eq.symm, Eq.symm⟩
  exact fun y hy ↦ (hiff y).mp ((hsup ▸ sup_le
    (fun z hz ↦ (hiff z).mpr (by
      change ⁅z, s⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top s)))
    (Subgroup.zpowers_le.mpr ((hiff x).mpr hxs)) :
    (⊤ : Subgroup G).lowerCentralSeries k ≤
      (Subgroup.centralizer ({φ s} : Set (G ⧸ L2))).comap φ) hy)

private lemma pow_prime_mul_of_lowerCentralSeries_exp {G : Type*} [Group G] {p : ℕ}
    [Fact p.Prime] {H : Subgroup G}
    (hcomm : ∀ k, 2 ≤ k → k ≤ p - 1 → ∀ z ∈ H.lowerCentralSeries (k - 1), z ^ p = 1)
    (hbot : H.lowerCentralSeries (p - 1) = ⊥) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (a * b) ^ p = a ^ p * b ^ p := by
  have hp : p.Prime := Fact.out; obtain ⟨c, hc, hhp⟩ := Group.exists_hallPetrescu a b p
  have hcl : Subgroup.closure ({a, b} : Set G) ≤ H := by
    rw [Subgroup.closure_le]; rintro z (rfl | rfl) <;> assumption
  have hprod : ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod = 1 := by
    refine List.prod_eq_one fun g hg ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range'] at hk
    have hck : c k ∈ H.lowerCentralSeries (k - 1) :=
      Subgroup.lowerCentralSeries_mono (k - 1) hcl (hc k (by omega) (by have := hp.two_le; omega))
    rcases eq_or_lt_of_le (by have := hp.two_le; omega : k ≤ p) with hkp | hk_lt
    · rw [hkp, hbot, Subgroup.mem_bot] at hck; rw [hkp, hck, one_pow]
    · obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega : k ≠ 0) hk_lt
      rw [hm, pow_mul, hcomm k (by omega) (by omega) (c k) hck, one_pow]
  rw [hprod, mul_one] at hhp; exact hhp.symm

private lemma map_lowerCentralSeries_top_of_surj {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    ∀ k : ℕ, ((⊤ : Subgroup G).lowerCentralSeries k).map f = (⊤ : Subgroup H).lowerCentralSeries k
  | 0 => by simp [Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]
  | k + 1 => by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator,
      map_lowerCentralSeries_top_of_surj f hf k, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]

private lemma commutatorElement_mul_right_of_mem_center {G : Type*} [Group G] {a b c : G}
    (hc : c ∈ Subgroup.center G) : ⁅a, b * c⁆ = ⁅a, b⁆ := by
  have h := Subgroup.mem_center_iff.mp hc a⁻¹
  simp only [commutatorElement_def, mul_inv_rev]
  calc a * (b * c) * a⁻¹ * (c⁻¹ * b⁻¹) = a * b * (c * a⁻¹) * c⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * c) * c⁻¹ * b⁻¹ := by rw [← h]
    _ = a * b * a⁻¹ * b⁻¹ := by group

private lemma commutatorElement_zpow_right_of_mem_center {G : Type*} [Group G] {a g : G}
    (hz : ⁅a, g⁆ ∈ Subgroup.center G) (k : ℤ) : ⁅a, g ^ k⁆ = ⁅a, g⁆ ^ k := by
  have hstep : ∀ x : G, ⁅a, x * g⁆ = ⁅a, x⁆ * ⁅a, g⁆ := fun x ↦ by
    calc ⁅a, x * g⁆ = ⁅a, x⁆ * (x * ⁅a, g⁆ * x⁻¹) := by simp only [commutatorElement_def]; group
      _ = ⁅a, x⁆ * ⁅a, g⁆ := by rw [Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right]
  have hinv : ∀ x : G, ⁅a, x * g⁻¹⁆ = ⁅a, x⁆ * ⁅a, g⁆⁻¹ := fun x ↦
    eq_mul_inv_of_mul_eq (by simpa [mul_assoc] using (hstep (x * g⁻¹)).symm)
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [zpow_add_one, hstep, ih, zpow_add_one]
  | pred _ ih => rw [zpow_sub_one, hinv, ih, zpow_sub_one]

/-! ### Private Free-Group Filtration for the Universal Hall--Petrescu Leading Term -/

private def freeFiltration : ℕ → Subgroup (FreeGroup Bool)
  | 0 => ⊤
  | 1 => Subgroup.normalClosure ({FreeGroup.of true} : Set (FreeGroup Bool))
  | m + 2 =>
      ⁅freeFiltration (m + 1), (⊤ : Subgroup (FreeGroup Bool))⁆ ⊔
        ⨆ (a : Fin m), ⁅freeFiltration (a.val + 1), freeFiltration (m - a.val)⁆

private lemma freeFiltration_normal : ∀ m : ℕ, (freeFiltration m).Normal
  | 0 => by rw [freeFiltration]; infer_instance
  | 1 => by rw [freeFiltration]; infer_instance
  | m + 2 => by
    rw [freeFiltration]; have _ := freeFiltration_normal (m + 1)
    have _ : (⨆ (a : Fin m), ⁅freeFiltration (a.val + 1), freeFiltration (m - a.val)⁆).Normal :=
      ⟨fun _ hn g ↦ (iSup_le fun a x hx ↦ Subgroup.mem_iSup_of_mem a <| by
        have _ := freeFiltration_normal (a.val + 1); have _ := freeFiltration_normal (m - a.val)
        exact (inferInstance :
          ⁅freeFiltration (a.val + 1), freeFiltration (m - a.val)⁆.Normal).conj_mem x hx g :
        (⨆ a : Fin m, ⁅freeFiltration (a.val + 1), freeFiltration (m - a.val)⁆) ≤
          (⨆ a : Fin m, ⁅freeFiltration (a.val + 1), freeFiltration (m - a.val)⁆).comap
            (MulAut.conj g).toMonoidHom) hn⟩
    infer_instance

private lemma commutator_freeFiltration_top_le {m : ℕ} (hm : 1 ≤ m) :
    ⁅freeFiltration m, (⊤ : Subgroup (FreeGroup Bool))⁆ ≤ freeFiltration (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rw [freeFiltration]; exact le_sup_left

private lemma commutator_freeFiltration_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⁅freeFiltration a, freeFiltration b⁆ ≤ freeFiltration (a + b + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, a + b = k + 1 := ⟨a + b - 1, by omega⟩
  rw [show a + b + 1 = k + 2 by omega, freeFiltration]
  exact le_trans (le_iSup_of_le (⟨a - 1, by omega⟩ : Fin k)
    (by rw [show a - 1 + 1 = a by omega, show k - (a - 1) = b by omega])) le_sup_right

private lemma freeFiltration_antitone : Antitone freeFiltration := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => rw [freeFiltration]; exact le_top
    | k + 1 =>
      have hk := freeFiltration_normal (k + 1)
      rw [show k + 1 + 1 = k + 2 by rfl, freeFiltration]
      refine sup_le (Subgroup.commutator_le.mpr fun a ha g _ ↦ by
        rw [commutatorElement_def]; simpa [mul_assoc] using mul_mem ha (hk.conj_mem a⁻¹
          (inv_mem ha) g)) (iSup_le fun a ↦ ?_)
      match k with
      | 0 => exact Fin.elim0 a
      | r + 1 =>
        by_cases ha0 : a.val = 0
        · rw [show r + 1 - a.val = r + 1 by omega, Subgroup.commutator_comm]
          exact (Subgroup.commutator_mono le_rfl le_top).trans
            (commutator_freeFiltration_top_le (by omega))
        · have hstep := commutator_freeFiltration_le (a := a.val) (b := r + 1 - a.val)
            (by omega) (by omega)
          rw [show a.val + (r + 1 - a.val) + 1 = r + 2 by omega] at hstep
          exact (Subgroup.commutator_mono (ih a.val (by omega)) le_rfl).trans hstep

private lemma blackburnSeq_free_mem :
    ∀ m : ℕ, Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) m ∈ freeFiltration (m + 1)
  | 0 => by rw [Group.blackburnSeq_zero, freeFiltration]; exact Subgroup.subset_normalClosure rfl
  | m + 1 => by
    rw [Group.blackburnSeq_succ]
    exact commutator_freeFiltration_top_le (by omega)
      (Subgroup.commutator_mem_commutator (blackburnSeq_free_mem m) (Subgroup.mem_top _))

private lemma iteratedCommutator_map_cons_cons (a b : Bool) (cs : List Bool) :
    Group.iteratedCommutator ((a :: b :: cs).map FreeGroup.of) =
      ⁅FreeGroup.of a, Group.iteratedCommutator ((b :: cs).map FreeGroup.of)⁆ := by
  rw [List.map_cons, List.map_cons, Group.iteratedCommutator_cons_cons, ← List.map_cons]

private lemma iteratedCommutator_map_of_count_zero :
    ∀ (bs : List Bool), bs.count true = 0 → 2 ≤ bs.length →
      Group.iteratedCommutator (bs.map FreeGroup.of) = 1
  | [], _, h | [_], _, h => by simp at h
  | [a, b], hc, _ => by cases a <;> cases b <;> simp at hc ⊢
  | a :: b :: c :: cs, hc, _ => by
    have ht : (b :: c :: cs).count true = 0 := by cases a <;> simp at hc ⊢; omega
    rw [iteratedCommutator_map_cons_cons,
      iteratedCommutator_map_of_count_zero (b :: c :: cs) ht (by simp),
      commutatorElement_one_right]

private lemma iteratedCommutator_map_mem_freeFiltration :
    ∀ (bs : List Bool), 1 ≤ bs.count true →
      Group.iteratedCommutator (bs.map FreeGroup.of) ∈
        freeFiltration (bs.length + bs.count true - 1)
  | [], hc => by simp at hc
  | [b], hc => by
    cases b <;> simp at hc ⊢
    simpa [freeFiltration] using
      Subgroup.subset_normalClosure (Set.mem_singleton (FreeGroup.of true))
  | false :: b :: cs, hc => by
    have hct : (b :: cs).count true = (false :: b :: cs).count true := by simp
    have hlen1 : 1 ≤ (b :: cs).length := by simp
    rw [iteratedCommutator_map_cons_cons,
      show (false :: b :: cs).length + (false :: b :: cs).count true - 1 =
        (b :: cs).length + (b :: cs).count true - 1 + 1 by simp only [List.length_cons, hct]; omega]
    refine commutator_freeFiltration_top_le (by omega) ?_; rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (iteratedCommutator_map_mem_freeFiltration (b :: cs) (by omega))
  | true :: b :: cs, hc => by
    have hY : FreeGroup.of true ∈ freeFiltration 1 := by
      rw [freeFiltration]; exact Subgroup.subset_normalClosure rfl
    by_cases hct : (b :: cs).count true = 0
    · cases cs with
      | nil =>
        have hb : b = false := by cases b <;> simp at hct ⊢
        subst hb; simpa using commutator_freeFiltration_top_le (m := 1) le_rfl
          (Subgroup.commutator_mem_commutator hY (Subgroup.mem_top (FreeGroup.of false)))
      | cons c ds =>
        rw [iteratedCommutator_map_cons_cons,
          iteratedCommutator_map_of_count_zero (b :: c :: ds) hct (by simp),
          commutatorElement_one_right]; exact one_mem _
    · have hlen1 : 1 ≤ (b :: cs).length := by simp
      rw [iteratedCommutator_map_cons_cons,
        show (true :: b :: cs).length + (true :: b :: cs).count true - 1 =
          1 + ((b :: cs).length + (b :: cs).count true - 1) + 1 by
          simp only [List.length_cons, List.count_cons_self]; omega]
      exact commutator_freeFiltration_le (a := 1) le_rfl (by omega)
        (Subgroup.commutator_mem_commutator hY
          (iteratedCommutator_map_mem_freeFiltration (b :: cs) (by omega)))

private lemma comm_right_hom_mod_freeFiltration (m : ℕ) :
    have := freeFiltration_normal (m + 3)
    ∃ f : ↥(freeFiltration (m + 1)) →* (FreeGroup Bool ⧸ freeFiltration (m + 3)),
      ∀ a : ↥(freeFiltration (m + 1)), f a = QuotientGroup.mk' (freeFiltration (m + 3))
        ⁅(a : FreeGroup Bool), FreeGroup.of false⁆ := by
  have := freeFiltration_normal (m + 3); let π := QuotientGroup.mk' (freeFiltration (m + 3))
  have hcomm : ∀ {a b}, a ∈ freeFiltration (m + 1) → b ∈ freeFiltration (m + 2) →
      Commute (π a) (π b) := fun {a b} ha hb ↦ by
    have h1 : π ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr <|
      freeFiltration_antitone (by omega : m + 3 ≤ (m + 1) + (m + 2) + 1)
        (commutator_freeFiltration_le (by omega) (by omega)
          (Subgroup.commutator_mem_commutator ha hb))
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
  refine ⟨{
    toFun := fun a ↦ π ⁅(a : FreeGroup Bool), FreeGroup.of false⁆
    map_one' := by simp
    map_mul' := fun a b ↦ by
      have haX := commutator_freeFiltration_top_le (by omega)
        (Subgroup.commutator_mem_commutator a.property (Subgroup.mem_top (FreeGroup.of false)))
      have hbX := commutator_freeFiltration_top_le (by omega)
        (Subgroup.commutator_mem_commutator b.property (Subgroup.mem_top (FreeGroup.of false)))
      change π ⁅(a : FreeGroup Bool) * b, FreeGroup.of false⁆ = _
      rw [show ⁅(a : FreeGroup Bool) * b, FreeGroup.of false⁆ =
          ((a : FreeGroup Bool) * ⁅(b : FreeGroup Bool), FreeGroup.of false⁆ *
            (a : FreeGroup Bool)⁻¹) * ⁅(a : FreeGroup Bool), FreeGroup.of false⁆ by
            simp only [commutatorElement_def]; group,
        map_mul, map_mul, map_mul, map_inv, (hcomm a.property hbX).eq, mul_inv_cancel_right,
        (hcomm (freeFiltration_antitone (Nat.le_succ _) hbX) haX).eq]
  }, fun _ ↦ rfl⟩

private lemma iteratedCommutator_map_count_one_mod :
    ∀ (bs : List Bool), bs.count true = 1 → 1 ≤ bs.length →
      ∃ ε : ℤ, Group.iteratedCommutator (bs.map FreeGroup.of) *
        (Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) (bs.length - 1)) ^ (-ε) ∈
        freeFiltration (bs.length + 1)
  | [], hc, _ => by simp at hc
  | [b], hc, _ => by
    have hb : b = true := by cases b <;> simp at hc ⊢
    subst hb; exact ⟨1, by simp [Group.iteratedCommutator_singleton, Group.blackburnSeq_zero]⟩
  | [true, b], hc, _ => by
    have hb : b = false := by cases b <;> simp at hc ⊢
    subst hb; refine ⟨1, ?_⟩
    rw [List.map_cons, List.map_singleton, Group.iteratedCommutator_pair,
      show ([true, false] : List Bool).length - 1 = 1 by rfl, Group.blackburnSeq_succ,
      Group.blackburnSeq_zero, zpow_neg_one, mul_inv_cancel]; exact one_mem _
  | true :: b :: c :: ds, hc, _ => by
    have hct : (b :: c :: ds).count true = 0 := by simp only [List.count_cons_self] at hc; omega
    refine ⟨0, ?_⟩
    rw [iteratedCommutator_map_cons_cons,
      iteratedCommutator_map_of_count_zero (b :: c :: ds) hct (by simp),
      commutatorElement_one_right, neg_zero, zpow_zero, mul_one]; exact one_mem _
  | false :: b :: cs, hc, _ => by
    have hct : (b :: cs).count true = 1 := by
      simpa [List.count_cons_of_ne (by decide : false ≠ true)] using hc
    obtain ⟨ε, hε⟩ := iteratedCommutator_map_count_one_mod (b :: cs) hct (by simp)
    set m := (b :: cs).length - 1; have hlen : (b :: cs).length = m + 1 := by simp [m]
    set z := Group.iteratedCommutator ((b :: cs).map FreeGroup.of)
    set em := Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) m
    have hz : z ∈ freeFiltration (m + 1) := by
      have h := iteratedCommutator_map_mem_freeFiltration (b :: cs) (by omega)
      rwa [hlen, hct, show m + 1 + 1 - 1 = m + 1 by omega] at h
    have hu : z * em ^ (-ε) ∈ freeFiltration (m + 2) := by
      rwa [show (b :: cs).length + 1 = m + 2 by omega] at hε
    have := freeFiltration_normal (m + 3); obtain ⟨f, hf⟩ := comm_right_hom_mod_freeFiltration m
    let π := QuotientGroup.mk' (freeFiltration (m + 3))
    let z' : ↥(freeFiltration (m + 1)) := ⟨z, hz⟩
    let em' : ↥(freeFiltration (m + 1)) := ⟨em, blackburnSeq_free_mem m⟩
    let u' : ↥(freeFiltration (m + 1)) :=
      ⟨z * em ^ (-ε), freeFiltration_antitone (Nat.le_succ _) hu⟩
    have hzu : z' = u' * em' ^ ε := Subtype.ext (by
      change z = (z * em ^ (-ε)) * em ^ ε
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one])
    have hfu : f u' = 1 := hf u' ▸ (QuotientGroup.eq_one_iff _).mpr
      (commutator_freeFiltration_top_le (by omega)
        (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top _)))
    have hfz : π ⁅z, FreeGroup.of false⁆ =
        (π (Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) (m + 1))) ^ ε := by
      have h1 : f z' = (f em') ^ ε := by rw [hzu, map_mul, hfu, one_mul, map_zpow]
      rw [hf z', hf em'] at h1
      change π ⁅z, FreeGroup.of false⁆ = (π ⁅em, FreeGroup.of false⁆) ^ ε at h1
      rwa [Group.blackburnSeq_succ]
    refine ⟨-ε, ?_⟩
    rw [show (false :: b :: cs).length - 1 = m + 1 by simp [m],
      show (false :: b :: cs).length + 1 = m + 3 by simp [m], neg_neg,
      iteratedCommutator_map_cons_cons]
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change π (⁅FreeGroup.of false, z⁆ *
      Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) (m + 1) ^ ε) = 1
    rw [map_mul, map_zpow, ← commutatorElement_inv z (FreeGroup.of false), map_inv, hfz,
      inv_mul_cancel]

private lemma exists_list_bool_map_eq (l : List (FreeGroup Bool))
    (hl : ∀ g ∈ l, g ∈ ({FreeGroup.of false, FreeGroup.of true} : Set (FreeGroup Bool))) :
    ∃ bs : List Bool, bs.length = l.length ∧ l = bs.map FreeGroup.of := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨bs, hlen, heq⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem g hx)
    rcases hl g List.mem_cons_self with rfl | rfl
    · exact ⟨false :: bs, by simp [hlen], by simp [heq]⟩
    · exact ⟨true :: bs, by simp [hlen], by simp [heq]⟩

private lemma closure_pair_freeGroup_bool_eq_top :
    Subgroup.closure ({FreeGroup.of false, FreeGroup.of true} : Set (FreeGroup Bool)) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro g
  induction g using FreeGroup.induction_on with
  | one => exact one_mem _
  | of b => cases b <;> exact Subgroup.subset_closure (by simp)
  | inv_of b _ => cases b <;> exact inv_mem (Subgroup.subset_closure (by simp))
  | mul _ _ hx hy => exact mul_mem hx hy

private lemma lowerCentralSeries_free_le_freeFiltration_two {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries (k - 1) ≤ freeFiltration 2 := by
  rw [Subgroup.lowerCentralSeries_eq_normalClosure_iteratedCommutator
    closure_pair_freeGroup_bool_eq_top]
  have := freeFiltration_normal 2
  refine Subgroup.normalClosure_le_normal ?_; rintro _ ⟨l, hlen, hl, rfl⟩
  obtain ⟨bs, hblen, rfl⟩ := exists_list_bool_map_eq l hl
  by_cases hct : bs.count true = 0
  · rw [iteratedCommutator_map_of_count_zero bs hct (by omega)]; exact one_mem _
  · exact freeFiltration_antitone (by omega)
      (iteratedCommutator_map_mem_freeFiltration bs (by omega))

private lemma lowerCentralSeries_free_le_zpowers_sup {p : ℕ} (hp : 2 ≤ p) :
    (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries (p - 1) ≤
      freeFiltration (p + 1) ⊔
        Subgroup.zpowers (Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) (p - 1)) := by
  set e := Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) (p - 1)
  set N : Subgroup (FreeGroup Bool) := freeFiltration (p + 1) ⊔ Subgroup.zpowers e
  have he_mem : e ∈ freeFiltration p := by
    simpa [show p - 1 + 1 = p by omega] using blackburnSeq_free_mem (p - 1)
  have hU_norm := freeFiltration_normal (p + 1)
  have hN_norm : N.Normal := ⟨fun _ hn g ↦ (sup_le
    (fun u hu ↦ Subgroup.mem_sup_left (hU_norm.conj_mem u hu g))
    (Subgroup.zpowers_le.mpr <| by
      change g * e * g⁻¹ ∈ N
      have hcomm : ⁅g, e⁆ ∈ freeFiltration (p + 1) := commutator_freeFiltration_top_le (by omega)
        (by rw [Subgroup.commutator_comm]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) he_mem)
      rw [show g * e * g⁻¹ = ⁅g, e⁆ * e by simp only [commutatorElement_def]; group]
      exact mul_mem (Subgroup.mem_sup_left hcomm)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers e))) :
    N ≤ N.comap (MulAut.conj g).toMonoidHom) hn⟩
  rw [Subgroup.lowerCentralSeries_eq_normalClosure_iteratedCommutator
    closure_pair_freeGroup_bool_eq_top]
  refine Subgroup.normalClosure_le_normal ?_; rintro _ ⟨l, hlen, hl, rfl⟩
  obtain ⟨bs, hblen, rfl⟩ := exists_list_bool_map_eq l hl
  have hlen_p : bs.length = p := by omega
  by_cases hct0 : bs.count true = 0
  · rw [iteratedCommutator_map_of_count_zero bs hct0 (by omega)]; exact one_mem _
  · by_cases hct1 : bs.count true = 1
    · obtain ⟨ε, hε⟩ := iteratedCommutator_map_count_one_mod bs hct1 (by omega)
      rw [hlen_p] at hε
      rw [show Group.iteratedCommutator (bs.map FreeGroup.of) =
          (Group.iteratedCommutator (bs.map FreeGroup.of) * e ^ (-ε)) * e ^ ε by
        rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]]
      exact mul_mem (Subgroup.mem_sup_left hε)
        (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers e ε))
    · exact Subgroup.mem_sup_left (freeFiltration_antitone (by omega)
        (iteratedCommutator_map_mem_freeFiltration bs (by omega)))

/-! ### Private Concrete Unipotent Shift Witness for `¬ (p : ℤ) ∣ C` -/

private def shiftLinearMap (p : ℕ) : Module.End (ZMod p) (Fin p → ZMod p) where
  toFun v j := if h : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩
  map_add' _ _ := by funext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by funext j; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma shiftLinearMap_pow_zero_of_lt (p : ℕ) :
    ∀ (k : ℕ) (v : Fin p → ZMod p) (j : Fin p), j.val < k → ((shiftLinearMap p ^ k) v) j = 0
  | 0, _, _, h => by omega
  | k + 1, v, j, hj => by
    rw [pow_succ', mul_apply_eq_comp]
    change (if h : j.val = 0 then 0 else ((shiftLinearMap p ^ k) v) ⟨j.val - 1, by omega⟩) = 0
    split_ifs with h0
    · rfl
    · exact shiftLinearMap_pow_zero_of_lt p k v ⟨j.val - 1, by omega⟩ (by dsimp; omega)

private lemma one_add_shiftLinearMap_pow_prime (p : ℕ) [Fact p.Prime] :
    (1 + shiftLinearMap p) ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have hNp : shiftLinearMap p ^ p = 0 := LinearMap.ext fun v ↦ funext fun j ↦
    shiftLinearMap_pow_zero_of_lt p p v j j.isLt
  have hp0 : (p : Module.End (ZMod p) (Fin p → ZMod p)) = 0 := LinearMap.ext fun v ↦ funext fun j ↦
    by change ((p : ℕ) • v) j = 0; simp [Pi.smul_apply, nsmul_eq_mul]
  rw [add_comm, (Commute.one_right (shiftLinearMap p)).add_pow, Finset.sum_range_succ,
    Nat.choose_self, one_pow, mul_one, Nat.cast_one, mul_one, hNp, add_zero,
    ← Nat.sub_add_cancel hp.one_le, Finset.sum_range_succ', Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega : k + 1 ≠ 0) (by have := hp.two_le; omega)
      rw [Nat.sub_add_cancel hp.one_le, hm, Nat.cast_mul, hp0, zero_mul, mul_zero]]; simp

private def unipotentShiftAut (p : ℕ) [Fact p.Prime] :
    MulAut (Multiplicative (Fin p → ZMod p)) where
  toFun v := Multiplicative.ofAdd ((1 + shiftLinearMap p) (Multiplicative.toAdd v))
  invFun v := Multiplicative.ofAdd (((1 + shiftLinearMap p) ^ (p - 1)) (Multiplicative.toAdd v))
  left_inv v := by
    have hp : p.Prime := Fact.out
    change Multiplicative.ofAdd ((((1 + shiftLinearMap p) ^ (p - 1)) *
      (1 + shiftLinearMap p)) (Multiplicative.toAdd v)) = v
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, one_add_shiftLinearMap_pow_prime]; simp
  right_inv v := by
    have hp : p.Prime := Fact.out
    change Multiplicative.ofAdd (((1 + shiftLinearMap p) *
      ((1 + shiftLinearMap p) ^ (p - 1))) (Multiplicative.toAdd v)) = v
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, one_add_shiftLinearMap_pow_prime]; simp
  map_mul' _ _ := by simp only [← ofAdd_add, toAdd_mul, LinearMap.map_add]

private lemma unipotentShiftAut_pow_apply (p : ℕ) [Fact p.Prime] :
    ∀ (k : ℕ) (v : Fin p → ZMod p),
      (unipotentShiftAut p ^ k) (Multiplicative.ofAdd v) =
        Multiplicative.ofAdd (((1 + shiftLinearMap p) ^ k) v)
  | 0, _ => by simp
  | k + 1, v => by
    rw [pow_succ', MulAut.mul_apply, unipotentShiftAut_pow_apply p k v, pow_succ',
      mul_apply_eq_comp]; rfl

private lemma unipotentShiftAut_zpow_eq_pow (p : ℕ) [Fact p.Prime] (k : ℤ) :
    ∃ r : ℕ, unipotentShiftAut p ^ k = unipotentShiftAut p ^ r := by
  have hp : p.Prime := Fact.out
  have hpp : unipotentShiftAut p ^ p = 1 := MulEquiv.ext fun v ↦ by
    have hv : v = Multiplicative.ofAdd (Multiplicative.toAdd v) := rfl
    rw [hv, unipotentShiftAut_pow_apply, one_add_shiftLinearMap_pow_prime]; rfl
  refine ⟨(k % (p : ℤ)).toNat, ?_⟩
  have hmod : k = (p : ℤ) * (k / (p : ℤ)) + ((k % (p : ℤ)).toNat : ℤ) := by
    have := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have := Int.mul_ediv_add_emod k (p : ℤ); omega
  conv_lhs => rw [hmod, zpow_add, zpow_mul, zpow_natCast, hpp, one_zpow, one_mul, zpow_natCast]

private def unipotentShiftAction (p : ℕ) [Fact p.Prime] :
    Multiplicative ℤ →* MulAut (Multiplicative (Fin p → ZMod p)) where
  toFun k := unipotentShiftAut p ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add]

private abbrev UnipotentShiftWitness (p : ℕ) [Fact p.Prime] : Type :=
  Multiplicative (Fin p → ZMod p) ⋊[unipotentShiftAction p] Multiplicative ℤ

private lemma unipotentShift_conj_inl (p : ℕ) [Fact p.Prime]
    (h : UnipotentShiftWitness p) (v : Multiplicative (Fin p → ZMod p)) :
    h * SemidirectProduct.inl v * h⁻¹ =
      SemidirectProduct.inl (unipotentShiftAction p h.right v) :=
  SemidirectProduct.ext (by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, mul_one]
    have hc : unipotentShiftAction p h.right (unipotentShiftAction p h.right⁻¹ h.left⁻¹) =
        h.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [hc, mul_comm h.left, mul_inv_cancel_right]) (by simp)

private lemma unipotentShift_not_dvd_of_identity (p : ℕ) [Fact p.Prime] (C : ℤ)
    (hid : ∀ {H : Type} [Group H] (s x : H) (W : ℕ → Subgroup H),
      (∀ m, 1 ≤ m → m ≤ p + 1 → (W m).Normal) →
      (∀ m, 1 ≤ m → m ≤ p → W (m + 1) ≤ W m) →
      x ∈ W 1 → W (p + 1) = ⊥ →
      (∀ m, 1 ≤ m → m ≤ p → ⁅W m, (⊤ : Subgroup H)⁆ ≤ W (m + 1)) →
      (∀ a b, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ p + 1 → ⁅W a, W b⁆ ≤ W (a + b + 1)) →
      (∀ y ∈ W 2, y ^ p = 1) →
      s ^ p * x ^ p = (s * x) ^ p * Group.blackburnSeq s x (p - 1) ^ C) :
    ¬ (p : ℤ) ∣ C := by
  have hp : p.Prime := Fact.out; have hp2 : 2 ≤ p := hp.two_le
  let N : Module.End (ZMod p) (Fin p → ZMod p) := shiftLinearMap p
  let T : Module.End (ZMod p) (Fin p → ZMod p) := 1 + N
  have hN_pres : ∀ (r : ℕ) (v : Fin p → ZMod p), (∀ j : Fin p, j.val < r → v j = 0) →
      ∀ j : Fin p, j.val < r + 1 → (N v) j = 0 := fun r v hv j hj ↦ by
    change (if h : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩) = 0
    split_ifs with h0
    · rfl
    · exact hv ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
  have hT_pres : ∀ (k r : ℕ) (v : Fin p → ZMod p), (∀ j : Fin p, j.val < r → v j = 0) →
      ∀ j : Fin p, j.val < r → ((T ^ k) v) j = 0 := fun k ↦ by
    induction k with
    | zero => exact fun _ _ hv j hj ↦ hv j hj
    | succ k ih =>
      intro r v hv j hj; rw [pow_succ', mul_apply_eq_comp]
      change ((T ^ k) v) j + (N ((T ^ k) v)) j = 0
      rw [ih r v hv j hj, hN_pres r ((T ^ k) v) (ih r v hv) j (by omega), add_zero]
  have hT_sub : ∀ (k r : ℕ) (v : Fin p → ZMod p), (∀ j : Fin p, j.val < r → v j = 0) →
      ∀ j : Fin p, j.val < r + 1 → (v - (T ^ k) v) j = 0 := fun k ↦ by
    induction k with
    | zero => intro _ _ _ _ _; simp
    | succ k ih =>
      intro r v hv j hj
      have hd : v - (T ^ (k + 1)) v = (v - (T ^ k) v) - N ((T ^ k) v) := by
        rw [pow_succ', mul_apply_eq_comp]
        change v - ((T ^ k) v + N ((T ^ k) v)) = (v - (T ^ k) v) - N ((T ^ k) v); abel
      rw [hd, Pi.sub_apply, ih r v hv j hj, hN_pres r _ (hT_pres k r v hv) j hj, sub_zero]
  let W : ℕ → Subgroup (UnipotentShiftWitness p) := fun m ↦
    if m = 0 then ⊤ else
      { carrier := {g | g.right = 1 ∧ ∀ j : Fin p, j.val + 1 < m →
          Multiplicative.toAdd g.left j = 0}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], fun j hj ↦ by
          simp [SemidirectProduct.mul_left, ha.1, ha.2 j hj, hb.2 j hj]⟩
        inv_mem' := fun {a} ha ↦ ⟨by simp [ha.1], fun j hj ↦ by
          simp [SemidirectProduct.inv_left, ha.1, ha.2 j hj]⟩ }
  have hWm : ∀ {m : ℕ}, 1 ≤ m → ∀ {g : UnipotentShiftWitness p},
      g ∈ W m ↔ g.right = 1 ∧ ∀ j : Fin p, j.val + 1 < m → Multiplicative.toAdd g.left j = 0 :=
    fun {m} hm _ ↦ by simp [W, show m ≠ 0 by omega]
  have hWi : ∀ {m : ℕ}, 1 ≤ m → ∀ {g : UnipotentShiftWitness p},
      g ∈ W m → g = SemidirectProduct.inl g.left := fun hm _ hg ↦
    SemidirectProduct.ext rfl ((hWm hm).mp hg).1
  have hWp : ∀ {m : ℕ}, 1 ≤ m → ∀ y ∈ W m, y ^ p = 1 := fun hm y hy ↦ by
    rw [hWi hm hy, ← (SemidirectProduct.inl (φ := unipotentShiftAction p)).map_pow]
    refine SemidirectProduct.ext ?_ (SemidirectProduct.right_inl _)
    rw [SemidirectProduct.left_inl, SemidirectProduct.one_left]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd y.left) = Multiplicative.ofAdd 0
    congr 1; funext j; simp [Pi.smul_apply, nsmul_eq_mul]
  have hW_norm : ∀ m, 1 ≤ m → (W m).Normal := fun m hm ↦ ⟨fun g hg h ↦ by
    obtain ⟨r, hr⟩ := unipotentShiftAut_zpow_eq_pow p (Multiplicative.toAdd h.right)
    rw [hWi hm hg, unipotentShift_conj_inl, hWm hm]
    refine ⟨SemidirectProduct.right_inl _, fun j hj ↦ ?_⟩
    rw [SemidirectProduct.left_inl]
    change Multiplicative.toAdd ((unipotentShiftAut p ^ Multiplicative.toAdd h.right) g.left) j = 0
    rw [hr, show g.left = Multiplicative.ofAdd (Multiplicative.toAdd g.left) from rfl,
      unipotentShiftAut_pow_apply, toAdd_ofAdd]
    exact hT_pres r (m - 1) _ (fun i hi ↦ ((hWm hm).mp hg).2 i (by omega)) j (by omega)⟩
  let e0 : Fin p → ZMod p := fun j ↦ if j.val = 0 then 1 else 0
  let s : UnipotentShiftWitness p := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  let x : UnipotentShiftWitness p := SemidirectProduct.inl (Multiplicative.ofAdd e0)
  have hx1 : x ∈ W 1 := (hWm le_rfl).mpr ⟨rfl, fun _ hj ↦ by omega⟩
  have hmain := hid s x W (fun m hm _ ↦ hW_norm m hm)
    (fun m hm _ _ hg ↦ (hWm hm).mpr ⟨((hWm (by omega)).mp hg).1,
      fun j hj ↦ ((hWm (by omega)).mp hg).2 j (by omega)⟩) hx1
    (eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr <| by
      have h := (hWm (by omega)).mp hg; refine SemidirectProduct.ext ?_ h.1
      change Multiplicative.ofAdd (Multiplicative.toAdd g.left) = Multiplicative.ofAdd 0
      congr 1; funext j; exact h.2 j (by omega))
    (fun m hm _ ↦ Subgroup.commutator_le.mpr fun g hg h _ ↦ by
      obtain ⟨r, hr⟩ := unipotentShiftAut_zpow_eq_pow p (Multiplicative.toAdd h.right)
      have hid_g : ⁅g, h⁆ = SemidirectProduct.inl g.left *
          (h * SemidirectProduct.inl g.left⁻¹ * h⁻¹) := by
        conv_lhs => rw [commutatorElement_def, hWi hm hg]
        rw [← map_inv]; group
      rw [hid_g, unipotentShift_conj_inl, ← map_mul, hWm (by omega)]
      refine ⟨SemidirectProduct.right_inl _, fun j hj ↦ ?_⟩
      rw [SemidirectProduct.left_inl]
      change Multiplicative.toAdd (g.left * (unipotentShiftAut p ^ Multiplicative.toAdd h.right)
        g.left⁻¹) j = 0
      rw [hr, map_inv, show g.left = Multiplicative.ofAdd (Multiplicative.toAdd g.left) from rfl,
        unipotentShiftAut_pow_apply, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, toAdd_ofAdd]
      exact hT_sub r (m - 1) _ (fun i hi ↦ ((hWm hm).mp hg).2 i (by omega)) j (by omega))
    (fun a b ha hb _ ↦ Subgroup.commutator_le.mpr fun g hg h hh ↦ by
      rw [hWi ha hg, hWi hb hh, commutatorElement_eq_one_iff_commute.mpr
        (by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm])]; exact one_mem _)
    (hWp (by decide))
  have hbb_mem : ∀ k : ℕ, Group.blackburnSeq s x k ∈ W 1 := fun k ↦ by
    induction k with
    | zero => rwa [Group.blackburnSeq_zero]
    | succ k ih =>
      rw [Group.blackburnSeq_succ, commutatorElement_def]
      simpa [mul_assoc] using mul_mem ih ((hW_norm 1 le_rfl).conj_mem _ (inv_mem ih) s)
  have hs_pow : ∀ k : ℕ, s ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => simp [s]
    | succ k ih => rw [pow_succ, ih, ← map_mul, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
  have hsx_pow : ∀ k : ℕ, (s * x) ^ k =
      ⟨Multiplicative.ofAdd (∑ t ∈ Finset.range k, (T ^ (t + 1)) e0),
        Multiplicative.ofAdd (k : ℤ)⟩ := fun k ↦ by
    induction k with
    | zero => exact SemidirectProduct.ext (by simp) (by simp)
    | succ k ih =>
      have hsx : s * x = ⟨Multiplicative.ofAdd (T e0), Multiplicative.ofAdd (1 : ℤ)⟩ :=
        SemidirectProduct.ext (by
          simp only [s, x, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
            SemidirectProduct.right_inr, SemidirectProduct.left_inl, one_mul]
          change (unipotentShiftAut p ^ (1 : ℤ)) (Multiplicative.ofAdd e0) = _
          rw [zpow_one]; rfl) (by simp [s, x])
      rw [pow_succ, ih, hsx]; refine SemidirectProduct.ext ?_ (by simp [← ofAdd_add])
      simp only [SemidirectProduct.mul_left]
      have hact : unipotentShiftAction p (Multiplicative.ofAdd (k : ℤ))
          (Multiplicative.ofAdd (T e0)) = Multiplicative.ofAdd ((T ^ (k + 1)) e0) := by
        change (unipotentShiftAut p ^ (k : ℤ)) (Multiplicative.ofAdd (T e0)) = _
        rw [zpow_natCast, unipotentShiftAut_pow_apply, ← mul_apply_eq_comp, ← pow_succ]
      rw [hact, ← ofAdd_add, Finset.sum_range_succ]
  have hT_choose : ∀ (r : ℕ) (j : Fin p), ((T ^ r) e0) j = (r.choose j.val : ZMod p) := fun r ↦ by
    induction r with
    | zero =>
      intro j; simp only [pow_zero, one_apply_eq_self, e0]
      split_ifs with hj
      · simp [hj]
      · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < j.val)]
    | succ r ih =>
      rintro ⟨k, hk⟩; rw [pow_succ', mul_apply_eq_comp]
      change ((T ^ r) e0) ⟨k, hk⟩ + (if h : k = 0 then 0 else ((T ^ r) e0) ⟨k - 1, by omega⟩) = _
      cases k with
      | zero => rw [ih ⟨0, hk⟩]; simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        rw [ih ⟨k + 1, hk⟩, ih ⟨k, by omega⟩, ← Nat.cast_add, add_comm, ← Nat.choose_succ_succ]
  have hsum : (∑ t ∈ Finset.range p, (T ^ (t + 1)) e0) ⟨p - 1, by omega⟩ = 1 := by
    rw [Finset.sum_apply, Finset.sum_eq_single (p - 2)]
    · rw [hT_choose, show p - 2 + 1 = p - 1 by omega, Nat.choose_self, Nat.cast_one]
    · intro t ht hne; rw [Finset.mem_range] at ht; rw [hT_choose]
      by_cases ht1 : t = p - 1
      · subst ht1; obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega : p - 1 ≠ 0) (by omega)
        rw [show p - 1 + 1 = p by omega, hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : t + 1 < p - 1), Nat.cast_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  rintro ⟨q, rfl⟩
  have hleft := congrArg (fun g : UnipotentShiftWitness p ↦
    Multiplicative.toAdd g.left ⟨p - 1, by omega⟩) hmain
  rw [hs_pow p, hWp le_rfl x hx1, mul_one, zpow_mul, zpow_natCast,
    hWp le_rfl _ (hbb_mem (p - 1)), one_zpow, mul_one, SemidirectProduct.left_inr, toAdd_one,
    Pi.zero_apply, hsx_pow p, toAdd_ofAdd, hsum] at hleft
  exact zero_ne_one hleft

private lemma hallPetrescu_leading_term_of_free.{u} (p : ℕ) [Fact p.Prime]
    {c : ℕ → FreeGroup Bool}
    (hc : ∀ k, 2 ≤ k → k ≤ p →
      c k ∈ (Subgroup.closure ({FreeGroup.of false, FreeGroup.of true} :
        Set (FreeGroup Bool))).lowerCentralSeries (k - 1))
    (hhp : FreeGroup.of false ^ p * FreeGroup.of true ^ p =
      (FreeGroup.of false * FreeGroup.of true) ^ p *
        ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod)
    {C : ℤ}
    (hC_mem : c p * (Group.blackburnSeq (FreeGroup.of false) (FreeGroup.of true) (p - 1) ^ C)⁻¹ ∈
      freeFiltration (p + 1))
    {H : Type u} [Group H] (s x : H) (W : ℕ → Subgroup H)
    (hW_norm : ∀ m, 1 ≤ m → m ≤ p + 1 → (W m).Normal)
    (hx1 : x ∈ W 1) (hWp1 : W (p + 1) = ⊥)
    (hW_top : ∀ m, 1 ≤ m → m ≤ p → ⁅W m, (⊤ : Subgroup H)⁆ ≤ W (m + 1))
    (hW_comm : ∀ a b, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ p + 1 → ⁅W a, W b⁆ ≤ W (a + b + 1))
    (hW_exp : ∀ y ∈ W 2, y ^ p = 1) :
    s ^ p * x ^ p = (s * x) ^ p * Group.blackburnSeq s x (p - 1) ^ C := by
  have hp : p.Prime := Fact.out; have hp2 : 2 ≤ p := hp.two_le
  let ψ : FreeGroup Bool →* H := FreeGroup.lift fun b ↦ if b then x else s
  have hψX : ψ (FreeGroup.of false) = s := by simp [ψ]
  have hψY : ψ (FreeGroup.of true) = x := by simp [ψ]
  have hψ_U : ∀ m, 1 ≤ m → m ≤ p + 1 → (freeFiltration m).map ψ ≤ W m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hmp
      match m with
      | 0 => omega
      | 1 =>
        rw [freeFiltration, Subgroup.map_le_iff_le_comap]; have := hW_norm 1 le_rfl (by omega)
        exact Subgroup.normalClosure_le_normal <| by
          rintro _ rfl; exact Subgroup.mem_comap.mpr (hψY.symm ▸ hx1)
      | r + 2 =>
        rw [freeFiltration, Subgroup.map_sup, Subgroup.map_commutator, Subgroup.map_iSup]
        refine sup_le
          ((Subgroup.commutator_mono (ih (r + 1) (by omega) (by omega) (by omega)) le_top).trans
            (hW_top (r + 1) (by omega) (by omega)))
          (iSup_le fun a ↦ by
            rw [Subgroup.map_commutator]
            have hstep := hW_comm (a.val + 1) (r - a.val) (by omega) (by omega) (by omega)
            rw [show a.val + 1 + (r - a.val) + 1 = r + 2 by omega] at hstep
            exact (Subgroup.commutator_mono (ih (a.val + 1) (by omega) (by omega) (by omega))
              (ih (r - a.val) (by omega) (by omega) (by omega))).trans hstep)
  have hψ_cp : ψ (c p) = Group.blackburnSeq s x (p - 1) ^ C := by
    have hmem := hψ_U (p + 1) (by omega) le_rfl (Subgroup.mem_map_of_mem ψ hC_mem)
    rw [hWp1, Subgroup.mem_bot, map_mul, map_inv, map_zpow, MonoidHom.map_blackburnSeq, hψX,
      hψY] at hmem
    exact eq_of_mul_inv_eq_one hmem
  have heq := congrArg ψ hhp
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_mul, hψX, hψY, map_list_prod,
    List.map_map] at heq
  have hrange : List.range' 2 (p - 1) = List.range' 2 (p - 2) ++ [p] := by
    simpa [show p - 2 + 1 = p - 1 by omega, show 2 + (p - 2) = p by omega] using
      List.range'_concat (s := 2) (n := p - 2) (step := 1)
  rw [hrange, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    List.prod_eq_one fun g hg ↦ ?_, one_mul] at heq
  · dsimp only [Function.comp_apply] at heq; rwa [Nat.choose_self, pow_one, hψ_cp] at heq
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range'] at hk
    obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega : k ≠ 0) (by omega : k < p)
    dsimp only [Function.comp_apply]
    rw [map_pow, hm, pow_mul, hW_exp (ψ (c k)) (hψ_U 2 (by decide) (by omega)
      (Subgroup.mem_map_of_mem ψ (lowerCentralSeries_free_le_freeFiltration_two (k := k) (by omega)
        (closure_pair_freeGroup_bool_eq_top ▸ hc k (by omega) (by omega))))), one_pow]

/-! ### 1. Universal Hall--Petrescu Leading-Term Theorem -/

namespace Group

/-- Re-indexing identity for `Group.blackburnSeq`: iterating $a$ steps followed by $b$ steps
equals iterating $a + b$ steps. -/
theorem blackburnSeq_add {G : Type*} [Group G] (s s₁ : G) (a b : ℕ) :
    blackburnSeq s (blackburnSeq s s₁ a) b = blackburnSeq s s₁ (a + b) := by
  induction b with
  | zero => simp [blackburnSeq_zero]
  | succ b ih => rw [blackburnSeq_succ, ih, ← Nat.add_assoc, blackburnSeq_succ]

/-- **Universal Hall--Petrescu leading-term identity**: for every prime $p$, there exists a
universal integer $C \in \mathbb{Z}$ with $p \nmid C$ such that for every group $H$, elements
$s, x \in H$, and normal filtration $W : \mathbb{N} \to \mathrm{Subgroup}\, H$ satisfying
$W_1 \ge \dots \ge W_{p+1} = \bot$, $x \in W_1$, $[W_m, H] \le W_{m+1}$,
$[W_a, W_b] \le W_{a+b+1}$, and $y^p = 1$ for all $y \in W_2$, one has
$$s^p x^p = (s x)^p \, \mathrm{blackburnSeq}(s, x, p - 1)^C.$$ -/
theorem exists_hallPetrescu_leading_term.{u} (p : ℕ) [Fact p.Prime] :
    ∃ C : ℤ, ¬ (p : ℤ) ∣ C ∧
      ∀ {H : Type u} [Group H] (s x : H) (W : ℕ → Subgroup H),
        (∀ m, 1 ≤ m → m ≤ p + 1 → (W m).Normal) →
        (∀ m, 1 ≤ m → m ≤ p → W (m + 1) ≤ W m) →
        x ∈ W 1 →
        W (p + 1) = ⊥ →
        (∀ m, 1 ≤ m → m ≤ p → ⁅W m, (⊤ : Subgroup H)⁆ ≤ W (m + 1)) →
        (∀ a b, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ p + 1 → ⁅W a, W b⁆ ≤ W (a + b + 1)) →
        (∀ y ∈ W 2, y ^ p = 1) →
        s ^ p * x ^ p = (s * x) ^ p * blackburnSeq s x (p - 1) ^ C := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let X : FreeGroup Bool := FreeGroup.of false
  let Y : FreeGroup Bool := FreeGroup.of true
  obtain ⟨c, hc, hhp⟩ := exists_hallPetrescu X Y p
  have := freeFiltration_normal (p + 1)
  obtain ⟨C, hC_mem⟩ := exists_zpow_inv_mem_of_mem_sup
    (lowerCentralSeries_free_le_zpowers_sup hp2
      (closure_pair_freeGroup_bool_eq_top ▸ hc p hp2 le_rfl))
  exact ⟨C,
    unipotentShift_not_dvd_of_identity p C fun s x W h1 _ h3 h4 h5 h6 h7 ↦
      hallPetrescu_leading_term_of_free.{0} p hc hhp hC_mem s x W h1 h3 h4 h5 h6 h7,
    fun s x W h1 _ h3 h4 h5 h6 h7 ↦
      hallPetrescu_leading_term_of_free.{u} p hc hhp hC_mem s x W h1 h3 h4 h5 h6 h7⟩

end Group

/-! ### 2. Regular Generators and Upper Bounds on $p$-th Powers -/

namespace IsMaximalClassPGroup

section

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]

private lemma exists_maximalClassSeries_diff (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {j : ℕ} (hj : j < n) :
    ∃ u ∈ Group.maximalClassSeries G j, u ∉ Group.maximalClassSeries G (j + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  refine not_le_iff_exists_mem_notMem.mp fun hle ↦ ?_
  have hc := Subgroup.card_le_of_le hle
  rw [hG.natCard_maximalClassSeries hcard hn (by omega),
    hG.natCard_maximalClassSeries hcard hn (by omega)] at hc
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hc; omega

/-- In a maximal-class $p$-group of order $p^n$ ($p$ odd prime, $n \ge 4$), any element
$s \notin G_1 \cup P_{n-3}(G)$ maps $G_j \setminus G_{j+1}$ into $G_{j+1} \setminus G_{j+2}$
under $[\,\cdot\,, s]$ for all $1 \le j \le n - 2$. -/
theorem commutator_notMem_maximalClassSeries_of_mem_notMem (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {s : G} (hs1 : s ∉ Group.firstTwoStepCentralizer G)
    (hs2 : s ∉ Group.twoStepCentralizer G (n - 3))
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) {x : G}
    (hx : x ∈ Group.maximalClassSeries G j) (hx_not : x ∉ Group.maximalClassSeries G (j + 1)) :
    ⁅x, s⁆ ∉ Group.maximalClassSeries G (j + 2) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · rw [Group.maximalClassSeries_one] at hx
    rw [show (1 : ℕ) + 1 = 2 by rfl, Group.maximalClassSeries_two] at hx_not
    rw [show (1 : ℕ) + 2 = 1 + 2 by rfl, Group.maximalClassSeries_add_two]
    intro hmem
    have hgen := hG.closure_pair_eq_top_of_firstTwoStepCentralizer hcard hn hx hx_not hs1
    let L2 := (⊤ : Subgroup G).lowerCentralSeries 2
    let π := QuotientGroup.mk' L2
    have hcomm : Commute (π s) (π x) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
        ← commutatorElement_inv x s, map_inv, inv_eq_one]
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    have hπ_gen : Subgroup.closure ({π s, π x} : Set (G ⧸ L2)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective L2)]
    have hcard_le := Subgroup.card_le_of_le (commutator_le_of_quotient_comm
      (isMulCommutative_of_closure_pair_commute hπ_gen hcomm))
    rw [hG.natCard_commutator hcard,
      hG.natCard_lowerCentralSeries hcard (k := 2) (by decide) (by omega)] at hcard_le
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le; omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show k + 1 = (k - 1) + 2 by omega, Group.maximalClassSeries_add_two,
      show k - 1 + 1 = k by omega] at hx
    rw [show k + 1 + 1 = k + 2 by omega, Group.maximalClassSeries_add_two] at hx_not
    rw [show k + 1 + 2 = (k + 1) + 2 by omega, Group.maximalClassSeries_add_two]
    intro hmem
    have hs_mem := mem_twoStepCentralizer_of_commutator_mem_sup
      (hG.lowerCentralSeries_eq_sup_zpowers hcard (by omega) (by omega) hx hx_not) hmem
    rcases eq_or_lt_of_le (by omega : k ≤ n - 3) with rfl | hk_lt
    · exact hs2 hs_mem
    · rw [hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard hn (by omega)
        (by omega)] at hs_mem
      exact hs1 hs_mem

/-- In a maximal-class $p$-group of order $p^n$ ($p$ odd prime, $n \ge 4$), any element
$s \notin G_1 \cup P_{n-3}(G)$ satisfies $s^p \in Z(G)$. -/
theorem pow_prime_mem_center_of_notMem_twoStepCentralizer (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {s : G} (hs1 : s ∉ Group.firstTwoStepCentralizer G)
    (hs2 : s ∉ Group.twoStepCentralizer G (n - 3)) :
    s ^ p ∈ Subgroup.center G := by
  have : Finite G := hG.finite
  rw [← hG.maximalClassSeries_pred_eq_center hcard]
  have hsp_G1 : s ^ p ∈ Group.maximalClassSeries G 1 := by
    rw [Group.maximalClassSeries_one]
    have hQ : Nat.card (G ⧸ Group.firstTwoStepCentralizer G) = p := by
      rw [← Subgroup.index_eq_card, hG.index_firstTwoStepCentralizer hcard hn]
    exact (QuotientGroup.eq_one_iff (s ^ p)).mp
      (by simpa using pow_eq_one_of_natCard_eq hQ (QuotientGroup.mk s))
  by_contra hnot
  obtain ⟨j, hj1, hjn, hxj, hxj_not⟩ := exists_mem_notMem_succ (F := Group.maximalClassSeries G)
    (by omega : 1 ≤ n - 1) hsp_G1 hnot
  have hcomm : ⁅s ^ p, s⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr ((Commute.refl s).pow_left p)
  exact hG.commutator_notMem_maximalClassSeries_of_mem_notMem hp_odd hcard hn hs1 hs2
    hj1 (by omega) hxj hxj_not (hcomm.symm ▸ one_mem _)

private lemma lowerCentralSeries_sup_zpowers_le (hG : IsMaximalClassPGroup p G)
    {i : ℕ} (hi : 1 ≤ i) (s : G) :
    ∀ k : ℕ, 1 ≤ k →
      (Group.maximalClassSeries G i ⊔ Subgroup.zpowers s).lowerCentralSeries k ≤
        Group.maximalClassSeries G (i + k) := fun k hk ↦ by
  induction k, hk using Nat.le_induction with
  | base =>
    set H := Group.maximalClassSeries G i ⊔ Subgroup.zpowers s
    let N := Group.maximalClassSeries G (i + 1); let φ := QuotientGroup.mk' N
    have hcomm_Gi : ∀ a ∈ Group.maximalClassSeries G i, ∀ g : G, Commute (φ a) (φ g) :=
      fun a ha g ↦ by
        have h1 : φ ⁅a, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr <| by
          change ⁅a, g⁆ ∈ Group.maximalClassSeries G (i + 1)
          rw [← hG.commutator_maximalClassSeries_top hi]
          exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top g)
        rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
    have hcent_s : H ≤ (Subgroup.centralizer ({φ s} : Set (G ⧸ N))).comap φ :=
      sup_le (fun a ha ↦ by simpa [Subgroup.mem_centralizer_iff] using (hcomm_Gi a ha s).symm.eq)
        (Subgroup.zpowers_le.mpr (by simp [Subgroup.mem_centralizer_iff]))
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro a ha b hb
    have hab := (sup_le
      (fun c hc ↦ by simpa [Subgroup.mem_centralizer_iff] using (hcomm_Gi c hc a).symm.eq)
      (Subgroup.zpowers_le.mpr (by simpa [Subgroup.mem_centralizer_iff] using
        (hcent_s ha (φ s) rfl).symm)) :
      H ≤ (Subgroup.centralizer ({φ a} : Set (G ⧸ N))).comap φ) hb
    refine (QuotientGroup.eq_one_iff ⁅a, b⁆).mp ?_; change φ ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    simpa [Subgroup.mem_centralizer_iff, Commute, SemiconjBy] using hab
  | succ k hk ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    exact (Subgroup.commutator_mono ih le_top).trans_eq
      (hG.commutator_maximalClassSeries_top (by omega))

/-- **Blackburn's exponent-$p$ tail bound**: in a maximal-class $p$-group of order $p^n$ ($p$ odd
prime, $n \ge 4$), every element $x \in G_i$ with $\max(2, n - p + 1) \le i$ satisfies $x^p = 1$.
-/
theorem pow_prime_eq_one_of_mem_maximalClassSeries (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {i : ℕ} (hi2 : 2 ≤ i) (hi_lb : n - p + 1 ≤ i) {x : G}
    (hx : x ∈ Group.maximalClassSeries G i) :
    x ^ p = 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have : Finite G := hG.finite; let M := Group.maximalClassSeries G
  suffices h : ∀ d j, n - j = d → 2 ≤ j → n - p + 1 ≤ j → ∀ y ∈ M j, y ^ p = 1 from
    h (n - i) i rfl hi2 hi_lb x hx
  intro d; induction d with
  | zero =>
    intro j _ _ _ y hy
    rw [show M j = ⊥ from hG.maximalClassSeries_eq_bot_of_ge hcard (by omega),
      Subgroup.mem_bot] at hy; rw [hy, one_pow]
  | succ m ih =>
    intro j _ hj2 hj_lb y hy
    by_cases hjm : j = n - 1
    · subst hjm
      exact congrArg Subtype.val (pow_eq_one_of_natCard_eq (by
        rw [hG.natCard_maximalClassSeries hcard hn (by omega),
          show n - (n - 1) = 1 by omega, pow_one]) (⟨y, hy⟩ : ↥(M (n - 1))))
    · obtain ⟨s, _, _, _, _, hs1, hs2, _, _⟩ := hG.exists_blackburn_generators hp_odd hcard hn
      have hsp_Z := hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard hn hs1 hs2
      set H : Subgroup G := M j ⊔ Subgroup.zpowers s
      have hH_mul : ∀ a ∈ H, ∀ b ∈ H, (a * b) ^ p = a ^ p * b ^ p := fun a ha b hb ↦
        pow_prime_mul_of_lowerCentralSeries_exp (p := p)
          (fun k hk2 hkp z hz ↦ ih (j + 1) (by omega) (by omega) (by omega) z
            (Group.maximalClassSeries_antitone G (by omega : j + 1 ≤ j + (k - 1))
              (hG.lowerCentralSeries_sup_zpowers_le (by omega) s (k - 1) (by omega) hz)))
          (le_bot_iff.mp <| (hG.lowerCentralSeries_sup_zpowers_le (by omega) s (p - 1)
            (by omega)).trans_eq (hG.maximalClassSeries_eq_bot_of_ge hcard (by omega))) ha hb
      obtain ⟨u, hu, hu_not⟩ := hG.exists_maximalClassSeries_diff hcard hn (j := j - 1) (by omega)
      set v : G := ⁅u, s⁆
      have hv_mem : v ∈ M j := by
        change v ∈ Group.maximalClassSeries G j
        rw [show j = (j - 1) + 1 by omega, ← hG.commutator_maximalClassSeries_top (by omega)]
        exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top s)
      have hv_not : v ∉ M (j + 1) := by
        simpa [M, show j - 1 + 2 = j + 1 by omega] using
          hG.commutator_notMem_maximalClassSeries_of_mem_notMem hp_odd hcard hn hs1 hs2
            (by omega : 1 ≤ j - 1) (by omega) hu hu_not
      have hvp : v ^ p = 1 := mul_right_cancel (b := s ^ p) <| by
        rw [one_mul, ← hH_mul v (Subgroup.mem_sup_left hv_mem) s
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers s)),
          show v * s = MulAut.conj u s by
            simp only [v, MulAut.conj_apply, commutatorElement_def]; group,
          ← map_pow, MulAut.conj_apply, Subgroup.mem_center_iff.mp hsp_Z u, mul_inv_cancel_right]
      have hGj_sup := eq_sup_zpowers_of_prime_card hp
        (Group.maximalClassSeries_antitone G (Nat.le_succ j)) hv_mem hv_not (by
          rw [hG.natCard_maximalClassSeries hcard hn (by omega),
            hG.natCard_maximalClassSeries hcard hn (by omega), ← pow_succ',
            show n - (j + 1) + 1 = n - j by omega])
      let K : Subgroup G :=
        { carrier := {a | a ∈ H ∧ a ^ p = 1}
          one_mem' := ⟨one_mem H, one_pow p⟩
          mul_mem' := fun ha hb ↦ ⟨mul_mem ha.1 hb.1, by rw [hH_mul _ ha.1 _ hb.1, ha.2, hb.2,
            mul_one]⟩
          inv_mem' := fun ha ↦ ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
      exact ((hGj_sup ▸ sup_le
        (fun a ha ↦ ⟨Subgroup.mem_sup_left
          (Group.maximalClassSeries_antitone G (Nat.le_succ j) ha),
          ih (j + 1) (by omega) (by omega) (by omega) a ha⟩)
        (Subgroup.zpowers_le.mpr ⟨Subgroup.mem_sup_left hv_mem, hvp⟩) :
        Group.maximalClassSeries G j ≤ K) hy).2

/-- **Blackburn's power-filtration bound**: in a maximal-class $p$-group of order $p^n$ ($p$ odd
prime, $n \ge 4$), every element $x \in G_j$ with $j \ge 2$ satisfies $x^p \in G_{j + p - 1}$. -/
theorem pow_prime_mem_maximalClassSeries (hp_odd : Odd p) (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {j : ℕ} (hj : 2 ≤ j)
    {x : G} (hx : x ∈ Group.maximalClassSeries G j) :
    x ^ p ∈ Group.maximalClassSeries G (j + p - 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  by_cases hle : n ≤ j + p - 1
  · rw [hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard hn hj (by omega) hx]
    exact one_mem _
  · set m : ℕ := j + p - 2
    let N : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries m
    have hN_eq : N = Group.maximalClassSeries G (j + p - 1) := by
      rw [show j + p - 1 = (m - 1) + 2 by omega, Group.maximalClassSeries_add_two,
        show m - 1 + 1 = m by omega]
    rw [← hN_eq]; let π := QuotientGroup.mk' N
    have hQ := hG.quotient_lowerCentralSeries hcard (by omega : 2 ≤ m) (by omega : m ≤ n - 1)
    have hQ_card := hG.natCard_quotient_lowerCentralSeries hcard (by omega : 1 ≤ m) (by omega)
    have hπx : π x ∈ Group.maximalClassSeries (G ⧸ N) j := by
      obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
      rw [Group.maximalClassSeries_add_two] at hx ⊢
      rw [← map_lowerCentralSeries_top_of_surj π (QuotientGroup.mk'_surjective N) (r + 1)]
      exact Subgroup.mem_map_of_mem π hx
    refine (QuotientGroup.eq_one_iff (x ^ p)).mp ?_; change π (x ^ p) = 1; rw [map_pow]
    exact hQ.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hQ_card (by omega) hj (by omega) hπx

/-! ### 3. Unified Power-Commutator Congruence and Leedham-Green--McKay, Theorem 3.3.5 -/

private lemma pow_prime_mul_blackburnSeq_inv_mem (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : p + 1 < n)
    {C : ℤ}
    (hC : ∀ {H : Type u} [Group H] (s x : H) (W : ℕ → Subgroup H),
      (∀ m, 1 ≤ m → m ≤ p + 1 → (W m).Normal) →
      (∀ m, 1 ≤ m → m ≤ p → W (m + 1) ≤ W m) →
      x ∈ W 1 → W (p + 1) = ⊥ →
      (∀ m, 1 ≤ m → m ≤ p → ⁅W m, (⊤ : Subgroup H)⁆ ≤ W (m + 1)) →
      (∀ a b, 1 ≤ a → 1 ≤ b → a + b + 1 ≤ p + 1 → ⁅W a, W b⁆ ≤ W (a + b + 1)) →
      (∀ y ∈ W 2, y ^ p = 1) →
      s ^ p * x ^ p = (s * x) ^ p * Group.blackburnSeq s x (p - 1) ^ C)
    {i : ℕ} (hi1 : 1 ≤ i)
    (hcomm_ab : ∀ a b, 1 ≤ a → 1 ≤ b →
      ⁅Group.maximalClassSeries G (i + a - 1), Group.maximalClassSeries G (i + b - 1)⁆ ≤
        Group.maximalClassSeries G (i + a + b))
    {s x : G} (hx : x ∈ Group.maximalClassSeries G i)
    (hsp_eq : s ^ p * ((s * x) ^ p)⁻¹ ∈ Group.maximalClassSeries G (i + p)) :
    x ^ p * (Group.blackburnSeq s x (p - 1) ^ C)⁻¹ ∈ Group.maximalClassSeries G (i + p) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  let N := Group.maximalClassSeries G (i + p); let π := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  let W : ℕ → Subgroup (G ⧸ N) := fun m ↦
    if m = 0 then ⊤ else (Group.maximalClassSeries G (i + m - 1)).map π
  have hWeq : ∀ {m : ℕ}, 1 ≤ m → W m = (Group.maximalClassSeries G (i + m - 1)).map π :=
    fun {m} hm ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega
  have hrel := hC (π s) (π x) W
    (fun m hm _ ↦ by rw [hWeq hm]; exact (Group.maximalClassSeries_normal G _).map π hπ_surj)
    (fun m hm _ ↦ by
      rw [hWeq hm, hWeq (by omega)]
      exact Subgroup.map_mono (Group.maximalClassSeries_antitone G (by omega)))
    (by rw [hWeq le_rfl, show i + 1 - 1 = i by omega]; exact Subgroup.mem_map_of_mem π hx)
    (by rw [hWeq (by omega), show i + (p + 1) - 1 = i + p by omega, eq_bot_iff]
        rintro _ ⟨g, hg, rfl⟩; exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg))
    (fun m hm _ ↦ by
      rw [hWeq hm, hWeq (by omega), show (⊤ : Subgroup (G ⧸ N)) = (⊤ : Subgroup G).map π by
        rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hπ_surj], ← Subgroup.map_commutator,
        hG.commutator_maximalClassSeries_top (by omega), show i + m - 1 + 1 = i + (m + 1) - 1 by
        omega])
    (fun a b ha hb _ ↦ by
      rw [hWeq ha, hWeq hb, hWeq (by omega), ← Subgroup.map_commutator,
        show i + (a + b + 1) - 1 = i + a + b by omega]
      exact Subgroup.map_mono (hcomm_ab a b ha hb))
    (fun y hy ↦ by
      rw [hWeq (by decide), show i + 2 - 1 = i + 1 by omega] at hy
      obtain ⟨z, hz, rfl⟩ := hy; rw [← map_pow]
      have hzp := hG.pow_prime_mem_maximalClassSeries hp_odd hcard (by omega) (by omega) hz
      rw [show i + 1 + p - 1 = i + p by omega] at hzp; exact (QuotientGroup.eq_one_iff _).mpr hzp)
  have hsp : π (s ^ p) = π ((s * x) ^ p) := eq_of_mul_inv_eq_one <| by
    rw [← map_inv, ← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr hsp_eq
  rw [← map_pow π s, ← map_mul π s x, ← map_pow π (s * x), ← hsp] at hrel
  have hq := mul_left_cancel hrel
  rw [← map_pow, ← MonoidHom.map_blackburnSeq, ← map_zpow] at hq
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change π (x ^ p * (Group.blackburnSeq s x (p - 1) ^ C)⁻¹) = 1
  rw [map_mul, map_inv, hq, mul_inv_cancel]

/-- **Leedham-Green--McKay, Theorem 3.3.5**: every maximal-class $p$-group of order $p^n$ with
$p + 1 < n$ has positive degree of commutativity (equivalently, is not exceptional). -/
theorem degreeOfCommutativity_pos_of_gt_add_one (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : p + 1 < n) :
    0 < degreeOfCommutativity G n := by
  have hp : p.Prime := Fact.out; have : Finite G := hG.finite
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · rw [hG.degreeOfCommutativity_two hcard (by omega)]; omega
  · have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
    rcases Nat.even_or_odd n with heven | hodd
    · have hn_ge : p + 3 ≤ n := by obtain ⟨_, _⟩ := hp_odd; obtain ⟨_, _⟩ := heven; omega
      rw [hG.degreeOfCommutativity_pos_iff_not_exceptional hcard (by omega),
        hG.not_isExceptional_iff_twoStepCentralizer_eq hcard (by omega)]
      intro k hk1 hkn
      rcases eq_or_lt_of_le hkn with rfl | hk_lt
      · obtain ⟨C, hC_ndvd, hC⟩ := Group.exists_hallPetrescu_leading_term.{u} p
        obtain ⟨s, s₁, _, hs₁, hs₁_not, hs1, hs2, hu, _⟩ :=
          hG.exists_blackburn_generators hp_odd hcard (by omega)
        let M := Group.maximalClassSeries G; set i : ℕ := n - p - 1; have hi2 : 2 ≤ i := by omega
        set b : G := Group.blackburnSeq s s₁ (i - 1)
        have hb_mem : b ∈ M i := by
          have h := (hu (i - 1) (by omega) (by omega)).1; change b ∈ Group.maximalClassSeries G i
          rwa [show i = (i - 2) + 2 by omega, Group.maximalClassSeries_add_two,
            show i - 2 + 1 = i - 1 by omega]
        have hbb_eq : Group.blackburnSeq s b (p - 1) = Group.blackburnSeq s s₁ (n - 3) := by
          rw [Group.blackburnSeq_add, show i - 1 + (p - 1) = n - 3 by omega]
        have hcong : b ^ p * (Group.blackburnSeq s s₁ (n - 3) ^ C)⁻¹ ∈ Subgroup.center G := by
          have hZ_eq : Subgroup.center G = Group.maximalClassSeries G (i + p) := by
            rw [← hG.maximalClassSeries_pred_eq_center hcard, show n - 1 = i + p by omega]
          have hb_C : b ∈ commutator G :=
            Group.maximalClassSeries_two G ▸ Group.maximalClassSeries_antitone G hi2 hb_mem
          have hsb1 : s * b ∉ Group.firstTwoStepCentralizer G := fun h ↦ hs1 <| by
            simpa [mul_inv_cancel_right] using
              mul_mem h (inv_mem (Group.commutator_le_firstTwoStepCentralizer G hb_C))
          have hsb2 : s * b ∉ Group.twoStepCentralizer G (n - 3) := fun h ↦ hs2 <| by
            simpa [mul_inv_cancel_right] using
              mul_mem h (inv_mem (Group.commutator_le_twoStepCentralizer G (n - 3) hb_C))
          rw [← hbb_eq, hZ_eq]
          exact hG.pow_prime_mul_blackburnSeq_inv_mem hp_odd hcard hn (fun s' x' W ↦ hC s' x' W)
            (by omega) (fun a b ha hb ↦ (Group.commutator_maximalClassSeries_le_add G (by omega)
              (by omega)).trans (Group.maximalClassSeries_antitone G (by omega))) hb_mem
            (mul_mem (hZ_eq ▸ hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard
              (by omega) hs1 hs2) (inv_mem (hZ_eq ▸
              hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard (by omega) hsb1
                hsb2)))
        have hcomm_Z : ⁅s₁, Group.blackburnSeq s s₁ (n - 3)⁆ ∈ Subgroup.center G := by
          rw [← hG.maximalClassSeries_pred_eq_center hcard, show n - 1 = (n - 3) + 2 by omega,
            Group.maximalClassSeries_add_two, Subgroup.lowerCentralSeries_succ,
            Subgroup.commutator_comm]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s₁)
            (hu (n - 3) (by omega) (by omega)).1
        have hlhs : ⁅s₁, b ^ p⁆ = ⁅s₁, Group.blackburnSeq s s₁ (n - 3)⁆ ^ C := by
          rw [show b ^ p = Group.blackburnSeq s s₁ (n - 3) ^ C *
              (b ^ p * (Group.blackburnSeq s s₁ (n - 3) ^ C)⁻¹) by
              rw [Subgroup.mem_center_iff.mp hcong, inv_mul_cancel_right],
            commutatorElement_mul_right_of_mem_center hcong,
            commutatorElement_zpow_right_of_mem_center hcomm_Z C]
        have hcomm_s1_b : ⁅s₁, b⁆ ∈ M (i + 2) := by
          change ⁅s₁, b⁆ ∈ Group.maximalClassSeries G (i + 2)
          rw [Group.maximalClassSeries_add_two, show i + 1 = (i - 1) + 2 by omega]
          exact hG.commutator_firstTwoStepCentralizer_lowerCentralSeries_le hp_odd hcard (by omega)
            (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ n - 4)
            (Subgroup.commutator_mem_commutator hs₁ (hu (i - 1) (by omega) (by omega)).1)
        obtain ⟨c, hc, hhp⟩ := Group.exists_commutator_pow_hallPetrescu s₁ b p
        let K : Subgroup G := Subgroup.closure ({⁅s₁, b⁆, b⁻¹} : Set G)
        have hK_le : K ≤ M i := by
          rw [Subgroup.closure_le]; rintro g (rfl | rfl)
          · exact Group.maximalClassSeries_antitone G (by omega) hcomm_s1_b
          · exact inv_mem hb_mem
        have hK_lcs : ∀ m : ℕ, 1 ≤ m → K.lowerCentralSeries m ≤ M (i + 2 + m * i) := fun m hm ↦ by
          induction m, hm using Nat.le_induction with
          | base =>
            rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, one_mul]
            exact Subgroup.commutator_closure_pair_le_of_normal
              (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega)
                (Subgroup.commutator_mem_commutator hcomm_s1_b (inv_mem hb_mem)))
          | succ m hm ih =>
            rw [Subgroup.lowerCentralSeries_succ]
            simpa [M, add_mul, one_mul, Nat.add_assoc] using (Subgroup.commutator_mono ih
              hK_le).trans (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega))
        have hprod_one : ((List.range' 2 (p - 1)).map fun r ↦ c r ^ p.choose r).prod = 1 := by
          refine List.prod_eq_one fun g hg ↦ ?_
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range'] at hr
          have hcr := hK_lcs (r - 1) (by omega) (hc r (by omega) (by omega))
          rcases eq_or_lt_of_le (by omega : r ≤ p) with rfl | hr_lt
          · have := Nat.mul_le_mul_left (r - 1) hi2
            rw [show M _ = ⊥ from hG.maximalClassSeries_eq_bot_of_ge hcard (by omega),
              Subgroup.mem_bot] at hcr; rw [hcr, one_pow]
          · obtain ⟨q, hq⟩ := hp.dvd_choose_self (by omega : r ≠ 0) hr_lt
            rw [hq, pow_mul, hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard (by omega)
              (by omega) (by omega : n - p + 1 ≤ i + 2 + (r - 1) * i) hcr, one_pow]
        have hcomm_one : ⁅s₁, Group.blackburnSeq s s₁ (n - 3)⁆ = 1 :=
          Subgroup.mem_bot.mp <| mem_of_pow_prime_mem_of_zpow_mem hp (N := ⊥) hC_ndvd
            (Subgroup.mem_bot.mpr <| congrArg Subtype.val <| pow_eq_one_of_natCard_eq
              hG.natCard_center (⟨_, hcomm_Z⟩ : ↥(Subgroup.center G)))
            (Subgroup.mem_bot.mpr <| by
              rw [← hlhs, hhp, hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard
                (by omega) (by omega) (by omega) hcomm_s1_b, hprod_one, mul_one])
        have hP1_le : Group.firstTwoStepCentralizer G ≤ Group.twoStepCentralizer G (n - 3) :=
          (eq_sup_zpowers_of_prime_card hp (Group.commutator_le_firstTwoStepCentralizer G) hs₁
            hs₁_not (by
              rw [hG.natCard_firstTwoStepCentralizer hcard (by omega), hG.natCard_commutator hcard,
                ← pow_succ', show n - 2 + 1 = n - 1 by omega])) ▸
          sup_le (Group.commutator_le_twoStepCentralizer G (n - 3)) (Subgroup.zpowers_le.mpr <|
            mem_twoStepCentralizer_of_commutator_mem_sup (hG.lowerCentralSeries_eq_sup_zpowers hcard
              (by omega) (by omega) (hu (n - 3) (by omega) (by omega)).1
              (hu (n - 3) (by omega) (by omega)).2)
              (by rw [← commutatorElement_inv, hcomm_one, inv_one]; exact one_mem _))
        refine (Subgroup.eq_of_le_of_card_ge hP1_le ?_).symm
        rw [hG.natCard_twoStepCentralizer hcard (by omega) (by omega) le_rfl,
          hG.natCard_firstTwoStepCentralizer hcard (by omega)]
      · exact hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard (by omega) hk1
          (by omega)
    · exact hG.degreeOfCommutativity_pos_of_odd hcard (by omega) hodd

/-- **Non-exceptionality for $n > p + 1$** (Leedham-Green--McKay, Theorem 3.3.5): no
maximal-class $p$-group of order $p^n$ with $p + 1 < n$ is exceptional. -/
theorem not_isExceptional_of_gt_add_one (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : p + 1 < n) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p G :=
  (hG.degreeOfCommutativity_pos_iff_not_exceptional hcard (by
    have := Fact.out (p := p.Prime); have := this.two_le; omega)).mp
    (hG.degreeOfCommutativity_pos_of_gt_add_one hcard hn)

/-! ### 4. First $\Omega$-Subgroup of $G_1$ (Leedham-Green--McKay, Corollary 3.3.4(i)) -/

/-- In every maximal-class $2$-group of order $2^n$ ($n \ge 4$), the first two-step centralizer
$G_1$ is cyclic (of index $2$). -/
theorem isCyclic_firstTwoStepCentralizer_two (hG : IsMaximalClassPGroup 2 G) {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hn : 4 ≤ n) :
    IsCyclic ↥(Group.firstTwoStepCentralizer G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Finite G := hG.finite
  obtain ⟨A, hA_cyc, hA_idx⟩ := hG.exists_isCyclic_index_eq_two
  have : A.Normal := Subgroup.normal_of_index_eq_two hA_idx
  have : IsCyclic (G ⧸ A) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hA_idx])
  have hC_le_A : commutator G ≤ A := commutator_le_of_quotient_comm inferInstance
  have hA_comm : IsMulCommutative ↥A := inferInstance
  have hA_le : A ≤ Group.firstTwoStepCentralizer G := by
    rw [Group.le_firstTwoStepCentralizer_iff, Subgroup.top_lowerCentralSeries_one]
    exact ((Subgroup.commutator_mono le_rfl hC_le_A).trans_eq
      (eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun a ha b hb ↦ Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_commute.mpr
          (congrArg Subtype.val (hA_comm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)))))).trans bot_le
  have hA_card : Nat.card ↥A = 2 ^ (n - 1) := by
    have hmul := Subgroup.card_mul_index A
    rw [hcard, hA_idx, show 2 ^ n = 2 ^ (n - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
  rwa [← Subgroup.eq_of_le_of_card_ge hA_le
    (by rw [hG.natCard_firstTwoStepCentralizer hcard hn, hA_card])]

/-- **Leedham-Green--McKay, Corollary 3.3.4(i)**: for every prime $p$ and maximal-class $p$-group
$G$ of order $p^n$ with $p + 1 < n$,
$$\Omega_1(G_1) = G_{n - p + 1}.$$ -/
theorem ohm_one_firstTwoStepCentralizer (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : p + 1 < n) :
    (Group.firstTwoStepCentralizer G).ohm p 1 = Group.maximalClassSeries G (n - p + 1) := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  let M := Group.maximalClassSeries G
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · have hn4 : 4 ≤ n := by omega
    rw [show n - 2 + 1 = n - 1 by omega, hG.maximalClassSeries_pred_eq_center hcard]
    have hZ_le : Subgroup.center G ≤ (Group.firstTwoStepCentralizer G).ohm 2 1 := fun z hz ↦
      Subgroup.mem_ohm_of_pow_eq_one
        (Group.maximalClassSeries_one G ▸ Group.maximalClassSeries_antitone G (by omega : 1 ≤ n - 1)
          (by rwa [hG.maximalClassSeries_pred_eq_center hcard]))
        ((pow_one 2).symm ▸ congrArg Subtype.val
          (pow_eq_one_of_natCard_eq hG.natCard_center (⟨z, hz⟩ : ↥(Subgroup.center G))))
    obtain ⟨g, hg⟩ := hG.isCyclic_firstTwoStepCentralizer_two hcard hn4
    have hg_ord : orderOf g = 2 ^ (n - 1) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, hG.natCard_firstTwoStepCentralizer hcard hn4]
    let g0 : G := (g : G) ^ (2 ^ (n - 2))
    have hohm_le : (Group.firstTwoStepCentralizer G).ohm 2 1 ≤ Subgroup.zpowers g0 := by
      rw [Subgroup.ohm_le_iff]; intro x hx hxp; rw [pow_one] at hxp
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩; dsimp only at hk
      have hgk : g ^ (k * 2) = 1 := Subtype.ext (by
        rw [zpow_mul, hk, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; exact hxp)
      have hdvd : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ 2 * k := by
        rw [← hg_ord, mul_comm]; exact orderOf_dvd_iff_zpow_eq_one.mpr hgk
      rw [show ((2 ^ (n - 1) : ℕ) : ℤ) = 2 * ((2 ^ (n - 2) : ℕ) : ℤ) by
        norm_cast; rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]] at hdvd
      obtain ⟨m, rfl⟩ := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
      refine ⟨m, ?_⟩
      have hx_eq : x = (g : G) ^ (((2 ^ (n - 2) : ℕ) : ℤ) * m) := by
        simpa [Subgroup.coe_zpow] using congrArg Subtype.val hk.symm
      change g0 ^ m = x; rw [hx_eq, zpow_mul, zpow_natCast]
    have hg0_ord : orderOf g0 = 2 := by
      have h1 : orderOf (g ^ (2 ^ (n - 2))) = 2 := by
        rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
          show 2 ^ (n - 1) = 2 ^ (n - 2) * 2 by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega],
          Nat.mul_div_cancel_left _ (by positivity)]
      rwa [← Subgroup.orderOf_coe, Subgroup.coe_pow] at h1
    exact (Subgroup.eq_of_le_of_card_ge hZ_le <| by
      rw [hG.natCard_center]
      exact (Subgroup.card_le_of_le hohm_le).trans_eq (by rw [Nat.card_zpowers, hg0_ord])).symm
  · have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
    have hpos := hG.degreeOfCommutativity_pos_of_gt_add_one hcard hn
    have hall := (hG.not_isExceptional_iff_twoStepCentralizer_eq hcard (by omega)).mp
      (hG.not_isExceptional_of_gt_add_one hcard hn)
    refine le_antisymm ?_ (fun x hx ↦ Subgroup.mem_ohm_of_pow_eq_one
      (Group.maximalClassSeries_one G ▸
        Group.maximalClassSeries_antitone G (by omega : 1 ≤ n - p + 1) hx)
      ((pow_one p).symm ▸ hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard (by omega)
        (by omega) le_rfl hx))
    rw [Subgroup.ohm_le_iff]; intro x hx hxp; rw [pow_one] at hxp; by_contra hx_not
    obtain ⟨i, hi1, hi_lt, hxi, hxi_not⟩ := exists_mem_notMem_succ (F := M)
      (by omega : 1 ≤ n - p + 1) (by rwa [show M 1 = Group.firstTwoStepCentralizer G from
        Group.maximalClassSeries_one G]) hx_not
    obtain ⟨C, hC_ndvd, hC⟩ := Group.exists_hallPetrescu_leading_term.{u} p
    obtain ⟨s, _, _, _, _, hs1, hs2, _, _⟩ :=
      hG.exists_blackburn_generators hp_odd hcard (by omega)
    have hbb_step : ∀ {j : ℕ} {a : G}, 1 ≤ j → j ≤ n - p → a ∈ M j → a ∉ M (j + 1) →
        ∀ k : ℕ, k ≤ p - 1 → Group.blackburnSeq s a k ∈ M (j + k) ∧
          Group.blackburnSeq s a k ∉ M (j + k + 1) := by
      intro j a hj1 hjn ha ha_not k hk; induction k with
      | zero => simpa [Group.blackburnSeq_zero] using ⟨ha, ha_not⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih (by omega); rw [Group.blackburnSeq_succ]
        refine ⟨?_, ?_⟩
        · change ⁅_, s⁆ ∈ Group.maximalClassSeries G (j + (k + 1))
          rw [show j + (k + 1) = (j + k) + 1 by omega,
            ← hG.commutator_maximalClassSeries_top (by omega)]
          exact Subgroup.commutator_mem_commutator h1 (Subgroup.mem_top s)
        · simpa [M, show j + k + 2 = j + (k + 1) + 1 by omega] using
            hG.commutator_notMem_maximalClassSeries_of_mem_notMem hp_odd hcard (by omega)
              hs1 hs2 (by omega : 1 ≤ j + k) (by omega : j + k ≤ n - 2) h1 h2
    have hnot_zpow : ∀ {m : ℕ} {y : G}, 2 ≤ m → m ≤ n - 1 → y ∈ M m → y ∉ M (m + 1) →
        y ^ C ∉ M (m + 1) := fun {m y} hm2 _ hy hy_not hyC ↦
      hy_not (mem_of_pow_prime_mem_of_zpow_mem hp hC_ndvd
        (Group.maximalClassSeries_antitone G (by omega : m + 1 ≤ m + p - 1)
          (hG.pow_prime_mem_maximalClassSeries hp_odd hcard (by omega) hm2 hy)) hyC)
    by_cases hi_eq : i < n - p
    · obtain ⟨hy_mem, hy_not⟩ := hbb_step hi1 (by omega) hxi hxi_not (p - 1) le_rfl
      have hcomm_ab : ∀ a b, 1 ≤ a → 1 ≤ b → ⁅M (i + a - 1), M (i + b - 1)⁆ ≤ M (i + a + b) :=
        fun a b ha hb ↦ by
          rcases eq_or_lt_of_le hi1 with rfl | hi2
          · simpa [M, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard (by omega)
                hpos ha hb
          · exact (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega)).trans
              (Group.maximalClassSeries_antitone G (by omega))
      have hZ_le : Subgroup.center G ≤ M (i + p) :=
        hG.maximalClassSeries_pred_eq_center hcard ▸ Group.maximalClassSeries_antitone G (by omega)
      have hsx1 : s * x ∉ Group.firstTwoStepCentralizer G := fun h ↦ hs1 <| by
        simpa [mul_inv_cancel_right] using mul_mem h (inv_mem hx)
      have hsx2 : s * x ∉ Group.twoStepCentralizer G (n - 3) := by
        rwa [hall (n - 3) (by omega) le_rfl]
      have hmem := hG.pow_prime_mul_blackburnSeq_inv_mem hp_odd hcard hn
        (fun s' x' W ↦ hC s' x' W) hi1 hcomm_ab hxi (mul_mem (hZ_le
          (hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard (by omega) hs1 hs2))
          (inv_mem (hZ_le (hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard
            (by omega) hsx1 hsx2))))
      rw [hxp, one_mul, inv_mem_iff] at hmem
      exact hnot_zpow (by omega : 2 ≤ i + (p - 1)) (by omega) hy_mem hy_not
        (by rwa [show i + (p - 1) + 1 = i + p by omega])
    · have hi_val : i = n - p := by omega
      subst hi_val; have hi2 : 2 ≤ n - p := by omega
      obtain ⟨u, hu, hu_not⟩ :=
        hG.exists_maximalClassSeries_diff hcard (by omega) (j := n - p - 1) (by omega)
      set x0 : G := ⁅s⁻¹, u⁻¹⁆
      have hx0_mem : x0 ∈ M (n - p) := by
        change x0 ∈ Group.maximalClassSeries G (n - p)
        rw [show n - p = (n - p - 1) + 1 by omega,
          ← hG.commutator_maximalClassSeries_top (by omega), Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s⁻¹) (inv_mem hu)
      have hx0_not : x0 ∉ M (n - p + 1) := by
        have hnot := hG.commutator_notMem_maximalClassSeries_of_mem_notMem hp_odd hcard (by omega)
          (fun h ↦ hs1 (inv_mem_iff.mp h)) (fun h ↦ hs2 (inv_mem_iff.mp h))
          (by omega : 1 ≤ n - p - 1) (by omega) (inv_mem hu) (fun h ↦ hu_not (inv_mem_iff.mp h))
        rw [show n - p - 1 + 2 = n - p + 1 by omega] at hnot
        exact fun hmem ↦ hnot (by rw [← commutatorElement_inv]; exact inv_mem hmem)
      have hx0_pow : x0 ^ p = Group.blackburnSeq s x0 (p - 1) ^ C := by
        have hsp_Z := hG.pow_prime_mem_center_of_notMem_twoStepCentralizer hp_odd hcard
          (by omega) hs1 hs2
        have hsx0_p : (s * x0) ^ p = s ^ p := by
          rw [show s * x0 = MulAut.conj u⁻¹ s by
              simp only [x0, MulAut.conj_apply, commutatorElement_def]; group,
            ← map_pow, MulAut.conj_apply, Subgroup.mem_center_iff.mp hsp_Z u⁻¹,
            mul_inv_cancel_right]
        have hmem := hG.pow_prime_mul_blackburnSeq_inv_mem hp_odd hcard hn
          (fun s' x' W ↦ hC s' x' W) (by omega)
          (fun a b ha hb ↦ (Group.commutator_maximalClassSeries_le_add G (by omega)
            (by omega)).trans (Group.maximalClassSeries_antitone G (by omega)))
          (s := s) hx0_mem (by rw [hsx0_p, mul_inv_cancel]; exact one_mem _)
        rw [hG.maximalClassSeries_eq_bot_of_ge hcard (by omega), Subgroup.mem_bot] at hmem
        exact eq_of_mul_inv_eq_one hmem
      obtain ⟨hy_mem, hy_not⟩ := hbb_step (by omega) le_rfl hx0_mem hx0_not (p - 1) le_rfl
      have hx0_p_ne : x0 ^ p ≠ 1 := fun h1 ↦ hnot_zpow (by omega : 2 ≤ n - p + (p - 1)) (by omega)
        hy_mem hy_not (by
          rw [show n - p + (p - 1) + 1 = n by omega, ← hx0_pow, h1]; exact one_mem _)
      have hx0_p_Z : x0 ^ p ∈ Subgroup.center G := by
        rw [← hG.maximalClassSeries_pred_eq_center hcard, show n - 1 = n - p + p - 1 by omega]
        exact hG.pow_prime_mem_maximalClassSeries hp_odd hcard (by omega) hi2 hx0_mem
      have hGi_lcs : ∀ k : ℕ, 1 ≤ k →
          (M (n - p)).lowerCentralSeries k ≤ M ((k + 1) * (n - p)) := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base =>
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
            show 1 + 1 = 2 by rfl, two_mul]
          exact Group.commutator_maximalClassSeries_le_add G (by omega) (by omega)
        | succ k hk ih =>
          rw [Subgroup.lowerCentralSeries_succ]
          have : 2 * (n - p) ≤ (k + 1) * (n - p) := Nat.mul_le_mul_right (n - p) (by omega)
          simpa [M, add_mul, one_mul] using (Subgroup.commutator_mono ih le_rfl).trans
            (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega))
      have hGi_mul : ∀ a ∈ M (n - p), ∀ b ∈ M (n - p), (a * b) ^ p = a ^ p * b ^ p :=
        fun a ha b hb ↦ pow_prime_mul_of_lowerCentralSeries_exp (p := p)
          (fun k hk2 hkp z hz ↦ hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard
            (by omega) (by omega) le_rfl (Group.maximalClassSeries_antitone G
              (by have := Nat.mul_le_mul_right (n - p) hk2; omega : n - p + 1 ≤ k * (n - p))
              (by simpa [show k - 1 + 1 = k by omega] using hGi_lcs (k - 1) (by omega) hz)))
          (le_bot_iff.mp <| by
            have h1 := Nat.mul_le_mul_left (p - 1) hi2
            have h2 : p * (n - p) = (p - 1) * (n - p) + (n - p) := by
              rw [← add_one_mul, Nat.sub_add_cancel hp.one_le]
            exact (hG.maximalClassSeries_eq_bot_of_ge hcard (i := p * (n - p)) (by omega)) ▸
              (show p - 1 + 1 = p by omega) ▸ hGi_lcs (p - 1) (by omega)) ha hb
      have hGi_sup := eq_sup_zpowers_of_prime_card hp
        (Group.maximalClassSeries_antitone G (Nat.le_succ _)) hx0_mem hx0_not (by
          rw [hG.natCard_maximalClassSeries hcard (by omega) (by omega),
            hG.natCard_maximalClassSeries hcard (by omega) (by omega), ← pow_succ',
            show n - (n - p + 1) + 1 = n - (n - p) by omega])
      have hxi' : x ∈ Group.maximalClassSeries G (n - p) := hxi
      obtain ⟨r, hy_mem_N1⟩ := exists_zpow_inv_mem_of_mem_sup (hGi_sup ▸ hxi')
      have hr_ndvd : ¬ (p : ℤ) ∣ r := fun ⟨q, hq⟩ ↦ hxi_not <| by
        subst hq; rw [show x = (x * (x0 ^ ((p : ℤ) * q))⁻¹) * x0 ^ ((p : ℤ) * q) by group]
        exact mul_mem hy_mem_N1 (by
          rw [zpow_mul, zpow_natCast]
          exact zpow_mem (Group.maximalClassSeries_antitone G (by omega : n - p + 1 ≤ n - 1)
            (by rwa [hG.maximalClassSeries_pred_eq_center hcard])) q)
      have hpow_eq : (x0 ^ p) ^ r = 1 := by
        have h1 : x ^ p = (x * (x0 ^ r)⁻¹) ^ p * (x0 ^ r) ^ p := by
          conv_lhs => rw [show x = (x * (x0 ^ r)⁻¹) * x0 ^ r by group]
          exact hGi_mul _ (Group.maximalClassSeries_antitone G (Nat.le_succ _) hy_mem_N1)
            _ (zpow_mem hx0_mem r)
        rw [hxp, hG.pow_prime_eq_one_of_mem_maximalClassSeries hp_odd hcard (by omega)
          (by omega) le_rfl hy_mem_N1, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast] at h1
        exact h1.symm
      exact hx0_p_ne <| Subgroup.mem_bot.mp <| mem_of_pow_prime_mem_of_zpow_mem hp (N := ⊥) hr_ndvd
        (Subgroup.mem_bot.mpr <| congrArg Subtype.val <| pow_eq_one_of_natCard_eq hG.natCard_center
          (⟨x0 ^ p, hx0_p_Z⟩ : ↥(Subgroup.center G)))
        (Subgroup.mem_bot.mpr hpow_eq)

/-- Equivalent `lowerCentralSeries` form of Leedham-Green--McKay, Corollary 3.3.4(i): for every
prime $p$ and maximal-class $p$-group $G$ of order $p^n$ with $p + 1 < n$,
$\Omega_1(G_1) = \gamma_{n - p}(G)$ (`0`-indexed). -/
theorem ohm_one_firstTwoStepCentralizer_eq_lowerCentralSeries (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : p + 1 < n) :
    (Group.firstTwoStepCentralizer G).ohm p 1 = (⊤ : Subgroup G).lowerCentralSeries (n - p) := by
  rw [hG.ohm_one_firstTwoStepCentralizer hcard hn,
    show n - p + 1 = (n - p - 1) + 2 by omega, Group.maximalClassSeries_add_two,
    show n - p - 1 + 1 = n - p by omega]

end

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for $p = 2$: on the dihedral group $D_{2^m}$ ($m \ge 3$) of order
$2^{m+1}$, $\Omega_1(G_1) = Z(D_{2^m})$. -/
theorem ohm_one_firstTwoStepCentralizer_dihedralGroup_two_pow {m : ℕ} (hm : 3 ≤ m) :
    (Group.firstTwoStepCentralizer (DihedralGroup (2 ^ m))).ohm 2 1 =
      Subgroup.center (DihedralGroup (2 ^ m)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) :=
    isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega)
  have hcard : Nat.card (DihedralGroup (2 ^ m)) = 2 ^ (m + 1) := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card, pow_succ']
  rw [hG.ohm_one_firstTwoStepCentralizer hcard (by omega),
    show m + 1 - 2 + 1 = m + 1 - 1 by omega, hG.maximalClassSeries_pred_eq_center hcard]

/-- Concrete witness on $D_8$ ($p = 2$, $n = 4 > 3$):
$\Omega_1(G_1) = G_3 = Z(D_8)$. -/
theorem ohm_one_firstTwoStepCentralizer_dihedralGroup_eight :
    (Group.firstTwoStepCentralizer (DihedralGroup 8)).ohm 2 1 =
      Subgroup.center (DihedralGroup 8) :=
  ohm_one_firstTwoStepCentralizer_dihedralGroup_two_pow (m := 3) le_rfl

end IsMaximalClassPGroup

end
