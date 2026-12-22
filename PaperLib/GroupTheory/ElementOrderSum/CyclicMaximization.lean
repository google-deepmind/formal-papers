module

public import PaperLib.GroupTheory.ElementOrderSum.Basic

import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.Positivity

/-!
# Cyclic Maximization, Sylow Quotient Bounds, and Semidirect Formulas for Element-Order Sums

The Amiri--Jafarian Amiri--Isaacs cyclic maximization theorem ($\psi(G) \le \psi(C_{|G|})$, with
equality if and only if $G$ is cyclic), the cyclic normal Sylow quotient inequality (Isaacs), the
Herzog--Longobardi--Maj semidirect-product formula for cyclic normal $p$-subgroups, and general
odd-order proper-subgroup ratio bounds.

## Main declarations

* `Subgroup.exists_isCyclic_normal_sylow_of_isCyclic_of_index_lt`: a cyclic subgroup of index
  strictly less than a prime $p$ contains a cyclic normal Sylow $p$-subgroup.
* `Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup`,
  `Group.normalizedElementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup`,
  `Monoid.elementOrderSum_eq_of_isCyclic_isPGroup_semidirect`,
  `Group.normalizedElementOrderSum_eq_of_isCyclic_isPGroup_semidirect`: exact semidirect-product
  formulas for $\psi(G)$ and $\psi'(G)$ when $G = P \rtimes H$ with $P \unlhd G$ a cyclic
  $p$-subgroup and $\gcd(p, |H|) = 1$.
* `Sylow.elementOrderSum_le_mul_quotient`, `Sylow.elementOrderSum_eq_mul_quotient_iff_le_center`,
  `Sylow.normalizedElementOrderSum_le_quotient`,
  `Sylow.normalizedElementOrderSum_eq_quotient_iff_le_center`: cyclic normal Sylow quotient bounds
  with exact centrality characterization of equality.
* `Monoid.elementOrderSum_le_cyclicElementOrderSum`,
  `Monoid.elementOrderSum_eq_cyclicElementOrderSum_iff`, `Group.normalizedElementOrderSum_le_one`,
  `Group.normalizedElementOrderSum_eq_one_iff`,
  `Group.normalizedElementOrderSum_eq_one_iff_nonempty_mulEquiv`,
  `Group.isGreatest_normalizedElementOrderSum_of_card`: Amiri--Jafarian Amiri--Isaacs cyclic
  maximization theorem.
* `Monoid.seven_mul_elementOrderSum_subgroup_le_of_odd_card`,
  `Monoid.elementOrderSum_subgroup_div_cyclicElementOrderSum_le_of_odd_card`,
  `Monoid.elementOrderSum_subgroup_prod_div_le_or_le_one_div_seven`: general odd-order
  proper-subgroup $1/7$ bound and coprime direct-product subgroup ratio dichotomy.
-/

@[expose] public section

/-! ### Cyclic Subgroups of Small Index and Normal Sylow Subgroups -/

section SmallIndexSylow

/-- A cyclic subgroup $C \le G$ of a finite group $G$ whose index is strictly less than a prime $p$
contains a cyclic normal Sylow $p$-subgroup of $G$. -/
theorem Subgroup.exists_isCyclic_normal_sylow_of_isCyclic_of_index_lt {G : Type*} [Group G]
    [Finite G] {p : ℕ} [Fact p.Prime] {C : Subgroup G} [IsCyclic C] (hlt : C.index < p) :
    ∃ P : Sylow p G, (P : Subgroup G) ≤ C ∧ IsCyclic P ∧ (P : Subgroup G).Normal := by
  let Q : Sylow p C := Sylow.nonempty.some
  let P₀ : Subgroup G := Q.toSubgroup.map C.subtype
  have hP₀_le : P₀ ≤ C := Subgroup.map_subtype_le Q.toSubgroup
  have hC_pos : 0 < C.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  have hP₀_ndvd : ¬ p ∣ P₀.index := by
    rw [Subgroup.index_map_subtype Q.toSubgroup]
    exact (Fact.out : p.Prime).not_dvd_mul Q.not_dvd_index (Nat.not_dvd_of_pos_of_lt hC_pos hlt)
  let P : Sylow p G := (Q.isPGroup.map C.subtype).toSylow hP₀_ndvd
  have hP_le : (P : Subgroup G) ≤ C := hP₀_le
  have hP_cyc : IsCyclic P :=
    isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hP_le)
      (Subgroup.subgroupOfEquivOfLe hP_le).surjective
  have hC_norm : C ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    let _ : CommGroup C := ‹IsCyclic C›.commGroup
    intro c hc x hx; exact congrArg Subtype.val (mul_comm (⟨x, hP_le hx⟩ : C) ⟨c, hc⟩)
  have hcard_lt : Nat.card (Sylow p G) < p := by
    rw [P.card_eq_index_normalizer]
    exact lt_of_le_of_lt (Nat.le_of_dvd hC_pos (Subgroup.index_dvd_of_le hC_norm)) hlt
  have hcard_eq : Nat.card (Sylow p G) = 1 := by
    have hmod := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hcard_lt, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hmod
  have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hcard_eq.le
  exact ⟨P, hP_le, hP_cyc, P.normal_of_subsingleton⟩

end SmallIndexSylow

/-! ### Coset Order-Sum Identity and Semidirect-Product Formulas -/

section CosetAndSemidirect

private lemma inv_mul_pow_mul {G : Type*} [Group G] (y a : G) (s : ℕ) :
    y⁻¹ * a ^ s * y = (y⁻¹ * a * y) ^ s := by
  induction s with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; group

private lemma orderOf_quotientMk_eq_of_isPGroup_coprime {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P : Subgroup G} [P.Normal] (hp : p.Prime) (hP : IsPGroup p P) {y : G}
    (hcop : p.Coprime (orderOf y)) :
    orderOf (QuotientGroup.mk' P y) = orderOf y := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine Nat.dvd_antisymm (orderOf_map_dvd (QuotientGroup.mk' P) y) ?_
  have hmem : y ^ orderOf (QuotientGroup.mk' P y) ∈ P := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' P (y ^ orderOf (QuotientGroup.mk' P y)) = 1
    rw [map_pow, pow_orderOf_eq_one]
  exact orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hcop.pow_left k)
    (by simpa [hk] using orderOf_dvd_natCard (⟨y ^ orderOf (QuotientGroup.mk' P y), hmem⟩ : P))
    (by rw [orderOf_pow]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))

private lemma mul_pow_eq_of_conj_eq_pow {G : Type*} [Group G] {y a : G} {r : ℕ}
    (hconj : y⁻¹ * a * y = a ^ r) (m : ℕ) :
    (y * a) ^ m = y ^ m * a ^ (∑ i ∈ Finset.range m, r ^ i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hcomm_pow : ∀ s : ℕ, a ^ s * y = y * a ^ (r * s) := fun s ↦ by
      calc a ^ s * y = y * (y⁻¹ * a ^ s * y) := by group
        _ = y * a ^ (r * s) := by rw [inv_mul_pow_mul, hconj, ← pow_mul]
    calc (y * a) ^ (k + 1) = y ^ k * (a ^ (∑ i ∈ Finset.range k, r ^ i) * y) * a := by
          rw [pow_succ, ih]; group
      _ = (y ^ k * y) * (a ^ (r * ∑ i ∈ Finset.range k, r ^ i) * a) := by rw [hcomm_pow]; group
      _ = y ^ (k + 1) * a ^ (∑ i ∈ Finset.range (k + 1), r ^ i) := by
          rw [← pow_succ, ← pow_succ, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
          simp [pow_succ']

private lemma sub_one_mul_geom_sum (r m : ℕ) (hr1 : 1 ≤ r) :
    (r - 1) * (∑ i ∈ Finset.range m, r ^ i) = r ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Nat.one_le_pow k r (by omega); have h2 := Nat.one_le_pow (k + 1) r (by omega)
    zify [hr1, h1, h2]; ring

private lemma modEq_one_pow_of_modEq_one_prime {p r m k : ℕ} (hp : p.Prime)
    (hcop : p.Coprime m) (hr1 : 1 ≤ r) (hmodp : r ≡ 1 [MOD p]) (hmodpk : r ^ m ≡ 1 [MOD p ^ k]) :
    r ≡ 1 [MOD p ^ k] := by
  have hsum_mod : ∀ t : ℕ, ∑ i ∈ Finset.range t, r ^ i ≡ t [MOD p] := fun t ↦ by
    induction t with
    | zero => simp [Nat.ModEq]
    | succ j ih => rw [Finset.sum_range_succ]; simpa using ih.add (hmodp.pow j)
  have hcop_sum : p.Coprime (∑ i ∈ Finset.range m, r ^ i) :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (Nat.modEq_zero_iff_dvd.mp ((hsum_mod m).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))))
  exact ((Nat.modEq_iff_dvd' hr1).mpr ((hcop_sum.pow_left k).dvd_of_dvd_mul_right (by
    rw [sub_one_mul_geom_sum r m hr1]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m r (by omega))).mp hmodpk.symm))).symm

private lemma sum_orderOf_mul_of_mem_centralizer {G : Type*} [Group G]
    {p : ℕ} {P : Subgroup G} [Fintype P] (hP : IsPGroup p P) {y : G}
    (hcop : p.Coprime (orderOf y)) (hy : y ∈ Subgroup.centralizer (P : Set G)) :
    ∑ a : P, orderOf (y * (a : G)) = orderOf y * Monoid.elementOrderSum P := by
  rw [Monoid.elementOrderSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomm : Commute y (a : G) := (hy (a : G) a.property).symm
  obtain ⟨k, hk⟩ := hP a
  have ha_dvd : orderOf (a : G) ∣ p ^ k := by
    rw [Subgroup.orderOf_coe]; exact orderOf_dvd_of_pow_eq_one hk
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime
    ((hcop.symm.pow_right k).coprime_dvd_right ha_dvd), Subgroup.orderOf_coe]

private lemma sum_orderOf_mul_of_not_mem_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P : Subgroup G} [Fintype P] [P.Normal] [IsCyclic P] (hp : p.Prime) (hP : IsPGroup p P)
    {y : G} (hcop : p.Coprime (orderOf y)) (hy : y ∉ Subgroup.centralizer (P : Set G)) :
    ∑ a : P, orderOf (y * (a : G)) = Nat.card P * orderOf y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    have : Subsingleton P :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hk, (by omega : k = 0), pow_zero])
    exact hy fun a ha ↦ by
      have ha1 : a = 1 := congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : P) 1); simp [ha1]
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic P›
  have hg_ord : orderOf (g : G) = p ^ k := by rw [Subgroup.orderOf_coe, hg, hk]
  have hg_gen : ∀ a : P, ∃ s : ℕ, (g : G) ^ s = (a : G) := fun a ↦ by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hg])
    obtain ⟨z, hz⟩ : a ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top a
    dsimp only at hz
    have hpos : (0 : ℤ) < (orderOf g : ℤ) := Nat.cast_pos.mpr (orderOf_pos g)
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    have hz' : g ^ (z % (orderOf g : ℤ)).toNat = a := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), zpow_mod_orderOf, hz]
    exact_mod_cast congrArg Subtype.val hz'
  obtain ⟨r, hr⟩ :=
      hg_gen ⟨y⁻¹ * (g : G) * y, by simpa using ‹P.Normal›.conj_mem' (g : G) g.property y⟩
  dsimp only at hr
  have hconj_all : ∀ a : P, y⁻¹ * (a : G) * y = (a : G) ^ r := fun a ↦ by
    obtain ⟨s, hs⟩ := hg_gen a
    rw [← hs, inv_mul_pow_mul, ← hr, ← pow_mul, mul_comm, pow_mul]
  have hconj_iter : ∀ j : ℕ, (y ^ j)⁻¹ * (g : G) * y ^ j = (g : G) ^ (r ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (y ^ (j + 1))⁻¹ * (g : G) * y ^ (j + 1)
            = y⁻¹ * ((y ^ j)⁻¹ * (g : G) * y ^ j) * y := by rw [pow_succ, mul_inv_rev]; group
        _ = (y⁻¹ * (g : G) * y) ^ (r ^ j) := by rw [ih, inv_mul_pow_mul]
        _ = (g : G) ^ (r ^ (j + 1)) := by rw [← hr, ← pow_mul, pow_succ']
  set m := orderOf y
  have hrm_mod : r ^ m ≡ 1 [MOD p ^ k] := by
    have h1 : (g : G) ^ (r ^ m) = (g : G) ^ 1 := by
      rw [← hconj_iter m, pow_orderOf_eq_one]; simp
    rwa [pow_eq_pow_iff_modEq, hg_ord] at h1
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    rw [(by omega : r = 0), zero_pow (orderOf_pos y).ne', Nat.ModEq, Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p ^ k)] at hrm_mod; omega
  have hr_nmodpk : ¬ r ≡ 1 [MOD p ^ k] := fun hmodpk ↦ hy fun a ha ↦ by
    have ha_ord : orderOf a ∣ p ^ k := by
      have h1 := orderOf_dvd_natCard (⟨a, ha⟩ : P); rwa [← Subgroup.orderOf_coe, hk] at h1
    have har : a ^ r = a := by simpa using pow_eq_pow_iff_modEq.mpr (hmodpk.of_dvd ha_ord)
    have h1 : y⁻¹ * a * y = a := by simpa [har] using hconj_all ⟨a, ha⟩
    calc a * y = y * (y⁻¹ * a * y) := by group
      _ = y * a := by rw [h1]
  have hcop_r1 : p.Coprime (r - 1) := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hr_nmodpk (modEq_one_pow_of_modEq_one_prime hp hcop hr1
      ((Nat.modEq_iff_dvd' hr1).mpr hdvd).symm hrm_mod)
  have hpk_dvd_sum : p ^ k ∣ ∑ i ∈ Finset.range m, r ^ i :=
    (hcop_r1.pow_left k).dvd_of_dvd_mul_left (by
      rw [sub_one_mul_geom_sum r m hr1]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m r (by omega))).mp hrm_mod.symm)
  have hord_eq : ∀ a : P, orderOf (y * (a : G)) = m := fun a ↦ Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by
      rw [mul_pow_eq_of_conj_eq_pow (hconj_all a) m, pow_orderOf_eq_one, one_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans
        (by have h1 := orderOf_dvd_natCard a; rwa [← Subgroup.orderOf_coe, hk] at h1)
        hpk_dvd_sum)))
    (by
      have ha1 : QuotientGroup.mk' P (a : G) = 1 :=
          (QuotientGroup.eq_one_iff (a : G)).mpr a.property
      have hq : QuotientGroup.mk' P (y * (a : G)) = QuotientGroup.mk' P y := by
        rw [map_mul, ha1, mul_one]
      have hdvd := orderOf_map_dvd (QuotientGroup.mk' P) (y * (a : G))
      rwa [hq, orderOf_quotientMk_eq_of_isPGroup_coprime hp hP hcop] at hdvd)
  simp_rw [hord_eq]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

private lemma sum_subgroup_filter_eq_elementOrderSum_inf {G : Type*} [Group G] [Finite G]
    (K H : Subgroup G) [Fintype H] [DecidablePred (fun y : H ↦ (y : G) ∈ K)] :
    ∑ y ∈ Finset.univ.filter (fun y : H ↦ (y : G) ∈ K), orderOf y =
      Monoid.elementOrderSum ↥(K ⊓ H) := by
  let _ := Fintype.ofFinite ↥(K ⊓ H)
  rw [Monoid.elementOrderSum_eq_sum]
  refine Finset.sum_bij (fun y hy ↦ ⟨(y : G), (Finset.mem_filter.mp hy).2, y.property⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(K ⊓ H) → G) h))
    (fun z _ ↦ ⟨⟨(z : G), z.property.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property.1⟩,
        rfl⟩)
    (fun y hy ↦ by
      rw [← Subgroup.orderOf_coe (H := H) y,
        ← Subgroup.orderOf_coe (H := K ⊓ H) ⟨(y : G), (Finset.mem_filter.mp hy).2, y.property⟩])

/-- Exact semidirect-product formula for $\psi(G)$ when $P \unlhd G$ is a cyclic $p$-subgroup
with complement $H$ of order coprime to $p$. -/
theorem Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup {G : Type*} [Group G]
    [Finite G] {p : ℕ} {P H : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime)
    (hP : IsPGroup p P) (hcop : p.Coprime (Nat.card H)) (hcompl : P.IsComplement' H) :
    Monoid.elementOrderSum G =
      Nat.card P * Monoid.elementOrderSum H +
        (Monoid.elementOrderSum P - Nat.card P) *
          Monoid.elementOrderSum ↥(Subgroup.centralizer (P : Set G) ⊓ H) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; let _ := Fintype.ofFinite P
  let e : H × P ≃ G := Equiv.ofBijective (fun x : H × P ↦ (x.1 : G) * (x.2 : G)) hcompl.symm
  rw [Monoid.elementOrderSum_eq_sum,
    ← Fintype.sum_equiv e (fun x : H × P ↦ orderOf ((x.1 : G) * (x.2 : G)))
      (fun g : G ↦ orderOf g) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hle : Nat.card P ≤ Monoid.elementOrderSum P := Monoid.card_le_elementOrderSum P
  have hcoset : ∀ y : H, ∑ a : P, orderOf ((y : G) * (a : G)) =
      Nat.card P * orderOf y +
        if (y : G) ∈ Subgroup.centralizer (P : Set G) then
          (Monoid.elementOrderSum P - Nat.card P) * orderOf y
        else 0 := fun y ↦ by
    have hcop_y : p.Coprime (orderOf (y : G)) := by
      rw [Subgroup.orderOf_coe]; exact hcop.coprime_dvd_right (orderOf_dvd_natCard y)
    split_ifs with hy
    · rw [sum_orderOf_mul_of_mem_centralizer hP hcop_y hy, Subgroup.orderOf_coe, ← add_mul,
        Nat.add_sub_of_le hle, mul_comm]
    · rw [sum_orderOf_mul_of_not_mem_centralizer hp hP hcop_y hy, Subgroup.orderOf_coe, add_zero]
  dsimp only
  rw [Finset.sum_congr rfl fun y _ ↦ hcoset y, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Monoid.elementOrderSum_eq_sum, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_subgroup_filter_eq_elementOrderSum_inf]

/-- Rational semidirect-product formula for $\psi'(G)$ when $P \unlhd G$ is a cyclic $p$-subgroup
with complement $H$ of order coprime to $p$. -/
theorem Group.normalizedElementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup {G : Type*}
    [Group G] [Finite G] {p : ℕ} {P H : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime)
    (hP : IsPGroup p P) (hcop : p.Coprime (Nat.card H)) (hcompl : P.IsComplement' H) :
    Group.normalizedElementOrderSum G =
      ((Nat.card P : ℚ) / (Nat.cyclicElementOrderSum (Nat.card P) : ℚ)) *
        Group.normalizedElementOrderSum H +
      (1 - (Nat.card P : ℚ) / (Nat.cyclicElementOrderSum (Nat.card P) : ℚ)) *
        ((Monoid.elementOrderSum ↥(Subgroup.centralizer (P : Set G) ⊓ H) : ℚ) /
          (Nat.cyclicElementOrderSum (Nat.card H) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hcycG : Nat.cyclicElementOrderSum (Nat.card G) =
      Nat.cyclicElementOrderSum (Nat.card P) * Nat.cyclicElementOrderSum (Nat.card H) := by
    rw [← hcompl.card_mul_card,
      (hk ▸ hcop.pow_left k : (Nat.card P).Coprime _).cyclicElementOrderSum_mul]
  have hP_pos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card P) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  have hH_pos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card H) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  rw [Group.normalizedElementOrderSum_def, Group.normalizedElementOrderSum_def,
    Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp hP hcop hcompl, hcycG]
  have hcast : ((Monoid.elementOrderSum P - Nat.card P : ℕ) : ℚ) =
      (Nat.cyclicElementOrderSum (Nat.card P) : ℚ) - (Nat.card P : ℚ) := by
    rw [Nat.cast_sub (Monoid.card_le_elementOrderSum P), IsCyclic.elementOrderSum_eq P]
  push_cast; rw [hcast]; field_simp [hP_pos.ne', hH_pos.ne']

private lemma isComplement'_of_normal_disjoint_sup_eq_top {G : Type*} [Group G]
    {P H : Subgroup G} [P.Normal] (hdisj : Disjoint P H) (hsup : P ⊔ H = ⊤) :
    P.IsComplement' H :=
  (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj.symm
    (by rw [← Subgroup.mul_normal H P, sup_comm, hsup, Subgroup.coe_top])).symm

/-- Semidirect-product formula for $\psi(G)$ when $P \unlhd G$ is a cyclic $p$-subgroup,
$\gcd(p, |H|) = 1$, $P \sqcap H = \bot$, and $P \sqcup H = \top$. -/
theorem Monoid.elementOrderSum_eq_of_isCyclic_isPGroup_semidirect {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P H : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime) (hP : IsPGroup p P)
    (hcop : p.Coprime (Nat.card H)) (hdisj : Disjoint P H) (hsup : P ⊔ H = ⊤) :
    Monoid.elementOrderSum G =
      Nat.card P * Monoid.elementOrderSum H +
        (Monoid.elementOrderSum P - Nat.card P) *
          Monoid.elementOrderSum ↥(Subgroup.centralizer (P : Set G) ⊓ H) :=
  Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp hP hcop
    (isComplement'_of_normal_disjoint_sup_eq_top hdisj hsup)

/-- Rational semidirect-product formula for $\psi'(G)$ when $P \unlhd G$ is a cyclic $p$-subgroup,
$\gcd(p, |H|) = 1$, $P \sqcap H = \bot$, and $P \sqcup H = \top$. -/
theorem Group.normalizedElementOrderSum_eq_of_isCyclic_isPGroup_semidirect {G : Type*} [Group G]
    [Finite G] {p : ℕ} {P H : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime)
    (hP : IsPGroup p P) (hcop : p.Coprime (Nat.card H)) (hdisj : Disjoint P H)
    (hsup : P ⊔ H = ⊤) :
    Group.normalizedElementOrderSum G =
      ((Nat.card P : ℚ) / (Nat.cyclicElementOrderSum (Nat.card P) : ℚ)) *
        Group.normalizedElementOrderSum H +
      (1 - (Nat.card P : ℚ) / (Nat.cyclicElementOrderSum (Nat.card P) : ℚ)) *
        ((Monoid.elementOrderSum ↥(Subgroup.centralizer (P : Set G) ⊓ H) : ℚ) /
          (Nat.cyclicElementOrderSum (Nat.card H) : ℚ)) :=
  Group.normalizedElementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp hP hcop
    (isComplement'_of_normal_disjoint_sup_eq_top hdisj hsup)

end CosetAndSemidirect

/-! ### Cyclic Normal Sylow Quotient Bounds -/

section SylowQuotient

private lemma elementOrderSum_subgroup_lt_of_lt {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} (hKH : K < H) :
    Monoid.elementOrderSum K < Monoid.elementOrderSum H := by
  classical
  let _ := Fintype.ofFinite K; let _ := Fintype.ofFinite H
  obtain ⟨x, hxH, hxK⟩ := exists_mem_notMem_of_lt hKH
  let f : K →* H := Subgroup.inclusion hKH.le
  have hf : Function.Injective f := Subgroup.inclusion_injective hKH.le
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
  have heq : ∑ y : K, orderOf y = ∑ z ∈ Finset.univ.image f, orderOf z := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hf h]
    exact Finset.sum_congr rfl fun y _ ↦ (orderOf_injective f hf y).symm
  have hx_not_mem : (⟨x, hxH⟩ : H) ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro y hy; have hval : (y : G) = x := congrArg Subtype.val hy; exact hxK (hval ▸ y.property)
  rw [heq]
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset
    (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hx_not_mem⟩))
    (by rw [← Finset.sum_erase_add Finset.univ (fun z : H ↦ orderOf z) (Finset.mem_univ ⟨x, hxH⟩)]
        exact Nat.lt_add_of_pos_right (orderOf_pos _))

private lemma exists_complement_mulEquiv_quotient_of_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] :
    ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ (P : Subgroup G)) ∧
      (P : Subgroup G).IsComplement' H ∧ p.Coprime (Nat.card H) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop_idx : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index := by
    rw [hk]; exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
  obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_idx
  let e : H ≃* G ⧸ (P : Subgroup G) :=
    MulEquiv.ofBijective ((QuotientGroup.mk' (P : Subgroup G)).comp H.subtype)
      (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl.symm)
  exact ⟨H, ⟨e⟩, hcompl, by
    rw [Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card]
    exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index⟩

private lemma sylow_cyclicElementOrderSum_card {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] :
    Nat.cyclicElementOrderSum (Nat.card G) =
      Monoid.elementOrderSum P * Nat.cyclicElementOrderSum (Nat.card (G ⧸ (P : Subgroup G))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card (G ⧸ (P : Subgroup G))) := by
    rw [hk, ← Subgroup.index_eq_card]
    exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
  rw [← Subgroup.card_mul_index (P : Subgroup G), Subgroup.index_eq_card,
    hcop.cyclicElementOrderSum_mul, IsCyclic.elementOrderSum_eq P]

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$\psi(G) \le \psi(P) \cdot \psi(G / P)$. -/
theorem Sylow.elementOrderSum_le_mul_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Monoid.elementOrderSum G ≤
      Monoid.elementOrderSum P * Monoid.elementOrderSum (G ⧸ (P : Subgroup G)) := by
  obtain ⟨H, ⟨e⟩, hcompl, hcopH⟩ := exists_complement_mulEquiv_quotient_of_sylow P
  rw [Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup (Fact.out : p.Prime)
    P.isPGroup hcopH hcompl, ← Monoid.elementOrderSum_congr e]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Monoid.elementOrderSum_subgroup_le inf_le_right)) _).trans_eq
    (by rw [← add_mul, Nat.add_sub_of_le (Monoid.card_le_elementOrderSum _)])

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$\psi(G) = \psi(P) \cdot \psi(G / P)$ holds if and only if $P \le Z(G)$. -/
theorem Sylow.elementOrderSum_eq_mul_quotient_iff_le_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Monoid.elementOrderSum G =
        Monoid.elementOrderSum P * Monoid.elementOrderSum (G ⧸ (P : Subgroup G)) ↔
      (P : Subgroup G) ≤ Subgroup.center G := by
  obtain ⟨H, ⟨e⟩, hcompl, hcopH⟩ := exists_complement_mulEquiv_quotient_of_sylow P
  rw [Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup (Fact.out : p.Prime)
    P.isPGroup hcopH hcompl, ← Monoid.elementOrderSum_congr e]
  have hrhs : Monoid.elementOrderSum P * Monoid.elementOrderSum H =
      Nat.card (P : Subgroup G) * Monoid.elementOrderSum H +
        (Monoid.elementOrderSum (P : Subgroup G) - Nat.card (P : Subgroup G)) *
          Monoid.elementOrderSum H := by
    rw [← add_mul, Nat.add_sub_of_le (Monoid.card_le_elementOrderSum _)]
  rw [hrhs, Nat.add_left_cancel_iff]
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · have hPbot : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_subsingleton (P : Subgroup G)
    have hsum1 : Monoid.elementOrderSum (P : Subgroup G) = 1 := by
      rw [hPbot]; exact Monoid.elementOrderSum_bot G
    have hcard1 : Nat.card (P : Subgroup G) = 1 := by rw [hPbot]; simp
    rw [hsum1, hcard1]; simp [hPbot]
  · have hdiff_pos : 0 < Monoid.elementOrderSum (P : Subgroup G) - Nat.card (P : Subgroup G) :=
      Nat.sub_pos_of_lt (Monoid.card_lt_elementOrderSum (P : Subgroup G))
    rw [Nat.mul_right_inj hdiff_pos.ne']
    refine ⟨fun heq ↦ ?_, fun hcent ↦ by
      rw [inf_eq_right.mpr fun y _ a ha ↦ (Subgroup.mem_center_iff.mp (hcent ha) y).symm]⟩
    have hH_le_cent : H ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      by_contra hnot
      exact (elementOrderSum_subgroup_lt_of_lt
        (lt_of_le_of_ne inf_le_right fun hinf ↦ hnot (inf_eq_right.mp hinf))).ne heq
    have hP_le_cent : (P : Subgroup G) ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      let _ : CommGroup P := ‹IsCyclic P›.commGroup
      intro a ha b hb; exact congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
    have hcent_top : Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ :=
      top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le hP_le_cent hH_le_cent)
    intro a ha; rw [Subgroup.mem_center_iff]
    exact fun g ↦ ((hcent_top ▸ Subgroup.mem_top g :
      g ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) a ha).symm

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$\psi'(G) \le \psi'(G / P)$. -/
theorem Sylow.normalizedElementOrderSum_le_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Group.normalizedElementOrderSum G ≤
      Group.normalizedElementOrderSum (G ⧸ (P : Subgroup G)) := by
  have hP_pos : (0 : ℚ) < Monoid.elementOrderSum P :=
    Nat.cast_pos.mpr (Monoid.elementOrderSum_pos P)
  have hQ_pos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card (G ⧸ (P : Subgroup G))) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  rw [Group.normalizedElementOrderSum_def, Group.normalizedElementOrderSum_def,
    sylow_cyclicElementOrderSum_card P, Nat.cast_mul,
    div_le_div_iff₀ (mul_pos hP_pos hQ_pos) hQ_pos]
  have hle : (Monoid.elementOrderSum G : ℚ) ≤
      (Monoid.elementOrderSum P : ℚ) * Monoid.elementOrderSum (G ⧸ (P : Subgroup G)) := by
    exact_mod_cast Sylow.elementOrderSum_le_mul_quotient P
  nlinarith

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$\psi'(G) = \psi'(G / P)$ holds if and only if $P \le Z(G)$. -/
theorem Sylow.normalizedElementOrderSum_eq_quotient_iff_le_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Group.normalizedElementOrderSum G =
        Group.normalizedElementOrderSum (G ⧸ (P : Subgroup G)) ↔
      (P : Subgroup G) ≤ Subgroup.center G := by
  have hP_pos : (0 : ℚ) < Monoid.elementOrderSum P :=
    Nat.cast_pos.mpr (Monoid.elementOrderSum_pos P)
  have hQ_pos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card (G ⧸ (P : Subgroup G))) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  rw [← Sylow.elementOrderSum_eq_mul_quotient_iff_le_center P,
    Group.normalizedElementOrderSum_def, Group.normalizedElementOrderSum_def,
    sylow_cyclicElementOrderSum_card P, Nat.cast_mul,
    div_eq_div_iff (mul_pos hP_pos hQ_pos).ne' hQ_pos.ne']
  refine ⟨fun heq ↦ ?_, fun heq ↦ by
    rw [(by exact_mod_cast heq : (Monoid.elementOrderSum G : ℚ) =
      (Monoid.elementOrderSum P : ℚ) * Monoid.elementOrderSum (G ⧸ (P : Subgroup G)))]; ring⟩
  exact_mod_cast mul_right_cancel₀ hQ_pos.ne' (by linarith :
    (Monoid.elementOrderSum G : ℚ) * Nat.cyclicElementOrderSum (Nat.card (G ⧸ (P : Subgroup G))) =
      ((Monoid.elementOrderSum P : ℚ) * Monoid.elementOrderSum (G ⧸ (P : Subgroup G))) *
        Nat.cyclicElementOrderSum (Nat.card (G ⧸ (P : Subgroup G))))

end SylowQuotient

/-! ### Amiri--Jafarian Amiri--Isaacs Cyclic Maximization Theorem -/

section CyclicMaximization

private theorem elementOrderSum_le_and_eq_imp_isCyclic.{u} :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
      Monoid.elementOrderSum G ≤ Nat.cyclicElementOrderSum n ∧
        (Monoid.elementOrderSum G = Nat.cyclicElementOrderSum n → IsCyclic G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    by_cases hn1 : n ≤ 1
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hn1)
      have hcyc : IsCyclic G := isCyclic_of_subsingleton
      exact ⟨(hcard ▸ IsCyclic.elementOrderSum_eq G).le, fun _ ↦ hcyc⟩
    · have hn_gt1 : 1 < n := by omega
      by_cases hlt : Monoid.elementOrderSum G < Nat.cyclicElementOrderSum n
      · exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
      · have hge : Nat.cyclicElementOrderSum n ≤ Monoid.elementOrderSum G := not_lt.mp hlt
        set p := n.maxPrimeFac; set q := n.minFac
        have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn_gt1
        have : Fact p.Prime := ⟨hp⟩
        have hq : q.Prime := Nat.minFac_prime hn_gt1.ne'
        have hbound : ((n : ℚ) / (p : ℚ)) * (Nat.card G : ℚ) < (Monoid.elementOrderSum G : ℚ) := by
          have h1 := Nat.div_mul_sq_lt_cyclicElementOrderSum hn_gt1
          have h2 : (Nat.cyclicElementOrderSum n : ℚ) ≤ (Monoid.elementOrderSum G : ℚ) :=
            Nat.cast_le.mpr hge
          have hqp : (1 : ℚ) / (p : ℚ) ≤ (q : ℚ) / ((p : ℚ) + 1) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp.pos) (by positivity)]
            have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
            have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
            nlinarith
          have hmul : ((n : ℚ) / p) * n ≤ ((q : ℚ) / (p + 1)) * (n : ℚ) ^ 2 := by
            rw [(by ring : ((n : ℚ) / p) * n = (1 / (p : ℚ)) * (n : ℚ) ^ 2)]
            exact mul_le_mul_of_nonneg_right hqp (sq_nonneg _)
          rw [hcard]; linarith
        obtain ⟨x, hx⟩ := Monoid.exists_orderOf_gt_of_lt_elementOrderSum hbound
        have hx_nat : n < p * orderOf x := by
          have h1 := (div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)).mp hx
          rw [mul_comm] at h1; exact_mod_cast h1
        let C : Subgroup G := Subgroup.zpowers x
        have hC_idx_lt : C.index < p := by
          have hlag : orderOf x * C.index = n := by
            rw [← Nat.card_zpowers x, ← hcard]; exact C.card_mul_index
          nlinarith [orderOf_pos x]
        obtain ⟨P, -, hP_cyc, hP_norm⟩ :=
          Subgroup.exists_isCyclic_normal_sylow_of_isCyclic_of_index_lt (p := p) (C := C) hC_idx_lt
        have hQ_card_lt : Nat.card (G ⧸ (P : Subgroup G)) < n := by
          have hP_gt1 : 1 < Nat.card (P : Subgroup G) := by
            rw [P.card_eq_multiplicity, hcard]
            have := hp.factorization_pos_of_dvd (by omega) Nat.maxPrimeFac_dvd
            exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
          have hlag : Nat.card (P : Subgroup G) * Nat.card (G ⧸ (P : Subgroup G)) = n := by
            rw [← Subgroup.index_eq_card, Subgroup.card_mul_index, hcard]
          nlinarith [Nat.card_pos (α := G ⧸ (P : Subgroup G))]
        obtain ⟨hQ_le, hQ_eq⟩ := ih _ hQ_card_lt (G ⧸ (P : Subgroup G)) rfl
        have hcyc_mul : Monoid.elementOrderSum P *
            Nat.cyclicElementOrderSum (Nat.card (G ⧸ (P : Subgroup G))) =
            Nat.cyclicElementOrderSum n := hcard ▸ (sylow_cyclicElementOrderSum_card P).symm
        have hstep1 := Sylow.elementOrderSum_le_mul_quotient P
        have hstep2 : Monoid.elementOrderSum P * Monoid.elementOrderSum (G ⧸ (P : Subgroup G)) ≤
            Nat.cyclicElementOrderSum n := hcyc_mul ▸ Nat.mul_le_mul_left _ hQ_le
        refine ⟨le_trans hstep1 hstep2, fun heq ↦ ?_⟩
        have h1_eq : Monoid.elementOrderSum G =
            Monoid.elementOrderSum P * Monoid.elementOrderSum (G ⧸ (P : Subgroup G)) :=
          le_antisymm hstep1 (heq ▸ hstep2)
        have hP_cent := (Sylow.elementOrderSum_eq_mul_quotient_iff_le_center P).mp h1_eq
        have hQ_cyc : IsCyclic (G ⧸ (P : Subgroup G)) :=
          hQ_eq (Nat.eq_of_mul_eq_mul_left (Monoid.elementOrderSum_pos P)
            (h1_eq.symm.trans (heq.trans hcyc_mul.symm)))
        let _ : CommGroup G := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (P : Subgroup G))
          (by rwa [QuotientGroup.ker_mk'])
        have hker_cyc : IsCyclic (QuotientGroup.mk' (P : Subgroup G)).ker := by
          rw [QuotientGroup.ker_mk']; exact hP_cyc
        have hker_cop : (Nat.card (QuotientGroup.mk' (P : Subgroup G)).ker).Coprime
            (Nat.card (G ⧸ (P : Subgroup G))) := by
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
          rw [QuotientGroup.ker_mk', hk, ← Subgroup.index_eq_card]
          exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
        exact Group.isCyclic_of_coprime_card_ker (QuotientGroup.mk' (P : Subgroup G)) hker_cop
          (QuotientGroup.mk'_surjective (P : Subgroup G))

/-- **Amiri--Jafarian Amiri--Isaacs Theorem**: for every finite group $G$,
$\psi(G) \le \psi(C_{|G|})$. -/
theorem Monoid.elementOrderSum_le_cyclicElementOrderSum (G : Type*) [Group G] [Finite G] :
    Monoid.elementOrderSum G ≤ Nat.cyclicElementOrderSum (Nat.card G) :=
  (elementOrderSum_le_and_eq_imp_isCyclic (Nat.card G) G rfl).1

/-- For every finite group $G$, $\psi(G) = \psi(C_{|G|})$ if and only if $G$ is cyclic. -/
theorem Monoid.elementOrderSum_eq_cyclicElementOrderSum_iff (G : Type*) [Group G] [Finite G] :
    Monoid.elementOrderSum G = Nat.cyclicElementOrderSum (Nat.card G) ↔ IsCyclic G :=
  ⟨(elementOrderSum_le_and_eq_imp_isCyclic (Nat.card G) G rfl).2,
    fun _ ↦ IsCyclic.elementOrderSum_eq G⟩

/-- For every group $G$ (finite or infinite), $\psi'(G) \le 1$. -/
theorem Group.normalizedElementOrderSum_le_one (G : Type*) [Group G] :
    Group.normalizedElementOrderSum G ≤ 1 := by
  by_cases hfin : Finite G
  · rw [Group.normalizedElementOrderSum_def]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))).mpr
      (Nat.cast_le.mpr (Monoid.elementOrderSum_le_cyclicElementOrderSum G))
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    simp

/-- For every finite group $G$, $\psi'(G) = 1$ if and only if $G$ is cyclic. -/
theorem Group.normalizedElementOrderSum_eq_one_iff (G : Type*) [Group G] [Finite G] :
    Group.normalizedElementOrderSum G = 1 ↔ IsCyclic G := by
  have hpos : (0 : ℚ) < (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  rw [Group.normalizedElementOrderSum_def, div_eq_one_iff_eq hpos.ne', Nat.cast_inj,
    Monoid.elementOrderSum_eq_cyclicElementOrderSum_iff G]

/-- For every finite group $G$, $\psi'(G) = 1$ if and only if
$G \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$. -/
theorem Group.normalizedElementOrderSum_eq_one_iff_nonempty_mulEquiv (G : Type*) [Group G]
    [Finite G] :
    Group.normalizedElementOrderSum G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod (Nat.card G))) := by
  rw [Group.normalizedElementOrderSum_eq_one_iff G]
  exact ⟨fun h ↦ ⟨(zmodCyclicMulEquiv h).symm⟩,
    fun ⟨e⟩ ↦ isCyclic_of_surjective e.symm e.symm.surjective⟩

/-- For every $n > 0$, $1$ is the greatest value of $\psi'(G)$ among all groups of order $n$. -/
theorem Group.isGreatest_normalizedElementOrderSum_of_card.{u} {n : ℕ} (hn : 0 < n) :
    IsGreatest
      {r : ℚ | ∃ (G : Type u) (_ : Group G),
        Nat.card G = n ∧ Group.normalizedElementOrderSum G = r} 1 := by
  refine ⟨?_, ?_⟩
  · have : NeZero n := ⟨hn.ne'⟩
    refine ⟨ULift.{u} (Multiplicative (ZMod n)), inferInstance, ?_, ?_⟩
    · rw [Nat.card_congr MulEquiv.ulift.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card n]
    · rw [Group.normalizedElementOrderSum_congr MulEquiv.ulift,
        Group.normalizedElementOrderSum_multiplicative_zmod n]
  · rintro r ⟨G, _, -, rfl⟩
    exact Group.normalizedElementOrderSum_le_one G

end CyclicMaximization

/-! ### General Odd-Order Subgroup Bound and Coprime Subgroup Ratio Dichotomy -/

section OddOrderSubgroupBounds

/-- For every finite group $H$ of odd order and proper subgroup $K < \top$,
$7 \psi(K) \le \psi(C_{|H|})$. -/
theorem Monoid.seven_mul_elementOrderSum_subgroup_le_of_odd_card {H : Type*} [Group H] [Finite H]
    (hodd : Odd (Nat.card H)) {K : Subgroup H} (hK : K < ⊤) :
    7 * Monoid.elementOrderSum K ≤ Nat.cyclicElementOrderSum (Nat.card H) := by
  set n := Nat.card H; set m := Nat.card K
  have hn_ne : n ≠ 0 := (Nat.card_pos (α := H)).ne'; have : NeZero n := ⟨hn_ne⟩
  have hK_dvd : m ∣ n := Subgroup.card_subgroup_dvd_card K
  have hK_lt : m < n := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hK_dvd)
    fun heq ↦ hK.ne (Subgroup.eq_top_of_card_eq K heq)
  let C := Multiplicative (ZMod n)
  have hC_card : Nat.card C = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card n]
  let K' : Subgroup C := Subgroup.zpowers (Multiplicative.ofAdd ((n / m : ℕ) : ZMod n))
  have hK'_card : Nat.card K' = m := by
    rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe (n / m) hn_ne,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hK_dvd), Nat.div_div_self hK_dvd hn_ne]
  have hK'_lt : K' < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have : Nat.card K' = Nat.card C := by rw [htop, Subgroup.card_top]
    omega
  have hbound :=
    Monoid.seven_mul_elementOrderSum_subgroup_le_of_isCyclic_odd_card (hC_card.symm ▸ hodd) hK'_lt
  rw [IsCyclic.elementOrderSum_eq K', hK'_card, hC_card] at hbound
  exact le_trans (Nat.mul_le_mul_left 7 (Monoid.elementOrderSum_le_cyclicElementOrderSum K)) hbound

/-- For every finite group $H$ of odd order and proper subgroup $K < \top$,
$\psi(K) / \psi(C_{|H|}) \le 1 / 7$. -/
theorem Monoid.elementOrderSum_subgroup_div_cyclicElementOrderSum_le_of_odd_card {H : Type*}
    [Group H] [Finite H] (hodd : Odd (Nat.card H)) {K : Subgroup H} (hK : K < ⊤) :
    (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum (Nat.card H) : ℚ) ≤ 1 / 7 := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))
    (by norm_num : (0 : ℚ) < 7), one_mul, mul_comm]
  exact_mod_cast Monoid.seven_mul_elementOrderSum_subgroup_le_of_odd_card hodd hK

private lemma elementOrderSum_subgroup_div_le_one {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) :
    (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))).mpr
    (Nat.cast_le.mpr (le_trans (Monoid.elementOrderSum_le_cyclicElementOrderSum K)
      (Nat.cyclicElementOrderSum_mono_dvd (Subgroup.card_subgroup_dvd_card K) Nat.card_pos)))

/-- For finite groups $A, B$ of coprime orders with $|B|$ odd and any proper subgroup
$L < \top$ of $A \times B$, either $\pi_1(L) < \top$ and
$\psi(L) / \psi(C_{|A \times B|}) \le \psi(\pi_1(L)) / \psi(C_{|A|})$, or $\pi_2(L) < \top$ and
$\psi(L) / \psi(C_{|A \times B|}) \le 1 / 7$. -/
theorem Monoid.elementOrderSum_subgroup_prod_div_le_or_le_one_div_seven {A B : Type*} [Group A]
    [Group B] [Finite A] [Finite B] (hcop : (Nat.card A).Coprime (Nat.card B))
    (hodd : Odd (Nat.card B)) {L : Subgroup (A × B)} (hL : L < ⊤) :
    (L.map (MonoidHom.fst A B) < ⊤ ∧
        (Monoid.elementOrderSum L : ℚ) /
            (Nat.cyclicElementOrderSum (Nat.card (A × B)) : ℚ) ≤
          (Monoid.elementOrderSum (L.map (MonoidHom.fst A B)) : ℚ) /
            (Nat.cyclicElementOrderSum (Nat.card A) : ℚ)) ∨
      (L.map (MonoidHom.snd A B) < ⊤ ∧
        (Monoid.elementOrderSum L : ℚ) /
          (Nat.cyclicElementOrderSum (Nat.card (A × B)) : ℚ) ≤ 1 / 7) := by
  set L₁ := L.map (MonoidHom.fst A B); set L₂ := L.map (MonoidHom.snd A B)
  have hratio : (Monoid.elementOrderSum L : ℚ) /
      (Nat.cyclicElementOrderSum (Nat.card (A × B)) : ℚ) =
      ((Monoid.elementOrderSum L₁ : ℚ) / (Nat.cyclicElementOrderSum (Nat.card A) : ℚ)) *
        ((Monoid.elementOrderSum L₂ : ℚ) / (Nat.cyclicElementOrderSum (Nat.card B) : ℚ)) := by
    rw [Monoid.elementOrderSum_subgroup_prod_of_coprime hcop L, Nat.card_prod,
      hcop.cyclicElementOrderSum_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  by_cases hL₁ : L₁ = ⊤
  · have hL₂ : L₂ < ⊤ := lt_top_iff_ne_top.mpr fun hL₂_top ↦ by
      have heq_sum : Monoid.elementOrderSum L = Monoid.elementOrderSum (⊤ : Subgroup (A × B)) := by
        rw [Monoid.elementOrderSum_subgroup_prod_of_coprime hcop L]
        change Monoid.elementOrderSum L₁ * Monoid.elementOrderSum L₂ = _
        rw [hL₁, hL₂_top, Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := A)),
          Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := B)),
          Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := A × B)),
          Monoid.elementOrderSum_prod_of_coprime hcop]
      exact (elementOrderSum_subgroup_lt_of_lt hL).ne heq_sum
    refine Or.inr ⟨hL₂, ?_⟩
    rw [hratio]
    exact (mul_le_mul (elementOrderSum_subgroup_div_le_one L₁)
      (Monoid.elementOrderSum_subgroup_div_cyclicElementOrderSum_le_of_odd_card hodd hL₂)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one).trans_eq (one_mul _)
  · refine Or.inl ⟨lt_top_iff_ne_top.mpr hL₁, ?_⟩
    rw [hratio]
    exact (mul_le_mul_of_nonneg_left (elementOrderSum_subgroup_div_le_one L₂)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq (mul_one _)

end OddOrderSubgroupBounds
