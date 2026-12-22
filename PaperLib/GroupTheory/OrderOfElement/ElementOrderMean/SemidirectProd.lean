module

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.Nilpotent.Supersolvable

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Semidirect-Product Element-Order Means, Real Monotonicity, and $p$-Nilpotency Criteria

Exact semidirect-product formulas for the product of element orders $\rho(G)$ and geometric
element-order mean ratio $l(G)$ of a finite group $G$, cyclic normal Sylow quotient bounds and
nilpotent Sylow product decompositions, the auxiliary function $\theta_p(x)$ and the dichotomy for
self-centralizing prime-order semidirect products $C_p \rtimes C_q$, real monotonicity bounds and
the cyclic odd-order prime-divisor bound against $l(D_{2 p})$, and Frattini, $\pi$-core, and
supersolvable $p$-nilpotency criteria under standard Lean axioms in
`namespace PaperLib.GroupTheory.OrderOfElement`.

## Main declarations

* `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup`
  and `PaperLib.GroupTheory.OrderOfElement.elementOrderProd_eq_of_isCyclic_isPGroup_semidirect`:
  exact semidirect-product formulas for $\rho(G)$ when $G = P \rtimes H$ with $P \unlhd G$ a
  cyclic $p$-subgroup and $\gcd(p, |H|) = 1$.
* `PaperLib.GroupTheory.OrderOfElement.sylow_elementOrderProd_le_mul_pow_quotient`,
  `PaperLib.GroupTheory.OrderOfElement.sylow_elementOrderProd_eq_pow_quotient_iff_le_center`,
  `PaperLib.GroupTheory.OrderOfElement.sylow_elementOrderProdRatio_le_mul_quotient`,
  `PaperLib.GroupTheory.OrderOfElement.sylow_elementOrderProdRatio_eq_mul_quotient_iff_le_center`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_pi_of_pairwise_coprime`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_eq_prod_sylow_of_isNilpotent`:
  cyclic normal Sylow quotient inequalities with central equality characterizations, and
  coprime/nilpotent Sylow product decompositions.
* `PaperLib.GroupTheory.OrderOfElement.elementOrderTheta`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderTheta_def`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderTheta_zero_right`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderTheta_one_left`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderTheta_pos`,
  `PaperLib.GroupTheory.OrderOfElement.strictAntiOn_elementOrderTheta`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_eq_theta_mul_of_prime_card`,
  `elementOrderProdRatio_eq_theta_mul_of_prime_selfCentralizing`,
  `dihedral_or_bounds_of_prime_selfCentralizing_prime_complement` (in
  `PaperLib.GroupTheory.OrderOfElement`): the function $\theta_p(x) = p^{(-1 + p - p x) / (p x)}$,
  exact evaluation $l(G) = \theta_p(|H|) l(H)$ for self-centralizing $P \cong C_p$, and the
  $D_{2 p}$ vs. $(p^{-1}, l(D_{2 p}))$ dichotomy when $|H| = q$ is prime.
* `PaperLib.GroupTheory.OrderOfElement.strictMonoOn_rpow_neg_inv_sub_one`,
  `PaperLib.GroupTheory.OrderOfElement.strictAntiOn_dihedralProdRatio`,
  `PaperLib.GroupTheory.OrderOfElement.elementOrderProdRatio_dihedral_strictAnti`,
  `PaperLib.GroupTheory.OrderOfElement.strictAntiOn_dihedralOverPrimeProdRatio`,
  `PaperLib.GroupTheory.OrderOfElement.strictAntiOn_dihedralOverPrimeSumRatio`,
  `elementOrderProdRatio_gt_dihedral_of_odd_card_primeFactors_le` (in
  `PaperLib.GroupTheory.OrderOfElement`): real monotonicity theorems for $x^{-1 / (x - 1)}$,
  $l(D_{2 p})$, $l(D_{2 p}) / l(C_p)$, and $\psi''(D_{2 p}) / \psi''(C_p)$, and the lower bound
  $l(D_{2 p}) < l(G)$ for odd-order cyclic groups with at most $(p + 1) / 2$ prime factors.
* `PaperLib.GroupTheory.OrderOfElement.piCore_map_subtype_le_of_normal`,
  `PaperLib.GroupTheory.OrderOfElement.isPNilpotent_of_quotient_piCore`,
  `PaperLib.GroupTheory.OrderOfElement.isPNilpotent_of_quotient_frattini`,
  `PaperLib.GroupTheory.OrderOfElement.isPNilpotent_two_of_isSupersolvable`,
  `PaperLib.GroupTheory.OrderOfElement.not_isPNilpotent_dihedral`: hereditary $\pi$-core
  containment, $p$-nilpotency lifting across $G / O_{p'}(G)$ and $G / \Phi(G)$, $2$-nilpotency of
  finite supersolvable groups, and the sharpness witness on $D_{2 p}$.

## References

* E. Di Domenico, C. Monetta, and M. Noce, *Upper bounds for the product of element orders of
  finite groups*, J. Algebraic Combin. **57** (2023), no. 4, 1033–1043,
  doi:10.1007/s10801-023-01222-w.
* V. Grazian, C. Monetta, and M. Noce, *On the structure of finite groups determined by the
  arithmetic and geometric means of element orders*, Comm. Algebra **52** (2024), no. 7,
  2715–2723, doi:10.1080/00927872.2024.2305283.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society (2008), doi:10.1090/gsm/092, ISBN 978-0-8218-4344-4.
* D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing (2007; orig. 1968),
  ISBN 978-0-8218-4342-0.
-/

public section

open scoped Pointwise IsMulCommutative

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Coset Order-Product Identity and Semidirect-Product Formulas -/

section CosetAndSemidirect

private lemma inv_mul_pow_mul {G : Type*} [Group G] (y a : G) (s : ℕ) :
    y⁻¹ * a ^ s * y = (y⁻¹ * a * y) ^ s := by
  induction s with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; group

private lemma orderOf_quotientMk_eq_of_isPGroup_coprime {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P : Subgroup G} [P.Normal] (hp : p.Prime) (hP : IsPGroup p P) {y : G}
    (hcop : p.Coprime (orderOf y)) : orderOf (QuotientGroup.mk' P y) = orderOf y := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine Nat.dvd_antisymm (orderOf_map_dvd (QuotientGroup.mk' P) y) ?_
  have hmem : y ^ orderOf (QuotientGroup.mk' P y) ∈ P := by
    rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' P _ = 1
    rw [map_pow, pow_orderOf_eq_one]
  exact orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hcop.pow_left k) (by simpa [hk] using orderOf_dvd_natCard (⟨_, hmem⟩ : P))
    (by rw [orderOf_pow]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))

private lemma mul_pow_eq_of_conj_eq_pow {G : Type*} [Group G] {y a : G} {r : ℕ}
    (hconj : y⁻¹ * a * y = a ^ r) (m : ℕ) :
    (y * a) ^ m = y ^ m * a ^ (∑ i ∈ Finset.range m, r ^ i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hcomm : ∀ s : ℕ, a ^ s * y = y * a ^ (r * s) := fun s ↦ by
      calc a ^ s * y = y * (y⁻¹ * a ^ s * y) := by group
        _ = y * a ^ (r * s) := by rw [inv_mul_pow_mul, hconj, ← pow_mul]
    calc (y * a) ^ (k + 1) = y ^ k * (a ^ (∑ i ∈ Finset.range k, r ^ i) * y) * a := by
          rw [pow_succ, ih]; group
      _ = (y ^ k * y) * (a ^ (r * ∑ i ∈ Finset.range k, r ^ i) * a) := by rw [hcomm]; group
      _ = y ^ (k + 1) * a ^ (∑ i ∈ Finset.range (k + 1), r ^ i) := by
          rw [← pow_succ, ← pow_succ, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
          simp [pow_succ']

private lemma sub_one_mul_geom_sum (r m : ℕ) (hr1 : 1 ≤ r) :
    (r - 1) * (∑ i ∈ Finset.range m, r ^ i) = r ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    zify [hr1, Nat.one_le_pow k r (by omega), Nat.one_le_pow (k + 1) r (by omega)]; ring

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

private lemma prod_orderOf_mul_of_mem_centralizer {G : Type*} [Group G]
    {p : ℕ} {P : Subgroup G} [Fintype P] (hP : IsPGroup p P) {y : G}
    (hcop : p.Coprime (orderOf y)) (hy : y ∈ Subgroup.centralizer (P : Set G)) :
    ∏ a : P, orderOf (y * (a : G)) = orderOf y ^ Nat.card P * elementOrderProd P := by
  rw [elementOrderProd_eq_prod, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hcomm : Commute y (a : G) := (hy (a : G) a.property).symm
  obtain ⟨k, hk⟩ := hP a
  have ha_dvd : orderOf (a : G) ∣ p ^ k := by
    rw [Subgroup.orderOf_coe]; exact orderOf_dvd_of_pow_eq_one hk
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime
    ((hcop.symm.pow_right k).coprime_dvd_right ha_dvd), Subgroup.orderOf_coe]

private lemma prod_orderOf_mul_of_not_mem_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P : Subgroup G} [Fintype P] [P.Normal] [IsCyclic P] (hp : p.Prime) (hP : IsPGroup p P)
    {y : G} (hcop : p.Coprime (orderOf y)) (hy : y ∉ Subgroup.centralizer (P : Set G)) :
    ∏ a : P, orderOf (y * (a : G)) = orderOf y ^ Nat.card P := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    have : Subsingleton P :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hk, show k = 0 by omega, pow_zero])
    exact hy fun a ha ↦ by
      have ha1 : a = 1 := congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : P) 1); simp [ha1]
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic P›
  have hg_ord : orderOf (g : G) = p ^ k := by rw [Subgroup.orderOf_coe, hg, hk]
  have hg_gen : ∀ a : P, ∃ s : ℕ, (g : G) ^ s = (a : G) := fun a ↦ by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
    obtain ⟨z, hz⟩ : a ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top a; dsimp only at hz
    have hpos : (0 : ℤ) < (orderOf g : ℤ) := Nat.cast_pos.mpr (orderOf_pos g)
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    have hz' : g ^ (z % (orderOf g : ℤ)).toNat = a := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), zpow_mod_orderOf, hz]
    exact_mod_cast congrArg Subtype.val hz'
  obtain ⟨r, hr⟩ :=
      hg_gen ⟨y⁻¹ * (g : G) * y, by simpa using ‹P.Normal›.conj_mem' (g : G) g.property y⟩
  dsimp only at hr
  have hconj_all : ∀ a : P, y⁻¹ * (a : G) * y = (a : G) ^ r := fun a ↦ by
    obtain ⟨s, hs⟩ := hg_gen a; rw [← hs, inv_mul_pow_mul, ← hr, ← pow_mul, mul_comm, pow_mul]
  have hconj_iter : ∀ j : ℕ, (y ^ j)⁻¹ * (g : G) * y ^ j = (g : G) ^ (r ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc (y ^ (j + 1))⁻¹ * (g : G) * y ^ (j + 1)
          = y⁻¹ * ((y ^ j)⁻¹ * (g : G) * y ^ j) * y := by rw [pow_succ, mul_inv_rev]; group
        _ = (g : G) ^ (r ^ (j + 1)) := by rw [ih, inv_mul_pow_mul, ← hr, ← pow_mul, pow_succ']
  set m := orderOf y
  have hrm_mod : r ^ m ≡ 1 [MOD p ^ k] := by
    have h1 : (g : G) ^ (r ^ m) = (g : G) ^ 1 := by rw [← hconj_iter m, pow_orderOf_eq_one]; simp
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
      have hdvd := orderOf_map_dvd (QuotientGroup.mk' P) (y * (a : G))
      rwa [map_mul, ha1, mul_one, orderOf_quotientMk_eq_of_isPGroup_coprime hp hP hcop] at hdvd)
  simp_rw [hord_eq]; rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]

private lemma card_subgroup_filter_eq_card_inf {G : Type*} [Group G] [Finite G]
    (K H : Subgroup G) [Fintype H] [DecidablePred (fun y : H ↦ (y : G) ∈ K)] :
    (Finset.univ.filter (fun y : H ↦ (y : G) ∈ K)).card = Nat.card ↥(K ⊓ H) := by
  let _ := Fintype.ofFinite ↥(K ⊓ H); rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_bij (fun y hy ↦ ⟨(y : G), (Finset.mem_filter.mp hy).2, y.property⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(K ⊓ H) → G) h))
    (fun z _ ↦ ⟨⟨(z : G), z.property.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property.1⟩,
        rfl⟩)

/-- Exact semidirect-product formula for $\rho(G)$ when $P \unlhd G$ is a cyclic $p$-subgroup
with complement $H$ of order coprime to $p$:
$\rho(G) = \rho(P)^{|C_G(P) \cap H|} \cdot \rho(H)^{|P|}$. -/
theorem elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup {G : Type*} [Group G]
    [Finite G] {p : ℕ} {P H : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime)
    (hP : IsPGroup p P) (hcop : p.Coprime (Nat.card H)) (hcompl : P.IsComplement' H) :
    elementOrderProd G =
      elementOrderProd P ^ Nat.card ↥(Subgroup.centralizer (P : Set G) ⊓ H) *
        elementOrderProd H ^ Nat.card P := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; let _ := Fintype.ofFinite P
  let e : H × P ≃ G := Equiv.ofBijective (fun x : H × P ↦ (x.1 : G) * (x.2 : G)) hcompl.symm
  rw [elementOrderProd_eq_prod,
    ← Fintype.prod_equiv e (fun x : H × P ↦ orderOf ((x.1 : G) * (x.2 : G)))
      (fun g : G ↦ orderOf g) (fun _ ↦ rfl), Fintype.prod_prod_type]
  have hcoset : ∀ y : H, ∏ a : P, orderOf ((y : G) * (a : G)) =
      (if (y : G) ∈ Subgroup.centralizer (P : Set G) then elementOrderProd P else 1) *
        orderOf y ^ Nat.card P := fun y ↦ by
    have hcop_y : p.Coprime (orderOf (y : G)) := by
      rw [Subgroup.orderOf_coe]; exact hcop.coprime_dvd_right (orderOf_dvd_natCard y)
    split_ifs with hy
    · rw [prod_orderOf_mul_of_mem_centralizer hP hcop_y hy, Subgroup.orderOf_coe, mul_comm]
    · rw [prod_orderOf_mul_of_not_mem_centralizer hp hP hcop_y hy, Subgroup.orderOf_coe, one_mul]
  dsimp only
  rw [Finset.prod_congr rfl fun y _ ↦ hcoset y, Finset.prod_mul_distrib, Finset.prod_pow,
    ← elementOrderProd_eq_prod, ← Finset.prod_filter, Finset.prod_const,
    card_subgroup_filter_eq_card_inf]

/-- Semidirect-product formula for $\rho(G)$ when $P \unlhd G$ is a cyclic $p$-subgroup,
$\gcd(p, |H|) = 1$, $P \sqcap H = \bot$, and $P \sqcup H = \top$. -/
theorem elementOrderProd_eq_of_isCyclic_isPGroup_semidirect {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P H : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime) (hP : IsPGroup p P)
    (hcop : p.Coprime (Nat.card H)) (hdisj : Disjoint P H) (hsup : P ⊔ H = ⊤) :
    elementOrderProd G =
      elementOrderProd P ^ Nat.card ↥(Subgroup.centralizer (P : Set G) ⊓ H) *
        elementOrderProd H ^ Nat.card P :=
  elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup hp hP hcop
    ((Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj.symm
      (by rw [← Subgroup.mul_normal H P, sup_comm, hsup, Subgroup.coe_top])).symm)

end CosetAndSemidirect

/-! ### Cyclic Normal Sylow Quotient Bounds and Nilpotent Product Decomposition -/

section SylowQuotientAndNilpotent

private lemma exists_complement_mulEquiv_quotient_of_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] :
    ∃ H : Subgroup G, Nonempty (H ≃* G ⧸ (P : Subgroup G)) ∧
      (P : Subgroup G).IsComplement' H ∧ p.Coprime (Nat.card H) := by
  have hp : p.Prime := Fact.out; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop_idx : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index := by
    rw [hk]; exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
  obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_idx
  let e : H ≃* G ⧸ (P : Subgroup G) :=
    MulEquiv.ofBijective ((QuotientGroup.mk' (P : Subgroup G)).comp H.subtype)
      (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl.symm)
  exact ⟨H, ⟨e⟩, hcompl, by
    rw [Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card]
    exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index⟩

private lemma one_lt_elementOrderProd_of_nontrivial (G : Type*) [Group G] [Finite G]
    [Nontrivial G] : 1 < elementOrderProd G := by
  classical
  let _ := Fintype.ofFinite G; obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hx1 : 1 < orderOf x :=
    Nat.lt_of_le_of_ne (orderOf_pos x) (Ne.symm (mt orderOf_eq_one_iff.mp hx))
  rw [elementOrderProd_eq_prod,
    ← Finset.mul_prod_erase Finset.univ (fun z : G ↦ orderOf z) (Finset.mem_univ x)]
  have hprod_pos : 1 ≤ ∏ z ∈ Finset.univ.erase x, orderOf z :=
    Finset.prod_pos fun z _ ↦ orderOf_pos z
  nlinarith

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$\rho(G) \le \rho(P)^{|G / P|} \cdot \rho(G / P)^{|P|}$. -/
theorem sylow_elementOrderProd_le_mul_pow_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    elementOrderProd G ≤
      elementOrderProd P ^ Nat.card (G ⧸ (P : Subgroup G)) *
        elementOrderProd (G ⧸ (P : Subgroup G)) ^ Nat.card P := by
  obtain ⟨H, ⟨e⟩, hcompl, hcopH⟩ := exists_complement_mulEquiv_quotient_of_sylow P
  rw [elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup (Fact.out : p.Prime)
    P.isPGroup hcopH hcompl, ← elementOrderProd_congr e, ← Nat.card_congr e.toEquiv]
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (elementOrderProd_pos P) (Subgroup.card_le_of_le inf_le_right))

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$\rho(G) = \rho(P)^{|G / P|} \cdot \rho(G / P)^{|P|}$ holds if and only if $P \le Z(G)$. -/
theorem sylow_elementOrderProd_eq_pow_quotient_iff_le_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    elementOrderProd G =
        elementOrderProd P ^ Nat.card (G ⧸ (P : Subgroup G)) *
          elementOrderProd (G ⧸ (P : Subgroup G)) ^ Nat.card P ↔
      (P : Subgroup G) ≤ Subgroup.center G := by
  obtain ⟨H, ⟨e⟩, hcompl, hcopH⟩ := exists_complement_mulEquiv_quotient_of_sylow P
  rw [elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup (Fact.out : p.Prime)
    P.isPGroup hcopH hcompl, ← elementOrderProd_congr e, ← Nat.card_congr e.toEquiv]
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · have hPbot : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_subsingleton (P : Subgroup G)
    have hprod1 : elementOrderProd (P : Subgroup G) = 1 := by
      rw [hPbot]; exact elementOrderProd_bot G
    change elementOrderProd (P : Subgroup G) ^ _ * _ =
      elementOrderProd (P : Subgroup G) ^ _ * _ ↔ _
    rw [hprod1]; simp [hPbot]
  · have hρH_pos : 0 < elementOrderProd H ^ Nat.card P :=
      pow_pos (elementOrderProd_pos H) _
    rw [Nat.mul_left_inj hρH_pos.ne',
      (Nat.pow_right_injective (one_lt_elementOrderProd_of_nontrivial P)).eq_iff]
    refine ⟨fun hcard_eq ↦ ?_, fun hcent ↦ by
      rw [inf_eq_right.mpr fun y _ a ha ↦ (Subgroup.mem_center_iff.mp (hcent ha) y).symm]⟩
    have hH_le_cent : H ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) :=
      inf_eq_right.mp (Subgroup.eq_of_le_of_card_ge inf_le_right hcard_eq.ge)
    have hP_le_cent : (P : Subgroup G) ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      let _ : CommGroup P := ‹IsCyclic P›.commGroup
      intro a ha b hb; exact congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
    have hcent_top : Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ :=
      top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le hP_le_cent hH_le_cent)
    intro a ha; rw [Subgroup.mem_center_iff]
    exact fun g ↦ ((hcent_top ▸ Subgroup.mem_top g :
      g ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) a ha).symm

private lemma sylow_coprime_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (Nat.card P).Coprime (Nat.card (G ⧸ (P : Subgroup G))) := by
  have hp : p.Prime := Fact.out; obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  rw [show Nat.card P = p ^ k from hk, ← Subgroup.index_eq_card]
  exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$l(G) \le l(P) \cdot l(G / P)$. -/
theorem sylow_elementOrderProdRatio_le_mul_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    elementOrderProdRatio G ≤
      elementOrderProdRatio P * elementOrderProdRatio (G ⧸ (P : Subgroup G)) := by
  have hcop := sylow_coprime_quotient P
  rw [← elementOrderProdRatio_prod_of_coprime hcop,
    elementOrderProdRatio_def G, elementOrderProdRatio_def]
  have hcard : Nat.card (P × G ⧸ (P : Subgroup G)) = Nat.card G := by
    rw [Nat.card_prod, ← Subgroup.index_eq_card]; exact Subgroup.card_mul_index (P : Subgroup G)
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  rw [hcard, elementOrderProd_prod_of_coprime hcop]
  refine div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_
    (inv_pos.mpr hG_pos).le) hG_pos.le
  exact_mod_cast sylow_elementOrderProd_le_mul_pow_quotient P

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$l(G) = l(P) \cdot l(G / P)$ holds if and only if $P \le Z(G)$. -/
theorem sylow_elementOrderProdRatio_eq_mul_quotient_iff_le_center {G : Type*} [Group G]
    [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    [(P : Subgroup G).Normal] :
    elementOrderProdRatio G =
        elementOrderProdRatio P * elementOrderProdRatio (G ⧸ (P : Subgroup G)) ↔
      (P : Subgroup G) ≤ Subgroup.center G := by
  have hcop := sylow_coprime_quotient P
  rw [← sylow_elementOrderProd_eq_pow_quotient_iff_le_center P,
    ← elementOrderProdRatio_prod_of_coprime hcop,
    elementOrderProdRatio_def G, elementOrderProdRatio_def]
  have hcard : Nat.card (P × G ⧸ (P : Subgroup G)) = Nat.card G := by
    rw [Nat.card_prod, ← Subgroup.index_eq_card]; exact Subgroup.card_mul_index (P : Subgroup G)
  have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  rw [hcard, elementOrderProd_prod_of_coprime hcop, div_left_inj₀ hG_pos.ne']
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hpow := congrArg (fun t : ℝ ↦ t ^ (Nat.card G : ℝ)) heq
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
    inv_mul_cancel₀ hG_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
  exact_mod_cast hpow

private lemma elementOrderProdRatio_pi_finset {ι : Type*} (s : Finset ι)
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    elementOrderProdRatio (∀ i : s, G i.val) =
      ∏ i ∈ s, elementOrderProdRatio (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let _ : Unique (∀ i : (∅ : Finset ι), G i.val) :=
      ⟨⟨fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩,
        fun _ ↦ funext fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩
    let _ := Fintype.ofFinite (∀ i : (∅ : Finset ι), G i.val)
    have hprod : elementOrderProd (∀ i : (∅ : Finset ι), G i.val) = 1 := by
      rw [elementOrderProd_eq_prod, Finset.univ_unique, Finset.prod_singleton,
        Subsingleton.elim (default : ∀ i : (∅ : Finset ι), G i.val) 1, orderOf_one]
    rw [elementOrderProdRatio_def, hprod, Nat.card_unique]; norm_num
  | insert a t ha ih =>
    let e : (∀ i : ↥(insert a t), G i.val) ≃* G a × (∀ j : ↥t, G j.val) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a t⟩,
          fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
        invFun := fun x ⟨i, hi⟩ ↦ if h : i = a then cast (congrArg G h.symm) x.1 else
          x.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
        left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext
          (by
            dsimp only; split_ifs with h
            · rfl
            · exact (h rfl).elim)
          (funext fun ⟨j, hj⟩ ↦ by
            dsimp only; split_ifs with h
            · exact (ha (h ▸ hj)).elim
            · rfl)
        map_mul' := fun _ _ ↦ rfl }
    have hcard_pi : Nat.card (∀ j : ↥t, G j.val) = ∏ j : ↥t, Nat.card (G j.val) := by
      let _ (j : ↥t) := Fintype.ofFinite (G j.val); simp [Nat.card_eq_fintype_card]
    have hcop_at : (Nat.card (G a)).Coprime (Nat.card (∀ j : ↥t, G j.val)) := by
      rw [hcard_pi]
      exact Nat.Coprime.prod_right fun j _ ↦ hcop (Finset.mem_insert_self a t)
        (Finset.mem_insert_of_mem j.property) fun h ↦ ha (h ▸ j.property)
    rw [elementOrderProdRatio_congr e, elementOrderProdRatio_prod_of_coprime hcop_at,
      Finset.prod_insert ha, ih (hcop.mono (Finset.subset_insert a t))]

/-- Indexed coprime direct-product multiplicativity:
$l(\prod_i G_i) = \prod_i l(G_i)$ whenever the factors have pairwise coprime orders. -/
theorem elementOrderProdRatio_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    elementOrderProdRatio (∀ i, G i) = ∏ i, elementOrderProdRatio (G i) := by
  let e : (∀ i, G i) ≃* (∀ i : (Finset.univ : Finset ι), G i.val) :=
    ⟨⟨fun f i ↦ f i.val, fun f i ↦ f ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩
  rw [elementOrderProdRatio_congr e]
  exact elementOrderProdRatio_pi_finset Finset.univ fun _ _ _ _ hij ↦ hcop hij

/-- For every finite nilpotent group $G$ and Sylow choice $P$,
$l(G) = \prod_{p \mid |G|} l(P_p)$. -/
theorem elementOrderProdRatio_eq_prod_sylow_of_isNilpotent {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] (P : (p : (Nat.card G).primeFactors) → Sylow p.val G) :
    elementOrderProdRatio G =
      ∏ p : (Nat.card G).primeFactors, elementOrderProdRatio (P p : Subgroup G) := by
  rw [← elementOrderProdRatio_congr (Group.IsNilpotent.sylowChoiceDirectProductEquiv P)]
  refine elementOrderProdRatio_pi_of_pairwise_coprime fun p q hpq ↦ ?_
  have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩
  exact IsPGroup.coprime_card_of_ne p.val q.val (fun h ↦ hpq (Subtype.ext h)) _ _
    (P p).isPGroup (P q).isPGroup

end SylowQuotientAndNilpotent

/-! ### The Function $\theta_p$ and Prime-Order Self-Centralizing Semidirect Products -/

section ThetaAndPrimeSelfCentralizing

/-- Auxiliary real function $\theta_p(x) = p^{(-1 + p - p x) / (p x)}$ governing the geometric
element-order mean ratio of a semidirect product $C_p \rtimes H$ with self-centralizing normal
Sylow $p$-subgroup of prime order $p$. -/
noncomputable def elementOrderTheta (p : ℕ) (x : ℝ) : ℝ :=
  (p : ℝ) ^ ((-1 + (p : ℝ) - (p : ℝ) * x) / ((p : ℝ) * x))

/-- Definitional formula for `elementOrderTheta`. -/
theorem elementOrderTheta_def (p : ℕ) (x : ℝ) :
    elementOrderTheta p x =
      (p : ℝ) ^ ((-1 + (p : ℝ) - (p : ℝ) * x) / ((p : ℝ) * x)) := by rfl

@[simp, grind =]
theorem elementOrderTheta_zero_right (p : ℕ) : elementOrderTheta p 0 = 1 := by
  simp [elementOrderTheta_def]

@[simp, grind =]
theorem elementOrderTheta_one_left (x : ℝ) : elementOrderTheta 1 x = 1 := by
  simp [elementOrderTheta_def]

/-- For every positive integer $p$ and real $x$, $\theta_p(x) > 0$. -/
theorem elementOrderTheta_pos {p : ℕ} (hp : 0 < p) (x : ℝ) :
    0 < elementOrderTheta p x :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _

/-- For every integer $p \ge 2$, $x \mapsto \theta_p(x)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_elementOrderTheta {p : ℕ} (hp : 2 ≤ p) :
    StrictAntiOn (elementOrderTheta p) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hp1 : (1 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hx_pos : (0 : ℝ) < x := hx
  have hy_pos : (0 : ℝ) < y := hy
  rw [elementOrderTheta_def, elementOrderTheta_def]
  refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
  have hexp : ∀ t : ℝ, t ≠ 0 →
      (-1 + (p : ℝ) - (p : ℝ) * t) / ((p : ℝ) * t) = (((p : ℝ) - 1) / (p : ℝ)) * t⁻¹ - 1 :=
    fun t ht ↦ by field_simp [hp_pos.ne', ht]; ring
  rw [hexp y hy_pos.ne', hexp x hx_pos.ne']
  exact sub_lt_sub_right
    (mul_lt_mul_of_pos_left (inv_strictAnti₀ hx_pos hxy) (div_pos (by linarith) hp_pos)) 1

private lemma elementOrderProd_of_prime_card {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card H = p) : elementOrderProd H = p ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let e : Multiplicative (ZMod p) ≃* H := hcard ▸ zmodCyclicMulEquiv (isCyclic_of_prime_card hcard)
  have h1 := elementOrderProd_zmod_pow hp 1
  rw [pow_one, Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)] at h1
  simpa [← elementOrderProd_congr e] using h1

/-- If $P \unlhd G$ has prime order $p$ and is complemented by $H \le G$ with $\gcd(p, |H|) = 1$
and $C_G(P) \sqcap H = \bot$, then $l(G) = \theta_p(|H|) \cdot l(H)$. -/
theorem elementOrderProdRatio_eq_theta_mul_of_prime_card {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P H : Subgroup G} [P.Normal] (hp : p.Prime) (hcardP : Nat.card P = p)
    (hcop : p.Coprime (Nat.card H))
    (hcent_inf : Subgroup.centralizer (P : Set G) ⊓ H = ⊥) (hcompl : P.IsComplement' H) :
    elementOrderProdRatio G =
      elementOrderTheta p (Nat.card H) * elementOrderProdRatio H := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic P := isCyclic_of_prime_card hcardP
  have hP_pgroup : IsPGroup p P := IsPGroup.of_card (n := 1) (by simpa using hcardP)
  have hcard_inf : Nat.card ↥(Subgroup.centralizer (P : Set G) ⊓ H) = 1 := by rw [hcent_inf]; simp
  have hprodG : elementOrderProd G = p ^ (p - 1) * elementOrderProd H ^ p := by
    rw [elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup hp hP_pgroup hcop hcompl,
      hcard_inf, pow_one, elementOrderProd_of_prime_card hp hcardP, hcardP]
  have hcardG : Nat.card G = p * Nat.card H := by rw [← hcompl.card_mul_card, hcardP]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hH_pos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hρH_nonneg : (0 : ℝ) ≤ elementOrderProd H := Nat.cast_nonneg _
  rw [elementOrderProdRatio_def G, elementOrderProdRatio_def H,
    elementOrderTheta_def, hprodG, hcardG]; push_cast
  rw [Real.mul_rpow (pow_nonneg hp_pos.le _) (pow_nonneg hρH_nonneg _),
    ← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast (elementOrderProd H : ℝ),
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hρH_nonneg, mul_div_mul_comm]
  congr 1
  · rw [show (p : ℝ) ^ (((p - 1 : ℕ) : ℝ) * ((p : ℝ) * (Nat.card H : ℝ))⁻¹) / (p : ℝ) =
        (p : ℝ) ^ (((p - 1 : ℕ) : ℝ) * ((p : ℝ) * (Nat.card H : ℝ))⁻¹ - 1) by
      rw [Real.rpow_sub hp_pos, Real.rpow_one], Nat.cast_sub hp.one_le, Nat.cast_one]
    congr 1; field_simp; ring
  · congr 2; field_simp

private lemma coprime_card_of_sylow_complement {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) {H : Subgroup G}
    (hcompl : (P : Subgroup G).IsComplement' H) : p.Coprime (Nat.card H) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcardH_idx : Nat.card H = (P : Subgroup G).index :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (hcompl.card_mul_card.trans (P : Subgroup G).card_mul_index.symm)
  rw [hcardH_idx]; exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index

/-- For a finite group $G = P H$ with normal Sylow $p$-subgroup $P \cong C_p$ satisfying
$C_G(P) = P$ and complement $H$, $l(G) = \theta_p(|H|) \cdot l(H)$. -/
theorem elementOrderProdRatio_eq_theta_mul_of_prime_selfCentralizing {G : Type*}
    [Group G] [Finite G] {p : ℕ} (P : Sylow p G) [(P : Subgroup G).Normal] {H : Subgroup G}
    (hp : p.Prime) (hcardP : Nat.card P = p)
    (hcent : Subgroup.centralizer ((P : Subgroup G) : Set G) = P)
    (hcompl : (P : Subgroup G).IsComplement' H) :
    elementOrderProdRatio G =
      elementOrderTheta p (Nat.card H) * elementOrderProdRatio H :=
  elementOrderProdRatio_eq_theta_mul_of_prime_card hp hcardP
    (coprime_card_of_sylow_complement hp P hcompl)
    (by rw [hcent]; exact disjoint_iff.mp hcompl.disjoint) hcompl

private lemma card_complement_dvd_pred_of_prime_selfCentralizing {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {P H : Subgroup G} [P.Normal] (hcardP : Nat.card P = p)
    (hcent_inf : Subgroup.centralizer (P : Set G) ⊓ H = ⊥) : Nat.card H ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic P := isCyclic_of_prime_card hcardP
  let φ : H →* MulAut P := P.normalizerMonoidHom.comp
    (Subgroup.inclusion Subgroup.le_normalizer_of_normal)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro y hy
    have hker : (⟨y.val, Subgroup.le_normalizer_of_normal y.property⟩ : Subgroup.normalizer P) ∈
        P.normalizerMonoidHom.ker := hy
    rw [P.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at hker
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hcent_inf ▸ ⟨hker, y.property⟩)))
  have hdvd : Nat.card H ∣ Nat.card (MulAut P) := Subgroup.card_dvd_of_injective φ hφ_inj
  rwa [IsCyclic.card_mulAut P, hcardP, Nat.totient_prime hp] at hdvd

private lemma nonempty_mulEquiv_dihedral_of_prime_selfCentralizing_card_two {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) {P H : Subgroup G} [P.Normal] (hcardP : Nat.card P = p)
    (hcent_inf : Subgroup.centralizer (P : Set G) ⊓ H = ⊥) (hcompl : P.IsComplement' H)
    (hcardH : Nat.card H = 2) : Nonempty (G ≃* DihedralGroup p) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcycP : IsCyclic P := isCyclic_of_prime_card hcardP
  have hcycH : IsCyclic H := isCyclic_of_prime_card hcardH
  obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcycP
  obtain ⟨h₀, hh₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcycH
  let a : G := g₀.val; let s : G := h₀.val
  have ha_ord : orderOf a = p := by rw [Subgroup.orderOf_coe, hg₀, hcardP]
  have hs_ord : orderOf s = 2 := by rw [Subgroup.orderOf_coe, hh₀, hcardH]
  have hs_sq : s * s = 1 := by rw [← sq, ← hs_ord, pow_orderOf_eq_one]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs_sq
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hs_ord; omega
  have hP_eq : Subgroup.zpowers a = P := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr g₀.property) (by rw [Nat.card_zpowers, ha_ord, hcardP])
  have hH_eq : Subgroup.zpowers s = H := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr h₀.property) (by rw [Nat.card_zpowers, hs_ord, hcardH])
  let b : G := a * (s * a * s⁻¹)
  have hsa_mem : s * a * s⁻¹ ∈ P := ‹P.Normal›.conj_mem a g₀.property s
  have hb_mem : b ∈ P := P.mul_mem g₀.property hsa_mem
  have hs_conj_b : s * b * s⁻¹ = b := by
    let _ : CommGroup P := hcycP.commGroup
    have hcomm : (s * a * s⁻¹) * a = a * (s * a * s⁻¹) :=
      congrArg Subtype.val (mul_comm (⟨s * a * s⁻¹, hsa_mem⟩ : P) ⟨a, g₀.property⟩)
    calc s * (a * (s * a * s⁻¹)) * s⁻¹
        = (s * a * s⁻¹) * ((s * s) * a * (s⁻¹ * s⁻¹)) := by group
      _ = (s * a * s⁻¹) * a := by rw [hs_sq, hs_inv, hs_sq]; group
      _ = b := hcomm
  have hb_eq1 : b = 1 := by
    by_contra hb_ne
    have hb_ord : orderOf b = p := by
      have hdvd : orderOf b ∣ p := by
        have h1 := orderOf_dvd_natCard (⟨b, hb_mem⟩ : P)
        rwa [← Subgroup.orderOf_coe, hcardP] at h1
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (mt orderOf_eq_one_iff.mp hb_ne)
    have hP_eq_b : Subgroup.zpowers b = P := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr hb_mem) (by rw [Nat.card_zpowers, hb_ord, hcardP])
    have hs_conj_b' : s * b * s = b := by rwa [hs_inv] at hs_conj_b
    have hs_comm_b : Commute b s := by
      change b * s = s * b
      calc b * s = (s * b * s) * s := by rw [hs_conj_b']
        _ = s * b * (s * s) := by group
        _ = s * b := by rw [hs_sq, mul_one]
    have hs_cent : s ∈ Subgroup.centralizer (P : Set G) := by
      rw [← hP_eq_b, Subgroup.mem_centralizer_iff]
      rintro x ⟨z, rfl⟩; exact hs_comm_b.zpow_left z
    exact hs_ne1 (Subgroup.mem_bot.mp (hcent_inf ▸ ⟨hs_cent, h₀.property⟩))
  have hb_eq1' : a * (s * a * s) = 1 := by dsimp [b] at hb_eq1; rwa [hs_inv] at hb_eq1
  let t : G := s * a
  have ht_sq : t * t = 1 := by
    calc (s * a) * (s * a) = s * (a * (s * a * s)) * s⁻¹ := by group
      _ = 1 := by rw [hb_eq1', mul_one, mul_inv_cancel]
  have ht_ne1 : t ≠ 1 := fun ht1 ↦ hs_ne1 (Subgroup.mem_bot.mp
    (disjoint_iff.mp hcompl.disjoint ▸ ⟨eq_inv_of_mul_eq_one_left ht1 ▸ P.inv_mem g₀.property,
        h₀.property⟩))
  have hst : s * t = a := by dsimp [t]; rw [← mul_assoc, hs_sq, one_mul]
  have hgen : Subgroup.closure ({s, t} : Set G) = ⊤ := by
    let K := Subgroup.closure ({s, t} : Set G)
    have hsK : s ∈ K := Subgroup.subset_closure (Set.mem_insert s {t})
    have haK : a ∈ K := hst ▸ K.mul_mem hsK (Subgroup.subset_closure (Set.mem_insert_of_mem s rfl))
    exact top_le_iff.mp (hcompl.sup_eq_top ▸
      sup_le (hP_eq ▸ Subgroup.zpowers_le.mpr haK) (hH_eq ▸ Subgroup.zpowers_le.mpr hsK))
  obtain ⟨e⟩ := TauCeti.nonempty_dihedralGroup_mulEquiv hs_sq ht_sq hs_ne1 ht_ne1
    (hst.symm ▸ ha_ord) hgen
  exact ⟨e.symm⟩

private lemma bounds_of_prime_selfCentralizing_odd_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) {P H : Subgroup G} [P.Normal] (hcardP : Nat.card P = p)
    (hcop : p.Coprime (Nat.card H))
    (hcent_inf : Subgroup.centralizer (P : Set G) ⊓ H = ⊥) (hcompl : P.IsComplement' H)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hcardH : Nat.card H = q) :
    (p : ℝ)⁻¹ < elementOrderProdRatio G ∧
      elementOrderProdRatio G < elementOrderProdRatio (DihedralGroup p) := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hq_dvd : q ∣ p - 1 :=
    hcardH ▸ card_complement_dvd_pred_of_prime_selfCentralizing hp hcardP hcent_inf
  have h2_dvd : 2 ∣ p - 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); exact ⟨k, by omega⟩
  have h2q_cop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd; omega
  have h2q_lt_p : 2 * q < p := by
    have := Nat.le_of_dvd (by omega) (h2q_cop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd); omega
  have : IsCyclic P := isCyclic_of_prime_card hcardP
  have hP_pgroup : IsPGroup p P := IsPGroup.of_card (n := 1) (by simpa using hcardP)
  have hcard_inf : Nat.card ↥(Subgroup.centralizer (P : Set G) ⊓ H) = 1 := by rw [hcent_inf]; simp
  have hprodG : elementOrderProd G = p ^ (p - 1) * q ^ (p * (q - 1)) := by
    rw [elementOrderProd_eq_of_isComplement'_of_isCyclic_isPGroup hp hP_pgroup hcop hcompl,
      hcard_inf, pow_one, elementOrderProd_of_prime_card hp hcardP,
      elementOrderProd_of_prime_card hq hcardH, hcardP, ← pow_mul, mul_comm (q - 1) p]
  have hcardG : Nat.card G = p * q := by rw [← hcompl.card_mul_card, hcardP, hcardH]
  have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hpq_posR : (0 : ℝ) < (p : ℝ) * (q : ℝ) := mul_pos hp_posR hq_posR
  refine ⟨?_, ?_⟩
  · have hnat_lo : q ^ (p * q) < elementOrderProd G := by
      have hp_mul_qp : p * q ^ p < p ^ p :=
        calc p * q ^ p < 2 ^ p * q ^ p :=
              Nat.mul_lt_mul_of_pos_right p.lt_two_pow_self (pow_pos hq.pos p)
          _ = (2 * q) ^ p := (mul_pow 2 q p).symm
          _ < p ^ p := Nat.pow_lt_pow_left h2q_lt_p hp.ne_zero
      have hqp_lt : q ^ p < p ^ (p - 1) := Nat.lt_of_mul_lt_mul_left (a := p)
        (by rwa [← pow_succ', show p - 1 + 1 = p by omega])
      rw [hprodG, show p * q = p + p * (q - 1) by zify [(by omega : 1 ≤ q)]; ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hqp_lt (pow_pos hq.pos _)
    have hloR : ((q : ℝ) ^ (p * q)) < (elementOrderProd G : ℝ) := by exact_mod_cast hnat_lo
    have hroot : (q : ℝ) < (elementOrderProd G : ℝ) ^ (((p : ℝ) * (q : ℝ))⁻¹) := by
      refine Eq.trans_lt ?_ (Real.rpow_lt_rpow (by positivity) hloR (inv_pos.mpr hpq_posR))
      rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_posR.le]
      push_cast; rw [mul_inv_cancel₀ hpq_posR.ne', Real.rpow_one]
    rw [elementOrderProdRatio_def, hcardG]; push_cast
    calc (p : ℝ)⁻¹ = (q : ℝ) / ((p : ℝ) * (q : ℝ)) := by field_simp
      _ < (elementOrderProd G : ℝ) ^ (((p : ℝ) * (q : ℝ))⁻¹) / ((p : ℝ) * (q : ℝ)) :=
          div_lt_div_of_pos_right hroot hpq_posR
  · have hexp_le : p * q ≤ 2 * p + 2 * ((p - 1) * (q - 2)) := by
      zify [hp.one_le, (by omega : 2 ≤ q)]; nlinarith
    have hcore_lt : 2 ^ (p * q) < q ^ (2 * p) * p ^ ((p - 1) * (q - 2)) :=
      calc 2 ^ (p * q)
          ≤ 2 ^ (2 * p + 2 * ((p - 1) * (q - 2))) := Nat.pow_le_pow_right (by decide) hexp_le
        _ = 2 ^ (2 * p) * 4 ^ ((p - 1) * (q - 2)) := by
            rw [pow_add, pow_mul 2 2 ((p - 1) * (q - 2))]; rfl
        _ < q ^ (2 * p) * 4 ^ ((p - 1) * (q - 2)) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.pow_lt_pow_left (by omega : 2 < q) (by positivity : 2 * p ≠ 0))
              (pow_pos (by decide) _)
        _ ≤ q ^ (2 * p) * p ^ ((p - 1) * (q - 2)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 4 ≤ p) _)
    have hnat_hi : 2 ^ (2 * p * q) * elementOrderProd G ^ 2 <
        q ^ (2 * p * q) * elementOrderProd (DihedralGroup p) ^ q := by
      rw [hprodG, elementOrderProd_dihedral hp, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_mul]
      have hlhs : 2 ^ (2 * p * q) * (p ^ ((p - 1) * 2) * q ^ (p * (q - 1) * 2)) =
          2 ^ (p * q) * (2 ^ (p * q) * p ^ (2 * (p - 1)) * q ^ (2 * p * (q - 1))) := by
        rw [show 2 * p * q = p * q + p * q by ring, pow_add,
          show (p - 1) * 2 = 2 * (p - 1) by ring,
          show p * (q - 1) * 2 = 2 * p * (q - 1) by ring]; ring
      have hrhs : q ^ (2 * p * q) * (2 ^ (p * q) * p ^ ((p - 1) * q)) =
          (q ^ (2 * p) * p ^ ((p - 1) * (q - 2))) *
            (2 ^ (p * q) * p ^ (2 * (p - 1)) * q ^ (2 * p * (q - 1))) := by
        rw [show 2 * p * q = 2 * p + 2 * p * (q - 1) by zify [(by omega : 1 ≤ q)]; ring,
          show (p - 1) * q = (p - 1) * (q - 2) + 2 * (p - 1) by
            zify [hp.one_le, (by omega : 2 ≤ q)]; ring, pow_add, pow_add]; ring
      rw [hlhs, hrhs]
      exact Nat.mul_lt_mul_of_pos_right hcore_lt
        (mul_pos (mul_pos (pow_pos two_pos _) (pow_pos hp.pos _)) (pow_pos hq.pos _))
    have h2pq_pos : (0 : ℝ) < 2 * (p : ℝ) * (q : ℝ) := by positivity
    have hhiR : (2 : ℝ) ^ (2 * p * q) * (elementOrderProd G : ℝ) ^ 2 <
        (q : ℝ) ^ (2 * p * q) * (elementOrderProd (DihedralGroup p) : ℝ) ^ q := by
      exact_mod_cast hnat_hi
    have hroot := Real.rpow_lt_rpow (by positivity) hhiR (inv_pos.mpr h2pq_pos)
    have hlhsR : ((2 : ℝ) ^ (2 * p * q) * (elementOrderProd G : ℝ) ^ 2) ^
        ((2 * (p : ℝ) * (q : ℝ))⁻¹) =
        2 * (elementOrderProd G : ℝ) ^ (((p : ℝ) * (q : ℝ))⁻¹) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_natCast (elementOrderProd G : ℝ),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      · push_cast; rw [mul_inv_cancel₀ h2pq_pos.ne', Real.rpow_one]
      · congr 1; push_cast; field_simp
    have hrhsR : ((q : ℝ) ^ (2 * p * q) *
        (elementOrderProd (DihedralGroup p) : ℝ) ^ q) ^ ((2 * (p : ℝ) * (q : ℝ))⁻¹) =
        (q : ℝ) * (elementOrderProd (DihedralGroup p) : ℝ) ^ ((2 * (p : ℝ))⁻¹) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (q : ℝ),
        ← Real.rpow_natCast (elementOrderProd _ : ℝ),
        ← Real.rpow_mul hq_posR.le, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      · push_cast; rw [mul_inv_cancel₀ h2pq_pos.ne', Real.rpow_one]
      · congr 1; field_simp
    rw [hlhsR, hrhsR] at hroot
    rw [elementOrderProdRatio_def G, elementOrderProdRatio_def (DihedralGroup p),
      hcardG, DihedralGroup.nat_card]; push_cast
    exact (Eq.trans_lt (by field_simp) (div_lt_div_of_pos_right hroot h2pq_pos)).trans_eq
      (by field_simp)

/-- Let $p > 2$ be an odd prime and $G = P H$ be a finite group with normal Sylow $p$-subgroup
$P \cong C_p$ satisfying $C_G(P) = P$ and complement $H$ of prime order $q$. Either $q = 2$ and
$G \cong D_{2 p}$, or $q \ge 3$ and $p^{-1} < l(G) < l(D_{2 p})$. -/
theorem dihedral_or_bounds_of_prime_selfCentralizing_prime_complement {G : Type*}
    [Group G] [Finite G] {p q : ℕ} (P : Sylow p G) [(P : Subgroup G).Normal] {H : Subgroup G}
    (hp : p.Prime) (hp2 : 2 < p) (hcardP : Nat.card P = p)
    (hcent : Subgroup.centralizer ((P : Subgroup G) : Set G) = P)
    (hcompl : (P : Subgroup G).IsComplement' H) (hq : q.Prime) (hcardH : Nat.card H = q) :
    (q = 2 ∧ Nonempty (G ≃* DihedralGroup p)) ∨
      (3 ≤ q ∧ (p : ℝ)⁻¹ < elementOrderProdRatio G ∧
        elementOrderProdRatio G < elementOrderProdRatio (DihedralGroup p)) := by
  have hcop := coprime_card_of_sylow_complement hp P hcompl
  have hinf : Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H = ⊥ := by
    rw [hcent]; exact disjoint_iff.mp hcompl.disjoint
  rcases eq_or_lt_of_le hq.two_le with rfl | hq2
  · exact Or.inl ⟨rfl, nonempty_mulEquiv_dihedral_of_prime_selfCentralizing_card_two hp hcardP
      hinf hcompl hcardH⟩
  · exact Or.inr ⟨hq2, bounds_of_prime_selfCentralizing_odd_prime hp hp2 hcardP hcop hinf hcompl
      hq hq2 hcardH⟩

end ThetaAndPrimeSelfCentralizing

/-! ### Real Monotonicity Lemmas and Odd-Order Cyclic Groups with Few Prime Factors -/

section MonotonicityAndCyclicFewPrimes

/-- The function $x \mapsto x^{-1 / (x - 1)}$ is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_rpow_neg_inv_sub_one :
    StrictMonoOn (fun x : ℝ ↦ x ^ (-1 / (x - 1))) (Set.Ioi (1 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  have hx1 : (1 : ℝ) < x := hx; have hy1 : (1 : ℝ) < y := hy
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hx_sub : (0 : ℝ) < x - 1 := by linarith
  have hy_sub : (0 : ℝ) < y - 1 := by linarith
  set a : ℝ := (y - x) / (y - 1); set b : ℝ := (x - 1) / (y - 1)
  have ha_pos : 0 < a := div_pos (by linarith) hy_sub
  have hb_pos : 0 < b := div_pos hx_sub hy_sub
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hcomb : a • (1 : ℝ) + b • y = x := by
    change a * 1 + b * y = x; dsimp [a, b]; field_simp; ring
  have hconc := strictConcaveOn_log_Ioi.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hy0
    (by linarith : (1 : ℝ) ≠ y) ha_pos hb_pos hab
  rw [hcomb, Real.log_one, smul_zero, zero_add, smul_eq_mul] at hconc
  have hlog_div : Real.log y / (y - 1) < Real.log x / (x - 1) := by
    rw [div_lt_div_iff₀ hy_sub hx_sub]
    have h1 := mul_lt_mul_of_pos_left hconc hy_sub
    have hlhs : (y - 1) * (b * Real.log y) = (x - 1) * Real.log y := by dsimp [b]; field_simp
    linarith
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hy0]
  refine Real.exp_lt_exp.mpr ?_
  have heq : ∀ t : ℝ, Real.log t * (-1 / (t - 1)) = -(Real.log t / (t - 1)) := fun t ↦ by ring
  rw [heq x, heq y, neg_lt_neg_iff]; exact hlog_div

/-- The dihedral mean profile $x \mapsto 2^{-1 / 2} \cdot x^{-(x + 1) / (2 x)}$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_dihedralProdRatio :
    StrictAntiOn
      (fun x : ℝ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-((x + 1) / (2 * x))))
      (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx; have hy0 : (0 : ℝ) < y := hy
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos two_pos _)
  rw [Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hx0]
  refine Real.exp_lt_exp.mpr ?_
  have hlog_diff : (y - x) / y < Real.log y - Real.log x := by
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hx0 hy0) ((div_lt_one hy0).mpr hxy).ne
    rw [Real.log_div hx0.ne' hy0.ne'] at h1
    have h2 : x / y - 1 = -((y - x) / y) := by field_simp; ring
    linarith
  have hnum_pos : 0 < x * (y + 1) * (Real.log y - Real.log x) - (y - x) * Real.log x := by
    have h1 := mul_lt_mul_of_pos_left hlog_diff (by positivity : 0 < x * (y + 1))
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx0) (by linarith : 0 ≤ y - x)
    have hid : x * (y + 1) * ((y - x) / y) - (y - x) * (x - 1) =
        (y - x) * (x + y) / y := by field_simp; ring
    have hpos_rhs : 0 < (y - x) * (x + y) / y := div_pos (mul_pos (by linarith) (by linarith)) hy0
    linarith
  have hprod_lt : Real.log x * ((x + 1) / (2 * x)) < Real.log y * ((y + 1) / (2 * y)) := by
    suffices h : 0 < 2 * x * y *
        (Real.log y * ((y + 1) / (2 * y)) - Real.log x * ((x + 1) / (2 * x))) from
      sub_pos.mp (pos_of_mul_pos_right h (by positivity))
    rwa [show 2 * x * y * (Real.log y * ((y + 1) / (2 * y)) - Real.log x * ((x + 1) / (2 * x))) =
      x * (y + 1) * (Real.log y - Real.log x) - (y - x) * Real.log x by field_simp; ring]
  linarith

/-- For primes $p < q$, $l(D_{2 q}) < l(D_{2 p})$. -/
theorem elementOrderProdRatio_dihedral_strictAnti {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) :
    elementOrderProdRatio (DihedralGroup q) <
      elementOrderProdRatio (DihedralGroup p) := by
  rw [elementOrderProdRatio_dihedral hq, elementOrderProdRatio_dihedral hp]
  exact strictAntiOn_dihedralProdRatio (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr hq.pos)
    (Nat.cast_lt.mpr hpq)

/-- The quotient profile $x \mapsto 2^{-1 / 2} \cdot x^{(1 - x) / (2 x)}$ is strictly decreasing
on $[3, \infty)$. -/
theorem strictAntiOn_dihedralOverPrimeProdRatio :
    StrictAntiOn
      (fun x : ℝ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ ((1 - x) / (2 * x)))
      (Set.Ici (3 : ℝ)) := by
  intro x hx y _ hxy
  have hx3 : (3 : ℝ) ≤ x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos two_pos _)
  have hexp_lt : (1 - y) / (2 * y) < (1 - x) / (2 * x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc y ^ ((1 - y) / (2 * y))
      < y ^ ((1 - x) / (2 * x)) := Real.rpow_lt_rpow_of_exponent_lt hy1 hexp_lt
    _ = (y ^ ((x - 1) / (2 * x)))⁻¹ := by rw [← Real.rpow_neg hy0.le]; congr 1; ring
    _ < (x ^ ((x - 1) / (2 * x)))⁻¹ := inv_strictAnti₀ (Real.rpow_pos_of_pos hx0 _)
        (Real.rpow_lt_rpow hx0.le hxy (div_pos (by linarith) (by positivity)))
    _ = x ^ ((1 - x) / (2 * x)) := by rw [← Real.rpow_neg hx0.le]; congr 1; ring

/-- The rational quotient profile $x \mapsto (x^2 + x + 1) / (4 (x^2 - x + 1))$ is strictly
decreasing on $[3, \infty)$. -/
theorem strictAntiOn_dihedralOverPrimeSumRatio :
    StrictAntiOn
      (fun x : ℝ ↦ (x ^ 2 + x + 1) / (4 * (x ^ 2 - x + 1)))
      (Set.Ici (3 : ℝ)) := by
  intro x hx y _ hxy
  have hx3 : (3 : ℝ) ≤ x := hx
  rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have _hid : (x ^ 2 + x + 1) * (4 * (y ^ 2 - y + 1)) -
      (y ^ 2 + y + 1) * (4 * (x ^ 2 - x + 1)) = 8 * (y - x) * (x * y - 1) := by ring
  have hpos : 0 < 8 * (y - x) * (x * y - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
  linarith

private lemma nat_lt_two_pow_sub_two : ∀ {n : ℕ}, 5 ≤ n → n < 2 ^ (n - 2)
  | 5, _ => by decide
  | k + 6, _ => by
    have ih := nat_lt_two_pow_sub_two (n := k + 5) (by omega)
    have hpow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [pow_succ']
    change k + 6 < 2 ^ (k + 4); change k + 5 < 2 ^ (k + 3) at ih; omega

private lemma prime_pow_add_one_lt_two_pow_mul_pred {p : ℕ} (hp5 : 5 ≤ p) :
    p ^ (p + 1) < 2 ^ (p * (p - 1)) := by
  have h1 : p ^ (p + 1) < (2 ^ (p - 2)) ^ (p + 1) :=
    Nat.pow_lt_pow_left (nat_lt_two_pow_sub_two hp5) (by omega)
  rw [← pow_mul] at h1
  refine h1.trans_le (Nat.pow_le_pow_right (by decide) ?_)
  zify [(by omega : 1 ≤ p), (by omega : 2 ≤ p)]; nlinarith

private lemma sylow_cyclic_lower_bound {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {q : ℕ} (hq_mem : q ∈ (Nat.card G).primeFactors) (S : Sylow q G) :
    (q : ℝ) ^ (-1 / ((q : ℝ) - 1)) < elementOrderProdRatio (S : Subgroup G) := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem; have : Fact q.Prime := ⟨hq⟩
  have ha_pos : 1 ≤ (Nat.card G).factorization q :=
    hq.factorization_pos_of_dvd Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
  have hcycS : IsCyclic (S : Subgroup G) :=
    isCyclic_of_injective (S : Subgroup G).subtype (S : Subgroup G).subtype_injective
  let e : Multiplicative (ZMod (q ^ (Nat.card G).factorization q)) ≃* (S : Subgroup G) :=
    S.card_eq_multiplicity ▸ zmodCyclicMulEquiv hcycS
  rw [← elementOrderProdRatio_congr e]
  exact (elementOrderProdRatio_zmod_pow_bounds hq ha_pos).1.1

/-- Let $G$ be a finite cyclic group of odd order and let $p$ be the smallest prime divisor of
$|G|$. If $|G|$ has at most $(p + 1) / 2$ distinct prime divisors, then $l(D_{2 p}) < l(G)$. -/
theorem elementOrderProdRatio_gt_dihedral_of_odd_card_primeFactors_le {G : Type*}
    [Group G] [Finite G] [IsCyclic G] {p : ℕ} (hodd : Odd (Nat.card G)) (hp : p.Prime)
    (hp_dvd : p ∣ Nat.card G) (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hcard_pf : (Nat.card G).primeFactors.card ≤ (p + 1) / 2) :
    elementOrderProdRatio (DihedralGroup p) < elementOrderProdRatio G := by
  classical
  let _ : CommGroup G := ‹IsCyclic G›.commGroup
  have : Group.IsNilpotent G := CommGroup.isNilpotent
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le
    (fun h2 ↦ hodd.not_two_dvd_nat (h2.symm ▸ hp_dvd))
  let P : (q : (Nat.card G).primeFactors) → Sylow q.val G := fun q ↦ by
    have : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩; exact default
  have hp_mem : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.card_pos.ne'⟩
  have hfactor_gt : ∀ q : (Nat.card G).primeFactors,
      (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) < elementOrderProdRatio (P q : Subgroup G) := fun q ↦ by
    have hq_prime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
    have hlo := sylow_cyclic_lower_bound q.property (P q)
    rcases eq_or_lt_of_le (hp_min q.val hq_prime
        (Nat.dvd_of_mem_primeFactors q.property)) with hpeq | hplt
    · rw [hpeq]; exact hlo
    · exact (strictMonoOn_rpow_neg_inv_sub_one
        (Set.mem_Ioi.mpr (by exact_mod_cast hp.one_lt))
        (Set.mem_Ioi.mpr (by exact_mod_cast hq_prime.one_lt)) (Nat.cast_lt.mpr hplt)).trans hlo
  rw [elementOrderProdRatio_eq_prod_sylow_of_isNilpotent P]
  rcases eq_or_lt_of_le hp3 with rfl | hp4
  · have _hcard_le2 : (Nat.card G).primeFactors.card ≤ 2 := by simpa using hcard_pf
    have hr_pos : 1 ≤ (Nat.card G).primeFactors.card := Finset.one_le_card.mpr ⟨3, hp_mem⟩
    have hp0 : (⟨3, hp_mem⟩ : (Nat.card G).primeFactors) ∈ Finset.univ := Finset.mem_univ _
    rcases (by omega : (Nat.card G).primeFactors.card = 1 ∨
        (Nat.card G).primeFactors.card = 2) with hr1 | hr2
    · have huniv : (Finset.univ : Finset (Nat.card G).primeFactors) = {⟨3, hp_mem⟩} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hp0, fun q hq ↦ ?_⟩
        have hc : (Finset.univ : Finset (Nat.card G).primeFactors).card = 1 := by simp [hr1]
        exact Finset.card_le_one.mp hc.le q hq ⟨3, hp_mem⟩ hp0
      rw [huniv, Finset.prod_singleton]
      exact (((elementOrderProdRatio_zmod_pow_bounds Nat.prime_three (n := 1) le_rfl).2
        (by decide)).2.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))).trans
        (hfactor_gt ⟨3, hp_mem⟩)
    · have herase_card : ((Finset.univ : Finset (Nat.card G).primeFactors).erase
          ⟨3, hp_mem⟩).card = 1 := by
        rw [Finset.card_erase_of_mem hp0, Finset.card_univ, Fintype.card_coe, hr2]
      obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp herase_card
      have hq₀_ne : q₀ ≠ ⟨3, hp_mem⟩ :=
        (Finset.mem_erase.mp (hq₀_eq ▸ Finset.mem_singleton_self q₀)).1
      have hq₀_prime : q₀.val.Prime := Nat.prime_of_mem_primeFactors q₀.property
      have hq₀_dvd : q₀.val ∣ Nat.card G := Nat.dvd_of_mem_primeFactors q₀.property
      have hq₀_ge5 : 5 ≤ q₀.val := by
        by_contra hlt; have := hq₀_prime.two_le
        interval_cases hqv : q₀.val
        · exact hodd.not_two_dvd_nat (hqv ▸ hq₀_dvd)
        · exact hq₀_ne (Subtype.ext hqv)
        · exact absurd hq₀_prime (by decide)
      have hq₀_lo : (5 : ℝ) ^ (-1 / ((5 : ℝ) - 1)) <
          elementOrderProdRatio (P q₀ : Subgroup G) := by
        have hlo := sylow_cyclic_lower_bound q₀.property (P q₀)
        rcases eq_or_lt_of_le hq₀_ge5 with h5 | hgt5
        · have hq5 : (q₀.val : ℝ) = 5 := by exact_mod_cast h5.symm
          simpa only [hq5] using hlo
        · exact (strictMonoOn_rpow_neg_inv_sub_one (Set.mem_Ioi.mpr (by norm_num))
            (Set.mem_Ioi.mpr (by exact_mod_cast hq₀_prime.one_lt))
            (Nat.cast_lt.mpr hgt5)).trans hlo
      rw [← Finset.mul_prod_erase Finset.univ _ hp0, hq₀_eq, Finset.prod_singleton]
      have hprod_lo : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ (-(1 / 4 : ℝ)) <
          elementOrderProdRatio (P ⟨3, hp_mem⟩ : Subgroup G) *
            elementOrderProdRatio (P q₀ : Subgroup G) :=
        mul_lt_mul'' (by convert hfactor_gt ⟨3, hp_mem⟩ using 2; norm_num)
          (by convert hq₀_lo using 2; norm_num) (by positivity) (by positivity)
      refine lt_trans ?_ hprod_lo
      rw [elementOrderProdRatio_dihedral Nat.prime_three]
      have h12 : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(((3 : ℝ) + 1) / (2 * (3 : ℝ))))) ^
            (12 : ℝ) <
          ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (12 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 5)]; norm_num
      by_contra! hle
      exact h12.not_ge (Real.rpow_le_rpow (by positivity) hle (by norm_num))
  · have hp5 : 5 ≤ p :=
      (eq_or_lt_of_le (show 4 ≤ p from hp4)).resolve_left fun h4 ↦ absurd (h4 ▸ hp) (by decide)
    set r := (Nat.card G).primeFactors.card
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    let p_pf : (Nat.card G).primeFactors := ⟨p, hp_mem⟩
    have hp0 : p_pf ∈ Finset.univ := Finset.mem_univ _
    have hprod_gt : ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ r <
        ∏ q : (Nat.card G).primeFactors, elementOrderProdRatio (P q : Subgroup G) := by
      have hcard_univ : (Finset.univ : Finset (Nat.card G).primeFactors).card = r := by simp [r]
      rw [← hcard_univ, ← Finset.prod_const, ← Finset.mul_prod_erase Finset.univ _ hp0,
        ← Finset.mul_prod_erase Finset.univ
          (fun q ↦ elementOrderProdRatio (P q : Subgroup G)) hp0]
      have hprod_le_aux : ∀ s : Finset (Nat.card G).primeFactors,
          ∏ _x ∈ s, ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ≤
            ∏ x ∈ s, elementOrderProdRatio (P x : Subgroup G) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => norm_num
        | insert q t hqt ih =>
          rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
          exact mul_le_mul (hfactor_gt q).le ih (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (elementOrderProdRatio_pos _).le
      set c := ∏ _x ∈ Finset.univ.erase p_pf, ((p : ℝ) ^ (-1 / ((p : ℝ) - 1)))
      set d := ∏ x ∈ Finset.univ.erase p_pf, elementOrderProdRatio (P x : Subgroup G)
      have hc_pos : 0 < c := Finset.prod_pos fun _ _ ↦ by positivity
      exact (mul_lt_mul_of_pos_right (hfactor_gt p_pf) hc_pos).trans_le
        (mul_le_mul_of_nonneg_left (hprod_le_aux _) (elementOrderProdRatio_pos _).le)
    have hr_le : (r : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
      have h2rR : (2 : ℝ) * (r : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast (show 2 * r ≤ p + 1 by omega)
      linarith
    have hmid_le : (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * ((p : ℝ) - 1)))) ≤
        ((p : ℝ) ^ (-1 / ((p : ℝ) - 1))) ^ r := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [show (-1 / ((p : ℝ) - 1)) * (r : ℝ) = -((r : ℝ) / ((p : ℝ) - 1)) by ring,
        neg_le_neg_iff, div_le_div_iff₀ hp1_pos (mul_pos two_pos hp1_pos)]; nlinarith
    have hd_lt : elementOrderProdRatio (DihedralGroup p) <
        (p : ℝ) ^ (-(((p : ℝ) + 1) / (2 * ((p : ℝ) - 1)))) := by
      rw [elementOrderProdRatio_dihedral hp]
      have hnat_pow : ((p : ℝ) ^ (p + 1)) < (2 : ℝ) ^ (p * (p - 1)) := by
        exact_mod_cast prime_pow_add_one_lt_two_pow_mul_pred hp5
      have hden_pos : (0 : ℝ) < 2 * (p : ℝ) * ((p : ℝ) - 1) := by positivity
      have hrpow_lt := Real.rpow_lt_rpow (by positivity) hnat_pow (inv_pos.mpr hden_pos)
      rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
        show ((p : ℝ) * ((p : ℝ) - 1)) * (2 * (p : ℝ) * ((p : ℝ) - 1))⁻¹ = (1 / 2 : ℝ) by
          field_simp] at hrpow_lt
      have hinv_lt := inv_strictAnti₀ (Real.rpow_pos_of_pos hp_pos _) hrpow_lt
      rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_neg hp_pos.le] at hinv_lt
      refine (mul_lt_mul_of_pos_right hinv_lt
        (Real.rpow_pos_of_pos hp_pos (-(((p : ℝ) + 1) / (2 * (p : ℝ)))))).trans_eq ?_
      rw [← Real.rpow_add hp_pos]; congr 1
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_pos.ne', hp1_ne]; ring
    exact (hd_lt.trans_le hmid_le).trans hprod_gt

end MonotonicityAndCyclicFewPrimes

/-! ### Frattini, $\pi$-Core, and Supersolvable $p$-Nilpotency Criteria -/

section PNilpotentCriteria

private lemma isPiGroup_piCore_general {G : Type*} [Group G] (π : Set ℕ) :
    IsPiGroup π (Subgroup.piCore π G) := by
  classical
  let S : Set (Subgroup G) := {K : Subgroup G | K.Normal ∧ IsPiGroup π K}
  let supS (s : Finset S) : Subgroup G := s.sup Subtype.val
  have hfin_pi : ∀ s : Finset S, IsPiGroup π (supS s) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      exact (IsPiGroup.of_bot π G).of_equiv (MulEquiv.subgroupCongr (by simp [supS]))
    | insert k t _ ih =>
      have : k.val.Normal := k.property.1
      exact (k.property.2.sup_of_normal_left ih).of_equiv
        (MulEquiv.subgroupCongr (Finset.sup_insert : supS (insert k t) = k.val ⊔ supS t).symm)
  let U : Subgroup G :=
    { carrier := {x : G | ∃ s : Finset S, x ∈ supS s}
      one_mem' := ⟨∅, one_mem _⟩
      mul_mem' := fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦
        ⟨s₁ ∪ s₂, mul_mem ((Finset.sup_mono Finset.subset_union_left : supS s₁ ≤ _) h₁)
          ((Finset.sup_mono Finset.subset_union_right : supS s₂ ≤ _) h₂)⟩
      inv_mem' := fun ⟨s, hs⟩ ↦ ⟨s, inv_mem hs⟩ }
  have hle : Subgroup.piCore π G ≤ U := by
    rw [Subgroup.piCore_def, sSup_le_iff]; intro K hK x hx; exact ⟨{⟨K, hK⟩}, by simpa [supS]⟩
  rintro ⟨x, hx⟩
  obtain ⟨s, hs⟩ := hle hx
  obtain ⟨hfin, hmem⟩ := hfin_pi s ⟨x, hs⟩
  have hord : orderOf (⟨x, hs⟩ : ↥(supS s)) = orderOf (⟨x, hx⟩ : Subgroup.piCore π G) := by
    rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
  rw [← orderOf_pos_iff] at hfin ⊢
  exact ⟨hord ▸ hfin, fun p hp hdvd ↦ hmem p hp (hord.symm ▸ hdvd)⟩

/-- For any group $G$, set of natural numbers $\pi$, and normal subgroup $N \unlhd G$,
$O_\pi(N) \le O_\pi(G)$ (`(Subgroup.piCore π N).map N.subtype ≤ Subgroup.piCore π G`). -/
theorem piCore_map_subtype_le_of_normal {G : Type*} [Group G] {π : Set ℕ}
    {N : Subgroup G} [N.Normal] :
    (Subgroup.piCore π N).map N.subtype ≤ Subgroup.piCore π G := by
  have : ((Subgroup.piCore π N).map N.subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  exact Subgroup.le_piCore_of_isPiGroup ((isPiGroup_piCore_general π).map N.subtype)

/-- If $G / O_{p'}(G)$ is $p$-nilpotent for a finite group $G$, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_quotient_piCore {p : ℕ} {G : Type*} [Group G] [Finite G]
    (h : Group.IsPNilpotent p (G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G)) :
    Group.IsPNilpotent p G := by
  rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore] at h ⊢
  exact h.of_equiv
    ((QuotientGroup.quotientMulEquivOfEq (Subgroup.piCore_quotient_piCore_eq_bot _ G)).trans
      QuotientGroup.quotientBot)

private lemma comap_piCore_quotient_props {p : ℕ} {K : Type*} [Group K] [Finite K]
    {N : Subgroup K} [N.Normal] (hKN : Group.IsPNilpotent p (K ⧸ N)) :
    let U := (Subgroup.piCore ({p}ᶜ : Set ℕ) (K ⧸ N)).comap (QuotientGroup.mk' N)
    N ≤ U ∧ Nonempty ((U ⧸ N.subgroupOf U) ≃* Subgroup.piCore ({p}ᶜ : Set ℕ) (K ⧸ N)) ∧
      IsPiGroup ({p}ᶜ : Set ℕ) (U ⧸ N.subgroupOf U) ∧ IsPGroup p (K ⧸ U) := by
  let Ū := Subgroup.piCore ({p}ᶜ : Set ℕ) (K ⧸ N)
  let πN := QuotientGroup.mk' N
  let U : Subgroup K := Ū.comap πN
  have hNU : N ≤ U := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap _ _)
  let φU : U →* Ū := (πN.comp U.subtype).codRestrict Ū fun x ↦ x.property
  have hφU_surj : Function.Surjective φU := fun ⟨q, hq⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q; exact ⟨⟨x, hq⟩, rfl⟩
  have hφU_ker : φU.ker = N.subgroupOf U := by
    ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (x : K)
  let eUN : U ⧸ N.subgroupOf U ≃* Ū :=
    (QuotientGroup.quotientMulEquivOfEq hφU_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φU hφU_surj)
  have hker : ((QuotientGroup.mk' Ū).comp πN).ker = U := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let eKU : K ⧸ U ≃* (K ⧸ N) ⧸ Ū :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        ((QuotientGroup.mk'_surjective Ū).comp (QuotientGroup.mk'_surjective N)))
  exact ⟨hNU, ⟨eUN⟩, (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (K ⧸ N)).of_equiv eUN.symm,
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hKN).of_equiv eKU.symm⟩

private lemma isPNilpotent_of_normal_pi_and_pGroup_quotient {p : ℕ} [Fact p.Prime]
    {K : Type*} [Group K] [Finite K] {H₀ U : Subgroup K} [H₀.Normal] [U.Normal] (hH₀U : H₀ ≤ U)
    (hH₀_pi : IsPiGroup ({p}ᶜ : Set ℕ) H₀) (hUH₀_p : IsPGroup p (U ⧸ H₀.subgroupOf U))
    (hKU_p : IsPGroup p (K ⧸ U)) : Group.IsPNilpotent p K := by
  have hH₀_le_O : H₀ ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) K := Subgroup.le_piCore_of_isPiGroup hH₀_pi
  obtain ⟨l, hl⟩ := IsPGroup.iff_card.mp hKU_p
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hUH₀_p
  have hKH₀_p : IsPGroup p (K ⧸ H₀) := IsPGroup.iff_card.mpr ⟨m + l, by
    rw [← H₀.index_eq_card, ← Subgroup.relIndex_mul_index hH₀U,
      Subgroup.relIndex, (H₀.subgroupOf U).index_eq_card, hm, U.index_eq_card, hl, pow_add]⟩
  rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore]
  refine hKH₀_p.of_surjective
    (QuotientGroup.map H₀ (Subgroup.piCore ({p}ᶜ : Set ℕ) K) (MonoidHom.id K) hH₀_le_O)
    fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
  exact ⟨QuotientGroup.mk' H₀ x, rfl⟩

private lemma normal_of_conj_complement_in_frattini {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {M U H₀ : Subgroup G} [M.Normal] [U.Normal] [IsMulCommutative M]
    (hMU : M ≤ U) (hMΦ : M ≤ frattini G) (hMP : IsPGroup p M)
    (hU_pi : IsPiGroup ({p}ᶜ : Set ℕ) (U ⧸ M.subgroupOf U))
    (hH₀U : H₀ ≤ U) (hH₀_pi : IsPiGroup ({p}ᶜ : Set ℕ) H₀)
    (hcompl : (M.subgroupOf U).IsComplement' (H₀.subgroupOf U)) : H₀.Normal := by
  have : Fact p.Prime := ⟨hp⟩
  let M_U : Subgroup U := M.subgroupOf U
  have : M_U.Normal := Subgroup.normal_subgroupOf
  have : IsMulCommutative M_U :=
    ⟨⟨fun a b ↦ (Subgroup.subgroupOfEquivOfLe hMU).injective (by simp [mul_comm'])⟩⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hMP.of_equiv (Subgroup.subgroupOfEquivOfLe hMU).symm)
  have hcop : (Nat.card M_U).Coprime M_U.index := by
    rw [hk, M_U.index_eq_card]
    exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      (isPiGroup_iff_prime_dvd_card.mp hU_pi) p hp hdvd rfl).pow_left k
  have hsup_norm : M ⊔ Subgroup.normalizer (H₀ : Set G) = ⊤ := by
    rw [eq_top_iff]; intro g _
    let Hg : Subgroup G := H₀.map (MulAut.conj g).toMonoidHom
    have hHgU : Hg ≤ U := by
      rintro _ ⟨h, hh, rfl⟩; exact ‹U.Normal›.conj_mem h (hH₀U hh) g
    have hHg_pi : IsPiGroup ({p}ᶜ : Set ℕ) Hg := hH₀_pi.map (MulAut.conj g).toMonoidHom
    have hdisj_G : Disjoint M Hg := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
      (isPiGroup_singleton_iff_isPGroup.mpr hMP) hHg_pi
    have hdisj_U : Disjoint M_U (Hg.subgroupOf U) := by
      rw [Subgroup.disjoint_def]; intro u huM huH
      exact Subtype.ext (Subgroup.disjoint_def.mp hdisj_G huM huH)
    have hcard_mul : Nat.card M_U * Nat.card (Hg.subgroupOf U) = Nat.card U := by
      let eHg : H₀ ≃* Hg :=
        H₀.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHgU).toEquiv,
        Nat.card_congr eHg.symm.toEquiv,
        ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH₀U).toEquiv]
      exact hcompl.card_mul_card
    have hcompl₂ : M_U.IsComplement' (Hg.subgroupOf U) :=
      Subgroup.isComplement'_of_card_mul_and_disjoint hcard_mul hdisj_U
    obtain ⟨m, hm, hconj_eq⟩ :=
      Subgroup.IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcop hcompl hcompl₂
    have hm_iff : ∀ u : G, u ∈ U → ((m : G)⁻¹ * u * (m : G) ∈ H₀ ↔ u ∈ Hg) := fun u hu ↦ by
      have hmem := Subgroup.ext_iff.mp hconj_eq ⟨u, hu⟩
      simpa only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        Subgroup.mem_subgroupOf, MulAut.conj_inv_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
        using hmem
    have hg_iff : ∀ u : G, u ∈ Hg ↔ g⁻¹ * u * g ∈ H₀ := fun u ↦ by
      simp only [Hg, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨y, hy, hyu⟩ ↦ by rw [← hyu]; simpa [mul_assoc] using hy,
        fun hu ↦ ⟨g⁻¹ * u * g, hu, by group⟩⟩
    have hz_norm : (m : G)⁻¹ * g ∈ Subgroup.normalizer (H₀ : Set G) := by
      rw [Subgroup.mem_normalizer_iff]; intro y
      refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · have huU : g * y * g⁻¹ ∈ U := ‹U.Normal›.conj_mem y (hH₀U hy) g
        have huHg : g * y * g⁻¹ ∈ Hg := (hg_iff _).mpr (by simpa [mul_assoc] using hy)
        have h1 := (hm_iff _ huU).mpr huHg
        simpa [mul_assoc] using h1
      · have hzU : ((m : G)⁻¹ * g) * y * ((m : G)⁻¹ * g)⁻¹ ∈ U := hH₀U hy
        have hyU : y ∈ U := by
          have := ‹U.Normal›.conj_mem _ hzU ((m : G)⁻¹ * g)⁻¹
          simpa [mul_assoc] using this
        have huU : g * y * g⁻¹ ∈ U := ‹U.Normal›.conj_mem y hyU g
        have h1 : (m : G)⁻¹ * (g * y * g⁻¹) * (m : G) ∈ H₀ := by simpa [mul_assoc] using hy
        exact (by simpa [mul_assoc] using (hg_iff (g * y * g⁻¹)).mp ((hm_iff _ huU).mp h1))
    rw [show g = (m : G) * ((m : G)⁻¹ * g) by group]
    exact Subgroup.mul_mem_sup hm hz_norm
  exact Subgroup.normalizer_eq_top_iff.mp
    (PaperLib.Subgroup.eq_top_of_le_frattini_of_sup_eq_top hMΦ hsup_norm)

/-- **Frattini lifting of $p$-nilpotency**: if $p$ is prime, $G$ is a finite group, and
$G / \Phi(G)$ is $p$-nilpotent, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_quotient_frattini {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (h : Group.IsPNilpotent p (G ⧸ frattini G)) :
    Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      Group.IsPNilpotent p (K ⧸ frattini K) → Group.IsPNilpotent p K from
    this (Nat.card G) G rfl h
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro K _ _ hc hQ
    let Φ := frattini K
    by_cases hpdvd : p ∣ Nat.card Φ
    · have : Group.IsNilpotent Φ := frattini_nilpotent
      obtain ⟨SΦ⟩ : Nonempty (Sylow p Φ) := inferInstance
      have hSΦ_char : (SΦ : Subgroup Φ).Characteristic := SΦ.characteristic_of_normal
        ((Group.isNilpotent_iff_forall_isPClosed.mp inferInstance p hp |>
          (Group.isPClosed_iff_forall_sylow_normal hp).mp) SΦ)
      let PΦ : Subgroup K := (SΦ : Subgroup Φ).map Φ.subtype
      have : PΦ.Normal := ConjAct.normal_of_characteristic_of_normal
      have hPΦ_p : IsPGroup p PΦ := SΦ.isPGroup.map Φ.subtype
      have hSΦ_gt1 : 1 < Nat.card PΦ := by
        rw [Nat.card_congr
          ((SΦ : Subgroup Φ).equivMapOfInjective _ Φ.subtype_injective).symm.toEquiv,
          SΦ.card_eq_multiplicity]
        have hpos := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpdvd
        exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
      have : Nontrivial PΦ := Finite.one_lt_card_iff_nontrivial.mp hSΦ_gt1
      have : Nontrivial (Subgroup.center PΦ) := hPΦ_p.center_nontrivial
      let M : Subgroup K := (Subgroup.center PΦ).map PΦ.subtype
      have : M.Normal := ConjAct.normal_of_characteristic_of_normal
      have hM_le_PΦ : M ≤ PΦ := Subgroup.map_subtype_le _
      have hM_le_Φ : M ≤ Φ := hM_le_PΦ.trans (Subgroup.map_subtype_le _)
      have hM_p : IsPGroup p M := hPΦ_p.to_le hM_le_PΦ
      let eZ : Subgroup.center PΦ ≃* M :=
        (Subgroup.center PΦ).equivMapOfInjective PΦ.subtype PΦ.subtype_injective
      have : IsMulCommutative M :=
        ⟨⟨fun a b ↦ eZ.symm.injective (by simp [map_mul, mul_comm])⟩⟩
      have hlt_c : Nat.card (K ⧸ M) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup M, ← Nat.card_congr eZ.toEquiv]
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      let eQ : (K ⧸ M) ⧸ frattini (K ⧸ M) ≃* K ⧸ Φ :=
        (QuotientGroup.quotientMulEquivOfEq
          (PaperLib.Subgroup.frattini_quotient_eq_map_of_le_frattini hM_le_Φ)).trans
          (QuotientGroup.quotientQuotientEquivQuotient M Φ hM_le_Φ)
      have hKM_pnil : Group.IsPNilpotent p (K ⧸ M) :=
        ih _ hlt_c (K ⧸ M) rfl (eQ.symm.isPNilpotent_congr.mp hQ)
      obtain ⟨hMU, -, hU_pi, hKU_p⟩ := comap_piCore_quotient_props hKM_pnil
      let U := (Subgroup.piCore ({p}ᶜ : Set ℕ) (K ⧸ M)).comap (QuotientGroup.mk' M)
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hM_p.of_equiv (Subgroup.subgroupOfEquivOfLe hMU).symm)
      have hcop_MU : (Nat.card (M.subgroupOf U)).Coprime (M.subgroupOf U).index := by
        rw [hk, (M.subgroupOf U).index_eq_card]
        exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          (isPiGroup_iff_prime_dvd_card.mp hU_pi) p hp hdvd rfl).pow_left k
      obtain ⟨L₀, hcompl₀⟩ := Subgroup.exists_right_complement'_of_coprime hcop_MU
      let H₀ : Subgroup K := L₀.map U.subtype
      have hH₀U : H₀ ≤ U := Subgroup.map_subtype_le L₀
      have hH₀_sub : H₀.subgroupOf U = L₀ :=
        Subgroup.comap_map_eq_self_of_injective U.subtype_injective L₀
      let eL : L₀ ≃* U ⧸ M.subgroupOf U :=
        MulEquiv.ofBijective ((QuotientGroup.mk' (M.subgroupOf U)).comp L₀.subtype)
          (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl₀.symm)
      have hH₀_pi : IsPiGroup ({p}ᶜ : Set ℕ) H₀ := (hU_pi.of_equiv eL.symm).map U.subtype
      have hH₀_norm : H₀.Normal := normal_of_conj_complement_in_frattini hp hMU hM_le_Φ hM_p
        hU_pi hH₀U hH₀_pi (hH₀_sub.symm ▸ hcompl₀)
      have : (H₀.subgroupOf U).Normal := Subgroup.normal_subgroupOf
      have hL₀_idx : L₀.index = p ^ k := by
        have h1 := L₀.card_mul_index
        have h2 := hcompl₀.card_mul_card
        rw [hk] at h2
        exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := L₀)) (by linarith)
      have hUH₀_p : IsPGroup p (U ⧸ H₀.subgroupOf U) := IsPGroup.iff_card.mpr ⟨k, by
        rw [← Subgroup.index_eq_card, hH₀_sub, hL₀_idx]⟩
      exact isPNilpotent_of_normal_pi_and_pGroup_quotient hH₀U hH₀_pi hUH₀_p hKU_p
    · have hΦ_le_O : Φ ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) K := Subgroup.le_piCore_of_isPiGroup
        (isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦
          hpdvd (Set.mem_singleton_iff.mp hqp ▸ hdvd))
      exact isPNilpotent_of_quotient_piCore (hQ.of_surjective
        (QuotientGroup.map Φ (Subgroup.piCore ({p}ᶜ : Set ℕ) K) (MonoidHom.id K) hΦ_le_O)
        fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
          exact ⟨QuotientGroup.mk' Φ x, rfl⟩)

/-- Every finite supersolvable group is $2$-nilpotent. -/
theorem isPNilpotent_two_of_isSupersolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSupersolvable G] :
    Group.IsPNilpotent 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [Group.IsSupersolvable K],
      Nat.card K = c → Group.IsPNilpotent 2 K from this (Nat.card G) G rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro K _ _ _ hc
    by_cases htop : (⊤ : Subgroup K) = ⊥
    · have : Subsingleton K := Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top htop.symm)
      exact (IsPGroup.of_card (p := 2) (n := 0) (by simp)).isPNilpotent
    · obtain ⟨N, hN_norm, -, hq_prime⟩ :=
        Group.IsSupersolvable.exists_normal_le_prime_card (G := K) htop
      have : N.Normal := hN_norm
      have hlt_c : Nat.card (K ⧸ N) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos hq_prime.one_lt
      have hKN_pnil : Group.IsPNilpotent 2 (K ⧸ N) := ih _ hlt_c (K ⧸ N) rfl
      by_cases hN2 : Nat.card N = 2
      · obtain ⟨hNU, ⟨eUN⟩, _, hKU_2⟩ := comap_piCore_quotient_props hKN_pnil
        let U := (Subgroup.piCore ({2}ᶜ : Set ℕ) (K ⧸ N)).comap (QuotientGroup.mk' N)
        let Ū := Subgroup.piCore ({2}ᶜ : Set ℕ) (K ⧸ N)
        have hcardU : Nat.card U = 2 * Nat.card Ū := by
          rw [← (N.subgroupOf U).card_mul_index,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNU).toEquiv, hN2,
            (N.subgroupOf U).index_eq_card, Nat.card_congr eUN.toEquiv]
        have hŪ_odd : ¬ 2 ∣ Nat.card Ū := fun hdvd ↦
          (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (K ⧸ N)))
            2 Nat.prime_two hdvd rfl
        obtain ⟨S⟩ : Nonempty (Sylow 2 U) := inferInstance
        have hcardS : Nat.card S = 2 := by
          rw [S.card_eq_multiplicity, hcardU,
            Nat.factorization_mul two_ne_zero Nat.card_pos.ne', add_apply,
            Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd hŪ_odd, add_zero, pow_one]
        have hU_pnil : Group.IsPNilpotent 2 U :=
          Group.isPNilpotent_two_of_isCyclic_sylow ⟨S, isCyclic_of_prime_card hcardS⟩
        let H₀ : Subgroup K := (Subgroup.piCore ({2}ᶜ : Set ℕ) U).map U.subtype
        have : H₀.Normal := ConjAct.normal_of_characteristic_of_normal
        have hH₀U : H₀ ≤ U := Subgroup.map_subtype_le _
        have hH₀_sub : H₀.subgroupOf U = Subgroup.piCore ({2}ᶜ : Set ℕ) U :=
          Subgroup.comap_map_eq_self_of_injective U.subtype_injective _
        have hH₀_pi : IsPiGroup ({2}ᶜ : Set ℕ) H₀ :=
          (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) U).map U.subtype
        have hUH₀_2 : IsPGroup 2 (U ⧸ H₀.subgroupOf U) :=
          (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hU_pnil).of_equiv
            (QuotientGroup.quotientMulEquivOfEq hH₀_sub.symm)
        exact isPNilpotent_of_normal_pi_and_pGroup_quotient hH₀U hH₀_pi hUH₀_2 hKU_2
      · have hN_le_O : N ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) K := Subgroup.le_piCore_of_isPiGroup
          (isPiGroup_iff_prime_dvd_card.mpr fun r hr hdvd ↦ by
            have hrN : r = Nat.card N := (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp hdvd
            simp [hrN, hN2])
        exact isPNilpotent_of_quotient_piCore (hKN_pnil.of_surjective
          (QuotientGroup.map N (Subgroup.piCore ({2}ᶜ : Set ℕ) K) (MonoidHom.id K) hN_le_O)
          fun q ↦ by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
            exact ⟨QuotientGroup.mk' N x, rfl⟩)

/-- For every odd prime $p > 2$, the dihedral group $D_{2 p}$ is not $p$-nilpotent. -/
theorem not_isPNilpotent_dihedral {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ Group.IsPNilpotent p (DihedralGroup p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : NeZero p := ⟨hp.ne_zero⟩
  intro hpnil
  have hHall := (Group.isPNilpotent_iff_isHallPiSubgroup_piCore hp).mp hpnil
  let O := Subgroup.piCore ({p}ᶜ : Set ℕ) (DihedralGroup p)
  have hcop_p : (Nat.card O).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      (isPiGroup_iff_prime_dvd_card.mp hHall.isPiGroup) p hp hdvd rfl).symm
  have hdvd2 : Nat.card O ∣ 2 :=
    hcop_p.dvd_of_dvd_mul_right (DihedralGroup.nat_card ▸ O.card_subgroup_dvd_card)
  have h2_dvd : 2 ∣ Nat.card O := (Nat.Prime.dvd_mul Nat.prime_two).mp
    (by rw [O.card_mul_index, DihedralGroup.nat_card]; exact dvd_mul_right 2 p) |>.resolve_right
    (hHall.not_dvd_index Nat.prime_two (by simp; omega))
  have hcardO : Nat.card O = 2 := Nat.dvd_antisymm hdvd2 h2_dvd
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_prime_card hcardO)
  have hx_ord : orderOf (x : DihedralGroup p) = 2 := by rw [Subgroup.orderOf_coe, hx, hcardO]
  have hx_ne1 : (x : DihedralGroup p) ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hx_ord; omega
  have hO_eq : O = Subgroup.zpowers (x : DihedralGroup p) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, hx_ord, hcardO])).symm
  have hmem_zpow : (DihedralGroup.r 1) * (x : DihedralGroup p) * (DihedralGroup.r 1)⁻¹ ∈
      Subgroup.zpowers (x : DihedralGroup p) :=
    hO_eq ▸ (Subgroup.instNormalPiCore _ _).conj_mem _ x.property (DihedralGroup.r 1)
  have hconj_eq : (DihedralGroup.r 1) * (x : DihedralGroup p) * (DihedralGroup.r 1)⁻¹ =
      (x : DihedralGroup p) :=
    ((Subgroup.mem_zpowers_iff_of_orderOf_eq_two hx_ord).mp hmem_zpow).resolve_left fun h1 ↦
      hx_ne1 <| calc (x : DihedralGroup p)
          = (DihedralGroup.r 1)⁻¹ * ((DihedralGroup.r 1) * (x : DihedralGroup p) *
              (DihedralGroup.r 1)⁻¹) * (DihedralGroup.r 1) := by group
        _ = 1 := by rw [h1]; group
  rcases hxv : (x : DihedralGroup p) with i | i
  · rw [hxv] at hx_ord
    have hdvd : orderOf (DihedralGroup.r i) ∣ p := by
      have h1 := orderOf_dvd_natCard (⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩ :
        TauCeti.dihedralRotations p)
      rwa [← Subgroup.orderOf_coe, TauCeti.card_dihedralRotations] at h1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (hx_ord ▸ hdvd); omega
  · rw [hxv] at hconj_eq
    have hcomm : DihedralGroup.r 1 * DihedralGroup.sr i =
        DihedralGroup.sr i * DihedralGroup.r 1 := by
      calc DihedralGroup.r 1 * DihedralGroup.sr i
          = (DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹) *
              DihedralGroup.r 1 := by group
        _ = DihedralGroup.sr i * DihedralGroup.r 1 := by rw [hconj_eq]
    have hinv := TauCeti.conj_eq_inv_of_notMem_dihedralRotations
      (TauCeti.sr_notMem_dihedralRotations (n := p) i) (TauCeti.r_mem_dihedralRotations 1)
    have hr_sq : (DihedralGroup.r (1 : ZMod p)) ^ 2 = 1 := by
      calc (DihedralGroup.r (1 : ZMod p)) ^ 2
          = DihedralGroup.r 1 *
              (DihedralGroup.sr i * DihedralGroup.r 1 * (DihedralGroup.sr i)⁻¹) := by
              rw [sq, ← hcomm]; group
        _ = 1 := by rw [hinv, mul_inv_cancel]
    have hdvd : p ∣ 2 := by
      simpa [DihedralGroup.orderOf_r_one] using orderOf_dvd_of_pow_eq_one hr_sq
    have := Nat.le_of_dvd two_pos hdvd; omega

end PNilpotentCriteria

end PaperLib.GroupTheory.OrderOfElement
