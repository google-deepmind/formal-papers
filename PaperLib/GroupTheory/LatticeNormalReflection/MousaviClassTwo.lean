module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviTwoConverse

import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Nilpotency-Class-2 Infrastructure and Odd-Prime Exclusion for $\gamma(G) = 2$

This module develops nilpotency-class-2 commutator and power calculus for finite $p$-groups whose
derived subgroup has prime order $p$, and proves that no finite $p$-group for an odd prime $p$
satisfies $|G'| = p$ and $\gamma(G) = 2$.

## Main declarations

- **Nilpotency-class-2 and prime-order commutator API**:
  - `Group.sup_commutator_eq_of_mem_orbit`
  - `Group.commutator_le_center_of_card_prime`
  - `Group.not_normal_iff_of_commutator_eq_zpowers`
  - `Group.exists_centralizer_not_mem_of_lt`
  - `Group.pow_pred_not_mem_zpowers`
  - `Group.not_mem_zpowers_of_pow_pred_not_mem`
  - `Group.eq_of_mem_zpowers_ord_two`
  - `Group.mul_sq_of_commutator_card_two`
  - `Group.mul_pow_four_of_commutator_card_two`
  - `Group.mul_pow_two_pow_of_ge_two`
- **Odd-prime exclusion when $|G'| = p$ and $\gamma(G) = 2$**:
  - `Group.not_gamma_two_of_commutator_card_prime_odd`
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

/-! ### 1. Nilpotency-Class-2 Commutator and Power Calculus -/

section ClassTwoHelpers

variable {G : Type*} [Group G]

/-- In any group, conjugate subgroups have the same join with `commutator G`. -/
lemma sup_commutator_eq_of_mem_orbit {H K : Subgroup G}
    (h : K ∈ MulAction.orbit (ConjAct G) H) :
    K ⊔ commutator G = H ⊔ commutator G := by
  have hle : ∀ (g : ConjAct G) (A : Subgroup G), g • A ⊔ commutator G ≤ A ⊔ commutator G := by
    intro g A
    refine sup_le ?_ le_sup_right
    intro x hx
    rw [conjAct_smul_eq] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    change ConjAct.ofConjAct g * a * (ConjAct.ofConjAct g)⁻¹ ∈ A ⊔ commutator G
    have hEq : ConjAct.ofConjAct g * a * (ConjAct.ofConjAct g)⁻¹ =
        ⁅ConjAct.ofConjAct g, a⁆ * a := by rw [commutatorElement_def]; group
    rw [hEq]
    exact mul_mem (le_sup_right (α := Subgroup G) (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _))) (le_sup_left (α := Subgroup G) ha)
  rcases h with ⟨g, rfl⟩
  refine le_antisymm (hle g H) ?_
  have h1 := hle g⁻¹ (g • H)
  rwa [inv_smul_smul] at h1

private lemma comm_mem_center_of_le (hcz : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G :=
  hcz (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

/-- Left multiplicativity of commutators in nilpotency class $2$. -/
lemma comm_mul_left (hcz : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hbc : a * ⁅b, c⁆ = ⁅b, c⁆ * a :=
    Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz b c) a
  calc ⁅a * b, c⁆ = a * (b * c * b⁻¹ * c⁻¹) * c * a⁻¹ * c⁻¹ := by
          simp only [commutatorElement_def]; group
    _ = a * ⁅b, c⁆ * c * a⁻¹ * c⁻¹ := by rw [commutatorElement_def]
    _ = (⁅b, c⁆ * a) * c * a⁻¹ * c⁻¹ := by rw [hbc]
    _ = ⁅b, c⁆ * ⁅a, c⁆ := by rw [commutatorElement_def]; group
    _ = ⁅a, c⁆ * ⁅b, c⁆ :=
          Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz a c) ⁅b, c⁆

/-- Right multiplicativity of commutators in nilpotency class $2$. -/
lemma comm_mul_right (hcz : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have h1 : ⁅b * c, a⁆ = ⁅b, a⁆ * ⁅c, a⁆ := comm_mul_left hcz b c a
  have h2 := congrArg Inv.inv h1
  rw [commutatorElement_inv, mul_inv_rev, commutatorElement_inv, commutatorElement_inv] at h2
  rw [h2]
  exact Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz a b) ⁅a, c⁆

/-- Left natural-power linearity of commutators in nilpotency class $2$. -/
lemma comm_pow_left (hcz : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, comm_mul_left hcz, ih, pow_succ]

/-- Right natural-power linearity of commutators in nilpotency class $2$. -/
lemma comm_pow_right (hcz : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, comm_mul_right hcz, ih, pow_succ]

/-- Left integer-power linearity of commutators in nilpotency class $2$. -/
lemma comm_zpow_left (hcz : commutator G ≤ Subgroup.center G) (a b : G) (n : ℤ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  let f : G →* G :=
    { toFun := fun g ↦ ⁅g, b⁆
      map_one' := by simp
      map_mul' := fun x y ↦ comm_mul_left hcz x y b }
  exact map_zpow f a n

/-- Right integer-power linearity of commutators in nilpotency class $2$. -/
lemma comm_zpow_right (hcz : commutator G ≤ Subgroup.center G) (a b : G) (n : ℤ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n := by
  let f : G →* G :=
    { toFun := fun g ↦ ⁅a, g⁆
      map_one' := by simp
      map_mul' := fun x y ↦ comm_mul_right hcz a x y }
  exact map_zpow f b n

/-- In a finite $p$-group, a normal subgroup of order $p$ lies in the center. -/
lemma le_center_of_normal_card_prime [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) {N : Subgroup G} [hN : N.Normal] (hc : Nat.card N = p) :
    N ≤ Subgroup.center G := by
  have : Fact p.Prime := ⟨hp⟩
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  let α : MulAut N :=
    { toFun := fun u ↦ ⟨g * u.val * g⁻¹, hN.conj_mem u.val u.property g⟩
      invFun := fun u ↦ ⟨g⁻¹ * u.val * g, by simpa using hN.conj_mem u.val u.property g⁻¹⟩
      left_inv := fun u ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun u ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun u v ↦ Subtype.ext (by dsimp only; simp [mul_assoc]) }
  have hord_dvd_p : ∃ k : ℕ, orderOf α = p ^ k := by
    obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp hG) g
    have hpow : α ^ p ^ m = 1 := by
      ext u
      have hiter : ∀ n : ℕ, ((α ^ n) u : G) = g ^ n * (u : G) * (g ^ n)⁻¹ := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', MulAut.mul_apply]
          change g * ((α ^ n) u : G) * g⁻¹ = _
          rw [ih, pow_succ']; group
      change ((α ^ p ^ m) u : G) = (u : G)
      rw [hiter, ← hm, pow_orderOf_eq_one, one_mul, inv_one, mul_one]
    exact ((Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)).imp fun k hk ↦ hk.2
  have hcyc : IsCyclic N := isCyclic_of_prime_card hc
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
  have hgen_ord : orderOf gen = p := hgen.trans hc
  have hα_ord_dvd_pred : orderOf α ∣ p - 1 := by
    have h1 : α gen ∈ Subgroup.zpowers gen := by
      have : Subgroup.zpowers gen = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hgen_ord, hc])
      rw [this]; trivial
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp h1
    have hcop : (t : ZMod p) ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp h0
      have hgen1 : α gen = 1 := by
        rw [← ht, hq, zpow_mul, zpow_natCast, ← hgen_ord, pow_orderOf_eq_one, one_zpow]
      have hge : gen = 1 := α.injective (hgen1.trans (map_one α).symm)
      rw [hge, orderOf_one] at hgen_ord; exact hp.ne_one hgen_ord.symm
    have hfermat : (t : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hcop
    have hpow_gen : ∀ n : ℕ, (α ^ n) gen = gen ^ (t ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_zpow, ← ht, ← zpow_mul, mul_comm, ← pow_succ]
    have hα_pow1 : α ^ (p - 1) = 1 := by
      have hgen_fix : (α ^ (p - 1)) gen = gen := by
        rw [hpow_gen]
        have hdvd : (p : ℤ) ∣ t ^ (p - 1) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hfermat, sub_self]
        obtain ⟨s, hs⟩ := hdvd
        have hteq : t ^ (p - 1) = (p : ℤ) * s + 1 := by linarith
        rw [hteq, zpow_add, zpow_mul, zpow_natCast, ← hgen_ord, pow_orderOf_eq_one, one_zpow,
          one_mul, zpow_one]
      ext u
      have hu : u ∈ Subgroup.zpowers gen := by
        have : Subgroup.zpowers gen = ⊤ := Subgroup.eq_top_of_card_eq _ (by
          rw [Nat.card_zpowers, hgen_ord, hc])
        rw [this]; trivial
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      simp only [map_zpow, hgen_fix, MulAut.one_apply]
    exact orderOf_dvd_of_pow_eq_one hα_pow1
  obtain ⟨k, hk⟩ := hord_dvd_p
  have hk0 : k = 0 := by
    by_contra hne
    have hpdvd : p ∣ p - 1 := dvd_trans (dvd_pow_self p hne) (hk ▸ hα_ord_dvd_pred)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hpdvd
    have hp2 := hp.two_le
    omega
  have hα1 : α = 1 := orderOf_eq_one_iff.mp (by rw [hk, hk0, pow_zero])
  have hxfix := congrArg (fun f : MulAut N ↦ (f ⟨x, hx⟩ : G)) hα1
  exact mul_inv_eq_iff_eq_mul.mp hxfix

/-- In a finite $p$-group with $|G'| = p$, the commutator subgroup is central. -/
lemma commutator_le_center_of_card_prime [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hc : Nat.card (commutator G) = p) :
    commutator G ≤ Subgroup.center G :=
  le_center_of_normal_card_prime hp hG hc

/-- When `commutator G = ⟨z⟩` has prime order `p`, a subgroup `H` is non-normal iff `z ∉ H` and
`H` is not central. -/
lemma not_normal_iff_of_commutator_eq_zpowers [Finite G] {p : ℕ} {z : G}
    (hcomm : commutator G = Subgroup.zpowers z) (hz_ord : orderOf z = p) (hp : p.Prime)
    (H : Subgroup G) :
    ¬ H.Normal ↔ z ∉ H ∧ ¬ H ≤ Subgroup.center G := by
  constructor
  · intro hH
    refine ⟨fun hzH ↦ hH (Subgroup.Normal.of_commutator_le (G := G) (by
      rw [hcomm]; exact Subgroup.zpowers_le.mpr hzH)),
      fun hle ↦ hH (Subgroup.normal_of_le_center hle)⟩
  · rintro ⟨hzH, hnc⟩ hN
    apply hnc
    intro h hh
    rw [Subgroup.mem_center_iff]
    intro g
    have hc_mem : ⁅g, h⁆ ∈ commutator G ⊓ H := by
      refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h), ?_⟩
      have hEq : ⁅g, h⁆ = (g * h * g⁻¹) * h⁻¹ := by rw [commutatorElement_def]
      exact hEq ▸ mul_mem (hN.conj_mem h hh g) (H.inv_mem hh)
    have hinf_bot : commutator G ⊓ H = ⊥ := by
      rw [hcomm]
      by_contra hne
      have hcard_dvd : Nat.card (Subgroup.zpowers z ⊓ H : Subgroup G) ∣ p := by
        have h1 := Subgroup.card_dvd_of_le
          (inf_le_left : Subgroup.zpowers z ⊓ H ≤ Subgroup.zpowers z)
        rwa [Nat.card_zpowers, hz_ord] at h1
      rcases (Nat.dvd_prime hp).mp hcard_dvd with h1 | hp_eq
      · exact hne ((Subgroup.eq_bot_iff_card _).mpr h1)
      · have heq : Subgroup.zpowers z ⊓ H = Subgroup.zpowers z :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp_eq, Nat.card_zpowers, hz_ord])
        exact hzH (heq ▸ Subgroup.mem_zpowers z).2
    rw [hinf_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hc_mem
    exact hc_mem.eq

/-- If `commutator G = ⟨z⟩ ≤ Z(G)` has prime order `p` and `M = ⟨x⟩ ⊔ ⟨y⟩ < ⊤` with
`¬ Commute x y`, then `centralizer M` contains an element outside `M`. -/
lemma exists_centralizer_not_mem_of_lt [Finite G] {p : ℕ} (hp : p.Prime)
    {z : G} (hcomm : commutator G = Subgroup.zpowers z) (hcz : commutator G ≤ Subgroup.center G)
    (hz_ord : orderOf z = p) {x y : G} (hxy : ¬ Commute x y)
    (hM_lt : Subgroup.zpowers x ⊔ Subgroup.zpowers y < ⊤) :
    ∃ w ∈ Subgroup.centralizer ((Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup G) : Set G),
      w ∉ Subgroup.zpowers x ⊔ Subgroup.zpowers y := by
  let M : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  let C : Subgroup G := Subgroup.centralizer (M : Set G)
  let Z : Subgroup G := commutator G
  have hZ_card : Nat.card Z = p := by
    rw [show Z = Subgroup.zpowers z from hcomm, Nat.card_zpowers, hz_ord]
  let φ : G →* Z × Z :=
    { toFun := fun g ↦
        (⟨⁅g, x⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)⟩,
         ⟨⁅g, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top y)⟩)
      map_one' := by ext <;> simp
      map_mul' := fun a b ↦ by
        ext
        · exact comm_mul_left hcz a b x
        · exact comm_mul_left hcz a b y }
  have hker : φ.ker = C := by
    ext g
    simp only [MonoidHom.mem_ker, φ, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk_eq_one,
      Subtype.ext_iff, OneMemClass.coe_one, C, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨hgx, hgy⟩ m hm
      have hgx' : Commute g x := commutatorElement_eq_one_iff_commute.mp hgx
      have hgy' : Commute g y := commutatorElement_eq_one_iff_commute.mp hgy
      have hle : M ≤ Subgroup.centralizer {g} := by
        refine sup_le ?_ ?_
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro _ hr; rw [Set.mem_singleton_iff.mp hr]; exact hgx'.eq
        · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro _ hr; rw [Set.mem_singleton_iff.mp hr]; exact hgy'.eq
      exact (hle hm g rfl).symm
    · intro h
      exact ⟨commutatorElement_eq_one_iff_commute.mpr
          (h x (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers x))).symm,
        commutatorElement_eq_one_iff_commute.mpr
          (h y (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y))).symm⟩
  have hG_le : Nat.card G ≤ p ^ 2 * Nat.card C := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker] at h1
    have h2 : Nat.card φ.range ≤ p ^ 2 := by
      have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card φ.range)
      rwa [Nat.card_prod, hZ_card, ← sq] at hle
    rw [h1]; exact Nat.mul_le_mul_right _ h2
  have hφM_surj : Function.Surjective (φ.comp M.subtype) := by
    rintro ⟨u, v⟩
    have hxy_ne : (⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
        (Subgroup.mem_top y)⟩ : Z) ≠ 1 := fun h1 ↦
      hxy (commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val h1))
    have hyx_ne : (⟨⁅y, x⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top y)
        (Subgroup.mem_top x)⟩ : Z) ≠ 1 := fun h1 ↦
      hxy (commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val h1)).symm
    have hgen_Z : ∀ g : Z, g ≠ 1 → Subgroup.zpowers g = ⊤ := fun g hg ↦ by
      have hord : orderOf g = p := by
        have hdvd : orderOf g ∣ p := hZ_card ▸ orderOf_dvd_natCard g
        exact ((Nat.dvd_prime hp).mp hdvd).resolve_left fun h1 ↦ hg (orderOf_eq_one_iff.mp h1)
      exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hZ_card])
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
      ((hgen_Z _ hxy_ne).symm ▸ Subgroup.mem_top v)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp
      ((hgen_Z _ hyx_ne).symm ▸ Subgroup.mem_top u)
    refine ⟨⟨x ^ j * y ^ i, mul_mem (le_sup_left (α := Subgroup G) (Subgroup.zpow_mem_zpowers x j))
      (le_sup_right (α := Subgroup G) (Subgroup.zpow_mem_zpowers y i))⟩, ?_⟩
    ext
    · change ⁅x ^ j * y ^ i, x⁆ = (u : G)
      rw [comm_mul_left hcz, comm_zpow_left hcz, commutatorElement_self, one_zpow, one_mul,
        comm_zpow_left hcz]
      exact congrArg Subtype.val hi
    · change ⁅x ^ j * y ^ i, y⁆ = (v : G)
      rw [comm_mul_left hcz, comm_zpow_left hcz, comm_zpow_left hcz, commutatorElement_self,
        one_zpow, mul_one]
      exact congrArg Subtype.val hj
  have hM_card : Nat.card M = p ^ 2 * Nat.card (M ⊓ C : Subgroup G) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (φ.comp M.subtype).ker
    have hrange_top : (φ.comp M.subtype).range = ⊤ := MonoidHom.range_eq_top.mpr hφM_surj
    have hquot_card : Nat.card (M ⧸ (φ.comp M.subtype).ker) = p ^ 2 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (φ.comp M.subtype)).toEquiv,
        hrange_top, Subgroup.card_top, Nat.card_prod, hZ_card, sq]
    have hker_card : Nat.card (φ.comp M.subtype).ker = Nat.card (M ⊓ C : Subgroup G) := by
      have hkerM : (φ.comp M.subtype).ker = C.subgroupOf M := by
        ext ⟨m, hm⟩; change m ∈ φ.ker ↔ m ∈ C; rw [hker]
      rw [hkerM]
      exact Nat.card_congr (Equiv.ofBijective
        (fun a : C.subgroupOf M ↦ (⟨a.val.val, a.val.property, a.property⟩ : (M ⊓ C : Subgroup G)))
        ⟨fun a b h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : (M ⊓ C : Subgroup G) → G) h)),
          fun ⟨g, hgM, hgC⟩ ↦ ⟨⟨⟨g, hgM⟩, hgC⟩, rfl⟩⟩)
    rw [h1, hquot_card, hker_card]
  by_contra h
  push Not at h
  have hinf : M ⊓ C = C := inf_eq_right.mpr h
  rw [hinf] at hM_card
  have hM_top : M = ⊤ := Subgroup.eq_top_of_card_eq M
    (le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M))
      (hM_card ▸ hG_le))
  exact hM_lt.ne hM_top

/-- If `a` has prime-power order `p ^ e` ($e \ge 1$) and $z \notin \langle a \rangle$ where
`orderOf z = p`, then $a^{p^{e-1}} \notin \langle z \rangle$. -/
lemma pow_pred_not_mem_zpowers {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {a z : G}
    (ha_ord : orderOf a = p ^ e) (hz_ord : orderOf z = p) (hz_not : z ∉ Subgroup.zpowers a) :
    a ^ (p ^ (e - 1)) ∉ Subgroup.zpowers z := by
  intro hmem
  have hap_ord : orderOf (a ^ (p ^ (e - 1))) = p := by
    rw [orderOf_pow' a (pow_ne_zero _ hp.ne_zero), ha_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
      Nat.pow_div (by omega) hp.pos, show e - (e - 1) = 1 by omega, pow_one]
  have : Finite (Subgroup.zpowers z) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hz_ord]; exact hp.ne_zero)
  have heq : Subgroup.zpowers (a ^ (p ^ (e - 1))) = Subgroup.zpowers z :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hap_ord, hz_ord])
  exact hz_not (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) _)
    (heq.symm ▸ Subgroup.mem_zpowers z))

/-- If $u^{p^e} = 1$ and $u^{p^{e-1}} \notin \langle z \rangle$ where `orderOf z = p`, then
$z \notin \langle u \rangle$. -/
lemma not_mem_zpowers_of_pow_pred_not_mem [Finite G] {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    {u z : G} (hu_pow : u ^ (p ^ e) = 1) (hu_pred : u ^ (p ^ (e - 1)) ∉ Subgroup.zpowers z)
    (hz_ord : orderOf z = p) :
    z ∉ Subgroup.zpowers u := by
  have hu_ord : orderOf u = p ^ e := by
    obtain ⟨k, hke, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu_pow)
    have hkeq : k = e := by
      by_contra hne
      have h1 : u ^ (p ^ (e - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow p (by omega))
      exact hu_pred (h1 ▸ one_mem _)
    rw [hk, hkeq]
  intro hz_mem
  have hsub_le : Subgroup.zpowers z ≤ Subgroup.zpowers u := Subgroup.zpowers_le.mpr hz_mem
  have hup_le : Subgroup.zpowers (u ^ (p ^ (e - 1))) ≤ Subgroup.zpowers u :=
    Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers u) _)
  have hup_ord : orderOf (u ^ (p ^ (e - 1))) = p := by
    rw [orderOf_pow' u (pow_ne_zero _ hp.ne_zero), hu_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
      Nat.pow_div (by omega) hp.pos, show e - (e - 1) = 1 by omega, pow_one]
  have heq_sub : (Subgroup.zpowers (u ^ (p ^ (e - 1)))).subgroupOf (Subgroup.zpowers u) =
      (Subgroup.zpowers z).subgroupOf (Subgroup.zpowers u) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hup_le).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub_le).toEquiv,
      Nat.card_zpowers, Nat.card_zpowers, hup_ord, hz_ord]
  have hmap := congrArg (Subgroup.map (Subgroup.zpowers u).subtype) heq_sub
  rw [Subgroup.map_subgroupOf_eq_of_le hup_le, Subgroup.map_subgroupOf_eq_of_le hsub_le] at hmap
  exact hu_pred (hmap ▸ Subgroup.mem_zpowers _)

/-- In a cyclic group of order $2$, every nontrivial element equals the generator. -/
lemma eq_of_mem_zpowers_ord_two {z a : G} (hz_ord : orderOf z = 2)
    (ha_mem : a ∈ Subgroup.zpowers z) (ha_ne1 : a ≠ 1) : a = z := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp ha_mem
  have hz2 : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hmod : (Int.toNat (j % 2) : ℤ) = j % 2 := Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
  have hj' : z ^ (Int.toNat (j % 2)) = a := by
    rw [← zpow_natCast, hmod]
    calc z ^ (j % 2) = z ^ (((2 : ℕ) : ℤ) * (j / 2) + j % 2) := by
          rw [zpow_add, zpow_mul, zpow_natCast, hz2, one_zpow, one_mul]
      _ = z ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
      _ = a := hj
  have hlt : Int.toNat (j % 2) < 2 := by omega
  interval_cases Int.toNat (j % 2)
  · rw [pow_zero] at hj'; exact absurd hj'.symm ha_ne1
  · rw [pow_one] at hj'; exact hj'.symm

/-- Square formula in nilpotency class $2$: $(a b)^2 = [b, a] a^2 b^2$. -/
lemma mul_sq_of_commutator_card_two (hcz : commutator G ≤ Subgroup.center G) (a b : G) :
    (a * b) ^ 2 = ⁅b, a⁆ * (a ^ 2 * b ^ 2) := by
  have hba : b * a = ⁅b, a⁆ * (a * b) := by rw [commutatorElement_def]; group
  have h1 := mul_pow_of_commutator_central hba
    (show Commute ⁅b, a⁆ a from (Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz b a) a).symm)
    (show Commute ⁅b, a⁆ b from (Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz b a) b).symm)
    2
  simpa [mul_assoc] using h1

/-- Fourth-power multiplicativity when $G' \le Z(G)$ has exponent dividing $2$. -/
lemma mul_pow_four_of_commutator_card_two (hcz : commutator G ≤ Subgroup.center G)
    (hc2 : ∀ a b : G, ⁅a, b⁆ ^ 2 = 1) (a b : G) :
    (a * b) ^ 4 = a ^ 4 * b ^ 4 := by
  have hsq_c : ∀ x : G, x ^ 2 ∈ Subgroup.center G := fun x ↦ by
    rw [Subgroup.mem_center_iff]; intro g
    exact (commutatorElement_eq_one_iff_commute.mp (by rw [comm_pow_right hcz, hc2])).eq
  have h1 : (a * b) ^ 4 = ((a * b) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h1, mul_sq_of_commutator_card_two hcz]
  have hc1 : Commute ⁅b, a⁆ (a ^ 2 * b ^ 2) :=
    (Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz b a) _).symm
  have hc2' : Commute (a ^ 2) (b ^ 2) := (Subgroup.mem_center_iff.mp (hsq_c a) _).symm
  rw [hc1.mul_pow, hc2, one_mul, hc2'.mul_pow, ← pow_mul, ← pow_mul]

/-- $2^k$-th power multiplicativity ($k \ge 2$) when $G' \le Z(G)$ has exponent dividing $2$. -/
lemma mul_pow_two_pow_of_ge_two (hcz : commutator G ≤ Subgroup.center G)
    (hc2 : ∀ a b : G, ⁅a, b⁆ ^ 2 = 1) (a b : G) {k : ℕ} (hk : 2 ≤ k) :
    (a * b) ^ (2 ^ k) = a ^ (2 ^ k) * b ^ (2 ^ k) := by
  have hsq_c : ∀ x : G, x ^ 2 ∈ Subgroup.center G := fun x ↦ by
    rw [Subgroup.mem_center_iff]; intro g
    exact (commutatorElement_eq_one_iff_commute.mp (by rw [comm_pow_right hcz, hc2])).eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsplit : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  rw [hsplit, pow_mul, mul_pow_four_of_commutator_card_two hcz hc2]
  have hc4 : Commute (a ^ 4) (b ^ 4) := by
    have : a ^ 4 = (a ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this]
    exact (show Commute (a ^ 2) (b ^ 4) from
      (Subgroup.mem_center_iff.mp (hsq_c a) _).symm).pow_left 2
  rw [hc4.mul_pow, ← pow_mul, ← pow_mul]

/-- Helper: when `commutator G = ⟨z⟩` has prime order `p` and `a` has order `p ^ k` ($k \ge 1$)
with `z ∈ ⟨a⟩`, then $a^{p^{k-1}} \in \langle z \rangle$. -/
lemma pow_pred_mem_zpowers_of_mem [Finite G] {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {a z : G}
    (ha_ord : orderOf a = p ^ k) (hz_ord : orderOf z = p) (hza : z ∈ Subgroup.zpowers a) :
    a ^ (p ^ (k - 1)) ∈ Subgroup.zpowers z := by
  have hap_ord : orderOf (a ^ (p ^ (k - 1))) = p := by
    rw [orderOf_pow' a (pow_ne_zero _ hp.ne_zero), ha_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
      Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by omega, pow_one]
  have hle1 : Subgroup.zpowers (a ^ (p ^ (k - 1))) ≤ Subgroup.zpowers a :=
    Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) _)
  have hle2 : Subgroup.zpowers z ≤ Subgroup.zpowers a := Subgroup.zpowers_le.mpr hza
  have heq_sub : (Subgroup.zpowers (a ^ (p ^ (k - 1)))).subgroupOf (Subgroup.zpowers a) =
      (Subgroup.zpowers z).subgroupOf (Subgroup.zpowers a) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle1).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle2).toEquiv,
      Nat.card_zpowers, Nat.card_zpowers, hap_ord, hz_ord]
  have hmap := congrArg (Subgroup.map (Subgroup.zpowers a).subtype) heq_sub
  rw [Subgroup.map_subgroupOf_eq_of_le hle1, Subgroup.map_subgroupOf_eq_of_le hle2] at hmap
  exact hmap ▸ Subgroup.mem_zpowers _

end ClassTwoHelpers

/-! ### 2. Odd Prime Exclusion when $|G'| = p$ and $\gamma(G) = 2$ -/

section OddPrimeClassTwo

variable {G : Type*} [Group G]

private lemma mul_pow_prime_pow_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcz : commutator G ≤ Subgroup.center G) (hcp : ∀ a b : G, ⁅a, b⁆ ^ p = 1)
    (a b : G) {k : ℕ} (hk : 1 ≤ k) :
    (a * b) ^ (p ^ k) = a ^ (p ^ k) * b ^ (p ^ k) := by
  have hstep : ∀ x y : G, (x * y) ^ p = x ^ p * y ^ p := fun x y ↦ by
    have hba : y * x = ⁅y, x⁆ * (x * y) := by rw [commutatorElement_def]; group
    have h1 := mul_pow_of_commutator_central hba
      (show Commute ⁅y, x⁆ x from
        (Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz y x) x).symm)
      (show Commute ⁅y, x⁆ y from
        (Subgroup.mem_center_iff.mp (comm_mem_center_of_le hcz y x) y).symm)
      p
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two hp2
    have htri : p * (p - 1) / 2 = p * u := by
      rw [show p - 1 = 2 * u by omega, show p * (2 * u) = 2 * (p * u) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, htri, pow_mul, hcp y x, one_pow, one_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hstep a b
  | succ m ih =>
    have hcomm_p : Commute (a ^ (p ^ (m + 1))) (b ^ (p ^ (m + 1))) := by
      rw [← commutatorElement_eq_one_iff_commute, comm_pow_left hcz, comm_pow_right hcz,
        ← pow_mul]
      obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : m + 1 ≠ 0)) (p ^ (m + 1))
      rw [ht, pow_mul, hcp a b, one_pow]
    rw [pow_succ, pow_mul, ih (by omega), hcomm_p.mul_pow, ← pow_mul, ← pow_mul]

/-- Helper for odd primes: ruling out `z ∉ ⟨b⟩` with `¬ Commute x b` and `e ≤ kb`. -/
private lemma odd_kill_disjoint_pair [Finite G] {p e kb : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {z x b : G} (hcomm : commutator G = Subgroup.zpowers z)
    (hcz : commutator G ≤ Subgroup.center G) (hz_ord : orderOf z = p)
    (hcp : ∀ u v : G, ⁅u, v⁆ ^ p = 1)
    (hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
      K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
      K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
      K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False)
    (he_pos : 1 ≤ e) (hkb_ge_e : e ≤ kb)
    (he_ord : orderOf x = p ^ e) (hkb : orderOf b = p ^ kb)
    (hz_not_x : z ∉ Subgroup.zpowers x) (hz_not_b : z ∉ Subgroup.zpowers b)
    (hxb : ¬ Commute x b) : False := by
  have hxb_ne : ⁅x, b⁆ ≠ 1 := fun h1 ↦ hxb (commutatorElement_eq_one_iff_commute.mp h1)
  have hxb_ord : orderOf ⁅x, b⁆ = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hcp x b))).resolve_left fun h1 ↦
      hxb_ne (orderOf_eq_one_iff.mp h1)
  have hx_nn : ¬ (Subgroup.zpowers x).Normal :=
    (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mpr
      ⟨hz_not_x, fun hle ↦ hxb (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers x)) b).symm⟩
  have hb_nn : ¬ (Subgroup.zpowers b).Normal :=
    (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mpr
      ⟨hz_not_b, fun hle ↦ hxb (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers b)) x)⟩
  have hchoose : ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ z ∉ Subgroup.zpowers (x * b ^ j) := by
    rcases eq_or_lt_of_le hkb_ge_e with rfl | hlt
    · let u := x ^ (p ^ (e - 1))
      let v := b ^ (p ^ (e - 1))
      have hv_not_z : v ∉ Subgroup.zpowers z :=
        pow_pred_not_mem_zpowers hp he_pos hkb hz_ord hz_not_b
      have hnot_both : ¬ (u * v ∈ Subgroup.zpowers z ∧ u * v ^ 2 ∈ Subgroup.zpowers z) := by
        rintro ⟨h1, h2⟩
        have hv_eq : v = (u * v)⁻¹ * (u * v ^ 2) := by rw [sq]; group
        exact hv_not_z (hv_eq ▸ mul_mem (inv_mem h1) h2)
      have hexj : ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ u * v ^ j ∉ Subgroup.zpowers z := by
        by_cases h1 : u * v ∈ Subgroup.zpowers z
        · exact ⟨2, Or.inr rfl, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩
        · exact ⟨1, Or.inl rfl, by simpa using h1⟩
      obtain ⟨j, hj, huv_not⟩ := hexj
      refine ⟨j, hj, not_mem_zpowers_of_pow_pred_not_mem hp he_pos ?_ ?_ hz_ord⟩
      · rw [mul_pow_prime_pow_of_odd hp hp2 hcz hcp _ _ he_pos,
          show x ^ p ^ e = 1 from he_ord ▸ pow_orderOf_eq_one x, one_mul,
          ← pow_mul, mul_comm j, pow_mul,
          show b ^ p ^ e = 1 from hkb ▸ pow_orderOf_eq_one b, one_pow]
      · rcases eq_or_lt_of_le he_pos with rfl | he2
        · simpa [u, v] using huv_not
        · rw [mul_pow_prime_pow_of_odd hp hp2 hcz hcp _ _ (by omega), ← pow_mul, mul_comm j,
            pow_mul]
          exact huv_not
    · refine ⟨1, Or.inl rfl, not_mem_zpowers_of_pow_pred_not_mem hp (by omega : 1 ≤ kb) ?_ ?_
        hz_ord⟩
      · rw [pow_one, mul_pow_prime_pow_of_odd hp hp2 hcz hcp _ _ (by omega),
          orderOf_dvd_iff_pow_eq_one.mp (he_ord ▸ Nat.pow_dvd_pow p hlt.le), one_mul,
          show b ^ p ^ kb = 1 from hkb ▸ pow_orderOf_eq_one b]
      · rw [pow_one, mul_pow_prime_pow_of_odd hp hp2 hcz hcp _ _ (by omega),
          orderOf_dvd_iff_pow_eq_one.mp (he_ord ▸ Nat.pow_dvd_pow p (by omega)), one_mul]
        exact pow_pred_not_mem_zpowers hp (by omega) hkb hz_ord hz_not_b
  obtain ⟨j, hj_12, hz_not_xbj⟩ := hchoose
  have hxbj_nn : ¬ (Subgroup.zpowers (x * b ^ j)).Normal := by
    refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mpr
      ⟨hz_not_xbj, fun hle ↦ ?_⟩
    have hcomm1 : ⁅x * b ^ j, b⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) b).symm
    rw [comm_mul_left hcz, comm_pow_left hcz, commutatorElement_self, one_pow, mul_one] at hcomm1
    exact hxb_ne hcomm1
  have hcomm_sup : ∀ (a : G) (g : G), g ∈ Subgroup.zpowers a ⊔ commutator G → ⁅a, g⁆ = 1 := by
    intro a g hg
    have hle : Subgroup.zpowers a ⊔ commutator G ≤ Subgroup.centralizer {a} := sup_le
      (Subgroup.zpowers_le.mpr fun _ h ↦ by rw [Set.mem_singleton_iff.mp h])
      (hcz.trans fun c hc _ h ↦ by
        rw [Set.mem_singleton_iff.mp h]; exact Subgroup.mem_center_iff.mp hc a)
    exact commutatorElement_eq_one_iff_commute.mpr (hle hg a rfl)
  refine hkill3 _ _ _ hx_nn hb_nn hxbj_nn
    (fun h ↦ hxb_ne (hcomm_sup x b (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers b))))
    (fun h ↦ ?_)
    (fun h ↦ ?_)
  · have h1 := hcomm_sup x (x * b ^ j)
      (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _))
    rw [comm_mul_right hcz, commutatorElement_self, one_mul, comm_pow_right hcz] at h1
    have hdvd : p ∣ j := hxb_ord ▸ orderOf_dvd_of_pow_eq_one h1
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases hj_12 with rfl | rfl <;> have hle := Nat.le_of_dvd (by decide) hdvd <;> omega
  · have h1 := hcomm_sup b (x * b ^ j)
      (h ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _))
    rw [comm_mul_right hcz, comm_pow_right hcz, commutatorElement_self, one_pow, mul_one] at h1
    exact hxb (commutatorElement_eq_one_iff_commute.mp h1).symm

/-- Helper for odd primes: ruling out `e = 1` when `z ∈ ⟨y⟩` and `M = ⟨x⟩ ⊔ ⟨y⟩ = ⊤`. -/
private lemma odd_not_top_of_ord_prime [Finite G] {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {z x y : G} (hcomm : commutator G = Subgroup.zpowers z)
    (hcz : commutator G ≤ Subgroup.center G) (hz_ord : orderOf z = p)
    (hγ : nonNormalConjClassCount G = 2)
    (hx_ord_p : orderOf x = p) (hf_ge2 : 2 ≤ f) (hf_ord : orderOf y = p ^ f)
    (hxy : ¬ Commute x y) (hz_mem_y : z ∈ Subgroup.zpowers y)
    (hyp_mem_Z : y ^ (p ^ (f - 1)) ∈ Subgroup.zpowers z)
    (hM_top : Subgroup.zpowers x ⊔ Subgroup.zpowers y = ⊤) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hxy_comm_ne : ⁅x, y⁆ ≠ 1 := fun h1 ↦ hxy (commutatorElement_eq_one_iff_commute.mp h1)
  have hzy_norm : (Subgroup.zpowers y).Normal :=
    Subgroup.Normal.of_commutator_le (G := G) (by
      rw [hcomm]; exact Subgroup.zpowers_le.mpr hz_mem_y)
  have hinf_bot : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ := by
    by_contra hne
    have hdvd : Nat.card (Subgroup.zpowers y ⊓ Subgroup.zpowers x : Subgroup G) ∣ p := by
      have h1 := Subgroup.card_dvd_of_le
        (inf_le_right : Subgroup.zpowers y ⊓ Subgroup.zpowers x ≤ Subgroup.zpowers x)
      rwa [Nat.card_zpowers, hx_ord_p] at h1
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact hne ((Subgroup.eq_bot_iff_card _).mpr h1)
    · have heq : Subgroup.zpowers y ⊓ Subgroup.zpowers x = Subgroup.zpowers x :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp_eq, Nat.card_zpowers, hx_ord_p])
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers x).1
      exact hxy (hj ▸ Commute.zpow_left (Commute.refl y) j)
  have hG_card : Nat.card G = p ^ f * p := by
    have h1 := card_sup_mul_card_inf_of_normal (Subgroup.zpowers y) (Subgroup.zpowers x)
    rw [sup_comm, hM_top, Subgroup.card_top, hinf_bot, Subgroup.card_bot, mul_one,
      Nat.card_zpowers, Nat.card_zpowers, hf_ord, hx_ord_p] at h1
    exact h1
  have hxy_mem_yp : ⁅x, y⁆ ∈ Subgroup.zpowers (y ^ (p ^ (f - 1))) := by
    have hyp_ord : orderOf (y ^ (p ^ (f - 1))) = p := by
      rw [orderOf_pow' y (pow_ne_zero _ hp.ne_zero), hf_ord,
        Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
        Nat.pow_div (by omega) hp.pos, show f - (f - 1) = 1 by omega, pow_one]
    have heq : Subgroup.zpowers (y ^ (p ^ (f - 1))) = commutator G := by
      rw [hcomm]
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyp_mem_Z)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hyp_ord, hz_ord])
    rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  obtain ⟨c, hc_eq⟩ := Subgroup.mem_zpowers_iff.mp hxy_mem_yp
  have hc_ne0 : (c : ZMod p) ≠ 0 := fun h0 ↦ hxy_comm_ne <| by
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0
    rw [← hc_eq, ht, zpow_mul, zpow_natCast, ← pow_mul, ← pow_succ,
      show f - 1 + 1 = f by omega, ← hf_ord, pow_orderOf_eq_one, one_zpow]
  let r : ℕ := ((c : ZMod p)⁻¹ : ZMod p).val
  have hr_cop : Nat.Coprime r p := by
    have hr_ne0 : (r : ZMod p) ≠ 0 := by
      simp only [r, ZMod.natCast_zmod_val]; exact inv_ne_zero hc_ne0
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hr_ne0 ((ZMod.natCast_eq_zero_iff r p).mpr h)).symm
  have hxr_ord : orderOf (x ^ r) = p := by
    rw [orderOf_pow, hx_ord_p, Nat.gcd_comm, hr_cop.gcd_eq_one, Nat.div_one]
  have hconj_xr : (x ^ r) * y * (x ^ r)⁻¹ = y ^ ((1 + p ^ (f - 1) : ℕ) : ℤ) := by
    have hcr : (p : ℤ) ∣ c * (r : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      simp only [r, ZMod.natCast_zmod_val, mul_inv_cancel₀ hc_ne0, sub_self]
    obtain ⟨t, ht⟩ := hcr
    have hcr_eq : c * (r : ℤ) = (p : ℤ) * t + 1 := by linarith
    have hcomm_xr : ⁅x ^ r, y⁆ = y ^ (p ^ (f - 1)) := by
      rw [comm_pow_left hcz, ← hc_eq, ← zpow_natCast, ← zpow_mul, hcr_eq, zpow_add, zpow_mul,
        zpow_natCast, ← pow_mul, ← pow_succ, show f - 1 + 1 = f by omega, ← hf_ord,
        pow_orderOf_eq_one, one_zpow, one_mul, zpow_one]
    have h1 : (x ^ r) * y * (x ^ r)⁻¹ = ⁅x ^ r, y⁆ * y := by rw [commutatorElement_def]; group
    rw [h1, hcomm_xr, ← pow_succ, show p ^ (f - 1) + 1 = 1 + p ^ (f - 1) by omega, zpow_natCast]
  obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_add_of_le' hf_ge2
  let eM : ModularMaximalCyclicGroup p k₀ ≃* G :=
    SplitMetacyclicGroup.mulEquivOfOrder (pow_ne_zero _ hp.ne_zero) hp.ne_zero
      (ModularMaximalCyclicGroup.scaleUnit_pow p k₀)
      (a := y) (b := x ^ r) (by rw [hf_ord, hk₀]) hxr_ord
      (by
        rw [hconj_xr]
        have hlt : 1 + p ^ (k₀ + 1) < p ^ (k₀ + 2) := by
          have h2 : 2 * p ^ (k₀ + 1) ≤ p ^ (k₀ + 2) := by
            rw [show p ^ (k₀ + 2) = p * p ^ (k₀ + 1) from pow_succ' p (k₀ + 1)]
            exact Nat.mul_le_mul_right _ hp.two_le
          have hpos : 1 < p ^ (k₀ + 1) := one_lt_pow₀ hp.one_lt (by omega)
          omega
        have hval : (ModularMaximalCyclicGroup.scaleUnit p k₀ : ZMod (p ^ (k₀ + 2))).val =
            1 + p ^ (k₀ + 1) := by
          have hcoe : (ModularMaximalCyclicGroup.scaleUnit p k₀ : ZMod (p ^ (k₀ + 2))) =
              ((1 + p ^ (k₀ + 1) : ℕ) : ZMod (p ^ (k₀ + 2))) := by
            simp [ModularMaximalCyclicGroup.val_scaleUnit]
          rw [hcoe, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [ZMod.cast_eq_val, hval, show f - 1 = k₀ + 1 by omega])
      (by
        rw [eq_bot_iff]
        exact (inf_le_inf_left _
          (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers x) r))).trans hinf_bot.le)
      (by rw [hG_card, hk₀])
  have hγ1 := (nonNormalConjClassCount_congr eM).symm.trans
    (ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one hp (Or.inl hp2))
  omega

/-- No finite $p$-group for an odd prime $p$ with $|G'| = p$ satisfies $\gamma(G) = 2$. -/
theorem not_gamma_two_of_commutator_card_prime_odd [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hc : Nat.card (commutator G) = p) (hγ : nonNormalConjClassCount G = 2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hcz : commutator G ≤ Subgroup.center G := commutator_le_center_of_card_prime hp hG hc
  have hZ_cyc : IsCyclic (commutator G) := isCyclic_of_prime_card hc
  obtain ⟨z_sub, hz_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := commutator G)
  let z : G := z_sub
  have hz_mem_c : z ∈ commutator G := z_sub.property
  have hz_ord : orderOf z = p := by rw [Subgroup.orderOf_coe, hz_ord_sub, hc]
  have hz_center : z ∈ Subgroup.center G := hcz hz_mem_c
  have hcomm : commutator G = Subgroup.zpowers z :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_c)
      (by rw [Nat.card_zpowers, hz_ord, hc])).symm
  have hz_norm : (Subgroup.zpowers z).Normal := hcomm ▸ inferInstance
  have hcp : ∀ a b : G, ⁅a, b⁆ ^ p = 1 := fun a b ↦ by
    have hmem : ⁅a, b⁆ ∈ Subgroup.zpowers z := by
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hz_ord,
      pow_orderOf_eq_one, one_zpow]
  have hpow_center : ∀ a : G, a ^ p ∈ Subgroup.center G := fun a ↦ by
    rw [Subgroup.mem_center_iff]; intro b
    exact (commutatorElement_eq_one_iff_commute.mp (by rw [comm_pow_right hcz, hcp])).eq
  obtain ⟨H₁, H₂, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  have hkill3 : ∀ K₁ K₂ K₃ : Subgroup G, ¬ K₁.Normal → ¬ K₂.Normal → ¬ K₃.Normal →
      K₁ ⊔ commutator G ≠ K₂ ⊔ commutator G →
      K₁ ⊔ commutator G ≠ K₃ ⊔ commutator G →
      K₂ ⊔ commutator G ≠ K₃ ⊔ commutator G → False :=
    fun K₁ K₂ K₃ h1 h2 h3 d12 d13 d23 ↦
      not_three_nonNormal_orbits hall h1 h2 h3
        (fun hm ↦ d12 (sup_commutator_eq_of_mem_orbit hm).symm)
        (fun hm ↦ d13 (sup_commutator_eq_of_mem_orbit hm).symm)
        (fun hm ↦ d23 (sup_commutator_eq_of_mem_orbit hm).symm)
  have hex_nn : ∃ a : G, ¬ (Subgroup.zpowers a).Normal := by
    by_contra h; push Not at h
    have hded : IsDedekind G := isDedekind_iff_forall_zpowers_normal.mpr h
    rw [nonNormalConjClassCount_eq_zero_of_isDedekind] at hγ; omega
  classical
  let _ := Fintype.ofFinite G
  let Sx : Finset G := Finset.univ.filter fun a ↦ ¬ (Subgroup.zpowers a).Normal
  have hSx_ne : Sx.Nonempty := by
    obtain ⟨a, ha⟩ := hex_nn; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨x, hx_mem, hx_min⟩ := Sx.exists_min_image orderOf hSx_ne
  have hx_nn : ¬ (Subgroup.zpowers x).Normal := (Finset.mem_filter.mp hx_mem).2
  have ⟨hz_not_x, hx_nc⟩ := (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mp hx_nn
  have hx_not_c : x ∉ Subgroup.center G := fun hxc ↦ hx_nc (Subgroup.zpowers_le.mpr hxc)
  obtain ⟨e, he_ord⟩ := (IsPGroup.iff_orderOf.mp hG) x
  have he_pos : 1 ≤ e := by
    by_contra h0; have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he_ord
    exact hx_not_c (orderOf_eq_one_iff.mp he_ord ▸ one_mem _)
  let Sy : Finset G := Finset.univ.filter fun b ↦ ¬ Commute x b
  have hSy_ne : Sy.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx_not_c; rw [Subgroup.mem_center_iff]; intro b
    by_contra hnc
    have : b ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc ↦ hnc hc.symm.eq⟩
    rw [h] at this; exact Finset.notMem_empty _ this
  obtain ⟨y, hy_mem, hy_min⟩ := Sy.exists_min_image orderOf hSy_ne
  have hxy : ¬ Commute x y := (Finset.mem_filter.mp hy_mem).2
  obtain ⟨f, hf_ord⟩ := (IsPGroup.iff_orderOf.mp hG) y
  have hf_pos : 1 ≤ f := by
    by_contra h0; have hf0 : f = 0 := by omega
    rw [hf0, pow_zero] at hf_ord
    exact hxy (orderOf_eq_one_iff.mp hf_ord ▸ Commute.one_right x)
  have hxy_comm_ne : ⁅x, y⁆ ≠ 1 := fun h1 ↦ hxy (commutatorElement_eq_one_iff_commute.mp h1)
  have hxy_comm_ord : orderOf ⁅x, y⁆ = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hcp x y))).resolve_left fun h1 ↦
      hxy_comm_ne (orderOf_eq_one_iff.mp h1)
  have hkill_O1 : ∀ (b : G) (kb : ℕ), ¬ Commute x b → orderOf b = p ^ kb →
      z ∉ Subgroup.zpowers b → False := fun b kb hxb hkb hz_not_b ↦ by
    have hb_nn : ¬ (Subgroup.zpowers b).Normal :=
      (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mpr
        ⟨hz_not_b, fun hle ↦ hxb (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers b)) x)⟩
    have hle := hx_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_nn⟩)
    rw [he_ord, hkb] at hle
    exact odd_kill_disjoint_pair hp hp2 hcomm hcz hz_ord hcp hkill3 he_pos
      ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle) he_ord hkb hz_not_x hz_not_b hxb
  have hz_mem_y : z ∈ Subgroup.zpowers y := by
    by_contra hnot; exact hkill_O1 y f hxy hf_ord hnot
  have hf_ge2 : 2 ≤ f := by
    by_contra hlt; have hf1 : f = 1 := by omega
    rw [hf1, pow_one] at hf_ord
    have heq : Subgroup.zpowers z = Subgroup.zpowers y :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_y)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hf_ord])
    exact hxy (Subgroup.mem_center_iff.mp
      ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers y)) x)
  have hyp_mem_Z : y ^ (p ^ (f - 1)) ∈ Subgroup.zpowers z :=
    pow_pred_mem_zpowers_of_mem hp hf_pos hf_ord hz_ord hz_mem_y
  rcases eq_or_lt_of_le he_pos with he1 | he_ge2
  · -- `e = 1`: `M = ⟨x⟩ ⊔ ⟨y⟩ < ⊤`, pick `w ∈ centralizer M \ M` of minimal order `p ^ d`.
    have hx_ord_p : orderOf x = p := by rw [he_ord, ← he1, pow_one]
    let M : Subgroup G := Subgroup.zpowers x ⊔ Subgroup.zpowers y
    have hM_lt : M < ⊤ := lt_of_le_of_ne le_top fun hM_top ↦
      odd_not_top_of_ord_prime hp hp2 hcomm hcz hz_ord hγ hx_ord_p hf_ge2 hf_ord hxy hz_mem_y
        hyp_mem_Z hM_top
    let C : Subgroup G := Subgroup.centralizer (M : Set G)
    let Sw : Finset G := Finset.univ.filter fun w ↦ w ∈ C ∧ w ∉ M
    have hSw_ne : Sw.Nonempty := by
      obtain ⟨w, hwC, hwM⟩ := exists_centralizer_not_mem_of_lt hp hcomm hcz hz_ord hxy hM_lt
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC, hwM⟩⟩
    obtain ⟨w, hw_mem, hw_min⟩ := Sw.exists_min_image orderOf hSw_ne
    have ⟨hwC, hwM⟩ := (Finset.mem_filter.mp hw_mem).2
    have hwx : Commute w x :=
      (Subgroup.mem_centralizer_iff.mp hwC x (le_sup_left (α := Subgroup G)
        (Subgroup.mem_zpowers x))).symm
    have hwy : Commute w y :=
      (Subgroup.mem_centralizer_iff.mp hwC y (le_sup_right (α := Subgroup G)
        (Subgroup.mem_zpowers y))).symm
    obtain ⟨d, hd_ord⟩ := (IsPGroup.iff_orderOf.mp hG) w
    have hd_pos : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hd_ord
      exact hwM (orderOf_eq_one_iff.mp hd_ord ▸ one_mem M)
    by_cases hz_mem_w : z ∈ Subgroup.zpowers w
    · have hwp_mem_Z : w ^ (p ^ (d - 1)) ∈ Subgroup.zpowers z :=
        pow_pred_mem_zpowers_of_mem hp hd_pos hd_ord hz_ord hz_mem_w
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt; have hd1 : d = 1 := by omega
        rw [hd1, pow_one] at hd_ord
        have heq : Subgroup.zpowers z = Subgroup.zpowers w :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_w)
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hd_ord])
        exact hwM (le_sup_right (α := Subgroup G)
          ((Subgroup.zpowers_le.mpr hz_mem_y) (heq.symm ▸ Subgroup.mem_zpowers w)))
      have hyp_ord : orderOf (y ^ (p ^ (f - 1))) = p := by
        rw [orderOf_pow' y (pow_ne_zero _ hp.ne_zero), hf_ord,
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
          Nat.pow_div (by omega) hp.pos, show f - (f - 1) = 1 by omega, pow_one]
      have hwp_ord : orderOf (w ^ (p ^ (d - 1))) = p := by
        rw [orderOf_pow' w (pow_ne_zero _ hp.ne_zero), hd_ord,
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
          Nat.pow_div (by omega) hp.pos, show d - (d - 1) = 1 by omega, pow_one]
      have hZ_eq_yp : Subgroup.zpowers (y ^ (p ^ (f - 1))) = Subgroup.zpowers z :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyp_mem_Z)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hyp_ord, hz_ord])
      have hZ_eq_wp : Subgroup.zpowers (w ^ (p ^ (d - 1))) = Subgroup.zpowers z :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hwp_mem_Z)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hwp_ord, hz_ord])
      by_cases hdf : d < f
      · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hZ_eq_yp.symm ▸ inv_mem hwp_mem_Z)
        let y0 : G := y ^ (p ^ (f - d))
        have hy0C : y0 ∈ C := by
          obtain ⟨t, ht⟩ := dvd_pow_self p (by omega : f - d ≠ 0)
          have hy0_c : y0 ∈ Subgroup.center G := by
            rw [show y0 = (y ^ p) ^ t by dsimp only [y0]; rw [← pow_mul, ht]]
            exact pow_mem (hpow_center y) t
          exact fun m _ ↦ Subgroup.mem_center_iff.mp hy0_c m
        let w' : G := w * y0 ^ k
        have hw'C : w' ∈ C := mul_mem hwC (zpow_mem hy0C k)
        have hw'M : w' ∉ M := fun hm ↦ hwM <| by
          have h1 : w = w' * (y0 ^ k)⁻¹ := by dsimp only [w']; group
          exact h1 ▸ mul_mem hm (inv_mem (zpow_mem (pow_mem
            (le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y)) _) k))
        have hw'_pow : w' ^ (p ^ (d - 1)) = 1 := by
          rw [((hwy.pow_right _).zpow_right k).mul_pow, ← zpow_natCast (y0 ^ k), ← zpow_mul,
            mul_comm k, zpow_mul, zpow_natCast]
          dsimp only [y0]
          rw [← pow_mul, ← pow_add, show f - d + (d - 1) = f - 1 by omega, hk, mul_inv_cancel]
        have hle := hw_min w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'C, hw'M⟩)
        have hord_le : orderOf w' ≤ p ^ (d - 1) :=
          Nat.le_of_dvd (pow_pos hp.pos _) (orderOf_dvd_of_pow_eq_one hw'_pow)
        have hlt : p ^ (d - 1) < p ^ d := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [hd_ord] at hle; omega
      · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hZ_eq_wp.symm ▸ inv_mem hyp_mem_Z)
        let w0 : G := w ^ (p ^ (d - f))
        let y' : G := y * w0 ^ k
        have hxy' : ¬ Commute x y' := fun hc' ↦ hxy <| by
          have hy_eq : y = y' * (w0 ^ k)⁻¹ := by dsimp only [y']; group
          exact hy_eq ▸ hc'.mul_right ((hwx.symm.pow_right _).zpow_right k).inv_right
        have hy'_pow : y' ^ (p ^ (f - 1)) = 1 := by
          rw [((hwy.symm.pow_right _).zpow_right k).mul_pow, ← zpow_natCast (w0 ^ k), ← zpow_mul,
            mul_comm k, zpow_mul, zpow_natCast]
          dsimp only [w0]
          rw [← pow_mul, ← pow_add, show d - f + (f - 1) = d - 1 by omega, hk, mul_inv_cancel]
        have hle := hy_min y' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy'⟩)
        have hord_le : orderOf y' ≤ p ^ (f - 1) :=
          Nat.le_of_dvd (pow_pos hp.pos _) (orderOf_dvd_of_pow_eq_one hy'_pow)
        have hlt : p ^ (f - 1) < p ^ f := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [hf_ord] at hle; omega
    · -- `z ∉ ⟨w⟩`: `u = w ^ (p ^ (d - 1))` gives 3 classes `⟨x * u ^ j⟩` (`j = 0, 1, 2`).
      let u : G := w ^ (p ^ (d - 1))
      have hu_ord : orderOf u = p := by
        rw [orderOf_pow' w (pow_ne_zero _ hp.ne_zero), hd_ord,
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
          Nat.pow_div (by omega) hp.pos, show d - (d - 1) = 1 by omega, pow_one]
      have hu_not_z : u ∉ Subgroup.zpowers z :=
        pow_pred_not_mem_zpowers hp hd_pos hd_ord hz_ord hz_mem_w
      have hux : Commute u x := hwx.pow_left _
      have huy : Commute u y := hwy.pow_left _
      have hxu_p : ∀ j : ℕ, (x * u ^ j) ^ p = 1 := fun j ↦ by
        rw [(hux.symm.pow_right j).mul_pow, show x ^ p = 1 from hx_ord_p ▸ pow_orderOf_eq_one x,
          one_mul, ← pow_mul, mul_comm j, pow_mul,
          show u ^ p = 1 from hu_ord ▸ pow_orderOf_eq_one u, one_pow]
      have hxuj_nn : ∀ j : ℕ, ¬ (Subgroup.zpowers (x * u ^ j)).Normal := fun j ↦ by
        have hxuj_nc : ¬ Commute (x * u ^ j) y := fun hc' ↦ hxy <| by
          have hx_eq : x = (x * u ^ j) * (u ^ j)⁻¹ := by group
          exact hx_eq ▸ hc'.mul_left (huy.pow_left j).inv_left
        have hz_not : z ∉ Subgroup.zpowers (x * u ^ j) := fun hz_in ↦ by
          have hord : orderOf (x * u ^ j) = p :=
            ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hxu_p j))).resolve_left fun h1 ↦
              hxuj_nc (orderOf_eq_one_iff.mp h1 ▸ Commute.one_left y)
          have heq : Subgroup.zpowers z = Subgroup.zpowers (x * u ^ j) :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_in)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord, hord])
          exact hxuj_nc (Subgroup.mem_center_iff.mp
            ((Subgroup.zpowers_le.mpr hz_center) (heq.symm ▸ Subgroup.mem_zpowers _)) y).symm
        exact (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mpr
          ⟨hz_not, fun hle ↦ hxuj_nc
            (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) y).symm⟩
      have hneq_ij : ∀ i j : ℕ, i < j → j ≤ 2 →
          Subgroup.zpowers (x * u ^ i) ⊔ commutator G ≠
            Subgroup.zpowers (x * u ^ j) ⊔ commutator G := fun i j hij hj2 hEq ↦ by
        have hmem : x * u ^ i ∈ (Subgroup.zpowers (x * u ^ j) : Set G) *
            (Subgroup.zpowers z : Set G) := by
          rw [← Subgroup.mul_normal, ← hcomm]
          exact hEq ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _)
        rcases Set.mem_mul.mp hmem with ⟨_, ⟨m, rfl⟩, _, ⟨r, rfl⟩, heq⟩
        dsimp only at heq
        have hcomm_y : ⁅x * u ^ i, y⁆ = ⁅(x * u ^ j) ^ m * z ^ r, y⁆ :=
          congrArg (⁅·, y⁆) heq.symm
        have huy1 : ⁅u, y⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr huy
        have hzy1 : ⁅z, y⁆ = 1 :=
          commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hz_center y).symm
        rw [comm_mul_left hcz, comm_mul_left hcz, comm_zpow_left hcz, comm_zpow_left hcz,
          comm_mul_left hcz, comm_pow_left hcz u y i, comm_pow_left hcz u y j, huy1, hzy1,
          one_pow, one_pow, one_zpow, mul_one, mul_one] at hcomm_y
        have hdvd : (p : ℤ) ∣ m - 1 := by
          have h1 : ⁅x, y⁆ ^ (m - 1) = 1 := by rw [zpow_sub, zpow_one, ← hcomm_y, mul_inv_cancel]
          simpa [hxy_comm_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
        obtain ⟨t, ht⟩ := hdvd
        have hm_val : (x * u ^ j) ^ m = x * u ^ j := by
          rw [show m = 1 + (p : ℤ) * t by linarith, zpow_add, zpow_one, zpow_mul, zpow_natCast,
            hxu_p j, one_zpow, mul_one]
        rw [hm_val] at heq
        have hu_mem : u ^ (j - i) ∈ Subgroup.zpowers z := by
          have hu_eq : u ^ (j - i) = z ^ (-r) := by
            have h1 : u ^ j * z ^ r = u ^ i := by
              have := congrArg (fun g ↦ x⁻¹ * g) heq; simpa [mul_assoc] using this
            have h2 : u ^ j = u ^ i * u ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
            rw [h2, mul_assoc] at h1
            rw [zpow_neg]
            exact eq_inv_of_mul_eq_one_left (mul_left_cancel (h1.trans (mul_one _).symm))
          exact hu_eq ▸ Subgroup.zpow_mem_zpowers z (-r)
        have hji_cop : Nat.Coprime (j - i) p := by
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          exact (hp.coprime_iff_not_dvd.mpr fun h ↦ by
            have hle := Nat.le_of_dvd (by omega) h; omega).symm
        have hord_ji : orderOf (u ^ (j - i)) = p := by
          rw [orderOf_pow, hu_ord, Nat.gcd_comm, hji_cop.gcd_eq_one, Nat.div_one]
        have heq_u : Subgroup.zpowers (u ^ (j - i)) = Subgroup.zpowers u :=
          Subgroup.eq_of_le_of_card_ge
            (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers u) _))
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_ji, hu_ord])
        exact hu_not_z ((Subgroup.zpowers_le.mpr hu_mem) (heq_u.symm ▸ Subgroup.mem_zpowers u))
      exact hkill3 _ _ _ (hxuj_nn 0) (hxuj_nn 1) (hxuj_nn 2)
        (hneq_ij 0 1 (by decide) (by decide))
        (hneq_ij 0 2 (by decide) (by decide))
        (hneq_ij 1 2 (by decide) (by decide))
  · -- `e ≥ 2`: split `f ≤ e` vs `e < f`.
    by_cases hef : f ≤ e
    · have hxy_nc : ¬ Commute x (x * y) := fun hc' ↦ hxy <| by
        have hy_eq : y = x⁻¹ * (x * y) := by group
        exact hy_eq ▸ (Commute.refl x).inv_right.mul_right hc'
      have hxy_pow_e : (x * y) ^ (p ^ e) = 1 := by
        rw [mul_pow_prime_pow_of_odd hp hp2 hcz hcp _ _ he_pos,
          show x ^ p ^ e = 1 from he_ord ▸ pow_orderOf_eq_one x, one_mul,
          orderOf_dvd_iff_pow_eq_one.mp (hf_ord ▸ Nat.pow_dvd_pow p hef)]
      have hxy_pred : (x * y) ^ (p ^ (e - 1)) ∉ Subgroup.zpowers z := by
        rw [mul_pow_prime_pow_of_odd hp hp2 hcz hcp _ _ (by omega)]
        intro hmem
        have hy_term : y ^ (p ^ (e - 1)) ∈ Subgroup.zpowers z := by
          rcases eq_or_lt_of_le hef with rfl | hlt
          · exact hyp_mem_Z
          · rw [orderOf_dvd_iff_pow_eq_one.mp (hf_ord ▸ Nat.pow_dvd_pow p (by omega))]
            exact one_mem _
        have hx_term : x ^ (p ^ (e - 1)) ∈ Subgroup.zpowers z := by
          have h1 : x ^ (p ^ (e - 1)) = (x ^ (p ^ (e - 1)) * y ^ (p ^ (e - 1))) *
              (y ^ (p ^ (e - 1)))⁻¹ := by group
          exact h1 ▸ mul_mem hmem (inv_mem hy_term)
        exact pow_pred_not_mem_zpowers hp he_pos he_ord hz_ord hz_not_x hx_term
      have hz_not_xy : z ∉ Subgroup.zpowers (x * y) :=
        not_mem_zpowers_of_pow_pred_not_mem hp he_pos hxy_pow_e hxy_pred hz_ord
      obtain ⟨kxy, hkxy⟩ := (IsPGroup.iff_orderOf.mp hG) (x * y)
      exact hkill_O1 (x * y) kxy hxy_nc hkxy hz_not_xy
    · have hef_lt : e < f := not_le.mp hef
      let v : G := y ^ (p ^ (f - e))
      have hv_center : v ∈ Subgroup.center G := by
        obtain ⟨t, ht⟩ := dvd_pow_self p (by omega : f - e ≠ 0)
        rw [show v = (y ^ p) ^ t by dsimp only [v]; rw [← pow_mul, ht]]
        exact pow_mem (hpow_center y) t
      have hv_ord : orderOf v = p ^ e := by
        rw [orderOf_pow' y (pow_ne_zero _ hp.ne_zero), hf_ord,
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
          Nat.pow_div (by omega) hp.pos, show f - (f - e) = e by omega]
      have hvp_eq : v ^ (p ^ (e - 1)) = y ^ (p ^ (f - 1)) := by
        dsimp only [v]; rw [← pow_mul, ← pow_add, show f - e + (e - 1) = f - 1 by omega]
      have hvp_ord : orderOf (v ^ (p ^ (e - 1))) = p := by
        rw [hvp_eq, orderOf_pow' y (pow_ne_zero _ hp.ne_zero), hf_ord,
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
          Nat.pow_div (by omega) hp.pos, show f - (f - 1) = 1 by omega, pow_one]
      have hxvj_pow : ∀ j : ℕ, (x * v ^ j) ^ (p ^ e) = 1 := fun j ↦ by
        have hvc : Commute x (v ^ j) :=
          (show Commute x v from Subgroup.mem_center_iff.mp hv_center x).pow_right j
        rw [hvc.mul_pow, show x ^ p ^ e = 1 from he_ord ▸ pow_orderOf_eq_one x, one_mul,
          ← pow_mul, mul_comm j, pow_mul,
          show v ^ p ^ e = 1 from hv_ord ▸ pow_orderOf_eq_one v, one_pow]
      have hxvj_nn : ∀ j : ℕ, ¬ (Subgroup.zpowers (x * v ^ j)).Normal := fun j ↦ by
        have hvc : Commute x (v ^ j) :=
          (show Commute x v from Subgroup.mem_center_iff.mp hv_center x).pow_right j
        have hpred : (x * v ^ j) ^ (p ^ (e - 1)) ∉ Subgroup.zpowers z := by
          rw [hvc.mul_pow, ← pow_mul, mul_comm j, pow_mul, hvp_eq]
          intro hmem
          have hx_mem : x ^ (p ^ (e - 1)) ∈ Subgroup.zpowers z := by
            have h1 : x ^ (p ^ (e - 1)) = (x ^ (p ^ (e - 1)) * (y ^ (p ^ (f - 1))) ^ j) *
                ((y ^ (p ^ (f - 1))) ^ j)⁻¹ := by group
            exact h1 ▸ mul_mem hmem (inv_mem (pow_mem hyp_mem_Z j))
          exact pow_pred_not_mem_zpowers hp he_pos he_ord hz_ord hz_not_x hx_mem
        have hz_not : z ∉ Subgroup.zpowers (x * v ^ j) :=
          not_mem_zpowers_of_pow_pred_not_mem hp he_pos (hxvj_pow j) hpred hz_ord
        refine (not_normal_iff_of_commutator_eq_zpowers hcomm hz_ord hp _).mpr
          ⟨hz_not, fun hle ↦ ?_⟩
        have h1 : ⁅x * v ^ j, y⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr
          (Subgroup.mem_center_iff.mp (hle (Subgroup.mem_zpowers _)) y).symm
        have hvy1 : ⁅v, y⁆ = 1 :=
          commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hv_center y).symm
        rw [comm_mul_left hcz, comm_pow_left hcz v y j, hvy1, one_pow, mul_one] at h1
        exact hxy_comm_ne h1
      have hneq_ij : ∀ i j : ℕ, i < j → j ≤ 2 →
          Subgroup.zpowers (x * v ^ i) ⊔ commutator G ≠
            Subgroup.zpowers (x * v ^ j) ⊔ commutator G := fun i j hij hj2 hEq ↦ by
        have hmem : x * v ^ i ∈ (Subgroup.zpowers (x * v ^ j) : Set G) *
            (Subgroup.zpowers z : Set G) := by
          rw [← Subgroup.mul_normal, ← hcomm]
          exact hEq ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers _)
        rcases Set.mem_mul.mp hmem with ⟨_, ⟨m, rfl⟩, _, ⟨r, rfl⟩, heq⟩
        dsimp only at heq
        have hcomm_y : ⁅x * v ^ i, y⁆ = ⁅(x * v ^ j) ^ m * z ^ r, y⁆ :=
          congrArg (⁅·, y⁆) heq.symm
        have hvy1 : ⁅v, y⁆ = 1 :=
          commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hv_center y).symm
        have hzy1 : ⁅z, y⁆ = 1 :=
          commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hz_center y).symm
        rw [comm_mul_left hcz, comm_mul_left hcz, comm_zpow_left hcz, comm_zpow_left hcz,
          comm_mul_left hcz, comm_pow_left hcz v y i, comm_pow_left hcz v y j, hvy1, hzy1,
          one_pow, one_pow, one_zpow, mul_one, mul_one] at hcomm_y
        have hdvd : (p : ℤ) ∣ m - 1 := by
          have h1 : ⁅x, y⁆ ^ (m - 1) = 1 := by rw [zpow_sub, zpow_one, ← hcomm_y, mul_inv_cancel]
          simpa [hxy_comm_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
        obtain ⟨t, ht⟩ := hdvd
        have hcancel : v ^ (j - i) * ((x * v ^ j) ^ ((p : ℤ) * t) * z ^ r) = 1 := by
          rw [show m = 1 + (p : ℤ) * t by linarith, zpow_add, zpow_one, mul_assoc, mul_assoc] at heq
          have h1 : v ^ j * ((x * v ^ j) ^ ((p : ℤ) * t) * z ^ r) = v ^ i := by
            have := congrArg (fun g ↦ x⁻¹ * g) heq; simpa [mul_assoc] using this
          have h2 : v ^ j = v ^ i * v ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
          have h1' : v ^ i * (v ^ (j - i) * ((x * v ^ j) ^ ((p : ℤ) * t) * z ^ r)) = v ^ i * 1 := by
            rw [← mul_assoc, ← h2, mul_one]; exact h1
          exact mul_left_cancel h1'
        have hpow_pred := congrArg (fun g : G ↦ g ^ (p ^ (e - 1))) hcancel
        have hcomm_terms : Commute (v ^ (j - i)) ((x * v ^ j) ^ ((p : ℤ) * t) * z ^ r) :=
          (show Commute v _ from (Subgroup.mem_center_iff.mp hv_center _).symm).pow_left _
        rw [hcomm_terms.mul_pow, one_pow] at hpow_pred
        have hsecond1 : ((x * v ^ j) ^ ((p : ℤ) * t) * z ^ r) ^ (p ^ (e - 1)) = 1 := by
          have hc2 : Commute ((x * v ^ j) ^ ((p : ℤ) * t)) (z ^ r) :=
            (show Commute _ z from Subgroup.mem_center_iff.mp hz_center _).zpow_right r
          rw [hc2.mul_pow]
          have h1 : ((x * v ^ j) ^ ((p : ℤ) * t)) ^ (p ^ (e - 1)) = 1 := by
            rw [← zpow_natCast, ← zpow_mul,
              show (p : ℤ) * t * (p ^ (e - 1) : ℕ) = ((p ^ e : ℕ) : ℤ) * t by
                have : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
                rw [this]; push_cast; ring,
              zpow_mul, zpow_natCast, hxvj_pow j, one_zpow]
          have h2 : (z ^ r) ^ (p ^ (e - 1)) = 1 := by
            obtain ⟨s, hs⟩ := dvd_pow_self p (by omega : e - 1 ≠ 0)
            rw [← zpow_natCast, ← zpow_mul, hs, Nat.cast_mul,
              show r * ((p : ℤ) * (s : ℤ)) = (p : ℤ) * (r * (s : ℤ)) by ring,
              zpow_mul, zpow_natCast, show z ^ p = 1 from hz_ord ▸ pow_orderOf_eq_one z, one_zpow]
          rw [h1, h2, mul_one]
        rw [hsecond1, mul_one, ← pow_mul, mul_comm (j - i), pow_mul] at hpow_pred
        have hdvd_ji : p ∣ j - i := hvp_ord ▸ orderOf_dvd_of_pow_eq_one hpow_pred
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hle := Nat.le_of_dvd (by omega) hdvd_ji; omega
      exact hkill3 _ _ _ (hxvj_nn 0) (hxvj_nn 1) (hxvj_nn 2)
        (hneq_ij 0 1 (by decide) (by decide))
        (hneq_ij 0 2 (by decide) (by decide))
        (hneq_ij 1 2 (by decide) (by decide))

end OddPrimeClassTwo

end Group
