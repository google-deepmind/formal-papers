module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.Index.NormalCore

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import TauCeti.GroupTheory.Perm.FinFour.Matching

/-!
# Prime-Power Elements, Prime-Power Covering Sets, and the Giudici–Morgan–Praeger Conjectures

Formalizes $p$-elements (`Group.IsPrimePowerElement`), elements of prime-power order
(`Group.IsPrimePowerOrder`), subgroup prime-power sets (`Subgroup.primePowerSet`), ambient and
automorphism prime-power covering sets (`Subgroup.primePowerCoveringSet`,
`Subgroup.autPrimePowerCoveringSet`), the maximum prime-power automorphism/conjugacy class counts
`Group.maxPrimePowerAutClasses` ($m(G)$) and `Group.maxPrimePowerConjClasses` ($m_0(G)$), the
canonical external predicates (`Group.SatisfiesGuralnickSaxlCovering`, `Group.IsGMPOrderBound`) and
open covering conjectures (`Group.PrimePowerCoveringConjectureOne`,
`Group.PrimePowerCoveringConjectureTwo`) following `PaperLib/CONJECTURES.md`, their
unconditional equivalence `Group.primePowerCoveringConjectureOne_iff_two`, and concrete
`[Nontrivial]` witnesses on `alternatingGroup (Fin 4)` and `Multiplicative (ZMod 2)`.

## Main declarations

- **Prime-power elements**: `Group.IsPrimePowerElement`, `Group.isPrimePowerElement_def`,
  `Group.isPrimePowerElement_iff`, `Group.isPrimePowerElement_one`,
  `Group.isPrimePowerElement_conj`, `Group.isPrimePowerElement_pow`,
  `Group.isPrimePowerElement_map_injective`, `Group.isPrimePowerElement_subtype_iff`,
  `Group.exists_isPrimePowerElement_mk'_eq`, `Group.IsPrimePowerOrder`,
  `Group.isPrimePowerOrder_def`, `Group.isPrimePowerOrder_iff`, `Group.isPrimePowerOrder_one`,
  `Group.isPrimePowerOrder_conj`, `Group.isPrimePowerOrder_pow`,
  `Group.isPrimePowerOrder_map_injective`, `Group.isPrimePowerOrder_subtype_iff`,
  `Group.exists_isPrimePowerOrder_mk'_eq`, `Group.closure_isPrimePowerOrder_eq_top`.
- **Prime-power sets & covering sets**: `Subgroup.primePowerSet`, `Subgroup.primePowerSet_def`,
  `Subgroup.mem_primePowerSet_iff`, `Subgroup.one_mem_primePowerSet`,
  `Subgroup.primePowerCoveringSet`, `Subgroup.primePowerCoveringSet_def`,
  `Subgroup.mem_primePowerCoveringSet_iff`, `Subgroup.primePowerSet_subset_primePowerCoveringSet`,
  `Subgroup.primePowerCoveringSet_mono`,
  `Subgroup.primePowerCoveringSet_eq_primePowerSet_of_normal`,
  `Subgroup.primePowerCoveringSet_subset_of_le_of_normal`,
  `Subgroup.primePowerCoveringSet_map_mulEquiv`,
  `Subgroup.le_of_primePowerCoveringSet_eq_of_normal`,
  `Subgroup.primePowerCoveringSet_inf_eq_of_normal`.
- **Class counts $m(G)$ and $m_0(G)$**: `MulAut.primePowerOrbits`,
  `Group.maxPrimePowerAutClasses`, `Group.maxPrimePowerAutClasses_def`,
  `Group.two_le_maxPrimePowerAutClasses_of_nontrivial`,
  `Group.two_le_maxPrimePowerAutClasses_of_isNonabelianSimple`, `ConjAct.primePowerOrbits`,
  `Group.maxPrimePowerConjClasses`, `Group.maxPrimePowerConjClasses_def`,
  `Group.maxPrimePowerAutClasses_le_maxPrimePowerConjClasses`,
  `MulEquiv.maxPrimePowerAutClasses_eq`, `MulEquiv.maxPrimePowerConjClasses_eq`.
- **External predicates, conjectures & equivalence**: `Subgroup.autPrimePowerCoveringSet`,
  `Subgroup.autPrimePowerCoveringSet_def`, `Subgroup.mem_autPrimePowerCoveringSet_iff`,
  `Subgroup.autPrimePowerCoveringSet_innerAut_eq`, `Group.SatisfiesGuralnickSaxlCovering`,
  `Group.satisfiesGuralnickSaxlCovering_def`, `Group.satisfiesGuralnickSaxlCovering_iff`,
  `Group.eq_top_of_autPrimePowerCoveringSet_eq_of_satisfiesGuralnickSaxlCovering`,
  `Group.IsGMPOrderBound`, `Group.isGMPOrderBound_def`, `Group.isGMPOrderBound_iff`,
  `Group.PrimePowerCoveringConjectureOne`, `Group.primePowerCoveringConjectureOne_def`,
  `Group.primePowerCoveringConjectureOne_iff`, `Group.PrimePowerCoveringConjectureTwo`,
  `Group.primePowerCoveringConjectureTwo_def`, `Group.primePowerCoveringConjectureTwo_iff`,
  `Group.primePowerCoveringConjectureOne_iff_two`.
- **Concrete witnesses**: `Subgroup.primePowerCoveringSet_kleinFour_alternatingGroup_fin_four`,
  `Subgroup.not_primePowerCoveringSet_bot_eq_top_multiplicative_zmod_two`.

## References

* Michael Giudici, Luke Morgan, Cheryl E. Praeger, *Prime power coverings of groups*,
  arXiv:2412.15543 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Prime-power elements and generation by prime-power elements -/

namespace Group

section PrimePowerElement
variable {G H : Type*} [Group G] [Group H]

/-- An element `x : G` is a *$p$-element* if `p` is prime and `orderOf x = p ^ k` for some
`k : ℕ`. In particular, `1` is a $p$-element for every prime `p` (`k = 0`). -/
def IsPrimePowerElement (p : ℕ) (x : G) : Prop :=
  p.Prime ∧ ∃ k : ℕ, orderOf x = p ^ k

/-- Definitional equality unfolding `Group.IsPrimePowerElement`. -/
theorem isPrimePowerElement_def (p : ℕ) (x : G) :
    IsPrimePowerElement p x = (p.Prime ∧ ∃ k : ℕ, orderOf x = p ^ k) := rfl

/-- Characterization of `Group.IsPrimePowerElement`. -/
@[simp, grind =]
theorem isPrimePowerElement_iff {p : ℕ} {x : G} :
    IsPrimePowerElement p x ↔ p.Prime ∧ ∃ k : ℕ, orderOf x = p ^ k := Iff.rfl

/-- The identity `1 : G` is a $p$-element for every prime `p`. -/
theorem isPrimePowerElement_one {p : ℕ} (hp : p.Prime) : IsPrimePowerElement p (1 : G) :=
  ⟨hp, 0, by simp⟩

/-- Conjugation preserves $p$-elements. -/
theorem isPrimePowerElement_conj {p : ℕ} {x : G} (hx : IsPrimePowerElement p x) (a : G) :
    IsPrimePowerElement p (a * x * a⁻¹) := by
  refine ⟨hx.1, ?_⟩
  have hord : orderOf (a * x * a⁻¹) = orderOf x := by
    simpa [MulAut.conj_apply] using (MulAut.conj a).orderOf_eq x
  simpa [hord] using hx.2

/-- Every natural power of a $p$-element is a $p$-element. -/
theorem isPrimePowerElement_pow {p : ℕ} {x : G} (hx : IsPrimePowerElement p x) (n : ℕ) :
    IsPrimePowerElement p (x ^ n) := by
  rcases hx with ⟨hp, k, hk⟩
  refine ⟨hp, ?_⟩
  have hdvd : orderOf (x ^ n) ∣ p ^ k := hk ▸ orderOf_pow_dvd n
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨r, hr⟩

/-- Injective homomorphisms preserve and reflect $p$-elements. -/
theorem isPrimePowerElement_map_injective {f : G →* H} (hf : Function.Injective f)
    {p : ℕ} {x : G} : IsPrimePowerElement p (f x) ↔ IsPrimePowerElement p x := by
  simp only [isPrimePowerElement_iff, orderOf_injective f hf x]

/-- Membership in a subgroup `U ≤ G` preserves the $p$-element predicate. -/
@[grind =]
theorem isPrimePowerElement_subtype_iff {U : Subgroup G} {p : ℕ} {x : U} :
    IsPrimePowerElement p (x : G) ↔ IsPrimePowerElement p x :=
  isPrimePowerElement_map_injective U.subtype_injective

/-- **Prime-power lift lemma**: in a finite group `G` with normal subgroup `N`, every
$p$-element in `G ⧸ N` lifts to a $p$-element of `G`. -/
theorem exists_isPrimePowerElement_mk'_eq [Finite G] {N : Subgroup G} [N.Normal] {x : G} {p : ℕ}
    (hx : IsPrimePowerElement p (QuotientGroup.mk' N x)) :
    ∃ y : G, IsPrimePowerElement p y ∧ QuotientGroup.mk' N y = QuotientGroup.mk' N x := by
  rcases hx with ⟨hp, j, hj⟩
  set m : ℕ := ordCompl[p] (orderOf x)
  set s : ℕ := ordProj[p] (orderOf x)
  have hox_pos : 0 < orderOf x := orderOf_pos x
  have hmul : s * m = orderOf x := Nat.ordProj_mul_ordCompl_eq_self (orderOf x) p
  have hcop_pm : p.Coprime m := Nat.coprime_ordCompl hp hox_pos.ne'
  have hcop_pj_m : (p ^ j).Coprime m := hcop_pm.pow_left j
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop_pj_m 1 0
  have hkm : m ∣ k := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hk2)
  have hk_pj : k ≡ 1 [MOD orderOf (QuotientGroup.mk' N x)] := by
    rw [hj]; exact hk1
  have hy_quot : QuotientGroup.mk' N (x ^ k) = QuotientGroup.mk' N x := by
    rw [map_pow]
    have hmod : (QuotientGroup.mk' N x) ^ k = (QuotientGroup.mk' N x) ^ 1 :=
      pow_eq_pow_iff_modEq.mpr hk_pj
    simpa using hmod
  have hpow_pow : (x ^ k) ^ s = 1 := by
    rw [← pow_mul, mul_comm k s]
    obtain ⟨t, rfl⟩ := hkm
    have hsm : s * (m * t) = orderOf x * t := by rw [← mul_assoc, hmul]
    rw [hsm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hy_dvd : orderOf (x ^ k) ∣ p ^ ((orderOf x).factorization p) :=
    orderOf_dvd_of_pow_eq_one hpow_pow
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hy_dvd
  exact ⟨x ^ k, ⟨hp, r, hr⟩, hy_quot⟩

/-- An element `x : G` has *prime-power order* if it is a $p$-element for some prime `p`.
In particular, `1` has prime-power order (take `p = 2`, `k = 0`). -/
def IsPrimePowerOrder (x : G) : Prop :=
  ∃ p : ℕ, IsPrimePowerElement p x

/-- Definitional equality unfolding `Group.IsPrimePowerOrder`. -/
theorem isPrimePowerOrder_def (x : G) :
    IsPrimePowerOrder x = ∃ p : ℕ, IsPrimePowerElement p x := rfl

/-- Characterization of `Group.IsPrimePowerOrder`. -/
@[simp, grind =]
theorem isPrimePowerOrder_iff {x : G} :
    IsPrimePowerOrder x ↔ ∃ p : ℕ, IsPrimePowerElement p x := Iff.rfl

/-- The identity `1 : G` has prime-power order. -/
theorem isPrimePowerOrder_one : IsPrimePowerOrder (1 : G) :=
  ⟨2, isPrimePowerElement_one Nat.prime_two⟩

/-- Conjugation preserves elements of prime-power order. -/
theorem isPrimePowerOrder_conj {x : G} (hx : IsPrimePowerOrder x) (a : G) :
    IsPrimePowerOrder (a * x * a⁻¹) :=
  let ⟨p, hp⟩ := hx; ⟨p, isPrimePowerElement_conj hp a⟩

/-- Every power of an element of prime-power order has prime-power order. -/
theorem isPrimePowerOrder_pow {x : G} (hx : IsPrimePowerOrder x) (n : ℕ) :
    IsPrimePowerOrder (x ^ n) :=
  let ⟨p, hp⟩ := hx; ⟨p, isPrimePowerElement_pow hp n⟩

/-- Injective homomorphisms preserve and reflect elements of prime-power order. -/
theorem isPrimePowerOrder_map_injective {f : G →* H} (hf : Function.Injective f) {x : G} :
    IsPrimePowerOrder (f x) ↔ IsPrimePowerOrder x :=
  exists_congr fun _ ↦ isPrimePowerElement_map_injective hf

/-- Membership in a subgroup `U ≤ G` preserves the prime-power order predicate. -/
@[grind =]
theorem isPrimePowerOrder_subtype_iff {U : Subgroup G} {x : U} :
    IsPrimePowerOrder (x : G) ↔ IsPrimePowerOrder x :=
  isPrimePowerOrder_map_injective U.subtype_injective

/-- In a finite group `G`, every element of `G ⧸ N` of prime-power order lifts to an element
of `G` of prime-power order. -/
theorem exists_isPrimePowerOrder_mk'_eq [Finite G] {N : Subgroup G} [N.Normal] {x : G}
    (hx : IsPrimePowerOrder (QuotientGroup.mk' N x)) :
    ∃ y : G, IsPrimePowerOrder y ∧ QuotientGroup.mk' N y = QuotientGroup.mk' N x := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨y, hy, hyq⟩ := exists_isPrimePowerElement_mk'_eq hp
  exact ⟨y, ⟨p, hy⟩, hyq⟩

private lemma mem_closure_isPrimePowerOrder_of_order :
    ∀ n : ℕ, 0 < n → ∀ {x : G}, orderOf x = n →
      x ∈ Subgroup.closure {y : G | IsPrimePowerOrder y} := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos x hord
    by_cases hn1 : n = 1
    · rw [hn1] at hord
      rw [orderOf_eq_one_iff.mp hord]
      exact Subgroup.one_mem _
    · by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, hp_nat, _, hpk⟩ := hpp
        exact Subgroup.subset_closure ⟨p, Nat.prime_iff.mpr hp_nat, k, hord.trans hpk.symm⟩
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        let a := ordProj[p] n
        let b := ordCompl[p] n
        have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
        have ha_pos : 0 < a := Nat.ordProj_pos n p
        have hb_pos : 0 < b := Nat.ordCompl_pos p hn_pos.ne'
        have ha_gt1 : 1 < a := by
          have hp_dvd : p ∣ a := Nat.dvd_ordProj_of_dvd hn_pos.ne' hp (Nat.minFac_dvd n)
          exact hp.one_lt.trans_le (Nat.le_of_dvd ha_pos hp_dvd)
        have hb_ne1 : b ≠ 1 := by
          intro hb1
          apply hpp
          have ha_eq : a = n := by rw [← hab, hb1, mul_one]
          have hpk : p ^ (n.factorization p) = n := ha_eq
          exact ⟨p, n.factorization p, Nat.prime_iff.mp hp, Nat.pos_of_ne_zero (by
            intro h0; rw [h0, pow_zero] at hpk; exact hn1 hpk.symm), hpk⟩
        have hb_gt1 : 1 < b := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hb_pos.ne', hb_ne1⟩
        have ha_lt : a < n := by
          calc a = a * 1 := (mul_one a).symm
            _ < a * b := Nat.mul_lt_mul_of_pos_left hb_gt1 ha_pos
            _ = n := hab
        have hb_lt : b < n := by
          calc b = 1 * b := (one_mul b).symm
            _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
            _ = n := hab
        have hcop : a.Coprime b := by
          have hpb : p.Coprime b := Nat.coprime_ordCompl hp hn_pos.ne'
          exact hpb.pow_left (n.factorization p)
        obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (a : ℤ) * u + (b : ℤ) * v = 1 :=
          ⟨Nat.gcdA a b, Nat.gcdB a b, by
            have h1 : a.gcd b = 1 := Nat.Coprime.gcd_eq_one hcop
            simpa [h1] using (Nat.gcd_eq_gcd_ab a b).symm⟩
        have hx_eq : x = (x ^ ((b : ℤ) * v)) * (x ^ ((a : ℤ) * u)) := by
          calc x = x ^ (1 : ℤ) := (zpow_one x).symm
            _ = x ^ ((a : ℤ) * u + (b : ℤ) * v) := by rw [huv]
            _ = x ^ ((b : ℤ) * v + (a : ℤ) * u) := by rw [add_comm]
            _ = x ^ ((b : ℤ) * v) * x ^ ((a : ℤ) * u) := zpow_add x _ _
        have hord_xa : orderOf (x ^ a) = b := by
          have ha_dvd : a ∣ orderOf x := hord ▸ hab ▸ dvd_mul_right a b
          rw [orderOf_pow_of_dvd ha_pos.ne' ha_dvd, hord, ← hab, Nat.mul_div_right _ ha_pos]
        have hord_xb : orderOf (x ^ b) = a := by
          have hb_dvd : b ∣ orderOf x := hord ▸ hab ▸ dvd_mul_left b a
          rw [orderOf_pow_of_dvd hb_pos.ne' hb_dvd, hord, ← hab, Nat.mul_div_left _ hb_pos]
        have hmem_xa : x ^ a ∈ Subgroup.closure {y : G | IsPrimePowerOrder y} :=
          ih b hb_lt hb_pos hord_xa
        have hmem_xb : x ^ b ∈ Subgroup.closure {y : G | IsPrimePowerOrder y} :=
          ih a ha_lt ha_pos hord_xb
        have hz_xb : x ^ ((b : ℤ) * v) ∈ Subgroup.closure {y : G | IsPrimePowerOrder y} := by
          rw [zpow_mul, zpow_natCast]
          exact Subgroup.zpow_mem _ hmem_xb v
        have hz_xa : x ^ ((a : ℤ) * u) ∈ Subgroup.closure {y : G | IsPrimePowerOrder y} := by
          rw [zpow_mul, zpow_natCast]
          exact Subgroup.zpow_mem _ hmem_xa u
        rw [hx_eq]
        exact Subgroup.mul_mem _ hz_xb hz_xa

/-- Every finite group `G` is generated by its elements of prime-power order. -/
theorem closure_isPrimePowerOrder_eq_top [Finite G] :
    Subgroup.closure {x : G | IsPrimePowerOrder x} = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    mem_closure_isPrimePowerOrder_of_order (orderOf x) (orderOf_pos x) rfl

end PrimePowerElement

end Group

/-! ### 2. Prime-power sets and prime-power covering sets -/

namespace Subgroup

section PrimePowerCoveringSet
variable {A B : Type*} [Group A] [Group B]

/-- The set `𝒫(U)` of elements of `U ≤ A` of prime-power order. -/
def primePowerSet (U : Subgroup A) : Set A :=
  {x ∈ (U : Set A) | Group.IsPrimePowerOrder x}

/-- Definitional equality unfolding `Subgroup.primePowerSet`. -/
theorem primePowerSet_def (U : Subgroup A) :
    U.primePowerSet = {x ∈ (U : Set A) | Group.IsPrimePowerOrder x} := rfl

/-- Membership characterization for `Subgroup.primePowerSet`. -/
@[simp, grind =]
theorem mem_primePowerSet_iff {U : Subgroup A} {x : A} :
    x ∈ U.primePowerSet ↔ x ∈ U ∧ Group.IsPrimePowerOrder x := Iff.rfl

/-- The identity `1` belongs to `U.primePowerSet` for every subgroup `U`. -/
theorem one_mem_primePowerSet (U : Subgroup A) : (1 : A) ∈ U.primePowerSet :=
  ⟨U.one_mem, Group.isPrimePowerOrder_one⟩

/-- The *`A`-prime-power-covering set* `P_A(U)` of a subgroup `U ≤ A`: the union of all
`A`-conjugacy classes of elements of `U` of prime-power order. -/
def primePowerCoveringSet (U : Subgroup A) : Set A :=
  {z : A | ∃ x ∈ U.primePowerSet, ∃ a : A, z = a * x * a⁻¹}

/-- Definitional equality unfolding `Subgroup.primePowerCoveringSet`. -/
theorem primePowerCoveringSet_def (U : Subgroup A) :
    U.primePowerCoveringSet =
      {z : A | ∃ x ∈ U.primePowerSet, ∃ a : A, z = a * x * a⁻¹} := rfl

/-- Membership characterization for `Subgroup.primePowerCoveringSet`. -/
@[simp, grind =]
theorem mem_primePowerCoveringSet_iff {U : Subgroup A} {z : A} :
    z ∈ U.primePowerCoveringSet ↔
      ∃ x ∈ U, Group.IsPrimePowerOrder x ∧ ∃ a : A, z = a * x * a⁻¹ := by
  simp [primePowerCoveringSet_def, and_assoc]

/-- Every element of `U.primePowerSet` belongs to `U.primePowerCoveringSet`. -/
theorem primePowerSet_subset_primePowerCoveringSet (U : Subgroup A) :
    U.primePowerSet ⊆ U.primePowerCoveringSet := fun x hx ↦
  ⟨x, hx, 1, by simp⟩

/-- Monotonicity of `Subgroup.primePowerCoveringSet` with respect to subgroup inclusion. -/
theorem primePowerCoveringSet_mono {U V : Subgroup A} (hUV : U ≤ V) :
    U.primePowerCoveringSet ⊆ V.primePowerCoveringSet := by
  rintro z ⟨x, ⟨hxU, hxpp⟩, a, rfl⟩
  exact ⟨x, ⟨hUV hxU, hxpp⟩, a, rfl⟩

/-- For a normal subgroup `G ◁ A`, `P_A(G) = 𝒫(G)`. -/
@[simp]
theorem primePowerCoveringSet_eq_primePowerSet_of_normal (G : Subgroup A) [G.Normal] :
    G.primePowerCoveringSet = G.primePowerSet := by
  refine Set.Subset.antisymm ?_ (primePowerSet_subset_primePowerCoveringSet G)
  rintro z ⟨x, ⟨hxG, hxpp⟩, a, rfl⟩
  exact ⟨‹G.Normal›.conj_mem x hxG a, Group.isPrimePowerOrder_conj hxpp a⟩

/-- If `U ≤ G` and `G ◁ A`, then `P_A(U) ⊆ 𝒫(G)`. -/
theorem primePowerCoveringSet_subset_of_le_of_normal {U G : Subgroup A} [G.Normal] (hUG : U ≤ G) :
    U.primePowerCoveringSet ⊆ G.primePowerSet :=
  (primePowerCoveringSet_mono hUG).trans (primePowerCoveringSet_eq_primePowerSet_of_normal G).le

/-- Group isomorphisms transport `primePowerCoveringSet` via image. -/
theorem primePowerCoveringSet_map_mulEquiv (e : A ≃* B) (U : Subgroup A) :
    (U.map e.toMonoidHom).primePowerCoveringSet = e '' U.primePowerCoveringSet := by
  ext y
  simp only [mem_primePowerCoveringSet_iff, mem_map, MulEquiv.coe_toMonoidHom, Set.mem_image]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, hpp, b, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    have hpp_u : Group.IsPrimePowerOrder u :=
      (Group.isPrimePowerOrder_map_injective (f := e.toMonoidHom) e.injective).mp hpp
    exact ⟨a * u * a⁻¹, ⟨u, hu, hpp_u, a, rfl⟩, by simp [map_mul, map_inv]⟩
  · rintro ⟨z, ⟨u, hu, hpp, a, rfl⟩, rfl⟩
    refine ⟨e u, ⟨u, hu, rfl⟩,
      (Group.isPrimePowerOrder_map_injective (f := e.toMonoidHom) e.injective).mpr hpp, e a, ?_⟩
    simp [map_mul, map_inv]

/-- In a finite group `A`, if `G ◁ A` and `P_A(U) = P_A(G)`, then `U ≤ G`. -/
theorem le_of_primePowerCoveringSet_eq_of_normal [Finite A] {U G : Subgroup A} [G.Normal]
    (h : U.primePowerCoveringSet = G.primePowerCoveringSet) : U ≤ G := by
  have hcl : (⊤ : Subgroup U) = Subgroup.closure {u : U | Group.IsPrimePowerOrder u} :=
    Group.closure_isPrimePowerOrder_eq_top.symm
  intro u hu
  have hu_mem : (⟨u, hu⟩ : U) ∈ Subgroup.closure {v : U | Group.IsPrimePowerOrder v} := by
    rw [← hcl]; exact Subgroup.mem_top _
  have hsub : Subgroup.closure {v : U | Group.IsPrimePowerOrder v} ≤ G.subgroupOf U := by
    rw [Subgroup.closure_le]
    intro v hv
    have hv_pp : Group.IsPrimePowerOrder (v : A) := Group.isPrimePowerOrder_subtype_iff.mpr hv
    have hv_cov : (v : A) ∈ U.primePowerCoveringSet :=
      primePowerSet_subset_primePowerCoveringSet U ⟨v.property, hv_pp⟩
    rw [h, primePowerCoveringSet_eq_primePowerSet_of_normal] at hv_cov
    exact hv_cov.1
  exact hsub hu_mem

/-- Inheritance of prime-power covering by normal subgroups: if `N ◁ A`, `N ≤ G`, and
`P_A(U) = P_A(G)`, then `P_A(U ⊓ N) = P_A(N)`. -/
theorem primePowerCoveringSet_inf_eq_of_normal {U G N : Subgroup A} [N.Normal] (hNG : N ≤ G)
    (h : U.primePowerCoveringSet = G.primePowerCoveringSet) :
    (U ⊓ N).primePowerCoveringSet = N.primePowerCoveringSet := by
  refine Set.Subset.antisymm (primePowerCoveringSet_mono inf_le_right) fun x hx ↦ ?_
  rw [primePowerCoveringSet_eq_primePowerSet_of_normal] at hx
  rcases hx with ⟨hxN, hxpp⟩
  have hxG : x ∈ G.primePowerCoveringSet :=
    primePowerSet_subset_primePowerCoveringSet G ⟨hNG hxN, hxpp⟩
  rw [← h, mem_primePowerCoveringSet_iff] at hxG
  obtain ⟨y, hyU, hypp, a, hxy⟩ := hxG
  have hyN : y ∈ N := by
    have hconj : a⁻¹ * x * a ∈ N := by
      simpa [mul_assoc] using ‹N.Normal›.conj_mem x hxN a⁻¹
    have hy_eq : y = a⁻¹ * x * a := by
      rw [hxy]; group
    rw [hy_eq]; exact hconj
  exact ⟨y, ⟨⟨hyU, hyN⟩, hypp⟩, a, hxy⟩

end PrimePowerCoveringSet

end Subgroup

/-! ### 3. Prime-power automorphism and conjugacy class counts `m(G)` and `m₀(G)` -/

section ClassCounts

namespace MulAut

/-- Action of `MulAut G` on the subtype `{x : G // Group.IsPrimePowerElement p x}`. -/
instance instMulActionPrimePowerElement (G : Type*) [Group G] (p : ℕ) :
    MulAction (MulAut G) {x : G // Group.IsPrimePowerElement p x} where
  smul φ x := ⟨φ x.val, ⟨x.property.1, by
    simpa [orderOf_injective φ.toMonoidHom φ.injective x.val] using x.property.2⟩⟩
  one_smul x := Subtype.ext rfl
  mul_smul φ ψ x := Subtype.ext rfl

/-- Orbit quotient of `p`-elements of `G` under `MulAut G`. -/
abbrev primePowerOrbits (G : Type*) [Group G] (p : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (MulAut G) {x : G // Group.IsPrimePowerElement p x}

end MulAut

namespace ConjAct

/-- Action of `ConjAct G` on the subtype `{x : G // Group.IsPrimePowerElement p x}`. -/
instance instMulActionPrimePowerElement (G : Type*) [Group G] (p : ℕ) :
    MulAction (ConjAct G) {x : G // Group.IsPrimePowerElement p x} where
  smul g x := ⟨g • x.val, by
    simpa [ConjAct.smul_def] using Group.isPrimePowerElement_conj x.property (ConjAct.ofConjAct g)⟩
  one_smul x := Subtype.ext (one_smul _ _)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

/-- Orbit quotient of `p`-elements of `G` under `ConjAct G`. -/
abbrev primePowerOrbits (G : Type*) [Group G] (p : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) {x : G // Group.IsPrimePowerElement p x}

end ConjAct

namespace Group

/-- `maxPrimePowerAutClasses G` (`m(G)`): the maximum over primes `p` of the number of
`Aut(G)`-classes of `p`-elements in `G`. -/
noncomputable def maxPrimePowerAutClasses (G : Type*) [Group G] : ℕ :=
  sSup {Nat.card (MulAut.primePowerOrbits G p) | (p : ℕ) (_ : p.Prime)}

/-- Definitional equality unfolding `Group.maxPrimePowerAutClasses`. -/
theorem maxPrimePowerAutClasses_def (G : Type*) [Group G] :
    maxPrimePowerAutClasses G =
      sSup {Nat.card (MulAut.primePowerOrbits G p) | (p : ℕ) (_ : p.Prime)} := rfl

/-- `maxPrimePowerConjClasses G` (`m₀(G)`): the maximum over primes `p` of the number of
`G`-conjugacy classes of `p`-elements in `G`. -/
noncomputable def maxPrimePowerConjClasses (G : Type*) [Group G] : ℕ :=
  sSup {Nat.card (ConjAct.primePowerOrbits G p) | (p : ℕ) (_ : p.Prime)}

/-- Definitional equality unfolding `Group.maxPrimePowerConjClasses`. -/
theorem maxPrimePowerConjClasses_def (G : Type*) [Group G] :
    maxPrimePowerConjClasses G =
      sSup {Nat.card (ConjAct.primePowerOrbits G p) | (p : ℕ) (_ : p.Prime)} := rfl

private lemma bddAbove_primePowerOrbits_aut (G : Type*) [Group G] [Finite G] :
    BddAbove {Nat.card (MulAut.primePowerOrbits G p) | (p : ℕ) (_ : p.Prime)} := by
  refine ⟨Nat.card G, ?_⟩
  rintro n ⟨p, _, rfl⟩
  have hsurj : Function.Surjective
      (Quotient.mk (MulAction.orbitRel (MulAut G) {x : G // IsPrimePowerElement p x})) :=
    Quotient.mk_surjective
  exact (Nat.card_le_card_of_surjective _ hsurj).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private lemma bddAbove_primePowerOrbits_conj (G : Type*) [Group G] [Finite G] :
    BddAbove {Nat.card (ConjAct.primePowerOrbits G p) | (p : ℕ) (_ : p.Prime)} := by
  refine ⟨Nat.card G, ?_⟩
  rintro n ⟨p, _, rfl⟩
  have hsurj : Function.Surjective
      (Quotient.mk (MulAction.orbitRel (ConjAct G) {x : G // IsPrimePowerElement p x})) :=
    Quotient.mk_surjective
  exact (Nat.card_le_card_of_surjective _ hsurj).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- For any nontrivial finite group `G`, `2 ≤ m(G)`. -/
theorem two_le_maxPrimePowerAutClasses_of_nontrivial (G : Type*) [Group G] [Finite G]
    [Nontrivial G] : 2 ≤ maxPrimePowerAutClasses G := by
  have hcard_gt1 : 1 < Nat.card G := Finite.one_lt_card
  set p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hcard_gt1.ne'
  have hdvd : p ∣ Nat.card G := Nat.minFac_dvd (Nat.card G)
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hx_ne1 : x ≠ 1 := by
    intro hx1; rw [hx1, orderOf_one] at hx_ord; exact hp.ne_one hx_ord.symm
  let x1 : {y : G // IsPrimePowerElement p y} := ⟨1, isPrimePowerElement_one hp⟩
  let xx : {y : G // IsPrimePowerElement p y} := ⟨x, hp, 1, by simpa using hx_ord⟩
  let q := MulAction.orbitRel (MulAut G) {y : G // IsPrimePowerElement p y}
  have hne : Quotient.mk q x1 ≠ Quotient.mk q xx := by
    intro heq
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at heq
    obtain ⟨φ, hφ⟩ := heq
    have hval : φ x = 1 := congrArg Subtype.val hφ
    exact hx_ne1 (φ.injective (hval.trans (map_one φ).symm))
  have h2le : 2 ≤ Nat.card (MulAut.primePowerOrbits G p) :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨Quotient.mk q x1, Quotient.mk q xx, hne⟩
  exact h2le.trans (le_csSup (bddAbove_primePowerOrbits_aut G) ⟨p, hp, rfl⟩)

/-- For any finite nonabelian simple group `T`, `2 ≤ m(T)`. -/
theorem two_le_maxPrimePowerAutClasses_of_isNonabelianSimple (T : Type*) [Group T] [Finite T]
    [IsNonabelianSimple T] : 2 ≤ maxPrimePowerAutClasses T :=
  two_le_maxPrimePowerAutClasses_of_nontrivial T

/-- In any finite group `G`, `m(G) ≤ m₀(G)` since every `G`-conjugacy class is contained in an
`Aut(G)`-class. -/
theorem maxPrimePowerAutClasses_le_maxPrimePowerConjClasses (G : Type*) [Group G] [Finite G] :
    maxPrimePowerAutClasses G ≤ maxPrimePowerConjClasses G := by
  refine csSup_le ⟨Nat.card (MulAut.primePowerOrbits G 2), 2, Nat.prime_two, rfl⟩ ?_
  rintro n ⟨p, hp, rfl⟩
  let f : ConjAct.primePowerOrbits G p → MulAut.primePowerOrbits G p :=
    Quotient.map id fun a b hab ↦ by
      change MulAction.orbitRel (MulAut G) {x : G // IsPrimePowerElement p x} a b
      change MulAction.orbitRel (ConjAct G) {x : G // IsPrimePowerElement p x} a b at hab
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab ⊢
      obtain ⟨g, hg⟩ := hab
      refine ⟨MulAut.conj (ConjAct.ofConjAct g), Subtype.ext ?_⟩
      exact congrArg Subtype.val hg
  have hf_surj : Function.Surjective f := Quotient.map_surjective _ Function.surjective_id
  have hle : Nat.card (MulAut.primePowerOrbits G p) ≤ Nat.card (ConjAct.primePowerOrbits G p) :=
    Nat.card_le_card_of_surjective f hf_surj
  exact hle.trans (le_csSup (bddAbove_primePowerOrbits_conj G) ⟨p, hp, rfl⟩)

end Group

private def primePowerAutOrbitsEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    MulAut.primePowerOrbits G p ≃ MulAut.primePowerOrbits H p :=
  let eSub : {x : G // Group.IsPrimePowerElement p x} ≃
      {y : H // Group.IsPrimePowerElement p y} :=
    { toFun := fun x ↦ ⟨e x.val,
        (Group.isPrimePowerElement_map_injective (f := e.toMonoidHom) e.injective).mpr x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val,
        (Group.isPrimePowerElement_map_injective
          (f := e.symm.toMonoidHom) e.symm.injective).mpr y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  { toFun := Quotient.map eSub fun a b hab ↦ by
      change MulAction.orbitRel (MulAut H) {y : H // Group.IsPrimePowerElement p y}
        (eSub a) (eSub b)
      change MulAction.orbitRel (MulAut G) {x : G // Group.IsPrimePowerElement p x} a b at hab
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab ⊢
      obtain ⟨φ, hφ⟩ := hab
      refine ⟨MulAut.congr e φ, Subtype.ext ?_⟩
      have hval : φ b.val = a.val := congrArg Subtype.val hφ
      change (MulAut.congr e φ) (e b.val) = e a.val
      simp [MulAut.congr_apply, hval]
    invFun := Quotient.map eSub.symm fun a b hab ↦ by
      change MulAction.orbitRel (MulAut G) {x : G // Group.IsPrimePowerElement p x}
        (eSub.symm a) (eSub.symm b)
      change MulAction.orbitRel (MulAut H) {y : H // Group.IsPrimePowerElement p y} a b at hab
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab ⊢
      obtain ⟨ψ, hψ⟩ := hab
      refine ⟨MulAut.congr e.symm ψ, Subtype.ext ?_⟩
      have hval : ψ b.val = a.val := congrArg Subtype.val hψ
      change (MulAut.congr e.symm ψ) (e.symm b.val) = e.symm a.val
      simp [MulAut.congr_apply, hval]
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact congrArg (Quotient.mk _) (eSub.left_inv x)
    right_inv := fun q ↦ by
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      exact congrArg (Quotient.mk _) (eSub.right_inv y) }

private def primePowerConjOrbitsEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    ConjAct.primePowerOrbits G p ≃ ConjAct.primePowerOrbits H p :=
  let eSub : {x : G // Group.IsPrimePowerElement p x} ≃
      {y : H // Group.IsPrimePowerElement p y} :=
    { toFun := fun x ↦ ⟨e x.val,
        (Group.isPrimePowerElement_map_injective (f := e.toMonoidHom) e.injective).mpr x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val,
        (Group.isPrimePowerElement_map_injective
          (f := e.symm.toMonoidHom) e.symm.injective).mpr y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  { toFun := Quotient.map eSub fun a b hab ↦ by
      change MulAction.orbitRel (ConjAct H) {y : H // Group.IsPrimePowerElement p y}
        (eSub a) (eSub b)
      change MulAction.orbitRel (ConjAct G) {x : G // Group.IsPrimePowerElement p x} a b at hab
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab ⊢
      obtain ⟨g, hg⟩ := hab
      refine ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct g)), Subtype.ext ?_⟩
      have hval : ConjAct.ofConjAct g * b.val * (ConjAct.ofConjAct g)⁻¹ = a.val :=
        congrArg Subtype.val hg
      change ConjAct.toConjAct (e (ConjAct.ofConjAct g)) • (e b.val) = e a.val
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv, ← map_mul, ← map_mul,
        hval]
    invFun := Quotient.map eSub.symm fun a b hab ↦ by
      change MulAction.orbitRel (ConjAct G) {x : G // Group.IsPrimePowerElement p x}
        (eSub.symm a) (eSub.symm b)
      change MulAction.orbitRel (ConjAct H) {y : H // Group.IsPrimePowerElement p y} a b at hab
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab ⊢
      obtain ⟨g, hg⟩ := hab
      refine ⟨ConjAct.toConjAct (e.symm (ConjAct.ofConjAct g)), Subtype.ext ?_⟩
      have hval : ConjAct.ofConjAct g * b.val * (ConjAct.ofConjAct g)⁻¹ = a.val :=
        congrArg Subtype.val hg
      change ConjAct.toConjAct (e.symm (ConjAct.ofConjAct g)) • (e.symm b.val) = e.symm a.val
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv, ← map_mul, ← map_mul,
        hval]
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact congrArg (Quotient.mk _) (eSub.left_inv x)
    right_inv := fun q ↦ by
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      exact congrArg (Quotient.mk _) (eSub.right_inv y) }

/-- Group isomorphisms preserve `Group.maxPrimePowerAutClasses`. -/
theorem MulEquiv.maxPrimePowerAutClasses_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : Group.maxPrimePowerAutClasses G = Group.maxPrimePowerAutClasses H := by
  simp only [Group.maxPrimePowerAutClasses_def]
  congr 1; ext n
  exact exists_congr fun p ↦ exists_congr fun _ ↦ by
    rw [Nat.card_congr (primePowerAutOrbitsEquiv e p)]

/-- Group isomorphisms preserve `Group.maxPrimePowerConjClasses`. -/
theorem MulEquiv.maxPrimePowerConjClasses_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : Group.maxPrimePowerConjClasses G = Group.maxPrimePowerConjClasses H := by
  simp only [Group.maxPrimePowerConjClasses_def]
  congr 1; ext n
  exact exists_congr fun p ↦ exists_congr fun _ ↦ by
    rw [Nat.card_congr (primePowerConjOrbitsEquiv e p)]

end ClassCounts

/-! ### 4. External predicates, canonical open conjectures, and equivalence -/

namespace Subgroup

section AutCoveringSet
variable {G : Type*} [Group G]

/-- The *`A`-prime-power-covering set* `P_A(U)` for a subgroup `A ≤ Aut(G)` acting on `G`. -/
def autPrimePowerCoveringSet (U : Subgroup G) (A : Subgroup (MulAut G)) : Set G :=
  {z : G | ∃ x ∈ U.primePowerSet, ∃ φ ∈ A, z = φ x}

/-- Definitional equality unfolding `Subgroup.autPrimePowerCoveringSet`. -/
theorem autPrimePowerCoveringSet_def (U : Subgroup G) (A : Subgroup (MulAut G)) :
    U.autPrimePowerCoveringSet A =
      {z : G | ∃ x ∈ U.primePowerSet, ∃ φ ∈ A, z = φ x} := rfl

/-- Membership characterization for `Subgroup.autPrimePowerCoveringSet`. -/
@[simp, grind =]
theorem mem_autPrimePowerCoveringSet_iff {U : Subgroup G} {A : Subgroup (MulAut G)} {z : G} :
    z ∈ U.autPrimePowerCoveringSet A ↔
      ∃ x ∈ U, Group.IsPrimePowerOrder x ∧ ∃ φ ∈ A, z = φ x := by
  simp [autPrimePowerCoveringSet_def, and_assoc]

/-- For `A = Inn(G)`, `autPrimePowerCoveringSet` coincides with `primePowerCoveringSet`. -/
@[simp]
theorem autPrimePowerCoveringSet_innerAut_eq (U : Subgroup G) :
    U.autPrimePowerCoveringSet (MulAut.innerAut G) = U.primePowerCoveringSet := by
  ext z
  simp only [mem_autPrimePowerCoveringSet_iff, mem_primePowerCoveringSet_iff]
  constructor
  · rintro ⟨x, hxU, hxpp, φ, ⟨a, rfl⟩, rfl⟩
    exact ⟨x, hxU, hxpp, a, rfl⟩
  · rintro ⟨x, hxU, hxpp, a, rfl⟩
    exact ⟨x, hxU, hxpp, MulAut.conj a, ⟨a, rfl⟩, rfl⟩

end AutCoveringSet
end Subgroup

namespace Group

section ExternalPredicates
universe u

/-- **Guralnick–Saxl covering theorem predicate**: for every
finite nonabelian simple group `T : Type u` and every subgroup `A ≤ Aut(T)` containing `Inn(T)`,
no proper subgroup `U < T` has `P_A(U) = P_A(T)`. -/
def SatisfiesGuralnickSaxlCovering : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsNonabelianSimple T] (A : Subgroup (MulAut T)),
    MulAut.innerAut T ≤ A →
      ∀ U : Subgroup T, U.autPrimePowerCoveringSet A = {t : T | IsPrimePowerOrder t} → U = ⊤

/-- Definitional equality unfolding `Group.SatisfiesGuralnickSaxlCovering`. -/
theorem satisfiesGuralnickSaxlCovering_def :
    SatisfiesGuralnickSaxlCovering.{u} =
      (∀ (T : Type u) [Group T] [Finite T] [IsNonabelianSimple T] (A : Subgroup (MulAut T)),
        MulAut.innerAut T ≤ A →
          ∀ U : Subgroup T, U.autPrimePowerCoveringSet A = {t : T | IsPrimePowerOrder t} →
            U = ⊤) := rfl

/-- Logical characterization unfolding `Group.SatisfiesGuralnickSaxlCovering`. -/
@[simp, grind =]
theorem satisfiesGuralnickSaxlCovering_iff :
    SatisfiesGuralnickSaxlCovering.{u} ↔
      ∀ (T : Type u) [Group T] [Finite T] [IsNonabelianSimple T] (A : Subgroup (MulAut T)),
        MulAut.innerAut T ≤ A →
          ∀ U : Subgroup T, U.autPrimePowerCoveringSet A = {t : T | IsPrimePowerOrder t} →
            U = ⊤ := Iff.rfl

/-- Conditional ambient-group form of the Guralnick–Saxl theorem: if `T ◁ A` is a finite
nonabelian simple normal subgroup of `A` and `U ≤ T` satisfies `P_A(U) = P_A(T)`, then `U = T`. -/
theorem eq_top_of_autPrimePowerCoveringSet_eq_of_satisfiesGuralnickSaxlCovering
    (hGS : SatisfiesGuralnickSaxlCovering.{u}) {A : Type u} [Group A] {T : Subgroup A} [T.Normal]
    [Finite T] [IsNonabelianSimple T] {U : Subgroup A} (hUT : U ≤ T)
    (hcov : U.primePowerCoveringSet = T.primePowerCoveringSet) : U = T := by
  let θ : A →* MulAut T := MulAut.conjNormal
  let B : Subgroup (MulAut T) := θ.range
  have hInn : MulAut.innerAut T ≤ B := by
    rintro φ ⟨⟨t, ht⟩, rfl⟩
    refine ⟨t, ?_⟩
    ext ⟨s, hs⟩
    rfl
  let U' : Subgroup T := U.subgroupOf T
  have hcov' : U'.autPrimePowerCoveringSet B = {t : T | IsPrimePowerOrder t} := by
    ext t
    simp only [Subgroup.mem_autPrimePowerCoveringSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, -, hxpp, φ, -, rfl⟩
      exact ⟨hxpp.choose, (isPrimePowerElement_map_injective
        (f := φ.toMonoidHom) φ.injective).mpr hxpp.choose_spec⟩
    · intro htpp
      have ht_cov : (t : A) ∈ T.primePowerCoveringSet :=
        Subgroup.primePowerSet_subset_primePowerCoveringSet T
          ⟨t.property, isPrimePowerOrder_subtype_iff.mpr htpp⟩
      rw [← hcov, Subgroup.mem_primePowerCoveringSet_iff] at ht_cov
      obtain ⟨x, hxU, hxpp, a, hax⟩ := ht_cov
      have hxT : x ∈ T := hUT hxU
      refine ⟨⟨x, hxT⟩, hxU, isPrimePowerOrder_subtype_iff.mp hxpp,
        θ a, ⟨a, rfl⟩, Subtype.ext ?_⟩
      exact hax
  have hU'top : U' = ⊤ := hGS T B hInn U' hcov'
  refine le_antisymm hUT fun t ht ↦ ?_
  have ht_mem : (⟨t, ht⟩ : T) ∈ U' := hU'top ▸ Subgroup.mem_top _
  exact ht_mem

/-- **Giudici–Morgan–Praeger simple-group order bound predicate**: `h : ℕ → ℕ` is strictly
increasing and bounds `|T| ≤ h(m(T))` for every finite nonabelian simple group `T : Type u`. -/
def IsGMPOrderBound (h : ℕ → ℕ) : Prop :=
  StrictMono h ∧
    ∀ (T : Type u) [Group T] [Finite T] [IsNonabelianSimple T],
      Nat.card T ≤ h (maxPrimePowerAutClasses T)

/-- Definitional equality unfolding `Group.IsGMPOrderBound`. -/
theorem isGMPOrderBound_def (h : ℕ → ℕ) :
    IsGMPOrderBound.{u} h =
      (StrictMono h ∧
        ∀ (T : Type u) [Group T] [Finite T] [IsNonabelianSimple T],
          Nat.card T ≤ h (maxPrimePowerAutClasses T)) := rfl

/-- Logical characterization unfolding `Group.IsGMPOrderBound`. -/
@[simp, grind =]
theorem isGMPOrderBound_iff {h : ℕ → ℕ} :
    IsGMPOrderBound.{u} h ↔
      StrictMono h ∧
        ∀ (T : Type u) [Group T] [Finite T] [IsNonabelianSimple T],
          Nat.card T ≤ h (maxPrimePowerAutClasses T) := Iff.rfl

/-- **First Giudici–Morgan–Praeger prime-power covering conjecture**: there exists a strictly
increasing function `g : ℕ → ℕ` such that for any finite group `A` and subgroups `G, U ≤ A` with
`P_A(U) = P_A(G)`, one has `[A : U] < g([A : G])`. -/
def PrimePowerCoveringConjectureOne : Prop :=
  ∃ g : ℕ → ℕ, StrictMono g ∧
    ∀ (A : Type u) [Group A] [Finite A] (G U : Subgroup A),
      U.primePowerCoveringSet = G.primePowerCoveringSet → U.index < g G.index

/-- Definitional equality unfolding `Group.PrimePowerCoveringConjectureOne`. -/
theorem primePowerCoveringConjectureOne_def :
    PrimePowerCoveringConjectureOne.{u} =
      (∃ g : ℕ → ℕ, StrictMono g ∧
        ∀ (A : Type u) [Group A] [Finite A] (G U : Subgroup A),
          U.primePowerCoveringSet = G.primePowerCoveringSet → U.index < g G.index) := rfl

/-- Logical characterization unfolding `Group.PrimePowerCoveringConjectureOne`. -/
@[simp, grind =]
theorem primePowerCoveringConjectureOne_iff :
    PrimePowerCoveringConjectureOne.{u} ↔
      ∃ g : ℕ → ℕ, StrictMono g ∧
        ∀ (A : Type u) [Group A] [Finite A] (G U : Subgroup A),
          U.primePowerCoveringSet = G.primePowerCoveringSet → U.index < g G.index := Iff.rfl

/-- **Second Giudici–Morgan–Praeger prime-power covering conjecture**: there exists a strictly
increasing function `f : ℕ → ℕ` such that for any finite group `A`, normal subgroup `G ◁ A`, and
subgroup `U ≤ G` with `P_A(U) = P_A(G)`, one has `[G : U] < f([A : G])`. -/
def PrimePowerCoveringConjectureTwo : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ (A : Type u) [Group A] [Finite A] (G : Subgroup A) [G.Normal] (U : Subgroup A),
      U ≤ G → U.primePowerCoveringSet = G.primePowerCoveringSet →
        (U.subgroupOf G).index < f G.index

/-- Definitional equality unfolding `Group.PrimePowerCoveringConjectureTwo`. -/
theorem primePowerCoveringConjectureTwo_def :
    PrimePowerCoveringConjectureTwo.{u} =
      (∃ f : ℕ → ℕ, StrictMono f ∧
        ∀ (A : Type u) [Group A] [Finite A] (G : Subgroup A) [G.Normal] (U : Subgroup A),
          U ≤ G → U.primePowerCoveringSet = G.primePowerCoveringSet →
            (U.subgroupOf G).index < f G.index) := rfl

/-- Logical characterization unfolding `Group.PrimePowerCoveringConjectureTwo`. -/
@[simp, grind =]
theorem primePowerCoveringConjectureTwo_iff :
    PrimePowerCoveringConjectureTwo.{u} ↔
      ∃ f : ℕ → ℕ, StrictMono f ∧
        ∀ (A : Type u) [Group A] [Finite A] (G : Subgroup A) [G.Normal] (U : Subgroup A),
          U ≤ G → U.primePowerCoveringSet = G.primePowerCoveringSet →
            (U.subgroupOf G).index < f G.index := Iff.rfl

/-- Equivalence between `PrimePowerCoveringConjectureOne` and
`PrimePowerCoveringConjectureTwo`. -/
theorem primePowerCoveringConjectureOne_iff_two :
    PrimePowerCoveringConjectureOne.{u} ↔ PrimePowerCoveringConjectureTwo.{u} := by
  constructor
  · rintro ⟨g, hg_mono, hg_bound⟩
    refine ⟨g, hg_mono, fun A _ _ G _ U hUG hcov ↦ ?_⟩
    have hlt : U.index < g G.index := hg_bound A G U hcov
    have hrel_le : (U.subgroupOf G).index ≤ U.index := by
      have hmul : U.relIndex G * G.index = U.index := Subgroup.relIndex_mul_index hUG
      have hpos : 0 < G.index := G.index_pos
      calc (U.subgroupOf G).index = U.relIndex G := rfl
        _ = U.relIndex G * 1 := (mul_one _).symm
        _ ≤ U.relIndex G * G.index := Nat.mul_le_mul_left _ hpos
        _ = U.index := hmul
    exact lt_of_le_of_lt hrel_le hlt
  · rintro ⟨f, hf_mono, hf_bound⟩
    have hf1 : 2 ≤ f 1 := by
      have h1 : ((⊤ : Subgroup PUnit.{u + 1}).subgroupOf (⊤ : Subgroup PUnit.{u + 1})).index <
          f (⊤ : Subgroup PUnit.{u + 1}).index :=
        hf_bound PUnit.{u + 1} ⊤ ⊤ le_rfl rfl
      simp only [Subgroup.subgroupOf_self, Subgroup.index_top] at h1
      omega
    let g : ℕ → ℕ := fun n ↦ if n = 0 then 0 else Nat.factorial n * f (Nat.factorial n)
    have hg_mono : StrictMono g := by
      intro a b hab
      by_cases ha : a = 0
      · subst ha
        have hb0 : b ≠ 0 := by omega
        simp only [g, ↓reduceIte, hb0]
        have hf_pos : 0 < f (Nat.factorial b) :=
          lt_of_lt_of_le (by omega : 0 < 2)
            (hf1.trans (hf_mono.monotone (Nat.factorial_pos b)))
        exact Nat.mul_pos (Nat.factorial_pos b) hf_pos
      · have hb : b ≠ 0 := by omega
        simp only [g, ha, ↓reduceIte, hb]
        have hfac : Nat.factorial a < Nat.factorial b :=
          (Nat.factorial_lt (Nat.pos_of_ne_zero ha)).mpr hab
        have hffac : f (Nat.factorial a) < f (Nat.factorial b) := hf_mono hfac
        have hf_pos : 0 < f (Nat.factorial a) :=
          lt_of_lt_of_le (by omega : 0 < 2)
            (hf1.trans (hf_mono.monotone (Nat.factorial_pos a)))
        exact Nat.mul_lt_mul_of_lt_of_le' hfac hffac.le hf_pos
    refine ⟨g, hg_mono, fun A _ _ G U hcov ↦ ?_⟩
    set n : ℕ := G.index
    have hn_pos : 0 < n := G.index_pos
    have hn_ne : n ≠ 0 := hn_pos.ne'
    let N : Subgroup A := G.normalCore
    have hN_le : N.index ≤ Nat.factorial n := G.index_normalCore_le_factorial_index
    have hg_eq : g n = Nat.factorial n * f (Nat.factorial n) := by simp [g, hn_ne]
    rw [hg_eq]
    by_cases hNbot : N = ⊥
    · have hA_eq : Nat.card A = N.index := by
        rw [← Subgroup.index_bot, ← hNbot]
      have hU_le : U.index ≤ Nat.card A := by
        rw [← Subgroup.index_bot]
        exact Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_of_le bot_le)
      have h2_le_fn : 2 ≤ f (Nat.factorial n) :=
        hf1.trans (hf_mono.monotone (Nat.factorial_pos n))
      calc U.index ≤ Nat.factorial n := hU_le.trans (hA_eq ▸ hN_le)
        _ = Nat.factorial n * 1 := (mul_one _).symm
        _ < Nat.factorial n * f (Nat.factorial n) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos n)
    · have hcov_N : (U ⊓ N).primePowerCoveringSet = N.primePowerCoveringSet :=
        Subgroup.primePowerCoveringSet_inf_eq_of_normal G.normalCore_le hcov
      have hfN : ((U ⊓ N).subgroupOf N).index < f N.index :=
        hf_bound A N (U ⊓ N) inf_le_right hcov_N
      have hf_fac : f N.index ≤ f (Nat.factorial n) := hf_mono.monotone hN_le
      have hU_idx : U.index ≤ N.index * ((U ⊓ N).subgroupOf N).index := by
        have hmul1 : (U ⊓ N).relIndex U * U.index = (U ⊓ N).index :=
          Subgroup.relIndex_mul_index inf_le_left
        have hmul2 : (U ⊓ N).relIndex N * N.index = (U ⊓ N).index :=
          Subgroup.relIndex_mul_index inf_le_right
        have hpos_rel : 0 < (U ⊓ N).relIndex U :=
          ((U ⊓ N).subgroupOf U).index_pos
        calc U.index = 1 * U.index := (one_mul _).symm
          _ ≤ (U ⊓ N).relIndex U * U.index := Nat.mul_le_mul_right _ hpos_rel
          _ = (U ⊓ N).index := hmul1
          _ = (U ⊓ N).relIndex N * N.index := hmul2.symm
          _ = N.index * ((U ⊓ N).subgroupOf N).index := mul_comm _ _
      calc U.index ≤ N.index * ((U ⊓ N).subgroupOf N).index := hU_idx
        _ < N.index * f N.index := Nat.mul_lt_mul_of_pos_left hfN N.index_pos
        _ ≤ Nat.factorial n * f (Nat.factorial n) := Nat.mul_le_mul hN_le hf_fac

end ExternalPredicates

end Group

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

namespace Subgroup

/-- Positive covering witness on `alternatingGroup (Fin 4)`: for the Klein four-subgroup
`G = alternatingGroup.kleinFour (Fin 4)` and a subgroup `U < G` of order `2`,
`P_A(U) = P_A(G)` even though `U ≠ G`. -/
theorem primePowerCoveringSet_kleinFour_alternatingGroup_fin_four :
    Nontrivial (alternatingGroup (Fin 4)) ∧
      let σ : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      let U : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers σ
      let G : Subgroup (alternatingGroup (Fin 4)) := alternatingGroup.kleinFour (Fin 4)
      U < G ∧ U.primePowerCoveringSet = G.primePowerCoveringSet := by
  classical
  refine ⟨⟨1, ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, by decide⟩, ?_⟩
  dsimp only
  let σ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let τ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let ρ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let a : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let U : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers σ
  let G : Subgroup (alternatingGroup (Fin 4)) := alternatingGroup.kleinFour (Fin 4)
  have hσ_mem : σ ∈ G := by
    refine Subgroup.subset_closure ?_
    change (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3).cycleType = {2, 2}
    exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have hτ_mem : τ ∈ G := by
    refine Subgroup.subset_closure ?_
    change (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).cycleType = {2, 2}
    exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have hUG : U ≤ G := Subgroup.zpowers_le.mpr hσ_mem
  have hσ2 : σ * σ = 1 := Subtype.ext (by decide)
  have hσ_ne1 : σ ≠ 1 := by decide
  have hσ_ord : orderOf σ = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by simpa [sq] using hσ2) hσ_ne1
  have hτ_not_U : τ ∉ U := by
    intro hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hpow2 : σ ^ (2 : ℤ) = 1 := by rw [zpow_two, hσ2]
    have hval : σ ^ k = 1 ∨ σ ^ k = σ := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [← two_mul, zpow_mul, hpow2, one_zpow]
      · right; rw [zpow_add, zpow_mul, hpow2, one_zpow, one_mul, zpow_one]
    rcases hval with h1 | h2
    · exact absurd (hk.symm.trans h1) (by decide)
    · exact absurd (hk.symm.trans h2) (by decide)
  have hUG_lt : U < G := lt_of_le_of_ne hUG fun heq ↦ hτ_not_U (heq ▸ hτ_mem)
  have hG_norm : G.Normal := alternatingGroup.normal_kleinFour (by simp)
  have hcardG : Nat.card G = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hσ_conj_ρ : a * σ * a⁻¹ = ρ := Subtype.ext (by decide)
  have hσ_conj_τ : a⁻¹ * σ * a⁻¹⁻¹ = τ := Subtype.ext (by decide)
  have hG_elems : ∀ g ∈ G, g = 1 ∨ g = σ ∨ g = τ ∨ g = ρ := by
    have hsub : ({1, σ, τ, ρ} : Finset (alternatingGroup (Fin 4))).card = 4 := by decide
    have hρ_mem : ρ ∈ G := by
      have : σ * τ = ρ := Subtype.ext (by decide)
      rw [← this]; exact G.mul_mem hσ_mem hτ_mem
    have hset_le : ({1, σ, τ, ρ} : Finset (alternatingGroup (Fin 4))) ⊆
        (Finset.univ.filter (· ∈ G)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact G.one_mem
      · exact hσ_mem
      · exact hτ_mem
      · exact hρ_mem
    have hfilter_card : (Finset.univ.filter (· ∈ G)).card = 4 := by
      rw [Nat.card_eq_fintype_card] at hcardG
      simpa [Fintype.card_subtype] using hcardG
    have heq_finset : ({1, σ, τ, ρ} : Finset (alternatingGroup (Fin 4))) =
        Finset.univ.filter (· ∈ G) :=
      Finset.eq_of_subset_of_card_le hset_le (by rw [hsub, hfilter_card])
    intro g hg
    have hg_mem : g ∈ ({1, σ, τ, ρ} : Finset (alternatingGroup (Fin 4))) := by
      rw [heq_finset, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hg⟩
    simpa using hg_mem
  refine ⟨hUG_lt, Set.Subset.antisymm (primePowerCoveringSet_mono hUG) ?_⟩
  intro z hz
  rw [primePowerCoveringSet_eq_primePowerSet_of_normal] at hz
  rcases hz with ⟨hzG, -⟩
  rcases hG_elems z hzG with rfl | rfl | rfl | rfl
  · exact primePowerSet_subset_primePowerCoveringSet U (one_mem_primePowerSet U)
  · exact ⟨σ, ⟨Subgroup.mem_zpowers σ, ⟨2, Nat.prime_two, 1, by simpa using hσ_ord⟩⟩,
      1, by simp⟩
  · exact ⟨σ, ⟨Subgroup.mem_zpowers σ, ⟨2, Nat.prime_two, 1, by simpa using hσ_ord⟩⟩,
      a⁻¹, hσ_conj_τ.symm⟩
  · exact ⟨σ, ⟨Subgroup.mem_zpowers σ, ⟨2, Nat.prime_two, 1, by simpa using hσ_ord⟩⟩,
      a, hσ_conj_ρ.symm⟩

/-- Negative non-covering witness on `Multiplicative (ZMod 2)`: `P_A(⊥) ≠ P_A(⊤)`. -/
theorem not_primePowerCoveringSet_bot_eq_top_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      (⊥ : Subgroup (Multiplicative (ZMod 2))).primePowerCoveringSet ≠
        (⊤ : Subgroup (Multiplicative (ZMod 2))).primePowerCoveringSet := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, fun heq ↦ ?_⟩
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hx_ord : orderOf x = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hx_mem : x ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))).primePowerCoveringSet :=
    primePowerSet_subset_primePowerCoveringSet ⊤
      ⟨trivial, ⟨2, Nat.prime_two, 1, by simpa using hx_ord⟩⟩
  rw [← heq, mem_primePowerCoveringSet_iff] at hx_mem
  obtain ⟨y, hy, -, a, hxy⟩ := hx_mem
  rw [mem_bot] at hy
  rw [hy, mul_one, mul_inv_cancel] at hxy
  exact absurd hxy (by decide)

end Subgroup
