module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Subgroup.NormalizedJoin

import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.GroupTheory.Subgroup.CyclicExtension

/-!
# Relative Return Exponents, Normal-Form Bijections, and Cyclic Normalizing Extensions

Given `H : Subgroup G` and `x : G`, the relative return exponent `H.relOrder x` is the index in
`Subgroup.zpowers x` of `H ⊓ Subgroup.zpowers x`. Pulling back `H` along `zpowersHom G x` yields
`AddSubgroup.zmultiples (H.relOrder x : ℤ)` of index `H.relOrder x` in `ℤ`, governing power
divisibility, least positive return exponents, preimages, conjugacy invariance, and
`H.relOrder (x ^ k) = H.relOrder x / Nat.gcd (H.relOrder x) k` (`k ≠ 0`). When
`x ∈ Subgroup.normalizer (H : Set G)`, adjoining `x` multiplies `Nat.card H` by `H.relOrder x`
unconditionally in `ℕ`, gives normal-form bijections for `H ⊔ Subgroup.zpowers x`, characterizes
sharpness in `Subgroup.card_sup_zpowers_le`, classifies homomorphism extensions across
`H ⊔ Subgroup.zpowers x`, and yields order and exactness theorems for iterated cyclic towers.

## Main declarations

- `Subgroup.relOrder`, `Subgroup.comap_zpowersHom_toAddSubgroup'`,
  `Subgroup.zpow_mem_iff_relOrder_dvd`, `Subgroup.pow_mem_iff_relOrder_dvd`,
  `Subgroup.isLeast_pow_mem_relOrder`, `Subgroup.relOrder_eq_orderOf_quotientMk`: relative return
  exponent, `ℤ`-preimage `zmultiples`, divisibility, least positive power, and quotient order.
- `Subgroup.relOrder_comap`, `Subgroup.relOrder_map_mulEquiv`, `Subgroup.relOrder_conj_smul`,
  `Subgroup.relOrder_pow`: preimage, isomorphism, conjugacy, and unconditional power formulas.
- `Subgroup.relIndex_sup_zpowers`, `Subgroup.card_sup_zpowers_eq_mul_relOrder`,
  `Subgroup.supZPowersFinEquiv`, `Subgroup.supZPowersIntEquiv`,
  `Subgroup.card_sup_zpowers_eq_mul_iff_eq_relOrder`,
  `Subgroup.card_sup_zpowers_eq_mul_iff_forall_pow_notMem`: normal-form bijections, unconditional
  order formula, and sharpness criteria for `H ⊔ Subgroup.zpowers x`.
- `Subgroup.IsCompatibleZPowersStep`, `Subgroup.zpowersStepHom`, `Subgroup.liftSupZPowers`,
  `Subgroup.liftSupZPowersEquiv`, `Subgroup.exists_monoidHom_sup_zpowers_iff`: universal
  homomorphism extension across a cyclic normalizing step.
- `Subgroup.cyclicTower`, `Subgroup.card_cyclicTower`, `Subgroup.finite_cyclicTower`,
  `Subgroup.card_cyclicTower_le`, `Subgroup.card_cyclicTower_eq_iff`: iterated cyclic towers.
- `Subgroup.dihedralFour_cyclic_extension_witness`,
  `Subgroup.multiplicativeInt_relOrder_cyclic_extension_witness`,
  `Subgroup.isCompatibleZPowersStep_dihedralFour_witness`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

section RelOrder

variable {G G' : Type*} [Group G] [Group G']

/-- The relative return exponent (or relative order) of an element `x : G` modulo `H : Subgroup G`,
defined as the index of `H ⊓ zpowers x` inside `zpowers x`. -/
noncomputable def relOrder (H : Subgroup G) (x : G) : ℕ :=
  ((H ⊓ zpowers x).subgroupOf (zpowers x)).index

/-- Definitional unfolding of `Subgroup.relOrder` as the subgroup index in `zpowers x`. -/
theorem relOrder_def (H : Subgroup G) (x : G) :
    H.relOrder x = ((H ⊓ zpowers x).subgroupOf (zpowers x)).index := rfl

/-- `H.relOrder x` equals the relative index `H.relIndex (zpowers x)`. -/
theorem relOrder_eq_relIndex_zpowers (H : Subgroup G) (x : G) :
    H.relOrder x = H.relIndex (zpowers x) := by rw [relOrder, ← relIndex, inf_relIndex_right]

/-- An integer power `x ^ z` belongs to `H` if and only if `(H.relOrder x : ℤ)` divides `z`. -/
theorem zpow_mem_iff_relOrder_dvd (H : Subgroup G) (x : G) (z : ℤ) :
    x ^ z ∈ H ↔ (H.relOrder x : ℤ) ∣ z := by
  have h := zpow_mem_iff_index_dvd ((H ⊓ zpowers x).subgroupOf (zpowers x))
    (zpowers_mk_self_eq_top x) z
  rw [mem_subgroupOf, mem_inf, Subgroup.coe_zpow] at h
  simpa only [relOrder, zpow_mem_zpowers, and_true] using h

/-- Pulling back `H` along `zpowersHom G x` and transporting to `AddSubgroup ℤ` yields
`AddSubgroup.zmultiples (H.relOrder x : ℤ)`. -/
theorem comap_zpowersHom_toAddSubgroup' (H : Subgroup G) (x : G) :
    (H.comap (zpowersHom G x)).toAddSubgroup' = AddSubgroup.zmultiples (H.relOrder x : ℤ) := by
  ext z
  rw [mem_toAddSubgroup', mem_comap, zpowersHom_apply, toAdd_ofAdd, Int.mem_zmultiples_iff,
    zpow_mem_iff_relOrder_dvd]

/-- The additive subgroup of exponents `z : ℤ` with `x ^ z ∈ H` has index `H.relOrder x`. -/
theorem index_comap_zpowersHom_toAddSubgroup' (H : Subgroup G) (x : G) :
    ((H.comap (zpowersHom G x)).toAddSubgroup').index = H.relOrder x := by
  rw [comap_zpowersHom_toAddSubgroup', Int.index_zmultiples, Int.natAbs_natCast]

/-- Pulling back `H` along `zpowersHom G x : Multiplicative ℤ →* G` gives a subgroup of index
`H.relOrder x`. -/
theorem index_comap_zpowersHom (H : Subgroup G) (x : G) :
    (H.comap (zpowersHom G x)).index = H.relOrder x := by
  rw [index_comap, range_zpowersHom, relOrder_eq_relIndex_zpowers]

/-- A natural power `x ^ n` belongs to `H` if and only if `H.relOrder x` divides `n`. -/
theorem pow_mem_iff_relOrder_dvd (H : Subgroup G) (x : G) (n : ℕ) :
    x ^ n ∈ H ↔ H.relOrder x ∣ n := by
  rw [← zpow_natCast, zpow_mem_iff_relOrder_dvd, Int.natCast_dvd_natCast]

/-- Raising `x` to `H.relOrder x` always lands in `H`. -/
@[simp, grind ←]
theorem pow_relOrder_mem (H : Subgroup G) (x : G) : x ^ H.relOrder x ∈ H :=
  (H.pow_mem_iff_relOrder_dvd x (H.relOrder x)).mpr dvd_rfl

/-- Modulo `⊥`, the relative return exponent equals `orderOf x`. -/
@[simp, grind =]
theorem relOrder_bot (x : G) : (⊥ : Subgroup G).relOrder x = orderOf x := by
  rw [relOrder_eq_relIndex_zpowers, relIndex_bot_left, Nat.card_zpowers]

/-- Modulo `⊤`, the relative return exponent is `1`. -/
@[simp, grind =]
theorem relOrder_top (x : G) : (⊤ : Subgroup G).relOrder x = 1 := by
  rw [relOrder_eq_relIndex_zpowers, relIndex_top_left]

/-- The identity element `1` has relative return exponent `1` modulo any subgroup `H`. -/
@[simp, grind =]
theorem relOrder_one (H : Subgroup G) : H.relOrder 1 = 1 := by
  rw [relOrder_eq_relIndex_zpowers, zpowers_one_eq_bot, relIndex_bot_right]

/-- Inversion preserves the relative return exponent modulo `H`. -/
@[simp, grind =]
theorem relOrder_inv (H : Subgroup G) (x : G) : H.relOrder x⁻¹ = H.relOrder x := by
  rw [relOrder_eq_relIndex_zpowers, zpowers_inv, ← relOrder_eq_relIndex_zpowers]

/-- The relative return exponent `H.relOrder x` equals `1` if and only if `x ∈ H`. -/
@[simp, grind =]
theorem relOrder_eq_one_iff {H : Subgroup G} {x : G} : H.relOrder x = 1 ↔ x ∈ H := by
  rw [← Nat.dvd_one, ← pow_mem_iff_relOrder_dvd, pow_one]

/-- Every element `x ∈ H` has relative return exponent `1` modulo `H`. -/
theorem relOrder_of_mem {H : Subgroup G} {x : G} (hx : x ∈ H) : H.relOrder x = 1 :=
  relOrder_eq_one_iff.mpr hx

/-- `0 < H.relOrder x` holds if and only if some positive natural power of `x` belongs to `H`. -/
theorem relOrder_pos_iff {H : Subgroup G} {x : G} : 0 < H.relOrder x ↔ ∃ m > 0, x ^ m ∈ H :=
  ⟨fun h ↦ ⟨H.relOrder x, h, H.pow_relOrder_mem x⟩,
    fun ⟨m, hm, hmem⟩ ↦ Nat.pos_of_dvd_of_pos ((H.pow_mem_iff_relOrder_dvd x m).mp hmem) hm⟩

/-- When `0 < H.relOrder x`, `H.relOrder x` is the least positive `m : ℕ` with `x ^ m ∈ H`. -/
theorem isLeast_pow_mem_relOrder {H : Subgroup G} {x : G} (h : 0 < H.relOrder x) :
    IsLeast {m : ℕ | 0 < m ∧ x ^ m ∈ H} (H.relOrder x) :=
  ⟨⟨h, H.pow_relOrder_mem x⟩,
    fun m hm ↦ Nat.le_of_dvd hm.1 ((H.pow_mem_iff_relOrder_dvd x m).mp hm.2)⟩

/-- Any positive exponent `m` with `x ^ m ∈ H` satisfies `H.relOrder x ≤ m`. -/
theorem relOrder_le_of_pow_mem {H : Subgroup G} {x : G} {m : ℕ} (hm : 0 < m) (hmem : x ^ m ∈ H) :
    H.relOrder x ≤ m :=
  Nat.le_of_dvd hm ((H.pow_mem_iff_relOrder_dvd x m).mp hmem)

/-- No positive exponent strictly less than `H.relOrder x` sends `x` into `H`. -/
theorem not_pow_mem_of_lt_relOrder {H : Subgroup G} {x : G} {m : ℕ} (hm : 0 < m)
    (hlt : m < H.relOrder x) : x ^ m ∉ H :=
  fun hmem ↦ not_le_of_gt hlt (H.relOrder_le_of_pow_mem hm hmem)

/-- `H.relOrder x = 0` holds if and only if `x ^ m ∉ H` for every `m > 0`. -/
theorem relOrder_eq_zero_iff {H : Subgroup G} {x : G} : H.relOrder x = 0 ↔ ∀ m > 0, x ^ m ∉ H := by
  rw [← not_iff_not]; push Not; simpa only [Nat.pos_iff_ne_zero] using H.relOrder_pos_iff

/-- When `H.relOrder x = 0`, the subgroup `H` meets `zpowers x` trivially. -/
theorem inf_zpowers_eq_bot_of_relOrder_eq_zero {H : Subgroup G} {x : G} (h : H.relOrder x = 0) :
    H ⊓ zpowers x = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rcases mem_inf.mp hg with ⟨hgH, z, rfl⟩
  change x ^ z ∈ H at hgH
  rw [zpow_mem_iff_relOrder_dvd, h, Int.natCast_zero, zero_dvd_iff] at hgH; simp [hgH]

/-- When `H.relOrder x = 0`, the element `x` has infinite order (`orderOf x = 0`). -/
theorem orderOf_eq_zero_of_relOrder_eq_zero {H : Subgroup G} {x : G} (h : H.relOrder x = 0) :
    orderOf x = 0 :=
  orderOf_eq_zero_iff'.mpr fun n hn hpow ↦
    relOrder_eq_zero_iff.mp h n hn (hpow.symm ▸ H.one_mem)

/-- Unconditionally in `ℕ`, `H.relOrder x` divides `orderOf x`. -/
theorem relOrder_dvd_orderOf (H : Subgroup G) (x : G) : H.relOrder x ∣ orderOf x :=
  (H.pow_mem_iff_relOrder_dvd x (orderOf x)).mp (pow_orderOf_eq_one x ▸ H.one_mem)

/-- When `H` is normal in `G`, `H.relOrder x` equals `orderOf (x : G ⧸ H)` in `G ⧸ H`. -/
theorem relOrder_eq_orderOf_quotientMk (H : Subgroup G) [H.Normal] (x : G) :
    H.relOrder x = orderOf (x : G ⧸ H) := by
  refine Nat.dvd_antisymm ?_ ((QuotientGroup.orderOf_mk_dvd_iff_pow_mem H x _).mpr
    (H.pow_relOrder_mem x))
  rw [← pow_mem_iff_relOrder_dvd, ← QuotientGroup.orderOf_mk_dvd_iff_pow_mem]

/-- Enlarging `H ≤ K` divides the relative return exponent: `K.relOrder x ∣ H.relOrder x`. -/
theorem relOrder_dvd_of_le {H K : Subgroup G} (hHK : H ≤ K) (x : G) : K.relOrder x ∣ H.relOrder x :=
  (K.pow_mem_iff_relOrder_dvd x (H.relOrder x)).mp (hHK (H.pow_relOrder_mem x))

/-- Pulling back `H'` along `φ : G →* G'` evaluates `relOrder` on `φ x`. -/
@[simp, grind =]
theorem relOrder_comap (φ : G →* G') (H' : Subgroup G') (x : G) :
    (H'.comap φ).relOrder x = H'.relOrder (φ x) := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← pow_mem_iff_relOrder_dvd, mem_comap, map_pow]; exact H'.pow_relOrder_mem (φ x)
  · have h := (H'.comap φ).pow_relOrder_mem x
    rwa [mem_comap, map_pow, pow_mem_iff_relOrder_dvd] at h

/-- Transporting `H` and `x` across `e : G ≃* G'` preserves `relOrder`. -/
@[simp, grind =]
theorem relOrder_map_mulEquiv (e : G ≃* G') (H : Subgroup G) (x : G) :
    (H.map (e : G →* G')).relOrder (e x) = H.relOrder x := by
  have h := relOrder_comap (e : G →* G') (H.map (e : G →* G')) x
  rwa [comap_map_eq_self_of_injective e.injective, eq_comm] at h

/-- Simultaneous conjugation of `H` and `x` by `g : G` preserves `relOrder`. -/
@[simp, grind =]
theorem relOrder_conj_smul (H : Subgroup G) (g x : G) :
    (MulAut.conj g • H).relOrder (g * x * g⁻¹) = H.relOrder x :=
  relOrder_map_mulEquiv (MulAut.conj g) H x

/-- Conjugating `x` by `g ∈ normalizer (H : Set G)` preserves `H.relOrder x`. -/
theorem relOrder_conj_of_mem_normalizer {H : Subgroup G} {g : G} (hg : g ∈ normalizer (H : Set G))
    (x : G) : H.relOrder (g * x * g⁻¹) = H.relOrder x := by
  have hmap : MulAut.conj g • H = H := mem_normalizer_iff_map_conj_eq.mp hg
  rw [← relOrder_conj_smul H g x, hmap]

/-- Unconditional power formula: for `k ≠ 0`,
`H.relOrder (x ^ k) = H.relOrder x / Nat.gcd (H.relOrder x) k`. -/
theorem relOrder_pow (H : Subgroup G) (x : G) {k : ℕ} (hk : k ≠ 0) :
    H.relOrder (x ^ k) = H.relOrder x / Nat.gcd (H.relOrder x) k := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← pow_mem_iff_relOrder_dvd, ← pow_mul, pow_mem_iff_relOrder_dvd,
      ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm k,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    exact dvd_mul_right _ _
  · have hmem := H.pow_relOrder_mem (x ^ k)
    rw [← pow_mul, pow_mem_iff_relOrder_dvd] at hmem
    have hpos : 0 < (H.relOrder x).gcd k := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hk)
    refine (Nat.coprime_div_gcd_div_gcd hpos).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hpos ?_)
    rwa [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

end RelOrder

section CyclicNormalForm

variable {G : Type*} [Group G] {H : Subgroup G} {x : G}

/-- When `x` normalizes `H`, `H.relIndex (H ⊔ zpowers x) = H.relOrder x`. -/
theorem relIndex_sup_zpowers (hx : x ∈ normalizer (H : Set G)) :
    H.relIndex (H ⊔ zpowers x) = H.relOrder x := by
  have hle : zpowers x ≤ H ⊔ zpowers x := le_sup_right
  have hnorm : zpowers x ≤ normalizer (H : Set G) := zpowers_le.mpr hx
  have key (a b : zpowers x) : QuotientGroup.leftRel (H.subgroupOf (zpowers x)) a b ↔
      QuotientGroup.leftRel (H.subgroupOf (H ⊔ zpowers x))
        (inclusion hle a) (inclusion hle b) := by
    simp [QuotientGroup.leftRel_apply, mem_subgroupOf]
  rw [relOrder_eq_relIndex_zpowers, relIndex, relIndex, index, index]
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.map' (inclusion hle) fun a b ↦ (key a b).1)
    ⟨Quotient.ind fun a ↦ Quotient.ind fun b h ↦
      Quotient.sound' ((key a b).2 (Quotient.exact' h)),
      ?_⟩)).symm
  rintro ⟨g, hg⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := (mem_sup_of_right_le_normalizer_left hnorm).mp hg
  refine ⟨Quotient.mk'' ⟨k, hk⟩, Quotient.sound' ?_⟩
  rw [QuotientGroup.leftRel_apply, mem_subgroupOf]
  simpa [mul_assoc] using (mem_normalizer_iff''.mp (hnorm hk) h).mp hh

/-- When `x` normalizes `H`, `(H.subgroupOf (H ⊔ zpowers x)).index = H.relOrder x`. -/
theorem index_subgroupOf_sup_zpowers (hx : x ∈ normalizer (H : Set G)) :
    (H.subgroupOf (H ⊔ zpowers x)).index = H.relOrder x :=
  relIndex_sup_zpowers hx

/-- Unconditional order formula: when `x` normalizes `H`,
`Nat.card ↥(H ⊔ zpowers x) = Nat.card H * H.relOrder x`. -/
theorem card_sup_zpowers_eq_mul_relOrder (hx : x ∈ normalizer (H : Set G)) :
    Nat.card ↥(H ⊔ zpowers x) = Nat.card H * H.relOrder x := by
  have hcard : Nat.card ↥(H.subgroupOf (H ⊔ zpowers x)) = Nat.card H :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ zpowers x)).toEquiv
  rw [← (H.subgroupOf (H ⊔ zpowers x)).card_mul_index, hcard, index_subgroupOf_sup_zpowers hx]

/-- When `x` normalizes `H` and `0 < H.relOrder x`, every `g ∈ H ⊔ zpowers x` has a unique
representation `g = h * x ^ k` with `h : H` and `k : Fin (H.relOrder x)`. -/
theorem existsUnique_mul_pow_eq_of_mem_sup_zpowers
    (hx : x ∈ normalizer (H : Set G)) (hm : 0 < H.relOrder x) {g : G}
    (hg : g ∈ H ⊔ zpowers x) :
    ∃! p : H × Fin (H.relOrder x), (p.1 : G) * x ^ (p.2 : ℕ) = g := by
  obtain ⟨h, k, hhk⟩ :=
    (H.mem_sup_zpowers_iff_exists_mul_pow hm hx (H.pow_relOrder_mem x)).mp hg
  refine ⟨(h, k), hhk, ?_⟩
  rintro ⟨h', k'⟩ (hhk' : (h' : G) * x ^ (k' : ℕ) = g)
  have heq : (h' : G) * x ^ (k' : ℕ) = (h : G) * x ^ (k : ℕ) := hhk'.trans hhk.symm
  have hz : x ^ ((k' : ℤ) - (k : ℤ)) = (h' : G)⁻¹ * (h : G) := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, eq_inv_mul_iff_mul_eq, ← mul_assoc, heq,
      mul_inv_cancel_right]
  have hmem : x ^ ((k' : ℤ) - (k : ℤ)) ∈ H := by
    rw [hz]; exact H.mul_mem (H.inv_mem h'.property) h.property
  rw [zpow_mem_iff_relOrder_dvd] at hmem
  have hmod : (k' : ℕ) % H.relOrder x = (k : ℕ) % H.relOrder x :=
    Int.natCast_inj.mp (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hmem))
  rw [Nat.mod_eq_of_lt k'.isLt, Nat.mod_eq_of_lt k.isLt] at hmod
  obtain rfl : k' = k := Fin.ext hmod
  exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl

/-- Normal-form bijection `H × Fin (H.relOrder x) ≃ ↥(H ⊔ zpowers x)` sending `(h, k)` to
`h * x ^ (k : ℕ)` when `x` normalizes `H` and `0 < H.relOrder x`. -/
noncomputable def supZPowersFinEquiv (hx : x ∈ normalizer (H : Set G)) (hm : 0 < H.relOrder x) :
    H × Fin (H.relOrder x) ≃ ↥(H ⊔ zpowers x) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.1 : G) * x ^ (p.2 : ℕ),
      mul_mem_sup p.1.property (npow_mem_zpowers x (p.2 : ℕ))⟩)
    ⟨fun _ p₂ hp ↦ (existsUnique_mul_pow_eq_of_mem_sup_zpowers hx hm
        (mul_mem_sup p₂.1.property (npow_mem_zpowers x (p₂.2 : ℕ)))).unique
        (congrArg Subtype.val hp) rfl,
     fun g ↦ let ⟨p, hp, _⟩ := existsUnique_mul_pow_eq_of_mem_sup_zpowers hx hm g.property
      ⟨p, Subtype.ext hp⟩⟩

/-- Definitional evaluation of `Subgroup.supZPowersFinEquiv` on `(h, k)`. -/
theorem supZPowersFinEquiv_def
    (hx : x ∈ normalizer (H : Set G)) (hm : 0 < H.relOrder x) (p : H × Fin (H.relOrder x)) :
    supZPowersFinEquiv hx hm p =
      ⟨(p.1 : G) * x ^ (p.2 : ℕ),
        mul_mem_sup p.1.property (npow_mem_zpowers x (p.2 : ℕ))⟩ := rfl

/-- Coercing `Subgroup.supZPowersFinEquiv` to `G` evaluates `(h, k)` to `h * x ^ (k : ℕ)`. -/
@[simp, grind =]
theorem coe_supZPowersFinEquiv_apply
    (hx : x ∈ normalizer (H : Set G)) (hm : 0 < H.relOrder x) (p : H × Fin (H.relOrder x)) :
    ((supZPowersFinEquiv hx hm p : ↥(H ⊔ zpowers x)) : G) = (p.1 : G) * x ^ (p.2 : ℕ) := rfl

/-- When `x` normalizes `H` and `H.relOrder x = 0`, every `g ∈ H ⊔ zpowers x` has a unique
representation `g = h * x ^ z` with `h : H` and `z : ℤ`. -/
theorem existsUnique_mul_zpow_eq_of_mem_sup_zpowers
    (hx : x ∈ normalizer (H : Set G)) (hm : H.relOrder x = 0) {g : G}
    (hg : g ∈ H ⊔ zpowers x) :
    ∃! p : H × ℤ, (p.1 : G) * x ^ p.2 = g := by
  obtain ⟨h, hh, _, ⟨z, rfl⟩, rfl⟩ :=
    (mem_sup_of_right_le_normalizer_left (zpowers_le.mpr hx)).mp hg
  refine ⟨(⟨h, hh⟩, z), rfl, ?_⟩
  rintro ⟨h', z'⟩ (hhz' : (h' : G) * x ^ z' = h * x ^ z)
  have hz : x ^ (z' - z) = (h' : G)⁻¹ * h := by
    rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hhz', mul_inv_cancel_right]
  have hmem : x ^ (z' - z) ∈ H := hz ▸ H.mul_mem (H.inv_mem h'.property) hh
  rw [zpow_mem_iff_relOrder_dvd, hm, Int.natCast_zero, zero_dvd_iff, sub_eq_zero] at hmem
  subst hmem; exact Prod.ext (Subtype.ext (mul_right_cancel hhz')) rfl

/-- Normal-form bijection `H × ℤ ≃ ↥(H ⊔ zpowers x)` sending `(h, z)` to `h * x ^ z` when
`x` normalizes `H` and `H.relOrder x = 0`. -/
noncomputable def supZPowersIntEquiv (hx : x ∈ normalizer (H : Set G)) (hm : H.relOrder x = 0) :
    H × ℤ ≃ ↥(H ⊔ zpowers x) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.1 : G) * x ^ p.2, mul_mem_sup p.1.property (zpow_mem_zpowers x p.2)⟩)
    ⟨fun _ p₂ hp ↦ (existsUnique_mul_zpow_eq_of_mem_sup_zpowers hx hm
        (mul_mem_sup p₂.1.property (zpow_mem_zpowers x p₂.2))).unique
        (congrArg Subtype.val hp) rfl,
     fun g ↦ let ⟨p, hp, _⟩ := existsUnique_mul_zpow_eq_of_mem_sup_zpowers hx hm g.property
      ⟨p, Subtype.ext hp⟩⟩

/-- Definitional evaluation of `Subgroup.supZPowersIntEquiv` on `(h, z)`. -/
theorem supZPowersIntEquiv_def
    (hx : x ∈ normalizer (H : Set G)) (hm : H.relOrder x = 0) (p : H × ℤ) :
    supZPowersIntEquiv hx hm p =
      ⟨(p.1 : G) * x ^ p.2, mul_mem_sup p.1.property (zpow_mem_zpowers x p.2)⟩ := rfl

/-- Coercing `Subgroup.supZPowersIntEquiv` to `G` evaluates `(h, z)` to `h * x ^ z`. -/
@[simp, grind =]
theorem coe_supZPowersIntEquiv_apply
    (hx : x ∈ normalizer (H : Set G)) (hm : H.relOrder x = 0) (p : H × ℤ) :
    ((supZPowersIntEquiv hx hm p : ↥(H ⊔ zpowers x)) : G) = (p.1 : G) * x ^ p.2 := rfl

/-- Sharpness companion to `Subgroup.card_sup_zpowers_le`: for finite `H`, `0 < m`,
`x ∈ normalizer (H : Set G)`, and `x ^ m ∈ H`, equality
`Nat.card ↥(H ⊔ zpowers x) = Nat.card H * m` holds if and only if `m = H.relOrder x`. -/
theorem card_sup_zpowers_eq_mul_iff_eq_relOrder (H : Subgroup G) [Finite H] {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ normalizer (H : Set G)) (hpow : x ^ m ∈ H) :
    Nat.card ↥(H ⊔ zpowers x) = Nat.card H * m ↔ m = H.relOrder x := by
  have hle : H.relOrder x ≤ m := H.relOrder_le_of_pow_mem hm hpow
  rw [card_sup_zpowers_eq_mul_relOrder hx]
  exact ⟨fun h ↦ le_antisymm (Nat.le_of_mul_le_mul_left (le_of_eq h.symm) Nat.card_pos) hle,
    fun h ↦ h ▸ rfl⟩

/-- Minimality form of `Subgroup.card_sup_zpowers_eq_mul_iff_eq_relOrder`: for finite `H`, `0 < m`,
`x ∈ normalizer (H : Set G)`, and `x ^ m ∈ H`, equality
`Nat.card ↥(H ⊔ zpowers x) = Nat.card H * m` holds iff `x ^ k ∉ H` for every `0 < k < m`. -/
theorem card_sup_zpowers_eq_mul_iff_forall_pow_notMem (H : Subgroup G) [Finite H] {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ normalizer (H : Set G)) (hpow : x ^ m ∈ H) :
    Nat.card ↥(H ⊔ zpowers x) = Nat.card H * m ↔ ∀ k, 0 < k → k < m → x ^ k ∉ H := by
  rw [card_sup_zpowers_eq_mul_iff_eq_relOrder H hm hx hpow]
  refine ⟨fun h k hk0 hklt ↦ ?_, fun h ↦ ?_⟩
  · subst h; exact H.not_pow_mem_of_lt_relOrder hk0 hklt
  · by_contra hne
    exact h (H.relOrder x) (H.relOrder_pos_iff.mpr ⟨m, hm, hpow⟩)
      (lt_of_le_of_ne (H.relOrder_le_of_pow_mem hm hpow) (Ne.symm hne)) (H.pow_relOrder_mem x)

end CyclicNormalForm

section LiftSupZPowers

variable {G D : Type*} [Group G] [Group D] {H : Subgroup G} {x : G}

/-- Compatibility of `f : H →* D` and `d : D` for extending `f` across `H ⊔ zpowers x` when
`x` normalizes `H`: conjugation on `H` by `x` maps under `f` to conjugation by `d`, and `f` sends
`x ^ H.relOrder x` to `d ^ H.relOrder x`. -/
def IsCompatibleZPowersStep (H : Subgroup G) {x : G} (hx : x ∈ normalizer (H : Set G))
    (f : H →* D) (d : D) : Prop :=
  (∀ h : H, f ⟨x * h * x⁻¹, (mem_normalizer_iff.mp hx h.val).mp h.property⟩ = d * f h * d⁻¹) ∧
    f ⟨x ^ H.relOrder x, H.pow_relOrder_mem x⟩ = d ^ H.relOrder x

/-- Definitional unfolding of `Subgroup.IsCompatibleZPowersStep`. -/
theorem isCompatibleZPowersStep_def (H : Subgroup G) {x : G} (hx : x ∈ normalizer (H : Set G))
    (f : H →* D) (d : D) : IsCompatibleZPowersStep H hx f d =
      ((∀ h : H,
          f ⟨x * h * x⁻¹, (mem_normalizer_iff.mp hx h.val).mp h.property⟩ = d * f h * d⁻¹) ∧
        f ⟨x ^ H.relOrder x, H.pow_relOrder_mem x⟩ = d ^ H.relOrder x) := rfl

/-- Characterization of `Subgroup.IsCompatibleZPowersStep` by conjugation and return-power laws. -/
@[simp, grind =]
theorem isCompatibleZPowersStep_iff (H : Subgroup G) {x : G} (hx : x ∈ normalizer (H : Set G))
    (f : H →* D) (d : D) : IsCompatibleZPowersStep H hx f d ↔
      (∀ h : H,
          f ⟨x * h * x⁻¹, (mem_normalizer_iff.mp hx h.val).mp h.property⟩ = d * f h * d⁻¹) ∧
        f ⟨x ^ H.relOrder x, H.pow_relOrder_mem x⟩ = d ^ H.relOrder x := Iff.rfl

/-- Under `Subgroup.IsCompatibleZPowersStep`, the kernel of `(zpowersHom G x).rangeRestrict` is
contained in the kernel of `zpowersHom D d`. -/
theorem IsCompatibleZPowersStep.ker_zpowersHom_le {hx : x ∈ normalizer
    (H : Set G)} {f : H →* D} {d : D}
    (hc : IsCompatibleZPowersStep H hx f d) :
    (zpowersHom G x).rangeRestrict.ker ≤ (zpowersHom D d).ker := by
  rw [MonoidHom.ker_rangeRestrict]; intro z hz
  rw [MonoidHom.mem_ker, zpowersHom_apply] at hz ⊢
  obtain ⟨q, hq⟩ := (H.zpow_mem_iff_relOrder_dvd x z.toAdd).mp (hz.symm ▸ H.one_mem)
  rw [hq, zpow_mul, zpow_natCast, ← hc.2]
  have hpow : (⟨x ^ H.relOrder x, H.pow_relOrder_mem x⟩ : H) ^ q = 1 := by
    ext; change (x ^ H.relOrder x) ^ q = 1; rw [← zpow_natCast x, ← zpow_mul, ← hq, hz]
  rw [← map_zpow, hpow, map_one]

/-- The group homomorphism `↥(zpowers x) →* D` sending `x ^ z` to `d ^ z` induced by a
compatible cyclic normalizing step (`Subgroup.IsCompatibleZPowersStep`). -/
noncomputable def zpowersStepHom {hx : x ∈ normalizer (H : Set G)} {f : H →* D} {d : D}
    (hc : IsCompatibleZPowersStep H hx f d) : ↥(zpowers x) →* D :=
  ((zpowersHom G x).rangeRestrict.liftOfSurjective (zpowersHom G x).rangeRestrict_surjective
    ⟨zpowersHom D d, hc.ker_zpowersHom_le⟩).comp
    (MulEquiv.subgroupCongr (range_zpowersHom x)).symm.toMonoidHom

/-- Definitional unfolding of `Subgroup.zpowersStepHom`. -/
theorem zpowersStepHom_def {hx : x ∈ normalizer (H : Set G)} {f : H →* D} {d : D}
    (hc : IsCompatibleZPowersStep H hx f d) : zpowersStepHom hc =
      ((zpowersHom G x).rangeRestrict.liftOfSurjective (zpowersHom G x).rangeRestrict_surjective
        ⟨zpowersHom D d, hc.ker_zpowersHom_le⟩).comp
        (MulEquiv.subgroupCongr (range_zpowersHom x)).symm.toMonoidHom := rfl

/-- `Subgroup.zpowersStepHom` evaluates `x ^ z` to `d ^ z` for every `z : ℤ`. -/
@[simp, grind =]
theorem zpowersStepHom_apply_zpow {hx : x ∈ normalizer (H : Set G)} {f : H →* D} {d : D}
    (hc : IsCompatibleZPowersStep H hx f d) (z : ℤ) :
    zpowersStepHom hc ⟨x ^ z, zpow_mem_zpowers x z⟩ = d ^ z := by
  have htr : (MulEquiv.subgroupCongr (range_zpowersHom x)).symm ⟨x ^ z, zpow_mem_zpowers x z⟩ =
      (zpowersHom G x).rangeRestrict (Multiplicative.ofAdd z) := by ext; rfl
  simp only [zpowersStepHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, htr,
    MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply, zpowersHom_apply,
    toAdd_ofAdd]

/-- Conjugation equivariance of `(f, zpowersStepHom hc)` on `(H, zpowers x)`. -/
theorem IsCompatibleZPowersStep.zpowersStepHom_conj {hx : x ∈ normalizer
    (H : Set G)} {f : H →* D} {d : D}
    (hc : IsCompatibleZPowersStep H hx f d) : ∀ b : ↥(zpowers x),
      f.comp (((H.normalizerMonoidHom).comp (inclusion (zpowers_le.mpr hx))) b).toMonoidHom =
        (MulAut.conj (zpowersStepHom hc b)).toMonoidHom.comp f := by
  let α : ↥(zpowers x) →* MulAut H :=
    (H.normalizerMonoidHom).comp (inclusion (zpowers_le.mpr hx))
  have hpow (n : ℕ) (h : H) :
      f (α ⟨x ^ n, npow_mem_zpowers x n⟩ h) = d ^ n * f h * (d ^ n)⁻¹ := by
    induction n with
    | zero =>
      have h0 : (⟨x ^ 0, npow_mem_zpowers x 0⟩ : ↥(zpowers x)) = 1 := by ext; simp
      rw [h0, map_one, MulAut.one_apply, pow_zero, one_mul, inv_one, mul_one]
    | succ n ih =>
      have hsucc : (⟨x ^ (n + 1), npow_mem_zpowers x (n + 1)⟩ : ↥(zpowers x)) =
          ⟨x, mem_zpowers x⟩ * ⟨x ^ n, npow_mem_zpowers x n⟩ := by ext; exact pow_succ' x n
      rw [hsucc, map_mul, MulAut.mul_apply]
      have h1 := hc.1 (α ⟨x ^ n, npow_mem_zpowers x n⟩ h)
      have hα1 : α ⟨x, mem_zpowers x⟩ (α ⟨x ^ n, npow_mem_zpowers x n⟩ h) =
          ⟨x * (α ⟨x ^ n, npow_mem_zpowers x n⟩ h : G) * x⁻¹,
            (mem_normalizer_iff.mp hx _).mp (α ⟨x ^ n, npow_mem_zpowers x n⟩ h).property⟩ := rfl
      rw [hα1, h1, ih, pow_succ']; simp only [mul_inv_rev, mul_assoc]
  have hzpow (z : ℤ) (h : H) :
      f (α ⟨x ^ z, zpow_mem_zpowers x z⟩ h) = d ^ z * f h * (d ^ z)⁻¹ := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · have hn : (⟨x ^ (n : ℤ), zpow_mem_zpowers x (n : ℤ)⟩ : ↥(zpowers x)) =
          ⟨x ^ n, npow_mem_zpowers x n⟩ := by ext; exact zpow_natCast x n
      rw [hn, zpow_natCast, hpow n h]
    · have hinv : (⟨x ^ (-(n : ℤ)), zpow_mem_zpowers x (-(n : ℤ))⟩ : ↥(zpowers x)) =
          (⟨x ^ n, npow_mem_zpowers x n⟩)⁻¹ := by
        ext; change x ^ (-(n : ℤ)) = (x ^ n)⁻¹; rw [zpow_neg, zpow_natCast]
      rw [hinv, map_inv, zpow_neg, zpow_natCast]
      have heq := hpow n ((α ⟨x ^ n, npow_mem_zpowers x n⟩)⁻¹ h)
      rw [MulAut.apply_inv_self] at heq; rw [heq, inv_inv]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rintro ⟨_, z, rfl⟩; ext h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    zpowersStepHom_apply_zpow]
  exact hzpow z h

/-- Agreement of `f` and `Subgroup.zpowersStepHom hc` on `H ⊓ zpowers x`. -/
theorem IsCompatibleZPowersStep.zpowersStepHom_agree {hx : x ∈ normalizer
    (H : Set G)} {f : H →* D} {d : D}
    (hc : IsCompatibleZPowersStep H hx f d) : ∀ a : ↥(H ⊓ zpowers x),
      f ⟨a, a.property.1⟩ = zpowersStepHom hc ⟨a, a.property.2⟩ := by
  rintro ⟨_, haH, z, rfl⟩; change x ^ z ∈ H at haH
  obtain ⟨q, hq⟩ := (H.zpow_mem_iff_relOrder_dvd x z).mp haH
  rw [zpowersStepHom_apply_zpow]
  have hpow : (⟨x ^ z, haH⟩ : H) = ⟨x ^ H.relOrder x, H.pow_relOrder_mem x⟩ ^ q := by
    ext; change x ^ z = (x ^ H.relOrder x) ^ q; rw [← zpow_natCast x, ← zpow_mul, ← hq]
  rw [hpow, map_zpow, hc.2, ← zpow_natCast, ← zpow_mul, ← hq]

/-- The unique group homomorphism `↥(H ⊔ zpowers x) →* D` extending `f : H →* D` and sending
`x` to `d : D` for a compatible cyclic normalizing step (`Subgroup.IsCompatibleZPowersStep`),
constructed via `Subgroup.liftSupOfRightLeNormalizer`. -/
noncomputable def liftSupZPowers (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) : ↥(H ⊔ zpowers x) →* D :=
  liftSupOfRightLeNormalizer H (zpowers x) (zpowers_le.mpr hx) f (zpowersStepHom hc)
    hc.zpowersStepHom_conj hc.zpowersStepHom_agree

/-- Definitional unfolding of `Subgroup.liftSupZPowers` via
`Subgroup.liftSupOfRightLeNormalizer`. -/
theorem liftSupZPowers_def (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) : liftSupZPowers hx f d hc =
      liftSupOfRightLeNormalizer H (zpowers x) (zpowers_le.mpr hx) f (zpowersStepHom hc)
        hc.zpowersStepHom_conj hc.zpowersStepHom_agree := rfl

/-- `Subgroup.liftSupZPowers` sends `h * x ^ z` to `f h * d ^ z` for all `h : H` and `z : ℤ`. -/
@[simp, grind =]
theorem liftSupZPowers_mul_zpow (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) (h : H) (z : ℤ) :
    liftSupZPowers hx f d hc
      ⟨(h : G) * x ^ z, mul_mem_sup h.property (zpow_mem_zpowers x z)⟩ = f h * d ^ z := by
  change liftSupOfRightLeNormalizer H (zpowers x) (zpowers_le.mpr hx) f (zpowersStepHom hc)
    hc.zpowersStepHom_conj hc.zpowersStepHom_agree
    ⟨(h : G) * (⟨x ^ z, zpow_mem_zpowers x z⟩ : ↥(zpowers x)),
      mul_mem_sup h.property (zpow_mem_zpowers x z)⟩ = f h * d ^ z
  rw [liftSupOfRightLeNormalizer_mul, zpowersStepHom_apply_zpow]

/-- `Subgroup.liftSupZPowers` sends `h * x ^ n` to `f h * d ^ n` for all `h : H` and `n : ℕ`. -/
@[simp, grind =]
theorem liftSupZPowers_mul_pow (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) (h : H) (n : ℕ) :
    liftSupZPowers hx f d hc
      ⟨(h : G) * x ^ n, mul_mem_sup h.property (npow_mem_zpowers x n)⟩ = f h * d ^ n := by
  have hpow : (⟨(h : G) * x ^ n, mul_mem_sup h.property (npow_mem_zpowers x n)⟩ :
      ↥(H ⊔ zpowers x)) =
      ⟨(h : G) * x ^ (n : ℤ),
        mul_mem_sup h.property (zpow_mem_zpowers x (n : ℤ))⟩ := by ext; simp
  rw [hpow, liftSupZPowers_mul_zpow, zpow_natCast]

/-- Restricting `Subgroup.liftSupZPowers` to an element `h : H` recovers `f h`. -/
@[simp, grind =]
theorem liftSupZPowers_left (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) (h : H) :
    liftSupZPowers hx f d hc (inclusion le_sup_left h) = f h :=
  liftSupOfRightLeNormalizer_left H (zpowers x) (zpowers_le.mpr hx) f (zpowersStepHom hc)
    hc.zpowersStepHom_conj hc.zpowersStepHom_agree h

/-- Composing `Subgroup.liftSupZPowers` with the left subgroup inclusion recovers `f`. -/
@[simp, grind =]
theorem liftSupZPowers_comp_left (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) :
    (liftSupZPowers hx f d hc).comp (inclusion le_sup_left) = f :=
  liftSupOfRightLeNormalizer_comp_left H (zpowers x) (zpowers_le.mpr hx) f (zpowersStepHom hc)
    hc.zpowersStepHom_conj hc.zpowersStepHom_agree

/-- Evaluating `Subgroup.liftSupZPowers` at the adjoined generator `x` recovers `d`. -/
@[simp, grind =]
theorem liftSupZPowers_generator (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) :
    liftSupZPowers hx f d hc ⟨x, mem_sup_right (mem_zpowers x)⟩ = d := by
  have hx' : (⟨x, mem_sup_right (mem_zpowers x)⟩ : ↥(H ⊔ zpowers x)) =
      ⟨((1 : H) : G) * x ^ (1 : ℤ),
        mul_mem_sup H.one_mem (zpow_mem_zpowers x 1)⟩ := by ext; simp
  rw [hx', liftSupZPowers_mul_zpow, map_one, one_mul, zpow_one]

/-- Every group homomorphism `F : ↥(H ⊔ zpowers x) →* D` restricts to a compatible pair
`(F.comp (inclusion le_sup_left), F ⟨x, ...⟩)`. -/
theorem isCompatibleZPowersStep_of_monoidHom (hx : x ∈ normalizer (H : Set G))
    (F : ↥(H ⊔ zpowers x) →* D) :
    IsCompatibleZPowersStep H hx (F.comp (inclusion le_sup_left))
      (F ⟨x, mem_sup_right (mem_zpowers x)⟩) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hconj : inclusion (le_sup_left : H ≤ H ⊔ zpowers x)
        ⟨x * h * x⁻¹, (mem_normalizer_iff.mp hx h.val).mp h.property⟩ =
        ⟨x, mem_sup_right (mem_zpowers x)⟩ * inclusion le_sup_left h *
          (⟨x, mem_sup_right (mem_zpowers x)⟩)⁻¹ := by ext; rfl
    simp only [MonoidHom.comp_apply, hconj, map_mul, map_inv]
  · have hpow : inclusion (le_sup_left : H ≤ H ⊔ zpowers x)
        ⟨x ^ H.relOrder x, H.pow_relOrder_mem x⟩ =
        (⟨x, mem_sup_right (mem_zpowers x)⟩ : ↥(H ⊔ zpowers x)) ^ H.relOrder x := by
      ext; rfl
    simp only [MonoidHom.comp_apply, hpow, map_pow]

/-- Uniqueness of the cyclic-step extension: any homomorphism `F : ↥(H ⊔ zpowers x) →* D`
restricting to `f` on `H` and mapping `x` to `d` equals `Subgroup.liftSupZPowers hx f d hc`. -/
theorem eq_liftSupZPowers (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) (F : ↥(H ⊔ zpowers x) →* D)
    (hF : F.comp (inclusion le_sup_left) = f) (hFx : F ⟨x, mem_sup_right (mem_zpowers x)⟩ = d) :
    F = liftSupZPowers hx f d hc := by
  apply eq_liftSupOfRightLeNormalizer H (zpowers x) (zpowers_le.mpr hx) f (zpowersStepHom hc)
    hc.zpowersStepHom_conj hc.zpowersStepHom_agree F hF
  ext ⟨_, z, rfl⟩; rw [MonoidHom.comp_apply, zpowersStepHom_apply_zpow]
  have hpow : inclusion (le_sup_right : zpowers x ≤ H ⊔ zpowers x)
      ⟨x ^ z, zpow_mem_zpowers x z⟩ =
      (⟨x, mem_sup_right (mem_zpowers x)⟩ : ↥(H ⊔ zpowers x)) ^ z := by ext; rfl
  rw [hpow, map_zpow, hFx]

/-- Necessary and sufficient criterion for extending `f : H →* D` across `H ⊔ zpowers x`
with prescribed generator value `F(x) = d`. -/
theorem exists_monoidHom_sup_zpowers_iff (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D) :
    (∃ F : ↥(H ⊔ zpowers x) →* D,
      F.comp (inclusion le_sup_left) = f ∧ F ⟨x, mem_sup_right (mem_zpowers x)⟩ = d) ↔
      IsCompatibleZPowersStep H hx f d := by
  refine ⟨?_, fun hc ↦ ⟨liftSupZPowers hx f d hc,
    liftSupZPowers_comp_left hx f d hc, liftSupZPowers_generator hx f d hc⟩⟩
  rintro ⟨F, rfl, rfl⟩; exact isCompatibleZPowersStep_of_monoidHom hx F

/-- When `Subgroup.IsCompatibleZPowersStep H hx f d` holds, there exists a unique homomorphism
`F : ↥(H ⊔ zpowers x) →* D` restricting to `f` on `H` and mapping `x` to `d`. -/
theorem existsUnique_monoidHom_sup_zpowers (hx : x ∈ normalizer (H : Set G)) (f : H →* D) (d : D)
    (hc : IsCompatibleZPowersStep H hx f d) :
    ∃! F : ↥(H ⊔ zpowers x) →* D,
      F.comp (inclusion le_sup_left) = f ∧ F ⟨x, mem_sup_right (mem_zpowers x)⟩ = d :=
  ⟨liftSupZPowers hx f d hc,
    ⟨liftSupZPowers_comp_left hx f d hc, liftSupZPowers_generator hx f d hc⟩,
    fun F hF ↦ eq_liftSupZPowers hx f d hc F hF.1 hF.2⟩

/-- Universal Hom-set equivalence identifying `(↥(H ⊔ zpowers x) →* D)` with the subtype of
compatible pairs `(f, d)` satisfying `Subgroup.IsCompatibleZPowersStep H hx f d`. -/
noncomputable def liftSupZPowersEquiv (hx : x ∈ normalizer (H : Set G)) : (↥(H ⊔ zpowers x) →* D) ≃
      {p : (H →* D) × D // IsCompatibleZPowersStep H hx p.1 p.2} where
  toFun F := ⟨(F.comp (inclusion le_sup_left), F ⟨x, mem_sup_right (mem_zpowers x)⟩),
    isCompatibleZPowersStep_of_monoidHom hx F⟩
  invFun p := liftSupZPowers hx p.val.1 p.val.2 p.property
  left_inv F :=
    (eq_liftSupZPowers hx _ _ (isCompatibleZPowersStep_of_monoidHom hx F) F rfl rfl).symm
  right_inv p := by
    ext : 1; exact Prod.ext (liftSupZPowers_comp_left hx p.val.1 p.val.2 p.property)
      (liftSupZPowers_generator hx p.val.1 p.val.2 p.property)

/-- `Subgroup.liftSupZPowersEquiv` sends `F` to its restriction to `H` and value at `x`. -/
@[simp, grind =]
theorem coe_liftSupZPowersEquiv_apply (hx : x ∈ normalizer (H : Set G))
    (F : ↥(H ⊔ zpowers x) →* D) : (liftSupZPowersEquiv hx F : (H →* D) × D) =
      (F.comp (inclusion le_sup_left), F ⟨x, mem_sup_right (mem_zpowers x)⟩) := rfl

/-- The inverse of `Subgroup.liftSupZPowersEquiv` is `Subgroup.liftSupZPowers`. -/
@[simp, grind =]
theorem liftSupZPowersEquiv_symm_apply (hx : x ∈ normalizer (H : Set G))
    (p : {p : (H →* D) × D // IsCompatibleZPowersStep H hx p.1 p.2}) :
    (liftSupZPowersEquiv hx).symm p = liftSupZPowers hx p.val.1 p.val.2 p.property := rfl
end LiftSupZPowers

section CyclicTower

variable {G : Type*} [Group G]

/-- The ascending subgroup tower obtained from `H₀ : Subgroup G` and `x : ℕ → G` by setting
`cyclicTower H₀ x 0 = H₀` and
`cyclicTower H₀ x (i + 1) = cyclicTower H₀ x i ⊔ zpowers (x i)`. -/
def cyclicTower (H₀ : Subgroup G) (x : ℕ → G) : ℕ → Subgroup G
  | 0 => H₀
  | i + 1 => cyclicTower H₀ x i ⊔ zpowers (x i)

/-- Definitional recursion presentation of `Subgroup.cyclicTower`. -/
theorem cyclicTower_def (H₀ : Subgroup G) (x : ℕ → G) :
    cyclicTower H₀ x = Nat.rec H₀ (fun i H ↦ H ⊔ zpowers (x i)) := by
  ext n : 1; induction n with | zero => rfl | succ i ih => simp [cyclicTower, ih]

/-- Stage `0` of `Subgroup.cyclicTower H₀ x` is `H₀`. -/
@[simp, grind =]
theorem cyclicTower_zero (H₀ : Subgroup G) (x : ℕ → G) : cyclicTower H₀ x 0 = H₀ := rfl

/-- Stage `i + 1` of `Subgroup.cyclicTower H₀ x` adjoins `zpowers (x i)` to stage `i`. -/
@[simp, grind =]
theorem cyclicTower_succ (H₀ : Subgroup G) (x : ℕ → G) (i : ℕ) :
    cyclicTower H₀ x (i + 1) = cyclicTower H₀ x i ⊔ zpowers (x i) := rfl

/-- `Subgroup.cyclicTower H₀ x` is monotone in the stage index. -/
theorem cyclicTower_mono (H₀ : Subgroup G) (x : ℕ → G) : Monotone (cyclicTower H₀ x) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- The base subgroup `H₀` is contained in every stage `Subgroup.cyclicTower H₀ x n`. -/
theorem le_cyclicTower (H₀ : Subgroup G) (x : ℕ → G) (n : ℕ) : H₀ ≤ cyclicTower H₀ x n :=
  cyclicTower_zero H₀ x ▸ cyclicTower_mono H₀ x (Nat.zero_le n)

/-- Unconditional order formula for an iterated normalizing cyclic tower: when each `x i` (`i < n`)
normalizes `cyclicTower H₀ x i`, `Nat.card ↥(cyclicTower H₀ x n)` equals
`Nat.card H₀ * ∏ i ∈ Finset.range n, (cyclicTower H₀ x i).relOrder (x i)`. -/
theorem card_cyclicTower (H₀ : Subgroup G) (x : ℕ → G) (n : ℕ)
    (hnorm : ∀ i < n, x i ∈ normalizer (cyclicTower H₀ x i : Set G)) :
    Nat.card ↥(cyclicTower H₀ x n) =
      Nat.card H₀ * ∏ i ∈ Finset.range n, (cyclicTower H₀ x i).relOrder (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cyclicTower_succ, card_sup_zpowers_eq_mul_relOrder (hnorm n (Nat.lt_succ_self n)),
      ih (fun i hi ↦ hnorm i (Nat.lt_succ_of_lt hi)), Finset.prod_range_succ, mul_assoc]

/-- Finiteness of an iterated normalizing cyclic tower over finite `H₀` when each step `x i`
(`i < n`) has a certified positive return exponent `m i > 0` into `cyclicTower H₀ x i`. -/
theorem finite_cyclicTower (H₀ : Subgroup G) [Finite H₀] (x : ℕ → G) (m : ℕ → ℕ)
    (n : ℕ) (hnorm : ∀ i < n, x i ∈ normalizer (cyclicTower H₀ x i : Set G))
    (hm : ∀ i < n, 0 < m i) (hpow : ∀ i < n, x i ^ m i ∈ cyclicTower H₀ x i) :
    Finite ↥(cyclicTower H₀ x n) := by
  induction n with
  | zero => exact ‹Finite H₀›
  | succ n ih =>
    have := ih (fun i hi ↦ hnorm i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hpow i (Nat.lt_succ_of_lt hi))
    exact finite_sup_zpowers (cyclicTower H₀ x n) (hm n (Nat.lt_succ_self n))
      (hnorm n (Nat.lt_succ_self n)) (hpow n (Nat.lt_succ_self n))

/-- Unconditional upper bound on `Nat.card ↥(cyclicTower H₀ x n)` for an iterated normalizing
cyclic tower with certified positive return exponents `x i ^ m i ∈ cyclicTower H₀ x i`. -/
theorem card_cyclicTower_le (H₀ : Subgroup G) (x : ℕ → G) (m : ℕ → ℕ)
    (n : ℕ) (hnorm : ∀ i < n, x i ∈ normalizer (cyclicTower H₀ x i : Set G))
    (hm : ∀ i < n, 0 < m i) (hpow : ∀ i < n, x i ^ m i ∈ cyclicTower H₀ x i) :
    Nat.card ↥(cyclicTower H₀ x n) ≤ Nat.card H₀ * ∏ i ∈ Finset.range n, m i := by
  rw [card_cyclicTower H₀ x n hnorm]
  refine Nat.mul_le_mul_left _ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact Nat.mul_le_mul (ih (fun i hi ↦ hnorm i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hpow i (Nat.lt_succ_of_lt hi)))
      ((cyclicTower H₀ x n).relOrder_le_of_pow_mem (hm n (Nat.lt_succ_self n))
        (hpow n (Nat.lt_succ_self n)))

/-- Exactness criterion for an iterated normalizing cyclic tower over finite `H₀`: given certified
positive exponents `m i > 0` with `x i ^ m i ∈ cyclicTower H₀ x i` (`i < n`), equality of
`Nat.card ↥(cyclicTower H₀ x n)` and `Nat.card H₀ * ∏ i ∈ Finset.range n, m i` holds iff
`m i = (cyclicTower H₀ x i).relOrder (x i)` for every `i < n`. -/
theorem card_cyclicTower_eq_iff (H₀ : Subgroup G) [Finite H₀] (x : ℕ → G) (m : ℕ → ℕ)
    (n : ℕ) (hnorm : ∀ i < n, x i ∈ normalizer (cyclicTower H₀ x i : Set G))
    (hm : ∀ i < n, 0 < m i) (hpow : ∀ i < n, x i ^ m i ∈ cyclicTower H₀ x i) :
    Nat.card ↥(cyclicTower H₀ x n) = Nat.card H₀ * ∏ i ∈ Finset.range n, m i ↔
      ∀ i < n, m i = (cyclicTower H₀ x i).relOrder (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnorm' := fun i (hi : i < n) ↦ hnorm i (Nat.lt_succ_of_lt hi)
    have hm' := fun i (hi : i < n) ↦ hm i (Nat.lt_succ_of_lt hi)
    have hpow' := fun i (hi : i < n) ↦ hpow i (Nat.lt_succ_of_lt hi)
    have hle_n := card_cyclicTower_le H₀ x m n hnorm' hm' hpow'
    have hrel_le := (cyclicTower H₀ x n).relOrder_le_of_pow_mem
      (hm n (Nat.lt_succ_self n)) (hpow n (Nat.lt_succ_self n))
    have hrel_pos := (cyclicTower H₀ x n).relOrder_pos_iff.mpr
      ⟨m n, hm n (Nat.lt_succ_self n), hpow n (Nat.lt_succ_self n)⟩
    have := finite_cyclicTower H₀ x m n hnorm' hm' hpow'
    rw [cyclicTower_succ, card_sup_zpowers_eq_mul_relOrder (hnorm n (Nat.lt_succ_self n)),
      Finset.prod_range_succ, ← mul_assoc]
    refine ⟨fun heq i hi ↦ ?_, fun hall ↦ by
      rw [(ih hnorm' hm' hpow').mpr fun i hi ↦ hall i (Nat.lt_succ_of_lt hi),
        hall n (Nat.lt_succ_self n)]⟩
    have h1 : Nat.card ↥(cyclicTower H₀ x n) = Nat.card H₀ * ∏ j ∈ Finset.range n, m j :=
      le_antisymm hle_n <| not_lt.mp fun hlt ↦
        ne_of_lt (Nat.mul_lt_mul_of_lt_of_le' hlt hrel_le hrel_pos) heq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (ih hnorm' hm' hpow').mp h1 i hlt
    · exact (Nat.mul_left_cancel Nat.card_pos (heq.trans (congrArg (· * m i) h1.symm))).symm

end CyclicTower

section Witnesses

/-- Concrete `[Nontrivial]` witness in `DihedralGroup 4` exhibiting both exactness at the minimal
return exponent `m = H.relOrder x = 2` (`4 = 2 * 2`) and strict inequality at the certified
non-minimal return exponent `m = 4` (`x ^ 4 ∈ H` yet `4 < 2 * 4`) for
`H = zpowers (DihedralGroup.r 2)` and `x = DihedralGroup.r 1`. -/
theorem dihedralFour_cyclic_extension_witness :
    let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
    let x : DihedralGroup 4 := DihedralGroup.r 1
    Nontrivial (DihedralGroup 4) ∧ x ∈ normalizer (H : Set (DihedralGroup 4)) ∧
      Nat.card H = 2 ∧
      H.relOrder x = 2 ∧ Nat.card ↥(H ⊔ zpowers x) = 4 ∧
      Nat.card ↥(H ⊔ zpowers x) = Nat.card H * 2 ∧ x ^ (4 : ℕ) ∈ H ∧
      Nat.card ↥(H ⊔ zpowers x) < Nat.card H * 4 := by
  dsimp only
  have hsq : (DihedralGroup.r 2 : DihedralGroup 4) ^ 2 = 1 := by decide
  have hx2 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 = DihedralGroup.r 2 := by decide
  have hx_notMem : (DihedralGroup.r 1 : DihedralGroup 4) ∉
      zpowers (DihedralGroup.r 2 : DihedralGroup 4) := by
    rw [mem_zpowers_iff_of_sq_eq_one hsq]; decide
  have hnorm : (DihedralGroup.r 1 : DihedralGroup 4) ∈
      normalizer (zpowers (DihedralGroup.r 2 : DihedralGroup 4) : Set (DihedralGroup 4)) := by
    refine centralizer_le_normalizer _ ?_; rw [mem_centralizer_iff]; intro h hh
    rcases (mem_zpowers_iff_of_sq_eq_one hsq).mp hh with rfl | rfl <;> decide
  have hcardH : Nat.card ↥(zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime hsq (by decide)
  have hrel : (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).relOrder
      (DihedralGroup.r 1 : DihedralGroup 4) = 2 := by
    have hdvd : (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).relOrder
        (DihedralGroup.r 1 : DihedralGroup 4) ∣ 2 := by
      rw [← pow_mem_iff_relOrder_dvd, hx2]; exact mem_zpowers _
    have hne1 : (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).relOrder
        (DihedralGroup.r 1 : DihedralGroup 4) ≠ 1 := by
      rw [Ne, relOrder_eq_one_iff]; exact hx_notMem
    exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hne1
  have hsup : zpowers (DihedralGroup.r 2 : DihedralGroup 4) ⊔
      zpowers (DihedralGroup.r 1 : DihedralGroup 4) =
      zpowers (DihedralGroup.r 1 : DihedralGroup 4) :=
    sup_eq_right.mpr (zpowers_le.mpr (hx2 ▸ npow_mem_zpowers _ 2))
  have hcardSup : Nat.card ↥(zpowers (DihedralGroup.r 2 : DihedralGroup 4) ⊔
      zpowers (DihedralGroup.r 1 : DihedralGroup 4)) = 4 := by
    rw [hsup, Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  refine ⟨inferInstance, hnorm, hcardH, hrel, hcardSup, by rw [hcardSup, hcardH], ?_,
    by rw [hcardSup, hcardH]; decide⟩
  have hx4 : (DihedralGroup.r 1 : DihedralGroup 4) ^ (4 : ℕ) = 1 := by decide
  rw [hx4]; exact one_mem _

/-- Concrete `[Nontrivial]` witness in `Multiplicative ℤ` with generator
`t = Multiplicative.ofAdd 1`, verifying `(⊥).relOrder t = 0` alongside `K.relOrder t = 6` and
`K.relOrder (t ^ 4) = 3` modulo `K = zpowers (t ^ 6)`. -/
theorem multiplicativeInt_relOrder_cyclic_extension_witness :
    let t : Multiplicative ℤ := Multiplicative.ofAdd 1
    let K : Subgroup (Multiplicative ℤ) := zpowers (t ^ (6 : ℕ))
    Nontrivial (Multiplicative ℤ) ∧ (⊥ : Subgroup (Multiplicative ℤ)).relOrder t = 0 ∧
      K.relOrder t = 6 ∧ K.relOrder (t ^ (4 : ℕ)) = 3 := by
  dsimp only
  have hord : orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 := by
    rw [orderOf_eq_zero_iff']; intro n hn hpow
    have hpow' : (n : ℤ) = 0 := by simpa using congrArg Multiplicative.toAdd hpow
    omega
  have hbot : (⊥ : Subgroup (Multiplicative ℤ)).relOrder (Multiplicative.ofAdd 1) = 0 := by
    rw [relOrder_bot, hord]
  have hK : (zpowers ((Multiplicative.ofAdd (1 : ℤ)) ^ (6 : ℕ))).relOrder
      (Multiplicative.ofAdd 1) = 6 := by
    rw [relOrder_eq_relIndex_zpowers, ← zpow_natCast,
      relIndex_zpowers_zpow (Multiplicative.ofAdd (1 : ℤ)) ((6 : ℕ) : ℤ), hord]
    decide
  refine ⟨inferInstance, hbot, hK, ?_⟩
  rw [relOrder_pow _ _ (by decide), hK]; decide

/-- Positive and negative `[Nontrivial]` witnesses for `Subgroup.IsCompatibleZPowersStep` on
`DihedralGroup 4`: for `H = zpowers (r 2)` and `x = r 1 ∈ normalizer H`, `(H.subtype, r 1)` is
compatible whereas `(H.subtype, 1)` fails the return-power condition `(r 1) ^ 2 ≠ 1`. -/
theorem isCompatibleZPowersStep_dihedralFour_witness :
    let H : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
    ∃ hx : DihedralGroup.r 1 ∈ normalizer (H : Set (DihedralGroup 4)),
      IsCompatibleZPowersStep H hx H.subtype (DihedralGroup.r 1) ∧
        ¬ IsCompatibleZPowersStep H hx H.subtype 1 := by
  have hw := dihedralFour_cyclic_extension_witness
  refine ⟨hw.2.1, isCompatibleZPowersStep_of_monoidHom hw.2.1 (_ ⊔ zpowers _).subtype, fun hc ↦ ?_⟩
  have hpow : ((DihedralGroup.r 1 : DihedralGroup 4) ^
      (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).relOrder (DihedralGroup.r 1)) =
      (1 : DihedralGroup 4) ^
        (zpowers (DihedralGroup.r 2 : DihedralGroup 4)).relOrder (DihedralGroup.r 1) := hc.2
  rw [hw.2.2.2.1] at hpow
  exact absurd hpow (by decide)

end Witnesses

end Subgroup
