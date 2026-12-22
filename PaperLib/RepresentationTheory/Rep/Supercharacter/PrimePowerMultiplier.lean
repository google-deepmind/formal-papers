/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.PureLayer

import PaperLib.GroupTheory.GroupAction.FreeAction

/-!
# Prime-Power CRT Valuations and Kernel Multiplier Dichotomies

This module develops the Chinese remainder valuation theory, prime-power kernel multiplier
dichotomies, flat `p`-th power radical obstructions, and subgroup-restriction/coprime-factor
utilities for supercharacter theories of `C_n = Multiplicative (ZMod n)` under standard Lean
axioms:

1. **Chinese remainder equivalence and subgroup decomposition**:
   `zmodProdMulEquiv`, `zmodProdMulEquiv_zmodMulAutHom`, and `mem_zmodSubgroup_mul_iff_prod`
   decompose `Multiplicative (ZMod (a * b))`, unit-multiplier automorphisms, and cyclic
   subgroups across `C_a × C_b` when `gcd(a, b) = 1`.
2. **`p`-primary order exponent `pPartExp`**:
   `pPartExp` extracts the unique exponent `c ∈ {0,..., a}` with `ord(z_p) = p ^ c` on
   `C_{p^a} × C_R`, with characterization lemmas `pPartExp_le`, `orderOf_fst_eq_pow_pPartExp`,
   `pPartExp_le_iff`, `pPartExp_eq_zero_iff`, `pPartExp_pow_prime`, `pPartExp_pow_prime_of_pos`,
   `pPartExp_pow_prime_of_zero`, `pPartExp_inv`, `pPartExp_mul_le`, and
   `pPartExp_mul_eq_right_of_lt`.
3. **Lifted left CRT units, shift-multiplier dichotomy, and degree-two transitivity**:
   `crtLeftUnit: (ZMod a)ˣ →* (ZMod (a * b))ˣ` embeds left-factor unit multipliers;
   `primePowShiftUnit` defines `(1 + p ^ (c - 1)) ∈ (ZMod (p ^ a))ˣ`;
   `crtShiftUnit_orbit_eq_coset` identifies `(1 + p ^ (c - 1), 1)`-orbits with `P_p`-cosets;
   `crtShiftUnit_superclass_dichotomy` proves the superclass stabilization dichotomy; and
   `exists_crtKerTwo_unit_of_coset` supplies degree-two kernel transitivity outside `z₀ * P_p`.
4. **Radical obstruction for flat `p`-th power supports**:
   `not_radSubgroup_pPowFlat_of_prime_dvd` and `not_rad_pPowFlat_transport` rule out
   `M₁ ≤ radSubgroup (pPowFlat p K₀)` when `K₀` contains elements of `p`-part exponent `≥ v₁ + 1`
   above a composite minimal supernormal subgroup `M₁`.
5. **Subgroup restriction and coprime decomposition helpers**:
   `isSupernormal_map_subtype_of_restrict`, `restrict_minimal_eq_maximal`,
   `pow_mem_zmodSubgroup_of_coprime`, `inf_and_sup_zmodSubgroup_coprime`, and
   `coprime_pth_root_in_zmodSubgroup`
.
-/

public section

open scoped Pointwise

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

open PaperLib.MulAction (card_subgroup_dvd_ncard_of_mul_mem)

/-! ### 1. Chinese Remainder Multiplicative Equivalence and Subgroup Decomposition -/

/-- Chinese remainder multiplicative isomorphism
`Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b)`. -/
def zmodProdMulEquiv {a b : ℕ} (hcop : a.Coprime b) :
    Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b) where
  toFun x := (Multiplicative.ofAdd (ZMod.chineseRemainder hcop (Multiplicative.toAdd x)).1,
    Multiplicative.ofAdd (ZMod.chineseRemainder hcop (Multiplicative.toAdd x)).2)
  invFun p := Multiplicative.ofAdd
    ((ZMod.chineseRemainder hcop).symm (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2))
  left_inv x := by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_mul' x y := by simp [toAdd_mul, map_add, ofAdd_add]

theorem zmodProdMulEquiv_zmodMulAutHom {a b : ℕ} (hcop : a.Coprime b)
    (u : (ZMod (a * b))ˣ) (z : Multiplicative (ZMod (a * b))) :
    zmodProdMulEquiv hcop (zmodMulAutHom (a * b) u z) =
      (zmodMulAutHom a (zmodCrtUnits hcop u).1 (zmodProdMulEquiv hcop z).1,
       zmodMulAutHom b (zmodCrtUnits hcop u).2 (zmodProdMulEquiv hcop z).2) := by
  let e_ring := ZMod.chineseRemainder hcop
  have hu_ring : e_ring (u : ZMod (a * b)) =
      (((zmodCrtUnits hcop u).1 : ZMod a), ((zmodCrtUnits hcop u).2 : ZMod b)) := by
    rw [zmodCrtUnits_def]; rfl
  change (Multiplicative.ofAdd (e_ring (Multiplicative.toAdd (zmodMulAutHom (a * b) u
      (Multiplicative.ofAdd (Multiplicative.toAdd z))))).1,
    Multiplicative.ofAdd (e_ring (Multiplicative.toAdd (zmodMulAutHom (a * b) u
      (Multiplicative.ofAdd (Multiplicative.toAdd z))))).2) = _
  rw [zmodMulAutHom_apply, toAdd_ofAdd, map_mul, hu_ring]
  apply Prod.ext
  · change Multiplicative.ofAdd (((zmodCrtUnits hcop u).1 : ZMod a) *
        (e_ring (Multiplicative.toAdd z)).1) =
      zmodMulAutHom a (zmodCrtUnits hcop u).1
        (Multiplicative.ofAdd (e_ring (Multiplicative.toAdd z)).1)
    rw [zmodMulAutHom_apply]
  · change Multiplicative.ofAdd (((zmodCrtUnits hcop u).2 : ZMod b) *
        (e_ring (Multiplicative.toAdd z)).2) =
      zmodMulAutHom b (zmodCrtUnits hcop u).2
        (Multiplicative.ofAdd (e_ring (Multiplicative.toAdd z)).2)
    rw [zmodMulAutHom_apply]

/-- Across `zmodProdMulEquiv hcop`, membership in `zmodSubgroup (a * b) (d₁ * d₂)` (`d₁ ∣ a`,
`d₂ ∣ b`, `gcd(a, b) = 1`) splits into membership in `zmodSubgroup a d₁` and
`zmodSubgroup b d₂`. -/
theorem mem_zmodSubgroup_mul_iff_prod {a b d₁ d₂ : ℕ} [NeZero a] [NeZero b]
    (hcop : a.Coprime b) (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ b)
    (z : Multiplicative (ZMod (a * b))) :
    z ∈ zmodSubgroup (a * b) (d₁ * d₂) ↔
      (zmodProdMulEquiv hcop z).1 ∈ zmodSubgroup a d₁ ∧
        (zmodProdMulEquiv hcop z).2 ∈ zmodSubgroup b d₂ := by
  rw [mem_zmodSubgroup_iff, mem_zmodSubgroup_iff, mem_zmodSubgroup_iff,
    ← (zmodProdMulEquiv hcop).injective.eq_iff, map_pow, map_one, Prod.pow_def, Prod.ext_iff]
  dsimp only
  let x₁ := (zmodProdMulEquiv hcop z).1
  let x₂ := (zmodProdMulEquiv hcop z).2
  have hx₁_a : x₁ ^ a = 1 := by
    have hc : Nat.card (Multiplicative (ZMod a)) = a := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    simpa [hc] using (pow_card_eq_one' : x₁ ^ Nat.card (Multiplicative (ZMod a)) = 1)
  have hx₂_b : x₂ ^ b = 1 := by
    have hc : Nat.card (Multiplicative (ZMod b)) = b := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    simpa [hc] using (pow_card_eq_one' : x₂ ^ Nat.card (Multiplicative (ZMod b)) = 1)
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨q₁, hq₁⟩ := id hd₁
    obtain ⟨q₂, hq₂⟩ := id hd₂
    have hcop_q₁_d₂ : q₁.Coprime d₂ :=
      (hcop.coprime_dvd_left ⟨d₁, by rw [hq₁]; ring⟩).coprime_dvd_right hd₂
    have hcop_q₂_d₁ : q₂.Coprime d₁ :=
      (hcop.symm.coprime_dvd_left ⟨d₂, by rw [hq₂]; ring⟩).coprime_dvd_right hd₁
    have ho₁_a : orderOf x₁ ∣ d₁ * q₁ := hq₁ ▸ orderOf_dvd_iff_pow_eq_one.mpr hx₁_a
    have ho₁_d : orderOf x₁ ∣ d₁ * d₂ := orderOf_dvd_iff_pow_eq_one.mpr h1
    have ho₁ : orderOf x₁ ∣ d₁ := by
      have hg := Nat.dvd_gcd ho₁_a ho₁_d
      rwa [Nat.gcd_mul_left, hcop_q₁_d₂.gcd_eq_one, mul_one] at hg
    have ho₂_b : orderOf x₂ ∣ d₂ * q₂ := hq₂ ▸ orderOf_dvd_iff_pow_eq_one.mpr hx₂_b
    have h2' : x₂ ^ (d₂ * d₁) = 1 := by rw [mul_comm]; exact h2
    have ho₂_d : orderOf x₂ ∣ d₂ * d₁ := orderOf_dvd_iff_pow_eq_one.mpr h2'
    have ho₂ : orderOf x₂ ∣ d₂ := by
      have hg := Nat.dvd_gcd ho₂_b ho₂_d
      rwa [Nat.gcd_mul_left, hcop_q₂_d₁.gcd_eq_one, mul_one] at hg
    exact ⟨orderOf_dvd_iff_pow_eq_one.mp ho₁, orderOf_dvd_iff_pow_eq_one.mp ho₂⟩
  · rintro ⟨h1, h2⟩
    have hp1 : x₁ ^ (d₁ * d₂) = 1 := by rw [pow_mul, h1, one_pow]
    have hp2 : x₂ ^ (d₁ * d₂) = 1 := by rw [mul_comm, pow_mul, h2, one_pow]
    exact ⟨hp1, hp2⟩

/-! ### 2. `p`-Primary Order Exponent `pPartExp` -/

private theorem orderOf_fst_dvd_prime_pow {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) :
    orderOf (zmodProdMulEquiv hcop z).1 ∣ p ^ a := by
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hc : Nat.card (Multiplicative (ZMod (p ^ a))) = p ^ a := by
    rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
  exact orderOf_dvd_iff_pow_eq_one.mpr
    (by simpa [hc] using (pow_card_eq_one' (x := (zmodProdMulEquiv hcop z).1)))

/-- Unique exponent `c ∈ {0, ..., a}` with `orderOf (zmodProdMulEquiv hcop z).1 = p ^ c`. -/
noncomputable def pPartExp {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) : ℕ :=
  ((Nat.dvd_prime_pow hp).mp (orderOf_fst_dvd_prime_pow hp hcop z)).choose

/-- Upper bound `pPartExp hp hcop z ≤ a`. -/
theorem pPartExp_le {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) :
    pPartExp hp hcop z ≤ a :=
  ((Nat.dvd_prime_pow hp).mp (orderOf_fst_dvd_prime_pow hp hcop z)).choose_spec.1

/-- The `p`-primary CRT component `(zmodProdMulEquiv hcop z).1` has order
`p ^ pPartExp hp hcop z`. -/
theorem orderOf_fst_eq_pow_pPartExp {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) :
    orderOf (zmodProdMulEquiv hcop z).1 = p ^ pPartExp hp hcop z :=
  ((Nat.dvd_prime_pow hp).mp (orderOf_fst_dvd_prime_pow hp hcop z)).choose_spec.2

/-- Upper-bound characterization:
`pPartExp hp hcop z ≤ d ↔ (zmodProdMulEquiv hcop z).1 ^ (p ^ d) = 1`. -/
theorem pPartExp_le_iff {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) (d : ℕ) :
    pPartExp hp hcop z ≤ d ↔ (zmodProdMulEquiv hcop z).1 ^ (p ^ d) = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_fst_eq_pow_pPartExp hp hcop z,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt]

/-- Vanishing characterization `pPartExp hp hcop z = 0 ↔ (zmodProdMulEquiv hcop z).1 = 1`. -/
theorem pPartExp_eq_zero_iff {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) :
    pPartExp hp hcop z = 0 ↔ (zmodProdMulEquiv hcop z).1 = 1 := by
  have h := pPartExp_le_iff hp hcop z 0
  simpa using h

/-- Raising `z` to the `p`-th power drops `pPartExp` by one (with natural-number truncation to
`0` when `pPartExp hp hcop z = 0`; see `pPartExp_pow_prime_of_pos` and
`pPartExp_pow_prime_of_zero`). -/
@[simp]
theorem pPartExp_pow_prime {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) :
    pPartExp hp hcop (z ^ p) = pPartExp hp hcop z - 1 := by
  have hiff : ∀ d : ℕ, pPartExp hp hcop (z ^ p) ≤ d ↔ pPartExp hp hcop z - 1 ≤ d := fun d ↦ by
    rw [pPartExp_le_iff, map_pow, Prod.pow_def]
    dsimp only
    rw [← pow_mul, ← pow_succ', ← pPartExp_le_iff hp hcop z (d + 1)]
    omega
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- When `1 ≤ pPartExp hp hcop z`, raising `z` to the `p`-th power decrements `pPartExp` by
exact `1`. -/
theorem pPartExp_pow_prime_of_pos {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) {z : Multiplicative (ZMod (p ^ a * R))}
    (hz : 1 ≤ pPartExp hp hcop z) :
    pPartExp hp hcop (z ^ p) + 1 = pPartExp hp hcop z := by
  rw [pPartExp_pow_prime]
  omega

/-- When `pPartExp hp hcop z = 0` (`z_p = 1`), raising `z` to the `p`-th power keeps
`pPartExp` equal to `0`. -/
theorem pPartExp_pow_prime_of_zero {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) {z : Multiplicative (ZMod (p ^ a * R))}
    (hz : pPartExp hp hcop z = 0) :
    pPartExp hp hcop (z ^ p) = 0 := by
  simp [hz]

/-- Group inversion preserves `pPartExp`. -/
@[simp]
theorem pPartExp_inv {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z : Multiplicative (ZMod (p ^ a * R))) :
    pPartExp hp hcop z⁻¹ = pPartExp hp hcop z := by
  have hiff : ∀ d : ℕ, pPartExp hp hcop z⁻¹ ≤ d ↔ pPartExp hp hcop z ≤ d := fun d ↦ by
    rw [pPartExp_le_iff, pPartExp_le_iff, map_inv, Prod.fst_inv, inv_pow, inv_eq_one]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Ultrametric inequality:
`pPartExp hp hcop (z₁ * z₂) ≤ max (pPartExp hp hcop z₁) (pPartExp hp hcop z₂)`. -/
theorem pPartExp_mul_le {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) (z₁ z₂ : Multiplicative (ZMod (p ^ a * R))) :
    pPartExp hp hcop (z₁ * z₂) ≤ max (pPartExp hp hcop z₁) (pPartExp hp hcop z₂) := by
  rw [pPartExp_le_iff, map_mul, Prod.fst_mul, mul_pow,
    (pPartExp_le_iff hp hcop z₁ _).mp (le_max_left _ _),
    (pPartExp_le_iff hp hcop z₂ _).mp (le_max_right _ _), one_mul]

/-- Ultrametric equality: if `pPartExp hp hcop z₁ < pPartExp hp hcop z₂`, then
`pPartExp hp hcop (z₁ * z₂) = pPartExp hp hcop z₂`. -/
theorem pPartExp_mul_eq_right_of_lt {p a R : ℕ} (hp : p.Prime)
    (hcop : (p ^ a).Coprime R) {z₁ z₂ : Multiplicative (ZMod (p ^ a * R))}
    (hlt : pPartExp hp hcop z₁ < pPartExp hp hcop z₂) :
    pPartExp hp hcop (z₁ * z₂) = pPartExp hp hcop z₂ := by
  have hle : pPartExp hp hcop (z₁ * z₂) ≤ pPartExp hp hcop z₂ :=
    (pPartExp_mul_le hp hcop z₁ z₂).trans (max_eq_right hlt.le).le
  refine le_antisymm hle ?_
  by_contra hlt2
  have hle_z₂ : pPartExp hp hcop z₂ ≤
      max (pPartExp hp hcop z₁⁻¹) (pPartExp hp hcop (z₁ * z₂)) :=
    calc pPartExp hp hcop z₂ = pPartExp hp hcop (z₁⁻¹ * (z₁ * z₂)) := by congr 1; group
      _ ≤ max (pPartExp hp hcop z₁⁻¹) (pPartExp hp hcop (z₁ * z₂)) :=
        pPartExp_mul_le hp hcop z₁⁻¹ (z₁ * z₂)
  rw [pPartExp_inv] at hle_z₂
  omega

/-! ### 3. Lifted Left CRT Units and Prime-Power Shift Multipliers -/

/-- Lift a unit homomorphism `(ZMod a)ˣ →* (ZMod (a * b))ˣ` sending `u ↦ (u, 1)`. -/
def crtLeftUnit {a b : ℕ} (hcop : a.Coprime b) : (ZMod a)ˣ →* (ZMod (a * b))ˣ :=
  (zmodCrtUnits hcop).symm.toMonoidHom.comp (MonoidHom.inl (ZMod a)ˣ (ZMod b)ˣ)

/-- Chinese remainder evaluation of `crtLeftUnit hcop u` yields `(u, 1)`. -/
theorem zmodCrtUnits_crtLeftUnit {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod a)ˣ) :
    zmodCrtUnits hcop (crtLeftUnit hcop u) = (u, 1) :=
  (zmodCrtUnits hcop).apply_symm_apply (u, 1)

/-- Multiplicativity of `crtLeftUnit hcop`. -/
theorem crtLeftUnit_mul {a b : ℕ} (hcop : a.Coprime b) (u₁ u₂ : (ZMod a)ˣ) :
    crtLeftUnit hcop (u₁ * u₂) = crtLeftUnit hcop u₁ * crtLeftUnit hcop u₂ :=
  map_mul (crtLeftUnit hcop) u₁ u₂

/-- Power compatibility of `crtLeftUnit hcop`. -/
theorem crtLeftUnit_pow {a b : ℕ} (hcop : a.Coprime b) (u : (ZMod a)ˣ) (k : ℕ) :
    crtLeftUnit hcop (u ^ k) = crtLeftUnit hcop u ^ k :=
  map_pow (crtLeftUnit hcop) u k

/-- If `u ≡ 1 (mod p ^ d)` (`d ≤ a`), then `crtLeftUnit hcop u` fixes every element `z` with
`pPartExp hp hcop z ≤ d`. -/
theorem zmodMulAutHom_crtLeftUnit_eq_self_of_le {p a R d : ℕ}
    (hp : p.Prime) (hcop : (p ^ a).Coprime R) (hd : d ≤ a)
    {u : (ZMod (p ^ a))ˣ} (hu : ZMod.unitsMap (pow_dvd_pow p hd) u = 1)
    {z : Multiplicative (ZMod (p ^ a * R))} (hz : pPartExp hp hcop z ≤ d) :
    zmodMulAutHom (p ^ a * R) (crtLeftUnit hcop u) z = z := by
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  apply (zmodProdMulEquiv hcop).injective
  rw [zmodProdMulEquiv_zmodMulAutHom, zmodCrtUnits_crtLeftUnit, map_one]
  refine Prod.ext ?_ rfl
  dsimp only
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [(pPartExp_eq_zero_iff hp hcop z).mp (Nat.le_zero.mp hz), map_one]
  · have hpd_ne1 : p ^ d ≠ 1 := (one_lt_pow₀ hp.one_lt hd0).ne'
    have hpow1 := (pPartExp_le_iff hp hcop z d).mp hz
    rw [zmodMulAutHom_eq_pow_unitsMap (pow_dvd_pow p hd) u hpow1, hu, Units.val_one,
      ZMod.val_one'' hpd_ne1, pow_one]

/-- If `K ∈ 𝒯.superclasses` contains some `z₀` with `pPartExp hp hcop z₀ ≤ d`, then every `u` in
`ker (ZMod.unitsMap (p ^ d ∣ p ^ a))` lifts via `crtLeftUnit hcop` into `zmodSetStab K`. -/
theorem crtLeftUnit_mem_zmodSetStab_of_exists_le {p a R d : ℕ} [NeZero (p ^ a * R)]
    (hp : p.Prime) (hcop : (p ^ a).Coprime R) (hd : d ≤ a)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ a * R)))}
    {K : Set (Multiplicative (ZMod (p ^ a * R)))} (hK : K ∈ 𝒯.superclasses)
    {z₀ : Multiplicative (ZMod (p ^ a * R))} (hz₀K : z₀ ∈ K) (hz₀ : pPartExp hp hcop z₀ ≤ d)
    {u : (ZMod (p ^ a))ˣ} (hu : ZMod.unitsMap (pow_dvd_pow p hd) u = 1) :
    crtLeftUnit hcop u ∈ zmodSetStab K := by
  rw [mem_zmodSetStab_iff]
  have hfix := zmodMulAutHom_crtLeftUnit_eq_self_of_le hp hcop hd hu hz₀
  exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
    (image_zmodMulAutHom_mem_superclasses hK _) ⟨z₀, hz₀K, hfix⟩ hK hz₀K

private theorem coprime_one_add_mul_prime_pow {p a k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (s : ℕ) :
    (1 + s * p ^ k).Coprime (p ^ a) := by
  refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one ?_).symm.pow_right a
  have hp_pow : p ∣ s * p ^ k := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) s
  rwa [Nat.dvd_add_left hp_pow] at hd

/-- The unit `1 + p ^ (c - 1)` in `(ZMod (p ^ a))ˣ` (`2 ≤ c`). -/
def primePowShiftUnit {p a : ℕ} (hp : p.Prime) {c : ℕ} (hc2 : 2 ≤ c) :
    (ZMod (p ^ a))ˣ :=
  ZMod.unitOfCoprime (1 + p ^ (c - 1))
    (by simpa using coprime_one_add_mul_prime_pow (a := a) hp (by omega : 1 ≤ c - 1) 1)

/-- Reduction of `primePowShiftUnit hp hc2` modulo `p ^ c` (`c ≤ a`) equals
`primePowKerGen p c hp hc2`. -/
@[simp]
theorem primePowShiftUnit_unitsMap_eq {p a c : ℕ} (hp : p.Prime) (hc2 : 2 ≤ c) (hca : c ≤ a) :
    ZMod.unitsMap (pow_dvd_pow p hca) (primePowShiftUnit (a := a) hp hc2) =
      primePowKerGen p c hp hc2 := by
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val, primePowKerGen_val]
  have hlt : 1 + p ^ (c - 1) < p ^ a := by
    have hle_pow : p ^ (c - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hgt1 : 1 < p ^ (a - 1) := one_lt_pow₀ hp.one_lt (by omega)
    have hpa : p * p ^ (a - 1) = p ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    have hp2 := hp.two_le
    nlinarith
  have hval : ((primePowShiftUnit (a := a) hp hc2 : ZMod (p ^ a))).val = 1 + p ^ (c - 1) := by
    change ((1 + p ^ (c - 1) : ℕ) : ZMod (p ^ a)).val = _
    exact ZMod.val_natCast_of_lt hlt
  rw [hval]

/-- `primePowShiftUnit hp hc2` projects trivially to `(ZMod (p ^ (c - 1)))ˣ` when `c ≤ a`. -/
theorem primePowShiftUnit_proj_sub_one {p a c : ℕ} (hp : p.Prime) (hc2 : 2 ≤ c) (hca : c ≤ a) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_trans (Nat.sub_le c 1) hca))
      (primePowShiftUnit (a := a) hp hc2) = 1 := by
  rw [show ZMod.unitsMap (pow_dvd_pow p (Nat.le_trans (Nat.sub_le c 1) hca)) =
    (ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le c 1))).comp (ZMod.unitsMap (pow_dvd_pow p hca)) by
      rw [ZMod.unitsMap_comp],
    MonoidHom.comp_apply, primePowShiftUnit_unitsMap_eq hp hc2 hca, primePowKerGen_proj_eq_one]

/-- The `p`-th power of `primePowShiftUnit hp hc2` projects trivially to `(ZMod (p ^ c))ˣ` when
`c ≤ a`. -/
theorem primePowShiftUnit_pow_prime_proj {p a c : ℕ} (hp : p.Prime) (hc2 : 2 ≤ c) (hca : c ≤ a) :
    ZMod.unitsMap (pow_dvd_pow p hca) (primePowShiftUnit (a := a) hp hc2 ^ p) = 1 := by
  rw [map_pow, primePowShiftUnit_unitsMap_eq hp hc2 hca]
  exact (primePowKerGen_pow_eq_one_iff hp hc2).mpr (dvd_refl p)

private theorem pow_range_eq_zmodSubgroup {M d : ℕ} [NeZero M] (_hd0 : 0 < d) (hd : d ∣ M)
    {g : Multiplicative (ZMod M)} (hg : orderOf g = d) :
    (fun t : ℕ ↦ g ^ t) '' Set.Iio d =
      (zmodSubgroup M d : Set (Multiplicative (ZMod M))) := by
  have hg_pow : g ^ d = 1 := hg ▸ pow_orderOf_eq_one g
  have hsub : (fun t : ℕ ↦ g ^ t) '' Set.Iio d ⊆
      (zmodSubgroup M d : Set (Multiplicative (ZMod M))) := by
    rintro _ ⟨t, -, rfl⟩
    rw [SetLike.mem_coe, mem_zmodSubgroup_iff, ← pow_mul, mul_comm, pow_mul, hg_pow, one_pow]
  have himg_fin : (fun t : ℕ ↦ g ^ t) '' Set.Iio d =
      Set.range (fun i : Fin d ↦ g ^ i.val) := by
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  have hinj : Function.Injective (fun i : Fin d ↦ g ^ i.val) := fun i₁ i₂ heq ↦ by
    rw [pow_inj_mod, hg, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at heq
    exact Fin.ext heq
  have _ : Finite (Fin d) := Finite.of_fintype (Fin d)
  have hcard_img : Set.ncard ((fun t : ℕ ↦ g ^ t) '' Set.Iio d) = d := by
    rw [himg_fin, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_rhs : Set.ncard (zmodSubgroup M d : Set (Multiplicative (ZMod M))) = d := by
    rw [← Nat.card_coe_set_eq]
    exact card_zmodSubgroup hd
  exact Set.eq_of_subset_of_ncard_le hsub (hcard_rhs.symm ▸ hcard_img.ge)

/-- On an element `z` with `pPartExp hp hcop z = c` (`2 ≤ c ≤ a`), powers `t < p` of
`crtLeftUnit hcop (primePowShiftUnit hp hc2)` sweep out the coset `z * P_p`. -/
theorem crtShiftUnit_orbit_eq_coset {p a R c : ℕ} [NeZero R]
    (hp : p.Prime) (hc2 : 2 ≤ c) (hca : c ≤ a) (hcop : (p ^ a).Coprime R)
    {z : Multiplicative (ZMod (p ^ a * R))} (hz : pPartExp hp hcop z = c) :
    (fun t : ℕ ↦ zmodMulAutHom (p ^ a * R)
        (crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc2) ^ t) z) '' Set.Iio p =
      (fun h ↦ z * h) '' (zmodSubgroup (p ^ a * R) p : Set _) := by
  classical
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero (p ^ a * R) := inferInstance
  have ha1 : 1 ≤ a := by omega
  have hp_pa : p ∣ p ^ a := by simpa only [pow_one] using pow_dvd_pow p ha1
  let x₀ := (zmodProdMulEquiv hcop z).1
  have hx₀_ord : orderOf x₀ = p ^ c := hz ▸ orderOf_fst_eq_pow_pPartExp hp hcop z
  have hx₀_pow : x₀ ^ (p ^ c) = 1 := hx₀_ord ▸ pow_orderOf_eq_one x₀
  let h₀ : Multiplicative (ZMod (p ^ a)) := x₀ ^ (p ^ (c - 1))
  have hh₀_ord : orderOf h₀ = p := by
    dsimp only [h₀]
    rw [orderOf_pow', hx₀_ord, Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le c 1)),
      Nat.pow_div (Nat.sub_le c 1) hp.pos, show c - (c - 1) = 1 by omega, pow_one]
    exact pow_ne_zero (c - 1) hp.ne_zero
  have hact_t : ∀ t < p,
      zmodMulAutHom (p ^ a) (primePowShiftUnit (a := a) hp hc2 ^ t) x₀ = x₀ * h₀ ^ t := by
    intro t ht
    rw [zmodMulAutHom_eq_pow_unitsMap (pow_dvd_pow p hca) _ hx₀_pow, map_pow,
      primePowShiftUnit_unitsMap_eq hp hc2 hca]
    have hc_eq : (c - 1) + 1 = c := by omega
    have hpow_val : ((primePowKerGen p c hp hc2 ^ t : (ZMod (p ^ c))ˣ) : ZMod (p ^ c)) =
        ((1 + t * p ^ (c - 1) : ℕ) : ZMod (p ^ c)) := by
      rw [Units.val_pow_eq_pow_val, primePowKerGen_val]
      have h1 := one_add_prime_pow_pow_zmod_pure p (c - 1) t (by omega)
      rw [hc_eq] at h1
      calc (((1 + p ^ (c - 1) : ℕ) : ZMod (p ^ c)) ^ t)
          = ((1 + (p : ZMod (p ^ c)) ^ (c - 1)) ^ t) := by push_cast; rfl
        _ = 1 + (t : ZMod (p ^ c)) * (p : ZMod (p ^ c)) ^ (c - 1) := by simpa using h1
        _ = ((1 + t * p ^ (c - 1) : ℕ) : ZMod (p ^ c)) := by push_cast; rfl
    have hlt_pc : 1 + t * p ^ (c - 1) < p ^ c := by
      have hgt1 : 1 < p ^ (c - 1) := one_lt_pow₀ hp.one_lt (by omega)
      have hpc : p * p ^ (c - 1) = p ^ c := by conv_rhs => rw [← hc_eq, pow_succ']
      have ht_le : t ≤ p - 1 := by omega
      have hmul_le : t * p ^ (c - 1) ≤ (p - 1) * p ^ (c - 1) :=
        Nat.mul_le_mul_right _ ht_le
      have hsub_mul : p ^ (c - 1) + (p - 1) * p ^ (c - 1) = p * p ^ (c - 1) := by
        have h1 : (1 + (p - 1)) * p ^ (c - 1) = p * p ^ (c - 1) := by
          congr 1; have := hp.pos; omega
        linarith
      linarith
    have _ : NeZero (p ^ c) := ⟨(pow_pos hp.pos c).ne'⟩
    rw [hpow_val, ZMod.val_natCast_of_lt hlt_pc, pow_add, pow_one, mul_comm t, pow_mul]
  have hsub_p_eq := pow_range_eq_zmodSubgroup hp.pos hp_pa hh₀_ord
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only
    let h_lift := (zmodProdMulEquiv hcop).symm (h₀ ^ t, 1)
    have hh_mem : h_lift ∈ zmodSubgroup (p ^ a * R) p := by
      rw [show zmodSubgroup (p ^ a * R) p = zmodSubgroup (p ^ a * R) (p * 1) by rw [mul_one],
        mem_zmodSubgroup_mul_iff_prod hcop hp_pa (one_dvd R)]
      simp only [h_lift, MulEquiv.apply_symm_apply]
      exact ⟨SetLike.mem_coe.mp (hsub_p_eq ▸ ⟨t, ht, rfl⟩), Subgroup.one_mem _⟩
    refine ⟨h_lift, hh_mem, ?_⟩
    apply (zmodProdMulEquiv hcop).injective
    rw [map_mul, MulEquiv.apply_symm_apply, ← crtLeftUnit_pow, zmodProdMulEquiv_zmodMulAutHom,
      zmodCrtUnits_crtLeftUnit, map_one, Prod.mul_def, mul_one, hact_t t ht]
    rfl
  · rintro _ ⟨h, hh, rfl⟩
    dsimp only
    have hh' : h ∈ zmodSubgroup (p ^ a * R) (p * 1) := by rwa [mul_one]
    have hh_prod := (mem_zmodSubgroup_mul_iff_prod hcop hp_pa (one_dvd R) h).mp hh'
    have hh_fst : (zmodProdMulEquiv hcop h).1 ∈ (fun t : ℕ ↦ h₀ ^ t) '' Set.Iio p :=
      hsub_p_eq.symm ▸ hh_prod.1
    obtain ⟨t, ht, ht_eq⟩ := hh_fst
    have hh_snd : (zmodProdMulEquiv hcop h).2 = 1 := by
      have h1 := (mem_zmodSubgroup_iff R 1 _).mp hh_prod.2
      rwa [pow_one] at h1
    refine ⟨t, ht, ?_⟩
    dsimp only
    apply (zmodProdMulEquiv hcop).injective
    rw [← crtLeftUnit_pow, zmodProdMulEquiv_zmodMulAutHom, zmodCrtUnits_crtLeftUnit,
      map_one, map_mul, Prod.mul_def, hh_snd, mul_one, ← ht_eq, hact_t t ht]
    rfl

/-- **Prime-power shift multiplier dichotomy**: for `2 ≤ c ≤ a` and
`v_c = crtLeftUnit hcop (primePowShiftUnit hp hc2)`:
1. if `v_c ∈ zmodSetStab K`, every `z ∈ K` with `pPartExp = c` has `z * P_p ⊆ K`;
2. if `v_c ∉ zmodSetStab K`, every `z ∈ K` has `c ≤ pPartExp z`, and every `z ∈ K` with
   `pPartExp = c` satisfies `K ∩ (z * P_p) = {z}`. -/
theorem crtShiftUnit_superclass_dichotomy {p a R c : ℕ} [NeZero (p ^ a * R)]
    (hp : p.Prime) (hc2 : 2 ≤ c) (hca : c ≤ a) (hcop : (p ^ a).Coprime R)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ a * R)))}
    {K : Set (Multiplicative (ZMod (p ^ a * R)))} (hK : K ∈ 𝒯.superclasses) :
    let v_c := crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc2)
    (v_c ∈ zmodSetStab K →
      ∀ z ∈ K, pPartExp hp hcop z = c →
        (fun h ↦ z * h) '' (zmodSubgroup (p ^ a * R) p : Set _) ⊆ K) ∧
    (v_c ∉ zmodSetStab K →
      (∀ z ∈ K, c ≤ pPartExp hp hcop z) ∧
      (∀ z ∈ K, pPartExp hp hcop z = c →
        K ∩ (fun h ↦ z * h) '' (zmodSubgroup (p ^ a * R) p : Set _) = {z})) := by
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero R := ⟨fun h ↦ NeZero.ne (p ^ a * R) (by simp [h])⟩
  let v_c := crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc2)
  refine ⟨fun hv_stab z hzK hzc ↦ ?_, fun hv_not ↦ ⟨fun z hzK ↦ ?_, fun z hzK hzc ↦ ?_⟩⟩
  · rw [← crtShiftUnit_orbit_eq_coset hp hc2 hca hcop hzc]
    rintro _ ⟨t, -, rfl⟩
    have hvt : v_c ^ t ∈ zmodSetStab K := (zmodSetStab K).pow_mem hv_stab t
    rw [← mem_zmodSetStab_iff.mp hvt]
    exact ⟨z, hzK, rfl⟩
  · by_contra hlt
    have hle : pPartExp hp hcop z ≤ c - 1 := by omega
    exact hv_not (crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop
      (Nat.le_trans (Nat.sub_le c 1) hca) hK hzK hle
      (primePowShiftUnit_proj_sub_one hp hc2 hca))
  · have hvp_stab : v_c ^ p ∈ zmodSetStab K := by
      dsimp only [v_c]
      rw [← crtLeftUnit_pow]
      exact crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop hca hK hzK hzc.le
        (primePowShiftUnit_pow_prime_proj hp hc2 hca)
    apply Set.Subset.antisymm
    · rw [← crtShiftUnit_orbit_eq_coset hp hc2 hca hcop hzc]
      rintro w ⟨hwK, t, ht, rfl⟩
      dsimp only at hwK ⊢
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [pow_zero, map_one]
        exact Set.mem_singleton z
      · exfalso
        have hvt_stab : v_c ^ t ∈ zmodSetStab K := by
          rw [mem_zmodSetStab_iff]
          exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
            (image_zmodMulAutHom_mem_superclasses hK _) ⟨z, hzK, rfl⟩ hK hwK
        have hcop_tp : t.Coprime p :=
          (hp.coprime_iff_not_dvd.mpr fun hd ↦
            absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd) (not_le.mpr ht)).symm
        have _ : NeZero p := ⟨hp.ne_zero⟩
        let s_u : (ZMod p)ˣ := (ZMod.unitOfCoprime t hcop_tp)⁻¹
        have hmod1 : (t * (s_u : ZMod p).val) % p = 1 := by
          have hm : (t : ZMod p) * (s_u : ZMod p) = 1 := by dsimp only [s_u]; simp
          have hv := congrArg ZMod.val hm
          rwa [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ZMod.val_one'' hp.ne_one] at hv
        have hts_eq : t * (s_u : ZMod p).val = 1 + p * ((t * (s_u : ZMod p).val) / p) := by
          have h := (Nat.mod_add_div (t * (s_u : ZMod p).val) p).symm
          rwa [hmod1] at h
        have hvts : v_c ^ (t * (s_u : ZMod p).val) ∈ zmodSetStab K := by
          rw [pow_mul]; exact (zmodSetStab K).pow_mem hvt_stab _
        rw [hts_eq, pow_add, pow_one, pow_mul] at hvts
        have hvpq : (v_c ^ p) ^ ((t * (s_u : ZMod p).val) / p) ∈ zmodSetStab K :=
          (zmodSetStab K).pow_mem hvp_stab _
        have hvc_in : v_c ∈ zmodSetStab K := by
          have h := (zmodSetStab K).mul_mem hvts ((zmodSetStab K).inv_mem hvpq)
          rwa [mul_inv_cancel_right] at h
        exact hv_not hvc_in
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ⟨hzK, 1, Subgroup.one_mem _, mul_one z⟩

/-- **Degree-two prime-power kernel transitivity**: when `3 ≤ c ≤ a` and `3 ≤ p ∨ 4 ≤ c`, any
element `z₁ ∈ (z₀ * C_{p^2}) \ (z₀ * P_p)` at level `pPartExp z₀ = c` is reached from `z₀` by a
lifted unit `crtLeftUnit hcop u₂` whose `p`-th power agrees modulo `p ^ c` with
`primePowShiftUnit ^ s` for some `s` with `¬ p ∣ s`. -/
theorem exists_crtKerTwo_unit_of_coset {p a R c : ℕ} [NeZero R]
    (hp : p.Prime) (hc3 : 3 ≤ c) (hca : c ≤ a) (hpc : 3 ≤ p ∨ 4 ≤ c)
    (hcop : (p ^ a).Coprime R)
    {z₀ z₁ : Multiplicative (ZMod (p ^ a * R))} (hz₀ : pPartExp hp hcop z₀ = c)
    (hz₁_p2 : z₁ ∈ (fun h ↦ z₀ * h) '' (zmodSubgroup (p ^ a * R) (p ^ 2) : Set _))
    (hz₁_not_p : z₁ ∉ (fun h ↦ z₀ * h) '' (zmodSubgroup (p ^ a * R) p : Set _)) :
    ∃ (s : ℕ) (u₂ : (ZMod (p ^ a))ˣ), ¬ p ∣ s ∧
      zmodMulAutHom (p ^ a * R) (crtLeftUnit hcop u₂) z₀ = z₁ ∧
      ZMod.unitsMap (pow_dvd_pow p hca) (u₂ ^ p) =
        ZMod.unitsMap (pow_dvd_pow p hca)
          (primePowShiftUnit (a := a) hp (by omega : 2 ≤ c) ^ s) := by
  classical
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero (p ^ a * R) := inferInstance
  rcases hz₁_p2 with ⟨h₂, hh₂_p2, rfl⟩
  have ha2 : 2 ≤ a := by omega
  have hh₂' : h₂ ∈ zmodSubgroup (p ^ a * R) (p ^ 2 * 1) := by rwa [mul_one]
  have hh₂_prod := (mem_zmodSubgroup_mul_iff_prod hcop (pow_dvd_pow p ha2) (one_dvd R) h₂).mp hh₂'
  have hh₂_snd : (zmodProdMulEquiv hcop h₂).2 = 1 := by
    have h1 := (mem_zmodSubgroup_iff R 1 _).mp hh₂_prod.2
    rwa [pow_one] at h1
  let x₀ := (zmodProdMulEquiv hcop z₀).1
  have hx₀_ord : orderOf x₀ = p ^ c := hz₀ ▸ orderOf_fst_eq_pow_pPartExp hp hcop z₀
  let g₂ : Multiplicative (ZMod (p ^ a)) := x₀ ^ (p ^ (c - 2))
  have hg₂_ord : orderOf g₂ = p ^ 2 := by
    dsimp only [g₂]
    rw [orderOf_pow', hx₀_ord, Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le c 2)),
      Nat.pow_div (Nat.sub_le c 2) hp.pos, show c - (c - 2) = 2 by omega]
    exact pow_ne_zero (c - 2) hp.ne_zero
  have hsub_p2 := pow_range_eq_zmodSubgroup (pow_pos hp.pos 2) (pow_dvd_pow p ha2) hg₂_ord
  have hh₂_in : (zmodProdMulEquiv hcop h₂).1 ∈ (fun s : ℕ ↦ g₂ ^ s) '' Set.Iio (p ^ 2) :=
    hsub_p2.symm ▸ hh₂_prod.1
  obtain ⟨s, hs_lt, hs_eq⟩ := hh₂_in
  have hs_lt' : s < p ^ 2 := hs_lt
  have hps_not : ¬ p ∣ s := fun ⟨q, hq⟩ ↦ hz₁_not_p <| by
    refine ⟨h₂, ?_, rfl⟩
    have hp_pa : p ∣ p ^ a := by simpa only [pow_one] using pow_dvd_pow p (by omega : 1 ≤ a)
    rw [SetLike.mem_coe,
      show zmodSubgroup (p ^ a * R) p = zmodSubgroup (p ^ a * R) (p * 1) by rw [mul_one],
      mem_zmodSubgroup_mul_iff_prod hcop hp_pa (one_dvd R)]
    refine ⟨?_, by rw [mem_zmodSubgroup_iff, hh₂_snd, one_pow]⟩
    rw [mem_zmodSubgroup_iff, ← hs_eq]
    dsimp only
    have hg2_pow : g₂ ^ (p ^ 2) = 1 := hg₂_ord ▸ pow_orderOf_eq_one g₂
    rw [hq, ← pow_mul, show p * q * p = p ^ 2 * q by ring, pow_mul, hg2_pow, one_pow]
  let u₂ : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime (1 + s * p ^ (c - 2))
    (coprime_one_add_mul_prime_pow hp (by omega : 1 ≤ c - 2) s)
  have hlt_pa : 1 + s * p ^ (c - 2) < p ^ a := by
    have hgt1 : 1 < p ^ (c - 2) := one_lt_pow₀ hp.one_lt (by omega)
    have hs_le : s ≤ p ^ 2 - 1 := by omega
    have hmul_le : s * p ^ (c - 2) ≤ (p ^ 2 - 1) * p ^ (c - 2) :=
      Nat.mul_le_mul_right _ hs_le
    have hpc : p ^ 2 * p ^ (c - 2) = p ^ c := by
      rw [← pow_add, show 2 + (c - 2) = c by omega]
    have hpa : p ^ c ≤ p ^ a := Nat.pow_le_pow_right hp.pos hca
    have hsub_mul : p ^ (c - 2) + (p ^ 2 - 1) * p ^ (c - 2) = p ^ 2 * p ^ (c - 2) := by
      have h1 : (1 + (p ^ 2 - 1)) * p ^ (c - 2) = p ^ 2 * p ^ (c - 2) := by
        congr 1; have : 1 ≤ p ^ 2 := pow_pos hp.pos 2; omega
      linarith
    linarith
  have hu₂_val : (u₂ : ZMod (p ^ a)).val = 1 + s * p ^ (c - 2) :=
    ZMod.val_natCast_of_lt hlt_pa
  refine ⟨s, u₂, hps_not, ?_, ?_⟩
  · apply (zmodProdMulEquiv hcop).injective
    rw [zmodProdMulEquiv_zmodMulAutHom, zmodCrtUnits_crtLeftUnit, map_one,
      map_mul, Prod.mul_def, hh₂_snd, mul_one]
    refine Prod.ext ?_ rfl
    dsimp only at hs_eq ⊢
    rw [zmodMulAutHom_eq_pow, hu₂_val, pow_add, pow_one, mul_comm s, pow_mul, hs_eq]
  · apply Units.ext
    rw [map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ZMod.unitsMap_val, ZMod.cast_eq_val, hu₂_val,
      primePowShiftUnit_unitsMap_eq hp (by omega : 2 ≤ c) hca, primePowKerGen_val]
    have lhs_eq := one_add_mul_prime_pow_pow_prime hp (by omega : 1 ≤ c - 2)
      (by omega : 3 ≤ p ∨ 2 ≤ c - 2) (show p ^ ((c - 2) + 2) = p ^ c by congr 1; omega) s
    rw [show (c - 2) + 1 = c - 1 by omega] at lhs_eq
    have rhs_eq := one_add_prime_pow_pow_zmod_pure p (c - 1) s (by omega)
    rw [show (c - 1) + 1 = c by omega] at rhs_eq
    rw [lhs_eq]
    symm
    calc (((1 + p ^ (c - 1) : ℕ) : ZMod (p ^ c)) ^ s)
        = ((1 + (p : ZMod (p ^ c)) ^ (c - 1)) ^ s) := by push_cast; rfl
      _ = 1 + (s : ZMod (p ^ c)) * (p : ZMod (p ^ c)) ^ (c - 1) := by simpa using rhs_eq
      _ = ((1 + s * p ^ (c - 1) : ℕ) : ZMod (p ^ c)) := by push_cast; rfl

/-! ### 4. Impossibility of `M₁ ≤ radSubgroup (pPowFlat p K₀)` Above Exponent `v₁ + 1` -/

/-- For a composite `𝒯`-supernormal subgroup `M₁` of cardinality `m₁ = p ^ v₁ * m₁'`
(`1 ≤ v₁`, `2 ≤ m₁ / p`, `m₁' ∣ R`, `p ∤ m₁'`) whose punctured set `M₁ \ {1}` is a superclass,
if a superclass `K₀` fails `P_p ≤ radSubgroup K₀` and contains an element of `p`-part exponent
at least `v₁ + 1`, then `¬ M₁ ≤ radSubgroup (pPowFlat p K₀)`. -/
theorem not_radSubgroup_pPowFlat_of_prime_dvd {p a R m₁ v₁ m₁' : ℕ}
    [NeZero (p ^ a * R)]
    (hp : p.Prime) (ha1 : 1 ≤ a) (hcop : (p ^ a).Coprime R)
    (_hm₁4 : 4 ≤ m₁) (hv₁1 : 1 ≤ v₁) (hv₁_a : v₁ ≤ a) (hm₁'_R : m₁' ∣ R)
    (hpm₁' : ¬ p ∣ m₁') (hm₁_eq : p ^ v₁ * m₁' = m₁) (hk2 : 2 ≤ m₁ / p)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ a * R)))}
    (hM₁_sup : 𝒯.IsSupernormal (zmodSubgroup (p ^ a * R) m₁))
    (hS_mem : ((zmodSubgroup (p ^ a * R) m₁ : Set _) \ {1}) ∈ 𝒯.superclasses)
    {K₀ : Set (Multiplicative (ZMod (p ^ a * R)))} (hK₀ : K₀ ∈ 𝒯.superclasses)
    (hP_not_rad : ¬ zmodSubgroup (p ^ a * R) p ≤ radSubgroup K₀)
    (hc_max_ge : ∃ z ∈ K₀, v₁ + 1 ≤ pPartExp hp hcop z) :
    ¬ zmodSubgroup (p ^ a * R) m₁ ≤ radSubgroup (pPowFlat p K₀) := by
  classical
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero R := ⟨fun h ↦ NeZero.ne (p ^ a * R) (by simp [h])⟩
  intro hM₁_rad_F
  let n := p ^ a * R
  let C_n := Multiplicative (ZMod n)
  let M₁ := zmodSubgroup n m₁
  let P := zmodSubgroup n p
  let S : Set C_n := (M₁ : Set C_n) \ {1}
  let F := pPowFlat p K₀
  have hp_pa : p ∣ p ^ a := by simpa only [pow_one] using pow_dvd_pow p ha1
  have hp_n : p ∣ n := dvd_mul_of_dvd_left hp_pa R
  have hm₁_n : m₁ ∣ n := hm₁_eq ▸ Nat.mul_dvd_mul (pow_dvd_pow p hv₁_a) hm₁'_R
  have hp_pv₁ : p ∣ p ^ v₁ := by simpa only [pow_one] using pow_dvd_pow p hv₁1
  have hp_m₁ : p ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_left hp_pv₁ m₁'
  have hPM₁ : P ≤ M₁ := fun w hw ↦ by
    dsimp only [P, M₁] at hw ⊢
    obtain ⟨t, rfl⟩ := hp_m₁
    rw [mem_zmodSubgroup_iff, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
  have hP_card : Nat.card P = p := card_zmodSubgroup hp_n
  have hM₁_card : Nat.card M₁ = m₁ := card_zmodSubgroup hm₁_n
  have hF_ne : F.Nonempty := Set.ne_empty_iff_nonempty.mp fun hem ↦
    hP_not_rad ((pPowFlat_eq_empty_iff_le_radSubgroup hp hP_card
      (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K₀).mp hem)
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  have hK₀_fne : (K₀.toFinset.image (pPartExp hp hcop)).Nonempty := by
    obtain ⟨z, hz⟩ := 𝒯.nonempty_of_mem_superclasses hK₀
    exact ⟨pPartExp hp hcop z, Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hz)⟩
  set c_min := (K₀.toFinset.image (pPartExp hp hcop)).min' hK₀_fne
  set c_max := (K₀.toFinset.image (pPartExp hp hcop)).max' hK₀_fne
  obtain ⟨z_min, hz_min_f, hc_min_raw⟩ :=
    Finset.mem_image.mp ((K₀.toFinset.image (pPartExp hp hcop)).min'_mem hK₀_fne)
  obtain ⟨z_max, hz_max_f, hc_max_raw⟩ :=
    Finset.mem_image.mp ((K₀.toFinset.image (pPartExp hp hcop)).max'_mem hK₀_fne)
  have hc_min_eq : pPartExp hp hcop z_min = c_min := hc_min_raw
  have hc_max_eq : pPartExp hp hcop z_max = c_max := hc_max_raw
  have hz_minK : z_min ∈ K₀ := Set.mem_toFinset.mp hz_min_f
  have hz_maxK : z_max ∈ K₀ := Set.mem_toFinset.mp hz_max_f
  have hc_bounds : ∀ z ∈ K₀, c_min ≤ pPartExp hp hcop z ∧ pPartExp hp hcop z ≤ c_max :=
    fun z hz ↦ ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hz)),
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hz))⟩
  have hc_max_v₁ : v₁ + 1 ≤ c_max := by
    obtain ⟨z, hzK, hzv⟩ := hc_max_ge
    exact hzv.trans (hc_bounds z hzK).2
  have hc_max_a : c_max ≤ a := hc_max_eq ▸ pPartExp_le hp hcop z_max
  have hc_max2 : 2 ≤ c_max := by omega
  have hM₁_exp_le : ∀ m ∈ M₁, pPartExp hp hcop m ≤ v₁ := fun m hm ↦ by
    have hm' : m ∈ zmodSubgroup (p ^ a * R) (p ^ v₁ * m₁') := hm₁_eq.symm ▸ hm
    have hprod := (mem_zmodSubgroup_mul_iff_prod hcop (pow_dvd_pow p hv₁_a) hm₁'_R m).mp hm'
    exact (pPartExp_le_iff hp hcop m v₁).mpr ((mem_zmodSubgroup_iff _ _ _).mp hprod.1)
  have hc_min_le_max : c_min ≤ c_max := hc_min_eq ▸ (hc_bounds z_min hz_minK).2
  -- Dichotomy `c_min = c_max` vs `c_min < c_max`:
  rcases eq_or_lt_of_le hc_min_le_max with hc_eq_all | hc_lt
  · -- Case 1: every `z ∈ K₀` has `pPartExp z = c_max`:
    have hall_c : ∀ z ∈ K₀, pPartExp hp hcop z = c_max := fun z hz ↦
      le_antisymm (hc_bounds z hz).2 (hc_eq_all ▸ (hc_bounds z hz).1)
    have hdich := crtShiftUnit_superclass_dichotomy hp hc_max2 hc_max_a hcop hK₀
    let v_max := crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc_max2)
    have hv_not : v_max ∉ zmodSetStab K₀ := fun hv_in ↦ hP_not_rad <| fun h hhP ↦
      mem_radSubgroup_iff.mpr fun z hzK ↦ hdich.1 hv_in z hzK (hall_c z hzK) ⟨h, hhP, rfl⟩
    have hsingleP : ∀ z ∈ K₀, K₀ ∩ (fun h ↦ z * h) '' (P : Set C_n) = {z} :=
      fun z hz ↦ (hdich.2 hv_not).2 z hz (hall_c z hz)
    -- Hence `(setSum ℂ K₀⁻¹ * setSum ℂ K₀).coeff = 0` on `P \ {1} ⊆ S`, so `s_{K₀} = 1`:
    let W := setSum ℂ K₀⁻¹ * setSum ℂ K₀
    have hW_mem : W ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
        (Submodule.subset_span ⟨K₀⁻¹, inv_mem_superclasses hK₀, rfl⟩) _
        (Submodule.subset_span ⟨K₀, hK₀, rfl⟩)
    let g_P := zmodLayerGen n p
    have hgP_ord : orderOf g_P = p :=
      mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hp_n)
    have hgP_P : g_P ∈ P := by
      dsimp only [P]; rw [mem_zmodSubgroup_iff, ← hgP_ord, pow_orderOf_eq_one]
    have hgP_ne1 : g_P ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hgP_ord; exact hp.ne_one hgP_ord.symm
    have hW_gP : W.coeff g_P = 0 := by
      by_contra hne
      obtain ⟨u, hu, z₂, hz₂K, huz⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero hne
      have hz₁K : u⁻¹ ∈ K₀ := Set.mem_inv.mp hu
      have hz₂_in : z₂ ∈ K₀ ∩ (fun h ↦ u⁻¹ * h) '' (P : Set C_n) :=
        ⟨hz₂K, g_P, hgP_P, by rw [← huz]; group⟩
      have heq : z₂ = u⁻¹ := Set.mem_singleton_iff.mp (hsingleP u⁻¹ hz₁K ▸ hz₂_in)
      rw [heq, mul_inv_cancel] at huz
      exact hgP_ne1 huz.symm
    have hs_one : ∀ z : C_n, Set.ncard (K₀ ∩ (fun h ↦ z * h) '' (M₁ : Set C_n)) ≤ 1 := by
      intro z
      refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {x₁ x₂} hx₁ hx₂ ↦ ?_
      by_contra hne
      have hdiff_S : x₁⁻¹ * x₂ ∈ S := by
        rcases hx₁.2 with ⟨m₁', hm₁', rfl⟩
        rcases hx₂.2 with ⟨m₂', hm₂', rfl⟩
        refine ⟨?_, fun h1 ↦ hne (inv_mul_eq_one.mp h1)⟩
        have h1 : (z * m₁')⁻¹ * (z * m₂') = m₁'⁻¹ * m₂' := by group
        rw [h1]; exact M₁.mul_mem (M₁.inv_mem hm₁') hm₂'
      have hW_diff : W.coeff (x₁⁻¹ * x₂) ≠ 0 :=
        coeff_setSum_mul_ne_zero_of_mem (Set.inv_mem_inv.mpr hx₁.1) hx₂.1
      have hEq := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hW_mem S hS_mem
        (x₁⁻¹ * x₂) hdiff_S g_P ⟨hPM₁ hgP_P, hgP_ne1⟩
      exact hW_diff (hEq.trans hW_gP)
    -- `z_max ^ p ∈ F`, so `(z_max ^ p) * M₁ ⊆ F`, giving `m₁ ≤ p`:
    have hz_max_F : z_max ^ p ∈ F :=
      (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
        (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K₀ z_max).mpr
        ⟨by rw [hsingleP z_max hz_maxK, Set.ncard_singleton]; exact zero_lt_one,
         by rw [hsingleP z_max hz_maxK, Set.ncard_singleton]; exact hp.one_lt⟩
    have hcos_F : (fun h ↦ z_max ^ p * h) '' (M₁ : Set C_n) ⊆ F := by
      rintro _ ⟨h, hhM, rfl⟩
      exact mem_radSubgroup_iff.mp (hM₁_rad_F hhM) (z_max ^ p) hz_max_F
    have hv₁_lt_a : v₁ + 1 ≤ a := le_trans hc_max_v₁ hc_max_a
    have hpm₁_n : p * m₁ ∣ n := by
      have h1 : p * m₁ = p ^ (v₁ + 1) * m₁' := by rw [← hm₁_eq]; ring
      rw [h1]
      exact Nat.mul_dvd_mul (pow_dvd_pow p hv₁_lt_a) hm₁'_R
    let H_pm := zmodSubgroup n (p * m₁)
    have hM₁_Hpm : M₁ ≤ H_pm := fun w hw ↦ by
      dsimp only [M₁, H_pm] at hw ⊢
      rw [mem_zmodSubgroup_iff, mul_comm, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hw, one_pow]
    let B := K₀ ∩ (fun h ↦ z_max * h) '' (H_pm : Set C_n)
    have hm₁_le_B : m₁ ≤ Set.ncard B := by
      have hsub_pow : (fun h ↦ z_max ^ p * h) '' (M₁ : Set C_n) ⊆ (fun w ↦ w ^ p) '' B := by
        rintro _ ⟨h, hhM, rfl⟩
        obtain ⟨w, hwK, hwp⟩ :=
          pPowFlat_subset_pow p K₀ (hcos_F ⟨h, hhM, rfl⟩)
        dsimp only at hwp
        refine ⟨w, ⟨hwK, z_max⁻¹ * w, ?_, by group⟩, hwp⟩
        dsimp only [H_pm]
        rw [SetLike.mem_coe, mem_zmodSubgroup_iff, pow_mul, mul_pow, inv_pow, hwp]
        have h1 : (z_max ^ p)⁻¹ * (z_max ^ p * h) = h := by group
        rw [h1]; exact (mem_zmodSubgroup_iff _ _ _).mp hhM
      have hc1 : Set.ncard ((fun h ↦ z_max ^ p * h) '' (M₁ : Set C_n)) = m₁ :=
        (Set.ncard_image_of_injective _ (mul_right_injective _)).trans
          ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans hM₁_card)
      exact hc1 ▸ (Set.ncard_le_ncard hsub_pow).trans (Set.ncard_image_le (Set.toFinite B))
    -- Double-count `(h, w) ∈ H_pm × B` with `w ∈ (z_max * h) * M₁`:
    let _ : Fintype H_pm := Fintype.ofFinite H_pm
    let _ : Fintype B := Fintype.ofFinite B
    have hB_card_eq : B.toFinset.card = Set.ncard B := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hHpm_card : (H_pm : Set C_n).toFinset.card = p * m₁ := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Nat.card_coe_set_eq (H_pm : Set C_n)).symm.trans (card_zmodSubgroup hpm₁_n)
    have hB_mul_le : m₁ * Set.ncard B ≤ p * m₁ := by
      rw [← hB_card_eq]
      have lhs_eq : ∑ w ∈ B.toFinset,
          ∑ h ∈ (H_pm : Set C_n).toFinset,
            (if w ∈ (fun m ↦ (z_max * h) * m) '' (M₁ : Set C_n) then 1 else 0) =
          m₁ * B.toFinset.card := by
        have hw_cnt : ∀ w ∈ B.toFinset,
            ∑ h ∈ (H_pm : Set C_n).toFinset,
              (if w ∈ (fun m ↦ (z_max * h) * m) '' (M₁ : Set C_n) then 1 else 0) = m₁ := by
          intro w hw
          rcases (Set.mem_toFinset.mp hw).2 with ⟨hw_pm, hhw_pm, rfl⟩
          have hiff : ∀ h : C_n,
              (z_max * hw_pm ∈ (fun m ↦ (z_max * h) * m) '' (M₁ : Set C_n)) ↔
                h ∈ (fun m ↦ hw_pm * m) '' (M₁ : Set C_n) := fun h ↦ by
            constructor
            · rintro ⟨m, hm, heq⟩
              dsimp only at heq
              refine ⟨m⁻¹, M₁.inv_mem hm, ?_⟩
              dsimp only
              exact mul_left_cancel (a := z_max) (by
                calc z_max * (hw_pm * m⁻¹) = (z_max * hw_pm) * m⁻¹ := by group
                  _ = ((z_max * h) * m) * m⁻¹ := by rw [← heq]
                  _ = z_max * h := by group)
            · rintro ⟨m, hm, rfl⟩
              refine ⟨m⁻¹, M₁.inv_mem hm, ?_⟩
              dsimp only
              group
          simp_rw [hiff, ← Finset.card_filter]
          let C_hw := (fun m ↦ hw_pm * m) '' (M₁ : Set C_n)
          let _ : Fintype C_hw := Fintype.ofFinite C_hw
          have hsub_hw : C_hw ⊆ (H_pm : Set C_n) := by
            rintro _ ⟨m, hm, rfl⟩; exact H_pm.mul_mem hhw_pm (hM₁_Hpm hm)
          have hf_eq : (H_pm : Set C_n).toFinset.filter (· ∈ C_hw) = C_hw.toFinset := by
            ext h; simp only [Finset.mem_filter, Set.mem_toFinset]
            exact ⟨fun ⟨_, hh⟩ ↦ hh, fun hh ↦ ⟨hsub_hw hh, hh⟩⟩
          rw [hf_eq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          exact (Set.ncard_image_of_injective _ (mul_right_injective _)).trans
            ((Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans hM₁_card)
        rw [Finset.sum_congr rfl hw_cnt, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← lhs_eq, Finset.sum_comm]
      have hh_le : ∀ h ∈ (H_pm : Set C_n).toFinset,
          ∑ w ∈ B.toFinset,
            (if w ∈ (fun m ↦ (z_max * h) * m) '' (M₁ : Set C_n) then 1 else 0) ≤ 1 := by
        intro h _
        rw [← Finset.card_filter]
        let C_h := K₀ ∩ (fun m ↦ (z_max * h) * m) '' (M₁ : Set C_n)
        let _ : Fintype C_h := Fintype.ofFinite C_h
        have hsub_f : B.toFinset.filter
            (fun w ↦ w ∈ (fun m ↦ (z_max * h) * m) '' (M₁ : Set C_n)) ⊆ C_h.toFinset := by
          intro w hw
          obtain ⟨hwB, hwm⟩ := Finset.mem_filter.mp hw
          exact Set.mem_toFinset.mpr ⟨(Set.mem_toFinset.mp hwB).1, hwm⟩
        refine (Finset.card_le_card hsub_f).trans ?_
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact hs_one _
      refine (Finset.sum_le_sum hh_le).trans ?_
      rw [Finset.sum_const, hHpm_card, smul_eq_mul, mul_one]
    have hk_mul : (m₁ / p) * p = m₁ := Nat.div_mul_cancel hp_m₁
    have hm₁_pos : 0 < m₁ := by nlinarith [hp.two_le]
    have hB_le_p : Set.ncard B ≤ p := by nlinarith
    have hm₁_le_p : m₁ ≤ p := hm₁_le_B.trans hB_le_p
    nlinarith [hp.two_le]
  · -- Case 2: `c_min < c_max`. Any `z ∈ K₀` with `pPartExp z > max c_min 1` has `z * P ⊆ K₀`:
    have hhi_coset : ∀ z ∈ K₀, max c_min 1 < pPartExp hp hcop z →
        (fun h ↦ z * h) '' (P : Set C_n) ⊆ K₀ ∧ z ^ p ∉ F := by
      intro z hzK hgt
      set c₁ := pPartExp hp hcop z
      have hc₁2 : 2 ≤ c₁ := by omega
      have hc₁_a : c₁ ≤ a := pPartExp_le hp hcop z
      have hc_min_le : pPartExp hp hcop z_min ≤ c₁ - 1 := by omega
      have hv_in : crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc₁2) ∈ zmodSetStab K₀ :=
        crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop
          (Nat.le_trans (Nat.sub_le c₁ 1) hc₁_a) hK₀ hz_minK hc_min_le
          (primePowShiftUnit_proj_sub_one hp hc₁2 hc₁_a)
      have hsub := (crtShiftUnit_superclass_dichotomy hp hc₁2 hc₁_a hcop hK₀).1 hv_in z hzK rfl
      refine ⟨hsub, fun hzF ↦ ?_⟩
      obtain ⟨_, hlt⟩ := (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
        (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K₀ z).mp hzF
      rw [Set.inter_eq_right.mpr hsub,
        (Set.ncard_image_of_injective _ (mul_right_injective z)).trans
          ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)] at hlt
      exact lt_irrefl p hlt
    have hF_exp_le : ∀ w ∈ F, pPartExp hp hcop w = c_min - 1 := fun w hwF ↦ by
      obtain ⟨z, hzK, rfl⟩ := pPowFlat_subset_pow p K₀ hwF
      have hle_max : pPartExp hp hcop z ≤ max c_min 1 := by
        by_contra hgt; exact (hhi_coset z hzK (not_le.mp hgt)).2 hwF
      have hge_min : c_min ≤ pPartExp hp hcop z := (hc_bounds z hzK).1
      rw [pPartExp_pow_prime]
      omega
    -- Subcase 2a: `c_min ≤ v₁ + 1`:
    by_cases hc_min_le_v1 : c_min ≤ v₁ + 1
    · obtain ⟨w₀, hw₀F⟩ := hF_ne
      have hw₀_exp : pPartExp hp hcop w₀ = c_min - 1 := hF_exp_le w₀ hw₀F
      rcases lt_or_eq_of_le (show c_min - 1 ≤ v₁ by omega) with hlt_v₁ | heq_v₁
      · -- Construct `m₀ ∈ M₁` with `pPartExp m₀ = v₁`:
        let x_v₁ := zmodLayerGen (p ^ a) (p ^ v₁)
        have hxv₁_ord : orderOf x_v₁ = p ^ v₁ :=
          mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer (pow_dvd_pow p hv₁_a))
        let m₀ := (zmodProdMulEquiv hcop).symm (x_v₁, 1)
        have hm₀_M₁ : m₀ ∈ M₁ := by
          change m₀ ∈ zmodSubgroup (p ^ a * R) m₁
          rw [← hm₁_eq, mem_zmodSubgroup_mul_iff_prod hcop (pow_dvd_pow p hv₁_a) hm₁'_R]
          simp only [m₀, MulEquiv.apply_symm_apply]
          exact ⟨by rw [mem_zmodSubgroup_iff, ← hxv₁_ord, pow_orderOf_eq_one],
            Subgroup.one_mem _⟩
        have hm₀_exp : pPartExp hp hcop m₀ = v₁ := by
          have h := orderOf_fst_eq_pow_pPartExp hp hcop m₀
          simp only [m₀, MulEquiv.apply_symm_apply, hxv₁_ord] at h
          exact Nat.pow_right_injective hp.one_lt h.symm
        have hwm_F : w₀ * m₀ ∈ F := mem_radSubgroup_iff.mp (hM₁_rad_F hm₀_M₁) w₀ hw₀F
        have hwm_exp := pPartExp_mul_eq_right_of_lt hp hcop
          (by rw [hw₀_exp, hm₀_exp]; exact hlt_v₁ : pPartExp hp hcop w₀ < pPartExp hp hcop m₀)
        rw [hF_exp_le _ hwm_F, hm₀_exp] at hwm_exp
        exact hlt_v₁.ne hwm_exp
      · -- `pPartExp w₀ = v₁ ≥ 1`: cancel `(zmodProdMulEquiv hcop w₀).1` inside `M₁`:
        let x_w := (zmodProdMulEquiv hcop w₀).1
        have hxw_pow : x_w ^ (p ^ v₁) = 1 :=
          (pPartExp_le_iff hp hcop w₀ v₁).mp (hw₀_exp.trans_le heq_v₁.le)
        let m_inv := (zmodProdMulEquiv hcop).symm (x_w⁻¹, 1)
        have hminv_M₁ : m_inv ∈ M₁ := by
          change m_inv ∈ zmodSubgroup (p ^ a * R) m₁
          rw [← hm₁_eq, mem_zmodSubgroup_mul_iff_prod hcop (pow_dvd_pow p hv₁_a) hm₁'_R]
          simp only [m_inv, MulEquiv.apply_symm_apply]
          exact ⟨by rw [mem_zmodSubgroup_iff, inv_pow, hxw_pow, inv_one], Subgroup.one_mem _⟩
        have hwm_F : w₀ * m_inv ∈ F := mem_radSubgroup_iff.mp (hM₁_rad_F hminv_M₁) w₀ hw₀F
        have hwm_zero : pPartExp hp hcop (w₀ * m_inv) = 0 := by
          rw [pPartExp_eq_zero_iff, map_mul, MulEquiv.apply_symm_apply, Prod.fst_mul,
            mul_inv_cancel]
        have hwm_v₁ := (hF_exp_le _ hwm_F).trans heq_v₁
        omega
    · -- Subcase 2b: `v₁ + 2 ≤ c_min < c_max`:
      have hc_min_ge : v₁ + 2 ≤ c_min := by omega
      have hc_min2 : 2 ≤ c_min := by omega
      have hc_min_a : c_min ≤ a := le_trans hc_lt.le hc_max_a
      let v₀ := crtLeftUnit hcop (primePowShiftUnit (a := a) hp hc_min2)
      have hv₀p_stab : v₀ ^ p ∈ zmodSetStab K₀ := by
        rw [← crtLeftUnit_pow]
        exact crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop hc_min_a hK₀ hz_minK
          hc_min_eq.le (primePowShiftUnit_pow_prime_proj hp hc_min2 hc_min_a)
      have hdich₀ := crtShiftUnit_superclass_dichotomy hp hc_min2 hc_min_a hcop hK₀
      have hv₀_not : v₀ ∉ zmodSetStab K₀ := fun hv₀_in ↦ by
        obtain ⟨w, hwF⟩ := hF_ne
        obtain ⟨z, hzK, rfl⟩ := pPowFlat_subset_pow p K₀ hwF
        rcases eq_or_lt_of_le (hc_bounds z hzK).1 with hzeq | hzgt
        · have hsub := hdich₀.1 hv₀_in z hzK hzeq.symm
          obtain ⟨_, hlt⟩ := (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
            (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K₀ z).mp hwF
          rw [Set.inter_eq_right.mpr hsub,
            (Set.ncard_image_of_injective _ (mul_right_injective z)).trans
              ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)] at hlt
          exact lt_irrefl p hlt
        · exact (hhi_coset z hzK (by omega)).2 hwF
      have hsingle_cmin : ∀ z ∈ K₀, pPartExp hp hcop z = c_min →
          K₀ ∩ (fun h ↦ z * h) '' (P : Set C_n) = {z} :=
        (hdich₀.2 hv₀_not).2
      have hz_min_F : z_min ^ p ∈ F :=
        (mem_pPowFlat_iff_of_prime_subgroup hp hP_card
          (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) K₀ z_min).mpr
          ⟨by rw [hsingle_cmin z_min hz_minK hc_min_eq, Set.ncard_singleton]; exact zero_lt_one,
           by rw [hsingle_cmin z_min hz_minK hc_min_eq, Set.ncard_singleton]; exact hp.one_lt⟩
      -- Every `m ∈ M₁` satisfies `Set.ncard (K₀ ∩ (z_min * m) * P) = 1`:
      have hm_cos_one : ∀ m ∈ M₁,
          Set.ncard (K₀ ∩ (fun h ↦ (z_min * m) * h) '' (P : Set C_n)) = 1 := by
        intro m hm
        have hmp_M₁ : m ^ p ∈ M₁ := M₁.pow_mem hm p
        have hprod_F : (z_min * m) ^ p ∈ F := by
          rw [mul_pow]
          exact mem_radSubgroup_iff.mp (hM₁_rad_F hmp_M₁) (z_min ^ p) hz_min_F
        obtain ⟨z₁, hz₁K, hz₁p⟩ := pPowFlat_subset_pow p K₀ hprod_F
        dsimp only at hz₁p
        have hdiffP : (z_min * m)⁻¹ * z₁ ∈ P := by
          dsimp only [P]
          rw [mem_zmodSubgroup_iff, mul_pow, inv_pow, hz₁p, inv_mul_cancel]
        have hz₁_in : z₁ ∈ K₀ ∩ (fun h ↦ (z_min * m) * h) '' (P : Set C_n) :=
          ⟨hz₁K, (z_min * m)⁻¹ * z₁, hdiffP, by group⟩
        have hz₁_exp : pPartExp hp hcop z₁ = c_min := by
          have hzm_exp : pPartExp hp hcop (z_min * m) = c_min := by
            rw [mul_comm]
            exact (pPartExp_mul_eq_right_of_lt hp hcop
              (lt_of_le_of_lt (hM₁_exp_le m hm) (by omega))).trans hc_min_eq
          have hh_le : pPartExp hp hcop ((z_min * m)⁻¹ * z₁) ≤ 1 := by
            have hh' : (z_min * m)⁻¹ * z₁ ∈ zmodSubgroup (p ^ a * R) (p * 1) := by
              rwa [mul_one]
            have hp1 := (mem_zmodSubgroup_mul_iff_prod hcop hp_pa (one_dvd R) _).mp hh'
            exact (pPartExp_le_iff hp hcop _ 1).mpr
              (by simpa using (mem_zmodSubgroup_iff _ _ _).mp hp1.1)
          have heq_z₁ : z₁ = (z_min * m) * ((z_min * m)⁻¹ * z₁) := by group
          rw [heq_z₁, mul_comm (z_min * m)]
          exact (pPartExp_mul_eq_right_of_lt hp hcop (by omega)).trans hzm_exp
        have hcos_eq : (fun h ↦ (z_min * m) * h) '' (P : Set C_n) =
            (fun h ↦ z₁ * h) '' (P : Set C_n) := by
          rcases hz₁_in.2 with ⟨h₀, hh₀, rfl⟩
          ext u; constructor
          · rintro ⟨h, hh, rfl⟩; exact ⟨h₀⁻¹ * h, P.mul_mem (P.inv_mem hh₀) hh, by group⟩
          · rintro ⟨h, hh, rfl⟩; exact ⟨h₀ * h, P.mul_mem hh₀ hh, by group⟩
        rw [hcos_eq, hsingle_cmin z₁ hz₁K hz₁_exp, Set.ncard_singleton]
      rcases eq_or_lt_of_le hv₁1 with hv₁_eq1 | hv₁_ge2
      · -- When `v₁ = 1`, double-counting gives `p * s_K = m₁ = p * m₁'`, whereas `p ∣ s_K`:
        subst hv₁_eq1
        rw [pow_one] at hm₁_eq
        let C_min := K₀ ∩ (fun h ↦ z_min * h) '' (M₁ : Set C_n)
        let C_max := K₀ ∩ (fun h ↦ z_max * h) '' (M₁ : Set C_n)
        have hs_eq_max : Set.ncard C_min = Set.ncard C_max :=
          card_inter_coset_eq_of_isSupernormal hM₁_sup hK₀ hz_minK hz_maxK
        -- Show `p * Set.ncard C_min = m₁`:
        let _ : Fintype M₁ := Fintype.ofFinite M₁
        let _ : Fintype C_min := Fintype.ofFinite C_min
        have hmul_cmin : p * Set.ncard C_min = m₁ := by
          have hC_card : C_min.toFinset.card = Set.ncard C_min := by
            rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hM_card : (M₁ : Set C_n).toFinset.card = m₁ := by
            rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            exact (Nat.card_coe_set_eq (M₁ : Set C_n)).symm.trans hM₁_card
          rw [← hC_card, ← hM_card]
          have rhs_eq : ∑ m ∈ (M₁ : Set C_n).toFinset,
              ∑ w ∈ C_min.toFinset,
                (if w ∈ (fun h ↦ (z_min * m) * h) '' (P : Set C_n) then 1 else 0) =
              (M₁ : Set C_n).toFinset.card := by
            have hm1 : ∀ m ∈ (M₁ : Set C_n).toFinset,
                ∑ w ∈ C_min.toFinset,
                  (if w ∈ (fun h ↦ (z_min * m) * h) '' (P : Set C_n) then 1 else 0) = 1 := by
              intro m hm
              have hmM := Set.mem_toFinset.mp hm
              rw [← Finset.card_filter]
              let D_m := K₀ ∩ (fun h ↦ (z_min * m) * h) '' (P : Set C_n)
              let _ : Fintype D_m := Fintype.ofFinite D_m
              have hf_eq : C_min.toFinset.filter
                  (fun w ↦ w ∈ (fun h ↦ (z_min * m) * h) '' (P : Set C_n)) = D_m.toFinset := by
                ext w
                simp only [Finset.mem_filter, Set.mem_toFinset, C_min, D_m, Set.mem_inter_iff]
                refine ⟨fun ⟨⟨hwK, _⟩, hwP⟩ ↦ ⟨hwK, hwP⟩, fun ⟨hwK, hwP⟩ ↦ ⟨⟨hwK, ?_⟩, hwP⟩⟩
                rcases hwP with ⟨h, hhP, rfl⟩
                exact ⟨m * h, M₁.mul_mem hmM (hPM₁ hhP), by group⟩
              rw [hf_eq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
              exact hm_cos_one m hmM
            rw [Finset.sum_congr rfl hm1, Finset.sum_const, smul_eq_mul, mul_one]
          rw [← rhs_eq, Finset.sum_comm]
          have hw_p : ∀ w ∈ C_min.toFinset,
              ∑ m ∈ (M₁ : Set C_n).toFinset,
                (if w ∈ (fun h ↦ (z_min * m) * h) '' (P : Set C_n) then 1 else 0) = p := by
            intro w hw
            rcases (Set.mem_toFinset.mp hw).2 with ⟨mw, hmw, rfl⟩
            have hiff : ∀ m : C_n,
                (z_min * mw ∈ (fun h ↦ (z_min * m) * h) '' (P : Set C_n)) ↔
                  m ∈ (fun h ↦ mw * h) '' (P : Set C_n) := fun m ↦ by
              constructor
              · rintro ⟨h, hh, heq⟩
                dsimp only at heq
                refine ⟨h⁻¹, P.inv_mem hh, ?_⟩
                dsimp only
                exact mul_left_cancel (a := z_min) (by
                  calc z_min * (mw * h⁻¹) = (z_min * mw) * h⁻¹ := by group
                    _ = ((z_min * m) * h) * h⁻¹ := by rw [← heq]
                    _ = z_min * m := by group)
              · rintro ⟨h, hh, rfl⟩
                refine ⟨h⁻¹, P.inv_mem hh, ?_⟩
                dsimp only
                group
            simp_rw [hiff, ← Finset.card_filter]
            let E_w := (fun h ↦ mw * h) '' (P : Set C_n)
            let _ : Fintype E_w := Fintype.ofFinite E_w
            have hf_eq : (M₁ : Set C_n).toFinset.filter (· ∈ E_w) = E_w.toFinset := by
              ext m; simp only [Finset.mem_filter, Set.mem_toFinset]
              refine ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨?_, hm⟩⟩
              rcases hm with ⟨h, hh, rfl⟩; exact M₁.mul_mem hmw (hPM₁ hh)
            rw [hf_eq, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            exact (Set.ncard_image_of_injective _ (mul_right_injective _)).trans
              ((Nat.card_coe_set_eq (P : Set C_n)).symm.trans hP_card)
          rw [Finset.sum_congr rfl hw_p, Finset.sum_const, smul_eq_mul, mul_comm]
        have hcmin_eq_m₁' : Set.ncard C_min = m₁' :=
          Nat.eq_of_mul_eq_mul_left hp.pos (hmul_cmin.trans hm₁_eq.symm)
        -- On `C_max`, `P` acts freely, forcing `p ∣ Set.ncard C_max = m₁'`:
        have hCmax_inv : ∀ w ∈ C_max, ∀ h ∈ P, w * h ∈ C_max := by
          rintro w ⟨hwK, mw, hmw, rfl⟩ h hhP
          have hw_exp : pPartExp hp hcop (z_max * mw) = c_max := by
            rw [mul_comm]
            exact (pPartExp_mul_eq_right_of_lt hp hcop
              (lt_of_le_of_lt (hM₁_exp_le mw hmw) (by omega))).trans hc_max_eq
          have hsub := (hhi_coset (z_max * mw) hwK (by omega)).1
          exact ⟨hsub ⟨h, hhP, rfl⟩, mw * h, M₁.mul_mem hmw (hPM₁ hhP), by group⟩
        have hp_dvd_m₁' : p ∣ m₁' := by
          have hdvd := card_subgroup_dvd_ncard_of_mul_mem P hCmax_inv
          rwa [hP_card, ← hs_eq_max, hcmin_eq_m₁'] at hdvd
        exact hpm₁' hp_dvd_m₁'
      · -- When `2 ≤ v₁`, `4 ≤ c_min`, and `exists_crtKerTwo_unit_of_coset` contradicts `hv₀_not`:
        have hc_min4 : 4 ≤ c_min := by omega
        have hp2_m₁ : p ^ 2 ∣ m₁ :=
          hm₁_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hv₁_ge2) m₁'
        have hp2_n : p ^ 2 ∣ n := dvd_trans hp2_m₁ hm₁_n
        let h₂ := zmodLayerGen n (p ^ 2)
        have hh₂_ord : orderOf h₂ = p ^ 2 :=
          mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hp2_n)
        have hh₂_p2 : h₂ ∈ zmodSubgroup n (p ^ 2) := by
          rw [mem_zmodSubgroup_iff, ← hh₂_ord, pow_orderOf_eq_one]
        have hh₂_M₁ : h₂ ∈ M₁ := by
          dsimp only [M₁]
          obtain ⟨t, rfl⟩ := hp2_m₁
          rw [mem_zmodSubgroup_iff, pow_mul,
            (mem_zmodSubgroup_iff _ _ _).mp hh₂_p2, one_pow]
        have hh₂_not_P : h₂ ∉ P := fun hhP ↦ by
          have hd := hh₂_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr
            ((mem_zmodSubgroup_iff _ _ _).mp hhP)
          have hle := Nat.le_of_dvd hp.pos hd
          nlinarith [hp.two_le]
        have hne_h₂ : (K₀ ∩ (fun h ↦ (z_min * h₂) * h) '' (P : Set C_n)).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (by rw [hm_cos_one h₂ hh₂_M₁]; exact zero_lt_one)
        obtain ⟨z₁, hz₁K, hp₀, hhp₀P, rfl⟩ := hne_h₂
        have hz₁_p2 : (z_min * h₂) * hp₀ ∈
            (fun h ↦ z_min * h) '' (zmodSubgroup n (p ^ 2) : Set C_n) := by
          refine ⟨h₂ * hp₀, Subgroup.mul_mem _ hh₂_p2 ?_, by group⟩
          rw [mem_zmodSubgroup_iff, sq, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hhp₀P, one_pow]
        have hz₁_not_p : (z_min * h₂) * hp₀ ∉
            (fun h ↦ z_min * h) '' (P : Set C_n) := by
          rintro ⟨hp₁, hhp₁P, heq⟩
          dsimp only at heq
          have hmul_eq : h₂ = hp₁ * hp₀⁻¹ :=
            mul_left_cancel (a := z_min) (by calc z_min * h₂ = z_min * h₂ * hp₀ * hp₀⁻¹ := by group
              _ = z_min * hp₁ * hp₀⁻¹ := by rw [heq]
              _ = z_min * (hp₁ * hp₀⁻¹) := by group)
          exact hh₂_not_P (hmul_eq ▸ P.mul_mem hhp₁P (P.inv_mem hhp₀P))
        obtain ⟨s, u₂, hps_not, hu₂_act, hu₂_pow_proj⟩ :=
          exists_crtKerTwo_unit_of_coset hp (by omega : 3 ≤ c_min) hc_min_a (Or.inr hc_min4) hcop
            hc_min_eq hz₁_p2 hz₁_not_p
        have hu₂_stab : crtLeftUnit hcop u₂ ∈ zmodSetStab K₀ := by
          rw [mem_zmodSetStab_iff]
          exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
            (image_zmodMulAutHom_mem_superclasses hK₀ _) ⟨z_min, hz_minK, hu₂_act⟩ hK₀ hz₁K
        have hu₂p_stab : crtLeftUnit hcop (u₂ ^ p) ∈ zmodSetStab K₀ := by
          rw [crtLeftUnit_pow]; exact (zmodSetStab K₀).pow_mem hu₂_stab p
        have hquot_proj : ZMod.unitsMap (pow_dvd_pow p hc_min_a)
            ((u₂ ^ p)⁻¹ * primePowShiftUnit (a := a) hp hc_min2 ^ s) = 1 := by
          rw [map_mul, map_inv, hu₂_pow_proj, inv_mul_cancel]
        have hquot_stab : crtLeftUnit hcop
            ((u₂ ^ p)⁻¹ * primePowShiftUnit (a := a) hp hc_min2 ^ s) ∈ zmodSetStab K₀ :=
          crtLeftUnit_mem_zmodSetStab_of_exists_le hp hcop hc_min_a hK₀ hz_minK hc_min_eq.le
            hquot_proj
        have hv₀s_stab : v₀ ^ s ∈ zmodSetStab K₀ := by
          dsimp only [v₀]
          rw [← crtLeftUnit_pow]
          have hmul := (zmodSetStab K₀).mul_mem hu₂p_stab hquot_stab
          rwa [← crtLeftUnit_mul, mul_inv_cancel_left] at hmul
        -- Combine `v₀ ^ s ∈ zmodSetStab K₀`, `v₀ ^ p ∈ zmodSetStab K₀`, and `¬ p ∣ s`:
        have hcop_sp : s.Coprime p := (hp.coprime_iff_not_dvd.mpr hps_not).symm
        have _ : NeZero p := ⟨hp.ne_zero⟩
        let t_u : (ZMod p)ˣ := (ZMod.unitOfCoprime s hcop_sp)⁻¹
        have hmod1 : (s * (t_u : ZMod p).val) % p = 1 := by
          have hm : (s : ZMod p) * (t_u : ZMod p) = 1 := by dsimp only [t_u]; simp
          have hv := congrArg ZMod.val hm
          rwa [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ZMod.val_one'' hp.ne_one] at hv
        have hst_eq : s * (t_u : ZMod p).val = 1 + p * ((s * (t_u : ZMod p).val) / p) := by
          have h := (Nat.mod_add_div (s * (t_u : ZMod p).val) p).symm
          rwa [hmod1] at h
        have hvst : v₀ ^ (s * (t_u : ZMod p).val) ∈ zmodSetStab K₀ := by
          rw [pow_mul]; exact (zmodSetStab K₀).pow_mem hv₀s_stab _
        rw [hst_eq, pow_add, pow_one, pow_mul] at hvst
        have hvpq : (v₀ ^ p) ^ ((s * (t_u : ZMod p).val) / p) ∈ zmodSetStab K₀ :=
          (zmodSetStab K₀).pow_mem hv₀p_stab _
        have hv₀_in : v₀ ∈ zmodSetStab K₀ := by
          have h := (zmodSetStab K₀).mul_mem hvst ((zmodSetStab K₀).inv_mem hvpq)
          rwa [mul_inv_cancel_right] at h
        exact hv₀_not hv₀_in

/-- Transport wrapper for `not_radSubgroup_pPowFlat_of_prime_dvd` phrased via a factorization
`p ^ a * R = n` and non-containment `¬ K₀ ⊆ zmodSubgroup n (p ^ v₁ * R)`. -/
theorem not_rad_pPowFlat_transport {n p a R m₁ v₁ m₁' : ℕ} [NeZero n]
    (hp : p.Prime) (ha1 : 1 ≤ a) (hR0 : 0 < R) (hN : p ^ a * R = n)
    (hcop : (p ^ a).Coprime R)
    (hm₁4 : 4 ≤ m₁) (hv₁1 : 1 ≤ v₁) (hv₁_a : v₁ ≤ a) (hm₁'_R : m₁' ∣ R)
    (hpm₁' : ¬ p ∣ m₁') (hm₁_eq : p ^ v₁ * m₁' = m₁) (hk2 : 2 ≤ m₁ / p)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hM₁_sup : 𝒯.IsSupernormal (zmodSubgroup n m₁))
    (hS_mem : ((zmodSubgroup n m₁ : Set _) \ {1}) ∈ 𝒯.superclasses)
    {K₀ : Set (Multiplicative (ZMod n))} (hK₀ : K₀ ∈ 𝒯.superclasses)
    (hP_not_rad : ¬ zmodSubgroup n p ≤ radSubgroup K₀)
    (hnot_sub : ¬ K₀ ⊆ (zmodSubgroup n (p ^ v₁ * R) : Set _)) :
    ¬ zmodSubgroup n m₁ ≤ radSubgroup (pPowFlat p K₀) := by
  subst hN
  have _ : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have _ : NeZero R := ⟨hR0.ne'⟩
  have hc_ge : ∃ z ∈ K₀, v₁ + 1 ≤ pPartExp hp hcop z := by
    by_contra hall_le
    push Not at hall_le
    apply hnot_sub
    intro z hzK
    rw [SetLike.mem_coe, mem_zmodSubgroup_mul_iff_prod hcop (pow_dvd_pow p hv₁_a) (dvd_refl R)]
    refine ⟨(mem_zmodSubgroup_iff _ _ _).mpr
      ((pPartExp_le_iff hp hcop z v₁).mp (by have := hall_le z hzK; omega)), ?_⟩
    rw [mem_zmodSubgroup_iff]
    have hc : Nat.card (Multiplicative (ZMod R)) = R := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    simpa [hc] using (pow_card_eq_one' (x := (zmodProdMulEquiv hcop z).2))
  exact not_radSubgroup_pPowFlat_of_prime_dvd hp ha1 hcop hm₁4 hv₁1 hv₁_a hm₁'_R hpm₁' hm₁_eq hk2
    hM₁_sup hS_mem hK₀ hP_not_rad hc_ge

/-! ### 5. Subgroup Restriction and Coprime Decomposition Helpers -/

/-- Pushing forward a supernormal subgroup of `𝒯.restrict M hM` along `M.subtype` yields a
`𝒯`-supernormal subgroup of `G`. -/
theorem isSupernormal_map_subtype_of_restrict {G : Type*} [CommGroup G] [Finite G]
    {𝒯 : SupercharacterTheory G} {M : Subgroup G} (hM : 𝒯.IsSupernormal M)
    {H : Subgroup M} (hH : (𝒯.restrict M hM).IsSupernormal H) :
    𝒯.IsSupernormal (H.map M.subtype) := by
  rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset] at hH ⊢
  intro C hC ⟨x, hxC, hxH⟩
  rcases Subgroup.mem_map.mp hxH with ⟨y, hyH, rfl⟩
  have hCM : C ⊆ (M : Set G) :=
    (SupercharacterTheory.subset_or_disjoint_of_isSupernormal hM hC).resolve_right
      (Set.not_disjoint_iff.mpr ⟨y.val, hxC, y.property⟩)
  have hpre_mem : (Subtype.val : M → G) ⁻¹' C ∈ (𝒯.restrict M hM).superclasses := by
    rw [SupercharacterTheory.restrict_superclasses_eq_preimage]
    exact ⟨C, ⟨hC, hCM⟩, rfl⟩
  have hpre_sub : (Subtype.val : M → G) ⁻¹' C ⊆ (H : Set M) :=
    hH _ hpre_mem ⟨y, hxC, hyH⟩
  intro z hzC
  exact ⟨⟨z, hCM hzC⟩, hpre_sub hzC, rfl⟩

/-- If `M₁` is a minimal nontrivial `𝒯`-supernormal subgroup of `C_n` (`𝒯 ≠ maximal`) whose
cardinality `m₁ ≥ 4` is composite, then `M₁ ≠ ⊤` and `M₁ \ {1}` is a superclass of `𝒯`. -/
theorem restrict_minimal_eq_maximal {n : ℕ} [NeZero n]
    [Nontrivial (Multiplicative (ZMod n))] (hn4 : 4 ≤ n) (hcomp_n : ¬ n.Prime)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n)))
    {M₁ : Subgroup (Multiplicative (ZMod n))} (hM₁ : 𝒯.IsSupernormal M₁) (_hM₁_bot : M₁ ≠ ⊥)
    (hmin : ∀ H : Subgroup (Multiplicative (ZMod n)), 𝒯.IsSupernormal H → H ≠ ⊥ → H ≤ M₁ → H = M₁)
    (hm₁4 : 4 ≤ Nat.card M₁) (hcomp_m₁ : ¬ (Nat.card M₁).Prime) :
    M₁ ≠ ⊤ ∧ ((M₁ : Set (Multiplicative (ZMod n))) \ {1}) ∈ 𝒯.superclasses := by
  let C_n := Multiplicative (ZMod n)
  have hM₁_top : M₁ ≠ ⊤ := fun htop ↦ by
    obtain ⟨H, hHb, hHt, hHs⟩ :=
      exists_proper_nontrivial_isSupernormal_of_composite hn4 hcomp_n 𝒯 h𝒯
    exact hHt (htop ▸ hmin H hHs hHb (htop.symm ▸ le_top))
  refine ⟨hM₁_top, ?_⟩
  obtain ⟨hm₁_dvd, hM₁_eq⟩ := eq_zmodSubgroup_card M₁
  set m₁ := Nat.card M₁
  let hnez_m₁ : NeZero m₁ := ⟨by omega⟩
  have hnt_M₁ : Nontrivial M₁ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let e_M₁ : Multiplicative (ZMod m₁) ≃* M₁ :=
    (zmodSubgroupMulEquiv hm₁_dvd).trans (MulEquiv.subgroupCongr hM₁_eq.symm)
  have hnt_zm₁ : Nontrivial (Multiplicative (ZMod m₁)) := by
    obtain ⟨⟨u₁, u₂, hu⟩⟩ := hnt_M₁
    exact ⟨⟨e_M₁.symm u₁, e_M₁.symm u₂, fun h ↦ hu (e_M₁.symm.injective h)⟩⟩
  let 𝒮 := (𝒯.restrict M₁ hM₁).map e_M₁.symm
  have hmap_cancel : 𝒮.map e_M₁ = 𝒯.restrict M₁ hM₁ := by
    have h := SupercharacterTheory.map_symm_map e_M₁.symm (𝒯.restrict M₁ hM₁)
    simpa only [MulEquiv.symm_symm] using h
  have h𝒮_max : 𝒮 = SupercharacterTheory.maximal (Multiplicative (ZMod m₁)) := by
    by_contra hne
    obtain ⟨H₀, hH₀b, hH₀t, hH₀s⟩ :=
      @exists_proper_nontrivial_isSupernormal_of_composite m₁ hnez_m₁ hnt_zm₁ hm₁4 hcomp_m₁ 𝒮 hne
    let H₁ : Subgroup M₁ := H₀.map (e_M₁ : Multiplicative (ZMod m₁) →* M₁)
    have hH₁_sup : (𝒯.restrict M₁ hM₁).IsSupernormal H₁ := by
      have h1 : (𝒮.map e_M₁).IsSupernormal H₁ :=
        (SupercharacterTheory.isSupernormal_map_iff e_M₁ 𝒮 H₀).mpr hH₀s
      rwa [hmap_cancel] at h1
    let H₂ : Subgroup C_n := H₁.map M₁.subtype
    have hH₂_sup : 𝒯.IsSupernormal H₂ := isSupernormal_map_subtype_of_restrict hM₁ hH₁_sup
    have hH₂_bot : H₂ ≠ ⊥ := fun hb ↦ hH₀b <| by
      rw [eq_bot_iff]
      intro x hx
      have hm : (e_M₁ x : C_n) ∈ H₂ := ⟨e_M₁ x, ⟨x, hx, rfl⟩, rfl⟩
      have h1_val : (e_M₁ x : C_n) = 1 := Subgroup.mem_bot.mp (hb ▸ hm)
      have h1 : e_M₁ x = 1 := Subtype.ext h1_val
      rw [← map_one e_M₁] at h1
      exact Subgroup.mem_bot.mpr (e_M₁.injective h1)
    have hH₂_le : H₂ ≤ M₁ := Subgroup.map_subtype_le H₁
    have hH₂_eq := hmin H₂ hH₂_sup hH₂_bot hH₂_le
    apply hH₀t
    rw [eq_top_iff]
    intro x _
    have hm : (e_M₁ x : C_n) ∈ H₂ := by rw [hH₂_eq]; exact (e_M₁ x).property
    rcases hm with ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    have hy_val : y.val = (e_M₁ x).val := hyx
    have hzy' : e_M₁ z = e_M₁ x := Subtype.ext ((congrArg Subtype.val hzy).trans hy_val)
    exact e_M₁.injective hzy' ▸ hz
  have hrest_max : 𝒯.restrict M₁ hM₁ = SupercharacterTheory.maximal M₁ := by
    have h1 := congrArg (SupercharacterTheory.map e_M₁) h𝒮_max
    rwa [hmap_cancel, @SupercharacterTheory.map_maximal _ _ _ _ _ _ hnt_zm₁ hnt_M₁ e_M₁] at h1
  have hcompl_mem : ({1}ᶜ : Set M₁) ∈ (𝒯.restrict M₁ hM₁).superclasses := by
    rw [hrest_max, @SupercharacterTheory.maximal_superclasses M₁ _ _ hnt_M₁]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq] at hcompl_mem
  have himg : (Subtype.val : M₁ → C_n) '' ({1}ᶜ : Set M₁) = (M₁ : Set C_n) \ {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      SetLike.mem_coe]
    exact ⟨fun ⟨y, hy1, hyx⟩ ↦ ⟨hyx ▸ y.property, fun hx1 ↦ hy1 (Subtype.ext (hyx.trans hx1))⟩,
      fun ⟨hxM, hx1⟩ ↦ ⟨⟨x, hxM⟩, fun hy1 ↦ hx1 (congrArg Subtype.val hy1), rfl⟩⟩
  rwa [himg] at hcompl_mem

/-- If `gcd(p, q) = 1`, `w ∈ zmodSubgroup n (d * q)`, and `w ^ p ∈ zmodSubgroup n d`, then
`w ∈ zmodSubgroup n d`. -/
theorem pow_mem_zmodSubgroup_of_coprime {n p d q : ℕ}
    (hpq : p.Coprime q) {w : Multiplicative (ZMod n)}
    (hw : w ∈ zmodSubgroup n (d * q)) (hwp : w ^ p ∈ zmodSubgroup n d) :
    w ∈ zmodSubgroup n d := by
  rw [mem_zmodSubgroup_iff] at hw hwp ⊢
  have hd1 : orderOf w ∣ p * d :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul]; exact hwp)
  have hd2 : orderOf w ∣ q * d :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm]; exact hw)
  have hd3 : orderOf w ∣ d := by
    simpa [Nat.gcd_mul_right, hpq.gcd_eq_one] using Nat.dvd_gcd hd1 hd2
  exact orderOf_dvd_iff_pow_eq_one.mp hd3

/-- Direct-product lattice decomposition of `zmodSubgroup n (a * b)` into `zmodSubgroup n a`
and `zmodSubgroup n b` when `a ∣ n`, `b ∣ n`, and `gcd(a, b) = 1`. -/
theorem inf_and_sup_zmodSubgroup_coprime {n a b : ℕ} [NeZero n]
    (ha : a ∣ n) (hb : b ∣ n) (hcop : a.Coprime b) :
    zmodSubgroup n a ⊓ zmodSubgroup n b = ⊥ ∧
      zmodSubgroup n a ⊔ zmodSubgroup n b = zmodSubgroup n (a * b) ∧
      Function.Bijective (fun p : zmodSubgroup n a × zmodSubgroup n b ↦
        (⟨p.1.val * p.2.val, by
          rw [mem_zmodSubgroup_iff, mul_pow, pow_mul,
            (mem_zmodSubgroup_iff _ _ _).mp p.1.property, one_pow, one_mul, mul_comm, pow_mul,
            (mem_zmodSubgroup_iff _ _ _).mp p.2.property, one_pow]⟩ :
          zmodSubgroup n (a * b))) := by
  have hinf : zmodSubgroup n a ⊓ zmodSubgroup n b = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxa, hxb⟩
    have hd1 : orderOf x ∣ a :=
      orderOf_dvd_iff_pow_eq_one.mpr ((mem_zmodSubgroup_iff _ _ _).mp hxa)
    have hd2 : orderOf x ∣ b :=
      orderOf_dvd_iff_pow_eq_one.mpr ((mem_zmodSubgroup_iff _ _ _).mp hxb)
    have hd0 : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0))
  let φ : zmodSubgroup n a × zmodSubgroup n b →* zmodSubgroup n (a * b) :=
    { toFun := fun p ↦ ⟨p.1.val * p.2.val, by
        rw [mem_zmodSubgroup_iff, mul_pow, pow_mul,
          (mem_zmodSubgroup_iff _ _ _).mp p.1.property, one_pow, one_mul, mul_comm, pow_mul,
          (mem_zmodSubgroup_iff _ _ _).mp p.2.property, one_pow]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q ↦ Subtype.ext (by simp [mul_mul_mul_comm]) }
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    have hmul1 : x.val * y.val = 1 := congrArg Subtype.val hxy
    have hxy_inv : x.val = y.val⁻¹ := eq_inv_of_mul_eq_one_left hmul1
    have hx_bot : x.val ∈ (⊥ : Subgroup (Multiplicative (ZMod n))) :=
      hinf ▸ ⟨x.property, hxy_inv ▸ (zmodSubgroup n b).inv_mem y.property⟩
    have hx1 : x.val = 1 := Subgroup.mem_bot.mp hx_bot
    have hy1 : y.val = 1 := by simpa [hx1] using hmul1
    exact Subgroup.mem_bot.mpr (Prod.ext (Subtype.ext hx1) (Subtype.ext hy1))
  let _ : Fintype (zmodSubgroup n a × zmodSubgroup n b) := Fintype.ofFinite _
  let _ : Fintype (zmodSubgroup n (a * b)) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (zmodSubgroup n a × zmodSubgroup n b) =
      Fintype.card (zmodSubgroup n (a * b)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
      card_zmodSubgroup ha, card_zmodSubgroup hb,
      card_zmodSubgroup (hcop.mul_dvd_of_dvd_of_dvd ha hb)]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  have hsup : zmodSubgroup n a ⊔ zmodSubgroup n b = zmodSubgroup n (a * b) := by
    refine le_antisymm (sup_le (fun x hx ↦ ?_) (fun y hy ↦ ?_)) fun z hz ↦ ?_
    · rw [mem_zmodSubgroup_iff, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hx, one_pow]
    · rw [mem_zmodSubgroup_iff, mul_comm, pow_mul, (mem_zmodSubgroup_iff _ _ _).mp hy, one_pow]
    · obtain ⟨⟨x, y⟩, hxy⟩ := hbij.2 ⟨z, hz⟩
      have hmul : x.val * y.val = z := congrArg Subtype.val hxy
      rw [← hmul]
      exact Subgroup.mul_mem _
        ((le_sup_left (a := zmodSubgroup n a)) x.property)
        ((le_sup_right (b := zmodSubgroup n b)) y.property)
  exact ⟨hinf, hsup, hbij⟩

/-- Every element of `zmodSubgroup n q` (`q ∣ n`, `gcd(p, q) = 1`) admits a `p`-th root inside
`zmodSubgroup n q`. -/
theorem coprime_pth_root_in_zmodSubgroup {n p q : ℕ} [NeZero n]
    (hq_dvd : q ∣ n) (hpq : p.Coprime q)
    {y : Multiplicative (ZMod n)} (hy : y ∈ zmodSubgroup n q) :
    ∃ q₀ ∈ zmodSubgroup n q, q₀ ^ p = y := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hq_dvd))
  rcases eq_or_ne q 1 with rfl | hq1
  · refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [one_pow, ← pow_one y, (mem_zmodSubgroup_iff n 1 y).mp hy]
  · have _ : NeZero q := ⟨hq0.ne'⟩
    let u : (ZMod q)ˣ := (ZMod.unitOfCoprime p hpq)⁻¹
    refine ⟨y ^ (u : ZMod q).val, (zmodSubgroup n q).pow_mem hy _, ?_⟩
    rw [← pow_mul]
    have hmod : ((u : ZMod q).val * p) % q = 1 := by
      have hmul : (u : ZMod q) * (p : ZMod q) = 1 := by
        dsimp only [u]; simp
      have hv := congrArg ZMod.val hmul
      rwa [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, ZMod.val_one'' hq1] at hv
    conv_lhs =>
      rw [← Nat.mod_add_div ((u : ZMod q).val * p) q, hmod, pow_add, pow_mul,
        (mem_zmodSubgroup_iff _ _ _).mp hy, one_pow, mul_one, pow_one]

end PaperLib.RepresentationTheory.Rep.Supercharacter
