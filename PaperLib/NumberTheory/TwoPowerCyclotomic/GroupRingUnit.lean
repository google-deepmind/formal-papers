module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient
public import TauCeti.Algebra.MonoidAlgebra.Units

import Mathlib.NumberTheory.Zsqrtd.Basic
import TauCeti.Algebra.MonoidAlgebra.CyclicTwo

/-!
# Normalized Group-Ring Units, Small Cyclic `2`-Group Units, and `2`-Adic Subgroup Descent

This module develops foundational algebra for unit groups of integral group rings and finitely
generated torsion-free subgroups of commutative groups:

1. **Normalized units of monoid algebras**: `MonoidAlgebra.normalizedUnits R G` is the kernel of the
   augmentation homomorphism on `(MonoidAlgebra R G)ˣ`, splitting over `ℤ` for any group `G` as
   `(MonoidAlgebra ℤ G)ˣ ≃* ℤˣ × normalizedUnits ℤ G` (`MonoidAlgebra.unitsEquivNormalizedUnits`).
2. **Triviality of units in `ℤ[C_m]` for `m ∈ {1, 2, 4}`**: every unit of
   `MonoidAlgebra ℤ (Multiplicative (ZMod m))` for `m ∈ {1, 2, 4}` is a signed group element
   `single g ε` with `ε ∈ {1, -1}`, proved via character evaluations and Parseval's identity over
   `ℤ` and `ℤ[i]`, so `normalizedUnits ℤ (Multiplicative (ZMod m))` consists strictly of the
   canonical group elements.
3. **`2`-adic square-root subgroup descent**: for subgroups `F ≤ E ≤ D` of a commutative group `G`
   such that `D / F` is killed by `2 ^ m`, `Subgroup.sqrtSubgroup D F ⊓ E = F` forces `E = F`
   (`Subgroup.eq_of_sqrtSubgroup_inf_eq`).
4. **Finite internal direct products of infinite cyclic subgroups**: evaluation of integer exponent
   tuples `Subgroup.evalPiZPow g : (ι → Multiplicative ℤ) →* G`, its range `⨆ i, zpowers (g i)`,
   the direct-product isomorphism `Subgroup.mulEquivPiZPowOfInjective`, lattice independence
   `Subgroup.iSupIndep_zpowers_of_injective_evalPiZPow`, pushforward transport, and the exact
   `k`-th power relative index `k ^ Fintype.card ι`
   (`Subgroup.index_powSubgroup_of_injective_evalPiZPow`).

## Main declarations

- `MonoidAlgebra.normalizedUnits`, `MonoidAlgebra.mem_normalizedUnits_iff`,
  `MonoidAlgebra.of_mem_normalizedUnits`, `MonoidAlgebra.neg_one_notMem_normalizedUnits`,
  `MonoidAlgebra.unitsEquivNormalizedUnits`: normalized group-ring units and integral unit
  splitting.
- `MonoidAlgebra.isUnit_monoidAlgebra_int_zmod_one_iff`,
  `MonoidAlgebra.isUnit_monoidAlgebra_int_zmod_two_iff`,
  `MonoidAlgebra.isUnit_monoidAlgebra_int_zmod_four_iff`,
  `MonoidAlgebra.normalizedUnits_int_zmod_one_eq`,
  `MonoidAlgebra.normalizedUnits_int_zmod_two_eq`,
  `MonoidAlgebra.normalizedUnits_int_zmod_four_eq`: unit classifications for `ℤ[C_1]`, `ℤ[C_2]`,
  and `ℤ[C_4]`.
- `Subgroup.sqrtSubgroup`, `Subgroup.mem_sqrtSubgroup_iff`,
  `Subgroup.eq_of_sqrtSubgroup_inf_eq`: `2`-adic square-root subgroup and descent criterion.
- `Subgroup.evalPiZPow`, `Subgroup.mulEquivPiZPowOfInjective`,
  `Subgroup.iSupIndep_zpowers_of_injective_evalPiZPow`, `Subgroup.evalPiZPow_comp_injective`,
  `Subgroup.map_iSup_zpowers`, `Subgroup.index_powSubgroup_of_injective_evalPiZPow`: finite
  products of infinite cyclic subgroups and power-subgroup index formula.
-/

public section

namespace MonoidAlgebra

/-! ### 1. Normalized Units of Group Rings -/

section NormalizedUnits

/-- The subgroup of **normalized units** (units of augmentation `1`) of a monoid algebra `R[G]`,
defined as the kernel of `Units.map` applied to `TauCeti.MonoidAlgebra.augmentation R G`. -/
noncomputable def normalizedUnits (R G : Type*) [CommSemiring R] [Monoid G] :
    Subgroup (MonoidAlgebra R G)ˣ :=
  (Units.map (MonoidAlgebra.augmentation R G : MonoidAlgebra R G →* R)).ker

theorem normalizedUnits_def (R G : Type*) [CommSemiring R] [Monoid G] :
    normalizedUnits R G =
      (Units.map (MonoidAlgebra.augmentation R G : MonoidAlgebra R G →* R)).ker := by
  rfl

@[simp, grind =]
theorem mem_normalizedUnits_iff {R G : Type*} [CommSemiring R] [Monoid G]
    {u : (MonoidAlgebra R G)ˣ} :
    u ∈ normalizedUnits R G ↔
      MonoidAlgebra.augmentation R G (u : MonoidAlgebra R G) = 1 := by
  rw [normalizedUnits_def, MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- Every group element `g : G` embeds via `(of R G).toHomUnits` as a normalized unit of `R[G]`. -/
theorem of_mem_normalizedUnits {R G : Type*} [CommSemiring R] [Group G] (g : G) :
    (of R G).toHomUnits g ∈ normalizedUnits R G := by
  simp [of_apply]

/-- Over a commutative ring in which `2 ≠ 0`, `-1` is not a normalized unit of `R[G]`. -/
theorem neg_one_notMem_normalizedUnits {R G : Type*} [CommRing R] [NeZero (2 : R)] [Monoid G] :
    (-1 : (MonoidAlgebra R G)ˣ) ∉ normalizedUnits R G := by
  rw [mem_normalizedUnits_iff, Units.coe_neg_one, map_neg, map_one]
  intro h
  have h2 : (2 : R) = 0 := by linear_combination -h
  exact NeZero.ne (2 : R) h2

end NormalizedUnits

section IntSplitting

private noncomputable def intUnitsToGroupRingUnits (G : Type*) [Monoid G] :
    ℤˣ →* (MonoidAlgebra ℤ G)ˣ :=
  Units.map (Int.castRingHom (MonoidAlgebra ℤ G) : ℤ →* MonoidAlgebra ℤ G)

private lemma coe_intUnitsToGroupRingUnits {G : Type*} [Monoid G] (ε : ℤˣ) :
    (intUnitsToGroupRingUnits G ε : MonoidAlgebra ℤ G) = ((ε : ℤ) : MonoidAlgebra ℤ G) := by
  rfl

private lemma intUnitsToGroupRingUnits_comm {G : Type*} [Monoid G]
    (ε : ℤˣ) (u : (MonoidAlgebra ℤ G)ˣ) :
    intUnitsToGroupRingUnits G ε * u = u * intUnitsToGroupRingUnits G ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · have hneg : intUnitsToGroupRingUnits G (-1) = -1 := by
      ext
      simp [coe_intUnitsToGroupRingUnits]
    rw [hneg, neg_one_mul, mul_neg_one]

private lemma augmentation_intCast {G : Type*} [Monoid G] (n : ℤ) :
    MonoidAlgebra.augmentation ℤ G (n : MonoidAlgebra ℤ G) = n := by
  have hhom :
      (MonoidAlgebra.augmentation ℤ G).comp (Int.castRingHom (MonoidAlgebra ℤ G)) =
        RingHom.id ℤ :=
    RingHom.ext_int _ _
  exact RingHom.congr_fun hhom n

private lemma inv_intUnits_mul_mem_normalizedUnits {G : Type*} [Monoid G]
    (u : (MonoidAlgebra ℤ G)ˣ) :
    (intUnitsToGroupRingUnits G
        (Units.map (MonoidAlgebra.augmentation ℤ G : MonoidAlgebra ℤ G →* ℤ) u))⁻¹ * u ∈
      normalizedUnits ℤ G := by
  let ε : ℤˣ := Units.map (MonoidAlgebra.augmentation ℤ G : MonoidAlgebra ℤ G →* ℤ) u
  have hε : MonoidAlgebra.augmentation ℤ G (u : MonoidAlgebra ℤ G) = (ε : ℤ) := rfl
  rw [mem_normalizedUnits_iff, Units.val_mul, map_mul, hε]
  have hinv : intUnitsToGroupRingUnits G ε⁻¹ = (intUnitsToGroupRingUnits G ε)⁻¹ := map_inv _ ε
  rw [← hinv, coe_intUnitsToGroupRingUnits, augmentation_intCast, ← Units.val_mul,
    inv_mul_cancel, Units.val_one]

/-- For any group `G`, the unit group `(MonoidAlgebra ℤ G)ˣ` splits canonically as the direct
product `ℤˣ × normalizedUnits ℤ G` via `u ↦ (ε(u), ε(u)⁻¹ · u)` and `(ε, v) ↦ ε · v`. -/
noncomputable def unitsEquivNormalizedUnits {G : Type*} [Group G] :
    (MonoidAlgebra ℤ G)ˣ ≃* ℤˣ × normalizedUnits ℤ G where
  toFun u :=
    (Units.map (MonoidAlgebra.augmentation ℤ G : MonoidAlgebra ℤ G →* ℤ) u,
      ⟨(intUnitsToGroupRingUnits G
          (Units.map (MonoidAlgebra.augmentation ℤ G :
            MonoidAlgebra ℤ G →* ℤ) u))⁻¹ * u,
        inv_intUnits_mul_mem_normalizedUnits u⟩)
  invFun p := intUnitsToGroupRingUnits G p.1 * (p.2 : (MonoidAlgebra ℤ G)ˣ)
  left_inv u := by simp
  right_inv p := by
    rcases p with ⟨ε, v, hv⟩
    have hv1 : MonoidAlgebra.augmentation ℤ G (v : MonoidAlgebra ℤ G) = 1 :=
      mem_normalizedUnits_iff.mp hv
    have haug :
        Units.map (MonoidAlgebra.augmentation ℤ G : MonoidAlgebra ℤ G →* ℤ)
            (intUnitsToGroupRingUnits G ε * v) = ε := by
      ext
      change MonoidAlgebra.augmentation ℤ G
        ((intUnitsToGroupRingUnits G ε * v : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = (ε : ℤ)
      rw [Units.val_mul, map_mul, coe_intUnitsToGroupRingUnits, augmentation_intCast, hv1, mul_one]
    ext
    · simp [haug]
    · simp [haug]
  map_mul' u₁ u₂ := by
    let aug : (MonoidAlgebra ℤ G)ˣ →* ℤˣ :=
      Units.map (MonoidAlgebra.augmentation ℤ G : MonoidAlgebra ℤ G →* ℤ)
    refine Prod.ext (map_mul aug u₁ u₂) (Subtype.ext ?_)
    change (intUnitsToGroupRingUnits G (aug (u₁ * u₂)))⁻¹ * (u₁ * u₂) =
      ((intUnitsToGroupRingUnits G (aug u₁))⁻¹ * u₁) *
        ((intUnitsToGroupRingUnits G (aug u₂))⁻¹ * u₂)
    rw [map_mul, map_mul]
    have hinv_comm :
        (intUnitsToGroupRingUnits G (aug u₁) * intUnitsToGroupRingUnits G (aug u₂))⁻¹ =
          (intUnitsToGroupRingUnits G (aug u₁))⁻¹ * (intUnitsToGroupRingUnits G (aug u₂))⁻¹ := by
      rw [mul_inv_rev, ← map_inv, ← map_inv, intUnitsToGroupRingUnits_comm]
    have hmid :
        u₁ * (intUnitsToGroupRingUnits G (aug u₂))⁻¹ =
          (intUnitsToGroupRingUnits G (aug u₂))⁻¹ * u₁ := by
      rw [← map_inv, (intUnitsToGroupRingUnits_comm _ u₁).symm]
    rw [hinv_comm, mul_assoc, mul_assoc, ← mul_assoc u₁, hmid, mul_assoc]

@[simp]
theorem coe_unitsEquivNormalizedUnits_fst {G : Type*} [Group G] (u : (MonoidAlgebra ℤ G)ˣ) :
    ((unitsEquivNormalizedUnits u).1 : ℤ) =
      MonoidAlgebra.augmentation ℤ G (u : MonoidAlgebra ℤ G) := by
  rfl

@[simp]
theorem coe_unitsEquivNormalizedUnits_symm {G : Type*} [Group G]
    (p : ℤˣ × normalizedUnits ℤ G) :
    ((unitsEquivNormalizedUnits.symm p : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
      ((p.1 : ℤ) : MonoidAlgebra ℤ G) * ((p.2 : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) := by
  rfl

end IntSplitting

/-! ### 2. Triviality of Units in `ℤ[C_m]` for `m ∈ {1, 2, 4}` -/

section SmallCyclicTwoGroups

private lemma isUnit_single_int_group {G : Type*} [Group G] (g : G) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    IsUnit (single g ε : MonoidAlgebra ℤ G) :=
  (isUnit_single_iff g ε).mpr ⟨Group.isUnit g, Int.isUnit_iff.mpr hε⟩

private lemma normalizedUnits_eq_range_of_isUnit_single {G : Type*} [Group G]
    (h : ∀ f : MonoidAlgebra ℤ G,
      IsUnit f → ∃ (g : G) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ f = single g ε) :
    normalizedUnits ℤ G = (of ℤ G).toHomUnits.range := by
  refine le_antisymm ?_ ?_
  · intro u hu
    obtain ⟨g, ε, _, hgε⟩ := h (u : MonoidAlgebra ℤ G) u.isUnit
    have haug : ε = 1 := by
      have h1 := mem_normalizedUnits_iff.mp hu
      rwa [hgε, MonoidAlgebra.augmentation_single] at h1
    refine ⟨g, Units.ext ?_⟩
    rw [MonoidHom.coe_toHomUnits, of_apply, hgε, haug]
  · rintro _ ⟨g, rfl⟩
    exact of_mem_normalizedUnits g

private lemma sq_eq_one_of_isUnit_int {n : ℤ} (h : IsUnit n) : n ^ 2 = 1 := by
  rcases Int.isUnit_iff.mp h with rfl | rfl <;> norm_num

/-- Every unit of `ℤ[C_1]` (`MonoidAlgebra ℤ (Multiplicative (ZMod 1))`) is a signed monomial
`single g ε` with `ε = 1 ∨ ε = -1`. -/
theorem isUnit_monoidAlgebra_int_zmod_one_iff
    {f : MonoidAlgebra ℤ (Multiplicative (ZMod 1))} :
    IsUnit f ↔
      ∃ (g : Multiplicative (ZMod 1)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ f = single g ε := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hfeq : f = single 1 (f.coeff 1) := by
      refine coeff_inj.mp (Finsupp.ext fun g ↦ ?_)
      rw [Subsingleton.elim g 1]
      simp
    have hu : IsUnit (f.coeff 1) := by
      rw [hfeq] at hf
      exact ((isUnit_single_iff (1 : Multiplicative (ZMod 1)) (f.coeff 1)).mp hf).2
    exact ⟨1, f.coeff 1, Int.isUnit_iff.mp hu, hfeq⟩
  · rintro ⟨g, ε, hε, rfl⟩
    exact isUnit_single_int_group g hε

/-- Every unit of `ℤ[C_2]` (`MonoidAlgebra ℤ (Multiplicative (ZMod 2))`) is a signed monomial
`single g ε` with `ε = 1 ∨ ε = -1`. -/
theorem isUnit_monoidAlgebra_int_zmod_two_iff
    {f : MonoidAlgebra ℤ (Multiplicative (ZMod 2))} :
    IsUnit f ↔
      ∃ (g : Multiplicative (ZMod 2)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ f = single g ε := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hfeq : f = single 1 (f.coeff 1) +
        single (Multiplicative.ofAdd 1) (f.coeff (Multiplicative.ofAdd 1)) :=
      eq_single_one_add_single_ofAdd_one f
    have hprod : IsUnit (cyclicTwoToProd ℤ f) := hf.map (cyclicTwoToProd ℤ)
    rw [cyclicTwoToProd_apply, Prod.isUnit_iff] at hprod
    generalize f.coeff 1 = a at hfeq hprod
    generalize f.coeff (Multiplicative.ofAdd 1) = b at hfeq hprod
    have h1 : (a + b) ^ 2 = 1 := sq_eq_one_of_isUnit_int hprod.1
    have h2 : (a - b) ^ 2 = 1 := sq_eq_one_of_isUnit_int hprod.2
    have hsum : a ^ 2 + b ^ 2 = 1 := by linarith
    have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
    rcases eq_or_ne b 0 with hb | hb
    · have ha2 : a ^ 2 = 1 := by rw [hb] at hsum; linarith
      refine ⟨1, a, sq_eq_one_iff.mp ha2, ?_⟩
      rw [hfeq, hb, single_zero, add_zero]
    · have hb_pos : 1 ≤ b ^ 2 := sq_pos_of_ne_zero hb
      have ha_sq : a ^ 2 = 0 := by linarith
      have ha2 : a = 0 := sq_eq_zero_iff.mp ha_sq
      have hb2 : b ^ 2 = 1 := by rw [ha2] at hsum; linarith
      refine ⟨Multiplicative.ofAdd 1, b, sq_eq_one_iff.mp hb2, ?_⟩
      rw [hfeq, ha2, single_zero, zero_add]
  · rintro ⟨g, ε, hε, rfl⟩
    exact isUnit_single_int_group g hε

private def zmodFourSignHom : Multiplicative (ZMod 4) →* ℤ where
  toFun g := (-1 : ℤ) ^ g.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add]
    have hmod : (x.toAdd.val + y.toAdd.val) % 4 % 2 = (x.toAdd.val + y.toAdd.val) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
    rw [pow_eq_pow_mod _ (neg_one_sq (R := ℤ)), hmod,
      ← pow_eq_pow_mod _ (neg_one_sq (R := ℤ)), pow_add]

private noncomputable def zmodFourSignRingHom :
    MonoidAlgebra ℤ (Multiplicative (ZMod 4)) →+* ℤ :=
  liftNCRingHom (RingHom.id ℤ) zmodFourSignHom fun _ _ ↦ Commute.all _ _

private def zmodFourGaussianHom : Multiplicative (ZMod 4) →* Zsqrtd (-1) where
  toFun g := (⟨0, 1⟩ : Zsqrtd (-1)) ^ g.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    have h4 : (⟨0, 1⟩ : Zsqrtd (-1)) ^ 4 = 1 := by decide
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ h4, pow_add]

private noncomputable def zmodFourGaussianRingHom :
    MonoidAlgebra ℤ (Multiplicative (ZMod 4)) →+* Zsqrtd (-1) :=
  liftNCRingHom (Int.castRingHom (Zsqrtd (-1))) zmodFourGaussianHom fun _ _ ↦ Commute.all _ _

private lemma eq_sum_zmod_four (f : MonoidAlgebra ℤ (Multiplicative (ZMod 4))) :
    f = single (Multiplicative.ofAdd 0) (f.coeff (Multiplicative.ofAdd 0)) +
        single (Multiplicative.ofAdd 1) (f.coeff (Multiplicative.ofAdd 1)) +
        single (Multiplicative.ofAdd 2) (f.coeff (Multiplicative.ofAdd 2)) +
        single (Multiplicative.ofAdd 3) (f.coeff (Multiplicative.ofAdd 3)) := by
  ext g
  have hval : g = Multiplicative.ofAdd ((g.toAdd.val : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hlt : g.toAdd.val < 4 := g.toAdd.val_lt
  have hcases : g.toAdd.val = 0 ∨ g.toAdd.val = 1 ∨ g.toAdd.val = 2 ∨ g.toAdd.val = 3 := by
    omega
  rw [hval]
  rcases hcases with h | h | h | h <;>
    simp +decide [h, coeff_add, coeff_single]

private lemma eq_zero_of_sum_four_sq_eq_one {a b c d : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (ha : a ≠ 0) :
    (a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha1 : 1 ≤ a ^ 2 := sq_pos_of_ne_zero ha
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
  have ha_sq : a ^ 2 = 1 := by linarith
  have hb_sq : b ^ 2 = 0 := by linarith
  have hc_sq : c ^ 2 = 0 := by linarith
  have hd_sq : d ^ 2 = 0 := by linarith
  exact ⟨sq_eq_one_iff.mp ha_sq, sq_eq_zero_iff.mp hb_sq, sq_eq_zero_iff.mp hc_sq,
    sq_eq_zero_iff.mp hd_sq⟩

/-- Every unit of `ℤ[C_4]` (`MonoidAlgebra ℤ (Multiplicative (ZMod 4))`) is a signed monomial
`single g ε` with `ε = 1 ∨ ε = -1`, proved via Parseval's identity across `χ_1`, `χ_{-1}`, and
`χ_i : C_4 →* ℤ[i]`. -/
theorem isUnit_monoidAlgebra_int_zmod_four_iff
    {f : MonoidAlgebra ℤ (Multiplicative (ZMod 4))} :
    IsUnit f ↔
      ∃ (g : Multiplicative (ZMod 4)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ f = single g ε := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hfeq := eq_sum_zmod_four f
    have hu1 : IsUnit (MonoidAlgebra.augmentation ℤ (Multiplicative (ZMod 4)) f) :=
      hf.map (MonoidAlgebra.augmentation ℤ (Multiplicative (ZMod 4)))
    have hum1 : IsUnit (zmodFourSignRingHom f) := hf.map zmodFourSignRingHom
    have hui : IsUnit (Zsqrtd.normMonoidHom (zmodFourGaussianRingHom f)) :=
      (hf.map zmodFourGaussianRingHom).map Zsqrtd.normMonoidHom
    rw [hfeq] at hu1 hum1 hui
    generalize f.coeff (Multiplicative.ofAdd 0) = c0 at hfeq hu1 hum1 hui
    generalize f.coeff (Multiplicative.ofAdd 1) = c1 at hfeq hu1 hum1 hui
    generalize f.coeff (Multiplicative.ofAdd 2) = c2 at hfeq hu1 hum1 hui
    generalize f.coeff (Multiplicative.ofAdd 3) = c3 at hfeq hu1 hum1 hui
    have v0 : (0 : ZMod 4).val = 0 := rfl
    have v1 : (1 : ZMod 4).val = 1 := rfl
    have v2 : (2 : ZMod 4).val = 2 := rfl
    have v3 : (3 : ZMod 4).val = 3 := rfl
    have hχ1_val :
        MonoidAlgebra.augmentation ℤ (Multiplicative (ZMod 4))
            (single (Multiplicative.ofAdd 0) c0 + single (Multiplicative.ofAdd 1) c1 +
              single (Multiplicative.ofAdd 2) c2 + single (Multiplicative.ofAdd 3) c3) =
          c0 + c1 + c2 + c3 := by
      simp
    have hχm1_val :
        zmodFourSignRingHom
            (single (Multiplicative.ofAdd 0) c0 + single (Multiplicative.ofAdd 1) c1 +
              single (Multiplicative.ofAdd 2) c2 + single (Multiplicative.ofAdd 3) c3) =
          c0 - c1 + c2 - c3 := by
      simp only [zmodFourSignRingHom, map_add, liftNCRingHom_single, RingHom.id_apply,
        zmodFourSignHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, v0, v1, v2, v3]
      ring
    have hχi_val :
        zmodFourGaussianRingHom
            (single (Multiplicative.ofAdd 0) c0 + single (Multiplicative.ofAdd 1) c1 +
              single (Multiplicative.ofAdd 2) c2 + single (Multiplicative.ofAdd 3) c3) =
          (⟨c0 - c2, c1 - c3⟩ : Zsqrtd (-1)) := by
      have p2 : (⟨0, 1⟩ : Zsqrtd (-1)) ^ 2 = ⟨-1, 0⟩ := by decide
      have p3 : (⟨0, 1⟩ : Zsqrtd (-1)) ^ 3 = ⟨0, -1⟩ := by decide
      simp only [zmodFourGaussianRingHom, map_add, liftNCRingHom_single,
        Int.coe_castRingHom, zmodFourGaussianHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        v0, v1, v2, v3, pow_zero, pow_one, p2, p3]
      ext <;> simp <;> ring
    rw [hχ1_val] at hu1
    rw [hχm1_val] at hum1
    rw [hχi_val] at hui
    have hsq1 : (c0 + c1 + c2 + c3) ^ 2 = 1 := sq_eq_one_of_isUnit_int hu1
    have hsqm1 : (c0 - c1 + c2 - c3) ^ 2 = 1 := sq_eq_one_of_isUnit_int hum1
    have hnorm_i : (c0 - c2) ^ 2 + (c1 - c3) ^ 2 = 1 := by
      change IsUnit (Zsqrtd.norm (⟨c0 - c2, c1 - c3⟩ : Zsqrtd (-1))) at hui
      rw [Zsqrtd.norm_def] at hui
      dsimp only at hui
      have hrew : (c0 - c2) * (c0 - c2) - -1 * (c1 - c3) * (c1 - c3) =
          (c0 - c2) ^ 2 + (c1 - c3) ^ 2 := by ring
      rw [hrew] at hui
      have hnonneg : 0 ≤ (c0 - c2) ^ 2 + (c1 - c3) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      rcases Int.isUnit_iff.mp hui with hpos | hneg <;> linarith
    have hparseval : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by
      have h4 : 4 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) =
          (c0 + c1 + c2 + c3) ^ 2 + (c0 - c1 + c2 - c3) ^ 2 +
            2 * ((c0 - c2) ^ 2 + (c1 - c3) ^ 2) := by ring
      linarith
    by_cases h0 : c0 ≠ 0
    · obtain ⟨h0u, h10, h20, h30⟩ := eq_zero_of_sum_four_sq_eq_one hparseval h0
      refine ⟨Multiplicative.ofAdd 0, c0, h0u, ?_⟩
      rw [hfeq, h10, h20, h30]; simp
    · push Not at h0
      by_cases h1 : c1 ≠ 0
      · have hp1 : c1 ^ 2 + c0 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by linarith
        obtain ⟨h1u, _, h20, h30⟩ := eq_zero_of_sum_four_sq_eq_one hp1 h1
        refine ⟨Multiplicative.ofAdd 1, c1, h1u, ?_⟩
        rw [hfeq, h0, h20, h30]; simp
      · push Not at h1
        by_cases h2 : c2 ≠ 0
        · have hp2 : c2 ^ 2 + c0 ^ 2 + c1 ^ 2 + c3 ^ 2 = 1 := by linarith
          obtain ⟨h2u, _, _, h30⟩ := eq_zero_of_sum_four_sq_eq_one hp2 h2
          refine ⟨Multiplicative.ofAdd 2, c2, h2u, ?_⟩
          rw [hfeq, h0, h1, h30]; simp
        · push Not at h2
          have h3_sq : c3 ^ 2 = 1 := by rw [h0, h1, h2] at hparseval; linarith
          refine ⟨Multiplicative.ofAdd 3, c3, sq_eq_one_iff.mp h3_sq, ?_⟩
          rw [hfeq, h0, h1, h2]; simp
  · rintro ⟨g, ε, hε, rfl⟩
    exact isUnit_single_int_group g hε

/-- Normalized units of `ℤ[C_1]` coincide with the canonical image of `C_1`. -/
theorem normalizedUnits_int_zmod_one_eq :
    normalizedUnits ℤ (Multiplicative (ZMod 1)) =
      (of ℤ (Multiplicative (ZMod 1))).toHomUnits.range :=
  normalizedUnits_eq_range_of_isUnit_single fun _ ↦ isUnit_monoidAlgebra_int_zmod_one_iff.mp

/-- Normalized units of `ℤ[C_1]` form the trivial subgroup `⊥`. -/
@[simp]
theorem normalizedUnits_int_zmod_one_eq_bot :
    normalizedUnits ℤ (Multiplicative (ZMod 1)) = ⊥ := by
  rw [normalizedUnits_int_zmod_one_eq, eq_bot_iff]
  rintro _ ⟨g, rfl⟩
  rw [Subsingleton.elim g 1, map_one]
  exact Subgroup.one_mem ⊥

/-- Normalized units of `ℤ[C_2]` coincide with the canonical image of `C_2`. -/
theorem normalizedUnits_int_zmod_two_eq :
    normalizedUnits ℤ (Multiplicative (ZMod 2)) =
      (of ℤ (Multiplicative (ZMod 2))).toHomUnits.range :=
  normalizedUnits_eq_range_of_isUnit_single fun _ ↦ isUnit_monoidAlgebra_int_zmod_two_iff.mp

/-- Normalized units of `ℤ[C_4]` coincide with the canonical image of `C_4`. -/
theorem normalizedUnits_int_zmod_four_eq :
    normalizedUnits ℤ (Multiplicative (ZMod 4)) =
      (of ℤ (Multiplicative (ZMod 4))).toHomUnits.range :=
  normalizedUnits_eq_range_of_isUnit_single fun _ ↦ isUnit_monoidAlgebra_int_zmod_four_iff.mp

end SmallCyclicTwoGroups

end MonoidAlgebra

namespace Subgroup

/-! ### 3. `2`-Adic Square-Root Subgroup Descent -/

section SqrtSubgroup

variable {G : Type*} [CommGroup G]

/-- For subgroups `D` and `F` of a commutative group `G`, `sqrtSubgroup D F` is the subgroup
`{d ∈ D | d ^ 2 ∈ F}` of elements of `D` whose square lies in `F`. -/
def sqrtSubgroup (D F : Subgroup G) : Subgroup G where
  carrier := {d : G | d ∈ D ∧ d ^ 2 ∈ F}
  one_mem' := ⟨D.one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨D.mul_mem ha.1 hb.1, by rw [mul_pow]; exact F.mul_mem ha.2 hb.2⟩
  inv_mem' {a} ha := ⟨D.inv_mem ha.1, by rw [inv_pow]; exact F.inv_mem ha.2⟩

theorem sqrtSubgroup_def (D F : Subgroup G) :
    (sqrtSubgroup D F : Set G) = {d : G | d ∈ D ∧ d ^ 2 ∈ F} := by
  rfl

@[simp, grind =]
theorem mem_sqrtSubgroup_iff {D F : Subgroup G} {d : G} :
    d ∈ sqrtSubgroup D F ↔ d ∈ D ∧ d ^ 2 ∈ F := by
  rfl

theorem sqrtSubgroup_le_left (D F : Subgroup G) : sqrtSubgroup D F ≤ D :=
  fun _ h ↦ h.1

theorem le_sqrtSubgroup_of_le {D F : Subgroup G} (hFD : F ≤ D) : F ≤ sqrtSubgroup D F :=
  fun _ hx ↦ ⟨hFD hx, F.pow_mem hx 2⟩

/-- **`2`-adic subgroup descent**: if `F ≤ E ≤ D` in a commutative group `G`, every element of `D`
has its `2 ^ m`-th power in `F`, and `sqrtSubgroup D F ⊓ E = F`, then `E = F`. -/
theorem eq_of_sqrtSubgroup_inf_eq {D E F : Subgroup G} (hFE : F ≤ E) (hED : E ≤ D) (m : ℕ)
    (hpow : ∀ d ∈ D, d ^ (2 ^ m) ∈ F) (hsqrt : sqrtSubgroup D F ⊓ E = F) :
    E = F := by
  have hdesc (k : ℕ) : ∀ x ∈ E, x ^ (2 ^ k) ∈ F → x ∈ F := by
    induction k with
    | zero =>
      intro x _ hx
      simpa using hx
    | succ k ih =>
      intro x hxE hx
      apply ih x hxE
      have hyE : x ^ (2 ^ k) ∈ E := E.pow_mem hxE (2 ^ k)
      have hyD : x ^ (2 ^ k) ∈ D := hED hyE
      have hy2 : (x ^ (2 ^ k)) ^ 2 ∈ F := by
        rwa [← pow_mul, ← pow_succ]
      have hy_mem : x ^ (2 ^ k) ∈ sqrtSubgroup D F ⊓ E := ⟨⟨hyD, hy2⟩, hyE⟩
      rwa [hsqrt] at hy_mem
  exact le_antisymm (fun x hxE ↦ hdesc m x hxE (hpow x (hED hxE))) hFE

end SqrtSubgroup

/-! ### 4. Finite Internal Direct Products of Infinite Cyclic Subgroups -/

section EvalPiZPow

/-- Group homomorphism `(ι → Multiplicative ℤ) →* G` evaluating an integer exponent tuple `e` on a
finite family `g : ι → G` via `e ↦ ∏ i, g i ^ (e i).toAdd`. -/
def evalPiZPow {G ι : Type*} [CommGroup G] [Fintype ι] (g : ι → G) :
    (ι → Multiplicative ℤ) →* G where
  toFun e := ∏ i, g i ^ (e i).toAdd
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.mul_apply, toAdd_mul, zpow_add]

theorem evalPiZPow_def {G ι : Type*} [CommGroup G] [Fintype ι] (g : ι → G) :
    ⇑(evalPiZPow g) = fun e : ι → Multiplicative ℤ ↦ ∏ i, g i ^ (e i).toAdd := by
  rfl

@[simp, grind =]
theorem evalPiZPow_apply {G ι : Type*} [CommGroup G] [Fintype ι]
    (g : ι → G) (e : ι → Multiplicative ℤ) :
    evalPiZPow g e = ∏ i, g i ^ (e i).toAdd := by
  rfl

/-- Evaluating `evalPiZPow g` on a single coordinate `Pi.mulSingle i x` gives `g i ^ x.toAdd`. -/
theorem evalPiZPow_single {G ι : Type*} [CommGroup G] [Fintype ι] [DecidableEq ι]
    (g : ι → G) (i : ι) (x : Multiplicative ℤ) :
    evalPiZPow g (Pi.mulSingle i x) = g i ^ x.toAdd := by
  rw [evalPiZPow_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The range of `evalPiZPow g` is the supremum `⨆ i, Subgroup.zpowers (g i)`. -/
@[simp]
theorem range_evalPiZPow_eq_iSup_zpowers {G ι : Type*} [CommGroup G] [Fintype ι] (g : ι → G) :
    (evalPiZPow g).range = ⨆ i, Subgroup.zpowers (g i) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨e, rfl⟩
    rw [evalPiZPow_apply]
    exact Subgroup.prod_mem _ fun i _ ↦
      Subgroup.mem_iSup_of_mem i (Subgroup.zpow_mem_zpowers (g i) (e i).toAdd)
  · refine iSup_le fun i ↦ ?_
    rw [Subgroup.zpowers_le]
    refine ⟨Pi.mulSingle i (Multiplicative.ofAdd 1), ?_⟩
    rw [evalPiZPow_single]
    simp

/-- When `evalPiZPow g` is injective, it induces a multiplicative isomorphism from
`ι → Multiplicative ℤ` onto `⨆ i, Subgroup.zpowers (g i)`. -/
noncomputable def mulEquivPiZPowOfInjective {G ι : Type*} [CommGroup G] [Fintype ι]
    {g : ι → G} (hinj : Function.Injective (evalPiZPow g)) :
    (ι → Multiplicative ℤ) ≃* ↥(⨆ i, Subgroup.zpowers (g i)) :=
  MulEquiv.ofBijective
    ((evalPiZPow g).codRestrict (⨆ i, Subgroup.zpowers (g i)) fun e ↦
      range_evalPiZPow_eq_iSup_zpowers g ▸ ⟨e, rfl⟩)
    ⟨fun e₁ e₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      rw [← range_evalPiZPow_eq_iSup_zpowers] at hx
      obtain ⟨e, rfl⟩ := hx
      exact ⟨e, rfl⟩⟩

@[simp]
theorem coe_mulEquivPiZPowOfInjective_apply {G ι : Type*} [CommGroup G] [Fintype ι]
    {g : ι → G} (hinj : Function.Injective (evalPiZPow g)) (e : ι → Multiplicative ℤ) :
    (mulEquivPiZPowOfInjective hinj e : G) = evalPiZPow g e := by
  rfl

theorem mulEquivPiZPowOfInjective_symm_evalPiZPow {G ι : Type*} [CommGroup G] [Fintype ι]
    {g : ι → G} (hinj : Function.Injective (evalPiZPow g)) (e : ι → Multiplicative ℤ)
    (he : evalPiZPow g e ∈ ⨆ i, Subgroup.zpowers (g i)) :
    (mulEquivPiZPowOfInjective hinj).symm ⟨evalPiZPow g e, he⟩ = e := by
  apply (mulEquivPiZPowOfInjective hinj).injective
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Multiplicative independence (`Function.Injective (evalPiZPow g)`) implies lattice independence
`iSupIndep (fun i ↦ Subgroup.zpowers (g i))`. -/
theorem iSupIndep_zpowers_of_injective_evalPiZPow {G ι : Type*} [CommGroup G] [Fintype ι]
    {g : ι → G} (hinj : Function.Injective (evalPiZPow g)) :
    iSupIndep fun i ↦ Subgroup.zpowers (g i) := by
  classical
  rw [iSupIndep_def]
  intro i
  rw [Subgroup.disjoint_def]
  intro x hxi hxj
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxi
  let K : Subgroup (ι → Multiplicative ℤ) :=
    (Pi.evalMonoidHom (fun _ : ι ↦ Multiplicative ℤ) i).ker
  have hle : (⨆ (j) (_ : j ≠ i), Subgroup.zpowers (g j)) ≤ K.map (evalPiZPow g) := by
    refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
    rw [Subgroup.zpowers_le]
    refine ⟨Pi.mulSingle (M := fun _ : ι ↦ Multiplicative ℤ) j (Multiplicative.ofAdd 1), ?_, ?_⟩
    · change Pi.mulSingle (M := fun _ : ι ↦ Multiplicative ℤ) j (Multiplicative.ofAdd 1) i = 1
      exact Pi.mulSingle_eq_of_ne hji.symm _
    · rw [evalPiZPow_single]
      simp
  obtain ⟨e, hei, he_eq⟩ := hle hxj
  have hsingle :
      evalPiZPow g (Pi.mulSingle (M := fun _ : ι ↦ Multiplicative ℤ) i (Multiplicative.ofAdd n)) =
        g i ^ n := by
    rw [evalPiZPow_single]
    simp
  have he_eq' :
      Pi.mulSingle (M := fun _ : ι ↦ Multiplicative ℤ) i (Multiplicative.ofAdd n) = e :=
    hinj (hsingle.trans he_eq.symm)
  have hei' : e i = 1 := hei
  have hn1 : Multiplicative.ofAdd n = (1 : Multiplicative ℤ) := by
    have h := congrFun he_eq' i
    rw [Pi.mulSingle_eq_same, hei'] at h
    exact h
  have hn0 : n = 0 := ofAdd_eq_one.mp hn1
  rw [hn0, zpow_zero]

/-- Post-composing `evalPiZPow g` with a group homomorphism `φ : G →* H` equals
`evalPiZPow (φ ∘ g)`. -/
theorem comp_evalPiZPow {G H ι : Type*} [CommGroup G] [CommGroup H] [Fintype ι]
    (φ : G →* H) (g : ι → G) :
    φ.comp (evalPiZPow g) = evalPiZPow (φ ∘ g) := by
  ext e
  simp [map_prod, map_zpow]

/-- Pushing an `evalPiZPow`-independent family forward along an injective group homomorphism
preserves injectivity of `evalPiZPow`. -/
theorem evalPiZPow_comp_injective {G H ι : Type*} [CommGroup G] [CommGroup H] [Fintype ι]
    {φ : G →* H} {g : ι → G} (hφ : Function.Injective φ)
    (hg : Function.Injective (evalPiZPow g)) :
    Function.Injective (evalPiZPow (φ ∘ g)) := by
  rw [← comp_evalPiZPow]
  exact hφ.comp hg

/-- Injectivity of `evalPiZPow (φ ∘ g)` descends to `evalPiZPow g` for any group
homomorphism `φ`. -/
theorem injective_evalPiZPow_of_comp {G H ι : Type*} [CommGroup G] [CommGroup H] [Fintype ι]
    (φ : G →* H) {g : ι → G} (h : Function.Injective (evalPiZPow (φ ∘ g))) :
    Function.Injective (evalPiZPow g) := by
  rw [← comp_evalPiZPow] at h
  exact Function.Injective.of_comp h

/-- Mapping a supremum of cyclic subgroups `⨆ i, Subgroup.zpowers (g i)` along a group
homomorphism `φ` yields `⨆ i, Subgroup.zpowers (φ (g i))`. -/
theorem map_iSup_zpowers {G H : Type*} {ι : Sort*} [Group G] [Group H]
    (φ : G →* H) (g : ι → G) :
    (⨆ i, Subgroup.zpowers (g i)).map φ = ⨆ i, Subgroup.zpowers (φ (g i)) := by
  rw [Subgroup.map_iSup]
  refine iSup_congr fun i ↦ ?_
  exact MonoidHom.map_zpowers φ (g i)

/-- **Exact `k`-th power subgroup index**: if `evalPiZPow g` is injective on a finite index type `ι`
and `1 ≤ k`, then the relative index of `⨆ i, Subgroup.zpowers (g i ^ k)` inside
`⨆ i, Subgroup.zpowers (g i)` equals `k ^ Fintype.card ι`. -/
theorem index_powSubgroup_of_injective_evalPiZPow {G ι : Type*} [CommGroup G] [Fintype ι]
    {g : ι → G} (hinj : Function.Injective (evalPiZPow g)) {k : ℕ} (hk : 1 ≤ k) :
    (⨆ i, Subgroup.zpowers (g i ^ k)).relIndex (⨆ i, Subgroup.zpowers (g i)) =
      k ^ Fintype.card ι := by
  classical
  have hk_ne : NeZero k := ⟨by omega⟩
  rw [← range_evalPiZPow_eq_iSup_zpowers g, ← Subgroup.index_comap]
  let π : (ι → Multiplicative ℤ) →* (ι → Multiplicative (ZMod k)) :=
    { toFun e i := Multiplicative.ofAdd ((e i).toAdd : ZMod k)
      map_one' := by ext i; simp
      map_mul' a b := by ext i; simp [toAdd_mul] }
  have hπ_surj : Function.Surjective π := by
    intro y
    refine ⟨fun i ↦ Multiplicative.ofAdd ((y i).toAdd.val : ℤ), ?_⟩
    ext i
    simp [π]
  have hcomap_eq_ker :
      (⨆ i, Subgroup.zpowers (g i ^ k)).comap (evalPiZPow g) = π.ker := by
    rw [← range_evalPiZPow_eq_iSup_zpowers (fun i ↦ g i ^ k)]
    ext e
    rw [Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.mem_ker]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, hd⟩
      have hpow_eq : evalPiZPow (fun i ↦ g i ^ k) d =
          evalPiZPow g (fun i ↦ Multiplicative.ofAdd ((k : ℤ) * (d i).toAdd)) := by
        simp only [evalPiZPow_apply, toAdd_ofAdd]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul]
      have he_eq : e = fun i ↦ Multiplicative.ofAdd ((k : ℤ) * (d i).toAdd) :=
        hinj (hd.symm.trans hpow_eq)
      ext i
      subst he_eq
      simp [π]
    · intro hker
      have hdvd (i : ι) : (k : ℤ) ∣ (e i).toAdd := by
        have hi := congrFun hker i
        simp only [π, MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply] at hi
        have hz : ((e i).toAdd : ZMod k) = 0 := ofAdd_eq_one.mp hi
        rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      choose q hq using hdvd
      refine ⟨fun i ↦ Multiplicative.ofAdd (q i), ?_⟩
      simp only [evalPiZPow_apply, toAdd_ofAdd]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hq i, ← zpow_natCast, ← zpow_mul]
  rw [hcomap_eq_ker, Subgroup.index]
  have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card]

end EvalPiZPow

end Subgroup

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `(MonoidAlgebra ℤ (Multiplicative (ZMod 4)))ˣ`: the group ring `ℤ[C_4]`
admits both a nontrivial normalized unit (the generator `ofAdd 1`) and a unit outside
`normalizedUnits` (`-1`). -/
theorem exists_mem_and_notMem_normalizedUnits_zmod_four :
    (∃ u : (MonoidAlgebra ℤ (Multiplicative (ZMod 4)))ˣ,
      u ∈ MonoidAlgebra.normalizedUnits ℤ (Multiplicative (ZMod 4)) ∧ u ≠ 1) ∧
    (∃ v : (MonoidAlgebra ℤ (Multiplicative (ZMod 4)))ˣ,
      v ∉ MonoidAlgebra.normalizedUnits ℤ (Multiplicative (ZMod 4))) := by
  refine ⟨⟨(MonoidAlgebra.of ℤ (Multiplicative (ZMod 4))).toHomUnits (Multiplicative.ofAdd 1),
    MonoidAlgebra.of_mem_normalizedUnits _, ?_⟩,
    ⟨-1, MonoidAlgebra.neg_one_notMem_normalizedUnits⟩⟩
  intro h1
  have hval := congrArg (fun u : (MonoidAlgebra ℤ (Multiplicative (ZMod 4)))ˣ ↦
    (u : MonoidAlgebra ℤ (Multiplicative (ZMod 4))).coeff (Multiplicative.ofAdd 1)) h1
  have hne : (Multiplicative.ofAdd (1 : ZMod 4)) ≠ 1 := by decide
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hne] at hval

private lemma pow_two_eq_pow_three_nat {a b : ℕ} (h : 2 ^ a = 3 ^ b) : a = 0 ∧ b = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨rfl, ?_⟩
    by_contra hb
    have hgt : 1 < 3 ^ b := Nat.one_lt_pow hb (by decide)
    omega
  · exfalso
    have hdvd : 2 ∣ 3 ^ b := by
      rw [← h]
      exact dvd_pow_self 2 ha
    have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd
    omega

/-- Non-vacuity witness on the `[Nontrivial]` abelian group `ℚˣ` indexed by `Fin 2`: the pair
`![2, 3]` in `ℚˣ` has injective `Subgroup.evalPiZPow`, generating a rank-`2` subgroup whose `3`-rd
power subgroup has exact relative index `9`. -/
theorem exists_injective_evalPiZPow_rat_units :
    ∃ g : Fin 2 → ℚˣ,
      Function.Injective (Subgroup.evalPiZPow g) ∧
      (⨆ i, Subgroup.zpowers (g i ^ 3)).relIndex (⨆ i, Subgroup.zpowers (g i)) = 9 := by
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let u3 : ℚˣ := Units.mk0 3 (by norm_num)
  let g : Fin 2 → ℚˣ := ![u2, u3]
  have hinj : Function.Injective (Subgroup.evalPiZPow g) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro e he
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [MonoidHom.mem_ker, Subgroup.evalPiZPow_apply, huniv, Finset.prod_pair (by decide)] at he
    have hval : (2 : ℚ) ^ (e 0).toAdd * (3 : ℚ) ^ (e 1).toAdd = 1 := by
      simpa [g, u2, u3] using congrArg (fun u : ℚˣ ↦ (u : ℚ)) he
    have hab : (e 0).toAdd = 0 ∧ (e 1).toAdd = 0 := by
      generalize (e 0).toAdd = a at hval
      generalize (e 1).toAdd = b at hval
      rcases a with a | a <;> rcases b with b | b
      · rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast] at hval
        norm_cast at hval
        have ha1 : 2 ^ a = 1 := Nat.eq_one_of_mul_eq_one_right hval
        have hb1 : 3 ^ b = 1 := Nat.eq_one_of_mul_eq_one_left hval
        have ha0 : a = 0 := (Nat.pow_eq_one.mp ha1).resolve_left (by decide)
        have hb0 : b = 0 := (Nat.pow_eq_one.mp hb1).resolve_left (by decide)
        simp [ha0, hb0]
      · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc,
          mul_inv_eq_one₀ (by positivity)] at hval
        norm_cast at hval
        obtain ⟨_, hb0⟩ := pow_two_eq_pow_three_nat hval
        omega
      · rw [Int.ofNat_eq_natCast, zpow_negSucc, zpow_natCast,
          inv_mul_eq_one₀ (by positivity)] at hval
        norm_cast at hval
        obtain ⟨ha0, _⟩ := pow_two_eq_pow_three_nat hval
        omega
      · rw [zpow_negSucc, zpow_negSucc, ← mul_inv, inv_eq_one] at hval
        norm_cast at hval
        have ha1 : 2 ^ (a + 1) = 1 := Nat.eq_one_of_mul_eq_one_right hval
        have han0 : a + 1 = 0 := (Nat.pow_eq_one.mp ha1).resolve_left (by decide)
        omega
    ext i
    fin_cases i
    · exact hab.1
    · exact hab.2
  refine ⟨g, hinj, ?_⟩
  have hidx := Subgroup.index_powSubgroup_of_injective_evalPiZPow hinj (k := 3) (by decide)
  simpa using hidx

end Witnesses
