module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.MultiplierDuality

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Pure-Layer Cyclic Theories, Gauss Periods, and Coprime Layer Projections

This module introduces pure-layer supercharacter theories and layer unit stabilizers on
`C_n = Multiplicative (ZMod n)`, proves Gauss-period non-vanishing for radical-free unit subgroups
and Fourier self-duality of automorphism-orbit theories, and establishes the coprime layer
stabilizer projection law:

1. **Pure-layer cyclic theories and layer unit stabilizers**: `IsPureLayer 𝒯` asserts that every
   subgroup `H ≤ C_n` is `𝒯`-supernormal (equivalently, every superclass lies in a single order
   layer `zmodOrderLayer n d`), and `layerStab 𝒯 d hd ≤ (ZMod d)ˣ` is the unique regular unit
   orbit stabilizer on `zmodOrderLayer n d`, compatible with Fourier duality, subgroup restriction,
   and quotient deflation.
2. **Gauss-period non-vanishing and automorphism-orbit self-duality**: for any radical-free subgroup
   `H ≤ (ZMod m)ˣ`, the Gauss period `∑ u ∈ H, ζ^{u}` is nonzero
   (`cyclotomic_unitSubgroup_sum_ne_zero`), and for every `H ≤ (ZMod m)ˣ`, the automorphism-orbit
   theory `autOrbitTheory H` satisfies `dualTheory (autOrbitTheory H) = autOrbitTheory H`
   (`autOrbit_dualTheory_eq`).
3. **Coprime layer projection**: for any pure-layer theory `𝒯` and coprime divisors `a, b` with
   `a * b ∣ n`, projecting `layerStab 𝒯 (a * b)` to `(ZMod b)ˣ` yields `layerStab 𝒯 b`
   (`unitsMap_layerStab_coprime`).

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `IsPureLayer`, `isPureLayer_iff_forall_subset_orderLayer`, `zmodLayerGen`, `zmodSuperclassOf`,
  `layerStab`, `layerStab_restrict_map`, `layerStab_deflate_map`.
* `cyclotomic_unitSubgroup_sum_ne_zero`, `autOrbitTheory`, `autOrbit_dualTheory_eq`.
* `coeff_setSum_mul_ne_zero_of_mem`, `exists_mem_mul_of_coeff_setSum_mul_ne_zero`,
  `unitsMap_layerStab_coprime`.

## References

* K. H. Leung and S. H. Man, *On Schur rings over cyclic groups, II*, J. Algebra **183** (1996),
  273--285; *On Schur rings over cyclic groups*, Israel J. Math. **106** (1998), 251--267.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
-/

public section

open scoped Pointwise IntermediateField
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Group-Algebra Set-Sum Multiplication Support Helpers -/

theorem coeff_setSum_mul_eq_card_filter {G : Type*} [Group G] [Finite G] (A B : Set G)
    [Fintype A] [Fintype B] [DecidableEq G] (g : G) :
    (setSum ℂ A * setSum ℂ B).coeff g =
      (((A.toFinset ×ˢ B.toFinset).filter fun p : G × G ↦ p.1 * p.2 = g).card : ℂ) := by
  rw [setSum_def, setSum_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [eq_comm (a := g)]
  simpa only [Finset.sum_product] using
    (Finset.sum_boole (R := ℂ) (fun p : G × G ↦ p.1 * p.2 = g) (A.toFinset ×ˢ B.toFinset))

theorem coeff_setSum_mul_ne_zero_of_mem {G : Type*} [Group G] [Finite G] {A B : Set G}
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) :
    (setSum ℂ A * setSum ℂ B).coeff (a * b) ≠ 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  rw [coeff_setSum_mul_eq_card_filter]
  refine Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨(a, b), ?_⟩).ne'
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩, rfl⟩

theorem exists_mem_mul_of_coeff_setSum_mul_ne_zero {G : Type*} [Group G] [Finite G]
    {A B : Set G} {g : G} (hne : (setSum ℂ A * setSum ℂ B).coeff g ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  rw [coeff_setSum_mul_eq_card_filter, Nat.cast_ne_zero] at hne
  obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨hab, hmul⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact ⟨a, Set.mem_toFinset.mp ha, b, Set.mem_toFinset.mp hb, hmul⟩

/-! ### 2. Pure-Layer Cyclic Theories and Layer Unit Stabilizers -/

/-- A supercharacter theory `𝒯` of `Multiplicative (ZMod n)` is **pure-layer** if every subgroup
`H ≤ Multiplicative (ZMod n)` is `𝒯`-supernormal. -/
def IsPureLayer {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) : Prop :=
  ∀ H : Subgroup (Multiplicative (ZMod n)), 𝒯.IsSupernormal H

@[simp]
theorem isPureLayer_iff {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} :
    IsPureLayer 𝒯 ↔ ∀ H : Subgroup (Multiplicative (ZMod n)), 𝒯.IsSupernormal H := by
  rfl

/-- Characterization of `IsPureLayer` by containment of every superclass in a single order layer
`zmodOrderLayer n d` (`d ∣ n`). -/
theorem isPureLayer_iff_forall_subset_orderLayer {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} :
    IsPureLayer 𝒯 ↔ ∀ K ∈ 𝒯.superclasses, ∃ d, d ∣ n ∧ K ⊆ zmodOrderLayer n d := by
  have hord_zpow : ∀ x y : Multiplicative (ZMod n),
      y ∈ Subgroup.zpowers x → orderOf y ∣ orderOf x := fun x y hy ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  constructor
  · intro h K hK
    obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
    have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
    refine ⟨orderOf x₀, dvd_trans (orderOf_dvd_natCard x₀) (dvd_of_eq hcard), fun y hy ↦ ?_⟩
    rw [mem_zmodOrderLayer_iff]
    have hsub₁ : K ⊆ (Subgroup.zpowers x₀ : Set (Multiplicative (ZMod n))) :=
      SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp
        (h (Subgroup.zpowers x₀)) K hK ⟨x₀, hx₀, Subgroup.mem_zpowers x₀⟩
    have hsub₂ : K ⊆ (Subgroup.zpowers y : Set (Multiplicative (ZMod n))) :=
      SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp
        (h (Subgroup.zpowers y)) K hK ⟨y, hy, Subgroup.mem_zpowers y⟩
    exact Nat.dvd_antisymm (hord_zpow x₀ y (hsub₁ hy)) (hord_zpow y x₀ (hsub₂ hx₀))
  · intro hlayer H
    rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
    intro K hK ⟨x₀, hx₀K, hx₀H⟩ y hyK
    obtain ⟨d, hd, hKd⟩ := hlayer K hK
    obtain ⟨v, rfl⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer hd (hKd hx₀K) (hKd hyK)
    exact H.pow_mem hx₀H _

theorem IsPureLayer.subset_orderLayer_of_mem {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    {x₀ : Multiplicative (ZMod n)} (hx₀ : x₀ ∈ K) :
    K ⊆ zmodOrderLayer n (orderOf x₀) := by
  obtain ⟨d, _, hKd⟩ := isPureLayer_iff_forall_subset_orderLayer.mp h𝒯 K hK
  have hd_eq : orderOf x₀ = d := mem_zmodOrderLayer_iff.mp (hKd hx₀)
  rwa [hd_eq]

theorem IsPureLayer.dual {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    IsPureLayer (dualTheory 𝒯) :=
  fun H ↦ isSupernormal_dualTheory_iff.mpr (h𝒯 (zmodAnnihilator H))

theorem IsPureLayer.restrict_map {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    IsPureLayer
      ((𝒯.restrict (zmodSubgroup n d) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodSubgroupMulEquiv hd).symm) := by
  intro H₀
  let e := zmodSubgroupMulEquiv hd
  let H₂ : Subgroup (Multiplicative (ZMod n)) :=
    (H₀.map e.toMonoidHom).map (zmodSubgroup n d).subtype
  rw [SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
  intro K₀ hK₀ ⟨y₀, hy₀K, hy₀H⟩ y hyK
  rw [SupercharacterTheory.map_superclasses, SupercharacterTheory.restrict_superclasses] at hK₀
  obtain ⟨K₁, hK₁, rfl⟩ := hK₀
  rw [Set.mem_ofPred_eq] at hK₁
  obtain ⟨z₀, hz₀K₁, rfl⟩ := hy₀K
  obtain ⟨z, hzK₁, rfl⟩ := hyK
  have hz₀H₂ : (z₀ : Multiplicative (ZMod n)) ∈ H₂ :=
    ⟨z₀, ⟨e.symm z₀, hy₀H, e.apply_symm_apply z₀⟩, rfl⟩
  have hsub := SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp
    (isPureLayer_iff.mp h𝒯 H₂) _ hK₁ ⟨z₀.val, ⟨z₀, hz₀K₁, rfl⟩, hz₀H₂⟩
  obtain ⟨z', ⟨w, hwH₀, hweq⟩, hz'eq⟩ := hsub ⟨z, hzK₁, rfl⟩
  have hzeq : z = e w := Subtype.ext hz'eq.symm |>.trans hweq.symm
  dsimp only [e] at hzeq ⊢
  rwa [hzeq, (zmodSubgroupMulEquiv hd).symm_apply_apply]

theorem IsPureLayer.deflate_map {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    IsPureLayer
      ((𝒯.deflate (zmodSubgroup n (n / d)) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodQuotientMulEquiv hd)) := by
  have hdual := (h𝒯.dual).restrict_map hd
  have hEq : (((dualTheory 𝒯).restrict (zmodSubgroup n d) (isPureLayer_iff.mp h𝒯.dual _)).map
      (zmodSubgroupMulEquiv hd).symm) =
      dualTheory ((𝒯.deflate (zmodSubgroup n (n / d)) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodQuotientMulEquiv hd)) :=
    restrict_dualTheory_eq hd (isPureLayer_iff.mp h𝒯 _) (isPureLayer_iff.mp h𝒯.dual _)
  rw [hEq] at hdual
  simpa [dualTheory_dualTheory] using hdual.dual

/-- Canonical generator `Multiplicative.ofAdd ((n / d : ℕ) : ZMod n)` of the `d`-th order layer
`zmodOrderLayer n d`. -/
def zmodLayerGen (n d : ℕ) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd ((n / d : ℕ) : ZMod n)

@[simp]
theorem zmodLayerGen_def (n d : ℕ) :
    zmodLayerGen n d = Multiplicative.ofAdd ((n / d : ℕ) : ZMod n) := by
  rfl

theorem zmodLayerGen_mem_orderLayer {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    zmodLayerGen n d ∈ zmodOrderLayer n d := by
  rw [mem_zmodOrderLayer_iff, zmodLayerGen_def]
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  have hq : n = (n / d) * d := (Nat.div_mul_cancel hd).symm
  have hq0 : 0 < n / d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, zero_mul] at hq; exact hq)
  rw [orderOf_eq_iff hd0]
  refine ⟨?_, fun k hklt hk0 hpow ↦ ?_⟩
  · rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hq,
      ZMod.natCast_self]
  · rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hpow
    have hdk : d ∣ k := (Nat.mul_dvd_mul_iff_left hq0).mp (mul_comm k (n / d) ▸ hq ▸ hpow)
    exact not_le_of_gt hklt (Nat.le_of_dvd hk0 hdk)

theorem zmodLayerGen_self (n : ℕ) [NeZero n] :
    zmodLayerGen n n = Multiplicative.ofAdd (1 : ZMod n) := by
  rw [zmodLayerGen_def, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n)), Nat.cast_one]

/-- The unique superclass of `𝒯` containing `x`. -/
noncomputable def zmodSuperclassOf {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) (x : G) : Set G :=
  (𝒯.isPartition_superclasses.2 x).choose

@[simp]
theorem zmodSuperclassOf_mem {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) (x : G) :
    zmodSuperclassOf 𝒯 x ∈ 𝒯.superclasses :=
  (𝒯.isPartition_superclasses.2 x).choose_spec.1.1

@[simp]
theorem self_mem_zmodSuperclassOf {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) (x : G) :
    x ∈ zmodSuperclassOf 𝒯 x :=
  (𝒯.isPartition_superclasses.2 x).choose_spec.1.2

theorem eq_zmodSuperclassOf_of_mem {G : Type*} [Group G] [Finite G]
    {𝒯 : SupercharacterTheory G} {K : Set G} (hK : K ∈ 𝒯.superclasses) {x : G} (hx : x ∈ K) :
    K = zmodSuperclassOf 𝒯 x :=
  Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 hK hx
    (zmodSuperclassOf_mem 𝒯 x) (self_mem_zmodSuperclassOf 𝒯 x)

/-- Because `(ZMod n)ˣ` is abelian and acts transitively on `zmodOrderLayer n d`, any two
`𝒯`-superclasses meeting `zmodOrderLayer n d` have identical unit stabilizers in `(ZMod n)ˣ`. -/
theorem zmodSetStab_eq_of_mem_orderLayer {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    {K₁ K₂ : Set (Multiplicative (ZMod n))} (hK₁ : K₁ ∈ 𝒯.superclasses)
    (hK₂ : K₂ ∈ 𝒯.superclasses) {x₁ x₂ : Multiplicative (ZMod n)}
    (hx₁K : x₁ ∈ K₁) (hx₁d : x₁ ∈ zmodOrderLayer n d)
    (hx₂K : x₂ ∈ K₂) (hx₂d : x₂ ∈ zmodOrderLayer n d) :
    zmodSetStab K₁ = zmodSetStab K₂ := by
  obtain ⟨v, hv⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer hd hx₁d hx₂d
  obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hd v
  have hx₁_pow : x₁ ^ d = 1 := mem_zmodOrderLayer_iff.mp hx₁d ▸ pow_orderOf_eq_one x₁
  have hux₁ : zmodMulAutHom n u x₁ = x₂ := (zmodMulAutHom_eq_pow_unitsMap hd u hx₁_pow).trans hv
  have huK₁_eq : zmodMulAutHom n u '' K₁ = K₂ :=
    Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
      (image_zmodMulAutHom_mem_superclasses hK₁ u) ⟨x₁, hx₁K, hux₁⟩ hK₂ hx₂K
  subst huK₁_eq
  ext w
  rw [mem_zmodSetStab_iff, mem_zmodSetStab_iff]
  constructor
  · intro hw
    rw [← image_zmodMulAutHom_mul, mul_comm, image_zmodMulAutHom_mul, hw]
  · intro hw
    have hmul_id : u⁻¹ * w * u = w := by rw [mul_right_comm, inv_mul_cancel, one_mul]
    have h' := congrArg (Set.image (zmodMulAutHom n u⁻¹)) hw
    rwa [← image_zmodMulAutHom_mul, ← image_zmodMulAutHom_mul, ← image_zmodMulAutHom_mul, hmul_id,
      inv_mul_cancel, image_zmodMulAutHom_one] at h'

/-- The **`d`-th layer unit stabilizer** `H_d(𝒯) ≤ (ZMod d)ˣ` of a cyclic supercharacter theory `𝒯`
at a divisor `d ∣ n`. -/
noncomputable def layerStab {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) (d : ℕ) (hd : d ∣ n) :
    Subgroup (ZMod d)ˣ :=
  (zmodSetStab (zmodSuperclassOf 𝒯 (zmodLayerGen n d))).map (ZMod.unitsMap hd)

theorem layerStab_def {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) (d : ℕ) (hd : d ∣ n) :
    layerStab 𝒯 d hd =
      (zmodSetStab (zmodSuperclassOf 𝒯 (zmodLayerGen n d))).map (ZMod.unitsMap hd) := by
  rfl

theorem inter_orderLayer_eq_layerStab_orbit {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    {x₀ : Multiplicative (ZMod n)} (hx₀K : x₀ ∈ K) (hx₀d : x₀ ∈ zmodOrderLayer n d) :
    K ∩ zmodOrderLayer n d =
      (fun v : (ZMod d)ˣ ↦ x₀ ^ (v : ZMod d).val) '' (layerStab 𝒯 d hd : Set (ZMod d)ˣ) := by
  rw [inter_orderLayer_eq_image_unitsMap hd hK hx₀K hx₀d, layerStab_def,
    zmodSetStab_eq_of_mem_orderLayer hd 𝒯 hK (zmodSuperclassOf_mem 𝒯 (zmodLayerGen n d))
      hx₀K hx₀d (self_mem_zmodSuperclassOf 𝒯 _) (zmodLayerGen_mem_orderLayer hd)]

theorem IsPureLayer.superclass_eq_layerStab_orbit {n d : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) (hd : d ∣ n)
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    {x₀ : Multiplicative (ZMod n)} (hx₀K : x₀ ∈ K) (hx₀d : x₀ ∈ zmodOrderLayer n d) :
    K = (fun v : (ZMod d)ˣ ↦ x₀ ^ (v : ZMod d).val) '' (layerStab 𝒯 d hd : Set (ZMod d)ˣ) := by
  have hsub : K ⊆ zmodOrderLayer n d :=
    mem_zmodOrderLayer_iff.mp hx₀d ▸ h𝒯.subset_orderLayer_of_mem hK hx₀K
  rw [← Set.inter_eq_self_of_subset_left hsub]
  exact inter_orderLayer_eq_layerStab_orbit hd 𝒯 hK hx₀K hx₀d

theorem eq_layerStab_of_orbit {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    {x₀ : Multiplicative (ZMod n)} (hx₀K : x₀ ∈ K) (hx₀d : x₀ ∈ zmodOrderLayer n d)
    {H : Subgroup (ZMod d)ˣ}
    (hH : K ∩ zmodOrderLayer n d = (fun v : (ZMod d)ˣ ↦ x₀ ^ (v : ZMod d).val) '' (H : Set _)) :
    H = layerStab 𝒯 d hd := by
  obtain ⟨_, _, huniq⟩ := inter_orderLayer_eq_unit_orbit hd 𝒯 hK hx₀K hx₀d
  exact (huniq H hH).trans (huniq (layerStab 𝒯 d hd)
    (inter_orderLayer_eq_layerStab_orbit hd 𝒯 hK hx₀K hx₀d)).symm

theorem layerStab_le_of_isSuperclassUnion {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {x₀ : Multiplicative (ZMod n)} (hx₀d : x₀ ∈ zmodOrderLayer n d)
    {H : Subgroup (ZMod d)ˣ}
    (hU : IsSuperclassUnion 𝒯 ((fun v : (ZMod d)ˣ ↦ x₀ ^ (v : ZMod d).val) '' (H : Set _))) :
    layerStab 𝒯 d hd ≤ H := by
  intro v hv
  have hx₀_mem : x₀ ∈ (fun w : (ZMod d)ˣ ↦ x₀ ^ (w : ZMod d).val) '' (H : Set _) :=
    ⟨1, H.one_mem, by
      dsimp only
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
      by_cases hd1 : d = 1
      · subst hd1
        have hx1 : x₀ = 1 := orderOf_eq_one_iff.mp (mem_zmodOrderLayer_iff.mp hx₀d)
        have hv0 : ((1 : (ZMod 1)ˣ) : ZMod 1).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
        rw [hx1, hv0, pow_zero]
      · have : Fact (1 < d) := ⟨by omega⟩
        rw [Units.val_one, ZMod.val_one, pow_one]⟩
  have hsub := hU.subset_of_inter_nonempty (zmodSuperclassOf_mem 𝒯 x₀)
    ⟨x₀, self_mem_zmodSuperclassOf 𝒯 x₀, hx₀_mem⟩
  have hv_mem : x₀ ^ (v : ZMod d).val ∈ zmodSuperclassOf 𝒯 x₀ ∩ zmodOrderLayer n d := by
    rw [inter_orderLayer_eq_layerStab_orbit hd 𝒯 (zmodSuperclassOf_mem 𝒯 x₀)
      (self_mem_zmodSuperclassOf 𝒯 x₀) hx₀d]
    exact ⟨v, hv, rfl⟩
  obtain ⟨w, hwH, hwv⟩ := hsub hv_mem.1
  exact pow_val_injOn_units hd hx₀d hwv ▸ hwH

/-- Equality of pure-layer theories from equality of all layer unit stabilizers. -/
theorem eq_of_isPureLayer_of_layerStab_eq {n : ℕ} [NeZero n]
    {𝒯₁ 𝒯₂ : SupercharacterTheory (Multiplicative (ZMod n))}
    (h₁ : IsPureLayer 𝒯₁) (h₂ : IsPureLayer 𝒯₂)
    (hstab : ∀ (d : ℕ) (hd : d ∣ n), layerStab 𝒯₁ d hd = layerStab 𝒯₂ d hd) :
    𝒯₁ = 𝒯₂ := by
  have hsub : ∀ {𝒜 ℬ : SupercharacterTheory (Multiplicative (ZMod n))},
      IsPureLayer 𝒜 → IsPureLayer ℬ →
      (∀ (d : ℕ) (hd : d ∣ n), layerStab 𝒜 d hd = layerStab ℬ d hd) →
      ∀ K ∈ 𝒜.superclasses, K ∈ ℬ.superclasses := fun {𝒜 ℬ} hA hB hs K hK ↦ by
    obtain ⟨x₀, hx₀⟩ := SupercharacterTheory.nonempty_of_mem_superclasses 𝒜 hK
    obtain ⟨d, hd, hKd⟩ := isPureLayer_iff_forall_subset_orderLayer.mp hA K hK
    have hx₀d : x₀ ∈ zmodOrderLayer n d := hKd hx₀
    have hKA := hA.superclass_eq_layerStab_orbit hd hK hx₀ hx₀d
    have hKB := hB.superclass_eq_layerStab_orbit hd (zmodSuperclassOf_mem ℬ x₀)
      (self_mem_zmodSuperclassOf ℬ x₀) hx₀d
    rw [hKA, hs d hd, ← hKB]
    exact zmodSuperclassOf_mem ℬ x₀
  exact SupercharacterTheory.ext_superclasses
    (Set.ext fun K ↦ ⟨hsub h₁ h₂ hstab K, hsub h₂ h₁ (fun d hd ↦ (hstab d hd).symm) K⟩)

/-- **Restriction stabilizer formula**: restricting a pure-layer theory `𝒯` to `zmodSubgroup n m`
preserves `layerStab` at every divisor `d ∣ m`. -/
theorem layerStab_restrict_map {n m d : ℕ} [NeZero n] [NeZero m] (hm : m ∣ n) (hd : d ∣ m)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    layerStab
      ((𝒯.restrict (zmodSubgroup n m) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodSubgroupMulEquiv hm).symm) d hd =
      layerStab 𝒯 d (dvd_trans hd hm) := by
  let e := zmodSubgroupMulEquiv hm
  let 𝒜 := (𝒯.restrict (zmodSubgroup n m) (isPureLayer_iff.mp h𝒯 _)).map e.symm
  have h𝒜 : IsPureLayer 𝒜 := h𝒯.restrict_map hm
  let x₀ : Multiplicative (ZMod m) := zmodLayerGen m d
  have hx₀d : x₀ ∈ zmodOrderLayer m d := zmodLayerGen_mem_orderLayer hd
  have hx₀_map : (e x₀ : Multiplicative (ZMod n)) = zmodLayerGen n d := by
    by_cases hd1 : d = 1
    · subst hd1
      have hx₀1 : x₀ = 1 := by
        dsimp only [x₀]
        rw [zmodLayerGen_def, Nat.div_one, ZMod.natCast_self, ofAdd_zero]
      have hgen1 : zmodLayerGen n 1 = 1 := by
        rw [zmodLayerGen_def, Nat.div_one, ZMod.natCast_self, ofAdd_zero]
      rw [hx₀1, hgen1, map_one, OneMemClass.coe_one]
    · dsimp only [e, x₀]
      have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (zero_dvd_iff.mp (h0 ▸ hd))
      rw [zmodLayerGen_def, coe_zmodSubgroupMulEquiv_apply,
        ZMod.val_natCast_of_lt (Nat.div_lt_self hm0 (by omega)), zmodLayerGen_def]
      congr 2
      have hmn : n = m * (n / m) := (Nat.mul_div_cancel' hm).symm
      have hdm : m = d * (m / d) := (Nat.mul_div_cancel' hd).symm
      calc
        m / d * (n / m) = (d * (m / d) * (n / m)) / d := by
          rw [mul_assoc, Nat.mul_div_cancel_left _ hd0]
        _ = n / d := by rw [← hdm, ← hmn]
  let K₀ := zmodSuperclassOf 𝒜 x₀
  have hK₀_mem : K₀ ∈ 𝒜.superclasses := zmodSuperclassOf_mem 𝒜 x₀
  have hK₀_orb := h𝒜.superclass_eq_layerStab_orbit hd hK₀_mem (self_mem_zmodSuperclassOf 𝒜 x₀) hx₀d
  have hK_T : (Subtype.val : zmodSubgroup n m → _) '' (e '' K₀) ∈ 𝒯.superclasses := by
    have hK₀_m : K₀ ∈ ((𝒯.restrict (zmodSubgroup n m) (isPureLayer_iff.mp h𝒯 _)).map
        e.symm).superclasses := hK₀_mem
    rw [SupercharacterTheory.map_superclasses,
      SupercharacterTheory.restrict_superclasses] at hK₀_m
    obtain ⟨K₁, hK₁, hK₁_eq⟩ := hK₀_m
    rw [Set.mem_ofPred_eq] at hK₁
    dsimp only at hK₁_eq
    rw [← hK₁_eq]
    simpa [Set.image_image] using hK₁
  have hx₀_in : zmodLayerGen n d ∈ (Subtype.val : zmodSubgroup n m → _) '' (e '' K₀) :=
    ⟨e x₀, ⟨x₀, self_mem_zmodSuperclassOf 𝒜 x₀, rfl⟩, hx₀_map⟩
  have hsub_layer : (Subtype.val : zmodSubgroup n m → _) '' (e '' K₀) ⊆ zmodOrderLayer n d :=
    mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer (dvd_trans hd hm)) ▸
      h𝒯.subset_orderLayer_of_mem hK_T hx₀_in
  refine eq_layerStab_of_orbit (dvd_trans hd hm) hK_T hx₀_in
    (zmodLayerGen_mem_orderLayer (dvd_trans hd hm)) ?_
  rw [Set.inter_eq_self_of_subset_left hsub_layer, hK₀_orb, Set.image_image, Set.image_image]
  refine Set.image_congr' rfl fun v ↦ ?_
  rw [map_pow, Subgroup.coe_pow, hx₀_map]

/-- **Deflation stabilizer formula**: deflating a pure-layer theory `𝒯` by `zmodSubgroup n (n / m)`
maps `layerStab 𝒯 (d * (n / m))` via `ZMod.unitsMap` onto `layerStab` of the quotient at `d ∣ m`. -/
theorem layerStab_deflate_map {n m d : ℕ} [NeZero n] [NeZero m] (hm : m ∣ n) (hd : d ∣ m)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hdq : d * (n / m) ∣ n :=
      dvd_trans (Nat.mul_dvd_mul_right hd (n / m)) (dvd_of_eq (Nat.mul_div_cancel' hm))) :
    layerStab
      ((𝒯.deflate (zmodSubgroup n (n / m)) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodQuotientMulEquiv hm)) d hd =
      (layerStab 𝒯 (d * (n / m)) hdq).map (ZMod.unitsMap (dvd_mul_right d (n / m))) := by
  let H_q := zmodSubgroup n (n / m)
  let e_quot := zmodQuotientMulEquiv hm
  let ℬ := (𝒯.deflate H_q (isPureLayer_iff.mp h𝒯 _)).map e_quot
  have hℬ : IsPureLayer ℬ := h𝒯.deflate_map hm
  let z₀ := zmodLayerGen n (d * (n / m))
  have hz₀_ord : z₀ ∈ zmodOrderLayer n (d * (n / m)) := zmodLayerGen_mem_orderLayer hdq
  have hdiv_eq : n / (d * (n / m)) = m / d := by
    set q := n / m
    have hnq : n = m * q := (Nat.mul_div_cancel' hm).symm
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
      NeZero.ne n (by rw [h0, mul_zero] at hnq; exact hnq)
    rw [hnq, mul_comm d q, mul_comm m q, Nat.mul_div_mul_left _ _ hq0]
  have hπ_z₀ : e_quot (QuotientGroup.mk' H_q z₀) = zmodLayerGen m d := by
    dsimp only [z₀, e_quot]
    rw [zmodLayerGen_def, hdiv_eq, zmodQuotientMulEquiv_mk, map_natCast, zmodLayerGen_def]
  let K := zmodSuperclassOf 𝒯 z₀
  have hK_orb := h𝒯.superclass_eq_layerStab_orbit hdq (zmodSuperclassOf_mem 𝒯 z₀)
    (self_mem_zmodSuperclassOf 𝒯 z₀) hz₀_ord
  let K_bar : Set (Multiplicative (ZMod m)) := e_quot '' (QuotientGroup.mk' H_q '' K)
  have hK_bar_mem : K_bar ∈ ℬ.superclasses := by
    dsimp only [ℬ, K_bar]
    rw [SupercharacterTheory.map_superclasses]
    refine ⟨QuotientGroup.mk' H_q '' K, ?_, rfl⟩
    rw [SupercharacterTheory.deflate_superclasses]
    exact ⟨K, zmodSuperclassOf_mem 𝒯 z₀, rfl⟩
  have hx₀_bar : zmodLayerGen m d ∈ K_bar :=
    ⟨QuotientGroup.mk' H_q z₀, ⟨z₀, self_mem_zmodSuperclassOf 𝒯 z₀, rfl⟩, hπ_z₀⟩
  have hsub_bar : K_bar ⊆ zmodOrderLayer m d :=
    mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hd) ▸
      hℬ.subset_orderLayer_of_mem hK_bar_mem hx₀_bar
  symm
  refine eq_layerStab_of_orbit hd hK_bar_mem hx₀_bar (zmodLayerGen_mem_orderLayer hd) ?_
  rw [Set.inter_eq_self_of_subset_left hsub_bar]
  dsimp only [K_bar, K]
  rw [hK_orb, Set.image_image, Set.image_image, Subgroup.coe_map, Set.image_image]
  refine Set.image_congr' rfl fun w ↦ ?_
  rw [map_pow, map_pow, hπ_z₀]
  have hd0 : d ≠ 0 := fun h0 ↦ NeZero.ne m (zero_dvd_iff.mp (h0 ▸ hd))
  have _ : NeZero d := ⟨hd0⟩
  have _ : NeZero (d * (n / m)) := ⟨fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hdq))⟩
  have hxd : (zmodLayerGen m d) ^ d = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      (dvd_of_eq (mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer hd)))
  have hcast : (ZMod.unitsMap (dvd_mul_right d (n / m)) w : ZMod d) =
      ((w : ZMod (d * (n / m))).val : ZMod d) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  rw [hcast, ZMod.val_natCast]
  conv_lhs =>
    rw [← Nat.mod_add_div (w : ZMod (d * (n / m))).val d, pow_add, pow_mul, hxd, one_pow, mul_one]

/-! ### 3. Gauss-Period Non-Vanishing and Automorphism-Orbit Self-Duality -/

private theorem exists_prime_pow_mul_not_dvd {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hdvd : q ∣ m) : ∃ a r : ℕ, 1 ≤ a ∧ 0 < r ∧ ¬ q ∣ r ∧ m = q ^ a * r := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨m', rfl⟩ := hdvd
    have hm'0 : 0 < m' := Nat.pos_of_mul_pos_left hm
    have hm'_lt : m' < q * m' := lt_mul_of_one_lt_left hm'0 hq.one_lt
    by_cases hqm' : q ∣ m'
    · obtain ⟨a', r, ha', hr0, hqr, rfl⟩ := ih m' hm'_lt hm'0 hqm'
      exact ⟨a' + 1, r, by omega, hr0, hqr, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨1, m', le_rfl, hm'0, hqm', by rw [pow_one]⟩

private theorem not_dvd_totient_of_forall_prime_lt {r q : ℕ} (hr : 0 < r) (hq : q.Prime)
    (hlt : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r → ℓ < q) : ¬ q ∣ r.totient := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr1 : r = 1
    · subst hr1
      rw [Nat.totient_one]
      exact fun hd ↦ not_le_of_gt hq.one_lt (Nat.le_of_dvd zero_lt_one hd)
    · obtain ⟨ℓ, hℓ_pr, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hr1
      obtain ⟨b, r', hb, hr'0, hℓr', rfl⟩ := exists_prime_pow_mul_not_dvd hr hℓ_pr hℓ_dvd
      have hℓ_lt : ℓ < q := hlt ℓ hℓ_pr (dvd_trans (dvd_pow_self ℓ (by omega)) (dvd_mul_right _ _))
      have hcop : (ℓ ^ b).Coprime r' := (hℓ_pr.coprime_iff_not_dvd.mpr hℓr').pow_left b
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow hℓ_pr (by omega)]
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with hd1 | hd2
      · rcases hq.dvd_mul.mp hd1 with hd_pow | hd_sub
        · exact not_le_of_gt hℓ_lt (Nat.le_of_dvd hℓ_pr.pos (hq.dvd_of_dvd_pow hd_pow))
        · have hsub_pos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ_pr.one_lt
          exact not_le_of_gt (lt_trans (Nat.sub_lt hℓ_pr.pos zero_lt_one) hℓ_lt)
            (Nat.le_of_dvd hsub_pos hd_sub)
      · have hℓb_gt : 1 < ℓ ^ b := one_lt_pow₀ hℓ_pr.one_lt (by omega)
        exact ih r' (lt_mul_of_one_lt_left hr'0 hℓb_gt) hr'0
          (fun p hp hpr' ↦ hlt p hp (dvd_mul_of_dvd_right hpr' _)) hd2

private theorem one_add_prime_pow_pow_zmod (q b k : ℕ) (hb : 1 ≤ b) :
    ((1 + (q ^ b : ZMod (q ^ (b + 1)))) ^ k : ZMod (q ^ (b + 1))) =
      1 + (k : ZMod (q ^ (b + 1))) * (q ^ b : ZMod (q ^ (b + 1))) := by
  let x : ZMod (q ^ (b + 1)) := (q ^ b : ZMod (q ^ (b + 1)))
  have hsq : x * x = 0 := by
    dsimp only [x]
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow q (by omega)
  change (1 + x) ^ k = 1 + (k : ZMod (q ^ (b + 1))) * x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + x) k, ih, Nat.cast_succ]
    calc
      (1 + (k : ZMod (q ^ (b + 1))) * x) * (1 + x)
        = 1 + ((k : ZMod (q ^ (b + 1))) + 1) * x +
            (k : ZMod (q ^ (b + 1))) * (x * x) := by ring
      _ = 1 + ((k : ZMod (q ^ (b + 1))) + 1) * x := by rw [hsq, mul_zero, add_zero]

/-- **Gauss-period non-vanishing for radical-free unit subgroups**: if `H ≤ (ZMod m)ˣ` has trivial
intersection with `ker ((ZMod m)ˣ →* (ZMod (m / q))ˣ)` for every prime `q` with `q ^ 2 ∣ m`, then
`∑ u : H, ζ ^ (u.1 : ZMod m).val ≠ 0` for every primitive `m`-th root of unity `ζ ∈ ℂ`. -/
theorem cyclotomic_unitSubgroup_sum_ne_zero {m : ℕ} [hm_nz : NeZero m] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (H : Subgroup (ZMod m)ˣ) [Fintype H]
    (hrad : ∀ (q : ℕ), q.Prime → (hq2 : q ^ 2 ∣ m) →
      ∀ u ∈ H, ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1
        → u = 1) :
    ∑ u : H, ζ ^ (u.val : ZMod m).val ≠ 0 := by
  classical
  induction m using Nat.strong_induction_on generalizing hm_nz ζ with
  | _ m ih =>
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    by_cases hm1 : m = 1
    · subst hm1
      have : Subsingleton (ZMod 1)ˣ := inferInstance
      let _ : Unique H :=
        { default := ⟨1, H.one_mem⟩
          uniq := fun u ↦ Subtype.ext (Subsingleton.elim u.val 1) }
      rw [Finset.univ_unique, Finset.sum_singleton]
      change ζ ^ (((1 : (ZMod 1)ˣ) : ZMod 1)).val ≠ 0
      have hv0 : (((1 : (ZMod 1)ˣ) : ZMod 1)).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
      rw [hv0, pow_zero]
      exact one_ne_zero
    · obtain ⟨p₀, hp₀_pr, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hm1
      have hpf_ne : m.primeFactors.Nonempty :=
        ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀_pr, hp₀_dvd, hm0.ne'⟩⟩
      obtain ⟨q, hq_mem, hq_max_pf⟩ :
          ∃ q ∈ m.primeFactors, ∀ ℓ ∈ m.primeFactors, ℓ ≤ q :=
        ⟨m.primeFactors.max' hpf_ne, Finset.max'_mem _ hpf_ne,
         fun ℓ hℓ ↦ Finset.le_max' _ ℓ hℓ⟩
      obtain ⟨hq_pr, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq_mem
      have hq_max : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ≤ q := fun ℓ hℓ hℓm ↦
        hq_max_pf ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓm, hm0.ne'⟩)
      obtain ⟨a, r, ha, hr_pos, hqr, hm_eq⟩ := exists_prime_pow_mul_not_dvd hm0 hq_pr hq_dvd
      have hqa_pos : 0 < q ^ a := pow_pos hq_pr.pos a
      have hqa_gt1 : 1 < q ^ a := one_lt_pow₀ hq_pr.one_lt (by omega)
      have hr_lt : r < m := hm_eq ▸ lt_mul_of_one_lt_left hr_pos hqa_gt1
      have hq_cop_r : q.Coprime r := hq_pr.coprime_iff_not_dvd.mpr hqr
      have hcop : (q ^ a).Coprime r := hq_cop_r.pow_left a
      have hr_primes_lt : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r → ℓ < q := fun ℓ hℓ hℓr ↦
        lt_of_le_of_ne (hq_max ℓ hℓ (hm_eq ▸ dvd_mul_of_dvd_right hℓr _))
          (fun hEq ↦ hqr (hEq ▸ hℓr))
      have _ : NeZero r := ⟨hr_pos.ne'⟩
      have _ : NeZero (q ^ a) := ⟨hqa_pos.ne'⟩
      have hq_cop_card : q.Coprime (Fintype.card (ZMod r)ˣ) := by
        rw [ZMod.card_units_eq_totient]
        exact hq_pr.coprime_iff_not_dvd.mpr (not_dvd_totient_of_forall_prime_lt hr_pos hq_pr
          hr_primes_lt)
      have ih_r := @ih r hr_lt ‹NeZero r›
      clear ih hr_lt hq_max hq_dvd hq_max_pf hq_mem hpf_ne hp₀_dvd hp₀_pr p₀ hm1 hm0
      subst hm_eq
      let e_ring : ZMod (q ^ a * r) ≃+* ZMod (q ^ a) × ZMod r := ZMod.chineseRemainder hcop
      let e_units : (ZMod (q ^ a * r))ˣ ≃* (ZMod (q ^ a))ˣ × (ZMod r)ˣ :=
        (Units.mapEquiv e_ring.toMulEquiv).trans MulEquiv.prodUnits
      have he_fst : ∀ u : (ZMod (q ^ a * r))ˣ,
          (e_units u).1 = ZMod.unitsMap (dvd_mul_right (q ^ a) r) u := fun u ↦ by
        apply Units.ext
        change (e_ring (u : ZMod (q ^ a * r))).1 =
          ZMod.castHom (dvd_mul_right (q ^ a) r) (ZMod (q ^ a)) (u : ZMod (q ^ a * r))
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (q ^ a * r))]
        conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod (q ^ a * r))]
        rw [map_natCast, map_natCast]; rfl
      have he_snd : ∀ u : (ZMod (q ^ a * r))ˣ,
          (e_units u).2 = ZMod.unitsMap (dvd_mul_left r (q ^ a)) u := fun u ↦ by
        apply Units.ext
        change (e_ring (u : ZMod (q ^ a * r))).2 =
          ZMod.castHom (dvd_mul_left r (q ^ a)) (ZMod r) (u : ZMod (q ^ a * r))
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (q ^ a * r))]
        conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod (q ^ a * r))]
        rw [map_natCast, map_natCast]; rfl
      -- Construct primitive `(q ^ a)`-th and `r`-th roots `ω` and `ξ` decomposing `ζ^{u.val}`:
      let r_unit : (ZMod (q ^ a))ˣ := ZMod.unitOfCoprime r hcop.symm
      let qa_unit : (ZMod r)ˣ := ZMod.unitOfCoprime (q ^ a) hcop
      let ω : ℂ := (ζ ^ r) ^ ((r_unit⁻¹ : (ZMod (q ^ a))ˣ) : ZMod (q ^ a)).val
      let ξ : ℂ := (ζ ^ (q ^ a)) ^ ((qa_unit⁻¹ : (ZMod r)ˣ) : ZMod r).val
      have hω : IsPrimitiveRoot ω (q ^ a) :=
        (IsPrimitiveRoot.pow (mul_pos hqa_pos hr_pos) hζ (mul_comm (q ^ a) r)).pow_of_coprime _
          (ZMod.val_coe_unit_coprime r_unit⁻¹)
      have hξ : IsPrimitiveRoot ξ r :=
        (IsPrimitiveRoot.pow (mul_pos hqa_pos hr_pos) hζ rfl).pow_of_coprime _
          (ZMod.val_coe_unit_coprime qa_unit⁻¹)
      have hζ_decomp : ∀ u : (ZMod (q ^ a * r))ˣ,
          ζ ^ (u : ZMod (q ^ a * r)).val =
            ω ^ ((e_units u).1 : ZMod (q ^ a)).val * ξ ^ ((e_units u).2 : ZMod r).val := fun u ↦ by
        dsimp only [ω, ξ]
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        set E : ℕ := r * (((r_unit⁻¹ : (ZMod (q ^ a))ˣ) : ZMod (q ^ a)).val *
            ((e_units u).1 : ZMod (q ^ a)).val) +
          q ^ a * (((qa_unit⁻¹ : (ZMod r)ˣ) : ZMod r).val *
            ((e_units u).2 : ZMod r).val)
        have hE_cast : (E : ZMod (q ^ a * r)) = (u : ZMod (q ^ a * r)) := by
          apply e_ring.injective
          apply Prod.ext
          · rw [map_natCast]
            have hu1 : (e_ring (u : ZMod (q ^ a * r))).1 = ((e_units u).1 : ZMod (q ^ a)) := rfl
            rw [hu1]
            change ((E : ZMod (q ^ a))) = ((e_units u).1 : ZMod (q ^ a))
            have hr_inv : (r : ZMod (q ^ a)) * ((r_unit⁻¹ : (ZMod (q ^ a))ˣ) : ZMod (q ^ a)) = 1 :=
              r_unit.mul_inv
            have hqa0 : ((q : ZMod (q ^ a)) ^ a) = 0 := by
              rw [← Nat.cast_pow, ZMod.natCast_self]
            dsimp only [E]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            rw [← mul_assoc (r : ZMod (q ^ a)), hr_inv, one_mul, hqa0, zero_mul, add_zero]
          · rw [map_natCast]
            have hu2 : (e_ring (u : ZMod (q ^ a * r))).2 = ((e_units u).2 : ZMod r) := rfl
            rw [hu2]
            change ((E : ZMod r)) = ((e_units u).2 : ZMod r)
            have hqa_inv :
                ((q : ZMod r) ^ a) * ((qa_unit⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := by
              rw [← Nat.cast_pow]
              exact qa_unit.mul_inv
            have hr0 : (r : ZMod r) = 0 := ZMod.natCast_self r
            dsimp only [E]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            rw [hr0, zero_mul, zero_add, ← mul_assoc ((q : ZMod r) ^ a), hqa_inv, one_mul]
        have hmod : E % (q ^ a * r) = (u : ZMod (q ^ a * r)).val := by
          rw [← ZMod.val_natCast, hE_cast]
        conv_rhs =>
          rw [← Nat.mod_add_div E (q ^ a * r), hmod, pow_add, pow_mul, hζ.pow_eq_one,
            one_pow, mul_one]
      -- Minimal polynomial `minpoly F ω = Polynomial.cyclotomic (q ^ a) F` over `F = ℚ⟮ξ⟯`:
      let F : IntermediateField ℚ ℂ := ℚ⟮ξ⟯
      have hξ_int : IsIntegral ℚ ξ := (hξ.isIntegral hr_pos).tower_top
      have _ : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hξ_int
      have hfin_F_le : Module.finrank ℚ F ≤ r.totient := by
        rw [IntermediateField.adjoin.finrank hξ_int]
        have hroot_ξ : Polynomial.aeval ξ (Polynomial.cyclotomic r ℚ) = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
            Polynomial.map_cyclotomic r (algebraMap ℚ ℂ)]
          exact (hξ.isRoot_cyclotomic hr_pos).eq_zero
        exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ ξ hroot_ξ)
          (Polynomial.cyclotomic_ne_zero r ℚ)).trans_eq (Polynomial.natDegree_cyclotomic r ℚ)
      let L_F : IntermediateField F ℂ := F⟮ω⟯
      have hω_int_Q : IsIntegral ℚ ω := (hω.isIntegral hqa_pos).tower_top
      have hω_int_F : IsIntegral F ω := hω_int_Q.tower_top
      have _ : FiniteDimensional F L_F := IntermediateField.adjoin.finiteDimensional hω_int_F
      have hdeg_ge : (q ^ a).totient ≤ (minpoly F ω).natDegree := by
        have _ : IsScalarTower ℚ F L_F :=
          ⟨fun c y z ↦ by
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
              map_mul, mul_assoc]
            congr 1⟩
        have _ : FiniteDimensional ℚ L_F := Module.Finite.trans F L_F
        let x_ω : L_F := ⟨ω, IntermediateField.mem_adjoin_simple_self F ω⟩
        let x_ξ : L_F := ⟨ξ, L_F.algebraMap_mem ⟨ξ, IntermediateField.mem_adjoin_simple_self ℚ ξ⟩⟩
        have hx_ω : IsPrimitiveRoot x_ω (q ^ a) :=
          ⟨Subtype.ext (by simpa using hω.pow_eq_one),
           fun l hl ↦ hω.dvd_of_pow_eq_one l (by simpa using congrArg Subtype.val hl)⟩
        have hx_ξ : IsPrimitiveRoot x_ξ r :=
          ⟨Subtype.ext (by simpa using hξ.pow_eq_one),
           fun l hl ↦ hξ.dvd_of_pow_eq_one l (by simpa using congrArg Subtype.val hl)⟩
        have hlcm := IsPrimitiveRoot.lcm_totient_le_finrank hx_ω hx_ξ
          (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hqa_pos hr_pos))
        rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, ← Module.finrank_mul_finrank ℚ F L_F,
          IntermediateField.adjoin.finrank hω_int_F] at hlcm
        have hr_tot_pos : 0 < r.totient := Nat.totient_pos.mpr hr_pos
        nlinarith
      have hdvd_min : minpoly F ω ∣ Polynomial.cyclotomic (q ^ a) F := by
        refine minpoly.dvd F ω ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          Polynomial.map_cyclotomic (q ^ a) (algebraMap F ℂ)]
        exact (hω.isRoot_cyclotomic hqa_pos).eq_zero
      have hmin_eq : minpoly F ω = Polynomial.cyclotomic (q ^ a) F := by
        obtain ⟨R_poly, hR⟩ := hdvd_min
        have hR0 : R_poly ≠ 0 := fun h0 ↦
          Polynomial.cyclotomic_ne_zero (q ^ a) F (by rw [hR, h0, mul_zero])
        have hdeg_sum : (Polynomial.cyclotomic (q ^ a) F).natDegree =
            (minpoly F ω).natDegree + R_poly.natDegree := by
          rw [hR, Polynomial.natDegree_mul (minpoly.ne_zero hω_int_F) hR0]
        rw [Polynomial.natDegree_cyclotomic] at hdeg_sum
        have hR_deg0 : R_poly.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg0] at hR
        have hlead := congrArg Polynomial.leadingCoeff hR
        rw [(Polynomial.cyclotomic.monic (q ^ a) F).leadingCoeff, Polynomial.leadingCoeff_mul,
          (minpoly.monic hω_int_F).leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at hlead
        rw [hR, ← hlead, Polynomial.C_1, mul_one]
      -- Assume the Gauss period vanishes and derive a contradiction:
      intro hsum_zero
      have coeff_sum_eq : ∀ (s : Finset ℕ) (g : ℕ → Polynomial F) (k : ℕ),
          (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k :=
        fun s g k ↦ map_sum (Polynomial.lcoeff F k) g s
      obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
      have : Fact (1 < q ^ (b + 1)) := ⟨hqa_gt1⟩
      let ξ_F : F := ⟨ξ, IntermediateField.mem_adjoin_simple_self ℚ ξ⟩
      let c_F : ℕ → F := fun j ↦
        ∑ u : H, if ((e_units u.val).1 : ZMod (q ^ (b + 1))).val = j
          then ξ_F ^ ((e_units u.val).2 : ZMod r).val else 0
      let P : Polynomial F := ∑ j ∈ Finset.range (q ^ (b + 1)), Polynomial.monomial j (c_F j)
      have hP_coeff_lt : ∀ j < q ^ (b + 1), P.coeff j = c_F j := fun j hj ↦ by
        rw [coeff_sum_eq]
        rw [Finset.sum_eq_single j]
        · exact Polynomial.coeff_monomial_same j (c_F j)
        · intro i _ hij; exact Polynomial.coeff_monomial_of_ne (c_F i) hij.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      have hP_coeff_ge : ∀ j, q ^ (b + 1) ≤ j → P.coeff j = 0 := fun j hj ↦ by
        rw [coeff_sum_eq]
        refine Finset.sum_eq_zero fun i hi ↦ Polynomial.coeff_monomial_of_ne (c_F i) fun hji ↦ ?_
        exact absurd (hji ▸ Finset.mem_range.mp hi) (not_lt.mpr hj)
      have haeval_P : Polynomial.aeval ω P = 0 := by
        dsimp only [P]
        rw [map_sum]
        simp_rw [Polynomial.aeval_monomial, c_F, map_sum, apply_ite (algebraMap F ℂ), map_pow,
          map_zero, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hξ_coe : algebraMap F ℂ ξ_F = ξ := rfl
        have hinner : ∀ u : H,
            (∑ x ∈ Finset.range (q ^ (b + 1)),
              (if ((e_units u.val).1 : ZMod (q ^ (b + 1))).val = x
                then (algebraMap F ℂ ξ_F) ^ ((e_units u.val).2 : ZMod r).val else 0) * ω ^ x) =
              ζ ^ (u.val : ZMod (q ^ (b + 1) * r)).val := fun u ↦ by
          rw [Finset.sum_eq_single ((e_units u.val).1 : ZMod (q ^ (b + 1))).val]
          · simp only [ite_true]
            rw [hξ_coe, mul_comm, ← hζ_decomp u.val]
          · intro x _ hne
            rw [ite_eq_right hne.symm, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (ZMod.val_lt _)) hnot
        simp_rw [hinner]
        exact hsum_zero
      have hdvd_P : Polynomial.cyclotomic (q ^ (b + 1)) F ∣ P :=
        hmin_eq ▸ minpoly.dvd F ω haeval_P
      obtain ⟨Q, hQ⟩ := hdvd_P
      have hQ_coeff_ge : ∀ k, q ^ b ≤ k → Q.coeff k = 0 := fun k hk ↦ by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · have hP0 : P ≠ 0 := by
            rw [hQ]
            exact mul_ne_zero (Polynomial.cyclotomic_ne_zero (q ^ (b + 1)) F) hQ0
          have hP_deg_lt : P.natDegree < q ^ (b + 1) := by
            by_contra hge
            exact hP0 (Polynomial.leadingCoeff_eq_zero.mp (hP_coeff_ge _ (not_lt.mp hge)))
          have hmul_deg : P.natDegree = (q ^ (b + 1)).totient + Q.natDegree := by
            rw [hQ, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero (q ^ (b + 1)) F) hQ0,
              Polynomial.natDegree_cyclotomic]
          have htot_qa : (q ^ (b + 1)).totient = q ^ b * (q - 1) :=
            Nat.totient_prime_pow hq_pr (Nat.succ_pos b)
          have hqa_split : q ^ (b + 1) = q ^ b * (q - 1) + q ^ b := by
            rw [pow_succ]
            cases q with
            | zero => exact absurd hq_pr Nat.not_prime_zero
            | succ q' => simp [Nat.mul_succ]
          have hQ_deg_lt : Q.natDegree < q ^ b := by omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQ_deg_lt hk)
      have hcoeff_const : ∀ r₀ < q ^ b, ∀ s < q,
          P.coeff (r₀ + q ^ b * s) = Q.coeff r₀ := fun r₀ hr₀ s hs ↦ by
        rw [hQ, Polynomial.cyclotomic_prime_pow_eq_geom_sum hq_pr, Finset.sum_mul, coeff_sum_eq]
        simp_rw [← pow_mul, Polynomial.coeff_X_pow_mul']
        rw [Finset.sum_eq_single s]
        · have hle : q ^ b * s ≤ r₀ + q ^ b * s := Nat.le_add_left _ _
          rw [ite_eq_left hle, Nat.add_sub_cancel]
        · intro t ht hts
          have ht_lt : t < q := Finset.mem_range.mp ht
          rcases lt_or_gt_of_ne hts with hlt | hgt
          · have hle : q ^ b * t ≤ r₀ + q ^ b * s :=
              le_trans (Nat.mul_le_mul_left _ hlt.le) (Nat.le_add_left _ _)
            rw [ite_eq_left hle]
            refine hQ_coeff_ge _ ?_
            have h1 : q ^ b * (t + 1) ≤ q ^ b * s := Nat.mul_le_mul_left _ hlt
            rw [mul_add, mul_one] at h1
            omega
          · refine ite_eq_right fun hle ↦ ?_
            have h1 : q ^ b * (s + 1) ≤ q ^ b * t := Nat.mul_le_mul_left _ hgt
            rw [mul_add, mul_one] at h1
            omega
        · exact fun hnot ↦ absurd (Finset.mem_range.mpr hs) hnot
      -- Deduce `c_F 1 = 0` in both `b = 0` (`a = 1`) and `1 ≤ b` (`a ≥ 2`):
      have hc1_zero : c_F 1 = 0 := by
        by_cases hb0 : b = 0
        · have h0_eq := hcoeff_const 0 (by simp [hb0]) 0 hq_pr.pos
          have h1_eq := hcoeff_const 0 (by simp [hb0]) 1 hq_pr.one_lt
          simp only [hb0, pow_zero, one_mul, zero_add] at h0_eq h1_eq
          rw [← hP_coeff_lt 1 hqa_gt1, h1_eq, ← h0_eq, hP_coeff_lt 0 hqa_pos]
          refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hv0 ↦ by simp at hv0
        · have hb1 : 1 ≤ b := by omega
          have hqb_gt1 : 1 < q ^ b := one_lt_pow₀ hq_pr.one_lt hb0
          have h0_eq := hcoeff_const 1 hqb_gt1 0 hq_pr.pos
          have h1_eq := hcoeff_const 1 hqb_gt1 1 hq_pr.one_lt
          simp only [mul_zero, add_zero, mul_one] at h0_eq h1_eq
          have hlt_1qb : 1 + q ^ b < q ^ (b + 1) := by
            rw [pow_succ]
            have : 2 ≤ q := hq_pr.two_le
            nlinarith
          rw [← hP_coeff_lt 1 hqa_gt1, h0_eq, ← h1_eq, hP_coeff_lt (1 + q ^ b) hlt_1qb]
          refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hv_eq ↦ ?_
          let N_r := Fintype.card (ZMod r)ˣ
          let u' : (ZMod (q ^ (b + 1) * r))ˣ := u.val ^ N_r
          have hu'_H : u' ∈ H := H.pow_mem u.property N_r
          have hq2_dvd : q ^ 2 ∣ q ^ (b + 1) * r :=
            dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) r
          have hdiv_q : q ^ (b + 1) * r / q = q ^ b * r := by
            rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hq_pr.pos]
          have hu'_val_qa :
              ((e_units u.val).1 : ZMod (q ^ (b + 1))) = 1 + (q ^ b : ZMod (q ^ (b + 1))) := by
            apply ZMod.val_injective (q ^ (b + 1))
            rw [hv_eq, show (1 : ZMod (q ^ (b + 1))) + (q ^ b : ZMod (q ^ (b + 1))) =
              ((1 + q ^ b : ℕ) : ZMod (q ^ (b + 1))) by push_cast; rfl,
              ZMod.val_natCast_of_lt hlt_1qb]
          have hu'_proj1 : ZMod.unitsMap
              (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2_dvd)) u' = 1 := by
            have _ : NeZero (q ^ b) := ⟨(pow_pos hq_pr.pos b).ne'⟩
            have _ : NeZero (q ^ (b + 1) * r / q) := ⟨by rw [hdiv_q]; positivity⟩
            let hcop_b : (q ^ b).Coprime r := hq_cop_r.pow_left b
            apply Units.ext
            rw [Units.val_one]
            have hcast_eq : (ZMod.unitsMap
                (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2_dvd)) u' :
                  ZMod (q ^ (b + 1) * r / q)) =
                    ((u' : ZMod (q ^ (b + 1) * r)).val : ZMod (q ^ (b + 1) * r / q)) := by
              rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
            rw [hcast_eq]
            have hmod_qb : ((u' : ZMod (q ^ (b + 1) * r)).val : ZMod (q ^ b)) = 1 := by
              have h1 : ZMod.castHom (pow_dvd_pow q (Nat.le_succ b) : q ^ b ∣ q ^ (b + 1))
                  (ZMod (q ^ b)) (((e_units u').1 : ZMod (q ^ (b + 1)))) = 1 := by
                have he1 : (e_units u').1 = (e_units u.val).1 ^ N_r := map_pow (MonoidHom.fst _ _
                  |>.comp e_units.toMonoidHom) u.val N_r
                have hval : ((e_units u').1 : ZMod (q ^ (b + 1))) =
                    (1 + (q ^ b : ZMod (q ^ (b + 1)))) ^ N_r := by
                  rw [he1, Units.val_pow_eq_pow_val, hu'_val_qa]
                rw [hval, map_pow, map_add, map_one, map_pow, map_natCast, ← Nat.cast_pow,
                  ZMod.natCast_self, add_zero, one_pow]
              rw [he_fst u', ZMod.unitsMap_val, ZMod.cast_eq_val, map_natCast] at h1
              exact h1
            have hmod_r : ((u' : ZMod (q ^ (b + 1) * r)).val : ZMod r) = 1 := by
              have he2 : (e_units u').2 = 1 := by
                change (e_units (u.val ^ N_r)).2 = 1
                rw [map_pow, Prod.pow_snd, pow_card_eq_one]
              have h2 := congrArg Units.val (he_snd u' |>.symm.trans he2)
              rwa [ZMod.unitsMap_val, ZMod.cast_eq_val] at h2
            have hm1 : (u' : ZMod (q ^ (b + 1) * r)).val ≡ 1 [MOD q ^ b] :=
              (ZMod.natCast_eq_natCast_iff _ 1 (q ^ b)).mp (by rw [Nat.cast_one]; exact hmod_qb)
            have hm2 : (u' : ZMod (q ^ (b + 1) * r)).val ≡ 1 [MOD r] :=
              (ZMod.natCast_eq_natCast_iff _ 1 r).mp (by rw [Nat.cast_one]; exact hmod_r)
            have hm_prod : (u' : ZMod (q ^ (b + 1) * r)).val ≡ 1 [MOD q ^ (b + 1) * r / q] := by
              rw [hdiv_q]
              exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_b).mp ⟨hm1, hm2⟩
            simpa only [Nat.cast_one] using
              (ZMod.natCast_eq_natCast_iff _ 1 (q ^ (b + 1) * r / q)).mpr hm_prod
          have hu'1 : u' = 1 := hrad q hq_pr hq2_dvd u' hu'_H hu'_proj1
          have he1_one : ((e_units u').1 : ZMod (q ^ (b + 1))) = 1 := by
            rw [hu'1, map_one]; rfl
          have he1_pow :
              ((e_units u').1 : ZMod (q ^ (b + 1))) = (1 + (q ^ b : ZMod (q ^ (b + 1)))) ^ N_r := by
            change ((e_units (u.val ^ N_r)).1 : ZMod (q ^ (b + 1))) = _
            rw [map_pow, Prod.pow_fst, Units.val_pow_eq_pow_val, hu'_val_qa]
          rw [one_add_prime_pow_pow_zmod q b N_r hb1, he1_one, left_eq_add,
            ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ'] at he1_pow
          have hq_dvd_Nr : q ∣ N_r :=
            (Nat.mul_dvd_mul_iff_right (pow_pos hq_pr.pos b)).mp he1_pow
          exact absurd hq_dvd_Nr (hq_pr.coprime_iff_not_dvd.mp hq_cop_card)
      -- Compare `c_F 1 = 0` with the induction hypothesis on `H_r ≤ (ZMod r)ˣ`:
      let ι_r : (ZMod r)ˣ →* (ZMod (q ^ (b + 1) * r))ˣ :=
        e_units.symm.toMonoidHom.comp (MonoidHom.inr (ZMod (q ^ (b + 1)))ˣ (ZMod r)ˣ)
      let H_r : Subgroup (ZMod r)ˣ := H.comap ι_r
      let _ : Fintype H_r := Fintype.ofFinite H_r
      have hH_r_rad : ∀ (ℓ : ℕ), ℓ.Prime → (hℓ2 : ℓ ^ 2 ∣ r) →
          ∀ w ∈ H_r,
            ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self ℓ (by decide)) hℓ2)) w = 1 →
              w = 1 := fun ℓ hℓ_pr hℓ2 w hw hw1 ↦ by
        have hℓ_dvd_r : ℓ ∣ r := dvd_trans (dvd_pow_self ℓ (by decide)) hℓ2
        have hℓ2_m : ℓ ^ 2 ∣ q ^ (b + 1) * r := dvd_mul_of_dvd_right hℓ2 (q ^ (b + 1))
        have hdiv_ℓ : q ^ (b + 1) * r / ℓ = q ^ (b + 1) * (r / ℓ) :=
          Nat.mul_div_assoc (q ^ (b + 1)) hℓ_dvd_r
        have hcop_ℓ : (q ^ (b + 1)).Coprime (r / ℓ) :=
          hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hℓ_dvd_r)
        have hproj : ZMod.unitsMap
            (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self ℓ (by decide)) hℓ2_m)) (ι_r w) = 1 := by
          apply Units.ext
          rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
          have h1_qa : (((ι_r w : ZMod (q ^ (b + 1) * r)).val : ℕ) : ZMod (q ^ (b + 1))) = 1 := by
            have he1 : (e_units (ι_r w)).1 = 1 := by simp [ι_r]
            have h := congrArg Units.val ((he_fst (ι_r w)).symm.trans he1)
            rwa [ZMod.unitsMap_val, ZMod.cast_eq_val] at h
          have h1_rℓ : (((ι_r w : ZMod (q ^ (b + 1) * r)).val : ℕ) : ZMod (r / ℓ)) = 1 := by
            have he2 : (e_units (ι_r w)).2 = w := by simp [ι_r]
            have h := congrArg (ZMod.unitsMap
              (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self ℓ (by decide)) hℓ2)))
              ((he_snd (ι_r w)).symm.trans he2)
            rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, hw1] at h
            have hv := congrArg Units.val h
            rwa [ZMod.unitsMap_val, ZMod.cast_eq_val, Units.val_one] at hv
          have hm1 : (ι_r w : ZMod (q ^ (b + 1) * r)).val ≡ 1 [MOD q ^ (b + 1)] :=
            (ZMod.natCast_eq_natCast_iff _ 1 (q ^ (b + 1))).mp (by rw [Nat.cast_one]; exact h1_qa)
          have hm2 : (ι_r w : ZMod (q ^ (b + 1) * r)).val ≡ 1 [MOD r / ℓ] :=
            (ZMod.natCast_eq_natCast_iff _ 1 (r / ℓ)).mp (by rw [Nat.cast_one]; exact h1_rℓ)
          have hm_prod : (ι_r w : ZMod (q ^ (b + 1) * r)).val ≡ 1 [MOD q ^ (b + 1) * r / ℓ] := by
            rw [hdiv_ℓ]
            exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_ℓ).mp ⟨hm1, hm2⟩
          simpa only [Nat.cast_one] using
            (ZMod.natCast_eq_natCast_iff _ 1 (q ^ (b + 1) * r / ℓ)).mpr hm_prod
        have hι1 : ι_r w = 1 := hrad ℓ hℓ_pr hℓ2_m (ι_r w) hw hproj
        have he2 : (e_units (ι_r w)).2 = (e_units 1).2 := congrArg (fun x ↦ (e_units x).2) hι1
        simpa [ι_r] using he2
      have hsum_Hr_ne := ih_r hξ H_r hH_r_rad
      have hc1_eq_Hr : (algebraMap F ℂ) (c_F 1) = ∑ w : H_r, ξ ^ (w.val : ZMod r).val := by
        dsimp only [c_F]
        rw [map_sum]
        simp_rw [apply_ite (algebraMap F ℂ), map_pow, map_zero]
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (s := Finset.univ)
          (t := Finset.univ.filter fun u : H ↦ ((e_units u.val).1 : ZMod (q ^ (b + 1))).val = 1)
          (fun w _ ↦ ⟨ι_r w.val, w.property⟩)
          (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ι_r, ZMod.val_one]⟩)
          (fun w₁ _ w₂ _ h ↦ Subtype.ext <| by
            have h' := congrArg (fun x : H ↦ (e_units x.val).2) h
            dsimp only at h'
            simpa [ι_r] using h')
          (fun u hu ↦ by
            have hv1 : ((e_units u.val).1 : ZMod (q ^ (b + 1))).val = 1 :=
              (Finset.mem_filter.mp hu).2
            have he1 : (e_units u.val).1 = 1 :=
              Units.ext (ZMod.val_injective (q ^ (b + 1)) (by simpa [ZMod.val_one] using hv1))
            have hu_eq : ι_r (e_units u.val).2 = u.val := by
              apply e_units.injective
              ext <;> simp [ι_r, he1]
            have hw_mem : (e_units u.val).2 ∈ H_r := by
              change ι_r (e_units u.val).2 ∈ H
              rw [hu_eq]
              exact u.property
            exact ⟨⟨(e_units u.val).2, hw_mem⟩, Finset.mem_univ _, Subtype.ext hu_eq⟩)
          (fun w _ ↦ by
            dsimp only
            have he2 : (e_units (ι_r w.val)).2 = w.val := by simp [ι_r]
            rw [he2]; rfl)).symm
      rw [hc1_zero, map_zero] at hc1_eq_Hr
      exact hsum_Hr_ne hc1_eq_Hr.symm

/-- The automorphism-orbit supercharacter theory on `Multiplicative (ZMod m)` induced by a unit
subgroup `H ≤ (ZMod m)ˣ`. -/
noncomputable def autOrbitTheory {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    SupercharacterTheory (Multiplicative (ZMod m)) :=
  SupercharacterTheory.ofSubgroupAut (H.map (zmodMulAutHom m))

theorem autOrbitTheory_def {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    autOrbitTheory H = SupercharacterTheory.ofSubgroupAut (H.map (zmodMulAutHom m)) := by
  rfl

@[simp]
theorem autOrbitTheory_superclasses {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    (autOrbitTheory H).superclasses = autSuperclasses (H.map (zmodMulAutHom m)) := by
  rw [autOrbitTheory_def, SupercharacterTheory.ofSubgroupAut_superclasses]

theorem mem_autOrbitTheory_superclasses_iff {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ)
    {K : Set (Multiplicative (ZMod m))} :
    K ∈ (autOrbitTheory H).superclasses ↔
      ∃ x₀ : Multiplicative (ZMod m),
        K = (fun u : (ZMod m)ˣ ↦ zmodMulAutHom m u x₀) '' (H : Set (ZMod m)ˣ) := by
  rw [autOrbitTheory_superclasses, mem_autSuperclasses_iff]
  refine exists_congr fun x₀ ↦ ?_
  constructor
  · rintro rfl
    ext y
    simp [isConj_iff_eq]
  · rintro rfl
    ext y
    simp [isConj_iff_eq]

theorem isAutomorphismOrbit_autOrbitTheory {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    (autOrbitTheory H).IsAutomorphismOrbit :=
  autOrbitTheory_def H ▸ SupercharacterTheory.isAutomorphismOrbit_ofSubgroupAut _

theorem isPureLayer_autOrbitTheory {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    IsPureLayer (autOrbitTheory H) := by
  rw [isPureLayer_iff_forall_subset_orderLayer (n := m)]
  intro K hK
  obtain ⟨x₀, rfl⟩ := (mem_autOrbitTheory_superclasses_iff H).mp hK
  have hcard : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_eq_fintype_card]; simp [ZMod.card]
  refine ⟨orderOf x₀, dvd_trans (orderOf_dvd_natCard x₀) (dvd_of_eq hcard), ?_⟩
  rintro _ ⟨u, _, rfl⟩
  rw [mem_zmodOrderLayer_iff, MulEquiv.orderOf_eq]

theorem layerStab_autOrbitTheory {m d : ℕ} [NeZero m] (hd : d ∣ m) (H : Subgroup (ZMod m)ˣ) :
    layerStab (autOrbitTheory H) d hd = H.map (ZMod.unitsMap hd) := by
  let x₀ := zmodLayerGen m d
  have hx₀d : x₀ ∈ zmodOrderLayer m d := zmodLayerGen_mem_orderLayer hd
  have hx₀_pow : x₀ ^ d = 1 := mem_zmodOrderLayer_iff.mp hx₀d ▸ pow_orderOf_eq_one x₀
  let K : Set (Multiplicative (ZMod m)) :=
    (fun u : (ZMod m)ˣ ↦ zmodMulAutHom m u x₀) '' (H : Set (ZMod m)ˣ)
  have hK : K ∈ (autOrbitTheory H).superclasses :=
    (mem_autOrbitTheory_superclasses_iff H).mpr ⟨x₀, rfl⟩
  have hx₀K : x₀ ∈ K := ⟨1, H.one_mem, by simp⟩
  have hsub : K ⊆ zmodOrderLayer m d :=
    mem_zmodOrderLayer_iff.mp hx₀d ▸ (isPureLayer_autOrbitTheory H).subset_orderLayer_of_mem hK hx₀K
  symm
  refine eq_layerStab_of_orbit hd hK hx₀K hx₀d ?_
  rw [Set.inter_eq_self_of_subset_left hsub, Subgroup.coe_map, Set.image_image]
  exact Set.image_congr' rfl fun u ↦ zmodMulAutHom_eq_pow_unitsMap hd u hx₀_pow

/-- **Automorphism-orbit Fourier self-duality**: for every unit subgroup `H ≤ (ZMod m)ˣ`,
`dualTheory (autOrbitTheory H) = autOrbitTheory H`. -/
theorem autOrbit_dualTheory_eq {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    dualTheory (autOrbitTheory H) = autOrbitTheory H := by
  classical
  let 𝒯 := autOrbitTheory H
  have href : ∀ M ∈ 𝒯.superclasses, ∃ L ∈ (dualTheory 𝒯).superclasses, M ⊆ L := by
    intro M hM
    obtain ⟨x₀, rfl⟩ := (mem_autOrbitTheory_superclasses_iff H).mp hM
    obtain ⟨L, ⟨hL, hx₀L⟩, -⟩ := (dualTheory 𝒯).isPartition_superclasses.2 x₀
    refine ⟨L, hL, ?_⟩
    rintro _ ⟨u, huH, rfl⟩
    let a₀ := Multiplicative.toAdd x₀
    have hsame : ∃ L' ∈ (dualTheory 𝒯).superclasses,
        Multiplicative.ofAdd a₀ ∈ L' ∧ Multiplicative.ofAdd ((u : ZMod m) * a₀) ∈ L' := by
      rw [same_dualTheory_superclass_iff]
      intro K hK
      let _ : Fintype K := Fintype.ofFinite K
      have huK_inv : zmodMulAutHom m u⁻¹ '' K = K := by
        ext g
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact mem_autSuperclass_of_mem_subgroup (autOrbitTheory_superclasses H ▸ hK)
            (Subgroup.mem_map_of_mem (zmodMulAutHom m) (H.inv_mem huH)) hs
        · intro hg
          refine ⟨zmodMulAutHom m u g,
            mem_autSuperclass_of_mem_subgroup (autOrbitTheory_superclasses H ▸ hK)
              (Subgroup.mem_map_of_mem (zmodMulAutHom m) huH) hg, ?_⟩
          rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum]
      refine Finset.sum_bij (fun s _ ↦ zmodMulAutHom m u⁻¹ s)
        (fun s hs ↦ Set.mem_toFinset.mpr (huK_inv ▸ ⟨s, Set.mem_toFinset.mp hs, rfl⟩))
        (fun _ _ _ _ h ↦ (zmodMulAutHom m u⁻¹).injective h)
        (fun t ht ↦ ⟨zmodMulAutHom m u t,
          Set.mem_toFinset.mpr (by
            have ht' : t ∈ zmodMulAutHom m u⁻¹ '' K := huK_inv.symm ▸ Set.mem_toFinset.mp ht
            obtain ⟨s, hs, rfl⟩ := ht'
            have hsu : zmodMulAutHom m u (zmodMulAutHom m u⁻¹ s) = s := by
              rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
            rwa [hsu]),
          by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]⟩)
        (fun s _ ↦ ?_)
      have hs_eq : Multiplicative.toAdd (zmodMulAutHom m u⁻¹ s) =
          (↑u⁻¹ : ZMod m) * Multiplicative.toAdd s := by
        conv_lhs => rw [← ofAdd_toAdd s, zmodMulAutHom_apply, toAdd_ofAdd]
      rw [hs_eq]
      congr 2
      symm
      calc
        ((u : ZMod m) * a₀) * ((↑u⁻¹ : ZMod m) * Multiplicative.toAdd s)
          = ((u : ZMod m) * (↑u⁻¹ : ZMod m)) * (a₀ * Multiplicative.toAdd s) := by ring
        _ = a₀ * Multiplicative.toAdd s := by simp
    obtain ⟨L', hL', hx₀L', hux₀L'⟩ := hsame
    have hx₀_eq : Multiplicative.ofAdd a₀ = x₀ := ofAdd_toAdd x₀
    have hux₀_eq : Multiplicative.ofAdd ((u : ZMod m) * a₀) = zmodMulAutHom m u x₀ := by
      conv_rhs => rw [← ofAdd_toAdd x₀, zmodMulAutHom_apply]
    rw [hx₀_eq] at hx₀L'
    rw [hux₀_eq] at hux₀L'
    exact Setoid.eq_of_mem_eqv_class (dualTheory 𝒯).isPartition_superclasses.2
      hL' hx₀L' hL hx₀L ▸ hux₀L'
  have hcard : Nat.card 𝒯.superclasses ≤ Nat.card (dualTheory 𝒯).superclasses :=
    (card_dualTheory_superclasses 𝒯).symm.le
  -- Partition equality from refinement + cardinality bound:
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  let _ : Fintype (dualTheory 𝒯).superclasses := Fintype.ofFinite (dualTheory 𝒯).superclasses
  let f : 𝒯.superclasses → (dualTheory 𝒯).superclasses := fun C ↦
    let x := (𝒯.nonempty_of_mem_superclasses C.property).some
    ⟨zmodSuperclassOf (dualTheory 𝒯) x, zmodSuperclassOf_mem (dualTheory 𝒯) x⟩
  have hf_sub : ∀ C : 𝒯.superclasses, C.val ⊆ (f C).val := fun C ↦ by
    obtain ⟨K, hK, hCK⟩ := href C.val C.property
    have hxC := (𝒯.nonempty_of_mem_superclasses C.property).some_mem
    change C.val ⊆ zmodSuperclassOf (dualTheory 𝒯) (𝒯.nonempty_of_mem_superclasses C.property).some
    rwa [← eq_zmodSuperclassOf_of_mem hK (hCK hxC)]
  have hf_surj : Function.Surjective f := fun K ↦ by
    obtain ⟨y, hyK⟩ := (dualTheory 𝒯).nonempty_of_mem_superclasses K.property
    let C : 𝒯.superclasses := ⟨zmodSuperclassOf 𝒯 y, zmodSuperclassOf_mem 𝒯 y⟩
    exact ⟨C, Subtype.ext <|
      Setoid.eq_of_mem_eqv_class (dualTheory 𝒯).isPartition_superclasses.2
        (f C).property (hf_sub C (self_mem_zmodSuperclassOf 𝒯 y)) K.property hyK⟩
  have hcard_eq : Fintype.card 𝒯.superclasses = Fintype.card (dualTheory 𝒯).superclasses :=
    le_antisymm (by rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard)
      (Fintype.card_le_of_surjective f hf_surj)
  have hf_inj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩).1
  have hf_eq : ∀ C : 𝒯.superclasses, C.val = (f C).val := fun C ↦ by
    refine Set.Subset.antisymm (hf_sub C) fun y hy ↦ ?_
    let C' : 𝒯.superclasses := ⟨zmodSuperclassOf 𝒯 y, zmodSuperclassOf_mem 𝒯 y⟩
    have hfEq : f C' = f C := Subtype.ext <|
      Setoid.eq_of_mem_eqv_class (dualTheory 𝒯).isPartition_superclasses.2
        (f C').property (hf_sub C' (self_mem_zmodSuperclassOf 𝒯 y)) (f C).property hy
    exact congrArg Subtype.val (hf_inj hfEq) ▸ self_mem_zmodSuperclassOf 𝒯 y
  apply SupercharacterTheory.ext_superclasses
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hf_surj ⟨S, hS⟩
    have hSEq : S = C.val := (congrArg Subtype.val hC).symm.trans (hf_eq C).symm
    exact hSEq ▸ C.property
  · have hSEq : S = (f ⟨S, hS⟩).val := hf_eq ⟨S, hS⟩
    exact hSEq ▸ (f ⟨S, hS⟩).property

/-! ### 4. Coprime Layer Stabilizer Projection -/

/-- **Coprime layer stabilizer projection**: for any pure-layer theory `𝒯` of
`Multiplicative (ZMod n)` and coprime divisors `a, b` with `a * b ∣ n`, projecting
`layerStab 𝒯 (a * b)` to `(ZMod b)ˣ` equals `layerStab 𝒯 b`. -/
theorem unitsMap_layerStab_coprime {n a b : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hab : a * b ∣ n) (hcop : a.Coprime b) :
    (layerStab 𝒯 (a * b) hab).map (ZMod.unitsMap (dvd_mul_left b a)) =
      layerStab 𝒯 b (dvd_trans (dvd_mul_left b a) hab) := by
  have ha : a ∣ n := dvd_trans (dvd_mul_right a b) hab
  have hb : b ∣ n := dvd_trans (dvd_mul_left b a) hab
  have ha0 : a ≠ 0 := fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ ha))
  have hb0 : b ≠ 0 := fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hb))
  have _ : NeZero a := ⟨ha0⟩
  have _ : NeZero b := ⟨hb0⟩
  let x_a := zmodLayerGen n a
  let x_b := zmodLayerGen n b
  have hxa_ord : x_a ∈ zmodOrderLayer n a := zmodLayerGen_mem_orderLayer ha
  have hxb_ord : x_b ∈ zmodOrderLayer n b := zmodLayerGen_mem_orderLayer hb
  have hxab_ord : x_a * x_b ∈ zmodOrderLayer n (a * b) := by
    rw [mem_zmodOrderLayer_iff]
    rw [(Commute.all x_a x_b).orderOf_mul_eq_mul_orderOf_of_coprime]
    · rw [mem_zmodOrderLayer_iff.mp hxa_ord, mem_zmodOrderLayer_iff.mp hxb_ord]
    · rw [mem_zmodOrderLayer_iff.mp hxa_ord, mem_zmodOrderLayer_iff.mp hxb_ord]
      exact hcop
  have hxa_pow : x_a ^ a = 1 := mem_zmodOrderLayer_iff.mp hxa_ord ▸ pow_orderOf_eq_one x_a
  have hxb_pow : x_b ^ b = 1 := mem_zmodOrderLayer_iff.mp hxb_ord ▸ pow_orderOf_eq_one x_b
  have hinf_bot : zmodSubgroup n a ⊓ zmodSubgroup n b = ⊥ := by
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨fun ⟨hga, hgb⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩⟩
    have hda : orderOf g ∣ a := by
      have hcard_a : Nat.card (zmodSubgroup n a) = a := card_zmodSubgroup ha
      have hord_sub : orderOf (⟨g, hga⟩ : zmodSubgroup n a) = orderOf g :=
        Subgroup.orderOf_mk g hga
      rw [← hcard_a, ← hord_sub]
      exact orderOf_dvd_natCard _
    have hdb : orderOf g ∣ b := by
      have hcard_b : Nat.card (zmodSubgroup n b) = b := card_zmodSubgroup hb
      have hord_sub : orderOf (⟨g, hgb⟩ : zmodSubgroup n b) = orderOf g :=
        Subgroup.orderOf_mk g hgb
      rw [← hcard_b, ← hord_sub]
      exact orderOf_dvd_natCard _
    have hd1 : orderOf g ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd1)
  have hmem_sub_of_ord : ∀ {d : ℕ} (hd : d ∣ n) {g : Multiplicative (ZMod n)},
      g ∈ zmodOrderLayer n d → g ∈ zmodSubgroup n d := fun {d} hd {g} hg ↦ by
    have hpow : g ^ d = 1 := mem_zmodOrderLayer_iff.mp hg ▸ pow_orderOf_eq_one g
    rw [mem_zmodSubgroup_iff]
    exact hpow
  let K_a := zmodSuperclassOf 𝒯 x_a
  let K_b := zmodSuperclassOf 𝒯 x_b
  let K_ab := zmodSuperclassOf 𝒯 (x_a * x_b)
  have hKa_orb := h𝒯.superclass_eq_layerStab_orbit ha (zmodSuperclassOf_mem 𝒯 x_a)
    (self_mem_zmodSuperclassOf 𝒯 x_a) hxa_ord
  have hKb_orb := h𝒯.superclass_eq_layerStab_orbit hb (zmodSuperclassOf_mem 𝒯 x_b)
    (self_mem_zmodSuperclassOf 𝒯 x_b) hxb_ord
  have hKab_orb := h𝒯.superclass_eq_layerStab_orbit hab (zmodSuperclassOf_mem 𝒯 (x_a * x_b))
    (self_mem_zmodSuperclassOf 𝒯 (x_a * x_b)) hxab_ord
  have hpow_red_b : ∀ u : (ZMod (a * b))ˣ,
      x_b ^ (u : ZMod (a * b)).val = x_b ^ (ZMod.unitsMap (dvd_mul_left b a) u : ZMod b).val :=
    fun u ↦ by
      have hcast : (ZMod.unitsMap (dvd_mul_left b a) u : ZMod b) =
          ((u : ZMod (a * b)).val : ZMod b) := by
        rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
      rw [hcast, ZMod.val_natCast]
      conv_lhs =>
        rw [← Nat.mod_add_div (u : ZMod (a * b)).val b, pow_add, pow_mul, hxb_pow, one_pow, mul_one]
  apply le_antisymm
  · -- 1. `π(H_{ab}) ≤ H_b` via `setSum ℂ K_a * setSum ℂ K_b`:
    rintro _ ⟨u, hu, rfl⟩
    let w := setSum ℂ K_a * setSum ℂ K_b
    have hw_mem : w ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
        (isSuperclassUnion_iff_setSum_mem.mp
          (isSuperclassUnion_of_mem_superclasses (zmodSuperclassOf_mem 𝒯 x_a))) _
        (isSuperclassUnion_iff_setSum_mem.mp
          (isSuperclassUnion_of_mem_superclasses (zmodSuperclassOf_mem 𝒯 x_b)))
    have hw_const := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hw_mem
    have hz_in : (x_a * x_b) ^ (u : ZMod (a * b)).val ∈ K_ab := by
      dsimp only [K_ab]; rw [hKab_orb]; exact ⟨u, hu, rfl⟩
    have hw_ne : w.coeff ((x_a * x_b) ^ (u : ZMod (a * b)).val) ≠ 0 := by
      rw [hw_const K_ab (zmodSuperclassOf_mem 𝒯 (x_a * x_b)) _ hz_in _
        (self_mem_zmodSuperclassOf 𝒯 (x_a * x_b))]
      exact coeff_setSum_mul_ne_zero_of_mem (self_mem_zmodSuperclassOf 𝒯 x_a)
        (self_mem_zmodSuperclassOf 𝒯 x_b)
    obtain ⟨y_a, hya, y_b, hyb, hy_eq⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero hw_ne
    rw [mul_pow] at hy_eq
    have hya_sub : y_a ∈ zmodSubgroup n a :=
      hmem_sub_of_ord ha ((mem_zmodOrderLayer_iff.mp hxa_ord ▸
        h𝒯.subset_orderLayer_of_mem (zmodSuperclassOf_mem 𝒯 x_a)
          (self_mem_zmodSuperclassOf 𝒯 x_a)) hya)
    have hyb_sub : y_b ∈ zmodSubgroup n b :=
      hmem_sub_of_ord hb ((mem_zmodOrderLayer_iff.mp hxb_ord ▸
        h𝒯.subset_orderLayer_of_mem (zmodSuperclassOf_mem 𝒯 x_b)
          (self_mem_zmodSuperclassOf 𝒯 x_b)) hyb)
    have hxa_sub : x_a ^ (u : ZMod (a * b)).val ∈ zmodSubgroup n a :=
      (zmodSubgroup n a).pow_mem (hmem_sub_of_ord ha hxa_ord) _
    have hxb_sub : x_b ^ (u : ZMod (a * b)).val ∈ zmodSubgroup n b :=
      (zmodSubgroup n b).pow_mem (hmem_sub_of_ord hb hxb_ord) _
    have hquot1 : y_a⁻¹ * x_a ^ (u : ZMod (a * b)).val =
        y_b * (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by
      calc
        y_a⁻¹ * x_a ^ (u : ZMod (a * b)).val
          = y_a⁻¹ * (x_a ^ (u : ZMod (a * b)).val * x_b ^ (u : ZMod (a * b)).val) *
              (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by simp [mul_assoc]
        _ = y_a⁻¹ * (y_a * y_b) * (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by rw [← hy_eq]
        _ = y_b * (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by simp
    have hmem_inf : y_b * (x_b ^ (u : ZMod (a * b)).val)⁻¹ ∈
        zmodSubgroup n a ⊓ zmodSubgroup n b :=
      ⟨hquot1 ▸ (zmodSubgroup n a).mul_mem ((zmodSubgroup n a).inv_mem hya_sub) hxa_sub,
       (zmodSubgroup n b).mul_mem hyb_sub ((zmodSubgroup n b).inv_mem hxb_sub)⟩
    have hyb_eq : y_b = x_b ^ (u : ZMod (a * b)).val :=
      eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp (hinf_bot ▸ hmem_inf))
    dsimp only [K_b] at hyb
    rw [hKb_orb] at hyb
    obtain ⟨v_b, hvb, hvb_eq⟩ := hyb
    have hpow_eq : x_b ^ (v_b : ZMod b).val =
        x_b ^ (ZMod.unitsMap (dvd_mul_left b a) u : ZMod b).val :=
      hvb_eq.trans (hyb_eq.trans (hpow_red_b u))
    exact pow_val_injOn_units hb hxb_ord hpow_eq ▸ hvb
  · -- 2. `H_b ≤ π(H_{ab})` via `setSum ℂ (zmodSubgroup n a) * setSum ℂ K_ab`:
    intro v hv
    let w' := setSum ℂ (zmodSubgroup n a : Set (Multiplicative (ZMod n))) * setSum ℂ K_ab
    have hw'_mem : w' ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
      (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
        (isSuperclassUnion_iff_setSum_mem.mp
          (isSupernormal_iff_isSuperclassUnion.mp (h𝒯 (zmodSubgroup n a)))) _
        (isSuperclassUnion_iff_setSum_mem.mp
          (isSuperclassUnion_of_mem_superclasses (zmodSuperclassOf_mem 𝒯 (x_a * x_b))))
    have hw'_const := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hw'_mem
    have hxb_v_in : x_b ^ (v : ZMod b).val ∈ K_b := by
      dsimp only [K_b]; rw [hKb_orb]; exact ⟨v, hv, rfl⟩
    have hw'_xb_ne : w'.coeff x_b ≠ 0 := by
      have hmul_id : x_a⁻¹ * (x_a * x_b) = x_b := inv_mul_cancel_left x_a x_b
      rw [← hmul_id]
      exact coeff_setSum_mul_ne_zero_of_mem
        ((zmodSubgroup n a).inv_mem (hmem_sub_of_ord ha hxa_ord))
        (self_mem_zmodSuperclassOf 𝒯 (x_a * x_b))
    have hw'_ne : w'.coeff (x_b ^ (v : ZMod b).val) ≠ 0 := by
      rwa [hw'_const K_b (zmodSuperclassOf_mem 𝒯 x_b) _ hxb_v_in _
        (self_mem_zmodSuperclassOf 𝒯 x_b)]
    obtain ⟨y_a, hya, z, hz, hz_eq⟩ := exists_mem_mul_of_coeff_setSum_mul_ne_zero hw'_ne
    dsimp only [K_ab] at hz
    rw [hKab_orb] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    dsimp only at hz_eq
    rw [mul_pow, ← mul_assoc] at hz_eq
    have hmem_inf : (x_b ^ (v : ZMod b).val) * (x_b ^ (u : ZMod (a * b)).val)⁻¹ ∈
        zmodSubgroup n a ⊓ zmodSubgroup n b := by
      have hEq_a : y_a * x_a ^ (u : ZMod (a * b)).val =
          (x_b ^ (v : ZMod b).val) * (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by
        calc
          y_a * x_a ^ (u : ZMod (a * b)).val
            = (y_a * x_a ^ (u : ZMod (a * b)).val * x_b ^ (u : ZMod (a * b)).val) *
                (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by simp [mul_assoc]
          _ = (x_b ^ (v : ZMod b).val) * (x_b ^ (u : ZMod (a * b)).val)⁻¹ := by rw [hz_eq]
      exact ⟨hEq_a ▸ (zmodSubgroup n a).mul_mem hya
          ((zmodSubgroup n a).pow_mem (hmem_sub_of_ord ha hxa_ord) _),
        (zmodSubgroup n b).mul_mem
          ((zmodSubgroup n b).pow_mem (hmem_sub_of_ord hb hxb_ord) _)
          ((zmodSubgroup n b).inv_mem
            ((zmodSubgroup n b).pow_mem (hmem_sub_of_ord hb hxb_ord) _))⟩
    have hxb_eq : x_b ^ (v : ZMod b).val = x_b ^ (u : ZMod (a * b)).val :=
      eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp (hinf_bot ▸ hmem_inf))
    rw [hpow_red_b u] at hxb_eq
    exact ⟨u, hu, pow_val_injOn_units hb hxb_ord hxb_eq.symm⟩

end PaperLib.RepresentationTheory.Rep.Supercharacter
