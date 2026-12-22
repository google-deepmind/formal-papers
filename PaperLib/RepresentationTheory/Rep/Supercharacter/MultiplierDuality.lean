module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.FourierDuality
public import Mathlib.Data.ZMod.Units

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Wielandt's First Multiplier Theorem and Structural Fourier Duality

This module proves Wielandt's first multiplier theorem, the regular orbit structure of superclasses
on order layers `Ω_d` of `C_n = Multiplicative (ZMod n)`, and the structural Fourier-duality laws
for `Δ`-products, restrictions/deflations, and direct products:

1. **Cyclotomic vanishing invariance and Wielandt's first multiplier theorem**: rational
   combinations `∑ a, α(a) ζ^{a}` vanish if and only if `∑ a, α(a) ζ^{u a} = 0` for every unit
   `u ∈ (ZMod n)ˣ` (`cyclotomic_sum_eq_zero_iff_unit`), whence every unit multiplier preserves
   `𝒯`-superclass unions (`IsSuperclassUnion.image_zmodMulAutHom`), maps superclasses to
   superclasses (`image_zmodMulAutHom_mem_superclasses`), and cuts out a unique `(ZMod d)ˣ`-subgroup
   orbit on each order layer `Ω_d` (`inter_orderLayer_eq_unit_orbit`).
2. **Structural Fourier duality**: `dualTheory` preserves nontrivial `Δ`-products
   (`isNontrivialDeltaProduct_dualTheory_iff`) and nontrivial direct products
   (`isNontrivialDirectProduct_dualTheory_iff`), and interchanges restriction to `C_d` with
   deflation by `C_{n / d}` (`deflate_dualTheory_eq`, `restrict_dualTheory_eq`,
   `card_superclasses_restrict_eq_card_deflate_dual`).

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `cyclotomic_sum_eq_zero_iff_unit`, `IsSuperclassUnion.image_zmodMulAutHom`,
  `image_zmodMulAutHom_mem_superclasses`, `zmodOrderLayer`, `zmodSetStab`,
  `inter_orderLayer_eq_unit_orbit`.
* `isNontrivialDeltaProduct_dualTheory_iff`, `deflate_dualTheory_eq`, `restrict_dualTheory_eq`,
  `card_superclasses_restrict_eq_card_deflate_dual`, `isNontrivialDirectProduct_dualTheory_iff`.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, §23.
* K. H. Leung and S. H. Man, *On Schur rings over cyclic groups, II*, J. Algebra **183** (1996),
  273--285; *On Schur rings over cyclic groups*, Israel J. Math. **106** (1998), 251--267.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Cyclotomic Vanishing Invariance and Wielandt's First Multiplier Theorem -/

/-- **Cyclotomic rational vanishing invariance**: for any primitive `n`-th root of unity `ζ ∈ ℂ`,
rational function `α : ZMod n → ℚ`, and unit `u ∈ (ZMod n)ˣ`,
`∑ a, α(a) ζ^{a} = 0 ↔ ∑ a, α(a) ζ^{u a} = 0`. -/
theorem cyclotomic_sum_eq_zero_iff_unit {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (α : ZMod n → ℚ) (u : (ZMod n)ˣ) :
    ∑ a : ZMod n, (α a : ℂ) * ζ ^ a.val = 0 ↔
      ∑ a : ZMod n, (α a : ℂ) * ζ ^ ((u : ZMod n) * a).val = 0 := by
  have hforward : ∀ (β : ZMod n → ℚ) (w : (ZMod n)ˣ),
      ∑ a : ZMod n, (β a : ℂ) * ζ ^ a.val = 0 →
        ∑ a : ZMod n, (β a : ℂ) * ζ ^ ((w : ZMod n) * a).val = 0 := fun β w h0 ↦ by
    let P : Polynomial ℚ := ∑ a : ZMod n, Polynomial.C (β a) * Polynomial.X ^ a.val
    have haeval_ζ : Polynomial.aeval ζ P = 0 := by
      simp [P, map_sum, h0]
    have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ haeval_ζ
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hζw : IsPrimitiveRoot (ζ ^ (w : ZMod n).val) n :=
      hζ.pow_of_coprime (w : ZMod n).val (ZMod.val_coe_unit_coprime w)
    have hmin_eq : minpoly ℚ (ζ ^ (w : ZMod n).val) = minpoly ℚ ζ := by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat hζw hpos,
        ← Polynomial.cyclotomic_eq_minpoly_rat hζ hpos]
    rw [← hmin_eq] at hdvd
    obtain ⟨Q, hQ⟩ := hdvd
    have haeval_w : Polynomial.aeval (ζ ^ (w : ZMod n).val) P = 0 := by
      rw [hQ, map_mul, minpoly.aeval, zero_mul]
    have hterms : ∀ a : ZMod n,
        (β a : ℂ) * (ζ ^ (w : ZMod n).val) ^ a.val =
          (β a : ℂ) * ζ ^ ((w : ZMod n) * a).val := fun a ↦ by
      rw [← pow_mul, ← pow_zmod_val_mul hζ]
    simpa [P, map_sum, hterms] using haeval_w
  refine ⟨fun h0 ↦ hforward α u h0, fun hu0 ↦ ?_⟩
  let eu : ZMod n ≃ ZMod n :=
    { toFun := fun a ↦ (u : ZMod n) * a
      invFun := fun a ↦ (↑u⁻¹ : ZMod n) * a
      left_inv := fun a ↦ by simp [← mul_assoc]
      right_inv := fun a ↦ by simp [← mul_assoc] }
  let β : ZMod n → ℚ := fun b ↦ α ((↑u⁻¹ : ZMod n) * b)
  have hβ0 : ∑ b : ZMod n, (β b : ℂ) * ζ ^ b.val = 0 := by
    have hbij : ∑ b : ZMod n, (β b : ℂ) * ζ ^ b.val =
        ∑ a : ZMod n, (α a : ℂ) * ζ ^ ((u : ZMod n) * a).val :=
      Fintype.sum_equiv eu.symm _ _ fun b ↦ by
        simp [eu, β, ← mul_assoc]
    rwa [hbij]
  have hβu := hforward β u⁻¹ hβ0
  have hbij2 : ∑ b : ZMod n, (β b : ℂ) * ζ ^ ((↑u⁻¹ : ZMod n) * b).val =
      ∑ a : ZMod n, (α a : ℂ) * ζ ^ a.val :=
    Fintype.sum_equiv eu.symm _ _ fun b ↦ rfl
  rwa [← hbij2]

/-- Unit multipliers preserve `IsSuperclassUnion`. -/
theorem IsSuperclassUnion.image_zmodMulAutHom {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {S : Set (Multiplicative (ZMod n))} (hS : IsSuperclassUnion 𝒯 S) (u : (ZMod n)ˣ) :
    IsSuperclassUnion 𝒯 (zmodMulAutHom n u '' S) := by
  classical
  let hζ := isPrimitiveRoot_zmodPrimRoot n
  let Φ := zmodFourierAlgEquiv hζ
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (zmodMulAutHom n u '' S) := Fintype.ofFinite _
  have hmem_iff : ∀ T : Set (Multiplicative (ZMod n)),
      IsSuperclassUnion 𝒯 T ↔
        Φ (setSum ℂ T) ∈
          constOnSubalgebraZMod (Set.image Multiplicative.toAdd '' (dualTheory 𝒯).superclasses) :=
    fun T ↦ by
      rw [isSuperclassUnion_iff_setSum_mem]
      conv_lhs => rw [← dualTheory_dualTheory 𝒯]
      exact mem_span_dualTheory_iff (dualTheory 𝒯) (setSum ℂ T)
  rw [hmem_iff, mem_constOnSubalgebraZMod_iff] at hS ⊢
  rintro _ ⟨L, hL, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy := hS (Multiplicative.toAdd '' L) ⟨L, hL, rfl⟩
    (Multiplicative.toAdd x) ⟨x, hx, rfl⟩ (Multiplicative.toAdd y) ⟨y, hy, rfl⟩
  set a := Multiplicative.toAdd x
  set b := Multiplicative.toAdd y
  let α : ZMod n → ℚ := fun c ↦
    ((S.toFinset.filter fun s ↦ a * Multiplicative.toAdd s = c).card : ℚ) -
      ((S.toFinset.filter fun s ↦ b * Multiplicative.toAdd s = c).card : ℚ)
  have hfiber : ∀ (d : ZMod n) (w : (ZMod n)ˣ),
      ∑ c : ZMod n,
          (((S.toFinset.filter fun s ↦ d * Multiplicative.toAdd s = c).card : ℚ) : ℂ) *
            zmodPrimRoot n ^ ((w : ZMod n) * c).val =
        ∑ s ∈ S.toFinset, zmodPrimRoot n ^ ((w : ZMod n) * (d * Multiplicative.toAdd s)).val :=
    fun d w ↦ by
      simp_rw [Rat.cast_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun s ↦ d * Multiplicative.toAdd s) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(Finset.mem_filter.mp hs).2]
  have hzero1 : ∑ c : ZMod n, (α c : ℂ) * zmodPrimRoot n ^ c.val = 0 := by
    simp only [α, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have h1 := hfiber a 1
    have h2 := hfiber b 1
    simp only [Units.val_one, one_mul] at h1 h2
    rw [h1, h2, ← zmodFourierAlgEquiv_setSum hζ S a, ← zmodFourierAlgEquiv_setSum hζ S b,
      hxy, sub_self]
  have hzero_u := (cyclotomic_sum_eq_zero_iff_unit hζ α u).mp hzero1
  simp only [α, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, hfiber] at hzero_u
  have himg_sum : ∀ d : ZMod n,
      Φ (setSum ℂ (zmodMulAutHom n u '' S)) d =
        ∑ s ∈ S.toFinset, zmodPrimRoot n ^ ((u : ZMod n) * (d * Multiplicative.toAdd s)).val :=
    fun d ↦ by
      rw [zmodFourierAlgEquiv_setSum hζ]
      refine (Finset.sum_bij (fun s _ ↦ zmodMulAutHom n u s)
        (fun s hs ↦ (Set.mem_toFinset (s := zmodMulAutHom n u '' S)).mpr
          ⟨s, (Set.mem_toFinset (s := S)).mp hs, rfl⟩)
        (fun _ _ _ _ h ↦ (zmodMulAutHom n u).injective h)
        (fun t ht ↦ let ⟨s, hs, hst⟩ := (Set.mem_toFinset (s := zmodMulAutHom n u '' S)).mp ht
          ⟨s, (Set.mem_toFinset (s := S)).mpr hs, hst⟩)
        (fun s _ ↦ ?_)).symm
      have hs_eq : Multiplicative.toAdd (zmodMulAutHom n u s) =
          (u : ZMod n) * Multiplicative.toAdd s := by
        conv_lhs => rw [← ofAdd_toAdd s, zmodMulAutHom_apply, toAdd_ofAdd]
      rw [hs_eq]
      congr 2; ring
  rw [himg_sum a, himg_sum b]
  exact sub_eq_zero.mp hzero_u

/-- **Wielandt's first multiplier theorem**: for every unit `u ∈ (ZMod n)ˣ` and every superclass
`K ∈ 𝒯.superclasses`, `zmodMulAutHom n u '' K ∈ 𝒯.superclasses`. -/
theorem image_zmodMulAutHom_mem_superclasses {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses) (u : (ZMod n)ˣ) :
    zmodMulAutHom n u '' K ∈ 𝒯.superclasses := by
  obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses hK
  obtain ⟨K', ⟨hK', hy₀K'⟩, -⟩ := 𝒯.isPartition_superclasses.2 (zmodMulAutHom n u x₀)
  have hsub1 : K' ⊆ zmodMulAutHom n u '' K :=
    ((isSuperclassUnion_of_mem_superclasses hK).image_zmodMulAutHom u).subset_of_inter_nonempty
      hK' ⟨zmodMulAutHom n u x₀, hy₀K', x₀, hx₀, rfl⟩
  have hx₀_pre : x₀ ∈ zmodMulAutHom n u⁻¹ '' K' :=
    ⟨zmodMulAutHom n u x₀, hy₀K', by
      simp only [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]⟩
  have hsub2 : K ⊆ zmodMulAutHom n u⁻¹ '' K' :=
    ((isSuperclassUnion_of_mem_superclasses hK').image_zmodMulAutHom u⁻¹).subset_of_inter_nonempty
      hK ⟨x₀, hx₀, hx₀_pre⟩
  have hsub3 : zmodMulAutHom n u '' K ⊆ K' := by
    rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨y, hyK', rfl⟩ := hsub2 hxK
    have hy : zmodMulAutHom n u (zmodMulAutHom n u⁻¹ y) = y := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rwa [hy]
  exact Set.Subset.antisymm hsub3 hsub1 ▸ hK'

/-- The `d`-th order layer `Ω_d = {x ∈ Multiplicative (ZMod n) | orderOf x = d}`. -/
def zmodOrderLayer (n d : ℕ) : Set (Multiplicative (ZMod n)) :=
  {x | orderOf x = d}

@[simp]
theorem mem_zmodOrderLayer_iff {n d : ℕ} {x : Multiplicative (ZMod n)} :
    x ∈ zmodOrderLayer n d ↔ orderOf x = d := by
  rfl

/-- Unit stabilizer subgroup `{u ∈ (ZMod n)ˣ | zmodMulAutHom n u '' S = S}` of a subset
`S ⊆ C_n`. -/
def zmodSetStab {n : ℕ} (S : Set (Multiplicative (ZMod n))) : Subgroup (ZMod n)ˣ where
  carrier := {u : (ZMod n)ˣ | zmodMulAutHom n u '' S = S}
  one_mem' := image_zmodMulAutHom_one n S
  mul_mem' {u v} hu hv := by
    change zmodMulAutHom n (u * v) '' S = S
    rw [image_zmodMulAutHom_mul, hv, hu]
  inv_mem' {u} hu := by
    calc
      zmodMulAutHom n u⁻¹ '' S
        = zmodMulAutHom n u⁻¹ '' (zmodMulAutHom n u '' S) := by rw [hu]
      _ = zmodMulAutHom n (u⁻¹ * u) '' S := (image_zmodMulAutHom_mul n u⁻¹ u S).symm
      _ = S := by rw [inv_mul_cancel, image_zmodMulAutHom_one]

@[simp]
theorem mem_zmodSetStab_iff {n : ℕ} {S : Set (Multiplicative (ZMod n))} {u : (ZMod n)ˣ} :
    u ∈ zmodSetStab S ↔ zmodMulAutHom n u '' S = S := by
  rfl

theorem zmodMulAutHom_eq_pow_unitsMap {n d : ℕ} [NeZero n] (hd : d ∣ n) (u : (ZMod n)ˣ)
    {x : Multiplicative (ZMod n)} (hxd : x ^ d = 1) :
    zmodMulAutHom n u x = x ^ (ZMod.unitsMap hd u : ZMod d).val := by
  have hd0 : d ≠ 0 := fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  have : NeZero d := ⟨hd0⟩
  rw [zmodMulAutHom_eq_pow]
  have hcast : (ZMod.unitsMap hd u : ZMod d) = ((u : ZMod n).val : ZMod d) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  rw [hcast, ZMod.val_natCast]
  conv_lhs =>
    rw [← Nat.mod_add_div (u : ZMod n).val d, pow_add, pow_mul, hxd, one_pow, mul_one]

theorem pow_val_mem_zmodOrderLayer {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {x : Multiplicative (ZMod n)} (hx : x ∈ zmodOrderLayer n d) (v : (ZMod d)ˣ) :
    x ^ (v : ZMod d).val ∈ zmodOrderLayer n d := by
  obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hd v
  rw [mem_zmodOrderLayer_iff] at hx ⊢
  have hxd : x ^ d = 1 := hx ▸ pow_orderOf_eq_one x
  rw [← zmodMulAutHom_eq_pow_unitsMap hd u hxd, MulEquiv.orderOf_eq]
  exact hx

theorem pow_val_injOn_units {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {x : Multiplicative (ZMod n)} (hx : x ∈ zmodOrderLayer n d) {v₁ v₂ : (ZMod d)ˣ}
    (hEq : x ^ (v₁ : ZMod d).val = x ^ (v₂ : ZMod d).val) :
    v₁ = v₂ := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  have : NeZero d := ⟨hd0.ne'⟩
  have hmod : (v₁ : ZMod d).val ≡ (v₂ : ZMod d).val [MOD d] := by
    have hm := pow_eq_pow_iff_modEq.mp hEq
    rwa [mem_zmodOrderLayer_iff.mp hx] at hm
  have hval : (v₁ : ZMod d).val = (v₂ : ZMod d).val :=
    hmod.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _)
  exact Units.ext (ZMod.val_injective d hval)

theorem exists_unit_pow_eq_of_mem_zmodOrderLayer {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {x y : Multiplicative (ZMod n)} (hx : x ∈ zmodOrderLayer n d)
    (hy : y ∈ zmodOrderLayer n d) :
    ∃ v : (ZMod d)ˣ, x ^ (v : ZMod d).val = y := by
  have hord_gen : ∀ a : ZMod n, orderOf (Multiplicative.ofAdd a) = d →
      ∃ u : (ZMod n)ˣ, Multiplicative.ofAdd a =
        zmodMulAutHom n u (Multiplicative.ofAdd ((n / d : ℕ) : ZMod n)) := fun a ha ↦ by
    obtain ⟨d', hd', u₀, hu₀, ha_eq⟩ := ZMod.eq_unit_mul_divisor a
    let u : (ZMod n)ˣ := hu₀.unit
    have ha_u : Multiplicative.ofAdd a =
        zmodMulAutHom n u (Multiplicative.ofAdd ((d' : ℕ) : ZMod n)) := by
      simp [u, ha_eq]
    have hord_d' : orderOf (Multiplicative.ofAdd ((d' : ℕ) : ZMod n)) = d := by
      rw [ha_u, MulEquiv.orderOf_eq] at ha; exact ha
    have ⟨m, hm⟩ := hd'
    have hd'0 : 0 < d' := Nat.pos_of_ne_zero fun h0 ↦
      NeZero.ne n (by rw [h0, zero_mul] at hm; exact hm)
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
      NeZero.ne n (by rw [h0, mul_zero] at hm; exact hm)
    have hm_eq_d : m = d := by
      rw [← hord_d', eq_comm, orderOf_eq_iff hm0]
      refine ⟨?_, fun k hklt hk0 hpow ↦ ?_⟩
      · rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hm,
          ZMod.natCast_self]
      · rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff, hm] at hpow
        have hmk : m ∣ k := (Nat.mul_dvd_mul_iff_left hd'0).mp (mul_comm k d' ▸ hpow)
        exact not_le_of_gt hklt (Nat.le_of_dvd hk0 hmk)
    subst m
    have hnd : n / d = d' := by rw [hm, mul_comm, Nat.mul_div_cancel_left d' (by omega)]
    exact ⟨u, by rwa [hnd]⟩
  obtain ⟨u₁, hu₁⟩ := hord_gen (Multiplicative.toAdd x) (by simpa using hx)
  obtain ⟨u₂, hu₂⟩ := hord_gen (Multiplicative.toAdd y) (by simpa using hy)
  let u : (ZMod n)ˣ := u₂ * u₁⁻¹
  have hux : zmodMulAutHom n u x = y := by
    conv_lhs => rw [← ofAdd_toAdd x, hu₁]
    conv_rhs => rw [← ofAdd_toAdd y, hu₂]
    rw [← MulAut.mul_apply, ← map_mul]
    simp [u]
  refine ⟨ZMod.unitsMap hd u, ?_⟩
  rw [← zmodMulAutHom_eq_pow_unitsMap hd u (mem_zmodOrderLayer_iff.mp hx ▸ pow_orderOf_eq_one x),
    hux]

theorem inter_orderLayer_eq_image_unitsMap {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    {x₀ : Multiplicative (ZMod n)} (hx₀K : x₀ ∈ K) (hx₀d : x₀ ∈ zmodOrderLayer n d) :
    K ∩ zmodOrderLayer n d =
      (fun v : (ZMod d)ˣ ↦ x₀ ^ (v : ZMod d).val) ''
        (((zmodSetStab K).map (ZMod.unitsMap hd) : Subgroup (ZMod d)ˣ) : Set (ZMod d)ˣ) := by
  have hx₀_pow : x₀ ^ d = 1 := mem_zmodOrderLayer_iff.mp hx₀d ▸ pow_orderOf_eq_one x₀
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe, Subgroup.mem_map]
  constructor
  · rintro ⟨hyK, hyd⟩
    obtain ⟨v, rfl⟩ := exists_unit_pow_eq_of_mem_zmodOrderLayer hd hx₀d hyd
    obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hd v
    have hux₀ : zmodMulAutHom n u x₀ = x₀ ^ (ZMod.unitsMap hd u : ZMod d).val :=
      zmodMulAutHom_eq_pow_unitsMap hd u hx₀_pow
    have huK_mem : zmodMulAutHom n u '' K ∈ 𝒯.superclasses :=
      image_zmodMulAutHom_mem_superclasses hK u
    have hu_stab : u ∈ zmodSetStab K := by
      rw [mem_zmodSetStab_iff]
      exact Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 huK_mem
        ⟨x₀, hx₀K, hux₀⟩ hK hyK
    exact ⟨ZMod.unitsMap hd u, ⟨u, hu_stab, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu_stab, rfl⟩, rfl⟩
    rw [mem_zmodSetStab_iff] at hu_stab
    rw [← zmodMulAutHom_eq_pow_unitsMap hd u hx₀_pow]
    exact ⟨hu_stab ▸ ⟨x₀, hx₀K, rfl⟩, by
      rw [zmodMulAutHom_eq_pow_unitsMap hd u hx₀_pow]
      exact pow_val_mem_zmodOrderLayer hd hx₀d (ZMod.unitsMap hd u)⟩

/-- **Regular orbit structure on order layers**: for `d ∣ n` and `x₀ ∈ K ∩ zmodOrderLayer n d`,
there is a unique subgroup `H ≤ (ZMod d)ˣ` whose orbit through `x₀` equals
`K ∩ zmodOrderLayer n d`. -/
theorem inter_orderLayer_eq_unit_orbit {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    {K : Set (Multiplicative (ZMod n))} (hK : K ∈ 𝒯.superclasses)
    {x₀ : Multiplicative (ZMod n)} (hx₀K : x₀ ∈ K) (hx₀d : x₀ ∈ zmodOrderLayer n d) :
    ∃! H : Subgroup (ZMod d)ˣ,
      K ∩ zmodOrderLayer n d =
        (fun v : (ZMod d)ˣ ↦ x₀ ^ (v : ZMod d).val) '' (H : Set (ZMod d)ˣ) := by
  refine ⟨(zmodSetStab K).map (ZMod.unitsMap hd),
    inter_orderLayer_eq_image_unitsMap hd hK hx₀K hx₀d, fun H hH ↦ ?_⟩
  have hEq := (inter_orderLayer_eq_image_unitsMap hd hK hx₀K hx₀d).symm.trans hH
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, hwv⟩ := (Set.ext_iff.mp hEq.symm (x₀ ^ (v : ZMod d).val)).mp ⟨v, hv, rfl⟩
    exact pow_val_injOn_units hd hx₀d hwv ▸ hw
  · intro hv
    obtain ⟨w, hw, hwv⟩ := (Set.ext_iff.mp hEq (x₀ ^ (v : ZMod d).val)).mp ⟨v, hv, rfl⟩
    exact pow_val_injOn_units hd hx₀d hwv ▸ hw

/-! ### 2. Delta-Product, Restriction--Deflation, and Direct-Product Fourier Duality -/

private theorem mul_setSum_of_forall_mul_mem {G : Type*} [CommGroup G] [Finite G]
    {K : Set G} {N : Subgroup G} (h : ∀ x ∈ K, ∀ y ∈ N, x * y ∈ K) :
    setSum ℂ K * setSum ℂ (N : Set G) = (Nat.card N : ℂ) • setSum ℂ K := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype N := Fintype.ofFinite N
  rw [mul_comm, setSum_def ℂ (N : Set G), Finset.sum_mul]
  have hterm : ∀ y ∈ (N : Set G).toFinset,
      MonoidAlgebra.of ℂ G y * setSum ℂ K = setSum ℂ K := fun y hy ↦ by
    have hyN : y ∈ N := Set.mem_toFinset.mp hy
    ext g
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_setSum,
      coeff_setSum]
    have hiff : y⁻¹ * g ∈ K ↔ g ∈ K :=
      ⟨fun hm ↦ by simpa [mul_comm, mul_left_comm] using h _ hm y hyN,
        fun hg ↦ by simpa [mul_comm] using h g hg y⁻¹ (N.inv_mem hyN)⟩
    by_cases hg : g ∈ K
    · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Set.toFinset_card,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ]
  rfl

/-- **$\Delta$-product Fourier duality**: `(dualTheory 𝒯)` is a nontrivial $\Delta$-product if and
only if `𝒯` is a nontrivial $\Delta$-product. -/
theorem isNontrivialDeltaProduct_dualTheory_iff {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} :
    (dualTheory 𝒯).IsNontrivialDeltaProduct ↔ 𝒯.IsNontrivialDeltaProduct := by
  have hforward : ∀ 𝒮 : SupercharacterTheory (Multiplicative (ZMod n)),
      𝒮.IsNontrivialDeltaProduct → (dualTheory 𝒮).IsNontrivialDeltaProduct := fun 𝒮 hΔ ↦ by
    obtain ⟨N, M, hNM, hN_bot, hM_top, hNT, hMT, hcoset⟩ :=
      SupercharacterTheory.isNontrivialDeltaProduct_iff_supernormal.mp hΔ
    let N' := zmodAnnihilator M
    let M' := zmodAnnihilator N
    have hN'M' : N' ≤ M' := zmodAnnihilator_le_iff.mpr hNM
    have hN'_bot : N' ≠ ⊥ := fun hb ↦ hM_top <| by
      rw [← zmodAnnihilator_zmodAnnihilator M]; change zmodAnnihilator N' = ⊤
      rw [hb, zmodAnnihilator_bot]
    have hM'_top : M' ≠ ⊤ := fun ht ↦ hN_bot <| by
      rw [← zmodAnnihilator_zmodAnnihilator N]; change zmodAnnihilator M' = ⊥
      rw [ht, zmodAnnihilator_top]
    have hN'D : (dualTheory 𝒮).IsSupernormal N' :=
      isSupernormal_dualTheory_iff.mpr (by simpa [N'] using hMT)
    have hM'D : (dualTheory 𝒮).IsSupernormal M' :=
      isSupernormal_dualTheory_iff.mpr (by simpa [M'] using hNT)
    refine SupercharacterTheory.isNontrivialDeltaProduct_iff_supernormal.mpr
      ⟨N', M', hN'M', hN'_bot, hM'_top, hN'D, hM'D, fun L hL hLM' x hx y hy ↦ ?_⟩
    have hdisj := ((dualTheory 𝒮).subset_or_disjoint_of_isSupernormal hM'D hL).resolve_left hLM'
    have hxM' : x ∉ M' := Set.disjoint_left.mp hdisj hx
    have hxyM' : x * y ∉ M' := fun hm ↦ hxM' (by simpa using M'.mul_mem hm (M'.inv_mem (hN'M' hy)))
    let a := Multiplicative.toAdd x
    let b := Multiplicative.toAdd y
    have hsame : ∃ L' ∈ (dualTheory 𝒮).superclasses,
        Multiplicative.ofAdd a ∈ L' ∧ Multiplicative.ofAdd (a + b) ∈ L' := by
      rw [same_dualTheory_superclass_iff]
      intro K hK
      by_cases hKM : K ⊆ (M : Set (Multiplicative (ZMod n)))
      · classical
        let _ : Fintype K := Fintype.ofFinite K
        rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hbz : b * Multiplicative.toAdd z = 0 :=
          mem_zmodAnnihilator_iff.mp hy z (hKM (Set.mem_toFinset.mp hz))
        rw [add_mul, hbz, add_zero]
      · have hmul_N := mul_setSum_of_forall_mul_mem (hcoset K hK hKM)
        have hzero_out : ∀ c : ZMod n, Multiplicative.ofAdd c ∉ M' →
            zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n) (setSum ℂ K) c = 0 :=
          fun c hcM' ↦ by
            have hval := congrFun (congrArg
              (zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)) hmul_N) c
            simp only [map_mul, map_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hval
            rw [zmodFourierAlgEquiv_setSum_subgroup, Set.indicator_of_notMem hcM', mul_zero] at hval
            exact (mul_eq_zero.mp hval.symm).resolve_left
              (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        rw [hzero_out a (by simpa [a] using hxM'),
          hzero_out (a + b) (by simpa [a, b, ofAdd_add] using hxyM')]
    obtain ⟨L', hL', haL', habL'⟩ := hsame
    have hLL' : L = L' := Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
      hL hx hL' (by simpa [a] using haL')
    simpa [a, b, ofAdd_add, hLL'] using habL'
  exact ⟨fun h ↦ dualTheory_dualTheory 𝒯 ▸ hforward (dualTheory 𝒯) h, hforward 𝒯⟩

private theorem eq_of_refines_of_card_le_zmod {α : Type*} [Finite α]
    {P₁ P₂ : Set (Set α)} (hP₁ : Setoid.IsPartition P₁) (hP₂ : Setoid.IsPartition P₂)
    (href : ∀ C ∈ P₁, ∃ K ∈ P₂, C ⊆ K) (hcard : Nat.card P₁ ≤ Nat.card P₂) :
    P₁ = P₂ := by
  let _ : Fintype P₁ := Fintype.ofFinite P₁
  let _ : Fintype P₂ := Fintype.ofFinite P₂
  let f : P₁ → P₂ := fun C ↦
    let x := (Setoid.nonempty_of_mem_partition hP₁ C.property).some
    ⟨(hP₂.2 x).choose, (hP₂.2 x).choose_spec.1.1⟩
  have hf_sub : ∀ C : P₁, C.val ⊆ (f C).val := fun C ↦ by
    obtain ⟨K, hK, hCK⟩ := href C.val C.property
    have hxC := (Setoid.nonempty_of_mem_partition hP₁ C.property).some_mem
    have hEq : (f C).val = K :=
      Setoid.eq_of_mem_eqv_class hP₂.2 (f C).property
        (hP₂.2 (Setoid.nonempty_of_mem_partition hP₁ C.property).some).choose_spec.1.2 hK (hCK hxC)
    exact hEq ▸ hCK
  have hf_surj : Function.Surjective f := fun K ↦ by
    obtain ⟨y, hyK⟩ := Setoid.nonempty_of_mem_partition hP₂ K.property
    obtain ⟨C, ⟨hC, hyC⟩, -⟩ := hP₁.2 y
    exact ⟨⟨C, hC⟩, Subtype.ext <|
      Setoid.eq_of_mem_eqv_class hP₂.2 (f ⟨C, hC⟩).property (hf_sub ⟨C, hC⟩ hyC) K.property hyK⟩
  have hcard_eq : Fintype.card P₁ = Fintype.card P₂ :=
    le_antisymm (by rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard)
      (Fintype.card_le_of_surjective f hf_surj)
  have hf_inj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩).1
  have hf_eq : ∀ C : P₁, C.val = (f C).val := fun C ↦ by
    refine Set.Subset.antisymm (hf_sub C) fun y hy ↦ ?_
    obtain ⟨C', ⟨hC', hyC'⟩, -⟩ := hP₁.2 y
    have hfEq : f ⟨C', hC'⟩ = f C := Subtype.ext <|
      Setoid.eq_of_mem_eqv_class hP₂.2 (f ⟨C', hC'⟩).property (hf_sub ⟨C', hC'⟩ hyC')
          (f C).property hy
    exact congrArg Subtype.val (hf_inj hfEq) ▸ hyC'
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · have hSEq : S = (f ⟨S, hS⟩).val := hf_eq ⟨S, hS⟩
    rw [hSEq]; exact (f ⟨S, hS⟩).property
  · obtain ⟨C, hC⟩ := hf_surj ⟨S, hS⟩
    have hSEq : S = C.val := (congrArg Subtype.val hC).symm.trans (hf_eq C).symm
    rw [hSEq]; exact C.property

/-- **Deflation--restriction Fourier duality**: for `d ∣ n` and `C_d` `𝒯`-supernormal, deflating
`dualTheory 𝒯` by `C_{n / d} = C_d^\perp` transports via `zmodQuotientMulEquiv hd` to
`dualTheory` of the restriction `𝒯.restrict C_d` transported via
`(zmodSubgroupMulEquiv hd).symm`. -/
theorem deflate_dualTheory_eq {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hCd : 𝒯.IsSupernormal (zmodSubgroup n d))
    (hCq : (dualTheory 𝒯).IsSupernormal (zmodSubgroup n (n / d))) :
    (((dualTheory 𝒯).deflate (zmodSubgroup n (n / d)) hCq).map (zmodQuotientMulEquiv hd)) =
      dualTheory ((𝒯.restrict (zmodSubgroup n d) hCd).map (zmodSubgroupMulEquiv hd).symm) := by
  classical
  let C_n := Multiplicative (ZMod n)
  let C_d := Multiplicative (ZMod d)
  let H_d := zmodSubgroup n d
  let H_q := zmodSubgroup n (n / d)
  let e_sub := zmodSubgroupMulEquiv hd
  let e_quot := zmodQuotientMulEquiv hd
  let 𝒮 : SupercharacterTheory C_d := (𝒯.restrict H_d hCd).map e_sub.symm
  let 𝒬 : SupercharacterTheory C_d := ((dualTheory 𝒯).deflate H_q hCq).map e_quot
  have hHq_perp : zmodAnnihilator H_q = H_d := by
    dsimp only [H_q, H_d]
    rw [← zmodAnnihilator_zmodSubgroup hd, zmodAnnihilator_zmodAnnihilator]
  have hfourier_sub : ∀ (K₀ : Set C_d) (a : ZMod n),
      zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)
          (setSum ℂ ((Subtype.val : H_d → C_n) '' (e_sub '' K₀))) a =
        zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot d) (setSum ℂ K₀)
          (ZMod.castHom hd (ZMod d) a) := fun K₀ a ↦ by
    let _ : Fintype K₀ := Fintype.ofFinite K₀
    let _ : Fintype ((Subtype.val : H_d → C_n) '' (e_sub '' K₀)) := Fintype.ofFinite _
    rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum]
    refine (Finset.sum_bij (fun y _ ↦ (e_sub y).val)
      (fun y hy ↦ (Set.mem_toFinset (s := (Subtype.val : H_d → C_n) '' (e_sub '' K₀))).mpr
        ⟨e_sub y, ⟨y, (Set.mem_toFinset (s := K₀)).mp hy, rfl⟩, rfl⟩)
      (fun _ _ _ _ h ↦ e_sub.injective (Subtype.ext h))
      (fun x hx ↦ by
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ :=
          (Set.mem_toFinset (s := (Subtype.val : H_d → C_n) '' (e_sub '' K₀))).mp hx
        exact ⟨y, (Set.mem_toFinset (s := K₀)).mpr hy, rfl⟩)
      (fun y _ ↦ ?_)).symm
    symm
    dsimp only [e_sub]
    conv_lhs => rw [← ofAdd_toAdd y]
    rw [coe_zmodSubgroupMulEquiv_apply, toAdd_ofAdd]
    have hq : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    have hq0 : 0 < n / d := Nat.pos_of_ne_zero fun h0 ↦
      NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
    have hlt_yq : (Multiplicative.toAdd y).val * (n / d) < n :=
      calc
        (Multiplicative.toAdd y).val * (n / d)
          < d * (n / d) := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (Multiplicative.toAdd y)) hq0
        _ = n := hq.symm
    rw [pow_zmod_val_mul (isPrimitiveRoot_zmodPrimRoot n),
      ZMod.val_natCast_of_lt hlt_yq,
      ← mul_assoc, mul_comm _ (n / d), ← mul_assoc, pow_mul, pow_mul,
      zmodPrimRoot_pow_div hd, ← pow_mul]
    rw [pow_zmod_val_mul (isPrimitiveRoot_zmodPrimRoot d)]
    have hcast : (ZMod.castHom hd (ZMod d) a).val = a.val % d := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.val_natCast]
    rw [hcast]
    conv_lhs =>
      rw [← Nat.mod_add_div a.val d, right_distrib, mul_assoc, pow_add,
        pow_mul (zmodPrimRoot d) d, (isPrimitiveRoot_zmodPrimRoot d).pow_eq_one,
        one_pow, mul_one]
  -- 1. Refinement: every superclass of `𝒬` is contained in a superclass of `dualTheory 𝒮`.
  have href : ∀ C ∈ 𝒬.superclasses, ∃ M ∈ (dualTheory 𝒮).superclasses, C ⊆ M := by
    intro C hC
    obtain ⟨b₀, hb₀C⟩ := 𝒬.nonempty_of_mem_superclasses hC
    obtain ⟨M, ⟨hM, hb₀M⟩, -⟩ := (dualTheory 𝒮).isPartition_superclasses.2 b₀
    refine ⟨M, hM, fun b hbC ↦ ?_⟩
    rw [SupercharacterTheory.map_superclasses, SupercharacterTheory.deflate_superclasses] at hC
    obtain ⟨_, ⟨L, hL, rfl⟩, rfl⟩ := hC
    obtain ⟨_, ⟨x₀, hx₀L, rfl⟩, rfl⟩ := hb₀C
    obtain ⟨_, ⟨x, hxL, rfl⟩, rfl⟩ := hbC
    let a₀ := Multiplicative.toAdd x₀
    let a := Multiplicative.toAdd x
    have hsame_D : ∃ L' ∈ (dualTheory 𝒯).superclasses,
        Multiplicative.ofAdd a₀ ∈ L' ∧ Multiplicative.ofAdd a ∈ L' :=
      ⟨L, hL, by simpa [a₀] using hx₀L, by simpa [a] using hxL⟩
    rw [same_dualTheory_superclass_iff] at hsame_D
    have hsame_S : ∃ M' ∈ (dualTheory 𝒮).superclasses,
        Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) a₀) ∈ M' ∧
        Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) a) ∈ M' := by
      rw [same_dualTheory_superclass_iff]
      intro K₀ hK₀
      rw [SupercharacterTheory.map_superclasses, SupercharacterTheory.restrict_superclasses] at hK₀
      obtain ⟨K₁, hK₁, rfl⟩ := hK₀
      rw [Set.mem_ofPred_eq] at hK₁
      have hK_T : (Subtype.val : H_d → C_n) '' (e_sub '' (e_sub.symm '' K₁)) ∈ 𝒯.superclasses := by
        simpa [Set.image_image] using hK₁
      rw [← hfourier_sub _ a₀, ← hfourier_sub _ a]
      exact hsame_D _ hK_T
    obtain ⟨M', hM', hb₀M', hbM'⟩ := hsame_S
    have hb₀_eq : e_quot (QuotientGroup.mk' H_q x₀) =
        Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) a₀) := by
      conv_lhs => rw [← ofAdd_toAdd x₀, zmodQuotientMulEquiv_mk]
    have hb_eq : e_quot (QuotientGroup.mk' H_q x) =
        Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) a) := by
      conv_lhs => rw [← ofAdd_toAdd x, zmodQuotientMulEquiv_mk]
    rw [← hb₀_eq] at hb₀M'
    rw [← hb_eq] at hbM'
    exact Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
      hM' hb₀M' hM hb₀M ▸ hbM'
  -- 2. Dimension upper bound: `Nat.card 𝒬.superclasses ≤ Nat.card (dualTheory 𝒮).superclasses`.
  have hcard_le : Nat.card 𝒬.superclasses ≤ Nat.card (dualTheory 𝒮).superclasses := by
    let Φ_n := zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)
    let S_Hd : Set (Set C_n) := {K ∈ 𝒯.superclasses | K ⊆ (H_d : Set C_n)}
    let W_sub : Submodule ℂ (MonoidAlgebra ℂ C_n) := Submodule.span ℂ (setSum ℂ '' S_Hd)
    let _ : Fintype 𝒬.superclasses := Fintype.ofFinite 𝒬.superclasses
    let _ : Fintype S_Hd := Fintype.ofFinite S_Hd
    have hpre_mem : ∀ C : 𝒬.superclasses,
        Φ_n.symm (fun a ↦
          (setSum ℂ ((QuotientGroup.mk' H_q) ⁻¹' (e_quot.symm '' C.val))).coeff
            (Multiplicative.ofAdd a)) ∈ W_sub := fun C ↦ by
      let C_set : Set C_d := C.val
      let U : Set C_n := (QuotientGroup.mk' H_q) ⁻¹' (e_quot.symm '' C_set)
      have hC_def : e_quot.symm '' C_set ∈ ((dualTheory 𝒯).deflate H_q hCq).superclasses := by
        have h : C_set ∈ (((dualTheory 𝒯).deflate H_q hCq).map e_quot).superclasses := C.property
        rw [SupercharacterTheory.map_superclasses] at h
        obtain ⟨L_bar, hL_bar, hEq⟩ := h
        have hEq' : e_quot.symm '' C_set = L_bar := by rw [← hEq, Set.image_image]; simp
        exact hEq' ▸ hL_bar
      rw [SupercharacterTheory.deflate_superclasses] at hC_def
      obtain ⟨L₀, hL₀, hL₀_eq⟩ := hC_def
      dsimp only at hL₀_eq
      obtain ⟨S₀, hS₀, hU_sUnion⟩ :=
        (dualTheory 𝒯).exists_sUnion_preimage_image_mk'_of_isSupernormal H_q hCq hL₀
      have hU_eq : U = ⋃₀ S₀ := by
        change (QuotientGroup.mk' H_q) ⁻¹' (e_quot.symm '' C.val) = ⋃₀ S₀
        rw [← hL₀_eq, hU_sUnion]
      have hU_union : IsSuperclassUnion (dualTheory 𝒯) U := by
        rw [isSuperclassUnion_iff_subset_or_disjoint]
        intro D hD
        by_cases hne : (D ∩ U).Nonempty
        · obtain ⟨x, hxD, hxU⟩ := hne
          rw [hU_eq] at hxU ⊢
          obtain ⟨D', hD'S, hxD'⟩ := Set.mem_sUnion.mp hxU
          have hDD' := Setoid.eq_of_mem_eqv_class (dualTheory 𝒯).isPartition_superclasses.2
            hD hxD (hS₀ hD'S) hxD'
          exact Or.inl (hDD' ▸ Set.subset_sUnion_of_mem hD'S)
        · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))
      have hU_span := isSuperclassUnion_iff_setSum_mem.mp hU_union
      have hf_A : (fun a : ZMod n ↦ (setSum ℂ U).coeff (Multiplicative.ofAdd a)) ∈
          fourierImageSubalgebra 𝒯 := by
        rw [← constOnSubalgebraZMod_levelSetoid_eq (fourierImageSubalgebra 𝒯),
          mem_constOnSubalgebraZMod_iff]
        intro M hM a ha b hb
        exact (mem_span_setSum_iff (dualTheory 𝒯).isPartition_superclasses).mp hU_span
          (Multiplicative.ofAdd '' M) (by rw [dualTheory_superclasses]; exact ⟨M, hM, rfl⟩)
          _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨w₀, hw₀, hw₀_eq⟩ := mem_fourierImageSubalgebra_iff.mp hf_A
      have hw₀_symm : Φ_n.symm (fun a ↦ (setSum ℂ U).coeff (Multiplicative.ofAdd a)) = w₀ := by
        rw [← hw₀_eq, Φ_n.symm_apply_apply]
      rw [hw₀_symm]
      -- Show `w₀` is supported in `H_d` because `setSum ℂ U` is `H_q`-periodic:
      have hw₀_out : ∀ x : C_n, x ∉ H_d → w₀.coeff x = 0 := fun x hxHd ↦ by
        rw [← hHq_perp, mem_zmodAnnihilator_iff] at hxHd
        push Not at hxHd
        obtain ⟨u, huHq, hux_ne⟩ := hxHd
        rw [mul_comm] at hux_ne
        have hper : ∀ a : ZMod n,
            (setSum ℂ U).coeff (Multiplicative.ofAdd (a + Multiplicative.toAdd u)) =
              (setSum ℂ U).coeff (Multiplicative.ofAdd a) := fun a ↦ by
          rw [coeff_setSum, coeff_setSum]
          have hiff : Multiplicative.ofAdd (a + Multiplicative.toAdd u) ∈ U ↔
              Multiplicative.ofAdd a ∈ U := by
            simp only [U, Set.mem_preimage]
            have hmk : QuotientGroup.mk' H_q (Multiplicative.ofAdd (a + Multiplicative.toAdd u)) =
                QuotientGroup.mk' H_q (Multiplicative.ofAdd a) := by
              have hu1 : QuotientGroup.mk' H_q u = 1 := (QuotientGroup.eq_one_iff u).mpr huHq
              rw [ofAdd_add, ofAdd_toAdd, map_mul, hu1, mul_one]
            rw [hmk]
          by_cases hm : Multiplicative.ofAdd a ∈ U
          · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
          · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]
        rw [← hw₀_symm, coeff_zmodFourierAlgEquiv_symm]
        set S_sum := ∑ a : ZMod n, (setSum ℂ U).coeff (Multiplicative.ofAdd a) *
          zmodPrimRoot n ^ (-a * Multiplicative.toAdd x).val
        have hshift : S_sum = zmodPrimRoot n ^ (-Multiplicative.toAdd u *
            Multiplicative.toAdd x).val * S_sum := by
          dsimp [S_sum]
          rw [Finset.mul_sum]
          conv_lhs =>
            rw [← Equiv.sum_comp (Equiv.addRight (Multiplicative.toAdd u))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (setSum ℂ U).coeff (Multiplicative.ofAdd (a + Multiplicative.toAdd u)) *
              zmodPrimRoot n ^ (-(a + Multiplicative.toAdd u) * Multiplicative.toAdd x).val = _
          rw [hper a]
          have hmod : ∀ m : ℕ, zmodPrimRoot n ^ (m % n) = zmodPrimRoot n ^ m := fun m ↦ by
            conv_rhs =>
              rw [← Nat.mod_add_div m n, pow_add, pow_mul,
                (isPrimitiveRoot_zmodPrimRoot n).pow_eq_one, one_pow, mul_one]
          rw [mul_left_comm, ← pow_add,
            ← hmod ((-Multiplicative.toAdd u * Multiplicative.toAdd x).val +
              (-a * Multiplicative.toAdd x).val),
            ← ZMod.val_add]
          congr 3; ring
        have hζ_ne : zmodPrimRoot n ^ (-Multiplicative.toAdd u *
            Multiplicative.toAdd x).val ≠ 1 := fun h1 ↦ by
          have hdvd := (isPrimitiveRoot_zmodPrimRoot n).dvd_of_pow_eq_one _ h1
          have hval0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
          have h0 : -Multiplicative.toAdd u * Multiplicative.toAdd x = 0 :=
            ZMod.val_injective n (by simpa using hval0)
          rw [neg_mul, neg_eq_zero] at h0
          exact hux_ne h0
        have hS0 : S_sum = 0 := by
          have hsub : (zmodPrimRoot n ^ (-Multiplicative.toAdd u *
              Multiplicative.toAdd x).val - 1) * S_sum = 0 := by
            rw [sub_mul, one_mul, ← hshift, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ_ne)
        rw [hS0, mul_zero]
      let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
      have hw₀_const := (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hw₀
      have hw₀_eq_sum : w₀ = ∑ K : S_Hd,
          w₀.coeff (𝒯.nonempty_of_mem_superclasses K.property.1).some • setSum ℂ K.val := by
        ext x
        rw [MonoidAlgebra.coeff_sum, sum_apply]
        simp_rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        change w₀.coeff x = ∑ K : S_Hd,
          w₀.coeff (𝒯.nonempty_of_mem_superclasses K.property.1).some * (setSum ℂ K.val).coeff x
        by_cases hxHd : x ∈ H_d
        · obtain ⟨K₀, ⟨hK₀, hxK₀⟩, -⟩ := 𝒯.isPartition_superclasses.2 x
          have hK₀_sub : K₀ ⊆ (H_d : Set C_n) :=
            SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset.mp hCd K₀ hK₀
              ⟨x, hxK₀, hxHd⟩
          rw [Finset.sum_eq_single ⟨K₀, hK₀, hK₀_sub⟩]
          · rw [coeff_setSum, ite_eq_left hxK₀, mul_one]
            exact hw₀_const K₀ hK₀ x hxK₀ _ (𝒯.nonempty_of_mem_superclasses hK₀).some_mem
          · intro K _ hne
            have hxK : x ∉ K.val := fun hm ↦ hne (Subtype.ext
              (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2 K.property.1 hm hK₀ hxK₀))
            rw [coeff_setSum, ite_eq_right hxK, mul_zero]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · rw [hw₀_out x hxHd]
          symm
          refine Finset.sum_eq_zero fun K _ ↦ ?_
          have hxK : x ∉ K.val := fun hm ↦ hxHd (K.property.2 hm)
          rw [coeff_setSum, ite_eq_right hxK, mul_zero]
      rw [hw₀_eq_sum]
      exact Submodule.sum_mem _ fun K _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨K.val, K.property, rfl⟩)
    let ψ : 𝒬.superclasses → W_sub := fun C ↦
      ⟨Φ_n.symm (fun a ↦
        (setSum ℂ ((QuotientGroup.mk' H_q) ⁻¹' (e_quot.symm '' C.val))).coeff
          (Multiplicative.ofAdd a)), hpre_mem C⟩
    have hli : LinearIndependent ℂ ψ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc C₀
      have hfn := congrArg (fun z : MonoidAlgebra ℂ C_n ↦ Φ_n z) (congrArg Subtype.val hc)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
        ZeroMemClass.coe_zero, map_zero, ψ, Φ_n.apply_symm_apply] at hfn
      obtain ⟨y₀, hy₀⟩ := 𝒬.nonempty_of_mem_superclasses C₀.property
      obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk'_surjective H_q (e_quot.symm y₀)
      have hval := congrFun hfn (Multiplicative.toAdd x₀)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ofAdd_toAdd] at hval
      rw [Finset.sum_eq_single C₀] at hval
      · have hx₀_mem : x₀ ∈ (QuotientGroup.mk' H_q) ⁻¹' (e_quot.symm '' C₀.val) := by
          rw [Set.mem_preimage, hx₀]
          exact ⟨y₀, hy₀, rfl⟩
        rw [coeff_setSum, ite_eq_left hx₀_mem, mul_one] at hval
        exact hval
      · intro C _ hCC₀
        have hx₀_not : x₀ ∉ (QuotientGroup.mk' H_q) ⁻¹' (e_quot.symm '' C.val) := by
          simp only [Set.mem_preimage, hx₀]
          rintro ⟨y, hyC, hyeq⟩
          have hyy₀ : y = y₀ := e_quot.symm.injective hyeq
          exact hCC₀ (Subtype.ext (Setoid.eq_of_mem_eqv_class 𝒬.isPartition_superclasses.2
            C.property (hyy₀ ▸ hyC) C₀.property hy₀))
        rw [coeff_setSum, ite_eq_right hx₀_not, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ C₀) h
    have hfin_W : Module.finrank ℂ W_sub ≤ Nat.card S_Hd := by
      calc
        Module.finrank ℂ W_sub ≤ (Set.toFinset (setSum ℂ '' S_Hd)).card := finrank_span_le_card _
        _ ≤ (Set.toFinset S_Hd).card := by rw [Set.toFinset_image]; exact Finset.card_image_le
        _ = Nat.card S_Hd := by rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    have hcard_SHd : Nat.card S_Hd = Nat.card (dualTheory 𝒮).superclasses := by
      rw [card_dualTheory_superclasses]
      have hmap_card : Nat.card 𝒮.superclasses = Nat.card (𝒯.restrict H_d hCd).superclasses := by
        rw [SupercharacterTheory.map_superclasses]
        exact Nat.card_image_of_injective (Set.image_injective.mpr e_sub.symm.injective) _
      rw [hmap_card, SupercharacterTheory.restrict_superclasses_eq_preimage]
      symm
      refine Nat.card_image_of_injOn ?_
      rintro C₁ ⟨_, hC₁⟩ C₂ ⟨_, hC₂⟩ hpre
      dsimp only at hpre
      have himg1 : (Subtype.val : H_d → C_n) '' ((Subtype.val : H_d → C_n) ⁻¹' C₁) = C₁ :=
        Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hC₁ hg⟩, rfl⟩
      have himg2 : (Subtype.val : H_d → C_n) '' ((Subtype.val : H_d → C_n) ⁻¹' C₂) = C₂ :=
        Set.image_preimage_eq_iff.mpr fun g hg ↦ ⟨⟨g, hC₂ hg⟩, rfl⟩
      rw [← himg1, ← himg2, hpre]
    rw [Nat.card_eq_fintype_card]
    exact hli.fintype_card_le_finrank.trans (hfin_W.trans hcard_SHd.le)
  exact SupercharacterTheory.ext_superclasses
    (eq_of_refines_of_card_le_zmod 𝒬.isPartition_superclasses
      (dualTheory 𝒮).isPartition_superclasses href hcard_le)

/-- **Restriction--deflation Fourier duality**: dual counterpart of `deflate_dualTheory_eq`. -/
theorem restrict_dualTheory_eq {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    (hCq : 𝒯.IsSupernormal (zmodSubgroup n (n / d)))
    (hCd : (dualTheory 𝒯).IsSupernormal (zmodSubgroup n d)) :
    (((dualTheory 𝒯).restrict (zmodSubgroup n d) hCd).map (zmodSubgroupMulEquiv hd).symm) =
      dualTheory ((𝒯.deflate (zmodSubgroup n (n / d)) hCq).map (zmodQuotientMulEquiv hd)) := by
  have hcongr : ∀ {𝒯₁ 𝒯₂ : SupercharacterTheory (Multiplicative (ZMod n))}
      (hEq : 𝒯₁ = 𝒯₂) (h₁ : 𝒯₁.IsSupernormal (zmodSubgroup n (n / d)))
      (h₂ : 𝒯₂.IsSupernormal (zmodSubgroup n (n / d))),
      𝒯₁.deflate (zmodSubgroup n (n / d)) h₁ = 𝒯₂.deflate (zmodSubgroup n (n / d)) h₂ := by
    rintro _ _ rfl _ _; rfl
  have hCq' : (dualTheory (dualTheory 𝒯)).IsSupernormal (zmodSubgroup n (n / d)) := by
    rwa [dualTheory_dualTheory]
  have h1 := deflate_dualTheory_eq hd hCd hCq'
  have h2 := congrArg dualTheory h1
  rw [hcongr (dualTheory_dualTheory 𝒯) hCq' hCq, dualTheory_dualTheory] at h2
  exact h2.symm

/-- **Dimension duality between restriction and deflation**: for every `𝒯`-supernormal subgroup
`H ≤ C_n` (`hHperp : (dualTheory 𝒯).IsSupernormal (zmodAnnihilator H)`),
`Nat.card (𝒯.restrict H hH).superclasses =
Nat.card ((dualTheory 𝒯).deflate (zmodAnnihilator H) hHperp).superclasses`. -/
theorem card_superclasses_restrict_eq_card_deflate_dual {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {H : Subgroup (Multiplicative (ZMod n))}
    (hH : 𝒯.IsSupernormal H)
    (hHperp : (dualTheory 𝒯).IsSupernormal (zmodAnnihilator H)) :
    Nat.card (𝒯.restrict H hH).superclasses =
      Nat.card ((dualTheory 𝒯).deflate (zmodAnnihilator H) hHperp).superclasses := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, d ∣ n ∧ H = zmodSubgroup n d :=
    ⟨Nat.card H, eq_zmodSubgroup_card H⟩
  have hd0 : d ≠ 0 := fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  have : NeZero d := ⟨hd0⟩
  have hHq : (dualTheory 𝒯).IsSupernormal (zmodSubgroup n (n / d)) := by
    rwa [← zmodAnnihilator_zmodSubgroup hd]
  have hEq_dual := deflate_dualTheory_eq hd hH hHq
  have hcard := congrArg (fun 𝒮 ↦ Nat.card 𝒮.superclasses) hEq_dual
  rw [card_dualTheory_superclasses, SupercharacterTheory.map_superclasses,
    SupercharacterTheory.map_superclasses,
    Nat.card_image_of_injective (Set.image_injective.mpr (zmodQuotientMulEquiv hd).injective),
    Nat.card_image_of_injective (Set.image_injective.mpr (zmodSubgroupMulEquiv hd).symm.injective)]
    at hcard
  have hdefl_eq :
      Nat.card ((dualTheory 𝒯).deflate (zmodAnnihilator (zmodSubgroup n d)) hHperp).superclasses =
        Nat.card ((dualTheory 𝒯).deflate (zmodSubgroup n (n / d)) hHq).superclasses := by
    congr 1
    rw [SupercharacterTheory.deflate_superclasses, SupercharacterTheory.deflate_superclasses,
      zmodAnnihilator_zmodSubgroup hd]
  rw [hdefl_eq, hcard]

/-- **Direct-product Fourier duality**: `(dualTheory 𝒯)` is a nontrivial direct-product theory if
and only if `𝒯` is a nontrivial direct-product theory. -/
theorem isNontrivialDirectProduct_dualTheory_iff {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} :
    (dualTheory 𝒯).IsNontrivialDirectProduct ↔ 𝒯.IsNontrivialDirectProduct := by
  have hforward : ∀ 𝒮 : SupercharacterTheory (Multiplicative (ZMod n)),
      𝒮.IsNontrivialDirectProduct → (dualTheory 𝒮).IsNontrivialDirectProduct := fun 𝒮 hprod ↦ by
    let C_n := Multiplicative (ZMod n)
    obtain ⟨H₁, H₂, hnt₁, hnt₂, e, 𝒯₁, 𝒯₂, h𝒮⟩ :=
      SupercharacterTheory.isNontrivialDirectProduct_iff.mp hprod
    have _ : Nontrivial H₁ := hnt₁
    have _ : Nontrivial H₂ := hnt₂
    let M₁ : Subgroup C_n := (MonoidHom.range (MonoidHom.inl H₁ H₂)).map e.toMonoidHom
    let M₂ : Subgroup C_n := (MonoidHom.range (MonoidHom.inr H₁ H₂)).map e.toMonoidHom
    let e₁ : H₁ ≃* M₁ :=
      (MulEquiv.ofBijective (MonoidHom.inl H₁ H₂).rangeRestrict
        ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).1,
         fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).trans (e.subgroupMap _)
    let e₂ : H₂ ≃* M₂ :=
      (MulEquiv.ofBijective (MonoidHom.inr H₁ H₂).rangeRestrict
        ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2,
         fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩).trans (e.subgroupMap _)
    have hM₁_nt : Nontrivial M₁ := e₁.injective.nontrivial
    have hM₂_nt : Nontrivial M₂ := e₂.injective.nontrivial
    let n₁ := Nat.card M₁
    let n₂ := Nat.card M₂
    have hn_eq : n₁ * n₂ = n := by
      have hc : Nat.card (H₁ × H₂) = Nat.card C_n := Nat.card_congr e.toEquiv
      have hCn : Nat.card C_n = n := by
        rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]
      rw [Nat.card_prod, Nat.card_congr e₁.toEquiv, Nat.card_congr e₂.toEquiv, hCn] at hc
      exact hc
    have hinf_bot : M₁ ⊓ M₂ = ⊥ := by
      ext g
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨fun ⟨hg₁, hg₂⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨M₁.one_mem, M₂.one_mem⟩⟩
      obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := hg₁
      obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := hg₂
      have heq := e.injective (hx₁.trans hx₂.symm)
      have hx₁1 : x₁ = 1 := (Prod.ext_iff.mp heq).1
      rw [← hx₁, hx₁1]; exact map_one e
    let μ : M₁ × M₂ ≃* C_n :=
      MulEquiv.ofBijective
        ({ toFun := fun p ↦ p.1.val * p.2.val
           map_one' := mul_one 1
           map_mul' := fun p q ↦ by simp [mul_left_comm, mul_comm] } :
          M₁ × M₂ →* C_n)
        (by
          have hinj : Function.Injective (fun p : M₁ × M₂ ↦ p.1.val * p.2.val) := by
            rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
            dsimp only at h
            have heq : (b₁.val⁻¹ * a₁.val) = (a₂.val * b₂.val⁻¹)⁻¹ := by
              have h' : b₁.val⁻¹ * (a₁.val * a₂.val) * b₂.val⁻¹ = 1 := by
                rw [h, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel]
              calc
                b₁.val⁻¹ * a₁.val =
                    (b₁.val⁻¹ * (a₁.val * a₂.val) * b₂.val⁻¹) * (a₂.val * b₂.val⁻¹)⁻¹ := by
                  simp [mul_assoc]
                _ = (a₂.val * b₂.val⁻¹)⁻¹ := by rw [h', one_mul]
            have hmem1 : b₁.val⁻¹ * a₁.val ∈ M₁ := M₁.mul_mem (M₁.inv_mem b₁.property) a₁.property
            have hmem2 : b₁.val⁻¹ * a₁.val ∈ M₂ :=
              heq ▸ M₂.inv_mem (M₂.mul_mem a₂.property (M₂.inv_mem b₂.property))
            have h1 : b₁.val⁻¹ * a₁.val = 1 := Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hmem1, hmem2⟩)
            have ha₁b₁ : a₁ = b₁ := Subtype.ext (eq_of_inv_mul_eq_one h1).symm
            subst ha₁b₁
            exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
          let _ : Fintype (M₁ × M₂) := Fintype.ofFinite _
          have hcard_eq : Fintype.card (M₁ × M₂) = Fintype.card C_n := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
              show Nat.card C_n = n by rw [Nat.card_eq_fintype_card]; simp [C_n, ZMod.card]]
            exact hn_eq
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩)
    have he_eq_μ : ∀ x : H₁, ∀ y : H₂, e (x, y) = (e₁ x).val * (e₂ y).val := fun x y ↦ by
      have hxy : ((x, y) : H₁ × H₂) = (x, 1) * (1, y) := by simp
      rw [hxy, map_mul]; rfl
    have h𝒮_μ : 𝒮 = (((𝒯₁.map e₁).prod (𝒯₂.map e₂)).map μ) := by
      rw [h𝒮, ← SupercharacterTheory.map_prodCongr_prod, ← SupercharacterTheory.map_trans]
      congr 1; ext ⟨x, y⟩; exact he_eq_μ x y
    obtain ⟨hd₁, hM₁_eq⟩ := eq_zmodSubgroup_card M₁
    obtain ⟨hd₂, hM₂_eq⟩ := eq_zmodSubgroup_card M₂
    have hn_div₁ : n / n₁ = n₂ := by
      rw [← hn_eq, Nat.mul_div_cancel_left n₂ Nat.card_pos]
    have hn_div₂ : n / n₂ = n₁ := by
      rw [← hn_eq, mul_comm, Nat.mul_div_cancel_left n₁ Nat.card_pos]
    have hAnn₁ : zmodAnnihilator M₁ = M₂ := by
      rw [hM₁_eq, hM₂_eq, zmodAnnihilator_zmodSubgroup hd₁, hn_div₁]
    have hAnn₂ : zmodAnnihilator M₂ = M₁ := by
      rw [hM₂_eq, hM₁_eq, zmodAnnihilator_zmodSubgroup hd₂, hn_div₂]
    have hM₁_sup : 𝒮.IsSupernormal M₁ := by
      rw [h𝒮_μ, SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
      intro K hK hne g hg
      rw [SupercharacterTheory.map_superclasses] at hK
      obtain ⟨P₀, hP₀, rfl⟩ := hK
      rw [SupercharacterTheory.mem_prod_superclasses_iff] at hP₀
      obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := hP₀
      obtain ⟨_, ⟨⟨m₁, m₂⟩, ⟨hm₁, hm₂⟩, rfl⟩, hprod_mem⟩ := hne
      obtain ⟨⟨m₁', m₂'⟩, ⟨_, hm₂'⟩, rfl⟩ := hg
      have hm₂_mem1 : (m₂ : C_n) ∈ M₁ := by
        simpa [μ] using M₁.mul_mem (M₁.inv_mem m₁.property) hprod_mem
      have hm₂_1 : m₂ = 1 := Subtype.ext (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hm₂_mem1, m₂.property⟩))
      have hC₂_1 : C₂ = {1} := Setoid.eq_of_mem_eqv_class (𝒯₂.map e₂).isPartition_superclasses.2
        hC₂ (hm₂_1 ▸ hm₂) (𝒯₂.map e₂).singleton_one_mem_superclasses (Set.mem_singleton 1)
      have hm₂'_1 : m₂' = 1 := Set.mem_singleton_iff.mp (hC₂_1 ▸ hm₂')
      change m₁'.val * m₂'.val ∈ M₁
      rw [hm₂'_1]; simp [m₁'.property]
    have hM₂_sup : 𝒮.IsSupernormal M₂ := by
      rw [h𝒮_μ, SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
      intro K hK hne g hg
      rw [SupercharacterTheory.map_superclasses] at hK
      obtain ⟨P₀, hP₀, rfl⟩ := hK
      rw [SupercharacterTheory.mem_prod_superclasses_iff] at hP₀
      obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := hP₀
      obtain ⟨_, ⟨⟨m₁, m₂⟩, ⟨hm₁, hm₂⟩, rfl⟩, hprod_mem⟩ := hne
      obtain ⟨⟨m₁', m₂'⟩, ⟨hm₁', _⟩, rfl⟩ := hg
      have hm₁_mem2 : (m₁ : C_n) ∈ M₂ := by
        simpa [μ] using M₂.mul_mem hprod_mem (M₂.inv_mem m₂.property)
      have hm₁_1 : m₁ = 1 := Subtype.ext (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨m₁.property, hm₁_mem2⟩))
      have hC₁_1 : C₁ = {1} := Setoid.eq_of_mem_eqv_class (𝒯₁.map e₁).isPartition_superclasses.2
        hC₁ (hm₁_1 ▸ hm₁) (𝒯₁.map e₁).singleton_one_mem_superclasses (Set.mem_singleton 1)
      have hm₁'_1 : m₁' = 1 := Set.mem_singleton_iff.mp (hC₁_1 ▸ hm₁')
      change m₁'.val * m₂'.val ∈ M₂
      rw [hm₁'_1]; simp [m₂'.property]
    have hM₁_D : (dualTheory 𝒮).IsSupernormal M₁ :=
      isSupernormal_dualTheory_iff.mpr (hAnn₁ ▸ hM₂_sup)
    have hM₂_D : (dualTheory 𝒮).IsSupernormal M₂ :=
      isSupernormal_dualTheory_iff.mpr (hAnn₂ ▸ hM₁_sup)
    let 𝒟₁ := (dualTheory 𝒮).restrict M₁ hM₁_D
    let 𝒟₂ := (dualTheory 𝒮).restrict M₂ hM₂_D
    refine SupercharacterTheory.isNontrivialDirectProduct_iff.mpr
      ⟨M₁, M₂, hM₁_nt, hM₂_nt, μ, 𝒟₁, 𝒟₂, ?_⟩
    let Φ := zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)
    have hmul_setSum : ∀ (C₁ : Set M₁) (C₂ : Set M₂),
        setSum ℂ (μ '' (C₁ ×ˢ C₂)) =
          setSum ℂ ((Subtype.val : M₁ → C_n) '' C₁) *
            setSum ℂ ((Subtype.val : M₂ → C_n) '' C₂) := fun C₁ C₂ ↦ by
      classical
      ext g
      rw [coeff_setSum]
      obtain ⟨⟨g₁, g₂⟩, rfl⟩ := μ.surjective g
      let _ : Fintype C₁ := Fintype.ofFinite C₁
      let _ : Fintype C₂ := Fintype.ofFinite C₂
      let _ : Fintype ((Subtype.val : M₁ → C_n) '' C₁) := Fintype.ofFinite _
      let _ : Fintype ((Subtype.val : M₂ → C_n) '' C₂) := Fintype.ofFinite _
      rw [setSum_def, setSum_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hiff_mem : μ (g₁, g₂) ∈ μ '' (C₁ ×ˢ C₂) ↔ g₁ ∈ C₁ ∧ g₂ ∈ C₂ :=
        ⟨fun ⟨p, hp, hpeq⟩ ↦ show (g₁, g₂) ∈ C₁ ×ˢ C₂ by rwa [← μ.injective hpeq],
         fun hp ↦ ⟨(g₁, g₂), hp, rfl⟩⟩
      by_cases hmem : g₁ ∈ C₁ ∧ g₂ ∈ C₂
      · rw [ite_eq_left (hiff_mem.mpr hmem), Finset.sum_eq_single g₁.val]
        · rw [Finset.sum_eq_single g₂.val]
          · simp [μ]
          · intro y₂ hy₂ hne₂
            obtain ⟨m₂, _, rfl⟩ := Set.mem_toFinset.mp hy₂
            refine ite_eq_right fun hmul ↦ ?_
            change μ (g₁, g₂) = μ (g₁, m₂) at hmul
            exact hne₂ (congrArg Subtype.val (Prod.ext_iff.mp (μ.injective hmul.symm)).2)
          · exact fun h ↦ absurd
              ((Set.mem_toFinset (s := (Subtype.val : M₂ → C_n) '' C₂)).mpr ⟨g₂, hmem.2, rfl⟩) h
        · intro y₁ hy₁ hne₁
          obtain ⟨m₁, _, rfl⟩ := Set.mem_toFinset.mp hy₁
          refine Finset.sum_eq_zero fun y₂ hy₂ ↦ ite_eq_right fun hmul ↦ ?_
          obtain ⟨m₂, _, rfl⟩ := Set.mem_toFinset.mp hy₂
          change μ (g₁, g₂) = μ (m₁, m₂) at hmul
          exact hne₁ (congrArg Subtype.val (Prod.ext_iff.mp (μ.injective hmul.symm)).1)
        · exact fun h ↦ absurd
            ((Set.mem_toFinset (s := (Subtype.val : M₁ → C_n) '' C₁)).mpr ⟨g₁, hmem.1, rfl⟩) h
      · rw [ite_eq_right (mt hiff_mem.mp hmem), eq_comm]
        refine Finset.sum_eq_zero fun y₁ hy₁ ↦ Finset.sum_eq_zero fun y₂ hy₂ ↦
          ite_eq_right fun hmul ↦ hmem ?_
        obtain ⟨m₁, hm₁, rfl⟩ := Set.mem_toFinset.mp hy₁
        obtain ⟨m₂, hm₂, rfl⟩ := Set.mem_toFinset.mp hy₂
        change μ (g₁, g₂) = μ (m₁, m₂) at hmul
        cases μ.injective hmul
        exact ⟨hm₁, hm₂⟩
    have href : ∀ P ∈ ((𝒟₁.prod 𝒟₂).map μ).superclasses,
        ∃ L ∈ (dualTheory 𝒮).superclasses, P ⊆ L := by
      intro P hP
      rw [SupercharacterTheory.map_superclasses] at hP
      obtain ⟨P₀, hP₀, rfl⟩ := hP
      rw [SupercharacterTheory.mem_prod_superclasses_iff] at hP₀
      obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := hP₀
      obtain ⟨m₁₀, hm₁₀⟩ := 𝒟₁.nonempty_of_mem_superclasses hL₁
      obtain ⟨m₂₀, hm₂₀⟩ := 𝒟₂.nonempty_of_mem_superclasses hL₂
      rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq] at hL₁ hL₂
      obtain ⟨L₀, ⟨hL₀, h₀⟩, -⟩ := (dualTheory 𝒮).isPartition_superclasses.2 (μ (m₁₀, m₂₀))
      refine ⟨L₀, hL₀, ?_⟩
      rintro _ ⟨⟨m₁, m₂⟩, ⟨hm₁, hm₂⟩, rfl⟩
      have hsame₁ : ∃ L' ∈ (dualTheory 𝒮).superclasses,
          (m₁₀ : C_n) ∈ L' ∧ (m₁ : C_n) ∈ L' :=
        ⟨_, hL₁, ⟨m₁₀, hm₁₀, rfl⟩, ⟨m₁, hm₁, rfl⟩⟩
      have hsame₂ : ∃ L' ∈ (dualTheory 𝒮).superclasses,
          (m₂₀ : C_n) ∈ L' ∧ (m₂ : C_n) ∈ L' :=
        ⟨_, hL₂, ⟨m₂₀, hm₂₀, rfl⟩, ⟨m₂, hm₂, rfl⟩⟩
      have hsame_prod : ∃ L' ∈ (dualTheory 𝒮).superclasses,
          Multiplicative.ofAdd (Multiplicative.toAdd (μ (m₁₀, m₂₀))) ∈ L' ∧
          Multiplicative.ofAdd (Multiplicative.toAdd (μ (m₁, m₂))) ∈ L' := by
        rw [same_dualTheory_superclass_iff]
        intro K hK
        rw [h𝒮_μ, SupercharacterTheory.map_superclasses] at hK
        obtain ⟨K₀, hK₀, rfl⟩ := hK
        rw [SupercharacterTheory.mem_prod_superclasses_iff] at hK₀
        obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := hK₀
        rw [hmul_setSum C₁ C₂, map_mul, Pi.mul_apply, Pi.mul_apply]
        have hsplit : ∀ (u₁ : M₁) (u₂ : M₂),
            Φ (setSum ℂ ((Subtype.val : M₁ → C_n) '' C₁)) (Multiplicative.toAdd (μ (u₁, u₂))) =
              Φ (setSum ℂ ((Subtype.val : M₁ → C_n) '' C₁)) (Multiplicative.toAdd u₁.val) ∧
            Φ (setSum ℂ ((Subtype.val : M₂ → C_n) '' C₂)) (Multiplicative.toAdd (μ (u₁, u₂))) =
              Φ (setSum ℂ ((Subtype.val : M₂ → C_n) '' C₂)) (Multiplicative.toAdd u₂.val) :=
          fun u₁ u₂ ↦ by
            classical
            let _ : Fintype ((Subtype.val : M₁ → C_n) '' C₁) := Fintype.ofFinite _
            let _ : Fintype ((Subtype.val : M₂ → C_n) '' C₂) := Fintype.ofFinite _
            have hadd : Multiplicative.toAdd (μ (u₁, u₂)) =
                Multiplicative.toAdd u₁.val + Multiplicative.toAdd u₂.val := toAdd_mul _ _
            constructor
            · rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum, hadd]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨v₁, _, rfl⟩ := Set.mem_toFinset.mp hx
              have h0 : Multiplicative.toAdd u₂.val * Multiplicative.toAdd v₁.val = 0 :=
                mem_zmodAnnihilator_iff.mp (hAnn₁.symm ▸ u₂.property) v₁.val v₁.property
              rw [add_mul, h0, add_zero]
            · rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum, hadd]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨v₂, _, rfl⟩ := Set.mem_toFinset.mp hx
              have h0 : Multiplicative.toAdd u₁.val * Multiplicative.toAdd v₂.val = 0 :=
                mem_zmodAnnihilator_iff.mp (hAnn₂.symm ▸ u₁.property) v₂.val v₂.property
              rw [add_mul, h0, zero_add]
        rw [(hsplit m₁₀ m₂₀).1, (hsplit m₁₀ m₂₀).2, (hsplit m₁ m₂).1, (hsplit m₁ m₂).2]
        have hC₁_T : (Subtype.val : M₁ → C_n) '' C₁ ∈ 𝒮.superclasses := by
          rw [h𝒮_μ, SupercharacterTheory.map_superclasses]
          refine ⟨C₁ ×ˢ {1}, (SupercharacterTheory.mem_prod_superclasses_iff _ _).mpr
            ⟨C₁, hC₁, {1}, (𝒯₂.map e₂).singleton_one_mem_superclasses, rfl⟩, ?_⟩
          ext g; simp [μ]
        have hC₂_T : (Subtype.val : M₂ → C_n) '' C₂ ∈ 𝒮.superclasses := by
          rw [h𝒮_μ, SupercharacterTheory.map_superclasses]
          refine ⟨{1} ×ˢ C₂, (SupercharacterTheory.mem_prod_superclasses_iff _ _).mpr
            ⟨{1}, (𝒯₁.map e₁).singleton_one_mem_superclasses, C₂, hC₂, rfl⟩, ?_⟩
          ext g; simp [μ]
        have h1_eq := (same_dualTheory_superclass_iff 𝒮 (Multiplicative.toAdd m₁₀.val)
          (Multiplicative.toAdd m₁.val)).mp (by simpa using hsame₁) _ hC₁_T
        have h2_eq := (same_dualTheory_superclass_iff 𝒮 (Multiplicative.toAdd m₂₀.val)
          (Multiplicative.toAdd m₂.val)).mp (by simpa using hsame₂) _ hC₂_T
        rw [h1_eq, h2_eq]
      obtain ⟨L', hL', h₀', hm'⟩ := hsame_prod
      rw [ofAdd_toAdd] at h₀' hm'
      exact Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
        hL' h₀' hL₀ h₀ ▸ hm'
    have hsub_rev : ∀ P ∈ ((𝒟₁.prod 𝒟₂).map μ).superclasses,
        ∀ L' ∈ (dualTheory 𝒮).superclasses, P ⊆ L' → L' ⊆ P := by
      intro P hP L' hL' hPL' g hgL'
      obtain ⟨g₀, hg₀P⟩ := ((𝒟₁.prod 𝒟₂).map μ).nonempty_of_mem_superclasses hP
      obtain ⟨⟨m₁₀, m₂₀⟩, rfl⟩ := μ.surjective g₀
      obtain ⟨⟨m₁, m₂⟩, rfl⟩ := μ.surjective g
      rw [SupercharacterTheory.map_superclasses] at hP
      obtain ⟨P₀, hP₀, rfl⟩ := hP
      rw [SupercharacterTheory.mem_prod_superclasses_iff] at hP₀
      obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := hP₀
      dsimp only at hPL' hg₀P ⊢
      have hg₀_mem : m₁₀ ∈ L₁ ∧ m₂₀ ∈ L₂ := by
        obtain ⟨p, hp, hpeq⟩ := hg₀P
        change (m₁₀, m₂₀) ∈ L₁ ×ˢ L₂
        rwa [← μ.injective hpeq]
      have hsame_g : ∃ M ∈ (dualTheory 𝒮).superclasses,
          Multiplicative.ofAdd (Multiplicative.toAdd (μ (m₁₀, m₂₀))) ∈ M ∧
          Multiplicative.ofAdd (Multiplicative.toAdd (μ (m₁, m₂))) ∈ M :=
        ⟨L', hL', by simpa using hPL' ⟨(m₁₀, m₂₀), hg₀_mem, rfl⟩, by simpa using hgL'⟩
      rw [same_dualTheory_superclass_iff] at hsame_g
      have hm₁_same : m₁ ∈ L₁ := by
        rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq] at hL₁
        obtain ⟨M₁', ⟨hM₁', hm₁M₁'⟩, -⟩ := (dualTheory 𝒮).isPartition_superclasses.2 m₁.val
        have heq_M : M₁' = (Subtype.val : M₁ → C_n) '' L₁ := by
          have hsame1 : ∃ M ∈ (dualTheory 𝒮).superclasses,
              Multiplicative.ofAdd (Multiplicative.toAdd m₁₀.val) ∈ M ∧
              Multiplicative.ofAdd (Multiplicative.toAdd m₁.val) ∈ M := by
            rw [same_dualTheory_superclass_iff]
            intro K hK
            rw [h𝒮_μ, SupercharacterTheory.map_superclasses] at hK
            obtain ⟨K₀, hK₀, rfl⟩ := hK
            rw [SupercharacterTheory.mem_prod_superclasses_iff] at hK₀
            obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := hK₀
            rw [hmul_setSum C₁ C₂, map_mul, Pi.mul_apply, Pi.mul_apply]
            classical
            let _ : Fintype ((Subtype.val : M₂ → C_n) '' C₂) := Fintype.ofFinite _
            have hC₂_const : ∀ u₁ : M₁,
                Φ (setSum ℂ ((Subtype.val : M₂ → C_n) '' C₂)) (Multiplicative.toAdd u₁.val) =
                  Φ (setSum ℂ ((Subtype.val : M₂ → C_n) '' C₂)) 0 := fun u₁ ↦ by
              rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨v₂, _, rfl⟩ := Set.mem_toFinset.mp hx
              rw [mem_zmodAnnihilator_iff.mp
                  (hAnn₂.symm ▸ u₁.property) v₂.val v₂.property, zero_mul]
            rw [hC₂_const m₁₀, hC₂_const m₁]
            congr 1
            have hC₁1 : μ '' (C₁ ×ˢ {1}) ∈ 𝒮.superclasses := by
              rw [h𝒮_μ, SupercharacterTheory.map_superclasses]
              exact ⟨C₁ ×ˢ {1}, (SupercharacterTheory.mem_prod_superclasses_iff _ _).mpr
                ⟨C₁, hC₁, {1}, (𝒯₂.map e₂).singleton_one_mem_superclasses, rfl⟩, rfl⟩
            have hg1 := hsame_g _ hC₁1
            have h1_eval : ∀ (u₁ : M₁) (u₂ : M₂),
                Φ (setSum ℂ (μ '' (C₁ ×ˢ ({1} : Set M₂))))
                    (Multiplicative.toAdd (μ (u₁, u₂))) =
                  Φ (setSum ℂ ((Subtype.val : M₁ → C_n) '' C₁))
                    (Multiplicative.toAdd u₁.val) := fun u₁ u₂ ↦ by
              rw [hmul_setSum C₁ {1}, Set.image_singleton, OneMemClass.coe_one,
                setSum_singleton, map_one, mul_one]
              let _ : Fintype ((Subtype.val : M₁ → C_n) '' C₁) := Fintype.ofFinite _
              have hadd : Multiplicative.toAdd (μ (u₁, u₂)) =
                  Multiplicative.toAdd u₁.val + Multiplicative.toAdd u₂.val :=
                      toAdd_mul u₁.val u₂.val
              rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum, hadd]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨v₁, _, rfl⟩ := Set.mem_toFinset.mp hx
              have h0 : Multiplicative.toAdd u₂.val * Multiplicative.toAdd v₁.val = 0 :=
                mem_zmodAnnihilator_iff.mp (by rw [hAnn₁]; exact u₂.property) v₁.val v₁.property
              rw [add_mul, h0, add_zero]
            rwa [h1_eval m₁₀ m₂₀, h1_eval m₁ m₂] at hg1
          obtain ⟨M, hM, hm₁₀M, hm₁M⟩ := hsame1
          rw [ofAdd_toAdd] at hm₁₀M hm₁M
          have hM_eq1 := Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
            hM₁' hm₁M₁' hM hm₁M
          have hM_eq2 := Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
            hM hm₁₀M hL₁ ⟨m₁₀, hg₀_mem.1, rfl⟩
          exact hM_eq1.trans hM_eq2
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := heq_M ▸ hm₁M₁'
        exact Subtype.ext hu₁_eq ▸ hu₁
      have hm₂_same : m₂ ∈ L₂ := by
        rw [SupercharacterTheory.restrict_superclasses, Set.mem_ofPred_eq] at hL₂
        obtain ⟨M₂', ⟨hM₂', hm₂M₂'⟩, -⟩ := (dualTheory 𝒮).isPartition_superclasses.2 m₂.val
        have heq_M : M₂' = (Subtype.val : M₂ → C_n) '' L₂ := by
          have hsame2 : ∃ M ∈ (dualTheory 𝒮).superclasses,
              Multiplicative.ofAdd (Multiplicative.toAdd m₂₀.val) ∈ M ∧
              Multiplicative.ofAdd (Multiplicative.toAdd m₂.val) ∈ M := by
            rw [same_dualTheory_superclass_iff]
            intro K hK
            rw [h𝒮_μ, SupercharacterTheory.map_superclasses] at hK
            obtain ⟨K₀, hK₀, rfl⟩ := hK
            rw [SupercharacterTheory.mem_prod_superclasses_iff] at hK₀
            obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := hK₀
            rw [hmul_setSum C₁ C₂, map_mul, Pi.mul_apply, Pi.mul_apply]
            classical
            let _ : Fintype ((Subtype.val : M₁ → C_n) '' C₁) := Fintype.ofFinite _
            have hC₁_const : ∀ u₂ : M₂,
                Φ (setSum ℂ ((Subtype.val : M₁ → C_n) '' C₁)) (Multiplicative.toAdd u₂.val) =
                  Φ (setSum ℂ ((Subtype.val : M₁ → C_n) '' C₁)) 0 := fun u₂ ↦ by
              rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨v₁, _, rfl⟩ := Set.mem_toFinset.mp hx
              rw [mem_zmodAnnihilator_iff.mp
                  (hAnn₁.symm ▸ u₂.property) v₁.val v₁.property, zero_mul]
            rw [hC₁_const m₂₀, hC₁_const m₂]
            congr 1
            have h1C₂ : μ '' ({1} ×ˢ C₂) ∈ 𝒮.superclasses := by
              rw [h𝒮_μ, SupercharacterTheory.map_superclasses]
              exact ⟨{1} ×ˢ C₂, (SupercharacterTheory.mem_prod_superclasses_iff _ _).mpr
                ⟨{1}, (𝒯₁.map e₁).singleton_one_mem_superclasses, C₂, hC₂, rfl⟩, rfl⟩
            have hg2 := hsame_g _ h1C₂
            have h2_eval : ∀ (u₁ : M₁) (u₂ : M₂),
                Φ (setSum ℂ (μ '' (({1} : Set M₁) ×ˢ C₂)))
                    (Multiplicative.toAdd (μ (u₁, u₂))) =
                  Φ (setSum ℂ ((Subtype.val : M₂ → C_n) '' C₂))
                    (Multiplicative.toAdd u₂.val) := fun u₁ u₂ ↦ by
              rw [hmul_setSum {1} C₂, Set.image_singleton, OneMemClass.coe_one,
                setSum_singleton, map_one, one_mul]
              let _ : Fintype ((Subtype.val : M₂ → C_n) '' C₂) := Fintype.ofFinite _
              have hadd : Multiplicative.toAdd (μ (u₁, u₂)) =
                  Multiplicative.toAdd u₁.val + Multiplicative.toAdd u₂.val :=
                      toAdd_mul u₁.val u₂.val
              rw [zmodFourierAlgEquiv_setSum, zmodFourierAlgEquiv_setSum, hadd]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨v₂, _, rfl⟩ := Set.mem_toFinset.mp hx
              have h0 : Multiplicative.toAdd u₁.val * Multiplicative.toAdd v₂.val = 0 :=
                mem_zmodAnnihilator_iff.mp (by rw [hAnn₂]; exact u₁.property) v₂.val v₂.property
              rw [add_mul, h0, zero_add]
            rwa [h2_eval m₁₀ m₂₀, h2_eval m₁ m₂] at hg2
          obtain ⟨M, hM, hm₂₀M, hm₂M⟩ := hsame2
          rw [ofAdd_toAdd] at hm₂₀M hm₂M
          have hM_eq1 := Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
            hM₂' hm₂M₂' hM hm₂M
          have hM_eq2 := Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
            hM hm₂₀M hL₂ ⟨m₂₀, hg₀_mem.2, rfl⟩
          exact hM_eq1.trans hM_eq2
        obtain ⟨u₂, hu₂, hu₂_eq⟩ := heq_M ▸ hm₂M₂'
        exact Subtype.ext hu₂_eq ▸ hu₂
      exact ⟨(m₁, m₂), ⟨hm₁_same, hm₂_same⟩, rfl⟩
    apply SupercharacterTheory.ext_superclasses
    ext L
    constructor
    · intro hL
      obtain ⟨g₀, hg₀L⟩ := (dualTheory 𝒮).nonempty_of_mem_superclasses hL
      obtain ⟨P, ⟨hP, hg₀P⟩, -⟩ := ((𝒟₁.prod 𝒟₂).map μ).isPartition_superclasses.2 g₀
      obtain ⟨L', hL', hPL'⟩ := href P hP
      have hLL' : L = L' := Setoid.eq_of_mem_eqv_class (dualTheory 𝒮).isPartition_superclasses.2
        hL hg₀L hL' (hPL' hg₀P)
      subst hLL'
      exact Set.Subset.antisymm (hsub_rev P hP L hL hPL') hPL' ▸ hP
    · intro hP
      obtain ⟨L', hL', hPL'⟩ := href L hP
      exact Set.Subset.antisymm hPL' (hsub_rev L hP L' hL' hPL') ▸ hL'
  exact ⟨fun h ↦ dualTheory_dualTheory 𝒯 ▸ hforward (dualTheory 𝒯) h, hforward 𝒯⟩

end PaperLib.RepresentationTheory.Rep.Supercharacter
