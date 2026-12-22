module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.LayerKernel

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Non-Periodic Prime-Square Projections and Pure-Layer Classification

This module proves the non-periodic prime-square layer stabilizer projection law
(`unitsMap_layerStab_prime_mul`) and establishes the complete classification of pure-layer
supercharacter theories on `C_n = Multiplicative (ZMod n)` into automorphism-orbit theories and
nontrivial `Δ`-products (`eq_autOrbitTheory_of_rad_eq_bot`, `isAutomorphismOrbit_of_rad_eq_bot`,
`isNontrivialDeltaProduct_of_rad_ne_bot`, `pureLayer_classification`)
.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Universal Lower-Bound Inclusion via Modulo-`p` `p`-th Power Flatness -/

private theorem layerStab_le_map_prime_mul {N p m : ℕ} [NeZero N] (hN_eq : p * m = N)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod N))} (h𝒯 : IsPureLayer 𝒯)
    (hp : p.Prime) (_hpm : p ∣ m)
    (hker : ∀ u ∈ layerStab 𝒯 N (dvd_refl N),
      ZMod.unitsMap (hN_eq ▸ dvd_mul_left m p) u = 1 → u = 1) :
    layerStab 𝒯 m (hN_eq ▸ dvd_mul_left m p) ≤
      (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap (hN_eq ▸ dvd_mul_left m p)) := by
  subst hN_eq
  let n := p * m
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero (NeZero.ne n))
  have _ : NeZero m := ⟨hm0.ne'⟩
  have hpn : p ∣ n := dvd_mul_right p m
  have hdiv_n : n / p = m := Nat.mul_div_cancel_left m hp.pos
  let x₀ := zmodLayerGen n n
  have hx₀_ord : x₀ ∈ zmodOrderLayer n n := zmodLayerGen_mem_orderLayer (dvd_refl n)
  have hx₀_pow_n : x₀ ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (mem_zmodOrderLayer_iff.mp hx₀_ord))
  let xm := zmodLayerGen n m
  have hxm_ord : xm ∈ zmodOrderLayer n m := zmodLayerGen_mem_orderLayer (dvd_mul_left m p)
  have hxm_pow_m : xm ^ m = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (mem_zmodOrderLayer_iff.mp hxm_ord))
  have hx₀_p_eq : x₀ ^ p = xm := by
    dsimp only [x₀, xm]
    have hdiv_nm : n / m = p := by dsimp only [n]; rw [mul_comm, Nat.mul_div_cancel_left p hm0]
    rw [zmodLayerGen_self, zmodLayerGen_def, hdiv_nm, ← ofAdd_nsmul, nsmul_one]
  let H_n := layerStab 𝒯 n (dvd_refl n)
  let B_n := zmodSuperclassOf 𝒯 x₀
  have hBn_orb := h𝒯.superclass_eq_layerStab_orbit (dvd_refl n) (zmodSuperclassOf_mem 𝒯 x₀)
    (self_mem_zmodSuperclassOf 𝒯 x₀) hx₀_ord
  have hBn_sub : B_n ⊆ zmodOrderLayer n n := by
    have hsub := h𝒯.subset_orderLayer_of_mem (zmodSuperclassOf_mem 𝒯 x₀)
      (self_mem_zmodSuperclassOf 𝒯 x₀)
    rwa [mem_zmodOrderLayer_iff.mp hx₀_ord] at hsub
  have hpow_u : ∀ u : (ZMod n)ˣ, (x₀ ^ (u : ZMod n).val) ^ p =
      xm ^ (ZMod.unitsMap (dvd_mul_left m p) u : ZMod m).val := fun u ↦ by
    rw [← pow_mul, mul_comm _ p, pow_mul, hx₀_p_eq, ZMod.unitsMap_val, ZMod.cast_eq_val,
      ZMod.val_natCast]
    conv_lhs =>
      rw [← Nat.mod_add_div (u : ZMod n).val m, pow_add, pow_mul, hxm_pow_m, one_pow, mul_one]
  have hflat_eq : pPowFlat p B_n =
      (fun w : (ZMod m)ˣ ↦ xm ^ (w : ZMod m).val) ''
        ((H_n.map (ZMod.unitsMap (dvd_mul_left m p)) : Subgroup (ZMod m)ˣ) : Set (ZMod m)ˣ) := by
    apply Set.Subset.antisymm
    · intro g hg
      obtain ⟨z, hzB, rfl⟩ := pPowFlat_subset_pow p B_n hg
      dsimp only [B_n] at hzB; rw [hBn_orb] at hzB
      obtain ⟨u, hu, rfl⟩ := hzB
      exact ⟨ZMod.unitsMap (dvd_mul_left m p) u, ⟨u, hu, rfl⟩, (hpow_u u).symm⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      dsimp only
      rw [← hpow_u u]
      let z := x₀ ^ (u : ZMod n).val
      have hzB : z ∈ B_n := by dsimp only [B_n]; rw [hBn_orb]; exact ⟨u, hu, rfl⟩
      have hz_ord : z ∈ zmodOrderLayer n n := hBn_sub hzB
      rw [mem_pPowFlat_iff_of_prime_subgroup hp (card_zmodSubgroup hpn)
        (fun y ↦ (mem_zmodSubgroup_iff n p y).symm) B_n z]
      have hinter_eq : B_n ∩ (fun h ↦ z * h) '' (zmodSubgroup n p : Set _) = {z} := by
        apply Set.Subset.antisymm
        · rintro z' ⟨hz'B, h, hhP, rfl⟩
          dsimp only [B_n] at hz'B; rw [hBn_orb] at hz'B
          obtain ⟨v, hv, hz'eq⟩ := hz'B
          let w : (ZMod n)ˣ := u⁻¹ * v
          have hwH : w ∈ H_n := H_n.mul_mem (H_n.inv_mem hu) hv
          have hzw : z ^ (w : ZMod n).val = z * h := by
            dsimp only [z]
            rw [← pow_mul]
            have hmod : ((u : ZMod n).val * (w : ZMod n).val) % n = (v : ZMod n).val := by
              have hmul_uv : u * w = v := mul_inv_cancel_left u v
              rw [← ZMod.val_mul, show (u : ZMod n) * (w : ZMod n) = (v : ZMod n) from
                congrArg Units.val hmul_uv]
            conv_lhs =>
              rw [← Nat.mod_add_div ((u : ZMod n).val * (w : ZMod n).val) n, hmod, pow_add,
                pow_mul, hx₀_pow_n, one_pow, mul_one]
            exact hz'eq
          have hdiff : z ^ (w : ZMod n).val * z⁻¹ = h := by
            rw [hzw, mul_comm z h, mul_inv_cancel_right]
          have hw_ker1 : ZMod.unitsMap (Nat.div_dvd_of_dvd hpn) w = 1 :=
            (pow_val_mul_inv_mem_prime_subgroup_iff hp hpn hz_ord w).mp (hdiff ▸ hhP)
          have hw_ker2 : ZMod.unitsMap (dvd_mul_left m p) w = 1 := by
            apply Units.ext
            rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
            have hv1 := congrArg Units.val hw_ker1
            rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv1
            have hm1 : (w : ZMod n).val ≡ 1 [MOD m] := by
              rw [← hdiv_n]
              exact (ZMod.natCast_eq_natCast_iff _ 1 (n / p)).mp
                (by simpa only [Nat.cast_one] using hv1)
            simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 m).mpr hm1
          have hw1 : w = 1 := hker w hwH hw_ker2
          have hvu : v = u := by
            have h1 := congrArg (u * ·) hw1
            simpa [w, mul_one] using h1
          dsimp only
          rw [← hz'eq, hvu]
          exact Set.mem_singleton z
        · rintro _ rfl
          exact ⟨hzB, 1, (zmodSubgroup n p).one_mem, mul_one z⟩
      rw [hinter_eq, Set.ncard_singleton]
      exact ⟨zero_lt_one, hp.one_lt⟩
  refine layerStab_le_of_isSuperclassUnion (dvd_mul_left m p) hxm_ord ?_
  rw [← hflat_eq]
  exact isSuperclassUnion_pPowFlat hp
    (isSuperclassUnion_of_mem_superclasses (zmodSuperclassOf_mem 𝒯 x₀))

/-! ### 2. The Dyadic `8r → 4r` Parity Contradiction -/

private theorem zmod8_g2_cases (g2 : (ZMod 8)ˣ)
    (hproj : ZMod.unitsMap (⟨2, rfl⟩ : 4 ∣ 8) g2 = primePowKerGen 2 2 Nat.prime_two le_rfl) :
    ((g2 : ZMod 8) = 3 ∨ (g2 : ZMod 8) = 7) ∧ (3 : ZMod 8) ≠ 3 * (g2 : ZMod 8) ∧ g2 ≠ 1 := by
  rw [Units.ext_iff, ZMod.unitsMap_val, ZMod.cast_eq_val, primePowKerGen_val] at hproj
  revert g2 hproj
  decide

private theorem zmod8_fiber_hit_xor (g2 w8 : (ZMod 8)ˣ) (v4 : (ZMod 4)ˣ)
    (hg2 : (g2 : ZMod 8) = 3 ∨ (g2 : ZMod 8) = 7) :
    let y_add : ZMod 8 := ((2 * (v4 : ZMod 4).val : ℕ) : ZMod 8)
    let a1 : ZMod 8 := (w8 : ZMod 8) + y_add
    let a2 : ZMod 8 := (g2 : ZMod 8) * (w8 : ZMod 8) + y_add
    ((a1 = 3 ∨ a1 = 3 * (g2 : ZMod 8)) ∧ ¬ (a2 = 3 ∨ a2 = 3 * (g2 : ZMod 8))) ∨
      (¬ (a1 = 3 ∨ a1 = 3 * (g2 : ZMod 8)) ∧ (a2 = 3 ∨ a2 = 3 * (g2 : ZMod 8))) := by
  revert g2 w8 v4
  decide

private def zmodCrtMulEquiv {a b : ℕ} (hcop : a.Coprime b) :
    Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b) where
  toFun x := (Multiplicative.ofAdd (ZMod.chineseRemainder hcop (Multiplicative.toAdd x)).1,
    Multiplicative.ofAdd (ZMod.chineseRemainder hcop (Multiplicative.toAdd x)).2)
  invFun p := Multiplicative.ofAdd
    ((ZMod.chineseRemainder hcop).symm (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2))
  left_inv x := by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_mul' x y := by simp [toAdd_mul, map_add, ofAdd_add]

private theorem layerStab_eight_to_four_odd {N M r : ℕ} [NeZero N] [NeZero M]
    (hr0 : 0 < r) (hodd : ¬ 2 ∣ r) (hN : 8 * r = N) (hM : 4 * r = M) (hMN : M ∣ N)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod N))} (h𝒯 : IsPureLayer 𝒯)
    (hker8 : ∀ u ∈ layerStab 𝒯 N (dvd_refl N), ZMod.unitsMap hMN u = 1 → u = 1)
    (hH4_le : layerStab 𝒯 M hMN ≤ (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap hMN)) :
    (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap hMN) ≤ layerStab 𝒯 M hMN := by
  classical
  subst hN; subst hM
  have _ : NeZero r := ⟨hr0.ne'⟩
  have hcop2 : (2 : ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have hcop4 : (2 ^ 2).Coprime r := hcop2.pow_left 2
  have hcop8 : (8 : ℕ).Coprime r := hcop2.pow_left 3
  let H8 := layerStab 𝒯 (8 * r) (dvd_refl (8 * r))
  let H4 := layerStab 𝒯 (4 * r) hMN
  let J := H8.map (ZMod.unitsMap hMN)
  by_contra hnot_le
  -- 1. Establish `J.map (4r → 2r) = H4.map (4r → 2r)`, `ker (4r → 2r) ≤ J`, `ker ⊓ H4 = ⊥`:
  have hdiv_8_4 : (8 * r) / (4 * r) = 2 := by
    have h1 : 8 * r = 2 * (4 * r) := by ring
    rw [h1, Nat.mul_div_cancel _ (mul_pos (by decide) hr0)]
  let ℬ := (𝒯.deflate (zmodSubgroup (8 * r) ((8 * r) / (4 * r))) (isPureLayer_iff.mp h𝒯 _)).map
    (zmodQuotientMulEquiv hMN)
  have hℬ : IsPureLayer ℬ := h𝒯.deflate_map hMN
  have hℬ_4r : layerStab ℬ (4 * r) (dvd_refl (4 * r)) = J :=
    layerStab_deflate_map_eq hMN (dvd_refl (4 * r)) (dvd_refl (8 * r))
      (by rw [hdiv_8_4]; ring) h𝒯
  have hd_2_4 : 2 * r ∣ 4 * r := ⟨2, by ring⟩
  have hℬ_2r : layerStab ℬ (2 * r) hd_2_4 = H4.map (ZMod.unitsMap hd_2_4) := by
    have h := layerStab_deflate_map_eq hMN hd_2_4 hMN (by rw [hdiv_8_4]; ring) h𝒯
    exact h
  have hmap_2r : J.map (ZMod.unitsMap hd_2_4) = H4.map (ZMod.unitsMap hd_2_4) := by
    rw [← hℬ_4r, ← hℬ_2r]
    exact unitsMap_layerStab_four_to_two_odd hℬ (dvd_refl (4 * r)) hodd
  have hp2_4r : 2 ^ 2 ∣ 4 * r := dvd_mul_right 4 r
  have hdiv_4_2 : (4 * r) / 2 = 2 * r := by
    have h1 : 4 * r = 2 * (2 * r) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  have hker_4_2_eq : ∀ v : (ZMod (4 * r))ˣ,
      ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) hp2_4r)) v = 1 ↔
        ZMod.unitsMap (dvd_mul_left r 4) v = 1 := fun v ↦ by
    have h1 : ZMod.unitsMap
        (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) hp2_4r)) v = 1 ↔
        ZMod.unitsMap hd_2_4 v = 1 := by
      have _ : NeZero ((4 * r) / 2) := ⟨by rw [hdiv_4_2]; positivity⟩
      have _ : NeZero (2 * r) := ⟨by positivity⟩
      simp only [Units.ext_iff, Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
      constructor <;> intro hv
      · have hm : (v : ZMod (4 * r)).val ≡ 1 [MOD 2 * r] := by
          rw [← hdiv_4_2]
          exact (ZMod.natCast_eq_natCast_iff _ 1 ((4 * r) / 2)).mp
            (by simpa only [Nat.cast_one] using hv)
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 (2 * r)).mpr hm
      · have hm : (v : ZMod (4 * r)).val ≡ 1 [MOD (4 * r) / 2] := by
          rw [hdiv_4_2]
          exact (ZMod.natCast_eq_natCast_iff _ 1 (2 * r)).mp
            (by simpa only [Nat.cast_one] using hv)
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 ((4 * r) / 2)).mpr hm
    rw [h1]
    exact ⟨fun hv ↦ by
        have h := congrArg (ZMod.unitsMap (dvd_mul_left r 2)) hv
        rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one] at h,
      fun hv ↦ unitsMap_two_mul_odd_injective hr0 hodd <| by
        rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one]; exact hv⟩
  have hker_le_J : (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) hp2_4r))).ker ≤ J := by
    rcases unitsMap_ker_inf_eq_bot_or_le Nat.prime_two hp2_4r J with hinf | hle
    · exfalso; apply hnot_le
      intro v hvJ
      have hmem : ZMod.unitsMap hd_2_4 v ∈ H4.map (ZMod.unitsMap hd_2_4) :=
        hmap_2r ▸ ⟨v, hvJ, rfl⟩
      obtain ⟨w, hwH4, hw_eq⟩ := hmem
      have hvw_r : ZMod.unitsMap (dvd_mul_left r 4) (v * w⁻¹) = 1 := by
        have h := congrArg (ZMod.unitsMap (dvd_mul_left r 2)) hw_eq
        rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ZMod.unitsMap_comp] at h
        rw [map_mul, map_inv, ← h, mul_inv_cancel]
      have hvw1 : v * w⁻¹ = 1 := hinf _ (J.mul_mem hvJ (J.inv_mem (hH4_le hwH4)))
        ((hker_4_2_eq _).mpr hvw_r)
      exact eq_of_mul_inv_eq_one hvw1 ▸ hwH4
    · exact hle
  have hH4_inj_r : ∀ v ∈ H4, ZMod.unitsMap (dvd_mul_left r 4) v = 1 → v = 1 := by
    rcases unitsMap_ker_inf_eq_bot_or_le Nat.prime_two hp2_4r H4 with hinf | hle
    · exact fun v hv hvr ↦ hinf v hv ((hker_4_2_eq v).mpr hvr)
    · exfalso; apply hnot_le
      intro v hvJ
      have hmem : ZMod.unitsMap hd_2_4 v ∈ H4.map (ZMod.unitsMap hd_2_4) :=
        hmap_2r ▸ ⟨v, hvJ, rfl⟩
      obtain ⟨w, hwH4, hw_eq⟩ := hmem
      have hvw_r : ZMod.unitsMap (dvd_mul_left r 4) (v * w⁻¹) = 1 := by
        have h := congrArg (ZMod.unitsMap (dvd_mul_left r 2)) hw_eq
        rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ZMod.unitsMap_comp] at h
        rw [map_mul, map_inv, ← h, mul_inv_cancel]
      have hvw_H4 : v * w⁻¹ ∈ H4 := hle ((hker_4_2_eq _).mpr hvw_r)
      have hv_eq : v = (v * w⁻¹) * w := by simp
      exact hv_eq ▸ H4.mul_mem hvw_H4 hwH4
  -- 2. Parametrize `H8` and `H4` over `H_r := layerStab 𝒯 r`:
  let H_r := layerStab 𝒯 r (dvd_mul_left r 8)
  have hH8_map_r : H8.map (ZMod.unitsMap (dvd_mul_left r 8)) = H_r :=
    unitsMap_layerStab_coprime h𝒯 (dvd_refl (8 * r)) hcop8
  have hH4_map_r : H4.map (ZMod.unitsMap (dvd_mul_left r 4)) = H_r :=
    unitsMap_layerStab_coprime h𝒯 hMN hcop4
  let g4 := mkPrimeKerUnit Nat.prime_two le_rfl hcop4
  have hg4_J : g4 ∈ J := hker_le_J (mkPrimeKerUnit_mem_ker Nat.prime_two le_rfl hcop4 hp2_4r)
  obtain ⟨g₀, hg₀_H8, hg₀_map⟩ := hg4_J
  let e8 := zmodCrtUnits hcop8
  let e4 := zmodCrtUnits hcop4
  let g2 : (ZMod 8)ˣ := (e8 g₀).1
  have hg₀_snd : (e8 g₀).2 = 1 := by
    rw [zmodCrtUnits_snd, show ZMod.unitsMap (dvd_mul_left r 8) g₀ =
      ZMod.unitsMap (dvd_mul_left r 4) (ZMod.unitsMap hMN g₀) by
        rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp],
      hg₀_map, ← zmodCrtUnits_snd hcop4]
    dsimp only [g4]; rw [zmodCrtUnits_mkPrimeKerUnit]
  have hg2_proj : ZMod.unitsMap (⟨2, rfl⟩ : 4 ∣ 8) g2 =
      primePowKerGen 2 2 Nat.prime_two le_rfl := by
    dsimp only [g2]
    rw [zmodCrtUnits_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
      show ZMod.unitsMap (dvd_trans ⟨2, rfl⟩ (dvd_mul_right 8 r)) g₀ =
        ZMod.unitsMap (dvd_mul_right 4 r) (ZMod.unitsMap hMN g₀) by
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp],
      hg₀_map, ← zmodCrtUnits_fst hcop4]
    dsimp only [g4]; rw [zmodCrtUnits_mkPrimeKerUnit]
  obtain ⟨hg2_val, h3_ne, hg2_ne1⟩ := zmod8_g2_cases g2 hg2_proj
  have hker_4_r_pair : ∀ v : (ZMod (4 * r))ˣ,
      ZMod.unitsMap (dvd_mul_left r 4) v = 1 → v = 1 ∨ v = g4 := fun v hv1 ↦ by
    have hv_snd : (e4 v).2 = 1 := by rwa [zmodCrtUnits_snd]
    have hv_fst : (e4 v).1 = 1 ∨ (e4 v).1 = primePowKerGen 2 2 Nat.prime_two le_rfl := by
      rw [Units.ext_iff, Units.ext_iff, primePowKerGen_val]
      generalize (e4 v).1 = u4; revert u4; decide
    rcases hv_fst with hf1 | hf3
    · left; exact e4.injective (Prod.ext hf1 hv_snd |>.trans (map_one e4).symm)
    · right
      dsimp only [g4, e4] at hf3 hv_snd ⊢
      exact (zmodCrtUnits hcop4).injective
        (Prod.ext hf3 hv_snd |>.trans (zmodCrtUnits_mkPrimeKerUnit _ _ _).symm)
  -- Sections `σ8 : H_r → H8` and `σ4 : H_r → H4`:
  have hex_σ8 : ∀ wr : H_r, ∃ u : H8, ZMod.unitsMap (dvd_mul_left r 8) u.val = wr.val := fun wr ↦ by
    have hmem : wr.val ∈ H8.map (ZMod.unitsMap (dvd_mul_left r 8)) := hH8_map_r.symm ▸ wr.property
    obtain ⟨u, hu, heq⟩ := hmem; exact ⟨⟨u, hu⟩, heq⟩
  choose σ8 hσ8 using hex_σ8
  have hex_σ4 : ∀ vr : H_r, ∃ v : H4, ZMod.unitsMap (dvd_mul_left r 4) v.val = vr.val := fun vr ↦ by
    have hmem : vr.val ∈ H4.map (ZMod.unitsMap (dvd_mul_left r 4)) := hH4_map_r.symm ▸ vr.property
    obtain ⟨v, hv, heq⟩ := hmem; exact ⟨⟨v, hv⟩, heq⟩
  choose σ4 hσ4 using hex_σ4
  have hσ4_bij : Function.Bijective σ4 := by
    refine ⟨fun v₁ v₂ h ↦ Subtype.ext ((hσ4 v₁).symm.trans
      ((congrArg (fun x : H4 ↦ ZMod.unitsMap (dvd_mul_left r 4) x.val) h).trans (hσ4 v₂))),
      fun v ↦ ?_⟩
    let vr_v : H_r := ⟨ZMod.unitsMap (dvd_mul_left r 4) v.val,
      hH4_map_r ▸ (⟨v.val, v.property, rfl⟩ : ZMod.unitsMap (dvd_mul_left r 4) v.val ∈ H4.map _)⟩
    refine ⟨vr_v, Subtype.ext ?_⟩
    have hdiff : ZMod.unitsMap (dvd_mul_left r 4) ((σ4 vr_v).val * v.val⁻¹) = 1 := by
      rw [map_mul, map_inv, hσ4, mul_inv_cancel]
    exact eq_of_mul_inv_eq_one (hH4_inj_r _ (H4.mul_mem (σ4 _).property
        (H4.inv_mem v.property)) hdiff)
  let φ8 : Bool × H_r → H8 := fun ⟨b, wr⟩ ↦
    ⟨if b then g₀ * (σ8 wr).val else (σ8 wr).val,
     by split_ifs; exacts [H8.mul_mem hg₀_H8 (σ8 wr).property, (σ8 wr).property]⟩
  have hφ8_bij : Function.Bijective φ8 := by
    refine ⟨fun ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ h ↦ ?_, fun u ↦ ?_⟩
    · have hval := congrArg Subtype.val h
      have hsnd := congrArg (fun x ↦ (e8 x).2) hval
      have hg₀_s : ∀ x, (e8 (g₀ * x)).2 = (e8 x).2 := fun x ↦ by
        rw [map_mul, Prod.snd_mul, hg₀_snd, one_mul]
      have hw_eq : w₁ = w₂ := by
        apply Subtype.ext
        rw [← hσ8 w₁, ← hσ8 w₂, ← zmodCrtUnits_snd hcop8, ← zmodCrtUnits_snd hcop8]
        dsimp only [φ8] at hsnd
        cases b₁ <;> cases b₂ <;>
          simp only [ite_true, ite_false, Bool.false_eq_true, hg₀_s] at hsnd <;>
          exact hsnd
      subst hw_eq
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; dsimp only [φ8] at hval
        simp only [ite_true, ite_false, Bool.false_eq_true] at hval
        have hg1 : g₀ = 1 := mul_right_cancel (hval.symm.trans (one_mul _).symm)
        exact hg2_ne1 (by dsimp only [g2]; rw [hg1, map_one]; rfl)
      · exfalso; dsimp only [φ8] at hval
        simp only [ite_true, ite_false, Bool.false_eq_true] at hval
        have hg1 : g₀ = 1 := mul_right_cancel (hval.trans (one_mul _).symm)
        exact hg2_ne1 (by dsimp only [g2]; rw [hg1, map_one]; rfl)
      · rfl
    · let wr : H_r := ⟨ZMod.unitsMap (dvd_mul_left r 8) u.val, hH8_map_r ▸ ⟨u.val, u.property, rfl⟩⟩
      let q_u : (ZMod (8 * r))ˣ := u.val * ((σ8 wr).val)⁻¹
      have hq_H8 : q_u ∈ H8 := H8.mul_mem u.property (H8.inv_mem (σ8 wr).property)
      have hq_r : ZMod.unitsMap (dvd_mul_left r 4) (ZMod.unitsMap hMN q_u) = 1 := by
        rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
        dsimp only [q_u]
        rw [map_mul, map_inv, hσ8 wr, mul_inv_cancel]
      rcases hker_4_r_pair _ hq_r with h1 | hg4_eq
      · have hq1 : q_u = 1 := hker8 q_u hq_H8 h1
        exact ⟨(false, wr), Subtype.ext (eq_of_mul_inv_eq_one hq1).symm⟩
      · have hqg₀ : q_u = g₀ := by
          have hd1 : ZMod.unitsMap hMN (q_u * g₀⁻¹) = 1 := by
            rw [map_mul, map_inv, hg4_eq, hg₀_map, mul_inv_cancel]
          exact eq_of_mul_inv_eq_one (hker8 _ (H8.mul_mem hq_H8 (H8.inv_mem hg₀_H8)) hd1)
        refine ⟨(true, wr), Subtype.ext ?_⟩
        dsimp only [φ8]; rw [ite_eq_left rfl, ← hqg₀]
        dsimp only [q_u]; group
  -- 3. Evaluate `W := setSum ℂ B8 * setSum ℂ K4` at `y₁ = (3, 2)` and `y₂ = g₀ • y₁ = (3 * g2, 2)`:
  let e_ring : ZMod (8 * r) ≃+* ZMod 8 × ZMod r := ZMod.chineseRemainder hcop8
  let e_mul := zmodCrtMulEquiv hcop8
  let x8 := zmodLayerGen (8 * r) (8 * r)
  have hx8_ord : x8 ∈ zmodOrderLayer (8 * r) (8 * r) :=
    zmodLayerGen_mem_orderLayer (dvd_refl (8 * r))
  let B8 := zmodSuperclassOf 𝒯 x8
  have hB8_orb := h𝒯.superclass_eq_layerStab_orbit (dvd_refl (8 * r)) (zmodSuperclassOf_mem 𝒯 x8)
    (self_mem_zmodSuperclassOf 𝒯 x8) hx8_ord
  let x4 : Multiplicative (ZMod (8 * r)) :=
    e_mul.symm (Multiplicative.ofAdd (2 : ZMod 8), Multiplicative.ofAdd (1 : ZMod r))
  have hx4_ord : x4 ∈ zmodOrderLayer (8 * r) (4 * r) := by
    rw [mem_zmodOrderLayer_iff, ← MulEquiv.orderOf_eq e_mul, e_mul.apply_symm_apply,
      Prod.orderOf_mk]
    have ho2 : orderOf (Multiplicative.ofAdd (2 : ZMod 8)) = 4 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hlt hm0 ↦ ?_⟩
      rcases m with _ | _ | _ | _ | m <;> first | omega | decide
    have ho1 : orderOf (Multiplicative.ofAdd (1 : ZMod r)) = r := by
      rw [← zmodLayerGen_self r]
      exact mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer (dvd_refl r))
    have h4r : Nat.Coprime 4 r := hcop4
    rw [ho2, ho1, h4r.lcm_eq_mul]
  let K4 := zmodSuperclassOf 𝒯 x4
  have hK4_orb := h𝒯.superclass_eq_layerStab_orbit hMN (zmodSuperclassOf_mem 𝒯 x4)
    (self_mem_zmodSuperclassOf 𝒯 x4) hx4_ord
  let y₁ : Multiplicative (ZMod (8 * r)) :=
    e_mul.symm (Multiplicative.ofAdd (3 : ZMod 8), Multiplicative.ofAdd (2 : ZMod r))
  have hy₁_ord : y₁ ∈ zmodOrderLayer (8 * r) (8 * r) := by
    rw [mem_zmodOrderLayer_iff, ← MulEquiv.orderOf_eq e_mul, e_mul.apply_symm_apply,
      Prod.orderOf_mk]
    have ho3 : orderOf (Multiplicative.ofAdd (3 : ZMod 8)) = 8 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hlt hm0 ↦ ?_⟩
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m <;> first | omega | decide
    have ho2r : orderOf (Multiplicative.ofAdd (2 : ZMod r)) = r := by
      have h2u : Multiplicative.ofAdd (2 : ZMod r) =
          zmodMulAutHom r (ZMod.unitOfCoprime 2 hcop2) (zmodLayerGen r r) := by
        rw [zmodLayerGen_self, zmodMulAutHom_apply]; congr 1; simp
      rw [h2u, MulEquiv.orderOf_eq]
      exact mem_zmodOrderLayer_iff.mp (zmodLayerGen_mem_orderLayer (dvd_refl r))
    rw [ho3, ho2r, hcop8.lcm_eq_mul]
  let y₂ := zmodMulAutHom (8 * r) g₀ y₁
  have hy₂_emul : e_mul y₂ =
      (Multiplicative.ofAdd (3 * (g2 : ZMod 8)), Multiplicative.ofAdd (2 : ZMod r)) := by
    have hy₂_add : Multiplicative.toAdd y₂ = (g₀ : ZMod (8 * r)) * e_ring.symm (3, 2) := by
      change Multiplicative.toAdd (zmodMulAutHom (8 * r) g₀
        (Multiplicative.ofAdd (e_ring.symm (3, 2)))) = _
      rw [zmodMulAutHom_apply, toAdd_ofAdd]
    have hg₀_ring : e_ring (g₀ : ZMod (8 * r)) = ((g2 : ZMod 8), (1 : ZMod r)) := by
      have h1 : (e_ring (g₀ : ZMod (8 * r))).1 = (g2 : ZMod 8) := by
        dsimp only [g2, e8, e_ring]; rw [zmodCrtUnits_def]; rfl
      have h2 : (e_ring (g₀ : ZMod (8 * r))).2 = ((e8 g₀).2 : ZMod r) := by
        dsimp only [e8, e_ring]; rw [zmodCrtUnits_def]; rfl
      exact Prod.ext h1 (by rw [h2, hg₀_snd]; rfl)
    change (Multiplicative.ofAdd (e_ring (Multiplicative.toAdd y₂)).1,
      Multiplicative.ofAdd (e_ring (Multiplicative.toAdd y₂)).2) = _
    rw [hy₂_add, map_mul, hg₀_ring, e_ring.apply_symm_apply]
    ext <;> simp [mul_comm]
  have hy₁_ne_y₂ : y₁ ≠ y₂ := fun hEq ↦ by
    have h := congrArg (fun z ↦ Multiplicative.toAdd (e_mul z).1) hEq
    rw [e_mul.apply_symm_apply, hy₂_emul, toAdd_ofAdd, toAdd_ofAdd] at h
    exact h3_ne h
  have hy₂_same : y₂ ∈ zmodSuperclassOf 𝒯 y₁ := by
    have hstab_eq := zmodSetStab_eq_of_mem_orderLayer (dvd_refl (8 * r)) 𝒯
      (zmodSuperclassOf_mem 𝒯 x8) (zmodSuperclassOf_mem 𝒯 y₁)
      (self_mem_zmodSuperclassOf 𝒯 x8) hx8_ord (self_mem_zmodSuperclassOf 𝒯 y₁) hy₁_ord
    have hg₀_stab : g₀ ∈ zmodSetStab (zmodSuperclassOf 𝒯 y₁) := by
      rw [← hstab_eq]
      have hg₀_in : g₀ ∈ layerStab 𝒯 (8 * r) (dvd_refl (8 * r)) := hg₀_H8
      rwa [layerStab_def, ZMod.unitsMap_self, Subgroup.map_id] at hg₀_in
    have himg := mem_zmodSetStab_iff.mp hg₀_stab
    rw [← himg]
    exact ⟨y₁, self_mem_zmodSuperclassOf 𝒯 y₁, rfl⟩
  let W := setSum ℂ B8 * setSum ℂ K4
  have hW_mem : W ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) :=
    (isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum).2.2 _
      (Submodule.subset_span ⟨B8, zmodSuperclassOf_mem 𝒯 x8, rfl⟩) _
      (Submodule.subset_span ⟨K4, zmodSuperclassOf_mem 𝒯 x4, rfl⟩)
  have hW_eq_coeff : W.coeff y₁ = W.coeff y₂ :=
    (mem_span_setSum_iff 𝒯.isPartition_superclasses).mp hW_mem _
      (zmodSuperclassOf_mem 𝒯 y₁) y₁ (self_mem_zmodSuperclassOf 𝒯 y₁) y₂ hy₂_same
  let _ : Fintype B8 := Fintype.ofFinite B8
  let _ : Fintype K4 := Fintype.ofFinite K4
  let _ : Fintype H8 := Fintype.ofFinite H8
  let _ : Fintype H4 := Fintype.ofFinite H4
  let _ : Fintype H_r := Fintype.ofFinite H_r
  let N₁ := ((B8.toFinset ×ˢ K4.toFinset).filter fun p ↦ p.1 * p.2 = y₁).card
  let N₂ := ((B8.toFinset ×ˢ K4.toFinset).filter fun p ↦ p.1 * p.2 = y₂).card
  have hN₁_eq_N₂ : N₁ = N₂ := by
    rw [coeff_setSum_mul_eq_card_filter, coeff_setSum_mul_eq_card_filter] at hW_eq_coeff
    exact Nat.cast_injective hW_eq_coeff
  have hsum_even : N₁ + N₂ = 2 * N₁ := by rw [← hN₁_eq_N₂]; ring
  -- Express `N₁ + N₂` via `(b, wr, vr) ∈ Bool × H_r × H_r`:
  have hdisj_f : Disjoint
      ((B8.toFinset ×ˢ K4.toFinset).filter fun p ↦ p.1 * p.2 = y₁)
      ((B8.toFinset ×ˢ K4.toFinset).filter fun p ↦ p.1 * p.2 = y₂) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact hy₁_ne_y₂ (h1.symm.trans h2)
  have hN_union : N₁ + N₂ =
      ((B8.toFinset ×ˢ K4.toFinset).filter fun p ↦ p.1 * p.2 = y₁ ∨ p.1 * p.2 = y₂).card := by
    rw [← Finset.card_union_of_disjoint hdisj_f, ← Finset.filter_or]
  let e_B8 : (Bool × H_r) ≃ B8 :=
    (Equiv.ofBijective φ8 hφ8_bij).trans <| Equiv.ofBijective
      (fun u : H8 ↦ ⟨x8 ^ (u.val : ZMod (8 * r)).val, by
        dsimp only [B8]; rw [hB8_orb]; exact ⟨u.val, u.property, rfl⟩⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext
        (pow_val_injOn_units (dvd_refl _) hx8_ord (congrArg Subtype.val h)),
       fun ⟨z, hz⟩ ↦ by
         dsimp only [B8] at hz; rw [hB8_orb] at hz
         obtain ⟨u, hu, rfl⟩ := hz; exact ⟨⟨u, hu⟩, rfl⟩⟩
  let e_K4 : H_r ≃ K4 :=
    (Equiv.ofBijective σ4 hσ4_bij).trans <| Equiv.ofBijective
      (fun v : H4 ↦ ⟨x4 ^ (v.val : ZMod (4 * r)).val, by
        dsimp only [K4]; rw [hK4_orb]; exact ⟨v.val, v.property, rfl⟩⟩)
      ⟨fun v₁ v₂ h ↦ Subtype.ext (pow_val_injOn_units hMN hx4_ord (congrArg Subtype.val h)),
       fun ⟨z, hz⟩ ↦ by
         dsimp only [K4] at hz; rw [hK4_orb] at hz
         obtain ⟨v, hv, rfl⟩ := hz; exact ⟨⟨v, hv⟩, rfl⟩⟩
  have hemul_x8 : ∀ u : (ZMod (8 * r))ˣ, e_mul (x8 ^ (u : ZMod (8 * r)).val) =
      (Multiplicative.ofAdd ((e8 u).1 : ZMod 8), Multiplicative.ofAdd ((e8 u).2 : ZMod r)) :=
    fun u ↦ by
      have hx8_u : x8 ^ (u : ZMod (8 * r)).val = Multiplicative.ofAdd (u : ZMod (8 * r)) := by
        dsimp only [x8]; rw [zmodLayerGen_self, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
      rw [hx8_u]
      dsimp only [e_mul, zmodCrtMulEquiv, e8]; rw [zmodCrtUnits_def]; rfl
  have hemul_x4 : ∀ v : (ZMod (4 * r))ˣ, e_mul (x4 ^ (v : ZMod (4 * r)).val) =
      (Multiplicative.ofAdd (((2 * ((e4 v).1 : ZMod 4).val : ℕ) : ZMod 8)),
       Multiplicative.ofAdd ((e4 v).2 : ZMod r)) := fun v ↦ by
    rw [map_pow, e_mul.apply_symm_apply, Prod.pow_def]
    apply Prod.ext
    · dsimp only
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_comm _ (2 : ZMod 8)]
      apply congrArg Multiplicative.ofAdd
      have hm : (v : ZMod (4 * r)).val % 4 = ((e4 v).1 : ZMod 4).val := by
        rw [zmodCrtUnits_fst]
        conv_rhs => rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
        rfl
      conv_lhs => rw [← Nat.mod_add_div (v : ZMod (4 * r)).val 4, hm]
      have h80 : (2 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
      calc (2 : ZMod 8) * (((((e4 v).1 : ZMod 4).val +
            4 * ((v : ZMod (4 * r)).val / 4) : ℕ) : ZMod 8))
          = (2 : ZMod 8) * (((e4 v).1 : ZMod 4).val : ZMod 8) +
              ((2 : ZMod 8) * (4 : ZMod 8)) * (((v : ZMod (4 * r)).val / 4 : ℕ) : ZMod 8) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
        _ = ((2 * ((e4 v).1 : ZMod 4).val : ℕ) : ZMod 8) := by
            rw [h80, zero_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    · dsimp only
      rw [← ofAdd_nsmul, nsmul_one]
      apply congrArg Multiplicative.ofAdd
      rw [zmodCrtUnits_snd, ZMod.unitsMap_val, ZMod.cast_eq_val]
  let S_r := (Finset.univ ×ˢ Finset.univ).filter
    fun p : H_r × H_r ↦ (p.1.val : ZMod r) + (p.2.val : ZMod r) = 2
  have hN_eq_Sr : N₁ + N₂ = S_r.card := by
    rw [hN_union, Finset.card_filter, Finset.card_filter]
    have hbij1 : ∑ p ∈ B8.toFinset ×ˢ K4.toFinset,
        (if p.1 * p.2 = y₁ ∨ p.1 * p.2 = y₂ then 1 else 0) =
        ∑ wr : H_r, ∑ vr : H_r, ∑ b : Bool,
          (if (e_B8 (b, wr)).val * (e_K4 vr).val = y₁ ∨
              (e_B8 (b, wr)).val * (e_K4 vr).val = y₂ then 1 else 0) := by
      let e_prod : ((H_r × H_r) × Bool) ≃ B8 × K4 :=
        { toFun := fun q ↦ (e_B8 (q.2, q.1.1), e_K4 q.1.2)
          invFun := fun xy ↦
            let bw := e_B8.symm xy.1
            ((bw.2, e_K4.symm xy.2), bw.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }
      have h1 : ∑ p ∈ B8.toFinset ×ˢ K4.toFinset,
          (if p.1 * p.2 = y₁ ∨ p.1 * p.2 = y₂ then 1 else 0) =
          ∑ q : (H_r × H_r) × Bool,
            (if (e_B8 (q.2, q.1.1)).val * (e_K4 q.1.2).val = y₁ ∨
                (e_B8 (q.2, q.1.1)).val * (e_K4 q.1.2).val = y₂ then 1 else 0) :=
        (Finset.sum_bij
          (fun (q : (H_r × H_r) × Bool) _ ↦ ((e_prod q).1.val, (e_prod q).2.val))
          (fun q _ ↦ Finset.mem_product.mpr
            ⟨Set.mem_toFinset.mpr (e_prod q).1.property, Set.mem_toFinset.mpr
                (e_prod q).2.property⟩)
          (fun _ _ _ _ h ↦ e_prod.injective
            (Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Subtype.ext (Prod.ext_iff.mp h).2)))
          (fun ⟨x, y⟩ hxy ↦ by
            obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
            refine ⟨e_prod.symm (⟨x, Set.mem_toFinset.mp hx⟩, ⟨y, Set.mem_toFinset.mp hy⟩),
              Finset.mem_univ _, ?_⟩
            simp [e_prod])
          (fun _ _ ↦ rfl)).symm
      exact h1.trans ((Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _))
    rw [hbij1, Finset.sum_product]
    refine Finset.sum_congr rfl fun wr _ ↦ Finset.sum_congr rfl fun vr _ ↦ ?_
    rw [Fintype.sum_bool]
    have hhit : ∀ b : Bool,
        ((e_B8 (b, wr)).val * (e_K4 vr).val = y₁ ∨ (e_B8 (b, wr)).val * (e_K4 vr).val = y₂) ↔
          ((if b then (g2 : ZMod 8) * ((e8 (σ8 wr).val).1 : ZMod 8)
              else ((e8 (σ8 wr).val).1 : ZMod 8)) +
            ((2 * ((e4 (σ4 vr).val).1 : ZMod 4).val : ℕ) : ZMod 8) = 3 ∨
           (if b then (g2 : ZMod 8) * ((e8 (σ8 wr).val).1 : ZMod 8)
              else ((e8 (σ8 wr).val).1 : ZMod 8)) +
            ((2 * ((e4 (σ4 vr).val).1 : ZMod 4).val : ℕ) : ZMod 8) = 3 * (g2 : ZMod 8)) ∧
          (wr.val : ZMod r) + (vr.val : ZMod r) = 2 := fun b ↦ by
      rw [← e_mul.injective.eq_iff, ← e_mul.injective.eq_iff, map_mul,
        show (e_B8 (b, wr)).val = x8 ^ ((φ8 (b, wr)).val : ZMod (8 * r)).val from rfl,
        show (e_K4 vr).val = x4 ^ ((σ4 vr).val : ZMod (4 * r)).val from rfl,
        hemul_x8, hemul_x4, e_mul.apply_symm_apply, hy₂_emul]
      have hsnd_b : ((e8 (φ8 (b, wr)).val).2 : ZMod r) = (wr.val : ZMod r) := by
        rw [zmodCrtUnits_snd]
        dsimp only [φ8]
        cases b
        · simp [hσ8 wr]
        · rw [ite_eq_left rfl, map_mul, ← zmodCrtUnits_snd hcop8 g₀, hg₀_snd, one_mul, hσ8 wr]
      have hsnd_v : ((e4 (σ4 vr).val).2 : ZMod r) = (vr.val : ZMod r) := by
        rw [zmodCrtUnits_snd, hσ4 vr]
      have hfst_b : ((e8 (φ8 (b, wr)).val).1 : ZMod 8) =
          if b then (g2 : ZMod 8) * ((e8 (σ8 wr).val).1 : ZMod 8)
          else ((e8 (σ8 wr).val).1 : ZMod 8) := by
        dsimp only [φ8]; cases b <;> simp [g2]
      simp only [Prod.mul_def, ← ofAdd_add, Prod.ext_iff, Multiplicative.ofAdd.injective.eq_iff,
        hsnd_b, hsnd_v, hfst_b]
      tauto
    simp only [hhit]
    by_cases hsum2 : (wr.val : ZMod r) + (vr.val : ZMod r) = 2
    · simp only [hsum2, and_true, Bool.false_eq_true, ite_false, ite_true]
      rcases zmod8_fiber_hit_xor g2 (e8 (σ8 wr).val).1 (e4 (σ4 vr).val).1 hg2_val with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)]
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2),
          ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h)]
    · simp [hsum2]
  -- 4. Show `S_r.card` is odd (`= 1 + 2 * S_lt.card`):
  let one_p : H_r × H_r := (1, 1)
  let S_lt := S_r.filter fun p : H_r × H_r ↦ (p.1.val : ZMod r).val < (p.2.val : ZMod r).val
  let S_gt := S_r.filter fun p : H_r × H_r ↦ (p.2.val : ZMod r).val < (p.1.val : ZMod r).val
  have hdiag_iff : ∀ p ∈ S_r, p.1 = p.2 ↔ p = one_p := fun ⟨a, b⟩ hp ↦ by
    refine ⟨fun hab ↦ ?_, fun h1 ↦ by rw [h1]⟩
    dsimp only at hab
    subst hab
    have hadd : (a.val : ZMod r) + (a.val : ZMod r) = 2 := (Finset.mem_filter.mp hp).2
    have hmul0 : ((ZMod.unitOfCoprime 2 hcop2 : (ZMod r)ˣ) : ZMod r) *
        ((a.val : ZMod r) - 1) = 0 := by
      change (2 : ZMod r) * ((a.val : ZMod r) - 1) = 0
      calc
        (2 : ZMod r) * ((a.val : ZMod r) - 1) = ((a.val : ZMod r) + (a.val : ZMod r)) - 2 := by ring
        _ = 0 := by rw [hadd, sub_self]
    have hsub0 : (a.val : ZMod r) - 1 = 0 := by
      have h := congrArg (fun x : ZMod r ↦
        (((ZMod.unitOfCoprime 2 hcop2)⁻¹ : (ZMod r)ˣ) : ZMod r) * x) hmul0
      rw [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h
      exact h
    have ha1 : a = 1 := Subtype.ext (Units.ext (sub_eq_zero.mp hsub0))
    subst ha1; rfl
  have hone_mem : one_p ∈ S_r := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by
      dsimp only [one_p]; rw [Subgroup.coe_one, Units.val_one]; ring⟩
  have hSr_split : S_r = insert one_p (S_lt ∪ S_gt) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union, S_lt, S_gt, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · by_cases heq : p.1 = p.2
      · exact Or.inl ((hdiag_iff p hp).mp heq)
      · have hval_ne : (p.1.val : ZMod r).val ≠ (p.2.val : ZMod r).val := fun hv ↦
          heq (Subtype.ext (Units.ext (ZMod.val_injective r hv)))
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact Or.inr (Or.inl ⟨hp, hlt⟩)
        · exact Or.inr (Or.inr ⟨hp, hgt⟩)
    · rcases hp with rfl | ⟨hp, -⟩ | ⟨hp, -⟩ <;> assumption
  have hone_not : one_p ∉ S_lt ∪ S_gt := by
    simp [S_lt, S_gt, one_p]
  have hdisj_lt_gt : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard_swap : S_lt.card = S_gt.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun ⟨a, b⟩ hp ↦ by
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩, hlt⟩
        rw [add_comm]; exact (Finset.mem_filter.mp hpS).2)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ Prod.swap_injective h)
      (fun ⟨a, b⟩ hp ↦ by
        obtain ⟨hpS, hgt⟩ := Finset.mem_filter.mp hp
        refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩, hgt⟩, rfl⟩
        rw [add_comm]; exact (Finset.mem_filter.mp hpS).2)
  have hSr_odd : S_r.card = 1 + 2 * S_lt.card := by
    rw [hSr_split, Finset.card_insert_of_notMem hone_not,
      Finset.card_union_of_disjoint hdisj_lt_gt, ← hcard_swap]
    ring
  rw [hN_eq_Sr, hSr_odd] at hsum_even
  omega

/-! ### 3. Non-Periodic Prime-Square Projection and Pure-Layer Classification -/

private theorem ker_q_deflate_step {N M p q c r' : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hc2 : 2 ≤ c) (hr'0 : 0 < r')
    (hqr' : ¬ q ∣ r')
    (hN_eq : q ^ c * (p ^ 2 * r') = N) (hM_eq : q ^ c * (p * r') = M)
    (hMN : M ∣ N) (hqN : q ∣ N) (hqM : q ∣ M) (hq2M : q ^ 2 ∣ M) (hp_Mq : p ∣ M / q)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod N))} (h𝒯 : IsPureLayer 𝒯)
    (hker_p : ∀ u ∈ layerStab 𝒯 N (dvd_refl N), ZMod.unitsMap hMN u = 1 → u = 1)
    (hHm_le : layerStab 𝒯 M hMN ≤ (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap hMN))
    (hker_q_Hm : (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2M))).ker ≤
      layerStab 𝒯 M hMN)
    (ih_Nq : ∀ [hNq_nz : NeZero (N / q)]
      (𝒯_q : SupercharacterTheory (Multiplicative (ZMod (N / q)))),
      IsPureLayer 𝒯_q → (hN_div_eq : p * (M / q) = N / q) →
      (∀ u ∈ layerStab 𝒯_q (N / q) (dvd_refl (N / q)),
        ZMod.unitsMap (hN_div_eq ▸ dvd_mul_left (M / q) p) u = 1 → u = 1) →
      (layerStab 𝒯_q (N / q) (dvd_refl (N / q))).map
        (ZMod.unitsMap (hN_div_eq ▸ dvd_mul_left (M / q) p)) =
        layerStab 𝒯_q (M / q) (hN_div_eq ▸ dvd_mul_left (M / q) p)) :
    (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap hMN) ≤ layerStab 𝒯 M hMN := by
  subst hN_eq; subst hM_eq
  let n := q ^ c * (p ^ 2 * r')
  let m := q ^ c * (p * r')
  have hq_not_p2r' : ¬ q ∣ p ^ 2 * r' := fun hd ↦ by
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
    · exact hqr' h2
  have hq_not_pr' : ¬ q ∣ p * r' := fun hd ↦
    hq_not_p2r' (dvd_trans hd ⟨p, by ring⟩)
  have _ : NeZero (p ^ 2 * r') := ⟨(mul_pos (pow_pos hp.pos 2) hr'0).ne'⟩
  have _ : NeZero (p * r') := ⟨(mul_pos hp.pos hr'0).ne'⟩
  have hcop_n : (q ^ c).Coprime (p ^ 2 * r') := (hq.coprime_iff_not_dvd.mpr hq_not_p2r').pow_left c
  have hcop_m : (q ^ c).Coprime (p * r') := (hq.coprime_iff_not_dvd.mpr hq_not_pr').pow_left c
  let H_n := layerStab 𝒯 n (dvd_refl n)
  let H_m := layerStab 𝒯 m hMN
  let J := H_n.map (ZMod.unitsMap hMN)
  -- 1. Lift `mkPrimeKerUnit` to `H_n` and raise to `p` to get `ker (n → n / q) ≤ H_n`:
  have hq2n : q ^ 2 ∣ n := dvd_mul_of_dvd_left (pow_dvd_pow q hc2) (p ^ 2 * r')
  have hdvd_rem : p * r' ∣ p ^ 2 * r' := ⟨p, by ring⟩
  have hker_q_Hn : (ZMod.unitsMap
      (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2n))).ker ≤ H_n := by
    let g_m := mkPrimeKerUnit hq hc2 hcop_m
    have hg_J : g_m ∈ J := hHm_le (hker_q_Hm (mkPrimeKerUnit_mem_ker hq hc2 hcop_m hq2M))
    obtain ⟨u, huH, hu_map⟩ := hg_J
    have hu_fst : (zmodCrtUnits hcop_n u).1 = primePowKerGen q c hq hc2 := by
      rw [zmodCrtUnits_fst, show ZMod.unitsMap (dvd_mul_right (q ^ c) (p ^ 2 * r')) u =
        ZMod.unitsMap (dvd_mul_right (q ^ c) (p * r')) (ZMod.unitsMap hMN u) by
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp],
        hu_map, ← zmodCrtUnits_fst hcop_m, zmodCrtUnits_mkPrimeKerUnit]
    have hu_snd_proj : ZMod.unitsMap hdvd_rem (zmodCrtUnits hcop_n u).2 = 1 := by
      rw [zmodCrtUnits_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp,
        show ZMod.unitsMap (dvd_trans hdvd_rem (dvd_mul_left (p ^ 2 * r') (q ^ c))) u =
          ZMod.unitsMap (dvd_mul_left (p * r') (q ^ c)) (ZMod.unitsMap hMN u) by
            rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp],
        hu_map, ← zmodCrtUnits_snd hcop_m, zmodCrtUnits_mkPrimeKerUnit]
    have hrem_div : (p ^ 2 * r') / (p * r') = p := by
      have h1 : p ^ 2 * r' = p * (p * r') := by ring
      rw [h1, Nat.mul_div_cancel _ (mul_pos hp.pos hr'0)]
    have hrad_rem : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p ^ 2 * r' → ℓ ∣ p * r' := fun ℓ hℓ hd ↦ by
      rcases hℓ.dvd_mul.mp hd with h1 | h2
      · exact dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow h1) r'
      · exact dvd_mul_of_dvd_right h2 p
    have hu_snd_p : (zmodCrtUnits hcop_n u).2 ^ p = 1 := by
      have hp_pow := pow_div_eq_one_of_unitsMap_eq_one (mul_pos hp.pos hr'0) hdvd_rem hrad_rem
        ((zmodCrtUnits hcop_n u).2) hu_snd_proj
      rwa [hrem_div] at hp_pow
    have hup_eq : u ^ p = mkPrimeKerUnit hq hc2 hcop_n ^ p := by
      apply (zmodCrtUnits hcop_n).injective
      rw [map_pow, map_pow, zmodCrtUnits_mkPrimeKerUnit, Prod.pow_def, Prod.pow_def,
        hu_fst, hu_snd_p, one_pow]
    have hup_ne1 : u ^ p ≠ 1 := by
      rw [hup_eq, ne_eq, mkPrimeKerUnit_pow_eq_one_iff]
      exact fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
    have hup_ker : ZMod.unitsMap
        (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2n)) (u ^ p) = 1 := by
      rw [hup_eq, map_pow, mkPrimeKerUnit_mem_ker hq hc2 hcop_n hq2n, one_pow]
    rcases unitsMap_ker_inf_eq_bot_or_le hq hq2n H_n with hinf | hle
    · exact False.elim (hup_ne1 (hinf (u ^ p) (H_n.pow_mem huH p) hup_ker))
    · exact hle
  -- 2. Deflate `𝒯` by `zmodSubgroup n q` to `C_{n / q}`:
  have hc_eq : c = (c - 1) + 1 := by omega
  have hn_div_q : n / q = q ^ (c - 1) * (p ^ 2 * r') := by
    dsimp only [n]; conv_lhs => rw [hc_eq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  have hm_div_q : m / q = q ^ (c - 1) * (p * r') := by
    dsimp only [m]; conv_lhs => rw [hc_eq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  have hp_mq_eq : p * (m / q) = n / q := by rw [hn_div_q, hm_div_q]; ring
  have _ : NeZero (n / q) :=
    ⟨by rw [hn_div_q]; exact mul_ne_zero (pow_pos hq.pos _).ne' (NeZero.ne _)⟩
  have hdiv_n_nq : n / (n / q) = q :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne (n / q)))
      ((Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hqN)).trans (Nat.div_mul_cancel hqN).symm)
  let 𝒯_q := (𝒯.deflate (zmodSubgroup n (n / (n / q))) (isPureLayer_iff.mp h𝒯 _)).map
    (zmodQuotientMulEquiv (Nat.div_dvd_of_dvd hqN))
  have h𝒯_q : IsPureLayer 𝒯_q := h𝒯.deflate_map (Nat.div_dvd_of_dvd hqN)
  have hstab_Tq_top : layerStab 𝒯_q (n / q) (dvd_refl (n / q)) =
      H_n.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hqN)) :=
    layerStab_deflate_map_eq (Nat.div_dvd_of_dvd hqN) (dvd_refl (n / q)) (dvd_refl n)
      (by rw [hdiv_n_nq, Nat.div_mul_cancel hqN]) h𝒯
  have hmq_nq : m / q ∣ n / q := hp_mq_eq ▸ dvd_mul_left (m / q) p
  have hstab_Tq_bot : layerStab 𝒯_q (m / q) hmq_nq =
      H_m.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hqM)) := by
    have h := layerStab_deflate_map_eq (Nat.div_dvd_of_dvd hqN) hmq_nq hMN
      (by rw [hdiv_n_nq, Nat.div_mul_cancel hqM]) h𝒯
    exact h
  have hker_Tq : ∀ u_bar ∈ layerStab 𝒯_q (n / q) (dvd_refl (n / q)),
      ZMod.unitsMap hmq_nq u_bar = 1 → u_bar = 1 := by
    rw [hstab_Tq_top]
    rintro _ ⟨u, huH, rfl⟩ hu_mq1
    have hu_m_div : ZMod.unitsMap (dvd_trans hmq_nq (Nat.div_dvd_of_dvd hqN)) u = 1 := by
      rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp] at hu_mq1
    let u_q := (zmodCrtUnits hcop_n u).1
    let k_q := (zmodCrtUnits hcop_n).symm (u_q, 1)
    have _ : NeZero (q ^ (c - 1)) := ⟨(pow_pos hq.pos (c - 1)).ne'⟩
    have hcop_nq : (q ^ (c - 1)).Coprime (p ^ 2 * r') :=
      hcop_n.coprime_dvd_left (pow_dvd_pow q (Nat.sub_le c 1))
    have hu_q_proj : ZMod.unitsMap (pow_dvd_pow q (Nat.sub_le c 1)) u_q = 1 := by
      have h1 : ZMod.unitsMap
          (Nat.mul_dvd_mul (pow_dvd_pow q (Nat.sub_le c 1)) hdvd_rem) u = 1 := by
        have hpos_m : 0 < q ^ (c - 1) * (p * r') :=
          mul_pos (pow_pos hq.pos _) (mul_pos hp.pos hr'0)
        have _ : NeZero (m / q) := ⟨by rw [hm_div_q]; exact hpos_m.ne'⟩
        have _ : NeZero (q ^ (c - 1) * (p * r')) := ⟨hpos_m.ne'⟩
        apply Units.ext
        rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
        have hv := congrArg Units.val hu_m_div
        rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
        have hm1 : (u : ZMod n).val ≡ 1 [MOD q ^ (c - 1) * (p * r')] := by
          rw [← hm_div_q]
          exact (ZMod.natCast_eq_natCast_iff _ 1 (m / q)).mp
            (by simpa only [Nat.cast_one] using hv)
        simpa only [Nat.cast_one] using
          (ZMod.natCast_eq_natCast_iff _ 1 (q ^ (c - 1) * (p * r'))).mpr hm1
      have h2 := ((unitsMap_mul_eq_one_iff (pow_dvd_pow q (Nat.sub_le c 1)) hdvd_rem
        (hcop_m.coprime_dvd_left (pow_dvd_pow q (Nat.sub_le c 1))) u).mp h1).1
      dsimp only [u_q]
      rwa [zmodCrtUnits_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    have hkq_ker : ZMod.unitsMap (Nat.div_dvd_of_dvd hqN) k_q = 1 := by
      have h1 : ZMod.unitsMap
          (Nat.mul_dvd_mul (pow_dvd_pow q (Nat.sub_le c 1)) (dvd_refl (p ^ 2 * r'))) k_q = 1 := by
        rw [unitsMap_mul_eq_one_iff (pow_dvd_pow q (Nat.sub_le c 1)) (dvd_refl _) hcop_nq]
        refine ⟨?_, ?_⟩
        · rw [show ZMod.unitsMap
              (dvd_trans (pow_dvd_pow q (Nat.sub_le c 1))
                (dvd_mul_right (q ^ c) (p ^ 2 * r'))) k_q =
            ZMod.unitsMap (pow_dvd_pow q (Nat.sub_le c 1)) ((zmodCrtUnits hcop_n k_q).1) by
              rw [zmodCrtUnits_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]]
          dsimp only [k_q]; rw [MulEquiv.apply_symm_apply]; exact hu_q_proj
        · rw [← zmodCrtUnits_snd hcop_n]; dsimp only [k_q]; rw [MulEquiv.apply_symm_apply]
      apply Units.ext
      rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
      have hv := congrArg Units.val h1
      rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
      have hm1 : (k_q : ZMod n).val ≡ 1 [MOD n / q] := by
        rw [hn_div_q]
        exact (ZMod.natCast_eq_natCast_iff _ 1 (q ^ (c - 1) * (p ^ 2 * r'))).mp
          (by simpa only [Nat.cast_one] using hv)
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 (n / q)).mpr hm1
    have hkq_Hn : k_q ∈ H_n := hker_q_Hn hkq_ker
    have hu'_m1 : ZMod.unitsMap hMN (u * k_q⁻¹) = 1 := by
      rw [unitsMap_mul_eq_one_iff (dvd_refl (q ^ c)) hdvd_rem hcop_m]
      refine ⟨?_, ?_⟩
      · rw [← zmodCrtUnits_fst hcop_n, map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
        dsimp only [k_q, u_q]; rw [MulEquiv.apply_symm_apply, mul_inv_cancel]
      · rw [map_mul, map_inv, show ZMod.unitsMap
            (dvd_trans hdvd_rem (dvd_mul_left (p ^ 2 * r') (q ^ c))) k_q =
          ZMod.unitsMap hdvd_rem ((zmodCrtUnits hcop_n k_q).2) by
            rw [zmodCrtUnits_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]]
        dsimp only [k_q]; rw [MulEquiv.apply_symm_apply, map_one, inv_one, mul_one]
        have h := congrArg (ZMod.unitsMap (hm_div_q ▸ dvd_mul_left (p * r') (q ^ (c - 1)))) hu_m_div
        rwa [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one] at h
    have hu_eq_kq : u = k_q :=
      eq_of_mul_inv_eq_one (hker_p _ (H_n.mul_mem huH (H_n.inv_mem hkq_Hn)) hu'_m1)
    rw [hu_eq_kq]; exact hkq_ker
  have hih_eq := ih_Nq 𝒯_q h𝒯_q hp_mq_eq hker_Tq
  rw [hstab_Tq_top, hstab_Tq_bot, Subgroup.map_map, ZMod.unitsMap_comp,
    show ZMod.unitsMap (dvd_trans (hp_mq_eq ▸ dvd_mul_left (m / q) p) (Nat.div_dvd_of_dvd hqN)) =
      (ZMod.unitsMap (Nat.div_dvd_of_dvd hqM)).comp (ZMod.unitsMap hMN) by
      rw [ZMod.unitsMap_comp],
    ← Subgroup.map_map] at hih_eq
  intro v hvJ
  have hmem : ZMod.unitsMap (Nat.div_dvd_of_dvd hqM) v ∈
      H_m.map (ZMod.unitsMap (Nat.div_dvd_of_dvd hqM)) := hih_eq ▸ ⟨v, hvJ, rfl⟩
  obtain ⟨w, hwHm, hw_eq⟩ := hmem
  have hvw_ker : ZMod.unitsMap (Nat.div_dvd_of_dvd hqM) (v * w⁻¹) = 1 := by
    rw [map_mul, map_inv, hw_eq, mul_inv_cancel]
  have hvw_Hm : v * w⁻¹ ∈ H_m := hker_q_Hm hvw_ker
  have hv_eq : v = (v * w⁻¹) * w := by simp
  exact hv_eq ▸ H_m.mul_mem hvw_Hm hwHm

private theorem exists_rad_free_drop_k1 {p r : ℕ} [NeZero (p ^ 2 * r)] [NeZero (p * r)]
    (hp : p.Prime) (hr0 : 0 < r) (hpr : ¬ p ∣ r)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ 2 * r)))} (h𝒯 : IsPureLayer 𝒯)
    (hker : ∀ u ∈ layerStab 𝒯 (p ^ 2 * r) (dvd_refl _),
      ZMod.unitsMap (⟨p, by ring⟩ : p * r ∣ p ^ 2 * r) u = 1 → u = 1)
    (hrad_Hm : ∀ q : ℕ, q.Prime → (hq2 : q ^ 2 ∣ p * r) →
      ∀ u ∈ layerStab 𝒯 (p * r) (⟨p, by ring⟩ : p * r ∣ p ^ 2 * r),
        ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
          u = 1) :
    ∃ (d : ℕ) (hdr : d ∣ r), 0 < d ∧ (r / d).Coprime d ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r / d → ℓ < p) ∧
      ∀ (q : ℕ), q.Prime → (hq2 : q ^ 2 ∣ p ^ 2 * d) →
        ∀ u ∈ layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr),
          ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
            u = 1 := by
  have _ : NeZero r := ⟨hr0.ne'⟩
  suffices hrec : ∀ d : ℕ, 0 < d → (hdr : d ∣ r) → (r / d).Coprime d →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r / d → ℓ < p) →
      ∃ (d' : ℕ) (hdr' : d' ∣ r), 0 < d' ∧ (r / d').Coprime d' ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r / d' → ℓ < p) ∧
        ∀ (q : ℕ), q.Prime → (hq2 : q ^ 2 ∣ p ^ 2 * d') →
          ∀ u ∈ layerStab 𝒯 (p ^ 2 * d') (Nat.mul_dvd_mul_left (p ^ 2) hdr'),
            ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
              u = 1 by
    exact hrec r hr0 (dvd_refl r) (by rw [Nat.div_self hr0]; exact Nat.coprime_one_left r)
      (fun ℓ hℓ hd ↦ absurd (Nat.dvd_one.mp (Nat.div_self hr0 ▸ hd)) hℓ.ne_one)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd0 hdr hcop_rd hlt_rd
    classical
    have _ : NeZero d := ⟨hd0.ne'⟩
    have _ : NeZero (r / d) := ⟨(Nat.div_pos (Nat.le_of_dvd hr0 hdr) hd0).ne'⟩
    have _ : NeZero (p ^ 2 * d) := ⟨(mul_pos (pow_pos hp.pos 2) hd0).ne'⟩
    have hpd_not : ¬ p ∣ d := fun hd ↦ hpr (dvd_trans hd hdr)
    -- First show `p`-kernel on `H_{p^2 * d}` is trivial:
    have hp_ker_d : ∀ (hp2 : p ^ 2 ∣ p ^ 2 * d),
        ∀ u_d ∈ layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr),
          ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2)) u_d = 1 →
            u_d = 1 := fun hp2 ↦ by
      rcases unitsMap_ker_inf_eq_bot_or_le hp hp2
        (layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr)) with hinf | hle
      · exact hinf
      · exfalso
        have hn_split : (r / d) * (p ^ 2 * d) = p ^ 2 * r := by
          have h1 : (r / d) * d = r := Nat.div_mul_cancel hdr
          calc (r / d) * (p ^ 2 * d) = p ^ 2 * ((r / d) * d) := by ring
            _ = p ^ 2 * r := by rw [h1]
        have hcop_n_d : (r / d).Coprime (p ^ 2 * d) := by
          refine coprime_of_disjoint_primes fun ℓ hℓ h1 h2 ↦ ?_
          rcases hℓ.dvd_mul.mp h2 with hℓp | hℓd
          · exact (hlt_rd ℓ hℓ h1).ne
              ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow hℓp))
          · exact hℓ.not_dvd_one (hcop_rd.gcd_eq_one ▸ Nat.dvd_gcd h1 hℓd)
        have hproj_n : (layerStab 𝒯 (p ^ 2 * r) (dvd_refl _)).map
            (ZMod.unitsMap (Nat.mul_dvd_mul_left (p ^ 2) hdr)) =
            layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr) :=
          unitsMap_layerStab_coprime_eq h𝒯 hn_split (dvd_refl _)
            (Nat.mul_dvd_mul_left (p ^ 2) hdr) (Nat.mul_dvd_mul_left (p ^ 2) hdr) hcop_n_d
        have hp2_n : p ^ 2 ∣ p ^ 2 * r := dvd_mul_right (p ^ 2) r
        have hker_le_n := ker_le_pullback_coprime_lt hp le_rfl hd0
          (Nat.div_pos (Nat.le_of_dvd hr0 hdr) hd0) hpd_not hcop_n_d hlt_rd rfl hn_split
          (Nat.mul_dvd_mul_left (p ^ 2) hdr) hp2_n (layerStab 𝒯 (p ^ 2 * r) (dvd_refl _))
          (layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr)) hproj_n
          (hle (mkPrimeKerUnit_mem_ker hp le_rfl
            ((hp.coprime_iff_not_dvd.mpr hpd_not).pow_left 2) hp2))
        let g_n := mkPrimeKerUnit hp le_rfl ((hp.coprime_iff_not_dvd.mpr hpr).pow_left 2)
        have hg_Hn : g_n ∈ layerStab 𝒯 (p ^ 2 * r) (dvd_refl _) :=
          hker_le_n (mkPrimeKerUnit_mem_ker hp le_rfl _ hp2_n)
        have hg_ne1 : g_n ≠ 1 := fun h1 ↦
          hp.not_dvd_one ((mkPrimeKerUnit_pow_eq_one_iff hp le_rfl
            ((hp.coprime_iff_not_dvd.mpr hpr).pow_left 2)).mp
            (by dsimp only [g_n] at h1; simp [h1]))
        have hg_m1 : ZMod.unitsMap (⟨p, by ring⟩ : p * r ∣ p ^ 2 * r) g_n = 1 := by
          have hk1 := mkPrimeKerUnit_mem_ker hp le_rfl
            ((hp.coprime_iff_not_dvd.mpr hpr).pow_left 2) hp2_n
          have hdiv_eq : p ^ 2 * r / p = p * r := by
            have h1 : p ^ 2 * r = p * (p * r) := by ring
            rw [h1, Nat.mul_div_cancel_left _ hp.pos]
          have _ : NeZero (p ^ 2 * r / p) := ⟨by rw [hdiv_eq]; exact NeZero.ne _⟩
          apply Units.ext
          rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
          have hv := congrArg Units.val hk1
          rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
          have hm1 : (g_n : ZMod (p ^ 2 * r)).val ≡ 1 [MOD p * r] := by
            have hm0 := (ZMod.natCast_eq_natCast_iff _ 1 (p ^ 2 * r / p)).mp
              (by simpa only [Nat.cast_one] using hv)
            rwa [hdiv_eq] at hm0
          simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 (p * r)).mpr hm1
        exact hg_ne1 (hker g_n hg_Hn hg_m1)
    by_cases hbad : ∃ q : ℕ, ∃ (hq : q.Prime) (hq2 : q ^ 2 ∣ p ^ 2 * d), q ≠ p ∧
        (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2))).ker ≤
          layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr)
    · obtain ⟨q, hq, hq2_pd, hqp, hq_le_pd⟩ := hbad
      have hq2_d : q ^ 2 ∣ d :=
        (((hq.coprime_iff_not_dvd.mpr fun hd ↦ hqp
          ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)).pow_left 2).pow_right 2).dvd_of_dvd_mul_left
          hq2_pd
      have hqd : q ∣ d := dvd_trans (dvd_pow_self q (by decide)) hq2_d
      -- Show `q < p` by projecting `p^2 d → d`, pulling back `d → p d → p r`, and testing `R_𝒜`:
      have hq_lt_p : q < p := by
        by_contra hnot_lt
        have hp_lt_q : p < q := lt_of_le_of_ne (not_lt.mp hnot_lt) hqp.symm
        obtain ⟨b, d₁, hb1, hd₁0, hqd₁, hd_fac⟩ := exists_prime_pow_mul_pure hd0 hq hqd
        have hb2 : 2 ≤ b := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
          (((hq.coprime_iff_not_dvd.mpr hqd₁).pow_left 2).dvd_of_dvd_mul_right (hd_fac ▸ hq2_d))
        have hproj_d : (layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr)).map
            (ZMod.unitsMap (dvd_mul_left d (p ^ 2))) =
            layerStab 𝒯 d (dvd_trans hdr (dvd_mul_left r (p ^ 2))) :=
          unitsMap_layerStab_coprime h𝒯 (Nat.mul_dvd_mul_left (p ^ 2) hdr)
            ((hp.coprime_iff_not_dvd.mpr hpd_not).pow_left 2)
        have hqd₁_not : ¬ q ∣ p ^ 2 * d₁ := fun hd ↦ by
          rcases hq.dvd_mul.mp hd with h1 | h2
          · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
          · exact hqd₁ h2
        have hg_in_d : mkPrimeKerUnit hq hb2 ((hq.coprime_iff_not_dvd.mpr hqd₁).pow_left b) ∈
            (hd_fac.symm ▸ layerStab 𝒯 d (dvd_trans hdr (dvd_mul_left r (p ^ 2))) :
              Subgroup (ZMod (q ^ b * d₁))ˣ) := by
          rw [← hproj_d]
          exact mkPrimeKerUnit_mem_map_of_ker_le hq hb2 (mul_pos (pow_pos hp.pos 2) hd₁0)
            hqd₁_not (dvd_mul_left d₁ (p ^ 2)) (by rw [hd_fac]; ring) hd_fac.symm
            (dvd_mul_left d (p ^ 2)) hq2_pd _ hq_le_pd
        have hm_split : ((r / d) * p) * d = p * r := by
          have h1 : (r / d) * d = r := Nat.div_mul_cancel hdr
          calc ((r / d) * p) * d = p * ((r / d) * d) := by ring
            _ = p * r := by rw [h1]
        have hcop_m_d : ((r / d) * p).Coprime (q ^ b * d₁) := by
          rw [← hd_fac]
          refine coprime_of_disjoint_primes fun ℓ hℓ h1 h2 ↦ ?_
          rcases hℓ.dvd_mul.mp h1 with hℓrd | hℓp
          · exact hℓ.not_dvd_one (hcop_rd.gcd_eq_one ▸ Nat.dvd_gcd hℓrd h2)
          · exact hpd_not (((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp) ▸ h2)
        have hlt_mp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (r / d) * p → ℓ < q := fun ℓ hℓ h1 ↦ by
          rcases hℓ.dvd_mul.mp h1 with hℓrd | hℓp
          · exact lt_trans (hlt_rd ℓ hℓ hℓrd) hp_lt_q
          · exact ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp) ▸ hp_lt_q
        have hproj_m_d : (layerStab 𝒯 (p * r) (⟨p, by ring⟩ : p * r ∣ p ^ 2 * r)).map
            (ZMod.unitsMap (dvd_trans (dvd_mul_left d p) (Nat.mul_dvd_mul_left p hdr))) =
            layerStab 𝒯 d (dvd_trans hdr (dvd_mul_left r (p ^ 2))) :=
          unitsMap_layerStab_coprime_eq h𝒯 hm_split ⟨p, by ring⟩
            (dvd_trans (dvd_mul_left d p) (Nat.mul_dvd_mul_left p hdr))
            (dvd_trans hdr (dvd_mul_left r (p ^ 2))) (hd_fac ▸ hcop_m_d)
        have hq2_m : q ^ 2 ∣ p * r := dvd_mul_of_dvd_right (dvd_trans hq2_d hdr) p
        have hker_m_le : (ZMod.unitsMap
            (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2_m))).ker ≤
            layerStab 𝒯 (p * r) (⟨p, by ring⟩ : p * r ∣ p ^ 2 * r) :=
          ker_le_pullback_coprime_lt hq hb2 hd₁0
            (mul_pos (Nat.div_pos (Nat.le_of_dvd hr0 hdr) hd0) hp.pos)
            hqd₁ (hd_fac ▸ hcop_m_d) hlt_mp hd_fac.symm hm_split
            (dvd_trans (dvd_mul_left d p) (Nat.mul_dvd_mul_left p hdr)) hq2_m _ _ hproj_m_d
            hg_in_d
        have hex_ne1 : ∃ k ∈ (ZMod.unitsMap
            (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2_m))).ker, k ≠ 1 := by
          by_contra hall1; push Not at hall1
          have hbot : (ZMod.unitsMap
              (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2_m))).ker = ⊥ := by
            ext u
            exact ⟨fun hu ↦ Subgroup.mem_bot.mpr (hall1 u hu), fun hu ↦ hu ▸ Subgroup.one_mem _⟩
          have hc := unitsMap_ker_card_eq_prime hq hq2_m
          rw [hbot, Subgroup.card_bot] at hc
          exact hq.ne_one hc.symm
        obtain ⟨k, hk_ker, hk_ne1⟩ := hex_ne1
        exact hk_ne1 (hrad_Hm q hq hq2_m k (hker_m_le hk_ker) hk_ker)
      obtain ⟨b, d₁, hb1, hd₁0, hqd₁, hd_fac⟩ := exists_prime_pow_mul_pure hd0 hq hqd
      have hd₁_lt : d₁ < d :=
        hd_fac ▸ lt_mul_of_one_lt_left hd₁0 (one_lt_pow₀ hq.one_lt (by omega))
      have hd₁_r : d₁ ∣ r := dvd_trans (hd_fac ▸ dvd_mul_left d₁ (q ^ b)) hdr
      have hrd₁_eq : r / d₁ = (r / d) * q ^ b := by
        have h1 : r = ((r / d) * q ^ b) * d₁ :=
          (Nat.div_mul_cancel hdr).symm.trans (by rw [hd_fac]; ring)
        conv_lhs => rw [h1]
        exact Nat.mul_div_cancel _ hd₁0
      have hcop_rd₁ : (r / d₁).Coprime d₁ := by
        rw [hrd₁_eq]
        exact (hcop_rd.coprime_dvd_right (hd_fac ▸ dvd_mul_left d₁ (q ^ b))).mul_left
          ((hq.coprime_iff_not_dvd.mpr hqd₁).pow_left b)
      have hlt_rd₁ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ r / d₁ → ℓ < p := fun ℓ hℓ hd_div ↦ by
        rw [hrd₁_eq] at hd_div
        rcases hℓ.dvd_mul.mp hd_div with h1 | h2
        · exact hlt_rd ℓ hℓ h1
        · exact ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp (hℓ.dvd_of_dvd_pow h2)) ▸ hq_lt_p
      exact ih d₁ hd₁_lt hd₁0 hd₁_r hcop_rd₁ hlt_rd₁
    · refine ⟨d, hdr, hd0, hcop_rd, hlt_rd, fun q hq hq2 ↦ ?_⟩
      by_cases hqp : q = p
      · subst hqp; exact hp_ker_d hq2
      · rcases unitsMap_ker_inf_eq_bot_or_le hq hq2
          (layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr)) with hinf | hle
        · exact hinf
        · exact False.elim (hbad ⟨q, hq, hq2, hqp, hle⟩)

private theorem ker_dual_inf_bot_of_rad_free_drop {p r d : ℕ}
    [NeZero (p ^ 2 * r)] [NeZero (p * r)] (hp : p.Prime) (hr0 : 0 < r) (hpr : ¬ p ∣ r)
    (hd0 : 0 < d) (hdr : d ∣ r)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod (p ^ 2 * r)))} (h𝒯 : IsPureLayer 𝒯)
    (hrad_d : ∀ (q : ℕ), q.Prime → (hq2 : q ^ 2 ∣ p ^ 2 * d) →
      ∀ u ∈ layerStab 𝒯 (p ^ 2 * d) (Nat.mul_dvd_mul_left (p ^ 2) hdr),
        ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
          u = 1) :
    ∀ u ∈ layerStab (dualTheory 𝒯) (p ^ 2 * r) (dvd_refl _),
      ZMod.unitsMap (⟨p, by ring⟩ : p * r ∣ p ^ 2 * r) u = 1 → u = 1 := by
  classical
  let n := p ^ 2 * r
  let n'' := p ^ 2 * d
  have _ : NeZero n'' := ⟨(mul_pos (pow_pos hp.pos 2) hd0).ne'⟩
  have hn''_n : n'' ∣ n := Nat.mul_dvd_mul_left (p ^ 2) hdr
  have hdiv_nn'' : n / n'' = r / d :=
    Nat.mul_div_mul_left r d (pow_pos hp.pos 2)
  have hq_pos : 0 < n / n'' := by rw [hdiv_nn'']; exact Nat.div_pos (Nat.le_of_dvd hr0 hdr) hd0
  have hp_not_nn'' : ¬ p ∣ n / n'' := by
    rw [hdiv_nn'']
    exact fun hd ↦ hpr (dvd_trans hd (Nat.div_dvd_of_dvd hdr))
  let x'' := zmodLayerGen n n''
  have hx''_ord : x'' ∈ zmodOrderLayer n n'' := zmodLayerGen_mem_orderLayer hn''_n
  let B'' := zmodSuperclassOf 𝒯 x''
  let H'' := layerStab 𝒯 n'' hn''_n
  let _ : Fintype B'' := Fintype.ofFinite B''
  let _ : Fintype H'' := Fintype.ofFinite H''
  have hB''_orb := h𝒯.superclass_eq_layerStab_orbit hn''_n (zmodSuperclassOf_mem 𝒯 x'')
    (self_mem_zmodSuperclassOf 𝒯 x'') hx''_ord
  let hζ_n := isPrimitiveRoot_zmodPrimRoot n
  let Φ := zmodFourierAlgEquiv hζ_n
  -- 1. Show `Φ (setSum ℂ B'') 1 ≠ 0` via Gauss-period non-vanishing on `H''`:
  have hΦ_one_ne : Φ (setSum ℂ B'') 1 ≠ 0 := by
    rw [zmodFourierAlgEquiv_setSum]
    have hbij : ∑ x ∈ B''.toFinset, zmodPrimRoot n ^ (1 * Multiplicative.toAdd x).val =
        ∑ u : H'', zmodPrimRoot n'' ^ (u.val : ZMod n'').val := by
      refine (Finset.sum_bij (fun (u : H'') _ ↦ x'' ^ (u.val : ZMod n'').val)
        (fun u _ ↦ Set.mem_toFinset.mpr
            (by dsimp only [B'']; rw [hB''_orb]; exact ⟨u.val, u.property, rfl⟩))
        (fun u₁ _ u₂ _ h ↦ Subtype.ext (pow_val_injOn_units hn''_n hx''_ord h))
        (fun x hx ↦ by
          have hxB := Set.mem_toFinset.mp hx
          dsimp only [B''] at hxB; rw [hB''_orb] at hxB
          obtain ⟨u, hu, rfl⟩ := hxB; exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
        fun u _ ↦ ?_).symm
      have hlt : (u.val : ZMod n'').val * (n / n'') < n := by
        conv_rhs => rw [← Nat.mul_div_cancel' hn''_n]
        exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hq_pos
      have htoAdd : 1 * Multiplicative.toAdd (x'' ^ (u.val : ZMod n'').val) =
          (((u.val : ZMod n'').val * (n / n'') : ℕ) : ZMod n) := by
        dsimp only [x'']
        rw [one_mul, zmodLayerGen_def, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul]
      rw [htoAdd, ZMod.val_natCast_of_lt hlt, mul_comm _ (n / n''), pow_mul,
        zmodPrimRoot_pow_div hn''_n]
    rw [hbij]
    exact cyclotomic_unitSubgroup_sum_ne_zero (isPrimitiveRoot_zmodPrimRoot n'') H'' hrad_d
  -- 2. Show `∑ k ∈ Finset.range p, Φ (setSum ℂ B'') (1 + k * (n / p)) = 0`:
  have hpn : p ∣ n := dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) r
  have hp2n : p ^ 2 ∣ n := dvd_mul_right (p ^ 2) r
  have hdiv_np : n / p = p * r := by
    dsimp only [n]; rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hsum_coset_zero :
      ∑ k ∈ Finset.range p, Φ (setSum ℂ B'')
        (1 + (k : ZMod n) * ((n / p : ℕ) : ZMod n)) = 0 := by
    dsimp only [Φ]
    simp_rw [zmodFourierAlgEquiv_setSum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxB := Set.mem_toFinset.mp hx
    dsimp only [B''] at hxB; rw [hB''_orb] at hxB
    obtain ⟨u, _, rfl⟩ := hxB
    set α : ZMod n := Multiplicative.toAdd (x'' ^ (u : ZMod n'').val)
    let β : ZMod n := ((n / p : ℕ) : ZMod n) * α
    set η : ℂ := zmodPrimRoot n ^ β.val
    have hmod : ∀ m₀ : ℕ, zmodPrimRoot n ^ (m₀ % n) = zmodPrimRoot n ^ m₀ := fun m₀ ↦ by
      conv_rhs => rw [← Nat.mod_add_div m₀ n, pow_add, pow_mul, hζ_n.pow_eq_one, one_pow, mul_one]
    have hterm : ∀ k : ℕ, zmodPrimRoot n ^
        ((1 + (k : ZMod n) * ((n / p : ℕ) : ZMod n)) * α).val =
        zmodPrimRoot n ^ α.val * η ^ k := fun k ↦ by
      have h1 : (1 + (k : ZMod n) * ((n / p : ℕ) : ZMod n)) * α = α + (k : ZMod n) * β := by
        dsimp only [β]; ring
      have h2 : (k : ZMod n) * β = ((k * β.val : ℕ) : ZMod n) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [h1, h2, ZMod.val_add, hmod, pow_add, ZMod.val_natCast, hmod, mul_comm k β.val,
        pow_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hη_p : η ^ p = 1 := by
      dsimp only [η]
      rw [← pow_mul, mul_comm _ p, ← hmod, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
      have hpβ : (p : ZMod n) * β = 0 := by
        dsimp only [β]
        rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hpn, ZMod.natCast_self, zero_mul]
      rw [hpβ, ZMod.val_zero, pow_zero]
    have hη_ne1 : η ≠ 1 := fun h1 ↦ by
      have hdvd_β := hζ_n.dvd_of_pow_eq_one _ h1
      have hβ0 : β = 0 :=
        ZMod.val_injective n (by simp [Nat.eq_zero_of_dvd_of_lt hdvd_β (ZMod.val_lt _)])
      have hα_eq : α = (((u : ZMod n'').val * (n / n'') : ℕ) : ZMod n) := by
        dsimp only [α, x'']
        rw [zmodLayerGen_def, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul]
      dsimp only [β] at hβ0
      rw [hα_eq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hβ0
      have hnp0 : 0 < n / p := by rw [hdiv_np]; exact mul_pos hp.pos hr0
      have hp_dvd_prod : p ∣ (u : ZMod n'').val * (n / n'') := by
        refine (Nat.mul_dvd_mul_iff_left hnp0).mp ?_
        rwa [Nat.div_mul_cancel hpn]
      rcases hp.dvd_mul.mp hp_dvd_prod with hpu | hpq
      · have hcop_u := ZMod.val_coe_unit_coprime u
        have hp_n'' : p ∣ n'' := dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) d
        exact hp.not_dvd_one (hcop_u.gcd_eq_one ▸ Nat.dvd_gcd hpu hp_n'')
      · exact hp_not_nn'' hpq
    have hgeom := geom_sum_mul η p
    rw [hη_p, sub_self] at hgeom
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hη_ne1), mul_zero]
  -- 3. Conclude `ker (n → m) ⊓ layerStab (dualTheory 𝒯) n _ = ⊥`:
  rcases unitsMap_ker_inf_eq_bot_or_le hp hp2n (layerStab (dualTheory 𝒯) n (dvd_refl n))
    with hinf | hker_le
  · intro u hu hu1
    refine hinf u hu ?_
    have _ : NeZero (n / p) := ⟨by rw [hdiv_np]; exact NeZero.ne _⟩
    apply Units.ext
    rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
    have hv := congrArg Units.val hu1
    rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
    have hm1 : (u : ZMod n).val ≡ 1 [MOD n / p] := by
      rw [hdiv_np]
      exact (ZMod.natCast_eq_natCast_iff _ 1 (p * r)).mp (by simpa only [Nat.cast_one] using hv)
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 (n / p)).mpr hm1
  · exfalso
    have hrad_dual := (zmodSubgroup_prime_le_radSubgroup_iff (dvd_refl n) hp hpn h𝒯.dual).mpr
      ⟨hp2n, hker_le⟩
    have hconst : ∀ k ∈ Finset.range p,
        Φ (setSum ℂ B'') (1 + (k : ZMod n) * ((n / p : ℕ) : ZMod n)) = Φ (setSum ℂ B'') 1 := by
      intro k _
      let hk : Multiplicative (ZMod n) :=
        Multiplicative.ofAdd ((k : ZMod n) * ((n / p : ℕ) : ZMod n))
      have hhk_sub : hk ∈ zmodSubgroup n p := by
        rw [mem_zmodSubgroup_iff, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul]
        calc (p : ZMod n) * ((k : ZMod n) * ((n / p : ℕ) : ZMod n))
            = (k : ZMod n) * (((p * (n / p) : ℕ) : ZMod n)) := by push_cast; ring
          _ = 0 := by rw [Nat.mul_div_cancel' hpn, ZMod.natCast_self, mul_zero]
      have hmem_B : Multiplicative.ofAdd
          (1 + (k : ZMod n) * ((n / p : ℕ) : ZMod n)) ∈
          zmodSuperclassOf (dualTheory 𝒯) (zmodLayerGen n n) := by
        have hmul : zmodLayerGen n n * hk =
            Multiplicative.ofAdd (1 + (k : ZMod n) * ((n / p : ℕ) : ZMod n)) := by
          dsimp only [hk]; rw [zmodLayerGen_self, ← ofAdd_add]
        rw [← hmul]
        exact mem_radSubgroup_iff.mp (hrad_dual hhk_sub) (zmodLayerGen n n)
          (self_mem_zmodSuperclassOf (dualTheory 𝒯) _)
      have h1_B : Multiplicative.ofAdd (1 : ZMod n) ∈
          zmodSuperclassOf (dualTheory 𝒯) (zmodLayerGen n n) := by
        rw [← zmodLayerGen_self n]; exact self_mem_zmodSuperclassOf (dualTheory 𝒯) _
      exact (same_dualTheory_superclass_iff 𝒯 _ 1).mp
        ⟨_, zmodSuperclassOf_mem (dualTheory 𝒯) _, hmem_B, h1_B⟩ B'' (zmodSuperclassOf_mem 𝒯 x'')
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      at hsum_coset_zero
    exact hΦ_one_ne
      ((mul_eq_zero.mp hsum_coset_zero).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero))

private theorem k1_rad_bot_step {N M p r : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hr0 : 0 < r) (hpr : ¬ p ∣ r)
    (hN_eq : p ^ 2 * r = N) (hM_eq : p * r = M) (hMN : M ∣ N)
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod N))} (h𝒯 : IsPureLayer 𝒯)
    (hker : ∀ u ∈ layerStab 𝒯 N (dvd_refl N), ZMod.unitsMap hMN u = 1 → u = 1)
    (hproj_M : ∀ (𝒮 : SupercharacterTheory (Multiplicative (ZMod M))), IsPureLayer 𝒮 →
      ∀ (p' m' : ℕ), p'.Prime → p' ∣ m' → (hdvd : p' * m' ∣ M) →
        (∀ u ∈ layerStab 𝒮 (p' * m') hdvd, ZMod.unitsMap (dvd_mul_left m' p') u = 1 → u = 1) →
        (layerStab 𝒮 (p' * m') hdvd).map (ZMod.unitsMap (dvd_mul_left m' p')) =
          layerStab 𝒮 m' (dvd_trans (dvd_mul_left m' p') hdvd))
    (hR𝒜_bot : radSubgroup (zmodSuperclassOf
      ((𝒯.restrict (zmodSubgroup N M) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodSubgroupMulEquiv hMN).symm) (zmodLayerGen M M)) = ⊥) :
    (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap hMN) ≤ layerStab 𝒯 M hMN := by
  subst hN_eq; subst hM_eq
  let n := p ^ 2 * r
  let m := p * r
  let 𝒜 := (𝒯.restrict (zmodSubgroup n m) (isPureLayer_iff.mp h𝒯 _)).map
    (zmodSubgroupMulEquiv hMN).symm
  have h𝒜 : IsPureLayer 𝒜 := h𝒯.restrict_map hMN
  have hstab_𝒜 : layerStab 𝒜 m (dvd_refl m) = layerStab 𝒯 m hMN :=
    layerStab_restrict_map hMN (dvd_refl m) h𝒯
  let H_m := layerStab 𝒯 m hMN
  let J := (layerStab 𝒯 n (dvd_refl n)).map (ZMod.unitsMap hMN)
  have hdiv_nm : n / m = p := by
    have h1 : n = p * m := by dsimp only [n, m]; ring
    rw [h1, Nat.mul_div_cancel _ (mul_pos hp.pos hr0)]
  let ℬ := (𝒯.deflate (zmodSubgroup n (n / m)) (isPureLayer_iff.mp h𝒯 _)).map
    (zmodQuotientMulEquiv hMN)
  have hℬ : IsPureLayer ℬ := h𝒯.deflate_map hMN
  have hstab_ℬ : layerStab ℬ m (dvd_refl m) = J :=
    layerStab_deflate_map_eq hMN (dvd_refl m) (dvd_refl n)
      (by rw [hdiv_nm]; dsimp only [n, m]; ring) h𝒯
  -- 1. `𝒜 = autOrbitTheory H_m` and `dualTheory 𝒜 = 𝒜`:
  have h𝒜_aut : 𝒜 = autOrbitTheory H_m := by
    dsimp only [H_m]
    rw [← hstab_𝒜]
    exact pureLayer_autOrbit_of_prime_mul h𝒜 (hproj_M 𝒜 h𝒜) hR𝒜_bot
  have h𝒜_dual : dualTheory 𝒜 = 𝒜 := by rw [h𝒜_aut, autOrbit_dualTheory_eq]
  -- 2. `(layerStab (dualTheory 𝒯) n _).map (n → m) = H_m`:
  have hdual_defl : ((dualTheory 𝒯).deflate (zmodSubgroup n (n / m))
      (isPureLayer_iff.mp h𝒯.dual _)).map (zmodQuotientMulEquiv hMN) = 𝒜 := by
    rw [deflate_dualTheory_eq hMN (isPureLayer_iff.mp h𝒯 _) (isPureLayer_iff.mp h𝒯.dual _),
      h𝒜_dual]
  have hdual_map_eq : (layerStab (dualTheory 𝒯) n (dvd_refl n)).map (ZMod.unitsMap hMN) = H_m := by
    have h1 := layerStab_deflate_map_eq hMN (dvd_refl m) (dvd_refl n)
      (by rw [hdiv_nm]; dsimp only [n, m]; ring) h𝒯.dual
    rw [hdual_defl, hstab_𝒜] at h1
    exact h1.symm
  -- 3. `ker (n → m) ⊓ layerStab (dualTheory 𝒯) n _ = ⊥`:
  have hrad_Hm : ∀ q : ℕ, q.Prime → (hq2 : q ^ 2 ∣ m) →
      ∀ u ∈ H_m,
        ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2)) u = 1 →
          u = 1 := by
    have hr := (radSubgroup_eq_bot_iff_ker_inf_bot h𝒜).mp hR𝒜_bot
    rwa [hstab_𝒜] at hr
  obtain ⟨d, hdr, hd0, _, _, hrad_d⟩ := exists_rad_free_drop_k1 hp hr0 hpr h𝒯 hker hrad_Hm
  have hker_dual := ker_dual_inf_bot_of_rad_free_drop hp hr0 hpr hd0 hdr h𝒯 hrad_d
  -- 4. Apply `layerStab_le_map_prime_mul` to `dualTheory 𝒯`:
  have hdual_le : layerStab (dualTheory 𝒯) m hMN ≤ H_m := by
    rw [← hdual_map_eq]
    exact layerStab_le_map_prime_mul (by dsimp only [n, m]; ring) h𝒯.dual hp
      (dvd_mul_right p r) hker_dual
  have hdual_B_eq : layerStab (dualTheory ℬ) m (dvd_refl m) = layerStab (dualTheory 𝒯) m hMN := by
    have hrest : (((dualTheory 𝒯).restrict (zmodSubgroup n m) (isPureLayer_iff.mp h𝒯.dual _)).map
        (zmodSubgroupMulEquiv hMN).symm) = dualTheory ℬ :=
      restrict_dualTheory_eq hMN (isPureLayer_iff.mp h𝒯 _) (isPureLayer_iff.mp h𝒯.dual _)
    rw [← hrest]
    exact layerStab_restrict_map hMN (dvd_refl m) h𝒯.dual
  have hBdual_le_Hm : layerStab (dualTheory ℬ) m (dvd_refl m) ≤ H_m := hdual_B_eq.trans_le hdual_le
  -- 5. Dichotomy on `radSubgroup (B_m(ℬ))`:
  by_cases hRℬ_bot : radSubgroup (zmodSuperclassOf ℬ (zmodLayerGen m m)) = ⊥
  · have hℬ_aut := pureLayer_autOrbit_of_prime_mul hℬ (hproj_M ℬ hℬ) hRℬ_bot
    have hℬ_dual : dualTheory ℬ = ℬ := by rw [hℬ_aut, autOrbit_dualTheory_eq]
    rwa [hℬ_dual, hstab_ℬ] at hBdual_le_Hm
  · exfalso
    obtain ⟨q, hq, hq2m, _, hdelta_q⟩ :=
      pureLayer_delta_pair_of_prime_mul hℬ (hproj_M ℬ hℬ) hRℬ_bot
    have hqm : q ∣ m := dvd_trans (dvd_pow_self q (by decide)) hq2m
    have hq_le_dual := (le_radSubgroup_dualTheory_of_delta_pair hq hq2m hℬ hdelta_q).2
    obtain ⟨hq2m', hker_q_Bdual⟩ :=
      (zmodSubgroup_prime_le_radSubgroup_iff (dvd_refl m) hq hqm hℬ.dual).mp hq_le_dual
    have hker_q_𝒜 : (ZMod.unitsMap
        (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self q (by decide)) hq2m'))).ker ≤
        layerStab 𝒜 m (dvd_refl m) := by
      rw [hstab_𝒜]; exact hker_q_Bdual.trans hBdual_le_Hm
    have hq_dvd_R𝒜 := (prime_dvd_card_radSubgroup_iff (dvd_refl m) hq h𝒜).mpr ⟨hq2m', hker_q_𝒜⟩
    rw [hR𝒜_bot, Subgroup.card_bot] at hq_dvd_R𝒜
    exact hq.ne_one (Nat.dvd_one.mp hq_dvd_R𝒜)

private theorem unitsMap_layerStab_prime_mul_aux (N : ℕ) :
    ∀ {p m : ℕ} [NeZero N]
      {𝒯 : SupercharacterTheory (Multiplicative (ZMod N))}, IsPureLayer 𝒯 →
      p.Prime → p ∣ m → ∀ (hN_eq : p * m = N),
      (∀ u ∈ layerStab 𝒯 N (dvd_refl N),
        ZMod.unitsMap (hN_eq ▸ dvd_mul_left m p) u = 1 → u = 1) →
      (layerStab 𝒯 N (dvd_refl N)).map (ZMod.unitsMap (hN_eq ▸ dvd_mul_left m p)) =
        layerStab 𝒯 m (hN_eq ▸ dvd_mul_left m p) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p m _ 𝒯 h𝒯 hp hpm hN_eq hker
    subst hN_eq
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero (NeZero.ne (p * m)))
    have _ : NeZero m := ⟨hm0.ne'⟩
    have hm_lt : m < p * m := lt_mul_of_one_lt_left hm0 hp.one_lt
    have hproj_eq : ∀ (M : ℕ) [NeZero M], M < p * m →
        ∀ (𝒮 : SupercharacterTheory (Multiplicative (ZMod M))), IsPureLayer 𝒮 →
        ∀ (p' m' pm' : ℕ), p'.Prime → p' ∣ m' → (hpm'_eq : p' * m' = pm') →
          (hdvd : pm' ∣ M) → (hm'_pm' : m' ∣ pm') →
          (∀ u ∈ layerStab 𝒮 pm' hdvd, ZMod.unitsMap hm'_pm' u = 1 → u = 1) →
          (layerStab 𝒮 pm' hdvd).map (ZMod.unitsMap hm'_pm') =
            layerStab 𝒮 m' (dvd_trans hm'_pm' hdvd) := by
      intro M _ hM_lt 𝒮 h𝒮 p' m' pm' hp' hpm' hpm'_eq hdvd hm'_pm' hker'
      subst hpm'_eq
      have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
      have hpm'0 : 0 < p' * m' := Nat.pos_of_ne_zero fun h0 ↦ hM0.ne' (zero_dvd_iff.mp (h0 ▸ hdvd))
      have _ : NeZero (p' * m') := ⟨hpm'0.ne'⟩
      have hpm'_lt : p' * m' < p * m := lt_of_le_of_lt (Nat.le_of_dvd hM0 hdvd) hM_lt
      let 𝒮' := (𝒮.restrict (zmodSubgroup M (p' * m')) (isPureLayer_iff.mp h𝒮 _)).map
        (zmodSubgroupMulEquiv hdvd).symm
      have h𝒮' : IsPureLayer 𝒮' := h𝒮.restrict_map hdvd
      have htop := layerStab_restrict_map hdvd (dvd_refl (p' * m')) h𝒮
      have hbot := layerStab_restrict_map hdvd hm'_pm' h𝒮
      rw [← htop, ← hbot]
      exact ih (p' * m') hpm'_lt h𝒮' hp' hpm' rfl (htop.symm ▸ hker')
    have hproj_lt : ∀ (M : ℕ) [NeZero M], M < p * m →
        ∀ (𝒮 : SupercharacterTheory (Multiplicative (ZMod M))), IsPureLayer 𝒮 →
        ∀ (p' m' : ℕ), p'.Prime → p' ∣ m' → (hdvd : p' * m' ∣ M) →
          (∀ u ∈ layerStab 𝒮 (p' * m') hdvd, ZMod.unitsMap (dvd_mul_left m' p') u = 1 → u = 1) →
          (layerStab 𝒮 (p' * m') hdvd).map (ZMod.unitsMap (dvd_mul_left m' p')) =
            layerStab 𝒮 m' (dvd_trans (dvd_mul_left m' p') hdvd) :=
      fun M _ hM_lt 𝒮 h𝒮 p' m' hp' hpm' hdvd hker' ↦
        hproj_eq M hM_lt 𝒮 h𝒮 p' m' (p' * m') hp' hpm' rfl hdvd (dvd_mul_left m' p') hker'
    have hHm_le := layerStab_le_map_prime_mul rfl h𝒯 hp hpm hker
    refine le_antisymm ?_ hHm_le
    obtain ⟨k, r, hk1, hr0, hpr, hm_fac⟩ := exists_prime_pow_mul_pure hm0 hp hpm
    by_cases hk2 : 2 ≤ k
    · by_cases hp2_k2 : p = 2 ∧ k = 2
      · obtain ⟨rfl, rfl⟩ := hp2_k2
        exact layerStab_eight_to_four_odd hr0 hpr (by rw [hm_fac]; ring) (by rw [hm_fac]; ring)
          (dvd_mul_left m 2) h𝒯 hker hHm_le
      · have hpk : 3 ≤ p ∨ 3 ≤ k := by
          by_cases hp2 : p = 2
          · exact Or.inr (by omega)
          · exact Or.inl (by have := hp.two_le; omega)
        have hdiv_pm_m : (p * m) / m = p := by
          rw [mul_comm p m]
          exact Nat.mul_div_cancel_left p hm0
        let ℬ := (𝒯.deflate (zmodSubgroup (p * m) ((p * m) / m)) (isPureLayer_iff.mp h𝒯 _)).map
          (zmodQuotientMulEquiv (dvd_mul_left m p))
        have hℬ : IsPureLayer ℬ := h𝒯.deflate_map (dvd_mul_left m p)
        have hℬ_top : layerStab ℬ m (dvd_refl m) =
            (layerStab 𝒯 (p * m) (dvd_refl (p * m))).map (ZMod.unitsMap (dvd_mul_left m p)) :=
          layerStab_deflate_map_eq (dvd_mul_left m p) (dvd_refl m) (dvd_refl (p * m))
            (by rw [hdiv_pm_m, mul_comm]) h𝒯
        have hmp_m : m / p ∣ m := Nat.div_dvd_of_dvd hpm
        have hℬ_bot : layerStab ℬ (m / p) hmp_m =
            (layerStab 𝒯 m (dvd_mul_left m p)).map (ZMod.unitsMap hmp_m) :=
          layerStab_deflate_map_eq (dvd_mul_left m p) hmp_m (dvd_mul_left m p)
            (by rw [hdiv_pm_m, Nat.div_mul_cancel hpm]) h𝒯
        have hp2m : p ^ 2 ∣ m := hm_fac ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hk2) r
        have hp2pm : p ^ 2 ∣ p * m := dvd_mul_of_dvd_right hp2m p
        have hker_pm' : ∀ u ∈ layerStab 𝒯 (p * m) (dvd_refl (p * m)),
            ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p (by decide)) hp2pm)) u = 1
              → u = 1 := by
          intro u hu hu1
          refine hker u hu ?_
          have hdiv_eq : (p * m) / p = m := Nat.mul_div_cancel_left m hp.pos
          have _ : NeZero ((p * m) / p) := ⟨by rw [hdiv_eq]; exact NeZero.ne m⟩
          apply Units.ext
          rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
          have hv := congrArg Units.val hu1
          rw [Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val] at hv
          have hm1 : (u : ZMod (p * m)).val ≡ 1 [MOD m] := by
            have hm0 := (ZMod.natCast_eq_natCast_iff _ 1 ((p * m) / p)).mp
              (by simpa only [Nat.cast_one] using hv)
            rwa [hdiv_eq] at hm0
          simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ 1 m).mpr hm1
        have hker_J : ∀ v ∈ layerStab ℬ m (dvd_refl m), ZMod.unitsMap hmp_m v = 1 → v = 1 := by
          rcases unitsMap_ker_inf_eq_bot_or_le hp hp2m (layerStab ℬ m (dvd_refl m)) with hinf | hle
          · exact hinf
          · exfalso
            rw [hℬ_top] at hle
            exact not_ker_le_map_of_rad_free hp hk2 (Nat.le_succ k) hpk hr0 (dvd_refl r) hpr
              (fun _ _ h ↦ h) (by rw [hm_fac, pow_succ', mul_assoc]) hm_fac.symm
              (dvd_mul_left m p) hp2pm hp2m (layerStab 𝒯 (p * m) (dvd_refl (p * m))) hker_pm' hle
        have hp_mp : p ∣ m / p := by
          obtain ⟨q₀, hq₀⟩ := hp2m
          have h1 : (m / p) * p = (p * q₀) * p :=
            (Nat.div_mul_cancel hpm).trans (by rw [hq₀]; ring)
          exact ⟨q₀, Nat.eq_of_mul_eq_mul_right hp.pos h1⟩
        have hm_pmp : p * (m / p) = m := Nat.mul_div_cancel' hpm
        have hmap_eq : (layerStab ℬ m (dvd_refl m)).map (ZMod.unitsMap hmp_m) =
            layerStab ℬ (m / p) hmp_m :=
          hproj_eq m hm_lt ℬ hℬ p (m / p) m hp hp_mp hm_pmp (dvd_refl m) hmp_m hker_J
        rw [hℬ_top, hℬ_bot] at hmap_eq
        intro v hvJ
        have hmem : ZMod.unitsMap hmp_m v ∈
            (layerStab 𝒯 m (dvd_mul_left m p)).map (ZMod.unitsMap hmp_m) := hmap_eq ▸ ⟨v, hvJ, rfl⟩
        obtain ⟨w, hwHm, hw_eq⟩ := hmem
        have hvw1 : v * w⁻¹ = 1 := hker_J _
          (hℬ_top ▸ Subgroup.mul_mem _ hvJ (Subgroup.inv_mem _ (hHm_le hwHm)))
          (by rw [map_mul, map_inv, hw_eq, mul_inv_cancel])
        exact eq_of_mul_inv_eq_one hvw1 ▸ hwHm
    · have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      rw [pow_one] at hm_fac
      let 𝒜 := (𝒯.restrict (zmodSubgroup (p * m) m) (isPureLayer_iff.mp h𝒯 _)).map
        (zmodSubgroupMulEquiv (dvd_mul_left m p)).symm
      have h𝒜 : IsPureLayer 𝒜 := h𝒯.restrict_map (dvd_mul_left m p)
      have hstab_𝒜 : layerStab 𝒜 m (dvd_refl m) = layerStab 𝒯 m (dvd_mul_left m p) :=
        layerStab_restrict_map (dvd_mul_left m p) (dvd_refl m) h𝒯
      by_cases hR𝒜_bot : radSubgroup (zmodSuperclassOf 𝒜 (zmodLayerGen m m)) = ⊥
      · exact k1_rad_bot_step hp hr0 hpr (by rw [hm_fac]; ring) hm_fac.symm (dvd_mul_left m p) h𝒯
          hker (hproj_lt m hm_lt) hR𝒜_bot
      · have hgt1 : 1 < Nat.card (radSubgroup (zmodSuperclassOf 𝒜 (zmodLayerGen m m))) := by
          have hpos : 0 < Nat.card (radSubgroup (zmodSuperclassOf 𝒜 (zmodLayerGen m m))) :=
            Nat.card_pos
          have hne1 : Nat.card (radSubgroup (zmodSuperclassOf 𝒜 (zmodLayerGen m m))) ≠ 1 :=
            fun h1 ↦ hR𝒜_bot (Subgroup.card_eq_one.mp h1)
          omega
        obtain ⟨q, hq, hq_card⟩ := Nat.exists_prime_and_dvd hgt1.ne'
        obtain ⟨hq2m, hker_q_Hm⟩ := (prime_dvd_card_radSubgroup_iff (dvd_refl m) hq h𝒜).mp hq_card
        rw [hstab_𝒜] at hker_q_Hm
        have hqp : q ≠ p := fun hEq ↦ by
          subst hEq
          have hp2_pr : q ^ 2 ∣ q * r := hm_fac ▸ hq2m
          obtain ⟨t, ht⟩ := hp2_pr
          exact hpr ⟨t, Nat.eq_of_mul_eq_mul_left hq.pos (ht.trans (by ring))⟩
        have hq2_r : q ^ 2 ∣ r :=
          (((hq.coprime_iff_not_dvd.mpr fun hd ↦ hqp
            ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)).pow_left 2)).dvd_of_dvd_mul_left
            (hm_fac ▸ hq2m)
        obtain ⟨c, r', _, hr'0, hqr', hr_fac⟩ :=
          exists_prime_pow_mul_pure hr0 hq (dvd_trans (dvd_pow_self q (by decide)) hq2_r)
        have hc2 : 2 ≤ c := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
          (((hq.coprime_iff_not_dvd.mpr hqr').pow_left 2).dvd_of_dvd_mul_right (hr_fac ▸ hq2_r))
        have hqm : q ∣ m := dvd_trans (dvd_pow_self q (by decide)) hq2m
        have hqn : q ∣ p * m := dvd_mul_of_dvd_right hqm p
        have hp_mq : p ∣ m / q := by
          have hp_prod : p ∣ (m / q) * q := (Nat.div_mul_cancel hqm).symm ▸ hpm
          exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hqp
            ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm).dvd_of_dvd_mul_right hp_prod
        exact ker_q_deflate_step hp hq hqp hc2 hr'0 hqr'
          (by rw [hm_fac, hr_fac]; ring) (by rw [hm_fac, hr_fac]; ring)
          (dvd_mul_left m p) hqn hqm hq2m hp_mq h𝒯 hker hHm_le hker_q_Hm
          (fun 𝒯_q h𝒯_q hN_div_eq hker_Tq ↦
            ih ((p * m) / q) (Nat.div_lt_self (mul_pos hp.pos hm0) hq.one_lt) h𝒯_q hp hp_mq
              hN_div_eq hker_Tq)

/-- **Non-periodic prime-square layer stabilizer projection**: whenever `p * m ∣ n` (`p` prime,
`p ∣ m`) and `ker ((ZMod (p * m))ˣ →* (ZMod m)ˣ) ⊓ layerStab 𝒯 (p * m) hdvd = ⊥`, projecting
`layerStab 𝒯 (p * m) hdvd` to `(ZMod m)ˣ` yields `layerStab 𝒯 m`. -/
theorem unitsMap_layerStab_prime_mul {n p m : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hp : p.Prime) (hpm : p ∣ m) (hdvd : p * m ∣ n)
    (hker : ∀ u ∈ layerStab 𝒯 (p * m) hdvd, ZMod.unitsMap (dvd_mul_left m p) u = 1 → u = 1) :
    (layerStab 𝒯 (p * m) hdvd).map (ZMod.unitsMap (dvd_mul_left m p)) =
      layerStab 𝒯 m (dvd_trans (dvd_mul_left m p) hdvd) := by
  have hpm0 : 0 < p * m := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hdvd))
  have _ : NeZero (p * m) := ⟨hpm0.ne'⟩
  let 𝒯' := (𝒯.restrict (zmodSubgroup n (p * m)) (isPureLayer_iff.mp h𝒯 _)).map
    (zmodSubgroupMulEquiv hdvd).symm
  have h𝒯' : IsPureLayer 𝒯' := h𝒯.restrict_map hdvd
  have htop := layerStab_restrict_map hdvd (dvd_refl (p * m)) h𝒯
  have hbot := layerStab_restrict_map hdvd (dvd_mul_left m p) h𝒯
  rw [← htop, ← hbot]
  exact unitsMap_layerStab_prime_mul_aux (p * m) h𝒯' hp hpm rfl (htop.symm ▸ hker)

/-- If `𝒯` is a pure-layer theory of `Multiplicative (ZMod n)` with `radSubgroup (B_n(𝒯)) = ⊥`,
then `𝒯 = autOrbitTheory (layerStab 𝒯 n (dvd_refl n))`. -/
theorem eq_autOrbitTheory_of_rad_eq_bot {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hrad : radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n n)) = ⊥) :
    𝒯 = autOrbitTheory (layerStab 𝒯 n (dvd_refl n)) :=
  pureLayer_autOrbit_of_prime_mul h𝒯 (fun _ _ hp hpm hdvd hker ↦
    unitsMap_layerStab_prime_mul h𝒯 hp hpm hdvd hker) hrad

/-- Every pure-layer theory of `Multiplicative (ZMod n)` with `radSubgroup (B_n(𝒯)) = ⊥` is an
automorphism-orbit theory. -/
theorem isAutomorphismOrbit_of_rad_eq_bot {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hrad : radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n n)) = ⊥) :
    𝒯.IsAutomorphismOrbit := by
  rw [eq_autOrbitTheory_of_rad_eq_bot h𝒯 hrad]
  exact isAutomorphismOrbit_autOrbitTheory _

/-- Every pure-layer theory of `Multiplicative (ZMod n)` with `radSubgroup (B_n(𝒯)) ≠ ⊥` is a
nontrivial `Δ`-product. -/
theorem isNontrivialDeltaProduct_of_rad_ne_bot {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯)
    (hrad_ne : radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n n)) ≠ ⊥) :
    𝒯.IsNontrivialDeltaProduct := by
  obtain ⟨p, hp, hp2, _, hdelta⟩ := pureLayer_delta_pair_of_prime_mul h𝒯
    (fun _ _ hp' hpm' hdvd hker ↦ unitsMap_layerStab_prime_mul h𝒯 hp' hpm' hdvd hker) hrad_ne
  exact (le_radSubgroup_dualTheory_of_delta_pair hp hp2 h𝒯 hdelta).1

/-- **Pure-layer classification**: every pure-layer supercharacter theory of
`Multiplicative (ZMod n)` is either an automorphism-orbit theory or a nontrivial `Δ`-product. -/
theorem pureLayer_classification {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} (h𝒯 : IsPureLayer 𝒯) :
    𝒯.IsAutomorphismOrbit ∨ 𝒯.IsNontrivialDeltaProduct := by
  by_cases hrad : radSubgroup (zmodSuperclassOf 𝒯 (zmodLayerGen n n)) = ⊥
  · exact Or.inl (isAutomorphismOrbit_of_rad_eq_bot h𝒯 hrad)
  · exact Or.inr (isNontrivialDeltaProduct_of_rad_ne_bot h𝒯 hrad)

end PaperLib.RepresentationTheory.Rep.Supercharacter


