module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Data.ZMod.Basic

/-!
# Asymmetric Lev–Smeliansky Sumset Inequality

This module formalizes the asymmetric Lev–Smeliansky lower bound for sumsets `X + Y` of finite
subsets of `ℤ` under balanced cardinalities `3 * max #X #Y ≤ 5 * min #X #Y`, together with its
unnormalized arithmetic-progression diameter corollary and explicit sharpness witnesses under
standard Lean axioms.

## Main results

* `PaperLib.Finset.four_mul_card_add_ge_asymmetric_lev_smeliansky`: for normalized nonempty sets
  `X, Y : Finset ℤ` with `0 ∈ X`, `0 ∈ Y`, nonnegative elements, `2 ≤ min #X #Y`,
  `3 * max #X #Y ≤ 5 * min #X #Y`, and `Int.gcd (X.gcd id) (Y.gcd id) = 1`, setting
  `M := (max (X.max' hX) (Y.max' hY)).toNat`, one has
  `min (4 * (M + min #X #Y)) (7 * min #X #Y + 3 * max #X #Y - 8) ≤ 4 * #(X + Y)`.
* `PaperLib.Finset.max_sub_min_le_of_asymmetric_card_add_le`: unnormalized diameter corollary
  showing that whenever `4 * #(X + Y) < 7 * min #X #Y + 3 * max #X #Y - 8`, setting
  `g := Int.gcd ((X.image (· - X.min' hX)).gcd id) ((Y.image (· - Y.min' hY)).gcd id)`,
  one has
  `max ((X.max' hX - X.min' hX).toNat / g) ((Y.max' hY - Y.min' hY).toNat / g) + min #X #Y ≤`
  `#(X + Y)`.

## References

* V. F. Lev and P. Y. Smeliansky, "On addition of two distinct sets of integers", *Acta Arith.*
  **70** (1995), no. 1, 85–91.
* M. Kneser, "Abschätzung der asymptotischen Dichte von Summenmengen", *Math. Z.* **58**
  (1953), 459–484.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise

namespace PaperLib.Finset

/-! ### Modular projection and lifting helpers -/

section Helpers

private lemma one_le_max_toNat {X Y : Finset ℤ}
    (hX0 : (0 : ℤ) ∈ X) (hY0 : (0 : ℤ) ∈ Y)
    (hXnn : ∀ x ∈ X, 0 ≤ x) (hYnn : ∀ y ∈ Y, 0 ≤ y)
    (hcard_min : 2 ≤ min #X #Y) :
    let hX : X.Nonempty := ⟨0, hX0⟩
    let hY : Y.Nonempty := ⟨0, hY0⟩
    let M := (max (X.max' hX) (Y.max' hY)).toNat
    1 ≤ M ∧ (M : ℤ) = max (X.max' hX) (Y.max' hY) := by
  have hX_gt1 : 1 < #X := by omega
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne hX_gt1 0
  have hx_pos : 1 ≤ x := by have := hXnn x hx; omega
  have hX_ge : 1 ≤ X.max' ⟨0, hX0⟩ := le_trans hx_pos (le_max' X x hx)
  have hmax_ge : 1 ≤ max (X.max' ⟨0, hX0⟩) (Y.max' ⟨0, hY0⟩) := le_trans hX_ge (le_max_left _ _)
  have hY_nn : 0 ≤ Y.max' ⟨0, hY0⟩ := hYnn _ (max'_mem Y ⟨0, hY0⟩)
  omega

private lemma injOn_intCast_zmod_Ico {M : ℕ} {A : Finset ℤ}
    (hsub : ∀ a ∈ A, 0 ≤ a ∧ a < (M : ℤ)) :
    Set.InjOn (Int.cast : ℤ → ZMod M) (A : Set ℤ) := by
  intro a ha b hb hab
  obtain ⟨ha0, haM⟩ := hsub a (mem_coe.mp ha)
  obtain ⟨hb0, hbM⟩ := hsub b (mem_coe.mp hb)
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨by omega⟩
  have ha_val : ((a : ZMod M)).val = a.toNat := by
    have hcast : (a : ZMod M) = ((a.toNat : ℕ) : ZMod M) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  have hb_val : ((b : ZMod M)).val = b.toNat := by
    have hcast : (b : ZMod M) = ((b.toNat : ℕ) : ZMod M) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hb0]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  have hval := congrArg ZMod.val hab
  rw [ha_val, hb_val] at hval
  omega

private lemma card_sub_one_le_card_image_zmod {M : ℕ} {A : Finset ℤ}
    (hsub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ (M : ℤ)) :
    #A - 1 ≤ #(A.image (Int.cast : ℤ → ZMod M)) := by
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod M) ((A.erase (M : ℤ)) : Set ℤ) :=
    injOn_intCast_zmod_Ico fun a ha ↦ by
      obtain ⟨hne, haA⟩ := mem_erase.mp ha
      obtain ⟨ha0, haM⟩ := hsub a haA
      exact ⟨ha0, lt_of_le_of_ne haM hne⟩
  calc #A - 1 ≤ #(A.erase (M : ℤ)) := pred_card_le_card_erase
    _ = #((A.erase (M : ℤ)).image (Int.cast : ℤ → ZMod M)) :=
      (card_image_of_injOn hinj).symm
    _ ≤ #(A.image (Int.cast : ℤ → ZMod M)) :=
      card_le_card (image_subset_image (erase_subset _ _))

private lemma card_add_ge_card_image_add_card {X Y : Finset ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hX0 : (0 : ℤ) ∈ X) (hY0 : (0 : ℤ) ∈ Y)
    (hYnn : ∀ y ∈ Y, 0 ≤ y) (hYle : ∀ y ∈ Y, y ≤ (M : ℤ))
    (hMX : (M : ℤ) ∈ X) :
    #(X.image (Int.cast : ℤ → ZMod M) + Y.image (Int.cast : ℤ → ZMod M)) + #Y ≤ #(X + Y) := by
  set π : ℤ →+ ZMod M := Int.castAddHom (ZMod M)
  set S : Finset ℤ := X + Y
  set Sbar : Finset (ZMod M) := X.image π + Y.image π
  have hSbar_eq : Sbar = S.image π := (image_add π).symm
  have h0S : (0 : ℤ) ∈ S := by
    simpa only [zero_add] using add_mem_add hX0 hY0
  have h0Sbar : (0 : ZMod M) ∈ Sbar := hSbar_eq ▸ mem_image.mpr ⟨0, h0S, map_zero π⟩
  set Y₀ : Finset ℤ := (Y.erase 0).erase (M : ℤ)
  set Z : Finset (ZMod M) := Y₀.image π
  have hY₀_sub : ∀ y ∈ Y₀, 0 < y ∧ y < (M : ℤ) := fun y hy ↦ by
    obtain ⟨hyM, hy'⟩ := mem_erase.mp hy
    obtain ⟨hy0, hyY⟩ := mem_erase.mp hy'
    have hy_nn := hYnn y hyY
    have hy_le := hYle y hyY
    exact ⟨lt_of_le_of_ne hy_nn hy0.symm, lt_of_le_of_ne hy_le hyM⟩
  have hZ_inj : Set.InjOn (π : ℤ → ZMod M) (Y₀ : Set ℤ) :=
    injOn_intCast_zmod_Ico fun y hy ↦ ⟨(hY₀_sub y hy).1.le, (hY₀_sub y hy).2⟩
  have hZ_card : #Z = #Y₀ := card_image_of_injOn hZ_inj
  have h0_not_Z : (0 : ZMod M) ∉ Z := by
    intro h0Z
    obtain ⟨y, hy, hy0⟩ := mem_image.mp h0Z
    have hsub := hY₀_sub y hy
    have h0_mem : (0 : ℤ) ∈ insert 0 Y₀ := mem_insert_self 0 Y₀
    have hinj : Set.InjOn (Int.cast : ℤ → ZMod M) ((insert 0 Y₀ : Finset ℤ) : Set ℤ) :=
      injOn_intCast_zmod_Ico fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hzY₀
        · exact ⟨le_rfl, by exact_mod_cast hM⟩
        · exact ⟨(hY₀_sub z hzY₀).1.le, (hY₀_sub z hzY₀).2⟩
    have hy_eq : y = 0 :=
      hinj (mem_coe.mpr (mem_insert_of_mem hy)) (mem_coe.mpr h0_mem)
        (hy0.trans (map_zero π).symm)
    omega
  have hZ_sub_Sbar : Z ⊆ Sbar.erase 0 := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hyY : y ∈ Y := mem_of_mem_erase (mem_of_mem_erase hy)
    have hyS : y ∈ S := by
      simpa only [zero_add] using add_mem_add hX0 hyY
    refine mem_erase.mpr ⟨fun h0 ↦ h0_not_Z (h0 ▸ mem_image_of_mem π hy),
      hSbar_eq ▸ mem_image_of_mem π hyS⟩
  have hf_pos : ∀ z ∈ Sbar, 1 ≤ #(S.filter fun s ↦ π s = z) := fun z hz ↦ by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (hSbar_eq ▸ hz)
    exact card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, rfl⟩⟩
  have hf_Z : ∀ z ∈ Z, 2 ≤ #(S.filter fun s ↦ π s = z) := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hyY : y ∈ Y := mem_of_mem_erase (mem_of_mem_erase hy)
    have hyS : y ∈ S := by
      simpa only [zero_add] using add_mem_add hX0 hyY
    have hyMS : (M : ℤ) + y ∈ S := add_mem_add hMX hyY
    have hpi_M : π ((M : ℤ) + y) = π y := by
      change ((M + y : ℤ) : ZMod M) = (y : ZMod M)
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
    have hne : y ≠ (M : ℤ) + y := by omega
    have hsub : {y, (M : ℤ) + y} ⊆ S.filter fun s ↦ π s = π y := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs'
      · exact mem_filter.mpr ⟨hyS, rfl⟩
      · rw [mem_singleton.mp hs']
        exact mem_filter.mpr ⟨hyMS, hpi_M⟩
    simpa [card_pair hne] using card_le_card hsub
  have hf_0 : (if (M : ℤ) ∈ Y then 3 else 2) ≤ #(S.filter fun s ↦ π s = 0) := by
    have hMS : (M : ℤ) ∈ S := by
      simpa only [add_zero] using add_mem_add hMX hY0
    have hpiM : π (M : ℤ) = 0 := by
      change ((M : ℤ) : ZMod M) = 0
      rw [Int.cast_natCast, ZMod.natCast_self]
    by_cases hMY : (M : ℤ) ∈ Y
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hMY h)]
      have h2MS : (2 * M : ℤ) ∈ S := by
        simpa only [two_mul] using add_mem_add hMX hMY
      have hpi2M : π (2 * M : ℤ) = 0 := by
        change ((2 * M : ℤ) : ZMod M) = 0
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
      have hsub : ({0, (M : ℤ), (2 * M : ℤ)} : Finset ℤ) ⊆ S.filter fun s ↦ π s = 0 := by
        intro s hs
        rcases mem_insert.mp hs with rfl | hs'
        · exact mem_filter.mpr ⟨h0S, map_zero π⟩
        · rcases mem_insert.mp hs' with rfl | hs''
          · exact mem_filter.mpr ⟨hMS, hpiM⟩
          · rw [mem_singleton.mp hs'']
            exact mem_filter.mpr ⟨h2MS, hpi2M⟩
      have hcard3 : #({0, (M : ℤ), (2 * M : ℤ)} : Finset ℤ) = 3 := by
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
          card_pair (by omega)]
      exact hcard3 ▸ card_le_card hsub
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hMY)]
      have hsub : ({0, (M : ℤ)} : Finset ℤ) ⊆ S.filter fun s ↦ π s = 0 := by
        intro s hs
        rcases mem_insert.mp hs with rfl | hs'
        · exact mem_filter.mpr ⟨h0S, map_zero π⟩
        · rw [mem_singleton.mp hs']
          exact mem_filter.mpr ⟨hMS, hpiM⟩
      have hcard2 : #({0, (M : ℤ)} : Finset ℤ) = 2 := card_pair (by omega)
      exact hcard2 ▸ card_le_card hsub
  have hY_decomp : #Y = (if (M : ℤ) ∈ Y then 2 else 1) + #Y₀ := by
    have h1 : #(Y.erase 0) = #Y - 1 := card_erase_of_mem hY0
    have h0_pos : 1 ≤ #Y := card_pos.mpr ⟨0, hY0⟩
    by_cases hMY : (M : ℤ) ∈ Y
    · have hM_erase : (M : ℤ) ∈ Y.erase 0 := mem_erase.mpr ⟨by omega, hMY⟩
      have h2 : #Y₀ = #(Y.erase 0) - 1 := card_erase_of_mem hM_erase
      have hY_ge2 : 2 ≤ #Y := by
        have hsub : ({0, (M : ℤ)} : Finset ℤ) ⊆ Y :=
          insert_subset_iff.mpr ⟨hY0, singleton_subset_iff.mpr hMY⟩
        simpa [card_pair (by omega : (0 : ℤ) ≠ M)] using card_le_card hsub
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hMY h)]
      omega
    · have hM_not : (M : ℤ) ∉ Y.erase 0 := fun h ↦ hMY (mem_of_mem_erase h)
      have h2 : Y₀ = Y.erase 0 := erase_eq_of_notMem hM_not
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hMY), h2]
      omega
  have hS_sum : #S = ∑ z ∈ Sbar, #(S.filter fun s ↦ π s = z) :=
    card_eq_sum_card_fiberwise (f := π) (t := Sbar) (fun s hs ↦ hSbar_eq ▸ mem_image_of_mem π hs)
  have hsum_split : ∑ z ∈ Sbar, #(S.filter fun s ↦ π s = z) =
      #(S.filter fun s ↦ π s = 0) +
        (∑ z ∈ Z, #(S.filter fun s ↦ π s = z) +
          ∑ z ∈ Sbar.erase 0 \ Z, #(S.filter fun s ↦ π s = z)) := by
    rw [← add_sum_erase Sbar (fun z ↦ #(S.filter fun s ↦ π s = z)) h0Sbar,
      ← sum_sdiff hZ_sub_Sbar, add_comm (∑ z ∈ Sbar.erase 0 \ Z, _)]
  have hsum_Z : 2 * #Z ≤ ∑ z ∈ Z, #(S.filter fun s ↦ π s = z) := by
    calc 2 * #Z = ∑ _z ∈ Z, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ Z, #(S.filter fun s ↦ π s = z) := sum_le_sum hf_Z
  have hsum_rest : #(Sbar.erase 0 \ Z) ≤
      ∑ z ∈ Sbar.erase 0 \ Z, #(S.filter fun s ↦ π s = z) := by
    calc #(Sbar.erase 0 \ Z) = ∑ _z ∈ Sbar.erase 0 \ Z, 1 := by
          rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ Sbar.erase 0 \ Z, #(S.filter fun s ↦ π s = z) :=
          sum_le_sum fun z hz ↦ hf_pos z (mem_of_mem_erase (mem_sdiff.mp hz).1)
  have hSbar_decomp : #Z + #(Sbar.erase 0 \ Z) = #Sbar - 1 := by
    have h1 := card_sdiff_add_card_eq_card hZ_sub_Sbar
    have h2 := card_erase_of_mem h0Sbar
    omega
  have hSbar_pos : 1 ≤ #Sbar := card_pos.mpr ⟨0, h0Sbar⟩
  change #Sbar + #Y ≤ #S
  rw [hS_sum, hsum_split]
  by_cases hMY : (M : ℤ) ∈ Y
  · simp only [hMY, ↓reduceIte] at hf_0 hY_decomp
    omega
  · simp only [hMY, ↓reduceIte] at hf_0 hY_decomp
    omega

private lemma dvd_of_image_quotient_card_one {M d t : ℕ} (hdt : d * t = M) (hd : 1 ≤ d)
    (Hsub : AddSubgroup (ZMod M)) [DecidableEq (ZMod M ⧸ Hsub)] (hHsub_card : Nat.card Hsub = d)
    {A : Finset ℤ} (hA0 : (0 : ℤ) ∈ A)
    (hk : #((A.image (Int.cast : ℤ → ZMod M)).image (QuotientAddGroup.mk' Hsub)) = 1) :
    ∀ a ∈ A, (t : ℤ) ∣ a := by
  set π : ℤ →+ ZMod M := Int.castAddHom (ZMod M)
  set πQ := QuotientAddGroup.mk' Hsub
  have h0_mem : (0 : ZMod M ⧸ Hsub) ∈ (A.image π).image πQ :=
    mem_image.mpr ⟨0, mem_image.mpr ⟨0, hA0, map_zero π⟩, map_zero πQ⟩
  intro a ha
  have ha_mem : πQ (π a) ∈ (A.image π).image πQ :=
    mem_image_of_mem πQ (mem_image_of_mem π ha)
  have hq0 : πQ (π a) = 0 := card_le_one.mp (le_of_eq hk) _ ha_mem _ h0_mem
  have haH : π a ∈ Hsub := (QuotientAddGroup.eq_zero_iff (π a)).mp hq0
  have hnsmul : d • (π a) = 0 := by
    have hsub : d • (⟨π a, haH⟩ : Hsub) = 0 := hHsub_card ▸ card_nsmul_eq_zero'
    exact congrArg Subtype.val hsub
  have hcast : (((d : ℤ) * a : ℤ) : ZMod M) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]
    exact hnsmul
  have hMdvd : (M : ℤ) ∣ (d : ℤ) * a := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) * a) M).mp hcast
  have hM_eq : (M : ℤ) = (d : ℤ) * (t : ℤ) := by exact_mod_cast hdt.symm
  rw [hM_eq] at hMdvd
  exact (Int.mul_dvd_mul_iff_left (by omega : (d : ℤ) ≠ 0)).mp hMdvd

private lemma lev_smeliansky_case_arith {a b S Sbar d kX kY : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hbal : 3 * max a b ≤ 5 * min a b)
    (hd2 : 2 ≤ d) (hk_sum : 3 ≤ kX + kY) (hkX1 : 1 ≤ kX) (hkY1 : 1 ≤ kY)
    (ha_le : a ≤ kX * d + 1) (hb_le : b ≤ kY * d + 1)
    (hkneser : kX * d + kY * d ≤ Sbar + d) (hSb : Sbar + b ≤ S) :
    7 * min a b + 3 * max a b - 8 ≤ 4 * S := by
  by_cases hkX : kX = 1
  · subst hkX
    have hkY2 : 2 ≤ kY := by omega
    have h2d_le : 2 * d ≤ kY * d := Nat.mul_le_mul_right d hkY2
    have hSbar_ge : 2 * d ≤ Sbar := by
      rw [one_mul] at hkneser
      omega
    omega
  · by_cases hkY : kY = 1
    · subst hkY
      have hkX2 : 2 ≤ kX := by omega
      have h2d_le : 2 * d ≤ kX * d := Nat.mul_le_mul_right d hkX2
      have hSbar_ge : 2 * d ≤ Sbar := by
        rw [one_mul] at hkneser
        omega
      omega
    · have hkX2 : 2 ≤ kX := by omega
      have hkY2 : 2 ≤ kY := by omega
      have h4d_le : 4 * d ≤ kX * d + kY * d := by
        have h1 : 2 * d ≤ kX * d := Nat.mul_le_mul_right d hkX2
        have h2 : 2 * d ≤ kY * d := Nat.mul_le_mul_right d hkY2
        omega
      by_cases hab : a < b
      · have ha_le_kY : a ≤ kY * d := by omega
        omega
      · omega

private lemma four_mul_card_add_ge_of_max_left {X Y : Finset ℤ}
    (hX0 : (0 : ℤ) ∈ X) (hY0 : (0 : ℤ) ∈ Y)
    (hXnn : ∀ x ∈ X, 0 ≤ x) (hYnn : ∀ y ∈ Y, 0 ≤ y)
    (hcard_min : 2 ≤ min #X #Y)
    (hbal : 3 * max #X #Y ≤ 5 * min #X #Y)
    (hgcd : Int.gcd (X.gcd id) (Y.gcd id) = 1)
    (hmax : Y.max' ⟨0, hY0⟩ ≤ X.max' ⟨0, hX0⟩) :
    let hX : X.Nonempty := ⟨0, hX0⟩
    let hY : Y.Nonempty := ⟨0, hY0⟩
    min (4 * ((max (X.max' hX) (Y.max' hY)).toNat + min #X #Y))
        (7 * min #X #Y + 3 * max #X #Y - 8) ≤ 4 * #(X + Y) := by
  have hM_props := one_le_max_toNat hX0 hY0 hXnn hYnn hcard_min
  set M := (max (X.max' ⟨0, hX0⟩) (Y.max' ⟨0, hY0⟩)).toNat
  have hM1 : 1 ≤ M := hM_props.1
  have hM_eq : (M : ℤ) = max (X.max' ⟨0, hX0⟩) (Y.max' ⟨0, hY0⟩) := hM_props.2
  have hMX : (M : ℤ) ∈ X := by
    have : (M : ℤ) = X.max' ⟨0, hX0⟩ := by rw [hM_eq, max_eq_left hmax]
    exact this ▸ max'_mem X ⟨0, hX0⟩
  have hXle : ∀ x ∈ X, x ≤ (M : ℤ) := fun x hx ↦
    le_trans (le_max' X x hx) (hM_eq ▸ le_max_left _ _)
  have hYle : ∀ y ∈ Y, y ≤ (M : ℤ) := fun y hy ↦
    le_trans (le_max' Y y hy) (hM_eq ▸ le_max_right _ _)
  have : NeZero M := ⟨by omega⟩
  set π : ℤ →+ ZMod M := Int.castAddHom (ZMod M)
  set Xbar : Finset (ZMod M) := X.image π
  set Ybar : Finset (ZMod M) := Y.image π
  set S : Finset ℤ := X + Y
  set Sbar : Finset (ZMod M) := Xbar + Ybar
  have hXbar_ne : Xbar.Nonempty := ⟨0, mem_image.mpr ⟨0, hX0, map_zero π⟩⟩
  have hYbar_ne : Ybar.Nonempty := ⟨0, mem_image.mpr ⟨0, hY0, map_zero π⟩⟩
  have hSbar_ne : Sbar.Nonempty := hXbar_ne.add hYbar_ne
  have hS_lift : #Sbar + #Y ≤ #S :=
    card_add_ge_card_image_add_card hM1 hX0 hY0 hYnn hYle hMX
  have hXbar_lb : #X - 1 ≤ #Xbar :=
    card_sub_one_le_card_image_zmod fun x hx ↦ ⟨hXnn x hx, hXle x hx⟩
  have hYbar_lb : #Y - 1 ≤ #Ybar :=
    card_sub_one_le_card_image_zmod fun y hy ↦ ⟨hYnn y hy, hYle y hy⟩
  set H := Sbar.addStabilizer
  set Hsub := AddAction.stabilizer (ZMod M) Sbar
  set d := #H
  have hd_pos : 1 ≤ d := card_addStabilizer_pos hSbar_ne
  have hHsub_card : Nat.card Hsub = d := (card_addStabilizer_eq_natCard hSbar_ne).symm
  have hd_dvd_M : d ∣ M := by
    have hdvd := AddSubgroup.card_addSubgroup_dvd_card Hsub
    rwa [hHsub_card, Nat.card_zmod] at hdvd
  set t := M / d
  have hdt : d * t = M := Nat.mul_div_cancel' hd_dvd_M
  have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hM1 hd_dvd_M) hd_pos
  by_cases ht1 : t = 1
  · have hdM : d = M := by rw [ht1, mul_one] at hdt; exact hdt
    have ⟨s₀, hs₀⟩ := hSbar_ne
    have hH_le_Sbar : d ≤ #Sbar := by
      calc d = #(s₀ +ᵥ H) := (card_vadd_finset s₀ H).symm
        _ ≤ #Sbar := card_le_card fun z hz ↦ by
          obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hz
          have hmem : s₀ + g ∈ Sbar + H := add_mem_add hs₀ hg
          rw [add_addStabilizer_eq_self hSbar_ne] at hmem
          simpa only [vadd_eq_add] using hmem
    have h1 : 4 * (M + min #X #Y) ≤ 4 * #S := by omega
    exact le_trans (min_le_left _ _) h1
  have ht2 : 2 ≤ t := by omega
  by_cases hd1 : d = 1
  · have hweak := card_add_card_le_card_add_add_card_stabilizer hXbar_ne hYbar_ne
    change #Xbar + #Ybar ≤ #Sbar + d at hweak
    have h2 : 7 * min #X #Y + 3 * max #X #Y - 8 ≤ 4 * #S := by omega
    exact le_trans (min_le_right _ _) h2
  have hd2 : 2 ≤ d := by omega
  classical
  set πQ := QuotientAddGroup.mk' Hsub
  set kX := #(Xbar.image πQ)
  set kY := #(Ybar.image πQ)
  have hkX1 : 1 ≤ kX := (hXbar_ne.image πQ).card_pos
  have hkY1 : 1 ≤ kY := (hYbar_ne.image πQ).card_pos
  have hmem_iff : ∀ g : ZMod M, g ∈ H ↔ g ∈ Hsub :=
    fun _ ↦ mem_addStabilizer_iff_mem_stabilizer hSbar_ne
  have hXH_card : #(Xbar + H) = kX * d :=
    card_add_addSubgroup_eq_card_image_add_card Hsub hmem_iff Xbar
  have hYH_card : #(Ybar + H) = kY * d :=
    card_add_addSubgroup_eq_card_image_add_card Hsub hmem_iff Ybar
  have hXbar_le : #Xbar ≤ kX * d := by
    rw [← hXH_card]
    exact card_le_card fun x hx ↦
      mem_add.mpr ⟨x, hx, 0, zero_mem_addStabilizer hSbar_ne, add_zero x⟩
  have hYbar_le : #Ybar ≤ kY * d := by
    rw [← hYH_card]
    exact card_le_card fun y hy ↦
      mem_add.mpr ⟨y, hy, 0, zero_mem_addStabilizer hSbar_ne, add_zero y⟩
  have hkneser : kX * d + kY * d ≤ #Sbar + d := by
    have h := card_add_stabilizer_add_le hXbar_ne hYbar_ne
    rwa [hXH_card, hYH_card] at h
  have hk_sum : 3 ≤ kX + kY := by
    by_contra hk_lt
    have hkX_eq : kX = 1 := by omega
    have hkY_eq : kY = 1 := by omega
    have htdvdX : ∀ x ∈ X, (t : ℤ) ∣ x :=
      dvd_of_image_quotient_card_one hdt hd_pos Hsub hHsub_card hX0 hkX_eq
    have htdvdY : ∀ y ∈ Y, (t : ℤ) ∣ y :=
      dvd_of_image_quotient_card_one hdt hd_pos Hsub hHsub_card hY0 hkY_eq
    have htgcdX : (t : ℤ) ∣ X.gcd id := dvd_gcd htdvdX
    have htgcdY : (t : ℤ) ∣ Y.gcd id := dvd_gcd htdvdY
    have htgcd : (t : ℤ) ∣ (Int.gcd (X.gcd id) (Y.gcd id) : ℤ) := by
      rw [Int.coe_gcd]
      exact GCDMonoid.dvd_gcd htgcdX htgcdY
    rw [hgcd, Nat.cast_one] at htgcd
    have ht_dvd1 : t ∣ 1 := Int.ofNat_dvd.mp htgcd
    have := Nat.le_of_dvd Nat.one_pos ht_dvd1
    omega
  have ha2 : 2 ≤ #X := by omega
  have hb2 : 2 ≤ #Y := by omega
  exact le_trans (min_le_right _ _)
    (lev_smeliansky_case_arith ha2 hb2 hbal hd2 hk_sum hkX1 hkY1
      (by omega) (by omega) hkneser hS_lift)

end Helpers

/-! ### Main theorems -/

/-- **Asymmetric Lev–Smeliansky Sumset Inequality**: for normalized finite sets `X, Y : Finset ℤ`
with `0 ∈ X`, `0 ∈ Y`, nonnegative elements, `2 ≤ min #X #Y`, balanced cardinalities
`3 * max #X #Y ≤ 5 * min #X #Y`, and `Int.gcd (X.gcd id) (Y.gcd id) = 1`, letting
`M := (max (X.max' hX) (Y.max' hY)).toNat`, one has
`min (4 * (M + min #X #Y)) (7 * min #X #Y + 3 * max #X #Y - 8) ≤ 4 * #(X + Y)`. -/
theorem four_mul_card_add_ge_asymmetric_lev_smeliansky {X Y : Finset ℤ}
    (hX0 : (0 : ℤ) ∈ X) (hY0 : (0 : ℤ) ∈ Y)
    (hXnn : ∀ x ∈ X, 0 ≤ x) (hYnn : ∀ y ∈ Y, 0 ≤ y)
    (hcard_min : 2 ≤ min #X #Y)
    (hbal : 3 * max #X #Y ≤ 5 * min #X #Y)
    (hgcd : Int.gcd (X.gcd id) (Y.gcd id) = 1) :
    let hX : X.Nonempty := ⟨0, hX0⟩
    let hY : Y.Nonempty := ⟨0, hY0⟩
    min (4 * ((max (X.max' hX) (Y.max' hY)).toNat + min #X #Y))
        (7 * min #X #Y + 3 * max #X #Y - 8) ≤ 4 * #(X + Y) := by
  rcases le_total (Y.max' ⟨0, hY0⟩) (X.max' ⟨0, hX0⟩) with hmax | hmax
  · exact four_mul_card_add_ge_of_max_left hX0 hY0 hXnn hYnn hcard_min hbal hgcd hmax
  · have hswap := four_mul_card_add_ge_of_max_left hY0 hX0 hYnn hXnn
      (by rw [min_comm]; exact hcard_min)
      (by rw [max_comm, min_comm]; exact hbal)
      (by rw [Int.gcd_comm]; exact hgcd) hmax
    simpa only [max_comm, min_comm, add_comm X Y] using hswap

/-- **Unnormalized Diameter Corollary of the Asymmetric Lev–Smeliansky Theorem**: for nonempty
finite sets `X, Y : Finset ℤ` satisfying `2 ≤ min #X #Y`, `3 * max #X #Y ≤ 5 * min #X #Y`, and
`4 * #(X + Y) < 7 * min #X #Y + 3 * max #X #Y - 8`, setting
`g := Int.gcd ((X.image (· - X.min' hX)).gcd id) ((Y.image (· - Y.min' hY)).gcd id)`,
both scaled diameters are bounded by `#(X + Y) - min #X #Y`:
`max ((X.max' hX - X.min' hX).toNat / g) ((Y.max' hY - Y.min' hY).toNat / g) + min #X #Y ≤`
`#(X + Y)`. -/
theorem max_sub_min_le_of_asymmetric_card_add_le {X Y : Finset ℤ}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcard_min : 2 ≤ min #X #Y)
    (hbal : 3 * max #X #Y ≤ 5 * min #X #Y)
    (hsmall : 4 * #(X + Y) < 7 * min #X #Y + 3 * max #X #Y - 8) :
    let g : ℕ :=
      Int.gcd ((X.image (· - X.min' hX)).gcd id) ((Y.image (· - Y.min' hY)).gcd id)
    max ((X.max' hX - X.min' hX).toNat / g) ((Y.max' hY - Y.min' hY).toNat / g) +
      min #X #Y ≤ #(X + Y) := by
  set a₀ : ℤ := X.min' hX
  set b₀ : ℤ := Y.min' hY
  set X₀ : Finset ℤ := X.image (· - a₀)
  set Y₀ : Finset ℤ := Y.image (· - b₀)
  set g : ℕ := Int.gcd (X₀.gcd id) (Y₀.gcd id)
  have hX₀0 : (0 : ℤ) ∈ X₀ := mem_image.mpr ⟨a₀, min'_mem X hX, sub_self a₀⟩
  have hY₀0 : (0 : ℤ) ∈ Y₀ := mem_image.mpr ⟨b₀, min'_mem Y hY, sub_self b₀⟩
  have hX₀_nn : ∀ u ∈ X₀, 0 ≤ u := fun u hu ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have := min'_le X x hx
    omega
  have hY₀_nn : ∀ v ∈ Y₀, 0 ≤ v := fun v hv ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have := min'_le Y y hy
    omega
  have hX₀_card : #X₀ = #X := card_image_of_injective X (sub_left_injective)
  have hY₀_card : #Y₀ = #Y := card_image_of_injective Y (sub_left_injective)
  have hg_pos : 0 < g := by
    have hX₀_gt1 : 1 < #X₀ := by omega
    obtain ⟨u, hu, hu0⟩ := exists_mem_ne hX₀_gt1 0
    have hgcd_ne : X₀.gcd id ≠ 0 := gcd_ne_zero_iff.mpr ⟨u, hu, hu0⟩
    by_contra hg0
    have hg_eq0 : g = 0 := by omega
    have h1 : (X₀.gcd id).natAbs = 0 := by
      have : Nat.gcd (X₀.gcd id).natAbs (Y₀.gcd id).natAbs = 0 := by
        simpa [g, Int.gcd_eq_natAbs] using hg_eq0
      exact (Nat.gcd_eq_zero_iff.mp this).1
    exact hgcd_ne (Int.natAbs_eq_zero.mp h1)
  have hg_dvd_X₀ : ∀ u ∈ X₀, (g : ℤ) ∣ u := fun u hu ↦ by
    have h1 : (g : ℤ) ∣ X₀.gcd id := by
      rw [Int.coe_gcd]
      exact GCDMonoid.gcd_dvd_left _ _
    exact dvd_trans h1 (gcd_dvd hu)
  have hg_dvd_Y₀ : ∀ v ∈ Y₀, (g : ℤ) ∣ v := fun v hv ↦ by
    have h1 : (g : ℤ) ∣ Y₀.gcd id := by
      rw [Int.coe_gcd]
      exact GCDMonoid.gcd_dvd_right _ _
    exact dvd_trans h1 (gcd_dvd hv)
  set X₁ : Finset ℤ := X₀.image (· / (g : ℤ))
  set Y₁ : Finset ℤ := Y₀.image (· / (g : ℤ))
  have hX₁0 : (0 : ℤ) ∈ X₁ := mem_image.mpr ⟨0, hX₀0, Int.zero_ediv _⟩
  have hY₁0 : (0 : ℤ) ∈ Y₁ := mem_image.mpr ⟨0, hY₀0, Int.zero_ediv _⟩
  have hX₁_nn : ∀ x ∈ X₁, 0 ≤ x := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact Int.ediv_nonneg (hX₀_nn u hu) (by omega)
  have hY₁_nn : ∀ y ∈ Y₁, 0 ≤ y := fun y hy ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact Int.ediv_nonneg (hY₀_nn v hv) (by omega)
  have hX₁_inj : Set.InjOn (· / (g : ℤ)) (X₀ : Set ℤ) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    dsimp only at heq
    have hd₁ := hg_dvd_X₀ u₁ (mem_coe.mp hu₁)
    have hd₂ := hg_dvd_X₀ u₂ (mem_coe.mp hu₂)
    calc u₁ = u₁ / (g : ℤ) * (g : ℤ) := (Int.ediv_mul_cancel hd₁).symm
      _ = u₂ / (g : ℤ) * (g : ℤ) := by rw [heq]
      _ = u₂ := Int.ediv_mul_cancel hd₂
  have hY₁_inj : Set.InjOn (· / (g : ℤ)) (Y₀ : Set ℤ) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    dsimp only at heq
    have hd₁ := hg_dvd_Y₀ v₁ (mem_coe.mp hv₁)
    have hd₂ := hg_dvd_Y₀ v₂ (mem_coe.mp hv₂)
    calc v₁ = v₁ / (g : ℤ) * (g : ℤ) := (Int.ediv_mul_cancel hd₁).symm
      _ = v₂ / (g : ℤ) * (g : ℤ) := by rw [heq]
      _ = v₂ := Int.ediv_mul_cancel hd₂
  have hX₁_card : #X₁ = #X := (card_image_of_injOn hX₁_inj).trans hX₀_card
  have hY₁_card : #Y₁ = #Y := (card_image_of_injOn hY₁_inj).trans hY₀_card
  have hgcd₁ : Int.gcd (X₁.gcd id) (Y₁.gcd id) = 1 := by
    set G₁ : ℕ := Int.gcd (X₁.gcd id) (Y₁.gcd id)
    have hG_X₀ : ∀ u ∈ X₀, (g : ℤ) * (G₁ : ℤ) ∣ u := fun u hu ↦ by
      have hG_dvd : (G₁ : ℤ) ∣ u / (g : ℤ) := by
        have h1 : (G₁ : ℤ) ∣ X₁.gcd id := by
          rw [Int.coe_gcd]
          exact GCDMonoid.gcd_dvd_left _ _
        exact dvd_trans h1 (gcd_dvd (mem_image_of_mem _ hu))
      have hmul := Int.mul_dvd_mul_left (g : ℤ) hG_dvd
      rwa [Int.mul_ediv_cancel' (hg_dvd_X₀ u hu)] at hmul
    have hG_Y₀ : ∀ v ∈ Y₀, (g : ℤ) * (G₁ : ℤ) ∣ v := fun v hv ↦ by
      have hG_dvd : (G₁ : ℤ) ∣ v / (g : ℤ) := by
        have h1 : (G₁ : ℤ) ∣ Y₁.gcd id := by
          rw [Int.coe_gcd]
          exact GCDMonoid.gcd_dvd_right _ _
        exact dvd_trans h1 (gcd_dvd (mem_image_of_mem _ hv))
      have hmul := Int.mul_dvd_mul_left (g : ℤ) hG_dvd
      rwa [Int.mul_ediv_cancel' (hg_dvd_Y₀ v hv)] at hmul
    have hG_dvd_g : (g : ℤ) * (G₁ : ℤ) ∣ (g : ℤ) := by
      rw [Int.coe_gcd]
      exact GCDMonoid.dvd_gcd (dvd_gcd hG_X₀) (dvd_gcd hG_Y₀)
    have hG_dvd_nat : g * G₁ ∣ g := Int.ofNat_dvd.mp (by simpa [Nat.cast_mul] using hG_dvd_g)
    have hG_dvd1 : G₁ ∣ 1 :=
      (Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa only [mul_one] using hG_dvd_nat)
    exact Nat.dvd_one.mp hG_dvd1
  have hsum_le : #(X₁ + Y₁) ≤ #(X + Y) := by
    set ψ : ℤ → ℤ := fun z ↦ (g : ℤ) * z + (a₀ + b₀)
    have hψ_inj : Function.Injective ψ := fun z₁ z₂ h ↦ by
      dsimp only [ψ] at h
      have h1 : (g : ℤ) * z₁ = (g : ℤ) * z₂ := by omega
      exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) h1
    have himg_sub : (X₁ + Y₁).image ψ ⊆ X + Y := fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_add.mp hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx₁
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy₁
      have hu_eq : (g : ℤ) * (u / (g : ℤ)) = u := Int.mul_ediv_cancel' (hg_dvd_X₀ u hu)
      have hv_eq : (g : ℤ) * (v / (g : ℤ)) = v := Int.mul_ediv_cancel' (hg_dvd_Y₀ v hv)
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      have hval : ψ ((x - a₀) / (g : ℤ) + (y - b₀) / (g : ℤ)) = x + y := by
        simp only [ψ]
        rw [mul_add, hu_eq, hv_eq]
        omega
      rw [hval]
      exact add_mem_add hx hy
    calc #(X₁ + Y₁) = #((X₁ + Y₁).image ψ) := (card_image_of_injective _ hψ_inj).symm
      _ ≤ #(X + Y) := card_le_card himg_sub
  have hmax_X₁ : X₁.max' ⟨0, hX₁0⟩ = (X.max' hX - a₀) / (g : ℤ) := by
    refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ ?_)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact Int.ediv_le_ediv (by omega : 0 < (g : ℤ)) (by have := le_max' X x hx; omega)
    · exact mem_image_of_mem _ (mem_image_of_mem _ (max'_mem X hX))
  have hmax_Y₁ : Y₁.max' ⟨0, hY₁0⟩ = (Y.max' hY - b₀) / (g : ℤ) := by
    refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) (le_max' _ _ ?_)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      exact Int.ediv_le_ediv (by omega : 0 < (g : ℤ)) (by have := le_max' Y y hy; omega)
    · exact mem_image_of_mem _ (mem_image_of_mem _ (max'_mem Y hY))
  have htoNat_X₁ : (X₁.max' ⟨0, hX₁0⟩).toNat = (X.max' hX - a₀).toNat / g := by
    have hnn : 0 ≤ X.max' hX - a₀ := by have := min'_le X (X.max' hX) (max'_mem X hX); omega
    have hdiv : (X.max' hX - a₀) / (g : ℤ) = ((X.max' hX - a₀).toNat / g : ℕ) := by
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
      rw [← Int.natCast_ediv]
    rw [hmax_X₁, hdiv, Int.toNat_natCast]
  have htoNat_Y₁ : (Y₁.max' ⟨0, hY₁0⟩).toNat = (Y.max' hY - b₀).toNat / g := by
    have hnn : 0 ≤ Y.max' hY - b₀ := by have := min'_le Y (Y.max' hY) (max'_mem Y hY); omega
    have hdiv : (Y.max' hY - b₀) / (g : ℤ) = ((Y.max' hY - b₀).toNat / g : ℕ) := by
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
      rw [← Int.natCast_ediv]
    rw [hmax_Y₁, hdiv, Int.toNat_natCast]
  have hM₁ : (max (X₁.max' ⟨0, hX₁0⟩) (Y₁.max' ⟨0, hY₁0⟩)).toNat =
      max ((X.max' hX - a₀).toNat / g) ((Y.max' hY - b₀).toNat / g) := by
    have h1 : 0 ≤ X₁.max' ⟨0, hX₁0⟩ := hX₁_nn _ (max'_mem X₁ ⟨0, hX₁0⟩)
    have h2 : 0 ≤ Y₁.max' ⟨0, hY₁0⟩ := hY₁_nn _ (max'_mem Y₁ ⟨0, hY₁0⟩)
    rw [← htoNat_X₁, ← htoNat_Y₁]
    rcases le_total (X₁.max' ⟨0, hX₁0⟩) (Y₁.max' ⟨0, hY₁0⟩) with h | h
    · rw [max_eq_right h, max_eq_right (by omega)]
    · rw [max_eq_left h, max_eq_left (by omega)]
  have hmain := four_mul_card_add_ge_asymmetric_lev_smeliansky hX₁0 hY₁0 hX₁_nn hY₁_nn
    (by rw [hX₁_card, hY₁_card]; exact hcard_min)
    (by rw [hX₁_card, hY₁_card]; exact hbal) hgcd₁
  dsimp only at hmain
  rw [hX₁_card, hY₁_card, hM₁] at hmain
  omega

/-! ### Sharpness and non-vacuity witnesses -/

/-- Exact tightness witness on equal intervals `X = Y = {0, 1, 2, 3}`: all hypotheses of
`PaperLib.Finset.four_mul_card_add_ge_asymmetric_lev_smeliansky` and
`PaperLib.Finset.max_sub_min_le_of_asymmetric_card_add_le` hold, and both bounds hold with
equality (`min 28 32 = 28 = 4 * #(X + Y)` and `3 + 4 = 7 = #(X + Y)`). -/
private theorem tight_equal_interval_witness :
    ∃ (X Y : Finset ℤ) (hX0 : (0 : ℤ) ∈ X) (hY0 : (0 : ℤ) ∈ Y),
      (∀ x ∈ X, 0 ≤ x) ∧ (∀ y ∈ Y, 0 ≤ y) ∧
      2 ≤ min #X #Y ∧ 3 * max #X #Y ≤ 5 * min #X #Y ∧
      Int.gcd (X.gcd id) (Y.gcd id) = 1 ∧
      4 * #(X + Y) < 7 * min #X #Y + 3 * max #X #Y - 8 ∧
      min (4 * ((max (X.max' ⟨0, hX0⟩) (Y.max' ⟨0, hY0⟩)).toNat + min #X #Y))
          (7 * min #X #Y + 3 * max #X #Y - 8) = 4 * #(X + Y) ∧
      max ((X.max' ⟨0, hX0⟩ - X.min' ⟨0, hX0⟩).toNat /
            Int.gcd ((X.image (· - X.min' ⟨0, hX0⟩)).gcd id)
                    ((Y.image (· - Y.min' ⟨0, hY0⟩)).gcd id))
          ((Y.max' ⟨0, hY0⟩ - Y.min' ⟨0, hY0⟩).toNat /
            Int.gcd ((X.image (· - X.min' ⟨0, hX0⟩)).gcd id)
                    ((Y.image (· - Y.min' ⟨0, hY0⟩)).gcd id)) +
        min #X #Y = #(X + Y) := by
  refine ⟨{0, 1, 2, 3}, {0, 1, 2, 3}, by simp, by simp, ?_⟩
  have hgcd : ({0, 1, 2, 3} : Finset ℤ).gcd id = 1 := by
    have hnn : 0 ≤ ({0, 1, 2, 3} : Finset ℤ).gcd id := Int.finsetGcd_nonneg
    have hd1 : ({0, 1, 2, 3} : Finset ℤ).gcd id ∣ (1 : ℤ) :=
      gcd_dvd (s := ({0, 1, 2, 3} : Finset ℤ)) (f := id) (b := 1) (by simp)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd1) with h1 | hm1
    · exact h1
    · omega
  have hsum : ({0, 1, 2, 3} : Finset ℤ) + {0, 1, 2, 3} = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hmax : ({0, 1, 2, 3} : Finset ℤ).max' ⟨0, by simp⟩ = 3 := by decide
  have hmin : ({0, 1, 2, 3} : Finset ℤ).min' ⟨0, by simp⟩ = 0 := by decide
  have hcard : ({0, 1, 2, 3} : Finset ℤ).card = 4 := by decide
  have hscard : ({0, 1, 2, 3, 4, 5, 6} : Finset ℤ).card = 7 := by decide
  have himg : ({0, 1, 2, 3} : Finset ℤ).image (· - 0) = {0, 1, 2, 3} := by decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hgcd]; decide
  · rw [hsum, hcard, hscard]; decide
  · rw [hsum, hmax, hcard, hscard]; decide
  · rw [hsum, hmax, hmin, himg, hgcd, hcard, hscard]; decide

/-- Sharpness and non-vacuity witness on progressions of coprime steps `2` and `3`
(`X = {0, 2, 4}`, `Y = {0, 3, 6, 9}`): neither `X.gcd id` (`= 2`) nor `Y.gcd id` (`= 3`) equals
`1`, yet `Int.gcd (X.gcd id) (Y.gcd id) = 1`, `3 * max #X #Y ≤ 5 * min #X #Y`, and the diameter
bound is attained with equality `#(X + Y) = M + min #X #Y = 12`. -/
private theorem tight_coprime_step_witness :
    ∃ (X Y : Finset ℤ) (hX0 : (0 : ℤ) ∈ X) (hY0 : (0 : ℤ) ∈ Y),
      (∀ x ∈ X, 0 ≤ x) ∧ (∀ y ∈ Y, 0 ≤ y) ∧
      2 ≤ min #X #Y ∧ 3 * max #X #Y ≤ 5 * min #X #Y ∧
      1 < X.gcd id ∧ 1 < Y.gcd id ∧ Int.gcd (X.gcd id) (Y.gcd id) = 1 ∧
      4 * #(X + Y) = 4 * ((max (X.max' ⟨0, hX0⟩) (Y.max' ⟨0, hY0⟩)).toNat + min #X #Y) ∧
      min (4 * ((max (X.max' ⟨0, hX0⟩) (Y.max' ⟨0, hY0⟩)).toNat + min #X #Y))
          (7 * min #X #Y + 3 * max #X #Y - 8) ≤ 4 * #(X + Y) := by
  refine ⟨{0, 2, 4}, {0, 3, 6, 9}, by simp, by simp, ?_⟩
  have hgx : ({0, 2, 4} : Finset ℤ).gcd id = 2 := by
    have hnn : 0 ≤ ({0, 2, 4} : Finset ℤ).gcd id := Int.finsetGcd_nonneg
    have h1 : (2 : ℤ) ∣ ({0, 2, 4} : Finset ℤ).gcd id := dvd_gcd fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    have h2 : ({0, 2, 4} : Finset ℤ).gcd id ∣ (2 : ℤ) :=
      gcd_dvd (s := ({0, 2, 4} : Finset ℤ)) (f := id) (b := 2) (by simp)
    exact Int.eq_of_associated_of_nonneg (associated_of_dvd_dvd h2 h1) hnn (by decide)
  have hgy : ({0, 3, 6, 9} : Finset ℤ).gcd id = 3 := by
    have hnn : 0 ≤ ({0, 3, 6, 9} : Finset ℤ).gcd id := Int.finsetGcd_nonneg
    have h1 : (3 : ℤ) ∣ ({0, 3, 6, 9} : Finset ℤ).gcd id := dvd_gcd fun y hy ↦ by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> decide
    have h2 : ({0, 3, 6, 9} : Finset ℤ).gcd id ∣ (3 : ℤ) :=
      gcd_dvd (s := ({0, 3, 6, 9} : Finset ℤ)) (f := id) (b := 3) (by simp)
    exact Int.eq_of_associated_of_nonneg (associated_of_dvd_dvd h2 h1) hnn (by decide)
  have hsum : ({0, 2, 4} : Finset ℤ) + {0, 3, 6, 9} =
      {0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13} := by decide
  have hmaxX : ({0, 2, 4} : Finset ℤ).max' ⟨0, by simp⟩ = 4 := by decide
  have hmaxY : ({0, 3, 6, 9} : Finset ℤ).max' ⟨0, by simp⟩ = 9 := by decide
  have hcx : ({0, 2, 4} : Finset ℤ).card = 3 := by decide
  have hcy : ({0, 3, 6, 9} : Finset ℤ).card = 4 := by decide
  have hcs : ({0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13} : Finset ℤ).card = 12 := by decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgx]; decide
  · rw [hgy]; decide
  · rw [hgx, hgy]; decide
  · rw [hsum, hmaxX, hmaxY, hcx, hcy, hcs]; decide
  · rw [hsum, hmaxX, hmaxY, hcx, hcy, hcs]; decide

end PaperLib.Finset
