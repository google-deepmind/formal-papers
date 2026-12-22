/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplexCategory.NonCommutativeSets

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embeddings of Cyclic and Simplicial Categories and Pirashvili--Richter Theorems

This module embeds `CyclicCategory` (`ΔC`) into `NonCommSetCat` (`F(as)`), constructs Connes
duality in its contravariant orientation `cyclicOpEquiv : ΔCᵒᵖ ≌ ΔC`, defines the Pirashvili--
Richter embeddings `cyclicOpToNonComm : ΔCᵒᵖ ⥤ F(as)` (`i₁`) and
`simplexOpToBasedNonComm : Δᵒᵖ ⥤ Γ(as)` (`i₂`), establishes the exact category factorizations
`F(as) = ΔCᵒᵖ ∘ S⁺` (`fasCyclicOpFactorization`) and `Γ(as) = Δᵒᵖ ∘ S⁺` (`gammaOpFactorization`),
constructs the canonical right `F(as)`-module `b` and its restriction `b̄` to `Γ(as)`, and proves
the Pirashvili--Richter functor homology theorems (`pirashviliRichterFasIso` and
`pirashviliRichterGammaIso`).

## Main declarations

* `CategoryTheory.cycleSubPerm`: cyclic right-subtraction permutation `j ↦ j - k` on
  `Fin (n + 1)`.
* `CategoryTheory.cyclicToNonComm`: faithful embedding `CyclicCategory ⥤ NonCommSetCat`.
* `CategoryTheory.cyclicOpEquiv`: Connes self-duality equivalence
  `CyclicCategoryᵒᵖ ≌ CyclicCategory` acting via `CyclicCategory.dualHom`.
* `CategoryTheory.cyclicOpToNonComm`, `CategoryTheory.simplexOpToBasedNonComm`: faithful
  inclusions `ΔCᵒᵖ ⥤ F(as)` and `Δᵒᵖ ⥤ Γ(as)` compatible with `toCyclic` and `basedToNonComm`.
* `CategoryTheory.NonCommSetCat.fasCyclicOpFactorization`: exact factorization `F(as) = ΔCᵒᵖ ∘ S⁺`.
* `CategoryTheory.BasedNonCommSetCat.gammaOpFactorization`: exact factorization `Γ(as) = Δᵒᵖ ∘ S⁺`.
* `CategoryTheory.pirashviliRichterRightModule`,
  `CategoryTheory.pirashviliRichterBasedRightModule`,
  `CategoryTheory.pirashviliRichterBasedRightModuleIso`: Pirashvili--Richter modules `b` and `b̄`.
* `CategoryTheory.pirashviliRichterFasIso`, `CategoryTheory.pirashviliRichterGammaIso`: Pirashvili--
  Richter functor homology isomorphisms `[PR02, 1.3]`.

## References

* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral homology
  theories*, arXiv:2401.12884 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Opposite Simplicial PaperLib.CategoryTheory

/-! ### 1. Cyclic Shift Permutations and Embedding `ΔC ⥤ F(as)` -/

section CyclicEmbedding

/-- Canonical `Fin (n + 1)` representative of `k : ZMod (n + 1)`. -/
@[expose] def finOfZMod (n : ℕ) (k : ZMod (n + 1)) : Fin (n + 1) := ⟨k.val, ZMod.val_lt k⟩

@[simp] theorem finOfZMod_val (n : ℕ) (k : ZMod (n + 1)) : (finOfZMod n k).val = k.val := rfl
@[simp] theorem finOfZMod_zero (n : ℕ) : finOfZMod n 0 = 0 := by ext; simp
theorem finOfZMod_add (n : ℕ) (a b : ZMod (n + 1)) :
    finOfZMod n (a + b) = finOfZMod n a + finOfZMod n b := by
  ext; simp only [finOfZMod_val, Fin.val_add, ZMod.val_add]
theorem finOfZMod_neg (n : ℕ) (k : ZMod (n + 1)) : finOfZMod n (-k) = -finOfZMod n k := by
  apply add_left_cancel (a := finOfZMod n k)
  rw [← finOfZMod_add, add_neg_cancel, finOfZMod_zero, add_neg_cancel]
/-- Cyclic shift permutation `j ↦ j - k` on `Fin (n + 1)` for `(CyclicCategory.τZMod n k).hom`. -/
@[expose] def cycleSubPerm (n : ℕ) (k : ZMod (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.subRight (finOfZMod n k)
@[simp] theorem cycleSubPerm_apply (n : ℕ) (k : ZMod (n + 1)) (j : Fin (n + 1)) :
    cycleSubPerm n k j = j - finOfZMod n k := rfl
@[simp] theorem cycleSubPerm_zero (n : ℕ) : cycleSubPerm n 0 = 1 := by ext j; simp
theorem cycleSubPerm_add (n : ℕ) (a b : ZMod (n + 1)) :
    cycleSubPerm n (a + b) = cycleSubPerm n b * cycleSubPerm n a := by
  ext j; simp [finOfZMod_add, sub_sub]
theorem cycleSubPerm_inj {n : ℕ} {a b : ZMod (n + 1)} (h : cycleSubPerm n a = cycleSubPerm n b) :
    a = b := by
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0) h
  simp only [cycleSubPerm_apply, zero_sub] at h0
  exact ZMod.val_injective (n + 1) (congrArg Fin.val (neg_inj.mp h0))

private lemma fin_sub_val_cases {n : ℕ} (a b : Fin (n + 1)) :
    (b.val ≤ a.val ∧ (a - b).val = a.val - b.val) ∨
      (a.val < b.val ∧ (a - b).val = a.val + (n + 1) - b.val) := by
  have h := congrArg Fin.val (sub_add_cancel a b); rw [Fin.val_add] at h
  have hlt1 := (a - b).isLt; have hlt2 := b.isLt; have hlt3 := a.isLt
  by_cases hs : (a - b).val + b.val < n + 1
  · rw [Nat.mod_eq_of_lt hs] at h; exact Or.inl ⟨by omega, by omega⟩
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inr ⟨by omega, by omega⟩

private lemma zmod_intCast_val_lt {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z ≤ n + 1) :
    finOfZMod n (z : ZMod (n + 1)) = if h : z < n + 1 then ⟨z.toNat, by omega⟩ else 0 := by
  split_ifs with hlt
  · ext; simp only [finOfZMod_val]
    have hnat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    have hzeq : (z : ZMod (n + 1)) = ((z.toNat : ℕ) : ZMod (n + 1)) := by
      rw [← hnat]; push_cast; rfl
    rw [hzeq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · have hzn : z = n + 1 := by omega
    subst hzn
    have hz0' : ((n + 1 : ℤ) : ZMod (n + 1)) = 0 := by
      have : ((n + 1 : ℤ) : ZMod (n + 1)) = ((n + 1 : ℕ) : ZMod (n + 1)) := by push_cast; rfl
      rw [this, ZMod.natCast_self]
    rw [hz0', finOfZMod_zero]
private lemma zmod_cast_eq_val {m : ℕ} (k : ZMod (m + 1)) : (ZMod.cast k : ℤ) = (k.val : ℤ) := rfl
private lemma ofSimplexHom_coe_fin_nat {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    ParacyclicCategory.ofSimplexHom φ (i.val : ℤ) = (φ.toOrderHom i).val :=
  ParacyclicCategory.ofSimplexHom_coe_fin φ i
private lemma ofSimplexHom_bounds {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    0 ≤ ParacyclicCategory.ofSimplexHom φ (i.val : ℤ) ∧
      ParacyclicCategory.ofSimplexHom φ (i.val : ℤ) < (m + 1 : ℤ) := by
  rw [ofSimplexHom_coe_fin_nat]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (φ.toOrderHom i).isLt⟩
private lemma ofPerm_comp_ofSimplex_lt {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (a b : Fin (n + 1)) :
    (NonCommSetCat.ofPermHom σ ≫ NonCommSetCat.ofSimplexHom φ).lt a b ↔
      φ.toOrderHom (σ a) = φ.toOrderHom (σ b) ∧ σ a < σ b := by
  change (_ ∧ False) ∨ (_ ∧ _) ↔ _; simp [NonCommSetCat.ofPermHom_toFun]
private lemma cyclicShift_comp_ofSimplex {n m : ℕ} (k : ZMod (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    CyclicCategory.cyclicShift ((CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom φ) =
      k :=
  CyclicCategory.cyclicShift_τZMod_comp_toCyclic k φ
private lemma simplexPart_comp_ofSimplex {n m : ℕ} (k : ZMod (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    CyclicCategory.simplexPart ((CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom φ) =
      φ :=
  CyclicCategory.simplexPart_τZMod_comp_toCyclic k φ

private lemma simplex_comp_τZMod_noncomm {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (k : ZMod (m + 1)) :
    let p : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m :=
      ParacyclicCategory.ofSimplexHom φ ≫ (ParacyclicCategory.τPow m (ZMod.cast k : ℤ)).hom
    NonCommSetCat.ofSimplexHom φ ≫ NonCommSetCat.ofPermHom (cycleSubPerm m k) =
      NonCommSetCat.ofPermHom (cycleSubPerm n (ParacyclicCategory.zeroThreshold p : ZMod (n + 1))) ≫
        NonCommSetCat.ofSimplexHom (ParacyclicCategory.simplexPart p) := by
  intro p
  set z : ℤ := ParacyclicCategory.zeroThreshold p
  set ψ : ⦋n⦌ ⟶ ⦋m⦌ := ParacyclicCategory.simplexPart p
  have hp_apply (x : ℤ) : p x = ParacyclicCategory.ofSimplexHom φ x - (k.val : ℤ) := by
    rw [ParacyclicCategory.comp_apply, ParacyclicCategory.τPow_hom_apply, zmod_cast_eq_val]
  have hzspec := ParacyclicCategory.zeroThreshold_spec p
  have hpm1 : p (-1 : ℤ) < 0 := by
    have hper := ParacyclicCategory.map_sub_len_succ (ParacyclicCategory.ofSimplexHom φ) (n : ℤ)
    have hne : (n : ℤ) - ((n : ℤ) + 1) = -1 := by ring
    change ParacyclicCategory.ofSimplexHom φ ((n : ℤ) - (n + 1 : ℤ)) =
      ParacyclicCategory.ofSimplexHom φ (n : ℤ) - (m + 1 : ℤ) at hper
    rw [hne] at hper
    have hb := ofSimplexHom_bounds φ (Fin.last n)
    have hfl : ((Fin.last n : Fin (n + 1)).val : ℤ) = n := rfl
    rw [hfl] at hb; rw [hp_apply, hper]; have hk0 : (0 : ℤ) ≤ k.val := Nat.cast_nonneg _
    linarith [hb.2]
  have hpn1 : 0 ≤ p (n + 1 : ℤ) := by
    have hper := ParacyclicCategory.map_add_len_succ (ParacyclicCategory.ofSimplexHom φ) (0 : ℤ)
    change ParacyclicCategory.ofSimplexHom φ (0 + (n + 1 : ℤ)) =
      ParacyclicCategory.ofSimplexHom φ 0 + (m + 1 : ℤ) at hper
    rw [zero_add] at hper
    have hb := ofSimplexHom_bounds φ 0; have hf0 : ((0 : Fin (n + 1)).val : ℤ) = 0 := rfl
    rw [hf0] at hb; rw [hp_apply, hper]
    have hklt : (k.val : ℤ) < m + 1 := by exact_mod_cast ZMod.val_lt k
    linarith [hb.1]
  have hz0 : 0 ≤ z := by
    by_contra hlt
    exact absurd (le_trans hzspec.2 (p.toOrderHom.monotone (by omega))) (not_le_of_gt hpm1)
  have hz1 : z ≤ n + 1 := by
    by_contra hgt
    exact absurd (le_trans hpn1 (p.toOrderHom.monotone (by omega))) (not_le_of_gt hzspec.1)
  set fZ : Fin (n + 1) := finOfZMod n (z : ZMod (n + 1))
  have hfZ_eq : fZ = if h : z < n + 1 then ⟨z.toNat, by omega⟩ else 0 :=
    zmod_intCast_val_lt hz0 hz1
  have hj_sub (j : Fin (n + 1)) :
      ((j.val : ℤ) < z ∧ ((j - fZ).val : ℤ) = j.val + (n + 1) - z) ∨
        (z ≤ (j.val : ℤ) ∧ ((j - fZ).val : ℤ) = j.val - z) := by
    by_cases hzn : z < n + 1
    · have hfZv : fZ.val = z.toNat := by simp [hfZ_eq, hzn]
      have hz_nat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      rcases fin_sub_val_cases j fZ with ⟨hle, hv⟩ | ⟨hlt, hv⟩
      · right; rw [hfZv] at hle hv; omega
      · left; rw [hfZv] at hlt hv; omega
    · have hzn' : z = n + 1 := by omega
      have hfZ0 : fZ = 0 := Fin.ext (by simp [hfZ_eq, hzn])
      left; have hjlt := j.isLt; rw [hfZ0, sub_zero, hzn']; exact ⟨by omega, by ring⟩
  have hfun (j : Fin (n + 1)) : ψ.toOrderHom (j - fZ) = φ.toOrderHom j - finOfZMod m k := by
    apply Fin.ext; rw [← Int.ofNat_inj, ParacyclicCategory.coe_simplexPart_apply p (j - fZ)]
    have hklt : k.val < m + 1 := ZMod.val_lt k
    rcases hj_sub j with ⟨hjn, hval⟩ | ⟨hjn, hval⟩
    · have hpj : p (j.val : ℤ) < 0 := lt_of_le_of_lt (p.toOrderHom.monotone (by omega)) hzspec.1
      have harg : ((j - fZ).val : ℤ) + z = (j.val : ℤ) + (n + 1 : ℤ) := by linarith
      rw [harg, ParacyclicCategory.map_add_len_succ]
      change p (j.val : ℤ) + (m + 1 : ℤ) = ((φ.toOrderHom j - finOfZMod m k).val : ℤ)
      rw [hp_apply, ofSimplexHom_coe_fin_nat] at hpj ⊢
      rcases fin_sub_val_cases (φ.toOrderHom j) (finOfZMod m k) with ⟨hle, hv⟩ | ⟨hlt, hv⟩
      · simp only [finOfZMod_val] at hle; omega
      · simp only [finOfZMod_val] at hlt hv; omega
    · have hpj : 0 ≤ p (j.val : ℤ) := le_trans hzspec.2 (p.toOrderHom.monotone hjn)
      rw [hp_apply, ofSimplexHom_coe_fin_nat] at hpj
      have harg : ((j - fZ).val : ℤ) + ParacyclicCategory.zeroThreshold p = (j.val : ℤ) := by
        linarith
      rw [harg, hp_apply, ofSimplexHom_coe_fin_nat]
      rcases fin_sub_val_cases (φ.toOrderHom j) (finOfZMod m k) with ⟨hle, hv⟩ | ⟨hlt, hv⟩
      · simp only [finOfZMod_val] at hle hv; omega
      · simp only [finOfZMod_val] at hlt; omega
  have hlt_aux : ∀ {a b : Fin (n + 1)}, φ.toOrderHom a = φ.toOrderHom b →
      ((a - fZ) < (b - fZ) ↔ a < b) := fun {a b} hφ => by
    have hp12 : p (a.val : ℤ) = p (b.val : ℤ) := by
      rw [hp_apply, hp_apply, ofSimplexHom_coe_fin_nat, ofSimplexHom_coe_fin_nat, hφ]
    rcases hj_sub a with ⟨h1, hv1⟩ | ⟨h1, hv1⟩ <;> rcases hj_sub b with ⟨h2, hv2⟩ | ⟨h2, hv2⟩
    · rw [Fin.lt_def, Fin.lt_def, ← Int.ofNat_lt, ← Int.ofNat_lt]; omega
    · exact absurd hp12 (ne_of_lt (lt_of_lt_of_le
        (lt_of_le_of_lt (p.toOrderHom.monotone (by omega)) hzspec.1)
        (le_trans hzspec.2 (p.toOrderHom.monotone h2))))
    · exact absurd hp12.symm (ne_of_lt (lt_of_lt_of_le
        (lt_of_le_of_lt (p.toOrderHom.monotone (by omega)) hzspec.1)
        (le_trans hzspec.2 (p.toOrderHom.monotone h1))))
    · rw [Fin.lt_def, Fin.lt_def, ← Int.ofNat_lt, ← Int.ofNat_lt]; omega
  apply NonCommSetCat.hom_ext
  · ext j; simp only [NonCommSetCat.comp_toFun, Function.comp_apply,
      NonCommSetCat.ofSimplexHom_toFun, NonCommSetCat.ofPermHom_toFun, cycleSubPerm_apply]
    exact (congrArg Fin.val (hfun j)).symm
  · intro j₁ j₂
    have hL : (NonCommSetCat.ofSimplexHom φ ≫ NonCommSetCat.ofPermHom (cycleSubPerm m k)).lt j₁ j₂ ↔
        φ.toOrderHom j₁ = φ.toOrderHom j₂ ∧ j₁ < j₂ := by
      simp only [NonCommSetCat.comp_lt, NonCommSetCat.ofSimplexHom_toFun,
        NonCommSetCat.ofSimplexHom_lt, NonCommSetCat.ofPermHom_lt, or_false]; exact and_self_left
    rw [hL, ofPerm_comp_ofSimplex_lt, cycleSubPerm_apply, cycleSubPerm_apply, hfun j₁, hfun j₂]
    exact ⟨fun ⟨hφ, hlt⟩ => ⟨congrArg (· - finOfZMod m k) hφ, (hlt_aux hφ).mpr hlt⟩,
      fun ⟨hψ, hlt⟩ => let hφ := sub_left_inj.mp hψ; ⟨hφ, (hlt_aux hφ).mp hlt⟩⟩

/-- Canonical faithful embedding `CyclicCategory ⥤ NonCommSetCat` (`ΔC ⥤ F(as)`). -/
@[expose] def cyclicToNonComm : CyclicCategory ⥤ NonCommSetCat where
  obj x := NonCommSetCat.mk x.len
  map {x y} f :=
    NonCommSetCat.ofPermHom (cycleSubPerm x.len (CyclicCategory.cyclicShift f)) ≫
      NonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart f)
  map_id x := by
    cases x with | mk n =>
    have hid : (𝟙 (CyclicCategory.mk n) : CyclicCategory.mk n ⟶ CyclicCategory.mk n) =
        (CyclicCategory.τZMod n 0).hom ≫ CyclicCategory.ofSimplexHom (𝟙 ⦋n⦌) := by
      rw [CyclicCategory.τZMod_zero, Iso.refl_hom, CyclicCategory.ofSimplexHom_id, Category.id_comp]
    rw [hid, cyclicShift_comp_ofSimplex, simplexPart_comp_ofSimplex, cycleSubPerm_zero,
      NonCommSetCat.ofPermHom_id, NonCommSetCat.ofSimplexHom_id, Category.id_comp]
  map_comp {x y z} f g := by
    cases x with | mk n => cases y with | mk m => cases z with | mk l =>
    let k₁ := CyclicCategory.cyclicShift f; let φ₁ := CyclicCategory.simplexPart f
    let k₂ := CyclicCategory.cyclicShift g; let φ₂ := CyclicCategory.simplexPart g
    have hf : f = (CyclicCategory.τZMod n k₁).hom ≫ CyclicCategory.ofSimplexHom φ₁ :=
      CyclicCategory.eq_τZMod_comp_toCyclic f
    have hg : g = (CyclicCategory.τZMod m k₂).hom ≫ CyclicCategory.ofSimplexHom φ₂ :=
      CyclicCategory.eq_τZMod_comp_toCyclic g
    let p : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m :=
      ParacyclicCategory.ofSimplexHom φ₁ ≫ (ParacyclicCategory.τPow m (ZMod.cast k₂ : ℤ)).hom
    have hp : CyclicCategory.ofSimplexHom φ₁ ≫ (CyclicCategory.τZMod m k₂).hom =
        (CyclicCategory.τZMod n (ParacyclicCategory.zeroThreshold p : ZMod (n + 1))).hom ≫
          CyclicCategory.ofSimplexHom (ParacyclicCategory.simplexPart p) := by
      calc CyclicCategory.ofSimplexHom φ₁ ≫ (CyclicCategory.τZMod m k₂).hom
          = CyclicCategory.mkHom p := by
              change CyclicCategory.mkHom (ParacyclicCategory.ofSimplexHom φ₁) ≫
                (CyclicCategory.τZMod m k₂).hom = _
              rw [CyclicCategory.τZMod_def, CyclicCategory.τPow_hom_def,
                ← CyclicCategory.mkHom_mk_comp]
        _ = CyclicCategory.mkHom ((ParacyclicCategory.τPow n
              (ParacyclicCategory.zeroThreshold p)).hom ≫
                ParacyclicCategory.ofSimplexHom (ParacyclicCategory.simplexPart p)) :=
              congrArg CyclicCategory.mkHom (ParacyclicCategory.eq_τPow_comp_ofSimplexHom p)
        _ = (CyclicCategory.τZMod n (ParacyclicCategory.zeroThreshold p : ZMod (n + 1))).hom ≫
              CyclicCategory.ofSimplexHom (ParacyclicCategory.simplexPart p) := by
              rw [CyclicCategory.mkHom_mk_comp, ← CyclicCategory.τPow_hom_def,
                ← CyclicCategory.τZMod_intCast]; rfl
    have hfg : f ≫ g =
        (CyclicCategory.τZMod n (k₁ + (ParacyclicCategory.zeroThreshold p : ZMod (n + 1)))).hom ≫
          CyclicCategory.ofSimplexHom (ParacyclicCategory.simplexPart p ≫ φ₂) := by
      rw [hf, hg, Category.assoc, ← Category.assoc (CyclicCategory.ofSimplexHom φ₁), hp]
      simp only [Category.assoc, CyclicCategory.τZMod_hom_comp_assoc,
        CyclicCategory.ofSimplexHom_comp]
    rw [hfg, cyclicShift_comp_ofSimplex, simplexPart_comp_ofSimplex, cycleSubPerm_add,
      NonCommSetCat.ofPermHom_comp, NonCommSetCat.ofSimplexHom_comp]
    change (NonCommSetCat.ofPermHom (cycleSubPerm n k₁) ≫
        NonCommSetCat.ofPermHom (cycleSubPerm n _)) ≫
        (NonCommSetCat.ofSimplexHom (ParacyclicCategory.simplexPart p) ≫
          NonCommSetCat.ofSimplexHom φ₂) =
      (NonCommSetCat.ofPermHom (cycleSubPerm n k₁) ≫ NonCommSetCat.ofSimplexHom φ₁) ≫
        (NonCommSetCat.ofPermHom (cycleSubPerm m k₂) ≫ NonCommSetCat.ofSimplexHom φ₂)
    rw [Category.assoc, Category.assoc]; congr 1
    rw [← Category.assoc, ← simplex_comp_τZMod_noncomm φ₁ k₂, Category.assoc]

@[simp] theorem cyclicToNonComm_obj (x : CyclicCategory) :
    cyclicToNonComm.obj x = NonCommSetCat.mk x.len := rfl

theorem cyclicToNonComm_map_def {x y : CyclicCategory} (f : x ⟶ y) :
    cyclicToNonComm.map f =
      NonCommSetCat.ofPermHom (cycleSubPerm x.len (CyclicCategory.cyclicShift f)) ≫
        NonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart f) := rfl

@[simp] theorem cyclicToNonComm_map_toCyclic {a b : SimplexCategory} (φ : a ⟶ b) :
    cyclicToNonComm.map (CyclicCategory.toCyclic.map φ) = NonCommSetCat.toNonComm.map φ := by
  have h1 : CyclicCategory.cyclicShift (CyclicCategory.toCyclic.map φ) = 0 := by
    have := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (0 : ZMod (a.len + 1)) φ
    simpa [CyclicCategory.toCyclic_map_def] using this
  have h2 : CyclicCategory.simplexPart (CyclicCategory.toCyclic.map φ) = φ := by
    have := CyclicCategory.simplexPart_τZMod_comp_toCyclic (0 : ZMod (a.len + 1)) φ
    simpa [CyclicCategory.toCyclic_map_def] using this
  change NonCommSetCat.ofPermHom
      (cycleSubPerm a.len (CyclicCategory.cyclicShift (CyclicCategory.toCyclic.map φ))) ≫
    NonCommSetCat.ofSimplexHom (CyclicCategory.simplexPart (CyclicCategory.toCyclic.map φ)) =
    NonCommSetCat.ofSimplexHom φ
  rw [h1, h2, cycleSubPerm_zero, NonCommSetCat.ofPermHom_id, Category.id_comp]

@[simp] theorem cyclicToNonComm_map_τZMod (n : ℕ) (k : ZMod (n + 1)) :
    cyclicToNonComm.map (CyclicCategory.τZMod n k).hom =
      NonCommSetCat.ofPermHom (cycleSubPerm n k) := by
  have h : (CyclicCategory.τZMod n k).hom =
      (CyclicCategory.τZMod n k).hom ≫ CyclicCategory.ofSimplexHom (𝟙 ⦋n⦌) := by
    rw [CyclicCategory.ofSimplexHom_id, Category.comp_id]
  rw [cyclicToNonComm_map_def, h, cyclicShift_comp_ofSimplex, simplexPart_comp_ofSimplex,
    NonCommSetCat.ofSimplexHom_id, Category.comp_id]

theorem toNonComm_eq_toCyclic_comp :
    NonCommSetCat.toNonComm = CyclicCategory.toCyclic ⋙ cyclicToNonComm :=
  Functor.ext (fun _ => rfl) fun {a b} φ => by
    change NonCommSetCat.ofSimplexHom φ =
      eqToHom rfl ≫ cyclicToNonComm.map (CyclicCategory.toCyclic.map φ) ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp,
      cyclicToNonComm_map_toCyclic]; rfl

instance instFaithfulCyclicToNonComm : cyclicToNonComm.Faithful where
  map_injective {x y} f₁ f₂ h := by
    cases x with | mk n => cases y with | mk m =>
    have hperm := congrArg NonCommSetCat.fasPerm h
    have hsim := congrArg NonCommSetCat.fasSimplex h
    change NonCommSetCat.fasPerm (NonCommSetCat.ofPermHom _ ≫ NonCommSetCat.ofSimplexHom _) =
        NonCommSetCat.fasPerm (NonCommSetCat.ofPermHom _ ≫ NonCommSetCat.ofSimplexHom _) at hperm
    change NonCommSetCat.fasSimplex (NonCommSetCat.ofPermHom _ ≫ NonCommSetCat.ofSimplexHom _) =
        NonCommSetCat.fasSimplex (NonCommSetCat.ofPermHom _ ≫
          NonCommSetCat.ofSimplexHom _) at hsim
    rw [NonCommSetCat.fasPerm_of_factor, NonCommSetCat.fasPerm_of_factor] at hperm
    rw [NonCommSetCat.fasSimplex_of_factor, NonCommSetCat.fasSimplex_of_factor] at hsim
    rw [CyclicCategory.eq_τZMod_comp_toCyclic f₁, CyclicCategory.eq_τZMod_comp_toCyclic f₂,
      cycleSubPerm_inj hperm, hsim]

end CyclicEmbedding

/-! ### 2. Connes Duality and Embeddings `i₁ : ΔCᵒᵖ ⥤ F(as)` and `i₂ : Δᵒᵖ ⥤ Γ(as)` -/

section DualEmbeddings

/-- Contravariant orientation of Connes self-duality `ΔCᵒᵖ ≌ ΔC`, sending `u : op X ⟶ op Y` to
`CyclicCategory.dualHom u.unop : X ⟶ Y` (`(dualHom p) 0 = 0` for simplex morphisms). -/
@[expose] def cyclicOpEquiv : CyclicCategoryᵒᵖ ≌ CyclicCategory where
  functor :=
    { obj := fun x => x.unop
      map := fun f => CyclicCategory.dualHom f.unop
      map_id := fun _ => CyclicCategory.dualHom_id _
      map_comp := fun _ _ => CyclicCategory.dualHom_comp _ _ }
  inverse :=
    { obj := fun x => op x
      map := fun f => (CyclicCategory.dualInvHom f).op
      map_id := fun _ => by simp
      map_comp := fun _ _ => by simp }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => Quiver.Hom.unop_inj (by
    change f.unop ≫ 𝟙 _ = (CyclicCategory.dualInvHom (CyclicCategory.dualHom f.unop)) ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, CyclicCategory.dualInvHom_dualHom])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    change CyclicCategory.dualHom (CyclicCategory.dualInvHom f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp, CyclicCategory.dualHom_dualInvHom]
  functor_unitIso_comp x := by
    change CyclicCategory.dualHom (𝟙 x.unop) ≫ 𝟙 x.unop = 𝟙 x.unop; simp

@[simp] theorem cyclicOpEquiv_functor_obj (x : CyclicCategoryᵒᵖ) :
    cyclicOpEquiv.functor.obj x = x.unop := rfl
@[simp] theorem cyclicOpEquiv_functor_map {x y : CyclicCategoryᵒᵖ} (f : x ⟶ y) :
    cyclicOpEquiv.functor.map f = CyclicCategory.dualHom f.unop := rfl
@[simp] theorem cyclicOpEquiv_inverse_obj (x : CyclicCategory) :
    cyclicOpEquiv.inverse.obj x = op x := rfl
@[simp] theorem cyclicOpEquiv_inverse_map {x y : CyclicCategory} (f : x ⟶ y) :
    cyclicOpEquiv.inverse.map f = (CyclicCategory.dualInvHom f).op := rfl

/-- The Pirashvili--Richter faithful inclusion `i₁ : ΔCᵒᵖ ⥤ F(as)`. -/
@[expose] def cyclicOpToNonComm : CyclicCategoryᵒᵖ ⥤ NonCommSetCat :=
  cyclicOpEquiv.functor ⋙ cyclicToNonComm

@[simp] theorem cyclicOpToNonComm_obj (x : CyclicCategoryᵒᵖ) :
    cyclicOpToNonComm.obj x = NonCommSetCat.mk x.unop.len := rfl
theorem cyclicOpToNonComm_map_def {x y : CyclicCategoryᵒᵖ} (f : x ⟶ y) :
    cyclicOpToNonComm.map f = cyclicToNonComm.map (CyclicCategory.dualHom f.unop) := rfl

instance instFaithfulCyclicOpToNonComm : cyclicOpToNonComm.Faithful :=
  Functor.Faithful.comp cyclicOpEquiv.functor cyclicToNonComm

private lemma dualHom_ofSimplexHom_apply_zero {a b : SimplexCategory} (φ : a ⟶ b) :
    (ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom φ) :
      ParacyclicCategory.mk b.len ⟶ ParacyclicCategory.mk a.len) 0 = 0 := by
  rw [ParacyclicCategory.dualHom_apply, ParacyclicCategory.dualFun_eq_iff]
  have hneg : ParacyclicCategory.ofSimplexHom φ (-1 : ℤ) < 0 := by
    have hper := ParacyclicCategory.map_sub_len_succ (ParacyclicCategory.ofSimplexHom φ) (a.len : ℤ)
    have hne : (a.len : ℤ) - ((a.len : ℤ) + 1) = -1 := by ring
    change ParacyclicCategory.ofSimplexHom φ ((a.len : ℤ) - (a.len + 1 : ℤ)) =
        ParacyclicCategory.ofSimplexHom φ (a.len : ℤ) - (b.len + 1 : ℤ) at hper
    rw [hne] at hper
    have hb := ofSimplexHom_bounds φ (Fin.last a.len)
    have hfl : ((Fin.last a.len : Fin (a.len + 1)).val : ℤ) = a.len := rfl
    rw [hfl] at hb; linarith [hb.2]
  exact ⟨hneg, (ofSimplexHom_bounds φ 0).1⟩

private lemma zeroThreshold_dualHom_ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) :
    ParacyclicCategory.zeroThreshold
        (ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom φ)) =
      (φ.toOrderHom (Fin.last a.len)).val - b.len := by
  set p := ParacyclicCategory.ofSimplexHom φ
  have hm1 : p (-1 : ℤ) = (φ.toOrderHom (Fin.last a.len)).val - (b.len + 1 : ℤ) := by
    have hper := ParacyclicCategory.map_sub_len_succ p (a.len : ℤ)
    have hne : (a.len : ℤ) - ((a.len : ℤ) + 1) = -1 := by ring
    change p ((a.len : ℤ) - (a.len + 1 : ℤ)) = p (a.len : ℤ) - (b.len + 1 : ℤ) at hper
    rw [hne] at hper
    have ha := ParacyclicCategory.ofSimplexHom_coe_fin φ (Fin.last a.len)
    change p (a.len : ℤ) = (φ.toOrderHom (Fin.last a.len)).val at ha; rw [hper, ha]
  rw [ParacyclicCategory.zeroThreshold_eq_iff]
  constructor
  · rw [show (φ.toOrderHom (Fin.last a.len)).val - (b.len : ℤ) - 1 = p (-1 : ℤ) by rw [hm1]; ring]
    by_contra hge
    have hle : (0 : ℤ) ≤ ParacyclicCategory.dualHom p (p (-1 : ℤ)) := by omega
    have hlt2 := (ParacyclicCategory.dualHom_le_iff p (p (-1 : ℤ)) (-1 : ℤ)).mpr le_rfl
    omega
  · rw [show (φ.toOrderHom (Fin.last a.len)).val - (b.len : ℤ) = p (-1 : ℤ) + 1 by rw [hm1]; ring]
    by_contra hlt
    have h1 : ParacyclicCategory.dualHom p (p (-1 : ℤ) + 1) ≤ -1 := by omega
    rw [ParacyclicCategory.dualHom_le_iff] at h1; omega

private lemma cyclicShift_dual_ofSimplex {a b : SimplexCategory} (φ : a ⟶ b) :
    CyclicCategory.cyclicShift (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom φ)) =
      (ParacyclicCategory.zeroThreshold
        (ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom φ)) : ZMod (b.len + 1)) := by
  change CyclicCategory.cyclicShift
    (CyclicCategory.dualHom (CyclicCategory.mkHom (ParacyclicCategory.ofSimplexHom φ))) = _
  rw [CyclicCategory.dualHom_mk, CyclicCategory.cyclicShift_mk]

private lemma simplexPart_dual_ofSimplex {a b : SimplexCategory} (φ : a ⟶ b) :
    CyclicCategory.simplexPart (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom φ)) =
      ParacyclicCategory.simplexPart
        (ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom φ)) := by
  change CyclicCategory.simplexPart
    (CyclicCategory.dualHom (CyclicCategory.mkHom (ParacyclicCategory.ofSimplexHom φ))) = _
  rw [CyclicCategory.dualHom_mk, CyclicCategory.simplexPart_mk]

theorem cyclicToNonComm_dualHom_toCyclic_toFun_zero {a b : SimplexCategory} (φ : a ⟶ b) :
    (cyclicOpToNonComm.map (CyclicCategory.toCyclic.map φ).op).toFun 0 = 0 := by
  set q := ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom φ)
  have hz : ParacyclicCategory.zeroThreshold q = (φ.toOrderHom (Fin.last a.len)).val - b.len :=
    zeroThreshold_dualHom_ofSimplexHom φ
  have hz_neg_nonneg : 0 ≤ -ParacyclicCategory.zeroThreshold q := by
    have hlt := (φ.toOrderHom (Fin.last a.len)).isLt; omega
  change (cyclicToNonComm.map (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom φ))).toFun
      (0 : Fin (b.len + 1)) = (0 : Fin (a.len + 1))
  rw [cyclicToNonComm_map_def, NonCommSetCat.comp_toFun, Function.comp_apply,
    NonCommSetCat.ofPermHom_toFun, NonCommSetCat.ofSimplexHom_toFun, cycleSubPerm_apply,
    cyclicShift_dual_ofSimplex, simplexPart_dual_ofSimplex]
  have h0m : (0 - finOfZMod b.len (ParacyclicCategory.zeroThreshold q : ZMod (b.len + 1))) =
      finOfZMod b.len ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (b.len + 1)) := by
    rw [zero_sub, ← finOfZMod_neg, Int.cast_neg]
  rw [h0m, zmod_intCast_val_lt hz_neg_nonneg (by omega)]
  split_ifs with hlt
  · apply Fin.ext; rw [← Int.ofNat_inj]
    rw [ParacyclicCategory.coe_simplexPart_apply q ⟨(-ParacyclicCategory.zeroThreshold q).toNat, _⟩]
    have harg : (((-ParacyclicCategory.zeroThreshold q).toNat : ℕ) : ℤ) +
        ParacyclicCategory.zeroThreshold q = 0 := by
      rw [Int.ofNat_toNat, max_eq_left hz_neg_nonneg]; ring
    rw [harg]; exact dualHom_ofSimplexHom_apply_zero φ
  · exfalso; omega

@[simp] theorem cyclicOpToNonComm_map_toFun_zero {m n : ℕ}
    (f : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    (cyclicOpToNonComm.map f.op).toFun 0 = finOfZMod m (CyclicCategory.cyclicShift f) := by
  let k := CyclicCategory.cyclicShift f; let ψ := CyclicCategory.simplexPart f
  have hf : f = (CyclicCategory.τZMod m k).hom ≫ CyclicCategory.ofSimplexHom ψ :=
    CyclicCategory.eq_τZMod_comp_toCyclic f
  have hdual : CyclicCategory.dualHom f =
      CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ) ≫
        (CyclicCategory.τZMod m (-k)).hom := by
    conv_lhs => rw [hf]
    rw [CyclicCategory.dualHom_comp, CyclicCategory.τZMod_def, CyclicCategory.dualHom_τPow_hom,
      ← CyclicCategory.τZMod_intCast, Int.cast_neg, ZMod.intCast_zmod_cast]
  have h0 : (cyclicToNonComm.map (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ))).toFun
      (0 : Fin (n + 1)) = (0 : Fin (m + 1)) := by
    have h0' := cyclicToNonComm_dualHom_toCyclic_toFun_zero ψ
    rwa [cyclicOpToNonComm_map_def, Quiver.Hom.unop_op, CyclicCategory.toCyclic_map_def] at h0'
  have hcomp : (cyclicOpToNonComm.map f.op).toFun 0 =
      cycleSubPerm m (-k) ((cyclicToNonComm.map
        (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ))).toFun (0 : Fin (n + 1))) := by
    rw [cyclicOpToNonComm_map_def, Quiver.Hom.unop_op, hdual, cyclicToNonComm.map_comp,
      cyclicToNonComm_map_τZMod]; rfl
  rw [hcomp, h0]; change cycleSubPerm m (-k) 0 = finOfZMod m k
  rw [cycleSubPerm_apply, zero_sub, ← finOfZMod_neg, neg_neg]

theorem cyclicOpToNonComm_map_toFun_zero_eq_zero_iff {m n : ℕ}
    (f : CyclicCategory.mk m ⟶ CyclicCategory.mk n) :
    (cyclicOpToNonComm.map f.op).toFun 0 = 0 ↔ CyclicCategory.cyclicShift f = 0 := by
  rw [cyclicOpToNonComm_map_toFun_zero]
  exact ⟨fun h => ZMod.val_injective (m + 1) (by simpa using congrArg Fin.val h),
    fun h => by rw [h, finOfZMod_zero]; rfl⟩

/-- The Pirashvili--Richter faithful inclusion `i₂ : Δᵒᵖ ⥤ Γ(as)`. -/
@[expose] def simplexOpToBasedNonComm : SimplexCategoryᵒᵖ ⥤ BasedNonCommSetCat where
  obj a := BasedNonCommSetCat.mk a.unop.len
  map {a b} f :=
    { val := cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom f.unop).op
      zero_eq := (cyclicOpToNonComm_map_toFun_zero_eq_zero_iff
          (CyclicCategory.ofSimplexHom f.unop)).mpr (by
        have := CyclicCategory.cyclicShift_τZMod_comp_toCyclic (0 : ZMod (b.unop.len + 1)) f.unop
        simpa [CyclicCategory.toCyclic_map_def] using this) }
  map_id a := BasedNonCommSetCat.Hom.ext (by
    rw [BasedNonCommSetCat.id_val]
    change cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom (𝟙 a.unop)).op = 𝟙 _
    rw [CyclicCategory.ofSimplexHom_id, op_id, Functor.map_id])
  map_comp {a b c} f g := BasedNonCommSetCat.Hom.ext (by
    rw [BasedNonCommSetCat.comp_val]
    change cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom (g.unop ≫ f.unop)).op =
      cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom f.unop).op ≫
        cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom g.unop).op
    rw [CyclicCategory.ofSimplexHom_comp, op_comp, Functor.map_comp])

@[simp] theorem simplexOpToBasedNonComm_obj (a : SimplexCategoryᵒᵖ) :
    simplexOpToBasedNonComm.obj a = BasedNonCommSetCat.mk a.unop.len := rfl

theorem simplexOpToBasedNonComm_comp_basedToNonComm :
    simplexOpToBasedNonComm ⋙ BasedNonCommSetCat.basedToNonComm =
      CyclicCategory.toCyclic.op ⋙ cyclicOpToNonComm :=
  Functor.ext (fun _ => rfl) fun {a b} f => by
    change cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom f.unop).op =
      eqToHom rfl ≫ cyclicOpToNonComm.map (CyclicCategory.toCyclic.map f.unop).op ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

instance instFaithfulSimplexOpToBasedNonComm : simplexOpToBasedNonComm.Faithful where
  map_injective h := Quiver.Hom.unop_inj (CyclicCategory.toCyclic.map_injective
    (Quiver.Hom.op_inj (cyclicOpToNonComm.map_injective (congrArg BasedNonCommSetCat.Hom.val h))))

end DualEmbeddings

/-! ### 3. Pirashvili--Richter Factorizations `Γ(as) = Δᵒᵖ ∘ S⁺` and `F(as) = ΔCᵒᵖ ∘ S⁺` -/

section Factorizations

private noncomputable def propFilter {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun _ => Classical.propDecidable _) s
private lemma mem_propFilter {α : Type*} (s : Finset α) (p : α → Prop) (x : α) :
    x ∈ propFilter s p ↔ x ∈ s ∧ p x := by simp [propFilter]
private noncomputable def fiberCount {n m : ℕ}
    (u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) (i : Fin (m + 1)) : ℕ :=
  (propFilter Finset.univ fun j : Fin (n + 1) => u.toFun j = i).card
private noncomputable def fiberZeroBefore {n m : ℕ}
    (u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) : ℕ :=
  (propFilter Finset.univ fun j : Fin (n + 1) => u.toFun j = 0 ∧ u.lt j 0).card
private noncomputable def fiberZeroAfter {n m : ℕ}
    (u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) : ℕ :=
  (propFilter Finset.univ fun j : Fin (n + 1) => u.toFun j = 0 ∧ u.lt 0 j).card
private lemma fiberZero_partition {n m : ℕ} (u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m)
    (hu0 : u.toFun 0 = 0) : fiberCount u 0 = fiberZeroBefore u + 1 + fiberZeroAfter u := by
  let S := propFilter Finset.univ fun j : Fin (n + 1) => u.toFun j = 0
  let Sb := propFilter Finset.univ fun j : Fin (n + 1) => u.toFun j = 0 ∧ u.lt j 0
  let Sa := propFilter Finset.univ fun j : Fin (n + 1) => u.toFun j = 0 ∧ u.lt 0 j
  have hS : S = insert 0 (Sb ∪ Sa) := by
    ext j; simp only [S, Sb, Sa, Finset.mem_insert, Finset.mem_union, mem_propFilter,
      Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · rcases u.lt_total (hj.trans hu0.symm) h0 with h | h
        · exact Or.inr (Or.inl ⟨hj, h⟩)
        · exact Or.inr (Or.inr ⟨hj, h⟩)
    · rintro (rfl | ⟨hj, _⟩ | ⟨hj, _⟩) <;> assumption
  have hdisj : Disjoint Sb Sa := Finset.disjoint_left.mpr fun j h1 h2 => by
    rw [mem_propFilter] at h1 h2; exact u.lt_irrefl j (u.lt_trans h1.2.2 h2.2.2)
  have hnot0 : (0 : Fin (n + 1)) ∉ Sb ∪ Sa := by
    rw [Finset.mem_union, mem_propFilter, mem_propFilter]
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact u.lt_irrefl 0 h
  change S.card = Sb.card + 1 + Sa.card
  rw [hS, Finset.card_insert_of_notMem hnot0, Finset.card_union_of_disjoint hdisj]; omega
private lemma sum_fiberCount {n m : ℕ} (u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) :
    (∑ i : Fin (m + 1), fiberCount u i) = n + 1 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := u.toFun) (fun _ _ => Finset.mem_univ _)
  have hcongr (i : Fin (m + 1)) :
      (Finset.univ.filter fun j : Fin (n + 1) => u.toFun j = i).card = fiberCount u i := by
    congr 1; ext j; simp [mem_propFilter]
  simp only [Finset.card_fin] at h
  calc (∑ i : Fin (m + 1), fiberCount u i)
      = ∑ i : Fin (m + 1), (Finset.univ.filter fun j : Fin (n + 1) => u.toFun j = i).card :=
          Finset.sum_congr rfl fun i _ => (hcongr i).symm
    _ = n + 1 := h.symm

private lemma dualSimplex_neg_threshold {m n : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    let q := ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom ψ)
    finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) =
      -finOfZMod n ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (n + 1)) ∧
    (finOfZMod n ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (n + 1))).val =
      (-ParacyclicCategory.zeroThreshold q).toNat ∧
    ((-ParacyclicCategory.zeroThreshold q).toNat : ℤ) =
      n - (ψ.toOrderHom (Fin.last m)).val := by
  intro q
  have hz : ParacyclicCategory.zeroThreshold q = (ψ.toOrderHom (Fin.last m)).val - n :=
    zeroThreshold_dualHom_ofSimplexHom ψ
  have hlast : (ψ.toOrderHom (Fin.last m)).val < n + 1 := (ψ.toOrderHom (Fin.last m)).isLt
  have hnn : 0 ≤ -ParacyclicCategory.zeroThreshold q := by omega
  refine ⟨by rw [← finOfZMod_neg, Int.cast_neg, neg_neg], ?_, ?_⟩
  · rw [zmod_intCast_val_lt hnn (by omega)]; split_ifs <;> [rfl; omega]
  · rw [Int.ofNat_toNat, max_eq_left hnn, hz]; ring

private lemma dualSimplex_eval_eq {m n : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 1)) :
    (cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op).toFun j =
      if hj : j.val ≤ (ψ.toOrderHom (Fin.last m)).val then
        ⟨(ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom ψ) (j.val : ℤ)).toNat, by
          have hm : ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom ψ) (j.val : ℤ) ≤
              m := by
            rw [ParacyclicCategory.dualHom_le_iff]
            have hf : ParacyclicCategory.ofSimplexHom ψ (m : ℤ) =
                (ψ.toOrderHom (Fin.last m)).val := by
              simpa [Fin.val_last] using ofSimplexHom_coe_fin_nat ψ (Fin.last m)
            change (j.val : ℤ) ≤ ParacyclicCategory.ofSimplexHom ψ (m : ℤ)
            rw [hf]; exact_mod_cast hj
          have hm_len : (cyclicOpToNonComm.obj (op (CyclicCategory.mk ⦋m⦌.len))).len = m := rfl
          omega⟩
      else 0 := by
  set p := ParacyclicCategory.ofSimplexHom ψ; set q := ParacyclicCategory.dualHom p
  have hz : ParacyclicCategory.zeroThreshold q = (ψ.toOrderHom (Fin.last m)).val - n :=
    zeroThreshold_dualHom_ofSimplexHom ψ
  have hlast : (ψ.toOrderHom (Fin.last m)).val < n + 1 := (ψ.toOrderHom (Fin.last m)).isLt
  have hjlt : j.val < n + 1 := j.isLt
  have hnt_eq : (-ParacyclicCategory.zeroThreshold q).toNat =
      n - (ψ.toOrderHom (Fin.last m)).val := by
    have h := (dualSimplex_neg_threshold ψ).2.2
    change ((-ParacyclicCategory.zeroThreshold q).toNat : ℤ) = _ at h; omega
  obtain ⟨hfZ, hneg_val, hnt⟩ := dualSimplex_neg_threshold ψ
  change finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) = _ at hfZ
  change (finOfZMod n ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (n + 1))).val =
    (-ParacyclicCategory.zeroThreshold q).toNat at hneg_val
  change ((-ParacyclicCategory.zeroThreshold q).toNat : ℤ) =
    n - (ψ.toOrderHom (Fin.last m)).val at hnt
  rw [cyclicOpToNonComm_map_def, Quiver.Hom.unop_op, cyclicToNonComm_map_def]
  change (NonCommSetCat.ofSimplexHom
      (CyclicCategory.simplexPart (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ)))).toFun
    (cycleSubPerm n
      (CyclicCategory.cyclicShift (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ))) j) = _
  rw [NonCommSetCat.ofSimplexHom_toFun, cycleSubPerm_apply,
    cyclicShift_dual_ofSimplex, simplexPart_dual_ofSimplex, hfZ, sub_neg_eq_add]
  apply Fin.ext; rw [← Int.ofNat_inj, ParacyclicCategory.coe_simplexPart_apply q]
  split_ifs with hj
  · have hsum_lt : j.val + (-ParacyclicCategory.zeroThreshold q).toNat < n + 1 := by omega
    have hval :
        ((j + finOfZMod n ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (n + 1))).val : ℤ) =
          j.val - ParacyclicCategory.zeroThreshold q := by
      rw [Fin.val_add, hneg_val, Nat.mod_eq_of_lt hsum_lt, Nat.cast_add, hnt, hz]; ring
    rw [hval, show (j.val : ℤ) - ParacyclicCategory.zeroThreshold q +
        ParacyclicCategory.zeroThreshold q = j.val by ring]
    have hq0 : q 0 = 0 := dualHom_ofSimplexHom_apply_zero ψ
    exact (Int.toNat_of_nonneg (hq0 ▸ q.toOrderHom.monotone (Nat.cast_nonneg _))).symm
  · have hsum_ge : n + 1 ≤ j.val + (-ParacyclicCategory.zeroThreshold q).toNat := by omega
    have hsum_lt : j.val + (-ParacyclicCategory.zeroThreshold q).toNat < 2 * (n + 1) := by omega
    have hval :
        ((j + finOfZMod n ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (n + 1))).val : ℤ) =
          j.val - ParacyclicCategory.zeroThreshold q - (n + 1) := by
      rw [Fin.val_add, hneg_val, Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hval, show (j.val : ℤ) - ParacyclicCategory.zeroThreshold q - (n + 1) +
        ParacyclicCategory.zeroThreshold q = (j.val : ℤ) - (n + 1) by ring,
      ParacyclicCategory.dualHom_apply, ParacyclicCategory.dualFun_eq_iff]
    have hm1 : p (-1 : ℤ) = (ψ.toOrderHom (Fin.last m)).val - (n + 1 : ℤ) := by
      have hper := ParacyclicCategory.map_sub_len_succ p (m : ℤ)
      have hne : (m : ℤ) - ((m : ℤ) + 1) = -1 := by ring
      change p ((m : ℤ) - (m + 1 : ℤ)) = p (m : ℤ) - (n + 1 : ℤ) at hper
      rw [hne] at hper
      have hm_coe : p (m : ℤ) = (ψ.toOrderHom (Fin.last m)).val := by
        simpa [Fin.val_last] using ofSimplexHom_coe_fin_nat ψ (Fin.last m)
      rw [hper, hm_coe]
    have h0 : p (0 : ℤ) = (ψ.toOrderHom 0).val := ofSimplexHom_coe_fin_nat ψ 0
    change p (-1 : ℤ) < (j.val : ℤ) - (n + 1 : ℤ) ∧ (j.val : ℤ) - (n + 1 : ℤ) ≤ p (0 : ℤ)
    rw [hm1, h0]; omega

private lemma dualSimplex_lt_zero_iff {m n : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 1)) :
    let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
      cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op
    (v.toFun j = 0 ∧ v.lt j 0) ↔ (ψ.toOrderHom (Fin.last m)).val < j.val := by
  intro v
  set q := ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom ψ)
  have hlast_lt : (ψ.toOrderHom (Fin.last m)).val < n + 1 := (ψ.toOrderHom (Fin.last m)).isLt
  have hjlt : j.val < n + 1 := j.isLt
  have hv0 : v.toFun 0 = 0 := cyclicToNonComm_dualHom_toCyclic_toFun_zero ψ
  obtain ⟨hfZ, hneg_val, hnt⟩ := dualSimplex_neg_threshold ψ
  change finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) = _ at hfZ
  change (finOfZMod n ((-ParacyclicCategory.zeroThreshold q : ℤ) : ZMod (n + 1))).val =
    (-ParacyclicCategory.zeroThreshold q).toNat at hneg_val
  change ((-ParacyclicCategory.zeroThreshold q).toNat : ℤ) =
    n - (ψ.toOrderHom (Fin.last m)).val at hnt
  have hnt_eq : (-ParacyclicCategory.zeroThreshold q).toNat =
      n - (ψ.toOrderHom (Fin.last m)).val := by omega
  have hzero_val :
      (0 - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1))).val =
        (-ParacyclicCategory.zeroThreshold q).toNat := by
    rw [hfZ, zero_sub, neg_neg, hneg_val]
  have hvdef : v =
      NonCommSetCat.ofPermHom (cycleSubPerm n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1))) ≫
        NonCommSetCat.ofSimplexHom (ParacyclicCategory.simplexPart q) := by
    change cyclicToNonComm.map (CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ)) = _
    rw [cyclicToNonComm_map_def, cyclicShift_dual_ofSimplex, simplexPart_dual_ofSimplex]
  have hlt_eq : v.lt j 0 ↔
      j - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) <
        0 - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) := by
    constructor
    · intro hlt; rw [hvdef, ofPerm_comp_ofSimplex_lt] at hlt; exact hlt.2
    · intro hlt; by_cases h0j : v.toFun j = 0
      · have hfun_eq : (ParacyclicCategory.simplexPart q).toOrderHom
            (j - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1))) =
            (ParacyclicCategory.simplexPart q).toOrderHom
            (0 - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1))) := by
          have hjf := congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m => u.toFun j) hvdef
          have h0f := congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m => u.toFun 0) hvdef
          change v.toFun j = (ParacyclicCategory.simplexPart q).toOrderHom
              (j - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1))) at hjf
          change v.toFun 0 = (ParacyclicCategory.simplexPart q).toOrderHom
              (0 - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1))) at h0f
          rw [← hjf, ← h0f, h0j, hv0]
        rw [hvdef, ofPerm_comp_ofSimplex_lt]; exact ⟨hfun_eq, hlt⟩
      · exfalso
        have hvj : v.toFun j = _ := dualSimplex_eval_eq ψ j
        rw [hvj] at h0j; split_ifs at h0j with hj
        · rw [Fin.lt_def, hzero_val, hfZ, sub_neg_eq_add, Fin.val_add, hneg_val] at hlt
          have hsum_lt : j.val + (-ParacyclicCategory.zeroThreshold q).toNat < n + 1 := by omega
          rw [Nat.mod_eq_of_lt hsum_lt] at hlt; omega
        · exact h0j rfl
  have hvj : (ψ.toOrderHom (Fin.last m)).val < j.val ↔
      j - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) <
        0 - finOfZMod n (ParacyclicCategory.zeroThreshold q : ZMod (n + 1)) := by
    rw [Fin.lt_def, hzero_val, hfZ, sub_neg_eq_add, Fin.val_add, hneg_val]
    by_cases hj : (ψ.toOrderHom (Fin.last m)).val < j.val
    · have hsum_ge : n + 1 ≤ j.val + (-ParacyclicCategory.zeroThreshold q).toNat := by omega
      rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt (by omega)]; simp only [hj, true_iff]; omega
    · have hsum_lt : j.val + (-ParacyclicCategory.zeroThreshold q).toNat < n + 1 := by omega
      rw [Nat.mod_eq_of_lt hsum_lt]; simp only [hj, false_iff]; omega
  constructor
  · rintro ⟨_, hlt⟩; exact hvj.mpr (hlt_eq.mp hlt)
  · intro hj
    have hv0j : v.toFun j = 0 := by
      have hvj : v.toFun j = _ := dualSimplex_eval_eq ψ j
      rw [hvj]; split_ifs with hle <;> [omega; rfl]
    exact ⟨hv0j, hlt_eq.mpr (hvj.mp hj)⟩

private lemma dualSimplex_fiber_iff {m n : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op).toFun j = i ↔
      if _hi : i = 0 then j.val ≤ (ψ.toOrderHom 0).val ∨ (ψ.toOrderHom (Fin.last m)).val < j.val
      else (ψ.toOrderHom ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val < j.val ∧
        j.val ≤ (ψ.toOrderHom i).val := by
  let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
    cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op
  set q := ParacyclicCategory.dualHom (ParacyclicCategory.ofSimplexHom ψ)
  have hev := congrArg Fin.val (dualSimplex_eval_eq ψ j)
  change (v.toFun j).val = _ at hev
  have h0 : 0 ≤ q (j.val : ℤ) := by
    rw [← dualHom_ofSimplexHom_apply_zero ψ]
    exact q.toOrderHom.monotone (Nat.cast_nonneg _)
  change v.toFun j = i ↔ _; rw [Fin.ext_iff, hev]
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceDIte, Fin.val_zero]
    split_ifs with hj
    · rw [Fin.val_mk, Int.toNat_eq_zero]
      have hqle : q (j.val : ℤ) ≤ 0 ↔ (j.val : ℤ) ≤ (ψ.toOrderHom 0).val := by
        rw [ParacyclicCategory.dualHom_le_iff]
        have hf0 : ((0 : Fin (m + 1)).val : ℤ) = 0 := rfl
        rw [← hf0, ofSimplexHom_coe_fin_nat ψ 0]
      constructor
      · intro h; exact Or.inl (by exact_mod_cast hqle.mp h)
      · rintro (h | h)
        · exact hqle.mpr (by exact_mod_cast h)
        · exact absurd (le_trans hj (ψ.toOrderHom.monotone (Fin.le_last _))) (not_le_of_gt h)
    · simp only [Fin.val_zero, true_iff]; exact Or.inr (by omega)
  · simp only [hi, ↓reduceDIte]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hq_eq : q (j.val : ℤ) = (i.val : ℤ) ↔
        (ψ.toOrderHom ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val < j.val ∧
          j.val ≤ (ψ.toOrderHom i).val := by
      rw [ParacyclicCategory.dualHom_apply, ParacyclicCategory.dualFun_eq_iff]
      have hsub : ((i.val : ℤ) - 1) =
          ((⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :
            Fin (m + 1)).val : ℤ) := by simp only; omega
      rw [hsub, ofSimplexHom_coe_fin_nat, ofSimplexHom_coe_fin_nat]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
        fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
    split_ifs with hj
    · rw [Fin.val_mk]
      exact ⟨fun h => hq_eq.mp (by
          change (q (j.val : ℤ)).toNat = i.val at h
          rw [← Int.ofNat_inj, Int.toNat_of_nonneg h0] at h; exact h),
        fun h => by
          change (q (j.val : ℤ)).toNat = i.val; rw [hq_eq.mpr h]; exact Int.toNat_natCast _⟩
    · rw [Fin.val_zero]; constructor
      · intro h; exact absurd h.symm (Fin.val_ne_of_ne hi)
      · rintro ⟨_, h2⟩; exact absurd (le_trans h2 (ψ.toOrderHom.monotone (Fin.le_last _))) hj

private lemma dualSimplex_fiberCount {m n : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    fiberCount (cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op) i =
      if _hi : i = 0 then (ψ.toOrderHom 0).val + 1 + (n - (ψ.toOrderHom (Fin.last m)).val)
      else (ψ.toOrderHom i).val -
        (ψ.toOrderHom ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val := by
  let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
    cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op
  change (propFilter Finset.univ fun j : Fin (n + 1) => v.toFun j = i).card = _
  have hflt : (propFilter Finset.univ fun j : Fin (n + 1) => v.toFun j = i) =
      propFilter Finset.univ fun j : Fin (n + 1) =>
        if hi : i = 0 then j.val ≤ (ψ.toOrderHom 0).val ∨ (ψ.toOrderHom (Fin.last m)).val < j.val
        else (ψ.toOrderHom ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val < j.val ∧
          j.val ≤ (ψ.toOrderHom i).val := by
    ext j; simp only [mem_propFilter, Finset.mem_univ, true_and]; exact dualSimplex_fiber_iff ψ i j
  rw [hflt]
  split_ifs with hi
  · let S1 := Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ (ψ.toOrderHom 0).val
    let S2 := Finset.univ.filter fun j : Fin (n + 1) => (ψ.toOrderHom (Fin.last m)).val < j.val
    have hU : (propFilter Finset.univ fun j : Fin (n + 1) =>
        j.val ≤ (ψ.toOrderHom 0).val ∨ (ψ.toOrderHom (Fin.last m)).val < j.val) = S1 ∪ S2 := by
      ext j; simp [S1, S2, mem_propFilter]
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun j h1 h2 => by
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hm := Fin.le_iff_val_le_val.mp (ψ.toOrderHom.monotone (Fin.zero_le (Fin.last m))); omega
    have h0_lt : (ψ.toOrderHom 0).val < n + 1 := (ψ.toOrderHom 0).isLt
    have hS1 : S1 = (Finset.range ((ψ.toOrderHom 0).val + 1)).attachFin (fun k hk => by
        rw [Finset.mem_range] at hk; omega) := by
      ext j; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]; omega
    have hS2 : S2 = (Finset.Ico ((ψ.toOrderHom (Fin.last m)).val + 1) (n + 1)).attachFin
        (fun k hk => (Finset.mem_Ico.mp hk).2) := by
      ext j; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_Ico]; exact ⟨fun h => ⟨h, j.isLt⟩, fun h => h.1⟩
    have hlast_lt : (ψ.toOrderHom (Fin.last m)).val < n + 1 := (ψ.toOrderHom (Fin.last m)).isLt
    rw [hU, Finset.card_union_of_disjoint hdisj, hS1, hS2, Finset.card_attachFin,
      Finset.card_attachFin, Finset.card_range, Nat.card_Ico]; omega
  · have hi_lt : (ψ.toOrderHom i).val < n + 1 := (ψ.toOrderHom i).isLt
    let T := (Finset.Ioc (ψ.toOrderHom
        ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val
        (ψ.toOrderHom i).val).attachFin (fun _ hk =>
          Nat.lt_of_le_of_lt (Finset.mem_Ioc.mp hk).2 hi_lt)
    have hT : (propFilter Finset.univ fun j : Fin (n + 1) =>
        (ψ.toOrderHom ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val < j.val ∧
          j.val ≤ (ψ.toOrderHom i).val) = T := by
      ext j; simp only [T, mem_propFilter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_Ioc]
    rw [hT, Finset.card_attachFin, Nat.card_Ioc]

private noncomputable def gammaSimplex {n m : ℕ}
    (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i =>
        ⟨fiberZeroAfter u.val + ∑ r : Fin (m + 1) with 0 < r.val ∧ r ≤ i, fiberCount u.val r, by
          have hpart := fiberZero_partition u.val u.zero_eq
          have hmem0 : (0 : Fin (m + 1)) ∉
              Finset.univ.filter fun r : Fin (m + 1) => 0 < r.val ∧ r ≤ i := by simp
          have hle : fiberCount u.val 0 +
              ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => 0 < r.val ∧ r ≤ i),
                fiberCount u.val r ≤ ∑ r : Fin (m + 1), fiberCount u.val r := by
            rw [← Finset.sum_insert hmem0]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have hsum := sum_fiberCount u.val
          dsimp only [NonCommSetCat.len_mk] at hsum; omega⟩
      monotone' := fun i₁ i₂ hle => Fin.le_iff_val_le_val.mpr (Nat.add_le_add_left
        (Finset.sum_le_sum_of_subset fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨hr.1, le_trans hr.2 hle⟩) _) }

private lemma gammaSimplex_zero {n m : ℕ}
    (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m) :
    ((gammaSimplex u).toOrderHom 0).val = fiberZeroAfter u.val := by
  have hemp : (Finset.univ.filter fun r : Fin (m + 1) => 0 < r.val ∧ r ≤ 0) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; have h2' := Fin.le_iff_val_le_val.mp h2; simp only [Fin.val_zero] at h2'; omega
  change fiberZeroAfter u.val + ∑ r ∈ _, fiberCount u.val r = _
  rw [hemp, Finset.sum_empty, add_zero]

private lemma gammaSimplex_last {n m : ℕ}
    (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m) :
    ((gammaSimplex u).toOrderHom (Fin.last m)).val = n - fiberZeroBefore u.val := by
  let S := Finset.univ.filter fun r : Fin (m + 1) => 0 < r.val ∧ r ≤ Fin.last m
  have hall : insert (0 : Fin (m + 1)) S = Finset.univ := by
    ext r; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : r = 0
    · exact Or.inl h0
    · exact Or.inr ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0), Fin.le_last r⟩
  have hmem0 : (0 : Fin (m + 1)) ∉ S := by simp [S]
  have hsum : fiberCount u.val 0 + ∑ r ∈ S, fiberCount u.val r = n + 1 := by
    rw [← Finset.sum_insert hmem0, hall]; exact sum_fiberCount u.val
  have hpart := fiberZero_partition u.val u.zero_eq
  have hsum0 : fiberCount u.val 0 ≤ n + 1 := by
    rw [← sum_fiberCount u.val]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hsum' : fiberZeroBefore u.val + 1 + fiberZeroAfter u.val +
      ∑ r ∈ S, fiberCount u.val r = n + 1 := by rw [← hpart]; exact hsum
  change fiberZeroAfter u.val + ∑ r ∈ S, fiberCount u.val r = n - fiberZeroBefore u.val
  omega

private lemma gammaSimplex_step {n m : ℕ} (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m)
    (i : Fin (m + 1)) (hi : i ≠ 0) :
    ((gammaSimplex u).toOrderHom i).val -
        ((gammaSimplex u).toOrderHom
          ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val = fiberCount u.val i := by
  let S₁ := Finset.univ.filter fun r : Fin (m + 1) =>
    0 < r.val ∧ r ≤ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let S₂ := Finset.univ.filter fun r : Fin (m + 1) => 0 < r.val ∧ r ≤ i
  have hpos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
  have hS : S₂ = insert i S₁ := by
    ext r; simp only [S₂, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr0, hri⟩
      by_cases heq : r = i
      · exact Or.inl heq
      · exact Or.inr ⟨hr0, Fin.le_iff_val_le_val.mpr
          (Nat.le_sub_one_of_lt (Fin.lt_def.mp (lt_of_le_of_ne hri heq)))⟩
    · rintro (rfl | ⟨hr0, hri⟩)
      · exact ⟨hpos, le_rfl⟩
      · exact ⟨hr0, le_trans hri (Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _))⟩
  have hnot : i ∉ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
  change (fiberZeroAfter u.val + ∑ r ∈ S₂, fiberCount u.val r) -
      (fiberZeroAfter u.val + ∑ r ∈ S₁, fiberCount u.val r) = fiberCount u.val i
  rw [hS, Finset.sum_insert hnot]; omega

private lemma fasPerm_lt_iff {n m : ℕ} (f : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m)
    (a b : Fin (n + 1)) :
    NonCommSetCat.fasPerm f a < NonCommSetCat.fasPerm f b ↔
      f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b) := by
  have hs1 : NonCommSetCat.ofPermHom (NonCommSetCat.fasPerm f) ≫
      NonCommSetCat.ofSimplexHom (NonCommSetCat.fasSimplex f) = f :=
    (NonCommSetCat.fas_eq_factor f).symm
  have hfn (x : Fin (n + 1)) :
      (NonCommSetCat.fasSimplex f).toOrderHom (NonCommSetCat.fasPerm f x) = f.toFun x :=
    congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m => u.toFun x) hs1
  constructor
  · intro hlt; by_contra hnot
    rcases eq_or_ne a b with rfl | hne
    · exact lt_irrefl _ hlt
    · rcases lt_trichotomy (f.toFun a) (f.toFun b) with hltf | heqf | hgtf
      · exact hnot (Or.inl hltf)
      · rcases f.lt_total heqf hne with ha | hb
        · exact hnot (Or.inr ⟨heqf, ha⟩)
        · have hcomp := congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m => u.lt b a) hs1
          rw [ofPerm_comp_ofSimplex_lt] at hcomp; exact lt_asymm hlt (hcomp.mpr hb).2
      · have hmono := (NonCommSetCat.fasSimplex f).toOrderHom.monotone hlt.le
        rw [hfn a, hfn b] at hmono; exact absurd hgtf (not_lt_of_ge hmono)
  · rintro (hltf | ⟨heqf, hlt⟩)
    · by_contra hge; rw [not_lt] at hge
      have hmono := (NonCommSetCat.fasSimplex f).toOrderHom.monotone hge
      rw [hfn a, hfn b] at hmono; exact absurd hltf (not_lt_of_ge hmono)
    · have hcomp := congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m => u.lt a b) hs1
      rw [ofPerm_comp_ofSimplex_lt] at hcomp; exact (hcomp.mpr hlt).2

private lemma fasPerm_zero_val {n m : ℕ} (f : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m)
    (hf0 : f.toFun 0 = 0) :
    (NonCommSetCat.fasPerm f 0).val = fiberZeroBefore f := by
  have hsub (j : Fin (n + 1)) :
      NonCommSetCat.fasPerm f j < NonCommSetCat.fasPerm f 0 ↔ f.toFun j = 0 ∧ f.lt j 0 := by
    rw [fasPerm_lt_iff f j 0, hf0]; simp only [Fin.not_lt_zero, false_or]
  have hflt : (propFilter Finset.univ fun j : Fin (n + 1) => f.toFun j = 0 ∧ f.lt j 0) =
      (Finset.univ.filter fun x : Fin (n + 1) => x < NonCommSetCat.fasPerm f 0).map
        (NonCommSetCat.fasPerm f).symm.toEmbedding := by
    ext j; simp only [mem_propFilter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_filter]
    exact ⟨fun hj => ⟨_, (hsub j).mpr hj, (NonCommSetCat.fasPerm f).symm_apply_apply _⟩,
      fun ⟨x, hx, h⟩ => (hsub _).mp (h ▸ by simpa using hx)⟩
  have hfin : (Finset.univ.filter fun x : Fin (n + 1) => x < NonCommSetCat.fasPerm f 0) =
      (Finset.range (NonCommSetCat.fasPerm f 0).val).attachFin (fun k hk =>
        Nat.lt_trans (Finset.mem_range.mp hk) (NonCommSetCat.fasPerm f 0).isLt) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
      Finset.mem_range]; rfl
  dsimp only [fiberZeroBefore]
  rw [hflt, Finset.card_map, hfin, Finset.card_attachFin, Finset.card_range]

private lemma fasSimplex_fiber_card {n m : ℕ} (f : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m)
    (i : Fin (m + 1)) :
    (propFilter Finset.univ fun x : Fin (n + 1) =>
      (NonCommSetCat.fasSimplex f).toOrderHom x = i).card = fiberCount f i := by
  have hs1 : NonCommSetCat.ofPermHom (NonCommSetCat.fasPerm f) ≫
      NonCommSetCat.ofSimplexHom (NonCommSetCat.fasSimplex f) = f :=
    (NonCommSetCat.fas_eq_factor f).symm
  have heq : (propFilter Finset.univ fun j : Fin (n + 1) => f.toFun j = i) =
      (propFilter Finset.univ fun x : Fin (n + 1) =>
        (NonCommSetCat.fasSimplex f).toOrderHom x = i).map
          (NonCommSetCat.fasPerm f).symm.toEmbedding := by
    ext j; simp only [mem_propFilter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hj; refine ⟨NonCommSetCat.fasPerm f j, ?_, (NonCommSetCat.fasPerm f).symm_apply_apply j⟩
      have h := congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m => u.toFun j) hs1
      change (NonCommSetCat.fasSimplex f).toOrderHom (NonCommSetCat.fasPerm f j) = f.toFun j at h
      rw [h, hj]
    · rintro ⟨x, hx, rfl⟩
      have h := congrArg (fun u : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m =>
        u.toFun ((NonCommSetCat.fasPerm f).symm x)) hs1
      simp only [NonCommSetCat.comp_toFun, Function.comp_apply, NonCommSetCat.ofPermHom_toFun,
        Equiv.apply_symm_apply, NonCommSetCat.ofSimplexHom_toFun] at h
      rw [← h, hx]
  dsimp only [fiberCount]; rw [heq, Finset.card_map]

private lemma monotone_fin_eq_of_fiber_card {n m : ℕ} (φ₁ φ₂ : ⦋n⦌ ⟶ ⦋m⦌)
    (hc : ∀ i : Fin (m + 1),
      (propFilter Finset.univ fun x : Fin (n + 1) => φ₁.toOrderHom x = i).card =
        (propFilter Finset.univ fun x : Fin (n + 1) => φ₂.toOrderHom x = i).card) :
    φ₁ = φ₂ := by
  ext1; apply OrderHom.ext; funext x; by_contra hne
  wlog hlt : φ₁.toOrderHom x < φ₂.toOrderHom x with H
  · exact H φ₂ φ₁ (fun i => (hc i).symm) x (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  set k := φ₁.toOrderHom x
  let S₁ := Finset.univ.filter fun y : Fin (n + 1) => φ₁.toOrderHom y ≤ k
  let S₂ := Finset.univ.filter fun y : Fin (n + 1) => φ₂.toOrderHom y ≤ k
  have hS_card (ψ : ⦋n⦌ ⟶ ⦋m⦌) :
      (Finset.univ.filter fun y : Fin (n + 1) => ψ.toOrderHom y ≤ k).card =
        ∑ i ∈ Finset.univ.filter (· ≤ k),
          (propFilter Finset.univ fun y : Fin (n + 1) => ψ.toOrderHom y = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp [mem_propFilter]
    · intro i₁ _ i₂ _ hne'; exact Finset.disjoint_left.mpr fun y h1 h2 => by
        rw [mem_propFilter] at h1 h2; exact hne' (h1.2.symm.trans h2.2)
  have hcard_eq : S₁.card = S₂.card := by
    rw [hS_card φ₁, hS_card φ₂]; exact Finset.sum_congr rfl fun i _ => hc i
  have hx1 : x ∈ S₁ := by simp [S₁, k]
  have hx2 : x ∉ S₂ := by simp [S₂, k, not_le_of_gt hlt]
  have hS₂_sub : S₂ ⊆ S₁ := fun y hy => by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_cases hyx : y ≤ x
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, k]
      exact φ₁.toOrderHom.monotone hyx
    · rw [not_le] at hyx
      exact absurd hlt (not_lt_of_ge (le_trans (φ₂.toOrderHom.monotone hyx.le) hy))
  exact absurd hcard_eq (ne_of_gt (Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hS₂_sub, fun h => hx2 (h ▸ hx1)⟩)))

private noncomputable def gammaPerm {n m : ℕ}
    (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m) : SymmetricPosSubgroup n :=
  let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
    cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom (gammaSimplex u)).op
  ⟨(NonCommSetCat.fasPerm v)⁻¹ * NonCommSetCat.fasPerm u.val, by
    rw [mem_symmetricPosSubgroup_iff]
    change ((NonCommSetCat.fasPerm v)⁻¹ * NonCommSetCat.fasPerm u.val) 0 = 0
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; apply Fin.ext
    rw [fasPerm_zero_val u.val u.zero_eq,
      fasPerm_zero_val v (cyclicToNonComm_dualHom_toCyclic_toFun_zero (gammaSimplex u))]
    have hflt : (propFilter Finset.univ fun j : Fin (n + 1) => v.toFun j = 0 ∧ v.lt j 0) =
        Finset.univ.filter fun j : Fin (n + 1) =>
          ((gammaSimplex u).toOrderHom (Fin.last m)).val < j.val := by
      ext j; simp only [mem_propFilter, Finset.mem_univ, true_and, Finset.mem_filter]
      exact dualSimplex_lt_zero_iff (gammaSimplex u) j
    have hfin : (Finset.univ.filter fun j : Fin (n + 1) =>
        ((gammaSimplex u).toOrderHom (Fin.last m)).val < j.val) =
        (Finset.Ioc ((gammaSimplex u).toOrderHom (Fin.last m)).val n).attachFin
          (fun k hk => by have := (Finset.mem_Ioc.mp hk).2; omega) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_Ioc]; exact ⟨fun h => ⟨h, Nat.le_of_lt_succ j.isLt⟩, fun ⟨h, _⟩ => h⟩
    have hpart := fiberZero_partition u.val u.zero_eq
    have hsum0 : fiberCount u.val 0 ≤ n + 1 := by
      rw [← sum_fiberCount u.val]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    have hle : fiberZeroBefore u.val ≤ n := by dsimp only [fiberZeroBefore] at *; omega
    rw [show fiberZeroBefore v = (propFilter Finset.univ
        fun j : Fin (n + 1) => v.toFun j = 0 ∧ v.lt j 0).card from rfl,
      hflt, hfin, Finset.card_attachFin, Nat.card_Ioc, gammaSimplex_last, Nat.sub_sub_self hle]⟩

private lemma gamma_factor_eq {n m : ℕ}
    (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m) :
    u = BasedNonCommSetCat.symmPosToBasedNonComm.map (SymmetricPosGroupoid.mkHom (gammaPerm u)) ≫
      simplexOpToBasedNonComm.map (gammaSimplex u).op := by
  apply BasedNonCommSetCat.Hom.ext
  let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
    cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom (gammaSimplex u)).op
  change u.val = NonCommSetCat.ofPermHom (gammaPerm u : Equiv.Perm (Fin (n + 1))) ≫ v
  have hsim : NonCommSetCat.fasSimplex u.val = NonCommSetCat.fasSimplex v := by
    refine monotone_fin_eq_of_fiber_card _ _ fun i => ?_
    rw [fasSimplex_fiber_card u.val i, fasSimplex_fiber_card v i]
    have hdfc := dualSimplex_fiberCount (gammaSimplex u) i
    change fiberCount v i = _ at hdfc; rw [hdfc]
    split_ifs with hi
    · subst hi
      have hpart := fiberZero_partition u.val u.zero_eq
      have hsum : fiberCount u.val 0 ≤ n + 1 := by
        rw [← sum_fiberCount u.val]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      have hle : fiberZeroBefore u.val ≤ n := by omega
      rw [gammaSimplex_zero, gammaSimplex_last, Nat.sub_sub_self hle, hpart]; omega
    · exact (gammaSimplex_step u i hi).symm
  have hv := NonCommSetCat.fas_eq_factor v; have hu := NonCommSetCat.fas_eq_factor u.val
  rw [← hsim] at hv
  have hgp : (gammaPerm u : Equiv.Perm (Fin (n + 1))) =
      (NonCommSetCat.fasPerm v)⁻¹ * NonCommSetCat.fasPerm u.val := rfl
  conv_lhs => rw [hu, show NonCommSetCat.fasPerm u.val =
    NonCommSetCat.fasPerm v * (gammaPerm u : Equiv.Perm (Fin (n + 1))) by
      rw [hgp, mul_inv_cancel_left]]
  rw [NonCommSetCat.ofPermHom_comp, Category.assoc, ← hv]

private lemma gamma_factor_unique {n m : ℕ}
    (u : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m)
    {h : SymmetricPosSubgroup n} {ψ : ⦋m⦌ ⟶ ⦋n⦌}
    (hu : u = BasedNonCommSetCat.symmPosToBasedNonComm.map (SymmetricPosGroupoid.mkHom h) ≫
      simplexOpToBasedNonComm.map ψ.op) :
    h = gammaPerm u ∧ ψ = gammaSimplex u := by
  let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
    cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op
  have huval : u.val = NonCommSetCat.ofPermHom (h : Equiv.Perm (Fin (n + 1))) ≫ v :=
    congrArg BasedNonCommSetCat.Hom.val hu
  have hv0 : v.toFun 0 = 0 := cyclicToNonComm_dualHom_toCyclic_toFun_zero ψ
  have hfiber (i : Fin (m + 1)) : fiberCount u.val i = fiberCount v i := by
    have heq : (propFilter Finset.univ fun j : Fin (n + 1) => u.val.toFun j = i) =
        (propFilter Finset.univ fun y : Fin (n + 1) => v.toFun y = i).map
          (h : Equiv.Perm (Fin (n + 1))).symm.toEmbedding := by
      ext j; simp only [mem_propFilter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      have htf : u.val.toFun j = v.toFun ((h : Equiv.Perm (Fin (n + 1))) j) := by rw [huval]; rfl
      exact ⟨fun hj => ⟨_, htf ▸ hj, (h : Equiv.Perm _).symm_apply_apply j⟩,
        fun ⟨y, hy, hyj⟩ => by subst hyj; rw [htf, Equiv.apply_symm_apply]; exact hy⟩
    dsimp only [fiberCount]; rw [heq, Finset.card_map]
  have hafter : fiberZeroAfter u.val = fiberZeroAfter v := by
    have heq : (propFilter Finset.univ fun j : Fin (n + 1) => u.val.toFun j = 0 ∧ u.val.lt j 0) =
        (propFilter Finset.univ fun y : Fin (n + 1) => v.toFun y = 0 ∧ v.lt y 0).map
          (h : Equiv.Perm (Fin (n + 1))).symm.toEmbedding := by
      ext j; simp only [mem_propFilter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      have htf : u.val.toFun j = v.toFun ((h : Equiv.Perm (Fin (n + 1))) j) := by rw [huval]; rfl
      have hh0 : (h : Equiv.Perm (Fin (n + 1))) 0 = 0 := mem_symmetricPosSubgroup_iff.mp h.prop
      have hlt : u.val.lt j 0 ↔ v.lt ((h : Equiv.Perm (Fin (n + 1))) j) 0 := by
        rw [huval]; change ((NonCommSetCat.ofPermHom _ ≫ v).lt j 0) ↔ _
        rw [NonCommSetCat.comp_lt, NonCommSetCat.ofPermHom_toFun, hh0]
        change (_ ∧ False) ∨ v.lt _ _ ↔ _; simp
      exact ⟨fun ⟨h1, h2⟩ => ⟨_, ⟨htf ▸ h1, hlt.mp h2⟩, (h : Equiv.Perm _).symm_apply_apply j⟩,
        fun ⟨y, ⟨h1, h2⟩, hyj⟩ => by
          subst hyj; exact ⟨by rw [htf, Equiv.apply_symm_apply]; exact h1,
            hlt.mpr (by rw [Equiv.apply_symm_apply]; exact h2)⟩⟩
    have hbef : fiberZeroBefore u.val = fiberZeroBefore v := by
      dsimp only [fiberZeroBefore]; rw [heq, Finset.card_map]
    have hp1 := fiberZero_partition u.val u.zero_eq
    have hp2 := fiberZero_partition v hv0; have h0 := hfiber 0; omega
  have hψ : ψ = gammaSimplex u := by
    ext1; apply OrderHom.ext; funext i; apply Fin.ext
    induction i using Fin.induction with
    | zero =>
      rw [gammaSimplex_zero, hafter]
      have h0_lt : (ψ.toOrderHom 0).val < n + 1 := (ψ.toOrderHom 0).isLt
      have hflt : (propFilter Finset.univ fun j : Fin (n + 1) => v.toFun j = 0 ∧ v.lt 0 j) =
          (Finset.range ((ψ.toOrderHom 0).val + 1) \ {0}).attachFin (fun k hk => by
            rw [Finset.mem_sdiff, Finset.mem_range] at hk; omega) := by
        ext j; simp only [mem_propFilter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj0, hlt⟩
          refine ⟨?_, fun hz => v.lt_irrefl 0 ((Fin.ext hz : j = 0) ▸ hlt)⟩
          have hmem := (dualSimplex_fiber_iff ψ 0 j).mp hj0
          simp only [↓reduceDIte] at hmem
          rcases hmem with hle | hgt
          · omega
          · exact absurd ((dualSimplex_lt_zero_iff ψ j).mpr hgt).2
              (fun h => v.lt_irrefl 0 (v.lt_trans hlt h))
        · rintro ⟨h1, h2⟩
          have hj0 : v.toFun j = 0 := (dualSimplex_fiber_iff ψ 0 j).mpr (by
            simp only [↓reduceDIte]; exact Or.inl (by omega))
          rcases v.lt_total (hj0.trans hv0.symm) (fun hz => h2 (congrArg Fin.val hz)) with h | h
          · have hlt := (dualSimplex_lt_zero_iff ψ j).mp ⟨hj0, h⟩
            have hm := Fin.le_iff_val_le_val.mp (ψ.toOrderHom.monotone (Fin.zero_le (Fin.last m)))
            omega
          · exact ⟨hj0, h⟩
      dsimp only [fiberZeroAfter]
      rw [hflt, Finset.card_attachFin, Finset.card_sdiff_of_subset (by simp), Finset.card_range,
        Finset.card_singleton]; omega
    | succ k ih =>
      have hstep := gammaSimplex_step u k.succ (Fin.succ_ne_zero k)
      have hvstep := dualSimplex_fiberCount ψ k.succ
      simp only [Fin.succ_ne_zero, ↓reduceDIte] at hvstep
      simp only [Fin.val_succ, Nat.add_sub_cancel] at hvstep hstep
      simp only [show ∀ pf, (⟨k.val, pf⟩ : Fin (m + 1)) = k.castSucc from
        fun _ => Fin.ext rfl] at hvstep hstep
      have hfc := hfiber k.succ; change fiberCount v k.succ = _ at hvstep; rw [hvstep] at hfc
      have hle := Fin.le_iff_val_le_val.mp (ψ.toOrderHom.monotone k.castSucc_le_succ)
      have hle_γ := Fin.le_iff_val_le_val.mp
        ((gammaSimplex u).toOrderHom.monotone k.castSucc_le_succ)
      change (ψ.toOrderHom k.succ).val = ((gammaSimplex u).toOrderHom k.succ).val; omega
  refine ⟨Subtype.ext ?_, hψ⟩; subst hψ
  have huf : u.val = NonCommSetCat.ofPermHom ((NonCommSetCat.fasPerm v) *
      (h : Equiv.Perm (Fin (n + 1)))) ≫
      NonCommSetCat.ofSimplexHom (NonCommSetCat.fasSimplex v) := by
    rw [huval, NonCommSetCat.ofPermHom_comp, Category.assoc, ← NonCommSetCat.fas_eq_factor v]
  have hperm := congrArg NonCommSetCat.fasPerm huf
  rw [NonCommSetCat.fasPerm_of_factor] at hperm
  change _ = (NonCommSetCat.fasPerm v)⁻¹ * NonCommSetCat.fasPerm u.val
  rw [hperm, inv_mul_cancel_left]

private lemma gamma_invFun_eq {n m : ℕ} (h : SymmetricPosSubgroup n) (a : op ⦋n⦌ ⟶ op ⦋m⦌)
    (h1 : BasedNonCommSetCat.mk n =
      BasedNonCommSetCat.symmPosToBasedNonComm.obj (SymmetricPosGroupoid.mk n))
    (h2 : BasedNonCommSetCat.symmPosToBasedNonComm.obj (SymmetricPosGroupoid.mk n) =
      BasedNonCommSetCat.mk n)
    (h3 : BasedNonCommSetCat.mk n = simplexOpToBasedNonComm.obj (op ⦋n⦌))
    (h4 : simplexOpToBasedNonComm.obj (op ⦋m⦌) = BasedNonCommSetCat.mk m) :
    (eqToHom h1 ≫ BasedNonCommSetCat.symmPosToBasedNonComm.map (SymmetricPosGroupoid.mkHom h) ≫
        eqToHom h2) ≫
      (eqToHom h3 ≫ simplexOpToBasedNonComm.map a ≫ eqToHom h4) =
      BasedNonCommSetCat.symmPosToBasedNonComm.map (SymmetricPosGroupoid.mkHom h) ≫
        simplexOpToBasedNonComm.map a.unop.op := by
  let f1 : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk n :=
    BasedNonCommSetCat.symmPosToBasedNonComm.map (SymmetricPosGroupoid.mkHom h)
  let f2 : BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m := simplexOpToBasedNonComm.map a
  change (𝟙 _ ≫ f1 ≫ 𝟙 _) ≫ (𝟙 _ ≫ f2 ≫ 𝟙 _) = f1 ≫ f2
  simp only [Category.id_comp, Category.comp_id]

private noncomputable def gammaOpHomEquiv (X Y : BasedNonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : BasedNonCommSetCat,
      (SymmetricPosGroupoid.mk X.len ⟶ SymmetricPosGroupoid.mk Z.len) ×
        (op ⦋Z.len⦌ ⟶ op ⦋Y.len⦌) where
  toFun u :=
    let g : BasedNonCommSetCat.mk X.len ⟶ BasedNonCommSetCat.mk Y.len := u
    ⟨X, (SymmetricPosGroupoid.mkHom (gammaPerm g), (gammaSimplex g).op)⟩
  invFun p :=
    (eqToHom (BasedNonCommSetCat.symmPosToBasedNonComm_obj
        (SymmetricPosGroupoid.mk X.len)).symm ≫
        BasedNonCommSetCat.symmPosToBasedNonComm.map p.2.1 ≫
        eqToHom (BasedNonCommSetCat.symmPosToBasedNonComm_obj
          (SymmetricPosGroupoid.mk p.1.len))) ≫
      (eqToHom (simplexOpToBasedNonComm_obj (op ⦋p.1.len⦌)).symm ≫
        simplexOpToBasedNonComm.map p.2.2 ≫
        eqToHom (simplexOpToBasedNonComm_obj (op ⦋Y.len⦌)))
  left_inv u := by
    cases X with | mk n => cases Y with | mk m =>
    dsimp only; rw [gamma_invFun_eq]; exact (gamma_factor_eq u).symm
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, h⟩; dsimp only at hb; subst hb
    have hw := gamma_invFun_eq h a
      (BasedNonCommSetCat.symmPosToBasedNonComm_obj (SymmetricPosGroupoid.mk n)).symm
      (BasedNonCommSetCat.symmPosToBasedNonComm_obj (SymmetricPosGroupoid.mk n))
      (simplexOpToBasedNonComm_obj (op ⦋n⦌)).symm (simplexOpToBasedNonComm_obj (op ⦋m⦌))
    have huniq := gamma_factor_unique _ hw
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Quiver.Hom.unop_inj huniq.2.symm)))
    exact congrArg SymmetricPosGroupoid.mkHom huniq.1.symm

/-- **Pirashvili--Richter Factorization `Γ(as) = Δᵒᵖ ∘ S⁺`**. -/
noncomputable def BasedNonCommSetCat.gammaOpFactorization :
    FunctorHomology.CategoryFactorization
      simplexOpToBasedNonComm BasedNonCommSetCat.symmPosToBasedNonComm where
  toA := ⟨fun X => op ⦋X.len⦌, fun a => BasedNonCommSetCat.mk a.unop.len,
    fun _ => rfl, fun a => by cases a; rfl⟩
  toB := ⟨fun X => SymmetricPosGroupoid.mk X.len, fun B => BasedNonCommSetCat.mk B.len,
    fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := gammaOpHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

/-- Canonical embedding `S⁺ ⥤ F(as)` factoring through `Γ(as)`. -/
@[expose] def symmPosToNonComm : SymmetricPosGroupoid ⥤ NonCommSetCat :=
  symmetricPosToSymmetric ⋙ NonCommSetCat.symmToNonComm

@[simp] theorem symmPosToNonComm_obj (X : SymmetricPosGroupoid) :
    symmPosToNonComm.obj X = NonCommSetCat.mk X.len := rfl

theorem symmPosToNonComm_eq_comp :
    symmPosToNonComm =
      BasedNonCommSetCat.symmPosToBasedNonComm ⋙ BasedNonCommSetCat.basedToNonComm :=
  Functor.ext (fun _ => rfl) fun {X Y} f => by
    change symmPosToNonComm.map f = eqToHom rfl ≫
      (BasedNonCommSetCat.symmPosToBasedNonComm ⋙ BasedNonCommSetCat.basedToNonComm).map f ≫
      eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

private noncomputable def fasShift {n m : ℕ} (f : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) :
    ZMod (m + 1) :=
  ((f.toFun 0).val : ZMod (m + 1))

private noncomputable def fasToBased {n m : ℕ} (f : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) :
    BasedNonCommSetCat.mk n ⟶ BasedNonCommSetCat.mk m where
  val := f ≫ NonCommSetCat.ofPermHom (cycleSubPerm m (fasShift f))
  zero_eq := by
    simp only [NonCommSetCat.comp_toFun, Function.comp_apply, NonCommSetCat.ofPermHom_toFun,
      cycleSubPerm_apply, fasShift]
    apply Fin.ext
    have hval : finOfZMod m ((f.toFun 0).val : ZMod (m + 1)) = f.toFun 0 := by
      ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (f.toFun 0).isLt]
    rw [hval, sub_self, Fin.val_zero]

private lemma fas_invFun_eq {n m : ℕ} (h : SymmetricPosSubgroup n)
    (a : op (CyclicCategory.mk n) ⟶ op (CyclicCategory.mk m))
    (h1 : NonCommSetCat.mk n = symmPosToNonComm.obj (SymmetricPosGroupoid.mk n))
    (h2 : symmPosToNonComm.obj (SymmetricPosGroupoid.mk n) = NonCommSetCat.mk n)
    (h3 : NonCommSetCat.mk n = cyclicOpToNonComm.obj (op (CyclicCategory.mk n)))
    (h4 : cyclicOpToNonComm.obj (op (CyclicCategory.mk m)) = NonCommSetCat.mk m) :
    (eqToHom h1 ≫ symmPosToNonComm.map (SymmetricPosGroupoid.mkHom h) ≫ eqToHom h2) ≫
      (eqToHom h3 ≫ cyclicOpToNonComm.map a ≫ eqToHom h4) =
      NonCommSetCat.ofPermHom (h : Equiv.Perm (Fin (n + 1))) ≫
        (cyclicOpToNonComm.map a : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) := by
  let f1 : NonCommSetCat.mk n ⟶ NonCommSetCat.mk n :=
    symmPosToNonComm.map (SymmetricPosGroupoid.mkHom h)
  let f2 : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m := cyclicOpToNonComm.map a
  have hf1 : f1 = NonCommSetCat.ofPermHom (h : Equiv.Perm (Fin (n + 1))) := by
    change NonCommSetCat.symmToNonComm.map
      (SymmetricGroupoid.mkHom (h : Equiv.Perm (Fin (n + 1)))) = _
    rw [NonCommSetCat.symmToNonComm_map_def]
  change (𝟙 _ ≫ f1 ≫ 𝟙 _) ≫ (𝟙 _ ≫ f2 ≫ 𝟙 _) = NonCommSetCat.ofPermHom _ ≫ f2
  simp only [Category.id_comp, Category.comp_id, hf1]

private lemma dual_τZMod_comp_ofSimplex {m n : ℕ} (k : ZMod (m + 1)) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    (cyclicOpToNonComm.map ((CyclicCategory.τZMod m k).hom ≫
        CyclicCategory.ofSimplexHom ψ).op : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) =
      (cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op :
          NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) ≫
        NonCommSetCat.ofPermHom (cycleSubPerm m (-k)) := by
  have hdual : CyclicCategory.dualHom
      ((CyclicCategory.τZMod m k).hom ≫ CyclicCategory.ofSimplexHom ψ) =
      CyclicCategory.dualHom (CyclicCategory.ofSimplexHom ψ) ≫
        (CyclicCategory.τZMod m (-k)).hom := by
    rw [CyclicCategory.dualHom_comp, CyclicCategory.τZMod_def, CyclicCategory.dualHom_τPow_hom,
      ← CyclicCategory.τZMod_intCast, Int.cast_neg, ZMod.intCast_zmod_cast]
  rw [cyclicOpToNonComm_map_def, Quiver.Hom.unop_op, hdual, cyclicToNonComm.map_comp,
    cyclicToNonComm_map_τZMod]; rfl

private noncomputable def fasCyclicOpHomEquiv (X Y : NonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : NonCommSetCat,
      (SymmetricPosGroupoid.mk X.len ⟶ SymmetricPosGroupoid.mk Z.len) ×
        (op (CyclicCategory.mk Z.len) ⟶ op (CyclicCategory.mk Y.len)) where
  toFun f :=
    let g : NonCommSetCat.mk X.len ⟶ NonCommSetCat.mk Y.len := f
    let u := fasToBased g
    ⟨X, (SymmetricPosGroupoid.mkHom (gammaPerm u),
      ((CyclicCategory.τZMod Y.len (fasShift g)).hom ≫
        CyclicCategory.ofSimplexHom (gammaSimplex u)).op)⟩
  invFun p :=
    (eqToHom (symmPosToNonComm_obj (SymmetricPosGroupoid.mk X.len)).symm ≫
        symmPosToNonComm.map p.2.1 ≫
        eqToHom (symmPosToNonComm_obj (SymmetricPosGroupoid.mk p.1.len))) ≫
      (eqToHom (cyclicOpToNonComm_obj (op (CyclicCategory.mk p.1.len))).symm ≫
        cyclicOpToNonComm.map p.2.2 ≫
        eqToHom (cyclicOpToNonComm_obj (op (CyclicCategory.mk Y.len))))
  left_inv f := by
    cases X with | mk n => cases Y with | mk m =>
    dsimp only; rw [fas_invFun_eq]; set k := fasShift f; set u := fasToBased f
    let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
      cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom (gammaSimplex u)).op
    have hu : u.val = NonCommSetCat.ofPermHom (gammaPerm u : Equiv.Perm (Fin (n + 1))) ≫ v :=
      congrArg BasedNonCommSetCat.Hom.val (gamma_factor_eq u)
    have hstep : (cyclicOpToNonComm.map ((CyclicCategory.τZMod m k).hom ≫
          CyclicCategory.ofSimplexHom (gammaSimplex u)).op :
          NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) =
        v ≫ NonCommSetCat.ofPermHom (cycleSubPerm m (-k)) :=
      dual_τZMod_comp_ofSimplex k (gammaSimplex u)
    rw [hstep]
    calc NonCommSetCat.ofPermHom (gammaPerm u : Equiv.Perm (Fin (n + 1))) ≫
          (v ≫ NonCommSetCat.ofPermHom (cycleSubPerm m (-k)))
        = (NonCommSetCat.ofPermHom (gammaPerm u : Equiv.Perm (Fin (n + 1))) ≫ v) ≫
          NonCommSetCat.ofPermHom (cycleSubPerm m (-k)) := (Category.assoc _ _ _).symm
      _ = u.val ≫ NonCommSetCat.ofPermHom (cycleSubPerm m (-k)) := by rw [← hu]
      _ = (f ≫ NonCommSetCat.ofPermHom (cycleSubPerm m k)) ≫
          NonCommSetCat.ofPermHom (cycleSubPerm m (-k)) := rfl
      _ = f := by
          rw [Category.assoc, ← NonCommSetCat.ofPermHom_comp, ← cycleSubPerm_add,
            add_neg_cancel, cycleSubPerm_zero, NonCommSetCat.ofPermHom_id, Category.comp_id]
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, h⟩; dsimp only at hb; subst hb; dsimp only at *
    let u_a : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m := cyclicOpToNonComm.map a
    have hf_eq : (eqToHom (symmPosToNonComm_obj (SymmetricPosGroupoid.mk n)).symm ≫
          symmPosToNonComm.map (SymmetricPosGroupoid.mkHom h) ≫
          eqToHom (symmPosToNonComm_obj (SymmetricPosGroupoid.mk n))) ≫
        (eqToHom (cyclicOpToNonComm_obj (op (CyclicCategory.mk n))).symm ≫
          cyclicOpToNonComm.map a ≫ eqToHom (cyclicOpToNonComm_obj (op (CyclicCategory.mk m)))) =
        NonCommSetCat.ofPermHom (h : Equiv.Perm (Fin (n + 1))) ≫ u_a :=
      fas_invFun_eq h a _ _ _ _
    set f : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
      (eqToHom (symmPosToNonComm_obj (SymmetricPosGroupoid.mk n)).symm ≫
          symmPosToNonComm.map (SymmetricPosGroupoid.mkHom h) ≫
          eqToHom (symmPosToNonComm_obj (SymmetricPosGroupoid.mk n))) ≫
        (eqToHom (cyclicOpToNonComm_obj (op (CyclicCategory.mk n))).symm ≫
          cyclicOpToNonComm.map a ≫ eqToHom (cyclicOpToNonComm_obj (op (CyclicCategory.mk m))))
    let a₀ : CyclicCategory.mk m ⟶ CyclicCategory.mk n := a.unop
    set k := CyclicCategory.cyclicShift a₀; set ψ := CyclicCategory.simplexPart a₀
    have ha_eq : a₀ = (CyclicCategory.τZMod m k).hom ≫ CyclicCategory.ofSimplexHom ψ :=
      CyclicCategory.eq_τZMod_comp_toCyclic a₀
    have hshift : fasShift f = k := by
      dsimp only [fasShift]; rw [hf_eq]
      change ((NonCommSetCat.ofPermHom (h : Equiv.Perm (Fin (n + 1))) ≫ u_a).toFun 0).val = k
      have ha0 : u_a.toFun 0 = finOfZMod m k := cyclicOpToNonComm_map_toFun_zero a₀
      rw [NonCommSetCat.comp_toFun, Function.comp_apply, NonCommSetCat.ofPermHom_toFun,
        mem_symmetricPosSubgroup_iff.mp h.prop, ha0]
      simp [k]
    have hu_eq : fasToBased f =
        BasedNonCommSetCat.symmPosToBasedNonComm.map (SymmetricPosGroupoid.mkHom h) ≫
          simplexOpToBasedNonComm.map ψ.op := by
      apply BasedNonCommSetCat.Hom.ext
      let v : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m :=
        cyclicOpToNonComm.map (CyclicCategory.ofSimplexHom ψ).op
      change f ≫ NonCommSetCat.ofPermHom (cycleSubPerm m (fasShift f)) =
        NonCommSetCat.ofPermHom (h : Equiv.Perm (Fin (n + 1))) ≫ v
      rw [hshift, hf_eq, Category.assoc]; congr 1
      have ha' : u_a = v ≫ NonCommSetCat.ofPermHom (cycleSubPerm m (-k)) := by
        change (cyclicOpToNonComm.map a₀.op : NonCommSetCat.mk n ⟶ NonCommSetCat.mk m) = _
        rw [ha_eq, dual_τZMod_comp_ofSimplex]; rfl
      rw [ha', Category.assoc, ← NonCommSetCat.ofPermHom_comp, ← cycleSubPerm_add, neg_add_cancel,
        cycleSubPerm_zero, NonCommSetCat.ofPermHom_id, Category.comp_id]
    have huniq := gamma_factor_unique (fasToBased f) hu_eq
    refine Sigma.ext rfl
      (heq_of_eq (Prod.ext (congrArg SymmetricPosGroupoid.mkHom huniq.1.symm) ?_))
    apply Quiver.Hom.unop_inj
    change (CyclicCategory.τZMod m (fasShift f)).hom ≫
      CyclicCategory.ofSimplexHom (gammaSimplex (fasToBased f)) = a₀
    rw [hshift, ← huniq.2]; exact ha_eq.symm

/-- **Pirashvili--Richter Factorization `F(as) = ΔCᵒᵖ ∘ S⁺`**. -/
noncomputable def NonCommSetCat.fasCyclicOpFactorization :
    FunctorHomology.CategoryFactorization cyclicOpToNonComm symmPosToNonComm where
  toA := ⟨fun X => op (CyclicCategory.mk X.len), fun a => NonCommSetCat.mk a.unop.len,
    fun _ => rfl, fun a => by cases a; rfl⟩
  toB := ⟨fun X => SymmetricPosGroupoid.mk X.len, fun B => NonCommSetCat.mk B.len,
    fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl; j_obj_toB _ := rfl
  homEquiv X Y := fasCyclicOpHomEquiv X Y; homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl
end Factorizations

/-! ### 4. Right Modules `b`, `b̄` and Pirashvili--Richter Theorems `[PR02, 1.3]` -/

section Theorems

universe r w

/-- The Pirashvili--Richter right `F(as)`-module `b : F(as)ᵒᵖ ⥤ Mod_k`. -/
@[expose] noncomputable def pirashviliRichterRightModule
    (k : Type w) [CommRing k] [Small.{r} k] :
    FunctorHomology.ModC.{r} NonCommSetCat k :=
  NonCommSetCat.fasCyclicOpFactorization.groupoidRightModule.{r} k

/-- The Pirashvili--Richter right `Γ(as)`-module `b̄ : Γ(as)ᵒᵖ ⥤ Mod_k`. -/
@[expose] noncomputable def pirashviliRichterBasedRightModule
    (k : Type w) [CommRing k] [Small.{r} k] :
    FunctorHomology.ModC.{r} BasedNonCommSetCat k :=
  BasedNonCommSetCat.gammaOpFactorization.groupoidRightModule.{r} k

/-- Restriction of `b` along `Γ(as) ⥤ F(as)` is naturally isomorphic to `b̄`. -/
noncomputable def pirashviliRichterBasedRightModuleIso
    (k : Type w) [CommRing k] [Small.{r} k] :
    BasedNonCommSetCat.basedToNonComm.op ⋙ pirashviliRichterRightModule.{r} k ≅
      pirashviliRichterBasedRightModule.{r} k :=
  NonCommSetCat.fasCyclicOpFactorization.subfactorizationRightModuleIso.{r} k
    BasedNonCommSetCat.gammaOpFactorization BasedNonCommSetCat.basedToNonComm
    (fun _ => rfl)
    (fun {X Y} b => by
      cases X with | mk x => cases Y with | mk y =>
      cases b with | mk hb σ =>
      dsimp only [FunctorHomology.CategoryFactorization.toB, NonCommSetCat.fasCyclicOpFactorization,
        BasedNonCommSetCat.gammaOpFactorization] at hb ⊢
      cases hb; rfl)
    (fun {X Y} f' => by cases X; cases Y; rfl)
    (fun {X Y} f' => by
      cases X with | mk x => cases Y with | mk y =>
      have hf0 : fasShift f'.val = 0 := by dsimp only [fasShift]; rw [f'.zero_eq]; simp
      have hu : fasToBased f'.val = f' := by
        apply BasedNonCommSetCat.Hom.ext
        change f'.val ≫ NonCommSetCat.ofPermHom (cycleSubPerm y (fasShift f'.val)) = f'.val
        rw [hf0, cycleSubPerm_zero, NonCommSetCat.ofPermHom_id, Category.comp_id]
      change SymmetricPosGroupoid.mkHom (gammaPerm (fasToBased f'.val)) ≫ 𝟙 _ =
        𝟙 _ ≫ SymmetricPosGroupoid.mkHom (gammaPerm f')
      rw [hu, Category.comp_id, Category.id_comp])

open scoped CategoryTheory.FunctorHomology in
/-- **Pirashvili--Richter Theorem for `F(as)`** (`[PR02, 1.3]`):
`Tor_n^{F(as)}(b, T) ≅ Tor_n^{ΔCᵒᵖ}(k*, T ∘ i₁)`. -/
noncomputable def pirashviliRichterFasIso (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (T : FunctorHomology.CMod.{r} NonCommSetCat k) :
    (FunctorHomology.functorTor.{r} NonCommSetCat k n (pirashviliRichterRightModule.{r} k)).obj T ≅
      (FunctorHomology.functorTor.{r} CyclicCategoryᵒᵖ k n
        (FunctorHomology.constFunctor.{r} CyclicCategoryᵒᵖ k)).obj
        ((FunctorHomology.restrictLeft.{r} k cyclicOpToNonComm).obj T) :=
  NonCommSetCat.fasCyclicOpFactorization.torGroupoidIso.{r} k n T

open scoped CategoryTheory.FunctorHomology in
/-- **Pirashvili--Richter Theorem for `Γ(as)`** (`[PR02, 1.3]`):
`Tor_n^{Γ(as)}(b̄, F) ≅ Tor_n^{Δᵒᵖ}(k*, F ∘ i₂)`. -/
noncomputable def pirashviliRichterGammaIso (k : Type w) [CommRing k] [Small.{r} k]
    (n : ℕ) (F : FunctorHomology.CMod.{r} BasedNonCommSetCat k) :
    (FunctorHomology.functorTor.{r} BasedNonCommSetCat k n
        (pirashviliRichterBasedRightModule.{r} k)).obj F ≅
      (FunctorHomology.functorTor.{r} SimplexCategoryᵒᵖ k n
        (FunctorHomology.constFunctor.{r} SimplexCategoryᵒᵖ k)).obj
        ((FunctorHomology.restrictLeft.{r} k simplexOpToBasedNonComm).obj F) :=
  BasedNonCommSetCat.gammaOpFactorization.torGroupoidIso.{r} k n F

end Theorems
end CategoryTheory
