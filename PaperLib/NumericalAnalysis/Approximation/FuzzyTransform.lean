module

public import PaperLib.NumericalAnalysis.Approximation.FuzzyPartition
public import PaperLib.NumericalAnalysis.Interpolation.TensorHat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular Hat Partitions and Classical $F$-Transforms

This module constructs the canonical triangular hat $h$-uniform fuzzy partition on $[a, b]$
($a < b$) from `PaperLib.NumericalAnalysis.hat1D` and develops Perfilieva's classical direct and
inverse $F$-transform operators on arbitrary fuzzy partitions, including nodal evaluation,
continuity on $[a, b]$, linearity, constant reproduction, local two-term convex-combination
reduction, range and order preservation, simplified $h$-uniform component formulas, and concrete
3-node witnesses under standard Lean axioms.

## Main declarations

- **Triangular hat instantiation**: `triangularUniformPartition`,
  `triangularUniformPartition_nodes`, `triangularUniformPartition_basis_apply`,
  `triangularUniformPartition_basis_of_mem`, `triangularUniformPartition_step`,
  `triangularUniformPartition_shift_second`.
- **Classical direct and inverse $F$-transform**: `fTransformComp`, `fTransformComp_def`,
  `fTransform`, `fTransform_def`, `fTransform_apply`, `invFTransform`, `invFTransform_def`,
  `invFTransform_nodes`, `continuousOn_invFTransform`, `fTransformComp_const`,
  `fTransformComp_add`, `fTransformComp_smul`, `fTransformComp_neg`, `fTransformComp_sub`,
  `fTransform_const`, `fTransform_add`, `fTransform_smul`, `invFTransform_eq_zero_outside`,
  `invFTransform_const`, `invFTransform_add`, `invFTransform_smul`, `invFTransform_neg`,
  `invFTransform_sub`, `invFTransform_eq_pair_of_mem_Icc`, `fTransformComp_mem_Icc_of_mem_Icc`,
  `invFTransform_mem_Icc_of_mem_Icc`, `invFTransform_nonneg_of_nonneg`, `invFTransform_le_of_le`,
  `UniformFuzzyPartition.fTransformComp_zero_eq`,
  `UniformFuzzyPartition.fTransformComp_last_eq`,
  `UniformFuzzyPartition.fTransformComp_interior_eq`.
- **Witnesses**: `triangularUniformPartition_witness_three`,
  `invFTransform_sharpness_outside_and_boundary`.

## References

* Abha Tripathi, S. P. Tiwari, J. Kavikumar, *Granular F-transform and its application*,
  arXiv:2211.09700 (2022) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.NumericalAnalysis

namespace NumericalAnalysis

section TriangularPartition

/-- Canonical triangular hat $h$-uniform fuzzy partition of $[a, b]$ with $m \ge 2$ nodes, defined
on $[a, b]$ by $P_i(u) = \mathrm{hat1D}((u - u_i) / h)$ where $h = (b - a) / (m - 1)$, and
extended by $0$ outside $[a, b]$. -/
noncomputable def triangularUniformPartition (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 2 ≤ m) :
    UniformFuzzyPartition a b m where
  hm := hm
  hab := hab
  nodes i := a + (i : ℝ) * ((b - a) / (m - 1 : ℝ))
  strictMono_nodes := by
    intro i j hij
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < (b - a) / (m - 1 : ℝ) := div_pos (sub_pos.mpr hab) (by linarith)
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh) a
  nodes_zero := by simp
  nodes_last := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
      mul_div_cancel₀ (b - a) (by linarith)]
    ring
  basis i u :=
    if u ∈ Set.Icc a b then
      hat1D ((u - (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)))) / ((b - a) / (m - 1 : ℝ)))
    else 0
  nonneg := fun _ _ _ ↦ by split_ifs; exact hat1D_nonneg _
  le_one := fun _ _ _ ↦ by split_ifs; exact hat1D_le_one _
  at_node := fun i ↦ by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < (b - a) / (m - 1 : ℝ) := div_pos (sub_pos.mpr hab) (by linarith)
    have _hmem : a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) ∈ Set.Icc a b := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le), ?_⟩
      have _hi_lt : (i : ℕ) < m := i.isLt
      have him1 : ((i : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr (by omega : (i : ℕ) ≤ m - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
      have hmul := mul_le_mul_of_nonneg_right him1 hh.le
      rw [mul_div_cancel₀ (b - a) (by linarith)] at hmul
      linarith
    split_ifs; rw [sub_self, zero_div, hat1D_zero]
  eq_zero_of_le_left := fun _ hi _ _ hle ↦ by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < (b - a) / (m - 1 : ℝ) := div_pos (sub_pos.mpr hab) (by linarith)
    split_ifs
    rw [Nat.cast_sub hi, Nat.cast_one] at hle
    exact hat1D_eq_zero_of_one_le_abs
      (le_abs.mpr (Or.inr (by rw [le_neg, div_le_iff₀ hh]; linarith)))
  eq_zero_of_right_le := fun _ _ _ _ hle ↦ by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < (b - a) / (m - 1 : ℝ) := div_pos (sub_pos.mpr hab) (by linarith)
    split_ifs
    rw [Nat.cast_add, Nat.cast_one] at hle
    exact hat1D_eq_zero_of_one_le_abs
      (le_abs.mpr (Or.inl (by rw [le_div_iff₀ hh]; linarith)))
  continuousOn_basis := fun i ↦ by
    have hcont : Continuous (fun u : ℝ ↦
        hat1D ((u - (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)))) / ((b - a) / (m - 1 : ℝ)))) :=
      continuous_hat1D.comp
        ((continuous_id.sub continuous_const).div_const ((b - a) / (m - 1 : ℝ)))
    exact hcont.continuousOn.congr fun _ _ ↦ by split_ifs; rfl
  strictMonoOn_left := fun i hi u hu v hv huv ↦ by
    let h : ℝ := (b - a) / (m - 1 : ℝ)
    let ui : ℝ := a + (i : ℝ) * h
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < h := div_pos (sub_pos.mpr hab) (by linarith)
    have hpred : a + ((⟨(i : ℕ) - 1, by omega⟩ : Fin m) : ℝ) * h = ui - h := by
      simp only [ui, Nat.cast_sub hi, Nat.cast_one]; ring
    have ha_le : a ≤ ui - h := by
      have h1 : (0 : ℝ) ≤ (i : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        linarith
      simp only [ui]; linarith [mul_nonneg h1 hh.le]
    have hi_le : ui ≤ b := by
      have _hi_lt : (i : ℕ) < m := i.isLt
      have him1 : ((i : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr (by omega : (i : ℕ) ≤ m - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
      have hmul := mul_le_mul_of_nonneg_right him1 hh.le
      rw [mul_div_cancel₀ (b - a) (by linarith)] at hmul
      simp only [ui]; linarith
    have hu : u ∈ Set.Icc (a + ((⟨(i : ℕ) - 1, by omega⟩ : Fin m) : ℝ) * h) ui := hu
    have hv : v ∈ Set.Icc (a + ((⟨(i : ℕ) - 1, by omega⟩ : Fin m) : ℝ) * h) ui := hv
    rw [hpred] at hu hv
    have _hu_Icc : u ∈ Set.Icc a b := ⟨ha_le.trans hu.1, hu.2.trans hi_le⟩
    have _hv_Icc : v ∈ Set.Icc a b := ⟨ha_le.trans hv.1, hv.2.trans hi_le⟩
    dsimp only; split_ifs
    change hat1D ((u - ui) / h) < hat1D ((v - ui) / h)
    have hlt : (u - ui) / h < (v - ui) / h :=
      div_lt_div_of_pos_right (sub_lt_sub_right huv ui) hh
    have htu_lo : -1 ≤ (u - ui) / h := by rw [le_div_iff₀ hh]; linarith [hu.1]
    have htu_hi : (u - ui) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hh.le
    have htv_hi : (v - ui) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hv.2]) hh.le
    have htv_lo : -1 ≤ (v - ui) / h := by linarith
    rw [hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨htu_lo, by linarith⟩),
      hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨htv_lo, by linarith⟩),
      abs_of_nonpos htu_hi, abs_of_nonpos htv_hi]
    linarith
  strictAntiOn_right := fun i hi u hu v hv huv ↦ by
    let h : ℝ := (b - a) / (m - 1 : ℝ)
    let ui : ℝ := a + (i : ℝ) * h
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < h := div_pos (sub_pos.mpr hab) (by linarith)
    have hsucc : a + ((⟨(i : ℕ) + 1, hi⟩ : Fin m) : ℝ) * h = ui + h := by
      simp only [ui, Nat.cast_add, Nat.cast_one]; ring
    have ha_le : a ≤ ui := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    have hsucc_le : ui + h ≤ b := by
      have him1 : ((i : ℕ) + 1 : ℝ) ≤ (m : ℝ) - 1 := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr (by omega : (i : ℕ) + 1 ≤ m - 1)
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      have hmul := mul_le_mul_of_nonneg_right him1 hh.le
      rw [mul_div_cancel₀ (b - a) (by linarith)] at hmul
      simp only [ui]; linarith
    have hu : u ∈ Set.Icc ui (a + ((⟨(i : ℕ) + 1, hi⟩ : Fin m) : ℝ) * h) := hu
    have hv : v ∈ Set.Icc ui (a + ((⟨(i : ℕ) + 1, hi⟩ : Fin m) : ℝ) * h) := hv
    rw [hsucc] at hu hv
    have _hu_Icc : u ∈ Set.Icc a b := ⟨ha_le.trans hu.1, hu.2.trans hsucc_le⟩
    have _hv_Icc : v ∈ Set.Icc a b := ⟨ha_le.trans hv.1, hv.2.trans hsucc_le⟩
    dsimp only; split_ifs
    change hat1D ((v - ui) / h) < hat1D ((u - ui) / h)
    have hlt : (u - ui) / h < (v - ui) / h :=
      div_lt_div_of_pos_right (sub_lt_sub_right huv ui) hh
    have htu_lo : 0 ≤ (u - ui) / h := div_nonneg (by linarith [hu.1]) hh.le
    have htv_lo : 0 ≤ (v - ui) / h := div_nonneg (by linarith [hv.1]) hh.le
    have htv_hi : (v - ui) / h ≤ 1 := by rw [div_le_one hh]; linarith [hv.2]
    have htu_hi : (u - ui) / h ≤ 1 := by linarith
    rw [hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, htu_hi⟩),
      hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, htv_hi⟩),
      abs_of_nonneg htu_lo, abs_of_nonneg htv_lo]
    linarith
  sum_eq_one := fun u hu ↦ by
    have hite : ∀ x : ℝ, (if u ∈ Set.Icc a b then x else 0) = x := fun x ↦ by split_ifs; rfl
    simp_rw [hite]
    let h : ℝ := (b - a) / (m - 1 : ℝ)
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < h := div_pos (sub_pos.mpr hab) (by linarith)
    have hmh : ((m : ℝ) - 1) * h = b - a := mul_div_cancel₀ (b - a) (by linarith)
    let x : ℝ := (u - a) / h
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hu.1) hh.le
    have hxm : x ≤ (m : ℝ) - 1 := by rw [div_le_iff₀ hh, hmh]; linarith [hu.2]
    have hterm : ∀ i : Fin m,
        hat1D ((u - (a + (i : ℝ) * h)) / h) = hat1D (x - ((i : ℤ) : ℝ)) := fun i ↦ by
      congr 1; simp only [x, Int.cast_natCast]; field_simp [hh.ne']; ring
    change ∑ i : Fin m, hat1D ((u - (a + (i : ℝ) * h)) / h) = 1
    simp_rw [hterm]
    rcases eq_or_lt_of_le hxm with hxb | hxlt
    · let ilast : Fin m := ⟨m - 1, by omega⟩
      have hilast : x - ((ilast : ℤ) : ℝ) = 0 := by
        dsimp only [ilast]; rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        linarith
      rw [Finset.sum_eq_single ilast _ (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      · rw [hilast, hat1D_zero]
      · intro i _ hi
        have _hi_lt : (i : ℕ) < m := i.isLt
        have hik : (i : ℕ) + 1 ≤ m - 1 := by
          have := Fin.val_ne_of_ne hi; dsimp only [ilast] at this; omega
        have _hik_real : ((i : ℤ) : ℝ) + 1 ≤ x := by
          have hcast := (Nat.cast_le (α := ℝ)).mpr hik
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m),
            Nat.cast_one] at hcast
          simp only [Int.cast_natCast]; linarith
        exact hat1D_eq_zero_of_one_le_abs (le_abs.mpr (Or.inl (by linarith)))
    · have hfl_nn : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
      have _hfl_lt : ⌊x⌋ < ((m - 1 : ℕ) : ℤ) := by
        rw [Int.floor_lt]; simpa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] using hxlt
      let k : ℕ := ⌊x⌋.toNat
      have hk_eq : (k : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hfl_nn
      have hk_lt : k + 1 < m := by omega
      let i0 : Fin m := ⟨k, by omega⟩
      let i1 : Fin m := ⟨k + 1, hk_lt⟩
      have hsum : ∑ i : Fin m, hat1D (x - ((i : ℤ) : ℝ)) =
          hat1D (x - ((i0 : ℤ) : ℝ)) + hat1D (x - ((i1 : ℤ) : ℝ)) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin m)))]
        · exact Finset.sum_pair (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          exact hat1D_sub_int_eq_zero_of_not_mem_pair
            (by rw [← hk_eq]; exact_mod_cast Fin.val_ne_of_ne hi.1)
            (by rw [← hk_eq]; exact_mod_cast
              (show (i : ℕ) ≠ k + 1 from fun h ↦ hi.2 (Fin.ext h)))
      have hi0_cast : ((i0 : ℤ) : ℝ) = (⌊x⌋ : ℝ) := by dsimp [i0]; rw [hk_eq]
      have hi1_cast : ((i1 : ℤ) : ℝ) = (⌊x⌋ : ℝ) + 1 := by
        simp only [i1, Nat.cast_add, Nat.cast_one, ← hk_eq, Int.cast_add, Int.cast_one]
      rw [hsum, hi0_cast, hi1_cast, hat1D_sub_floor_add_floor_add_one]
  eq_zero_outside := fun _ _ _ ↦ by split_ifs; rfl
  nodes_eq := fun _ ↦ rfl
  symm_interior := fun i hi0 _ s hs ↦ by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < (b - a) / (m - 1 : ℝ) := div_pos (sub_pos.mpr hab) (by linarith)
    have hi_lo : a + (b - a) / (m - 1 : ℝ) ≤ a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
      linarith [mul_le_mul_of_nonneg_right this hh.le]
    have hi_hi : a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) + (b - a) / (m - 1 : ℝ) ≤ b := by
      have him1 : ((i : ℕ) + 1 : ℝ) ≤ (m : ℝ) - 1 := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr (by omega : (i : ℕ) + 1 ≤ m - 1)
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      have hmul := mul_le_mul_of_nonneg_right him1 hh.le
      rw [mul_div_cancel₀ (b - a) (by linarith)] at hmul
      linarith
    have _hmem1 : a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) - s ∈ Set.Icc a b :=
      ⟨by linarith [hs.1, hs.2, hi_lo], by linarith [hs.1, hi_hi, hh]⟩
    have _hmem2 : a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) + s ∈ Set.Icc a b :=
      ⟨by linarith [hs.1, hi_lo, hh], by linarith [hs.2, hi_hi]⟩
    split_ifs
    rw [show (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) - s -
      (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)))) / ((b - a) / (m - 1 : ℝ)) =
      -((a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) + s -
      (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)))) / ((b - a) / (m - 1 : ℝ))) by ring, hat1D_neg]
  shift_succ := fun i hi0 _ u hu ↦ by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hh : 0 < (b - a) / (m - 1 : ℝ) := div_pos (sub_pos.mpr hab) (by linarith)
    have ha_pred : a ≤ a + ((i : ℝ) - 1) * ((b - a) / (m - 1 : ℝ)) := by
      have : (0 : ℝ) ≤ (i : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
        linarith
      exact le_add_of_nonneg_right (mul_nonneg this hh.le)
    have hsucc_b : a + ((i : ℝ) + 1) * ((b - a) / (m - 1 : ℝ)) ≤ b := by
      have him1 : ((i : ℕ) + 1 : ℝ) ≤ (m : ℝ) - 1 := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr (by omega : (i : ℕ) + 1 ≤ m - 1)
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      have hmul := mul_le_mul_of_nonneg_right him1 hh.le
      rw [mul_div_cancel₀ (b - a) (by linarith)] at hmul
      linarith
    simp only [Nat.cast_add, Nat.cast_one] at hu
    have _hu_Icc : u ∈ Set.Icc a b := ⟨by linarith [hu.1, ha_pred, hh], hu.2.trans hsucc_b⟩
    have _husub_Icc : u - (b - a) / (m - 1 : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [hu.1, ha_pred], by linarith [hu.2, hsucc_b, hh]⟩
    split_ifs; congr 1; push_cast; ring

/-- Node evaluation for `triangularUniformPartition`. -/
@[simp, grind =]
theorem triangularUniformPartition_nodes (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 2 ≤ m)
    (i : Fin m) :
    (triangularUniformPartition a b hab m hm).nodes i =
      a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)) := by rfl

/-- Pointwise formula for `triangularUniformPartition.basis`. -/
theorem triangularUniformPartition_basis_apply (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 2 ≤ m)
    (i : Fin m) (u : ℝ) :
    (triangularUniformPartition a b hab m hm).basis i u =
      if u ∈ Set.Icc a b then
        hat1D ((u - (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)))) / ((b - a) / (m - 1 : ℝ)))
      else 0 := by rfl

/-- Evaluation of `triangularUniformPartition.basis` on `[a, b]`. -/
@[simp, grind =]
theorem triangularUniformPartition_basis_of_mem {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    (i : Fin m) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    (triangularUniformPartition a b hab m hm).basis i u =
      hat1D ((u - (a + (i : ℝ) * ((b - a) / (m - 1 : ℝ)))) / ((b - a) / (m - 1 : ℝ))) := by
  rw [triangularUniformPartition_basis_apply]; split_ifs; rfl

/-- Step formula for `triangularUniformPartition`. -/
@[simp, grind =]
theorem triangularUniformPartition_step (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 2 ≤ m) :
    (triangularUniformPartition a b hab m hm).step = (b - a) / (m - 1 : ℝ) :=
  FuzzyPartition.step_def _

/-- Additional boundary shift relation `P_1(u) = P_0(u - h)` on `[u_1, u_2]` for the canonical
triangular hat partition when `3 ≤ m`. -/
theorem triangularUniformPartition_shift_second {a b : ℝ} (hab : a < b) {m : ℕ} (hm3 : 3 ≤ m)
    {u : ℝ} (hu : u ∈ Set.Icc
      ((triangularUniformPartition a b hab m (by omega)).nodes ⟨1, by omega⟩)
      ((triangularUniformPartition a b hab m (by omega)).nodes ⟨2, hm3⟩)) :
    (triangularUniformPartition a b hab m (by omega)).basis ⟨1, by omega⟩ u =
      (triangularUniformPartition a b hab m (by omega)).basis ⟨0, by omega⟩
        (u - (b - a) / (m - 1 : ℝ)) := by
  let P := triangularUniformPartition a b hab m (by omega)
  have hu_Icc : u ∈ Set.Icc a b :=
    Set.Icc_subset_Icc (P.nodes_mem_Icc ⟨1, by omega⟩).1 (P.nodes_mem_Icc ⟨2, hm3⟩).2 hu
  have h1 : P.nodes ⟨1, by omega⟩ = a + (b - a) / (m - 1 : ℝ) := by
    rw [triangularUniformPartition_nodes]; simp
  have h2 : P.nodes ⟨2, hm3⟩ ≤ b := (P.nodes_mem_Icc ⟨2, hm3⟩).2
  have hh : 0 < (b - a) / (m - 1 : ℝ) := P.step_def ▸ P.step_pos
  have husub_Icc : u - (b - a) / (m - 1 : ℝ) ∈ Set.Icc a b :=
    ⟨by linarith [hu.1, h1], by linarith [hu.2, h2, hh]⟩
  rw [triangularUniformPartition_basis_of_mem hab (by omega) ⟨1, by omega⟩ hu_Icc,
    triangularUniformPartition_basis_of_mem hab (by omega) ⟨0, by omega⟩ husub_Icc]
  congr 1; simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]; ring

end TriangularPartition

section ClassicalFTransform

variable {a b : ℝ} {m : ℕ}

/-- The $i$-th classical direct $F$-transform component
$F_i[g] = \frac{\int_a^b g(u) P_i(u)\,du}{\int_a^b P_i(u)\,du}$. -/
noncomputable def fTransformComp (P : FuzzyPartition a b m) (g : ℝ → ℝ) (i : Fin m) : ℝ :=
  (∫ u in a..b, g u * P.basis i u) / (∫ u in a..b, P.basis i u)

/-- Definitional unfolding of `fTransformComp`. -/
theorem fTransformComp_def (P : FuzzyPartition a b m) (g : ℝ → ℝ) (i : Fin m) :
    fTransformComp P g i = (∫ u in a..b, g u * P.basis i u) / (∫ u in a..b, P.basis i u) := by rfl

/-- The classical direct $F$-transform vector `i ↦ fTransformComp P g i` of `g` with respect to
`P`. -/
noncomputable def fTransform (P : FuzzyPartition a b m) (g : ℝ → ℝ) : Fin m → ℝ :=
  fun i ↦ fTransformComp P g i

/-- Definitional unfolding of `fTransform`. -/
theorem fTransform_def (P : FuzzyPartition a b m) (g : ℝ → ℝ) :
    fTransform P g = fun i ↦ fTransformComp P g i := by rfl

@[simp, grind =]
theorem fTransform_apply (P : FuzzyPartition a b m) (g : ℝ → ℝ) (i : Fin m) :
    fTransform P g i = fTransformComp P g i := by rfl

/-- The classical inverse $F$-transform $g_m(u) = \sum_{i=0}^{m-1} F_i[g] P_i(u)$. -/
noncomputable def invFTransform (P : FuzzyPartition a b m) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin m, fTransformComp P g i * P.basis i u

/-- Definitional unfolding of `invFTransform`. -/
theorem invFTransform_def (P : FuzzyPartition a b m) (g : ℝ → ℝ) (u : ℝ) :
    invFTransform P g u = ∑ i : Fin m, fTransformComp P g i * P.basis i u := by rfl

/-- Nodal evaluation of the classical inverse $F$-transform: at each node `P.nodes j`,
`invFTransform P g (P.nodes j)` equals `fTransformComp P g j`. -/
@[simp, grind =]
theorem invFTransform_nodes (P : FuzzyPartition a b m) (g : ℝ → ℝ) (j : Fin m) :
    invFTransform P g (P.nodes j) = fTransformComp P g j := by
  simp [invFTransform_def, P.basis_nodes]

/-- Continuity of the classical inverse $F$-transform on `[a, b]`. -/
theorem continuousOn_invFTransform (P : FuzzyPartition a b m) (g : ℝ → ℝ) :
    ContinuousOn (invFTransform P g) (Set.Icc a b) := by
  rw [show invFTransform P g = ∑ i : Fin m, fun u ↦ fTransformComp P g i * P.basis i u from
    funext fun u ↦ by simp [invFTransform_def]]
  exact Finset.sum_induction _ (fun f ↦ ContinuousOn f (Set.Icc a b))
    (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦
      continuousOn_const.mul (P.continuousOn_basis i)

/-- Exactness of `fTransformComp` on constant functions. -/
@[simp]
theorem fTransformComp_const (P : FuzzyPartition a b m) (c : ℝ) (i : Fin m) :
    fTransformComp P (fun _ ↦ c) i = c := by
  rw [fTransformComp_def, intervalIntegral.integral_const_mul]
  exact mul_div_cancel_right₀ c (P.intervalIntegral_basis_pos i).ne'

/-- Additivity of `fTransformComp` on interval-integrable functions. -/
theorem fTransformComp_add (P : FuzzyPartition a b m) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a b)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a b) (i : Fin m) :
    fTransformComp P (fun u ↦ g₁ u + g₂ u) i =
      fTransformComp P g₁ i + fTransformComp P g₂ i := by
  have hcont : ContinuousOn (P.basis i) (Set.uIcc a b) :=
    (Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i
  simp only [fTransformComp_def, add_mul]
  rw [intervalIntegral.integral_add (hg₁.mul_continuousOn hcont) (hg₂.mul_continuousOn hcont),
    add_div]

/-- Scalar homogeneity of `fTransformComp`. -/
theorem fTransformComp_smul (P : FuzzyPartition a b m) (c : ℝ) (g : ℝ → ℝ) (i : Fin m) :
    fTransformComp P (fun u ↦ c * g u) i = c * fTransformComp P g i := by
  simp only [fTransformComp_def, mul_assoc, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- Negation property of `fTransformComp`. -/
theorem fTransformComp_neg (P : FuzzyPartition a b m) (g : ℝ → ℝ) (i : Fin m) :
    fTransformComp P (fun u ↦ -g u) i = -fTransformComp P g i := by
  simp only [fTransformComp_def, neg_mul, intervalIntegral.integral_neg, neg_div]

/-- Subtraction property of `fTransformComp` on interval-integrable functions. -/
theorem fTransformComp_sub (P : FuzzyPartition a b m) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a b)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a b) (i : Fin m) :
    fTransformComp P (fun u ↦ g₁ u - g₂ u) i =
      fTransformComp P g₁ i - fTransformComp P g₂ i := by
  rw [show (fun u ↦ g₁ u - g₂ u) = fun u ↦ g₁ u + (-g₂) u from
    funext fun u ↦ sub_eq_add_neg (g₁ u) (g₂ u), fTransformComp_add P hg₁ hg₂.neg i]
  change fTransformComp P g₁ i + fTransformComp P (fun u ↦ -g₂ u) i =
    fTransformComp P g₁ i - fTransformComp P g₂ i
  rw [fTransformComp_neg, sub_eq_add_neg]

/-- Exactness of the full direct $F$-transform on constant functions. -/
@[simp]
theorem fTransform_const (P : FuzzyPartition a b m) (c : ℝ) :
    fTransform P (fun _ ↦ c) = fun _ ↦ c := by
  ext i; exact fTransformComp_const P c i

/-- Additivity of the full direct $F$-transform on interval-integrable functions. -/
theorem fTransform_add (P : FuzzyPartition a b m) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a b)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a b) :
    fTransform P (fun u ↦ g₁ u + g₂ u) = fTransform P g₁ + fTransform P g₂ := by
  ext i; exact fTransformComp_add P hg₁ hg₂ i

/-- Scalar homogeneity of the full direct $F$-transform. -/
theorem fTransform_smul (P : FuzzyPartition a b m) (c : ℝ) (g : ℝ → ℝ) :
    fTransform P (fun u ↦ c * g u) = c • fTransform P g := by
  ext i; exact fTransformComp_smul P c g i

/-- Outside `[a, b]`, the classical inverse $F$-transform vanishes identically. -/
theorem invFTransform_eq_zero_outside (P : FuzzyPartition a b m) (g : ℝ → ℝ)
    {u : ℝ} (hu : u ∉ Set.Icc a b) :
    invFTransform P g u = 0 := by
  rw [invFTransform_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [P.eq_zero_outside i u hu, mul_zero]

/-- Exactness of the classical inverse $F$-transform on constant functions over `[a, b]`. -/
@[simp]
theorem invFTransform_const (P : FuzzyPartition a b m) (c : ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    invFTransform P (fun _ ↦ c) u = c := by
  simp only [invFTransform_def, fTransformComp_const, ← Finset.mul_sum, P.sum_eq_one u hu,
    mul_one]

/-- Additivity of the classical inverse $F$-transform on interval-integrable functions. -/
theorem invFTransform_add (P : FuzzyPartition a b m) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a b)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a b) (u : ℝ) :
    invFTransform P (fun v ↦ g₁ v + g₂ v) u =
      invFTransform P g₁ u + invFTransform P g₂ u := by
  simp only [invFTransform_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fTransformComp_add P hg₁ hg₂ i, add_mul]

/-- Scalar homogeneity of the classical inverse $F$-transform. -/
theorem invFTransform_smul (P : FuzzyPartition a b m) (c : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    invFTransform P (fun v ↦ c * g v) u = c * invFTransform P g u := by
  simp only [invFTransform_def, fTransformComp_smul, mul_assoc, ← Finset.mul_sum]

/-- Negation property of the classical inverse $F$-transform. -/
theorem invFTransform_neg (P : FuzzyPartition a b m) (g : ℝ → ℝ) (u : ℝ) :
    invFTransform P (fun v ↦ -g v) u = -invFTransform P g u := by
  simp only [invFTransform_def, fTransformComp_neg, neg_mul, Finset.sum_neg_distrib]

/-- Subtraction property of the classical inverse $F$-transform on
interval-integrable functions. -/
theorem invFTransform_sub (P : FuzzyPartition a b m) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a b)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a b) (u : ℝ) :
    invFTransform P (fun v ↦ g₁ v - g₂ v) u =
      invFTransform P g₁ u - invFTransform P g₂ u := by
  rw [show (fun v ↦ g₁ v - g₂ v) = fun v ↦ g₁ v + (-g₂) v from
    funext fun v ↦ sub_eq_add_neg (g₁ v) (g₂ v), invFTransform_add P hg₁ hg₂.neg u]
  change invFTransform P g₁ u + invFTransform P (fun v ↦ -g₂ v) u =
    invFTransform P g₁ u - invFTransform P g₂ u
  rw [invFTransform_neg, sub_eq_add_neg]

/-- On an adjacent nodal subinterval `[u_i, u_{i+1}]`, the classical inverse $F$-transform
reduces to a convex combination of at most two adjacent components. -/
theorem invFTransform_eq_pair_of_mem_Icc (P : FuzzyPartition a b m) (g : ℝ → ℝ)
    {i : Fin m} (hi : (i : ℕ) + 1 < m) {u : ℝ}
    (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨i + 1, hi⟩)) :
    invFTransform P g u =
      fTransformComp P g i * P.basis i u +
        fTransformComp P g ⟨i + 1, hi⟩ * P.basis ⟨i + 1, hi⟩ u := by
  rw [invFTransform_def,
    ← Finset.sum_subset (Finset.subset_univ ({i, ⟨(i : ℕ) + 1, hi⟩} : Finset (Fin m)))]
  · exact Finset.sum_pair (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [P.basis_eq_zero_of_not_adj hi hu hj.1 hj.2, mul_zero]

/-- Range preservation (convexity) of `fTransformComp`: if `g(u) ∈ [lo, hi]` on `[a, b]`, then
`fTransformComp P g i ∈ [lo, hi]`. -/
theorem fTransformComp_mem_Icc_of_mem_Icc (P : FuzzyPartition a b m) {g : ℝ → ℝ} {lo hi : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hlo : ∀ u ∈ Set.Icc a b, lo ≤ g u) (hhi : ∀ u ∈ Set.Icc a b, g u ≤ hi) (i : Fin m) :
    fTransformComp P g i ∈ Set.Icc lo hi := by
  have hpos := P.intervalIntegral_basis_pos i
  have hint_g := hg.mul_continuousOn ((Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i)
  have hmono_lo := intervalIntegral.integral_mono_on P.hab.le
    ((P.intervalIntegrable_basis i).const_mul lo) hint_g
    fun u hu ↦ mul_le_mul_of_nonneg_right (hlo u hu) (P.nonneg i u hu)
  have hmono_hi := intervalIntegral.integral_mono_on P.hab.le
    hint_g ((P.intervalIntegrable_basis i).const_mul hi)
    fun u hu ↦ mul_le_mul_of_nonneg_right (hhi u hu) (P.nonneg i u hu)
  rw [intervalIntegral.integral_const_mul] at hmono_lo hmono_hi
  rw [fTransformComp_def]
  exact ⟨(le_div_iff₀ hpos).mpr hmono_lo, (div_le_iff₀ hpos).mpr hmono_hi⟩

/-- Range preservation of the classical inverse $F$-transform on `[a, b]`. -/
theorem invFTransform_mem_Icc_of_mem_Icc (P : FuzzyPartition a b m) {g : ℝ → ℝ} {lo hi : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hlo : ∀ u ∈ Set.Icc a b, lo ≤ g u) (hhi : ∀ u ∈ Set.Icc a b, g u ≤ hi)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    invFTransform P g u ∈ Set.Icc lo hi := by
  have hcomp := fun i ↦ fTransformComp_mem_Icc_of_mem_Icc P hg hlo hhi i
  rw [invFTransform_def]
  have hsum_lo :
      ∑ i : Fin m, lo * P.basis i u ≤ ∑ i : Fin m, fTransformComp P g i * P.basis i u :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcomp i).1 (P.nonneg i u hu)
  have hsum_hi :
      ∑ i : Fin m, fTransformComp P g i * P.basis i u ≤ ∑ i : Fin m, hi * P.basis i u :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcomp i).2 (P.nonneg i u hu)
  rw [← Finset.mul_sum, P.sum_eq_one u hu, mul_one] at hsum_lo hsum_hi
  exact ⟨hsum_lo, hsum_hi⟩

/-- Positivity preservation of the classical inverse $F$-transform. -/
theorem invFTransform_nonneg_of_nonneg (P : FuzzyPartition a b m) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hnn : ∀ u ∈ Set.Icc a b, 0 ≤ g u) (u : ℝ) :
    0 ≤ invFTransform P g u := by
  by_cases hu : u ∈ Set.Icc a b
  · rw [invFTransform_def]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (P.nonneg i u hu)
    rw [fTransformComp_def]
    have hint_g := hg.mul_continuousOn ((Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i)
    have h0 := intervalIntegral.integral_mono_on P.hab.le
      (intervalIntegrable_const (c := (0 : ℝ))) hint_g
      fun v hv ↦ mul_nonneg (hnn v hv) (P.nonneg i v hv)
    rw [intervalIntegral.integral_zero] at h0
    exact div_nonneg h0 (P.intervalIntegral_basis_pos i).le
  · rw [invFTransform_eq_zero_outside P g hu]

/-- Monotonicity of the classical inverse $F$-transform on interval-integrable functions. -/
theorem invFTransform_le_of_le (P : FuzzyPartition a b m) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume a b)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume a b)
    (hle : ∀ u ∈ Set.Icc a b, g₁ u ≤ g₂ u) (u : ℝ) :
    invFTransform P g₁ u ≤ invFTransform P g₂ u := by
  have hsub := invFTransform_nonneg_of_nonneg P (hg₂.sub hg₁)
    (fun v hv ↦ sub_nonneg.mpr (hle v hv)) u
  rw [invFTransform_sub P hg₂ hg₁ u, sub_nonneg] at hsub
  exact hsub

/-- Simplified formula for the first direct $F$-transform component on an $h$-uniform partition
with $m \ge 3$. -/
theorem UniformFuzzyPartition.fTransformComp_zero_eq (P : UniformFuzzyPartition a b m)
    (hm3 : 3 ≤ m) (g : ℝ → ℝ) :
    fTransformComp P.toFuzzyPartition g ⟨0, by omega⟩ =
      (2 / P.step) * ∫ u in a..b, g u * P.basis ⟨0, by omega⟩ u := by
  rw [fTransformComp_def, P.integral_basis_zero hm3]; ring

/-- Simplified formula for the last direct $F$-transform component on an $h$-uniform partition
with $m \ge 3$. -/
theorem UniformFuzzyPartition.fTransformComp_last_eq (P : UniformFuzzyPartition a b m)
    (hm3 : 3 ≤ m) (g : ℝ → ℝ) :
    fTransformComp P.toFuzzyPartition g ⟨m - 1, by omega⟩ =
      (2 / P.step) * ∫ u in a..b, g u * P.basis ⟨m - 1, by omega⟩ u := by
  rw [fTransformComp_def, P.integral_basis_last hm3]; ring

/-- Simplified formula for an interior direct $F$-transform component (`0 < i`, `i + 1 < m`) on
an $h$-uniform partition with $m \ge 3$. -/
theorem UniformFuzzyPartition.fTransformComp_interior_eq (P : UniformFuzzyPartition a b m)
    (hm3 : 3 ≤ m) (g : ℝ → ℝ) (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    fTransformComp P.toFuzzyPartition g i =
      (1 / P.step) * ∫ u in a..b, g u * P.basis i u := by
  rw [fTransformComp_def, P.integral_basis_interior hm3 i hi0 hi1]; ring

end ClassicalFTransform

section Witnesses

/-- Non-vacuity witness: explicit evaluation of the canonical 3-node triangular uniform partition
on `[0, 2]` (step `1`, nodes `0, 1, 2`), verifying node values, interior basis values, basis
integrals (`1 / 2`, `1`, `1 / 2`), and constancy of the classical direct and inverse
$F$-transform. -/
theorem triangularUniformPartition_witness_three :
    let P := triangularUniformPartition 0 2 (by norm_num) 3 (by norm_num)
    P.step = 1 ∧ P.nodes ⟨0, by norm_num⟩ = 0 ∧ P.nodes ⟨1, by norm_num⟩ = 1 ∧
    P.nodes ⟨2, by norm_num⟩ = 2 ∧ P.basis ⟨1, by norm_num⟩ (1 / 2) = 1 / 2 ∧
    (∫ u in (0 : ℝ)..2, P.basis ⟨0, by norm_num⟩ u) = 1 / 2 ∧
    (∫ u in (0 : ℝ)..2, P.basis ⟨1, by norm_num⟩ u) = 1 ∧
    (∫ u in (0 : ℝ)..2, P.basis ⟨2, by norm_num⟩ u) = 1 / 2 ∧
    fTransformComp P.toFuzzyPartition (fun _ ↦ 3) ⟨1, by norm_num⟩ = 3 ∧
    invFTransform P.toFuzzyPartition (fun _ ↦ 3) (1 / 2) = 3 := by
  intro P; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [triangularUniformPartition_step]; norm_num
  · rw [triangularUniformPartition_nodes]; norm_num
  · rw [triangularUniformPartition_nodes]; norm_num
  · rw [triangularUniformPartition_nodes]; norm_num
  · rw [triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) ⟨1, by norm_num⟩
      (by norm_num), hat1D_def]; norm_num
  · rw [P.integral_basis_zero (by norm_num), triangularUniformPartition_step]; norm_num
  · rw [P.integral_basis_interior (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num),
      triangularUniformPartition_step]; norm_num
  · rw [P.integral_basis_last (by norm_num), triangularUniformPartition_step]; norm_num
  · exact fTransformComp_const P.toFuzzyPartition 3 ⟨1, by norm_num⟩
  · exact invFTransform_const P.toFuzzyPartition 3 (by norm_num)

/-- Domain and boundary sharpness witness on `[0, 2]`: outside `[0, 2]` (at `u = -1`),
`invFTransform` vanishes on nonzero constants (showing `u ∈ Set.Icc a b` is essential in
`invFTransform_const`), while on `g(u) = u` the first boundary component equals `1 / 3 ≠ 0`
(showing that boundary $F$-transform components do not reproduce non-constant affine functions at
endpoints). -/
theorem invFTransform_sharpness_outside_and_boundary :
    let P := triangularUniformPartition 0 2 (by norm_num) 3 (by norm_num)
    invFTransform P.toFuzzyPartition (fun _ ↦ 3) (-1) = 0 ∧
    invFTransform P.toFuzzyPartition (fun u ↦ u) 0 = 1 / 3 := by
  intro P
  refine ⟨invFTransform_eq_zero_outside P.toFuzzyPartition (fun _ ↦ 3) (by simp), ?_⟩
  have hn0 : P.nodes ⟨0, by norm_num⟩ = 0 := by rw [triangularUniformPartition_nodes]; norm_num
  have hn1 : P.nodes ⟨1, by norm_num⟩ = 1 := by rw [triangularUniformPartition_nodes]; norm_num
  have hnode := invFTransform_nodes P.toFuzzyPartition (fun u ↦ u) ⟨0, by norm_num⟩
  rw [hn0] at hnode; rw [hnode, P.fTransformComp_zero_eq (by norm_num),
    triangularUniformPartition_step]
  have hint1 : IntervalIntegrable (fun u ↦ u * P.basis ⟨0, by norm_num⟩ u)
      MeasureTheory.volume 0 1 :=
    (continuous_id.continuousOn.mul ((P.continuousOn_basis ⟨0, by norm_num⟩).mono
      (Set.Icc_subset_Icc le_rfl (by norm_num)))).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun u ↦ u * P.basis ⟨0, by norm_num⟩ u)
      MeasureTheory.volume 1 2 :=
    (continuous_id.continuousOn.mul ((P.continuousOn_basis ⟨0, by norm_num⟩).mono
      (Set.Icc_subset_Icc zero_le_one le_rfl))).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hz : ∫ u in (1 : ℝ)..2, u * P.basis ⟨0, by norm_num⟩ u = 0 := by
    have hcongr : Set.EqOn (fun u ↦ u * P.basis ⟨0, by norm_num⟩ u) (fun _ ↦ (0 : ℝ))
        (Set.uIcc 1 2) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu; dsimp only
      rw [P.eq_zero_of_right_le ⟨0, by norm_num⟩ (by norm_num) u
        ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1, hn1]), mul_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have h1 : ∫ u in (0 : ℝ)..1, u * P.basis ⟨0, by norm_num⟩ u = 1 / 6 := by
    have hcongr : Set.EqOn (fun u ↦ u * P.basis ⟨0, by norm_num⟩ u)
        (fun u : ℝ ↦ u - u ^ 2) (Set.uIcc 0 1) := fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; dsimp only [P]
      rw [triangularUniformPartition_basis_of_mem (by norm_num) (by norm_num) ⟨0, by norm_num⟩
        ⟨hu.1, by linarith [hu.2]⟩]
      have hsub : (u - (0 + ((⟨0, by norm_num⟩ : Fin 3) : ℝ) * ((2 - 0) / ((3 : ℕ) - 1 : ℝ)))) /
          ((2 - 0) / ((3 : ℕ) - 1 : ℝ)) = u := by norm_num
      rw [hsub, hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩),
        abs_of_nonneg hu.1]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      (continuous_id'.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
      integral_id, integral_pow]; norm_num
  rw [h1, hz]; norm_num

end Witnesses

end NumericalAnalysis
