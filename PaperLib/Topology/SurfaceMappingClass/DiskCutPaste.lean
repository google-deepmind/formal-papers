module

public import PaperLib.Topology.SurfaceMappingClass.DiskPolygon

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Maps.Basic

/-!
# Cut-and-Paste Operations on Disk Polygon Quotients

Proves the two topological cut-and-paste homeomorphisms on `DiskPolyQuotient`:
- `TopologicalSpace.diskPolyQuotientCancel`: collapsing a pair of adjacent sides paired with
  opposite orientation (`p 0 = 1`) from an `(m + 2)`-gon to an `m`-gon.
- `TopologicalSpace.diskPolyQuotientCutReglue`: cutting an `n`-gon along the chord from vertex `0`
  to vertex `k` (`2 ≤ k`, `k + 2 ≤ n`) and regluing along side `0` and its partner `p 0`
  (assuming `k ≤ (p 0).val`), obtaining an `n`-gon with conjugated side-pairing `cutRegluePerm`.
-/

public section

noncomputable section

open Complex Real Set unitInterval

namespace TopologicalSpace

/-! ### Section 1: Adjacent-Pair Cancellation -/

section AdjacentCancel

private lemma val_one_fin_add_two (m : ℕ) : (1 : Fin (m + 2)).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma cancel_ge_two {m : ℕ} (p : Equiv.Perm (Fin (m + 2)))
    (hp : Function.Involutive p) (h01 : p 0 = 1) (i : Fin m) :
    2 ≤ (p ⟨i.val + 2, by omega⟩).val := by
  have hp1 : p 1 = 0 := by rw [← h01, hp]
  have hv1 : (1 : Fin (m + 2)).val = 1 := val_one_fin_add_two m
  by_contra hlt; push Not at hlt
  have hcases : (p ⟨i.val + 2, by omega⟩).val = 0 ∨
      (p ⟨i.val + 2, by omega⟩).val = 1 := by omega
  rcases hcases with h0 | h1
  · have := congrArg p (Fin.ext h0 : p ⟨i.val + 2, by omega⟩ = 0)
    rw [hp, h01] at this
    have hv := congrArg Fin.val this; rw [hv1] at hv; dsimp at hv; omega
  · have := congrArg p (Fin.ext (h1.trans hv1.symm) : p ⟨i.val + 2, by omega⟩ = 1)
    rw [hp, hp1] at this
    have hv := congrArg Fin.val this; dsimp at hv; omega

/-- Underlying function for `cancelPerm`. -/
@[expose] def cancelPermFun {m : ℕ} (p : Equiv.Perm (Fin (m + 2))) (i : Fin m) : Fin m :=
  ⟨(p ⟨i.val + 2, by omega⟩).val - 2, by
    have := (p ⟨i.val + 2, by omega⟩).isLt
    have := i.isLt; omega⟩

/-- Induced side-pairing permutation on `Fin m` after cancelling adjacent paired sides `0` and `1`
of an `(m + 2)`-gon. -/
@[expose] def cancelPerm {m : ℕ} (p : Equiv.Perm (Fin (m + 2)))
    (hp : Function.Involutive p) (h01 : p 0 = 1) : Equiv.Perm (Fin m) :=
  Function.Involutive.toPerm (cancelPermFun p) fun i ↦ Fin.ext <| by
    have h2 := cancel_ge_two p hp h01 i
    have hidx : (⟨(p ⟨i.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin (m + 2)) =
        p ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp only [cancelPermFun]; rw [hidx, hp]; dsimp; omega

@[simp]
theorem cancelPerm_apply {m : ℕ} (p : Equiv.Perm (Fin (m + 2)))
    (hp : Function.Involutive p) (h01 : p 0 = 1) (i : Fin m) :
    (cancelPerm p hp h01 i).val = (p ⟨i.val + 2, by omega⟩).val - 2 := rfl

theorem cancelPerm_involutive {m : ℕ} (p : Equiv.Perm (Fin (m + 2)))
    (hp : Function.Involutive p) (h01 : p 0 = 1) :
    Function.Involutive (cancelPerm p hp h01) := fun i ↦ by
  unfold cancelPerm
  exact Function.Involutive.toPerm_involutive _ i

theorem cancelPerm_ne {m : ℕ} (p : Equiv.Perm (Fin (m + 2)))
    (hp : Function.Involutive p) (hne : ∀ i, p i ≠ i) (h01 : p 0 = 1) (i : Fin m) :
    cancelPerm p hp h01 i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [cancelPerm_apply] at hv
  have hge2 := cancel_ge_two p hp h01 i
  exact hne ⟨i.val + 2, by omega⟩ (Fin.ext (by dsimp; omega))

/-- Adjacent-pair cancellation: if sides `0` and `1` of an `(m + 2)`-gon are paired with opposite
orientation (`p 0 = 1`), collapsing them yields a homeomorphism onto the `m`-gon quotient. -/
def diskPolyQuotientCancel {m : ℕ} [NeZero m] (p : Equiv.Perm (Fin (m + 2)))
    (hp : Function.Involutive p) (h01 : p 0 = 1) :
    DiskPolyQuotient (m + 2) p ≃ₜ DiskPolyQuotient m (cancelPerm p hp h01) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hnR : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc0 : (0 : ℝ) < 2 / ((m + 2 : ℕ) : ℝ) := by positivity
  have hc1 : (2 : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 :=
    (div_lt_one hnR).mpr (by exact_mod_cast (by omega : 2 < m + 2))
  let sqDisk : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z ↦
    ⟨z.val ^ 2, by
      have hz : ‖z.val‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow]; nlinarith [norm_nonneg z.val]⟩
  have hsq_cont : Continuous sqDisk := Continuous.subtype_mk (continuous_subtypeVal.pow 2) _
  let q : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 :=
    fun z ↦ sqDisk (diskToLowerHalf (diskAngularHomeo (2 / ((m + 2 : ℕ) : ℝ)) hc0 hc1 z))
  have hq_cont : Continuous q :=
    hsq_cont.comp (continuous_diskToLowerHalf.comp (Homeomorph.continuous _))
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨⟨r, v⟩, rfl⟩ := diskPolarMap_surjective y
    let v' : I := ⟨1 / 2 + (v : ℝ) / 2, by linarith [v.property.1], by linarith [v.property.2]⟩
    let r' : I := ⟨Real.sqrt (r : ℝ), Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr r.property.2⟩
    let w : Metric.closedBall (0 : ℂ) 1 := diskPolarMap (r', v')
    have hw_im : w.val.im ≤ 0 := by
      rw [show w.val = (r' : ℝ) • Complex.exp (2 * Real.pi * Complex.I * (v' : ℝ)) from
        diskPolarMap_val (r', v')]
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      have harg : 2 * ↑Real.pi * Complex.I * ((v' : ℝ) : ℂ) =
          ((2 * Real.pi * (v' : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
      have hsin : Real.sin (2 * Real.pi * (v' : ℝ)) ≤ 0 := by
        rw [show Real.sin (2 * Real.pi * (v' : ℝ)) =
            -Real.sin (2 * Real.pi - 2 * Real.pi * (v' : ℝ)) by
          rw [Real.sin_two_pi_sub, neg_neg]]
        have hnn := Real.sin_nonneg_of_mem_Icc
          (show 2 * Real.pi - 2 * Real.pi * (v' : ℝ) ∈ Set.Icc 0 Real.pi by
            dsimp only [v']; constructor <;> nlinarith [Real.pi_pos, v.property.1, v.property.2])
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos r'.property.1 hsin
    obtain ⟨u, hu⟩ := diskToLowerHalf_surj_of_nonpos hw_im
    refine ⟨(diskAngularHomeo _ hc0 hc1).symm u, Subtype.ext ?_⟩
    change (diskToLowerHalf (diskAngularHomeo _ hc0 hc1
      ((diskAngularHomeo _ hc0 hc1).symm u))).val ^ 2 = (diskPolarMap (r, v)).val
    rw [Homeomorph.apply_symm_apply, hu, diskPolarMap_val, diskPolarMap_val]
    simp only [Complex.real_smul, mul_pow, ← Complex.exp_natCast_mul]
    have hr2 : ((r' : ℝ) : ℂ) ^ 2 = ((r : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt r.property.1
    rw [hr2]; congr 1
    have harg : (2 : ℕ) * (2 * ↑Real.pi * Complex.I * ((v' : ℝ) : ℂ)) =
        2 * ↑Real.pi * Complex.I * ((v : ℝ) : ℂ) + 2 * ↑Real.pi * Complex.I := by
      dsimp only [v']; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hq : Topology.IsQuotientMap q := by
    have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact Topology.IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  have hq_arc0 : ∀ t : I,
      (diskAngularHomeo (2 / ((m + 2 : ℕ) : ℝ)) hc0 hc1
        ⟨diskArc (m + 2) 0 t, diskArc_mem_closedBall (m + 2) 0 t⟩).val =
        Complex.exp (Real.pi * Complex.I * ((t : ℝ) / 2)) := fun t ↦ by
    have h1n : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
    let u : I := ⟨(t : ℝ) / ((m + 2 : ℕ) : ℝ), div_nonneg t.property.1 hnR.le,
      (div_le_one hnR).mpr (by linarith [t.property.2])⟩
    have hpol : (⟨diskArc (m + 2) 0 t, diskArc_mem_closedBall (m + 2) 0 t⟩ :
        Metric.closedBall (0 : ℂ) 1) = diskPolarMap (1, u) := Subtype.ext <| by
      change diskArc (m + 2) 0 t = (diskPolarMap (1, u)).val
      rw [diskPolarMap_val, diskArc_def]
      simp only [Set.Icc.coe_one, one_smul, u, Fin.val_zero, Nat.cast_zero]
      congr 1; push_cast; ring
    rw [hpol, diskAngularHomeo_polar]; simp only [Set.Icc.coe_one, one_smul]
    have hle : (u : ℝ) ≤ 2 / ((m + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [t.property.2]) hnR.le
    have hpl : plSplitFun (2 / ((m + 2 : ℕ) : ℝ)) (u : ℝ) = (t : ℝ) / 4 := by
      rw [plSplitFun_def, ite_eq_left hle]; dsimp only [u]; field_simp [hnR.ne']; ring
    rw [hpl]; congr 1; push_cast; ring
  have hq_arc1 : ∀ t : I,
      (diskAngularHomeo (2 / ((m + 2 : ℕ) : ℝ)) hc0 hc1
        ⟨diskArc (m + 2) 1 t, diskArc_mem_closedBall (m + 2) 1 t⟩).val =
        Complex.exp (Real.pi * Complex.I * ((1 + (t : ℝ)) / 2)) := fun t ↦ by
    have h2n : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    let u : I := ⟨(1 + (t : ℝ)) / ((m + 2 : ℕ) : ℝ), div_nonneg (by linarith [t.property.1]) hnR.le,
      (div_le_one hnR).mpr (by linarith [t.property.2])⟩
    have hv1 : (1 : Fin (m + 2)).val = 1 := val_one_fin_add_two m
    have hpol : (⟨diskArc (m + 2) 1 t, diskArc_mem_closedBall (m + 2) 1 t⟩ :
        Metric.closedBall (0 : ℂ) 1) = diskPolarMap (1, u) := Subtype.ext <| by
      change diskArc (m + 2) 1 t = (diskPolarMap (1, u)).val
      rw [diskPolarMap_val, diskArc_def]
      simp only [Set.Icc.coe_one, one_smul, u, hv1, Nat.cast_one]
      congr 1; push_cast; ring
    rw [hpol, diskAngularHomeo_polar]; simp only [Set.Icc.coe_one, one_smul]
    have hle : (u : ℝ) ≤ 2 / ((m + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [t.property.2]) hnR.le
    have hpl : plSplitFun (2 / ((m + 2 : ℕ) : ℝ)) (u : ℝ) = (1 + (t : ℝ)) / 4 := by
      rw [plSplitFun_def, ite_eq_left hle]; dsimp only [u]; field_simp [hnR.ne']; ring
    rw [hpl]; congr 1; push_cast; ring
  have hq_arc_rest : ∀ (j : Fin m) (t : I),
      (q ⟨diskArc (m + 2) ⟨j.val + 2, by omega⟩ t, diskArc_mem_closedBall (m + 2) _ t⟩).val =
        diskArc m j t := fun j t ↦ by
    have hj3 : ((j.val + 2 : ℕ) : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j.val + 3 ≤ m + 2)
    let u : I := ⟨(((j.val + 2 : ℕ) : ℝ) + (t : ℝ)) / ((m + 2 : ℕ) : ℝ),
      div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hnR.le,
      (div_le_one hnR).mpr (by linarith [t.property.2])⟩
    have hpol : (⟨diskArc (m + 2) ⟨j.val + 2, by omega⟩ t, diskArc_mem_closedBall (m + 2) _ t⟩ :
        Metric.closedBall (0 : ℂ) 1) = diskPolarMap (1, u) := Subtype.ext <| by
      change diskArc (m + 2) ⟨j.val + 2, by omega⟩ t = (diskPolarMap (1, u)).val
      rw [diskPolarMap_val, diskArc_def]
      simp only [Set.Icc.coe_one, one_smul, u]; congr 1; push_cast; ring
    let v : I := ⟨1 / 2 + ((j.val : ℝ) + (t : ℝ)) / (2 * (m : ℝ)),
      by have : 0 ≤ ((j.val : ℝ) + (t : ℝ)) / (2 * (m : ℝ)) :=
           div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (by positivity)
         linarith,
      by have hj : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
         have hle : ((j.val : ℝ) + (t : ℝ)) / (2 * (m : ℝ)) ≤ 1 / 2 :=
           (div_le_iff₀ (by positivity)).mpr (by linarith [t.property.2])
         linarith⟩
    have h_ang : diskAngularHomeo (2 / ((m + 2 : ℕ) : ℝ)) hc0 hc1 (diskPolarMap (1, u)) =
        diskPolarMap (1, v) := by
      apply Subtype.ext; rw [diskAngularHomeo_polar, diskPolarMap_val]
      simp only [Set.Icc.coe_one, one_smul]
      have hpl : plSplitFun (2 / ((m + 2 : ℕ) : ℝ)) (u : ℝ) = (v : ℝ) := by
        rw [plSplitFun_def]; split_ifs with hle
        · have hjt0 : (j.val : ℝ) + (t : ℝ) = 0 := by
            have := (div_le_div_iff_of_pos_right hnR).mp hle
            push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) j.val, t.property.1]
          have hu_eq : (u : ℝ) = 2 / ((m + 2 : ℕ) : ℝ) := by
            dsimp only [u]; push_cast; rw [show (j.val : ℝ) + 2 + (t : ℝ) = 2 by linarith]
          dsimp only [v]; rw [hu_eq, hjt0, zero_div, add_zero]; field_simp [hnR.ne']
        · have h1c : 1 - 2 / ((m + 2 : ℕ) : ℝ) = (m : ℝ) / ((m + 2 : ℕ) : ℝ) := by
            push_cast; field_simp [hnR.ne']; ring
          rw [h1c]; dsimp only [u, v]; push_cast; field_simp [hnR.ne', hmR.ne']; ring
      rw [hpl]
    have hlo : diskToLowerHalf (diskPolarMap (1, v)) = diskPolarMap (1, v) := by
      refine diskToLowerHalf_eq_self_of_lower ?_ ?_
      · rw [diskPolarMap_val]; simp only [Set.Icc.coe_one, one_smul, norm_exp_two_pi_I_mul]
      · rw [diskPolarMap_val]; simp only [Set.Icc.coe_one, one_smul]
        have harg : 2 * ↑Real.pi * Complex.I * ((v : ℝ) : ℂ) =
            ((2 * Real.pi * (v : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_im]
        rw [show Real.sin (2 * Real.pi * (v : ℝ)) =
            -Real.sin (2 * Real.pi - 2 * Real.pi * (v : ℝ)) by
          rw [Real.sin_two_pi_sub, neg_neg]]
        have hv_ge : 1 / 2 ≤ (v : ℝ) := by
          dsimp only [v]; have : 0 ≤ ((j.val : ℝ) + (t : ℝ)) / (2 * (m : ℝ)) :=
            div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (by positivity)
          linarith
        have hnn := Real.sin_nonneg_of_mem_Icc
          (show 2 * Real.pi - 2 * Real.pi * (v : ℝ) ∈ Set.Icc 0 Real.pi by
            constructor <;> nlinarith [Real.pi_pos, v.property.2])
        linarith
    change (diskToLowerHalf (diskAngularHomeo _ hc0 hc1 _)).val ^ 2 = diskArc m j t
    rw [hpol, h_ang, hlo, diskPolarMap_val, diskArc_def]
    simp only [Set.Icc.coe_one, one_smul, ← Complex.exp_natCast_mul]
    have harg : (2 : ℕ) * (2 * ↑Real.pi * Complex.I * ((v : ℝ) : ℂ)) =
        2 * ↑Real.pi * Complex.I * ((j.val : ℝ) + (t : ℝ)) / (m : ℂ) +
          2 * ↑Real.pi * Complex.I := by
      dsimp only [v]; push_cast; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine quotientHomeomorphOfQuotientMap hq ?_ ?_ ?_
  · intro x₁ x₂ hqeq
    have hsq : (diskToLowerHalf (diskAngularHomeo _ hc0 hc1 x₁)).val ^ 2 =
        (diskToLowerHalf (diskAngularHomeo _ hc0 hc1 x₂)).val ^ 2 := congrArg Subtype.val hqeq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · have h1 := (diskAngularHomeo _ hc0 hc1).injective
        (diskToLowerHalf_injective (Subtype.ext heq))
      rw [h1]; exact Relation.EqvGen.refl _
    · set a₁ := diskAngularHomeo _ hc0 hc1 x₁
      set a₂ := diskAngularHomeo _ hc0 hc1 x₂
      have him1_le := diskToLowerHalf_im_nonpos a₁
      have him2_le := diskToLowerHalf_im_nonpos a₂
      have him_neg : (diskToLowerHalf a₁).val.im = -(diskToLowerHalf a₂).val.im :=
        congrArg Complex.im hneg
      have him1_0 : (diskToLowerHalf a₁).val.im = 0 := by linarith
      have him2_0 : (diskToLowerHalf a₂).val.im = 0 := by linarith
      have ha1_im : a₁.val.im = Real.sqrt (1 - a₁.val.re ^ 2) := by
        rw [diskToLowerHalf_im] at him1_0; linarith
      have ha2_im : a₂.val.im = Real.sqrt (1 - a₂.val.re ^ 2) := by
        rw [diskToLowerHalf_im] at him2_0; linarith
      have hre_neg : a₁.val.re = -a₂.val.re := by
        have := congrArg Complex.re hneg
        rwa [Complex.neg_re, diskToLowerHalf_re, diskToLowerHalf_re] at this
      have ⟨hx1, _⟩ := abs_re_le_one_of_mem_closedBall a₁.property
      have hx1_abs : a₁.val.re ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; exact hx1)
      have hx2_abs : a₂.val.re ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hx1_abs.2], by linarith [hx1_abs.1]⟩
      by_cases hre_nonneg : 0 ≤ a₁.val.re
      · let t : I := ⟨2 * Real.arccos a₁.val.re / Real.pi,
          div_nonneg (mul_nonneg two_pos.le (Real.arccos_nonneg _)) Real.pi_pos.le,
          (div_le_one Real.pi_pos).mpr (by
            have := Real.arccos_le_pi_div_two.mpr hre_nonneg; linarith)⟩
        have ha1_eq : a₁.val = Complex.exp (Real.pi * Complex.I * ((t : ℝ) / 2)) := by
          have harg : Real.pi * Complex.I * (((t : ℝ) : ℂ) / 2) =
              (Real.arccos a₁.val.re : ℂ) * Complex.I := by
            dsimp only [t]; push_cast
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [hpi]
          rw [harg]
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re]; exact (Real.cos_arccos hx1_abs.1 hx1_abs.2).symm
          · rw [Complex.exp_ofReal_mul_I_im]; simp [Real.sin_arccos, ha1_im]
        have ha2_eq : a₂.val =
            Complex.exp (Real.pi * Complex.I * ((1 + (unitInterval.symm t : ℝ)) / 2)) := by
          have harg : Real.pi * Complex.I * ((1 + ((unitInterval.symm t : ℝ) : ℂ)) / 2) =
              ((Real.pi - Real.arccos a₁.val.re : ℝ) : ℂ) * Complex.I := by
            dsimp only [t]; rw [unitInterval.coe_symm_eq]; push_cast
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [hpi]; ring
          rw [harg]
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub,
              Real.cos_arccos hx1_abs.1 hx1_abs.2]; linarith
          · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arccos, ha2_im, hre_neg]
            ring_nf
        have hx1_eq : x₁ = ⟨diskArc (m + 2) 0 t, diskArc_mem_closedBall _ _ _⟩ :=
          (diskAngularHomeo _ hc0 hc1).injective (Subtype.ext (ha1_eq.trans (hq_arc0 t).symm))
        have hx2_eq : x₂ =
            ⟨diskArc (m + 2) 1 (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩ :=
          (diskAngularHomeo _ hc0 hc1).injective (Subtype.ext (ha2_eq.trans (hq_arc1 _).symm))
        exact Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr
          ⟨0, t, congrArg Subtype.val hx1_eq, h01 ▸ congrArg Subtype.val hx2_eq⟩)
      · push Not at hre_nonneg
        have hre2_nonneg : 0 ≤ a₂.val.re := by linarith
        let t : I := ⟨2 * Real.arccos a₂.val.re / Real.pi,
          div_nonneg (mul_nonneg two_pos.le (Real.arccos_nonneg _)) Real.pi_pos.le,
          (div_le_one Real.pi_pos).mpr (by
            have := Real.arccos_le_pi_div_two.mpr hre2_nonneg; linarith)⟩
        have ha2_eq : a₂.val = Complex.exp (Real.pi * Complex.I * ((t : ℝ) / 2)) := by
          have harg : Real.pi * Complex.I * (((t : ℝ) : ℂ) / 2) =
              (Real.arccos a₂.val.re : ℂ) * Complex.I := by
            dsimp only [t]; push_cast
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [hpi]
          rw [harg]
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re]; exact (Real.cos_arccos hx2_abs.1 hx2_abs.2).symm
          · rw [Complex.exp_ofReal_mul_I_im]; simp [Real.sin_arccos, ha2_im]
        have ha1_eq : a₁.val =
            Complex.exp (Real.pi * Complex.I * ((1 + (unitInterval.symm t : ℝ)) / 2)) := by
          have harg : Real.pi * Complex.I * ((1 + ((unitInterval.symm t : ℝ) : ℂ)) / 2) =
              ((Real.pi - Real.arccos a₂.val.re : ℝ) : ℂ) * Complex.I := by
            dsimp only [t]; rw [unitInterval.coe_symm_eq]; push_cast
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [hpi]; ring
          rw [harg]
          apply Complex.ext
          · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub,
              Real.cos_arccos hx2_abs.1 hx2_abs.2]; linarith
          · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arccos, ha1_im, hre_neg]
            ring_nf
        have hx2_eq : x₂ = ⟨diskArc (m + 2) 0 t, diskArc_mem_closedBall _ _ _⟩ :=
          (diskAngularHomeo _ hc0 hc1).injective (Subtype.ext (ha2_eq.trans (hq_arc0 t).symm))
        have hx1_eq : x₁ =
            ⟨diskArc (m + 2) 1 (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩ :=
          (diskAngularHomeo _ hc0 hc1).injective (Subtype.ext (ha1_eq.trans (hq_arc1 _).symm))
        exact (Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr
          ⟨0, t, congrArg Subtype.val hx2_eq, h01 ▸ congrArg Subtype.val hx1_eq⟩)).symm
  · intro x₁ x₂ hrel
    obtain ⟨i, t, hx₁, hx₂⟩ := (diskPolyRel_iff _ _ _ _).mp hrel
    have hq01 : ∀ s : I,
        q ⟨diskArc (m + 2) 0 s, diskArc_mem_closedBall _ _ _⟩ =
          q ⟨diskArc (m + 2) 1 (unitInterval.symm s), diskArc_mem_closedBall _ _ _⟩ := fun s ↦ by
      apply Subtype.ext
      change (diskToLowerHalf (diskAngularHomeo _ hc0 hc1 _)).val ^ 2 =
        (diskToLowerHalf (diskAngularHomeo _ hc0 hc1 _)).val ^ 2
      have ha0 := hq_arc0 s
      have ha1 := hq_arc1 (unitInterval.symm s)
      have harg0 : Real.pi * Complex.I * ((s : ℝ) / 2) =
          ((Real.pi * (s : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have harg1 : Real.pi * Complex.I * ((1 + (unitInterval.symm s : ℝ)) / 2) =
          ((Real.pi - Real.pi * (s : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by
        rw [unitInterval.coe_symm_eq]; push_cast; ring
      have hsin0 : 0 ≤ Real.sin (Real.pi * (s : ℝ) / 2) :=
        Real.sin_nonneg_of_mem_Icc ⟨by positivity [s.property.1], by nlinarith [Real.pi_pos,
            s.property.2]⟩
      have hl0 := diskToLowerHalf_eq_re_of_upper
        (by rw [ha0, harg0, Complex.norm_exp_ofReal_mul_I])
        (by rw [ha0, harg0, Complex.exp_ofReal_mul_I_im]; exact hsin0)
      have hl1 := diskToLowerHalf_eq_re_of_upper
        (by rw [ha1, harg1, Complex.norm_exp_ofReal_mul_I])
        (by rw [ha1, harg1, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]; exact hsin0)
      rw [hl0, hl1, ha0, ha1, harg0, harg1, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      push_cast; ring
    by_cases hi0 : i = 0
    · subst hi0
      have hx1' : x₁ = ⟨diskArc (m + 2) 0 t, diskArc_mem_closedBall _ _ _⟩ := Subtype.ext hx₁
      have hx2' : x₂ = ⟨diskArc (m + 2) 1 (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩ :=
        Subtype.ext (h01 ▸ hx₂)
      rw [hx1', hx2', hq01 t]; exact Relation.EqvGen.refl _
    · by_cases hi1 : i = 1
      · subst hi1
        have hp1 : p 1 = 0 := by rw [← h01, hp]
        have hx1' : x₁ = ⟨diskArc (m + 2) 1 (unitInterval.symm (unitInterval.symm t)),
            diskArc_mem_closedBall _ _ _⟩ := Subtype.ext (by simpa using hx₁)
        have hx2' : x₂ = ⟨diskArc (m + 2) 0 (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩ :=
          Subtype.ext (hp1 ▸ hx₂)
        rw [hx1', hx2', hq01 (unitInterval.symm t)]; exact Relation.EqvGen.refl _
      · have hi2 : 2 ≤ i.val := by
          have hv1 := val_one_fin_add_two m
          by_contra hlt; push Not at hlt
          have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h0 | h1
          · exact hi0 (Fin.ext h0)
          · exact hi1 (Fin.ext (h1.trans hv1.symm))
        let j : Fin m := ⟨i.val - 2, by omega⟩
        have hj_eq : (⟨j.val + 2, by omega⟩ : Fin (m + 2)) = i := Fin.ext (by dsimp [j]; omega)
        have hpi2 : 2 ≤ (p i).val := by rw [← hj_eq]; exact cancel_ge_two p hp h01 j
        have hcp_eq : (⟨(cancelPerm p hp h01 j).val + 2, by omega⟩ : Fin (m + 2)) = p i :=
          Fin.ext <| by
            change (cancelPerm p hp h01 j).val + 2 = (p i).val
            rw [cancelPerm_apply, hj_eq]; omega
        refine Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr ⟨j, t, ?_, ?_⟩)
        · rw [show x₁ = ⟨diskArc (m + 2) ⟨j.val + 2, by omega⟩ t, diskArc_mem_closedBall _ _ _⟩ from
            Subtype.ext (by rw [hj_eq]; exact hx₁)]
          exact hq_arc_rest j t
        · rw [show x₂ = ⟨diskArc (m + 2) ⟨(cancelPerm p hp h01 j).val + 2, by omega⟩
            (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩ from
            Subtype.ext (by rw [hcp_eq]; exact hx₂)]
          exact hq_arc_rest (cancelPerm p hp h01 j) (unitInterval.symm t)
  · intro y₁ y₂ hrel
    obtain ⟨j, t, hy₁, hy₂⟩ := (diskPolyRel_iff _ _ _ _).mp hrel
    let i : Fin (m + 2) := ⟨j.val + 2, by omega⟩
    have hge2 := cancel_ge_two p hp h01 j
    have hpi : p i = ⟨(cancelPerm p hp h01 j).val + 2, by omega⟩ :=
      Fin.ext <| by
        change (p i).val = (cancelPerm p hp h01 j).val + 2
        rw [cancelPerm_apply]; dsimp [i]; omega
    let x₁ : Metric.closedBall (0 : ℂ) 1 := ⟨diskArc (m + 2) i t, diskArc_mem_closedBall _ _ _⟩
    let x₂ : Metric.closedBall (0 : ℂ) 1 :=
      ⟨diskArc (m + 2) (p i) (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩
    refine ⟨x₁, x₂, Subtype.ext ?_, Subtype.ext ?_,
      Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr ⟨i, t, rfl, rfl⟩)⟩
    · rw [hy₁]; exact hq_arc_rest j t
    · rw [hy₂]
      have hx2 : x₂ = ⟨diskArc (m + 2) ⟨(cancelPerm p hp h01 j).val + 2, by omega⟩
          (unitInterval.symm t), diskArc_mem_closedBall _ _ _⟩ := Subtype.ext (by simp [x₂, hpi])
      rw [hx2]; exact hq_arc_rest (cancelPerm p hp h01 j) (unitInterval.symm t)

end AdjacentCancel

/-! ### Section 2: Chord Cut-and-Reglue Homeomorphism -/

section CutReglue

/-- Explicit index permutation `newSide ↦ oldSide` for cutting an `n`-gon along the chord from
vertex `0` to vertex `k` and regluing side `0` to side `b` (`2 ≤ k ≤ b < n`, `k + 2 ≤ n`).
Maps the two new chord slots `k - 1` and `k + n - 1 - b` to `0` and `b`, respectively. -/
@[expose] def cutReglueIdxFun (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b) (hbn : b < n)
    (j : Fin n) : Fin n :=
  if h1 : j.val < k - 1 then ⟨j.val + 1, by omega⟩
  else if h2 : j.val = k - 1 then ⟨0, by omega⟩
  else if h3 : j.val < k + n - 1 - b then ⟨b + 1 + (j.val - k), by omega⟩
  else if h4 : j.val = k + n - 1 - b then ⟨b, by omega⟩
  else ⟨k + (j.val - (k + n - b)), by omega⟩

/-- Inverse of `cutReglueIdxFun`. -/
@[expose] def cutReglueIdxInvFun (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b)
    (hbn : b < n) (e : Fin n) : Fin n :=
  if h1 : e.val = 0 then ⟨k - 1, by omega⟩
  else if h2 : e.val < k then ⟨e.val - 1, by omega⟩
  else if h3 : e.val < b then ⟨n - b + e.val, by omega⟩
  else if h4 : e.val = b then ⟨k + n - 1 - b, by omega⟩
  else ⟨k + (e.val - (b + 1)), by omega⟩

/-- Permutation `newSide ≃ oldSide` induced by chord cut-and-reglue. -/
@[expose] def cutReglueIdx (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b)
    (hbn : b < n) : Equiv.Perm (Fin n) where
  toFun := cutReglueIdxFun n k b hk hkn hkb hbn
  invFun := cutReglueIdxInvFun n k b hk hkn hkb hbn
  left_inv j := Fin.ext <| by
    dsimp only [cutReglueIdxFun, cutReglueIdxInvFun]
    by_cases h1 : j.val < k - 1
    · rw [dite_eq_left h1]
      rw [dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]; dsimp
    · rw [dite_eq_right h1]
      by_cases h2 : j.val = k - 1
      · rw [dite_eq_left h2]
        rw [dite_eq_left (by dsimp)]; dsimp; omega
      · rw [dite_eq_right h2]
        by_cases h3 : j.val < k + n - 1 - b
        · rw [dite_eq_left h3]
          rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
            dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
          dsimp; omega
        · rw [dite_eq_right h3]
          by_cases h4 : j.val = k + n - 1 - b
          · rw [dite_eq_left h4]
            rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
              dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp)]
            dsimp; omega
          · rw [dite_eq_right h4]
            rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
              dite_eq_left (by dsimp; omega)]
            dsimp; omega
  right_inv e := Fin.ext <| by
    dsimp only [cutReglueIdxFun, cutReglueIdxInvFun]
    by_cases h1 : e.val = 0
    · rw [dite_eq_left h1]
      rw [dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp)]; dsimp; omega
    · rw [dite_eq_right h1]
      by_cases h2 : e.val < k
      · rw [dite_eq_left h2]
        rw [dite_eq_left (by dsimp; omega)]; dsimp; omega
      · rw [dite_eq_right h2]
        by_cases h3 : e.val < b
        · rw [dite_eq_left h3]
          rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
            dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
          dsimp; omega
        · rw [dite_eq_right h3]
          by_cases h4 : e.val = b
          · rw [dite_eq_left h4]
            rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
              dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp)]
            dsimp; omega
          · rw [dite_eq_right h4]
            rw [dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega),
              dite_eq_left (by dsimp; omega)]
            dsimp; omega

theorem cutReglueIdxFun_eq (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b)
    (hbn : b < n) (j : Fin n) :
    cutReglueIdxFun n k b hk hkn hkb hbn j =
      if h1 : j.val < k - 1 then ⟨j.val + 1, by omega⟩
      else if h2 : j.val = k - 1 then ⟨0, by omega⟩
      else if h3 : j.val < k + n - 1 - b then ⟨b + 1 + (j.val - k), by omega⟩
      else if j.val = k + n - 1 - b then ⟨b, by omega⟩
      else ⟨k + (j.val - (k + n - b)), by omega⟩ := rfl

theorem cutReglueIdxInvFun_eq (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b)
    (hbn : b < n) (e : Fin n) :
    cutReglueIdxInvFun n k b hk hkn hkb hbn e =
      if e.val = 0 then ⟨k - 1, by omega⟩
      else if h2 : e.val < k then ⟨e.val - 1, by omega⟩
      else if h3 : e.val < b then ⟨n - b + e.val, by omega⟩
      else if h4 : e.val = b then ⟨k + n - 1 - b, by omega⟩
      else ⟨k + (e.val - (b + 1)), by omega⟩ := rfl

@[simp]
theorem cutReglueIdx_apply (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b)
    (hbn : b < n) (j : Fin n) :
    cutReglueIdx n k b hk hkn hkb hbn j = cutReglueIdxFun n k b hk hkn hkb hbn j := rfl

@[simp]
theorem cutReglueIdx_symm_apply (n k b : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (hkb : k ≤ b)
    (hbn : b < n) (e : Fin n) :
    (cutReglueIdx n k b hk hkn hkb hbn).symm e = cutReglueIdxInvFun n k b hk hkn hkb hbn e := rfl

/-- Side-pairing permutation after cutting along chord `(0, k)` and regluing side `0` to `p 0`. -/
@[expose] def cutRegluePerm {n : ℕ} [NeZero n] (k : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (p : Equiv.Perm (Fin n)) (hb : k ≤ (p 0).val) : Equiv.Perm (Fin n) :=
  let τ := cutReglueIdx n k (p 0).val hk hkn hb (p 0).isLt
  (τ.trans p).trans τ.symm

theorem cutRegluePerm_apply {n : ℕ} [NeZero n] (k : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (p : Equiv.Perm (Fin n)) (hb : k ≤ (p 0).val) (j : Fin n) :
    let τ := cutReglueIdx n k (p 0).val hk hkn hb (p 0).isLt
    cutRegluePerm k hk hkn p hb j = τ.symm (p (τ j)) := rfl

theorem cutRegluePerm_involutive {n : ℕ} [NeZero n] (k : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) (hb : k ≤ (p 0).val) :
    Function.Involutive (cutRegluePerm k hk hkn p hb) := fun j ↦ by
  dsimp only [cutRegluePerm]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply, hp, Equiv.symm_apply_apply]

theorem cutRegluePerm_ne {n : ℕ} [NeZero n] (k : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (p : Equiv.Perm (Fin n)) (hne : ∀ i, p i ≠ i) (hb : k ≤ (p 0).val) (j : Fin n) :
    cutRegluePerm k hk hkn p hb j ≠ j := fun h ↦ by
  set τ := cutReglueIdx n k (p 0).val hk hkn hb (p 0).isLt
  have h1 : τ.symm (p (τ j)) = j := h
  have h2 := congrArg τ h1
  rw [Equiv.apply_symm_apply] at h2
  exact hne (τ j) h2

/-- Chord cut-and-reglue homeomorphism: cutting an `n`-gon along the chord from vertex `0` to
vertex `k` (`2 ≤ k`, `k + 2 ≤ n`) and regluing along `(0, p 0)` (with `k ≤ (p 0).val`) yields
a homeomorphism `DiskPolyQuotient n p ≃ₜ DiskPolyQuotient n (cutRegluePerm k hk hkn p hb)`. -/
def diskPolyQuotientCutReglue {n : ℕ} [NeZero n] (k : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p) (hb : k ≤ (p 0).val) :
    DiskPolyQuotient n p ≃ₜ DiskPolyQuotient n (cutRegluePerm k hk hkn p hb) := by
  let b : ℕ := (p 0).val
  have hbn : b < n := (p 0).isLt
  let n₁ : ℕ := n - k + 1
  let n₂ : ℕ := k + 1
  have _ : NeZero n₁ := ⟨by omega⟩
  have _ : NeZero n₂ := ⟨by omega⟩
  have hn₁ : 2 ≤ n₁ := by omega
  have hn₂ : 2 ≤ n₂ := by omega
  have hN : n₁ + n₂ - 2 = n := by omega
  have hv1_n2 : (1 : Fin n₂).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n₂ by dsimp [n₂]; omega)]
  let D := Metric.closedBall (0 : ℂ) 1
  let b₁ : Fin n₁ := ⟨b - k + 1, by omega⟩
  let emb : Fin n → I → D ⊕ D := fun i t ↦
    if h : i.val < k then
      Sum.inr ⟨diskArc n₂ ⟨i.val + 1, by omega⟩ t, diskArc_mem_closedBall n₂ _ t⟩
    else
      Sum.inl ⟨diskArc n₁ ⟨i.val - k + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩
  let R₂ : D ⊕ D → D ⊕ D → Prop := fun x y ↦
    (∃ t : I,
      x = Sum.inl ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩ ∧
      y = Sum.inr ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ 0 _⟩) ∨
    (∃ (i : Fin n) (t : I), x = emb i t ∧ y = emb (p i) (unitInterval.symm t))
  let s₂ : Setoid (D ⊕ D) := Relation.EqvGen.setoid R₂
  let q₁ : D ⊕ D → D := diskGlueMap n₁ n₂ hn₁ hn₂
  let rotPair : D ⊕ D ≃ₜ D ⊕ D :=
    Homeomorph.sumCongr (diskRotateHomeo n₁ b₁) (diskRotateHomeo n₂ 1)
  have hrot_inl : ∀ z, rotPair (Sum.inl z) = Sum.inl (diskRotateHomeo n₁ b₁ z) := fun _ ↦ rfl
  have hrot_inr : ∀ z, rotPair (Sum.inr z) = Sum.inr (diskRotateHomeo n₂ 1 z) := fun _ ↦ rfl
  have hrot_symm_inl : ∀ z, rotPair.symm (Sum.inl z) =
      Sum.inl ((diskRotateHomeo n₁ b₁).symm z) := fun _ ↦ rfl
  have hrot_symm_inr : ∀ z, rotPair.symm (Sum.inr z) =
      Sum.inr ((diskRotateHomeo n₂ 1).symm z) := fun _ ↦ rfl
  let q₂ : D ⊕ D → D := q₁ ∘ rotPair
  have hq₁ : Topology.IsQuotientMap q₁ := diskGlueMap_isQuotientMap n₁ n₂ hn₁ hn₂
  have hq₂ : Topology.IsQuotientMap q₂ := hq₁.comp rotPair.isQuotientMap
  have hdiskArc_cast : ∀ (idx : Fin (n₁ + n₂ - 2)) (t : I),
      diskArc (n₁ + n₂ - 2) idx t = diskArc n ⟨idx.val, by omega⟩ t := fun idx t ↦ by
    rw [diskArc_def, diskArc_def]; congr 1; simp [hN]
  have hq₁_emb : ∀ (i : Fin n) (t : I), (q₁ (emb i t)).val = diskArc n i t := fun i t ↦ by
    dsimp only [emb, q₁]; split_ifs with hi
    · have h := diskGlueMap_inr_arc n₁ n₂ hn₁ hn₂ ⟨i.val, by omega⟩ t
      exact h.trans (hdiskArc_cast ⟨i.val, by omega⟩ t)
    · have h := diskGlueMap_inl_arc n₁ n₂ hn₁ hn₂ ⟨i.val - k, by omega⟩ t
      have h2 := h.trans (hdiskArc_cast ⟨n₂ - 1 + (i.val - k), by omega⟩ t)
      have hidx : (⟨n₂ - 1 + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp [n₂]; omega)
      rwa [hidx] at h2
  have hq₁_chord : ∀ t : I,
      q₁ (Sum.inl ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩) =
        q₁ (Sum.inr ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ 0 _⟩) := by
    intro t
    exact (diskGlueMap_eq_iff n₁ n₂ hn₁ hn₂ _ _).mpr
      (Or.inr ⟨_, _, t, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩)
  let e₁ : Quotient s₂ ≃ₜ DiskPolyQuotient n p := by
    refine quotientHomeomorphOfQuotientMap (rX := R₂) (rY := diskPolyRel n p) hq₁ ?_ ?_ ?_
    · intro x₁ x₂ hqeq
      rcases (diskGlueMap_eq_iff n₁ n₂ hn₁ hn₂ x₁ x₂).mp hqeq with
        rfl | ⟨z₁, z₂, t, hcases, hz1, hz2⟩
      · exact Relation.EqvGen.refl _
      · have hz1' : z₁ = ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩ := Subtype.ext hz1
        have hz2' : z₂ = ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ 0 _⟩ :=
          Subtype.ext hz2
        have hr : R₂ (Sum.inl z₁) (Sum.inr z₂) :=
          Or.inl ⟨t, congrArg Sum.inl hz1', congrArg Sum.inr hz2'⟩
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Relation.EqvGen.rel _ _ hr
        · exact (Relation.EqvGen.rel _ _ hr).symm
    · rintro x₁ x₂ (⟨t, rfl, rfl⟩ | ⟨i, t, rfl, rfl⟩)
      · rw [hq₁_chord t]; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr
          ⟨i, t, hq₁_emb i t, hq₁_emb (p i) (unitInterval.symm t)⟩)
    · intro y₁ y₂ hrel
      obtain ⟨i, t, hy₁, hy₂⟩ := (diskPolyRel_iff _ _ _ _).mp hrel
      refine ⟨emb i t, emb (p i) (unitInterval.symm t),
        Subtype.ext ((hq₁_emb i t).trans hy₁.symm),
        Subtype.ext ((hq₁_emb (p i) (unitInterval.symm t)).trans hy₂.symm),
        Relation.EqvGen.rel _ _ (Or.inr ⟨i, t, rfl, rfl⟩)⟩
  let τ := cutReglueIdx n k b hk hkn hb hbn
  let p' := cutRegluePerm k hk hkn p hb
  have hrot2_1 : ∀ (x : Fin n₂) (t : I),
      diskRotateHomeo n₂ 1 ⟨diskArc n₂ (x + 1) t, diskArc_mem_closedBall n₂ _ t⟩ =
        ⟨diskArc n₂ x t, diskArc_mem_closedBall n₂ x t⟩ := fun x t ↦
    Subtype.ext (diskRotateHomeo_diskArc n₂ 1 x t)
  have hrot1_b1 : ∀ (x : Fin n₁) (t : I),
      diskRotateHomeo n₁ b₁ ⟨diskArc n₁ (x + b₁) t, diskArc_mem_closedBall n₁ _ t⟩ =
        ⟨diskArc n₁ x t, diskArc_mem_closedBall n₁ x t⟩ := fun x t ↦
    Subtype.ext (diskRotateHomeo_diskArc n₁ b₁ x t)
  let c₂Idx : Fin n := ⟨k - 1, by omega⟩
  let c₁Idx : Fin n := ⟨k + n - 1 - b, by omega⟩
  have hτ_c2 : τ c₂Idx = 0 := Fin.ext <| by
    change (cutReglueIdxFun n k b hk hkn hb hbn c₂Idx).val = 0
    unfold cutReglueIdxFun; dsimp only [c₂Idx]
    rw [dite_eq_right (by omega), dite_eq_left rfl]
  have hτ_c1 : τ c₁Idx = p 0 := Fin.ext <| by
    change (cutReglueIdxFun n k b hk hkn hb hbn c₁Idx).val = b
    unfold cutReglueIdxFun; dsimp only [c₁Idx]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left rfl]
  have hp'_c2 : p' c₂Idx = c₁Idx := by
    rw [cutRegluePerm_apply]; change τ.symm (p (τ c₂Idx)) = c₁Idx
    rw [hτ_c2, ← hτ_c1, Equiv.symm_apply_apply]
  have hp'_c1 : p' c₁Idx = c₂Idx := by
    rw [← hp'_c2, cutRegluePerm_involutive k hk hkn p hp hb]
  let liftSide : Fin n → I → D ⊕ D := fun j t ↦
    if j = c₂Idx then Sum.inr ⟨diskArc n₂ 0 t, diskArc_mem_closedBall n₂ 0 t⟩
    else if j = c₁Idx then Sum.inl ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩
    else emb (τ j) t
  have hq₂_lift : ∀ (j : Fin n) (t : I), (q₂ (liftSide j t)).val = diskArc n j t := fun j t ↦ by
    dsimp only [q₂, q₁, Function.comp_apply, liftSide]
    by_cases hjc2 : j = c₂Idx
    · rw [ite_eq_left hjc2, hrot_inr]; subst hjc2
      have h0 : (⟨k, by omega⟩ : Fin n₂) + 1 = 0 := Fin.ext <| by
        change (k + (1 : Fin n₂).val) % n₂ = 0
        rw [hv1_n2]; dsimp [n₂]; exact Nat.mod_self (k + 1)
      have hrot : diskRotateHomeo n₂ 1 ⟨diskArc n₂ 0 t, diskArc_mem_closedBall n₂ 0 t⟩ =
          ⟨diskArc n₂ ⟨(k - 1) + 1, by omega⟩ t, diskArc_mem_closedBall n₂ _ t⟩ := by
        have h1 := hrot2_1 ⟨k, by omega⟩ t
        rw [h0] at h1
        have hidx : (⟨k, by omega⟩ : Fin n₂) = ⟨(k - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at h1
      rw [hrot]
      have h := diskGlueMap_inr_arc n₁ n₂ hn₁ hn₂ ⟨k - 1, by omega⟩ t
      exact h.trans (hdiskArc_cast ⟨k - 1, by omega⟩ t)
    · rw [ite_eq_right hjc2]
      by_cases hjc1 : j = c₁Idx
      · rw [ite_eq_left hjc1, hrot_inl]; subst hjc1
        have h0 : (⟨n - 1 - b + 1, by omega⟩ : Fin n₁) + b₁ = 0 := Fin.ext <| by
          change ((n - 1 - b + 1) + (b - k + 1)) % n₁ = 0
          have hsum : n - 1 - b + 1 + (b - k + 1) = n₁ := by dsimp [n₁]; omega
          rw [hsum, Nat.mod_self]
        have hrot : diskRotateHomeo n₁ b₁ ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩ =
            ⟨diskArc n₁ ⟨(n - 1 - b) + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩ := by
          have h1 := hrot1_b1 ⟨n - 1 - b + 1, by omega⟩ t
          rw [h0] at h1; exact h1
        rw [hrot]
        have h := diskGlueMap_inl_arc n₁ n₂ hn₁ hn₂ ⟨n - 1 - b, by omega⟩ t
        have h2 := h.trans (hdiskArc_cast ⟨n₂ - 1 + (n - 1 - b), by omega⟩ t)
        have hidx : (⟨n₂ - 1 + (n - 1 - b), by omega⟩ : Fin n) = c₁Idx :=
          Fin.ext (by dsimp [n₂, c₁Idx]; omega)
        rwa [hidx] at h2
      · rw [ite_eq_right hjc1]
        have hne_c2 : j.val ≠ k - 1 := fun hv ↦ hjc2 (Fin.ext hv)
        have hne_c1 : j.val ≠ k + n - 1 - b := fun hv ↦ hjc1 (Fin.ext hv)
        by_cases hjlt : j.val < k - 1
        · have hτj : (τ j).val = j.val + 1 := by
            change (cutReglueIdxFun n k b hk hkn hb hbn j).val = j.val + 1
            unfold cutReglueIdxFun; rw [dite_eq_left hjlt]
          have hτlt : (τ j).val < k := by omega
          dsimp only [emb]; rw [dite_eq_left hτlt, hrot_inr]
          have hidx : (⟨j.val + 1, by omega⟩ : Fin n₂) + 1 = ⟨(τ j).val + 1, by omega⟩ :=
            Fin.ext <| by
              change (j.val + 1 + (1 : Fin n₂).val) % n₂ = (τ j).val + 1
              rw [hv1_n2, Nat.mod_eq_of_lt (show j.val + 1 + 1 < n₂ by dsimp [n₂]; omega)]
              omega
          have hrot : diskRotateHomeo n₂ 1
              ⟨diskArc n₂ ⟨(τ j).val + 1, by omega⟩ t, diskArc_mem_closedBall n₂ _ t⟩ =
              ⟨diskArc n₂ ⟨j.val + 1, by omega⟩ t, diskArc_mem_closedBall n₂ _ t⟩ := by
            rw [← hidx]; exact hrot2_1 ⟨j.val + 1, by omega⟩ t
          rw [hrot]
          have h := diskGlueMap_inr_arc n₁ n₂ hn₁ hn₂ ⟨j.val, by omega⟩ t
          exact h.trans (hdiskArc_cast ⟨j.val, by omega⟩ t)
        · have hjk : k ≤ j.val := by omega
          have hτge : k ≤ (τ j).val := by
            change k ≤ (cutReglueIdxFun n k b hk hkn hb hbn j).val
            unfold cutReglueIdxFun
            rw [dite_eq_right hjlt, dite_eq_right hne_c2]
            split_ifs <;> dsimp <;> omega
          dsimp only [emb]; rw [dite_eq_right (not_lt.mpr hτge), hrot_inl]
          have hidx : (⟨(j.val - k) + 1, by omega⟩ : Fin n₁) + b₁ =
              ⟨(τ j).val - k + 1, by omega⟩ := Fin.ext <| by
            change ((j.val - k + 1) + (b - k + 1)) % n₁ = (τ j).val - k + 1
            have hτval : (τ j).val =
                if j.val < k + n - 1 - b then b + 1 + (j.val - k)
                else k + (j.val - (k + n - b)) := by
              change (cutReglueIdxFun n k b hk hkn hb hbn j).val = _
              unfold cutReglueIdxFun
              rw [dite_eq_right hjlt, dite_eq_right hne_c2]
              by_cases h3 : j.val < k + n - 1 - b
              · rw [dite_eq_left h3, ite_eq_left h3]
              · rw [dite_eq_right h3, dite_eq_right hne_c1, ite_eq_right h3]
            rw [hτval]; split_ifs with h3
            · rw [Nat.mod_eq_of_lt (by dsimp [n₁]; omega)]; omega
            · have hge : n₁ ≤ j.val - k + 1 + (b - k + 1) := by dsimp [n₁]; omega
              have hlt : j.val - k + 1 + (b - k + 1) - n₁ < n₁ := by dsimp [n₁]; omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]; dsimp [n₁]; omega
          have hrot : diskRotateHomeo n₁ b₁
              ⟨diskArc n₁ ⟨(τ j).val - k + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩ =
              ⟨diskArc n₁ ⟨(j.val - k) + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩ := by
            rw [← hidx]; exact hrot1_b1 ⟨(j.val - k) + 1, by omega⟩ t
          rw [hrot]
          have h := diskGlueMap_inl_arc n₁ n₂ hn₁ hn₂ ⟨j.val - k, by omega⟩ t
          have h2 := h.trans (hdiskArc_cast ⟨n₂ - 1 + (j.val - k), by omega⟩ t)
          have hj_eq : (⟨n₂ - 1 + (j.val - k), by omega⟩ : Fin n) = j :=
            Fin.ext (by dsimp [n₂]; omega)
          rwa [hj_eq] at h2
  have hq₂_0 : ∀ t : I, q₂ (emb 0 t) = q₂ (emb (p 0) (unitInterval.symm t)) := fun t ↦ by
    dsimp only [q₂, q₁, Function.comp_apply, emb]
    rw [dite_eq_left (by change 0 < k; omega), dite_eq_right (not_lt.mpr hb), hrot_inr, hrot_inl]
    have h1 : (⟨(0 : Fin n).val + 1, by rw [Fin.val_zero]; dsimp [n₂]; omega⟩ : Fin n₂) =
        (0 : Fin n₂) + 1 := Fin.ext <| by
      change (0 : Fin n).val + 1 = (0 + (1 : Fin n₂).val) % n₂
      rw [Fin.val_zero, hv1_n2, zero_add, Nat.mod_eq_of_lt (show 1 < n₂ by dsimp [n₂]; omega)]
    have hb1_eq : (⟨(p 0).val - k + 1, by omega⟩ : Fin n₁) = (0 : Fin n₁) + b₁ := Fin.ext <| by
      simp [b₁, b]
    rw [show diskRotateHomeo n₂ 1
        ⟨diskArc n₂ ⟨(0 : Fin n).val + 1, by rw [Fin.val_zero]; dsimp [n₂]; omega⟩ t, _⟩ =
        ⟨diskArc n₂ 0 t, diskArc_mem_closedBall n₂ 0 t⟩ by
      have := hrot2_1 0 t; rwa [← h1] at this]
    rw [show diskRotateHomeo n₁ b₁
        ⟨diskArc n₁ ⟨(p 0).val - k + 1, by omega⟩ (unitInterval.symm t), _⟩ =
        ⟨diskArc n₁ 0 (unitInterval.symm t), diskArc_mem_closedBall n₁ 0 _⟩ by
      have := hrot1_b1 0 (unitInterval.symm t); rwa [← hb1_eq] at this]
    exact (diskGlueMap_eq_iff n₁ n₂ hn₁ hn₂ _ _).mpr
      (Or.inr ⟨_, _, unitInterval.symm t, Or.inr ⟨rfl, rfl⟩, rfl, by simp⟩)
  let e₂ : Quotient s₂ ≃ₜ DiskPolyQuotient n p' := by
    refine quotientHomeomorphOfQuotientMap (rX := R₂) (rY := diskPolyRel n p') hq₂ ?_ ?_ ?_
    · intro x₁ x₂ hqeq
      dsimp only [q₂, q₁, Function.comp_apply] at hqeq
      rcases (diskGlueMap_eq_iff n₁ n₂ hn₁ hn₂ _ _).mp hqeq with
        heq | ⟨z₁, z₂, t, hcases, hz1, hz2⟩
      · rw [rotPair.injective heq]; exact Relation.EqvGen.refl _
      · have h1 : (0 : Fin n₂) + 1 = ⟨1, by omega⟩ := Fin.ext <| by
          change (0 + (1 : Fin n₂).val) % n₂ = 1
          rw [hv1_n2, zero_add, Nat.mod_eq_of_lt (show 1 < n₂ by dsimp [n₂]; omega)]
        have hb1_eq : (0 : Fin n₁) + b₁ = ⟨(p 0).val - k + 1, by omega⟩ := Fin.ext <| by
          simp [b₁, b]
        have hpull1 : (diskRotateHomeo n₁ b₁).symm z₁ =
            ⟨diskArc n₁ ⟨(p 0).val - k + 1, by omega⟩ t, diskArc_mem_closedBall n₁ _ t⟩ := by
          apply (diskRotateHomeo n₁ b₁).injective
          rw [Homeomorph.apply_symm_apply, ← hb1_eq, hrot1_b1 0 t]; exact Subtype.ext hz1
        have hpull2 : (diskRotateHomeo n₂ 1).symm z₂ =
            ⟨diskArc n₂ ⟨1, by omega⟩ (unitInterval.symm t), diskArc_mem_closedBall n₂ _ _⟩ := by
          apply (diskRotateHomeo n₂ 1).injective
          rw [Homeomorph.apply_symm_apply, ← h1, hrot2_1 0 (unitInterval.symm t)]
          exact Subtype.ext hz2
        have hemb0 : emb 0 (unitInterval.symm t) =
            Sum.inr ⟨diskArc n₂ ⟨1, by omega⟩ (unitInterval.symm t),
              diskArc_mem_closedBall n₂ _ _⟩ := by
          dsimp only [emb]; rw [dite_eq_left (by change 0 < k; omega)]; rfl
        have hembp0 : emb (p 0) t =
            Sum.inl ⟨diskArc n₁ ⟨(p 0).val - k + 1, by omega⟩ t,
              diskArc_mem_closedBall n₁ _ t⟩ := by
          dsimp only [emb]; rw [dite_eq_right (not_lt.mpr hb)]
        have hstep : R₂ (emb 0 (unitInterval.symm t)) (emb (p 0) t) :=
          Or.inr ⟨0, unitInterval.symm t, rfl, by simp⟩
        rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · have hx1' : x₁ = emb (p 0) t := by
            have := congrArg rotPair.symm hx1
            rw [Homeomorph.symm_apply_apply, hrot_symm_inl, hpull1] at this
            exact this.trans hembp0.symm
          have hx2' : x₂ = emb 0 (unitInterval.symm t) := by
            have := congrArg rotPair.symm hx2
            rw [Homeomorph.symm_apply_apply, hrot_symm_inr, hpull2] at this
            exact this.trans hemb0.symm
          rw [hx1', hx2']; exact (Relation.EqvGen.rel _ _ hstep).symm
        · have hx1' : x₁ = emb 0 (unitInterval.symm t) := by
            have := congrArg rotPair.symm hx1
            rw [Homeomorph.symm_apply_apply, hrot_symm_inr, hpull2] at this
            exact this.trans hemb0.symm
          have hx2' : x₂ = emb (p 0) t := by
            have := congrArg rotPair.symm hx2
            rw [Homeomorph.symm_apply_apply, hrot_symm_inl, hpull1] at this
            exact this.trans hembp0.symm
          rw [hx1', hx2']; exact Relation.EqvGen.rel _ _ hstep
    · rintro x₁ x₂ (⟨t, rfl, rfl⟩ | ⟨i, t, rfl, rfl⟩)
      · have hne12 : c₁Idx ≠ c₂Idx := fun h ↦ by
          have := congrArg Fin.val h; dsimp [c₁Idx, c₂Idx] at this; omega
        have hl1 : liftSide c₁Idx t = Sum.inl ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩ := by
          dsimp only [liftSide]; rw [ite_eq_right hne12, ite_eq_left rfl]
        have hl2 : liftSide c₂Idx (unitInterval.symm t) =
            Sum.inr ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ 0 _⟩ := by
          dsimp only [liftSide]; rw [ite_eq_left rfl]
        refine Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr ⟨c₁Idx, t, ?_, ?_⟩)
        · rw [← hl1]; exact hq₂_lift c₁Idx t
        · rw [hp'_c1, ← hl2]; exact hq₂_lift c₂Idx (unitInterval.symm t)
      · by_cases hi0 : i = 0
        · subst hi0; rw [hq₂_0 t]; exact Relation.EqvGen.refl _
        · by_cases hip0 : i = p 0
          · subst hip0
            have h1 := hq₂_0 (unitInterval.symm t)
            rw [unitInterval.symm_symm] at h1
            rw [hp, ← h1]; exact Relation.EqvGen.refl _
          · let j : Fin n := τ.symm i
            have hjc2 : j ≠ c₂Idx := fun h ↦ hi0 (by
              have := congrArg τ h; rw [Equiv.apply_symm_apply, hτ_c2] at this; exact this)
            have hjc1 : j ≠ c₁Idx := fun h ↦ hip0 (by
              have := congrArg τ h; rw [Equiv.apply_symm_apply, hτ_c1] at this; exact this)
            have hpjc2 : p' j ≠ c₂Idx := fun h ↦ hip0 (by
              have h1 := congrArg τ h
              rw [cutRegluePerm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hτ_c2] at h1
              have h2 := congrArg p h1; rw [hp] at h2; exact h2)
            have hpjc1 : p' j ≠ c₁Idx := fun h ↦ hi0 (by
              have h1 := congrArg τ h
              rw [cutRegluePerm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hτ_c1] at h1
              have h2 := congrArg p h1; rw [hp, hp] at h2; exact h2)
            have hl1 : liftSide j t = emb i t := by
              dsimp only [liftSide]
              rw [ite_eq_right hjc2, ite_eq_right hjc1, Equiv.apply_symm_apply]
            have hl2 : liftSide (p' j) (unitInterval.symm t) = emb (p i) (unitInterval.symm t) := by
              dsimp only [liftSide]
              rw [ite_eq_right hpjc2, ite_eq_right hpjc1, cutRegluePerm_apply,
                Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            refine Relation.EqvGen.rel _ _ ((diskPolyRel_iff _ _ _ _).mpr ⟨j, t, ?_, ?_⟩)
            · rw [← hl1]; exact hq₂_lift j t
            · rw [← hl2]; exact hq₂_lift (p' j) (unitInterval.symm t)
    · intro y₁ y₂ hrel
      obtain ⟨j, t, hy₁, hy₂⟩ := (diskPolyRel_iff _ _ _ _).mp hrel
      refine ⟨liftSide j t, liftSide (p' j) (unitInterval.symm t),
        Subtype.ext ((hq₂_lift j t).trans hy₁.symm),
        Subtype.ext ((hq₂_lift (p' j) (unitInterval.symm t)).trans hy₂.symm), ?_⟩
      by_cases hjc2 : j = c₂Idx
      · subst hjc2
        have hne : c₁Idx ≠ c₂Idx := fun h ↦ by
          have := congrArg Fin.val h; dsimp [c₁Idx, c₂Idx] at this; omega
        dsimp only [liftSide]; rw [ite_eq_left rfl, hp'_c2, ite_eq_right hne, ite_eq_left rfl]
        have hr : R₂ (Sum.inl ⟨diskArc n₁ 0 (unitInterval.symm t), diskArc_mem_closedBall n₁ 0 _⟩)
            (Sum.inr ⟨diskArc n₂ 0 t, diskArc_mem_closedBall n₂ 0 t⟩) :=
          Or.inl ⟨unitInterval.symm t, rfl, by simp⟩
        exact (Relation.EqvGen.rel _ _ hr).symm
      · by_cases hjc1 : j = c₁Idx
        · subst hjc1
          dsimp only [liftSide]; rw [ite_eq_right hjc2, ite_eq_left rfl, hp'_c1, ite_eq_left rfl]
          have hr : R₂ (Sum.inl ⟨diskArc n₁ 0 t, diskArc_mem_closedBall n₁ 0 t⟩)
              (Sum.inr ⟨diskArc n₂ 0 (unitInterval.symm t), diskArc_mem_closedBall n₂ 0 _⟩) :=
            Or.inl ⟨t, rfl, rfl⟩
          exact Relation.EqvGen.rel _ _ hr
        · have hpjc2 : p' j ≠ c₂Idx := fun h ↦ hjc1 (by
            have := congrArg p' h; rw [cutRegluePerm_involutive k hk hkn p hp hb, hp'_c2] at this
            exact this)
          have hpjc1 : p' j ≠ c₁Idx := fun h ↦ hjc2 (by
            have := congrArg p' h; rw [cutRegluePerm_involutive k hk hkn p hp hb, hp'_c1] at this
            exact this)
          dsimp only [liftSide]
          rw [ite_eq_right hjc2, ite_eq_right hjc1, ite_eq_right hpjc2, ite_eq_right hpjc1,
            cutRegluePerm_apply, Equiv.apply_symm_apply]
          have hr : R₂ (emb (τ j) t) (emb (p (τ j)) (unitInterval.symm t)) :=
            Or.inr ⟨τ j, t, rfl, rfl⟩
          exact Relation.EqvGen.rel _ _ hr
  exact e₁.symm.trans e₂

end CutReglue

end TopologicalSpace
