/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog
public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorStepMellin

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Interval.Finset.Nat

/-!
# Mellin–Hardy $L^2$ Realization of Noor's Logarithm Vectors

This module constructs the canonical Hilbert-space linear isometry
`PaperLib.HardySpace.toMellinL2` from `TauCeti.HardySpace` to
`MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2))`, identifying the Hardy space
$H^2(\mathbb{D})$ with the closed subspace spanned by the Haar step functions on $(0, \infty)$:
$$e_n \longmapsto \mathbf{1}_{(0, 1/n]} \cdot n - \mathbf{1}_{(0, 1/(n+1)]} \cdot (n + 1).$$

Under this identification, `-hardyBasis 0` maps to $\mathbf{1}_{(0, 1]}$ and Noor's logarithm
vectors `noorLog k` ($k \ge 1$) map to the multiplicative step functions
`PaperLib.NymanBeurling.noorStepFn k`,
$x \mapsto \lfloor x^{-1} \rfloor - k \lfloor (k x)^{-1} \rfloor$ on $(0, 1]$. Composing with
`MeasureTheory.mellinPlancherelₗᵢ` yields the exact critical-line $L^2$ formula
$$\mathcal{M}(h_k)\!\left(\tfrac{1}{2} + i t\right)
  = \frac{1 - k^{1/2 - i t}}{\frac{1}{2} + i t}\,\zeta\!\left(\tfrac{1}{2} + i t\right).$$

## Main declarations

* `PaperLib.HardySpace.toMellinL2`: canonical linear isometry from `TauCeti.HardySpace` to the
  Haar subspace of `MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2))`.
* `PaperLib.HardySpace.toMellinL2_neg_hardyBasis_zero_ae` and
  `PaperLib.HardySpace.toMellinL2_neg_hardyBasis_zero`: image of `-hardyBasis 0` is
  $\mathbf{1}_{(0, 1]}$.
* `PaperLib.HardySpace.toMellinL2_noorLog` and `PaperLib.HardySpace.toMellinL2_noorLog_ae`:
  image of `noorLog k` is `PaperLib.NymanBeurling.noorStepFn k`.
* `PaperLib.HardySpace.mellinPlancherel_toMellinL2_neg_hardyBasis_zero_ae` and
  `PaperLib.HardySpace.mellinPlancherel_toMellinL2_noorLog_ae`: explicit critical-line
  Mellin–Plancherel formulas for `-hardyBasis 0` and `noorLog k` ($k \ge 1$).

## References

* B. Nyman (1950), dilation closure characterization in $L^2(0, 1)$.
* A. Beurling, *A closure problem related to the Riemann zeta-function*, Proc. Natl. Acad. Sci.
  41 (1955).
* B. Bagchi, *On Nyman, Beurling and Baez-Duarte's Hilbert space reformulation of the Riemann
  hypothesis*, Proc. Indian Acad. Sci. (Math. Sci.) 116 (2006), Theorem 1.
* S. Waleed Noor, *A Hardy space analysis of the Báez-Duarte criterion for the RH*, Adv. Math.
  350 (2019), 242–255, Theorem 8.
* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology InnerProductSpace
open TauCeti

namespace PaperLib.HardySpace

private noncomputable def uFn (m : ℕ) (x : ℝ) : ℂ :=
  if m = 0 then 0 else Set.indicator (Set.Ioc 0 (m : ℝ)⁻¹) (fun _ ↦ (m : ℂ)) x

private lemma uFn_zero_left (x : ℝ) : uFn 0 x = 0 := by
  simp [uFn]

private lemma uFn_of_ne_zero {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    uFn m x = Set.indicator (Set.Ioc 0 (m : ℝ)⁻¹) (fun _ ↦ (m : ℂ)) x := by
  simp [uFn, hm]

private lemma uFn_memLp (m : ℕ) :
    MemLp (uFn m) 2 (MeasureTheory.mellinMeasure (1 / 2)) := by
  rw [PaperLib.MeasureTheory.mellinMeasure_half_eq]
  by_cases hm : m = 0
  · subst hm
    have h0 : uFn 0 = 0 := by ext x; simp [uFn]
    rw [h0]
    exact MemLp.zero
  · have hind : (Set.Ioc (0 : ℝ) (m : ℝ)⁻¹).indicator (fun _ ↦ (m : ℂ)) = uFn m := by
      ext x; exact (uFn_of_ne_zero hm x).symm
    rw [← hind, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
    rw [Measure.restrict_restrict measurableSet_Ioc]
    have hsub : Set.Ioc (0 : ℝ) (m : ℝ)⁻¹ ∩ Set.Ioi 0 = Set.Ioc (0 : ℝ) (m : ℝ)⁻¹ :=
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
    rw [hsub]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (m : ℝ)⁻¹)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine MemLp.of_bound aestronglyMeasurable_const (m : ℝ) ?_
    filter_upwards with _
    simp

private noncomputable def uLp (m : ℕ) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2)) :=
  (uFn_memLp m).toLp (uFn m)

private lemma uLp_zero : uLp 0 = 0 := by
  apply MeasureTheory.Lp.ext
  unfold uLp
  filter_upwards [(uFn_memLp 0).coeFn_toLp,
    MeasureTheory.Lp.coeFn_zero ℂ 2 (MeasureTheory.mellinMeasure (1 / 2))] with x hx h0
  rw [hx, h0, Pi.zero_apply, uFn_zero_left]

private lemma inner_uLp (a b : ℕ) : ⟪uLp a, uLp b⟫_ℂ = ((min a b : ℕ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hcoe : (fun x : ℝ ↦ ⟪(uLp a : ℝ → ℂ) x, (uLp b : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      MeasureTheory.mellinMeasure (1 / 2)] fun x : ℝ ↦ star (uFn a x) * uFn b x := by
    unfold uLp
    filter_upwards [(uFn_memLp a).coeFn_toLp, (uFn_memLp b).coeFn_toLp] with x ha hb
    rw [ha, hb, RCLike.inner_apply']
    rfl
  rw [integral_congr_ae hcoe, PaperLib.MeasureTheory.mellinMeasure_half_eq]
  by_cases ha : a = 0
  · subst ha
    have h0 : (fun x : ℝ ↦ star (uFn 0 x) * uFn b x) = fun _ ↦ 0 := by
      ext x; simp [uFn_zero_left]
    rw [h0, integral_zero]
    simp
  · by_cases hb : b = 0
    · subst hb
      have h0 : (fun x : ℝ ↦ star (uFn a x) * uFn 0 x) = fun _ ↦ 0 := by
        ext x; simp [uFn_zero_left]
      rw [h0, integral_zero]
      simp
    · set m : ℕ := max a b
      have hm0 : m ≠ 0 := by omega
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hprod : (fun x : ℝ ↦ star (uFn a x) * uFn b x) =
          Set.indicator (Set.Ioc 0 (m : ℝ)⁻¹) (fun _ ↦ ((a * b : ℕ) : ℂ)) := by
        ext x
        rw [uFn_of_ne_zero ha, uFn_of_ne_zero hb]
        by_cases hx0 : 0 < x
        · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
          have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
          have hm_le : x ≤ (m : ℝ)⁻¹ ↔ x ≤ (a : ℝ)⁻¹ ∧ x ≤ (b : ℝ)⁻¹ := by
            simp only [m, Nat.cast_max]
            constructor
            · intro h
              exact ⟨h.trans (inv_anti₀ ha_pos (by exact_mod_cast le_max_left a b)),
                     h.trans (inv_anti₀ hb_pos (by exact_mod_cast le_max_right a b))⟩
            · intro ⟨ha1, hb1⟩
              rcases le_total (a : ℝ) b with hab | hba
              · rw [max_eq_right hab]; exact hb1
              · rw [max_eq_left hba]; exact ha1
          by_cases hx1 : x ≤ (m : ℝ)⁻¹
          · have hax : x ∈ Set.Ioc 0 (a : ℝ)⁻¹ := ⟨hx0, (hm_le.mp hx1).1⟩
            have hbx : x ∈ Set.Ioc 0 (b : ℝ)⁻¹ := ⟨hx0, (hm_le.mp hx1).2⟩
            simp [Set.mem_Ioc, hx0, hx1, hax.2, hbx.2]
          · have hnot : ¬ (x ≤ (a : ℝ)⁻¹ ∧ x ≤ (b : ℝ)⁻¹) := fun h ↦ hx1 (hm_le.mpr h)
            by_cases hax : x ≤ (a : ℝ)⁻¹
            · have hbx : ¬ x ≤ (b : ℝ)⁻¹ := fun hb1 ↦ hnot ⟨hax, hb1⟩
              simp [Set.mem_Ioc, hx0, hx1, hax, hbx]
            · simp [Set.mem_Ioc, hx0, hx1, hax]
        · simp [Set.mem_Ioc, hx0]
      rw [hprod, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      rw [Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, integral_const]
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le)]
      have hmin_max : min a b * m = a * b := min_mul_max a b
      have hcast : ((a * b : ℕ) : ℂ) = ((min a b : ℕ) : ℂ) * (m : ℂ) := by
        rw [← hmin_max]; push_cast; rfl
      rw [Complex.real_smul, hcast]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      push_cast
      field_simp [hmC]

private noncomputable def basisVec (n : ℕ) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2)) :=
  uLp n - uLp (n + 1)

private lemma orthonormal_basisVec : Orthonormal ℂ basisVec := by
  rw [orthonormal_iff_ite]
  intro m n
  unfold basisVec
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_uLp, inner_uLp, inner_uLp, inner_uLp]
  split_ifs with hmn
  · subst hmn
    simp
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : min m n = m := min_eq_left hlt.le
      have h2 : min m (n + 1) = m := min_eq_left (hlt.le.trans (Nat.le_succ n))
      have h3 : min (m + 1) n = m + 1 := min_eq_left hlt
      have h4 : min (m + 1) (n + 1) = m + 1 := min_eq_left (Nat.succ_le_succ hlt.le)
      rw [h1, h2, h3, h4]
      push_cast
      ring
    · have h1 : min m n = n := min_eq_right hgt.le
      have h2 : min m (n + 1) = n + 1 := min_eq_right hgt
      have h3 : min (m + 1) n = n := min_eq_right (hgt.le.trans (Nat.le_succ m))
      have h4 : min (m + 1) (n + 1) = n + 1 := min_eq_right (Nat.succ_le_succ hgt.le)
      rw [h1, h2, h3, h4]
      push_cast
      ring

private noncomputable def haarSubspace :
    Submodule ℂ (MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2))) :=
  (Submodule.span ℂ (Set.range basisVec)).topologicalClosure

private lemma completeSpace_haarSubspace : CompleteSpace ↥haarSubspace :=
  completeSpace_coe_iff_isComplete.mpr (Submodule.isClosed_topologicalClosure _).isComplete

private noncomputable def haarHilbertBasis : HilbertBasis ℕ ℂ haarSubspace :=
  let : CompleteSpace ↥haarSubspace := completeSpace_haarSubspace
  HilbertBasis.mk
    (v := fun n ↦ ⟨basisVec n, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨n, rfl⟩)⟩)
    (by
      rw [orthonormal_iff_ite]
      intro m n
      simpa using (orthonormal_iff_ite.mp orthonormal_basisVec) m n)
    (by
      rw [top_le_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      change x ∈ (Submodule.span ℂ (Set.range basisVec)).topologicalClosure at hx
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
      have hy_lift : ∀ y ∈ Submodule.span ℂ (Set.range basisVec),
          ∃ z ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦
            (⟨basisVec n, Submodule.le_topologicalClosure _
              (Submodule.subset_span ⟨n, rfl⟩)⟩ : haarSubspace)), (z : _) = y := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨n, rfl⟩
          exact ⟨⟨basisVec n, Submodule.le_topologicalClosure _
            (Submodule.subset_span ⟨n, rfl⟩)⟩, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
        | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
        | add u v _ _ hu hv =>
          obtain ⟨zu, hzu, rfl⟩ := hu
          obtain ⟨zv, hzv, rfl⟩ := hv
          exact ⟨zu + zv, Submodule.add_mem _ hzu hzv, rfl⟩
        | smul c u _ hu =>
          obtain ⟨zu, hzu, rfl⟩ := hu
          exact ⟨c • zu, Submodule.smul_mem _ c hzu, rfl⟩
      intro ε hε
      obtain ⟨y, hy, hxy⟩ := hx ε hε
      obtain ⟨z, hz, rfl⟩ := hy_lift y hy
      exact ⟨z, hz, hxy⟩)

private lemma toMellinL2_hardyBasis_aux (n : ℕ) :
    haarSubspace.subtypeₗᵢ
      (haarHilbertBasis.repr.symm (hardyBasis.repr (hardyBasis n))) = basisVec n := by
  let : CompleteSpace ↥haarSubspace := completeSpace_haarSubspace
  rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
  change (haarHilbertBasis n : _) = basisVec n
  unfold haarHilbertBasis
  rw [HilbertBasis.coe_mk]

private lemma uLp_mem_span (m : ℕ) : uLp m ∈ Submodule.span ℂ (Set.range basisVec) := by
  induction m with
  | zero =>
    rw [uLp_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    have heq : uLp (m + 1) = uLp m - basisVec m := by
      unfold basisVec; abel
    rw [heq]
    exact Submodule.sub_mem _ ih (Submodule.subset_span ⟨m, rfl⟩)

private lemma floor_inv_eq_of_mem_Ioc {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) : ⌊x⁻¹⌋₊ = r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < r + 1 := by positivity
  have hx0 : 0 < x := lt_trans (inv_pos.mpr hr1_pos) hx.1
  rw [Nat.floor_eq_iff (inv_nonneg.mpr hx0.le)]
  exact ⟨(le_inv_comm₀ hr_pos hx0).mpr hx.2, (inv_lt_comm₀ hx0 hr1_pos).mpr hx.1⟩

private lemma floor_mul_inv_eq_of_mem_Ioc {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) :
    ⌊((k : ℝ) * x)⁻¹⌋₊ = r / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < r + 1 := by positivity
  have hx0 : 0 < x := lt_trans (inv_pos.mpr hr1_pos) hx.1
  have hx_lo : (r : ℝ) ≤ x⁻¹ := (le_inv_comm₀ hr_pos hx0).mpr hx.2
  have hx_hi : x⁻¹ < (r : ℝ) + 1 := (inv_lt_comm₀ hx0 hr1_pos).mpr hx.1
  rw [Nat.floor_eq_iff (inv_nonneg.mpr (mul_pos hk_pos hx0).le)]
  have hinv_eq : ((k : ℝ) * x)⁻¹ = x⁻¹ / (k : ℝ) := by field_simp [hk_pos.ne', hx0.ne']
  rw [hinv_eq]
  constructor
  · have hr_ge : ((r / k : ℕ) : ℝ) * k ≤ (r : ℝ) := by
      have h1 : k * (r / k) ≤ r := Nat.mul_div_le r k
      exact_mod_cast (by nlinarith : (r / k) * k ≤ r)
    rw [le_div_iff₀ hk_pos]
    linarith
  · have hr_lt : (r : ℝ) + 1 ≤ ((r / k : ℕ) + 1 : ℝ) * k := by
      have h1 : r < k * (r / k + 1) := Nat.lt_mul_div_succ r hk
      exact_mod_cast (by nlinarith : r + 1 ≤ (r / k + 1) * k)
    rw [div_lt_iff₀ hk_pos]
    linarith

private noncomputable def truncFn (k M : ℕ) (x : ℝ) : ℂ :=
  if x ∈ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 then
    PaperLib.NymanBeurling.noorStepFn k x
  else 0

private lemma truncFn_eq_sum {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (x : ℝ) :
    truncFn k M x = ∑ r ∈ Finset.Ico 1 (k * M),
      (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
        Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x := by
  have hkM : 1 ≤ k * M := Nat.mul_pos hk hM
  have hkM_pos : (0 : ℝ) < (k * M : ℕ) := Nat.cast_pos.mpr hkM
  by_cases hx : x ∈ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1
  · have hx0 : 0 < x := lt_trans (inv_pos.mpr hkM_pos) hx.1
    have hx_Ioc : x ∈ Set.Ioc 0 1 := ⟨hx0, hx.2⟩
    have hx_inv_lo : (1 : ℝ) ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr hx.2
    have hx_inv_hi : x⁻¹ < ((k * M : ℕ) : ℝ) := (inv_lt_comm₀ hx0 hkM_pos).mpr hx.1
    set r₀ : ℕ := ⌊x⁻¹⌋₊
    have hr₀_lo : 1 ≤ r₀ :=
      (Nat.le_floor_iff (inv_nonneg.mpr hx0.le)).mpr (by simpa using hx_inv_lo)
    have hr₀_hi : r₀ < k * M := by
      rw [Nat.floor_lt (inv_nonneg.mpr hx0.le)]
      exact hx_inv_hi
    have hr₀_mem : r₀ ∈ Finset.Ico 1 (k * M) := Finset.mem_Ico.mpr ⟨hr₀_lo, hr₀_hi⟩
    have hx_r₀ : x ∈ Set.Ioc ((r₀ + 1 : ℝ)⁻¹) ((r₀ : ℝ)⁻¹) := by
      have hr₀_pos : (0 : ℝ) < r₀ := Nat.cast_pos.mpr hr₀_lo
      have hr₀1_pos : (0 : ℝ) < r₀ + 1 := by positivity
      refine ⟨(inv_lt_comm₀ hx0 hr₀1_pos).mp (Nat.lt_floor_add_one _),
              (le_inv_comm₀ hr₀_pos hx0).mp (Nat.floor_le (inv_nonneg.mpr hx0.le))⟩
    have hsum_single : ∑ r ∈ Finset.Ico 1 (k * M),
        (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
          Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x =
        (((r₀ : ℝ) - (k : ℝ) * ((r₀ / k : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single r₀]
      · simp [hx_r₀]
      · intro r hr hne
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        by_cases hxr : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)
        · exact False.elim (hne (floor_inv_eq_of_mem_Ioc hr1 hxr).symm)
        · simp [hxr]
      · intro hnot; exact False.elim (hnot hr₀_mem)
    rw [hsum_single]
    unfold truncFn
    simp only [hx, ↓reduceIte]
    rw [PaperLib.NymanBeurling.noorStepFn_of_mem (by omega) hx_Ioc]
    rw [floor_inv_eq_of_mem_Ioc hr₀_lo hx_r₀, floor_mul_inv_eq_of_mem_Ioc hk hr₀_lo hx_r₀]
  · unfold truncFn
    simp only [hx, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr2 : r + 1 ≤ k * M := (Finset.mem_Ico.mp hr).2
    have hsub : Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) ⊆ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := by
      intro y hy
      have hr1_pos : (0 : ℝ) < r + 1 := by positivity
      have hkM_inv_le : (((k * M : ℕ) : ℝ)⁻¹) ≤ (r + 1 : ℝ)⁻¹ :=
        inv_anti₀ hr1_pos (by exact_mod_cast hr2)
      have hr_inv_le : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr1)
      exact ⟨lt_of_le_of_lt hkM_inv_le hy.1, le_trans hy.2 hr_inv_le⟩
    have hnot : x ∉ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) := fun hy ↦ hx (hsub hy)
    simp [hnot]

private lemma truncFn_memLp (k M : ℕ) :
    MemLp (truncFn k M) 2 (MeasureTheory.mellinMeasure (1 / 2)) := by
  rw [PaperLib.MeasureTheory.mellinMeasure_half_eq]
  have hind : (Set.Ioc (0 : ℝ) 1).indicator (truncFn k M) = truncFn k M := by
    ext x
    by_cases hx : x ∈ Set.Ioc 0 1
    · simp [hx]
    · have hx' : x ∉ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := fun h ↦
        hx ⟨lt_of_le_of_lt (inv_nonneg.mpr (Nat.cast_nonneg _)) h.1, h.2⟩
      rw [Set.indicator_of_notMem hx]
      unfold truncFn
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hx' h)).symm
  rw [← hind, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  have hmeas : Measurable (truncFn k M) :=
    (PaperLib.NymanBeurling.measurable_noorStepFn k).ite measurableSet_Ioc measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable (k : ℝ) ?_
  filter_upwards with x
  unfold truncFn
  split_ifs
  · exact PaperLib.NymanBeurling.norm_noorStepFn_le k x
  · rw [norm_zero]; positivity

private lemma memLp_finset_sum_aux {μ : Measure ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.zero
  | @insert a s ha ih =>
    have hadd := (hf a).add ih
    refine hadd.ae_eq (ae_of_all _ fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma toLp_finset_sum_memLp {μ : Measure ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ i, MemLp (f i) 2 μ) :
    (memLp_finset_sum_aux s f hf).toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply MeasureTheory.Lp.ext
    filter_upwards [(memLp_finset_sum_aux ∅ f hf).coeFn_toLp,
      MeasureTheory.Lp.coeFn_zero ℂ 2 μ] with x hx h0
    rw [hx, Finset.sum_empty, Finset.sum_empty, h0]
  | @insert a s ha ih =>
    have hsum_s : MemLp (∑ i ∈ s, f i) 2 μ := memLp_finset_sum_aux s f hf
    have hadd : (memLp_finset_sum_aux (insert a s) f hf).toLp (∑ i ∈ insert a s, f i) =
        ((hf a).add hsum_s).toLp (f a + ∑ i ∈ s, f i) := by
      apply MeasureTheory.Lp.ext
      filter_upwards [(memLp_finset_sum_aux (insert a s) f hf).coeFn_toLp,
        ((hf a).add hsum_s).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
      simp [Finset.sum_insert ha]
    rw [hadd, MemLp.toLp_add (hf a) hsum_s, ih, Finset.sum_insert ha]

private lemma toLp_truncFn_mem_span {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    (truncFn_memLp k M).toLp (truncFn k M) ∈
      Submodule.span ℂ (Set.range basisVec) := by
  have hIoc_eq : ∀ r : ℕ, 1 ≤ r →
      Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) =
        ((r : ℂ)⁻¹) • uFn r - ((r + 1 : ℂ)⁻¹) • uFn (r + 1) := fun r hr ↦ by
    ext x
    have hr0 : r ≠ 0 := by omega
    have hr10 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hr1_pos : (0 : ℝ) < r + 1 := by positivity
    have hinv_lt : (r + 1 : ℝ)⁻¹ < (r : ℝ)⁻¹ := inv_strictAnti₀ hr_pos (by linarith)
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, uFn_of_ne_zero hr0, uFn_of_ne_zero hr10]
    by_cases hx0 : 0 < x
    · by_cases hx1 : x ≤ (r + 1 : ℝ)⁻¹
      · have hx2 : x ≤ (r : ℝ)⁻¹ := le_trans hx1 hinv_lt.le
        have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        have hr1C : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast hr1_pos.ne'
        simp [Set.mem_Ioc, hx0, hx1, hx2, inv_mul_cancel₀ hrC, inv_mul_cancel₀ hr1C]
      · by_cases hx2 : x ≤ (r : ℝ)⁻¹
        · have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
          have hxIoc : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) := ⟨lt_of_not_ge hx1, hx2⟩
          simp [Set.mem_Ioc, hx0, hx1, hx2, hxIoc.1, inv_mul_cancel₀ hrC]
        · simp [Set.mem_Ioc, hx0, hx1, hx2]
    · have hnot : ¬ (r + 1 : ℝ)⁻¹ < x := fun h ↦ hx0 (lt_trans (inv_pos.mpr hr1_pos) h)
      simp [Set.mem_Ioc, hx0, hnot]
  let term : ℕ → ℝ → ℂ := fun r ↦
    (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
      (((r : ℂ)⁻¹) • uFn r - ((r + 1 : ℂ)⁻¹) • uFn (r + 1))
  have hterm_mem : ∀ r : ℕ, MemLp (term r) 2 (MeasureTheory.mellinMeasure (1 / 2)) := fun r ↦
    (((uFn_memLp r).const_smul _).sub ((uFn_memLp (r + 1)).const_smul _)).const_smul _
  have htrunc_eq : truncFn k M = ∑ r ∈ Finset.Ico 1 (k * M), term r := by
    ext x
    rw [truncFn_eq_sum hk hM x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    dsimp only [term]
    rw [← hIoc_eq r (Finset.mem_Ico.mp hr).1, Pi.smul_apply]
  have hLp_eq : (truncFn_memLp k M).toLp (truncFn k M) =
      ∑ r ∈ Finset.Ico 1 (k * M), (hterm_mem r).toLp (term r) := by
    rw [← toLp_finset_sum_memLp (Finset.Ico 1 (k * M)) term hterm_mem]
    apply MeasureTheory.Lp.ext
    filter_upwards [(truncFn_memLp k M).coeFn_toLp,
      (memLp_finset_sum_aux (Finset.Ico 1 (k * M)) term hterm_mem).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, htrunc_eq]
  rw [hLp_eq]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  have hr_mem : (hterm_mem r).toLp (term r) =
      (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
        ((r : ℂ)⁻¹ • uLp r - (r + 1 : ℂ)⁻¹ • uLp (r + 1)) := by
    have h1 := ((uFn_memLp r).const_smul ((r : ℂ)⁻¹)).sub
      ((uFn_memLp (r + 1)).const_smul ((r + 1 : ℂ)⁻¹))
    rw [MemLp.toLp_const_smul _ h1, MemLp.toLp_sub ((uFn_memLp r).const_smul _)
        ((uFn_memLp (r + 1)).const_smul _),
        MemLp.toLp_const_smul _ (uFn_memLp r), MemLp.toLp_const_smul _ (uFn_memLp (r + 1))]
    rfl
  rw [hr_mem]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (uLp_mem_span r)) (Submodule.smul_mem _ _ (uLp_mem_span (r + 1))))

private lemma lp_norm_sq_eq_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def]
  have hre : (∫ x : ℝ, ⟪(hf.toLp f : ℝ → ℂ) x, (hf.toLp f : ℝ → ℂ) x⟫_ℂ ∂μ).re =
      ∫ x : ℝ, (⟪(hf.toLp f : ℝ → ℂ) x, (hf.toLp f : ℝ → ℂ) x⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)).symm
  change (∫ x : ℝ, ⟪(hf.toLp f : ℝ → ℂ) x, (hf.toLp f : ℝ → ℂ) x⟫_ℂ ∂μ).re =
    ∫ x : ℝ, ‖f x‖ ^ 2 ∂μ
  rw [hre]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply', mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

private lemma tendsto_toLp_truncFn {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun M ↦ (truncFn_memLp k M).toLp (truncFn k M)) atTop
      (𝓝 ((PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((k : ℝ) / ε ^ 2)
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right M₀ 1) hM
  have hkM_pos : (0 : ℝ) < (k * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hk hM1)
  rw [dist_eq_norm]
  have hdiff_mem : MemLp (fun x ↦ truncFn k M x - PaperLib.NymanBeurling.noorStepFn k x) 2
      (MeasureTheory.mellinMeasure (1 / 2)) :=
    (truncFn_memLp k M).sub (PaperLib.NymanBeurling.noorStepFn_memLp k)
  have hnorm_sq : ‖(truncFn_memLp k M).toLp (truncFn k M) -
      (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k)‖ ^ 2 ≤
      (k : ℝ) / (M : ℝ) := by
    have hLp_sub : (truncFn_memLp k M).toLp (truncFn k M) -
        (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
          (PaperLib.NymanBeurling.noorStepFn k) =
        hdiff_mem.toLp (fun x ↦ truncFn k M x - PaperLib.NymanBeurling.noorStepFn k x) :=
      (MemLp.toLp_sub (truncFn_memLp k M) (PaperLib.NymanBeurling.noorStepFn_memLp k)).symm
    have hint_l : IntegrableOn
        (fun x ↦ ‖truncFn k M x - PaperLib.NymanBeurling.noorStepFn k x‖ ^ 2)
        (Set.Ioi 0) volume := by
      have hdiff_mem' := hdiff_mem
      rw [PaperLib.MeasureTheory.mellinMeasure_half_eq] at hdiff_mem'
      exact hdiff_mem'.norm.integrable_sq
    rw [hLp_sub, lp_norm_sq_eq_integral hdiff_mem, PaperLib.MeasureTheory.mellinMeasure_half_eq]
    have hbd : ∀ x : ℝ,
        ‖truncFn k M x - PaperLib.NymanBeurling.noorStepFn k x‖ ^ 2 ≤
          Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹)) (fun _ ↦ (k : ℝ) ^ 2) x := by
      intro x
      by_cases hx : x ∈ Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹)
      · have hx1 : x ∉ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := fun h ↦ not_lt.mpr hx.2 h.1
        unfold truncFn
        simp only [hx1, ↓reduceIte, zero_sub, norm_neg, hx, Set.indicator_of_mem]
        exact sq_le_sq' (by linarith [norm_nonneg (PaperLib.NymanBeurling.noorStepFn k x),
          PaperLib.NymanBeurling.norm_noorStepFn_le k x])
          (PaperLib.NymanBeurling.norm_noorStepFn_le k x)
      · have heq : truncFn k M x - PaperLib.NymanBeurling.noorStepFn k x = 0 := by
          unfold truncFn
          by_cases hx01 : x ∈ Set.Ioc 0 1
          · have hxt : x ∈ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 :=
              ⟨lt_of_not_ge fun hle ↦ hx ⟨hx01.1, hle⟩, hx01.2⟩
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hxt), sub_self]
          · have hxt : x ∉ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := fun h ↦
              hx01 ⟨lt_of_le_of_lt (inv_nonneg.mpr (Nat.cast_nonneg _)) h.1, h.2⟩
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxt h),
              PaperLib.NymanBeurling.noorStepFn_eq_zero_of_notMem hx01, sub_self]
        rw [heq, norm_zero, sq, mul_zero]
        exact Set.indicator_apply_nonneg fun _ ↦ by positivity
    have hint_bd : IntegrableOn (Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹))
        (fun _ ↦ (k : ℝ) ^ 2)) (Set.Ioi 0) volume := by
      rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
      exact integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc
      ∫ x in Set.Ioi 0, ‖truncFn k M x - PaperLib.NymanBeurling.noorStepFn k x‖ ^ 2
        ≤ ∫ x in Set.Ioi 0, Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹))
            (fun _ ↦ (k : ℝ) ^ 2) x :=
          integral_mono hint_l.integrable hint_bd.integrable hbd
      _ = (((k * M : ℕ) : ℝ)⁻¹) * (k : ℝ) ^ 2 := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, integral_const, smul_eq_mul,
              Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (inv_nonneg.mpr hkM_pos.le)]
      _ = (k : ℝ) / (M : ℝ) := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have hM0 : (M : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hk0, hM0]
  have hlt : (k : ℝ) / (M : ℝ) < ε ^ 2 := by
    have hM_gt : (k : ℝ) / ε ^ 2 < M :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (le_max_left M₀ 1) hM)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)] at hM_gt
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < M)]
    linarith
  have hnorm_lt : ‖(truncFn_memLp k M).toLp (truncFn k M) -
      (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k)‖ ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt hnorm_sq hlt
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_lt

private lemma noorStepFn_mem_haarSubspace {k : ℕ} (hk : 1 ≤ k) :
    (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
      (PaperLib.NymanBeurling.noorStepFn k) ∈ haarSubspace := by
  unfold haarSubspace
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact isClosed_closure.mem_of_tendsto (tendsto_toLp_truncFn hk)
    ((eventually_ge_atTop 1).mono fun M hM ↦ subset_closure (toLp_truncFn_mem_span hk hM))

private noncomputable def harm (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹

private lemma harm_zero : harm 0 = 0 := by
  simp [harm]

private lemma harm_succ (n : ℕ) : harm (n + 1) = harm n + (n + 1 : ℝ)⁻¹ := by
  unfold harm
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  push_cast
  rfl

private lemma harm_sub_harm_le_log {k Q : ℕ} (hk : 1 ≤ k) (hQ : 1 ≤ Q) :
    |harm (k * Q) - harm Q - Real.log k| ≤ (Q : ℝ)⁻¹ := by
  have _hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hkQ : Q ≤ k * Q := Nat.le_mul_of_pos_left Q hk
  have hsplit_int : ∀ d : ℕ,
      ∑ j ∈ Finset.Ico Q (Q + d), ∫ x in (j : ℝ)..(j + 1 : ℝ), x⁻¹ =
        ∫ x in (Q : ℝ)..((Q + d : ℕ) : ℝ), x⁻¹ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show Q + (d + 1) = (Q + d) + 1 by ring,
          Finset.sum_Ico_succ_top (by omega : Q ≤ Q + d), ih]
      have hInt1 :
          IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (Q : ℝ) ((Q + d : ℕ) : ℝ) := by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : Q ≤ Q + d))] at hx
        exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
      have hInt2 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume
          ((Q + d : ℕ) : ℝ) ((Q + d : ℕ) + 1 : ℝ) := by
        apply ContinuousOn.intervalIntegrable
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hqd : (1 : ℝ) ≤ (Q + d : ℕ) := by exact_mod_cast (by omega : 1 ≤ Q + d)
        exact (continuousAt_inv₀ (by linarith [hx.1, hqd])).continuousWithinAt
      rw [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
      push_cast; rfl
  have hint_eq :
      ∑ j ∈ Finset.Ico Q (k * Q), ∫ x in (j : ℝ)..(j + 1 : ℝ), x⁻¹ = Real.log k := by
    have hd := hsplit_int (k * Q - Q)
    have hQkd : Q + (k * Q - Q) = k * Q := by omega
    rw [hQkd] at hd
    rw [hd, integral_inv_of_pos hQ_pos (by exact_mod_cast (Nat.mul_pos hk hQ : 0 < k * Q))]
    have hdiv : ((k * Q : ℕ) : ℝ) / (Q : ℝ) = (k : ℝ) := by
      push_cast; field_simp [hQ_pos.ne']
    rw [hdiv]
  have hlo : ∑ j ∈ Finset.Ico Q (k * Q), (j + 1 : ℝ)⁻¹ ≤
      ∑ j ∈ Finset.Ico Q (k * Q), ∫ x in (j : ℝ)..(j + 1 : ℝ), x⁻¹ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := le_trans hQ (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hconst : (j + 1 : ℝ)⁻¹ = ∫ _ in (j : ℝ)..(j + 1 : ℝ), (j + 1 : ℝ)⁻¹ := by simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_
      fun x hx ↦ ?_
    · apply ContinuousOn.intervalIntegrable
      intro x hx'
      rw [Set.uIcc_of_le (by linarith)] at hx'
      exact (continuousAt_inv₀ (by linarith [hx'.1])).continuousWithinAt
    · exact inv_anti₀ (lt_of_lt_of_le hj_pos hx.1) hx.2
  have hhi : ∑ j ∈ Finset.Ico Q (k * Q), ∫ x in (j : ℝ)..(j + 1 : ℝ), x⁻¹ ≤
      ∑ j ∈ Finset.Ico Q (k * Q), (j : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := le_trans hQ (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hconst : (j : ℝ)⁻¹ = ∫ _ in (j : ℝ)..(j + 1 : ℝ), (j : ℝ)⁻¹ := by simp
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const
      fun x hx ↦ ?_
    · apply ContinuousOn.intervalIntegrable
      intro x hx'
      rw [Set.uIcc_of_le (by linarith)] at hx'
      exact (continuousAt_inv₀ (by linarith [hx'.1])).continuousWithinAt
    · exact inv_anti₀ hj_pos hx.1
  have hsum_succ :
      ∀ d : ℕ, ∑ j ∈ Finset.Ico Q (Q + d), (j + 1 : ℝ)⁻¹ = harm (Q + d) - harm Q := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show Q + (d + 1) = (Q + d) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
          harm_succ]
      push_cast; ring
  have hsum_self : ∀ d : ℕ,
      ∑ j ∈ Finset.Ico Q (Q + d), (j : ℝ)⁻¹ =
        harm (Q + d) - harm Q + (Q : ℝ)⁻¹ - ((Q + d : ℕ) : ℝ)⁻¹ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show Q + (d + 1) = (Q + d) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
          harm_succ]
      push_cast; ring
  have h1 := hsum_succ (k * Q - Q)
  have h2 := hsum_self (k * Q - Q)
  have hQkd : Q + (k * Q - Q) = k * Q := by omega
  rw [hQkd] at h1 h2
  rw [hint_eq, h1] at hlo
  rw [hint_eq, h2] at hhi
  have hkQ_nonneg : (0 : ℝ) ≤ ((k * Q : ℕ) : ℝ)⁻¹ := by positivity
  rw [abs_le]
  constructor <;> linarith

private noncomputable def telescTerm (k Q r : ℕ) : ℝ :=
  (k : ℝ) * ((r / k : ℕ) : ℝ) / (r : ℝ) + harm Q - harm (r / k) - 1

private lemma telescTerm_sub_succ {k Q r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    telescTerm k Q r - telescTerm k Q (r + 1) =
      (k : ℝ) * ((r / k : ℕ) : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr10 : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold telescTerm
  by_cases hdvd : k ∣ r + 1
  · obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq
      · exact hp
    have hkq : k * q = k * (q - 1) + k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
    have hr1_div : (r + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
    have hr_div : r / k = q - 1 := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · have hq' := hq; rw [hkq] at hq'; rw [Nat.mul_comm]; omega
      · rw [Nat.sub_add_cancel hq1, Nat.mul_comm]; omega
    have hq_succ : q = (q - 1) + 1 := by omega
    rw [hr1_div, hr_div]
    conv_lhs => rw [hq_succ, harm_succ]
    have hr_eq : (r : ℝ) = (k : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) - 1 := by
      have hr' : r + 1 = k * ((q - 1) + 1) := by rw [hq, Nat.sub_add_cancel hq1]
      have hrc : (r : ℝ) + 1 = (k : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) := by exact_mod_cast hr'
      linarith
    have hq_ne : ((q - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [hr_eq]
    have hr_ne' : (k : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) - 1 ≠ 0 := by
      rw [← hr_eq]; exact hr0
    field_simp [hk0, hr_ne', hq_ne]
    ring
  · have hdiv_eq : (r + 1) / k = r / k := by
      have _hmod_ne : (r + 1) % k ≠ 0 := fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
      have hdiv_add := Nat.div_add_mod (r + 1) k
      have hmod_lt := Nat.mod_lt (r + 1) hk
      have h1 : (r + 1) / k * k ≤ r := by
        rw [Nat.mul_comm]; omega
      have h2 : r < ((r + 1) / k + 1) * k := by
        rw [Nat.add_one_mul, Nat.mul_comm ((r + 1) / k) k]; omega
      exact (Nat.div_eq_of_lt_le h1 h2).symm
    rw [hdiv_eq]
    push_cast
    field_simp [hr0, hr10]
    ring

private lemma sum_Ico_noorStep_first {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    ∑ r ∈ Finset.Ico m N, (r : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) = harm N - harm m := by
  have hgen : ∀ d : ℕ, ∑ r ∈ Finset.Ico m (m + d), (r : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) =
      harm (m + d) - harm m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by ring,
          Finset.sum_Ico_succ_top (by omega : m ≤ m + d), ih, harm_succ]
      have hmd0 : (m + d : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + d ≠ 0)
      have hmd1 : (m + d : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hmd0, hmd1]
      ring
  have h1 := hgen (N - m)
  have hmN : m + (N - m) = N := by omega
  rwa [hmN] at h1

private lemma sum_Ico_noorStep_second {k Q m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmQ : m ≤ k * Q) :
    ∑ r ∈ Finset.Ico m (k * Q), (k : ℝ) * ((r / k : ℕ) : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) =
      telescTerm k Q m := by
  have hgen : ∀ d : ℕ,
      ∑ r ∈ Finset.Ico m (m + d), (k : ℝ) * ((r / k : ℕ) : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) =
        telescTerm k Q m - telescTerm k Q (m + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by ring,
          Finset.sum_Ico_succ_top (by omega : m ≤ m + d), ih]
      rw [← telescTerm_sub_succ hk (by omega : 1 ≤ m + d)]
      ring
  have h1 := hgen (k * Q - m)
  have hmQ' : m + (k * Q - m) = k * Q := by omega
  rw [hmQ'] at h1
  rw [h1]
  have hQ0 : telescTerm k Q (k * Q) = 0 := by
    by_cases hQz : Q = 0
    · subst hQz; omega
    · have _hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero hQz
      unfold telescTerm
      rw [Nat.mul_div_cancel_left Q hk]
      have hkQ0 : ((k * Q : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hkQ0]
      ring
  rw [hQ0, sub_zero]

private lemma integrableOn_finset_sum_aux (s : Finset ℕ) (S : Set ℝ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ r ∈ s, IntegrableOn (f r) S volume) :
    IntegrableOn (fun x ↦ ∑ r ∈ s, f r x) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma setIntegral_finset_sum_aux (s : Finset ℕ) (S : Set ℝ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ r ∈ s, IntegrableOn (f r) S volume) :
    ∫ x in S, (∑ r ∈ s, f r x) = ∑ r ∈ s, ∫ x in S, f r x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : IntegrableOn (f a) S volume := hf a (Finset.mem_insert_self a s)
    have hs_int : IntegrableOn (fun x ↦ ∑ r ∈ s, f r x) S volume :=
      integrableOn_finset_sum_aux s S f fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    rw [integral_add ha_int hs_int, ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

private lemma inner_uLp_truncFn {k m Q : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hQ : m + 1 ≤ Q) :
    ⟪uLp m, (truncFn_memLp k Q).toLp (truncFn k Q)⟫_ℂ =
      (((m : ℝ) * ((harm (k * Q) - harm Q) + harm (m / k) - harm m + 1) -
        (k : ℝ) * ((m / k : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hkQ : m ≤ k * Q := le_trans (by omega : m ≤ Q) (Nat.le_mul_of_pos_left Q hk)
  rw [MeasureTheory.L2.inner_def]
  have hcoe : (fun x : ℝ ↦ ⟪(uLp m : ℝ → ℂ) x,
      ((truncFn_memLp k Q).toLp (truncFn k Q) : ℝ → ℂ) x⟫_ℂ) =ᵐ[
        MeasureTheory.mellinMeasure (1 / 2)]
      fun x : ℝ ↦ star (uFn m x) * truncFn k Q x := by
    unfold uLp
    filter_upwards [(uFn_memLp m).coeFn_toLp, (truncFn_memLp k Q).coeFn_toLp] with x ha hb
    rw [ha, hb, RCLike.inner_apply']
    rfl
  rw [integral_congr_ae hcoe, PaperLib.MeasureTheory.mellinMeasure_half_eq]
  have hprod : (fun x : ℝ ↦ star (uFn m x) * truncFn k Q x) =
      fun x ↦ ∑ r ∈ Finset.Ico m (k * Q),
        (((m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) : ℝ) : ℂ) *
          Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x := by
    ext x
    rw [uFn_of_ne_zero (by omega)]
    by_cases hx : x ∈ Set.Ioc (((k * Q : ℕ) : ℝ)⁻¹) ((m : ℝ)⁻¹)
    · have hkQ_pos : (0 : ℝ) < (k * Q : ℕ) := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 < x := lt_trans (inv_pos.mpr hkQ_pos) hx.1
      have hm_inv_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
      have hx1 : x ∈ Set.Ioc (((k * Q : ℕ) : ℝ)⁻¹) 1 := ⟨hx.1, le_trans hx.2 hm_inv_le⟩
      have hxm : x ∈ Set.Ioc 0 (m : ℝ)⁻¹ := ⟨hx0, hx.2⟩
      have hx_Ioc : x ∈ Set.Ioc 0 1 := ⟨hx0, hx1.2⟩
      set r₀ : ℕ := ⌊x⁻¹⌋₊
      have hr₀_lo : m ≤ r₀ := (Nat.le_floor_iff (inv_nonneg.mpr hx0.le)).mpr
        ((le_inv_comm₀ (by positivity) hx0).mpr hx.2)
      have hr₀_hi : r₀ < k * Q := by
        rw [Nat.floor_lt (inv_nonneg.mpr hx0.le)]
        exact (inv_lt_comm₀ hx0 hkQ_pos).mpr hx.1
      have hr₀_mem : r₀ ∈ Finset.Ico m (k * Q) := Finset.mem_Ico.mpr ⟨hr₀_lo, hr₀_hi⟩
      have hx_r₀ : x ∈ Set.Ioc ((r₀ + 1 : ℝ)⁻¹) ((r₀ : ℝ)⁻¹) := by
        have hr₀_pos : (0 : ℝ) < r₀ := Nat.cast_pos.mpr (by omega)
        have hr₀1_pos : (0 : ℝ) < r₀ + 1 := by positivity
        refine ⟨(inv_lt_comm₀ hx0 hr₀1_pos).mp (Nat.lt_floor_add_one _),
                (le_inv_comm₀ hr₀_pos hx0).mp (Nat.floor_le (inv_nonneg.mpr hx0.le))⟩
      have hsum : ∑ r ∈ Finset.Ico m (k * Q),
          (((m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) : ℝ) : ℂ) *
            Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x =
          (((m : ℝ) * ((r₀ : ℝ) - (k : ℝ) * ((r₀ / k : ℕ) : ℝ)) : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single r₀]
        · simp [hx_r₀]
        · intro r hr hne
          have hr1 : 1 ≤ r := le_trans hm (Finset.mem_Ico.mp hr).1
          by_cases hxr : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)
          · exact False.elim (hne (floor_inv_eq_of_mem_Ioc hr1 hxr).symm)
          · simp [hxr]
        · intro hnot; exact False.elim (hnot hr₀_mem)
      rw [hsum]
      unfold truncFn
      simp only [hxm, Set.indicator_of_mem, Complex.star_def, Complex.conj_natCast,
        hx1, ↓reduceIte]
      rw [PaperLib.NymanBeurling.noorStepFn_of_mem (by omega) hx_Ioc]
      rw [floor_inv_eq_of_mem_Ioc (by omega) hx_r₀,
          floor_mul_inv_eq_of_mem_Ioc hk (by omega) hx_r₀]
      push_cast; ring
    · have hlhs0 : star ((Set.Ioc 0 (m : ℝ)⁻¹).indicator (fun _ ↦ (m : ℂ)) x) *
          truncFn k Q x = 0 := by
        by_cases hxm : x ∈ Set.Ioc 0 (m : ℝ)⁻¹
        · have hnt : x ∉ Set.Ioc (((k * Q : ℕ) : ℝ)⁻¹) 1 := fun h ↦ hx ⟨h.1, hxm.2⟩
          rw [Set.indicator_of_mem hxm]
          unfold truncFn
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnt h), mul_zero]
        · simp [hxm]
      rw [hlhs0]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrm : m ≤ r := (Finset.mem_Ico.mp hr).1
      have hrkQ : r + 1 ≤ k * Q := (Finset.mem_Ico.mp hr).2
      have hsub : Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) ⊆
          Set.Ioc (((k * Q : ℕ) : ℝ)⁻¹) ((m : ℝ)⁻¹) := fun y hy ↦ by
        have hr1_pos : (0 : ℝ) < r + 1 := by positivity
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        exact ⟨lt_of_le_of_lt (inv_anti₀ hr1_pos (by exact_mod_cast hrkQ)) hy.1,
               le_trans hy.2 (inv_anti₀ hm_pos (by exact_mod_cast hrm))⟩
      have hnt : x ∉ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) := fun h ↦ hx (hsub h)
      simp [hnt]
  rw [hprod]
  have hint_term : ∀ r ∈ Finset.Ico m (k * Q),
      IntegrableOn (fun x : ℝ ↦
        (((m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) : ℝ) : ℂ) *
          Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x)
        (Set.Ioi 0) volume := fun r _ ↦ by
    refine Integrable.const_mul ?_ _
    change IntegrableOn _ (Set.Ioi 0) volume
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    exact (integrableOn_const (hs := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono_set Set.inter_subset_left
  rw [setIntegral_finset_sum_aux (Finset.Ico m (k * Q)) (Set.Ioi 0) _ hint_term]
  have hint_val : ∀ r ∈ Finset.Ico m (k * Q),
      ∫ x in Set.Ioi 0,
        (((m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) : ℝ) : ℂ) *
          Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x =
      (((m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) *
        ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) : ℝ) : ℂ) := fun r hr ↦ by
    have hr1 : 1 ≤ r := le_trans hm (Finset.mem_Ico.mp hr).1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hr1_pos : (0 : ℝ) < r + 1 := by positivity
    have hinv_le : (r + 1 : ℝ)⁻¹ ≤ (r : ℝ)⁻¹ := inv_anti₀ hr_pos (by linarith)
    have hsub_Ioi : Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) ⊆ Set.Ioi 0 := fun y hy ↦
      lt_trans (inv_pos.mpr hr1_pos) hy.1
    rw [integral_const_mul, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_Ioi]
    simp only [Pi.one_apply]
    rw [integral_const, Complex.real_smul, mul_one, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hinv_le)]
    push_cast; ring
  rw [Finset.sum_congr rfl hint_val]
  have hreal_sum : ∑ r ∈ Finset.Ico m (k * Q),
      (m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) =
      (m : ℝ) * ((harm (k * Q) - harm Q) + harm (m / k) - harm m + 1) -
        (k : ℝ) * ((m / k : ℕ) : ℝ) := by
    have h1 := sum_Ico_noorStep_first hm hkQ
    have h2 := sum_Ico_noorStep_second hk hm hkQ (Q := Q)
    have hsplit : ∑ r ∈ Finset.Ico m (k * Q),
        (m : ℝ) * ((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ)) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) =
        (m : ℝ) * ((∑ r ∈ Finset.Ico m (k * Q), (r : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹)) -
          (∑ r ∈ Finset.Ico m (k * Q),
            (k : ℝ) * ((r / k : ℕ) : ℝ) * ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹))) := by
      symm
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hsplit, h1, h2]
    unfold telescTerm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
    ring
  rw [← Complex.ofReal_sum, hreal_sum]

private lemma inner_uLp_noorStepFn {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ⟪uLp m, (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k)⟫_ℂ =
      (((m : ℝ) * (Real.log k + harm (m / k) - harm m + 1) -
        (k : ℝ) * ((m / k : ℕ) : ℝ) : ℝ) : ℂ) := by
  have h1 : Tendsto (fun Q ↦ ⟪uLp m, (truncFn_memLp k Q).toLp (truncFn k Q)⟫_ℂ)
      atTop (𝓝 ⟪uLp m, (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k)⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp (tendsto_toLp_truncFn hk)
  have h2 : Tendsto (fun Q ↦ ⟪uLp m, (truncFn_memLp k Q).toLp (truncFn k Q)⟫_ℂ)
      atTop (𝓝 (((m : ℝ) * (Real.log k + harm (m / k) - harm m + 1) -
        (k : ℝ) * ((m / k : ℕ) : ℝ) : ℝ) : ℂ)) := by
    have hlog : Tendsto (fun Q : ℕ ↦ harm (k * Q) - harm Q) atTop (𝓝 (Real.log k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt ε⁻¹
      refine ⟨max Q₀ 1, fun Q hQ ↦ ?_⟩
      have hQ1 : 1 ≤ Q := le_trans (le_max_right Q₀ 1) hQ
      have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
      have hQ_gt : ε⁻¹ < Q := lt_of_lt_of_le hQ₀ (by exact_mod_cast le_trans (le_max_left Q₀ 1) hQ)
      have hinv : (Q : ℝ)⁻¹ < ε := by
        rw [inv_lt_comm₀ hQ_pos hε]
        exact hQ_gt
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (harm_sub_harm_le_log hk hQ1) hinv
    have hrhs : Tendsto (fun Q : ℕ ↦
        (((m : ℝ) * ((harm (k * Q) - harm Q) + harm (m / k) - harm m + 1) -
          (k : ℝ) * ((m / k : ℕ) : ℝ) : ℝ) : ℂ)) atTop
        (𝓝 (((m : ℝ) * (Real.log k + harm (m / k) - harm m + 1) -
          (k : ℝ) * ((m / k : ℕ) : ℝ) : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact (((tendsto_const_nhds.mul
        (((hlog.add tendsto_const_nhds).sub tendsto_const_nhds).add tendsto_const_nhds)).sub
        tendsto_const_nhds))
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with Q hQ
    exact (inner_uLp_truncFn hk hm hQ).symm
  exact tendsto_nhds_unique h1 h2

private lemma inner_basisVec_noorStepFn {k n : ℕ} (hk : 1 ≤ k) :
    ⟪basisVec n, (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k)⟫_ℂ =
      (noorLogCoeff k n : ℂ) := by
  unfold basisVec
  rw [inner_sub_left, noorLogCoeff_of_ne_zero (by omega)]
  have heq_harm : ∀ t : ℕ, (∑ j ∈ Finset.Icc 1 t, (j : ℝ)⁻¹) = harm t := fun _ ↦ rfl
  simp_rw [heq_harm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [uLp_zero, inner_zero_left, zero_sub, inner_uLp_noorStepFn hk (by omega)]
    by_cases hk1 : k = 1
    · subst hk1
      simp [harm_succ, harm_zero]
    · have h1k : 1 / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [Nat.zero_div, h1k, harm_zero, harm_succ, harm_zero]
      push_cast
      ring
  · rw [inner_uLp_noorStepFn hk hn, inner_uLp_noorStepFn hk (by omega)]
    rw [← Complex.ofReal_sub]
    congr 1
    have hharm_m1 : harm (n + 1) = harm n + (n + 1 : ℝ)⁻¹ := harm_succ n
    by_cases hdvd : k ∣ n + 1
    · obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at hq
        · exact hp
      have hkq : k * q = k * (q - 1) + k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
      have hdiv1 : (n + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
      have hdiv0 : n / k = q - 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · have hq' := hq; rw [hkq] at hq'; rw [Nat.mul_comm]; omega
        · rw [Nat.sub_add_cancel hq1, Nat.mul_comm]; omega
      have hq_succ : q = (q - 1) + 1 := by omega
      rw [hdiv1, hdiv0, hharm_m1]
      conv_lhs => rw [hq_succ, harm_succ]
      have hn_eq : (n : ℝ) = (k : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) - 1 := by
        have : n + 1 = k * ((q - 1) + 1) := by rw [hq, Nat.sub_add_cancel hq1]
        have hc : (n : ℝ) + 1 = (k : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hq_ne : ((q - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [hn_eq]
      field_simp [hq_ne]
      ring
    · have hdiv_eq : (n + 1) / k = n / k := by
        have _hmod_ne : (n + 1) % k ≠ 0 := fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
        have hdiv_add := Nat.div_add_mod (n + 1) k
        have hmod_lt := Nat.mod_lt (n + 1) hk
        have h1 : (n + 1) / k * k ≤ n := by
          rw [Nat.mul_comm]; omega
        have h2 : n < ((n + 1) / k + 1) * k := by
          rw [Nat.add_one_mul, Nat.mul_comm ((n + 1) / k) k]; omega
        exact (Nat.div_eq_of_lt_le h1 h2).symm
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [hdiv_eq, hharm_m1]
      push_cast
      field_simp [hn1_ne]
      ring

public section

/-- The canonical linear isometry from `HardySpace` to `Lp ℂ 2 (mellinMeasure (1 / 2))` sending
`hardyBasis n` to the $n$-th Mellin Haar vector `1_{(0, 1/n]} ⋅ n - 1_{(0, 1/(n+1)]} ⋅ (n + 1)`. -/
noncomputable def toMellinL2 :
    HardySpace →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2)) :=
  haarSubspace.subtypeₗᵢ.comp
    (haarHilbertBasis.repr.symm.toLinearIsometry.comp hardyBasis.repr.toLinearIsometry)

/-- Under `toMellinL2`, `-hardyBasis 0` corresponds almost everywhere on `(0, ∞)` to the indicator
function $\mathbf{1}_{(0, 1]}$. -/
theorem toMellinL2_neg_hardyBasis_zero_ae :
    (toMellinL2 (-hardyBasis 0) : ℝ → ℂ) =ᵐ[MeasureTheory.mellinMeasure (1 / 2)]
      Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ) := by
  have h0 : toMellinL2 (-hardyBasis 0) = uLp 1 := by
    unfold toMellinL2
    rw [LinearIsometry.map_neg]
    change -(haarSubspace.subtypeₗᵢ
      (haarHilbertBasis.repr.symm (hardyBasis.repr (hardyBasis 0)))) = uLp 1
    rw [toMellinL2_hardyBasis_aux 0]
    unfold basisVec
    rw [uLp_zero, zero_sub, neg_neg]
  rw [h0]
  unfold uLp
  filter_upwards [(uFn_memLp 1).coeFn_toLp] with x hx
  rw [hx, uFn_of_ne_zero one_ne_zero]
  simp; rfl

/-- `toMellinL2 (-hardyBasis 0)` equals the `Lp` class of $\mathbf{1}_{(0, 1]}$. -/
theorem toMellinL2_neg_hardyBasis_zero
    (h : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) 2
      (MeasureTheory.mellinMeasure (1 / 2))) :
    toMellinL2 (-hardyBasis 0) = h.toLp (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ)) := by
  apply MeasureTheory.Lp.ext
  exact toMellinL2_neg_hardyBasis_zero_ae.trans h.coeFn_toLp.symm

/-- Under `toMellinL2`, `noorLog k` equals the `Lp` class of
`PaperLib.NymanBeurling.noorStepFn k`. -/
theorem toMellinL2_noorLog (k : ℕ) :
    toMellinL2 (noorLog k) =
      (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp
        (PaperLib.NymanBeurling.noorStepFn k) := by
  by_cases hk : k = 0
  · subst hk
    rw [noorLog_zero, map_zero]
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 (MeasureTheory.mellinMeasure (1 / 2)),
      (PaperLib.NymanBeurling.noorStepFn_memLp 0).coeFn_toLp] with x h0 hx
    rw [h0, Pi.zero_apply, hx, PaperLib.NymanBeurling.noorStepFn_zero_left]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let : CompleteSpace ↥haarSubspace := completeSpace_haarSubspace
    set g : MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2)) :=
      (PaperLib.NymanBeurling.noorStepFn_memLp k).toLp (PaperLib.NymanBeurling.noorStepFn k)
    set gS : haarSubspace := ⟨g, noorStepFn_mem_haarSubspace hk1⟩
    have hrepr : haarHilbertBasis.repr gS = hardyBasis.repr (noorLog k) := by
      apply lp.ext
      funext n
      rw [HilbertBasis.repr_apply_apply, hardyBasis_repr_noorLog k n]
      have hb : (haarHilbertBasis n : _) = basisVec n := by
        unfold haarHilbertBasis
        rw [HilbertBasis.coe_mk]
      change ⟪(haarHilbertBasis n : MeasureTheory.Lp ℂ 2 (MeasureTheory.mellinMeasure (1 / 2))),
        g⟫_ℂ = (noorLogCoeff k n : ℂ)
      rw [hb]
      exact inner_basisVec_noorStepFn hk1
    have hgS : haarHilbertBasis.repr.symm (hardyBasis.repr (noorLog k)) = gS := by
      rw [← hrepr, LinearIsometryEquiv.symm_apply_apply]
    unfold toMellinL2
    change haarSubspace.subtypeₗᵢ
      (haarHilbertBasis.repr.symm (hardyBasis.repr (noorLog k))) = g
    rw [hgS]
    rfl

/-- Almost-everywhere formulation of `toMellinL2_noorLog`. -/
theorem toMellinL2_noorLog_ae (k : ℕ) :
    (toMellinL2 (noorLog k) : ℝ → ℂ) =ᵐ[MeasureTheory.mellinMeasure (1 / 2)]
      PaperLib.NymanBeurling.noorStepFn k := by
  rw [toMellinL2_noorLog k]
  exact (PaperLib.NymanBeurling.noorStepFn_memLp k).coeFn_toLp

/-- Mellin–Plancherel evaluation of `toMellinL2 (-hardyBasis 0)` along the critical line. -/
theorem mellinPlancherel_toMellinL2_neg_hardyBasis_zero_ae :
    (MeasureTheory.mellinPlancherelₗᵢ ℂ (1 / 2) (toMellinL2 (-hardyBasis 0)) : ℝ → ℂ) =ᵐ[
      MeasureTheory.mellinVerticalMeasure]
        fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
  have hind : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) 2
      (MeasureTheory.mellinMeasure (1 / 2)) := by
    rw [PaperLib.MeasureTheory.mellinMeasure_half_eq,
        memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
    exact MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by simp)
  rw [toMellinL2_neg_hardyBasis_zero hind]
  have hm : MellinConvergent (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ))
      (((1 / 2 : ℝ) : ℂ)) :=
    (hasMellin_one_Ioc (s := ((1 / 2 : ℝ) : ℂ)) (by norm_num)).1
  filter_upwards [MeasureTheory.coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hm hind]
    with t ht
  rw [ht]
  have h1 := (hasMellin_one_Ioc (s := (1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by norm_num)).2
  change mellin ((Set.Ioc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)) _ = _
  simpa [one_div] using h1

/-- Mellin–Plancherel evaluation of `toMellinL2 (noorLog k)` along the critical line
for $k \ge 1$. -/
theorem mellinPlancherel_toMellinL2_noorLog_ae {k : ℕ} (hk : 1 ≤ k) :
    (MeasureTheory.mellinPlancherelₗᵢ ℂ (1 / 2) (toMellinL2 (noorLog k)) : ℝ → ℂ) =ᵐ[
      MeasureTheory.mellinVerticalMeasure]
        fun t : ℝ ↦
          ((1 - (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) /
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
            riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  rw [toMellinL2_noorLog k]
  have hm : MellinConvergent (PaperLib.NymanBeurling.noorStepFn k) (((1 / 2 : ℝ) : ℂ)) :=
    PaperLib.NymanBeurling.mellinConvergent_noorStepFn (by norm_num)
  filter_upwards [MeasureTheory.coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hm
    (PaperLib.NymanBeurling.noorStepFn_memLp k)] with t ht
  rw [ht]
  have hne : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun heq ↦ by
    have := congrArg Complex.re heq
    norm_num at this
  have hmeq := PaperLib.NymanBeurling.mellin_noorStepFn_eq hk
    (s := (1 / 2 : ℂ) + (t : ℂ) * Complex.I) (by simp) hne
  have hexp : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - (t : ℂ) * Complex.I := by
    ring
  rw [hexp] at hmeq
  simpa using hmeq

end

end PaperLib.HardySpace
