/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DistributionalDampedJump

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise `C¹` Gluing and Periodic Extension for Distributional Damped Second-Order ODEs

General reusable gluing, Lipschitz-derivative, quadratic Taylor, and periodic-extension theorems
for the one-dimensional distributional damped second-order ODE `-u'' - c u' = g - ν` introduced in
`PaperLib.Analysis.ODE.DistributionalDampedJump`.

## Main declarations

* **Piecewise FTC, Lipschitz derivative & Taylor**:
  `ODE.integral_eq_sub_of_piecewise_hasDerivAt`, `ODE.abs_sub_le_of_piecewise_hasDerivAt_bound`,
  `ODE.lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound`,
  `ODE.lipschitzWith_of_locallyFinite_hasDerivAt_bound`,
  `ODE.lipschitzWith_of_piecewise_hasDerivAt_bound`, `ODE.abs_sub_deriv_mul_le_half_mul_sq`,
  `ODE.isDistributionalDampedSecondOrderSol_of_piecewise_hasDerivAt`.
* **Two-piece gluing**: `ODE.glueTwoPiece`, `_def`, `_of_lt`, `_of_ge`, `_of_le`, `_at`,
  `continuous_glueTwoPiece`, `contDiff_one_glueTwoPiece_of_contDiffOn`,
  `deriv_glueTwoPiece_of_contDiffOn`, `contDiff_one_glueTwoPiece`, `deriv_glueTwoPiece`,
  `isDistributionalDampedSecondOrderSol_glueTwoPiece`.
* **Three-piece gluing**: `ODE.glueThreePiece`, `_def`, `_of_lt_left`, `_of_mem_Icc`,
  `_of_gt_right`, `_left`, `_right`, `_of_le_left`, `_of_ge_right`, `_eq_glueTwoPiece`,
  `continuous_glueThreePiece`, `contDiff_one_glueThreePiece_of_contDiffOn`,
  `deriv_glueThreePiece_of_contDiffOn`, `contDiff_one_glueThreePiece`, `deriv_glueThreePiece`,
  `deriv_deriv_glueThreePiece_of_lt_left`, `deriv_deriv_glueThreePiece_of_mem_Ioo`,
  `deriv_deriv_glueThreePiece_of_gt_right`, `contDiffOn_two_glueThreePiece_left`,
  `contDiffOn_two_glueThreePiece_mid`, `contDiffOn_two_glueThreePiece_right`,
  `lipschitzWith_deriv_glueThreePiece`, `isDistributionalDampedSecondOrderSol_glueThreePiece`,
  `isDistributionalDampedSecondOrderSol_glueThreePiece_affine`.
* **Five-piece gluing**: `ODE.glueFivePiece`, `_def`, `_of_lt_left₁`, `_of_mem_Icc₁`,
  `_of_mem_Ioo_mid`, `_of_mem_Icc₂`, `_of_gt_right₂`, `_of_le_left₂`, `_of_ge_right₁`,
  `contDiff_one_glueFivePiece`, `deriv_glueFivePiece`, `lipschitzWith_deriv_glueFivePiece`,
  `isDistributionalDampedSecondOrderSol_glueFivePiece`.
* **Periodic extension on `[0, P)`**: `ODE.periodicExtendIco`, `_def`,
  `sub_floor_div_mul_mem_Ico`, `periodicExtendIco_add_int_mul`, `periodic_periodicExtendIco`,
  `periodicExtendIco_eq_of_mem_Ico`, `periodicExtendIco_eq_of_mem_Icc`,
  `periodicExtendIco_eq_self_of_periodic`, `periodicExtendIco_const`,
  `continuous_periodicExtendIco`, `contDiff_one_periodicExtendIco`, `deriv_periodicExtendIco`,
  `deriv_periodicExtendIco_of_contDiff`, `lipschitzWith_periodicExtendIco`,
  `lipschitzWith_deriv_periodicExtendIco`, `locallyIntegrable_periodicExtendIco`,
  `locallyIntegrable_iff_integrableOn_Icc_of_periodic`,
  `isDistributionalDampedSecondOrderSol_periodicExtendIco`.
* **Witnesses**: `ODE.isDistributionalDampedSecondOrderSol_quadraticBridge_witness`,
  `ODE.isDistributionalDampedSecondOrderSol_periodicLobe_witness`,
  `ODE.not_contDiff_one_and_atomic_corner_witness`.

## References

* Longmei Shu, Feng Fu, *Eco-Evolutionary Dynamics of Bimatrix Games*, arXiv:2208.13306 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ### 1. Piecewise FTC, Lipschitz Bounds, and Master Distributional Criterion -/

section PiecewiseCalculus

private lemma ii_of_loc {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma hasDerivAt_of_lr {f : ℝ → ℝ} {d x : ℝ}
    (hL : HasDerivWithinAt f d (Iic x) x) (hR : HasDerivWithinAt f d (Ici x) x) :
    HasDerivAt f d x := by simpa [Iic_union_Ici] using hL.union hR

private lemma nhdsWithin_Icc_Ici {a b : ℝ} (hab : a < b) : 𝓝[Icc a b] a = 𝓝[Ici a] a := by
  rw [← Ici_inter_Iic, inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds hab))]

private lemma nhdsWithin_Icc_Iic {a b : ℝ} (hab : a < b) : 𝓝[Icc a b] b = 𝓝[Iic b] b := by
  rw [← Ici_inter_Iic, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ici_mem_nhds hab))]

private lemma derivWithin_Icc_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    derivWithin f (Icc a b) a = derivWithin f (Ici a) a := by
  rw [← Ici_inter_Iic]; exact derivWithin_inter (Iic_mem_nhds hab)

private lemma derivWithin_Icc_Iic {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    derivWithin f (Icc a b) b = derivWithin f (Iic b) b := by
  rw [← Ici_inter_Iic, inter_comm]; exact derivWithin_inter (Ici_mem_nhds hab)

private lemma derivWithin_eq_deriv_of_c1 {u : ℝ → ℝ} {S : Set ℝ} {s : ℝ}
    (hu : ContDiff ℝ 1 u) (hS : UniqueDiffWithinAt ℝ S s) : derivWithin u S s = deriv u s :=
  (hu.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt.derivWithin hS

/-- **Piecewise Fundamental Theorem of Calculus**: if `f` is continuous on `[a, b]` (`a ≤ b`),
`q` is interval-integrable on `[a, b]`, and `HasDerivAt f (q x) x` holds off a finite set `B`,
then `∫ x in a..b, q x = f b - f a`. -/
theorem integral_eq_sub_of_piecewise_hasDerivAt {f q : ℝ → ℝ} (B : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hq : IntervalIntegrable q volume a b)
    (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f (q x) x) : ∫ x in a..b, q x = f b - f a := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun x hx ↦ hd x hx (by simp)) hq
  | @insert t B _ ih =>
    by_cases ht : t ∈ Ioo a b
    · have hm : t ∈ uIcc a b := mem_uIcc.mpr (Or.inl ⟨ht.1.le, ht.2.le⟩)
      have hq1 := hq.mono_set (uIcc_subset_uIcc_left hm)
      have hq2 := hq.mono_set (uIcc_subset_uIcc_right hm)
      have h1 := ih ht.1.le (hf.mono (Icc_subset_Icc_right ht.2.le)) hq1
        fun x hx hxB ↦ hd x ⟨hx.1, hx.2.trans ht.2⟩ (by simp [hx.2.ne, hxB])
      have h2 := ih ht.2.le (hf.mono (Icc_subset_Icc_left ht.1.le)) hq2
        fun x hx hxB ↦ hd x ⟨ht.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxB])
      linarith [intervalIntegral.integral_add_adjacent_intervals hq1 hq2]
    · exact ih hab hf hq fun x hx hxB ↦ hd x hx (by simp [show x ≠ t from fun h ↦ ht (h ▸ hx), hxB])

/-- **Piecewise Mean-Value Bound**: if `f` is continuous on `[a, b]` (`a ≤ b`) and off a finite set
`B` admits derivatives bounded in absolute value by `M`, then `|f b - f a| ≤ M * (b - a)`. -/
theorem abs_sub_le_of_piecewise_hasDerivAt_bound {f : ℝ → ℝ} {M : ℝ} (B : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f hlt hf fun x hx ↦
        let ⟨_, hdx, _⟩ := hd x hx (by simp); hdx.differentiableAt.differentiableWithinAt
      obtain ⟨d, hdc, hdM⟩ := hd c hc (by simp)
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [hdc.deriv] at hsl
      rw [show f b - f a = d * (b - a) by rw [hsl]; field_simp [hba.ne'], abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right hdM hba.le
  | @insert t B _ ih =>
    by_cases ht : t ∈ Ioo a b
    · have h1 := ih ht.1.le (hf.mono (Icc_subset_Icc_right ht.2.le))
        fun x hx hxB ↦ hd x ⟨hx.1, hx.2.trans ht.2⟩ (by simp [hx.2.ne, hxB])
      have h2 := ih ht.2.le (hf.mono (Icc_subset_Icc_left ht.1.le))
        fun x hx hxB ↦ hd x ⟨ht.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxB])
      calc |f b - f a| = |(f b - f t) + (f t - f a)| := by ring_nf
        _ ≤ |f b - f t| + |f t - f a| := abs_add_le _ _
        _ ≤ M * (b - t) + M * (t - a) := add_le_add h2 h1
        _ = M * (b - a) := by ring
    · exact ih hab hf fun x hx hxB ↦ hd x hx (by simp [show x ≠ t from fun h ↦ ht (h ▸ hx), hxB])

/-- **Piecewise `LipschitzOnWith` on `[a, b]`** off a finite exceptional set `B`. -/
theorem lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0}
    (B : Finset ℝ) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ B → ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ (M : ℝ)) :
    LipschitzOnWith M f (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact abs_sub_le_of_piecewise_hasDerivAt_bound B hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
    fun z hz hzB ↦ hd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩ hzB

/-- **Global `M`-Lipschitz-Derivative Gluing (Locally Finite Exceptional Set)**: if `f : ℝ → ℝ` is
continuous and off a locally finite set `S` (`(S ∩ Ioo a b).Finite` for all `a, b`) admits
derivatives bounded in absolute value by `M : ℝ≥0`, then `LipschitzWith M f`. -/
theorem lipschitzWith_of_locallyFinite_hasDerivAt_bound {f : ℝ → ℝ} {M : ℝ≥0} {S : Set ℝ}
    (hS : ∀ a b : ℝ, (S ∩ Ioo a b).Finite) (hf : Continuous f)
    (hd : ∀ x, x ∉ S → ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ (M : ℝ)) : LipschitzWith M f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact abs_sub_le_of_piecewise_hasDerivAt_bound (hS x y).toFinset hxy hf.continuousOn
    fun z hz hzB ↦ hd z fun hzS ↦ hzB ((hS x y).mem_toFinset.mpr ⟨hzS, hz⟩)

/-- **Global `M`-Lipschitz-Derivative Gluing (Finite Exceptional Set)**. -/
theorem lipschitzWith_of_piecewise_hasDerivAt_bound {f : ℝ → ℝ} {M : ℝ≥0} (B : Finset ℝ)
    (hf : Continuous f) (hd : ∀ x, x ∉ B → ∃ d : ℝ, HasDerivAt f d x ∧ |d| ≤ (M : ℝ)) :
    LipschitzWith M f :=
  lipschitzWith_of_locallyFinite_hasDerivAt_bound (S := (B : Set ℝ))
    (fun _ _ ↦ B.finite_toSet.inter_of_left _) hf fun x hx ↦ hd x hx

/-- **Quadratic Taylor Bound**: if `u ∈ C¹(ℝ)` and `deriv u` is `M`-Lipschitz, then
`|u (s + δ) - u s - δ * deriv u s| ≤ (1 / 2) * M * δ ^ 2`. -/
theorem abs_sub_deriv_mul_le_half_mul_sq {u : ℝ → ℝ} {M : ℝ≥0} (hu : ContDiff ℝ 1 u)
    (hlip : LipschitzWith M (deriv u)) (s δ : ℝ) :
    |u (s + δ) - u s - δ * deriv u s| ≤ (1 / 2) * (M : ℝ) * δ ^ 2 := by
  have hdu_c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  rw [show u (s + δ) - u s - δ * deriv u s = ∫ t in s..(s + δ), (deriv u t - deriv u s) by
    rw [intervalIntegral.integral_sub (hdu_c.intervalIntegrable s (s + δ)) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt)
        (hdu_c.intervalIntegrable s (s + δ)),
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul], ← Real.norm_eq_abs]
  rcases le_or_gt 0 δ with hδ | hδ
  · refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht ↦ by
        have h1 : ‖deriv u t - deriv u s‖ ≤ (M : ℝ) * |t - s| := by
          simpa [Real.norm_eq_abs, Real.dist_eq] using hlip.dist_le_mul t s
        rwa [abs_of_pos (sub_pos.mpr ht.1)] at h1)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable s (s + δ))
      ).trans_eq ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ (x - s) ^ 2 / 2)
      (f' := fun x ↦ x - s)
      (fun x _ ↦ by convert (((hasDerivAt_id' x).sub_const s).pow 2).div_const 2 using 1; ring)
      ((continuous_id.sub continuous_const).intervalIntegrable s (s + δ))
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [intervalIntegral.integral_const_mul, hftc]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht ↦ by
        have h1 : ‖deriv u t - deriv u s‖ ≤ (M : ℝ) * |t - s| := by
          simpa [Real.norm_eq_abs, Real.dist_eq] using hlip.dist_le_mul t s
        rwa [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at h1)
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (s + δ) s)
      ).trans_eq ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ -((s - x) ^ 2 / 2))
      (f' := fun x ↦ s - x)
      (fun x _ ↦ ((((hasDerivAt_const x s).sub (hasDerivAt_id' x)).pow 2).div_const 2).neg
        |>.congr_deriv (by simp; ring))
      ((continuous_const.sub continuous_id).intervalIntegrable (s + δ) s)
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [intervalIntegral.integral_const_mul, hftc]; ring

/-- **Master Piecewise Distributional ODE Criterion**: if `u ∈ C¹(ℝ)`, `g, h ∈ L¹_loc(ℝ)` with
`h ≥ 0`, `S ⊆ ℝ` is locally finite (`(S ∩ Ioo a b).Finite` for all `a, b`), and
`HasDerivAt (deriv u) (h s - g s - c * deriv u s) s` holds for all `s ∉ S`, then `u` solves
`-u'' - c u' = g - h ds` distributionally on `ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_of_piecewise_hasDerivAt {c : ℝ}
    {g h u : ℝ → ℝ} {S : Set ℝ} (hS : ∀ a b : ℝ, (S ∩ Ioo a b).Finite)
    (hg : LocallyIntegrable g volume) (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s)
    (hu : ContDiff ℝ 1 u)
    (hode : ∀ s ∉ S, HasDerivAt (deriv u) (h s - g s - c * deriv u s) s) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u := by
  have hdu_c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  let q : ℝ → ℝ := fun s ↦ h s - g s - c * deriv u s
  have hq_loc : LocallyIntegrable q volume :=
    (hh.sub hg).sub (continuous_const.mul hdu_c).locallyIntegrable
  refine isDistributionalDampedSecondOrderSol_of_deriv_integral hg hh hnn hu fun a b ↦ ?_
  have hle : ∀ x y : ℝ, x ≤ y → deriv u y - deriv u x = ∫ s in x..y, q s := fun x y hxy ↦
    (integral_eq_sub_of_piecewise_hasDerivAt (hS x y).toFinset hxy hdu_c.continuousOn
      (ii_of_loc hq_loc x y) fun z hz hzB ↦
        hode z fun hzS ↦ hzB ((hS x y).mem_toFinset.mpr ⟨hzS, hz⟩)).symm
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · rw [intervalIntegral.integral_symm]; linarith [hle b a hba]

end PiecewiseCalculus

/-! ### 2. Two-Piece `C¹` Gluing -/

section TwoPieceGluing

/-- Two-piece gluing of `uL` on `(-∞, a)` and `uR` on `[a, ∞)`. -/
def glueTwoPiece (a : ℝ) (uL uR : ℝ → ℝ) (s : ℝ) : ℝ := if s < a then uL s else uR s

/-- Definitional unfolding of `ODE.glueTwoPiece`. -/
theorem glueTwoPiece_def (a : ℝ) (uL uR : ℝ → ℝ) (s : ℝ) :
    glueTwoPiece a uL uR s = if s < a then uL s else uR s := rfl

theorem glueTwoPiece_of_lt {a s : ℝ} (hs : s < a) (uL uR : ℝ → ℝ) :
    glueTwoPiece a uL uR s = uL s := by simp [glueTwoPiece_def, hs]

theorem glueTwoPiece_of_ge {a s : ℝ} (hs : a ≤ s) (uL uR : ℝ → ℝ) :
    glueTwoPiece a uL uR s = uR s := by simp [glueTwoPiece_def, not_lt.mpr hs]

theorem glueTwoPiece_of_le {a s : ℝ} {uL uR : ℝ → ℝ} (ha : uL a = uR a) (hs : s ≤ a) :
    glueTwoPiece a uL uR s = uL s :=
  (eq_or_lt_of_le hs).elim (fun h ↦ by subst h; simp [glueTwoPiece_def, ha])
    (fun h ↦ glueTwoPiece_of_lt h uL uR)

@[simp, grind =]
theorem glueTwoPiece_at (a : ℝ) (uL uR : ℝ → ℝ) : glueTwoPiece a uL uR a = uR a := by
  simp [glueTwoPiece_def]

/-- Continuity of `glueTwoPiece a uL uR` when the pieces are continuous on `(-∞, a]` and `[a, ∞)`
and agree at `a`. -/
theorem continuous_glueTwoPiece {a : ℝ} {uL uR : ℝ → ℝ} (hL : ContinuousOn uL (Iic a))
    (hR : ContinuousOn uR (Ici a)) (ha : uL a = uR a) : Continuous (glueTwoPiece a uL uR) :=
  continuous_iff_continuousAt.mpr fun s ↦ by
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · exact (hL.continuousAt (Iic_mem_nhds hlt)).congr
        (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ (glueTwoPiece_of_lt hx uL uR).symm)
    · exact continuousAt_iff_continuous_left_right.mpr
        ⟨(hL s le_rfl).congr (fun _ hx ↦ glueTwoPiece_of_le ha hx) (by simp [ha]),
          (hR s le_rfl).congr (fun _ hx ↦ glueTwoPiece_of_ge hx uL uR) (by simp)⟩
    · exact (hR.continuousAt (Ici_mem_nhds hgt)).congr
        (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦ (glueTwoPiece_of_ge hx.le uL uR).symm)

private lemma hasDerivAt_glueTwoPiece_of_contDiffOn {a : ℝ} {uL uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 uL (Iic a)) (hR : ContDiffOn ℝ 1 uR (Ici a)) (ha : uL a = uR a)
    (hda : derivWithin uL (Iic a) a = derivWithin uR (Ici a) a) (s : ℝ) :
    HasDerivAt (glueTwoPiece a uL uR)
      (glueTwoPiece a (derivWithin uL (Iic a)) (derivWithin uR (Ici a)) s) s := by
  have hdL := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic a)).mp hL
  have hdR := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)).mp hR
  rcases lt_trichotomy s a with hlt | rfl | hgt
  · rw [glueTwoPiece_of_lt hlt]
    exact ((hdL.1 s hlt.le).hasDerivWithinAt.hasDerivAt (Iic_mem_nhds hlt)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ glueTwoPiece_of_lt hx uL uR)
  · rw [glueTwoPiece_at]
    exact hasDerivAt_of_lr
      ((hda ▸ (hdL.1 s le_rfl).hasDerivWithinAt).congr (fun _ hx ↦ glueTwoPiece_of_le ha hx)
        (by simp [ha]))
      ((hdR.1 s le_rfl).hasDerivWithinAt.congr (fun _ hx ↦ glueTwoPiece_of_ge hx uL uR) (by simp))
  · rw [glueTwoPiece_of_ge hgt.le]
    exact ((hdR.1 s hgt.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hgt)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦ glueTwoPiece_of_ge hx.le uL uR)

/-- **`C¹` Regularity of Two-Piece Gluing (`ContDiffOn` form)**. -/
theorem contDiff_one_glueTwoPiece_of_contDiffOn {a : ℝ} {uL uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 uL (Iic a)) (hR : ContDiffOn ℝ 1 uR (Ici a)) (ha : uL a = uR a)
    (hda : derivWithin uL (Iic a) a = derivWithin uR (Ici a) a) :
    ContDiff ℝ 1 (glueTwoPiece a uL uR) := by
  have hhd := hasDerivAt_glueTwoPiece_of_contDiffOn hL hR ha hda
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hhd s).differentiableAt, ?_⟩
  rw [show deriv (glueTwoPiece a uL uR) =
      glueTwoPiece a (derivWithin uL (Iic a)) (derivWithin uR (Ici a)) from
    funext fun s ↦ (hhd s).deriv]
  exact continuous_glueTwoPiece
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic a)).mp hL).2
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)).mp hR).2 hda

/-- Derivative identity for `glueTwoPiece` under `ContDiffOn` hypotheses. -/
theorem deriv_glueTwoPiece_of_contDiffOn {a : ℝ} {uL uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 uL (Iic a)) (hR : ContDiffOn ℝ 1 uR (Ici a)) (ha : uL a = uR a)
    (hda : derivWithin uL (Iic a) a = derivWithin uR (Ici a) a) :
    deriv (glueTwoPiece a uL uR) =
      glueTwoPiece a (derivWithin uL (Iic a)) (derivWithin uR (Ici a)) :=
  funext fun s ↦ (hasDerivAt_glueTwoPiece_of_contDiffOn hL hR ha hda s).deriv

/-- **`C¹` Regularity of Two-Piece Gluing (Global `C¹` Pieces)**. -/
theorem contDiff_one_glueTwoPiece {a : ℝ} {uL uR : ℝ → ℝ} (hL : ContDiff ℝ 1 uL)
    (hR : ContDiff ℝ 1 uR) (ha : uL a = uR a) (hda : deriv uL a = deriv uR a) :
    ContDiff ℝ 1 (glueTwoPiece a uL uR) :=
  contDiff_one_glueTwoPiece_of_contDiffOn hL.contDiffOn hR.contDiffOn ha <| by
    rw [derivWithin_eq_deriv_of_c1 hL (uniqueDiffWithinAt_Iic a),
      derivWithin_eq_deriv_of_c1 hR (uniqueDiffWithinAt_Ici a), hda]

/-- Exact derivative identity for `glueTwoPiece` with global `C¹` pieces. -/
theorem deriv_glueTwoPiece {a : ℝ} {uL uR : ℝ → ℝ} (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR)
    (ha : uL a = uR a) (hda : deriv uL a = deriv uR a) :
    deriv (glueTwoPiece a uL uR) = glueTwoPiece a (deriv uL) (deriv uR) := by
  rw [deriv_glueTwoPiece_of_contDiffOn hL.contDiffOn hR.contDiffOn ha (by
    rw [derivWithin_eq_deriv_of_c1 hL (uniqueDiffWithinAt_Iic a),
      derivWithin_eq_deriv_of_c1 hR (uniqueDiffWithinAt_Ici a), hda])]
  ext s; by_cases hs : s < a
  · rw [glueTwoPiece_of_lt hs, glueTwoPiece_of_lt hs,
      derivWithin_eq_deriv_of_c1 hL (uniqueDiffOn_Iic a s hs.le)]
  · push Not at hs; rw [glueTwoPiece_of_ge hs, glueTwoPiece_of_ge hs,
      derivWithin_eq_deriv_of_c1 hR (uniqueDiffOn_Ici a s hs)]

/-- **Two-Piece Distributional ODE Gluing**. -/
theorem isDistributionalDampedSecondOrderSol_glueTwoPiece {c a : ℝ} {g h uL uR : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (hh : LocallyIntegrable h volume) (hnn : ∀ s, 0 ≤ h s)
    (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR) (ha : uL a = uR a) (hda : deriv uL a = deriv uR a)
    (hodeL : ∀ s < a, HasDerivAt (deriv uL) (h s - g s - c * deriv uL s) s)
    (hodeR : ∀ s, a < s → HasDerivAt (deriv uR) (h s - g s - c * deriv uR s) s) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) (glueTwoPiece a uL uR) := by
  refine isDistributionalDampedSecondOrderSol_of_piecewise_hasDerivAt (S := {a})
    (fun _ _ ↦ (Set.finite_singleton a).inter_of_left _) hg hh hnn
    (contDiff_one_glueTwoPiece hL hR ha hda) fun s hs ↦ ?_
  rw [deriv_glueTwoPiece hL hR ha hda]
  rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp hs) with hlt | hgt
  · rw [glueTwoPiece_of_lt hlt]
    exact (hodeL s hlt).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ glueTwoPiece_of_lt hx _ _)
  · rw [glueTwoPiece_of_ge hgt.le]
    exact (hodeR s hgt).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦ glueTwoPiece_of_ge hx.le _ _)

end TwoPieceGluing

/-! ### 3. Three-Piece `C¹` / `C²` Gluing -/

section ThreePieceGluing

/-- Three-piece gluing of `uL` on `(-∞, a)`, `uM` on `[a, b]`, and `uR` on `(b, ∞)`. -/
def glueThreePiece (a b : ℝ) (uL uM uR : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < a then uL s else if s ≤ b then uM s else uR s

/-- Definitional unfolding of `ODE.glueThreePiece`. -/
theorem glueThreePiece_def (a b : ℝ) (uL uM uR : ℝ → ℝ) (s : ℝ) :
    glueThreePiece a b uL uM uR s = if s < a then uL s else if s ≤ b then uM s else uR s := rfl

theorem glueThreePiece_of_lt_left {a b s : ℝ} (hs : s < a) (uL uM uR : ℝ → ℝ) :
    glueThreePiece a b uL uM uR s = uL s := by simp [glueThreePiece_def, hs]

theorem glueThreePiece_of_mem_Icc {a b s : ℝ} (hs : s ∈ Icc a b) (uL uM uR : ℝ → ℝ) :
    glueThreePiece a b uL uM uR s = uM s := by simp [glueThreePiece_def, not_lt.mpr hs.1, hs.2]

theorem glueThreePiece_of_gt_right {a b s : ℝ} (hab : a ≤ b) (hs : b < s) (uL uM uR : ℝ → ℝ) :
    glueThreePiece a b uL uM uR s = uR s := by
  simp [glueThreePiece_def, not_lt.mpr (hab.trans hs.le), not_le.mpr hs]

theorem glueThreePiece_left {a b : ℝ} (hab : a ≤ b) (uL uM uR : ℝ → ℝ) :
    glueThreePiece a b uL uM uR a = uM a := glueThreePiece_of_mem_Icc ⟨le_rfl, hab⟩ uL uM uR

theorem glueThreePiece_right {a b : ℝ} (hab : a ≤ b) (uL uM uR : ℝ → ℝ) :
    glueThreePiece a b uL uM uR b = uM b := glueThreePiece_of_mem_Icc ⟨hab, le_rfl⟩ uL uM uR

theorem glueThreePiece_of_le_left {a b s : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
    (ha : uL a = uM a) (hs : s ≤ a) : glueThreePiece a b uL uM uR s = uL s :=
  (eq_or_lt_of_le hs).elim (fun h ↦ by subst h; rw [glueThreePiece_left hab, ha])
    (fun h ↦ glueThreePiece_of_lt_left h uL uM uR)

theorem glueThreePiece_of_ge_right {a b s : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
    (hb : uM b = uR b) (hs : b ≤ s) : glueThreePiece a b uL uM uR s = uR s :=
  (eq_or_lt_of_le hs).elim (fun h ↦ by subst h; rw [glueThreePiece_right hab, hb])
    (fun h ↦ glueThreePiece_of_gt_right hab h uL uM uR)

/-- When `a ≤ b` and `uM b = uR b`, `glueThreePiece` decomposes as nested `glueTwoPiece`. -/
theorem glueThreePiece_eq_glueTwoPiece {a b : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
    (hb : uM b = uR b) :
    glueThreePiece a b uL uM uR = glueTwoPiece a uL (glueTwoPiece b uM uR) := by
  ext s; by_cases hsa : s < a
  · rw [glueThreePiece_of_lt_left hsa, glueTwoPiece_of_lt hsa]
  · push Not at hsa; rw [glueTwoPiece_of_ge hsa]
    by_cases hsb : s < b
    · rw [glueThreePiece_of_mem_Icc ⟨hsa, hsb.le⟩, glueTwoPiece_of_lt hsb]
    · push Not at hsb; rw [glueThreePiece_of_ge_right hab hb hsb, glueTwoPiece_of_ge hsb]

/-- Continuity of `glueThreePiece a b uL uM uR` under endpoint matching (`a ≤ b`). -/
theorem continuous_glueThreePiece {a b : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
    (hL : ContinuousOn uL (Iic a)) (hM : ContinuousOn uM (Icc a b))
    (hR : ContinuousOn uR (Ici b)) (ha : uL a = uM a) (hb : uM b = uR b) :
    Continuous (glueThreePiece a b uL uM uR) := continuous_iff_continuousAt.mpr fun s ↦ by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [glueThreePiece_eq_glueTwoPiece le_rfl hb]
    have hMR : ContinuousOn (glueTwoPiece a uM uR) (Ici a) :=
      hR.congr fun _ hx ↦ glueTwoPiece_of_ge hx uM uR
    exact (continuous_glueTwoPiece hL hMR (by simpa [hb] using ha)).continuousAt
  · rcases lt_trichotomy s a with hlt | rfl | hgt
    · exact (hL.continuousAt (Iic_mem_nhds hlt)).congr
        (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ (glueThreePiece_of_lt_left hx _ _ _).symm)
    · refine continuousAt_iff_continuous_left_right.mpr
        ⟨(hL s le_rfl).congr (fun _ hx ↦ glueThreePiece_of_le_left hab ha hx)
            (by rw [glueThreePiece_left hab, ha]),
          (show ContinuousWithinAt uM (Ici s) s by
            simpa only [ContinuousWithinAt, nhdsWithin_Icc_Ici hab_lt] using hM s ⟨le_rfl, hab⟩
          ).congr_of_eventuallyEq ?_ (glueThreePiece_left hab _ _ _)⟩
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab_lt), self_mem_nhdsWithin] with _ h1 h2
      exact glueThreePiece_of_mem_Icc ⟨h2, h1.le⟩ _ _ _
    · rcases lt_trichotomy s b with hltb | rfl | hgtb
      · exact (hM.continuousAt (Icc_mem_nhds hgt hltb)).congr
          (Eventually.mono (Ioo_mem_nhds hgt hltb) fun _ hx ↦
            (glueThreePiece_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ _ _ _).symm)
      · refine continuousAt_iff_continuous_left_right.mpr ⟨(show ContinuousWithinAt uM (Iic s) s by
            simpa only [ContinuousWithinAt, nhdsWithin_Icc_Iic hab_lt] using hM s ⟨hab, le_rfl⟩
          ).congr_of_eventuallyEq ?_ (glueThreePiece_right hab _ _ _),
          (hR s le_rfl).congr (fun _ hx ↦ glueThreePiece_of_ge_right hab hb hx)
            (by rw [glueThreePiece_right hab, hb])⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab_lt), self_mem_nhdsWithin] with _ h1 h2
        exact glueThreePiece_of_mem_Icc ⟨h1.le, h2⟩ _ _ _
      · exact (hR.continuousAt (Ici_mem_nhds hgtb)).congr
          (Eventually.mono (Ioi_mem_nhds hgtb) fun _ hx ↦
            (glueThreePiece_of_gt_right hab hx _ _ _).symm)

private lemma hasDerivAt_glueThreePiece_of_contDiffOn {a b : ℝ} (hab : a < b) {uL uM uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 uL (Iic a)) (hM : ContDiffOn ℝ 1 uM (Icc a b))
    (hR : ContDiffOn ℝ 1 uR (Ici b)) (ha : uL a = uM a) (hb : uM b = uR b)
    (hda : derivWithin uL (Iic a) a = derivWithin uM (Icc a b) a)
    (hdb : derivWithin uM (Icc a b) b = derivWithin uR (Ici b) b) (s : ℝ) :
    HasDerivAt (glueThreePiece a b uL uM uR)
      (glueThreePiece a b (derivWithin uL (Iic a)) (derivWithin uM (Icc a b))
        (derivWithin uR (Ici b)) s) s := by
  have hdL := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic a)).mp hL
  have hdM := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hM
  have hdR := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici b)).mp hR
  rcases lt_trichotomy s a with hlt | rfl | hgt
  · rw [glueThreePiece_of_lt_left hlt]
    exact ((hdL.1 s hlt.le).hasDerivWithinAt.hasDerivAt (Iic_mem_nhds hlt)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ glueThreePiece_of_lt_left hx _ _ _)
  · rw [glueThreePiece_left hab.le]
    refine hasDerivAt_of_lr
      ((hda ▸ (hdL.1 s le_rfl).hasDerivWithinAt).congr
        (fun _ hx ↦ glueThreePiece_of_le_left hab.le ha hx)
        (by rw [glueThreePiece_left hab.le, ha]))
      ((show HasDerivWithinAt uM (derivWithin uM (Icc s b) s) (Ici s) s by
        simpa only [HasDerivWithinAt, HasFDerivWithinAt, nhdsWithin_Icc_Ici hab] using
          (hdM.1 s ⟨le_rfl, hab.le⟩).hasDerivWithinAt
      ).congr_of_eventuallyEq ?_ (glueThreePiece_left hab.le _ _ _))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with _ h1 h2
    exact glueThreePiece_of_mem_Icc ⟨h2, h1.le⟩ _ _ _
  · rcases lt_trichotomy s b with hltb | rfl | hgtb
    · rw [glueThreePiece_of_mem_Icc ⟨hgt.le, hltb.le⟩]
      exact ((hdM.1 s ⟨hgt.le, hltb.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hgt hltb)).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hgt hltb)
          fun _ hx ↦ glueThreePiece_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ _ _ _)
    · rw [glueThreePiece_right hab.le]
      refine hasDerivAt_of_lr ((show HasDerivWithinAt uM (derivWithin uM (Icc a s) s) (Iic s) s by
          simpa only [HasDerivWithinAt, HasFDerivWithinAt, nhdsWithin_Icc_Iic hab] using
            (hdM.1 s ⟨hab.le, le_rfl⟩).hasDerivWithinAt
        ).congr_of_eventuallyEq ?_ (glueThreePiece_right hab.le _ _ _))
        ((hdb.symm ▸ (hdR.1 s le_rfl).hasDerivWithinAt).congr
          (fun _ hx ↦ glueThreePiece_of_ge_right hab.le hb hx)
          (by rw [glueThreePiece_right hab.le, hb]))
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with _ h1 h2
      exact glueThreePiece_of_mem_Icc ⟨h1.le, h2⟩ _ _ _
    · rw [glueThreePiece_of_gt_right hab.le hgtb]
      exact ((hdR.1 s hgtb.le).hasDerivWithinAt.hasDerivAt
        (Ici_mem_nhds hgtb)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgtb)
          fun _ hx ↦ glueThreePiece_of_gt_right hab.le hx _ _ _)

/-- **`C¹` Regularity of Three-Piece Gluing (`ContDiffOn` form, `a < b`)**. -/
theorem contDiff_one_glueThreePiece_of_contDiffOn {a b : ℝ} (hab : a < b) {uL uM uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 uL (Iic a)) (hM : ContDiffOn ℝ 1 uM (Icc a b))
    (hR : ContDiffOn ℝ 1 uR (Ici b)) (ha : uL a = uM a) (hb : uM b = uR b)
    (hda : derivWithin uL (Iic a) a = derivWithin uM (Icc a b) a)
    (hdb : derivWithin uM (Icc a b) b = derivWithin uR (Ici b) b) :
    ContDiff ℝ 1 (glueThreePiece a b uL uM uR) := by
  have hhd := hasDerivAt_glueThreePiece_of_contDiffOn hab hL hM hR ha hb hda hdb
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hhd s).differentiableAt, ?_⟩
  rw [show deriv (glueThreePiece a b uL uM uR) = glueThreePiece a b (derivWithin uL (Iic a))
      (derivWithin uM (Icc a b)) (derivWithin uR (Ici b)) from funext fun s ↦ (hhd s).deriv]
  exact continuous_glueThreePiece hab.le
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic a)).mp hL).2
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hM).2
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici b)).mp hR).2 hda hdb

/-- Derivative identity for `glueThreePiece` under `ContDiffOn` hypotheses (`a < b`). -/
theorem deriv_glueThreePiece_of_contDiffOn {a b : ℝ} (hab : a < b) {uL uM uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 uL (Iic a)) (hM : ContDiffOn ℝ 1 uM (Icc a b))
    (hR : ContDiffOn ℝ 1 uR (Ici b)) (ha : uL a = uM a) (hb : uM b = uR b)
    (hda : derivWithin uL (Iic a) a = derivWithin uM (Icc a b) a)
    (hdb : derivWithin uM (Icc a b) b = derivWithin uR (Ici b) b) :
    deriv (glueThreePiece a b uL uM uR) = glueThreePiece a b (derivWithin uL (Iic a))
      (derivWithin uM (Icc a b)) (derivWithin uR (Ici b)) :=
  funext fun s ↦ (hasDerivAt_glueThreePiece_of_contDiffOn hab hL hM hR ha hb hda hdb s).deriv

/-- Pointwise second derivative of `glueThreePiece` on `(-∞, a)`. -/
theorem deriv_deriv_glueThreePiece_of_lt_left {a b s : ℝ} (hs : s < a) (uL uM uR : ℝ → ℝ) :
    deriv (deriv (glueThreePiece a b uL uM uR)) s = deriv (deriv uL) s :=
  ((EventuallyEq.deriv (Eventually.mono (Iio_mem_nhds hs) fun _ hx ↦
    glueThreePiece_of_lt_left hx uL uM uR)).deriv).eq_of_nhds

/-- Pointwise second derivative of `glueThreePiece` on `(a, b)`. -/
theorem deriv_deriv_glueThreePiece_of_mem_Ioo {a b s : ℝ} (hs : s ∈ Ioo a b) (uL uM uR : ℝ → ℝ) :
    deriv (deriv (glueThreePiece a b uL uM uR)) s = deriv (deriv uM) s :=
  ((EventuallyEq.deriv (Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun _ hx ↦
    glueThreePiece_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ uL uM uR)).deriv).eq_of_nhds

/-- Pointwise second derivative of `glueThreePiece` on `(b, ∞)` when `a ≤ b`. -/
theorem deriv_deriv_glueThreePiece_of_gt_right {a b s : ℝ} (hab : a ≤ b) (hs : b < s)
    (uL uM uR : ℝ → ℝ) : deriv (deriv (glueThreePiece a b uL uM uR)) s = deriv (deriv uR) s :=
  ((EventuallyEq.deriv (Eventually.mono (Ioi_mem_nhds hs) fun _ hx ↦
    glueThreePiece_of_gt_right hab hx uL uM uR)).deriv).eq_of_nhds

/-- `C²` regularity of `glueThreePiece` on `(-∞, a]`. -/
theorem contDiffOn_two_glueThreePiece_left {a b : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
    (hL : ContDiffOn ℝ 2 uL (Iic a)) (ha : uL a = uM a) :
    ContDiffOn ℝ 2 (glueThreePiece a b uL uM uR) (Iic a) :=
  hL.congr fun _ hs ↦ glueThreePiece_of_le_left hab ha hs

/-- `C²` regularity of `glueThreePiece` on `[a, b]`. -/
theorem contDiffOn_two_glueThreePiece_mid {a b : ℝ} {uL uM uR : ℝ → ℝ}
    (hM : ContDiffOn ℝ 2 uM (Icc a b)) : ContDiffOn ℝ 2 (glueThreePiece a b uL uM uR) (Icc a b) :=
  hM.congr fun _ hs ↦ glueThreePiece_of_mem_Icc hs uL uM uR

/-- `C²` regularity of `glueThreePiece` on `[b, ∞)`. -/
theorem contDiffOn_two_glueThreePiece_right {a b : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
    (hR : ContDiffOn ℝ 2 uR (Ici b)) (hb : uM b = uR b) :
    ContDiffOn ℝ 2 (glueThreePiece a b uL uM uR) (Ici b) :=
  hR.congr fun _ hs ↦ glueThreePiece_of_ge_right hab hb hs

section GlobalThreePiece

variable {a b : ℝ} (hab : a ≤ b) {uL uM uR : ℝ → ℝ}
  (hL : ContDiff ℝ 1 uL) (hM : ContDiff ℝ 1 uM) (hR : ContDiff ℝ 1 uR)
  (ha : uL a = uM a) (hb : uM b = uR b)
  (hda : deriv uL a = deriv uM a) (hdb : deriv uM b = deriv uR b)

include hab hL hM hR ha hb hda hdb

/-- **`C¹` Regularity of Three-Piece Gluing (Global `C¹` Pieces, `a ≤ b`)**. -/
theorem contDiff_one_glueThreePiece : ContDiff ℝ 1 (glueThreePiece a b uL uM uR) := by
  rw [glueThreePiece_eq_glueTwoPiece hab hb]
  exact contDiff_one_glueTwoPiece hL (contDiff_one_glueTwoPiece hM hR hb hdb)
    (by rw [glueTwoPiece_of_le hb hab]; exact ha)
    (by rw [deriv_glueTwoPiece hM hR hb hdb, glueTwoPiece_of_le hdb hab]; exact hda)

/-- Exact derivative identity for `glueThreePiece` with global `C¹` pieces (`a ≤ b`). -/
theorem deriv_glueThreePiece :
    deriv (glueThreePiece a b uL uM uR) = glueThreePiece a b (deriv uL) (deriv uM) (deriv uR) := by
  rw [glueThreePiece_eq_glueTwoPiece hab hb, glueThreePiece_eq_glueTwoPiece hab hdb]
  have hdMR := deriv_glueTwoPiece hM hR hb hdb
  rw [deriv_glueTwoPiece hL (contDiff_one_glueTwoPiece hM hR hb hdb)
    (by rw [glueTwoPiece_of_le hb hab]; exact ha)
    (by rw [hdMR, glueTwoPiece_of_le hdb hab]; exact hda), hdMR]

/-- **Global `M`-Lipschitz Derivative for `glueThreePiece`**. -/
theorem lipschitzWith_deriv_glueThreePiece {M : ℝ≥0}
    (hdL : ∀ s < a, DifferentiableAt ℝ (deriv uL) s ∧ |deriv (deriv uL) s| ≤ (M : ℝ))
    (hdM : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (deriv uM) s ∧ |deriv (deriv uM) s| ≤ (M : ℝ))
    (hdR : ∀ s, b < s → DifferentiableAt ℝ (deriv uR) s ∧ |deriv (deriv uR) s| ≤ (M : ℝ)) :
    LipschitzWith M (deriv (glueThreePiece a b uL uM uR)) := by
  refine lipschitzWith_of_piecewise_hasDerivAt_bound ({a, b} : Finset ℝ)
    ((contDiff_one_glueThreePiece hab hL hM hR ha hb hda hdb).continuous_deriv le_rfl) fun s hs ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rw [deriv_glueThreePiece hab hL hM hR ha hb hda hdb]
  rcases lt_or_gt_of_ne hs.1 with hlt | hgt
  · exact ⟨_, (hdL s hlt).1.hasDerivAt.congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ glueThreePiece_of_lt_left hx _ _ _),
      (hdL s hlt).2⟩
  · rcases lt_or_gt_of_ne hs.2 with hltb | hgtb
    · exact ⟨_, (hdM s ⟨hgt, hltb⟩).1.hasDerivAt.congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds hgt hltb) fun _ hx ↦
          glueThreePiece_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ _ _ _), (hdM s ⟨hgt, hltb⟩).2⟩
    · exact ⟨_, (hdR s hgtb).1.hasDerivAt.congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgtb) fun _ hx ↦
          glueThreePiece_of_gt_right hab hx _ _ _), (hdR s hgtb).2⟩

/-- **Three-Piece Distributional ODE Gluing**: if `uL, uM, uR` glue in `C¹` at `a ≤ b`,
`g ∈ L¹_loc(ℝ)`, `h` is nonnegative and integrable on `[a, b]`, and `uL, uM, uR` satisfy the ODE
on `(-∞, a)`, `(a, b)`, and `(b, ∞)`, then `glueThreePiece a b uL uM uR` solves
`-u'' - c u' = g - (Icc a b).indicator h ds` distributionally on `ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_glueThreePiece {c : ℝ} {g h : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (hh_int : IntegrableOn h (Icc a b) volume)
    (hh_nn : ∀ s ∈ Icc a b, 0 ≤ h s)
    (hodeL : ∀ s < a, HasDerivAt (deriv uL) (-g s - c * deriv uL s) s)
    (hodeM : ∀ s ∈ Ioo a b, HasDerivAt (deriv uM) (h s - g s - c * deriv uM s) s)
    (hodeR : ∀ s, b < s → HasDerivAt (deriv uR) (-g s - c * deriv uR s) s) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal ((Icc a b).indicator h s)))
      (glueThreePiece a b uL uM uR) := by
  refine isDistributionalDampedSecondOrderSol_of_piecewise_hasDerivAt (S := {a, b})
    (fun _ _ ↦ ((Set.finite_singleton a).union (Set.finite_singleton b)).inter_of_left _) hg
    ((integrable_indicator_iff measurableSet_Icc).mpr hh_int).locallyIntegrable
    (fun s ↦ Set.indicator_nonneg hh_nn s)
    (contDiff_one_glueThreePiece hab hL hM hR ha hb hda hdb) fun s hs ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
  rw [deriv_glueThreePiece hab hL hM hR ha hb hda hdb]
  rcases lt_or_gt_of_ne hs.1 with hlt | hgt
  · have hn : s ∉ Icc a b := fun h ↦ hlt.not_ge h.1
    rw [glueThreePiece_of_lt_left hlt, indicator_of_notMem hn, zero_sub]
    exact (hodeL s hlt).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦ glueThreePiece_of_lt_left hx _ _ _)
  · rcases lt_or_gt_of_ne hs.2 with hltb | hgtb
    · have hm : s ∈ Icc a b := ⟨hgt.le, hltb.le⟩
      rw [glueThreePiece_of_mem_Icc hm, indicator_of_mem hm]
      exact (hodeM s ⟨hgt, hltb⟩).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hgt hltb)
        fun _ hx ↦ glueThreePiece_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ _ _ _)
    · have hn : s ∉ Icc a b := fun h ↦ hgtb.not_ge h.2
      rw [glueThreePiece_of_gt_right hab hgtb, indicator_of_notMem hn, zero_sub]
      exact (hodeR s hgtb).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgtb)
        fun _ hx ↦ glueThreePiece_of_gt_right hab hx _ _ _)

end GlobalThreePiece

/-- **Three-Piece Distributional ODE Gluing with Affine Middle Bridge**: specialization where
`uM s = u₀ + m * s`, generating the density `h s = g s + c * m` on `[a, b]`. -/
theorem isDistributionalDampedSecondOrderSol_glueThreePiece_affine {c a b u₀ m : ℝ} (hab : a ≤ b)
    {g uL uR : ℝ → ℝ} (hg : LocallyIntegrable g volume) (hnn : ∀ s ∈ Icc a b, 0 ≤ g s + c * m)
    (hL : ContDiff ℝ 1 uL) (hR : ContDiff ℝ 1 uR)
    (ha : uL a = u₀ + m * a) (hb : u₀ + m * b = uR b)
    (hda : deriv uL a = m) (hdb : m = deriv uR b)
    (hodeL : ∀ s < a, HasDerivAt (deriv uL) (-g s - c * deriv uL s) s)
    (hodeR : ∀ s, b < s → HasDerivAt (deriv uR) (-g s - c * deriv uR s) s) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal ((Icc a b).indicator (fun r ↦ g r + c * m) s)))
      (glueThreePiece a b uL (fun s ↦ u₀ + m * s) uR) := by
  have hM : ContDiff ℝ 1 (fun s : ℝ ↦ u₀ + m * s) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hdM : deriv (fun s : ℝ ↦ u₀ + m * s) = fun _ ↦ m := funext fun s ↦
    ((((hasDerivAt_id' s).const_mul m).const_add u₀).congr_deriv (by ring)).deriv
  refine isDistributionalDampedSecondOrderSol_glueThreePiece hab hL hM hR ha hb
    (by rw [hdM]; exact hda) (by rw [hdM]; exact hdb) hg
    ((hg.integrableOn_isCompact isCompact_Icc).add (integrableOn_const (by simp))) hnn
    hodeL (fun s _ ↦ ?_) hodeR
  rw [hdM]; convert hasDerivAt_const s m using 1; ring

end ThreePieceGluing

/-! ### 4. Five-Piece `C¹` Gluing (Two Disconnected Support Intervals) -/

section FivePieceGluing

/-- Five-piece gluing across two ordered intervals `[a₁, b₁]` and `[a₂, b₂]`. -/
def glueFivePiece (a₁ b₁ a₂ b₂ : ℝ) (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) (s : ℝ) : ℝ :=
  glueThreePiece a₂ b₂ (glueThreePiece a₁ b₁ u₁ u₂ u₃) u₄ u₅ s

/-- Definitional unfolding of `ODE.glueFivePiece`. -/
theorem glueFivePiece_def (a₁ b₁ a₂ b₂ : ℝ) (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) (s : ℝ) :
    glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s =
      glueThreePiece a₂ b₂ (glueThreePiece a₁ b₁ u₁ u₂ u₃) u₄ u₅ s := rfl

theorem glueFivePiece_of_lt_left₁ {a₁ b₁ a₂ b₂ s : ℝ} (hab₁ : a₁ ≤ b₁) (hba : b₁ < a₂)
    (hs : s < a₁) (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) :
    glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = u₁ s := by
  rw [glueFivePiece_def, glueThreePiece_of_lt_left (hs.trans (hab₁.trans_lt hba)),
    glueThreePiece_of_lt_left hs]

theorem glueFivePiece_of_mem_Icc₁ {a₁ b₁ a₂ b₂ s : ℝ} (hba : b₁ < a₂) (hs : s ∈ Icc a₁ b₁)
    (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) : glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = u₂ s := by
  rw [glueFivePiece_def, glueThreePiece_of_lt_left (hs.2.trans_lt hba),
    glueThreePiece_of_mem_Icc hs]

theorem glueFivePiece_of_mem_Ioo_mid {a₁ b₁ a₂ b₂ s : ℝ} (hab₁ : a₁ ≤ b₁) (hs : s ∈ Ioo b₁ a₂)
    (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) : glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = u₃ s := by
  rw [glueFivePiece_def, glueThreePiece_of_lt_left hs.2, glueThreePiece_of_gt_right hab₁ hs.1]

theorem glueFivePiece_of_mem_Icc₂ {a₁ b₁ a₂ b₂ s : ℝ} (hs : s ∈ Icc a₂ b₂)
    (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) : glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = u₄ s :=
  glueThreePiece_of_mem_Icc hs _ _ _

theorem glueFivePiece_of_gt_right₂ {a₁ b₁ a₂ b₂ s : ℝ} (hab₂ : a₂ ≤ b₂) (hs : b₂ < s)
    (u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ) : glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = u₅ s :=
  glueThreePiece_of_gt_right hab₂ hs _ _ _

theorem glueFivePiece_of_le_left₂ {a₁ b₁ a₂ b₂ s : ℝ} (hab₁ : a₁ ≤ b₁) (hba : b₁ < a₂)
    (hab₂ : a₂ ≤ b₂) {u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ} (ha₂ : u₃ a₂ = u₄ a₂) (hs : s ≤ a₂) :
    glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = glueThreePiece a₁ b₁ u₁ u₂ u₃ s :=
  glueThreePiece_of_le_left hab₂ (by rw [glueThreePiece_of_gt_right hab₁ hba]; exact ha₂) hs

theorem glueFivePiece_of_ge_right₁ {a₁ b₁ a₂ b₂ s : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    {u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ} (hb₁ : u₂ b₁ = u₃ b₁) (hs : b₁ ≤ s) :
    glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅ s = glueThreePiece a₂ b₂ u₃ u₄ u₅ s := by
  rw [glueFivePiece_def]; by_cases hlt : s < a₂
  · rw [glueThreePiece_of_lt_left hlt, glueThreePiece_of_lt_left hlt,
      glueThreePiece_of_ge_right hab₁ hb₁ hs]
  · push Not at hlt; by_cases hle : s ≤ b₂
    · rw [glueThreePiece_of_mem_Icc ⟨hlt, hle⟩, glueThreePiece_of_mem_Icc ⟨hlt, hle⟩]
    · push Not at hle; rw [glueThreePiece_of_gt_right hab₂ hle, glueThreePiece_of_gt_right hab₂ hle]

section SmoothFivePiece

variable {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hba : b₁ < a₂) (hab₂ : a₂ ≤ b₂)
  {u₁ u₂ u₃ u₄ u₅ : ℝ → ℝ}
  (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hu₃ : ContDiff ℝ 1 u₃)
  (hu₄ : ContDiff ℝ 1 u₄) (hu₅ : ContDiff ℝ 1 u₅)
  (ha₁ : u₁ a₁ = u₂ a₁) (hb₁ : u₂ b₁ = u₃ b₁) (ha₂ : u₃ a₂ = u₄ a₂) (hb₂ : u₄ b₂ = u₅ b₂)
  (hda₁ : deriv u₁ a₁ = deriv u₂ a₁) (hdb₁ : deriv u₂ b₁ = deriv u₃ b₁)
  (hda₂ : deriv u₃ a₂ = deriv u₄ a₂) (hdb₂ : deriv u₄ b₂ = deriv u₅ b₂)

include hab₁ hba hab₂ hu₁ hu₂ hu₃ hu₄ hu₅ ha₁ hb₁ ha₂ hb₂ hda₁ hdb₁ hda₂ hdb₂

/-- **`C¹` Regularity of Five-Piece Gluing** (`a₁ ≤ b₁ < a₂ ≤ b₂`). -/
theorem contDiff_one_glueFivePiece : ContDiff ℝ 1 (glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅) :=
  contDiff_one_glueThreePiece hab₂
    (contDiff_one_glueThreePiece hab₁ hu₁ hu₂ hu₃ ha₁ hb₁ hda₁ hdb₁) hu₄ hu₅
    (by rw [glueThreePiece_of_gt_right hab₁ hba]; exact ha₂) hb₂
    (by rw [deriv_glueThreePiece hab₁ hu₁ hu₂ hu₃ ha₁ hb₁ hda₁ hdb₁,
      glueThreePiece_of_gt_right hab₁ hba]; exact hda₂) hdb₂

/-- Exact derivative identity for `glueFivePiece`. -/
theorem deriv_glueFivePiece :
    deriv (glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅) =
      glueFivePiece a₁ b₁ a₂ b₂ (deriv u₁) (deriv u₂) (deriv u₃) (deriv u₄) (deriv u₅) := by
  have hdG₁ := deriv_glueThreePiece hab₁ hu₁ hu₂ hu₃ ha₁ hb₁ hda₁ hdb₁
  change deriv (glueThreePiece a₂ b₂ (glueThreePiece a₁ b₁ u₁ u₂ u₃) u₄ u₅) = _
  rw [deriv_glueThreePiece hab₂
    (contDiff_one_glueThreePiece hab₁ hu₁ hu₂ hu₃ ha₁ hb₁ hda₁ hdb₁) hu₄ hu₅
    (by rw [glueThreePiece_of_gt_right hab₁ hba]; exact ha₂) hb₂
    (by rw [hdG₁, glueThreePiece_of_gt_right hab₁ hba]; exact hda₂) hdb₂, hdG₁]; rfl

/-- **Global `M`-Lipschitz Derivative for `glueFivePiece`**. -/
theorem lipschitzWith_deriv_glueFivePiece {M : ℝ≥0}
    (hd₁ : ∀ s < a₁, DifferentiableAt ℝ (deriv u₁) s ∧ |deriv (deriv u₁) s| ≤ (M : ℝ))
    (hd₂ : ∀ s ∈ Ioo a₁ b₁, DifferentiableAt ℝ (deriv u₂) s ∧ |deriv (deriv u₂) s| ≤ (M : ℝ))
    (hd₃ : ∀ s ∈ Ioo b₁ a₂, DifferentiableAt ℝ (deriv u₃) s ∧ |deriv (deriv u₃) s| ≤ (M : ℝ))
    (hd₄ : ∀ s ∈ Ioo a₂ b₂, DifferentiableAt ℝ (deriv u₄) s ∧ |deriv (deriv u₄) s| ≤ (M : ℝ))
    (hd₅ : ∀ s, b₂ < s → DifferentiableAt ℝ (deriv u₅) s ∧ |deriv (deriv u₅) s| ≤ (M : ℝ)) :
    LipschitzWith M (deriv (glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅)) := by
  refine lipschitzWith_of_piecewise_hasDerivAt_bound ({a₁, b₁, a₂, b₂} : Finset ℝ)
    ((contDiff_one_glueFivePiece hab₁ hba hab₂ hu₁ hu₂ hu₃ hu₄ hu₅ ha₁ hb₁ ha₂ hb₂
      hda₁ hdb₁ hda₂ hdb₂).continuous_deriv le_rfl) fun s hs ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rw [deriv_glueFivePiece hab₁ hba hab₂ hu₁ hu₂ hu₃ hu₄ hu₅ ha₁ hb₁ ha₂ hb₂ hda₁ hdb₁ hda₂ hdb₂]
  rcases lt_or_gt_of_ne hs.1 with h1 | h1
  · exact ⟨_, (hd₁ s h1).1.hasDerivAt.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds h1)
      fun _ hx ↦ glueFivePiece_of_lt_left₁ hab₁ hba hx _ _ _ _ _), (hd₁ s h1).2⟩
  · rcases lt_or_gt_of_ne hs.2.1 with h2 | h2
    · exact ⟨_, (hd₂ s ⟨h1, h2⟩).1.hasDerivAt.congr_of_eventuallyEq (Eventually.mono
        (Ioo_mem_nhds h1 h2) fun _ hx ↦ glueFivePiece_of_mem_Icc₁ hba ⟨hx.1.le, hx.2.le⟩ _ _ _ _ _),
        (hd₂ s ⟨h1, h2⟩).2⟩
    · rcases lt_or_gt_of_ne hs.2.2.1 with h3 | h3
      · exact ⟨_, (hd₃ s ⟨h2, h3⟩).1.hasDerivAt.congr_of_eventuallyEq (Eventually.mono
          (Ioo_mem_nhds h2 h3) fun _ hx ↦ glueFivePiece_of_mem_Ioo_mid hab₁ hx _ _ _ _ _),
          (hd₃ s ⟨h2, h3⟩).2⟩
      · rcases lt_or_gt_of_ne hs.2.2.2 with h4 | h4
        · exact ⟨_, (hd₄ s ⟨h3, h4⟩).1.hasDerivAt.congr_of_eventuallyEq (Eventually.mono
            (Ioo_mem_nhds h3 h4) fun _ hx ↦ glueFivePiece_of_mem_Icc₂ ⟨hx.1.le, hx.2.le⟩ _ _ _ _ _),
            (hd₄ s ⟨h3, h4⟩).2⟩
        · exact ⟨_, (hd₅ s h4).1.hasDerivAt.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds h4)
            fun _ hx ↦ glueFivePiece_of_gt_right₂ hab₂ hx _ _ _ _ _), (hd₅ s h4).2⟩

/-- **Five-Piece Distributional ODE Gluing (Disconnected Two-Interval Support)**: for disjoint
`[a₁, b₁]` and `[a₂, b₂]` (`a₁ ≤ b₁ < a₂ ≤ b₂`), gluing `u₁, …, u₅ ∈ C¹(ℝ)` yields a distributional
solution with forcing density `(Icc a₁ b₁).indicator h₁ + (Icc a₂ b₂).indicator h₂`. -/
theorem isDistributionalDampedSecondOrderSol_glueFivePiece {c : ℝ} {g h₁ h₂ : ℝ → ℝ}
    (hg : LocallyIntegrable g volume)
    (hh₁_int : IntegrableOn h₁ (Icc a₁ b₁) volume) (hh₁_nn : ∀ s ∈ Icc a₁ b₁, 0 ≤ h₁ s)
    (hh₂_int : IntegrableOn h₂ (Icc a₂ b₂) volume) (hh₂_nn : ∀ s ∈ Icc a₂ b₂, 0 ≤ h₂ s)
    (hode₁ : ∀ s < a₁, HasDerivAt (deriv u₁) (-g s - c * deriv u₁ s) s)
    (hode₂ : ∀ s ∈ Ioo a₁ b₁, HasDerivAt (deriv u₂) (h₁ s - g s - c * deriv u₂ s) s)
    (hode₃ : ∀ s ∈ Ioo b₁ a₂, HasDerivAt (deriv u₃) (-g s - c * deriv u₃ s) s)
    (hode₄ : ∀ s ∈ Ioo a₂ b₂, HasDerivAt (deriv u₄) (h₂ s - g s - c * deriv u₄ s) s)
    (hode₅ : ∀ s, b₂ < s → HasDerivAt (deriv u₅) (-g s - c * deriv u₅ s) s) :
    IsDistributionalDampedSecondOrderSol c g
      (volume.withDensity (fun s ↦ ENNReal.ofReal
        ((Icc a₁ b₁).indicator h₁ s + (Icc a₂ b₂).indicator h₂ s)))
      (glueFivePiece a₁ b₁ a₂ b₂ u₁ u₂ u₃ u₄ u₅) := by
  refine isDistributionalDampedSecondOrderSol_of_piecewise_hasDerivAt
    (S := ({a₁, b₁, a₂, b₂} : Finset ℝ)) (fun _ _ ↦ (Finset.finite_toSet _).inter_of_left _) hg
    (((integrable_indicator_iff measurableSet_Icc).mpr hh₁_int).add
      ((integrable_indicator_iff measurableSet_Icc).mpr hh₂_int)).locallyIntegrable
    (fun s ↦ add_nonneg (indicator_nonneg hh₁_nn s) (indicator_nonneg hh₂_nn s))
    (contDiff_one_glueFivePiece hab₁ hba hab₂ hu₁ hu₂ hu₃ hu₄ hu₅ ha₁ hb₁ ha₂ hb₂
      hda₁ hdb₁ hda₂ hdb₂) fun s hs ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    not_or] at hs
  rw [deriv_glueFivePiece hab₁ hba hab₂ hu₁ hu₂ hu₃ hu₄ hu₅ ha₁ hb₁ ha₂ hb₂ hda₁ hdb₁ hda₂ hdb₂]
  rcases lt_or_gt_of_ne hs.1 with h1 | h1
  · have hn1 : s ∉ Icc a₁ b₁ := fun h ↦ h1.not_ge h.1
    have hn2 : s ∉ Icc a₂ b₂ := fun h ↦ (h1.trans (hab₁.trans_lt hba)).not_ge h.1
    rw [glueFivePiece_of_lt_left₁ hab₁ hba h1, indicator_of_notMem hn1, indicator_of_notMem hn2,
      add_zero, zero_sub]
    exact (hode₁ s h1).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds h1) fun _ hx ↦
      glueFivePiece_of_lt_left₁ hab₁ hba hx _ _ _ _ _)
  · rcases lt_or_gt_of_ne hs.2.1 with h2 | h2
    · have hm1 : s ∈ Icc a₁ b₁ := ⟨h1.le, h2.le⟩
      have hn2 : s ∉ Icc a₂ b₂ := fun h ↦ (h2.trans hba).not_ge h.1
      rw [glueFivePiece_of_mem_Icc₁ hba hm1, indicator_of_mem hm1, indicator_of_notMem hn2,
        add_zero]
      exact (hode₂ s ⟨h1, h2⟩).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds h1 h2)
        fun _ hx ↦ glueFivePiece_of_mem_Icc₁ hba ⟨hx.1.le, hx.2.le⟩ _ _ _ _ _)
    · rcases lt_or_gt_of_ne hs.2.2.1 with h3 | h3
      · have hn1 : s ∉ Icc a₁ b₁ := fun h ↦ h2.not_ge h.2
        have hn2 : s ∉ Icc a₂ b₂ := fun h ↦ h3.not_ge h.1
        rw [glueFivePiece_of_mem_Ioo_mid hab₁ ⟨h2, h3⟩, indicator_of_notMem hn1,
          indicator_of_notMem hn2, add_zero, zero_sub]
        exact (hode₃ s ⟨h2, h3⟩).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds h2 h3)
          fun _ hx ↦ glueFivePiece_of_mem_Ioo_mid hab₁ hx _ _ _ _ _)
      · rcases lt_or_gt_of_ne hs.2.2.2 with h4 | h4
        · have hn1 : s ∉ Icc a₁ b₁ := fun h ↦ (hba.trans h3).not_ge h.2
          have hm2 : s ∈ Icc a₂ b₂ := ⟨h3.le, h4.le⟩
          rw [glueFivePiece_of_mem_Icc₂ hm2, indicator_of_notMem hn1, indicator_of_mem hm2,
            zero_add]
          exact (hode₄ s ⟨h3, h4⟩).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds h3 h4)
            fun _ hx ↦ glueFivePiece_of_mem_Icc₂ ⟨hx.1.le, hx.2.le⟩ _ _ _ _ _)
        · have hn1 : s ∉ Icc a₁ b₁ := fun h ↦ ((hba.trans_le hab₂).trans h4).not_ge h.2
          have hn2 : s ∉ Icc a₂ b₂ := fun h ↦ h4.not_ge h.2
          rw [glueFivePiece_of_gt_right₂ hab₂ h4, indicator_of_notMem hn1, indicator_of_notMem hn2,
            add_zero, zero_sub]
          exact (hode₅ s h4).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds h4)
            fun _ hx ↦ glueFivePiece_of_gt_right₂ hab₂ hx _ _ _ _ _)

end SmoothFivePiece

end FivePieceGluing

/-! ### 5. Periodic Extension on `[0, P)` -/

section PeriodicExtension

/-- Periodic extension of `φ : ℝ → ℝ` from `[0, P)` with period `P`:
`periodicExtendIco P φ s = φ (s - ⌊s / P⌋ * P)`. -/
def periodicExtendIco (P : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ := φ (s - ⌊s / P⌋ * P)

/-- Definitional unfolding of `ODE.periodicExtendIco`. -/
theorem periodicExtendIco_def (P : ℝ) (φ : ℝ → ℝ) (s : ℝ) :
    periodicExtendIco P φ s = φ (s - ⌊s / P⌋ * P) := rfl

/-- When `0 < P`, the reduced coordinate `s - ⌊s / P⌋ * P` belongs to `[0, P)`. -/
theorem sub_floor_div_mul_mem_Ico {P : ℝ} (hP : 0 < P) (s : ℝ) :
    s - (⌊s / P⌋ : ℝ) * P ∈ Ico 0 P :=
  ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le (s / P))],
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s / P))]⟩

/-- Shifting by any integer multiple `k * P` leaves `periodicExtendIco P φ` invariant (`0 < P`). -/
theorem periodicExtendIco_add_int_mul {P : ℝ} (hP : 0 < P) (φ : ℝ → ℝ) (s : ℝ) (k : ℤ) :
    periodicExtendIco P φ (s + (k : ℝ) * P) = periodicExtendIco P φ s := by
  have hfl : ⌊(s + (k : ℝ) * P) / P⌋ = ⌊s / P⌋ + k := by
    rw [add_div, mul_div_cancel_right₀ _ hP.ne', Int.floor_add_intCast]
  simp only [periodicExtendIco_def, hfl, Int.cast_add]; ring_nf

/-- For `0 < P`, `periodicExtendIco P φ` is `P`-periodic (`Function.Periodic`). -/
theorem periodic_periodicExtendIco {P : ℝ} (hP : 0 < P) (φ : ℝ → ℝ) :
    Function.Periodic (periodicExtendIco P φ) P := fun s ↦ by
  simpa using periodicExtendIco_add_int_mul hP φ s 1

/-- On `[0, P)` (`0 < P`), `periodicExtendIco P φ` agrees with `φ`. -/
theorem periodicExtendIco_eq_of_mem_Ico {P s : ℝ} (hP : 0 < P) (φ : ℝ → ℝ) (hs : s ∈ Ico 0 P) :
    periodicExtendIco P φ s = φ s := by
  have hfl : ⌊s / P⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg hs.1 hP.le, by simpa using (div_lt_one hP).mpr hs.2⟩
  simp [periodicExtendIco_def, hfl]

/-- On `[0, P]` (`0 < P`), when `φ 0 = φ P`, `periodicExtendIco P φ` agrees with `φ`. -/
theorem periodicExtendIco_eq_of_mem_Icc {P s : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hmatch : φ 0 = φ P) (hs : s ∈ Icc 0 P) : periodicExtendIco P φ s = φ s :=
  (eq_or_lt_of_le hs.2).elim (fun h ↦ by
    subst h
    have h0 := periodic_periodicExtendIco hP φ 0; rw [zero_add] at h0
    rw [h0, periodicExtendIco_eq_of_mem_Ico hP φ ⟨le_rfl, hP⟩, hmatch])
    (fun h ↦ periodicExtendIco_eq_of_mem_Ico hP φ ⟨hs.1, h⟩)

private lemma periodicExtendIco_eq_sub_int_mul {P s : ℝ} (hP : 0 < P) (φ : ℝ → ℝ) {k : ℤ}
    (hs : s ∈ Ico ((k : ℝ) * P) (((k : ℝ) + 1) * P)) :
    periodicExtendIco P φ s = φ (s - (k : ℝ) * P) := by
  have h := periodicExtendIco_add_int_mul hP φ (s - (k : ℝ) * P) k; rw [sub_add_cancel] at h
  exact h.trans (periodicExtendIco_eq_of_mem_Ico hP φ ⟨by linarith [hs.1], by linarith [hs.2]⟩)

private lemma periodicExtendIco_eq_shift_fun {P : ℝ} (hP : 0 < P) (φ : ℝ → ℝ) (k : ℤ) :
    periodicExtendIco P φ = fun x ↦ periodicExtendIco P φ (x - (k : ℝ) * P) := funext fun x ↦ by
  have h := periodicExtendIco_add_int_mul hP φ (x - (k : ℝ) * P) k; rwa [sub_add_cancel] at h

/-- If `φ` is already `P`-periodic, then `periodicExtendIco P φ = φ`. -/
theorem periodicExtendIco_eq_self_of_periodic {P : ℝ} {φ : ℝ → ℝ}
    (hper : Function.Periodic φ P) : periodicExtendIco P φ = φ := funext fun s ↦ by
  rw [periodicExtendIco_def, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
  exact hper.int_mul (-⌊s / P⌋) s

@[simp]
theorem periodicExtendIco_const (P c s : ℝ) : periodicExtendIco P (fun _ ↦ c) s = c := rfl

private lemma periodicExtendIco_neg_cell {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ} (hmatch : φ 0 = φ P)
    {x : ℝ} (hx : x ∈ Icc (-P) 0) : periodicExtendIco P φ x = φ (x + P) := by
  rw [← periodic_periodicExtendIco hP φ x]
  exact periodicExtendIco_eq_of_mem_Icc hP hmatch ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Global Continuity of `periodicExtendIco`**: if `0 < P`, `φ` is continuous on `[0, P]`, and
`φ 0 = φ P`, then `periodicExtendIco P φ` is globally continuous on `ℝ`. -/
theorem continuous_periodicExtendIco {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 P)) (hmatch : φ 0 = φ P) :
    Continuous (periodicExtendIco P φ) := by
  have hat : ∀ r ∈ Ico 0 P, ContinuousAt (periodicExtendIco P φ) r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · have hL : ContinuousWithinAt φ (Iic P) (0 + P) := by
          rw [zero_add]; simpa only [ContinuousWithinAt, nhdsWithin_Icc_Iic hP] using
            hφ P ⟨hP.le, le_rfl⟩
        refine (hL.comp (f := fun x : ℝ ↦ x + P)
          (continuous_id.add continuous_const).continuousWithinAt
          (fun x hx ↦ by simp only [mem_Iic] at hx ⊢; linarith)).congr_of_eventuallyEq ?_
          (periodicExtendIco_neg_cell hP hmatch ⟨by linarith, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hP)),
          self_mem_nhdsWithin] with _ h1 h2
        exact periodicExtendIco_neg_cell hP hmatch ⟨h1.le, h2⟩
      · refine (show ContinuousWithinAt φ (Ici 0) 0 by
          simpa only [ContinuousWithinAt, nhdsWithin_Icc_Ici hP] using hφ 0 ⟨le_rfl, hP.le⟩
        ).congr_of_eventuallyEq ?_ (periodicExtendIco_eq_of_mem_Ico hP φ ⟨le_rfl, hP⟩)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hP), self_mem_nhdsWithin] with _ h1 h2
        exact periodicExtendIco_eq_of_mem_Ico hP φ ⟨h2, h1⟩
    · exact (hφ.continuousAt (Icc_mem_nhds hpos hr.2)).congr
        (Eventually.mono (Ioo_mem_nhds hpos hr.2) fun _ hx ↦
          (periodicExtendIco_eq_of_mem_Ico hP φ ⟨hx.1.le, hx.2⟩).symm)
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  set n : ℤ := ⌊s / P⌋
  have hcomp : ContinuousAt (fun x : ℝ ↦ periodicExtendIco P φ (x - (n : ℝ) * P)) s :=
    (hat (s - (n : ℝ) * P) (sub_floor_div_mul_mem_Ico hP s)).comp
      (f := fun x : ℝ ↦ x - (n : ℝ) * P) (continuous_id.sub continuous_const).continuousAt
  rwa [← periodicExtendIco_eq_shift_fun hP φ n] at hcomp

private lemma hasDerivAt_periodicExtendIco {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 P)) (hval : φ 0 = φ P)
    (hder : derivWithin φ (Ici 0) 0 = derivWithin φ (Iic P) P) (s : ℝ) :
    HasDerivAt (periodicExtendIco P φ) (periodicExtendIco P (derivWithin φ (Icc 0 P)) s) s := by
  have hdφ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hP)).mp hφ
  have hdm : derivWithin φ (Icc 0 P) 0 = derivWithin φ (Icc 0 P) P := by
    rw [derivWithin_Icc_Ici hP, derivWithin_Icc_Iic hP, hder]
  have hat : ∀ r ∈ Ico 0 P, HasDerivAt (periodicExtendIco P φ) (derivWithin φ (Icc 0 P) r) r :=
    fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · have hR_m : HasDerivWithinAt φ (derivWithin φ (Icc 0 P) 0) (Ici 0) 0 := by
          simpa only [HasDerivWithinAt, HasFDerivWithinAt, nhdsWithin_Icc_Ici hP] using
            (hdφ.1 0 ⟨le_rfl, hP.le⟩).hasDerivWithinAt
        have hL_m : HasDerivWithinAt φ (derivWithin φ (Icc 0 P) 0) (Iic P) (0 + P) := by
          rw [zero_add, hdm]
          simpa only [HasDerivWithinAt, HasFDerivWithinAt, nhdsWithin_Icc_Iic hP] using
            (hdφ.1 P ⟨hP.le, le_rfl⟩).hasDerivWithinAt
        have hL_c : HasDerivWithinAt (fun x : ℝ ↦ φ (x + P))
            (derivWithin φ (Icc 0 P) 0) (Iic 0) 0 := by
          simpa [Function.comp_def] using hL_m.comp (0 : ℝ)
            ((hasDerivAt_id' 0).add_const P).hasDerivWithinAt
            (fun x hx ↦ by simp only [mem_Iic] at hx ⊢; linarith)
        refine hasDerivAt_of_lr
          (hL_c.congr_of_eventuallyEq ?_ (periodicExtendIco_neg_cell hP hval ⟨by linarith, le_rfl⟩))
          (hR_m.congr_of_eventuallyEq ?_ (periodicExtendIco_eq_of_mem_Ico hP φ ⟨le_rfl, hP⟩))
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hP)),
            self_mem_nhdsWithin] with _ h1 h2
          exact periodicExtendIco_neg_cell hP hval ⟨h1.le, h2⟩
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hP), self_mem_nhdsWithin] with _ h1 h2
          exact periodicExtendIco_eq_of_mem_Ico hP φ ⟨h2, h1⟩
      · exact ((hdφ.1 r ⟨hpos.le, hr.2.le⟩).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hpos hr.2)).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hpos hr.2)
            fun _ hx ↦ periodicExtendIco_eq_of_mem_Ico hP φ ⟨hx.1.le, hx.2⟩)
  set n : ℤ := ⌊s / P⌋
  have hcomp : HasDerivAt (fun x : ℝ ↦ periodicExtendIco P φ (x - (n : ℝ) * P))
      (derivWithin φ (Icc 0 P) (s - (n : ℝ) * P)) s := by
    simpa [Function.comp_def] using (hat (s - (n : ℝ) * P) (sub_floor_div_mul_mem_Ico hP s)).comp s
      ((hasDerivAt_id' s).sub_const ((n : ℝ) * P))
  rwa [← periodicExtendIco_eq_shift_fun hP φ n] at hcomp

/-- **`C¹` Regularity of `periodicExtendIco`**. -/
theorem contDiff_one_periodicExtendIco {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 P)) (hval : φ 0 = φ P)
    (hder : derivWithin φ (Ici 0) 0 = derivWithin φ (Iic P) P) :
    ContDiff ℝ 1 (periodicExtendIco P φ) := by
  have hhd := hasDerivAt_periodicExtendIco hP hφ hval hder
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hhd s).differentiableAt, ?_⟩
  rw [show deriv (periodicExtendIco P φ) = periodicExtendIco P (derivWithin φ (Icc 0 P)) from
    funext fun s ↦ (hhd s).deriv]
  exact continuous_periodicExtendIco hP
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hP)).mp hφ).2
    (by rw [derivWithin_Icc_Ici hP, derivWithin_Icc_Iic hP, hder])

/-- Derivative identity for `periodicExtendIco` under `ContDiffOn` hypotheses on `[0, P]`. -/
theorem deriv_periodicExtendIco {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 P)) (hval : φ 0 = φ P)
    (hder : derivWithin φ (Ici 0) 0 = derivWithin φ (Iic P) P) :
    deriv (periodicExtendIco P φ) = periodicExtendIco P (derivWithin φ (Icc 0 P)) :=
  funext fun s ↦ (hasDerivAt_periodicExtendIco hP hφ hval hder s).deriv

/-- Derivative identity for `periodicExtendIco` when `φ` is globally `C¹`. -/
theorem deriv_periodicExtendIco_of_contDiff {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hval : φ 0 = φ P) (hder : deriv φ 0 = deriv φ P) :
    deriv (periodicExtendIco P φ) = periodicExtendIco P (deriv φ) := by
  rw [deriv_periodicExtendIco hP hφ.contDiffOn hval (by
    rw [derivWithin_eq_deriv_of_c1 hφ (uniqueDiffWithinAt_Ici 0),
      derivWithin_eq_deriv_of_c1 hφ (uniqueDiffWithinAt_Iic P), hder])]
  ext s; have hm := sub_floor_div_mul_mem_Ico hP s
  exact derivWithin_eq_deriv_of_c1 hφ (uniqueDiffOn_Icc hP _ ⟨hm.1, hm.2.le⟩)

/-- **Global `M`-Lipschitz Preservation under Periodic Extension**. -/
theorem lipschitzWith_periodicExtendIco {P : ℝ} {M : ℝ≥0} (hP : 0 < P) {ψ : ℝ → ℝ}
    (hmatch : ψ 0 = ψ P) (hlip : LipschitzOnWith M ψ (Icc 0 P)) :
    LipschitzWith M (periodicExtendIco P ψ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
    abs_sub_comm]
  set m : ℤ := ⌊x / P⌋; set n : ℤ := ⌊y / P⌋
  have hxm := sub_floor_div_mul_mem_Ico hP x; have hyn := sub_floor_div_mul_mem_Ico hP y
  rcases eq_or_lt_of_le (Int.floor_mono (div_le_div_of_nonneg_right hxy hP.le) : m ≤ n)
    with heq | hlt
  · have hmn : m = n := heq
    have h1 := hlip.dist_le_mul (y - (n : ℝ) * P) ⟨hyn.1, hyn.2.le⟩
      (x - (m : ℝ) * P) ⟨hxm.1, hxm.2.le⟩
    rw [Real.dist_eq, Real.dist_eq, show (y - (n : ℝ) * P) - (x - (m : ℝ) * P) = y - x by
      rw [hmn]; ring, abs_of_nonneg (sub_nonneg.mpr hxy)] at h1; exact h1
  · have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    have h1 := hlip.dist_le_mul (y - (n : ℝ) * P) ⟨hyn.1, hyn.2.le⟩ 0 ⟨le_rfl, hP.le⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hyn.1] at h1
    have h2 := hlip.dist_le_mul P ⟨hP.le, le_rfl⟩ (x - (m : ℝ) * P) ⟨hxm.1, hxm.2.le⟩
    rw [Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (by linarith [hxm.2] : 0 ≤ P - (x - (m : ℝ) * P))] at h2
    have hgap : 0 ≤ ((n : ℝ) - ((m : ℝ) + 1)) * P := mul_nonneg (by linarith) hP.le
    calc |ψ (y - (n : ℝ) * P) - ψ (x - (m : ℝ) * P)|
        = |(ψ (y - (n : ℝ) * P) - ψ 0) + (ψ P - ψ (x - (m : ℝ) * P))| := by rw [hmatch]; ring_nf
      _ ≤ |ψ (y - (n : ℝ) * P) - ψ 0| + |ψ P - ψ (x - (m : ℝ) * P)| := abs_add_le _ _
      _ ≤ (M : ℝ) * (y - (n : ℝ) * P) + (M : ℝ) * (P - (x - (m : ℝ) * P)) := add_le_add h1 h2
      _ = (M : ℝ) * ((y - x) - ((n : ℝ) - ((m : ℝ) + 1)) * P) := by ring
      _ ≤ (M : ℝ) * (y - x) := mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg M)

/-- **Global `M`-Lipschitz Derivative for `periodicExtendIco`**. -/
theorem lipschitzWith_deriv_periodicExtendIco {P : ℝ} {M : ℝ≥0} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 P)) (hval : φ 0 = φ P)
    (hder : derivWithin φ (Ici 0) 0 = derivWithin φ (Iic P) P)
    (hlip : LipschitzOnWith M (derivWithin φ (Icc 0 P)) (Icc 0 P)) :
    LipschitzWith M (deriv (periodicExtendIco P φ)) := by
  rw [deriv_periodicExtendIco hP hφ hval hder]
  exact lipschitzWith_periodicExtendIco hP
    (by rw [derivWithin_Icc_Ici hP, derivWithin_Icc_Iic hP, hder]) hlip

/-- **Local Integrability of `periodicExtendIco`**: if `0 < P` and `φ` is integrable on `[0, P]`,
then `periodicExtendIco P φ` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_periodicExtendIco {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Icc 0 P) volume) : LocallyIntegrable (periodicExtendIco P φ) volume := by
  have hcell : ∀ k : ℤ,
      IntegrableOn (periodicExtendIco P φ) (Ico ((k : ℝ) * P) (((k : ℝ) + 1) * P)) volume := by
    intro k
    have hpre : (fun s : ℝ ↦ s - (k : ℝ) * P) ⁻¹' Ico 0 P =
        Ico ((k : ℝ) * P) (((k : ℝ) + 1) * P) := by
      ext s; simp only [mem_preimage, mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
    exact (hpre ▸ ((measurePreserving_sub_right volume ((k : ℝ) * P)).integrableOn_comp_preimage
      (Homeomorph.subRight ((k : ℝ) * P)).measurableEmbedding (s := Ico 0 P)).mpr
      (hφ.mono_set Ico_subset_Icc_self)).congr_fun
      (fun _ hs ↦ (periodicExtendIco_eq_sub_int_mul hP φ hs).symm) measurableSet_Ico
  intro x; set n : ℤ := ⌊x / P⌋; have hm := sub_floor_div_mul_mem_Ico hP x
  have hunion : Ico (((n - 1 : ℤ) : ℝ) * P) ((n : ℝ) * P) ∪
      Ico ((n : ℝ) * P) (((n : ℝ) + 1) * P) =
      Ico (((n - 1 : ℤ) : ℝ) * P) (((n : ℝ) + 1) * P) := by
    ext s; simp only [mem_union, mem_Ico, Int.cast_sub, Int.cast_one]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ if h : s < (n : ℝ) * P then Or.inl ⟨h1, h⟩ else Or.inr ⟨not_lt.mp h, h2⟩⟩
  refine ⟨Ico (((n - 1 : ℤ) : ℝ) * P) (((n : ℝ) + 1) * P),
    Ico_mem_nhds (by push_cast; linarith [hm.1]) (by linarith [hm.2]), ?_⟩
  rw [← hunion]
  have hc1 := hcell (n - 1)
  rw [show (((n - 1 : ℤ) : ℝ) + 1) * P = (n : ℝ) * P by push_cast; ring] at hc1
  exact hc1.union (hcell n)

/-- **Local Integrability Criterion for Periodic Functions**: for `0 < P` and `P`-periodic `h`,
`LocallyIntegrable h volume ↔ IntegrableOn h (Icc 0 P) volume`. -/
theorem locallyIntegrable_iff_integrableOn_Icc_of_periodic {P : ℝ} (hP : 0 < P) {h : ℝ → ℝ}
    (hper : Function.Periodic h P) :
    LocallyIntegrable h volume ↔ IntegrableOn h (Icc 0 P) volume :=
  ⟨fun hloc ↦ hloc.integrableOn_isCompact isCompact_Icc, fun hint ↦
    periodicExtendIco_eq_self_of_periodic hper ▸ locallyIntegrable_periodicExtendIco hP hint⟩

/-- **Periodic Distributional ODE Gluing**: if `0 < P`, `φ ∈ C¹([0, P])` has matching endpoint
values and one-sided derivatives, `g₀, h₀` are integrable on `[0, P]` with `h₀ ≥ 0` on `[0, P)`,
and off a finite set `B` in `(0, P)` the derivative `derivWithin φ (Icc 0 P)` satisfies
`-φ'' - c φ' = g₀ - h₀`, then `periodicExtendIco P φ` solves the periodic distributional ODE. -/
theorem isDistributionalDampedSecondOrderSol_periodicExtendIco {c P : ℝ} (hP : 0 < P)
    (B : Finset ℝ) {φ g₀ h₀ : ℝ → ℝ}
    (hg₀ : IntegrableOn g₀ (Icc 0 P) volume) (hh₀ : IntegrableOn h₀ (Icc 0 P) volume)
    (hh₀_nn : ∀ s ∈ Ico 0 P, 0 ≤ h₀ s) (hφ : ContDiffOn ℝ 1 φ (Icc 0 P)) (hval : φ 0 = φ P)
    (hder : derivWithin φ (Ici 0) 0 = derivWithin φ (Iic P) P)
    (hode : ∀ s ∈ Ioo 0 P, s ∉ B → HasDerivAt (derivWithin φ (Icc 0 P))
      (h₀ s - g₀ s - c * derivWithin φ (Icc 0 P) s) s) :
    IsDistributionalDampedSecondOrderSol c (periodicExtendIco P g₀)
      (volume.withDensity (fun s ↦ ENNReal.ofReal (periodicExtendIco P h₀ s)))
      (periodicExtendIco P φ) := by
  classical
  let B' : Finset ℝ := insert 0 (B.filter (fun t ↦ t ∈ Ioo 0 P))
  have hB' : ∀ t ∈ B', t ∈ Ico 0 P := fun t ht ↦ by
    simp only [B', Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hP⟩
    · exact ⟨h1.le, h2⟩
  let S : Set ℝ := ⋃ n : ℤ, (fun t : ℝ ↦ t + (n : ℝ) * P) '' (B' : Set ℝ)
  have hS_fin : ∀ a b : ℝ, (S ∩ Ioo a b).Finite := fun a b ↦ by
    let N : Finset ℤ := Finset.Icc ⌊(a - P) / P⌋ ⌈b / P⌉
    refine ((N ×ˢ B').finite_toSet.image (fun p : ℤ × ℝ ↦ p.2 + (p.1 : ℝ) * P)).subset ?_
    rintro x ⟨hxS, hxa, hxb⟩
    obtain ⟨n, ⟨t, ht, rfl⟩⟩ := by simpa only [S, mem_iUnion, mem_image] using hxS
    have htI := hB' t ht
    refine ⟨(n, t), ?_, rfl⟩
    simp only [Finset.coe_product, mem_prod, Finset.mem_coe, N, Finset.mem_Icc]
    exact ⟨⟨(Int.cast_le (R := ℝ)).mp ((Int.floor_le ((a - P) / P)).trans
        ((div_lt_iff₀ hP).mpr (by linarith [htI.2, hxa])).le),
      (Int.cast_le (R := ℝ)).mp (((lt_div_iff₀ hP).mpr (by linarith [htI.1, hxb])).le.trans
        (Int.le_ceil (b / P)))⟩, ht⟩
  refine isDistributionalDampedSecondOrderSol_of_piecewise_hasDerivAt hS_fin
    (locallyIntegrable_periodicExtendIco hP hg₀) (locallyIntegrable_periodicExtendIco hP hh₀)
    (fun s ↦ hh₀_nn _ (sub_floor_div_mul_mem_Ico hP s))
    (contDiff_one_periodicExtendIco hP hφ hval hder) fun s hs ↦ ?_
  set n : ℤ := ⌊s / P⌋; set r : ℝ := s - (n : ℝ) * P
  have hr : r ∈ Ico 0 P := sub_floor_div_mul_mem_Ico hP s
  have hr_pos : 0 < r := lt_of_le_of_ne hr.1 fun h0 ↦
    hs (mem_iUnion.mpr ⟨n, 0, by simp [B'], by linarith⟩)
  have hr_notB : r ∉ B := fun hB ↦ hs (mem_iUnion.mpr ⟨n, r, by
    simp only [B', Finset.coe_insert, Finset.coe_filter, mem_insert_iff, mem_ofPred_eq]
    exact Or.inr ⟨hB, hr_pos, hr.2⟩, by simp [r]⟩)
  rw [deriv_periodicExtendIco hP hφ hval hder]
  have hcomp : HasDerivAt (fun x ↦ derivWithin φ (Icc 0 P) (x - (n : ℝ) * P))
      (h₀ r - g₀ r - c * derivWithin φ (Icc 0 P) r) s := by
    simpa [Function.comp_def, r] using (hode r ⟨hr_pos, hr.2⟩ hr_notB).comp s
      ((hasDerivAt_id' s).sub_const ((n : ℝ) * P))
  exact hcomp.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds (by linarith : (n : ℝ) * P < s)
    (by linarith [hr.2] : s < ((n : ℝ) + 1) * P)) fun _ hx ↦
      periodicExtendIco_eq_sub_int_mul hP (derivWithin φ (Icc 0 P)) ⟨hx.1.le, hx.2⟩)

end PeriodicExtension

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- **Positive Witness 1 (Quadratic-Linear-Quadratic Bridge)**: gluing `s - s²/2`, `s`, and
`s - (s - 1)²/2` at `0` and `1` produces a globally `C¹` function with `1`-Lipschitz derivative
solving `-u'' = 1 - 1_{[0, 1]} ds` distributionally on `ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_quadraticBridge_witness :
    let u := glueThreePiece 0 1 (fun s ↦ s - s ^ 2 / 2) (fun s ↦ s) (fun s ↦ s - (s - 1) ^ 2 / 2)
    ContDiff ℝ 1 u ∧ LipschitzWith 1 (deriv u) ∧
      IsDistributionalDampedSecondOrderSol 0 (fun _ ↦ 1)
        (volume.withDensity (fun s ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) s)))
        u := by
  let uL : ℝ → ℝ := fun s ↦ s - s ^ 2 / 2
  let uM : ℝ → ℝ := fun s ↦ s
  let uR : ℝ → ℝ := fun s ↦ s - (s - 1) ^ 2 / 2
  have hL : ContDiff ℝ 1 uL := contDiff_id.sub ((contDiff_id.pow 2).div_const 2)
  have hM : ContDiff ℝ 1 uM := contDiff_id
  have hR : ContDiff ℝ 1 uR :=
    contDiff_id.sub (((contDiff_id.sub contDiff_const).pow 2).div_const 2)
  have hdL : deriv uL = fun s ↦ 1 - s := funext fun s ↦
    (((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)).deriv
  have hdM : deriv uM = fun _ ↦ 1 := by ext s; simp [uM]
  have hdR : deriv uR = fun s ↦ 2 - s := funext fun s ↦
    (((hasDerivAt_id' s).sub
      ((((hasDerivAt_id' s).sub_const 1).pow 2).div_const 2)).congr_deriv (by ring)).deriv
  have hddL : ∀ s : ℝ, HasDerivAt (deriv uL) (-1) s := fun s ↦ by
    rw [hdL]; exact ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by norm_num)
  have hddM : ∀ s : ℝ, HasDerivAt (deriv uM) 0 s := fun s ↦ by
    rw [hdM]; exact hasDerivAt_const s (1 : ℝ)
  have hddR : ∀ s : ℝ, HasDerivAt (deriv uR) (-1) s := fun s ↦ by
    rw [hdR]; exact ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by norm_num)
  have ha : uL 0 = uM 0 := by norm_num [uL, uM]
  have hb : uM 1 = uR 1 := by norm_num [uM, uR]
  have hda : deriv uL 0 = deriv uM 0 := by simp [hdL, hdM]
  have hdb : deriv uM 1 = deriv uR 1 := by simp [hdM, hdR]; norm_num
  exact ⟨contDiff_one_glueThreePiece zero_le_one hL hM hR ha hb hda hdb,
    lipschitzWith_deriv_glueThreePiece zero_le_one hL hM hR ha hb hda hdb
      (fun s _ ↦ ⟨(hddL s).differentiableAt, by rw [(hddL s).deriv]; norm_num⟩)
      (fun s _ ↦ ⟨(hddM s).differentiableAt, by rw [(hddM s).deriv]; norm_num⟩)
      (fun s _ ↦ ⟨(hddR s).differentiableAt, by rw [(hddR s).deriv]; norm_num⟩),
    isDistributionalDampedSecondOrderSol_glueThreePiece zero_le_one hL hM hR ha hb hda hdb
      (locallyIntegrable_const 1) (integrableOn_const (by simp)) (fun _ _ ↦ zero_le_one)
      (fun s _ ↦ by simpa using hddL s) (fun s _ ↦ by simpa using hddM s)
      (fun s _ ↦ by simpa using hddR s)⟩

/-- **Positive Witness 2 (Non-Constant Periodic Piecewise-Quadratic Lobe)**: `2`-periodic extension
of `glueTwoPiece 1 (s - s²) ((s - 1)(s - 2))` is non-constant, `C¹`, `2`-Lipschitz in its
derivative, and solves `-u'' = 2 - periodicExtendIco 2 h₀ ds` distributionally on `ℝ`. -/
theorem isDistributionalDampedSecondOrderSol_periodicLobe_witness :
    let φ : ℝ → ℝ := glueTwoPiece 1 (fun s ↦ s - s ^ 2) (fun s ↦ (s - 1) * (s - 2))
    let h₀ : ℝ → ℝ := fun s ↦ if s < 1 then 0 else 4
    let u := periodicExtendIco 2 φ
    Function.Periodic u 2 ∧ u (1 / 2) ≠ u 0 ∧ ContDiff ℝ 1 u ∧ LipschitzWith 2 (deriv u) ∧
      IsDistributionalDampedSecondOrderSol 0 (fun _ ↦ 2)
        (volume.withDensity (fun s ↦ ENNReal.ofReal (periodicExtendIco 2 h₀ s))) u := by
  intro φ h₀ u
  have hL : ContDiff ℝ 1 (fun s : ℝ ↦ s - s ^ 2) := contDiff_id.sub (contDiff_id.pow 2)
  have hR : ContDiff ℝ 1 (fun s : ℝ ↦ (s - 1) * (s - 2)) :=
    (contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)
  have hdL : deriv (fun s : ℝ ↦ s - s ^ 2) = fun s ↦ 1 - 2 * s := funext fun s ↦
    (((hasDerivAt_id' s).sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)).deriv
  have hdR : deriv (fun s : ℝ ↦ (s - 1) * (s - 2)) = fun s ↦ 2 * s - 3 := funext fun s ↦
    ((((hasDerivAt_id' s).sub_const 1).mul ((hasDerivAt_id' s).sub_const 2)).congr_deriv
      (by ring)).deriv
  have hφ : ContDiff ℝ 1 φ :=
    contDiff_one_glueTwoPiece hL hR (by norm_num) (by rw [hdL, hdR]; norm_num)
  have hdφ : deriv φ = glueTwoPiece 1 (fun s ↦ 1 - 2 * s) (fun s ↦ 2 * s - 3) := by
    rw [← hdL, ← hdR]; exact deriv_glueTwoPiece hL hR (by norm_num) (by rw [hdL, hdR]; norm_num)
  have hval : φ 0 = φ 2 := by simp [φ, glueTwoPiece_def]
  have hder : derivWithin φ (Ici 0) 0 = derivWithin φ (Iic 2) 2 := by
    rw [derivWithin_eq_deriv_of_c1 hφ (uniqueDiffWithinAt_Ici 0),
      derivWithin_eq_deriv_of_c1 hφ (uniqueDiffWithinAt_Iic 2), hdφ]
    simp [glueTwoPiece_def]; norm_num
  have hdw : ∀ s ∈ Icc (0 : ℝ) 2, derivWithin φ (Icc 0 2) s = deriv φ s := fun s hs ↦
    derivWithin_eq_deriv_of_c1 hφ (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) s hs)
  have hdl : ∀ s < (1 : ℝ), HasDerivAt (deriv φ) (-2) s := fun s hs ↦ by
    rw [hdφ]
    exact (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv
      (by ring)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hs) fun _ hx ↦ glueTwoPiece_of_lt hx _ _)
  have hdr : ∀ s : ℝ, (1 : ℝ) < s → HasDerivAt (deriv φ) 2 s := fun s hs ↦ by
    rw [hdφ]
    exact ((((hasDerivAt_id' s).const_mul 2).sub_const 3).congr_deriv (by ring)
      ).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hs) fun _ hx ↦
        glueTwoPiece_of_ge hx.le _ _)
  have hlip : LipschitzOnWith 2 (derivWithin φ (Icc 0 2)) (Icc 0 2) := by
    have h0 := lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound (a := 0) (b := 2) ({1} : Finset ℝ)
      (M := 2) (hφ.continuous_deriv le_rfl).continuousOn fun s _ hs ↦
        (lt_or_gt_of_ne (by simpa using hs : s ≠ 1)).elim
          (fun h ↦ ⟨-2, hdl s h, by norm_num⟩) (fun h ↦ ⟨2, hdr s h, by norm_num⟩)
    exact fun x hx y hy ↦ by rw [hdw x hx, hdw y hy]; exact h0 hx hy
  have hh₀_int : IntegrableOn h₀ (Icc 0 2) volume := by
    rw [show h₀ = (Ici (1 : ℝ)).indicator (fun _ ↦ 4) from by
      ext s; by_cases hs : s < 1 <;> simp [h₀, hs, not_lt.mp]]
    exact ((locallyIntegrable_const (4 : ℝ)).indicator measurableSet_Ici).integrableOn_isCompact
      isCompact_Icc
  have hsol := isDistributionalDampedSecondOrderSol_periodicExtendIco (c := 0)
    (by norm_num : (0 : ℝ) < 2) ({1} : Finset ℝ) (g₀ := fun _ ↦ 2) (h₀ := h₀)
    (integrableOn_const (by simp)) hh₀_int (fun s _ ↦ by dsimp only [h₀]; split_ifs <;> norm_num)
    hφ.contDiffOn hval hder fun s hs h1 ↦ by
      have hev : derivWithin φ (Icc 0 2) =ᶠ[𝓝 s] deriv φ :=
        Eventually.mono (Icc_mem_nhds hs.1 hs.2) fun x hx ↦ hdw x hx
      rcases lt_or_gt_of_ne (by simpa using h1 : s ≠ 1) with hlt | hgt
      · convert (hdl s hlt).congr_of_eventuallyEq hev using 1; simp [h₀, hlt]
      · convert (hdr s hgt).congr_of_eventuallyEq hev using 1
        simp [h₀, not_lt.mpr hgt.le]; norm_num
  have hne : u (1 / 2) ≠ u 0 := by
    change periodicExtendIco 2 φ (1 / 2) ≠ periodicExtendIco 2 φ 0
    rw [periodicExtendIco_eq_of_mem_Ico (by norm_num) φ (by norm_num),
      periodicExtendIco_eq_of_mem_Ico (by norm_num) φ (by norm_num)]
    simp only [φ, glueTwoPiece_def]; norm_num
  exact ⟨periodic_periodicExtendIco (by norm_num) φ, hne,
    contDiff_one_periodicExtendIco (by norm_num) hφ.contDiffOn hval hder,
    lipschitzWith_deriv_periodicExtendIco (by norm_num) hφ.contDiffOn hval hder hlip,
    hsol.congr_rhs (EventuallyEq.of_eq (funext fun _ ↦ rfl)) rfl⟩

/-- **Negative Witness (Mismatched Slopes Produce a Dirac Atom / Non-`C¹` Corner)**:
gluing `s ↦ -s` and `s ↦ s` at `a = 0` matches values (`-0 = 0`) but mismatches slopes (`-1 ≠ 1`),
yielding `|s|`, which is non-`C¹`, solves `-u'' = 0 - 2 δ₀`, and admits no Lebesgue density. -/
theorem not_contDiff_one_and_atomic_corner_witness :
    let u := glueTwoPiece 0 (fun s ↦ -s) (fun s ↦ s)
    ¬ DifferentiableAt ℝ u 0 ∧ ¬ ContDiff ℝ 1 u ∧
      IsDistributionalDampedSecondOrderSol 0 0 ((2 : ENNReal) • Measure.dirac 0) u ∧
      ∀ h : ℝ → ℝ, ¬ IsDistributionalDampedSecondOrderSol 0 0
        (volume.withDensity (fun s ↦ ENNReal.ofReal (h s))) u := by
  intro u
  have hu : u = fun s : ℝ ↦ |s| := funext fun s ↦ by
    simp only [u, glueTwoPiece_def]; split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (not_lt.mp h)).symm
  have hnd : ¬ DifferentiableAt ℝ u 0 := fun hd ↦ by
    have hL : HasDerivWithinAt u (-1) (Iic 0) 0 :=
      (hasDerivAt_id' 0).neg.hasDerivWithinAt.congr
        (fun _ hx ↦ glueTwoPiece_of_le (by simp) hx) (by simp [u])
    have hR : HasDerivWithinAt u 1 (Ici 0) 0 :=
      (hasDerivAt_id' 0).hasDerivWithinAt.congr
        (fun _ hx ↦ glueTwoPiece_of_ge hx _ _) (by simp [u])
    have h1 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    rw [hL.derivWithin (uniqueDiffWithinAt_Iic 0)] at h1
    rw [hR.derivWithin (uniqueDiffWithinAt_Ici 0)] at h2; linarith
  have hnc1 : ¬ ContDiff ℝ 1 u := fun hc ↦ hnd (hc.differentiable one_ne_zero 0)
  exact ⟨hnd, hnc1, hu ▸ isDistributionalDampedSecondOrderSol_abs, fun _ hsol ↦
    hnc1 (hsol.contDiff_one_of_volume_withDensity (hu ▸ continuous_abs))⟩

end Witnesses

end ODE
