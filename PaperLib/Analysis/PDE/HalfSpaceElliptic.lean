/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PaperLib.Analysis.PDE.MongeAmpere.Sb.OddReflection
import PaperLib.Analysis.PDE.MongeAmpere.Sb.TangentialMollifier
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Half-Space Poisson and Constant-Coefficient Schauder `C^{2,α}` Estimates

This file establishes compact-support boundary Schauder `C^{2,α}` estimates on the closed
upper half-space `{x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x 0}` for functions vanishing on the
boundary hyperplane `{x 0 = 0}`, proved under standard Lean axioms.

## Main results

* `PaperLib.PDE.exists_holderOnWith_halfSpace_laplacian`: compact-support half-space Poisson
  `C^{2,α}` Schauder estimate via tangential mollifier correction, odd reflection across
  `{x 0 = 0}`, and interior Schauder estimates.
* `PaperLib.PDE.exists_continuousLinearEquiv_halfSpace`: positive-definite linear change of
  variables reducing a constant uniformly elliptic quadratic form to the Laplacian while preserving
  `{x 0 > 0}`, `{x 0 ≥ 0}`, and `{x 0 = 0}`.
* `PaperLib.PDE.exists_holderOnWith_halfSpace_constCoeff`: compact-support constant-coefficient
  half-space `C^{2,α}` Schauder estimate with sharp `(Λ / λ)` ellipticity factor.

## References

* A. Douglis and L. Nirenberg, *Interior estimates for elliptic systems of partial differential
  equations*, Comm. Pure Appl. Math. 8 (1955), no. 4, 503–538, `doi:10.1002/cpa.3160080406`.
* N. I. Muskhelishvili, *Singular Integral Equations*, Springer Netherlands, 1977,
  `doi:10.1007/978-94-009-9994-7`.
* L. Simon, *Schauder estimates by scaling*, Calc. Var. Partial Differential Equations 5 (1997),
  no. 5, 391–407, `doi:10.1007/s005260050072`.

## Tags

Schauder estimate, elliptic PDE, half-space, constant coefficients, Poisson equation,
Holder regularity
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open TauCeti.PDE
open TauCeti.PDE.MongeAmpere (reflect0 reflect0_apply_zero oddReflect)
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Half-Space Poisson and Constant-Coefficient Compact-Support `C^{2,α}` Estimates -/

section HalfSpaceConstantCoeff

/-- Upgrade a Hölder bound on `closedBall x₀ (2 * R) ∩ {z | 0 ≤ z 0}` to the entire closed
half-space `{z | 0 ≤ z 0}` when the function vanishes outside `closedBall x₀ R`. -/
private lemma holderOnWith_halfSpace_of_closedBall_two_mul {m : ℕ} {G : Type*}
    [NormedAddCommGroup G] {α : ℝ≥0} {x₀ : Euc m} {R B_ball B_tot : ℝ}
    (hx₀0 : x₀ 0 = 0) (hR : 0 < R) (hBball : 0 ≤ B_ball)
    (hBtot : (5 / 2 : ℝ) ^ (α : ℝ) * B_ball ≤ B_tot)
    {F : Euc m → G}
    (hsupp : ∀ z : Euc m, 0 ≤ z 0 → z ∉ closedBall x₀ R → F z = 0)
    (hball : ∀ x ∈ closedBall x₀ (2 * R) ∩ {z : Euc m | 0 ≤ z 0},
      ∀ y ∈ closedBall x₀ (2 * R) ∩ {z : Euc m | 0 ≤ z 0},
        dist (F x) (F y) ≤ B_ball * dist x y ^ (α : ℝ)) :
    HolderOnWith B_tot.toNNReal α F {z : Euc m | 0 ≤ z 0} := by
  have hBtot_nn : 0 ≤ B_tot := le_trans (by positivity) hBtot
  have hBball_le1 : B_ball ≤ B_tot :=
    (le_mul_of_one_le_left hBball (Real.one_le_rpow (by norm_num) α.coe_nonneg)).trans hBtot
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  have hmix : ∀ x ∈ closedBall x₀ (2 * R) ∩ Hcl, ∀ y ∈ Hcl, y ∉ closedBall x₀ (2 * R) →
      dist (F x) (F y) ≤ B_tot * dist x y ^ (α : ℝ) := fun x hx y hy hy2 ↦ by
    have hy_out : y ∉ closedBall x₀ R :=
      fun h ↦ hy2 (closedBall_subset_closedBall (by linarith) h)
    by_cases hx1 : x ∈ closedBall x₀ R
    · let z : Euc m := x₀ + (3 * R / 2) • EuclideanSpace.single 0 1
      have hz0 : z ∈ Hcl := by
        simp only [Hcl, mem_ofPred_eq, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀0,
          EuclideanSpace.single, PiLp.single_apply, ite_true]
        linarith
      have hdzx0 : dist z x₀ = 3 * R / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have h1 : ‖(EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) : Euc m)‖ = 1 := by simp
        rw [h1, mul_one]
      have hz2 : z ∈ closedBall x₀ (2 * R) := by rw [mem_closedBall, hdzx0]; linarith
      have hz_out : z ∉ closedBall x₀ R := by rw [mem_closedBall, hdzx0]; linarith
      have hxy : R < dist x y := by
        have hy' : 2 * R < dist y x₀ := not_le.1 (by rwa [mem_closedBall] at hy2)
        have hx' : dist x x₀ ≤ R := mem_closedBall.1 hx1
        linarith [dist_triangle y x x₀, dist_comm x y]
      have hxz : dist x z ≤ (5 / 2 : ℝ) * dist x y := by
        calc dist x z ≤ dist x x₀ + dist x₀ z := dist_triangle x x₀ z
          _ ≤ R + 3 * R / 2 := by rw [dist_comm x₀ z, hdzx0]; linarith [mem_closedBall.1 hx1]
          _ = (5 / 2 : ℝ) * R := by ring
          _ ≤ (5 / 2 : ℝ) * dist x y := by linarith
      rw [hsupp y hy hy_out, ← hsupp z hz0 hz_out]
      calc dist (F x) (F z) ≤ B_ball * dist x z ^ (α : ℝ) := hball x hx z ⟨hz2, hz0⟩
        _ ≤ B_ball * ((5 / 2 : ℝ) * dist x y) ^ (α : ℝ) := by gcongr
        _ = ((5 / 2 : ℝ) ^ (α : ℝ) * B_ball) * dist x y ^ (α : ℝ) := by
            rw [Real.mul_rpow (by norm_num) dist_nonneg]; ring
        _ ≤ B_tot * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_right hBtot (by positivity)
    · rw [hsupp x hx.2 hx1, hsupp y hy hy_out, dist_self]
      positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hBtot_nn]
  by_cases hx2 : x ∈ closedBall x₀ (2 * R)
  · by_cases hy2 : y ∈ closedBall x₀ (2 * R)
    · exact (hball x ⟨hx2, hx⟩ y ⟨hy2, hy⟩).trans
        (mul_le_mul_of_nonneg_right hBball_le1 (by positivity))
    · exact hmix x ⟨hx2, hx⟩ y hy hy2
  · by_cases hy2 : y ∈ closedBall x₀ (2 * R)
    · rw [dist_comm (F x), dist_comm x]
      exact hmix y ⟨hy2, hy⟩ x hx hx2
    · have hx_out : x ∉ closedBall x₀ R :=
        fun h ↦ hx2 (closedBall_subset_closedBall (by linarith) h)
      have hy_out : y ∉ closedBall x₀ R :=
        fun h ↦ hy2 (closedBall_subset_closedBall (by linarith) h)
      rw [hsupp x hx hx_out, hsupp y hy hy_out, dist_self]
      positivity

/-- `L²` norm bound for `D²(oddReflect (u - w₀))` on `thickening R (closedBall x₀ (2 * R))`. -/
private lemma eLpNorm_oddReflect_sub_le {m : ℕ} {x₀ : Euc m} {R Bw : ℝ}
    (hx₀0 : x₀ 0 = 0) (hR : 0 < R) (hBw : 0 ≤ Bw)
    {v w₀ : Euc m → ℝ}
    {u₂ v₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ}
    (hv2_eq_sub : ∀ z, v₂ z = u₂ z - fderiv ℝ (fderiv ℝ w₀) z)
    (hu2_c : ContinuousOn u₂ {z : Euc m | 0 ≤ z 0})
    (hv2_c : ContinuousOn v₂ {z : Euc m | 0 ≤ z 0})
    (hw0_cd : ContDiff ℝ 2 w₀)
    (hw0_b2 : ∀ z, ‖iteratedFDeriv ℝ 2 w₀ z‖ ≤ Bw)
    (hsupp : ∀ z : Euc m, 0 ≤ z 0 → z ∉ closedBall x₀ R → u₂ z = 0)
    (hvt_cd : ContDiff ℝ 2 (oddReflect v))
    (hvt_d2_pos : ∀ z, 0 ≤ z 0 → fderiv ℝ (fderiv ℝ (oddReflect v)) z = v₂ z)
    (hvt_d2_neg : ∀ z, z 0 < 0 → fderiv ℝ (fderiv ℝ (oddReflect v)) z =
      -conjBilinear (reflect0 m).toContinuousLinearMap (v₂ (reflect0 m z))) :
    (eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
        (volume.restrict (thickening R (closedBall x₀ (2 * R))))).toReal ≤
      2 * ((eLpNorm u₂ 2 (volume.restrict {z : Euc m | 0 < z 0})).toReal +
        (3 : ℝ) ^ (((m : ℝ) + 1) / 2) * R ^ (((m : ℝ) + 1) / 2) *
          (volume (closedBall (0 : Euc m) 1)).toReal ^ ((2 : ℝ)⁻¹) * Bw) := by
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  let Hneg : Set (Euc m) := {z | z 0 < 0}
  let B3 : Set (Euc m) := closedBall x₀ (3 * R)
  set d : ℝ := (m : ℝ) + 1
  set V1 : ℝ := (volume (closedBall (0 : Euc m) 1)).toReal ^ ((2 : ℝ)⁻¹)
  have hthick_sub : thickening R (closedBall x₀ (2 * R)) ⊆ B3 := fun z hz ↦ by
    rw [mem_thickening_iff] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle z w x₀]
  have hB3_sym : ∀ z, z ∈ B3 ↔ reflect0 m z ∈ B3 := fun z ↦ by
    simp only [B3, mem_closedBall]
    conv_rhs => rw [← reflect0_eq_self_of_zero hx₀0]
    rw [(reflect0 m).dist_map]
  have hvt_norm_le : ∀ z, ‖iteratedFDeriv ℝ 2 (oddReflect v) z‖ ≤
      (if 0 ≤ z 0 then ‖v₂ z‖ else ‖v₂ (reflect0 m z)‖) := fun z ↦ by
    rw [norm_iteratedFDeriv_two_eq_fderiv_fderiv]
    by_cases hz0 : 0 ≤ z 0
    · simp only [hz0, ↓reduceIte, hvt_d2_pos z hz0, le_refl]
    · simp only [hz0, ↓reduceIte, hvt_d2_neg z (not_le.1 hz0), norm_neg]
      have hRn : ‖(reflect0 m).toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
      calc ‖conjBilinear (reflect0 m).toContinuousLinearMap (v₂ (reflect0 m z))‖
          ≤ ‖(reflect0 m).toContinuousLinearMap‖ ^ 2 * ‖v₂ (reflect0 m z)‖ :=
            norm_conjBilinear_le _ _
        _ ≤ 1 ^ 2 * ‖v₂ (reflect0 m z)‖ := by gcongr
        _ = ‖v₂ (reflect0 m z)‖ := by ring
  have hmeas_pos : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous).measurableSet
  have hmeas_zero : volume {z : Euc m | z 0 = 0} = 0 := by
    have hsub : {z : Euc m | z 0 = 0} =
        ((LinearMap.ker (EuclideanSpace.proj (0 : Fin (m + 1))).toLinearMap :
          Submodule ℝ (Euc m)) : Set (Euc m)) := by ext z; simp
    rw [hsub]
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (0 : Fin (m + 1))).toLinearMap := by
      rw [htop]; exact Submodule.mem_top
    simp [EuclideanSpace.single] at hmem
  let g_pos : Euc m → ℝ := (B3 ∩ Hpos).indicator (fun z ↦ ‖v₂ z‖)
  let g_neg : Euc m → ℝ := (B3 ∩ Hneg).indicator (fun z ↦ ‖v₂ (reflect0 m z)‖)
  have hpt_ae : ∀ᵐ z ∂(volume.restrict B3),
      ‖iteratedFDeriv ℝ 2 (oddReflect v) z‖ ≤ g_pos z + g_neg z := by
    have hzero_ae : ∀ᵐ z : Euc m ∂volume, z 0 ≠ 0 := by
      rw [ae_iff]
      simpa using hmeas_zero
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae hzero_ae] with z hzB hz0
    refine (hvt_norm_le z).trans ?_
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have hn1 : z ∉ B3 ∩ Hpos := fun h ↦ not_lt.2 hlt.le h.2
      have hm2 : z ∈ B3 ∩ Hneg := ⟨hzB, hlt⟩
      simp only [not_le.2 hlt, ↓reduceIte, g_pos, g_neg, indicator_of_notMem hn1,
        indicator_of_mem hm2, zero_add, le_refl]
    · have hm1 : z ∈ B3 ∩ Hpos := ⟨hzB, hgt⟩
      have hn2 : z ∉ B3 ∩ Hneg := fun h ↦ not_lt.2 hgt.le h.2
      simp only [hgt.le, ↓reduceIte, g_pos, g_neg, indicator_of_mem hm1,
        indicator_of_notMem hn2, add_zero, le_refl]
  have hcomp_B3 : IsCompact (B3 ∩ Hcl) :=
    (isCompact_closedBall x₀ (3 * R)).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
  have hsub_B3_Hcl : B3 ∩ Hcl ⊆ {z : Euc m | 0 ≤ z 0} := fun _ hz ↦ hz.2
  have hsub_B3_pos : B3 ∩ Hpos ⊆ B3 ∩ Hcl :=
    fun z hz ↦ ⟨hz.1, le_of_lt (show 0 < z 0 from hz.2)⟩
  have hgpos_mem : MemLp g_pos 2 volume := by
    dsimp only [g_pos]
    rw [memLp_indicator_iff_restrict (measurableSet_closedBall.inter hmeas_pos).nullMeasurableSet]
    exact (hv2_c.norm.mono hsub_B3_Hcl).memLp_restrict_of_subset_isCompact hcomp_B3
      (measurableSet_closedBall.inter hmeas_pos) hsub_B3_pos 2
  have hgneg_eq : g_neg = g_pos ∘ reflect0 m := by
    funext z
    by_cases hz : z ∈ B3 ∩ Hneg
    · have hz_neg : z 0 < 0 := hz.2
      have hRz : reflect0 m z ∈ B3 ∩ Hpos :=
        ⟨(hB3_sym z).1 hz.1, show 0 < (reflect0 m z) 0 by rw [reflect0_apply_zero]; linarith⟩
      simp only [g_neg, g_pos, Function.comp_apply, indicator_of_mem hz, indicator_of_mem hRz]
    · have hRz : reflect0 m z ∉ B3 ∩ Hpos := fun h ↦ hz
        ⟨(hB3_sym z).2 h.1, show z 0 < 0 by
          have h2 : 0 < (reflect0 m z) 0 := h.2
          rw [reflect0_apply_zero] at h2
          linarith⟩
      simp only [g_neg, g_pos, Function.comp_apply, indicator_of_notMem hz, indicator_of_notMem hRz]
  have hRmp : MeasurePreserving (reflect0 m) volume volume := (reflect0 m).measurePreserving
  have hgneg_norm : eLpNorm g_neg 2 volume = eLpNorm g_pos 2 volume := by
    rw [hgneg_eq]
    exact eLpNorm_comp_measurePreserving hgpos_mem.aestronglyMeasurable hRmp
  have hstep1 : eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
        (volume.restrict (thickening R (closedBall x₀ (2 * R)))) ≤
      2 * eLpNorm g_pos 2 volume := by
    have hvt_aesm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (oddReflect v))
        (volume.restrict B3) :=
      (hvt_cd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    calc eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
            (volume.restrict (thickening R (closedBall x₀ (2 * R))))
        ≤ eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2 (volume.restrict B3) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hthick_sub le_rfl)
      _ ≤ eLpNorm (g_pos + g_neg) 2 (volume.restrict B3) :=
          eLpNorm_mono_ae hvt_aesm (hpt_ae.mono fun z hz ↦ by
            rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
              (indicator_nonneg (fun _ _ ↦ norm_nonneg _) z)
              (indicator_nonneg (fun _ _ ↦ norm_nonneg _) z))]
            exact hz)
      _ ≤ eLpNorm (g_pos + g_neg) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm g_pos 2 volume + eLpNorm g_neg 2 volume :=
          eLpNorm_add_le one_le_two
      _ = 2 * eLpNorm g_pos 2 volume := by rw [hgneg_norm, two_mul]
  have hu2_fin : eLpNorm u₂ 2 (volume.restrict Hpos) ≠ (∞ : ℝ≥0∞) := by
    have hcomp : IsCompact (closedBall x₀ R ∩ Hcl) :=
      (isCompact_closedBall x₀ R).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
    have hsub_R_Hcl : closedBall x₀ R ∩ Hcl ⊆ {z : Euc m | 0 ≤ z 0} := fun _ hz ↦ hz.2
    have hsub_R_pos : closedBall x₀ R ∩ Hpos ⊆ closedBall x₀ R ∩ Hcl :=
      fun z hz ↦ ⟨hz.1, le_of_lt (show 0 < z 0 from hz.2)⟩
    have hmem : MemLp u₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) :=
      (hu2_c.mono hsub_R_Hcl).memLp_restrict_of_subset_isCompact hcomp
        (measurableSet_closedBall.inter hmeas_pos) hsub_R_pos 2
    have heq : eLpNorm u₂ 2 (volume.restrict Hpos) =
        eLpNorm u₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hmeas_pos.nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict
          (measurableSet_closedBall.inter hmeas_pos).nullMeasurableSet]
      congr 1; funext z
      by_cases hz : z ∈ closedBall x₀ R ∩ Hpos
      · simp only [indicator_of_mem hz, indicator_of_mem hz.2]
      · rw [indicator_of_notMem hz]
        by_cases hz2 : z ∈ Hpos
        · rw [indicator_of_mem hz2]; exact hsupp z (le_of_lt hz2) (fun h ↦ hz ⟨h, hz2⟩)
        · rw [indicator_of_notMem hz2]
    rw [heq]; exact hmem.eLpNorm_ne_top
  have hvol_B3 : (volume B3).toReal ^ ((2 : ℝ)⁻¹) = (3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 := by
    have h1 : volume B3 =
        ENNReal.ofReal ((3 * R) ^ (m + 1)) * volume (closedBall (0 : Euc m) 1) := by
      simpa [B3, finrank_euclideanSpace_fin] using
        Measure.addHaar_closedBall' (volume : Measure (Euc m)) x₀ (by positivity : 0 ≤ 3 * R)
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    have h2 : ((3 * R) ^ (m + 1) : ℝ) ^ ((2 : ℝ)⁻¹) = (3 : ℝ) ^ (d / 2) * R ^ (d / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) hR.le]
      simp only [d, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    rw [h2]
  have hw0_L2 : (eLpNorm (fun z ↦ ‖fderiv ℝ (fderiv ℝ w₀) z‖) 2 (volume.restrict B3)).toReal ≤
      (3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 * Bw := by
    have hpt : ∀ z, ‖fderiv ℝ (fderiv ℝ w₀) z‖ ≤ Bw := fun z ↦ by
      rw [← norm_iteratedFDeriv_two_eq_fderiv_fderiv]; exact hw0_b2 z
    have hw0_aesm : AEStronglyMeasurable (fun z ↦ ‖fderiv ℝ (fderiv ℝ w₀) z‖)
        (volume.restrict B3) :=
      ((hw0_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).norm
        |>.aestronglyMeasurable
    have hle := eLpNorm_le_of_ae_bound (μ := volume.restrict B3) (p := 2) (C := Bw) hw0_aesm
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt z)
    have hmeas_lt : volume B3 ≠ (∞ : ℝ≥0∞) := measure_closedBall_lt_top.ne
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [hmeas_lt]) ENNReal.ofReal_ne_top)
      hle).trans_eq ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hBw, ENNReal.toReal_ofNat, hvol_B3]
  have hgpos_le : (eLpNorm g_pos 2 volume).toReal ≤
      (eLpNorm u₂ 2 (volume.restrict Hpos)).toReal +
        (3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 * Bw := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_closedBall.inter hmeas_pos).nullMeasurableSet]
    have hsub_pos_Hcl : B3 ∩ Hpos ⊆ {z : Euc m | 0 ≤ z 0} :=
      fun z hz ↦ le_of_lt (show 0 < z 0 from hz.2)
    have hu2_aesm : AEStronglyMeasurable u₂ (volume.restrict (B3 ∩ Hpos)) :=
      (hu2_c.mono hsub_pos_Hcl).aestronglyMeasurable (measurableSet_closedBall.inter hmeas_pos)
    have hv2_aesm : AEStronglyMeasurable (fun z ↦ ‖v₂ z‖) (volume.restrict (B3 ∩ Hpos)) :=
      (hv2_c.norm.mono hsub_pos_Hcl).aestronglyMeasurable
        (measurableSet_closedBall.inter hmeas_pos)
    have htri : eLpNorm (fun z ↦ ‖v₂ z‖) 2 (volume.restrict (B3 ∩ Hpos)) ≤
        eLpNorm (fun z ↦ ‖u₂ z‖) 2 (volume.restrict (B3 ∩ Hpos)) +
          eLpNorm (fun z ↦ ‖fderiv ℝ (fderiv ℝ w₀) z‖) 2 (volume.restrict (B3 ∩ Hpos)) := by
      refine (eLpNorm_mono_ae hv2_aesm (ae_of_all _ fun z ↦ ?_)).trans (eLpNorm_add_le one_le_two)
      rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hv2_eq_sub z]
      exact norm_sub_le _ _
    have hm1 : eLpNorm (fun z ↦ ‖u₂ z‖) 2 (volume.restrict (B3 ∩ Hpos)) ≤
        eLpNorm u₂ 2 (volume.restrict Hpos) := by
      rw [eLpNorm_norm u₂ hu2_aesm]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
    have hm2 : eLpNorm (fun z ↦ ‖fderiv ℝ (fderiv ℝ w₀) z‖) 2 (volume.restrict (B3 ∩ Hpos)) ≤
        eLpNorm (fun z ↦ ‖fderiv ℝ (fderiv ℝ w₀) z‖) 2 (volume.restrict B3) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    have hw0_fin :
        eLpNorm (fun z ↦ ‖fderiv ℝ (fderiv ℝ w₀) z‖) 2 (volume.restrict B3) ≠ (∞ : ℝ≥0∞) :=
      (((hw0_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).norm
        |>.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ (3 * R))
        measurableSet_closedBall subset_rfl 2).eLpNorm_ne_top
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu2_fin, hw0_fin⟩)
      (htri.trans (add_le_add hm1 hm2))).trans ?_
    rw [ENNReal.toReal_add hu2_fin hw0_fin]
    linarith [hw0_L2]
  have hfin_pos : (2 : ℝ≥0∞) * eLpNorm g_pos 2 volume ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by simp) hgpos_mem.eLpNorm_ne_top
  refine (ENNReal.toReal_mono hfin_pos hstep1).trans ?_
  rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left hgpos_le (by norm_num)

/-- **Compact-support half-space Poisson `C^{2,α}` estimate**: for `0 < α < 1`, there is `C > 0`
depending only on `m` and `α` such that every `u` which is `C²` on `{x 0 > 0}` with continuous
extensions `(u, u₁, u₂)` to `{x 0 ≥ 0}`, `u = 0` on `{x 0 = 0}`, `support u₂ ⊆ closedBall x₀ R`
(with `x₀ 0 = 0`, `R > 0`), and `Δu` `K`-Hölder on `{x 0 ≥ 0}` satisfies

`[u₂]_{α; {x 0 ≥ 0}} ≤ C * (K + R^{-(m+1)/2 - α} ‖u₂‖_{L²({x 0 > 0})})`. -/
theorem exists_holderOnWith_halfSpace_laplacian {m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} {K : ℝ≥0},
        x₀ 0 = 0 → 0 < R →
        ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
          {u₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
          {u₂ : EuclideanSpace ℝ (Fin (m + 1)) →
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
          ContDiffOn ℝ 2 u {z | 0 < z 0} →
          ContinuousOn u {z | 0 ≤ z 0} →
          ContinuousOn u₁ {z | 0 ≤ z 0} →
          ContinuousOn u₂ {z | 0 ≤ z 0} →
          (∀ z, 0 < z 0 → fderiv ℝ u z = u₁ z) →
          (∀ z, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z) →
          (∀ z, z 0 = 0 → u z = 0) →
          (∀ z, 0 ≤ z 0 → z ∉ closedBall x₀ R → u₂ z = 0) →
          HolderOnWith K α
            (fun z ↦ ∑ i : Fin (m + 1),
              u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
            {z | 0 ≤ z 0} →
          HolderOnWith
            (C * (K + R ^ (-(((m : ℝ) + 1) / 2 + α)) *
              (eLpNorm u₂ 2 (volume.restrict
                {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0})).toReal
            )).toNNReal
            α u₂ {z | 0 ≤ z 0} := by
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  obtain ⟨C₀, hC₀, hLap⟩ := exists_holderOnWith_iteratedFDeriv_two_of_laplacian (n := m) hα hα1
  obtain ⟨C₁, C₂, C₃, hCorr⟩ := exists_euclideanTangentialCorrector_bounds m
  set V1 : ℝ := (volume (closedBall (0 : Euc m) 1)).toReal ^ ((2 : ℝ)⁻¹)
  set d : ℝ := (m : ℝ) + 1
  set Cw : ℝ := (3 : ℝ) ^ (d / 2) * V1 * (C₂ : ℝ) * (2 : ℝ) ^ (α : ℝ)
  set C_ball : ℝ := C₀ * (2 * (1 + d * (C₃ : ℝ)) + 2 * Cw) + (C₃ : ℝ) + 2 * C₀
  set C_tot : ℝ := (5 / 2 : ℝ) ^ (α : ℝ) * C_ball + 1
  have hCtot : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot, fun {x₀ R K} hx₀0 hR {u u₁ u₂} hu hu_c hu1_c hu2_c hu1_eq hu2_eq
      hu_zero hsupp hf_hol ↦ ?_⟩
  let f : Euc m → ℝ := fun z ↦ ∑ i : Fin (m + 1),
    u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  -- Step 1: Bound `|f z| ≤ K * (2 R)^α` everywhere on `Hcl` using vanishing outside `B(x₀, R)`.
  have hf_bdd : ∀ z ∈ Hcl, |f z| ≤ (K : ℝ) * (2 * R) ^ (α : ℝ) := fun z hz ↦ by
    by_cases hzm : z ∈ closedBall x₀ R
    · have hle : ∀ ε : ℝ, 0 < ε → |f z| ≤ (K : ℝ) * (2 * R + ε) ^ (α : ℝ) := fun ε hε ↦ by
        let w : Euc m := x₀ + (R + ε) • EuclideanSpace.single 0 1
        have hw0 : 0 ≤ w 0 := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx₀0,
            EuclideanSpace.single, PiLp.single_apply, ite_true]
          linarith
        have hw_out : w ∉ closedBall x₀ R := by
          rw [mem_closedBall, not_le, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by linarith)]
          have h1 : ‖(EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) : Euc m)‖ = 1 := by simp
          rw [h1, mul_one]
          linarith
        have hfw : f w = 0 := by simp [f, hsupp w hw0 hw_out]
        have hdw : dist z w ≤ 2 * R + ε := by
          calc dist z w ≤ dist z x₀ + dist x₀ w := dist_triangle z x₀ w
            _ ≤ R + (R + ε) := by
                refine add_le_add (mem_closedBall.1 hzm) ?_
                rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (by linarith)]
                have h1 : ‖(EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) : Euc m)‖ = 1 := by
                  simp
                rw [h1, mul_one]
            _ = 2 * R + ε := by ring
        have hd : |f z - f w| ≤ (K : ℝ) * dist z w ^ (α : ℝ) := by
          simpa [f, Real.dist_eq] using hf_hol.dist_le hz hw0
        rw [hfw, sub_zero] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hdw α.coe_nonneg) K.coe_nonneg)
      have htend : Tendsto (fun ε : ℝ ↦ (K : ℝ) * (2 * R + ε) ^ (α : ℝ))
          (𝓝[>] 0) (𝓝 ((K : ℝ) * (2 * R + 0) ^ (α : ℝ))) :=
        (((continuous_const.add continuous_id).rpow_const
          (fun _ ↦ Or.inr α.coe_nonneg)).tendsto 0).const_mul (K : ℝ)
          |>.mono_left nhdsWithin_le_nhds
      rw [add_zero] at htend
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hle)
    · simp only [f, hsupp z hz hzm, zero_apply, Finset.sum_const_zero, abs_zero]
      positivity
  -- Step 2: Build the tangential corrector `w₀` for `g(y') = f(0, y')`.
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ f (splitFirstEquiv m (WithLp.toLp 2 (0, y)))
  have hg_bdd : ∀ y, |g y| ≤ (K : ℝ) * (2 * R) ^ (α : ℝ) := fun y ↦
    hf_bdd _ (by simp [Hcl, splitFirstEquiv_apply_zero])
  have hg_hol : HolderWith K α g :=
    holderOnWith_univ.1 (HolderOnWith.of_dist_le fun y₁ _ y₂ _ ↦ by
      have hm1 : splitFirstEquiv m (WithLp.toLp 2 (0, y₁)) ∈ Hcl := by
        simp [Hcl, splitFirstEquiv_apply_zero]
      have hm2 : splitFirstEquiv m (WithLp.toLp 2 (0, y₂)) ∈ Hcl := by
        simp [Hcl, splitFirstEquiv_apply_zero]
      have hd := hf_hol.dist_le hm1 hm2
      have hdist : dist (splitFirstEquiv m (WithLp.toLp 2 (0, y₁)))
          (splitFirstEquiv m (WithLp.toLp 2 (0, y₂))) = dist y₁ y₂ := by
        rw [(splitFirstEquiv m).dist_map, dist_eq_norm, dist_eq_norm]
        have hsub : (WithLp.toLp 2 (0, y₁) - WithLp.toLp 2 (0, y₂) :
            WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) = WithLp.toLp 2 (0, y₁ - y₂) := by
          apply WithLp.ofLp_injective 2
          ext <;> simp
        rw [hsub, WithLp.prod_norm_eq_of_L2]
        simp [Real.sqrt_sq (norm_nonneg _)]
      rwa [hdist] at hd)
  let w₀ : Euc m → ℝ := euclideanTangentialCorrector g
  obtain ⟨hw0_cd, hw0_zero, _, hw0_d2, _, _, hw0_b2, hw0_h2⟩ :=
    hCorr hα hα1.le (by positivity) hg_bdd hg_hol
  -- Step 3: Subtract `w₀` and odd-reflect `v = u - w₀` across `{z 0 = 0}`.
  let v : Euc m → ℝ := fun z ↦ u z - w₀ z
  let v₁ : Euc m → Euc m →L[ℝ] ℝ := fun z ↦ u₁ z - fderiv ℝ w₀ z
  let v₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun z ↦ u₂ z - fderiv ℝ (fderiv ℝ w₀) z
  have hv_cd : ContDiffOn ℝ 2 v Hpos := hu.sub hw0_cd.contDiffOn
  have hv_c : ContinuousOn v Hcl := hu_c.sub hw0_cd.continuous.continuousOn
  have hv1_c : ContinuousOn v₁ Hcl :=
    hu1_c.sub (hw0_cd.continuous_fderiv (by norm_num)).continuousOn
  have hv2_c : ContinuousOn v₂ Hcl :=
    hu2_c.sub ((hw0_cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
      |>.continuousOn)
  have hv1_eq : ∀ z, 0 < z 0 → fderiv ℝ v z = v₁ z := fun z hz ↦ by
    have h1 := ((hu.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous).mem_nhds hz))
    have h2 := hw0_cd.differentiable (by norm_num) z
    have hd : HasFDerivAt v (fderiv ℝ u z - fderiv ℝ w₀ z) z :=
      h1.hasFDerivAt.sub h2.hasFDerivAt
    rw [hd.fderiv, hu1_eq z hz]
  have hv2_eq : ∀ z, 0 < z 0 → fderiv ℝ (fderiv ℝ v) z = v₂ z := fun z hz ↦ by
    have hopen : IsOpen Hpos :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
    have hev : fderiv ℝ v =ᶠ[𝓝 z] fun y ↦ fderiv ℝ u y - fderiv ℝ w₀ y := by
      filter_upwards [hopen.mem_nhds hz] with y hy
      rw [hv1_eq y hy, hu1_eq y hy]
    have h1 := ((hu.fderiv_of_isOpen hopen (by norm_num)).differentiableOn one_ne_zero)
      |>.differentiableAt (hopen.mem_nhds hz)
    have h2 := (hw0_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
    have hd : HasFDerivAt (fun y ↦ fderiv ℝ u y - fderiv ℝ w₀ y)
        (fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ w₀) z) z :=
      h1.hasFDerivAt.sub h2.hasFDerivAt
    rw [hev.fderiv_eq, hd.fderiv, hu2_eq z hz]
  have hv_zero : ∀ z, z 0 = 0 → v z = 0 := fun z hz0 ↦ by
    dsimp only [v, w₀]
    rw [hu_zero z hz0, hw0_zero z hz0, sub_self]
  obtain ⟨_, htang2⟩ := tangential_deriv_eq_zero_of_eq_zero_on_hyperplane isOpen_univ
    (by simpa only [univ_inter] using hu) (by simpa only [univ_inter] using hu_c)
    (by simpa only [univ_inter] using hu1_c) (by simpa only [univ_inter] using hu2_c)
    (fun z _ hz ↦ hu1_eq z hz) (fun z _ hz ↦ hu2_eq z hz) (fun z _ hz ↦ hu_zero z hz)
  have hsingle_succ_zero : ∀ i : Fin m, (EuclideanSpace.single i.succ (1 : ℝ) : Euc m) 0 = 0 :=
    fun i ↦ by simp [EuclideanSpace.single, (Fin.succ_ne_zero i).symm]
  have hv2_norm_zero : ∀ z, z 0 = 0 →
      v₂ z (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := fun z hz0 ↦ by
    have hsum_eq : f z = u₂ z (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
      dsimp only [f]
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin m, u₂ z (EuclideanSpace.single i.succ 1)
          (EuclideanSpace.single i.succ 1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          htang2 z (mem_univ z) hz0 _ _ (hsingle_succ_zero i) (hsingle_succ_zero i)
      rw [htail, add_zero]
    have hsplit : splitFirstEquiv m (WithLp.toLp 2 (0, WithLp.toLp 2 fun k ↦ z k.succ)) = z := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [splitFirstEquiv_apply_zero, hz0]
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        simp [splitFirstEquiv_apply_succ]
    dsimp only [v₂, w₀]
    rw [sub_apply, sub_apply, hw0_d2 z hz0 0 0]
    simp only [and_self, ↓reduceIte, g, hsplit, hsum_eq, sub_self]
  obtain ⟨hvt_cd, _, hvt_d2_pos, hvt_d2_neg, hvt_lap⟩ := contDiffOn_two_oddReflect isOpen_univ
    (fun _ _ ↦ mem_univ _)
    (by simpa only [univ_inter] using hv_cd) (by simpa only [univ_inter] using hv_c)
    (by simpa only [univ_inter] using hv1_c) (by simpa only [univ_inter] using hv2_c)
    (fun z _ hz ↦ hv1_eq z hz) (fun z _ hz ↦ hv2_eq z hz)
    (fun z _ hz ↦ hv_zero z hz) (fun z _ hz ↦ hv2_norm_zero z hz)
  -- Step 4: Estimate `[Δ(oddReflect v)]_α` globally on `univ`.
  let fv : Euc m → ℝ := fun z ↦ ∑ i : Fin (m + 1),
    v₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  have hfv_zero : ∀ z, z 0 = 0 → fv z = 0 := fun z hz0 ↦ by
    dsimp only [fv]
    rw [Fin.sum_univ_succ, hv2_norm_zero z hz0, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [v₂, w₀]
    rw [sub_apply, sub_apply, hw0_d2 z hz0 i.succ i.succ]
    simp only [Fin.succ_ne_zero, and_self, ↓reduceIte, sub_zero]
    exact htang2 z (mem_univ z) hz0 _ _ (hsingle_succ_zero i) (hsingle_succ_zero i)
  have hΔw0_hol : HolderWith (((m + 1 : ℝ≥0) * (C₃ * K))) α (Δ w₀) :=
    holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ by
      rw [dist_eq_norm]
      calc ‖Δ w₀ x - Δ w₀ y‖
          ≤ (Module.finrank ℝ (Euc m) : ℝ) *
              ‖fderiv ℝ (fderiv ℝ w₀) x - fderiv ℝ (fderiv ℝ w₀) y‖ :=
            TauCeti.norm_laplacian_sub_laplacian_le w₀ x y
        _ = ((m + 1 : ℝ≥0) : ℝ) * dist (iteratedFDeriv ℝ 2 w₀ x) (iteratedFDeriv ℝ 2 w₀ y) := by
            rw [finrank_euclideanSpace_fin, dist_iteratedFDeriv_two_eq_fderiv_fderiv, dist_eq_norm]
            push_cast
            rfl
        _ ≤ ((m + 1 : ℝ≥0) : ℝ) * ((C₃ * K : ℝ≥0) * dist x y ^ (α : ℝ)) := by
            gcongr
            exact hw0_h2.dist_le x y
        _ = (((m + 1 : ℝ≥0) * (C₃ * K) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
            push_cast
            ring)
  have hfv_hol : HolderOnWith (K + (m + 1 : ℝ≥0) * (C₃ * K)) α fv Hcl := by
    have hfv_eq : ∀ z, fv z = f z - Δ w₀ z := fun z ↦ by
      have hd2 : DifferentiableAt ℝ (fderiv ℝ w₀) z :=
        (hw0_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) hd2]
      have hterm : ∀ i : Fin (m + 1),
          fderiv ℝ (fun y ↦ fderiv ℝ w₀ y (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) z
            (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
          fderiv ℝ (fderiv ℝ w₀) z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
        fun i ↦ by
          have hi := ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)).hasFDerivAt.comp z
            hd2.hasFDerivAt).fderiv
          have hi' := congrArg (fun L ↦ L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) hi
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply, EuclideanSpace.basisFun_apply] using hi'
      simp only [fv, f, v₂, sub_apply, Finset.sum_sub_distrib, hterm]
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [hfv_eq x, hfv_eq y, Real.dist_eq]
    have h1 := hf_hol.dist_le hx hy
    have h2 := hΔw0_hol.dist_le x y
    rw [Real.dist_eq] at h1 h2
    calc |(f x - Δ w₀ x) - (f y - Δ w₀ y)|
        = |(f x - f y) - (Δ w₀ x - Δ w₀ y)| := by ring_nf
      _ ≤ |f x - f y| + |Δ w₀ x - Δ w₀ y| := abs_sub _ _
      _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) +
            ((m + 1 : ℝ≥0) * (C₃ * K) : ℝ≥0) * dist x y ^ (α : ℝ) := add_le_add h1 h2
      _ = ((K + (m + 1 : ℝ≥0) * (C₃ * K) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast
          ring
  have hΔvt_hol : HolderOnWith (2 * (K + (m + 1 : ℝ≥0) * (C₃ * K))) α
      (Δ (oddReflect v)) (thickening R (closedBall x₀ (2 * R))) := by
    have hglobal := holderOnWith_oddReflect convex_univ (fun _ _ ↦ mem_univ _)
      (by simpa only [univ_inter] using hfv_hol) (fun z _ hz0 ↦ hfv_zero z hz0)
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [hvt_lap x (mem_univ x), hvt_lap y (mem_univ y)]
    exact hglobal.dist_le (mem_univ x) (mem_univ y)
  -- Step 5: Apply interior Poisson Schauder on `S = closedBall x₀ (2 R)` with radius `R`.
  have hS_lap := hLap isOpen_univ hvt_cd isBounded_closedBall hR (subset_univ _) hΔvt_hol
  -- Step 6: Bound `‖D²(oddReflect v)‖_{L²(thickening R (closedBall x₀ (2 R)))}`.
  have hv_L2_le : (eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
        (volume.restrict (thickening R (closedBall x₀ (2 * R))))).toReal ≤
      2 * ((eLpNorm u₂ 2 (volume.restrict Hpos)).toReal +
        (3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 * ((C₂ : ℝ) * ((K : ℝ) * (2 * R) ^ (α : ℝ)))) :=
    eLpNorm_oddReflect_sub_le hx₀0 hR (by positivity)
      (fun _ ↦ rfl) hu2_c hv2_c hw0_cd hw0_b2 hsupp (contDiffOn_univ.1 hvt_cd)
      (fun z hz ↦ hvt_d2_pos z (mem_univ z) hz) (fun z hz ↦ hvt_d2_neg z (mem_univ z) hz)
  -- Step 7: Combine `[D²(oddReflect v)]_{α; B(x₀, 2R)}` and `[D² w₀]_α` on `B(x₀, 2R)`.
  set M_L2 : ℝ := (eLpNorm u₂ 2 (volume.restrict Hpos)).toReal
  set B_ball : ℝ := C_ball * ((K : ℝ) + R ^ (-(d / 2 + α)) * M_L2)
  have hBball_nn : 0 ≤ B_ball := by positivity
  have hcancel : R ^ (-(d / 2 + α)) *
      ((3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 * ((C₂ : ℝ) * ((K : ℝ) * (2 * R) ^ (α : ℝ)))) =
      Cw * (K : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hR.le]
    have hpow : R ^ (-(d / 2 + α)) * R ^ (d / 2) * R ^ (α : ℝ) = 1 := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR]
      have : -(d / 2 + (α : ℝ)) + d / 2 + (α : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc R ^ (-(d / 2 + α)) *
          ((3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 *
            ((C₂ : ℝ) * ((K : ℝ) * (2 ^ (α : ℝ) * R ^ (α : ℝ)))))
        = (3 : ℝ) ^ (d / 2) * V1 * (C₂ : ℝ) * 2 ^ (α : ℝ) * (K : ℝ) *
            (R ^ (-(d / 2 + α)) * R ^ (d / 2) * R ^ (α : ℝ)) := by ring
      _ = Cw * (K : ℝ) := by rw [hpow, mul_one]
  have hu2_ball : ∀ x ∈ closedBall x₀ (2 * R) ∩ Hcl, ∀ y ∈ closedBall x₀ (2 * R) ∩ Hcl,
      dist (u₂ x) (u₂ y) ≤ B_ball * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    have hv_dist : dist (v₂ x) (v₂ y) =
        dist (iteratedFDeriv ℝ 2 (oddReflect v) x) (iteratedFDeriv ℝ 2 (oddReflect v) y) := by
      rw [dist_iteratedFDeriv_two_eq_fderiv_fderiv, hvt_d2_pos x (mem_univ x) hx.2,
        hvt_d2_pos y (mem_univ y) hy.2]
    have h1 := hS_lap.dist_le hx.1 hy.1
    rw [← hv_dist, Real.coe_toNNReal _ (by positivity)] at h1
    have h2 := hw0_h2.dist_le x y
    rw [dist_iteratedFDeriv_two_eq_fderiv_fderiv] at h2
    have htri : dist (u₂ x) (u₂ y) ≤ dist (v₂ x) (v₂ y) +
        dist (fderiv ℝ (fderiv ℝ w₀) x) (fderiv ℝ (fderiv ℝ w₀) y) := by
      simp only [dist_eq_norm]
      have heq : u₂ x - u₂ y =
          (v₂ x - v₂ y) + (fderiv ℝ (fderiv ℝ w₀) x - fderiv ℝ (fderiv ℝ w₀) y) := by
        simp only [v₂]
        abel
      rw [heq]
      exact norm_add_le _ _
    have hK_step : C₀ * (((2 * (K + (m + 1 : ℝ≥0) * (C₃ * K)) : ℝ≥0) : ℝ) +
          R ^ (-(d / 2 + α)) *
            (eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
              (volume.restrict (thickening R (closedBall x₀ (2 * R))))).toReal) +
        ((C₃ * K : ℝ≥0) : ℝ) ≤ B_ball := by
      have hterm1 : R ^ (-(d / 2 + α)) *
            (eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
              (volume.restrict (thickening R (closedBall x₀ (2 * R))))).toReal ≤
          2 * (R ^ (-(d / 2 + α)) * M_L2 + Cw * (K : ℝ)) := by
        calc _ ≤ R ^ (-(d / 2 + α)) * (2 * (M_L2 +
              (3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 *
                ((C₂ : ℝ) * ((K : ℝ) * (2 * R) ^ (α : ℝ))))) :=
                mul_le_mul_of_nonneg_left hv_L2_le (by positivity)
          _ = 2 * (R ^ (-(d / 2 + α)) * M_L2 + R ^ (-(d / 2 + α)) *
              ((3 : ℝ) ^ (d / 2) * R ^ (d / 2) * V1 *
                ((C₂ : ℝ) * ((K : ℝ) * (2 * R) ^ (α : ℝ))))) := by
                ring
          _ = 2 * (R ^ (-(d / 2 + α)) * M_L2 + Cw * (K : ℝ)) := by rw [hcancel]
      have hpush : ((2 * (K + (m + 1 : ℝ≥0) * (C₃ * K)) : ℝ≥0) : ℝ) =
          2 * (1 + d * (C₃ : ℝ)) * (K : ℝ) := by
        dsimp only [d]
        push_cast
        ring
      rw [hpush, NNReal.coe_mul]
      calc C₀ * (2 * (1 + d * (C₃ : ℝ)) * (K : ℝ) + R ^ (-(d / 2 + α)) *
              (eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
                (volume.restrict (thickening R (closedBall x₀ (2 * R))))).toReal) +
            (C₃ : ℝ) * (K : ℝ)
          ≤ C₀ * (2 * (1 + d * (C₃ : ℝ)) * (K : ℝ) +
              2 * (R ^ (-(d / 2 + α)) * M_L2 + Cw * (K : ℝ))) + (C₃ : ℝ) * (K : ℝ) := by gcongr
        _ = (C₀ * (2 * (1 + d * (C₃ : ℝ)) + 2 * Cw) + (C₃ : ℝ)) * (K : ℝ) +
              (2 * C₀) * (R ^ (-(d / 2 + α)) * M_L2) := by ring
        _ ≤ B_ball := by
            dsimp only [B_ball, C_ball]
            have h1' : 0 ≤ (2 * C₀) * (K : ℝ) := by positivity
            have h2' : 0 ≤ (C₀ * (2 * (1 + d * (C₃ : ℝ)) + 2 * Cw) + (C₃ : ℝ)) *
                (R ^ (-(d / 2 + α)) * M_L2) := by positivity
            linarith
    calc dist (u₂ x) (u₂ y)
        ≤ dist (v₂ x) (v₂ y) + dist (fderiv ℝ (fderiv ℝ w₀) x) (fderiv ℝ (fderiv ℝ w₀) y) := htri
      _ ≤ (C₀ * (((2 * (K + (m + 1 : ℝ≥0) * (C₃ * K)) : ℝ≥0) : ℝ) +
              R ^ (-(d / 2 + α)) *
                (eLpNorm (iteratedFDeriv ℝ 2 (oddReflect v)) 2
                  (volume.restrict (thickening R (closedBall x₀ (2 * R))))).toReal) +
            ((C₃ * K : ℝ≥0) : ℝ)) * dist x y ^ (α : ℝ) := by
          rw [add_mul]
          exact add_le_add h1 h2
      _ ≤ B_ball * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hK_step (by positivity)
  -- Step 8: Upgrade from `closedBall x₀ (2 R) ∩ Hcl` to all of `Hcl` using `support u₂ ⊆ B(x₀, R)`.
  have hBball_le : (5 / 2 : ℝ) ^ (α : ℝ) * B_ball ≤
      C_tot * ((K : ℝ) + R ^ (-(d / 2 + α)) * M_L2) := by
    dsimp only [B_ball, C_tot]
    have hnn : 0 ≤ (K : ℝ) + R ^ (-(d / 2 + α)) * M_L2 := by positivity
    nlinarith
  exact holderOnWith_halfSpace_of_closedBall_two_mul hx₀0 hR hBball_nn hBball_le hsupp hu2_ball

/-- Half-space-preserving linear change of variables turning a constant elliptic operator into
the Laplacian, preserving `{x 0 > 0}`, `{x 0 ≥ 0}`, and `{x 0 = 0}`. -/
theorem exists_continuousLinearEquiv_halfSpace {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ),
      0 < c ∧
      (∀ y, e y 0 = c * y 0) ∧
      (∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖) ∧
      (∀ y, ‖e y‖ ≤ √Lam * ‖y‖) ∧
      (∀ B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ,
        (∀ a b, B a b = B b a) →
        ∑ k : Fin (m + 1), B (e (EuclideanSpace.single k 1)) (e (EuclideanSpace.single k 1)) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            A i j • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let S := coefficientSymmetricPart A
  let SL : Euc m →L[ℝ] Euc m := (Matrix.toEuclideanLin S).toContinuousLinearMap
  have hS_sym : Sᵀ = S := coefficientSymmetricPart_isSymm A
  have hSL_inner : ∀ ξ η : Euc m, ⟪SL ξ, η⟫_ℝ = matrixBilinearForm S η ξ := fun ξ η ↦ by
    simp only [SL, LinearMap.coe_toContinuousLinearMap', matrixBilinearForm_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      star_trivial]
  have hSL_sym : (SL : Euc m →ₗ[ℝ] Euc m).IsSymmetric := fun ξ η ↦ by
    rw [ContinuousLinearMap.coe_coe, real_inner_comm (SL η) ξ, hSL_inner, hSL_inner,
      matrixBilinearForm_apply, matrixBilinearForm_apply, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, hS_sym, dotProduct_comm]
  have hSL_quad : ∀ ξ : Euc m, ⟪SL ξ, ξ⟫_ℝ = A.toQuadraticForm' ξ := fun ξ ↦ by
    rw [hSL_inner, ← toQuadraticForm'_coefficientSymmetricPart A ξ, matrixBilinearForm_self]
  have hLam : 0 < Lam :=
    hlam.trans_le (by simpa using (hA (EuclideanSpace.single 0 1)).trans (hA' _))
  obtain ⟨e, he_fac, ⟨c, hc, he_adj0⟩, he_inv⟩ :=
    SL.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric hSL_sym hlam
      (fun ξ ↦ (hSL_quad ξ).symm ▸ hA ξ) (ν := EuclideanSpace.single 0 1)
  have he_adj_norm : ∀ w : Euc m, ‖(e : Euc m →L[ℝ] Euc m).adjoint w‖ ≤ √Lam * ‖w‖ := fun w ↦ by
    have hsq : ‖(e : Euc m →L[ℝ] Euc m).adjoint w‖ ^ 2 ≤ (√Lam * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLam.le, ← real_inner_self_eq_norm_sq,
        ContinuousLinearMap.adjoint_inner_right]
      have h1 : (e : Euc m →L[ℝ] Euc m) ((e : Euc m →L[ℝ] Euc m).adjoint w) = SL w := by
        simpa using congrArg (fun L : Euc m →L[ℝ] Euc m ↦ L w) he_fac
      rw [h1, hSL_quad]
      exact hA' w
    exact le_of_sq_le_sq hsq (by positivity)
  have he_norm : ∀ y : Euc m, ‖e y‖ ≤ √Lam * ‖y‖ := fun y ↦ by
    by_cases hy : e y = 0
    · rw [hy, norm_zero]
      positivity
    · have hpos : 0 < ‖e y‖ := norm_pos_iff.2 hy
      have hsq : ‖e y‖ ^ 2 ≤ ‖y‖ * (√Lam * ‖e y‖) := by
        calc ‖e y‖ ^ 2 = ⟪(e : Euc m →L[ℝ] Euc m) y, e y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪y, (e : Euc m →L[ℝ] Euc m).adjoint (e y)⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ ≤ ‖y‖ * ‖(e : Euc m →L[ℝ] Euc m).adjoint (e y)‖ := real_inner_le_norm _ _
          _ ≤ ‖y‖ * (√Lam * ‖e y‖) := mul_le_mul_of_nonneg_left (he_adj_norm (e y)) (norm_nonneg _)
      nlinarith
  have he_zero : ∀ y : Euc m, e y 0 = c * y 0 := fun y ↦ by
    have h1 : e y 0 = ⟪(e : Euc m →L[ℝ] Euc m) y, EuclideanSpace.single 0 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right, he_adj0, inner_smul_right,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨e, c, hc, he_zero, he_inv, he_norm, fun B hB_sym ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hT_mul : ∀ i j : Fin (m + 1),
      ∑ k : Fin (m + 1), (e (b k) i) * (e (b k) j) = S i j := fun i j ↦ by
    have hcoef : ∀ k r : Fin (m + 1),
        e (b k) r = ⟪b k, (e : Euc m →L[ℝ] Euc m).adjoint (b r)⟫_ℝ := fun k r ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    calc ∑ k : Fin (m + 1), e (b k) i * e (b k) j
        = ∑ k : Fin (m + 1), ⟪(e : Euc m →L[ℝ] Euc m).adjoint (b i), b k⟫_ℝ *
            ⟪b k, (e : Euc m →L[ℝ] Euc m).adjoint (b j)⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hcoef k i, hcoef k j, real_inner_comm]
      _ = ⟪(e : Euc m →L[ℝ] Euc m).adjoint (b i), (e : Euc m →L[ℝ] Euc m).adjoint (b j)⟫_ℝ :=
          b.sum_inner_mul_inner _ _
      _ = ⟪(e : Euc m →L[ℝ] Euc m) ((e : Euc m →L[ℝ] Euc m).adjoint (b i)), b j⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right (e : Euc m →L[ℝ] Euc m) _ _
      _ = ⟪SL (b i), b j⟫_ℝ := by
          have h1 := congrArg (fun L : Euc m →L[ℝ] Euc m ↦ L (b i)) he_fac
          simpa using congrArg (fun v ↦ ⟪v, b j⟫_ℝ) h1
      _ = S i j := by
          rw [hSL_inner, matrixBilinearForm_apply]
          have hji : S j i = S i j := congrFun (congrFun hS_sym i) j
          simpa [b, EuclideanSpace.basisFun_apply, Matrix.mulVec_single,
            EuclideanSpace.single] using hji
  have hcol : ∀ k : Fin (m + 1),
      e (b k) = ∑ i : Fin (m + 1), e (b k) i • b i := fun k ↦ by
    ext r
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply]
  calc ∑ k : Fin (m + 1), B (e (EuclideanSpace.single k 1)) (e (EuclideanSpace.single k 1))
      = ∑ k : Fin (m + 1), B (∑ i, e (b k) i • b i) (∑ j, e (b k) j • b j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← EuclideanSpace.basisFun_apply, ← hcol k]
    _ = ∑ k, ∑ i, ∑ j, (e (b k) i * e (b k) j) • B (b i) (b j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, hB_sym (b j) (b i)]
    _ = ∑ i, ∑ j, (∑ k, e (b k) i * e (b k) j) • B (b i) (b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_smul]
    _ = ∑ i, ∑ j, S i j • B (b i) (b j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hT_mul i j]
    _ = ∑ i, ∑ j, A i j • B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        simp only [S, coefficientSymmetricPart_apply, b, EuclideanSpace.basisFun_apply,
          div_eq_mul_inv, add_mul, add_smul, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j ↦ (A j i * 2⁻¹) •
          B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hB_sym (EuclideanSpace.single j 1), ← add_smul]
        ring_nf

/-- **Compact-support constant-coefficient half-space `C^{2,α}` estimate**: for `0 < α < 1`, there
is `C > 0` depending only on `m` and `α` such that for any constant elliptic matrix `A` with
`λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` (`λ > 0`) and any `C²` function `u` on `{x 0 > 0}` with continuous
extensions `(u, u₁, u₂)` to `{x 0 ≥ 0}`, `u = 0` on `{x 0 = 0}`, and `support u₂ ⊆ closedBall x₀ R`
(`x₀ 0 = 0`, `R > 0`),

`[u₂]_{α; {x 0 ≥ 0}} ≤ C * (Λ / λ) * (K / λ + R^{-(m+1)/2 - α} ‖u₂‖_{L²({x 0 > 0})})`. -/
theorem exists_holderOnWith_halfSpace_constCoeff {m : ℕ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ},
        0 < lam →
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} {K : ℝ≥0},
          x₀ 0 = 0 → 0 < R →
          ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
            {u₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
            {u₂ : EuclideanSpace ℝ (Fin (m + 1)) →
              EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
            ContDiffOn ℝ 2 u {z | 0 < z 0} →
            ContinuousOn u {z | 0 ≤ z 0} →
            ContinuousOn u₁ {z | 0 ≤ z 0} →
            ContinuousOn u₂ {z | 0 ≤ z 0} →
            (∀ z, 0 < z 0 → fderiv ℝ u z = u₁ z) →
            (∀ z, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z) →
            (∀ z, z 0 = 0 → u z = 0) →
            (∀ z, 0 ≤ z 0 → z ∉ closedBall x₀ R → u₂ z = 0) →
            HolderOnWith K α
              (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                A i j • u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
              {z | 0 ≤ z 0} →
            HolderOnWith
              (C * (Lam / lam) * ((K : ℝ) / lam + R ^ (-(((m : ℝ) + 1) / 2 + α)) *
                (eLpNorm u₂ 2 (volume.restrict
                  {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0})).toReal)).toNNReal
              α u₂ {z | 0 ≤ z 0} := by
  let Hpos : Set (Euc m) := {z | 0 < z 0}
  let Hcl : Set (Euc m) := {z | 0 ≤ z 0}
  obtain ⟨C₀, hC₀, hLap⟩ := exists_holderOnWith_halfSpace_laplacian (m := m) hα hα1
  refine ⟨C₀, hC₀, fun {A lam Lam} hlam hA hA' {x₀ R K} hx₀0 hR {u u₁ u₂} hu hu_c hu1_c hu2_c
      hu1_eq hu2_eq hu_zero hsupp hK ↦ ?_⟩
  have hlamLam : lam ≤ Lam := by
    simpa using (hA (EuclideanSpace.single 0 1)).trans (hA' _)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨e, c, hc, he0, he_inv, he_norm, he_bil⟩ :=
    exists_continuousLinearEquiv_halfSpace hlam hA hA'
  let eL : Euc m →L[ℝ] Euc m := (e : Euc m →L[ℝ] Euc m)
  let eiL : Euc m →L[ℝ] Euc m := (e.symm : Euc m →L[ℝ] Euc m)
  let v : Euc m → ℝ := u ∘ e
  let v₁ : Euc m → Euc m →L[ℝ] ℝ := fun y ↦ (u₁ (e y)).comp eL
  let v₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun y ↦ conjBilinear eL (u₂ (e y))
  let y₀ : Euc m := e.symm x₀
  let R₁ : ℝ := R / √lam
  have hR₁ : 0 < R₁ := by positivity
  have hy₀0 : y₀ 0 = 0 := by
    have h := he0 y₀
    rw [e.apply_symm_apply, hx₀0] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hc.ne'
  have he_maps_pos : MapsTo e Hpos Hpos := fun y hy ↦ by
    simp only [Hpos, mem_ofPred_eq, he0]
    exact mul_pos hc hy
  have he_maps_cl : MapsTo e Hcl Hcl := fun y hy ↦ by
    simp only [Hcl, mem_ofPred_eq, he0]
    exact mul_nonneg hc.le hy
  have hpre_pos : e ⁻¹' Hpos = Hpos := by
    ext y
    simp only [mem_preimage, Hpos, mem_ofPred_eq, he0, mul_pos_iff_of_pos_left hc]
  have hv_cd : ContDiffOn ℝ 2 v Hpos :=
    hu.comp eL.contDiff.contDiffOn he_maps_pos
  have hv_c : ContinuousOn v Hcl := hu_c.comp e.continuous.continuousOn he_maps_cl
  have hv1_c : ContinuousOn v₁ Hcl :=
    ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) ℝ).flip eL).continuous.comp_continuousOn
      (hu1_c.comp e.continuous.continuousOn he_maps_cl)
  have hv2_c : ContinuousOn v₂ Hcl :=
    (conjBilinear eL).continuous.comp_continuousOn
      (hu2_c.comp e.continuous.continuousOn he_maps_cl)
  have hopen_pos : IsOpen Hpos :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
  have hv1_eq : ∀ y, 0 < y 0 → fderiv ℝ v y = v₁ y := fun y hy ↦ by
    have h1 := ((hu.differentiableOn (by norm_num)).differentiableAt
      (hopen_pos.mem_nhds (he_maps_pos hy))).hasFDerivAt
    rw [hu1_eq (e y) (he_maps_pos hy)] at h1
    exact (h1.comp y eL.hasFDerivAt).fderiv
  have hv2_eq : ∀ y, 0 < y 0 → fderiv ℝ (fderiv ℝ v) y = v₂ y := fun y hy ↦ by
    have hev : fderiv ℝ v =ᶠ[𝓝 y]
        fun z ↦ ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) ℝ).flip eL) (u₁ (e z)) := by
      filter_upwards [hopen_pos.mem_nhds hy] with z hz
      exact hv1_eq z hz
    have hu1_d : HasFDerivAt u₁ (u₂ (e y)) (e y) := by
      have hfd : HasFDerivAt (fderiv ℝ u) (u₂ (e y)) (e y) := by
        rw [← hu2_eq (e y) (he_maps_pos hy)]
        exact (((hu.fderiv_of_isOpen hopen_pos (by norm_num)).differentiableOn one_ne_zero)
          |>.differentiableAt (hopen_pos.mem_nhds (he_maps_pos hy))).hasFDerivAt
      have hev' : u₁ =ᶠ[𝓝 (e y)] fderiv ℝ u := by
        filter_upwards [hopen_pos.mem_nhds (he_maps_pos hy)] with z hz
        exact (hu1_eq z hz).symm
      exact hfd.congr_of_eventuallyEq hev'
    have hcomp := (((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) ℝ).flip eL).hasFDerivAt.comp y
      (hu1_d.comp y eL.hasFDerivAt))
    rw [hev.fderiv_eq]
    change fderiv ℝ (⇑((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) ℝ).flip eL) ∘ u₁ ∘ ⇑e) y =
      v₂ y
    rw [hcomp.fderiv]
    apply ContinuousLinearMap.ext; intro a
    apply ContinuousLinearMap.ext; intro b
    simp [v₂, conjBilinear_apply]
  have hv_zero : ∀ y, y 0 = 0 → v y = 0 := fun y hy0 ↦
    hu_zero (e y) (by rw [he0, hy0, mul_zero])
  have hv_supp : ∀ y, 0 ≤ y 0 → y ∉ closedBall y₀ R₁ → v₂ y = 0 := fun y hy0 hout ↦ by
    have hex_out : e y ∉ closedBall x₀ R := fun hmem ↦ hout (by
      rw [mem_closedBall, dist_eq_norm] at hmem ⊢
      have h1 : y - y₀ = e.symm (e y - x₀) := by simp [y₀]
      rw [h1]
      calc ‖e.symm (e y - x₀)‖ ≤ (√lam)⁻¹ * ‖e y - x₀‖ := he_inv _
        _ ≤ (√lam)⁻¹ * R := mul_le_mul_of_nonneg_left hmem (by positivity)
        _ = R₁ := by ring)
    simp [v₂, hsupp (e y) (he_maps_cl hy0) hex_out]
  -- Symmetry of `u₂` on `Hcl` (by continuity from `Hpos`).
  have hu2_sym : ∀ x ∈ Hcl, ∀ a b : Euc m, u₂ x a b = u₂ x b a := fun x hx a b ↦ by
    have hpos_sym : ∀ z ∈ Hpos, u₂ z a b = u₂ z b a := fun z hz ↦ by
      rw [← hu2_eq z hz]
      exact (hu.contDiffAt (hopen_pos.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) a b
    have htend : Tendsto (fun t : ℝ ↦ x + t • EuclideanSpace.single 0 1) (𝓝[>] 0) (𝓝 x) := by
      have hc' : Continuous (fun t : ℝ ↦ x + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) :=
        by fun_prop
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmem_cl : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • EuclideanSpace.single 0 1 ∈ Hcl :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simp only [Hcl, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, ite_true]
        linarith [show (0 : ℝ) ≤ x 0 from hx, show (0 : ℝ) < t from ht]
    have hmem_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • EuclideanSpace.single 0 1 ∈ Hpos :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        simp only [Hpos, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, ite_true]
        linarith [show (0 : ℝ) ≤ x 0 from hx, show (0 : ℝ) < t from ht]
    have htend_cl : Tendsto (fun t : ℝ ↦ x + t • EuclideanSpace.single 0 1)
        (𝓝[>] 0) (𝓝[Hcl] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend hmem_cl
    have ht1 : Tendsto (fun t : ℝ ↦ u₂ (x + t • EuclideanSpace.single 0 1) a b)
        (𝓝[>] 0) (𝓝 (u₂ x a b)) :=
      (((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
        (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) a).continuous).tendsto (u₂ x)).comp
        ((hu2_c x hx).tendsto.comp htend_cl)
    have ht2 : Tendsto (fun t : ℝ ↦ u₂ (x + t • EuclideanSpace.single 0 1) b a)
        (𝓝[>] 0) (𝓝 (u₂ x b a)) :=
      (((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp
        (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) b).continuous).tendsto (u₂ x)).comp
        ((hu2_c x hx).tendsto.comp htend_cl)
    exact tendsto_nhds_unique ht1 (ht2.congr' (hmem_pos.mono fun t ht ↦ (hpos_sym _ ht).symm))
  -- Hölder bound on `∑ k, v₂ y e_k e_k = (L_A u)(e y)`.
  have hv_lap_hol : HolderOnWith (K * (Lam ^ ((α : ℝ) / 2)).toNNReal) α
      (fun y ↦ ∑ k : Fin (m + 1),
        v₂ y (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) Hcl := by
    refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have heq1 := he_bil (u₂ (e y₁)) (hu2_sym (e y₁) (he_maps_cl hy₁))
    have heq2 := he_bil (u₂ (e y₂)) (hu2_sym (e y₂) (he_maps_cl hy₂))
    simp only [v₂, conjBilinear_apply]
    change dist (∑ k, u₂ (e y₁) (e (EuclideanSpace.single k 1)) (e (EuclideanSpace.single k 1)))
        (∑ k, u₂ (e y₂) (e (EuclideanSpace.single k 1)) (e (EuclideanSpace.single k 1))) ≤ _
    rw [heq1, heq2]
    have hd := hK.dist_le (he_maps_cl hy₁) (he_maps_cl hy₂)
    have hde : dist (e y₁) (e y₂) ≤ √Lam * dist y₁ y₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact he_norm (y₁ - y₂)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    calc _ ≤ (K : ℝ) * (√Lam * dist y₁ y₂) ^ (α : ℝ) :=
          hd.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hde α.coe_nonneg) K.coe_nonneg)
      _ = (K : ℝ) * Lam ^ ((α : ℝ) / 2) * dist y₁ y₂ ^ (α : ℝ) := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) dist_nonneg, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hLam.le]
          ring_nf
  have hv_hol := hLap hy₀0 hR₁ hv_cd hv_c hv1_c hv2_c hv1_eq hv2_eq hv_zero hv_supp hv_lap_hol
  -- Change of variables for `‖v₂‖_{L²(Hpos)}`.
  have heL_norm : ‖eL‖ ≤ √Lam := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) he_norm
  have heiL_norm : ‖eiL‖ ≤ (√lam)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) he_inv
  have hdet : |(LinearMap.det (e : Euc m →ₗ[ℝ] Euc m))⁻¹| ≤ lam ^ (-(((m : ℝ) + 1) / 2)) := by
    have hsub : (e.symm : Euc m →ₗ[ℝ] Euc m) '' closedBall (0 : Euc m) 1 ⊆
        closedBall (0 : Euc m) (√lam)⁻¹ := fun y hy ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (he_inv x).trans (mul_le_of_le_one_right (by positivity) hx)
    have hvol_le : volume ((e.symm : Euc m →ₗ[ℝ] Euc m) '' closedBall (0 : Euc m) 1) ≤
        volume (closedBall (0 : Euc m) (√lam)⁻¹) := measure_mono hsub
    rw [Measure.addHaar_image_linearMap] at hvol_le
    have hvol_rhs : volume (closedBall (0 : Euc m) (√lam)⁻¹) =
        ENNReal.ofReal (((√lam)⁻¹) ^ (m + 1)) * volume (closedBall (0 : Euc m) 1) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.addHaar_closedBall' (volume : Measure (Euc m)) (0 : Euc m)
          (by positivity : 0 ≤ (√lam)⁻¹)
    rw [hvol_rhs] at hvol_le
    have hvb_pos : 0 < (volume (closedBall (0 : Euc m) 1)).toReal :=
      ENNReal.toReal_pos (measure_closedBall_pos volume (0 : Euc m) zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    have hdet_le : |LinearMap.det (e.symm : Euc m →ₗ[ℝ] Euc m)| ≤ ((√lam)⁻¹) ^ (m + 1) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) hvol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact le_of_mul_le_mul_right h1 hvb_pos
    have hdet_inv : LinearMap.det (e.symm : Euc m →ₗ[ℝ] Euc m) =
        (LinearMap.det (e : Euc m →ₗ[ℝ] Euc m))⁻¹ := by
      have hmul : LinearMap.det (e : Euc m →ₗ[ℝ] Euc m) *
          LinearMap.det (e.symm : Euc m →ₗ[ℝ] Euc m) = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp :
            (e : Euc m →ₗ[ℝ] Euc m).comp (e.symm : Euc m →ₗ[ℝ] Euc m) = LinearMap.id := by
          ext x; simp
        rw [hcomp, LinearMap.det_id]
      exact eq_inv_of_mul_eq_one_right hmul
    rw [← hdet_inv]
    refine hdet_le.trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    push_cast
    ring_nf
  have hv2_L2 : (eLpNorm v₂ 2 (volume.restrict Hpos)).toReal ≤
      Lam * lam ^ (-(((m : ℝ) + 1) / 4)) * (eLpNorm u₂ 2 (volume.restrict Hpos)).toReal := by
    have hu2_fin : eLpNorm u₂ 2 (volume.restrict Hpos) ≠ (∞ : ℝ≥0∞) := by
      have hmeas_pos : MeasurableSet Hpos := hopen_pos.measurableSet
      have hcomp : IsCompact (closedBall x₀ R ∩ Hcl) :=
        (isCompact_closedBall x₀ R).inter_right
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
      have hsub_cl : closedBall x₀ R ∩ Hpos ⊆ closedBall x₀ R ∩ Hcl :=
        fun z hz ↦ ⟨hz.1, le_of_lt (show 0 < z 0 from hz.2)⟩
      have hmem : MemLp u₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) :=
        (hu2_c.mono (fun z (hz : z ∈ closedBall x₀ R ∩ Hcl) ↦ hz.2))
          |>.memLp_restrict_of_subset_isCompact hcomp
            (measurableSet_closedBall.inter hmeas_pos) hsub_cl 2
      have heq : eLpNorm u₂ 2 (volume.restrict Hpos) =
          eLpNorm u₂ 2 (volume.restrict (closedBall x₀ R ∩ Hpos)) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hmeas_pos.nullMeasurableSet,
          ← eLpNorm_indicator_eq_eLpNorm_restrict
            (measurableSet_closedBall.inter hmeas_pos).nullMeasurableSet]
        congr 1; funext z
        by_cases hz : z ∈ closedBall x₀ R ∩ Hpos
        · simp [indicator_of_mem hz, indicator_of_mem hz.2]
        · rw [indicator_of_notMem hz]
          by_cases hz2 : z ∈ Hpos
          · rw [indicator_of_mem hz2]; exact hsupp z (le_of_lt hz2) (fun h ↦ hz ⟨h, hz2⟩)
          · rw [indicator_of_notMem hz2]
      rw [heq]; exact hmem.eLpNorm_ne_top
    have hpt : ∀ y, ‖v₂ y‖ ≤ Lam * ‖u₂ (e y)‖ := fun y ↦ by
      calc ‖v₂ y‖ ≤ ‖eL‖ ^ 2 * ‖u₂ (e y)‖ := norm_conjBilinear_le eL (u₂ (e y))
        _ ≤ √Lam ^ 2 * ‖u₂ (e y)‖ := by gcongr
        _ = Lam * ‖u₂ (e y)‖ := by rw [Real.sq_sqrt hLam.le]
    have hsub_pos_cl : Hpos ⊆ Hcl := fun z hz ↦ le_of_lt (show 0 < z 0 from hz)
    have hmeas : AEStronglyMeasurable v₂ (volume.restrict Hpos) :=
      (hv2_c.mono hsub_pos_cl).aestronglyMeasurable hopen_pos.measurableSet
    have hle1 : eLpNorm v₂ 2 (volume.restrict Hpos) ≤
        ENNReal.ofReal Lam * eLpNorm (u₂ ∘ e) 2 (volume.restrict (e ⁻¹' Hpos)) := by
      rw [hpre_pos]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (ae_of_all _ hpt) 2
    rw [Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage] at hle1
    have hle2 : eLpNorm v₂ 2 (volume.restrict Hpos) ≤
        ENNReal.ofReal (Lam * lam ^ (-(((m : ℝ) + 1) / 4))) *
          eLpNorm u₂ 2 (volume.restrict Hpos) := by
      refine hle1.trans ?_
      rw [ENNReal.ofReal_mul hLam.le, mul_assoc]
      gcongr
      rw [show (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _) hdet
        (by positivity)).trans_eq ?_)
      rw [← Real.rpow_mul hlam.le]
      ring_nf
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu2_fin) hle2).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- Transfer the Hölder bound from `v₂` back to `u₂` via `e.symm`.
  refine HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hu2_rec : ∀ x, u₂ x = conjBilinear eiL (v₂ (e.symm x)) := fun x ↦ by
    apply ContinuousLinearMap.ext; intro a
    apply ContinuousLinearMap.ext; intro b
    simp [v₂, conjBilinear_apply, eL, eiL]
  have hy₁ : e.symm x₁ ∈ Hcl := by
    have h := he0 (e.symm x₁)
    rw [e.apply_symm_apply] at h
    exact nonneg_of_mul_nonneg_right (h ▸ hx₁) hc
  have hy₂ : e.symm x₂ ∈ Hcl := by
    have h := he0 (e.symm x₂)
    rw [e.apply_symm_apply] at h
    exact nonneg_of_mul_nonneg_right (h ▸ hx₂) hc
  have hdist_u : dist (u₂ x₁) (u₂ x₂) ≤ lam⁻¹ * dist (v₂ (e.symm x₁)) (v₂ (e.symm x₂)) := by
    rw [hu2_rec x₁, hu2_rec x₂, dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖conjBilinear eiL (v₂ (e.symm x₁) - v₂ (e.symm x₂))‖
        ≤ ‖eiL‖ ^ 2 * ‖v₂ (e.symm x₁) - v₂ (e.symm x₂)‖ := norm_conjBilinear_le eiL _
      _ ≤ ((√lam)⁻¹) ^ 2 * ‖v₂ (e.symm x₁) - v₂ (e.symm x₂)‖ := by gcongr
      _ = lam⁻¹ * ‖v₂ (e.symm x₁) - v₂ (e.symm x₂)‖ := by rw [inv_pow, Real.sq_sqrt hlam.le]
  have hdist_y : dist (e.symm x₁) (e.symm x₂) ^ (α : ℝ) ≤
      lam ^ (-((α : ℝ) / 2)) * dist x₁ x₂ ^ (α : ℝ) := by
    have h1 : dist (e.symm x₁) (e.symm x₂) ≤ (√lam)⁻¹ * dist x₁ x₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact he_inv (x₁ - x₂)
    calc dist (e.symm x₁) (e.symm x₂) ^ (α : ℝ)
        ≤ ((√lam)⁻¹ * dist x₁ x₂) ^ (α : ℝ) := Real.rpow_le_rpow dist_nonneg h1 α.coe_nonneg
      _ = ((√lam)⁻¹) ^ (α : ℝ) * dist x₁ x₂ ^ (α : ℝ) :=
          Real.mul_rpow (by positivity) dist_nonneg
      _ = lam ^ (-((α : ℝ) / 2)) * dist x₁ x₂ ^ (α : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
          ring_nf
  have hvd := hv_hol.dist_le hy₁ hy₂
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul,
    Real.coe_toNNReal _ (by positivity)] at hvd
  rw [Real.coe_toNNReal _ (by positivity)]
  set d : ℝ := (m : ℝ) + 1
  set M_L2 : ℝ := (eLpNorm u₂ 2 (volume.restrict Hpos)).toReal
  have hR₁_pow : R₁ ^ (-(d / 2 + α)) = R ^ (-(d / 2 + α)) * lam ^ (d / 4 + (α : ℝ) / 2) := by
    dsimp only [R₁]
    rw [Real.div_rpow hR.le (Real.sqrt_nonneg _), div_eq_mul_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hlam.le, ← Real.rpow_neg hlam.le]
    ring_nf
  have hT1 : (K : ℝ) * Lam ^ ((α : ℝ) / 2) * (lam⁻¹ * lam ^ (-((α : ℝ) / 2))) ≤
      (Lam / lam) * ((K : ℝ) / lam) := by
    have heq : (K : ℝ) * Lam ^ ((α : ℝ) / 2) * (lam⁻¹ * lam ^ (-((α : ℝ) / 2))) =
        (Lam / lam) ^ ((α : ℝ) / 2) * ((K : ℝ) / lam) := by
      rw [Real.div_rpow hLam.le hlam.le, Real.rpow_neg hlam.le]
      field_simp [hlam.ne']
    rw [heq]
    have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
    have hpow_le : (Lam / lam) ^ ((α : ℝ) / 2) ≤ (Lam / lam) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div hlam).2 hlamLam) (by linarith)
    rw [Real.rpow_one] at hpow_le
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hT2 : R₁ ^ (-(d / 2 + α)) * (Lam * lam ^ (-(d / 4)) * M_L2) *
      (lam⁻¹ * lam ^ (-((α : ℝ) / 2))) = (Lam / lam) * (R ^ (-(d / 2 + α)) * M_L2) := by
    rw [hR₁_pow]
    have hlam_cancel :
        lam ^ (d / 4 + (α : ℝ) / 2) * lam ^ (-(d / 4)) * lam ^ (-((α : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
      have : d / 4 + (α : ℝ) / 2 + -(d / 4) + -((α : ℝ) / 2) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc R ^ (-(d / 2 + α)) * lam ^ (d / 4 + (α : ℝ) / 2) * (Lam * lam ^ (-(d / 4)) * M_L2) *
            (lam⁻¹ * lam ^ (-((α : ℝ) / 2)))
        = (Lam * lam⁻¹) * (R ^ (-(d / 2 + α)) * M_L2) *
            (lam ^ (d / 4 + (α : ℝ) / 2) * lam ^ (-(d / 4)) * lam ^ (-((α : ℝ) / 2))) := by ring
      _ = (Lam / lam) * (R ^ (-(d / 2 + α)) * M_L2) := by
          rw [hlam_cancel, mul_one, ← div_eq_mul_inv]
  calc dist (u₂ x₁) (u₂ x₂)
      ≤ lam⁻¹ * (C₀ * ((K : ℝ) * Lam ^ ((α : ℝ) / 2) +
          R₁ ^ (-(d / 2 + α)) * (eLpNorm v₂ 2 (volume.restrict Hpos)).toReal) *
          dist (e.symm x₁) (e.symm x₂) ^ (α : ℝ)) :=
        hdist_u.trans (mul_le_mul_of_nonneg_left hvd (by positivity))
    _ ≤ lam⁻¹ * (C₀ * ((K : ℝ) * Lam ^ ((α : ℝ) / 2) +
          R₁ ^ (-(d / 2 + α)) * (Lam * lam ^ (-(d / 4)) * M_L2)) *
          (lam ^ (-((α : ℝ) / 2)) * dist x₁ x₂ ^ (α : ℝ))) := by gcongr
    _ = C₀ * ((K : ℝ) * Lam ^ ((α : ℝ) / 2) * (lam⁻¹ * lam ^ (-((α : ℝ) / 2))) +
          R₁ ^ (-(d / 2 + α)) * (Lam * lam ^ (-(d / 4)) * M_L2) *
            (lam⁻¹ * lam ^ (-((α : ℝ) / 2)))) * dist x₁ x₂ ^ (α : ℝ) := by ring
    _ ≤ C₀ * ((Lam / lam) * ((K : ℝ) / lam) + (Lam / lam) * (R ^ (-(d / 2 + α)) * M_L2)) *
          dist x₁ x₂ ^ (α : ℝ) := by
        rw [hT2]
        gcongr
    _ = C₀ * (Lam / lam) * ((K : ℝ) / lam + R ^ (-(d / 2 + α)) * M_L2) *
          dist x₁ x₂ ^ (α : ℝ) := by ring

end HalfSpaceConstantCoeff

end PaperLib.PDE
