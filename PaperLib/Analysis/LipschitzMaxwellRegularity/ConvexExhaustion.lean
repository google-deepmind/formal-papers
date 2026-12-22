module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceChartMeasure
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Smooth Convex Inner Exhaustion and Uniform Level-Set Boundary Charts

This module constructs a monotone inner exhaustion of every bounded open convex domain
`Ω ⊆ ℝ³` containing `0` by smooth strictly-regular convex sublevel sets `Ω_k = {φ_k < 0}`
obtained by mollifying the Minkowski gauge of `Ω`.

## Main declarations

* `MeasureTheory.exists_smooth_convex_levelSet_charts`: uniform `C^3` / `C^{1,1}` boundary
  graph charts for any bounded convex sublevel set `{φ < 0}` of a smooth convex function `φ`
  with `φ 0 < 0`, matching the outward unit normal `‖∇ φ‖⁻¹ • ∇ φ`.
* `MeasureTheory.exists_smooth_convex_exhaustion`: monotone smooth convex exhaustion
  `Ω_k = {φ_k < 0}` of any bounded open convex `Ω ⊆ ℝ³` with `0 ∈ Ω`, compactly contained
  in `Ω`, exhausting every compact subset of `Ω`, with uniform `C^{1,1}` and `C^3` charts.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Set TopologicalSpace
open scoped Convolution ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

section SmoothConvexExhaustion

/-! ### Convexity and gradient lower bound on smooth convex level sets -/

private lemma frontier_sublevel_of_convex {φ : Euclid3 → ℝ} (hφ_cont : Continuous φ)
    (hφ_conv : ConvexOn ℝ univ φ) (hφ0 : φ 0 < 0) :
    frontier {x : Euclid3 | φ x < 0} = {x : Euclid3 | φ x = 0} := by
  let Ω : Set Euclid3 := {x : Euclid3 | φ x < 0}
  have hΩ_open : IsOpen Ω := isOpen_lt hφ_cont continuous_const
  ext z
  rw [hΩ_open.frontier_eq]
  simp only [Set.mem_sdiff, mem_ofPred_eq, Ω, not_lt]
  constructor
  · rintro ⟨hzcl, hzge⟩
    have hle : φ z ≤ 0 := by
      have hclosed : IsClosed {x : Euclid3 | φ x ≤ 0} := isClosed_le hφ_cont continuous_const
      exact closure_minimal (fun x hx ↦ (hx : φ x < 0).le) hclosed hzcl
    exact le_antisymm hle hzge
  · intro hz0
    refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, hz0.ge⟩
    let t : ℝ := min (1 / 2) (ε / (2 * (‖z‖ + 1)))
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hmem : (1 - t) • z ∈ {x : Euclid3 | φ x < 0} := by
      have hcomb := hφ_conv.2 (mem_univ z) (mem_univ (0 : Euclid3))
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simp only [smul_zero, add_zero, hz0, zero_add] at hcomb
      exact hcomb.trans_lt (mul_neg_of_pos_of_neg ht0 hφ0)
    refine ⟨(1 - t) • z, hmem, ?_⟩
    rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht0.le]
    have htle : t ≤ ε / (2 * (‖z‖ + 1)) := min_le_right _ _
    have hden : 0 < ‖z‖ + 1 := by positivity
    calc t * ‖z‖ ≤ (ε / (2 * (‖z‖ + 1))) * ‖z‖ :=
          mul_le_mul_of_nonneg_right htle (norm_nonneg z)
      _ < (ε / (2 * (‖z‖ + 1))) * (2 * (‖z‖ + 1)) := by
          apply mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma inner_gradient_self_pos_of_convex {φ : Euclid3 → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ)
    {z : Euclid3} (hz : φ z = 0) :
    -φ 0 ≤ ⟪∇ φ z, z⟫_ℝ := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ φ ((1 - t) • z)) (-⟪∇ φ z, z⟫_ℝ) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (1 - t) • z) (-z) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      simpa using h1.smul_const z
    have hφ0' : HasFDerivAt φ (InnerProductSpace.toDual ℝ Euclid3 (∇ φ z))
        ((1 - (0 : ℝ)) • z) := by
      simpa using (hφ_diff z).hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ ((1 - t) • z))
        (InnerProductSpace.toDual ℝ Euclid3 (∇ φ z) (-z)) 0 :=
      hφ0'.comp_hasDerivAt 0 hline
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right] at hcomp
    exact hcomp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ ((1 - t) • z) - φ z))
      (𝓝[>] (0 : ℝ)) (𝓝 (-⟪∇ φ z, z⟫_ℝ)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 hcurve).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x hx ↦
        Set.mem_compl_singleton_iff.2 (ne_of_gt (Set.mem_Ioi.1 hx)))
    simpa [smul_eq_mul, zero_add] using h
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (φ ((1 - t) • z) - φ z) ≤ φ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hcomb := hφ_conv.2 (mem_univ z) (mem_univ (0 : Euclid3))
      (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    simp only [smul_zero, add_zero, hz, zero_add] at hcomb
    rw [hz, sub_zero]
    calc t⁻¹ * φ ((1 - t) • z) ≤ t⁻¹ * (t * φ 0) :=
          mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr ht0.le)
      _ = φ 0 := by field_simp [ht0.ne']
  have hlim : -⟪∇ φ z, z⟫_ℝ ≤ φ 0 := le_of_tendsto hslope hle
  linarith

private lemma gradient_ne_zero_on_sublevel_frontier {φ : Euclid3 → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_conv : ConvexOn ℝ univ φ) (hφ0 : φ 0 < 0)
    {z : Euclid3} (hz : φ z = 0) :
    ∇ φ z ≠ 0 := by
  intro h0
  have h := inner_gradient_self_pos_of_convex hφ_diff hφ_conv hz
  rw [h0, inner_zero_left] at h
  linarith

/-! ### Local `C^3` graph chart at a regular boundary point -/

private lemma euclidSplitJoin_linear :
    ∃ L : (NsEuc2 × ℝ) →L[ℝ] Euclid3,
      ∀ p : NsEuc2 × ℝ, L p = @euclideanSplitJoin 3 p.1 p.2 := by
  let e : (NsEuc2 × ℝ) →ₗ[ℝ] Euclid3 :=
    { toFun := fun p ↦ @euclideanSplitJoin 3 p.1 p.2
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp [euclideanSplitJoin_apply]
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp [euclideanSplitJoin_apply] }
  exact ⟨e.toContinuousLinearMap, fun _ ↦ rfl⟩

private lemma euclidSplitJoin_zero_right (s : ℝ) :
    @euclideanSplitJoin 3 (0 : NsEuc2) s = s • e2V := by
  ext i
  fin_cases i <;> simp [euclideanSplitJoin_apply, e2Vec_def]

private lemma contDiff_compactSupport_iteratedFDeriv_bound {ψ : NsEuc2 → ℝ}
    (hcd : ContDiff ℝ 3 ψ) (hsupp : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 < M ∧ ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m ψ a‖ ≤ M := by
  have hbd_m : ∀ m : ℕ, m ≤ 2 → ∃ M_m : ℝ, 0 ≤ M_m ∧ ∀ a : NsEuc2,
      ‖iteratedFDeriv ℝ m ψ a‖ ≤ M_m := fun m hm ↦ by
    have hcont : Continuous fun a : NsEuc2 ↦ ‖iteratedFDeriv ℝ m ψ a‖ :=
      (hcd.continuous_iteratedFDeriv (by exact_mod_cast hm.trans (by omega : 2 ≤ 3))).norm
    have hK : IsCompact (tsupport ψ) := hsupp.isCompact
    obtain ⟨M_m, hMm⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max 0 M_m, le_max_left _ _, fun a ↦ ?_⟩
    by_cases ha : a ∈ tsupport ψ
    · have hle : ‖iteratedFDeriv ℝ m ψ a‖ ≤ M_m := by simpa using hMm a ha
      exact hle.trans (le_max_right _ _)
    · by_cases hm0 : m = 0
      · subst hm0
        rw [norm_iteratedFDeriv_zero, image_eq_zero_of_notMem_tsupport ha, norm_zero]
        exact le_max_left _ _
      · have h0 : ψ =ᶠ[𝓝 a] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds ha)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h0 m).eq_of_nhds,
          iteratedFDeriv_const_of_ne hm0, Pi.zero_apply, norm_zero]
        exact le_max_left _ _
  obtain ⟨M0, _, hM0⟩ := hbd_m 0 (by omega)
  obtain ⟨M1, _, hM1⟩ := hbd_m 1 (by omega)
  obtain ⟨M2, _, hM2⟩ := hbd_m 2 (by omega)
  refine ⟨max 1 (max M0 (max M1 M2)), by positivity, fun m hm a ↦ ?_⟩
  interval_cases m
  · exact (hM0 a).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM1 a).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (hM2 a).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma exists_local_c3_chart_of_levelSet {φ : Euclid3 → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_conv : ConvexOn ℝ univ φ) (hφ0 : φ 0 < 0)
    {z : Euclid3} (hz : φ z = 0) :
    ∃ (C : BoundaryGraphChart 3) (r_z M_z : ℝ),
      0 < r_z ∧ 0 < M_z ∧ C.center = z ∧ C.profile 0 = 0 ∧
      ContDiff ℝ 3 C.profile ∧
      (∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M_z) ∧
      C.MatchesCylinder r_z M_z {x : Euclid3 | φ x < 0} ∧
      ∀ y' ∈ ball (0 : NsEuc2) r_z,
        nsChartOutNormal C y' =
          ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y') := by
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by simp)
  have hgne : ∇ φ z ≠ 0 := gradient_ne_zero_on_sublevel_frontier hφ_diff hφ_conv hφ0 hz
  have hgnorm_pos : 0 < ‖∇ φ z‖ := norm_pos_iff.2 hgne
  let ν : Euclid3 := ‖∇ φ z‖⁻¹ • ∇ φ z
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hgnorm_pos.le),
      inv_mul_cancel₀ hgnorm_pos.ne']
  have hnegν_norm : ‖-ν‖ = 1 := by rw [norm_neg, hν_norm]
  let Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3 := (ℝ ∙ (-ν - e2V))ᗮ.reflection
  have hQ_negν : Q (-ν) = e2V := Submodule.reflection_sub (hnegν_norm.trans norm_e2V.symm)
  have hQsymm_e2 : Q.symm e2V = -ν := by
    rw [← hQ_negν, Q.symm_apply_apply]
  obtain ⟨Lsplit, hLsplit⟩ := euclidSplitJoin_linear
  let f : NsEuc2 × ℝ → ℝ := fun p ↦ φ (z + Q.symm (Lsplit p))
  have hf_cd : ContDiff ℝ ∞ f :=
    hφ_cd.comp (contDiff_const.add (Q.symm.contDiff.comp Lsplit.contDiff))
  have hf_cd3 : ContDiffAt ℝ 3 f (0, 0) := (hf_cd.of_le (by simp)).contDiffAt
  have hf0 : f (0, 0) = 0 := by
    rw [show ((0 : NsEuc2), (0 : ℝ)) = 0 from rfl]
    simp only [f, map_zero, add_zero, hz]
  have hf_deriv_inr :
      fderiv ℝ f (0, 0) ∘L ContinuousLinearMap.inr ℝ NsEuc2 ℝ =
        (-‖∇ φ z‖) • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp : HasFDerivAt (fun s : ℝ ↦ f (0, s))
        ((fderiv ℝ f (0, 0)) ∘L ContinuousLinearMap.inr ℝ NsEuc2 ℝ) 0 :=
      (hf_cd.differentiable (by simp) (0, 0)).hasFDerivAt.comp 0
        (ContinuousLinearMap.inr ℝ NsEuc2 ℝ).hasFDerivAt
    have hdirect : HasFDerivAt (fun s : ℝ ↦ f (0, s))
        ((-‖∇ φ z‖) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      have hfun : (fun s : ℝ ↦ f (0, s)) = fun s : ℝ ↦ φ (z + s • (-ν)) := by
        ext s
        simp only [f, hLsplit, euclidSplitJoin_zero_right, map_smul, hQsymm_e2]
      rw [hfun]
      have h1 : HasFDerivAt (fun s : ℝ ↦ z + s • (-ν))
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (-ν)) 0 := by
        simpa using (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (-ν)
      have hφz : HasFDerivAt φ (InnerProductSpace.toDual ℝ Euclid3 (∇ φ z))
          (z + (0 : ℝ) • (-ν)) := by
        simpa using (hφ_diff z).hasGradientAt.hasFDerivAt
      have h2 := hφz.comp 0 h1
      refine h2.congr_fderiv ?_
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
        smul_apply, smul_eq_mul, inner_smul_right, inner_neg_right]
      have hgg : ⟪∇ φ z, ν⟫_ℝ = ‖∇ φ z‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgnorm_pos.ne']
      rw [hgg]; ring
    exact hcomp.unique hdirect
  have hinv : (fderiv ℝ f (0, 0) ∘L ContinuousLinearMap.inr ℝ NsEuc2 ℝ).IsInvertible := by
    rw [hf_deriv_inr]
    let u0 : ℝˣ := Units.mk0 (-‖∇ φ z‖) (neg_ne_zero.mpr hgnorm_pos.ne')
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ u0, ?_⟩
    ext
    simp [u0, ContinuousLinearEquiv.unitsEquivAut]
  let ψ_raw : NsEuc2 → ℝ := hf_cd3.implicitFunction (by simp) hinv
  have hψ_raw0 : ψ_raw 0 = 0 := hf_cd3.implicitFunction_apply_self (by simp) hinv
  have hψ_raw_cd : ContDiffAt ℝ 3 ψ_raw 0 :=
    hf_cd3.contDiffAt_implicitFunction (by simp) hinv
  have hψ_raw_eq : ∀ᶠ y' in 𝓝 (0 : NsEuc2), f (y', ψ_raw y') = 0 := by
    simpa only [hf0] using hf_cd3.eventually_apply_implicitFunction (by simp) hinv
  have hψ_raw_ev_cd : ∀ᶠ y' in 𝓝 (0 : NsEuc2), ContDiffAt ℝ 3 ψ_raw y' :=
    hψ_raw_cd.eventually (by simp)
  -- Strict negativity of the vertical partial derivative `∂₂ f` near `(0, 0)`.
  have hgrad_cont : Continuous (∇ φ) := hφ_cd.continuous_gradient (by simp)
  have hdt_cont : Continuous fun p : NsEuc2 × ℝ ↦
      ⟪∇ φ (z + Q.symm (Lsplit p)), -ν⟫_ℝ :=
    (hgrad_cont.comp (continuous_const.add (Q.symm.continuous.comp Lsplit.continuous))).inner
      continuous_const
  have hdt0 : ⟪∇ φ (z + Q.symm (Lsplit (0, 0))), -ν⟫_ℝ < 0 := by
    rw [show ((0 : NsEuc2), (0 : ℝ)) = 0 from rfl]
    simp only [map_zero, add_zero, ν, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have : ‖∇ φ z‖⁻¹ * ‖∇ φ z‖ ^ 2 = ‖∇ φ z‖ := by
      field_simp [hgnorm_pos.ne']
    linarith
  have hdt_ev : ∀ᶠ p : NsEuc2 × ℝ in 𝓝 (0, 0),
      ⟪∇ φ (z + Q.symm (Lsplit p)), -ν⟫_ℝ < 0 :=
    (isOpen_lt hdt_cont continuous_const).mem_nhds hdt0
  obtain ⟨r₂, hr₂_pos, hr₂_dt⟩ := Metric.eventually_nhds_iff.1 hdt_ev
  have hψ_small : ∀ᶠ y' in 𝓝 (0 : NsEuc2), |ψ_raw y'| < r₂ / 2 := by
    have hcont0 : ContinuousAt ψ_raw 0 := hψ_raw_cd.continuousAt
    have hmem : Ioo (-(r₂ / 2)) (r₂ / 2) ∈ 𝓝 (ψ_raw 0) := by
      rw [hψ_raw0]; exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hcont0.preimage_mem_nhds hmem] with y' hy'
    exact abs_lt.2 hy'
  obtain ⟨r₁, hr₁_pos, hr₁_all⟩ := Metric.eventually_nhds_iff.1
    (hψ_raw_ev_cd.and (hψ_raw_eq.and hψ_small))
  let r_b : ℝ := min (r₁ / 2) (r₂ / 2)
  have hrb_pos : 0 < r_b := by positivity
  let b : ContDiffBump (0 : NsEuc2) := ⟨r_b / 2, r_b, half_pos hrb_pos, half_lt_self hrb_pos⟩
  let ψ : NsEuc2 → ℝ := fun y' ↦ b y' * ψ_raw y'
  have hψ0 : ψ 0 = 0 := by simp [ψ, hψ_raw0]
  have hψ_eq_raw : ∀ y' ∈ ball (0 : NsEuc2) (r_b / 2), ψ y' = ψ_raw y' := fun y' hy' ↦ by
    have hb1 : b y' = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy')
    simp [ψ, hb1]
  have hψ_cd3 : ContDiff ℝ 3 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y'
    by_cases hy' : ‖y'‖ < r₁
    · have hy_dist : dist y' 0 < r₁ := by rwa [dist_zero_right]
      exact (b.contDiff (n := 3)).contDiffAt.mul (hr₁_all hy_dist).1
    · have hnot : y' ∉ closedBall (0 : NsEuc2) r_b := by
        simp only [mem_closedBall, dist_zero_right, not_le]
        exact (min_le_left _ _).trans_lt (by linarith [not_lt.1 hy'])
      have hev0 : ψ =ᶠ[𝓝 y'] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with a ha
        have hba : b a = 0 := by
          by_contra hne
          exact ha (by simpa only [b.tsupport_eq] using
            subset_tsupport b (Function.mem_support.2 hne))
        simp [ψ, hba]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : NsEuc2) r_b)
      fun y' hy' ↦ ?_
    rw [Function.mem_support] at hy'
    have hba : b y' ≠ 0 := left_ne_zero_of_mul hy'
    simpa only [b.tsupport_eq] using subset_tsupport b (Function.mem_support.2 hba)
  obtain ⟨M_z, hMz_pos, hMz_bd⟩ := contDiff_compactSupport_iteratedFDeriv_bound hψ_cd3 hψ_supp
  let r_z : ℝ := min (r_b / 2) (r₂ / (2 * (2 * M_z + 2)))
  have hrz_pos : 0 < r_z := by positivity
  let C : BoundaryGraphChart 3 := ⟨z, Q, ψ⟩
  -- For `‖y'‖ < r_z`, `t ↦ f (y', t)` has strictly negative derivative on `(-r₂/2, r₂/2)`
  -- and vanishes at `t = ψ y' ∈ (-r₂/2, r₂/2)`.
  have hstrict : ∀ y' ∈ ball (0 : NsEuc2) r_z,
      StrictAntiOn (fun t : ℝ ↦ f (y', t)) (Ioo (-(r₂ / 2)) (r₂ / 2)) := by
    intro y' hy'
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t _ ↦ (hf_cd.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Ioo (-(r₂ / 2)) (r₂ / 2) := by simpa [isOpen_Ioo.interior_eq] using ht
    have hd : HasDerivAt (fun s : ℝ ↦ f (y', s))
        ⟪∇ φ (z + Q.symm (Lsplit (y', t))), -ν⟫_ℝ t := by
      have hline : HasDerivAt (fun s : ℝ ↦ z + Q.symm (Lsplit (y', s))) (-ν) t := by
        have hlin : (fun s : ℝ ↦ z + Q.symm (Lsplit (y', s))) =
            fun s : ℝ ↦ (z + Q.symm (Lsplit (y', 0))) + s • (-ν) := by
          ext s
          have hadd : (y', s) = (y', (0 : ℝ)) + ((0 : NsEuc2), s) := by simp
          rw [hadd, map_add, map_add, hLsplit ((0 : NsEuc2), s), euclidSplitJoin_zero_right,
            map_smul, hQsymm_e2, add_assoc]
        rw [hlin]
        simpa using ((hasDerivAt_id t).smul_const (-ν)).const_add
          (z + Q.symm (Lsplit (y', 0)))
      have hcomp : HasDerivAt (fun s : ℝ ↦ φ (z + Q.symm (Lsplit (y', s))))
          (InnerProductSpace.toDual ℝ Euclid3 (∇ φ (z + Q.symm (Lsplit (y', t)))) (-ν)) t :=
        (hφ_diff _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      rw [InnerProductSpace.toDual_apply_apply] at hcomp
      exact hcomp
    rw [hd.deriv]
    refine hr₂_dt ?_
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
    have hy'1 : ‖y'‖ < r₂ / 2 := (mem_ball_zero_iff.1 hy').trans_le
      ((min_le_left _ _).trans ((half_le_self hrb_pos.le).trans (min_le_right _ _)))
    exact max_lt (hy'1.trans (half_lt_self hr₂_pos))
      ((abs_lt.2 ht').trans (half_lt_self hr₂_pos))
  have hψ_root : ∀ y' ∈ ball (0 : NsEuc2) r_z, f (y', ψ y') = 0 ∧ |ψ y'| < r₂ / 2 := by
    intro y' hy'
    have hy_rb : y' ∈ ball (0 : NsEuc2) (r_b / 2) :=
      mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hy').trans_le (min_le_left _ _))
    have hy_r1 : dist y' 0 < r₁ := by
      rw [dist_zero_right]
      exact (mem_ball_zero_iff.1 hy_rb).trans_le
        ((half_le_self hrb_pos.le).trans ((min_le_left _ _).trans (half_le_self hr₁_pos.le)))
    rw [hψ_eq_raw y' hy_rb]
    exact (hr₁_all hy_r1).2
  have hmatch : C.MatchesCylinder r_z M_z {x : Euclid3 | φ x < 0} := by
    have hfr := frontier_sublevel_of_convex hφ_cd.continuous hφ_conv hφ0
    have hy_in : ∀ y ∈ boundaryCylinder 3 r_z M_z,
        tangentialCoord y ∈ ball (0 : NsEuc2) r_z ∧
        verticalCoord y ∈ Ioo (-(r₂ / 2)) (r₂ / 2) := fun y hy ↦ by
      rw [mem_boundaryCylinder] at hy
      refine ⟨mem_ball_zero_iff.2 hy.1, abs_lt.1 ?_⟩
      calc |verticalCoord y| < (2 * M_z + 2) * r_z := hy.2
        _ ≤ (2 * M_z + 2) * (r₂ / (2 * (2 * M_z + 2))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = r₂ / 2 := by field_simp [show (2 * M_z + 2 : ℝ) ≠ 0 by positivity]
    have hfy : ∀ y : Euclid3, φ (C.fromCoord y) = f (tangentialCoord y, verticalCoord y) := by
      intro y
      simp only [C, BoundaryGraphChart.fromCoord_apply, f, hLsplit,
        euclideanSplitJoin_tangentialCoord_verticalCoord]
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hfy]
      refine ⟨fun ⟨hneg, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hlt⟩ ↦ ⟨?_, hyc⟩⟩
      · obtain ⟨hy', ht⟩ := hy_in y hyc
        obtain ⟨hroot, hψt⟩ := hψ_root _ hy'
        by_contra hle
        have hge := (hstrict _ hy').antitoneOn ht (abs_lt.1 hψt) (not_lt.1 hle)
        linarith
      · obtain ⟨hy', ht⟩ := hy_in y hyc
        obtain ⟨hroot, hψt⟩ := hψ_root _ hy'
        rw [← hroot]
        exact hstrict _ hy' (abs_lt.1 hψt) ht hlt
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, hfr, mem_ofPred_eq, hfy]
      refine ⟨fun ⟨h0, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, heq⟩ ↦ ⟨?_, hyc⟩⟩
      · obtain ⟨hy', ht⟩ := hy_in y hyc
        obtain ⟨hroot, hψt⟩ := hψ_root _ hy'
        exact (hstrict _ hy').injOn ht (abs_lt.1 hψt) (h0.trans hroot.symm)
      · obtain ⟨hy', _⟩ := hy_in y hyc
        rw [heq]
        exact (hψ_root _ hy').1
  have hnorm_eq : ∀ y' ∈ ball (0 : NsEuc2) r_z,
      nsChartOutNormal C y' =
        ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y') := by
    intro y' hy'
    have hgmap_eq : ∀ a : NsEuc2,
        φ (chartGraphMap C a) = f (a, ψ a) := fun a ↦ by
      simp [chartGraphMap_apply, C, BoundaryGraphChart.fromCoord_apply, f, hLsplit]
    have hev0 : (fun a : NsEuc2 ↦ f (a, ψ a)) =ᶠ[𝓝 y'] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy'] with a ha
      exact (hψ_root a ha).1
    have hψ_diff : DifferentiableAt ℝ ψ y' :=
      (hψ_cd3.differentiable (by norm_num)) y'
    have hp : HasFDerivAt (fun a : NsEuc2 ↦ (a, ψ a))
        ((ContinuousLinearMap.id ℝ NsEuc2).prod (fderiv ℝ ψ y')) y' :=
      (hasFDerivAt_id y').prodMk hψ_diff.hasFDerivAt
    have hmap_deriv := (hasFDerivAt_const_add_iff z).2
      (Q.symm.hasFDerivAt.comp y' (Lsplit.hasFDerivAt.comp y' hp))
    have hcomp0 := ((hφ_diff _).hasGradientAt.hasFDerivAt.comp y' hmap_deriv).congr_of_eventuallyEq
      (hev0.symm.mono fun _ ha ↦ ha)
    have hfd0 := hcomp0.unique (hasFDerivAt_const (0 : ℝ) y')
    let g : Euclid3 := Q (∇ φ (chartGraphMap C y'))
    have htang_g : tangentialCoord g = (-g 2) • gradient ψ y' := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hv0 := congrArg (fun T : NsEuc2 →L[ℝ] ℝ ↦ T v) hfd0
      change ⟪∇ φ (z + Q.symm (Lsplit (y', ψ y'))),
        Q.symm (Lsplit (v, fderiv ℝ ψ y' v))⟫_ℝ = 0 at hv0
      have hgm : z + Q.symm (Lsplit (y', ψ y')) = chartGraphMap C y' := by
        simp [chartGraphMap_apply, C, BoundaryGraphChart.fromCoord_apply, hLsplit]
      rw [hgm, ← Q.inner_map_map, Q.apply_symm_apply, hLsplit] at hv0
      have hfd_eq : fderiv ℝ ψ y' v = ⟪gradient ψ y', v⟫_ℝ := by
        rw [← InnerProductSpace.toDual_apply_apply, gradient,
          LinearIsometryEquiv.apply_symm_apply]
      have hg_split : ⟪g, @euclideanSplitJoin 3 v (fderiv ℝ ψ y' v)⟫_ℝ =
          ⟪tangentialCoord g, v⟫_ℝ + g 2 * ⟪gradient ψ y', v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          ← hfd_eq]
        simp only [star_trivial, dotProduct, Fin.sum_univ_three,
          tangentialCoord_apply, euclideanSplitJoin_apply]
        rw [Fin.sum_univ_two]
        norm_num
        ring
      have hrel : ⟪tangentialCoord g, v⟫_ℝ + g 2 * ⟪gradient ψ y', v⟫_ℝ = 0 :=
        hg_split.symm.trans hv0
      rw [real_inner_smul_left]
      linarith
    have hg2_neg : g 2 < 0 := by
      have hg2_eq : g 2 = ⟪∇ φ (z + Q.symm (Lsplit (y', ψ y'))), -ν⟫_ℝ := by
        have hgm : z + Q.symm (Lsplit (y', ψ y')) = chartGraphMap C y' := by
          simp [chartGraphMap_apply, C, BoundaryGraphChart.fromCoord_apply, hLsplit]
        rw [hgm, ← hQsymm_e2, ← Q.inner_map_map, Q.apply_symm_apply]
        change g 2 = ⟪g, e2V⟫_ℝ
        rw [e2Vec_def, EuclideanSpace.inner_single_right]; simp
      rw [hg2_eq]
      refine hr₂_dt ?_
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs]
      have hy'1 : ‖y'‖ < r₂ / 2 := (mem_ball_zero_iff.1 hy').trans_le
        ((min_le_left _ _).trans ((half_le_self hrb_pos.le).trans (min_le_right _ _)))
      exact max_lt (hy'1.trans (half_lt_self hr₂_pos))
        ((hψ_root y' hy').2.trans (half_lt_self hr₂_pos))
    have hc_pos : 0 < -g 2 := neg_pos.2 hg2_neg
    have hg_eq : g = (-g 2) • @euclideanSplitJoin 3 (gradient ψ y') (-1) := by
      ext i
      fin_cases i
      · have := congrArg (fun w : NsEuc2 ↦ w 0) htang_g
        simpa [tangentialCoord_apply, euclideanSplitJoin_apply] using this
      · have := congrArg (fun w : NsEuc2 ↦ w 1) htang_g
        simpa [tangentialCoord_apply, euclideanSplitJoin_apply] using this
      · simp [euclideanSplitJoin_apply]
    have hnorm_g : ‖∇ φ (chartGraphMap C y')‖ = (-g 2) * chartSurfaceJacobian C y' := by
      have h1 : ‖∇ φ (chartGraphMap C y')‖ = ‖g‖ := (Q.norm_map _).symm
      conv_lhs => rw [h1, hg_eq]
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      congr 1
      rw [chartSurfaceJacobian_apply, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity), norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
      simp only [C]
      ring
    have hJ_pos : 0 < chartSurfaceJacobian C y' := chartSurfaceJacobian_pos C y'
    rw [chartOutwardNormal_def]
    dsimp only [C]
    have hgrad_eq : ∇ φ (chartGraphMap C y') =
        (-g 2) • Q.symm (@euclideanSplitJoin 3 (gradient ψ y') (-1)) := by
      rw [← Q.symm_apply_apply (∇ φ (chartGraphMap C y'))]
      exact (congrArg Q.symm hg_eq).trans (map_smul Q.symm _ _)
    rw [hnorm_g, hgrad_eq, smul_smul, map_smul]
    congr 1
    rw [mul_inv, mul_assoc, mul_comm (chartSurfaceJacobian C y')⁻¹ (-g 2), ← mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact ⟨C, r_z, M_z, hrz_pos, hMz_pos, rfl, hψ0, hψ_cd3, hMz_bd, hmatch, hnorm_eq⟩

/-! ### Re-centering charts for uniform `(r₀, M)` on compact `frontier Ω` -/

private lemma recenter_c3_chart {Ω : Set Euclid3} {φ : Euclid3 → ℝ}
    {C : BoundaryGraphChart 3} {r_z M_z : ℝ} (hrz : 0 < r_z) (hMz : 0 < M_z)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 3 C.profile)
    (hbd : ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M_z)
    (hmatch : C.MatchesCylinder r_z M_z Ω)
    (hnorm : ∀ y' ∈ ball (0 : NsEuc2) r_z,
      nsChartOutNormal C y' =
        ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y'))
    {w : Euclid3} (hw_fr : w ∈ frontier Ω)
    (hw_ball : w ∈ ball C.center (min (r_z / 4) (r_z / (4 * (1 + M_z)))))
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (h2Mz : 2 * M_z ≤ M)
    (hr₀_le : r₀ ≤ r_z / 4) (hMr₀ : (2 * M + 2) * r₀ ≤ r_z / 4) :
    ∃ Cw : BoundaryGraphChart 3,
      Cw.center = w ∧ Cw.profile 0 = 0 ∧ ContDiff ℝ 3 Cw.profile ∧
      (∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m Cw.profile a‖ ≤ M) ∧
      Cw.MatchesCylinder r₀ M Ω ∧
      ∀ y' ∈ ball (0 : NsEuc2) r₀,
        nsChartOutNormal Cw y' =
          ‖∇ φ (chartGraphMap Cw y')‖⁻¹ • ∇ φ (chartGraphMap Cw y') := by
  have ⟨hmatch1, hmatch2⟩ := BoundaryGraphChart.matchesCylinder_iff.1 hmatch
  let w_coord : Euclid3 := C.toCoord w
  let w' : NsEuc2 := tangentialCoord w_coord
  have hw_norm : ‖w_coord‖ < min (r_z / 4) (r_z / (4 * (1 + M_z))) := by
    change ‖C.toCoord w‖ < _
    rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]
    simpa [mem_ball, dist_eq_norm] using hw_ball
  have hw_ball_rz : w ∈ ball C.center r_z := by
    rw [mem_ball, dist_eq_norm, ← C.rotation.norm_map, ← BoundaryGraphChart.toCoord_apply]
    exact hw_norm.trans_le ((min_le_left _ _).trans (by linarith))
  have hw_cyl : w_coord ∈ boundaryCylinder 3 r_z M_z :=
    C.toCoord_mem_boundaryCylinder_of_mem_ball hrz hMz.le hw_ball_rz
  have hw_vert : verticalCoord w_coord = C.profile w' := by
    have hm : w_coord ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder 3 r_z M_z :=
      ⟨⟨w, hw_fr, rfl⟩, hw_cyl⟩
    rw [hmatch2] at hm
    exact hm.2
  have hw'_lt : ‖w'‖ < r_z / 4 :=
    (norm_tangentialCoord_le w_coord).trans_lt (hw_norm.trans_le (min_le_left _ _))
  have hprof_lip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M_z * ‖a - b‖ := by
    have hdiff : Differentiable ℝ C.profile := hcd.differentiable (by norm_num)
    have hg : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M_z := fun a ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by omega) a
    intro a b
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x) (fun x _ ↦ hg x)
        (mem_univ b) (mem_univ a)
  have hψw'_lt : |C.profile w'| < r_z / 4 := by
    have h1 : |C.profile w'| ≤ M_z * ‖w'‖ := by simpa [h0] using hprof_lip w' 0
    have hw'_lt2 : ‖w'‖ < r_z / (4 * (1 + M_z)) :=
      (norm_tangentialCoord_le w_coord).trans_lt (hw_norm.trans_le (min_le_right _ _))
    calc |C.profile w'| ≤ M_z * ‖w'‖ := h1
      _ < M_z * (r_z / (4 * (1 + M_z))) := mul_lt_mul_of_pos_left hw'_lt2 hMz
      _ ≤ (1 + M_z) * (r_z / (4 * (1 + M_z))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r_z / 4 := by field_simp [show (1 + M_z : ℝ) ≠ 0 by positivity]
  let Cw : BoundaryGraphChart 3 := ⟨w, C.rotation, fun a ↦ C.profile (w' + a) - C.profile w'⟩
  have hCw_cd : ContDiff ℝ 3 Cw.profile :=
    (hcd.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hCw_bd : ∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m Cw.profile a‖ ≤ M := by
    intro m hm a
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h1 : |C.profile (w' + a)| ≤ M_z := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbd 0 (by omega) (w' + a)
      have h2 : |C.profile w'| ≤ M_z := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbd 0 (by omega) w'
      calc |C.profile (w' + a) - C.profile w'| ≤ |C.profile (w' + a)| + |C.profile w'| :=
            abs_sub _ _
        _ ≤ M_z + M_z := add_le_add h1 h2
        _ ≤ M := by linarith
    | succ m' =>
      have hshift : iteratedFDeriv ℝ (m' + 1) Cw.profile a =
          iteratedFDeriv ℝ (m' + 1) C.profile (w' + a) := by
        change iteratedFDeriv ℝ (m' + 1)
          ((fun x ↦ C.profile (w' + x)) - fun _ ↦ C.profile w') a = _
        have hsub : iteratedFDeriv ℝ (m' + 1)
            ((fun x ↦ C.profile (w' + x)) - fun _ ↦ C.profile w') a =
            iteratedFDeriv ℝ (m' + 1) (fun x ↦ C.profile (w' + x)) a -
            iteratedFDeriv ℝ (m' + 1) (fun _ : NsEuc2 ↦ C.profile w') a :=
          iteratedFDeriv_sub_apply
            ((hcd.comp (contDiff_const.add contDiff_id)).of_le
              (by exact_mod_cast hm.trans (by omega : 2 ≤ 3))).contDiffAt
            contDiffAt_const
        rw [hsub, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m'), Pi.zero_apply, sub_zero]
        exact iteratedFDeriv_comp_add_left (m' + 1) w' a
      rw [hshift]
      exact (hbd (m' + 1) hm (w' + a)).trans (by linarith)
  have hfrom_eq : ∀ y : Euclid3, Cw.fromCoord y = C.fromCoord (w_coord + y) := fun y ↦ by
    simp only [Cw, w_coord, BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.toCoord_apply,
      map_add, C.rotation.symm_apply_apply]
    abel
  have hcyl_map : ∀ y ∈ boundaryCylinder 3 r₀ M,
      w_coord + y ∈ boundaryCylinder 3 r_z M_z := by
    intro y hy
    rw [mem_boundaryCylinder] at hy ⊢
    have ht : tangentialCoord (w_coord + y) = w' + tangentialCoord y :=
      map_add tangentialCoordL w_coord y
    have hv : verticalCoord (w_coord + y) = C.profile w' + verticalCoord y := by
      rw [verticalCoord_apply_of_pos (by omega : 0 < 3), PiLp.add_apply,
        ← verticalCoord_apply_of_pos (by omega : 0 < 3), hw_vert,
        ← verticalCoord_apply_of_pos (by omega : 0 < 3)]
    rw [ht, hv]
    refine ⟨?_, ?_⟩
    · calc ‖w' + tangentialCoord y‖ ≤ ‖w'‖ + ‖tangentialCoord y‖ := norm_add_le _ _
        _ < r_z / 4 + r₀ := add_lt_add hw'_lt hy.1
        _ ≤ r_z / 4 + r_z / 4 := by linarith
        _ < r_z := by linarith
    · calc |C.profile w' + verticalCoord y|
          ≤ |C.profile w'| + |verticalCoord y| := abs_add_le _ _
        _ < r_z / 4 + (2 * M + 2) * r₀ := add_lt_add hψw'_lt hy.2
        _ ≤ r_z / 4 + r_z / 4 := by linarith
        _ < (2 * M_z + 2) * r_z := by nlinarith
  have hCw_match : Cw.MatchesCylinder r₀ M Ω := by
    rw [BoundaryGraphChart.matchesCylinder_iff]
    constructor
    · ext y
      simp only [mem_inter_iff, Cw.mem_image_toCoord, mem_ofPred_eq, hfrom_eq]
      refine ⟨fun ⟨hΩ, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hlt⟩ ↦ ⟨?_, hyc⟩⟩
      · have hm : w_coord + y ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r_z M_z :=
          ⟨C.mem_image_toCoord.2 hΩ, hcyl_map y hyc⟩
        rw [hmatch1] at hm
        have hlt' := hm.2
        rw [show tangentialCoord (w_coord + y) = w' + tangentialCoord y from
          map_add tangentialCoordL w_coord y,
          show verticalCoord (w_coord + y) = C.profile w' + verticalCoord y from by
            rw [verticalCoord_apply_of_pos (by omega : 0 < 3), PiLp.add_apply,
              ← verticalCoord_apply_of_pos (by omega : 0 < 3), hw_vert,
              ← verticalCoord_apply_of_pos (by omega : 0 < 3)]] at hlt'
        change C.profile (w' + tangentialCoord y) - C.profile w' < verticalCoord y
        linarith
      · have hm : w_coord + y ∈ {u | u ∈ boundaryCylinder 3 r_z M_z ∧
            C.profile (tangentialCoord u) < verticalCoord u} := by
          refine ⟨hcyl_map y hyc, ?_⟩
          rw [show tangentialCoord (w_coord + y) = w' + tangentialCoord y from
            map_add tangentialCoordL w_coord y,
            show verticalCoord (w_coord + y) = C.profile w' + verticalCoord y from by
              rw [verticalCoord_apply_of_pos (by omega : 0 < 3), PiLp.add_apply,
                ← verticalCoord_apply_of_pos (by omega : 0 < 3), hw_vert,
                ← verticalCoord_apply_of_pos (by omega : 0 < 3)]]
          change C.profile (w' + tangentialCoord y) - C.profile w' < verticalCoord y at hlt
          linarith
        rw [← hmatch1] at hm
        exact C.mem_image_toCoord.1 hm.1
    · ext y
      simp only [mem_inter_iff, Cw.mem_image_toCoord, mem_ofPred_eq, hfrom_eq]
      refine ⟨fun ⟨hfr, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, heq⟩ ↦ ⟨?_, hyc⟩⟩
      · have hm : w_coord + y ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder 3 r_z M_z :=
          ⟨C.mem_image_toCoord.2 hfr, hcyl_map y hyc⟩
        rw [hmatch2] at hm
        have heq' := hm.2
        rw [show tangentialCoord (w_coord + y) = w' + tangentialCoord y from
          map_add tangentialCoordL w_coord y,
          show verticalCoord (w_coord + y) = C.profile w' + verticalCoord y from by
            rw [verticalCoord_apply_of_pos (by omega : 0 < 3), PiLp.add_apply,
              ← verticalCoord_apply_of_pos (by omega : 0 < 3), hw_vert,
              ← verticalCoord_apply_of_pos (by omega : 0 < 3)]] at heq'
        change verticalCoord y = C.profile (w' + tangentialCoord y) - C.profile w'
        linarith
      · have hm : w_coord + y ∈ {u | u ∈ boundaryCylinder 3 r_z M_z ∧
            verticalCoord u = C.profile (tangentialCoord u)} := by
          refine ⟨hcyl_map y hyc, ?_⟩
          rw [show tangentialCoord (w_coord + y) = w' + tangentialCoord y from
            map_add tangentialCoordL w_coord y,
            show verticalCoord (w_coord + y) = C.profile w' + verticalCoord y from by
              rw [verticalCoord_apply_of_pos (by omega : 0 < 3), PiLp.add_apply,
                ← verticalCoord_apply_of_pos (by omega : 0 < 3), hw_vert,
                ← verticalCoord_apply_of_pos (by omega : 0 < 3)]]
          change verticalCoord y = C.profile (w' + tangentialCoord y) - C.profile w' at heq
          linarith
        rw [← hmatch2] at hm
        exact C.mem_image_toCoord.1 hm.1
  have hCw_norm : ∀ y' ∈ ball (0 : NsEuc2) r₀,
      nsChartOutNormal Cw y' =
        ‖∇ φ (chartGraphMap Cw y')‖⁻¹ • ∇ φ (chartGraphMap Cw y') := by
    intro y' hy'
    have hmem_rz : w' + y' ∈ ball (0 : NsEuc2) r_z := by
      rw [mem_ball_zero_iff] at hy' ⊢
      calc ‖w' + y'‖ ≤ ‖w'‖ + ‖y'‖ := norm_add_le _ _
        _ < r_z / 4 + r₀ := add_lt_add hw'_lt hy'
        _ < r_z := by linarith
    have hgmap : chartGraphMap Cw y' = chartGraphMap C (w' + y') := by
      rw [chartGraphMap_apply, chartGraphMap_apply, hfrom_eq]
      congr 1
      ext i
      fin_cases i
      · simp [PiLp.add_apply, euclideanSplitJoin_apply, w', tangentialCoord_apply]
      · simp [PiLp.add_apply, euclideanSplitJoin_apply, w', tangentialCoord_apply]
      · simp only [PiLp.add_apply, euclideanSplitJoin_apply, Cw]
        have hw2 : w_coord 2 = C.profile w' := by
          simpa [verticalCoord_apply_of_pos (by omega : 0 < 3)] using hw_vert
        norm_num
        linarith
    have hgrad_eq : gradient Cw.profile y' = gradient C.profile (w' + y') := by
      have hfd : fderiv ℝ Cw.profile y' = fderiv ℝ C.profile (w' + y') := by
        have hadd : HasFDerivAt (fun a : NsEuc2 ↦ w' + a)
            (ContinuousLinearMap.id ℝ NsEuc2) y' :=
          (hasFDerivAt_const_add_iff w').2 (hasFDerivAt_id y')
        have hc := ((hcd.differentiable (by norm_num)) (w' + y')).hasFDerivAt.comp y' hadd
        rw [ContinuousLinearMap.comp_id] at hc
        exact (hc.sub_const (C.profile w')).fderiv
      simp [gradient, hfd]
    have hJ_eq : chartSurfaceJacobian Cw y' = chartSurfaceJacobian C (w' + y') := by
      simp [chartSurfaceJacobian_apply, hgrad_eq]
    have hN_eq : nsChartOutNormal Cw y' = nsChartOutNormal C (w' + y') := by
      simp [chartOutwardNormal_def, Cw, hJ_eq, hgrad_eq]
    rw [hN_eq, hgmap]
    exact hnorm (w' + y') hmem_rz
  exact ⟨Cw, rfl, by simp [Cw], hCw_cd, hCw_bd, hCw_match, hCw_norm⟩

/-- **Uniform `C^3` and `C^{1,1}` boundary charts on smooth convex sublevel sets.**
For every smooth convex function `φ : ℝ³ → ℝ` with `φ 0 < 0` whose sublevel set
`Ω = {x | φ x < 0}` is bounded, `Ω` satisfies `HasCkHolderBoundary 1 1 r₀ M Ω` and admits
uniform `C^3` charts at every `z ∈ frontier Ω` whose outward normal equals
`‖∇ φ‖⁻¹ • ∇ φ`. -/
theorem exists_smooth_convex_levelSet_charts {φ : Euclid3 → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_conv : ConvexOn ℝ univ φ) (hφ0 : φ 0 < 0)
    (hbdd : IsBounded {x : Euclid3 | φ x < 0}) :
    let Ω : Set Euclid3 := {x : Euclid3 | φ x < 0}
    frontier Ω = {x : Euclid3 | φ x = 0} ∧
    (∀ z ∈ frontier Ω, ∇ φ z ≠ 0) ∧
    ∃ r₀ M : ℝ, 0 < r₀ ∧ 0 < M ∧ HasCkHolderBoundary 1 1 r₀ M Ω ∧
      ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart 3,
        C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
        (∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
        C.MatchesCylinder r₀ M Ω ∧
        ∀ y' ∈ ball (0 : NsEuc2) r₀,
          nsChartOutNormal C y' =
            ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y') := by
  intro Ω
  have hΩ_open : IsOpen Ω := isOpen_lt hφ_cd.continuous continuous_const
  have hfr : frontier Ω = {x : Euclid3 | φ x = 0} :=
    frontier_sublevel_of_convex hφ_cd.continuous hφ_conv hφ0
  have hgrad_ne : ∀ z ∈ frontier Ω, ∇ φ z ≠ 0 := fun z hz ↦
    gradient_ne_zero_on_sublevel_frontier (hφ_cd.differentiable (by simp)) hφ_conv hφ0
      ((Set.ext_iff.1 hfr z).1 hz)
  refine ⟨hfr, hgrad_ne, ?_⟩
  choose C_loc r_loc M_loc hrloc hMloc hcent hprof0 hcd hbd hmatch hnorm using
    fun z : frontier Ω ↦
      exists_local_c3_chart_of_levelSet hφ_cd hφ_conv hφ0 ((Set.ext_iff.1 hfr z.val).1 z.property)
  let δ : frontier Ω → ℝ := fun z ↦ min (r_loc z / 4) (r_loc z / (4 * (1 + M_loc z)))
  have hδ_pos : ∀ z : frontier Ω, 0 < δ z := fun z ↦ by
    have := hrloc z; have := hMloc z; positivity
  have hfr_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hs_cov⟩ := hfr_cpt.elim_finite_subcover
    (fun z : frontier Ω ↦ ball z.val (δ z))
    (fun z ↦ isOpen_ball)
    (fun w hw ↦ mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hδ_pos ⟨w, hw⟩)⟩)
  let M : ℝ := 1 + ∑ z ∈ s, (2 * M_loc z)
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ z ∈ s, (2 * M_loc z) := Finset.sum_nonneg fun z _ ↦ by linarith [hMloc z]
    linarith
  have h2Mz_le : ∀ z ∈ s, 2 * M_loc z ≤ M := fun z hzs ↦ by
    have hle : 2 * M_loc z ≤ ∑ u ∈ s, (2 * M_loc u) :=
      Finset.single_le_sum (f := fun u ↦ 2 * M_loc u) (fun u _ ↦ by linarith [hMloc u]) hzs
    linarith
  by_cases hs_ne : s.Nonempty
  · let r₀ : ℝ := s.inf' hs_ne fun z ↦ r_loc z / (4 * (2 * M + 2))
    have hr₀_pos : 0 < r₀ := by
      rw [Finset.lt_inf'_iff]
      intro z _; have := hrloc z; positivity
    have hcharts_c3 : ∀ w ∈ frontier Ω, ∃ Cw : BoundaryGraphChart 3,
        Cw.center = w ∧ Cw.profile 0 = 0 ∧ ContDiff ℝ 3 Cw.profile ∧
        (∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m Cw.profile y'‖ ≤ M) ∧
        Cw.MatchesCylinder r₀ M Ω ∧
        ∀ y' ∈ ball (0 : NsEuc2) r₀,
          nsChartOutNormal Cw y' =
            ‖∇ φ (chartGraphMap Cw y')‖⁻¹ • ∇ φ (chartGraphMap Cw y') := by
      intro w hw
      rcases mem_iUnion₂.1 (hs_cov hw) with ⟨z, hzs, hwz⟩
      have hr₀_z : r₀ ≤ r_loc z / (4 * (2 * M + 2)) := Finset.inf'_le _ hzs
      have hMr₀ : (2 * M + 2) * r₀ ≤ r_loc z / 4 := by
        calc (2 * M + 2) * r₀ ≤ (2 * M + 2) * (r_loc z / (4 * (2 * M + 2))) :=
              mul_le_mul_of_nonneg_left hr₀_z (by positivity)
          _ = r_loc z / 4 := by field_simp [show (2 * M + 2 : ℝ) ≠ 0 by positivity]
      have hr₀_le : r₀ ≤ r_loc z / 4 := by nlinarith
      exact recenter_c3_chart (hrloc z) (hMloc z) (hprof0 z) (hcd z) (hbd z) (hmatch z)
        (hnorm z) hw (by rwa [hcent z]) hr₀_pos (h2Mz_le z hzs) hr₀_le hMr₀
    have hC11 : HasCkHolderBoundary 1 1 r₀ M Ω := by
      refine hasCkHolderBoundary_iff.2 ⟨by omega, le_rfl, zero_le_one, le_rfl, hr₀_pos, hM_pos,
        hΩ_open, fun w hw ↦ ?_⟩
      obtain ⟨Cw, hcw, hp0, hcd3, hbd2, hmc, _⟩ := hcharts_c3 w hw
      have hcd1 : ContDiff ℝ 1 Cw.profile := hcd3.of_le (by norm_num)
      have hdiff1 : Differentiable ℝ (iteratedFDeriv ℝ 1 Cw.profile) :=
        ((hcd3.iteratedFDeriv_right (m := 1) (by norm_num)).of_le (by norm_num)).differentiable
          one_ne_zero
      have hfd1_bd : ∀ a : NsEuc2,
          ‖fderiv ℝ (iteratedFDeriv ℝ 1 Cw.profile) a‖ ≤ M := fun a ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact hbd2 2 le_rfl a
      refine ⟨Cw, hcw, hp0, by simpa using hcd1, fun m hm a ↦ hbd2 m (hm.trans (by omega)) a,
        fun _ a b ↦ ?_, hmc⟩
      simpa only [Real.rpow_one] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff1 x)
          (fun x _ ↦ hfd1_bd x) (mem_univ b) (mem_univ a)
    exact ⟨r₀, M, hr₀_pos, hM_pos, hC11, hcharts_c3⟩
  · have hfr_empty : frontier Ω = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      have := hs_cov hw
      simp [hs_ne] at this
    refine ⟨1, 1, one_pos, one_pos, ?_, fun z hz ↦ (hfr_empty ▸ hz).elim⟩
    exact hasCkHolderBoundary_iff.2 ⟨by omega, le_rfl, zero_le_one, le_rfl, one_pos, one_pos,
      hΩ_open, fun z hz ↦ (hfr_empty ▸ hz).elim⟩

/-! ### Mollified Minkowski gauge exhaustion of a bounded open convex domain -/

private lemma gauge_bounds_and_lipschitz {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hconv : Convex ℝ Ω) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : ball (0 : Euclid3) r ⊆ Ω) (hsub : Ω ⊆ ball (0 : Euclid3) R) :
    (∀ x : Euclid3, gauge Ω x ≤ ‖x‖ / r) ∧
    (∀ x : Euclid3, ‖x‖ / R ≤ gauge Ω x) ∧
    (∀ x y : Euclid3, |gauge Ω x - gauge Ω y| ≤ r⁻¹ * ‖x - y‖) ∧
    ConvexOn ℝ univ (gauge Ω) ∧
    {x : Euclid3 | gauge Ω x < 1} = Ω := by
  have h0 : (0 : Euclid3) ∈ Ω := hball (mem_ball_self hr)
  have habs : Absorbent ℝ Ω := absorbent_nhds_zero (hΩ.mem_nhds h0)
  have hle : ∀ x : Euclid3, gauge Ω x ≤ ‖x‖ / r := fun x ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let a : ℝ := ‖x‖ / r + ε / 2
    have ha : 0 < a := by positivity
    have hx_mem : a⁻¹ • x ∈ Ω := by
      refine hball ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
        inv_mul_lt_iff₀ ha]
      have : r * a = ‖x‖ + r * (ε / 2) := by
        simp only [a]; field_simp [hr.ne']
      linarith [mul_pos hr (half_pos hε)]
    have hmem_smul : x ∈ a • Ω := ⟨a⁻¹ • x, hx_mem, smul_inv_smul₀ ha.ne' x⟩
    exact (gauge_le_of_mem ha.le hmem_smul).trans_lt (by dsimp only [a]; linarith)
  have hge : ∀ x : Euclid3, ‖x‖ / R ≤ gauge Ω x := fun x ↦ by
    by_cases hx0 : x = 0
    · simp [hx0, gauge_zero]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hle0 : ‖x‖ / R - ε ≤ 0
      · linarith [gauge_nonneg (s := Ω) x]
      · let a : ℝ := ‖x‖ / R - ε
        have ha : 0 < a := not_le.1 hle0
        have hnot : x ∉ a • Ω := by
          rintro ⟨y, hy, hxy⟩
          dsimp only at hxy
          have hyR : ‖y‖ < R := mem_ball_zero_iff.1 (hsub hy)
          have hnorm : ‖a • y‖ < ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg ha.le]
            calc a * ‖y‖ < a * R := mul_lt_mul_of_pos_left hyR ha
              _ = ‖x‖ - ε * R := by simp only [a]; field_simp [hR.ne']
              _ < ‖x‖ := by linarith [mul_pos hε hR]
          rw [hxy] at hnorm
          exact hnorm.ne rfl
        have hstar : StarConvex ℝ 0 Ω := hconv.starConvex h0
        have hle_g := le_gauge_of_notMem hstar (habs x) hnot
        linarith
  have hlip : ∀ x y : Euclid3, |gauge Ω x - gauge Ω y| ≤ r⁻¹ * ‖x - y‖ := by
    intro x y
    have h1 : gauge Ω x - gauge Ω y ≤ r⁻¹ * ‖x - y‖ := by
      have hadd := gauge_add_le hconv habs (x - y) y
      rw [sub_add_cancel] at hadd
      have := hle (x - y)
      rw [div_eq_inv_mul] at this
      linarith
    have h2 : gauge Ω y - gauge Ω x ≤ r⁻¹ * ‖x - y‖ := by
      have hadd := gauge_add_le hconv habs (y - x) x
      rw [sub_add_cancel] at hadd
      have := hle (y - x)
      rw [div_eq_inv_mul, norm_sub_rev] at this
      linarith
    exact abs_le.2 ⟨by linarith, h1⟩
  have hgc : ConvexOn ℝ univ (gauge Ω) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    calc gauge Ω (a • x + b • y) ≤ gauge Ω (a • x) + gauge Ω (b • y) :=
          gauge_add_le hconv habs _ _
      _ = a * gauge Ω x + b * gauge Ω y := by
          simp only [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul]
  have hset : {x : Euclid3 | gauge Ω x < 1} = Ω :=
    setOfPred_gauge_lt_one_eq_self_of_isOpen hconv h0 hΩ
  exact ⟨hle, hge, hlip, hgc, hset⟩

private lemma convexOn_mollified_gauge {g : Euclid3 → ℝ} (hg_cont : Continuous g)
    (hg_conv : ConvexOn ℝ univ g) (ρ : ContDiffBump (0 : Euclid3)) :
    ConvexOn ℝ univ (ρ.normed (volume : Measure Euclid3) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      (volume : Measure Euclid3)] g) := by
  let ψ := ρ.normed (volume : Measure Euclid3) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
    (volume : Measure Euclid3)] g
  have hint : ∀ x : Euclid3,
      Integrable (fun y : Euclid3 ↦ ρ.normed (volume : Measure Euclid3) y * g (x - y))
        volume := by
    intro x
    have hcont : Continuous fun y : Euclid3 ↦
        ρ.normed (volume : Measure Euclid3) y * g (x - y) :=
      ρ.continuous_normed.mul (hg_cont.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  change ∫ y : Euclid3, ρ.normed volume y * g ((a • x₁ + b • x₂) - y) ≤
    a * (∫ y : Euclid3, ρ.normed volume y * g (x₁ - y)) +
    b * (∫ y : Euclid3, ρ.normed volume y * g (x₂ - y))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x₁).const_mul a) ((hint x₂).const_mul b)]
  refine integral_mono (hint (a • x₁ + b • x₂))
    (((hint x₁).const_mul a).add ((hint x₂).const_mul b)) fun y ↦ ?_
  have hpt : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc (a • x₁ + b • x₂) - y = (a • x₁ + b • x₂) - (a + b) • y := by
          rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by
          rw [add_smul, smul_sub, smul_sub]; abel
  have hconv_y := hg_conv.2 (mem_univ (x₁ - y)) (mem_univ (x₂ - y)) ha hb hab
  rw [← hpt] at hconv_y
  have hρnn : 0 ≤ ρ.normed (volume : Measure Euclid3) y := ρ.nonneg_normed y
  have hmul := mul_le_mul_of_nonneg_left hconv_y hρnn
  simp only [smul_eq_mul] at hmul
  linarith

/-- **Smooth convex inner exhaustion of a bounded open convex domain.**
Every bounded open convex set `Ω ⊆ ℝ³` containing `0` admits a monotone sequence of bounded
open convex smooth sublevel domains `Ω_k = {φ_k < 0}` with `closure (Ω_k k) ⊆ Ω`, exhausting
every compact subset of `Ω`, where each `Ω_k k` has `HasCkHolderBoundary 1 1 r₀ M (Ω_k k)`
and admits uniform `C^3` charts matching `‖∇ (φ_k k)‖⁻¹ • ∇ (φ_k k)`. -/
theorem exists_smooth_convex_exhaustion {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) (hconv : Convex ℝ Ω) (h0 : (0 : Euclid3) ∈ Ω) :
    ∃ (Ω_k : ℕ → Set Euclid3) (φ_k : ℕ → Euclid3 → ℝ),
      (∀ k, Ω_k k = {x : Euclid3 | φ_k k x < 0}) ∧
      (∀ k, ContDiff ℝ ∞ (φ_k k) ∧ ConvexOn ℝ univ (φ_k k) ∧ φ_k k 0 < 0) ∧
      (∀ k, IsOpen (Ω_k k) ∧ IsBounded (Ω_k k) ∧ Convex ℝ (Ω_k k) ∧
        closure (Ω_k k) ⊆ Ω) ∧
      Monotone Ω_k ∧
      (∀ K : Set Euclid3, IsCompact K → K ⊆ Ω → ∃ k : ℕ, K ⊆ Ω_k k) ∧
      (∀ k, frontier (Ω_k k) = {x : Euclid3 | φ_k k x = 0} ∧
        ∀ z ∈ frontier (Ω_k k), ∇ (φ_k k) z ≠ 0) ∧
      (∀ k, ∃ r₀ M : ℝ, 0 < r₀ ∧ 0 < M ∧
        HasCkHolderBoundary 1 1 r₀ M (Ω_k k) ∧
        ∀ z ∈ frontier (Ω_k k), ∃ C : BoundaryGraphChart 3,
          C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
          (∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
          C.MatchesCylinder r₀ M (Ω_k k) ∧
          ∀ y' ∈ ball (0 : NsEuc2) r₀,
            nsChartOutNormal C y' =
              ‖∇ (φ_k k) (chartGraphMap C y')‖⁻¹ •
                ∇ (φ_k k) (chartGraphMap C y')) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ 0 h0
  obtain ⟨R, hsub_R⟩ := hbdd.subset_ball (0 : Euclid3)
  have hR : 0 < R := pos_of_mem_ball (hsub_R h0)
  obtain ⟨hg_le, _, hg_lip, hg_conv, hg_set⟩ :=
    gauge_bounds_and_lipschitz hΩ hconv hr hR hball hsub_R
  have hg_cont : Continuous (gauge Ω) := by
    refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨r * ε, mul_pos hr hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    calc |gauge Ω y - gauge Ω x| ≤ r⁻¹ * ‖y - x‖ := hg_lip y x
      _ < r⁻¹ * (r * ε) := mul_lt_mul_of_pos_left hy (inv_pos.2 hr)
      _ = ε := by field_simp [hr.ne']
  let ε : ℕ → ℝ := fun k ↦ r / (4 * (3 : ℝ) ^ (k + 1))
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  let ρ : ℕ → ContDiffBump (0 : Euclid3) := fun k ↦
    ⟨ε k / 2, ε k, half_pos (hε_pos k), half_lt_self (hε_pos k)⟩
  let ψ_k : ℕ → Euclid3 → ℝ := fun k ↦
    (ρ k).normed (volume : Measure Euclid3) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      (volume : Measure Euclid3)] gauge Ω
  let c_k : ℕ → ℝ := fun k ↦ 1 - 2 * (ε k / r)
  let φ_k : ℕ → Euclid3 → ℝ := fun k x ↦ ψ_k k x - c_k k
  let Ω_k : ℕ → Set Euclid3 := fun k ↦ {x : Euclid3 | φ_k k x < 0}
  have hψ_dist : ∀ k x, |ψ_k k x - gauge Ω x| ≤ ε k / r := fun k x ↦ by
    have h := (ρ k).dist_normed_convolution_le (μ := (volume : Measure Euclid3))
      hg_cont.aestronglyMeasurable (x₀ := x) (ε := ε k / r) fun y hy ↦ by
        rw [Real.dist_eq]
        rw [mem_ball, dist_eq_norm] at hy
        calc |gauge Ω y - gauge Ω x| ≤ r⁻¹ * ‖y - x‖ := hg_lip y x
          _ ≤ r⁻¹ * ε k := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.2 hr.le)
          _ = ε k / r := by ring
    simpa [ψ_k, Real.dist_eq] using h
  have hε_div : ∀ k : ℕ, ε k / r = 1 / (4 * (3 : ℝ) ^ (k + 1)) := fun k ↦ by
    simp only [ε]; field_simp [hr.ne']
  have hε_le : ∀ k : ℕ, ε k / r ≤ 1 / 12 := fun k ↦ by
    rw [hε_div]
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (12 : ℝ) ≤ 4 * (3 : ℝ) ^ (k + 1) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hφ_props : ∀ k,
      ContDiff ℝ ∞ (φ_k k) ∧ ConvexOn ℝ univ (φ_k k) ∧ φ_k k 0 < 0 := by
    intro k
    have hψ_cd : ContDiff ℝ ∞ (ψ_k k) :=
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ (ρ k).contDiff_normed
        hg_cont.locallyIntegrable
    have hψ_conv : ConvexOn ℝ univ (ψ_k k) := convexOn_mollified_gauge hg_cont hg_conv (ρ k)
    have hφ_cd : ContDiff ℝ ∞ (φ_k k) := hψ_cd.sub contDiff_const
    have hφ_conv : ConvexOn ℝ univ (φ_k k) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hc := hψ_conv.2 (mem_univ x) (mem_univ y) ha hb hab
      change ψ_k k (a • x + b • y) - c_k k ≤ a * (ψ_k k x - c_k k) + b * (ψ_k k y - c_k k)
      have hc_eq : a * c_k k + b * c_k k = c_k k := by rw [← add_mul, hab, one_mul]
      simp only [smul_eq_mul] at hc
      linarith
    have h0_neg : φ_k k 0 < 0 := by
      have hd := (abs_le.1 (hψ_dist k 0)).2
      rw [gauge_zero, sub_zero] at hd
      have h12 := hε_le k
      simp only [φ_k, c_k]
      linarith
    exact ⟨hφ_cd, hφ_conv, h0_neg⟩
  have hcl_sub : ∀ k, closure (Ω_k k) ⊆ Ω := fun k x hx ↦ by
    have hle : φ_k k x ≤ 0 :=
      closure_minimal (fun y hy ↦ (hy : φ_k k y < 0).le)
        (isClosed_le (hφ_props k).1.continuous continuous_const) hx
    have hd := (abs_le.1 (hψ_dist k x)).1
    have hεk : 0 < ε k / r := div_pos (hε_pos k) hr
    have hgx : gauge Ω x < 1 := by
      simp only [φ_k, c_k] at hle
      linarith
    rw [← hg_set]
    exact hgx
  have hΩk_props : ∀ k, IsOpen (Ω_k k) ∧ IsBounded (Ω_k k) ∧ Convex ℝ (Ω_k k) ∧
      closure (Ω_k k) ⊆ Ω := fun k ↦
    ⟨isOpen_lt (hφ_props k).1.continuous continuous_const,
      hbdd.subset (subset_closure.trans (hcl_sub k)),
      by simpa [Ω_k] using (hφ_props k).2.1.convex_lt 0,
      hcl_sub k⟩
  have hmono : Monotone Ω_k := by
    refine monotone_nat_of_le_succ fun k x hx ↦ ?_
    have h1 := (abs_le.1 (hψ_dist k x)).1
    have h2 := (abs_le.1 (hψ_dist (k + 1) x)).2
    have hstep : 3 * (ε (k + 1) / r) = ε k / r := by
      rw [hε_div, hε_div, pow_succ]
      field_simp
    simp only [Ω_k, mem_ofPred_eq, φ_k, c_k] at hx ⊢
    linarith
  have hexh : ∀ K : Set Euclid3, IsCompact K → K ⊆ Ω → ∃ k : ℕ, K ⊆ Ω_k k := by
    intro K hK hKΩ
    have hcov : K ⊆ ⋃ k : ℕ, Ω_k k := fun x hx ↦ by
      have hgx : gauge Ω x < 1 := by rw [← hg_set] at hKΩ; exact hKΩ hx
      have hpos : 0 < 1 - gauge Ω x := sub_pos.2 hgx
      have hlim : Tendsto (fun k : ℕ ↦ 3 * (ε k / r)) atTop (𝓝 0) := by
        have hrew : (fun k : ℕ ↦ 3 * (ε k / r)) =
            fun k : ℕ ↦ (1 / 4 : ℝ) * ((1 / 3 : ℝ) ^ k) := by
          ext k
          rw [hε_div, pow_succ']
          field_simp
          rw [← mul_pow]
          norm_num
        rw [hrew]
        have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 3 : ℝ) < 1)
        simpa using ht.const_mul (1 / 4 : ℝ)
      obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
      refine mem_iUnion.2 ⟨k, ?_⟩
      have hd := (abs_le.1 (hψ_dist k x)).2
      simp only [Ω_k, mem_ofPred_eq, φ_k, c_k]
      linarith
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover Ω_k (fun k ↦ (hΩk_props k).1) hcov
    refine ⟨s.sup id, fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.1 (hs hx) with ⟨k, hks, hxk⟩
    exact hmono (Finset.le_sup (f := id) hks) hxk
  choose hfr_k hgrad_k hcharts_k using fun k ↦
    exists_smooth_convex_levelSet_charts (hφ_props k).1 (hφ_props k).2.1 (hφ_props k).2.2
      (hΩk_props k).2.1
  exact ⟨Ω_k, φ_k, fun _ ↦ rfl, hφ_props, hΩk_props, hmono, hexh,
    fun k ↦ ⟨hfr_k k, hgrad_k k⟩, hcharts_k⟩

end SmoothConvexExhaustion

end MeasureTheory
