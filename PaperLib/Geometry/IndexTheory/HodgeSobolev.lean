/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Chart Sobolev Localization and Global Rellich–Kondrachov Compactness

Building on `PaperLib.Geometry.IndexTheory.HodgeSpace`, this module proves:

1. **Chart coordinate localization (`chartCoordL2`, `chartCoordH1`)**:
   bounded linear maps from `FormL2 o hkl` and `FormH1 o hkl` into
   `Lp ℝ 2 (volume.restrict (ball 0 R))` and `W1p volume (ballOpen m R) 2`, constructed from the
   local Gårding inequality and the global cutoff energy bound `exists_cutoff_energy_bound`.
2. **Global Rellich–Kondrachov compactness (`isCompactOperator_toL2`)**:
   using a finite `HodgeChart` cover, a squared smooth partition of unity, and local `W^{1,2} → L²`
   compactness (`W1p.isCompactOperator_value_restrictL`), the inclusion
   `toL2 : FormH1 o hkl →L[ℝ] FormL2 o hkl` is a compact operator.
-/

public section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient Manifold InnerProductSpace ENNReal BigOperators

noncomputable section

namespace TauCeti

namespace HodgeSobolev

open HodgeLocal

/-! ### Section 1: Chart Coordinate Localization into `L²` and `W^{1,2}` -/

/-- The open ball `ball 0 R` in `Euc m` packaged as an `Opens (Euc m)`. -/
abbrev ballOpen (m : ℕ) (R : ℝ) : Opens (Euc m) :=
  ⟨Metric.ball (0 : Euc m) R, Metric.isOpen_ball⟩

theorem coe_ballOpen (m : ℕ) (R : ℝ) : (ballOpen m R : Set (Euc m)) = Metric.ball 0 R := rfl

/-- Smooth radial cutoff on `Euc m` equal to `1` on `closedBall 0 R` and supported in
`closedBall 0 (2 * R)`. -/
private def radialBump {m : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Euc m) :=
  ⟨R, 2 * R, hR, by linarith⟩

private def radialBumpFun {m : ℕ} {R : ℝ} (hR : 0 < R) : C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨radialBump hR, (((radialBump hR).contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contMDiff⟩

private theorem radialBumpFun_apply {m : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc m) :
    radialBumpFun (m := m) hR x = radialBump (m := m) hR x := rfl

private theorem hasCompactSupport_radialBumpFun {m : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBumpFun (m := m) hR : Euc m → ℝ) :=
  (radialBump hR).hasCompactSupport

/-- Squared norm of the Euclidean gradient in terms of directional derivatives along `stdBasis m`.
-/
private theorem norm_gradient_sq_eq_sum_fderiv {m : ℕ} (u : Euc m → ℝ) (x : Euc m) :
    ‖∇ u x‖ ^ 2 = ∑ q : Fin m, (fderiv ℝ u x (stdBasis m q)) ^ 2 := by
  have h := (stdBasis m).sum_sq_inner_right (∇ u x)
  rw [← h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [real_inner_comm, inner_gradient_left]

section ChartLocalization

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  [NeZero m]

private theorem integral_sq_coord_le_ofSmoothL2 {o : Manifold.Orientation (𝓡 m) M (Fin m)}
    {k l : ℕ} (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k),
      ∫ x in Metric.ball (0 : Euc m) R, (c.coord α I x) ^ 2 ≤
        C * ‖ofSmoothL2 o hkl α‖ ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let b := radialBump (m := m) hR
  let χ := radialBumpFun (m := m) hR
  have hχ := hasCompactSupport_radialBumpFun (m := m) hR
  let χM : C^∞⟮𝓡 m, M; ℝ⟯ := c.pushFun χ hχ
  obtain ⟨c₁, hc₁, _, _, hfw⟩ :=
    c.exists_formWeight_bounds k (isCompact_closedBall (0 : Euc m) (2 * R))
  refine ⟨c₁⁻¹, inv_nonneg.mpr hc₁.le, fun α I ↦ ?_⟩
  let αc : SmoothForm (𝓡 m) M ℝ k := SmoothForm.funSMulₗ χM α
  have hsupp_αc : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αc.val ⊆
      c.e '' closedBall (0 : Euc m) (2 * R) := by
    have h1 :
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αc.val ⊆ tsupport (χM : M → ℝ) :=
      closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
        simp only [αc, SmoothForm.coe_funSMulₗ, h0, zero_smul]; rfl)) (isClosed_tsupport _)
    refine h1.trans ((c.tsupport_pushFun_subset χ hχ).trans (image_mono ?_))
    have hts : tsupport (χ : Euc m → ℝ) = closedBall (0 : Euc m) (2 * R) := b.tsupport_eq
    exact hts.subset
  have hcomp_αc : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αc.val) :=
    ((isCompact_closedBall (0 : Euc m) (2 * R)).image
      c.localDiffeo.contMDiff.continuous).of_isClosed_subset
      (isClosed_tsupport _) hsupp_αc
  have hrange_αc :
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αc.val ⊆ Set.range c.e :=
    hsupp_αc.trans (image_subset_range _ _)
  have hle_M : integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
      (αc.val y) (αc.val y) • riemannianVolumeForm o y) ≤ ‖ofSmoothL2 o hkl α‖ ^ 2 := by
    rw [norm_ofSmoothL2_sq, ← coe_innerTopForm o hkl αc αc, ← coe_innerTopForm o hkl α α]
    refine integralTopForm_le_smooth o (innerTopForm o hkl αc αc) (innerTopForm o hkl α α)
      fun y b_y hb_y ↦ ?_
    let _ := o.fact_finrank_tangentSpace y
    have hvol : 0 ≤ riemannianVolumeForm o y b_y := by
      rw [riemannianVolumeForm_apply]
      exact (Orientation.volumeForm_apply_pos_iff.2 hb_y).le
    have hbound : 0 ≤ χM y ∧ χM y ≤ 1 :=
      c.pushFun_mem_Icc χ hχ (fun x ↦ ⟨b.nonneg, b.le_one⟩) y
    have hsq1 : (χM y) ^ 2 ≤ 1 := by nlinarith
    have hpt : alternatingFormInner (TangentSpace (𝓡 m) y) k (αc.val y) (αc.val y) =
        (χM y) ^ 2 * alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (α.val y) := by
      rw [SmoothForm.coe_funSMulₗ]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq]
      ring
    have hnn := alternatingFormInner_self_nonneg (α.val y)
    have hle1 : alternatingFormInner (TangentSpace (𝓡 m) y) k (αc.val y) (αc.val y) ≤
        alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (α.val y) := by
      rw [hpt]
      exact mul_le_of_le_one_left hnn hsq1
    simpa only [coe_innerTopForm, smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_right hle1 hvol
  have hchart :=
    c.integral_inner_eq_integral_formWeight hm hkl αc αc (.inl ⟨hcomp_αc, hrange_αc⟩)
  have hpt_fw : ∀ x : Euc m,
      c₁ * (c.coord αc I x) ^ 2 ≤
        ∑ J : MultiIdx m k, ∑ K : MultiIdx m k,
          c.formWeight k x J K * c.coord αc J x * c.coord αc K x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Euc m) (2 * R)
    · have hlow := (hfw x hx (fun J ↦ c.coord αc J x)).1
      have hsingle : (c.coord αc I x) ^ 2 ≤ ∑ J : MultiIdx m k, (c.coord αc J x) ^ 2 :=
        Finset.single_le_sum (f := fun J ↦ (c.coord αc J x) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ I)
      nlinarith
    · have h0 : ∀ J, c.coord αc J x = 0 := fun J ↦ by
        rw [c.coord_funSMul, c.pushFun_apply_e, radialBumpFun_apply]
        have hbx : b x = 0 :=
          image_eq_zero_of_notMem_tsupport (by rw [b.tsupport_eq]; exact hx)
        rw [hbx, zero_mul]
      simp [h0]
  have hint_lhs : Integrable (fun x : Euc m ↦ c₁ * (c.coord αc I x) ^ 2) := by
    have hcont : Continuous (fun x : Euc m ↦ c₁ * (c.coord αc I x) ^ 2) :=
      ((c.contDiff_coord αc I).continuous.pow 2).const_mul c₁
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euc m) (2 * R)) fun x hx ↦ ?_
    by_contra hnot
    have hbx : b x = 0 :=
      image_eq_zero_of_notMem_tsupport (by rw [b.tsupport_eq]; exact hnot)
    apply hx
    dsimp only
    rw [c.coord_funSMul, c.pushFun_apply_e, radialBumpFun_apply, hbx]
    simp
  have hint_rhs : Integrable (fun x : Euc m ↦ ∑ J : MultiIdx m k, ∑ K : MultiIdx m k,
      c.formWeight k x J K * c.coord αc J x * c.coord αc K x) := by
    refine (continuous_finsetSum _ fun J _ ↦ continuous_finsetSum _ fun K _ ↦
      ((c.contDiff_formWeight k J K).continuous.mul (c.contDiff_coord αc J).continuous).mul
        (c.contDiff_coord αc K).continuous).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euc m) (2 * R)) fun x hx ↦ ?_
    by_contra hnot
    have hbx : b x = 0 :=
      image_eq_zero_of_notMem_tsupport (by rw [b.tsupport_eq]; exact hnot)
    apply hx
    have h0 : ∀ J, c.coord αc J x = 0 := fun J ↦ by
      rw [c.coord_funSMul, c.pushFun_apply_e, radialBumpFun_apply, hbx, zero_mul]
    simp [h0]
  have hint_ball :
      ∫ x in Metric.ball (0 : Euc m) R, (c.coord α I x) ^ 2 ≤
        ∫ x : Euc m, (c.coord αc I x) ^ 2 := by
    have heq_ball :
        ∫ x in Metric.ball (0 : Euc m) R, (c.coord α I x) ^ 2 =
          ∫ x in Metric.ball (0 : Euc m) R, (c.coord αc I x) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [c.coord_funSMul, c.pushFun_apply_e, radialBumpFun_apply]
      have h1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
      rw [h1, one_mul]
    rw [heq_ball]
    refine setIntegral_le_integral ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h := hint_lhs.const_mul c₁⁻¹
    simpa [inv_mul_cancel_left₀ hc₁.ne'] using h
  have hmono : c₁ * ∫ x : Euc m, (c.coord αc I x) ^ 2 ≤
      ∫ x : Euc m, ∑ J : MultiIdx m k, ∑ K : MultiIdx m k,
        c.formWeight k x J K * c.coord αc J x * c.coord αc K x := by
    rw [← integral_const_mul]
    exact integral_mono hint_lhs hint_rhs hpt_fw
  rw [← hchart] at hmono
  have hmul : c₁ * ∫ x in Metric.ball (0 : Euc m) R, (c.coord α I x) ^ 2 ≤
      ‖ofSmoothL2 o hkl α‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hint_ball hc₁.le).trans (hmono.trans hle_M)
  rw [inv_mul_eq_div, le_div_iff₀' hc₁]
  exact hmul

omit [CompactSpace M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
/-- Smooth chart coordinate function on `ball 0 R` lies in `L²(ball 0 R)`. -/
theorem memLp_coord_ball {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k : ℕ}
    {p : M} (c : HodgeChart o p) {R : ℝ} (I : MultiIdx m k) (α : SmoothForm (𝓡 m) M ℝ k) :
    MemLp (c.coord α I) 2 (volume.restrict (Metric.ball (0 : Euc m) R)) :=
  (c.contDiff_coord α I).continuous.continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedBall (0 : Euc m) R) measurableSet_ball ball_subset_closedBall 2

/-- Linear pre-completion `L²` chart coordinate map `PreFormL2 o hkl →ₗ[ℝ] L²(ball 0 R)`. -/
private def preChartCoordL2ₗ {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) (R : ℝ) (I : MultiIdx m k) :
    PreFormL2 o hkl →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Metric.ball (0 : Euc m) R)) where
  toFun u := (memLp_coord_ball c I (PreFormL2.ofPre o hkl u)).toLp
    (c.coord (PreFormL2.ofPre o hkl u) I)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_coord_ball c I (PreFormL2.ofPre o hkl (u + v))).coeFn_toLp,
      (memLp_coord_ball c I (PreFormL2.ofPre o hkl u)).coeFn_toLp,
      (memLp_coord_ball c I (PreFormL2.ofPre o hkl v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_coord_ball c I (PreFormL2.ofPre o hkl u)).toLp
          (c.coord (PreFormL2.ofPre o hkl u) I))
        ((memLp_coord_ball c I (PreFormL2.ofPre o hkl v)).toLp
          (c.coord (PreFormL2.ofPre o hkl v) I))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, map_add, c.coord_add]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [(memLp_coord_ball c I (PreFormL2.ofPre o hkl (r • u))).coeFn_toLp,
      (memLp_coord_ball c I (PreFormL2.ofPre o hkl u)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_coord_ball c I (PreFormL2.ofPre o hkl u)).toLp
        (c.coord (PreFormL2.ofPre o hkl u) I))] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2, map_smul, c.coord_smul]

private theorem preChartCoordL2ₗ_bound {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k) :
    ∃ C : ℝ, ∀ u : PreFormL2 o hkl, ‖preChartCoordL2ₗ hkl c R I u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hCnn, hC⟩ := integral_sq_coord_le_ofSmoothL2 hkl c hR
  refine ⟨Real.sqrt C, fun u ↦ ?_⟩
  obtain ⟨α, rfl⟩ := (PreFormL2.toPre o hkl).surjective u
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hCnn]
  have hval : preChartCoordL2ₗ hkl c R I (PreFormL2.toPre o hkl α) =
      (memLp_coord_ball c I α).toLp (c.coord α I) := by
    simp only [preChartCoordL2ₗ, LinearMap.coe_mk, AddHom.coe_mk, PreFormL2.ofPre_toPre]
  have hnorm : ‖(memLp_coord_ball (R := R) c I α).toLp (c.coord α I)‖ ^ 2 =
      ∫ x in Metric.ball (0 : Euc m) R, (c.coord α I x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coord_ball (R := R) c I α).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
  have hnormL2 : ‖PreFormL2.toPre o hkl α‖ ^ 2 = ‖ofSmoothL2 o hkl α‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PreFormL2.inner_toPre, norm_ofSmoothL2_sq]
  rw [hval, hnorm, hnormL2]
  exact hC α I

/-- Pre-completion `L²` chart coordinate map `PreFormL2 o hkl →L[ℝ] L²(ball 0 R)`. -/
private def preChartCoordL2 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k) :
    PreFormL2 o hkl →L[ℝ] Lp ℝ 2 (volume.restrict (Metric.ball (0 : Euc m) R)) :=
  (preChartCoordL2ₗ hkl c R I).mkContinuous
    (preChartCoordL2ₗ_bound hkl c hR I).choose
    (preChartCoordL2ₗ_bound hkl c hR I).choose_spec

/-- Bounded `L²` chart coordinate extraction `FormL2 o hkl →L[ℝ] L²(ball 0 R)`. -/
def chartCoordL2 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ} (hkl : k + l = m)
    {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k) :
    FormL2 o hkl →L[ℝ] Lp ℝ 2 (volume.restrict (Metric.ball (0 : Euc m) R)) :=
  (preChartCoordL2 hkl c hR I).fromCompletion

/-- On a smooth form, `chartCoordL2` equals the `L²` class of `c.coord α I`. -/
@[simp]
theorem chartCoordL2_ofSmoothL2 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    chartCoordL2 hkl c hR I (ofSmoothL2 o hkl α) =
      (memLp_coord_ball (R := R) c I α).toLp (c.coord α I) := by
  rw [ofSmoothL2_eq_coe]
  refine (ContinuousLinearMap.fromCompletion_apply_coe (preChartCoordL2 hkl c hR I)
    (PreFormL2.toPre o hkl α)).trans ?_
  simp only [preChartCoordL2, LinearMap.mkContinuous_apply, preChartCoordL2ₗ,
    LinearMap.coe_mk, AddHom.coe_mk, PreFormL2.ofPre_toPre]

/-- On a smooth form, `chartCoordL2` agrees a.e. on `ball 0 R` with `c.coord α I`. -/
theorem chartCoordL2_ofSmoothL2_ae {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    (chartCoordL2 hkl c hR I (ofSmoothL2 o hkl α) : Euc m → ℝ)
      =ᵐ[volume.restrict (Metric.ball 0 R)] c.coord α I := by
  rw [chartCoordL2_ofSmoothL2]
  exact (memLp_coord_ball (R := R) c I α).coeFn_toLp

variable [BoundarylessManifold (𝓡 m) M]

/-- Local gradient `L²` bound on `ball 0 R` controlled by the global `H¹` norm of `α`. -/
private theorem integral_norm_gradient_coord_sq_le_ofSmoothH1
    {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ} (hkl : k + l = m)
    {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k),
      ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2 ≤
        C * ‖ofSmoothH1 o hkl α‖ ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let b := radialBump (m := m) hR
  let χ := radialBumpFun (m := m) hR
  have hχ := hasCompactSupport_radialBumpFun (m := m) hR
  let χM : C^∞⟮𝓡 m, M; ℝ⟯ := c.pushFun χ hχ
  obtain ⟨c₀, hc₀, CG, hCG, hG⟩ :=
    c.garding_compactSupport hm hkl (isCompact_closedBall (0 : Euc m) (2 * R))
  obtain ⟨Ccut, hCcut, hcut⟩ := exists_cutoff_energy_bound o hkl χM
  refine ⟨c₀⁻¹ * (Ccut + CG), by positivity, fun α I ↦ ?_⟩
  let αc : SmoothForm (𝓡 m) M ℝ k := SmoothForm.funSMulₗ χM α
  have hsupp_αc : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αc.val ⊆
      c.e '' closedBall (0 : Euc m) (2 * R) := by
    have h1 :
        _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αc.val ⊆ tsupport (χM : M → ℝ) :=
      closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
        simp only [αc, SmoothForm.coe_funSMulₗ, h0, zero_smul]; rfl)) (isClosed_tsupport _)
    refine h1.trans ((c.tsupport_pushFun_subset χ hχ).trans (image_mono ?_))
    have hts : tsupport (χ : Euc m → ℝ) = closedBall (0 : Euc m) (2 * R) := b.tsupport_eq
    exact hts.subset
  have hGα := hG αc hsupp_αc
  have hcutα := hcut α
  have hle_L2 : integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
      (αc.val y) (αc.val y) • riemannianVolumeForm o y) ≤
      integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.val y) (α.val y) • riemannianVolumeForm o y) := by
    rw [← coe_innerTopForm o hkl αc αc, ← coe_innerTopForm o hkl α α]
    refine integralTopForm_le_smooth o (innerTopForm o hkl αc αc) (innerTopForm o hkl α α)
      fun y b_y hb_y ↦ ?_
    let _ := o.fact_finrank_tangentSpace y
    have hvol : 0 ≤ riemannianVolumeForm o y b_y := by
      rw [riemannianVolumeForm_apply]
      exact (Orientation.volumeForm_apply_pos_iff.2 hb_y).le
    have hbound : 0 ≤ χM y ∧ χM y ≤ 1 :=
      c.pushFun_mem_Icc χ hχ (fun x ↦ ⟨b.nonneg, b.le_one⟩) y
    have hsq1 : (χM y) ^ 2 ≤ 1 := by nlinarith
    have hpt : alternatingFormInner (TangentSpace (𝓡 m) y) k (αc.val y) (αc.val y) =
        (χM y) ^ 2 * alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (α.val y) := by
      rw [SmoothForm.coe_funSMulₗ]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq]
      ring
    have hnn := alternatingFormInner_self_nonneg (α.val y)
    have hle1 : alternatingFormInner (TangentSpace (𝓡 m) y) k (αc.val y) (αc.val y) ≤
        alternatingFormInner (TangentSpace (𝓡 m) y) k (α.val y) (α.val y) := by
      rw [hpt]
      exact mul_le_of_le_one_left hnn hsq1
    simpa only [coe_innerTopForm, smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_right hle1 hvol
  have hfderiv_eq : ∀ x ∈ Metric.ball (0 : Euc m) R,
      fderiv ℝ (c.coord α I) x = fderiv ℝ (c.coord αc I) x := by
    intro x hx
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [c.coord_funSMul, c.pushFun_apply_e, radialBumpFun_apply]
    have h1 : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [h1, one_mul]
  have hint_full : Integrable (fun x : Euc m ↦ ∑ J : MultiIdx m k, ∑ q : Fin m,
      (fderiv ℝ (c.coord αc J) x (stdBasis m q)) ^ 2) := by
    have hcont : Continuous (fun x : Euc m ↦ ∑ J : MultiIdx m k, ∑ q : Fin m,
        (fderiv ℝ (c.coord αc J) x (stdBasis m q)) ^ 2) :=
      continuous_finsetSum _ fun J _ ↦ continuous_finsetSum _ fun q _ ↦
        (((c.contDiff_coord αc J).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euc m) (2 * R)) fun x hx ↦ ?_
    by_contra hnot
    apply hx
    have h0 : ∀ J, fderiv ℝ (c.coord αc J) x = 0 := fun J ↦ by
      have hev : c.coord αc J =ᶠ[𝓝 x] fun _ : Euc m ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_closedBall (x := (0 : Euc m)) (ε := 2 * R)).isOpen_compl.mem_nhds
          hnot] with y hy
        rw [c.coord_funSMul, c.pushFun_apply_e, radialBumpFun_apply]
        have hby : b y = 0 :=
          image_eq_zero_of_notMem_tsupport (by rw [b.tsupport_eq]; exact hy)
        rw [hby, zero_mul]
      rw [hev.fderiv_eq, fderiv_const_apply]
    simp [h0]
  have hint_ball :
      ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2 ≤
        ∫ x : Euc m, ∑ J : MultiIdx m k, ∑ q : Fin m,
          (fderiv ℝ (c.coord αc J) x (stdBasis m q)) ^ 2 := by
    have heq :
        ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2 =
          ∫ x in Metric.ball (0 : Euc m) R, ∑ q : Fin m,
            (fderiv ℝ (c.coord αc I) x (stdBasis m q)) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [norm_gradient_sq_eq_sum_fderiv, hfderiv_eq x hx]
    rw [heq]
    have hle_pt : ∀ x ∈ Metric.ball (0 : Euc m) R,
        ∑ q : Fin m, (fderiv ℝ (c.coord αc I) x (stdBasis m q)) ^ 2 ≤
          ∑ J : MultiIdx m k, ∑ q : Fin m, (fderiv ℝ (c.coord αc J) x (stdBasis m q)) ^ 2 :=
      fun x _ ↦ Finset.single_le_sum
        (f := fun J ↦ ∑ q : Fin m, (fderiv ℝ (c.coord αc J) x (stdBasis m q)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ I)
    have hint_I : IntegrableOn (fun x : Euc m ↦ ∑ q : Fin m,
        (fderiv ℝ (c.coord αc I) x (stdBasis m q)) ^ 2) (Metric.ball 0 R) := by
      have hcontI : Continuous (fun x : Euc m ↦ ∑ q : Fin m,
          (fderiv ℝ (c.coord αc I) x (stdBasis m q)) ^ 2) :=
        continuous_finsetSum _ fun q _ ↦
          (((c.contDiff_coord αc I).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
      exact (hcontI.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc m) R)).mono_set ball_subset_closedBall
    exact (setIntegral_mono_on hint_I hint_full.integrableOn measurableSet_ball hle_pt).trans
      (setIntegral_le_integral hint_full
        (ae_of_all _ fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcomb :
      c₀ * ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2 ≤
        (Ccut + CG) * ‖ofSmoothH1 o hkl α‖ ^ 2 := by
    have hL2nn : 0 ≤ integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        (α.val y) (α.val y) • riemannianVolumeForm o y) :=
      RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val
    have hΔnn : 0 ≤ integralTopForm o (fun y ↦ alternatingFormInner (TangentSpace (𝓡 m) y) k
        ((SmoothForm.hodgeLaplacian o hkl α).val y) (α.val y) • riemannianVolumeForm o y) :=
      SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl
        (by simp [compactlySupportedForms_eq_top])
    rw [norm_ofSmoothH1_sq]
    have h1 := mul_le_mul_of_nonneg_left hint_ball hc₀.le
    nlinarith
  calc ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2
      = c₀⁻¹ *
          (c₀ * ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2) := by
        rw [inv_mul_cancel_left₀ hc₀.ne']
    _ ≤ c₀⁻¹ * ((Ccut + CG) * ‖ofSmoothH1 o hkl α‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc₀.le)
    _ = c₀⁻¹ * (Ccut + CG) * ‖ofSmoothH1 o hkl α‖ ^ 2 := by ring

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
/-- Smooth chart coordinate lifted to `W^{1,2}(ball 0 R)`. -/
private def smoothCoordW1p {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k : ℕ}
    {p : M} (c : HodgeChart o p) (R : ℝ) (I : MultiIdx m k) (α : SmoothForm (𝓡 m) M ℝ k) :
    W1p volume (ballOpen m R) 2 :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ballOpen m R) (p := 2) isOpen_univ
    ((c.contDiff_coord α I).of_le (by simp)).contDiffOn
    (isCompact_closedBall (0 : Euc m) R) ball_subset_closedBall (subset_univ _)).choose

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
private theorem smoothCoordW1p_value_ae {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k : ℕ}
    {p : M} (c : HodgeChart o p) (R : ℝ) (I : MultiIdx m k) (α : SmoothForm (𝓡 m) M ℝ k) :
    (W1p.value (smoothCoordW1p c R I α) : Euc m → ℝ) =ᵐ[volume.restrict (Metric.ball 0 R)]
      c.coord α I :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ballOpen m R) (p := 2) isOpen_univ
    ((c.contDiff_coord α I).of_le (by simp)).contDiffOn
    (isCompact_closedBall (0 : Euc m) R) ball_subset_closedBall (subset_univ _)).choose_spec.1

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))] [NeZero m] in
private theorem smoothCoordW1p_gradient_ae {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k : ℕ}
    {p : M} (c : HodgeChart o p) (R : ℝ) (I : MultiIdx m k) (α : SmoothForm (𝓡 m) M ℝ k) :
    (W1p.gradient (smoothCoordW1p c R I α) : Euc m → Euc m)
      =ᵐ[volume.restrict (Metric.ball 0 R)] ∇ (c.coord α I) :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ballOpen m R) (p := 2) isOpen_univ
    ((c.contDiff_coord α I).of_le (by simp)).contDiffOn
    (isCompact_closedBall (0 : Euc m) R) ball_subset_closedBall (subset_univ _)).choose_spec.2

/-- Linear pre-completion `H¹` chart coordinate map into `W1p volume (ballOpen m R) 2`. -/
private def preChartCoordH1ₗ {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) (R : ℝ) (I : MultiIdx m k) :
    PreFormH1 o hkl →ₗ[ℝ] W1p volume (ballOpen m R) 2 where
  toFun u := smoothCoordW1p c R I (PreFormH1.ofPre o hkl u)
  map_add' u v := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [smoothCoordW1p_value_ae c R I (PreFormH1.ofPre o hkl (u + v)),
      smoothCoordW1p_value_ae c R I (PreFormH1.ofPre o hkl u),
      smoothCoordW1p_value_ae c R I (PreFormH1.ofPre o hkl v),
      W1p.value_add_ae (smoothCoordW1p c R I (PreFormH1.ofPre o hkl u))
        (smoothCoordW1p c R I (PreFormH1.ofPre o hkl v))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, map_add, c.coord_add]
  map_smul' r u := by
    apply W1p.ext_value
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [smoothCoordW1p_value_ae c R I (PreFormH1.ofPre o hkl (r • u)),
      smoothCoordW1p_value_ae c R I (PreFormH1.ofPre o hkl u),
      W1p.value_smul_ae r (smoothCoordW1p c R I (PreFormH1.ofPre o hkl u))]
      with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, map_smul, c.coord_smul]

private theorem preChartCoordH1ₗ_bound {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k) :
    ∃ C : ℝ, ∀ u : PreFormH1 o hkl, ‖preChartCoordH1ₗ hkl c R I u‖ ≤ C * ‖u‖ := by
  obtain ⟨Cv, hCv_nn, hCv⟩ := integral_sq_coord_le_ofSmoothL2 hkl c hR
  obtain ⟨Cg, hCg_nn, hCg⟩ := integral_norm_gradient_coord_sq_le_ofSmoothH1 hkl c hR
  refine ⟨Real.sqrt Cv + Real.sqrt Cg, fun u ↦ ?_⟩
  obtain ⟨α, rfl⟩ := (PreFormH1.toPre o hkl).surjective u
  have hval : preChartCoordH1ₗ hkl c R I (PreFormH1.toPre o hkl α) = smoothCoordW1p c R I α := by
    simp only [preChartCoordH1ₗ, LinearMap.coe_mk, AddHom.coe_mk, PreFormH1.ofPre_toPre]
  have hnormH1 : ‖PreFormH1.toPre o hkl α‖ = ‖ofSmoothH1 o hkl α‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      PreFormH1.inner_toPre, norm_ofSmoothH1_sq]
  have hL2le : ‖ofSmoothL2 o hkl α‖ ^ 2 ≤ ‖ofSmoothH1 o hkl α‖ ^ 2 := by
    rw [norm_ofSmoothL2_sq, norm_ofSmoothH1_sq]
    exact le_add_of_nonneg_right
      (SmoothForm.integralTopForm_inner_hodgeLaplacian_self_nonneg o hkl
        (by simp [compactlySupportedForms_eq_top]))
  have hv_bound : ‖W1p.value (smoothCoordW1p c R I α)‖ ≤
      Real.sqrt Cv * ‖ofSmoothH1 o hkl α‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hCv_nn, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ x in (ballOpen m R : Set (Euc m)),
        inner ℝ (W1p.value (smoothCoordW1p c R I α) x)
          (W1p.value (smoothCoordW1p c R I α) x) =
        ∫ x in Metric.ball (0 : Euc m) R, (c.coord α I x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [smoothCoordW1p_value_ae c R I α] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
    rw [heq]
    exact (hCv α I).trans (mul_le_mul_of_nonneg_left hL2le hCv_nn)
  have hg_bound : ‖W1p.gradient (smoothCoordW1p c R I α)‖ ≤
      Real.sqrt Cg * ‖ofSmoothH1 o hkl α‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hCg_nn, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ x in (ballOpen m R : Set (Euc m)),
        inner ℝ (W1p.gradient (smoothCoordW1p c R I α) x)
          (W1p.gradient (smoothCoordW1p c R I α) x) =
        ∫ x in Metric.ball (0 : Euc m) R, ‖∇ (c.coord α I) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [smoothCoordW1p_gradient_ae c R I α] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    rw [heq]
    exact hCg α I
  rw [hval, hnormH1, add_mul]
  exact (W1p.norm_le_norm_value_add_norm_gradient _).trans (add_le_add hv_bound hg_bound)

/-- Pre-completion `H¹` chart coordinate map into `W1p volume (ballOpen m R) 2`. -/
private def preChartCoordH1 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k) :
    PreFormH1 o hkl →L[ℝ] W1p volume (ballOpen m R) 2 :=
  (preChartCoordH1ₗ hkl c R I).mkContinuous
    (preChartCoordH1ₗ_bound hkl c hR I).choose
    (preChartCoordH1ₗ_bound hkl c hR I).choose_spec

/-- Bounded `H¹` chart coordinate extraction `FormH1 o hkl →L[ℝ] W^{1,2}(ball 0 R)`. -/
def chartCoordH1 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ} (hkl : k + l = m)
    {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k) :
    FormH1 o hkl →L[ℝ] W1p volume (ballOpen m R) 2 :=
  (preChartCoordH1 hkl c hR I).fromCompletion

theorem chartCoordH1_ofSmoothH1_value_ae {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    (W1p.value (chartCoordH1 hkl c hR I (ofSmoothH1 o hkl α)) : Euc m → ℝ)
      =ᵐ[volume.restrict (Metric.ball 0 R)] c.coord α I := by
  have heq : chartCoordH1 hkl c hR I (ofSmoothH1 o hkl α) = smoothCoordW1p c R I α := by
    rw [ofSmoothH1_eq_coe]
    refine (ContinuousLinearMap.fromCompletion_apply_coe (preChartCoordH1 hkl c hR I)
      (PreFormH1.toPre o hkl α)).trans ?_
    simp only [preChartCoordH1, LinearMap.mkContinuous_apply, preChartCoordH1ₗ,
      LinearMap.coe_mk, AddHom.coe_mk, PreFormH1.ofPre_toPre]
  rw [heq]
  exact smoothCoordW1p_value_ae c R I α

theorem chartCoordH1_ofSmoothH1_gradient_ae
    {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R) (I : MultiIdx m k)
    (α : SmoothForm (𝓡 m) M ℝ k) :
    (W1p.gradient (chartCoordH1 hkl c hR I (ofSmoothH1 o hkl α)) : Euc m → Euc m)
      =ᵐ[volume.restrict (Metric.ball 0 R)] ∇ (c.coord α I) := by
  have heq : chartCoordH1 hkl c hR I (ofSmoothH1 o hkl α) = smoothCoordW1p c R I α := by
    rw [ofSmoothH1_eq_coe]
    refine (ContinuousLinearMap.fromCompletion_apply_coe (preChartCoordH1 hkl c hR I)
      (PreFormH1.toPre o hkl α)).trans ?_
    simp only [preChartCoordH1, LinearMap.mkContinuous_apply, preChartCoordH1ₗ,
      LinearMap.coe_mk, AddHom.coe_mk, PreFormH1.ofPre_toPre]
  rw [heq]
  exact smoothCoordW1p_gradient_ae c R I α

/-- The underlying `L²` function of `chartCoordH1 hkl c hR I w` equals
`chartCoordL2 hkl c hR I (toL2 o hkl w)`. -/
theorem value_chartCoordH1 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R)
    (I : MultiIdx m k) (w : FormH1 o hkl) :
    W1p.value (chartCoordH1 hkl c hR I w) = chartCoordL2 hkl c hR I (toL2 o hkl w) := by
  refine induction_on_H1 w (isClosed_eq
    ((W1p.value (mu := volume) (Omega := ballOpen m R) (p := 2)).comp
      (chartCoordH1 hkl c hR I)).continuous
    ((chartCoordL2 hkl c hR I).comp (toL2 o hkl)).continuous) fun α ↦ ?_
  apply Lp.ext
  rw [toL2_ofSmoothH1]
  exact (chartCoordH1_ofSmoothH1_value_ae hkl c hR I α).trans
    (chartCoordL2_ofSmoothL2_ae hkl c hR I α).symm

theorem restrictL_chartCoordH1 {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hle : R₁ ≤ R₂) (I : MultiIdx m k) (w : FormH1 o hkl) :
    W1p.restrictL (show ballOpen m R₁ ≤ ballOpen m R₂ from Metric.ball_subset_ball hle)
        (chartCoordH1 hkl c hR₂ I w) =
      chartCoordH1 hkl c hR₁ I w := by
  have hsub : ballOpen m R₁ ≤ ballOpen m R₂ := Metric.ball_subset_ball hle
  refine induction_on_H1 w (isClosed_eq
    ((W1p.restrictL hsub).comp (chartCoordH1 hkl c hR₂ I)).continuous
    (chartCoordH1 hkl c hR₁ I).continuous) fun α ↦ ?_
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_restrictL_ae hsub (chartCoordH1 hkl c hR₂ I (ofSmoothH1 o hkl α)),
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hle)
      (chartCoordH1_ofSmoothH1_value_ae hkl c hR₂ I α),
    chartCoordH1_ofSmoothH1_value_ae hkl c hR₁ I α] with x h1 h2 h3
  rw [h1, h2, h3]

end ChartLocalization

/-! ### Section 2: Global Rellich–Kondrachov Compactness of `toL2` -/

section RellichCompactness

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  [NeZero m]

/-- **Global Rellich–Kondrachov compactness**: on a closed oriented smooth Riemannian manifold,
the continuous embedding `toL2 : FormH1 o hkl →L[ℝ] FormL2 o hkl` is a compact operator. -/
theorem isCompactOperator_toL2 (o : Manifold.Orientation (𝓡 m) M (Fin m)) {k l : ℕ}
    (hkl : k + l = m) :
    IsCompactOperator (toL2 o hkl) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hchart_all : ∀ p : M, Nonempty (HodgeChart o p) := fun p ↦ exists_hodgeChart hm o p
  let cAll : (p : M) → HodgeChart o p := fun p ↦ (hchart_all p).some
  let UAll : M → Set M := fun p ↦ (cAll p).e '' Metric.ball (0 : Euc m) (1 / 2)
  have hUAll_open : ∀ p : M, IsOpen (UAll p) := fun p ↦
    (cAll p).openEmbedding.isOpenMap _ isOpen_ball
  have hUAll_cover : (Set.univ : Set M) ⊆ ⋃ p : M, UAll p := fun p _ ↦
    mem_iUnion.mpr ⟨p, ⟨0, mem_ball_self (by norm_num), (cAll p).e_zero⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover UAll hUAll_open hUAll_cover
  let N := Fintype.card t
  let eFin : Fin N ≃ t := (Fintype.equivFin t).symm
  let c : Fin N → Σ p : M, HodgeChart o p := fun i ↦ ⟨(eFin i).val, cAll (eFin i).val⟩
  let U : Fin N → Set M := fun i ↦ (c i).2.e '' Metric.ball (0 : Euc m) (1 / 2)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (c i).2.openEmbedding.isOpenMap _ isOpen_ball
  have hU_cover : (Set.univ : Set M) ⊆ ⋃ i : Fin N, U i := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨eFin.symm ⟨p, hp⟩, ?_⟩
    change x ∈ UAll (eFin (eFin.symm ⟨p, hp⟩)).val
    rw [Equiv.apply_symm_apply]
    exact hxp
  obtain ⟨f, hf_sub, χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_sq (I := 𝓡 m)
    isClosed_univ U hU_open hU_cover
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hone : (0 : ℝ) < 1 := zero_lt_one
  have hsub_open : ballOpen m (1 / 2) ≤ ballOpen m 1 := Metric.ball_subset_ball (by norm_num)
  let K : FormH1 o hkl →L[ℝ]
      (Fin N × MultiIdx m k → Lp ℝ 2 (volume.restrict (Metric.ball (0 : Euc m) (1 / 2)))) :=
    ContinuousLinearMap.pi fun idx ↦
      ((W1p.value (mu := volume) (Omega := ballOpen m (1 / 2)) (p := 2)).comp
        (W1p.restrictL hsub_open)).comp (chartCoordH1 hkl (c idx.1).2 hone idx.2)
  have hK_compact : IsCompactOperator K := by
    refine IsCompactOperator.pi fun idx ↦ ?_
    have hcl_sub : closure (ballOpen m (1 / 2) : Set (Euc m)) ⊆ (ballOpen m 1 : Set (Euc m)) :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
    have hcl_cpt : IsCompact (closure (ballOpen m (1 / 2) : Set (Euc m))) :=
      (isCompact_closedBall (0 : Euc m) (1 / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    exact (W1p.isCompactOperator_value_restrictL (mu := volume) (p := 2) hcl_cpt hcl_sub).comp_clm
      (chartCoordH1 hkl (c idx.1).2 hone idx.2)
  have hM_all : ∀ i : Fin N, ∃ M_i > 0, ∀ x ∈ closedBall (0 : Euc m) (1 / 2),
      ∀ v : MultiIdx m k → ℝ,
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          (c i).2.formWeight k x I J * v I * v J ≤ M_i * ∑ I : MultiIdx m k, (v I) ^ 2 := by
    intro i
    obtain ⟨_, _, M_i, hM_i, hfw⟩ :=
      (c i).2.exists_formWeight_bounds k (isCompact_closedBall (0 : Euc m) (1 / 2))
    exact ⟨M_i, hM_i, fun x hx v ↦ (hfw x hx v).2⟩
  choose M_i hM_i_pos hM_i using hM_all
  let M_sum : ℝ := ∑ i : Fin N, M_i i
  have hM_sum_nn : 0 ≤ M_sum := Finset.sum_nonneg fun i _ ↦ (hM_i_pos i).le
  let Ctot : ℝ := Real.sqrt (M_sum * (Fintype.card (MultiIdx m k) : ℝ))
  have hbound : ∀ w : FormH1 o hkl, ‖toL2 o hkl w‖ ≤ Ctot * ‖K w‖ := by
    intro w
    refine induction_on_H1 w
      (isClosed_le (toL2 o hkl).continuous.norm
        (continuous_const.mul K.continuous.norm)) fun α ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (mul_nonneg hM_sum_nn (Nat.cast_nonneg _)), toL2_ofSmoothH1,
      norm_ofSmoothL2_sq]
    have hsum_top : innerTopForm o hkl α α =
        ∑ i : Fin N, innerTopForm o hkl (SmoothForm.funSMulₗ (χ i) α)
          (SmoothForm.funSMulₗ (χ i) α) := by
      apply Subtype.ext
      funext x
      have h1 : ∑ i : Fin N, (χ i x) ^ 2 = 1 := by
        have hfx := f.sum_eq_one (mem_univ x)
        rw [finsum_eq_sum_of_fintype] at hfx
        simpa only [fun i ↦ (hχ i x).2] using hfx
      rw [coe_innerTopForm]
      have hsum_coe : (∑ i : Fin N, innerTopForm o hkl (SmoothForm.funSMulₗ (χ i) α)
          (SmoothForm.funSMulₗ (χ i) α)).val x =
        ∑ i : Fin N, (innerTopForm o hkl (SmoothForm.funSMulₗ (χ i) α)
          (SmoothForm.funSMulₗ (χ i) α)).val x := by
        simp [Finset.sum_apply]
      rw [hsum_coe]
      have hterm : ∀ i : Fin N,
          (innerTopForm o hkl (SmoothForm.funSMulₗ (χ i) α)
            (SmoothForm.funSMulₗ (χ i) α)).val x =
          (χ i x) ^ 2 • (alternatingFormInner (TangentSpace (𝓡 m) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) := fun i ↦ by
        rw [coe_innerTopForm, SmoothForm.coe_funSMulₗ]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul, sq]
        congr 1
        ring
      simp_rw [hterm, ← Finset.sum_smul, h1, one_smul]
    have hsplit : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) =
      ∑ i : Fin N, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
        ((SmoothForm.funSMulₗ (χ i) α).val x) ((SmoothForm.funSMulₗ (χ i) α).val x) •
        riemannianVolumeForm o x) := by
      rw [← coe_innerTopForm o hkl α α, hsum_top, integralTopForm_sum_smooth]
      simp_rw [coe_innerTopForm]
    rw [hsplit]
    have hpiece : ∀ i : Fin N,
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
          ((SmoothForm.funSMulₗ (χ i) α).val x) ((SmoothForm.funSMulₗ (χ i) α).val x) •
          riemannianVolumeForm o x) ≤
        M_i i * (Fintype.card (MultiIdx m k) : ℝ) * ‖K (ofSmoothH1 o hkl α)‖ ^ 2 := by
      intro i
      let αi := SmoothForm.funSMulₗ (χ i) α
      have hts_χ : tsupport (χ i : M → ℝ) ⊆ U i := by
        have hsub : tsupport (f i : M → ℝ) ⊆ U i := hf_sub i
        have heq_supp : Function.support (χ i : M → ℝ) = Function.support (f i : M → ℝ) := by
          ext y
          simp only [Function.mem_support, (hχ i y).2, ne_eq, sq_eq_zero_iff]
        rw [tsupport, heq_supp]
        exact hsub
      have hsupp_αi : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αi.val ⊆ U i := by
        have h1 : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αi.val ⊆ tsupport (χ i : M → ℝ) :=
          closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
            simp only [αi, SmoothForm.coe_funSMulₗ, h0, zero_smul]; rfl)) (isClosed_tsupport _)
        exact h1.trans hts_χ
      have hcomp_αi : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αi.val) :=
        isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
      have hrange_αi :
          _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) αi.val ⊆ Set.range (c i).2.e :=
        hsupp_αi.trans (image_subset_range _ _)
      rw [(c i).2.integral_inner_eq_integral_formWeight hm hkl αi αi
        (.inl ⟨hcomp_αi, hrange_αi⟩)]
      have hzero_out : ∀ x ∉ Metric.ball (0 : Euc m) (1 / 2),
          ∀ I : MultiIdx m k, (c i).2.coord αi I x = 0 := by
        intro x hx I
        rw [(c i).2.coord_funSMul]
        have hχ0 : χ i ((c i).2.e x) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
          obtain ⟨z, hz, heq⟩ := hts_χ hmem
          rwa [(c i).2.openEmbedding.injective heq] at hz
        rw [hχ0, zero_mul]
      have hχ_sq_le : ∀ x : Euc m, (χ i ((c i).2.e x)) ^ 2 ≤ 1 := fun x ↦ by
        have hle1 : f i ((c i).2.e x) ≤ 1 := by
          have hs := f.sum_le_one ((c i).2.e x)
          rw [finsum_eq_sum_of_fintype] at hs
          exact (Finset.single_le_sum (f := fun j ↦ f j ((c i).2.e x))
            (fun j _ ↦ f.nonneg j _) (Finset.mem_univ i)).trans hs
        rwa [← (hχ i ((c i).2.e x)).2]
      have hpt_le : ∀ x ∈ Metric.ball (0 : Euc m) (1 / 2),
          ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
            (c i).2.formWeight k x I J * (c i).2.coord αi I x * (c i).2.coord αi J x ≤
          M_i i * ∑ I : MultiIdx m k, ((c i).2.coord α I x) ^ 2 := by
        intro x hx
        have h1 := hM_i i x (ball_subset_closedBall hx) (fun I ↦ (c i).2.coord αi I x)
        refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ ↦ ?_)
          (hM_i_pos i).le)
        rw [(c i).2.coord_funSMul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hχ_sq_le x)
      have heq_set :
          ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
              (c i).2.formWeight k x I J * (c i).2.coord αi I x * (c i).2.coord αi J x =
          ∫ x in Metric.ball (0 : Euc m) (1 / 2), ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
              (c i).2.formWeight k x I J * (c i).2.coord αi I x * (c i).2.coord αi J x := by
        rw [← setIntegral_univ]
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          MeasurableSet.univ.nullMeasurableSet (subset_univ _)
          (ae_of_all _ fun x hx ↦ ?_)
        simp [hzero_out x hx.2]
      rw [heq_set]
      have hintL : IntegrableOn (fun x : Euc m ↦ ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          (c i).2.formWeight k x I J * (c i).2.coord αi I x * (c i).2.coord αi J x)
          (Metric.ball 0 (1 / 2)) :=
        ((continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦
          (((c i).2.contDiff_formWeight k I J).continuous.mul
            ((c i).2.contDiff_coord αi I).continuous).mul
            ((c i).2.contDiff_coord αi J).continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Euc m) (1 / 2))).mono_set ball_subset_closedBall
      have hintR : IntegrableOn (fun x : Euc m ↦ M_i i * ∑ I : MultiIdx m k,
          ((c i).2.coord α I x) ^ 2) (Metric.ball 0 (1 / 2)) :=
        (((continuous_finsetSum _ fun I _ ↦
          ((c i).2.contDiff_coord α I).continuous.pow 2).const_mul
            (M_i i)).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Euc m) (1 / 2))).mono_set ball_subset_closedBall
      have hstep1 := setIntegral_mono_on hintL hintR measurableSet_ball hpt_le
      have hint_term : ∀ I : MultiIdx m k,
          Integrable (fun x : Euc m ↦ ((c i).2.coord α I x) ^ 2)
            (volume.restrict (Metric.ball (0 : Euc m) (1 / 2))) := fun I ↦
        ((((c i).2.contDiff_coord α I).continuous.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Euc m) (1 / 2))).mono_set ball_subset_closedBall
      rw [integral_const_mul,
        integral_finsetSum (f := fun I x ↦ ((c i).2.coord α I x) ^ 2) Finset.univ
          (fun I _ ↦ hint_term I)] at hstep1
      have hcoord_le : ∀ I : MultiIdx m k,
          ∫ x in Metric.ball (0 : Euc m) (1 / 2), ((c i).2.coord α I x) ^ 2 ≤
            ‖K (ofSmoothH1 o hkl α)‖ ^ 2 := by
        intro I
        have hK_eq : K (ofSmoothH1 o hkl α) (i, I) =
            chartCoordL2 hkl (c i).2 hhalf I (ofSmoothL2 o hkl α) := by
          simp only [K, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
          rw [restrictL_chartCoordH1 hkl (c i).2 hhalf hone (by norm_num) I, value_chartCoordH1,
            toL2_ofSmoothH1]
        have hnorm_eq : ‖K (ofSmoothH1 o hkl α) (i, I)‖ ^ 2 =
            ∫ x in Metric.ball (0 : Euc m) (1 / 2), ((c i).2.coord α I x) ^ 2 := by
          rw [hK_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [chartCoordL2_ofSmoothL2_ae hkl (c i).2 hhalf I α] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
        rw [← hnorm_eq]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_pi_norm (K (ofSmoothH1 o hkl α)) (i, I)) 2
      have hsum_le : ∑ I : MultiIdx m k,
          ∫ x in Metric.ball (0 : Euc m) (1 / 2), ((c i).2.coord α I x) ^ 2 ≤
          (Fintype.card (MultiIdx m k) : ℝ) * ‖K (ofSmoothH1 o hkl α)‖ ^ 2 := by
        calc ∑ I : MultiIdx m k,
              ∫ x in Metric.ball (0 : Euc m) (1 / 2), ((c i).2.coord α I x) ^ 2
            ≤ ∑ _I : MultiIdx m k, ‖K (ofSmoothH1 o hkl α)‖ ^ 2 :=
              Finset.sum_le_sum fun I _ ↦ hcoord_le I
          _ = (Fintype.card (MultiIdx m k) : ℝ) * ‖K (ofSmoothH1 o hkl α)‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact hstep1.trans
        ((mul_le_mul_of_nonneg_left hsum_le (hM_i_pos i).le).trans_eq (by ring))
    calc ∑ i : Fin N, integralTopForm o
            (fun x ↦ alternatingFormInner (TangentSpace (𝓡 m) x) k
              ((SmoothForm.funSMulₗ (χ i) α).val x) ((SmoothForm.funSMulₗ (χ i) α).val x) •
              riemannianVolumeForm o x)
        ≤ ∑ i : Fin N, M_i i * (Fintype.card (MultiIdx m k) : ℝ) *
            ‖K (ofSmoothH1 o hkl α)‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hpiece i
      _ = M_sum * (Fintype.card (MultiIdx m k) : ℝ) * ‖K (ofSmoothH1 o hkl α)‖ ^ 2 := by
          simp only [M_sum, Finset.sum_mul]
  exact hK_compact.of_norm_le_mul_rpow_mul_rpow (T₀ := K.toLinearMap)
    (T := (toL2 o hkl).toLinearMap) (0 : FormH1 o hkl →L[ℝ] ℝ) (C := Ctot) (θ := 0)
    le_rfl zero_lt_one fun w ↦ by
      simpa only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
        ContinuousLinearMap.coe_coe] using hbound w

end RellichCompactness

end HodgeSobolev

end TauCeti
