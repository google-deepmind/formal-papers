module

public import PaperLib.Probability.LevyProcess.TwoSidedRegulator
public import PaperLib.Probability.LevyProcess.TwoSidedSkorokhod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Process.Progressive

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.Process.TimeIntegral

/-!
# Two-Sided Reflected ODEs via Bielecki Contraction and Adaptedness

This module establishes existence, uniqueness, continuous path regularity, and raw-filtration strong
adaptedness for two-sided reflected ordinary differential equations on `[a, b]` driven by
continuous paths and locally Lipschitz drifts `μ(t, z)`.

## Main declarations

* Driving integral path and fixed-point solution operators: `twoSidedSkorokhodOdeDriver`,
  `twoSidedSkorokhodOdeReflect`, `twoSidedSkorokhodOdeLower`, `twoSidedSkorokhodOdeUpper`,
  `twoSidedSkorokhodOdeDriver_def`, `twoSidedSkorokhodOdeDriver_apply`,
  `twoSidedSkorokhodOdeLower_def`, `twoSidedSkorokhodOdeLower_apply`,
  `twoSidedSkorokhodOdeUpper_def`, `twoSidedSkorokhodOdeUpper_apply`.
* Existence, regularity, and uniqueness: `continuousOn_twoSidedSkorokhodOdeReflect`,
  `twoSidedSkorokhodOdeReflect_eq`, `twoSidedSkorokhodOdeReflect_mem_Icc`,
  `twoSidedSkorokhodOdeReflect_zero`, `isTwoSidedSkorokhodSolution_twoSidedSkorokhodOdeReflect`,
  `eqOn_of_twoSidedSkorokhodOdeSolution`, `existsUnique_twoSidedSkorokhodOdeSolution`.
* Raw-filtration strong adaptedness: `stronglyAdapted_twoSidedSkorokhodOdeReflect`,
  `stronglyAdapted_twoSidedSkorokhodOdeLower`, `stronglyAdapted_twoSidedSkorokhodOdeUpper`.

## References

* Bowen Xie, Yijin Gao, *Joint Pricing and Innovation Control in Regulated Recycling-Rate
  Diffusion*, arXiv:2604.01402 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Reflected ODE Fixed Points via Bielecki Contraction -/

section ReflectedODE

/-- Driving path `z₀ + ∫_0^t μ(s, Z(s)) ds + (x(t) - x(0))` for a reflected differential equation
on `[a, b]` driven by a path `x` with initial condition `z₀`. -/
@[expose] def twoSidedSkorokhodOdeDriver (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  z₀ + (∫ s in (0 : ℝ)..t, μ s (Z s)) + (x t - x 0)

/-- Function-level definitional identity for `twoSidedSkorokhodOdeDriver`. -/
lemma twoSidedSkorokhodOdeDriver_def (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x Z : ℝ → ℝ) :
    twoSidedSkorokhodOdeDriver μ z₀ x Z =
      fun t ↦ z₀ + (∫ s in (0 : ℝ)..t, μ s (Z s)) + (x t - x 0) := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodOdeDriver`. -/
@[simp, grind =]
lemma twoSidedSkorokhodOdeDriver_apply (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x Z : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodOdeDriver μ z₀ x Z t =
      z₀ + (∫ s in (0 : ℝ)..t, μ s (Z s)) + (x t - x 0) := rfl

private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    |(Set.projIcc a b hab u : ℝ) - (Set.projIcc a b hab v : ℝ)| ≤ |u - v| := by
  rw [Set.coe_projIcc, Set.coe_projIcc]
  exact (abs_max_sub_max_le_max a (min b u) a (min b v)).trans (by
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact (abs_min_sub_min_le_max b u b v).trans (by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))

private lemma continuousOn_twoSidedSkorokhodOdeDriver {a b : ℝ} {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} {x Z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Icc 0 T ×ˢ Icc a b))
    (hx : ContinuousOn x (Icc 0 T)) (hZ : ContinuousOn Z (Icc 0 T))
    (hZ_mem : ∀ s ∈ Icc 0 T, Z s ∈ Icc a b) :
    ContinuousOn (twoSidedSkorokhodOdeDriver μ z₀ x Z) (Icc 0 T) := by
  have hcomp : ContinuousOn (fun s ↦ μ s (Z s)) (Icc 0 T) :=
    hμ_cont.comp (continuousOn_id.prodMk hZ) fun s hs ↦ ⟨hs, hZ_mem s hs⟩
  have hint := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rw [uIcc_of_le hT]; exact hcomp.integrableOn_Icc)
  rw [uIcc_of_le hT] at hint
  rw [twoSidedSkorokhodOdeDriver_def]
  exact (continuousOn_const.add hint).add (hx.sub continuousOn_const)

private lemma integral_exp_mul_le {c u s : ℝ} (hc : 0 < c) (hus : u ≤ s) :
    ∫ r in (0 : ℝ)..u, Real.exp (c * r) ≤ Real.exp (c * s) / c := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun t ↦ Real.exp (c * t) / c) (Real.exp (c * r)) r := fun r _ ↦
    (((hasDerivAt_id r).const_mul c).exp.div_const c).congr_deriv
      (by simp only [Function.id_def, mul_one, mul_div_cancel_right₀ _ hc.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 u),
    mul_zero, Real.exp_zero, ← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus hc.le)]) hc.le

private lemma abs_odeDriver_sub_le {a b : ℝ} {μ : ℝ → ℝ → ℝ} (z₀ : ℝ) (x : ℝ → ℝ)
    {Z₁ Z₂ : ℝ → ℝ} {T K c B s : ℝ} (hs : s ∈ Icc 0 T) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Icc 0 T ×ˢ Icc a b))
    (hμ_lip : ∀ r ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b, |μ r z₁ - μ r z₂| ≤ K * |z₁ - z₂|)
    (hZ1_c : ContinuousOn Z₁ (Icc 0 T)) (hZ2_c : ContinuousOn Z₂ (Icc 0 T))
    (hZ1_m : ∀ r ∈ Icc 0 T, Z₁ r ∈ Icc a b) (hZ2_m : ∀ r ∈ Icc 0 T, Z₂ r ∈ Icc a b)
    (hdiff : ∀ r ∈ Icc 0 T, |Z₁ r - Z₂ r| ≤ B * Real.exp (c * r)) :
    ∀ v ∈ Icc 0 s, |twoSidedSkorokhodOdeDriver μ z₀ x Z₁ v -
        twoSidedSkorokhodOdeDriver μ z₀ x Z₂ v| ≤
      (K / c) * B * Real.exp (c * s) := by
  intro v hv
  have hvT : v ≤ T := hv.2.trans hs.2
  have hi1 : IntervalIntegrable (fun r ↦ μ r (Z₁ r)) volume 0 v :=
    ((hμ_cont.comp (continuousOn_id.prodMk hZ1_c) fun r hr ↦
      ⟨hr, hZ1_m r hr⟩).mono (Icc_subset_Icc_right hvT)).intervalIntegrable_of_Icc
      (μ := volume) hv.1
  have hi2 : IntervalIntegrable (fun r ↦ μ r (Z₂ r)) volume 0 v :=
    ((hμ_cont.comp (continuousOn_id.prodMk hZ2_c) fun r hr ↦
      ⟨hr, hZ2_m r hr⟩).mono (Icc_subset_Icc_right hvT)).intervalIntegrable_of_Icc
      (μ := volume) hv.1
  rw [twoSidedSkorokhodOdeDriver_apply, twoSidedSkorokhodOdeDriver_apply,
    show z₀ + (∫ r in (0 : ℝ)..v, μ r (Z₁ r)) + (x v - x 0) -
        (z₀ + (∫ r in (0 : ℝ)..v, μ r (Z₂ r)) + (x v - x 0)) =
      (∫ r in (0 : ℝ)..v, μ r (Z₁ r)) - (∫ r in (0 : ℝ)..v, μ r (Z₂ r)) by ring,
    ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
  have hmaj : IntervalIntegrable (fun r ↦ K * B * Real.exp (c * r)) volume 0 v :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 v
  refine (intervalIntegral.norm_integral_le_of_norm_le hv.1 (.of_forall fun r hr ↦ ?_) hmaj).trans
    ?_
  · have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hvT⟩
    rw [Real.norm_eq_abs]
    calc
      |μ r (Z₁ r) - μ r (Z₂ r)| ≤ K * |Z₁ r - Z₂ r| :=
        hμ_lip r hrT (Z₁ r) (hZ1_m r hrT) (Z₂ r) (hZ2_m r hrT)
      _ ≤ K * (B * Real.exp (c * r)) := mul_le_mul_of_nonneg_left (hdiff r hrT) hK
      _ = K * B * Real.exp (c * r) := by ring
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_exp_mul_le hc hv.2) (mul_nonneg hK hB)).trans_eq
      (by ring)

private def odeClip {a b : ℝ} (hab : a ≤ b) {T : ℝ} (hT : 0 ≤ T) (c : ℝ)
    (u : BoundedContinuousFunction (Icc 0 T) ℝ) (s : ℝ) : ℝ :=
  (Set.projIcc a b hab (Real.exp (c * s) * u (Set.projIcc 0 T hT s)) : ℝ)

private lemma continuous_odeClip {a b : ℝ} (hab : a ≤ b) {T : ℝ} (hT : 0 ≤ T) (c : ℝ)
    (u : BoundedContinuousFunction (Icc 0 T) ℝ) : Continuous (odeClip hab hT c u) := by
  have hp : Continuous (fun s : ℝ ↦ Set.projIcc 0 T hT s) :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hp2 : Continuous (fun y : ℝ ↦ Set.projIcc a b hab y) :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  exact continuous_subtypeVal.comp (hp2.comp
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (u.continuous.comp hp)))

private def odeContrMap {a b : ℝ} (hab : a ≤ b) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ)
    {T : ℝ} (K : ℝ) (hT : 0 ≤ T)
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Icc 0 T ×ˢ Icc a b))
    (hx : ContinuousOn x (Icc 0 T))
    (u : BoundedContinuousFunction (Icc 0 T) ℝ) :
    BoundedContinuousFunction (Icc 0 T) ℝ :=
  let c : ℝ := 4 * (K + 1)
  let drv := twoSidedSkorokhodOdeDriver μ z₀ x (odeClip hab hT c u)
  have hdrv : ContinuousOn drv (Icc 0 T) := continuousOn_twoSidedSkorokhodOdeDriver hT
    hμ_cont hx (continuous_odeClip hab hT c u).continuousOn fun _ _ ↦ Subtype.coe_prop _
  let ref := twoSidedSkorokhodReflect a b drv
  have href := continuousOn_twoSidedSkorokhodReflect a b hab hdrv
  ContinuousMap.equivBoundedOfCompact (Icc 0 T) ℝ
    ⟨fun s ↦ Real.exp (-c * s.val) * ref s.val,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).mul
        (continuousOn_iff_continuous_domRestrict.mp href)⟩

private lemma odeContrMap_contracting {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} {x : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Icc 0 T ×ˢ Icc a b))
    (hμ_lip : ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b, |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Icc 0 T)) :
    ContractingWith (1 / 2 : ℝ≥0) (odeContrMap hab μ z₀ x K hT hμ_cont hx) := by
  let c : ℝ := 4 * (K + 1)
  have hc : 0 < c := by positivity
  refine ⟨by norm_num, fun u₁ u₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun s ↦ ?_
  have hs : s.val ∈ Icc 0 T := s.property
  have hdiff : ∀ r ∈ Icc 0 T, |odeClip hab hT c u₁ r - odeClip hab hT c u₂ r| ≤
      dist u₁ u₂ * Real.exp (c * r) := fun r _ ↦ by
    refine (abs_projIcc_sub_le hab _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    have hd := BoundedContinuousFunction.dist_coe_le_dist (f := u₁) (g := u₂)
      (Set.projIcc 0 T hT r)
    rw [Real.dist_eq] at hd
    exact mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
  have hdrv1 := continuousOn_twoSidedSkorokhodOdeDriver hT hμ_cont hx
    (continuous_odeClip hab hT c u₁).continuousOn (fun _ _ ↦ Subtype.coe_prop _)
    (z₀ := z₀) (μ := μ)
  have hdrv2 := continuousOn_twoSidedSkorokhodOdeDriver hT hμ_cont hx
    (continuous_odeClip hab hT c u₂).continuousOn (fun _ _ ↦ Subtype.coe_prop _)
    (z₀ := z₀) (μ := μ)
  have hdr := abs_odeDriver_sub_le z₀ x hs hc hK dist_nonneg hμ_cont hμ_lip
    (continuous_odeClip hab hT c u₁).continuousOn (continuous_odeClip hab hT c u₂).continuousOn
    (fun _ _ ↦ Subtype.coe_prop _) (fun _ _ ↦ Subtype.coe_prop _) hdiff
  have href := abs_twoSidedSkorokhodReflect_sub_le a b hs.1
    (isCompact_Icc.image_of_continuousOn (hdrv1.mono (Icc_subset_Icc_right hs.2))).isBounded
    (isCompact_Icc.image_of_continuousOn (hdrv2.mono (Icc_subset_Icc_right hs.2))).isBounded
    hdr
  change dist ((odeContrMap hab μ z₀ x K hT hμ_cont hx u₁) s)
      ((odeContrMap hab μ z₀ x K hT hμ_cont hx u₂) s) ≤ _
  rw [Real.dist_eq]
  dsimp only [odeContrMap, ContinuousMap.equivBoundedOfCompact_apply]
  change |Real.exp (-c * s.val) * _ - Real.exp (-c * s.val) * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hKc : 2 * (K / c) ≤ 1 / 2 := by
    calc 2 * (K / c) = (2 * K) / (4 * (K + 1)) := by dsimp [c]; ring
      _ ≤ (2 * (K + 1)) / (4 * (K + 1)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp; ring
  calc
    Real.exp (-c * s.val) * |twoSidedSkorokhodReflect a b _ s.val -
        twoSidedSkorokhodReflect a b _ s.val|
      ≤ Real.exp (-c * s.val) * (2 * ((K / c) * dist u₁ u₂ * Real.exp (c * s.val))) :=
        mul_le_mul_of_nonneg_left href (Real.exp_pos _).le
    _ = 2 * (K / c) * dist u₁ u₂ * (Real.exp (-c * s.val) * Real.exp (c * s.val)) := by ring
    _ = 2 * (K / c) * dist u₁ u₂ := by
        rw [← Real.exp_add, show -c * s.val + c * s.val = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (1 / 2) * dist u₁ u₂ := mul_le_mul_of_nonneg_right hKc dist_nonneg

private lemma existsUnique_twoSidedSkorokhodOde_horizon {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} {x : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Icc 0 T ×ˢ Icc a b))
    (hμ_lip : ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b, |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Icc 0 T)) :
    ∃ Z : ℝ → ℝ, ContinuousOn Z (Icc 0 T) ∧ (∀ s ∈ Icc 0 T, Z s ∈ Icc a b) ∧
      (∀ s ∈ Icc 0 T, Z s = twoSidedSkorokhodReflect a b (twoSidedSkorokhodOdeDriver μ z₀ x Z) s) ∧
      (∀ Z' : ℝ → ℝ, ContinuousOn Z' (Icc 0 T) → (∀ s ∈ Icc 0 T, Z' s ∈ Icc a b) →
        (∀ s ∈ Icc 0 T,
          Z' s = twoSidedSkorokhodReflect a b (twoSidedSkorokhodOdeDriver μ z₀ x Z') s) →
        EqOn Z' Z (Icc 0 T)) := by
  let c : ℝ := 4 * (K + 1)
  have hcontr := odeContrMap_contracting hab hT hK hμ_cont hμ_lip hx (z₀ := z₀)
  let uStar := hcontr.fixedPoint (odeContrMap hab μ z₀ x K hT hμ_cont hx)
  let Z : ℝ → ℝ := fun s ↦ Real.exp (c * s) * uStar (Set.projIcc 0 T hT s)
  have hZ_eq_ref : ∀ s ∈ Icc 0 T, Z s = twoSidedSkorokhodReflect a b
      (twoSidedSkorokhodOdeDriver μ z₀ x (odeClip hab hT c uStar)) s := fun s hs ↦ by
    have hfp := congrArg (fun f : BoundedContinuousFunction (Icc 0 T) ℝ ↦ f ⟨s, hs⟩)
      hcontr.fixedPoint_isFixedPt
    dsimp only [odeContrMap] at hfp
    rw [ContinuousMap.equivBoundedOfCompact_apply] at hfp
    change Real.exp (-c * s) * twoSidedSkorokhodReflect a b
        (twoSidedSkorokhodOdeDriver μ z₀ x (odeClip hab hT c uStar)) s = uStar ⟨s, hs⟩ at hfp
    dsimp only [Z]
    rw [Set.projIcc_of_mem hT hs, ← hfp, ← mul_assoc, ← Real.exp_add,
      show c * s + -c * s = 0 by ring, Real.exp_zero, one_mul]
  have hdrv_uStar := continuousOn_twoSidedSkorokhodOdeDriver hT hμ_cont hx
    (continuous_odeClip hab hT c uStar).continuousOn (fun _ _ ↦ Subtype.coe_prop _)
    (z₀ := z₀) (μ := μ)
  have hZ_cont : ContinuousOn Z (Icc 0 T) :=
    (continuousOn_twoSidedSkorokhodReflect a b hab hdrv_uStar).congr hZ_eq_ref
  have hZ_mem : ∀ s ∈ Icc 0 T, Z s ∈ Icc a b := fun s hs ↦ by
    rw [hZ_eq_ref s hs]
    exact twoSidedSkorokhodReflect_mem_Icc hab hs.1
      (isCompact_Icc.image_of_continuousOn (hdrv_uStar.mono (Icc_subset_Icc_right hs.2))).isBounded
  have hZ_eq : ∀ s ∈ Icc 0 T,
      Z s = twoSidedSkorokhodReflect a b (twoSidedSkorokhodOdeDriver μ z₀ x Z) s := fun s hs ↦ by
    rw [hZ_eq_ref s hs]
    refine twoSidedSkorokhodReflect_eq_of_eqOn a b hs.1 fun v hv ↦ ?_
    dsimp only [twoSidedSkorokhodOdeDriver]
    congr 1; congr 1
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le hv.1] at hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans (hv.2.trans hs.2)⟩
      dsimp only [odeClip, Z]
      rw [Set.projIcc_of_mem hab (by simpa [Z] using hZ_mem r hrT)]
  refine ⟨Z, hZ_cont, hZ_mem, hZ_eq, fun Z' hZ'c hZ'm hZ'eq ↦ ?_⟩
  let u' : BoundedContinuousFunction (Icc 0 T) ℝ :=
    ContinuousMap.equivBoundedOfCompact (Icc 0 T) ℝ
      ⟨fun s ↦ Real.exp (-c * s.val) * Z' s.val,
        (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).mul
          (continuousOn_iff_continuous_domRestrict.mp hZ'c)⟩
  have hclip' : ∀ s ∈ Icc 0 T, odeClip hab hT c u' s = Z' s := fun s hs ↦ by
    have hval : Real.exp (c * s) * u' (Set.projIcc 0 T hT s) = Z' s := by
      dsimp only [u', ContinuousMap.equivBoundedOfCompact_apply]
      rw [Set.projIcc_of_mem hT hs]
      change Real.exp (c * s) * (Real.exp (-c * s) * Z' s) = Z' s
      rw [← mul_assoc, ← Real.exp_add, show c * s + -c * s = 0 by ring, Real.exp_zero, one_mul]
    dsimp only [odeClip]; rw [hval]
    exact congrArg Subtype.val (Set.projIcc_of_mem hab (hZ'm s hs))
  have hfix' : IsFixedPt (odeContrMap hab μ z₀ x K hT hμ_cont hx) u' := by
    ext s
    dsimp only [odeContrMap, u', ContinuousMap.equivBoundedOfCompact_apply]
    change Real.exp (-c * s.val) * twoSidedSkorokhodReflect a b _ s.val =
      Real.exp (-c * s.val) * Z' s.val
    rw [hZ'eq s.val s.property]; congr 1
    refine twoSidedSkorokhodReflect_eq_of_eqOn a b s.property.1 fun v hv ↦ ?_
    dsimp only [twoSidedSkorokhodOdeDriver]
    congr 1; congr 1
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le hv.1] at hr
      rw [hclip' r ⟨hr.1, hr.2.trans (hv.2.trans s.property.2)⟩]
  have hu_eq : u' = uStar := hcontr.fixedPoint_unique hfix'
  intro s hs
  have hval := congrArg (fun f : BoundedContinuousFunction (Icc 0 T) ℝ ↦ f ⟨s, hs⟩) hu_eq
  dsimp only [u', ContinuousMap.equivBoundedOfCompact_apply] at hval
  have hmul := congrArg (fun r : ℝ ↦ Real.exp (c * s) * r) hval
  dsimp only [Z]
  rw [Set.projIcc_of_mem hT hs]
  simpa [← mul_assoc, ← Real.exp_add, show c * s + -c * s = 0 by ring] using hmul

private def OdeWellPosed (a b : ℝ) (μ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b) ∧
    (∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|) ∧
    ContinuousOn x (Ici 0)

/-- Unique reflected path `Z(t)` solving the two-sided reflected ODE
`Z(t) = Γ_{a, b}(z₀ + ∫₀ᵗ μ(s, Z(s)) ds + x(t) - x(0))(t)` for `t ≥ 0` under local Lipschitz
drift `μ` and continuous driver `x`, and `0` otherwise. -/
def twoSidedSkorokhodOdeReflect (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : OdeWellPosed a b μ x ∧ 0 ≤ t then
    have hK := h.1.2.2.1 t h.2
    (existsUnique_twoSidedSkorokhodOde_horizon h.1.1 h.2 hK.choose_spec.1
      (h.1.2.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hK.choose_spec.2
      (h.1.2.2.2.mono Icc_subset_Ici_self) (z₀ := z₀)).choose t
  else 0

/-- Lower-barrier Skorokhod regulator `L(t)` associated with `twoSidedSkorokhodOdeReflect`. -/
@[expose] def twoSidedSkorokhodOdeLower (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    ℝ :=
  twoSidedSkorokhodLower a b
    (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) t

/-- Upper-barrier Skorokhod regulator `U(t)` associated with `twoSidedSkorokhodOdeReflect`. -/
@[expose] def twoSidedSkorokhodOdeUpper (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    ℝ :=
  twoSidedSkorokhodUpper a b
    (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) t

/-- Function-level definitional identity for `twoSidedSkorokhodOdeLower`. -/
lemma twoSidedSkorokhodOdeLower_def (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) :
    twoSidedSkorokhodOdeLower a b μ z₀ x = twoSidedSkorokhodLower a b
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodOdeLower`. -/
@[simp, grind =]
lemma twoSidedSkorokhodOdeLower_apply (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodOdeLower a b μ z₀ x t = twoSidedSkorokhodLower a b
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) t := rfl

/-- Function-level definitional identity for `twoSidedSkorokhodOdeUpper`. -/
lemma twoSidedSkorokhodOdeUpper_def (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) :
    twoSidedSkorokhodOdeUpper a b μ z₀ x = twoSidedSkorokhodUpper a b
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodOdeUpper`. -/
@[simp, grind =]
lemma twoSidedSkorokhodOdeUpper_apply (a b : ℝ) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodOdeUpper a b μ z₀ x t = twoSidedSkorokhodUpper a b
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) t := rfl

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (hf : ∀ T ≥ 0, ContinuousOn f (Icc 0 T)) : ContinuousOn f (Ici 0) := by
  intro t₀ ht₀
  have ht₀' : 0 ≤ t₀ := mem_Ici.mp ht₀
  have hmem : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact ((hf (t₀ + 1) (by linarith)) t₀ ⟨ht₀', by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma twoSidedSkorokhodOdeReflect_eqOn_horizon {a b : ℝ} (hab : a ≤ b)
    {μ : ℝ → ℝ → ℝ} {z₀ : ℝ} {x Z : ℝ → ℝ} {T : ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0))
    (hZ_c : ContinuousOn Z (Icc 0 T)) (hZ_m : ∀ s ∈ Icc 0 T, Z s ∈ Icc a b)
    (hZ_eq : ∀ s ∈ Icc 0 T,
      Z s = twoSidedSkorokhodReflect a b (twoSidedSkorokhodOdeDriver μ z₀ x Z) s) :
    EqOn (twoSidedSkorokhodOdeReflect a b μ z₀ x) Z (Icc 0 T) := by
  have hwp : OdeWellPosed a b μ x := ⟨hab, hμ_cont, hμ_lip, hx⟩
  intro t ht
  rw [twoSidedSkorokhodOdeReflect, dite_eq_left ⟨hwp, ht.1⟩]
  have hK := hwp.2.2.1 t ht.1
  let ex := existsUnique_twoSidedSkorokhodOde_horizon hwp.1 ht.1 hK.choose_spec.1
    (hwp.2.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hK.choose_spec.2
    (hwp.2.2.2.mono Icc_subset_Ici_self) (z₀ := z₀)
  exact (ex.choose_spec.2.2.2 Z (hZ_c.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hZ_m s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hZ_eq s ⟨hs.1, hs.2.trans ht.2⟩) (right_mem_Icc.mpr ht.1)).symm

/-- Continuity of `twoSidedSkorokhodOdeReflect` on `[0, ∞)`. -/
theorem continuousOn_twoSidedSkorokhodOdeReflect {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ}
    (z₀ : ℝ) {x : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) :
    ContinuousOn (twoSidedSkorokhodOdeReflect a b μ z₀ x) (Ici 0) := by
  refine continuousOn_Ici_of_Icc fun T hT ↦ ?_
  obtain ⟨K, hK, hlip⟩ := hμ_lip T hT
  obtain ⟨Z, hZc, hZm, hZeq, _⟩ := existsUnique_twoSidedSkorokhodOde_horizon hab hT hK
    (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hlip (hx.mono Icc_subset_Ici_self)
  exact hZc.congr (twoSidedSkorokhodOdeReflect_eqOn_horizon hab hμ_cont hμ_lip hx hZc hZm hZeq)

/-- Fixed-point equation for `twoSidedSkorokhodOdeReflect` at every `t ≥ 0`. -/
theorem twoSidedSkorokhodOdeReflect_eq {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ}
    (z₀ : ℝ) {x : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    twoSidedSkorokhodOdeReflect a b μ z₀ x t =
      twoSidedSkorokhodReflect a b
        (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) t := by
  obtain ⟨K, hK, hlip⟩ := hμ_lip t ht
  obtain ⟨Z, hZc, hZm, hZeq, _⟩ := existsUnique_twoSidedSkorokhodOde_horizon hab ht hK
    (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hlip (hx.mono Icc_subset_Ici_self)
  have heq := twoSidedSkorokhodOdeReflect_eqOn_horizon hab hμ_cont hμ_lip hx hZc hZm hZeq
  rw [heq (right_mem_Icc.mpr ht), hZeq t (right_mem_Icc.mpr ht)]
  refine twoSidedSkorokhodReflect_eq_of_eqOn a b ht fun s hs ↦ ?_
  dsimp only [twoSidedSkorokhodOdeDriver]
  congr 1; congr 1
  exact intervalIntegral.integral_congr fun r hr ↦ by
    rw [Set.uIcc_of_le hs.1] at hr
    rw [heq ⟨hr.1, hr.2.trans hs.2⟩]

/-- Interval invariance `twoSidedSkorokhodOdeReflect a b μ z₀ x t ∈ [a, b]` for `t ≥ 0`. -/
theorem twoSidedSkorokhodOdeReflect_mem_Icc {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ}
    (z₀ : ℝ) {x : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    twoSidedSkorokhodOdeReflect a b μ z₀ x t ∈ Icc a b := by
  obtain ⟨K, hK, hlip⟩ := hμ_lip t ht
  obtain ⟨Z, hZc, hZm, hZeq, _⟩ := existsUnique_twoSidedSkorokhodOde_horizon hab ht hK
    (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hlip (hx.mono Icc_subset_Ici_self)
  rw [twoSidedSkorokhodOdeReflect_eqOn_horizon hab hμ_cont hμ_lip hx hZc hZm hZeq
    (right_mem_Icc.mpr ht)]
  exact hZm t (right_mem_Icc.mpr ht)

/-- Initial condition `twoSidedSkorokhodOdeReflect a b μ z₀ x 0 = z₀` when `z₀ ∈ [a, b]`. -/
@[grind =]
theorem twoSidedSkorokhodOdeReflect_zero {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} (hz₀ : z₀ ∈ Icc a b) {x : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) :
    twoSidedSkorokhodOdeReflect a b μ z₀ x 0 = z₀ := by
  rw [twoSidedSkorokhodOdeReflect_eq hab z₀ hμ_cont hμ_lip hx le_rfl]
  have hD0 : twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x) 0 ∈
      Icc a b := by simpa [twoSidedSkorokhodOdeDriver_apply] using hz₀
  rw [twoSidedSkorokhodReflect_zero hD0]
  simp [twoSidedSkorokhodOdeDriver_apply]

/-- `twoSidedSkorokhodOdeReflect` together with `(twoSidedSkorokhodOdeLower, Upper)` solves the
canonical two-sided Skorokhod reflection problem driven by `twoSidedSkorokhodOdeDriver`. -/
theorem isTwoSidedSkorokhodSolution_twoSidedSkorokhodOdeReflect {a b : ℝ} (hab : a < b)
    {μ : ℝ → ℝ → ℝ} {z₀ : ℝ} (hz₀ : z₀ ∈ Icc a b) {x : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) :
    IsTwoSidedSkorokhodSolution a b
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x))
      (twoSidedSkorokhodOdeReflect a b μ z₀ x)
      (twoSidedSkorokhodOdeLower a b μ z₀ x)
      (twoSidedSkorokhodOdeUpper a b μ z₀ x) := by
  let Z := twoSidedSkorokhodOdeReflect a b μ z₀ x
  let D := twoSidedSkorokhodOdeDriver μ z₀ x Z
  have hZ_cont : ContinuousOn Z (Ici 0) :=
    continuousOn_twoSidedSkorokhodOdeReflect hab.le z₀ hμ_cont hμ_lip hx
  have hZ_mem : ∀ s ≥ 0, Z s ∈ Icc a b := fun s hs ↦
    twoSidedSkorokhodOdeReflect_mem_Icc hab.le z₀ hμ_cont hμ_lip hx hs
  have hD_cont : ContinuousOn D (Ici 0) := continuousOn_Ici_of_Icc fun T hT ↦
    continuousOn_twoSidedSkorokhodOdeDriver hT
      (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) (hx.mono Icc_subset_Ici_self)
      (hZ_cont.mono Icc_subset_Ici_self) fun s hs ↦ hZ_mem s hs.1
  have hD0 : D 0 ∈ Icc a b := by simpa [D, twoSidedSkorokhodOdeDriver_apply] using hz₀
  have hsol := isTwoSidedSkorokhodSolution_twoSidedSkorokhodReflect hab hD0 hD_cont
  have heq : ∀ t ≥ 0, twoSidedSkorokhodReflect a b D t = Z t := fun t ht ↦
    (twoSidedSkorokhodOdeReflect_eq hab.le z₀ hμ_cont hμ_lip hx ht).symm
  rcases hsol with ⟨_, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨fun t ht ↦ hZ_mem t ht, h2, h3, h4, h5, h6, h7, ?_, fun T hT ↦ ?_⟩
  · intro t ht
    rw [twoSidedSkorokhodOdeLower_def, twoSidedSkorokhodOdeUpper_def]
    change Z t = D t + twoSidedSkorokhodLower a b D t - twoSidedSkorokhodUpper a b D t
    rw [← heq t ht, h8 t ht]
  · obtain ⟨⟨FL, hFL_eq, hFL_null⟩, ⟨FU, hFU_eq, hFU_null⟩⟩ := h9 T hT
    have hsetL : {u ∈ Ioc 0 T | a < Z u} =
        {u ∈ Ioc 0 T | a < twoSidedSkorokhodReflect a b D u} := by
      ext u; exact and_congr_right fun hu ↦ by rw [heq u hu.1.le]
    have hsetU : {u ∈ Ioc 0 T | Z u < b} =
        {u ∈ Ioc 0 T | twoSidedSkorokhodReflect a b D u < b} := by
      ext u; exact and_congr_right fun hu ↦ by rw [heq u hu.1.le]
    exact ⟨⟨FL, hFL_eq, hsetL ▸ hFL_null⟩, ⟨FU, hFU_eq, hsetU ▸ hFU_null⟩⟩

/-- Uniqueness of `(Z, L, U)` solving the reflected ODE problem on `[0, ∞)` when `a < b`. -/
theorem eqOn_of_twoSidedSkorokhodOdeSolution {a b : ℝ} (hab : a < b) {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} {x Z L U : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) (hZc : ContinuousOn Z (Ici 0))
    (hsol : IsTwoSidedSkorokhodSolution a b (twoSidedSkorokhodOdeDriver μ z₀ x Z) Z L U) :
    ∀ t ≥ 0, Z t = twoSidedSkorokhodOdeReflect a b μ z₀ x t ∧
      L t = twoSidedSkorokhodOdeLower a b μ z₀ x t ∧
      U t = twoSidedSkorokhodOdeUpper a b μ z₀ x t := by
  have hz₀ : z₀ ∈ Icc a b := by
    have hZ0 := hsol.1 0 le_rfl
    have hde := hsol.2.2.2.2.2.2.2.1 0 le_rfl
    rw [hde, hsol.2.1, hsol.2.2.1, twoSidedSkorokhodOdeDriver_apply,
      intervalIntegral.integral_same, sub_self] at hZ0
    simpa using hZ0
  have hD_cont : ContinuousOn (twoSidedSkorokhodOdeDriver μ z₀ x Z) (Ici 0) :=
    continuousOn_Ici_of_Icc fun T hT ↦ continuousOn_twoSidedSkorokhodOdeDriver hT
      (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) (hx.mono Icc_subset_Ici_self)
      (hZc.mono Icc_subset_Ici_self) fun s hs ↦ hsol.1 s hs.1
  have hD0 : twoSidedSkorokhodOdeDriver μ z₀ x Z 0 ∈ Icc a b := by
    simpa [twoSidedSkorokhodOdeDriver_apply] using hz₀
  have hsol_ref := isTwoSidedSkorokhodSolution_twoSidedSkorokhodReflect hab hD0 hD_cont
  have hZ_ref := eqOn_reflect_of_isTwoSidedSkorokhodSolution hsol hsol_ref
  have hZ_ode : ∀ t ≥ 0, Z t = twoSidedSkorokhodOdeReflect a b μ z₀ x t := fun t ht ↦ by
    have heq := twoSidedSkorokhodOdeReflect_eqOn_horizon (T := t) hab.le hμ_cont hμ_lip hx
      (hZc.mono Icc_subset_Ici_self) (fun s hs ↦ hsol.1 s hs.1) (fun s hs ↦ hZ_ref s hs.1)
    exact (heq (right_mem_Icc.mpr ht)).symm
  have hD_eq : EqOn (twoSidedSkorokhodOdeDriver μ z₀ x Z)
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) (Ici 0) := by
    intro t ht
    dsimp only [twoSidedSkorokhodOdeDriver]
    congr 1; congr 1
    exact intervalIntegral.integral_congr fun r hr ↦ by
      rw [Set.uIcc_of_le ht] at hr
      rw [hZ_ode r hr.1]
  have hsol_lu := eqOn_of_isTwoSidedSkorokhodSolution hab hsol hsol_ref
  intro t ht
  have heq_t : EqOn (twoSidedSkorokhodOdeDriver μ z₀ x Z)
      (twoSidedSkorokhodOdeDriver μ z₀ x (twoSidedSkorokhodOdeReflect a b μ z₀ x)) (Icc 0 t) :=
    fun _ hs ↦ hD_eq hs.1
  exact ⟨hZ_ode t ht,
    (hsol_lu t ht).2.1.trans (twoSidedSkorokhodLower_eq_of_eqOn a b ht heq_t),
    (hsol_lu t ht).2.2.trans (twoSidedSkorokhodUpper_eq_of_eqOn a b ht heq_t)⟩

/-- Existence and uniqueness of `(Z, L, U)` solving the reflected ODE problem on `[0, ∞)` when
`a < b`, `z₀ ∈ [a, b]`, `μ` is continuous and locally Lipschitz, and `x` is continuous. -/
theorem existsUnique_twoSidedSkorokhodOdeSolution {a b : ℝ} (hab : a < b) {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} (hz₀ : z₀ ∈ Icc a b) {x : ℝ → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hx : ContinuousOn x (Ici 0)) :
    ∃ Z L U : ℝ → ℝ, ContinuousOn Z (Ici 0) ∧
      IsTwoSidedSkorokhodSolution a b (twoSidedSkorokhodOdeDriver μ z₀ x Z) Z L U ∧
      ∀ Z' L' U' : ℝ → ℝ, ContinuousOn Z' (Ici 0) →
        IsTwoSidedSkorokhodSolution a b (twoSidedSkorokhodOdeDriver μ z₀ x Z') Z' L' U' →
        ∀ t ≥ 0, Z' t = Z t ∧ L' t = L t ∧ U' t = U t :=
  ⟨twoSidedSkorokhodOdeReflect a b μ z₀ x, twoSidedSkorokhodOdeLower a b μ z₀ x,
    twoSidedSkorokhodOdeUpper a b μ z₀ x,
    continuousOn_twoSidedSkorokhodOdeReflect hab.le z₀ hμ_cont hμ_lip hx,
    isTwoSidedSkorokhodSolution_twoSidedSkorokhodOdeReflect hab hz₀ hμ_cont hμ_lip hx,
    fun _ _ _ hZc' hsol' ↦
      eqOn_of_twoSidedSkorokhodOdeSolution hab hμ_cont hμ_lip hx hZc' hsol'⟩

end ReflectedODE

/-! ### 2. Raw-Filtration Strong Adaptedness for Reflected ODEs -/

section OdeAdaptedness

private lemma continuousOn_twoSidedSkorokhodOdeDriver_path {a b : ℝ} {μ : ℝ → ℝ → ℝ}
    {z₀ : ℝ} {X Z : ℝ≥0 → ℝ}
    (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hX : Continuous X) (hZ : Continuous Z) (hZ_mem : ∀ t, Z t ∈ Icc a b) :
    Continuous fun t : ℝ≥0 ↦
      twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal) (fun s ↦ Z s.toNNReal) (t : ℝ) := by
  have hc : ContinuousOn (twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal)
        (fun s ↦ Z s.toNNReal)) (Ici 0) := continuousOn_Ici_of_Icc fun T hT ↦
    continuousOn_twoSidedSkorokhodOdeDriver hT
      (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
      (hX.comp continuous_real_toNNReal).continuousOn
      (hZ.comp continuous_real_toNNReal).continuousOn
      fun s _ ↦ hZ_mem s.toNNReal
  exact hc.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg

private lemma stronglyAdapted_odeDriver {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ} (z₀ : ℝ)
    {X Z : ℝ≥0 → Ω → ℝ} (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hZ_sa : StronglyAdapted ℱ Z) (hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω))
    (hZ_mem : ∀ t ω, Z t ω ∈ Icc a b) :
    StronglyAdapted ℱ (fun t ω ↦
      twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω)
        (fun s ↦ Z s.toNNReal ω) (t : ℝ)) ∧
      ∀ ω, Continuous (fun t : ℝ≥0 ↦
        twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω)
          (fun s ↦ Z s.toNNReal ω) (t : ℝ)) := by
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ μ (t : ℝ) (Z t ω)
  have hH_sa : StronglyAdapted ℱ H := fun t ↦ by
    have hcont_t : Continuous fun y : ℝ ↦ μ (t : ℝ) (Set.projIcc a b hab y : ℝ) := by
      have h1 : Continuous fun y : ℝ ↦ ((t : ℝ), (Set.projIcc a b hab y : ℝ)) :=
        continuous_const.prodMk (continuous_subtypeVal.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))
      exact hμ_cont.comp_continuous h1 fun y ↦ ⟨t.coe_nonneg, Subtype.coe_prop _⟩
    have heq_t : H t = fun ω ↦ μ (t : ℝ) (Set.projIcc a b hab (Z t ω) : ℝ) := by
      ext ω; dsimp only [H]
      rw [congrArg Subtype.val (Set.projIcc_of_mem hab (hZ_mem t ω))]
    rw [heq_t]
    exact hcont_t.comp_stronglyMeasurable (hZ_sa t)
  have hH_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ H t ω) :=
    hμ_cont.comp_continuous (NNReal.continuous_coe.prodMk (hZ_cont ω)) fun t ↦
      ⟨t.coe_nonneg, hZ_mem t ω⟩
  have hI_sa : StronglyAdapted ℱ fun t ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), H s.toNNReal ω := by
    intro t
    let τ (m : ℕ) (j : Fin (2 ^ m + 1)) : ℝ≥0 := ⟨(j : ℕ) * (t : ℝ) / 2 ^ m, by positivity⟩
    have hτ_mono (m : ℕ) : Monotone (τ m) := fun _ _ hij ↦
      NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) t.coe_nonneg) (by positivity))
    have hτ_zero (m : ℕ) : τ m 0 = 0 := NNReal.eq (by
      change ((0 : ℕ) : ℝ) * (t : ℝ) / 2 ^ m = (0 : ℝ); simp)
    have hτ_last (m : ℕ) : τ m (Fin.last (2 ^ m)) = t := NNReal.eq (by
      change ((2 ^ m : ℕ) : ℝ) * (t : ℝ) / 2 ^ m = (t : ℝ)
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)])
    have hτ_le (m : ℕ) (j : Fin (2 ^ m + 1)) : τ m j ≤ t := by
      rw [← hτ_last m]; exact hτ_mono m (Fin.le_last j)
    have hτ_mesh (m : ℕ) (i : Fin (2 ^ m)) :
        (τ m i.succ : ℝ) - τ m i.castSucc ≤ (t : ℝ) * (1 / 2 : ℝ) ^ m := by
      change ((i + 1 : ℕ) : ℝ) * (t : ℝ) / 2 ^ m - ((i : ℕ) : ℝ) * (t : ℝ) / 2 ^ m ≤ _
      push_cast; rw [one_div_pow]; exact le_of_eq (by ring)
    let S (m : ℕ) (ω : Ω) : ℝ := ∑ i : Fin (2 ^ m),
      H (τ m i.castSucc) ω * ((τ m i.succ : ℝ) - τ m i.castSucc)
    have hS_sm (m : ℕ) : StronglyMeasurable[ℱ t] (S m) := by
      have hsum : S m = ∑ i : Fin (2 ^ m), fun ω ↦
          H (τ m i.castSucc) ω * ((τ m i.succ : ℝ) - τ m i.castSucc) := by
        ext ω; simp [S]
      rw [hsum]
      exact Finset.stronglyMeasurable_sum _ fun (i : Fin (2 ^ m)) _ ↦
        ((hH_sa (τ m i.castSucc)).mono (ℱ.mono (hτ_le m i.castSucc))).mul_const _
    have hlim (ω : Ω) : Tendsto (fun m ↦ S m ω) atTop
        (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), H s.toNNReal ω)) := by
      let A : ℝ≥0 → Ω → ℝ := fun s _ ↦ (s : ℝ)
      have hAc : ContinuousOn (fun s : ℝ≥0 ↦ A s ω) (Icc 0 t) :=
        NNReal.continuous_coe.continuousOn
      have hAm : MonotoneOn (fun s : ℝ≥0 ↦ A s ω) (Icc 0 t) := fun _ _ _ _ h ↦ h
      have hAbv : BoundedVariationOn (fun s : ℝ≥0 ↦ A s ω) (Icc 0 t) :=
        hAm.boundedVariationOn (C := (t : ℝ)) fun s hs ↦ by
          dsimp only [A]
          exact abs_le.mpr ⟨by linarith [s.coe_nonneg, t.coe_nonneg], NNReal.coe_le_coe.mpr hs.2⟩
      have hspi := tendsto_leftItoSum_stieltjesProcessIntegral (Y := H) (A := A) (t := t)
        (ω := ω) (hH_cont ω).continuousOn hAc hAbv hτ_mono hτ_zero hτ_last hτ_mesh
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (t : ℝ))
      have heq := stieltjesProcessIntegral_eq_setIntegral_stieltjesFunction
        (FA := StieltjesFunction.id) (Y := H) (A := A) (T := t) (ω := ω)
        (hH_cont ω).continuousOn hAc hAm fun s hs ↦ by
          simp [A, Real.coe_toNNReal s hs.1]
      rw [← Real.volume_eq_stieltjes_id, ← intervalIntegral.integral_of_le t.coe_nonneg] at heq
      rw [heq] at hspi
      exact hspi.congr fun m ↦ by simp only [leftItoSum_def, A, S]
    exact stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr hlim)
  refine ⟨fun t ↦ ?_, fun ω ↦
    continuousOn_twoSidedSkorokhodOdeDriver_path hμ_cont (hX_cont ω) (hZ_cont ω)
      (fun s ↦ hZ_mem s ω)⟩
  have heq : (fun ω ↦ twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω)
      (fun s ↦ Z s.toNNReal ω) (t : ℝ)) =
      fun ω ↦ z₀ + (∫ s in (0 : ℝ)..(t : ℝ), H s.toNNReal ω) + (X t ω - X 0 ω) := by
    ext ω; simp only [twoSidedSkorokhodOdeDriver_apply, H, Real.toNNReal_coe, Real.toNNReal_zero]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1]
  dsimp only
  rw [heq]
  exact ((hI_sa t).const_add z₀).add ((hX_sa t).sub ((hX_sa 0).mono (ℱ.mono (bot_le : 0 ≤ t))))

private def odePicard {Ω : Type*} (a b : ℝ) (hab : a ≤ b) (μ : ℝ → ℝ → ℝ) (z₀ : ℝ)
    (X : ℝ≥0 → Ω → ℝ) : ℕ → ℝ≥0 → Ω → ℝ
  | 0, _, _ => (Set.projIcc a b hab z₀ : ℝ)
  | n + 1, t, ω => twoSidedSkorokhodReflect a b (twoSidedSkorokhodOdeDriver μ z₀
      (fun s ↦ X s.toNNReal ω) (fun s ↦ odePicard a b hab μ z₀ X n s.toNNReal ω)) (t : ℝ)

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodOdeReflect` for continuous
strongly adapted driving processes `X`. -/
theorem stronglyAdapted_twoSidedSkorokhodOdeReflect {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ} (z₀ : ℝ)
    {X : ℝ≥0 → Ω → ℝ} (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodOdeReflect a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ) := by
  let picard := odePicard a b hab μ z₀ X
  have hpic : ∀ n, StronglyAdapted ℱ (picard n) ∧ (∀ ω, Continuous (fun t ↦ picard n t ω)) ∧
      (∀ t ω, picard n t ω ∈ Icc a b) := by
    intro n; induction n with
    | zero =>
      exact ⟨stronglyAdapted_const ℱ _, fun _ ↦ continuous_const, fun _ _ ↦ Subtype.coe_prop _⟩
    | succ n ih =>
      obtain ⟨hD_sa, hD_cont⟩ := stronglyAdapted_odeDriver ℱ hab z₀ hμ_cont hX_sa hX_cont
        ih.1 ih.2.1 ih.2.2
      let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ twoSidedSkorokhodOdeDriver μ z₀
        (fun s ↦ X s.toNNReal ω) (fun s ↦ picard n s.toNNReal ω) (t : ℝ)
      have heq : ∀ t ω, picard (n + 1) t ω =
          twoSidedSkorokhodReflect a b (fun s ↦ D s.toNNReal ω) (t : ℝ) := fun t ω ↦
        twoSidedSkorokhodReflect_eq_of_eqOn a b t.coe_nonneg fun s hs ↦ by
          simp only [D, picard, Real.coe_toNNReal s hs.1]
      refine ⟨fun t ↦ ?_, fun ω ↦ ?_, fun t ω ↦ ?_⟩
      · rw [show picard (n + 1) t = fun ω ↦
            twoSidedSkorokhodReflect a b (fun s ↦ D s.toNNReal ω) (t : ℝ) from
          funext fun ω ↦ heq t ω]
        exact stronglyAdapted_twoSidedSkorokhodReflect ℱ a b hD_sa hD_cont t
      · have heq' : (fun t : ℝ≥0 ↦ picard (n + 1) t ω) = fun t : ℝ≥0 ↦
            twoSidedSkorokhodReflect a b (fun s ↦ D s.toNNReal ω) (t : ℝ) :=
          funext fun t ↦ heq t ω
        rw [heq']
        have hDc : ContinuousOn (fun s : ℝ ↦ D s.toNNReal ω) (Ici 0) :=
          ((hD_cont ω).comp continuous_real_toNNReal).continuousOn
        exact (continuousOn_Ici_of_Icc fun T _ ↦ continuousOn_twoSidedSkorokhodReflect a b hab
          (hDc.mono Icc_subset_Ici_self)).comp_continuous NNReal.continuous_coe
          fun t ↦ t.coe_nonneg
      · have hDc : ContinuousOn (twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω)
            (fun s ↦ picard n s.toNNReal ω)) (Icc 0 (t : ℝ)) :=
          continuousOn_twoSidedSkorokhodOdeDriver t.coe_nonneg
            (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
            ((hX_cont ω).comp continuous_real_toNNReal).continuousOn
            ((ih.2.1 ω).comp continuous_real_toNNReal).continuousOn fun s _ ↦ ih.2.2 s.toNNReal ω
        exact twoSidedSkorokhodReflect_mem_Icc hab t.coe_nonneg
          (isCompact_Icc.image_of_continuousOn hDc).isBounded
  intro t
  let Z : Ω → ℝ → ℝ := fun ω s ↦ twoSidedSkorokhodOdeReflect a b μ z₀ (fun r ↦ X r.toNNReal ω) s
  have hlim : ∀ ω, Tendsto (fun n ↦ picard n t ω) atTop (𝓝 (Z ω (t : ℝ))) := by
    intro ω
    obtain ⟨K, hK, hlip⟩ := hμ_lip (t : ℝ) t.coe_nonneg
    let c : ℝ := 4 * (K + 1)
    have hc : 0 < c := by positivity
    have hXc : ContinuousOn (fun s : ℝ ↦ X s.toNNReal ω) (Ici 0) :=
      ((hX_cont ω).comp continuous_real_toNNReal).continuousOn
    have hZc := continuousOn_twoSidedSkorokhodOdeReflect hab z₀ hμ_cont hμ_lip hXc
    have hZm : ∀ s ∈ Icc 0 (t : ℝ), Z ω s ∈ Icc a b := fun s hs ↦
      twoSidedSkorokhodOdeReflect_mem_Icc hab z₀ hμ_cont hμ_lip hXc hs.1
    have hZeq : ∀ s ∈ Icc 0 (t : ℝ), Z ω s = twoSidedSkorokhodReflect a b
        (twoSidedSkorokhodOdeDriver μ z₀ (fun r ↦ X r.toNNReal ω) (Z ω)) s := fun s hs ↦
      twoSidedSkorokhodOdeReflect_eq hab z₀ hμ_cont hμ_lip hXc hs.1
    have hbd (n : ℕ) : ∀ s ∈ Icc 0 (t : ℝ),
        |picard n s.toNNReal ω - Z ω s| ≤ (b - a) * (1 / 2 : ℝ) ^ n * Real.exp (c * s) := by
      induction n with
      | zero =>
        intro s hs
        have h1 : picard 0 s.toNNReal ω ∈ Icc a b := (hpic 0).2.2 _ _
        have h2 : Z ω s ∈ Icc a b := hZm s hs
        have hexp : 1 ≤ Real.exp (c * s) := Real.one_le_exp (mul_nonneg hc.le hs.1)
        calc
          |picard 0 s.toNNReal ω - Z ω s| ≤ b - a :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          _ = (b - a) * (1 / 2 : ℝ) ^ 0 * 1 := by rw [pow_zero, mul_one, mul_one]
          _ ≤ (b - a) * (1 / 2 : ℝ) ^ 0 * Real.exp (c * s) :=
            mul_le_mul_of_nonneg_left hexp (by rw [pow_zero, mul_one]; exact sub_nonneg.mpr hab)
      | succ n ihn =>
        intro s hs
        have hP_c : ContinuousOn (fun r : ℝ ↦ picard n r.toNNReal ω) (Icc 0 (t : ℝ)) :=
          (((hpic n).2.1 ω).comp continuous_real_toNNReal).continuousOn
        have hdrv_n := continuousOn_twoSidedSkorokhodOdeDriver t.coe_nonneg (z₀ := z₀)
          (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
          (hXc.mono Icc_subset_Ici_self) hP_c fun r _ ↦ (hpic n).2.2 r.toNNReal ω
        have hdrv_z := continuousOn_twoSidedSkorokhodOdeDriver t.coe_nonneg (z₀ := z₀)
          (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
          (hXc.mono Icc_subset_Ici_self) (hZc.mono Icc_subset_Ici_self) hZm
        have hdr := abs_odeDriver_sub_le z₀ (fun r ↦ X r.toNNReal ω) hs hc hK
          (mul_nonneg (sub_nonneg.mpr hab) (by positivity))
          (hμ_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)) hlip hP_c
          (hZc.mono Icc_subset_Ici_self) (fun r _ ↦ (hpic n).2.2 r.toNNReal ω) hZm ihn
        have href := abs_twoSidedSkorokhodReflect_sub_le a b hs.1
          (isCompact_Icc.image_of_continuousOn (hdrv_n.mono (Icc_subset_Icc_right hs.2))).isBounded
          (isCompact_Icc.image_of_continuousOn (hdrv_z.mono (Icc_subset_Icc_right hs.2))).isBounded
          hdr
        have hKc : 2 * (K / c) ≤ 1 / 2 := by
          calc 2 * (K / c) = (2 * K) / (4 * (K + 1)) := by dsimp [c]; ring
            _ ≤ (2 * (K + 1)) / (4 * (K + 1)) := by gcongr; linarith
            _ = 1 / 2 := by field_simp; ring
        have hp_eq : picard (n + 1) s.toNNReal ω = twoSidedSkorokhodReflect a b
            (twoSidedSkorokhodOdeDriver μ z₀ (fun r ↦ X r.toNNReal ω)
              (fun r ↦ picard n r.toNNReal ω)) s := by
          change odePicard a b hab μ z₀ X (n + 1) s.toNNReal ω = _
          simp only [odePicard, Real.coe_toNNReal s hs.1]; rfl
        rw [hp_eq, hZeq s hs]
        refine href.trans ?_
        calc 2 * (K / c * ((b - a) * (1 / 2 : ℝ) ^ n) * Real.exp (c * s))
            = (2 * (K / c)) * ((b - a) * (1 / 2 : ℝ) ^ n * Real.exp (c * s)) := by ring
          _ ≤ (1 / 2) * ((b - a) * (1 / 2 : ℝ) ^ n * Real.exp (c * s)) :=
              mul_le_mul_of_nonneg_right hKc (by positivity)
          _ = (b - a) * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (c * s) := by rw [pow_succ']; ring
    have hbd_t (n : ℕ) : |picard n t ω - Z ω (t : ℝ)| ≤
        ((b - a) * Real.exp (c * (t : ℝ))) * (1 / 2 : ℝ) ^ n := by
      have h := hbd n (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
      rw [Real.toNNReal_coe] at h
      exact h.trans_eq (by ring)
    have hlim_mul :
        Tendsto (fun n : ℕ ↦ ((b - a) * Real.exp (c * (t : ℝ))) * (1 / 2 : ℝ) ^ n)
          atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul ((b - a) * Real.exp (c * (t : ℝ)))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs, sub_zero] using hbd_t n) hlim_mul)
  exact stronglyMeasurable_of_tendsto atTop (fun n ↦ (hpic n).1 t) (tendsto_pi_nhds.mpr hlim)

private lemma stronglyAdapted_odeDriver_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ} (z₀ : ℝ)
    {X : ℝ≥0 → Ω → ℝ} (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    let Z : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ twoSidedSkorokhodOdeReflect a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)
    let D : ℝ≥0 → Ω → ℝ := fun t ω ↦
      twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω) (fun s ↦ Z s.toNNReal ω) (t : ℝ)
    StronglyAdapted ℱ D ∧ (∀ ω, Continuous (fun t ↦ D t ω)) ∧
      ∀ (t : ℝ≥0) ω, EqOn (fun s ↦ D s.toNNReal ω)
        (twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω)
          (twoSidedSkorokhodOdeReflect a b μ z₀ (fun s ↦ X s.toNNReal ω))) (Icc 0 (t : ℝ)) := by
  intro Z D
  have hZ_sa : StronglyAdapted ℱ Z :=
    stronglyAdapted_twoSidedSkorokhodOdeReflect ℱ hab z₀ hμ_cont hμ_lip hX_sa hX_cont
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦
    (continuousOn_twoSidedSkorokhodOdeReflect hab z₀ hμ_cont hμ_lip
      ((hX_cont ω).comp continuous_real_toNNReal).continuousOn).comp_continuous
        NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hZ_mem : ∀ t ω, Z t ω ∈ Icc a b := fun t ω ↦
    twoSidedSkorokhodOdeReflect_mem_Icc hab z₀ hμ_cont hμ_lip
      ((hX_cont ω).comp continuous_real_toNNReal).continuousOn t.coe_nonneg
  obtain ⟨hD_sa, hD_cont⟩ := stronglyAdapted_odeDriver ℱ hab z₀ hμ_cont hX_sa hX_cont
    hZ_sa hZ_cont hZ_mem
  refine ⟨hD_sa, hD_cont, fun t ω s hs ↦ ?_⟩
  dsimp only [D]; rw [Real.coe_toNNReal s hs.1]
  simp only [twoSidedSkorokhodOdeDriver_apply]; congr 2
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hr
  simp only [Z, Real.coe_toNNReal r hr.1]

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodOdeLower`. -/
theorem stronglyAdapted_twoSidedSkorokhodOdeLower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ} (z₀ : ℝ)
    {X : ℝ≥0 → Ω → ℝ} (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodOdeLower a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ) := fun t ↦ by
  let Z : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ twoSidedSkorokhodOdeReflect a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦
    twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω) (fun s ↦ Z s.toNNReal ω) (t : ℝ)
  obtain ⟨hD_sa, hD_cont, heq⟩ :=
    stronglyAdapted_odeDriver_sol ℱ hab z₀ hμ_cont hμ_lip hX_sa hX_cont
  dsimp only
  rw [show (fun ω ↦ twoSidedSkorokhodOdeLower a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)) =
      fun ω ↦ twoSidedSkorokhodLower a b (fun s ↦ D s.toNNReal ω) (t : ℝ) from
    funext fun ω ↦ by
      rw [twoSidedSkorokhodOdeLower_apply]
      exact (twoSidedSkorokhodLower_eq_of_eqOn a b t.coe_nonneg (heq t ω)).symm]
  exact stronglyAdapted_twoSidedSkorokhodLower ℱ hab hD_sa hD_cont t

/-- Raw-filtration strong adaptedness of `twoSidedSkorokhodOdeUpper`. -/
theorem stronglyAdapted_twoSidedSkorokhodOdeUpper {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ} (hab : a ≤ b) {μ : ℝ → ℝ → ℝ} (z₀ : ℝ)
    {X : ℝ≥0 → Ω → ℝ} (hμ_cont : ContinuousOn (Function.uncurry μ) (Ici 0 ×ˢ Icc a b))
    (hμ_lip : ∀ T ≥ 0, ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |μ s z₁ - μ s z₂| ≤ K * |z₁ - z₂|)
    (hX_sa : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ fun t ω ↦
      twoSidedSkorokhodOdeUpper a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ) := fun t ↦ by
  let Z : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ twoSidedSkorokhodOdeReflect a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦
    twoSidedSkorokhodOdeDriver μ z₀ (fun s ↦ X s.toNNReal ω) (fun s ↦ Z s.toNNReal ω) (t : ℝ)
  obtain ⟨hD_sa, hD_cont, heq⟩ :=
    stronglyAdapted_odeDriver_sol ℱ hab z₀ hμ_cont hμ_lip hX_sa hX_cont
  dsimp only
  rw [show (fun ω ↦ twoSidedSkorokhodOdeUpper a b μ z₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)) =
      fun ω ↦ twoSidedSkorokhodUpper a b (fun s ↦ D s.toNNReal ω) (t : ℝ) from
    funext fun ω ↦ by
      rw [twoSidedSkorokhodOdeUpper_apply]
      exact (twoSidedSkorokhodUpper_eq_of_eqOn a b t.coe_nonneg (heq t ω)).symm]
  exact stronglyAdapted_twoSidedSkorokhodUpper ℱ hab hD_sa hD_cont t

end OdeAdaptedness

end ProbabilityTheory
