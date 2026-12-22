/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.AveragedTaylor
public import PaperLib.Analysis.BoundedVariation.OperatorBV.SymbolFactorization
public import PaperLib.Analysis.OperatorBV.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Full Smith Kernel, Singular Integration by Parts, and Smooth Truncations

This module develops the smooth radial cutoff `PaperLib.OperatorBV.radialCutoff`, establishes joint
smoothness off the diagonal and singular derivative bounds for
`PaperLib.OperatorBV.smithBaseKernel`, defines the full $\mathbb{C}$-elliptic Smith kernel
`PaperLib.OperatorBV.smithKernel` via singular integration by parts, proves the integral
representation formula and Riesz-potential bound, and constructs the globally smooth truncated
kernel `PaperLib.OperatorBV.smithKernelCutoff` with its uniform Lipschitz estimate.

All results use standard Lean axioms.

## Main definitions

* `PaperLib.OperatorBV.unitAnnulusCutoff`
* `PaperLib.OperatorBV.radialCutoff`
* `PaperLib.OperatorBV.smithRadialInt`
* `PaperLib.OperatorBV.smithKernel`
* `PaperLib.OperatorBV.smithKernelCutoff`

## Main results

* `PaperLib.OperatorBV.iterCoordDerivList_smithBaseKernel_bound`
* `PaperLib.OperatorBV.smithKernel_norm_bound`
* `PaperLib.OperatorBV.integral_smithBaseKernel_smul_iterCoordDerivList_eq`
* `PaperLib.OperatorBV.eq_taylorPolyProj_add_integral_smithKernel`
* `PaperLib.OperatorBV.smithKernelCutoff_contDiff`
* `PaperLib.OperatorBV.smithKernelCutoff_sub_norm_bound`
* `PaperLib.OperatorBV.smithKernelCutoff_lipschitzOn`

## References

* K. T. Smith, *Formulas to represent functions by their derivatives*, Math. Ann. 188 (1970),
  53–77.
* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Smooth Radial Cutoff and Derivative Scaling -/

section RadialCutoff

variable {E : Type*} [NormedAddCommGroup E]

/-- Smooth radial cutoff on `E` vanishing on `closedBall 0 1` and equal to `1` outside
`ball 0 √2`. -/
def unitAnnulusCutoff (w : E) : ℝ := Real.smoothTransition (‖w‖ ^ 2 - 1)

/-- Definitional expansion of `unitAnnulusCutoff`. -/
theorem unitAnnulusCutoff_def (w : E) :
    unitAnnulusCutoff w = Real.smoothTransition (‖w‖ ^ 2 - 1) := by unfold unitAnnulusCutoff; rfl

/-- `unitAnnulusCutoff` is infinitely smooth on `E`. -/
theorem unitAnnulusCutoff_contDiff [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (unitAnnulusCutoff : E → ℝ) := by
  simp_rw [funext unitAnnulusCutoff_def]
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_norm_sq ℝ).sub contDiff_const)

/-- `unitAnnulusCutoff` vanishes on the closed unit ball `‖w‖ ≤ 1`. -/
theorem unitAnnulusCutoff_zero_of_le {w : E} (hw : ‖w‖ ≤ 1) : unitAnnulusCutoff w = 0 :=
  unitAnnulusCutoff_def w ▸ Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])

/-- `unitAnnulusCutoff` equals `1` whenever `√2 ≤ ‖w‖`. -/
theorem unitAnnulusCutoff_one_of_le {w : E} (hw : Real.sqrt 2 ≤ ‖w‖) :
    unitAnnulusCutoff w = 1 := by
  rw [unitAnnulusCutoff_def]; refine Real.smoothTransition.one_of_one_le ?_
  linarith [(Real.sq_sqrt (by norm_num)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg 2) hw 2)]

/-- `unitAnnulusCutoff` is pointwise nonnegative. -/
theorem unitAnnulusCutoff_nonneg (w : E) : 0 ≤ unitAnnulusCutoff w :=
  unitAnnulusCutoff_def w ▸ Real.smoothTransition.nonneg _

/-- `unitAnnulusCutoff` is bounded above by `1`. -/
theorem unitAnnulusCutoff_le_one (w : E) : unitAnnulusCutoff w ≤ 1 :=
  unitAnnulusCutoff_def w ▸ Real.smoothTransition.le_one _

/-- Smooth radial cutoff at scale `ε` centered at `x`, vanishing for `‖z - x‖ ≤ ε` and equal to
`1` for `√2 * ε ≤ ‖z - x‖`. -/
def radialCutoff (ε : ℝ) (x z : E) : ℝ := Real.smoothTransition (‖z - x‖ ^ 2 / ε ^ 2 - 1)

/-- Definitional expansion of `radialCutoff`. -/
theorem radialCutoff_def (ε : ℝ) (x z : E) :
    radialCutoff ε x z = Real.smoothTransition (‖z - x‖ ^ 2 / ε ^ 2 - 1) := by
  unfold radialCutoff; rfl

/-- `radialCutoff ε x z` equals `unitAnnulusCutoff (ε⁻¹ • (z - x))` for all `ε : ℝ`. -/
theorem radialCutoff_eq_unitAnnulusCutoff [NormedSpace ℝ E] (ε : ℝ) (x z : E) :
    radialCutoff ε x z = unitAnnulusCutoff (ε⁻¹ • (z - x)) := by
  rw [radialCutoff_def, unitAnnulusCutoff_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, div_eq_mul_inv, mul_comm (‖z - x‖ ^ 2) ((ε ^ 2)⁻¹)]

/-- For any `ε : ℝ`, `(x, z) ↦ radialCutoff ε x z` is jointly `C^∞` on `E × E`. -/
theorem radialCutoff_contDiff [InnerProductSpace ℝ E] (ε : ℝ) :
    ContDiff ℝ ∞ (fun p : E × E ↦ radialCutoff ε p.1 p.2) := by
  rw [show (fun p : E × E ↦ radialCutoff ε p.1 p.2) = fun p ↦
    unitAnnulusCutoff (ε⁻¹ • (p.2 - p.1)) from funext fun p ↦
      radialCutoff_eq_unitAnnulusCutoff ε p.1 p.2]
  exact unitAnnulusCutoff_contDiff.comp (contDiff_const.smul (contDiff_snd.sub contDiff_fst))

/-- For `0 < ε`, `radialCutoff ε x z` vanishes when `‖z - x‖ ≤ ε`. -/
theorem radialCutoff_zero_of_le [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) {x z : E}
    (hz : ‖z - x‖ ≤ ε) : radialCutoff ε x z = 0 := by
  rw [radialCutoff_eq_unitAnnulusCutoff ε]; refine unitAnnulusCutoff_zero_of_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]; exact (inv_mul_le_one₀ hε).mpr hz

/-- For `0 < ε`, `radialCutoff ε x z` equals `1` when `√2 * ε ≤ ‖z - x‖`. -/
theorem radialCutoff_one_of_le [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) {x z : E}
    (hz : Real.sqrt 2 * ε ≤ ‖z - x‖) : radialCutoff ε x z = 1 := by
  rw [radialCutoff_eq_unitAnnulusCutoff ε]; refine unitAnnulusCutoff_one_of_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul]
  exact (le_div_iff₀ hε).mpr hz

/-- `radialCutoff` is pointwise nonnegative. -/
theorem radialCutoff_nonneg (ε : ℝ) (x z : E) : 0 ≤ radialCutoff ε x z :=
  radialCutoff_def ε x z ▸ Real.smoothTransition.nonneg _

/-- `radialCutoff` is bounded above by `1`. -/
theorem radialCutoff_le_one (ε : ℝ) (x z : E) : radialCutoff ε x z ≤ 1 :=
  radialCutoff_def ε x z ▸ Real.smoothTransition.le_one _

private theorem iterCoordDerivList_eq_of_eventuallyEq_const {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : List (Fin (Module.finrank ℝ E))} (hL : L ≠ []) {φ : E → V} {c : V} {z : E}
    (hφ : φ =ᶠ[𝓝 z] fun _ ↦ c) : iterCoordDerivList L φ z = 0 := by
  induction L generalizing z with
  | nil => exact absurd rfl hL
  | cons i is ih =>
    rcases is with _ | ⟨j, js⟩
    · rw [iterCoordDerivList_cons, iterCoordDerivList_nil]; dsimp only
      rw [hφ.lineDeriv_eq (𝕜 := ℝ), lineDeriv, deriv_const]
    · obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hφ
      have hev : iterCoordDerivList (j :: js) φ =ᶠ[𝓝 z] fun _ ↦ 0 :=
        _root_.eventually_nhds_iff.mpr ⟨U, fun _ hy ↦ ih (List.cons_ne_nil j js)
          (_root_.eventually_nhds_iff.mpr ⟨U, hU_sub, hU_open, hy⟩), hU_open, hzU⟩
      rw [iterCoordDerivList_cons]; dsimp only
      rw [hev.lineDeriv_eq (𝕜 := ℝ), lineDeriv, deriv_const]

private theorem iterCoordDerivList_congr_open {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {L : List (Fin (Module.finrank ℝ E))} {f g : E → V}
    (hfg : ∀ y ∈ U, f y = g y) {z : E} (hz : z ∈ U) :
    iterCoordDerivList L f z = iterCoordDerivList L g z := by
  induction L generalizing z with
  | nil => simp [hfg z hz]
  | cons i is ih =>
    rw [iterCoordDerivList_cons, iterCoordDerivList_cons]
    exact (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun _ hy ↦ ih hy).lineDeriv_eq

private theorem tsupport_iterCoordDerivList_subset_aux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : List (Fin (Module.finrank ℝ E))) (f : E → V) :
    tsupport (iterCoordDerivList L f) ⊆ tsupport f := by
  induction L with
  | nil => rw [iterCoordDerivList_nil]
  | cons i is ih =>
    rw [iterCoordDerivList_cons]; refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
    by_contra hxn
    exact hx (by simpa using (notMem_tsupport_iff_eventuallyEq.mp
      fun hm ↦ hxn (ih hm)).lineDeriv_eq (𝕜 := ℝ))

/-- Rescaling and translating `g : E → ℝ` by `z ↦ g (ε⁻¹ • (z - x))` pulls `(ε⁻¹) ^ L.length`
out of `iterCoordDerivList L`. -/
theorem iterCoordDerivList_comp_inv_smul_sub [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : List (Fin (Module.finrank ℝ E))) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (ε : ℝ) (x z : E) :
    iterCoordDerivList L (fun w ↦ g (ε⁻¹ • (w - x))) z =
      (ε⁻¹) ^ L.length * iterCoordDerivList L g (ε⁻¹ • (z - x)) := by
  induction L generalizing z with
  | nil => simp
  | cons i is ih =>
    simp_rw [iterCoordDerivList_cons, show iterCoordDerivList is (fun w ↦ g (ε⁻¹ • (w - x))) =
      fun w ↦ (ε⁻¹) ^ is.length * iterCoordDerivList is g (ε⁻¹ • (w - x)) from funext ih]
    have hg_is : ContDiff ℝ ∞ (iterCoordDerivList is g) :=
      contDiffOn_univ.mp (contDiffOn_iterCoordDerivList_infty hg.contDiffOn isOpen_univ)
    have hcomp : HasFDerivAt
        (fun w ↦ (ε⁻¹) ^ is.length * iterCoordDerivList is g (ε⁻¹ • (w - x))) _ z :=
      ((hg_is.differentiable (by simp) _).hasFDerivAt.comp z
        (((hasFDerivAt_id z).sub_const x).const_smul ε⁻¹)).const_smul ((ε⁻¹) ^ is.length)
    rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, map_smul, List.length_cons, pow_succ, Pi.smul_apply, id_eq]
    rw [(hg_is.differentiable (by simp) _).lineDeriv_eq_fderiv]; ring

/-- Positive-order coordinate derivatives of `radialCutoff ε x` vanish inside `Metric.ball x ε`. -/
theorem iterCoordDerivList_radialCutoff_eq_zero_of_lt [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : List (Fin (Module.finrank ℝ E))} (hL : L ≠ []) {ε : ℝ}
    (hε : 0 < ε) {x z : E} (hz : ‖z - x‖ < ε) :
    iterCoordDerivList L (radialCutoff ε x) z = 0 :=
  iterCoordDerivList_eq_of_eventuallyEq_const hL (c := 0) <|
    Filter.eventuallyEq_of_mem ((isOpen_ball : IsOpen (Metric.ball x ε)).mem_nhds
      (by simpa [mem_ball, dist_eq_norm] using hz)) fun _ hy ↦
      radialCutoff_zero_of_le hε (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hy))

/-- Positive-order coordinate derivatives of `radialCutoff ε x` vanish outside
`Metric.closedBall x (√2 * ε)`. -/
theorem iterCoordDerivList_radialCutoff_eq_zero_of_sqrt_two_mul_lt [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : List (Fin (Module.finrank ℝ E))} (hL : L ≠ []) {ε : ℝ}
    (hε : 0 < ε) {x z : E} (hz : Real.sqrt 2 * ε < ‖z - x‖) :
    iterCoordDerivList L (radialCutoff ε x) z = 0 :=
  iterCoordDerivList_eq_of_eventuallyEq_const hL (c := 1) <|
    Filter.eventuallyEq_of_mem
      ((isOpen_Ioi.preimage (continuous_id.sub continuous_const).norm).mem_nhds hz)
      fun _ hy ↦ radialCutoff_one_of_le hε (le_of_lt hy)

/-- Uniform singular derivative bound for `radialCutoff ε x` when `L ≠ []` and `z ≠ x`. -/
theorem exists_norm_iterCoordDerivList_radialCutoff_le [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : List (Fin (Module.finrank ℝ E))} (hL : L ≠ []) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ x z : E, z ≠ x →
      |iterCoordDerivList L (radialCutoff ε x) z| ≤ C * ‖x - z‖ ^ (-(L.length : ℝ)) := by
  have htsupp : tsupport (iterCoordDerivList L (unitAnnulusCutoff : E → ℝ)) ⊆
      Metric.closedBall 0 (Real.sqrt 2) := closure_minimal (fun w hw ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hgt
    exact hw (iterCoordDerivList_eq_of_eventuallyEq_const hL (c := 1)
      (Filter.eventuallyEq_of_mem ((isOpen_Ioi.preimage continuous_norm).mem_nhds (not_le.mp hgt))
        fun _ hy ↦ unitAnnulusCutoff_one_of_le hy.le))) isClosed_closedBall
  have hcs : HasCompactSupport (iterCoordDerivList L (unitAnnulusCutoff : E → ℝ)) :=
    (isCompact_closedBall (0 : E) (Real.sqrt 2)).of_isClosed_subset isClosed_closure htsupp
  have hcont : Continuous (iterCoordDerivList L (unitAnnulusCutoff : E → ℝ)) :=
    (contDiffOn_univ.mp (contDiffOn_iterCoordDerivList_infty
      unitAnnulusCutoff_contDiff.contDiffOn isOpen_univ)).continuous
  obtain ⟨M, hM⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hcs.norm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  refine ⟨M * Real.sqrt 2 ^ L.length, mul_nonneg hM0 (pow_nonneg (Real.sqrt_nonneg 2) _),
    fun {ε} hε x z hzx ↦ ?_⟩
  have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
  rcases le_or_gt ‖z - x‖ (Real.sqrt 2 * ε) with hle | hlt
  · rw [show radialCutoff ε x = fun w ↦ unitAnnulusCutoff (ε⁻¹ • (w - x)) from
        funext (radialCutoff_eq_unitAnnulusCutoff ε x),
      iterCoordDerivList_comp_inv_smul_sub L unitAnnulusCutoff_contDiff ε x z, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _)]
    have hinv : ε⁻¹ ≤ Real.sqrt 2 * ‖x - z‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hxz_pos, inv_mul_le_iff₀ hε, norm_sub_rev,
        mul_comm]; exact hle
    have hpow : (ε⁻¹) ^ L.length ≤ Real.sqrt 2 ^ L.length * ‖x - z‖ ^ (-(L.length : ℝ)) := by
      simpa [mul_pow, Real.rpow_neg hxz_pos.le, Real.rpow_natCast, inv_pow] using
        pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hinv L.length
    exact (mul_le_mul hpow (by simpa [Real.norm_eq_abs] using hM ⟨ε⁻¹ • (z - x), rfl⟩)
      (abs_nonneg _) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _)
        (Real.rpow_nonneg hxz_pos.le _))).trans_eq (by ring)
  · rw [iterCoordDerivList_radialCutoff_eq_zero_of_sqrt_two_mul_lt hL hε hlt, abs_zero]
    exact mul_nonneg (mul_nonneg hM0 (pow_nonneg (Real.sqrt_nonneg 2) _))
      (Real.rpow_nonneg hxz_pos.le _)

end RadialCutoff

/-! ### Section 2: Smoothness Off Diagonal and Singular Bounds for `smithBaseKernel` -/

section SmithBaseKernelBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial integral factor `∫_{1}^{∞} φ(x + s(z - x)) s^k ds` in `smithBaseKernel`. -/
def smithRadialInt [NormedSpace ℝ E] (k : ℕ) (φ : E → ℝ) (x z : E) : ℝ :=
  ∫ s in Set.Ioi (1 : ℝ), φ (x + s • (z - x)) * s ^ k

/-- Definitional expansion of `smithRadialInt`. -/
theorem smithRadialInt_def [NormedSpace ℝ E] (k : ℕ) (φ : E → ℝ) (x z : E) :
    smithRadialInt k φ x z = ∫ s in Set.Ioi (1 : ℝ), φ (x + s • (z - x)) * s ^ k := by
  unfold smithRadialInt; rfl

private theorem smithRadialInt_eq_setIntegral_Ioc [NormedSpace ℝ E] {k : ℕ} {φ : E → ℝ} {x z : E}
    {Smax : ℝ} (hvanish : ∀ s > Smax, φ (x + s • (z - x)) = 0) :
    smithRadialInt k φ x z = ∫ s in Set.Ioc 1 Smax, φ (x + s • (z - x)) * s ^ k := by
  rw [smithRadialInt_def, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]; congr 1 with s
  by_cases hs : s ∈ Set.Ioc 1 Smax
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.Ioc_subset_Ioi_self hs)]
  · rw [Set.indicator_of_notMem hs]; by_cases hs1 : 1 < s
    · rw [Set.indicator_of_mem hs1, hvanish s (lt_of_not_ge fun hle ↦ hs ⟨hs1, hle⟩), zero_mul]
    · rw [Set.indicator_of_notMem hs1]

private theorem exists_Smax_neighborhood_off_diag [NormedSpace ℝ E] {φ : E → ℝ}
    (hφc : HasCompactSupport φ) {x₀' z₀' : E} (hne : x₀' ≠ z₀') :
    ∃ (δ Smax : ℝ), 0 < δ ∧ 1 < Smax ∧
      ∀ x ∈ Metric.ball x₀' δ, ∀ z ∈ Metric.ball z₀' δ,
        ∀ s > Smax, x + s • (z - x) ∉ tsupport φ := by
  obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  set r := ‖z₀' - x₀'‖; have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  set δ := r / 3; have hδ : 0 < δ := by positivity
  refine ⟨δ, max 2 ((max R₀ 0 + ‖x₀'‖ + δ) / δ), hδ,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x hx z hz s hs hm ↦ ?_⟩
  have htri : r ≤ ‖z₀' - z‖ + ‖z - x‖ + ‖x - x₀'‖ :=
    (by rw [sub_add_sub_cancel, sub_add_sub_cancel] : r = ‖(z₀' - z) + (z - x) + (x - x₀')‖) ▸
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hz' : ‖z₀' - z‖ < δ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hz
  have hx' : ‖x - x₀'‖ < δ := by simpa [mem_ball, dist_eq_norm] using hx
  have hzx : δ < ‖z - x‖ := by dsimp only [δ] at *; linarith
  have hs0 : 0 < s := zero_lt_one.trans ((by norm_num : (1 : ℝ) < 2).trans_le
    ((le_max_left _ _).trans hs.le))
  have hx_le : ‖x‖ ≤ ‖x₀'‖ + δ := by
    have := (by simpa [sub_add_cancel] using norm_add_le (x - x₀') x₀' : ‖x‖ ≤ ‖x - x₀'‖ + ‖x₀'‖)
    linarith
  have h1 := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hs)
  have h2 : s * δ < ‖s • (z - x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]; exact mul_lt_mul_of_pos_left hzx hs0
  have h3 : ‖s • (z - x)‖ ≤ ‖x + s • (z - x)‖ + ‖x‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x + s • (z - x)) x
  have hR0 := le_max_left R₀ 0
  exact not_le.mpr (by linarith : R₀ < ‖x + s • (z - x)‖) (mem_closedBall_zero_iff.mp (hR₀ hm))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Joint smoothness of `smithRadialInt k φ` off the diagonal `{p : E × E | p.1 ≠ p.2}`. -/
theorem contDiffOn_smithRadialInt (k : ℕ) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ smithRadialInt k φ p.1 p.2) {p : E × E | p.1 ≠ p.2} := by
  intro p₀ hp₀; obtain ⟨δ, Smax, hδ, -, hvanish⟩ := exists_Smax_neighborhood_off_diag hφc hp₀
  let W := Metric.ball p₀.1 δ ×ˢ Metric.ball p₀.2 δ
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_ball
  have hp₀W : p₀ ∈ W := ⟨mem_ball_self hδ, mem_ball_self hδ⟩
  have hparam : ContDiffOn ℝ ∞
      (fun p : E × E ↦ ∫ s in Set.Ioc 1 Smax, φ (p.1 + s • (p.2 - p.1)) * s ^ k) W :=
    ContDiffOn.parametric_integral (μ := (volume : Measure ℝ)) hW_open isCompact_Icc
      (n := (⊤ : ℕ∞)) Set.Ioc_subset_Icc_self ((hφ.comp (contDiff_fst.fst.add
        (contDiff_snd.smul (contDiff_fst.snd.sub contDiff_fst.fst)))).mul
        (contDiff_snd.pow k)).contDiffOn
      ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  exact ((hparam.contDiffAt (hW_open.mem_nhds hp₀W)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hp₀W) fun p hp ↦
      smithRadialInt_eq_setIntegral_Ioc fun s hs ↦
        image_eq_zero_of_notMem_tsupport (hvanish p.1 hp.1 p.2 hp.2 s hs))).contDiffWithinAt

/-- Joint smoothness of `smithBaseKernel η f` off the diagonal `{p : E × E | p.1 ≠ p.2}`. -/
theorem contDiffOn_smithBaseKernel {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ smithBaseKernel η f p.1 p.2) {p : E × E | p.1 ≠ p.2} := by
  have hpoly : ContDiff ℝ ∞ (fun p : E × E ↦ (l.factorial : ℝ)⁻¹ *
      ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), p.1 - p.2⟫_ℝ) :=
    contDiff_const.mul (contDiff_prod fun j _ ↦
      (innerSL ℝ (stdOrthonormalBasis ℝ E (f j))).contDiff.comp (contDiff_fst.sub contDiff_snd))
  exact (hpoly.contDiffOn.mul (contDiffOn_smithRadialInt (Module.finrank ℝ E - 1) hη hηc)).congr
    fun p hp ↦ by rw [smithBaseKernel_ne η f (Ne.symm hp), smithRadialInt_def]

/-- Smoothness of `z ↦ smithBaseKernel η f x z` away from the pole `x`. -/
theorem contDiffOn_smithBaseKernel_snd {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) (x : E) :
    ContDiffOn ℝ ∞ (smithBaseKernel η f x) {x}ᶜ :=
  (contDiffOn_smithBaseKernel hη hηc f).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hz ↦ Ne.symm hz

/-- Directional derivative of `smithRadialInt k φ x` along the `i`-th coordinate away from `x`. -/
theorem lineDeriv_smithRadialInt (k : ℕ) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (x : E) {z : E} (hzx : z ≠ x) (i : Fin (Module.finrank ℝ E)) :
    lineDeriv ℝ (smithRadialInt k φ x) z (stdOrthonormalBasis ℝ E i) =
      smithRadialInt (k + 1) (fun y ↦ lineDeriv ℝ φ y (stdOrthonormalBasis ℝ E i)) x z := by
  obtain ⟨δ, Smax, hδ, -, hvanish⟩ := exists_Smax_neighborhood_off_diag hφc hzx.symm
  let F : E → ℝ → ℝ := fun w s ↦ φ (x + s • (w - x)) * s ^ k
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    change ContDiff ℝ 1 (fun q : E × ℝ ↦ φ (x + q.2 • (q.1 - x)) * q.2 ^ k)
    exact ((hφ.of_le (by simp)).comp (contDiff_const.add
      (contDiff_snd.smul (contDiff_fst.sub contDiff_const)))).mul (contDiff_snd.pow k)
  have hfd := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F)
    (Metric.ball_mem_nhds z hδ) (k := Set.Icc 1 Smax) (s := Set.Ioc 1 Smax) isCompact_Icc
    ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    Set.Ioc_subset_Icc_self hF_cd.contDiffOn).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hδ) fun _ hw ↦
      smithRadialInt_eq_setIntegral_Ioc fun s hs ↦
        image_eq_zero_of_notMem_tsupport (hvanish x (mem_ball_self hδ) _ hw s hs))
  have hint_fderiv : Integrable (fun s ↦ fderiv ℝ (fun w ↦ F w s) z)
      (volume.restrict (Set.Ioc 1 Smax)) :=
    ((((hF_cd.contDiffOn (s := Set.univ ×ˢ Set.Icc 1 Smax)).fderiv_left isOpen_univ
      (n := 0)).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨Set.mem_univ z, hs⟩).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  rw [hfd.differentiableAt.lineDeriv_eq_fderiv, hfd.fderiv,
    ContinuousLinearMap.integral_apply hint_fderiv (stdOrthonormalBasis ℝ E i)]
  have hslice (s : ℝ) : fderiv ℝ (fun w ↦ F w s) z (stdOrthonormalBasis ℝ E i) =
      lineDeriv ℝ φ (x + s • (z - x)) (stdOrthonormalBasis ℝ E i) * s ^ (k + 1) := by
    have hcomp : HasFDerivAt (fun w ↦ F w s) _ z :=
      ((hφ.differentiable (by simp) _).hasFDerivAt.comp z
        ((((hasFDerivAt_id z).sub_const x).const_smul s).const_add x)).mul_const (s ^ k)
    rw [hcomp.fderiv]; simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, pow_succ, Pi.smul_apply, id_eq]
    rw [(hφ.differentiable (by simp) _).lineDeriv_eq_fderiv]; ring
  simp_rw [hslice]
  have hsub_tsupp : tsupport (fun y ↦ lineDeriv ℝ φ y (stdOrthonormalBasis ℝ E i)) ⊆
      tsupport φ := by simpa using tsupport_iterCoordDerivList_subset_aux [i] φ
  exact (smithRadialInt_eq_setIntegral_Ioc
    (φ := fun y ↦ lineDeriv ℝ φ y (stdOrthonormalBasis ℝ E i)) fun s hs ↦
      image_eq_zero_of_notMem_tsupport
        (f := fun y ↦ lineDeriv ℝ φ y (stdOrthonormalBasis ℝ E i)) fun hm ↦
          hvanish x (mem_ball_self hδ) z (mem_ball_self hδ) s hs (hsub_tsupp hm)).symm

/-- Iterated coordinate derivative formula for `smithRadialInt k φ x` away from the pole `x`. -/
theorem iterCoordDerivList_smithRadialInt (k : ℕ) (L : List (Fin (Module.finrank ℝ E)))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E) {z : E}
    (hzx : z ≠ x) :
    iterCoordDerivList L (smithRadialInt k φ x) z =
      smithRadialInt (k + L.length) (iterCoordDerivList L φ) x z := by
  induction L generalizing z with
  | nil => simp
  | cons i is ih =>
    have hφ_is : ContDiff ℝ ∞ (iterCoordDerivList is φ) :=
      contDiffOn_univ.mp (contDiffOn_iterCoordDerivList_infty hφ.contDiffOn isOpen_univ)
    rw [iterCoordDerivList_cons]; dsimp only
    rw [(Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hzx)
        fun _ hw ↦ ih hw).lineDeriv_eq,
      lineDeriv_smithRadialInt (k + is.length) hφ_is (hφc.of_isClosed_subset isClosed_closure
        (tsupport_iterCoordDerivList_subset_aux is φ)) x hzx i,
      List.length_cons, ← add_assoc, iterCoordDerivList_cons]

private theorem iterCoordDerivList_finset_sum {ι : Type*} (s : Finset ι)
    (L : List (Fin (Module.finrank ℝ E))) (F : ι → E → ℝ) (hF : ∀ j ∈ s, ContDiff ℝ ∞ (F j))
    (z : E) :
    iterCoordDerivList L (fun w ↦ ∑ j ∈ s, F j w) z = ∑ j ∈ s, iterCoordDerivList L (F j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun w : E ↦ ∑ j ∈ (∅ : Finset ι), F j w) = (0 : ℝ) • (0 : E → ℝ) from by
      ext; simp, iterCoordDerivList_smul]; simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun w ↦ F a w + ∑ j ∈ s, F j w) = F a + fun w ↦ ∑ j ∈ s, F j w from rfl,
      iterCoordDerivList_add isOpen_univ ((hF a (Finset.mem_insert_self a s)).contDiffOn.of_le
        (by simp)) ((ContDiff.sum fun j hj ↦ hF j
          (Finset.mem_insert_of_mem hj)).contDiffOn.of_le (by simp)) (Set.mem_univ z),
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private theorem lineDeriv_prod_inner_sub {l : ℕ}
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) (S : Finset (Fin (l + 1))) (x z : E)
    (i : Fin (Module.finrank ℝ E)) :
    lineDeriv ℝ (fun w ↦ ∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (f j), x - w⟫_ℝ) z
        (stdOrthonormalBasis ℝ E i) =
      ∑ j ∈ S, (-⟪stdOrthonormalBasis ℝ E (f j), stdOrthonormalBasis ℝ E i⟫_ℝ) *
        ∏ k ∈ S.erase j, ⟪stdOrthonormalBasis ℝ E (f k), x - z⟫_ℝ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let g : Fin (l + 1) → ℝ → ℝ := fun j t ↦ ⟪b (f j), x - (z + t • b i)⟫_ℝ
  have hg (j : Fin (l + 1)) : HasDerivAt (g j) (-⟪b (f j), b i⟫_ℝ) 0 := by
    rw [show g j = fun t : ℝ ↦ ⟪b (f j), x - z⟫_ℝ + t * (-⟪b (f j), b i⟫_ℝ) from funext fun t ↦
      by simp only [g, sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right]; ring]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-⟪b (f j), b i⟫_ℝ)).const_add ⟪b (f j), x - z⟫_ℝ
  have hprod : HasDerivAt (fun t ↦ ∏ j ∈ S, g j t)
      (∑ j ∈ S, (∏ k ∈ S.erase j, g k 0) • (-⟪b (f j), b i⟫_ℝ)) 0 :=
    HasDerivAt.fun_finsetProd fun j _ ↦ hg j
  simpa [lineDeriv, g, smul_eq_mul, mul_comm] using hprod.deriv

private theorem exists_bound_iterCoordDerivList_prod_inner_sub {l : ℕ}
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (L : List (Fin (Module.finrank ℝ E))) (S : Finset (Fin (l + 1))) (hL : L.length ≤ S.card) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z : E,
      |iterCoordDerivList L (fun w ↦ ∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (f j), x - w⟫_ℝ) z| ≤
        C * ‖x - z‖ ^ (S.card - L.length) := by
  let b := stdOrthonormalBasis ℝ E; induction L generalizing S with
  | nil =>
    refine ⟨1, zero_le_one, fun x z ↦ ?_⟩
    simp only [iterCoordDerivList_nil, List.length_nil, Nat.sub_zero, one_mul, Finset.abs_prod]
    have hle : ∀ j ∈ S, |⟪b (f j), x - z⟫_ℝ| ≤ ‖x - z‖ := fun j _ ↦ by
      simpa [b.orthonormal.1 (f j)] using abs_real_inner_le_norm (b (f j)) (x - z)
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
      exact mul_le_mul (hle j (Finset.mem_insert_self j S))
        (ih (by simp) fun k hk ↦ hle k (Finset.mem_insert_of_mem hk))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
  | cons i is ih =>
    have hsub_ex (j : Fin (l + 1)) : ∃ C : ℝ, 0 ≤ C ∧ (j ∈ S → ∀ x z : E,
        |iterCoordDerivList is (fun w ↦ ∏ k ∈ S.erase j, ⟪b (f k), x - w⟫_ℝ) z| ≤
          C * ‖x - z‖ ^ (S.card - (i :: is).length)) := by
      by_cases hj : j ∈ S
      · obtain ⟨C, hC0, hbd⟩ := ih (S.erase j) (by
          rw [Finset.card_erase_of_mem hj]; simp only [List.length_cons] at hL; omega)
        exact ⟨C, hC0, fun _ x z ↦ (by
          rw [Finset.card_erase_of_mem hj]; simp only [List.length_cons]; omega :
          (S.erase j).card - is.length = S.card - (i :: is).length) ▸ hbd x z⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
    choose C_sub hC0 hC_bd using hsub_ex
    refine ⟨∑ j ∈ S, C_sub j, Finset.sum_nonneg fun j _ ↦ hC0 j, fun x z ↦ ?_⟩
    let P : E → ℝ := fun w ↦ ∏ j ∈ S, ⟪b (f j), x - w⟫_ℝ
    have hP_cd : ContDiff ℝ ∞ P := contDiff_prod fun j _ ↦
      (innerSL ℝ (b (f j))).contDiff.comp (contDiff_const.sub contDiff_id)
    have hperm := iterCoordDerivList_perm isOpen_univ (List.perm_append_singleton i is).symm
      (hP_cd.contDiffOn.of_le (by simp)) (Set.mem_univ z)
    have hlin : (fun w ↦ lineDeriv ℝ P w (b i)) =
        fun w ↦ ∑ j ∈ S, (-⟪b (f j), b i⟫_ℝ) * ∏ k ∈ S.erase j, ⟪b (f k), x - w⟫_ℝ :=
      funext fun w ↦ lineDeriv_prod_inner_sub f S x w i
    rw [hperm, iterCoordDerivList_append_singleton, hlin, iterCoordDerivList_finset_sum S is
      (fun j w ↦ (-⟪b (f j), b i⟫_ℝ) * ∏ k ∈ S.erase j, ⟪b (f k), x - w⟫_ℝ)
      (fun j _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦
        (innerSL ℝ (b (f k))).contDiff.comp (contDiff_const.sub contDiff_id)))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [show (fun w ↦ (-⟪b (f j), b i⟫_ℝ) * ∏ k ∈ S.erase j, ⟪b (f k), x - w⟫_ℝ) =
        (-⟪b (f j), b i⟫_ℝ) • fun w ↦ ∏ k ∈ S.erase j, ⟪b (f k), x - w⟫_ℝ from rfl,
      iterCoordDerivList_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg]
    exact (mul_le_mul (by simpa [b.orthonormal.1 (f j), b.orthonormal.1 i] using
        abs_real_inner_le_norm (b (f j)) (b i)) (hC_bd j hj x z) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)

end SmithBaseKernelBounds

section SmithRadialBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform singular decay bound for `smithRadialInt n ψ x z` for `x ∈ S₀` and `ψ ∈ C_c^∞(E)`. -/
theorem exists_bound_smithRadialInt (S₀ : Set E) (hS₀ : Bornology.IsBounded S₀) (n : ℕ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S₀, ∀ z : E, z ≠ x →
      |smithRadialInt n ψ x z| ≤ C * ‖x - z‖ ^ (-(n + 1 : ℝ)) := by
  obtain ⟨R, hR⟩ := hS₀.subset_closedBall 0
  obtain ⟨R₀, hR₀⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψc.norm
  set R' := max R 0 + max R₀ 0; set M' := max M 0; have hM' : 0 ≤ M' := le_max_right M 0
  set C := M' * R' ^ (n + 1) / (n + 1 : ℝ); refine ⟨C, by positivity, fun x hx z hzx ↦ ?_⟩
  have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm); set S₁ := R' / ‖x - z‖
  have hvanish : ∀ s > max 1 S₁, ψ (x + s • (z - x)) = 0 := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hs)
    have hR_lt : R' < s * ‖z - x‖ := by
      rw [norm_sub_rev]; exact (div_lt_iff₀ hxz_pos).mp (lt_of_le_of_lt (le_max_right _ _) hs)
    have hx_le : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
    have htri : ‖s • (z - x)‖ ≤ ‖x + s • (z - x)‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + s • (z - x)) x
    rw [norm_smul, Real.norm_of_nonneg hs0.le] at htri; have hR₀_le := le_max_left R₀ 0
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      not_le.mpr (by linarith : R₀ < ‖x + s • (z - x)‖) (mem_closedBall_zero_iff.mp (hR₀ hm))
  rcases le_or_gt S₁ 1 with hle | hlt
  · rw [smithRadialInt_def, setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [hvanish s (by rwa [max_eq_left hle]), zero_mul], abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hxz_pos.le _)
  · rw [smithRadialInt_eq_setIntegral_Ioc fun s hs ↦ hvanish s (by rwa [max_eq_right hlt.le])]
    have hnorm_le : |∫ s in Set.Ioc 1 S₁, ψ (x + s • (z - x)) * s ^ n| ≤
        ∫ s in Set.Ioc 1 S₁, M' * s ^ n :=
      (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        ((((hψ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
          (continuous_id.pow n)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self).norm
        ((continuous_const.mul (continuous_id.pow n)).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ by
          have hs0 : 0 ≤ s := zero_le_one.trans hs.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 n)]
          exact mul_le_mul_of_nonneg_right
            ((hM ⟨x + s • (z - x), rfl⟩ : |ψ _| ≤ M).trans (le_max_left M 0)) (pow_nonneg hs0 n))
    have hint_pow : ∫ s in Set.Ioc 1 S₁, M' * s ^ n =
        M' * ((S₁ ^ (n + 1) - 1 ^ (n + 1)) / (n + 1 : ℝ)) := by
      rw [← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul,
        integral_pow]
    refine hnorm_le.trans (hint_pow ▸ ((show M' * ((S₁ ^ (n + 1) - 1 ^ (n + 1)) / (n + 1 : ℝ)) ≤
        M' * (S₁ ^ (n + 1) / (n + 1 : ℝ)) by
          gcongr; linarith [(one_pow (n + 1) : (1 : ℝ) ^ (n + 1) = 1)]).trans_eq ?_))
    simp only [C, S₁, div_pow]; rw [Real.rpow_neg hxz_pos.le, ← Real.rpow_natCast ‖x - z‖ (n + 1)]
    push_cast; ring

end SmithRadialBound

section SmithBaseKernelBounds2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def filterSubList {d : ℕ} (L : List (Fin d)) (p : Fin L.length → Bool) : List (Fin d) :=
  ((List.finRange L.length).filter p).map fun k ↦ L[k]

private theorem filterSubList_length_le {d : ℕ} (L : List (Fin d)) (p : Fin L.length → Bool) :
    (filterSubList L p).length ≤ L.length := by
  simp only [filterSubList, List.length_map]
  exact (List.length_filter_le _ _).trans List.length_finRange.le

private theorem filterSubList_add_compl {d : ℕ} (L : List (Fin d)) (p : Fin L.length → Bool) :
    (filterSubList L p).length + (filterSubList L fun k ↦ !p k).length = L.length := by
  simp only [filterSubList, List.length_map]
  simpa [List.length_finRange] using
    (List.length_eq_length_filter_add (l := List.finRange L.length) p).symm

private theorem abs_iterCoordDerivList_mul_le {x z : E} (hzx : z ≠ x)
    {L : List (Fin (Module.finrank ℝ E))} {F₁ F₂ : E → ℝ}
    (hF₁ : ContDiffOn ℝ L.length F₁ {x}ᶜ) (hF₂ : ContDiffOn ℝ L.length F₂ {x}ᶜ)
    {C₁ C₂ a₁ a₂ : (Fin L.length → Bool) → ℝ} {e : ℝ}
    (hC₁ : ∀ p, 0 ≤ C₁ p) (he : ∀ p, a₁ p + a₂ p = e)
    (h₁ : ∀ p, |iterCoordDerivList (filterSubList L p) F₁ z| ≤ C₁ p * ‖x - z‖ ^ a₁ p)
    (h₂ : ∀ p, |iterCoordDerivList (filterSubList L fun k ↦ !p k) F₂ z| ≤ C₂ p * ‖x - z‖ ^ a₂ p) :
    |iterCoordDerivList L (fun w ↦ F₁ w * F₂ w) z| ≤
      (∑ p : Fin L.length → Bool, C₁ p * C₂ p) * ‖x - z‖ ^ e := by
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
  rw [show (fun w ↦ F₁ w * F₂ w) = fun w ↦ F₁ w • F₂ w from rfl,
    iterCoordDerivList_smul_fun isOpen_compl_singleton hF₁ hF₂ hzx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_; rw [smul_eq_mul, abs_mul]
  exact (mul_le_mul (h₁ p) (h₂ p) (abs_nonneg _)
    (mul_nonneg (hC₁ p) (Real.rpow_nonneg hxz.le _))).trans_eq (by
      rw [← he p, Real.rpow_add hxz]; ring)

/-- Singular derivative bound for `smithBaseKernel η f x z` of order `L.length ≤ l + 1`
uniformly for `x` in any bounded set `S₀` and `z ≠ x`. -/
theorem iterCoordDerivList_smithBaseKernel_bound (S₀ : Set E) (hS₀ : Bornology.IsBounded S₀)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (L : List (Fin (Module.finrank ℝ E))) (hL : L.length ≤ l + 1)
    (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S₀, ∀ z : E, z ≠ x →
      |iterCoordDerivList L (smithBaseKernel η f x) z| ≤
        C * ‖x - z‖ ^ ((l + 1 - L.length : ℝ) - (Module.finrank ℝ E : ℝ)) := by
  let d := Module.finrank ℝ E; let b := stdOrthonormalBasis ℝ E
  have hpoly_ex (p : Fin L.length → Bool) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x z : E,
      |iterCoordDerivList (filterSubList L p)
        (fun w ↦ (l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪b (f j), x - w⟫_ℝ) z| ≤
        C₁ * ‖x - z‖ ^ (l + 1 - (filterSubList L p).length) := by
    obtain ⟨C₁, hC₁, hbd⟩ := exists_bound_iterCoordDerivList_prod_inner_sub f
      (filterSubList L p) Finset.univ (by simpa using (filterSubList_length_le L p).trans hL)
    refine ⟨(l.factorial : ℝ)⁻¹ * C₁, mul_nonneg (by positivity) hC₁, fun x z ↦ ?_⟩
    rw [show (fun w ↦ (l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪b (f j), x - w⟫_ℝ) =
        (l.factorial : ℝ)⁻¹ • fun w ↦ ∏ j : Fin (l + 1), ⟪b (f j), x - w⟫_ℝ from rfl,
      iterCoordDerivList_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hbd x z) (by positivity)
  have hrad_ex (p : Fin L.length → Bool) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ S₀, ∀ z : E, z ≠ x →
      |iterCoordDerivList (filterSubList L fun k ↦ !p k) (smithRadialInt (d - 1) η x) z| ≤
        C₂ * ‖x - z‖ ^ (-((d + (filterSubList L fun k ↦ !p k).length : ℕ) : ℝ)) := by
    let L₂ := filterSubList L fun k ↦ !p k
    obtain ⟨C₂, hC₂, hbd⟩ := exists_bound_smithRadialInt S₀ hS₀ (d - 1 + L₂.length)
      (contDiffOn_univ.mp (contDiffOn_iterCoordDerivList_infty hη.contDiffOn isOpen_univ))
      (hηc.of_isClosed_subset isClosed_closure (tsupport_iterCoordDerivList_subset_aux L₂ η))
    refine ⟨C₂, hC₂, fun x hx z hzx ↦ ?_⟩
    rw [iterCoordDerivList_smithRadialInt (d - 1) L₂ hη hηc x hzx]
    simpa only [show -((d - 1 + L₂.length : ℕ) + 1 : ℝ) = -((d + L₂.length : ℕ) : ℝ) by
      congr 1; exact_mod_cast (by omega : d - 1 + L₂.length + 1 = d + L₂.length)] using
      hbd x hx z hzx
  choose C₁ hC₁ hbd₁ using hpoly_ex; choose C₂ hC₂ hbd₂ using hrad_ex
  refine ⟨∑ p : Fin L.length → Bool, C₁ p * C₂ p,
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hC₁ p) (hC₂ p), fun x hx z hzx ↦ ?_⟩
  let P : E → ℝ := fun w ↦ (l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪b (f j), x - w⟫_ℝ
  let R : E → ℝ := smithRadialInt (d - 1) η x
  have hcongr_open : ∀ w ∈ ({x}ᶜ : Set E), smithBaseKernel η f x w = P w * R w := fun w hw ↦ by
    dsimp only [P, R]; rw [smithBaseKernel_ne η f hw, smithRadialInt_def]
  have hP_cd : ContDiffOn ℝ L.length P {x}ᶜ := (contDiff_const.mul (contDiff_prod fun j _ ↦
    (innerSL ℝ (b (f j))).contDiff.comp (contDiff_const.sub contDiff_id))).contDiffOn
  have hR_cd : ContDiffOn ℝ L.length R {x}ᶜ := ((contDiffOn_smithRadialInt (d - 1) hη hηc).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hw ↦ Ne.symm hw).of_le (by simp)
  rw [iterCoordDerivList_congr_open isOpen_compl_singleton hcongr_open hzx]
  exact abs_iterCoordDerivList_mul_le hzx hP_cd hR_cd hC₁
    (a₁ := fun p ↦ ((l + 1 - (filterSubList L p).length : ℕ) : ℝ))
    (a₂ := fun p ↦ -((d + (filterSubList L fun k ↦ !p k).length : ℕ) : ℝ))
    (e := (l + 1 - L.length : ℝ) - (d : ℝ))
    (fun p ↦ by
      rw [Nat.cast_sub ((filterSubList_length_le L p).trans hL)]; push_cast
      have : ((filterSubList L p).length : ℝ) + ((filterSubList L fun k ↦ !p k).length : ℝ) =
        (L.length : ℝ) := by exact_mod_cast filterSubList_add_compl L p
      linarith)
    (fun p ↦ by simpa only [Real.rpow_natCast] using hbd₁ p x z) (fun p ↦ hbd₂ p x hx z hzx)

end SmithBaseKernelBounds2

section RieszIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local integrability of `‖x - z‖ ^ (1 - finrank ℝ E)` on bounded `B` against Haar `μ`. -/
theorem integrableOn_norm_sub_rpow_one_sub_finrank [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ E) (x : E) {B : Set E}
    (hB : Bornology.IsBounded B) :
    IntegrableOn (fun z ↦ ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ))) B μ := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall x
  refine IntegrableOn.mono_set ⟨(by fun_prop : Measurable fun z : E ↦
    ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ))).aestronglyMeasurable.restrict, ?_⟩ hR
  rw [hasFiniteIntegral_iff_eNorm]; have _ : Nontrivial E := Module.finrank_pos_iff.mp hd
  have hcongr : (fun z : E ↦ ‖‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ))‖ₑ)
      =ᵐ[μ.restrict (Metric.closedBall x R)]
      fun z : E ↦ ‖x - z‖ₑ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton] :
      ∀ᵐ z ∂μ, z ≠ x)] with z hz
    have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hpos.le _), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos hpos]
  rw [lintegral_congr_ae hcongr]
  exact (TauCeti.setLIntegral_enorm_sub_rpow_le_finrank measurableSet_closedBall x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne))

end RieszIntegrability

/-! ### Section 3: Full Smith Kernel, Singular Integration by Parts, and Representation -/

private def iterSndDerivList {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : List (Fin (Module.finrank ℝ E)) → (E × E → ℝ) → (E × E → ℝ)
  | [], F => F
  | i :: is, F => fun p ↦ lineDeriv ℝ (iterSndDerivList is F) p ((0 : E), stdOrthonormalBasis ℝ E i)

private theorem contDiffOn_iterSndDerivList {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Set (E × E)} (hU : IsOpen U)
    (L : List (Fin (Module.finrank ℝ E))) {F : E × E → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (iterSndDerivList L F) U := by
  induction L with
  | nil => exact hF
  | cons i is ih =>
    exact ((ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).congr fun _ hp ↦
      ((ih.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)).lineDeriv_eq_fderiv

private theorem iterCoordDerivList_snd_eq_iterSndDerivList {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Set (E × E)} (hU : IsOpen U)
    (L : List (Fin (Module.finrank ℝ E))) {F : E × E → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {p : E × E} (hp : p ∈ U) :
    iterCoordDerivList L (fun w ↦ F (p.1, w)) p.2 = iterSndDerivList L F p := by
  induction L generalizing p with
  | nil => rw [iterCoordDerivList_nil]; rfl
  | cons i is ih =>
    have hev : (fun w ↦ iterCoordDerivList is (fun v ↦ F (p.1, v)) w) =ᶠ[𝓝 p.2]
        fun w ↦ iterSndDerivList is F (p.1, w) :=
      Filter.eventuallyEq_of_mem ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp)
        fun _ hw ↦ ih hw
    have hdiff : DifferentiableAt ℝ (iterSndDerivList is F) p :=
      ((contDiffOn_iterSndDerivList hU is hF).differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hp)
    have hcomp : HasFDerivAt (fun w ↦ iterSndDerivList is F (p.1, w))
        ((fderiv ℝ (iterSndDerivList is F) p).comp (ContinuousLinearMap.inr ℝ E E)) p.2 :=
      hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    rw [iterCoordDerivList_cons]; dsimp only
    rw [hev.lineDeriv_eq, hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← hdiff.lineDeriv_eq_fderiv]; rfl

private theorem rpow_sub_finrank_le_on_closedBall {d k l : ℕ} (hk : k ≤ l) {r R : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) :
    r ^ ((l + 1 - k : ℝ) - (d : ℝ)) ≤ (max R 0) ^ (l - k) * r ^ (1 - (d : ℝ)) := by
  rw [show ((l + 1 - k : ℝ) - (d : ℝ)) = ((l - k : ℕ) : ℝ) + (1 - (d : ℝ)) from by
    rw [Nat.cast_sub hk]; ring, Real.rpow_add hr0, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr0.le (hrR.trans (le_max_left R 0)) _) (Real.rpow_nonneg hr0.le _)

private abbrev starJoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E → ℝ) (x : E) : Set E :=
  (fun p : E × ℝ ↦ (1 - p.2) • p.1 + p.2 • x) '' (tsupport η ×ˢ Set.Icc (0 : ℝ) 1)

private theorem isCompact_starJoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} (hηc : HasCompactSupport η) (x : E) : IsCompact (starJoin η x) :=
  (hηc.isCompact.prod isCompact_Icc).image (by fun_prop)

private theorem starJoin_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {η : E → ℝ} {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U) :
    starJoin η x ⊆ U := by
  rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩; exact hstar y hy t ht

private theorem ae_ne_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [Nontrivial E] (x : E) : ∀ᵐ z ∂μ, z ≠ x := by
  rw [ae_iff]; simp [measure_singleton]

private theorem aesm_smul_of_eq_zero_outside {E W : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {U : Set E} (hU : IsOpen U)
    {φ : E → ℝ} (hφm : AEStronglyMeasurable φ μ) (hφU : ∀ z ∉ U, φ z = 0)
    {F : E → W} (hF : ContinuousOn F U) :
    AEStronglyMeasurable (fun z ↦ φ z • F z) μ := by
  refine (hφm.smul ((aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
    (hF.aestronglyMeasurable hU.measurableSet))).congr (.of_forall fun z ↦ ?_)
  by_cases hzU : z ∈ U <;> simp [hzU, fun h ↦ hφU z h]

private theorem iterCoordDerivList_smithBaseKernel_eq_zero_of_notMem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {η : E → ℝ}
    (hηc : HasCompactSupport η) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (L : List (Fin (Module.finrank ℝ E))) {x z : E} (hz : z ∉ starJoin η x) :
    iterCoordDerivList L (smithBaseKernel η f x) z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_smithBaseKernel_subset hηc f x
    (tsupport_iterCoordDerivList_subset_aux L _ hm))

section SmithKernelDef

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Full $\mathbb{C}$-elliptic Smith kernel `K_η(x, z) : W →L[ℝ] V` via singular IBP. -/
def smithKernel (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x z : E) : W →L[ℝ] V :=
  ({x}ᶜ : Set E).indicator (fun w ↦ (-1 : ℝ) ^ l •
    ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E), ∑ g : Fin l → Fin (Module.finrank ℝ E),
      iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) w • coeff f g) z

/-- Definitional expansion of `smithKernel`. -/
theorem smithKernel_def (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x z : E) :
    smithKernel η coeff x z = ({x}ᶜ : Set E).indicator (fun w ↦ (-1 : ℝ) ^ l •
      ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E), ∑ g : Fin l → Fin (Module.finrank ℝ E),
        iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) w • coeff f g) z := by
  unfold smithKernel; rfl

/-- `smithKernel` vanishes on the diagonal `z = x`. -/
@[simp]
theorem smithKernel_self (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x : E) :
    smithKernel η coeff x x = 0 := by rw [smithKernel_def, Set.indicator_of_notMem (by simp)]

/-- Formula for `smithKernel` off the diagonal `z ≠ x`. -/
theorem smithKernel_ne (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) {x z : E} (hzx : z ≠ x) :
    smithKernel η coeff x z = (-1 : ℝ) ^ l • ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
      ∑ g : Fin l → Fin (Module.finrank ℝ E),
        iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) z • coeff f g := by
  rw [smithKernel_def, Set.indicator_of_mem hzx]

/-- Joint smoothness of `(x, z) ↦ smithKernel η coeff x z` off the diagonal. -/
theorem contDiffOn_smithKernel {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ smithKernel η coeff p.1 p.2) {p : E × E | p.1 ≠ p.2} := by
  have hU : IsOpen {p : E × E | p.1 ≠ p.2} := isClosed_diagonal.isOpen_compl
  exact ((contDiffOn_const (c := (-1 : ℝ) ^ l)).smul (ContDiffOn.sum (s := Finset.univ)
    fun f _ ↦ ContDiffOn.sum (s := Finset.univ) fun g _ ↦
      ((contDiffOn_iterSndDerivList hU (List.ofFn g).reverse
        (contDiffOn_smithBaseKernel hη hηc f)).congr fun _ hp ↦
          iterCoordDerivList_snd_eq_iterSndDerivList hU _
            (contDiffOn_smithBaseKernel hη hηc f) hp).smul
        (contDiffOn_const (c := coeff f g)))).congr fun p hp ↦ smithKernel_ne η coeff (Ne.symm hp)

/-- Joint strong measurability of `Function.uncurry (smithKernel η coeff)`. -/
theorem stronglyMeasurable_smithKernel [MeasurableSpace E] [BorelSpace E]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    StronglyMeasurable (Function.uncurry (smithKernel η coeff)) := by
  classical
  let s : Set (E × E) := {p : E × E | p.1 ≠ p.2}
  have hs : IsOpen s := isClosed_diagonal.isOpen_compl
  rw [show Function.uncurry (smithKernel η coeff) = fun p : E × E ↦
      ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E), ∑ g : Fin l → Fin (Module.finrank ℝ E),
        s.piecewise (fun q ↦ (-1 : ℝ) ^ l * iterCoordDerivList (List.ofFn g).reverse
          (smithBaseKernel η f q.1) q.2) 0 p • coeff f g from by
    ext ⟨x, z⟩
    by_cases hzx : z = x <;> simp [s, hzx, Ne.symm, smithKernel_ne, Finset.smul_sum, smul_smul]]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun f _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun g _ ↦ ?_
  have hcont_fg : ContinuousOn (fun q : E × E ↦ (-1 : ℝ) ^ l *
      iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f q.1) q.2) s :=
    continuousOn_const.mul ((contDiffOn_iterSndDerivList hs (List.ofFn g).reverse
      (contDiffOn_smithBaseKernel hη hηc f)).continuousOn.congr fun _ hp ↦
        iterCoordDerivList_snd_eq_iterSndDerivList hs _ (contDiffOn_smithBaseKernel hη hηc f) hp)
  exact (hcont_fg.measurable_piecewise continuousOn_const
    hs.measurableSet).stronglyMeasurable.smul_const (coeff f g)

/-- Joint Borel measurability of `Function.uncurry (smithKernel η coeff)`. -/
theorem measurable_smithKernel [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (W →L[ℝ] V)] [BorelSpace (W →L[ℝ] V)]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    Measurable (Function.uncurry (smithKernel η coeff)) :=
  (stronglyMeasurable_smithKernel hη hηc coeff).measurable

/-- Topological support of `smithKernel η coeff x` lies in the join of `tsupport η` and `{x}`. -/
theorem smithKernel_tsupport_subset {η : E → ℝ} (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x : E) :
    tsupport (smithKernel η coeff x) ⊆
      (fun p : E × ℝ ↦ (1 - p.2) • p.1 + p.2 • x) '' (tsupport η ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine closure_minimal (fun z hz ↦ ?_) (isCompact_starJoin hηc x).isClosed; by_contra hzK
  by_cases hzx : z = x
  · exact hz (by subst hzx; exact smithKernel_self η coeff z)
  · exact hz (by simp [smithKernel_ne η coeff hzx,
      iterCoordDerivList_smithBaseKernel_eq_zero_of_notMem hηc _ _ hzK])

/-- `smithKernel η coeff x` has compact support whenever `η` has compact support. -/
theorem hasCompactSupport_smithKernel {η : E → ℝ} (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x : E) :
    HasCompactSupport (smithKernel η coeff x) :=
  (isCompact_starJoin hηc x).of_isClosed_subset isClosed_closure
    (smithKernel_tsupport_subset hηc coeff x)

/-- Uniform Riesz-potential operator-norm bound for `smithKernel η coeff x z` on bounded `S₀`. -/
theorem smithKernel_norm_bound (S₀ : Set E) (hS₀ : Bornology.IsBounded S₀)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S₀, ∀ z : E,
      ‖smithKernel η coeff x z‖ ≤ C * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨0, le_rfl, fun x _ z ↦ by simp [Subsingleton.elim z x]⟩
  have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have hbd_ex (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
      (g : Fin l → Fin (Module.finrank ℝ E)) : ∃ Cfg : ℝ, 0 ≤ Cfg ∧ ∀ x ∈ S₀, ∀ z : E, z ≠ x →
        |iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) z| ≤
          Cfg * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) :=
    let ⟨Cfg, hC0, hbd⟩ := iterCoordDerivList_smithBaseKernel_bound S₀ hS₀ hη hηc f
      (List.ofFn g).reverse (by simp) hd_pos
    ⟨Cfg, hC0, fun x hx z hzx ↦ by
      simpa only [show ((l + 1 - ((List.ofFn g).reverse.length : ℝ)) -
        (Module.finrank ℝ E : ℝ)) = 1 - (Module.finrank ℝ E : ℝ) from by
          simp only [List.length_reverse, List.length_ofFn]; ring] using hbd x hx z hzx⟩
  choose Cfg hCfg0 hCfg_bd using hbd_ex
  let Ctot : ℝ := ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
    ∑ g : Fin l → Fin (Module.finrank ℝ E), Cfg f g * ‖coeff f g‖
  have hCtot : 0 ≤ Ctot := Finset.sum_nonneg fun f _ ↦
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (hCfg0 f g) (norm_nonneg _)
  refine ⟨Ctot, hCtot, fun x hx z ↦ ?_⟩
  by_cases hzx : z = x
  · subst hzx; rw [smithKernel_self, norm_zero]
    exact mul_nonneg hCtot (Real.rpow_nonneg (norm_nonneg _) _)
  rw [smithKernel_ne η coeff hzx, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ ↦ (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hCfg_bd f g x hx z hzx) (norm_nonneg _)).trans_eq (by ring)

end SmithKernelDef

section SmithKernelSingularIBP

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem integrable_iterCoordDerivList_smithBaseKernel_smul
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {x : E} (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    {L : List (Fin (Module.finrank ℝ E))} (hL : L.length ≤ l) {F : E → W} (hF : ContinuousOn F U) :
    Integrable (fun z ↦ iterCoordDerivList L (smithBaseKernel η f x) z • F z) μ := by
  classical
  by_cases hd : Module.finrank ℝ E = 0
  · exact ((hd ▸ Fin.isEmpty).false (f 0)).elim
  have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hd_pos
  let K : Set E := starJoin η x; have hK_compact : IsCompact K := isCompact_starJoin hηc x
  have hK_sub : K ⊆ U := starJoin_subset hstar
  obtain ⟨MF, hMF⟩ := hK_compact.exists_bound_of_continuousOn (hF.mono hK_sub)
  obtain ⟨C, hC0, hbd⟩ := iterCoordDerivList_smithBaseKernel_bound {x} Bornology.isBounded_singleton
    hη hηc f L (hL.trans (Nat.le_succ l)) hd_pos
  obtain ⟨RK, hRK⟩ := hK_compact.isBounded.subset_closedBall x
  let Ctot : ℝ := C * (max RK 0) ^ (l - L.length) * max MF 0
  have hmeas_scalar : Measurable (({x}ᶜ : Set E).piecewise
      (iterCoordDerivList L (smithBaseKernel η f x)) 0) :=
    ((contDiffOn_iterCoordDerivList_infty (contDiffOn_smithBaseKernel_snd hη hηc f x)
      isOpen_compl_singleton)).continuousOn.measurable_piecewise continuousOn_const
      isOpen_compl_singleton.measurableSet
  have h0_out {z : E} (hzK : z ∉ K) :=
    iterCoordDerivList_smithBaseKernel_eq_zero_of_notMem hηc f L hzK
  refine Integrable.mono' (IntegrableOn.integrable_indicator
      ((integrableOn_norm_sub_rpow_one_sub_finrank hd_pos x hK_compact.isBounded).const_mul Ctot)
      hK_compact.measurableSet)
    ((aesm_smul_of_eq_zero_outside hU hmeas_scalar.aestronglyMeasurable (fun z hzU ↦ by
      by_cases hzx : z = x
      · simp [Set.piecewise, hzx]
      · simp [Set.piecewise, hzx, h0_out fun hzK ↦ hzU (hK_sub hzK)]) hF).congr
      ((ae_ne_self μ x).mono fun z hz ↦ by simp [Set.piecewise, hz]))
    ((ae_ne_self μ x).mono fun z hzx ↦ ?_)
  by_cases hzK : z ∈ K
  · rw [Set.indicator_of_mem hzK, norm_smul, Real.norm_eq_abs]
    have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
    exact (mul_le_mul ((hbd x rfl z hzx).trans (mul_le_mul_of_nonneg_left
      (rpow_sub_finrank_le_on_closedBall hL hxz_pos (by
        rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hRK hzK)) hC0))
      ((hMF z hzK).trans (le_max_left MF 0)) (norm_nonneg _) (mul_nonneg hC0 (mul_nonneg
        (pow_nonneg (le_max_right RK 0) _) (Real.rpow_nonneg hxz_pos.le _)))).trans_eq
      (by simp only [Ctot]; ring)
  · simp [h0_out hzK, Set.indicator_of_notMem hzK]

/-- **Singular integration by parts** for `smithBaseKernel η f x`: for `L.length ≤ l` and `F` of
class `C^{L.length}` on `U`, differentiating `smithBaseKernel` past the singularity at `x` incurs
no boundary term at `x` (by dominated convergence via `radialCutoff`). -/
theorem integral_smithBaseKernel_smul_iterCoordDerivList_eq
    [CompleteSpace W] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {x : E} (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    {L : List (Fin (Module.finrank ℝ E))} (hL : L.length ≤ l)
    {F : E → W} (hF : ContDiffOn ℝ L.length F U) :
    ∫ z, smithBaseKernel η f x z • iterCoordDerivList L F z ∂μ =
      (-1 : ℝ) ^ L.length •
        ∫ z, iterCoordDerivList L.reverse (smithBaseKernel η f x) z • F z ∂μ := by
  by_cases hd : Module.finrank ℝ E = 0
  · exact ((hd ▸ Fin.isEmpty).false (f 0)).elim
  have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hd_pos; let d := Module.finrank ℝ E
  let K : Set E := starJoin η x; have hK_compact : IsCompact K := isCompact_starJoin hηc x
  have hK_sub : K ⊆ U := starJoin_subset hstar
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹; have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hev_lt {z : E} (hzx : z ≠ x) : ∀ᶠ n in atTop, Real.sqrt 2 * ε n < ‖z - x‖ :=
    (by simpa using (tendsto_const_nhds (x := Real.sqrt 2)).mul hε_lim :
      Tendsto (fun n ↦ Real.sqrt 2 * ε n) atTop (𝓝 0)).eventually
      (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hzx)))
  let ψ : ℕ → E → ℝ := fun n z ↦ radialCutoff (ε n) x z * smithBaseKernel η f x z
  have hψ_cd (n : ℕ) : ContDiff ℝ ∞ (ψ n) := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hzx : z = x
    · subst hzx; exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z (hε_pos n)) fun w hw ↦ by
          simp [ψ, radialCutoff_zero_of_le (hε_pos n)
            (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hw))])
    · exact (((radialCutoff_contDiff (ε n)).comp
        (contDiff_const.prodMk contDiff_id)).contDiffOn.mul
        (contDiffOn_smithBaseKernel_snd hη hηc f x)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hzx)
  have hψ_sub_K (n : ℕ) : tsupport (ψ n) ⊆ K := closure_minimal (fun z hz ↦
    tsupport_smithBaseKernel_subset hηc f x (subset_tsupport _ (right_ne_zero_of_mul hz)))
    hK_compact.isClosed
  have hibp (n : ℕ) : ∫ z, ψ n z • iterCoordDerivList L F z ∂μ =
      (-1 : ℝ) ^ L.length • ∫ z, iterCoordDerivList L.reverse (ψ n) z • F z ∂μ :=
    integral_smul_iterCoordDerivList_eq hU (hψ_cd n)
      (hK_compact.of_isClosed_subset isClosed_closure (hψ_sub_K n)) ((hψ_sub_K n).trans hK_sub) hF
  have hLF_cont := (contDiffOn_iterCoordDerivList (m := 0) (by simpa using hF) hU).continuousOn
  have hLHS_lim : Tendsto (fun n ↦ ∫ z, ψ n z • iterCoordDerivList L F z ∂μ) atTop
      (𝓝 (∫ z, smithBaseKernel η f x z • iterCoordDerivList L F z ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (bound := fun z ↦ ‖smithBaseKernel η f x z • iterCoordDerivList L F z‖)
      (fun n ↦ aesm_smul_of_eq_zero_outside hU (hψ_cd n).continuous.aestronglyMeasurable
        (fun z hzU ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hzU (hK_sub (hψ_sub_K n hm)))
        hLF_cont)
      (integrable_smithBaseKernel_smul hU hη hηc hstar hLF_cont f).norm
      (fun n ↦ .of_forall fun z ↦ by
        dsimp only [ψ]; rw [mul_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (radialCutoff_nonneg _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _ _))
      ((ae_ne_self μ x).mono fun z hzx ↦ tendsto_const_nhds.congr' ((hev_lt hzx).mono
        fun n hn ↦ by dsimp only [ψ]; rw [radialCutoff_one_of_le (hε_pos n) hn.le, one_mul]))
  have hrad_ex (p : Fin L.reverse.length → Bool) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, ∀ z : E, z ≠ x →
      |iterCoordDerivList (filterSubList L.reverse p) (radialCutoff (ε n) x) z| ≤
        C₁ * ‖x - z‖ ^ (-((filterSubList L.reverse p).length : ℝ)) := by
    by_cases hp : filterSubList L.reverse p = []
    · exact ⟨1, zero_le_one, fun n z _ ↦ by
        rw [hp, iterCoordDerivList_nil]; simp only [List.length_nil, CharP.cast_eq_zero, neg_zero,
          Real.rpow_zero, mul_one]
        exact abs_le.mpr ⟨by linarith [radialCutoff_nonneg (ε n) x z], radialCutoff_le_one _ _ _⟩⟩
    · obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_iterCoordDerivList_radialCutoff_le (E := E) hp
      exact ⟨C₁, hC₁, fun n z hzx ↦ hbd (hε_pos n) x z hzx⟩
  choose C₁ hC₁ hrad_bd using hrad_ex
  have hker_ex (p : Fin L.reverse.length → Bool) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ z : E, z ≠ x →
      |iterCoordDerivList (filterSubList L.reverse fun k ↦ !p k) (smithBaseKernel η f x) z| ≤
        C₂ * ‖x - z‖ ^ ((l + 1 - (filterSubList L.reverse fun k ↦ !p k).length : ℝ) - (d : ℝ)) :=
    let ⟨C₂, hC₂, hbd⟩ := iterCoordDerivList_smithBaseKernel_bound {x}
      Bornology.isBounded_singleton hη hηc f (filterSubList L.reverse fun k ↦ !p k)
      (((filterSubList_length_le _ _).trans_eq List.length_reverse).trans
        (hL.trans (Nat.le_succ l))) hd_pos
    ⟨C₂, hC₂, fun z hzx ↦ hbd x rfl z hzx⟩
  choose C₂ hC₂ hker_bd using hker_ex
  obtain ⟨MF, hMF⟩ := hK_compact.exists_bound_of_continuousOn ((hF.continuousOn).mono hK_sub)
  obtain ⟨RK, hRK⟩ := hK_compact.isBounded.subset_closedBall x
  let C₀ : ℝ := ∑ p : Fin L.reverse.length → Bool, C₁ p * C₂ p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hC₁ p) (hC₂ p)
  let Csum : ℝ := C₀ * (max RK 0) ^ (l - L.length) * max MF 0
  have hRHS_int_lim : Tendsto (fun n ↦ ∫ z, iterCoordDerivList L.reverse (ψ n) z • F z ∂μ) atTop
      (𝓝 (∫ z, iterCoordDerivList L.reverse (smithBaseKernel η f x) z • F z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := K.indicator fun z ↦ Csum * ‖x - z‖ ^ (1 - (d : ℝ)))
      (fun n ↦ aesm_smul_of_eq_zero_outside hU ((contDiffOn_univ.mp
        (contDiffOn_iterCoordDerivList_infty (hψ_cd n).contDiffOn
          isOpen_univ)).continuous.aestronglyMeasurable)
        (fun z hzU ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
          hzU (hK_sub (hψ_sub_K n (tsupport_iterCoordDerivList_subset_aux _ _ hm))))
        hF.continuousOn)
      (IntegrableOn.integrable_indicator ((integrableOn_norm_sub_rpow_one_sub_finrank hd_pos x
        hK_compact.isBounded).const_mul Csum) hK_compact.measurableSet)
      (fun n ↦ (ae_ne_self μ x).mono fun z hzx ↦ ?_) ((ae_ne_self μ x).mono fun z hzx ↦ ?_)
    · by_cases hzK : z ∈ K
      · rw [Set.indicator_of_mem hzK, norm_smul, Real.norm_eq_abs]
        have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx.symm)
        have hnorm_le : |iterCoordDerivList L.reverse (ψ n) z| ≤
            C₀ * ((max RK 0) ^ (l - L.length) * ‖x - z‖ ^ (1 - (d : ℝ))) :=
          (abs_iterCoordDerivList_mul_le hzx
            (((radialCutoff_contDiff (ε n)).comp
              (contDiff_const.prodMk contDiff_id)).contDiffOn.of_le (by simp))
            ((contDiffOn_smithBaseKernel_snd hη hηc f x).of_le (by simp)) hC₁ (fun p ↦ by
              have : ((filterSubList L.reverse p).length : ℝ) +
                  ((filterSubList L.reverse fun k ↦ !p k).length : ℝ) = (L.length : ℝ) := by
                exact_mod_cast (filterSubList_add_compl L.reverse p).trans List.length_reverse
              linarith)
            (fun p ↦ hrad_bd p n z hzx) (fun p ↦ hker_bd p z hzx)).trans
            (mul_le_mul_of_nonneg_left (rpow_sub_finrank_le_on_closedBall hL hxz_pos
              (by rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hRK hzK)) hC₀)
        exact (mul_le_mul hnorm_le ((hMF z hzK).trans (le_max_left MF 0)) (norm_nonneg _)
          (mul_nonneg hC₀ (mul_nonneg (pow_nonneg (le_max_right RK 0) _)
            (Real.rpow_nonneg hxz_pos.le _)))).trans_eq (by simp only [Csum]; ring)
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦
          hzK (hψ_sub_K n (tsupport_iterCoordDerivList_subset_aux _ _ hm)), hzK]
    · exact tendsto_const_nhds.congr' ((hev_lt hzx).mono fun n hn ↦ congrArg (· • F z)
        (iterCoordDerivList_congr_open (U := {w : E | Real.sqrt 2 * ε n < ‖w - x‖})
          (isOpen_Ioi.preimage (continuous_id.sub continuous_const).norm)
          (fun w hw ↦ by dsimp only [ψ]; rw [radialCutoff_one_of_le (hε_pos n) hw.le, one_mul])
          hn))
  exact tendsto_nhds_unique (hLHS_lim.congr' (Eventually.of_forall hibp))
    ((continuous_const.smul continuous_id).continuousAt.tendsto.comp hRHS_int_lim)

end SmithKernelSingularIBP

section SmithKernelRepresentation

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem contDiffOn_firstOrderApply (A : E →L[ℝ] (V →L[ℝ] W)) {U : Set E} (hU : IsOpen U)
    {m : ℕ∞ω} {u : E → V} (hu : ContDiffOn ℝ (m + 1) u U) :
    ContDiffOn ℝ m (firstOrderApply A u) U := by
  rw [show firstOrderApply A u = fun x ↦ ∑ i,
      (A (stdOrthonormalBasis ℝ E i)) (fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) from
    funext fun x ↦ firstOrderApply_def A u x]
  exact ContDiffOn.sum fun i _ ↦ (A (stdOrthonormalBasis ℝ E i)).contDiff.comp_contDiffOn
    ((hu.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const)

/-- For `F` continuous on `U` star-shaped with respect to `tsupport η` around `x`,
`z ↦ smithKernel η coeff x z (F z)` is integrable over `E` with respect to `μ`. -/
theorem integrable_smithKernel_apply [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    {F : E → W} (hF : ContinuousOn F U) :
    Integrable (fun z ↦ smithKernel η coeff x z (F z)) μ := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    rw [show (fun z ↦ smithKernel η coeff x z (F z)) = 0 from
      funext fun z ↦ by simp [Subsingleton.elim z x]]; exact integrable_zero E V μ
  have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hd_pos
  have hsum_int : Integrable (fun z ↦ (-1 : ℝ) ^ l •
      ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E), ∑ g : Fin l → Fin (Module.finrank ℝ E),
        iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) z •
          coeff f g (F z)) μ :=
    (integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
      integrable_iterCoordDerivList_smithBaseKernel_smul hU hη hηc hstar f (by simp)
        ((coeff f g).continuous.continuousOn.comp hF fun _ _ ↦ Set.mem_univ _)).smul
      ((-1 : ℝ) ^ l)
  exact hsum_int.congr ((ae_ne_self μ x).mono fun z hzx ↦ by simp [smithKernel_ne η coeff hzx])

/-- **Smith integral representation formula** for a $\mathbb{C}$-elliptic operator
`firstOrderApply A` on an open set `U` star-shaped with respect to `tsupport η` around `x`. -/
theorem eq_taylorPolyProj_add_integral_smithKernel [CompleteSpace V] [CompleteSpace W]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∫ y, η y ∂μ = 1) (hηU : tsupport η ⊆ U) {A : E →L[ℝ] (V →L[ℝ] W)} {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    {u : E → V} (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    (hfac : ∀ z ∈ U, ∀ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
      iterCoordDerivList (List.ofFn f) u z = ∑ g : Fin l → Fin (Module.finrank ℝ E),
        coeff f g (iterCoordDerivList (List.ofFn g) (firstOrderApply A u) z)) :
    u x = taylorPolyProj μ η l u x +
      ∫ z, smithKernel η coeff x z (firstOrderApply A u z) ∂μ := by
  rw [eq_taylorPolyProj_add_sum_integral_smithBaseKernel hU hη hηc hη1 hηU hu hstar]; congr 1
  by_cases hd : Module.finrank ℝ E = 0
  · have : IsEmpty (Fin (l + 1) → Fin (Module.finrank ℝ E)) :=
      ⟨fun f ↦ (hd ▸ Fin.isEmpty : IsEmpty _).false (f 0)⟩
    have : Subsingleton E := Module.finrank_zero_iff.mp hd; simp [Subsingleton.elim _ x]
  have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hd_pos
  have hAu_cd : ContDiffOn ℝ l (firstOrderApply A u) U := contDiffOn_firstOrderApply A hU hu
  have hF_cont (g : Fin l → Fin (Module.finrank ℝ E)) :
      ContinuousOn (iterCoordDerivList (List.ofFn g) (firstOrderApply A u)) U :=
    (contDiffOn_iterCoordDerivList (m := 0) (by simpa using hAu_cd) hU).continuousOn
  have hint_rhs (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
      (g : Fin l → Fin (Module.finrank ℝ E)) :
      Integrable (fun z ↦ (iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) z •
        coeff f g) (firstOrderApply A u z)) μ := by
    simpa only [smul_apply, Function.comp_apply] using
      integrable_iterCoordDerivList_smithBaseKernel_smul hU hη hηc hstar f (by simp)
        ((coeff f g).continuous.continuousOn.comp hAu_cd.continuousOn fun _ _ ↦ Set.mem_univ _)
  have hterm (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
      ∫ z, smithBaseKernel η f x z • iterCoordDerivList (List.ofFn f) u z ∂μ =
        (-1 : ℝ) ^ l • ∑ g : Fin l → Fin (Module.finrank ℝ E),
          ∫ z, (iterCoordDerivList (List.ofFn g).reverse (smithBaseKernel η f x) z •
            coeff f g) (firstOrderApply A u z) ∂μ := by
    have hpt : (fun z ↦ smithBaseKernel η f x z • iterCoordDerivList (List.ofFn f) u z) =
        fun z ↦ ∑ g : Fin l → Fin (Module.finrank ℝ E), coeff f g (smithBaseKernel η f x z •
          iterCoordDerivList (List.ofFn g) (firstOrderApply A u) z) := by
      ext z; by_cases hzU : z ∈ U
      · rw [hfac z hzU f, Finset.smul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ (map_smul _ _ _).symm
      · have h0 : iterCoordDerivList [] (smithBaseKernel η f x) z = 0 :=
          iterCoordDerivList_smithBaseKernel_eq_zero_of_notMem hηc f []
            fun hm ↦ hzU (starJoin_subset hstar hm)
        rw [iterCoordDerivList_nil] at h0
        simp [h0]
    rw [hpt, integral_finsetSum _ fun g _ ↦ (coeff f g).integrable_comp
      (integrable_smithBaseKernel_smul (μ := μ) hU hη hηc hstar (hF_cont g) f), Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [(coeff f g).integral_comp_comm (integrable_smithBaseKernel_smul hU hη hηc hstar
        (hF_cont g) f),
      integral_smithBaseKernel_smul_iterCoordDerivList_eq hU hη hηc hstar f (by simp)
        (by simpa using hAu_cd), List.length_ofFn, map_smul,
      ← (coeff f g).integral_comp_comm (integrable_iterCoordDerivList_smithBaseKernel_smul
        hU hη hηc hstar f (by simp) hAu_cd.continuousOn)]
    congr 1; exact integral_congr_ae (.of_forall fun z ↦ by simp [map_smul])
  simp_rw [hterm, ← integral_finsetSum _ fun g _ ↦ hint_rhs _ g]
  rw [← Finset.smul_sum, ← integral_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
    hint_rhs f g, ← integral_smul]
  exact integral_congr_ae ((ae_ne_self μ x).mono fun z hzx ↦ by simp [smithKernel_ne η coeff hzx])

/-- Set-integral version of `eq_taylorPolyProj_add_integral_smithKernel` over `U`. -/
theorem eq_taylorPolyProj_add_setIntegral_smithKernel [CompleteSpace V] [CompleteSpace W]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∫ y, η y ∂μ = 1) (hηU : tsupport η ⊆ U) {A : E →L[ℝ] (V →L[ℝ] W)} {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    {u : E → V} (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    (hfac : ∀ z ∈ U, ∀ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
      iterCoordDerivList (List.ofFn f) u z = ∑ g : Fin l → Fin (Module.finrank ℝ E),
        coeff f g (iterCoordDerivList (List.ofFn g) (firstOrderApply A u) z)) :
    u x = taylorPolyProj μ η l u x +
      ∫ z in U, smithKernel η coeff x z (firstOrderApply A u z) ∂μ := by
  rw [eq_taylorPolyProj_add_integral_smithKernel hU hη hηc hη1 hηU coeff hu hstar hfac]
  congr 1; refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzU ↦ ?_).symm
  simp [image_eq_zero_of_notMem_tsupport fun hm ↦
    hzU (starJoin_subset hstar (smithKernel_tsupport_subset hηc coeff x hm))]

end SmithKernelRepresentation

/-! ### Section 4: Smooth Truncated Smith Kernel `smithKernelCutoff` -/

section SmithKernelCutoff

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothly truncated Smith kernel `K_{η,δ}(x, z) := ρ_δ(x, z) • K_η(x, z)`, vanishing near the
diagonal `‖z - x‖ ≤ |δ|`. -/
def smithKernelCutoff (δ : ℝ) (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x z : E) : W →L[ℝ] V :=
  radialCutoff δ x z • smithKernel η coeff x z

/-- Definitional expansion of `smithKernelCutoff`. -/
theorem smithKernelCutoff_def (δ : ℝ) (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x z : E) :
    smithKernelCutoff δ η coeff x z = radialCutoff δ x z • smithKernel η coeff x z := by
  unfold smithKernelCutoff; rfl

/-- Joint `C^∞` smoothness of `(x, z) ↦ smithKernelCutoff δ η coeff x z` on `E × E` when `δ ≠ 0`. -/
theorem smithKernelCutoff_contDiff {δ : ℝ} (hδ : δ ≠ 0) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ContDiff ℝ ∞ (fun p : E × E ↦ smithKernelCutoff δ η coeff p.1 p.2) := by
  refine contDiff_iff_contDiffAt.mpr fun p₀ ↦ ?_
  by_cases hlt : ‖p₀.2 - p₀.1‖ < |δ|
  · have hzero : ∀ p ∈ {p : E × E | ‖p.2 - p.1‖ < |δ|},
        smithKernelCutoff δ η coeff p.1 p.2 = 0 := fun p hp ↦ by
      rw [smithKernelCutoff_def, radialCutoff_eq_unitAnnulusCutoff, unitAnnulusCutoff_zero_of_le
        (by rw [norm_smul, Real.norm_eq_abs, abs_inv]
            exact (inv_mul_le_one₀ (abs_pos.mpr hδ)).mpr (le_of_lt hp)), zero_smul]
    exact (contDiffOn_const.congr hzero).contDiffAt
      ((isOpen_Iio.preimage (continuous_snd.sub continuous_fst).norm).mem_nhds hlt)
  · exact (((radialCutoff_contDiff δ).contDiffOn.smul (contDiffOn_smithKernel hη hηc coeff)).congr
      fun p _ ↦ (smithKernelCutoff_def δ η coeff p.1 p.2).symm).contDiffAt
        (isClosed_diagonal.isOpen_compl.mem_nhds fun h ↦
          hlt (by rw [Set.mem_diagonal_iff.mp h, sub_self, norm_zero]; exact abs_pos.mpr hδ))

/-- Support containment for `smithKernelCutoff`: if `smithKernelCutoff δ η coeff x z ≠ 0`, then
`δ < ‖z - x‖` and `z ∈ tsupport (smithKernel η coeff x)`. -/
theorem smithKernelCutoff_support_subset {δ : ℝ} {η : E → ℝ} {l : ℕ}
    {coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)}
    {x z : E} (hz : smithKernelCutoff δ η coeff x z ≠ 0) :
    δ < ‖z - x‖ ∧ z ∈ tsupport (smithKernel η coeff x) := by
  rw [smithKernelCutoff_def] at hz
  have hrc := left_ne_zero_of_smul hz; have hsk := right_ne_zero_of_smul hz
  refine ⟨?_, subset_tsupport _ hsk⟩
  by_cases hδ : 0 < δ
  · exact not_le.mp fun hle ↦ hrc (radialCutoff_zero_of_le hδ hle)
  · exact (not_lt.mp hδ).trans_lt (norm_pos_iff.mpr (sub_ne_zero.mpr
      fun h ↦ hsk (by subst h; exact smithKernel_self η coeff z)))

/-- Outside `Metric.ball x (√2 * δ)`, `smithKernelCutoff δ η coeff x` agrees with `smithKernel`. -/
theorem smithKernelCutoff_eq_of_le {δ : ℝ} (hδ : 0 < δ) {η : E → ℝ} {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    {x z : E} (hz : Real.sqrt 2 * δ ≤ ‖z - x‖) :
    smithKernelCutoff δ η coeff x z = smithKernel η coeff x z := by
  rw [smithKernelCutoff_def, radialCutoff_one_of_le hδ hz, one_smul]

/-- Riesz-potential estimate on `smithKernel - smithKernelCutoff` inside `‖z - x‖ < √2 * δ`. -/
theorem smithKernelCutoff_sub_norm_bound {δ : ℝ} (hδ : 0 < δ) (S₀ : Set E)
    (hS₀ : Bornology.IsBounded S₀) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S₀, ∀ z : E,
      ‖smithKernel η coeff x z - smithKernelCutoff δ η coeff x z‖ ≤
        if ‖z - x‖ < Real.sqrt 2 * δ then C * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ)) else 0 := by
  obtain ⟨C, hC0, hbd⟩ := smithKernel_norm_bound S₀ hS₀ hη hηc coeff
  refine ⟨C, hC0, fun x hx z ↦ ?_⟩; by_cases hlt : ‖z - x‖ < Real.sqrt 2 * δ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, smithKernelCutoff_def,
      show smithKernel η coeff x z - radialCutoff δ x z • smithKernel η coeff x z =
        (1 - radialCutoff δ x z) • smithKernel η coeff x z from by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith [radialCutoff_le_one δ x z],
      by linarith [radialCutoff_nonneg δ x z]⟩) (hbd x hx z) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      smithKernelCutoff_eq_of_le hδ coeff (not_lt.mp hlt), sub_self, norm_zero]

/-- Uniform Lipschitz continuity of `x ↦ smithKernelCutoff δ η coeff x z` on bounded `S₀`. -/
theorem smithKernelCutoff_lipschitzOn {δ : ℝ} (hδ : δ ≠ 0) (S₀ : Set E)
    (hS₀ : Bornology.IsBounded S₀) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ S₀, ∀ x₂ ∈ S₀, ∀ z : E,
      ‖smithKernelCutoff δ η coeff x₁ z - smithKernelCutoff δ η coeff x₂ z‖ ≤ L * ‖x₁ - x₂‖ := by
  obtain ⟨R₀, hR₀⟩ := hS₀.subset_closedBall 0
  obtain ⟨Rη, hRη⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  let R₀' : ℝ := max R₀ 0; let Rz : ℝ := max R₀' (max Rη 0)
  let F : E × E → W →L[ℝ] V := fun p ↦ smithKernelCutoff δ η coeff p.1 p.2
  have hF_cd : ContDiff ℝ ∞ F := smithKernelCutoff_contDiff hδ hη hηc coeff
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) R₀').prod
    (isCompact_closedBall (0 : E) Rz)).exists_bound_of_continuousOn
      (hF_cd.continuous_fderiv (by simp)).continuousOn
  let L : ℝ := max M 0; have hL0 : 0 ≤ L := le_max_right M 0
  refine ⟨L, hL0, fun x₁ hx₁ x₂ hx₂ z ↦ ?_⟩
  have hx_mem {x : E} (hx : x ∈ S₀) : x ∈ Metric.closedBall (0 : E) R₀' :=
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0))
  by_cases hz : z ∈ Metric.closedBall (0 : E) Rz
  · have hfd (x : E) : HasFDerivAt (F ∘ fun e ↦ (e, z))
        ((fderiv ℝ F (x, z)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
      (hF_cd.differentiable (by simp) (x, z)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)
    have hnorm (x : E) (hx : x ∈ Metric.closedBall (0 : E) R₀') :
        ‖fderiv ℝ (F ∘ fun e ↦ (e, z)) x‖ ≤ L := by
      rw [(hfd x).fderiv]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hM (x, z) ⟨hx, hz⟩).trans (le_max_left M 0)) (ContinuousLinearMap.opNorm_le_bound _
          zero_le_one fun _ ↦ by simp) (norm_nonneg _) hL0)).trans_eq (mul_one L)
    simpa [F] using (convex_closedBall (0 : E) R₀').norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hfd x).differentiableAt) hnorm (hx_mem hx₂) (hx_mem hx₁)
  · have hzero {x : E} (hx : x ∈ S₀) : smithKernelCutoff δ η coeff x z = 0 := by
      by_contra hne0
      obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := smithKernel_tsupport_subset hηc coeff x
        (smithKernelCutoff_support_subset hne0).2
      have hy_le : ‖y‖ ≤ Rz :=
        ((mem_closedBall_zero_iff.mp (hRη hy)).trans (le_max_left Rη 0)).trans (le_max_right _ _)
      have hx_le : ‖x‖ ≤ Rz := (mem_closedBall_zero_iff.mp (hx_mem hx)).trans (le_max_left _ _)
      exact hz (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]; nlinarith [ht.1, ht.2])))
    rw [hzero hx₁, hzero hx₂, sub_zero, norm_zero]; exact mul_nonneg hL0 (norm_nonneg _)

end SmithKernelCutoff

/-! ### Section 5: Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `fullGradSymbol`, `Metric.ball 0 1`,
`ballMollifier volume 0 one_pos`, and `u = id`: checks the Smith representation, Riesz bound, and
`C^∞` uniform Lipschitz truncation. -/
private theorem smithKernel_unitBall2D_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let η := ballMollifier (volume : Measure E) (0 : E) one_pos
    let coeff : (Fin 1 → Fin (Module.finrank ℝ E)) → (Fin 0 → Fin (Module.finrank ℝ E)) →
        ((E →L[ℝ] E) →L[ℝ] E) :=
      fun f _ ↦ ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E (f 0))
    (∀ x ∈ Metric.ball (0 : E) 1,
      (id : E → E) x = taylorPolyProj volume η 0 id x +
        ∫ z, smithKernel η coeff x z (firstOrderApply (fullGradSymbol E E) id z) ∂volume) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : E) 1, ∀ z : E,
      ‖smithKernel η coeff x z‖ ≤ C * ‖x - z‖ ^ (1 - (Module.finrank ℝ E : ℝ))) ∧
    (ContDiff ℝ ∞ (fun p : E × E ↦ smithKernelCutoff 1 η coeff p.1 p.2) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ Metric.ball (0 : E) 1, ∀ x₂ ∈ Metric.ball (0 : E) 1, ∀ z : E,
        ‖smithKernelCutoff 1 η coeff x₁ z - smithKernelCutoff 1 η coeff x₂ z‖ ≤
          L * ‖x₁ - x₂‖) := by
  intro E η coeff
  have hη := ballMollifier_contDiff (volume : Measure E) 0 one_pos
  have hηc := ballMollifier_hasCompactSupport (volume : Measure E) 0 one_pos
  have hη1 := ballMollifier_integral_eq_one (volume : Measure E) 0 one_pos
  have hηU := ballMollifier_tsupport_subset_ball (volume : Measure E) 0 one_pos
  refine ⟨fun x hx ↦ eq_taylorPolyProj_add_integral_smithKernel isOpen_ball hη hηc hη1 hηU coeff
      contDiff_id.contDiffOn (fun y hy t ht ↦ (convex_ball (0 : E) 1) (hηU hy) hx
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
      (fun z _ f ↦ by
        simp [coeff, List.ofFn_succ, firstOrderApply_fullGradSymbol,
          differentiableAt_id.lineDeriv_eq_fderiv]),
    smithKernel_norm_bound (Metric.ball 0 1) isBounded_ball hη hηc coeff,
    smithKernelCutoff_contDiff one_ne_zero hη hηc coeff,
    smithKernelCutoff_lipschitzOn one_ne_zero (Metric.ball 0 1) isBounded_ball hη hηc coeff⟩

end Witnesses

end PaperLib.OperatorBV

end
