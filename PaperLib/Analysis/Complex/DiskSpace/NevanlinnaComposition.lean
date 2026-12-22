/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.DirichletComposition
public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Determinant
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Nevanlinna Counting Function and Shapiro's Composition Theory on $H^2(\mathbb{D})$

Develops the multiplicity-weighted Nevanlinna counting function on the open unit disc
$\mathbb{D} = \mathrm{ball}(0, 1) \subset \mathbb{C}$, Jensen's integral identity and Fatou
upper bound, Littlewood's inequality, the $H^2$ change-of-variables formula, Shapiro's measure
lemma for the Littlewood–Paley radial measure, radial Nevanlinna averaging and subharmonic
mean-value bounds, and Shapiro's norm and tail estimates for composition operators on
$H^2(\mathbb{D})$.

## Main declarations

* `Complex.nevanlinnaCountingFunction`, `Complex.nevanlinnaCountingFunction_def`,
  `Complex.nevanlinnaCountingFunction_of_notMem_image`,
  `Complex.nevanlinnaCountingFunction_eq_classicalCountingFunction_ae`,
  `Complex.measurable_nevanlinnaCountingFunction`:
  multiplicity-weighted Nevanlinna counting function $N_\varphi(w)$, almost-everywhere agreement
  with `Complex.classicalCountingFunction`, and Borel measurability.
* `Complex.integral_log_inv_mobius_add_tsum_closedBall_eq`,
  `Complex.lintegral_log_inv_mobius_add_tsum_closedBall_eq`,
  `Complex.lintegral_log_inv_mobius_add_nevanlinnaCountingFunction_le`,
  `Complex.nevanlinnaCountingFunction_le_log`,
  `Complex.nevanlinnaCountingFunction_toReal_le_integral_add_log`:
  finite-radius Jensen identity, Fatou upper bound via radial boundary limits, and Littlewood's
  inequality $N_\varphi(w) \le \log\left|\frac{1 - \bar w \varphi(0)}{w - \varphi(0)}\right|$.
* `Complex.DiskHardySpace.norm_compOp_sq_eq_nevanlinnaCountingFunction`,
  `Complex.DiskHardySpace.norm_sq_eq_integral_innerRadialMap_unitCircleMeasure`:
  exact Littlewood–Paley / Nevanlinna change-of-variables formula for
  $\|C_\varphi g\|_{H^2}^2$ and boundary $L^2(\mathbb{T})$ norm formula for bounded $H^2$
  functions.
* `MeasureTheory.lintegral_shapiro_measure_lemma`, `MeasureTheory.shapiro_measure_lemma`,
  `MeasureTheory.littlewoodPaleyRadialMeasure`,
  `MeasureTheory.isFiniteMeasure_littlewoodPaleyRadialMeasure`,
  `MeasureTheory.one_mem_support_littlewoodPaleyRadialMeasure`:
  Shapiro's measure lemma for finite measures on $[0, 1)$ supported at $1$, instantiated on the
  Littlewood–Paley radial measure $2t \log(1/t)\,\mathrm{d}t$.

## References

* Argyrios Christodoulou, *A note on the boundary dynamics of holomorphic iterated function
  systems*, arXiv:2507.16358 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### 1. Multiplicity-Weighted Nevanlinna Counting Function and Littlewood's Inequality -/

section NevanlinnaCounting

/-- Multiplicity-weighted Nevanlinna counting function on the open unit disc:
$$N_\varphi(w) = \sum_{z \in \mathbb{D} \cap \varphi^{-1}(\{w\})}
  \mathrm{ord}_z(\varphi - w) \log \frac{1}{\|z\|}.$$ -/
def nevanlinnaCountingFunction (φ : ℂ → ℂ) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : ↥(ball (0 : ℂ) 1 ∩ φ ⁻¹' {w}),
    (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
      ENNReal.ofReal (Real.log (1 / ‖(z : ℂ)‖))

/-- Definitional expansion of `Complex.nevanlinnaCountingFunction`. -/
theorem nevanlinnaCountingFunction_def (φ : ℂ → ℂ) (w : ℂ) :
    nevanlinnaCountingFunction φ w =
      ∑' z : ↥(ball (0 : ℂ) 1 ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (1 / ‖(z : ℂ)‖)) :=
  rfl

/-- Outside `φ '' Metric.ball (0 : ℂ) 1`, `nevanlinnaCountingFunction φ w` vanishes. -/
@[simp, grind =]
theorem nevanlinnaCountingFunction_of_notMem_image {φ : ℂ → ℂ} {w : ℂ}
    (hw : w ∉ φ '' ball (0 : ℂ) 1) : nevanlinnaCountingFunction φ w = 0 := by
  have hempty : IsEmpty ↥(ball (0 : ℂ) 1 ∩ φ ⁻¹' {w}) :=
    ⟨fun ⟨z, hzB, hφz⟩ ↦ hw ⟨z, hzB, hφz⟩⟩
  rw [nevanlinnaCountingFunction_def, tsum_empty]

private def countingOnBall (φ : ℂ → ℂ) (r : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : ↥(ball (0 : ℂ) r ∩ φ ⁻¹' {w}),
    (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
      ENNReal.ofReal (Real.log (r / ‖(z : ℂ)‖))

private lemma countingOnBall_one_eq (φ : ℂ → ℂ) :
    countingOnBall φ 1 = nevanlinnaCountingFunction φ :=
  rfl

private lemma radialSeq_pos (n : ℕ) : 0 < (1 - 1 / ((n : ℝ) + 2) : ℝ) := by
  have h : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma radialSeq_lt_one (n : ℕ) : (1 - 1 / ((n : ℝ) + 2) : ℝ) < 1 :=
  sub_lt_self 1 (by positivity)

private lemma radialSeq_mono : Monotone (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ)) := by
  intro m n hmn
  have h : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  linarith

private lemma tendsto_radialSeq_nhdsLT :
    Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝[<] (1 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
    (Eventually.of_forall radialSeq_lt_one)

private lemma isPreconnected_unitBall : IsPreconnected (ball (0 : ℂ) 1) :=
  (convex_ball (0 : ℂ) 1).isPreconnected

private lemma finite_closedBall_preimage_singleton {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {w : ℂ} (hw0 : w ≠ φ 0)
    {r : ℝ} (hr1 : r < 1) : (closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}).Finite := by
  have hfin := ((hφ.sub (differentiableOn_const w)).analyticOnNhd
    isOpen_ball).finite_setOf_mem_and_eq_zero_of_isCompact
    isPreconnected_unitBall (mem_ball_self zero_lt_one) (sub_ne_zero.mpr hw0.symm)
    (isCompact_closedBall 0 r) (closedBall_subset_ball hr1)
  exact hfin.subset fun z hz ↦ ⟨hz.1, sub_eq_zero.mpr hz.2⟩

private lemma tsum_setCongr {α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {s t : Set β} (h : s = t) (f : β → α) :
    (∑' x : ↥s, f (x : β)) = ∑' x : ↥t, f (x : β) := by
  subst h
  rfl

/-- For any holomorphic map `φ` on `ball (0 : ℂ) 1`, the set of critical values
`φ '' {z ∈ ball 0 1 | deriv φ z = 0}` is countable. -/
theorem countable_image_critical_ball {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) :
    (φ '' {z ∈ ball (0 : ℂ) 1 | deriv φ z = 0}).Countable := by
  have han : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ.analyticOnNhd isOpen_ball
  by_cases hzero : ∀ z ∈ ball (0 : ℂ) 1, deriv φ z = 0
  · have hconst : ∀ z ∈ ball (0 : ℂ) 1, φ z = φ 0 := fun z hz ↦
      isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_unitBall hφ hzero hz
        (mem_ball_self zero_lt_one)
    refine (countable_singleton (φ 0)).mono ?_
    rintro _ ⟨z, ⟨hzB, _⟩, rfl⟩
    exact mem_singleton_iff.mpr (hconst z hzB)
  · obtain ⟨z₀, hz₀B, hdz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, deriv φ z₀ ≠ 0 := by
      by_contra! hall; exact hzero hall
    have hcov : {z ∈ ball (0 : ℂ) 1 | deriv φ z = 0} ⊆
        ⋃ n : ℕ, {z ∈ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) | deriv φ z = 0} := by
      intro z ⟨hzB, hdz⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hzB))
      refine mem_iUnion.mpr ⟨n, mem_closedBall_zero_iff.mpr ?_, hdz⟩
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    refine (countable_iUnion fun n ↦ ?_).mono hcov |>.image φ
    exact (han.deriv.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_unitBall hz₀B hdz₀
      (isCompact_closedBall 0 _) (closedBall_subset_ball (radialSeq_lt_one n))).countable

private lemma analyticOrderNatAt_sub_eq_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hdz : deriv φ z ≠ 0) :
    analyticOrderNatAt (fun u ↦ φ u - φ z) z = 1 := by
  have han : AnalyticAt ℂ φ z := (hφ.analyticOnNhd isOpen_ball) z hz
  have hord : analyticOrderAt (fun u ↦ φ u - φ z) z = (1 : ℕ∞) :=
    han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hdz
  have hne : analyticOrderAt (fun u ↦ φ u - φ z) z ≠ ⊤ := hord ▸ ENat.natCast_ne_top 1
  exact Nat.cast_injective (R := ℕ∞) ((Nat.cast_analyticOrderNatAt hne).trans hord)

private lemma countingOnBall_eq_nevanlinnaWeightCount_of_notMem_critical {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {r : ℝ} (hr1 : r ≤ 1) {w : ℂ}
    (hw : w ∉ φ '' {z ∈ ball (0 : ℂ) 1 | deriv φ z = 0}) :
    countingOnBall φ r w =
      nevanlinnaWeightCount (ball (0 : ℂ) r ∩ {z | deriv φ z ≠ 0})
        (fun z ↦ ENNReal.ofReal (Real.log (r / ‖z‖))) φ w := by
  have hset : ball (0 : ℂ) r ∩ φ ⁻¹' {w} =
      (ball (0 : ℂ) r ∩ {z | deriv φ z ≠ 0}) ∩ φ ⁻¹' {w} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨hzr, hφz⟩ ↦ ⟨⟨hzr, fun hd0 ↦ hw ⟨z, ⟨ball_subset_ball hr1 hzr, hd0⟩, hφz⟩⟩,
      hφz⟩, fun ⟨⟨hzr, _⟩, hφz⟩ ↦ ⟨hzr, hφz⟩⟩
  rw [countingOnBall, nevanlinnaWeightCount_def, hset]
  refine tsum_congr fun z ↦ ?_
  have hzB : (z : ℂ) ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 z.property.1.1
  have hφz : φ z = w := z.property.2
  have hfun : (fun u ↦ φ u - w) = fun u ↦ φ u - φ z := by rw [hφz]
  have hord : analyticOrderNatAt (fun u ↦ φ u - w) z = 1 := by
    rw [hfun]
    exact analyticOrderNatAt_sub_eq_one hφ hzB z.property.1.2
  rw [hord, Nat.cast_one, one_mul]

/-- Away from the countable critical-value set `φ '' {z ∈ ball 0 1 | deriv φ z = 0}`,
`nevanlinnaCountingFunction φ w` equals `classicalCountingFunction φ w`. -/
theorem nevanlinnaCountingFunction_eq_classicalCountingFunction_of_notMem_critical {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∉ φ '' {z ∈ ball (0 : ℂ) 1 | deriv φ z = 0}) :
    nevanlinnaCountingFunction φ w = classicalCountingFunction φ w := by
  rw [← countingOnBall_one_eq,
    countingOnBall_eq_nevanlinnaWeightCount_of_notMem_critical hφ le_rfl hw,
    classicalCountingFunction_def, nevanlinnaWeightCount_def, nevanlinnaWeightCount_def]
  refine tsum_congr_set_coe (fun z ↦ ENNReal.ofReal (Real.log (1 / ‖z‖))) ?_
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨⟨hz, _⟩, hφz⟩ ↦ ⟨hz, hφz⟩,
    fun ⟨hz, hφz⟩ ↦ ⟨⟨hz, fun hd0 ↦ hw ⟨z, ⟨hz, hd0⟩, hφz⟩⟩, hφz⟩⟩

/-- For every holomorphic map `φ` on `ball (0 : ℂ) 1`, the multiplicity-weighted Nevanlinna
counting function agrees `diskAreaMeasure`-almost everywhere with `classicalCountingFunction φ`. -/
theorem nevanlinnaCountingFunction_eq_classicalCountingFunction_ae {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) :
    nevanlinnaCountingFunction φ =ᵐ[diskAreaMeasure] classicalCountingFunction φ := by
  have hnull : diskAreaMeasure (φ '' {z ∈ ball (0 : ℂ) 1 | deriv φ z = 0}) = 0 := by
    rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' isOpen_ball.measurableSet,
      measure_mono_null inter_subset_left
        ((countable_image_critical_ball hφ).measure_zero volume),
      mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with w hw
  exact nevanlinnaCountingFunction_eq_classicalCountingFunction_of_notMem_critical hφ hw

/-- Whenever `φ` is holomorphic on `ball 0 1` and not identically equal to `w`,
`classicalCountingFunction φ w ≤ nevanlinnaCountingFunction φ w`. -/
theorem classicalCountingFunction_le_nevanlinnaCountingFunction {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {w : ℂ}
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ≠ w) :
    classicalCountingFunction φ w ≤ nevanlinnaCountingFunction φ w := by
  rw [classicalCountingFunction_def, nevanlinnaWeightCount_def, nevanlinnaCountingFunction_def]
  refine tsum_le_tsum fun z ↦ ?_
  have han : AnalyticOnNhd ℂ (fun u ↦ φ u - w) (ball (0 : ℂ) 1) :=
    (hφ.sub (differentiableOn_const w)).analyticOnNhd isOpen_ball
  rcases hne with ⟨z₀, hz₀, hφz₀⟩
  have hne_top : analyticOrderAt (fun u ↦ φ u - w) z ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    exact hφz₀ (sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_unitBall z.property.1 hev hz₀))
  have hne_zero : analyticOrderAt (fun u ↦ φ u - w) z ≠ 0 := by
    rw [(han z z.property.1).analyticOrderAt_ne_zero, sub_eq_zero]
    exact z.property.2
  have hord_pos : 1 ≤ analyticOrderNatAt (fun u ↦ φ u - w) z := by
    by_contra! h0
    have hz0 : analyticOrderNatAt (fun u ↦ φ u - w) z = 0 := by omega
    have htop : analyticOrderAt (fun u ↦ φ u - w) z = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hne_top, hz0, Nat.cast_zero]
    exact hne_zero htop
  calc ENNReal.ofReal (Real.log (1 / ‖(z : ℂ)‖))
      = (1 : ℝ≥0∞) * ENNReal.ofReal (Real.log (1 / ‖(z : ℂ)‖)) := (one_mul _).symm
    _ ≤ (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (1 / ‖(z : ℂ)‖)) := by
        gcongr; exact_mod_cast hord_pos

private lemma measurable_countingOnBall {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {r : ℝ} (hr1 : r ≤ 1) :
    Measurable (countingOnBall φ r) := by
  let U_reg : Set ℂ := ball (0 : ℂ) r ∩ {z | deriv φ z ≠ 0}
  have hU_reg_meas : MeasurableSet U_reg :=
    isOpen_ball.measurableSet.inter ((measurable_deriv φ) (measurableSet_singleton 0).compl)
  have hd_real : ∀ z ∈ U_reg, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr1 hz.1))).restrictScalars ℝ
  have hinj_real : ∀ z ∈ U_reg, Function.Injective (fderiv ℝ φ z) := fun z hz ↦ by
    have hd : DifferentiableAt ℂ φ z :=
      hφ.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr1 hz.1))
    have hfd : HasFDerivAt φ
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv φ z)).restrictScalars ℝ) z :=
      hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hdet : (fderiv ℝ φ z).det ≠ 0 := by
      rw [hfd.fderiv, ContinuousLinearMap.det_restrictScalars_smulRight_one]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz.2)
    exact ((fderiv ℝ φ z).toContinuousLinearEquivOfDetNeZero hdet).injective
  have hh : Measurable (fun z : ℂ ↦ ENNReal.ofReal (Real.log (r / ‖z‖))) := by fun_prop
  have hm_reg : Measurable (nevanlinnaWeightCount U_reg
      (fun z ↦ ENNReal.ofReal (Real.log (r / ‖z‖))) φ) :=
    TauCeti.measurable_tsum_fiber_of_injective_fderiv hU_reg_meas hd_real hinj_real hh
  let S : Set ℂ := φ '' {z ∈ ball (0 : ℂ) 1 | deriv φ z = 0}
  have hS_cnt : S.Countable := countable_image_critical_ball hφ
  intro B hB
  have heq : countingOnBall φ r ⁻¹' B =
      (Sᶜ ∩ nevanlinnaWeightCount U_reg
        (fun z ↦ ENNReal.ofReal (Real.log (r / ‖z‖))) φ ⁻¹' B) ∪
        (S ∩ countingOnBall φ r ⁻¹' B) := by
    ext w
    by_cases hw : w ∈ S
    · simp [hw]
    · have hval := countingOnBall_eq_nevanlinnaWeightCount_of_notMem_critical hφ hr1 hw
      simpa only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hw, not_false_eq_true,
        true_and, false_and, or_false] using
        show countingOnBall φ r w ∈ B ↔
          nevanlinnaWeightCount U_reg (fun z ↦ ENNReal.ofReal (Real.log (r / ‖z‖))) φ w ∈ B by
          rw [hval]
  rw [heq]
  exact (hS_cnt.measurableSet.compl.inter (hm_reg hB)).union
    ((hS_cnt.mono inter_subset_left).measurableSet)

/-- For every holomorphic map `φ` on `ball (0 : ℂ) 1`, `nevanlinnaCountingFunction φ` is
globally Borel measurable on `ℂ`. -/
theorem measurable_nevanlinnaCountingFunction {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) :
    Measurable (nevanlinnaCountingFunction φ) := by
  rw [← countingOnBall_one_eq]
  exact measurable_countingOnBall hφ le_rfl

private lemma one_sub_star_mul_ne_zero' {w u : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hu : u ∈ closedBall (0 : ℂ) 1) : 1 - starRingEnd ℂ w * u ≠ 0 := by
  have h := Complex.one_sub_star_mul_ne_zero
    (mem_ball_zero_iff.mp hw) (mem_closedBall_zero_iff.mp hu)
  simpa only [Complex.star_def] using h

private lemma norm_mobiusDiff_le_one {w u : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hu : u ∈ closedBall (0 : ℂ) 1) :
    ‖(w - u) / (1 - starRingEnd ℂ w * u)‖ ≤ 1 := by
  have hden_ne : 1 - starRingEnd ℂ w * u ≠ 0 := one_sub_star_mul_ne_zero' hw hu
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w * u‖ := norm_pos_iff.mpr hden_ne
  rw [norm_div, div_le_one hden_pos]
  have hsq : ‖1 - starRingEnd ℂ w * u‖ ^ 2 - ‖w - u‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
    simpa [Complex.star_def] using norm_sq_one_sub_star_mul_sub_norm_sq_sub w u
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  have hrhs : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg u])
  have hsq_le : ‖w - u‖ ^ 2 ≤ ‖1 - starRingEnd ℂ w * u‖ ^ 2 := by linarith
  exact le_of_sq_le_sq hsq_le hden_pos.le

private lemma log_inv_mobiusDiff_nonneg {w u : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hu : u ∈ closedBall (0 : ℂ) 1) :
    0 ≤ Real.log (1 / ‖(w - u) / (1 - starRingEnd ℂ w * u)‖) := by
  by_cases hwu : w = u
  · simp [hwu]
  · have hpos : 0 < ‖(w - u) / (1 - starRingEnd ℂ w * u)‖ :=
      norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hwu) (one_sub_star_mul_ne_zero' hw hu))
    exact Real.log_nonneg ((one_le_div hpos).mpr (norm_mobiusDiff_le_one hw hu))

private lemma integral_unitCircleMeasure_mul_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ) (r : ℝ) :
    ∫ ζ : ℂ, f (c + (r : ℂ) * ζ) ∂unitCircleMeasure = Real.circleAverage f c r := by
  rw [integral_unitCircleMeasure_eq_circleAverage (fun ζ : ℂ ↦ f (c + (r : ℂ) * ζ)),
    Real.circleAverage_eq_circleAverage_zero_one (f := f) (c := c) (R := r)]
  congr 1
  ext ζ
  rw [add_comm]

private lemma circleIntegrable_iff_integrable_unitCircleMeasure {f : ℂ → ℝ} (c : ℂ) (r : ℝ) :
    CircleIntegrable f c r ↔
      Integrable (fun ζ : ℂ ↦ f (c + (r : ℂ) * ζ)) unitCircleMeasure := by
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le,
    integrable_unitCircleMeasure_iff]
  refine integrableOn_congr_fun (fun θ _ ↦ ?_) measurableSet_Ioc
  rw [unitCircleParam_eq_circleMap, circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul]

private lemma analyticOnNhd_mobiusDiff {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (fun z ↦ (w - φ z) / (1 - starRingEnd ℂ w * φ z)) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz_an : AnalyticAt ℂ φ z := (hφ.analyticOnNhd isOpen_ball) z hz
  have hden : 1 - starRingEnd ℂ w * φ z ≠ 0 :=
    one_sub_star_mul_ne_zero' hw (ball_subset_closedBall (hmaps hz))
  exact (analyticAt_const.sub hz_an).div
    (analyticAt_const.sub (analyticAt_const.mul hz_an)) hden

private lemma analyticOrderNatAt_mobiusDiff {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderNatAt (fun u ↦ (w - φ u) / (1 - starRingEnd ℂ w * φ u)) z =
      analyticOrderNatAt (fun u ↦ φ u - w) z := by
  have han : AnalyticAt ℂ φ z := (hφ.analyticOnNhd isOpen_ball) z hz
  let g : ℂ → ℂ := fun u ↦ -(1 - starRingEnd ℂ w * φ u)⁻¹
  let k : ℂ → ℂ := fun u ↦ φ u - w
  have hg_an : AnalyticAt ℂ g z :=
    ((analyticAt_const.sub (analyticAt_const.mul han)).inv
      (one_sub_star_mul_ne_zero' hw (ball_subset_closedBall (hmaps hz)))).neg
  have hg_ne : g z ≠ 0 := neg_ne_zero.mpr
    (inv_ne_zero (one_sub_star_mul_ne_zero' hw (ball_subset_closedBall (hmaps hz))))
  have hk_an : AnalyticAt ℂ k z := han.sub analyticAt_const
  have heq : (fun u ↦ (w - φ u) / (1 - starRingEnd ℂ w * φ u)) = g * k := by
    funext u
    dsimp only [Pi.mul_apply, g, k]
    by_cases h0 : 1 - starRingEnd ℂ w * φ u = 0
    · simp [h0]
    · field_simp [h0]; ring
  change (analyticOrderAt (fun u ↦ (w - φ u) / (1 - starRingEnd ℂ w * φ u)) z).toNat =
    (analyticOrderAt k z).toNat
  rw [heq, analyticOrderAt_mul hg_an hk_an,
    hg_an.analyticOrderAt_eq_zero.mpr hg_ne, zero_add]

/-- **Finite-radius Jensen integral identity** (real-valued): for a holomorphic self-map `φ` of
`ball (0 : ℂ) 1`, `w ∈ ball (0 : ℂ) 1` with `w ≠ φ 0`, and `0 < r < 1`:
$$\int_{\mathbb{T}} \log \frac{1}{|h_w(\varphi(r\zeta))|}\,\mathrm{d}\sigma(\zeta)
  + \sum_{\substack{|z| \le r \\ \varphi(z) = w}}
      \mathrm{ord}_z(\varphi - w) \log \frac{r}{|z|}
  = \log \left|\frac{1 - \bar w \varphi(0)}{w - \varphi(0)}\right|.$$ -/
theorem integral_log_inv_mobius_add_tsum_closedBall_eq {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ζ, Real.log (1 / ‖(w - φ ((r : ℂ) * ζ)) /
        (1 - starRingEnd ℂ w * φ ((r : ℂ) * ζ))‖) ∂unitCircleMeasure +
      ∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ) * Real.log (r / ‖(z : ℂ)‖) =
      Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖ := by
  let h : ℂ → ℂ := fun z ↦ (w - φ z) / (1 - starRingEnd ℂ w * φ z)
  have h_an_ball : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    analyticOnNhd_mobiusDiff hφ hmaps hw
  have h_an_cb : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) |r|) := by
    rw [abs_of_pos hr0]
    exact h_an_ball.mono (closedBall_subset_ball hr1)
  have h0_ne : h 0 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hw0)
      (one_sub_star_mul_ne_zero' hw (ball_subset_closedBall (hmaps (mem_ball_self zero_lt_one))))
  have hjensen := h_an_cb.circleAverage_log_norm (R := r) h0_ne
  rw [abs_of_pos hr0] at hjensen
  have hint_eq : ∫ ζ, Real.log (1 / ‖h ((r : ℂ) * ζ)‖) ∂unitCircleMeasure =
      - Real.circleAverage (fun z ↦ Real.log ‖h z‖) 0 r := by
    have hlog_neg : (fun ζ : ℂ ↦ Real.log (1 / ‖h ((r : ℂ) * ζ)‖)) =
        fun ζ ↦ - Real.log ‖h (0 + (r : ℂ) * ζ)‖ := by
      ext ζ; rw [zero_add, one_div, Real.log_inv]
    rw [hlog_neg, integral_neg,
      integral_unitCircleMeasure_mul_eq_circleAverage (fun z ↦ Real.log ‖h z‖) 0 r]
  have hrhs_eq : - Real.log ‖h 0‖ = Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖ := by
    rw [← Real.log_inv, ← norm_inv]
    congr 1
    simp [h]
  have hfin_eq : ∑ᶠ u, MeromorphicOn.divisor h (closedBall (0 : ℂ) r) u *
        Real.log (r * ‖0 - u‖⁻¹) =
      ∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ) * Real.log (r / ‖(z : ℂ)‖) := by
    have hS_fin : (closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}).Finite :=
      finite_closedBall_preimage_singleton hφ hw0 hr1
    have hsupp : Function.support (fun u : ℂ ↦
        (MeromorphicOn.divisor h (closedBall (0 : ℂ) r) u : ℝ) *
          Real.log (r * ‖0 - u‖⁻¹)) ⊆ hS_fin.toFinset := by
      intro u hu
      rw [Function.mem_support, mul_ne_zero_iff] at hu
      have hu_cb : u ∈ closedBall (0 : ℂ) r := by
        by_contra hc
        exact hu.1 (by simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hc])
      have hu_ball : u ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hu_cb
      have hdiv_ne : MeromorphicOn.divisor h (closedBall (0 : ℂ) r) u ≠ 0 :=
        Int.cast_ne_zero.mp hu.1
      have hord_ne : analyticOrderAt h u ≠ 0 := by
        intro h0
        apply hdiv_ne
        have ha_cb : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) r) :=
          h_an_ball.mono (closedBall_subset_ball hr1)
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha_cb hu_cb, h0]
        simp
      have hu0 : h u = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero hord_ne
      have hφu : φ u = w := by
        have hden_ne : 1 - starRingEnd ℂ w * φ u ≠ 0 :=
          one_sub_star_mul_ne_zero' hw (ball_subset_closedBall (hmaps hu_ball))
        have hnum : w - φ u = 0 := (div_eq_zero_iff.mp hu0).resolve_right hden_ne
        exact (sub_eq_zero.mp hnum).symm
      exact hS_fin.mem_toFinset.mpr ⟨hu_cb, hφu⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hset_eq : (closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}) = (hS_fin.toFinset : Set ℂ) := by
      ext u; simp
    have htsum_eq : ∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
          (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ) * Real.log (r / ‖(z : ℂ)‖) =
        ∑ u ∈ hS_fin.toFinset,
          (analyticOrderNatAt (fun u ↦ φ u - w) u : ℝ) * Real.log (r / ‖u‖) := by
      rw [tsum_setCongr hset_eq (fun u ↦
          (analyticOrderNatAt (fun v ↦ φ v - w) u : ℝ) * Real.log (r / ‖u‖)),
        tsum_fintype, ← Finset.sum_attach (s := hS_fin.toFinset)
          (f := fun u ↦ (analyticOrderNatAt (fun v ↦ φ v - w) u : ℝ) * Real.log (r / ‖u‖))]
      rfl
    rw [htsum_eq]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_cb : u ∈ closedBall (0 : ℂ) r := (hS_fin.mem_toFinset.mp hu).1
    have hu_ball : u ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hu_cb
    have hne_top : analyticOrderAt h u ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]
      intro hev
      exact h0_ne (h_an_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_unitBall hu_ball hev (mem_ball_self zero_lt_one))
    have hdiv_eq : (MeromorphicOn.divisor h (closedBall (0 : ℂ) r) u : ℝ) =
        (analyticOrderNatAt (fun v ↦ φ v - w) u : ℝ) := by
      have ha_cb : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) r) :=
        h_an_ball.mono (closedBall_subset_ball hr1)
      have hord_map : (analyticOrderAt h u).map ((↑) : ℕ → ℤ) =
          ((analyticOrderNatAt h u : ℤ) : WithTop ℤ) := by
        rw [← Nat.cast_analyticOrderNatAt hne_top]
        rfl
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha_cb hu_cb, hord_map,
        WithTop.untop₀_coe, Int.cast_natCast]
      exact_mod_cast analyticOrderNatAt_mobiusDiff hφ hmaps hw hu_ball
    rw [hdiv_eq, zero_sub, norm_neg, div_eq_mul_inv]
  rw [hint_eq, ← hfin_eq, ← hrhs_eq]
  linarith [hjensen]

/-- **Finite-radius Jensen integral identity** in `ℝ≥0∞`. -/
theorem lintegral_log_inv_mobius_add_tsum_closedBall_eq {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖(w - φ ((r : ℂ) * ζ)) /
        (1 - starRingEnd ℂ w * φ ((r : ℂ) * ζ))‖)) ∂unitCircleMeasure +
      ∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (r / ‖(z : ℂ)‖)) =
      ENNReal.ofReal (Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖) := by
  let h : ℂ → ℂ := fun z ↦ (w - φ z) / (1 - starRingEnd ℂ w * φ z)
  have h_an_cb : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) |r|) := by
    rw [abs_of_pos hr0]
    exact (analyticOnNhd_mobiusDiff hφ hmaps hw).mono (closedBall_subset_ball hr1)
  have hci : CircleIntegrable (fun z ↦ Real.log ‖h z‖) 0 r :=
    (h_an_cb.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hint : Integrable (fun ζ : ℂ ↦
      Real.log (1 / ‖h ((r : ℂ) * ζ)‖)) unitCircleMeasure := by
    have hci_neg : CircleIntegrable (fun z ↦ -Real.log ‖h z‖) 0 r := hci.neg
    have hci' : CircleIntegrable (fun z ↦ Real.log (1 / ‖h z‖)) 0 r := by
      simpa only [one_div, Real.log_inv] using hci_neg
    simpa only [zero_add] using (circleIntegrable_iff_integrable_unitCircleMeasure 0 r).mp hci'
  have hnn_int : ∀ᵐ ζ ∂unitCircleMeasure,
      0 ≤ Real.log (1 / ‖h ((r : ℂ) * ζ)‖) :=
    ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
      refine log_inv_mobiusDiff_nonneg hw (ball_subset_closedBall (hmaps ?_))
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
        mem_unitCircleSet_iff.mp hζ, mul_one]
      exact hr1
  have hlin1 : ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖h ((r : ℂ) * ζ)‖)) ∂unitCircleMeasure =
      ENNReal.ofReal (∫ ζ, Real.log (1 / ‖h ((r : ℂ) * ζ)‖) ∂unitCircleMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnn_int).symm
  have hS_fin : (closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}).Finite :=
    finite_closedBall_preimage_singleton hφ hw0 hr1
  let F : Finset ℂ := hS_fin.toFinset
  have hset_eq : (closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}) = (F : Set ℂ) := by ext z; simp [F]
  have htsum_enn : ∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (r / ‖(z : ℂ)‖)) =
      ENNReal.ofReal (∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ) * Real.log (r / ‖(z : ℂ)‖)) := by
    rw [tsum_setCongr hset_eq (fun z ↦
          (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
            ENNReal.ofReal (Real.log (r / ‖z‖))),
      tsum_setCongr hset_eq (fun z ↦
          (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ) * Real.log (r / ‖z‖)),
      tsum_fintype, tsum_fintype]
    change (∑ z ∈ (Finset.univ : Finset ↥F),
        (analyticOrderNatAt (fun u ↦ φ u - w) (z : ℂ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (r / ‖(z : ℂ)‖))) =
      ENNReal.ofReal (∑ z ∈ (Finset.univ : Finset ↥F),
        (analyticOrderNatAt (fun u ↦ φ u - w) (z : ℂ) : ℝ) * Real.log (r / ‖(z : ℂ)‖))
    have hnn : ∀ z ∈ (Finset.univ : Finset ↥F),
        0 ≤ (analyticOrderNatAt (fun u ↦ φ u - w) (z : ℂ) : ℝ) * Real.log (r / ‖(z : ℂ)‖) :=
      fun z _ ↦ by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        rcases eq_or_lt_of_le (norm_nonneg (z : ℂ)) with h0 | hzpos
        · simp [← h0]
        · exact Real.log_nonneg ((one_le_div hzpos).mpr
            (mem_closedBall_zero_iff.mp (hS_fin.mem_toFinset.mp z.property).1))
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hid := integral_log_inv_mobius_add_tsum_closedBall_eq hφ hmaps hw hw0 hr0 hr1
  have h1_nn : 0 ≤ ∫ ζ, Real.log (1 / ‖h ((r : ℂ) * ζ)‖) ∂unitCircleMeasure :=
    integral_nonneg_of_ae hnn_int
  have h2_nn : 0 ≤ ∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
      (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ) * Real.log (r / ‖(z : ℂ)‖) := by
    apply tsum_nonneg
    intro z
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rcases eq_or_lt_of_le (norm_nonneg (z : ℂ)) with h0 | hzpos
    · simp [← h0]
    · exact Real.log_nonneg ((one_le_div hzpos).mpr (mem_closedBall_zero_iff.mp z.property.1))
  rw [hlin1, htsum_enn, ← ENNReal.ofReal_add h1_nn h2_nn, hid]

private def radialCountClosedBall (φ : ℂ → ℂ) (w : ℂ) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' z : ↥(ball (0 : ℂ) 1 ∩ φ ⁻¹' {w}),
    if (z : ℂ) ∈ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) then
      (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
        ENNReal.ofReal (Real.log ((1 - 1 / ((n : ℝ) + 2)) / ‖(z : ℂ)‖))
    else 0

private lemma radialCountClosedBall_eq_tsum (φ : ℂ → ℂ) (w : ℂ) (n : ℕ) :
    (∑' z : ↥(closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ∩ φ ⁻¹' {w}),
      (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
        ENNReal.ofReal (Real.log ((1 - 1 / ((n : ℝ) + 2)) / ‖(z : ℂ)‖))) =
      radialCountClosedBall φ w n := by
  classical
  let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
  let Z := ↥(ball (0 : ℂ) 1 ∩ φ ⁻¹' {w})
  let S_sub : Set Z := {z : Z | (z : ℂ) ∈ closedBall (0 : ℂ) r}
  let g : Z → ℝ≥0∞ := fun z ↦
    (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
      ENNReal.ofReal (Real.log (r / ‖(z : ℂ)‖))
  let e : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}) ≃ ↥S_sub :=
    { toFun := fun z ↦ ⟨⟨z.val, closedBall_subset_ball
        (radialSeq_lt_one n) z.property.1, z.property.2⟩, z.property.1⟩
      invFun := fun z ↦ ⟨z.val.val, z.property, z.val.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (∑' z : ↥(closedBall (0 : ℂ) r ∩ φ ⁻¹' {w}),
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (r / ‖(z : ℂ)‖))) = ∑' z : ↥S_sub, g (z : Z) :=
    e.tsum_eq fun z : ↥S_sub ↦ g (z : Z)
  rw [h1, tsum_subtype S_sub g]
  refine tsum_congr fun z ↦ ?_
  dsimp only [radialCountClosedBall, g, r]
  by_cases hz : z ∈ S_sub
  · rw [indicator_of_mem hz]
    split_ifs with hmem
    · rfl
    · exact absurd hz hmem
  · rw [indicator_of_notMem hz]
    split_ifs with hmem
    · exact absurd hmem hz
    · rfl

private lemma monotone_radialCountClosedBall (φ : ℂ → ℂ) (w : ℂ) :
    Monotone (radialCountClosedBall φ w) := fun m n hmn ↦ by
  classical
  refine tsum_le_tsum fun z ↦ ?_
  dsimp only [radialCountClosedBall]
  by_cases hm : (z : ℂ) ∈ closedBall (0 : ℂ) (1 - 1 / ((m : ℝ) + 2))
  · have hn : (z : ℂ) ∈ closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) :=
      closedBall_subset_closedBall (radialSeq_mono hmn) hm
    rw [ite_eq_left hm, ite_eq_left hn]
    rcases eq_or_lt_of_le (norm_nonneg (z : ℂ)) with h0 | hzpos
    · simp [← h0]
    · exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (Real.log_le_log (div_pos (radialSeq_pos m) hzpos)
          (div_le_div_of_nonneg_right (radialSeq_mono hmn) hzpos.le)))
  · rw [ite_eq_right hm]
    exact zero_le

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ≥0∞}
    {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_radialCountClosedBall (φ : ℂ → ℂ) (w : ℂ) :
    Tendsto (radialCountClosedBall φ w) atTop (𝓝 (nevanlinnaCountingFunction φ w)) := by
  classical
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let Z := ↥(ball (0 : ℂ) 1 ∩ φ ⁻¹' {w})
  let g_lim : Z → ℝ≥0∞ := fun z ↦
    (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
      ENNReal.ofReal (Real.log (1 / ‖(z : ℂ)‖))
  let g_n : ℕ → Z → ℝ≥0∞ := fun n z ↦
    if (z : ℂ) ∈ closedBall (0 : ℂ) (rSeq n) then
      (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
        ENNReal.ofReal (Real.log (rSeq n / ‖(z : ℂ)‖))
    else 0
  have hg_le : ∀ n z, g_n n z ≤ g_lim z := fun n z ↦ by
    dsimp only [g_n, g_lim]
    split_ifs with hmem
    · rcases eq_or_lt_of_le (norm_nonneg (z : ℂ)) with h0 | hzpos
      · simp [← h0]
      · exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (Real.log_le_log (div_pos (radialSeq_pos n) hzpos)
            (div_le_div_of_nonneg_right (radialSeq_lt_one n).le hzpos.le)))
    · exact zero_le
  have hB_le : ∀ n, radialCountClosedBall φ w n ≤ nevanlinnaCountingFunction φ w := fun n ↦
    tsum_le_tsum fun z ↦ hg_le n z
  have hg_tend : ∀ z : Z, Tendsto (fun n ↦ g_n n z) atTop (𝓝 (g_lim z)) := fun z ↦ by
    have hz1 : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.property.1
    obtain ⟨N, hN⟩ := (tendsto_radialSeq_nhdsLT.mono_right nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds hz1) |>.exists_forall_of_atTop
    have hev : ∀ᶠ n in atTop, g_n n z =
        (analyticOrderNatAt (fun u ↦ φ u - w) z : ℝ≥0∞) *
          ENNReal.ofReal (Real.log (rSeq n / ‖(z : ℂ)‖)) :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ by
        dsimp only [g_n]; exact ite_eq_left (mem_closedBall_zero_iff.mpr (hN n hn).le)⟩
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.natCast_ne_top _))
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    rcases eq_or_lt_of_le (norm_nonneg (z : ℂ)) with h0 | hzpos
    · simp [← h0]
    · exact (Real.continuousAt_log (div_pos one_pos hzpos).ne').tendsto.comp
        ((tendsto_radialSeq_nhdsLT.mono_right nhdsWithin_le_nhds).div_const _)
  have hsup_eq : nevanlinnaCountingFunction φ w = ⨆ n, radialCountClosedBall φ w n := by
    refine le_antisymm ?_ (iSup_le hB_le)
    rw [nevanlinnaCountingFunction_def, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hsum_tend : Tendsto (fun n ↦ ∑ z ∈ s, g_n n z) atTop (𝓝 (∑ z ∈ s, g_lim z)) :=
      tendsto_finset_sum_ennreal s fun z _ ↦ hg_tend z
    refine le_of_tendsto hsum_tend (Eventually.of_forall fun n ↦ ?_)
    exact (sum_le_tsum (f := g_n n) s).trans (le_iSup (radialCountClosedBall φ w) n)
  rw [hsup_eq]
  exact tendsto_atTop_iSup (monotone_radialCountClosedBall φ w)

/-- **Fatou upper bound** (in `ℝ≥0∞`, valid without extra integrability):
$$\int_{\mathbb{T}} \log^+ \frac{1}{|h_w(\varphi^*(\zeta))|}\,\mathrm{d}\sigma(\zeta)
  + N_\varphi(w)
  \le \log \left|\frac{1 - \bar w \varphi(0)}{w - \varphi(0)}\right|.$$ -/
theorem lintegral_log_inv_mobius_add_nevanlinnaCountingFunction_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖(w - innerRadialMap φ ζ) /
        (1 - starRingEnd ℂ w * innerRadialMap φ ζ)‖)) ∂unitCircleMeasure +
      nevanlinnaCountingFunction φ w ≤
      ENNReal.ofReal (Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖) := by
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let h : ℂ → ℂ := fun u ↦ (w - u) / (1 - starRingEnd ℂ w * u)
  let φ₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator φ
  have hφ₀_meas : Measurable φ₀ := by
    classical
    have hm := hφ.continuousOn.measurable_piecewise (g := 0) continuousOn_const
      isOpen_ball.measurableSet
    rwa [piecewise_eq_indicator] at hm
  let F' : ℕ → ℂ → ℝ≥0∞ := fun n ζ ↦ ENNReal.ofReal (Real.log (1 / ‖h (φ₀ ((rSeq n : ℂ) * ζ))‖))
  have hF'_meas : ∀ n : ℕ, Measurable (F' n) := fun n ↦ by
    have h1 : Measurable (fun ζ : ℂ ↦ φ₀ ((rSeq n : ℂ) * ζ)) :=
      hφ₀_meas.comp (measurable_const.mul measurable_id)
    have h2 : Measurable (fun ζ : ℂ ↦ h (φ₀ ((rSeq n : ℂ) * ζ))) :=
      (measurable_const.sub h1).div (measurable_const.sub (measurable_const.mul h1))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_const.div h2.norm))
  let F_lim : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (Real.log (1 / ‖h (innerRadialMap φ ζ)‖))
  let A : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ζ, F' n ζ ∂unitCircleMeasure
  let B : ℕ → ℝ≥0∞ := radialCountClosedBall φ w
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖)
  have hid : ∀ n : ℕ, A n + B n = C := fun n ↦ by
    have hcongr : A n = ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖h (φ ((rSeq n : ℂ) * ζ))‖))
        ∂unitCircleMeasure := by
      refine lintegral_congr_ae (ae_mem_unitCircleSet.mono fun ζ hζ ↦ ?_)
      have hmem : (rSeq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
          mem_unitCircleSet_iff.mp hζ, mul_one]
        exact radialSeq_lt_one n
      dsimp only [F', φ₀]
      rw [indicator_of_mem hmem]
    dsimp only [B]
    rw [hcongr, ← radialCountClosedBall_eq_tsum φ w n]
    exact lintegral_log_inv_mobius_add_tsum_closedBall_eq hφ hmaps hw hw0
      (radialSeq_pos n) (radialSeq_lt_one n)
  have hbh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ :=
    ⟨hφ, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le⟩
  have hliminf_le : ∫⁻ ζ, F_lim ζ ∂unitCircleMeasure ≤ Filter.liminf A atTop := by
    have hae_le : ∀ᵐ ζ ∂unitCircleMeasure,
        F_lim ζ ≤ Filter.liminf (fun n ↦ F' n ζ) atTop := by
      filter_upwards [ae_mem_unitCircleSet, ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh]
        with ζ hζ htend
      by_cases hw_eq : innerRadialMap φ ζ = w
      · dsimp only [F_lim]
        simp [h, hw_eq]
      · have hnorm_le : ‖innerRadialMap φ ζ‖ ≤ 1 :=
          norm_innerRadialMap_le zero_le_one
            (fun z hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le) ζ
        have hden : 1 - starRingEnd ℂ w * innerRadialMap φ ζ ≠ 0 :=
          one_sub_star_mul_ne_zero' hw (mem_closedBall_zero_iff.mpr hnorm_le)
        have hlim_ne : h (innerRadialMap φ ζ) ≠ 0 :=
          div_ne_zero (sub_ne_zero.mpr (Ne.symm hw_eq)) hden
        have hcont_h : ContinuousAt h (innerRadialMap φ ζ) :=
          (continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden
        have hcont_inv : ContinuousAt (fun u : ℂ ↦ (‖h u‖)⁻¹) (innerRadialMap φ ζ) :=
          ContinuousAt.inv₀ hcont_h.norm (norm_ne_zero_iff.mpr hlim_ne)
        have hcont_log : ContinuousAt Real.log (‖h (innerRadialMap φ ζ)‖⁻¹) :=
          Real.continuousAt_log (inv_ne_zero (norm_ne_zero_iff.mpr hlim_ne))
        have hcont_F : ContinuousAt (fun u : ℂ ↦ ENNReal.ofReal (Real.log (1 / ‖h u‖)))
            (innerRadialMap φ ζ) := by
          simp_rw [one_div]
          exact ENNReal.continuous_ofReal.continuousAt.comp
            (hcont_log.comp (f := fun u ↦ (‖h u‖)⁻¹) hcont_inv)
        have hseq_tend : Tendsto (fun n ↦ F' n ζ) atTop (𝓝 (F_lim ζ)) := by
          have hφ_seq : Tendsto (fun n ↦ φ₀ ((rSeq n : ℂ) * ζ)) atTop
              (𝓝 (innerRadialMap φ ζ)) := by
            refine (htend.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ ?_
            have hmem : (rSeq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
                mem_unitCircleSet_iff.mp hζ, mul_one]
              exact radialSeq_lt_one n
            dsimp only [Function.comp_apply, φ₀]
            rw [indicator_of_mem hmem]
          exact hcont_F.tendsto.comp hφ_seq
        exact hseq_tend.liminf_eq.ge
    exact (lintegral_mono_ae hae_le).trans (lintegral_liminf_le hF'_meas)
  have hB_tend : Tendsto B atTop (𝓝 (nevanlinnaCountingFunction φ w)) :=
    tendsto_radialCountClosedBall φ w
  have hstep : ∀ m : ℕ, ∫⁻ ζ, F_lim ζ ∂unitCircleMeasure + B m ≤ C := fun m ↦ by
    have hBm_le_C : B m ≤ C := le_add_self.trans (hid m).le
    have hBm_ne : B m ≠ ⊤ := (hBm_le_C.trans_lt ENNReal.ofReal_lt_top).ne
    have hev : ∀ᶠ n in atTop, A n ≤ C - B m := by
      refine eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
      have hBm_le : B m ≤ B n := monotone_radialCountClosedBall φ w hn
      have hsum_le : A n + B m ≤ C := (add_le_add_right hBm_le (A n)).trans (hid n).le
      by_contra! hgt
      have hlt : C < A n + B m := by
        simpa only [tsub_add_cancel_of_le hBm_le_C] using ENNReal.add_lt_add_right hBm_ne hgt
      exact hlt.not_ge hsum_le
    have hlim_le_sub : Filter.liminf A atTop ≤ C - B m :=
      Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn1, hn2⟩ := (hb.and hev).exists
        exact hn1.trans hn2
    calc ∫⁻ ζ, F_lim ζ ∂unitCircleMeasure + B m
        ≤ Filter.liminf A atTop + B m := add_le_add hliminf_le le_rfl
      _ ≤ (C - B m) + B m := add_le_add hlim_le_sub le_rfl
      _ = C := tsub_add_cancel_of_le hBm_le_C
  exact le_of_tendsto (tendsto_const_nhds.add hB_tend) (Eventually.of_forall hstep)

/-- **Littlewood's inequality** (in `ℝ≥0∞`):
$$N_\varphi(w) \le \log \left|\frac{1 - \bar w \varphi(0)}{w - \varphi(0)}\right|$$
for any holomorphic self-map `φ` of `ball (0 : ℂ) 1` and `w ∈ ball (0 : ℂ) 1` with `w ≠ φ 0`. -/
theorem nevanlinnaCountingFunction_le_log {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    nevanlinnaCountingFunction φ w ≤
      ENNReal.ofReal (Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖) :=
  le_add_self.trans (lintegral_log_inv_mobius_add_nevanlinnaCountingFunction_le hφ hmaps hw hw0)

/-- `nevanlinnaCountingFunction φ w` is finite whenever `w ∈ ball (0 : ℂ) 1` and `w ≠ φ 0`. -/
theorem nevanlinnaCountingFunction_lt_top {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    nevanlinnaCountingFunction φ w < ⊤ :=
  (nevanlinnaCountingFunction_le_log hφ hmaps hw hw0).trans_lt ENNReal.ofReal_lt_top

/-- **Littlewood's inequality** (in `ℝ`):
$$N_\varphi(w) \le \log \left|\frac{1 - \bar w \varphi(0)}{w - \varphi(0)}\right|.$$ -/
theorem nevanlinnaCountingFunction_toReal_le_log {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    (nevanlinnaCountingFunction φ w).toReal ≤
      Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖ :=
  ENNReal.toReal_le_of_le_ofReal
    (by
      have h := log_inv_mobiusDiff_nonneg hw
        (ball_subset_closedBall (hmaps (mem_ball_self zero_lt_one)))
      rwa [one_div, ← norm_inv, inv_div] at h)
    (nevanlinnaCountingFunction_le_log hφ hmaps hw hw0)

/-- **Littlewood's inequality** when `φ 0 = 0`:
$N_\varphi(w) \le \log (1 / \|w\|)$ for `w ∈ ball (0 : ℂ) 1` with `w ≠ 0`. -/
theorem nevanlinnaCountingFunction_toReal_le_log_of_apply_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : φ 0 = 0)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    (nevanlinnaCountingFunction φ w).toReal ≤ Real.log (1 / ‖w‖) := by
  have h := nevanlinnaCountingFunction_toReal_le_log hφ hmaps hw (h0.symm ▸ hw0)
  simpa only [h0, mul_zero, sub_zero, norm_div, norm_one] using h

private lemma unitCircleParam_injOn_Ioc : InjOn unitCircleParam (Ioc 0 (2 * π)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  rw [unitCircleParam_def, unitCircleParam_def, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((θ₁ - θ₂ : ℝ) : ℂ) * I = ((2 * π * (k : ℝ) : ℝ) : ℂ) * I := by
    have h1 : I * (θ₁ : ℂ) - I * (θ₂ : ℂ) = ↑k * (2 * ↑π * I) := sub_eq_of_eq_add' hk
    calc ((θ₁ - θ₂ : ℝ) : ℂ) * I = I * (θ₁ : ℂ) - I * (θ₂ : ℂ) := by push_cast; ring
      _ = ↑k * (2 * ↑π * I) := h1
      _ = ((2 * π * (k : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
  have hk_real : θ₁ - θ₂ = 2 * π * (k : ℝ) := by
    have h2 := mul_right_cancel₀ I_ne_zero hk'
    exact_mod_cast h2
  have hlt : -(2 * π) < 2 * π * (k : ℝ) ∧ 2 * π * (k : ℝ) < 2 * π := by
    rw [← hk_real]
    constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hk0 : k = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hneg | hpos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith [Real.pi_pos]
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk_real
  exact hk_real

private lemma nullSingletonClass_unitCircleMeasure : NullSingletonClass unitCircleMeasure :=
  ⟨fun ζ₀ ↦ by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam (measurableSet_singleton ζ₀),
      Measure.restrict_apply (measurable_unitCircleParam (measurableSet_singleton ζ₀))]
    have hsub : (unitCircleParam ⁻¹' {ζ₀} ∩ Ioc 0 (2 * π)).Subsingleton := by
      intro θ₁ h₁ θ₂ h₂
      exact unitCircleParam_injOn_Ioc h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)
    rw [hsub.measure_zero volume, mul_zero]⟩

/-- For any holomorphic self-map `φ` of `ball (0 : ℂ) 1` and `w ∈ ball (0 : ℂ) 1` with `w ≠ φ 0`,
the radial boundary map `innerRadialMap φ` takes the value `w` at most on a set of
`unitCircleMeasure`-measure zero. -/
theorem ae_innerRadialMap_ne {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    ∀ᵐ ζ ∂unitCircleMeasure, innerRadialMap φ ζ ≠ w := by
  have _ : NullSingletonClass unitCircleMeasure := nullSingletonClass_unitCircleMeasure
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let h : ℂ → ℂ := fun u ↦ (w - u) / (1 - starRingEnd ℂ w * u)
  let Bad : Set ℂ := ⋃ n : ℕ, {ζ ∈ unitCircleSet | φ ((rSeq n : ℂ) * ζ) = w}
  have hBad_cnt : Bad.Countable := by
    refine countable_iUnion fun n ↦ ?_
    let s : Set ℂ := {ζ ∈ unitCircleSet | φ ((rSeq n : ℂ) * ζ) = w}
    have hfin := finite_closedBall_preimage_singleton hφ hw0 (radialSeq_lt_one n)
    have hinj : s.InjOn (fun ζ : ℂ ↦ (rSeq n : ℂ) * ζ) := fun _ _ _ _ heq ↦
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radialSeq_pos n).ne') heq
    have himg : ((fun ζ : ℂ ↦ (rSeq n : ℂ) * ζ) '' s) ⊆
        closedBall (0 : ℂ) (rSeq n) ∩ φ ⁻¹' {w} := by
      rintro _ ⟨ζ, ⟨hζ, hφζ⟩, rfl⟩
      refine ⟨?_, hφζ⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
        mem_unitCircleSet_iff.mp hζ, mul_one]
    exact ((hfin.subset himg).of_finite_image hinj).countable
  have hBad_null : unitCircleMeasure Bad = 0 := hBad_cnt.measure_zero unitCircleMeasure
  let φ₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator φ
  have hφ₀_meas : Measurable φ₀ := by
    classical
    have hm := hφ.continuousOn.measurable_piecewise (g := 0) continuousOn_const
      isOpen_ball.measurableSet
    rwa [piecewise_eq_indicator] at hm
  let F' : ℕ → ℂ → ℝ≥0∞ := fun n ζ ↦ ENNReal.ofReal (Real.log (1 / ‖h (φ₀ ((rSeq n : ℂ) * ζ))‖))
  have hF'_meas : ∀ n : ℕ, Measurable (F' n) := fun n ↦ by
    have h1 : Measurable (fun ζ : ℂ ↦ φ₀ ((rSeq n : ℂ) * ζ)) :=
      hφ₀_meas.comp (measurable_const.mul measurable_id)
    have h2 : Measurable (fun ζ : ℂ ↦ h (φ₀ ((rSeq n : ℂ) * ζ))) :=
      (measurable_const.sub h1).div (measurable_const.sub (measurable_const.mul h1))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_const.div h2.norm))
  have hbh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ :=
    ⟨hφ, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le⟩
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖)
  have hlim_lt : ∫⁻ ζ, Filter.liminf (fun n ↦ F' n ζ) atTop ∂unitCircleMeasure ≤ C := by
    have hA_le : ∀ n : ℕ, ∫⁻ ζ, F' n ζ ∂unitCircleMeasure ≤ C := fun n ↦ by
      have hcongr : ∫⁻ ζ, F' n ζ ∂unitCircleMeasure =
          ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖h (φ ((rSeq n : ℂ) * ζ))‖))
            ∂unitCircleMeasure := by
        refine lintegral_congr_ae (ae_mem_unitCircleSet.mono fun ζ hζ ↦ ?_)
        have hmem : (rSeq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
            mem_unitCircleSet_iff.mp hζ, mul_one]
          exact radialSeq_lt_one n
        dsimp only [F', φ₀]
        rw [indicator_of_mem hmem]
      rw [hcongr]
      exact le_self_add.trans ((lintegral_log_inv_mobius_add_tsum_closedBall_eq hφ hmaps hw hw0
        (radialSeq_pos n) (radialSeq_lt_one n)).le)
    exact (lintegral_liminf_le hF'_meas).trans
      (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn1⟩ := hb.exists
        exact hn1.trans (hA_le n))
  have hlim_ae_lt : ∀ᵐ ζ ∂unitCircleMeasure, Filter.liminf (fun n ↦ F' n ζ) atTop < ⊤ :=
    ae_lt_top (Measurable.liminf hF'_meas) (hlim_lt.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_mem_unitCircleSet, compl_mem_ae_iff.mpr hBad_null,
    ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh, hlim_ae_lt]
    with ζ hζ hnotBad htend hfin heq
  have htop : Filter.liminf (fun n ↦ F' n ζ) atTop = ⊤ := by
    have hcont_h : ContinuousAt h w :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (one_sub_star_mul_ne_zero' hw (ball_subset_closedBall hw))
    have h_tend0 : Tendsto (fun n ↦ ‖h (φ₀ ((rSeq n : ℂ) * ζ))‖) atTop (𝓝 0) := by
      have hφ_seq : Tendsto (fun n ↦ φ₀ ((rSeq n : ℂ) * ζ)) atTop (𝓝 w) := by
        rw [← heq]
        refine (htend.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ ?_
        have hmem : (rSeq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
            mem_unitCircleSet_iff.mp hζ, mul_one]
          exact radialSeq_lt_one n
        dsimp only [Function.comp_apply, φ₀]
        rw [indicator_of_mem hmem]
      have hw0_norm : ‖h w‖ = 0 := by simp [h]
      have hcomp := hcont_h.norm.tendsto.comp hφ_seq
      rw [hw0_norm] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    have h_pos : ∀ n : ℕ, 0 < ‖h (φ₀ ((rSeq n : ℂ) * ζ))‖ := fun n ↦ by
      have hmem : (rSeq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
          mem_unitCircleSet_iff.mp hζ, mul_one]
        exact radialSeq_lt_one n
      have hφ_ne : φ ((rSeq n : ℂ) * ζ) ≠ w := fun heqn ↦
        hnotBad (mem_iUnion.mpr ⟨n, hζ, heqn⟩)
      dsimp only [φ₀]
      rw [indicator_of_mem hmem]
      exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr (Ne.symm hφ_ne))
        (one_sub_star_mul_ne_zero' hw (ball_subset_closedBall (hmaps hmem))))
    have h_inv : Tendsto (fun n ↦ (‖h (φ₀ ((rSeq n : ℂ) * ζ))‖)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tend0
          (Eventually.of_forall h_pos))
    have h_log : Tendsto (fun n ↦ Real.log (1 / ‖h (φ₀ ((rSeq n : ℂ) * ζ))‖)) atTop atTop := by
      refine (Real.tendsto_log_atTop.comp h_inv).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [one_div]
    exact (ENNReal.tendsto_ofReal_atTop.comp h_log).liminf_eq
  exact hfin.ne htop

/-- Integrability of
`ζ ↦ Real.log ‖(w - innerRadialMap φ ζ) / (1 - starRingEnd ℂ w * innerRadialMap φ ζ)‖`
against `unitCircleMeasure` for `w ∈ ball (0 : ℂ) 1` with `w ≠ φ 0`. -/
theorem integrable_log_mobius_innerRadialMap {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    Integrable (fun ζ ↦ Real.log ‖(w - innerRadialMap φ ζ) /
        (1 - starRingEnd ℂ w * innerRadialMap φ ζ)‖) unitCircleMeasure := by
  let h : ℂ → ℂ := fun u ↦ (w - u) / (1 - starRingEnd ℂ w * u)
  have hmeas : Measurable (fun ζ ↦ Real.log ‖h (innerRadialMap φ ζ)‖) := by
    have h1 := measurable_innerRadialMap hφ.continuousOn
    have h2 : Measurable (fun ζ ↦ h (innerRadialMap φ ζ)) :=
      (measurable_const.sub h1).div (measurable_const.sub (measurable_const.mul h1))
    exact Real.measurable_log.comp h2.norm
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hae : (fun ζ ↦ ‖Real.log ‖h (innerRadialMap φ ζ)‖‖ₑ) =ᵐ[unitCircleMeasure]
      fun ζ ↦ ENNReal.ofReal (Real.log (1 / ‖h (innerRadialMap φ ζ)‖)) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ _
    have hnorm_le : ‖innerRadialMap φ ζ‖ ≤ 1 :=
      norm_innerRadialMap_le zero_le_one
        (fun z hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le) ζ
    have hle1 : ‖h (innerRadialMap φ ζ)‖ ≤ 1 :=
      norm_mobiusDiff_le_one hw (mem_closedBall_zero_iff.mpr hnorm_le)
    rcases eq_or_lt_of_le (norm_nonneg (h (innerRadialMap φ ζ))) with h0 | hpos
    · simp [← h0]
    · have hlog_le0 : Real.log ‖h (innerRadialMap φ ζ)‖ ≤ 0 := Real.log_nonpos hpos.le hle1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos hlog_le0, ← Real.log_inv, ← one_div]
  rw [HasFiniteIntegral, lintegral_congr_ae hae]
  exact (le_self_add.trans
    (lintegral_log_inv_mobius_add_nevanlinnaCountingFunction_le hφ hmaps hw hw0)).trans_lt
    ENNReal.ofReal_lt_top

/-- **Real-valued Fatou upper bound**:
$$N_\varphi(w) \le \int_{\mathbb{T}}
  \log \left|\frac{w - \varphi^*(\zeta)}{1 - \bar w \varphi^*(\zeta)}\right|
  \,\mathrm{d}\sigma(\zeta)
  + \log \left|\frac{1 - \bar w \varphi(0)}{w - \varphi(0)}\right|.$$ -/
theorem nevanlinnaCountingFunction_toReal_le_integral_add_log {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ φ 0) :
    (nevanlinnaCountingFunction φ w).toReal ≤
      ∫ ζ, Real.log ‖(w - innerRadialMap φ ζ) /
          (1 - starRingEnd ℂ w * innerRadialMap φ ζ)‖ ∂unitCircleMeasure +
        Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖ := by
  let h : ℂ → ℂ := fun u ↦ (w - u) / (1 - starRingEnd ℂ w * u)
  have hint := integrable_log_mobius_innerRadialMap hφ hmaps hw hw0
  have hint_neg0 : Integrable (fun ζ ↦ -Real.log ‖h (innerRadialMap φ ζ)‖) unitCircleMeasure :=
    hint.neg
  have hint_neg : Integrable (fun ζ ↦ Real.log (1 / ‖h (innerRadialMap φ ζ)‖))
      unitCircleMeasure := by
    simpa only [one_div, Real.log_inv] using hint_neg0
  have hnn : ∀ᵐ ζ ∂unitCircleMeasure, 0 ≤ Real.log (1 / ‖h (innerRadialMap φ ζ)‖) :=
    ae_mem_unitCircleSet.mono fun ζ _ ↦ log_inv_mobiusDiff_nonneg hw
      (mem_closedBall_zero_iff.mpr (norm_innerRadialMap_le zero_le_one
        (fun z hz ↦ (mem_ball_zero_iff.mp (hmaps hz)).le) ζ))
  have hlin : ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖h (innerRadialMap φ ζ)‖)) ∂unitCircleMeasure =
      ENNReal.ofReal (∫ ζ, Real.log (1 / ‖h (innerRadialMap φ ζ)‖) ∂unitCircleMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal hint_neg hnn).symm
  have hfatou := lintegral_log_inv_mobius_add_nevanlinnaCountingFunction_le hφ hmaps hw hw0
  rw [hlin, ← ENNReal.ofReal_toReal (nevanlinnaCountingFunction_lt_top hφ hmaps hw hw0).ne,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hnn) ENNReal.toReal_nonneg] at hfatou
  have hrhs_nn : 0 ≤ Real.log ‖(1 - starRingEnd ℂ w * φ 0) / (w - φ 0)‖ := by
    have h0 := log_inv_mobiusDiff_nonneg hw
      (ball_subset_closedBall (hmaps (mem_ball_self zero_lt_one)))
    rwa [one_div, ← norm_inv, inv_div] at h0
  have hle := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hfatou
  have hint_eq : ∫ ζ, Real.log (1 / ‖h (innerRadialMap φ ζ)‖) ∂unitCircleMeasure =
      - ∫ ζ, Real.log ‖h (innerRadialMap φ ζ)‖ ∂unitCircleMeasure := by
    simp_rw [one_div, Real.log_inv, integral_neg]
  rw [hint_eq] at hle
  linarith

end NevanlinnaCounting

/-! ### 2. $H^2$ Change-of-Variables Formula and Boundary $L^2$ Norm -/

namespace DiskHardySpace

private lemma ae_ne_const_diskAreaMeasure (a : ℂ) : ∀ᵐ w ∂diskAreaMeasure, w ≠ a := by
  rw [ae_iff, diskAreaMeasure_def, _root_.smul_apply, smul_eq_mul,
    show {w : ℂ | ¬w ≠ a} = {a} from by ext w; simp]
  have h0 : volume.restrict (ball (0 : ℂ) 1) {a} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) (zero_le)
  rw [h0, mul_zero]

/-- Integrability of `w ↦ ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal` against
`diskAreaMeasure` for `g : DiskHardySpace 2` and any holomorphic self-map `φ` of `ball 0 1`. -/
theorem integrable_deriv_sq_mul_nevanlinnaCountingFunction_toReal {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (g : DiskHardySpace 2) :
    Integrable (fun w ↦ ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal)
      diskAreaMeasure := by
  let f : DiskHardySpace 2 := compOp 2 hφ hmaps g
  have hmeas_N : Measurable (nevanlinnaCountingFunction φ) :=
    measurable_nevanlinnaCountingFunction hφ
  have hmeas_fn : AEStronglyMeasurable
      (fun w ↦ ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal) diskAreaMeasure :=
    (((measurable_deriv g).norm.pow_const 2).mul hmeas_N.ennreal_toReal).aestronglyMeasurable
  refine ⟨hmeas_fn, ?_⟩
  have hae_enorm : (fun w ↦ ‖‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal‖ₑ)
      =ᵐ[diskAreaMeasure]
      fun w ↦ ‖deriv g w‖ₑ ^ 2 * classicalCountingFunction φ w := by
    filter_upwards [ae_mem_ball_diskAreaMeasure, ae_ne_const_diskAreaMeasure (φ 0),
      nevanlinnaCountingFunction_eq_classicalCountingFunction_ae hφ] with w hwB hw0 hae_eq
    have hlt := nevanlinnaCountingFunction_lt_top hφ hmaps hwB hw0
    have hnn : 0 ≤ ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal :=
      mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    rw [Real.eNorm_of_nonneg hnn, ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _) 2, ENNReal.ofReal_toReal hlt.ne, hae_eq]
  rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm]
  simp_rw [classicalCountingFunction_def]
  rw [← lintegral_diskAreaMeasure_comp_enorm_deriv_sq_mul_eq hφ hmaps
    (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal (Real.log (1 / ‖z‖)))
    ((measurable_deriv g).eNorm.pow_const 2)]
  have hae_lp : (fun z ↦ ‖deriv g (φ z)‖ₑ ^ 2 * ‖deriv φ z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.log (1 / ‖z‖))) =ᵐ[diskAreaMeasure]
      fun z ↦ ‖‖f z‖ ^ ((2 : ℝ) - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖)‖ₑ := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hzB
    have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z] g ∘ φ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzB) fun u hu ↦
        compOp_apply_of_mem 2 hφ hmaps g hu
    have hder : deriv f z = deriv g (φ z) * deriv φ z := by
      rw [hev.deriv_eq]
      exact deriv_comp z (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hzB)))
        (hφ.differentiableAt (isOpen_ball.mem_nhds hzB))
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hzpos
      · simp [← h0]
      · exact Real.log_nonneg ((one_le_div hzpos).mpr (mem_ball_zero_iff.mp hzB).le)
    have hpow0 : ‖f z‖ ^ ((2 : ℝ) - 2) = 1 := by rw [sub_self, Real.rpow_zero]
    rw [hpow0, one_mul, hder, norm_mul, mul_pow,
      Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hlog_nn),
      ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2,
      ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ofReal_norm]
  rw [lintegral_congr_ae hae_lp]
  exact (integrable_littlewoodPaley f).hasFiniteIntegral

/-- **$H^2$ change-of-variables formula**: for any holomorphic self-map `φ` of `ball (0 : ℂ) 1`
and `g : DiskHardySpace 2`,
$$\|C_\varphi g\|_{H^2}^2 = |g(\varphi(0))|^2
  + 2 \int_{\mathbb{D}} |g'(w)|^2 N_\varphi(w)\,\mathrm{d}A(w).$$ -/
theorem norm_compOp_sq_eq_nevanlinnaCountingFunction {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (g : DiskHardySpace 2) :
    ‖compOp 2 hφ hmaps g‖ ^ 2 = ‖g (φ 0)‖ ^ 2 +
      2 * ∫ w, ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal ∂diskAreaMeasure := by
  let f : DiskHardySpace 2 := compOp 2 hφ hmaps g
  have hlp := norm_rpow_eq_littlewoodPaley (p := 2) f
  rw [Real.rpow_two, Real.rpow_two, show ((2 : ℝ) ^ 2 / 2 : ℝ) = 2 by norm_num,
    compOp_apply_of_mem 2 hφ hmaps g (mem_ball_self zero_lt_one)] at hlp
  have hlp_int : Integrable (fun z ↦ ‖f z‖ ^ ((2 : ℝ) - 2) * ‖deriv f z‖ ^ 2 *
      Real.log (1 / ‖z‖)) diskAreaMeasure := integrable_littlewoodPaley f
  have hlp_nn : ∀ᵐ z ∂diskAreaMeasure,
      0 ≤ ‖f z‖ ^ ((2 : ℝ) - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hzB
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hzpos
      · simp [← h0]
      · exact Real.log_nonneg ((one_le_div hzpos).mpr (mem_ball_zero_iff.mp hzB).le)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) hlog_nn
  have hlin_f : ENNReal.ofReal (∫ z, ‖f z‖ ^ ((2 : ℝ) - 2) * ‖deriv f z‖ ^ 2 *
        Real.log (1 / ‖z‖) ∂diskAreaMeasure) =
      ∫⁻ z, ‖deriv g (φ z)‖ₑ ^ 2 * ‖deriv φ z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.log (1 / ‖z‖)) ∂diskAreaMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hlp_int hlp_nn]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hzB ↦ ?_)
    have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z] g ∘ φ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzB) fun u hu ↦
        compOp_apply_of_mem 2 hφ hmaps g hu
    have hder : deriv f z = deriv g (φ z) * deriv φ z := by
      rw [hev.deriv_eq]
      exact deriv_comp z (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hzB)))
        (hφ.differentiableAt (isOpen_ball.mem_nhds hzB))
    have hpow0 : ‖f z‖ ^ ((2 : ℝ) - 2) = 1 := by rw [sub_self, Real.rpow_zero]
    dsimp only
    rw [hpow0, one_mul, hder, norm_mul, mul_pow,
      ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2,
      ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ofReal_norm]
  have hrhs_int := integrable_deriv_sq_mul_nevanlinnaCountingFunction_toReal hφ hmaps g
  have hrhs_nn : ∀ᵐ w ∂diskAreaMeasure,
      0 ≤ ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction φ w).toReal :=
    Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hlin_w : ENNReal.ofReal (∫ w, ‖deriv g w‖ ^ 2 *
        (nevanlinnaCountingFunction φ w).toReal ∂diskAreaMeasure) =
      ∫⁻ w, ‖deriv g w‖ₑ ^ 2 * classicalCountingFunction φ w ∂diskAreaMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure, ae_ne_const_diskAreaMeasure (φ 0),
      nevanlinnaCountingFunction_eq_classicalCountingFunction_ae hφ] with w hwB hw0 hae_eq
    have hlt := nevanlinnaCountingFunction_lt_top hφ hmaps hwB hw0
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
      ENNReal.ofReal_toReal hlt.ne, hae_eq]
  have hcov := lintegral_diskAreaMeasure_comp_enorm_deriv_sq_mul_eq hφ hmaps
    (by fun_prop : Measurable fun z : ℂ ↦ ENNReal.ofReal (Real.log (1 / ‖z‖)))
    ((measurable_deriv g).eNorm.pow_const 2)
  have heq_ofReal : ENNReal.ofReal (∫ z, ‖f z‖ ^ ((2 : ℝ) - 2) * ‖deriv f z‖ ^ 2 *
        Real.log (1 / ‖z‖) ∂diskAreaMeasure) =
      ENNReal.ofReal (∫ w, ‖deriv g w‖ ^ 2 *
        (nevanlinnaCountingFunction φ w).toReal ∂diskAreaMeasure) := by
    rw [hlin_f, hlin_w]; exact hcov
  have hint_eq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hlp_nn)
    (integral_nonneg_of_ae hrhs_nn)).mp heq_ofReal
  rw [hlp, hint_eq]

/-- For a bounded `f : DiskHardySpace 2`, `ζ ↦ ‖innerRadialMap f ζ‖ ^ 2` is integrable
with respect to `Complex.unitCircleMeasure`. -/
theorem integrable_norm_sq_innerRadialMap (f : DiskHardySpace 2) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    Integrable (fun ζ ↦ ‖innerRadialMap f ζ‖ ^ 2) unitCircleMeasure := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 (mem_ball_self zero_lt_one))
  have hmeas : Measurable (fun ζ ↦ ‖innerRadialMap f ζ‖ ^ 2) :=
    ((measurable_innerRadialMap f.continuousOn).norm).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C ^ 2)
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_innerRadialMap_le hC0 hC ζ) 2

/-- **Boundary $L^2(\mathbb{T})$ norm formula**: for every bounded `f : DiskHardySpace 2`,
$$\|f\|_{H^2}^2 = \int_{\mathbb{T}} |f^*(\zeta)|^2\,\mathrm{d}\sigma(\zeta).$$ -/
theorem norm_sq_eq_integral_innerRadialMap_unitCircleMeasure (f : DiskHardySpace 2) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖f‖ ^ 2 = ∫ ζ, ‖innerRadialMap f ζ‖ ^ 2 ∂unitCircleMeasure := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 (mem_ball_self zero_lt_one))
  let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hmean_tend : Tendsto (fun n ↦ radialMean 2 f (rSeq n)) atTop (𝓝 (‖f‖ ^ 2)) := by
    rw [← Real.rpow_two]
    exact ((tendsto_radialMean f).comp tendsto_radialSeq_nhdsLT).congr fun _ ↦ rfl
  have hmean_eq : ∀ n : ℕ, radialMean 2 f (rSeq n) =
      ∫ ζ, ‖f ((rSeq n : ℂ) * ζ)‖ ^ 2 ∂unitCircleMeasure := fun n ↦ by
    rw [radialMean_eq_intervalIntegral, integral_unitCircleMeasure_eq, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [unitCircleParam_def, Real.rpow_two]
  have hbh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f := ⟨f.differentiableOn, C, hC0, hC⟩
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (fun ζ ↦ ‖f ((rSeq n : ℂ) * ζ)‖ ^ 2)
      unitCircleMeasure := fun n ↦ by
    have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖f ((rSeq n : ℂ) * ζ)‖ ^ 2) unitCircleSet :=
      ((f.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun ζ hζ ↦ by
        change (rSeq n : ℂ) * ζ ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
          mem_unitCircleSet_iff.mp hζ, mul_one]
        exact radialSeq_lt_one n).norm).pow 2
    have hm : AEStronglyMeasurable (fun ζ ↦ ‖f ((rSeq n : ℂ) * ζ)‖ ^ 2)
        (unitCircleMeasure.restrict unitCircleSet) :=
      hcont.aestronglyMeasurable measurableSet_unitCircleSet
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_unitCircleSet] at hm
  have hF_bd : ∀ n : ℕ, ∀ᵐ ζ ∂unitCircleMeasure, ‖‖f ((rSeq n : ℂ) * ζ)‖ ^ 2‖ ≤ C ^ 2 :=
    fun n ↦ ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) (hC _ ?_) 2
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le,
        mem_unitCircleSet_iff.mp hζ, mul_one]
      exact radialSeq_lt_one n
  have hF_lim : ∀ᵐ ζ ∂unitCircleMeasure,
      Tendsto (fun n ↦ ‖f ((rSeq n : ℂ) * ζ)‖ ^ 2) atTop
        (𝓝 (‖innerRadialMap f ζ‖ ^ 2)) :=
    (ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh).mono fun ζ htend ↦
      ((htend.comp tendsto_radialSeq_nhdsLT).norm).pow 2
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ C ^ 2)
    hF_meas (integrable_const (C ^ 2)) hF_bd hF_lim
  simp_rw [← hmean_eq] at hdct
  exact tendsto_nhds_unique hmean_tend hdct

end DiskHardySpace

end Complex

/-! ### 3. Shapiro's Measure Lemma and the Littlewood–Paley Radial Measure -/

namespace MeasureTheory

/-- **Shapiro's Measure Lemma** (`lintegral` form): for any finite measure `μ` on `ℝ` supported on
`Set.Ico 0 1` with `1 ∈ μ.support` and any `0 < r < 1`, there exists `γ ∈ Set.Ioo (0 : ℝ) 1` such
that for every nonnegative function `g : ℝ → ℝ≥0∞` monotone on `[0, 1)`,
$$\int_{[0, r)} g\,\mathrm{d}\mu \le \gamma \int_{[0, 1)} g\,\mathrm{d}\mu.$$ -/
theorem lintegral_shapiro_measure_lemma {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp_zero : μ (Set.Ico 0 1)ᶜ = 0) (h1 : (1 : ℝ) ∈ μ.support)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : ℝ → ℝ≥0∞, MonotoneOn g (Set.Ico 0 1) →
      ∫⁻ x in Set.Ico 0 r, g x ∂μ ≤ ENNReal.ofReal γ * ∫⁻ x in Set.Ico 0 1, g x ∂μ := by
  have hb_pos_open : 0 < μ (Set.Ioo r 2) :=
    (Measure.mem_support_iff_forall (μ := μ) 1).mp h1 (Set.Ioo r 2)
      (isOpen_Ioo.mem_nhds ⟨hr1, by norm_num⟩)
  have hb_le : μ (Set.Ioo r 2) ≤ μ (Set.Ico r 1) := by
    have hsub1 : Set.Ioo r 2 ∩ Set.Ico 0 1 = Set.Ioo r 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, h4⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨hr0.le.trans h1.le, h2⟩⟩⟩
    have hdecomp : μ (Set.Ioo r 2) = μ (Set.Ioo r 2 ∩ Set.Ico 0 1) := by
      have hadd := measure_inter_add_sdiff (s := Set.Ioo r 2) (t := Set.Ico 0 1)
        (μ := μ) measurableSet_Ico
      have hdiff0 : μ (Set.Ioo r 2 \ Set.Ico 0 1) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hsupp_zero
      rw [hdiff0, add_zero] at hadd
      exact hadd.symm
    rw [hdecomp, hsub1]
    exact measure_mono Set.Ioo_subset_Ico_self
  have hb_pos_enn : 0 < μ (Set.Ico r 1) := lt_of_lt_of_le hb_pos_open hb_le
  let a : ℝ := μ.real (Set.Ico 0 r)
  let b : ℝ := μ.real (Set.Ico r 1)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 < b := ENNReal.toReal_pos hb_pos_enn.ne' (measure_ne_top μ _)
  have hab_pos : 0 < a + b := by linarith
  let γ : ℝ := (a + b / 2) / (a + b)
  refine ⟨γ, ⟨div_pos (by linarith) hab_pos, (div_lt_one hab_pos).mpr (by linarith)⟩,
    fun g hg_mono ↦ ?_⟩
  have hdiv : Set.Ico (0 : ℝ) 1 = Set.Ico 0 r ∪ Set.Ico r 1 :=
    (Set.Ico_union_Ico_eq_Ico hr0.le hr1.le).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) r) (Set.Ico r 1) := Set.Ico_disjoint_Ico_same
  have hsplit : ∫⁻ x in Set.Ico 0 1, g x ∂μ =
      ∫⁻ x in Set.Ico 0 r, g x ∂μ + ∫⁻ x in Set.Ico r 1, g x ∂μ := by
    rw [hdiv]
    exact lintegral_union measurableSet_Ico hdisj
  let L₁ : ℝ≥0∞ := ∫⁻ x in Set.Ico 0 r, g x ∂μ
  let L₂ : ℝ≥0∞ := ∫⁻ x in Set.Ico r 1, g x ∂μ
  have hL₁_le : L₁ ≤ ENNReal.ofReal a * g r := by
    have hbound : ∫⁻ x in Set.Ico 0 r, g x ∂μ ≤ ∫⁻ _ in Set.Ico 0 r, g r ∂μ :=
      setLIntegral_mono' measurableSet_Ico fun x hx ↦
        hg_mono ⟨hx.1, hx.2.trans hr1⟩ ⟨hr0.le, hr1⟩ hx.2.le
    refine hbound.trans_eq ?_
    rw [setLIntegral_const, mul_comm, show ENNReal.ofReal a = μ (Set.Ico 0 r) from
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hL₂_ge : ENNReal.ofReal b * g r ≤ L₂ := by
    have hbound : ∫⁻ _ in Set.Ico r 1, g r ∂μ ≤ ∫⁻ x in Set.Ico r 1, g x ∂μ :=
      setLIntegral_mono' measurableSet_Ico fun x hx ↦
        hg_mono ⟨hr0.le, hr1⟩ ⟨hr0.le.trans hx.1, hx.2⟩ hx.1
    refine Eq.trans_le ?_ hbound
    rw [setLIntegral_const, mul_comm, show ENNReal.ofReal b = μ (Set.Ico r 1) from
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hcross : ENNReal.ofReal b * L₁ ≤ ENNReal.ofReal a * L₂ := by
    by_cases ha_zero : a = 0
    · have hμ0 : μ (Set.Ico 0 r) = 0 := by
        by_contra hne
        exact (ENNReal.toReal_pos hne (measure_ne_top μ _)).ne' ha_zero
      have hL₁_0 : L₁ = 0 := by
        dsimp only [L₁]; rw [Measure.restrict_eq_zero.mpr hμ0, lintegral_zero_measure]
      rw [hL₁_0, mul_zero]
      exact zero_le
    · calc ENNReal.ofReal b * L₁
          ≤ ENNReal.ofReal b * (ENNReal.ofReal a * g r) := mul_le_mul_right hL₁_le _
        _ = ENNReal.ofReal a * (ENNReal.ofReal b * g r) := by ring
        _ ≤ ENNReal.ofReal a * L₂ := mul_le_mul_right hL₂_ge _
  have htot : ENNReal.ofReal (a + b) * L₁ ≤ ENNReal.ofReal a * (L₁ + L₂) := by
    rw [ENNReal.ofReal_add ha0 hb0.le, add_mul, mul_add]
    exact add_le_add_right hcross (ENNReal.ofReal a * L₁)
  have hratio : L₁ ≤ ENNReal.ofReal (a / (a + b)) * (L₁ + L₂) := by
    have hne0 : ENNReal.ofReal (a + b) ≠ 0 := (ENNReal.ofReal_pos.mpr hab_pos).ne'
    have hne_top : ENNReal.ofReal (a + b) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc L₁ = (ENNReal.ofReal (a + b))⁻¹ * (ENNReal.ofReal (a + b) * L₁) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]
      _ ≤ (ENNReal.ofReal (a + b))⁻¹ * (ENNReal.ofReal a * (L₁ + L₂)) :=
          mul_le_mul_right htot _
      _ = ((ENNReal.ofReal (a + b))⁻¹ * ENNReal.ofReal a) * (L₁ + L₂) := by ring
      _ = ENNReal.ofReal (a / (a + b)) * (L₁ + L₂) := by
          rw [← ENNReal.ofReal_inv_of_pos hab_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hab_pos.le),
            div_eq_inv_mul]
  rw [hsplit]
  refine hratio.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact div_le_div_of_nonneg_right (by linarith) hab_pos.le

/-- **Shapiro's Measure Lemma** (Bochner integral form): for any finite measure `μ` on `ℝ`
supported on `Set.Ico 0 1` with `1 ∈ μ.support` and any `0 < r < 1`, there exists
`γ ∈ Set.Ioo (0 : ℝ) 1` such that for every nonnegative integrable `g : ℝ → ℝ` monotone on `[0, 1)`,
$$\int_{[0, r)} g\,\mathrm{d}\mu \le \gamma \int_{[0, 1)} g\,\mathrm{d}\mu.$$ -/
theorem shapiro_measure_lemma {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp_zero : μ (Set.Ico 0 1)ᶜ = 0) (h1 : (1 : ℝ) ∈ μ.support)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : ℝ → ℝ, (∀ x ∈ Set.Ico 0 1, 0 ≤ g x) →
      MonotoneOn g (Set.Ico 0 1) → IntegrableOn g (Set.Ico 0 1) μ →
      ∫ x in Set.Ico 0 r, g x ∂μ ≤ γ * ∫ x in Set.Ico 0 1, g x ∂μ := by
  obtain ⟨γ, hγ, hlin⟩ := lintegral_shapiro_measure_lemma hsupp_zero h1 hr0 hr1
  refine ⟨γ, hγ, fun g hg_nn hg_mono hg_int ↦ ?_⟩
  have hmono_enn : MonotoneOn (fun x ↦ ENNReal.ofReal (g x)) (Set.Ico 0 1) :=
    fun x hx y hy hxy ↦ ENNReal.ofReal_le_ofReal (hg_mono hx hy hxy)
  have h1_enn := hlin (fun x ↦ ENNReal.ofReal (g x)) hmono_enn
  have hsub : Set.Ico (0 : ℝ) r ⊆ Set.Ico 0 1 := Set.Ico_subset_Ico_right hr1.le
  have hg_int_r : IntegrableOn g (Set.Ico 0 r) μ := hg_int.mono_set hsub
  have hnn_r : ∀ᵐ x ∂(μ.restrict (Set.Ico 0 r)), 0 ≤ g x :=
    ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ hg_nn x (hsub hx)
  have hnn_1 : ∀ᵐ x ∂(μ.restrict (Set.Ico 0 1)), 0 ≤ g x :=
    ae_restrict_of_forall_mem measurableSet_Ico hg_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int_r hnn_r,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hnn_1,
    ← ENNReal.ofReal_mul hγ.1.le] at h1_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ.1.le (integral_nonneg_of_ae hnn_1))).mp h1_enn

/-- The Littlewood–Paley radial measure `2 t log(1/t) dt` restricted to `[0, 1)`. -/
def littlewoodPaleyRadialMeasure : Measure ℝ :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).withDensity
    (fun t ↦ ENNReal.ofReal (2 * t * Real.log (1 / t)))

/-- Definitional expansion of `MeasureTheory.littlewoodPaleyRadialMeasure`. -/
theorem littlewoodPaleyRadialMeasure_def :
    littlewoodPaleyRadialMeasure =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal (2 * t * Real.log (1 / t))) :=
  rfl

/-- `littlewoodPaleyRadialMeasure` is a finite Borel measure on `ℝ`. -/
instance isFiniteMeasure_littlewoodPaleyRadialMeasure :
    IsFiniteMeasure littlewoodPaleyRadialMeasure := by
  refine isFiniteMeasure_withDensity ?_
  have hle : ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (2 * t * Real.log (1 / t)) ≤
      ∫⁻ _ in Set.Ico (0 : ℝ) 1, (2 : ℝ≥0∞) := by
    refine setLIntegral_mono' measurableSet_Ico fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · have hlog : Real.log (1 / t) ≤ 1 / t :=
        (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)).trans (by linarith)
      have hmul : 2 * t * Real.log (1 / t) ≤ 2 := by
        calc 2 * t * Real.log (1 / t) ≤ 2 * t * (1 / t) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 2 := by field_simp [ht0.ne']
      exact (ENNReal.ofReal_le_ofReal hmul).trans (by norm_num)
  refine (hle.trans_lt ?_).ne
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
  norm_num

/-- `littlewoodPaleyRadialMeasure` vanishes outside `Set.Ico 0 1`. -/
theorem littlewoodPaleyRadialMeasure_compl_Ico_eq_zero :
    littlewoodPaleyRadialMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [littlewoodPaleyRadialMeasure_def, withDensity_apply _ measurableSet_Ico.compl,
    Measure.restrict_restrict measurableSet_Ico.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The endpoint `1` lies in the topological support of `littlewoodPaleyRadialMeasure`. -/
theorem one_mem_support_littlewoodPaleyRadialMeasure :
    (1 : ℝ) ∈ littlewoodPaleyRadialMeasure.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨δ, hδ0, hδU⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min δ (1 / 2)
  have hε0 : 0 < ε := lt_min hδ0 (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  let J : Set ℝ := Set.Ioo (1 - ε) (1 - ε / 2)
  have hJ_sub_U : J ⊆ U := fun t ht ↦ hδU (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left δ (1 / 2)])
  have hJ_sub_Ico : J ⊆ Set.Ico (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let c : ℝ := 2 * (1 - ε) * Real.log (1 / (1 - ε / 2))
  have hc0 : 0 < c := by
    have h1 : 0 < 1 - ε := by linarith
    have h2 : 1 < 1 / (1 - ε / 2) := (one_lt_div (by linarith)).mpr (by linarith)
    exact mul_pos (by positivity) (Real.log_pos h2)
  have hJ_pos : 0 < littlewoodPaleyRadialMeasure J := by
    rw [littlewoodPaleyRadialMeasure_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hJ_sub_Ico]
    have hlo : ∫⁻ _ in J, ENNReal.ofReal c ∂volume ≤
        ∫⁻ t in J, ENNReal.ofReal (2 * t * Real.log (1 / t)) ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hlog_ge : Real.log (1 / (1 - ε / 2)) ≤ Real.log (1 / t) :=
        Real.log_le_log (one_div_pos.mpr (by linarith))
          (one_div_le_one_div_of_le ht0 ht.2.le)
      have hlog_pos : 0 ≤ Real.log (1 / (1 - ε / 2)) :=
        (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))).le
      calc c = 2 * (1 - ε) * Real.log (1 / (1 - ε / 2)) := rfl
        _ ≤ 2 * t * Real.log (1 / (1 - ε / 2)) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) hlog_pos
        _ ≤ 2 * t * Real.log (1 / t) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    refine lt_of_lt_of_le ?_ hlo
    rw [setLIntegral_const, Real.volume_Ioo,
      show (1 - ε / 2) - (1 - ε) = ε / 2 by ring]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc0).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact hJ_pos.trans_le (measure_mono hJ_sub_U)

end MeasureTheory
