/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Schatten Trace Duality and Bochner–Schatten `L²` Norming (`1 < p < ∞`)

This module develops Bochner–Schatten `L²(μ)` trace-pairing bounds, finite-rank simple-function
trace norming in `L²(μ; S^q(K))`, and Riesz–Schatten trace representation of continuous linear
functionals on rectangular Schatten spaces `SchattenSpace ℂ E F p hp` (`1 < p < ∞`).

## Main declarations

* `TauCeti.integrable_and_norm_integral_operatorTrace_le_L2`,
  `TauCeti.norm_integral_operatorTrace_le_L2`: integrability and `L²(μ)` Cauchy–Schwarz bound for
  the pointwise Schatten trace pairing `g ↦ tr((Y g)† (F g))`.
* `TauCeti.norm_L2_schatten_le_of_trace_pairing`: finite-rank simple-function trace norming in
  `L²(μ; S^q(K))` (`1 < p < ∞`, `p.HolderConjugate q`).
* `TauCeti.norm_operatorTrace_adjoint_comp_rect_le`: rectangular Schatten–Hölder trace pairing
  bound `‖tr(W† A)‖ ≤ ‖W‖_{S^q} * ‖A‖_{S^p}` for `W, A : E →L[ℂ] F`.
* `TauCeti.exists_schatten_dual_representation`: Riesz–Schatten representation of every continuous
  linear functional `φ : StrongDual ℂ (SchattenSpace ℂ E F p hp)` (`1 < p < ∞`,
  `p.HolderConjugate q`) by an operator `W : SchattenSpace ℂ E F q hq` with `‖W‖ ≤ ‖φ‖`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Bochner–Schatten `L²` Trace Pairing and Finite-Rank Simple-Function Norming -/

section BochnerSchattenL2Duality

variable {α K : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma holderConjugate_inv_sum {p q : ℝ} (hpq : p.HolderConjugate q) :
    1 / p + 1 / q = 1 := by
  simpa only [one_div] using hpq.inv_add_inv_eq_one

/-- Continuity of the sesquilinear Schatten–Hölder trace pairing `(A, B) ↦ tr(A† B)` on
`SchattenEnd ℂ K q hq × SchattenEnd ℂ K p hp`. -/
private lemma continuous_operatorTrace_adjoint_comp {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) :
    Continuous fun P : SchattenEnd ℂ K q hq × SchattenEnd ℂ K p hp ↦
      ((adjoint P.1.toContinuousLinearMap).comp P.2.toContinuousLinearMap).operatorTrace := by
  rw [Metric.continuous_iff]
  rintro ⟨A₀, B₀⟩ ε hε
  set δ : ℝ := min 1 (ε / (‖A₀‖ + ‖B₀‖ + 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨A, B⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hA_lt : ‖A - A₀‖ < δ := by simpa [dist_eq_norm] using hdist.1
  have hB_lt : ‖B - B₀‖ < δ := by simpa [dist_eq_norm] using hdist.2
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hA_norm : ‖A‖ ≤ ‖A₀‖ + 1 := by
    have htri : ‖A‖ ≤ ‖A - A₀‖ + ‖A₀‖ := by simpa using norm_add_le (A - A₀) A₀
    linarith
  have htc (X : SchattenEnd ℂ K q hq) (Y : SchattenEnd ℂ K p hp) :
      (adjoint X.toContinuousLinearMap).comp Y.toContinuousLinearMap ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
    adjoint_comp_mem_traceClass_of_holder hp hq hpq X.mem_finiteSubmodule Y.mem_finiteSubmodule
  have hsplit_op :
      (adjoint A.toContinuousLinearMap).comp B.toContinuousLinearMap -
        (adjoint A₀.toContinuousLinearMap).comp B₀.toContinuousLinearMap =
      (adjoint A.toContinuousLinearMap).comp (B - B₀).toContinuousLinearMap +
        (adjoint (A - A₀).toContinuousLinearMap).comp B₀.toContinuousLinearMap := by
    ext v; simp [OperatorGauge.Carrier.toContinuousLinearMap_sub, sub_apply, map_sub]
  have htr_sub :
      ((adjoint A.toContinuousLinearMap).comp B.toContinuousLinearMap).operatorTrace -
        ((adjoint A₀.toContinuousLinearMap).comp B₀.toContinuousLinearMap).operatorTrace =
      ((adjoint A.toContinuousLinearMap).comp (B - B₀).toContinuousLinearMap).operatorTrace +
        ((adjoint (A - A₀).toContinuousLinearMap).comp B₀.toContinuousLinearMap).operatorTrace := by
    have h1 := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (Submodule.sub_mem _ (htc A B) (htc A₀ B₀)) (htc A₀ B₀)
    rw [sub_add_cancel] at h1
    rw [eq_sub_of_add_eq h1.symm |>.symm, hsplit_op]
    exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (htc A (B - B₀)) (htc (A - A₀) B₀)
  rw [dist_eq_norm, htr_sub]
  have hbd1 :
      ‖((adjoint A.toContinuousLinearMap).comp (B - B₀).toContinuousLinearMap).operatorTrace‖ ≤
        ‖A‖ * ‖B - B₀‖ := SchattenEnd.norm_operatorTrace_adjoint_comp_le hpq A (B - B₀)
  have hbd2 :
      ‖((adjoint (A - A₀).toContinuousLinearMap).comp B₀.toContinuousLinearMap).operatorTrace‖ ≤
        ‖A - A₀‖ * ‖B₀‖ := SchattenEnd.norm_operatorTrace_adjoint_comp_le hpq (A - A₀) B₀
  have hδ_le : δ * (‖A₀‖ + ‖B₀‖ + 1) < δ * (‖A₀‖ + ‖B₀‖ + 2) := by nlinarith
  have hδ_mul : δ * (‖A₀‖ + ‖B₀‖ + 2) ≤ ε := by
    have hle : δ ≤ ε / (‖A₀‖ + ‖B₀‖ + 2) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  calc ‖((adjoint A.toContinuousLinearMap).comp (B - B₀).toContinuousLinearMap).operatorTrace +
          ((adjoint (A - A₀).toContinuousLinearMap).comp B₀.toContinuousLinearMap).operatorTrace‖
      ≤ ‖A‖ * ‖B - B₀‖ + ‖A - A₀‖ * ‖B₀‖ := (norm_add_le _ _).trans (add_le_add hbd1 hbd2)
    _ ≤ (‖A₀‖ + 1) * δ + δ * ‖B₀‖ := by
        nlinarith [norm_nonneg A, norm_nonneg B₀, norm_nonneg (A - A₀), norm_nonneg (B - B₀)]
    _ = δ * (‖A₀‖ + ‖B₀‖ + 1) := by ring
    _ < ε := hδ_le.trans_le hδ_mul

/-- Integrability and `L²(μ)` Cauchy–Schwarz bound for the pointwise Schatten trace pairing
`g ↦ tr((Y g)† (F g))`. -/
theorem integrable_and_norm_integral_operatorTrace_le_L2 {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) {Y : α → SchattenEnd ℂ K q hq} {F : α → SchattenEnd ℂ K p hp}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun g ↦ ((adjoint (Y g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace) μ ∧
      ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
          (F g).toContinuousLinearMap).operatorTrace ∂μ‖ ≤
        (∫ g, ‖Y g‖ ^ 2 ∂μ).sqrt * (∫ g, ‖F g‖ ^ 2 ∂μ).sqrt := by
  have hpair_meas : AEStronglyMeasurable
      (fun g ↦ ((adjoint (Y g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace) μ :=
    (continuous_operatorTrace_adjoint_comp hp hq hpq).comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.prodMk hF.aestronglyMeasurable)
  have hY_norm : MemLp (fun g ↦ ‖Y g‖) 2 μ := hY.norm
  have hF_norm : MemLp (fun g ↦ ‖F g‖) 2 μ := hF.norm
  have hprod_int : Integrable (fun g ↦ ‖Y g‖ * ‖F g‖) μ := hY_norm.integrable_mul hF_norm
  have hpt (g : α) :
      ‖((adjoint (Y g).toContinuousLinearMap).comp (F g).toContinuousLinearMap).operatorTrace‖ ≤
        ‖Y g‖ * ‖F g‖ :=
    SchattenEnd.norm_operatorTrace_adjoint_comp_le hpq (Y g) (F g)
  have htr_int : Integrable (fun g ↦ ((adjoint (Y g).toContinuousLinearMap).comp
      (F g).toContinuousLinearMap).operatorTrace) μ :=
    hprod_int.mono' hpair_meas (.of_forall hpt)
  refine ⟨htr_int, (norm_integral_le_integral_norm _).trans ((integral_mono htr_int.norm hprod_int
    hpt).trans ?_)⟩
  have hY2_int : Integrable (fun g ↦ ‖Y g‖ ^ 2) μ := hY.integrable_norm_pow two_ne_zero
  have hF2_int : Integrable (fun g ↦ ‖F g‖ ^ 2) μ := hF.integrable_norm_pow two_ne_zero
  set a := (∫ g, ‖Y g‖ ^ 2 ∂μ).sqrt
  set b := (∫ g, ‖F g‖ ^ 2 ∂μ).sqrt
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = ∫ g, ‖Y g‖ ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb_sq : b ^ 2 = ∫ g, ‖F g‖ ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hquad (t : ℝ) (ht : 0 < t) :
      ∫ g, ‖Y g‖ * ‖F g‖ ∂μ ≤ (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by
    have hrhs_int : Integrable (fun g ↦ (t * ‖Y g‖ ^ 2 + t⁻¹ * ‖F g‖ ^ 2) / 2) μ :=
      ((hY2_int.const_mul t).add (hF2_int.const_mul t⁻¹)).div_const 2
    have hle := integral_mono hprod_int hrhs_int fun g ↦ by
      rw [le_div_iff₀ two_pos]
      have hdiv : 2 * t * (‖Y g‖ * ‖F g‖) ≤ t ^ 2 * ‖Y g‖ ^ 2 + ‖F g‖ ^ 2 := by
        linarith [sq_nonneg (t * ‖Y g‖ - ‖F g‖)]
      have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 ht.le)
      calc ‖Y g‖ * ‖F g‖ * 2
          = t⁻¹ * (2 * t * (‖Y g‖ * ‖F g‖)) := by field_simp [ht.ne']
        _ ≤ t⁻¹ * (t ^ 2 * ‖Y g‖ ^ 2 + ‖F g‖ ^ 2) := hmul
        _ = t * ‖Y g‖ ^ 2 + t⁻¹ * ‖F g‖ ^ 2 := by field_simp [ht.ne']
    rw [integral_div, integral_add (hY2_int.const_mul t) (hF2_int.const_mul t⁻¹),
      integral_const_mul, integral_const_mul, ← ha_sq, ← hb_sq] at hle
    exact hle
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hq := hquad ((b ^ 2 + 1) / (2 * ε)) (by positivity)
    rw [← ha0, zero_pow two_ne_zero, mul_zero, zero_add] at hq
    refine hq.trans ?_
    have hrew : ((b ^ 2 + 1) / (2 * ε))⁻¹ * b ^ 2 / 2 = ε * (b ^ 2 / (b ^ 2 + 1)) := by
      field_simp [hε.ne', show b ^ 2 + 1 ≠ 0 by positivity]
    rw [hrew]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  · rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · rw [← hb0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hq := hquad ((2 * ε) / (a ^ 2 + 1)) (by positivity)
      rw [← hb0, zero_pow two_ne_zero, mul_zero, add_zero] at hq
      refine hq.trans ?_
      have hrew : (2 * ε / (a ^ 2 + 1)) * a ^ 2 / 2 = ε * (a ^ 2 / (a ^ 2 + 1)) := by
        field_simp [show a ^ 2 + 1 ≠ 0 by positivity]
      rw [hrew]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
    · refine (hquad (b / a) (div_pos hb_pos ha_pos)).trans_eq ?_
      field_simp [ha_pos.ne', hb_pos.ne']
      ring

/-- Upper bound on the `L²(μ)` trace pairing `‖∫ g, tr((Y g)† (F g)) ∂μ‖` in `L²(μ; S^p(K))`. -/
theorem norm_integral_operatorTrace_le_L2 {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) {Y : α → SchattenEnd ℂ K q hq} {F : α → SchattenEnd ℂ K p hp}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace ∂μ‖ ≤
      (∫ g, ‖Y g‖ ^ 2 ∂μ).sqrt * (∫ g, ‖F g‖ ^ 2 ∂μ).sqrt :=
  (integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq hY hF).2

private lemma eLpNorm_two_eq_ofReal_sqrt_integral {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (∫ g, ‖f g‖ ^ 2 ∂μ).sqrt := by
  have hint : Integrable (fun g ↦ ‖f g‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  refine lintegral_congr fun g ↦ ?_
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [CompleteSpace K] in
private lemma finiteRankSimpleFuncs_sum_apply' {ι : Type*} (s : Finset ι)
    (g : ι → finiteRankSimpleFuncs μ K) (x : α) :
    (∑ i ∈ s, g i).val x = ∑ i ∈ s, (g i).val x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).val x + (∑ i ∈ s, g i).val x = _
    rw [ih]

/-- **Finite-rank simple-function trace norming in `L²(μ; S^q(K))`
(`thm:gr-schatten-trace-duality`).**
Let `1 < p < ∞` with `p.HolderConjugate q`. If `Y ∈ L²(μ; S^q(K))` satisfies
`‖∫ g, tr((Y g)† (F.1 g)) ∂μ‖ ≤ M * (∫ g, ‖F.1 g‖_{S^p}^2 ∂μ).sqrt` for every finite-rank
integrable simple function `F : finiteRankSimpleFuncs μ K`, then `(∫ g, ‖Y g‖^2 ∂μ).sqrt ≤ M`
whenever `0 ≤ M`. -/
theorem norm_L2_schatten_le_of_trace_pairing {p q : ℝ} (hpq : p.HolderConjugate q)
    {Y : α → SchattenEnd ℂ K q hpq.symm.lt.le} (hY : MemLp Y 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ F : finiteRankSimpleFuncs μ K,
      ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp (F.val g)).operatorTrace ∂μ‖ ≤
        M * (∫ g, ((OperatorIdealFamily.schatten ℂ p hpq.lt.le).gauge
          (F.val g)).toReal ^ 2 ∂μ).sqrt) :
    (∫ g, ‖Y g‖ ^ 2 ∂μ).sqrt ≤ M := by
  classical
  have hp : 1 ≤ p := hpq.lt.le
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hpq_inv : 1 / p + 1 / q = 1 := holderConjugate_inv_sum hpq
  have hLHS : ENNReal.ofReal (∫ g, ‖Y g‖ ^ 2 ∂μ).sqrt ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_two_eq_ofReal_sqrt_integral hY]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε4_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 4 :=
      ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
    obtain ⟨g₁, hg₁_err, hg₁_mem⟩ :=
      hY.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top hε4_pos.ne'
    have hg₁_finSupp : g₁.FinMeasSupp μ :=
      (SimpleFunc.memLp_iff_finMeasSupp ENNReal.ofNat_ne_top).1 hg₁_mem
    let S₁ : Finset (SchattenEnd ℂ K q hq) := g₁.range.filter (· ≠ 0)
    let δ_val (X : SchattenEnd ℂ K q hq) : ℝ :=
      ((ε : ℝ) / 4) / ((S₁.card + 1 : ℕ) * ((μ (g₁ ⁻¹' {X})).toReal.sqrt + 1))
    have hδ_pos (X : SchattenEnd ℂ K q hq) : 0 < δ_val X := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      positivity
    have happrox (X : SchattenEnd ℂ K q hq) :
        ∃ R : SchattenEnd ℂ K q hq,
          Module.Finite ℂ (LinearMap.range (R.toContinuousLinearMap : K →ₗ[ℂ] K)) ∧
          (X ∈ S₁ → ‖X - R‖ < δ_val X) ∧ (X = 0 → R = 0) := by
      by_cases hX : X ∈ S₁
      · obtain ⟨R, hR_fin, hR_lt⟩ := X.exists_finiteRank_norm_sub_lt (hδ_pos X)
        exact ⟨R, hR_fin, fun _ ↦ hR_lt, fun h0 ↦ absurd h0 (Finset.mem_filter.1 hX).2⟩
      · exact ⟨0, by
          rw [show LinearMap.range
            (((0 : SchattenEnd ℂ K q hq).toContinuousLinearMap) : K →ₗ[ℂ] K) = ⊥ by simp]
          infer_instance, fun h ↦ absurd h hX, fun _ ↦ rfl⟩
    choose approxR happroxR_fin happroxR_err happroxR_zero using happrox
    let g₀ : SimpleFunc α (SchattenEnd ℂ K q hq) := g₁.map approxR
    have hg₀_finSupp : g₀.FinMeasSupp μ := by
      rw [SimpleFunc.finMeasSupp_iff_support]
      refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_)
        (SimpleFunc.finMeasSupp_iff_support.1 hg₁_finSupp)
      by_contra hx1
      have h1 : g₁ x = 0 := not_not.1 hx1
      apply hx
      rw [SimpleFunc.map_apply, h1, happroxR_zero 0 rfl]
    have hg₀_mem : MemLp g₀ 2 μ :=
      (SimpleFunc.memLp_iff_finMeasSupp ENNReal.ofNat_ne_top).2 hg₀_finSupp
    have hg₁_sub_g₀ : eLpNorm (⇑g₁ - ⇑g₀) 2 μ ≤ (ε : ℝ≥0∞) / 4 := by
      have hpw_sub (x : α) : g₁ x - g₀ x =
          ∑ X ∈ S₁, (g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X) x := by
        rw [SimpleFunc.map_apply]
        by_cases h0 : g₁ x = 0
        · rw [h0, happroxR_zero 0 rfl, sub_self]; symm
          exact Finset.sum_eq_zero fun X hX ↦ Set.indicator_of_notMem
            (show x ∉ g₁ ⁻¹' {X} from fun h ↦
              (Finset.mem_filter.1 hX).2 (by have : g₁ x = X := h; rw [← this, h0])) _
        · rw [Finset.sum_eq_single (g₁ x)]
          · rw [Set.indicator_of_mem (show x ∈ g₁ ⁻¹' {g₁ x} from rfl)]
          · intro X _ hXne
            exact Set.indicator_of_notMem (show x ∉ g₁ ⁻¹' {X} from fun h ↦ hXne h.symm) _
          · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨g₁.mem_range_self x, h0⟩)).elim
      have hfun_eq : (⇑g₁ - ⇑g₀ : α → SchattenEnd ℂ K q hq) =
          ∑ X ∈ S₁, (g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X) := by
        funext x
        exact (Pi.sub_apply _ _ x).trans ((hpw_sub x).trans (Finset.sum_apply x S₁ _).symm)
      rw [hfun_eq]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      calc ∑ X ∈ S₁, eLpNorm ((g₁ ⁻¹' {X}).indicator (fun _ ↦ X - approxR X)) 2 μ
          = ∑ X ∈ S₁, ‖X - approxR X‖ₑ * μ (g₁ ⁻¹' {X}) ^ (1 / (2 : ℝ)) := by
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [eLpNorm_indicator_const (g₁.measurableSet_fiber X).nullMeasurableSet
              two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
        _ ≤ ∑ X ∈ S₁, ENNReal.ofReal (((ε : ℝ) / 4) / (S₁.card + 1 : ℕ)) := by
            refine Finset.sum_le_sum fun X hX ↦ ?_
            have hm_fin : μ (g₁ ⁻¹' {X}) < ∞ :=
              hg₁_finSupp.meas_preimage_singleton_ne_zero (Finset.mem_filter.1 hX).2
            have hm_eq : μ (g₁ ⁻¹' {X}) ^ (1 / (2 : ℝ)) =
                ENNReal.ofReal (μ (g₁ ⁻¹' {X})).toReal.sqrt := by
              rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                (by positivity), ENNReal.ofReal_toReal hm_fin.ne]
            rw [← ofReal_norm, hm_eq, ← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have herr := (happroxR_err X hX).le
            have hle1 : ‖X - approxR X‖ * (μ (g₁ ⁻¹' {X})).toReal.sqrt ≤
                δ_val X * (μ (g₁ ⁻¹' {X})).toReal.sqrt :=
              mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg _)
            refine hle1.trans ?_
            dsimp only [δ_val]
            have hden_pos : (0 : ℝ) < (μ (g₁ ⁻¹' {X})).toReal.sqrt + 1 := by positivity
            calc ((ε : ℝ) / 4) / ((S₁.card + 1 : ℕ) * ((μ (g₁ ⁻¹' {X})).toReal.sqrt + 1)) *
                    (μ (g₁ ⁻¹' {X})).toReal.sqrt
                = (((ε : ℝ) / 4) / (S₁.card + 1 : ℕ)) *
                    ((μ (g₁ ⁻¹' {X})).toReal.sqrt / ((μ (g₁ ⁻¹' {X})).toReal.sqrt + 1)) := by
                  field_simp [hden_pos.ne']
              _ ≤ (((ε : ℝ) / 4) / (S₁.card + 1 : ℕ)) * 1 :=
                  mul_le_mul_of_nonneg_left ((div_le_one hden_pos).2 (by linarith)) (by positivity)
              _ = _ := mul_one _
        _ ≤ (ε : ℝ≥0∞) / 4 := by
            have hε_nn : (0 : ℝ) ≤ (ε : ℝ) := NNReal.coe_nonneg ε
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (S₁.card : ℝ) * ((ε : ℝ) / 4 / (S₁.card + 1 : ℕ))
                = ((ε : ℝ) / 4) * ((S₁.card : ℝ) / ((S₁.card : ℝ) + 1)) := by
                  push_cast; ring
              _ ≤ ((ε : ℝ) / 4) * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
              _ = (ε : ℝ) / 4 := mul_one _
    have hY_sub_g₀ : eLpNorm (Y - ⇑g₀) 2 μ ≤ (ε : ℝ≥0∞) / 2 := by
      have hsplit : (Y - ⇑g₀ : α → SchattenEnd ℂ K q hq) = (Y - ⇑g₁) + (⇑g₁ - ⇑g₀) := by
        funext x; simp only [Pi.sub_apply, Pi.add_apply, sub_add_sub_cancel]
      rw [hsplit]
      calc eLpNorm ((Y - ⇑g₁) + (⇑g₁ - ⇑g₀)) 2 μ
          ≤ eLpNorm (Y - ⇑g₁) 2 μ + eLpNorm (⇑g₁ - ⇑g₀) 2 μ := eLpNorm_add_le one_le_two
        _ ≤ (ε : ℝ≥0∞) / 4 + (ε : ℝ≥0∞) / 4 := add_le_add hg₁_err.le hg₁_sub_g₀
        _ = (ε : ℝ≥0∞) / 2 := by
            have h4 : (ε : ℝ≥0∞) / 4 = ((ε : ℝ≥0∞) / 2) / 2 := by
              rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, div_eq_mul_inv,
                div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                mul_assoc]
            rw [h4, ENNReal.add_halves]
    have hg₀_bound : eLpNorm g₀ 2 μ ≤ ENNReal.ofReal M + eLpNorm (Y - ⇑g₀) 2 μ := by
      set S_norm : ℝ := (∫ g, ‖g₀ g‖ ^ 2 ∂μ).sqrt
      have hS_enn : eLpNorm g₀ 2 μ = ENNReal.ofReal S_norm :=
        eLpNorm_two_eq_ofReal_sqrt_integral hg₀_mem
      rcases eq_or_lt_of_le (show 0 ≤ S_norm from Real.sqrt_nonneg _) with hS0 | hS_pos
      · rw [hS_enn, ← hS0, ENNReal.ofReal_zero]; exact bot_le
      let S₀ : Finset (SchattenEnd ℂ K q hq) :=
        g₀.range.filter fun B ↦ B ≠ 0 ∧ 0 < μ (g₀ ⁻¹' {B})
      have hB_props (B : SchattenEnd ℂ K q hq) (hB : B ∈ S₀) :
          MeasurableSet (g₀ ⁻¹' {B}) ∧ μ (g₀ ⁻¹' {B}) < ∞ ∧ 0 < μ (g₀ ⁻¹' {B}) ∧
            Module.Finite ℂ (LinearMap.range (B.toContinuousLinearMap : K →ₗ[ℂ] K)) := by
        have hB' := Finset.mem_filter.1 hB
        obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 hB'.1
        exact ⟨g₀.measurableSet_fiber B, hg₀_finSupp.meas_preimage_singleton_ne_zero hB'.2.1,
          hB'.2.2, by rw [← hx, SimpleFunc.map_apply]; exact happroxR_fin (g₁ x)⟩
      have hS_sq : S_norm ^ 2 = ∑ B ∈ S₀, ‖B‖ ^ 2 * (μ (g₀ ⁻¹' {B})).toReal := by
        dsimp only [S_norm]
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        have hnull : μ (⋃ B ∈ g₀.range.filter (fun B ↦ B ≠ 0 ∧ μ (g₀ ⁻¹' {B}) = 0),
            g₀ ⁻¹' {B}) = 0 :=
          (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun B hB ↦
            (Finset.mem_filter.1 hB).2.2
        have hae : (fun g ↦ ‖g₀ g‖ ^ 2) =ᵐ[μ]
            fun g ↦ ∑ B ∈ S₀, (g₀ ⁻¹' {B}).indicator (fun _ ↦ ‖B‖ ^ 2) g := by
          rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null (fun g hg ↦ ?_) hnull
          by_cases h0 : g₀ g = 0
          · exfalso; apply hg; rw [h0, norm_zero, zero_pow two_ne_zero]; symm
            exact Finset.sum_eq_zero fun B hB ↦ Set.indicator_of_notMem
              (show g ∉ g₀ ⁻¹' {B} from fun h ↦
                (Finset.mem_filter.1 hB).2.1 (by have : g₀ g = B := h; rw [← this, h0])) _
          · by_cases hpos : 0 < μ (g₀ ⁻¹' {g₀ g})
            · exfalso; apply hg
              rw [Finset.sum_eq_single (g₀ g)]
              · rw [Set.indicator_of_mem (show g ∈ g₀ ⁻¹' {g₀ g} from rfl)]
              · intro B _ hBne
                exact Set.indicator_of_notMem (show g ∉ g₀ ⁻¹' {B} from fun h ↦ hBne h.symm) _
              · intro hnot
                exact (hnot (Finset.mem_filter.2 ⟨g₀.mem_range_self g, h0, hpos⟩)).elim
            · exact Set.mem_biUnion (Finset.mem_filter.2
                ⟨g₀.mem_range_self g, h0, nonpos_iff_eq_zero.1 (not_lt.1 hpos)⟩)
                (Set.mem_singleton _)
        rw [integral_congr_ae hae, integral_finsetSum _ fun B hB ↦
          (integrable_indicator_iff (hB_props B hB).1).2
            (integrableOn_const (hs := (hB_props B hB).2.1.ne))]
        exact Finset.sum_congr rfl fun B hB ↦ by
          rw [integral_indicator (hB_props B hB).1, setIntegral_const, Measure.real_def,
            smul_eq_mul, mul_comm]
      choose A_wit hA_fin hA_gauge hA_tr using fun B : {B // B ∈ S₀} ↦
        exists_finiteRank_norming_schatten hpq.symm (hB_props B.val B.property).2.2.2
      let c_wt (B : {B // B ∈ S₀}) : ℝ := ‖B.val‖ / S_norm
      have hc_nn (B : {B // B ∈ S₀}) : 0 ≤ c_wt B := div_nonneg (norm_nonneg _) hS_pos.le
      let F_atom (B : {B // B ∈ S₀}) : finiteRankSimpleFuncs μ K :=
        ⟨(SimpleFunc.const α ((c_wt B : ℂ) • A_wit B)).restrict (g₀ ⁻¹' {B.val}),
          indicator_const_mem_finiteRankSimpleFuncs
            (hB_props B.val B.property).1 (hB_props B.val B.property).2.1
            (by
              have hfr : (A_wit B : K →ₗ[ℂ] K).HasFiniteRange :=
                LinearMap.hasFiniteRange_iff_range.2 (Module.Finite.iff_fg.1 (hA_fin B))
              exact hfr.smul (c_wt B : ℂ))⟩
      let F_test : finiteRankSimpleFuncs μ K := ∑ B ∈ S₀.attach, F_atom B
      have hF_eval (g : α) : F_test.val g =
          if hmem : g₀ g ∈ S₀ then (c_wt ⟨g₀ g, hmem⟩ : ℂ) • A_wit ⟨g₀ g, hmem⟩ else 0 := by
        rw [finiteRankSimpleFuncs_sum_apply']
        by_cases hmem : g₀ g ∈ S₀
        · rw [dite_eq_left hmem, Finset.sum_eq_single ⟨g₀ g, hmem⟩]
          · rw [SimpleFunc.restrict_apply _ (hB_props _ hmem).1,
              Set.indicator_of_mem (show g ∈ g₀ ⁻¹' {g₀ g} from rfl), SimpleFunc.const_apply]
          · intro B _ hBne; rw [SimpleFunc.restrict_apply _ (hB_props B.val B.property).1]
            exact Set.indicator_of_notMem
              (show g ∉ g₀ ⁻¹' {B.val} from fun h ↦ hBne (Subtype.ext h.symm)) _
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        · rw [dite_eq_right hmem]; refine Finset.sum_eq_zero fun B _ ↦ ?_
          rw [SimpleFunc.restrict_apply _ (hB_props B.val B.property).1]
          exact Set.indicator_of_notMem
            (show g ∉ g₀ ⁻¹' {B.val} from fun h ↦
              hmem (by have : g₀ g = B.val := h; rw [this]; exact B.property)) _
      let F_car : SimpleFunc α (SchattenEnd ℂ K p hp) :=
        g₀.map fun B ↦ if hmem : B ∈ S₀ then
          (c_wt ⟨B, hmem⟩ : ℂ) • ⟨A_wit ⟨B, hmem⟩, mem_schatten_of_finiteRank p hp (hA_fin _)⟩
        else 0
      have hF_car_toCLM (g : α) : (F_car g).toContinuousLinearMap = F_test.val g := by
        rw [SimpleFunc.map_apply, hF_eval g]
        by_cases hmem : g₀ g ∈ S₀
        · rw [dite_eq_left hmem, dite_eq_left hmem]
          exact OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
        · rw [dite_eq_right hmem, dite_eq_right hmem]; rfl
      have hF_car_finSupp : F_car.FinMeasSupp μ := by
        rw [SimpleFunc.finMeasSupp_iff_support]
        refine lt_of_le_of_lt (measure_mono fun g hg ↦ ?_)
          (SimpleFunc.finMeasSupp_iff_support.1 hg₀_finSupp)
        by_contra hg0
        have h0 : g₀ g = 0 := not_not.1 hg0
        apply hg
        rw [SimpleFunc.map_apply, dite_eq_right (fun hm ↦ (Finset.mem_filter.1 hm).2.1 h0)]
      have hF_car_memLp : MemLp F_car 2 μ :=
        (SimpleFunc.memLp_iff_finMeasSupp ENNReal.ofNat_ne_top).2 hF_car_finSupp
      have hF_norm_le : (∫ g, ‖F_car g‖ ^ 2 ∂μ).sqrt ≤ 1 := by
        rw [Real.sqrt_le_one]
        have hpw_le (g : α) : ‖F_car g‖ ^ 2 ≤
            ∑ B ∈ S₀, (g₀ ⁻¹' {B}).indicator (fun _ ↦ (‖B‖ / S_norm) ^ 2) g := by
          by_cases hmem : g₀ g ∈ S₀
          · rw [Finset.sum_eq_single (g₀ g)]
            · rw [Set.indicator_of_mem (show g ∈ g₀ ⁻¹' {g₀ g} from rfl)]
              have hval : F_car g = (c_wt ⟨g₀ g, hmem⟩ : ℂ) •
                  ⟨A_wit ⟨g₀ g, hmem⟩, mem_schatten_of_finiteRank p hp (hA_fin _)⟩ := by
                rw [SimpleFunc.map_apply, dite_eq_left hmem]
              have hA_le : ‖(⟨A_wit ⟨g₀ g, hmem⟩,
                  mem_schatten_of_finiteRank p hp (hA_fin _)⟩ : SchattenEnd ℂ K p hp)‖ ≤ 1 := by
                rw [SchattenSpace.norm_def]; exact hA_gauge ⟨g₀ g, hmem⟩
              have hnorm_le : ‖F_car g‖ ≤ ‖g₀ g‖ / S_norm := by
                rw [hval, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_nn _)]
                exact mul_le_of_le_one_right (hc_nn _) hA_le
              exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            · intro B _ hBne
              exact Set.indicator_of_notMem (show g ∉ g₀ ⁻¹' {B} from fun h ↦ hBne h.symm) _
            · intro hnot; exact (hnot hmem).elim
          · have hval : F_car g = 0 := by rw [SimpleFunc.map_apply, dite_eq_right hmem]
            rw [hval, norm_zero, zero_pow two_ne_zero]
            exact Finset.sum_nonneg fun B _ ↦ by
              by_cases hgB : g ∈ g₀ ⁻¹' {B}
              · rw [Set.indicator_of_mem hgB]; exact sq_nonneg _
              · rw [Set.indicator_of_notMem hgB]
        have hrhs_int : Integrable
            (fun g ↦ ∑ B ∈ S₀, (g₀ ⁻¹' {B}).indicator (fun _ ↦ (‖B‖ / S_norm) ^ 2) g) μ :=
          integrable_finsetSum _ fun B hB ↦ (integrable_indicator_iff (hB_props B hB).1).2
            (integrableOn_const (hs := (hB_props B hB).2.1.ne))
        refine (integral_mono (hF_car_memLp.integrable_norm_pow two_ne_zero) hrhs_int
          hpw_le).trans_eq ?_
        rw [integral_finsetSum _ fun B hB ↦ (integrable_indicator_iff (hB_props B hB).1).2
          (integrableOn_const (hs := (hB_props B hB).2.1.ne))]
        have hsum_eq : (∑ B ∈ S₀, ∫ g, (g₀ ⁻¹' {B}).indicator (fun _ ↦ (‖B‖ / S_norm) ^ 2) g ∂μ) =
            (∑ B ∈ S₀, ‖B‖ ^ 2 * (μ (g₀ ⁻¹' {B})).toReal) / S_norm ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [integral_indicator (hB_props B hB).1, setIntegral_const, Measure.real_def,
            smul_eq_mul, div_pow, mul_comm, div_mul_eq_mul_div]
        rw [hsum_eq, ← hS_sq, div_self (pow_ne_zero 2 hS_pos.ne')]
      have hpair_g₀ : ∫ g, ((adjoint (g₀ g).toContinuousLinearMap).comp
          (F_car g).toContinuousLinearMap).operatorTrace ∂μ = (S_norm : ℂ) := by
        have hpw_tr (g : α) : ((adjoint (g₀ g).toContinuousLinearMap).comp
            (F_car g).toContinuousLinearMap).operatorTrace =
            ∑ B ∈ S₀, (g₀ ⁻¹' {B}).indicator (fun _ ↦ ((‖B‖ ^ 2 / S_norm : ℝ) : ℂ)) g := by
          rw [hF_car_toCLM g, hF_eval g]
          by_cases hmem : g₀ g ∈ S₀
          · rw [dite_eq_left hmem, Finset.sum_eq_single (g₀ g)]
            · rw [Set.indicator_of_mem (show g ∈ g₀ ⁻¹' {g₀ g} from rfl),
                ContinuousLinearMap.comp_smul, ContinuousLinearMap.operatorTrace_smul]
              have hcomm : ((adjoint (g₀ g).toContinuousLinearMap).comp
                  (A_wit ⟨g₀ g, hmem⟩)).operatorTrace = ((‖g₀ g‖ : ℝ) : ℂ) := by
                have h1 := congrArg star (hA_tr ⟨g₀ g, hmem⟩)
                rw [← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp, adjoint_adjoint,
                  Complex.star_def, Complex.conj_ofReal, ← SchattenSpace.norm_def] at h1
                exact h1
              rw [hcomm]; dsimp only [c_wt]; push_cast; ring
            · intro B _ hBne
              exact Set.indicator_of_notMem (show g ∉ g₀ ⁻¹' {B} from fun h ↦ hBne h.symm) _
            · intro hnot; exact (hnot hmem).elim
          · rw [dite_eq_right hmem, ContinuousLinearMap.comp_zero,
              ContinuousLinearMap.operatorTrace_zero]; symm
            exact Finset.sum_eq_zero fun B hB ↦ Set.indicator_of_notMem
              (show g ∉ g₀ ⁻¹' {B} from fun h ↦
                hmem (by have : g₀ g = B := h; rw [this]; exact hB)) _
        simp_rw [hpw_tr]
        rw [integral_finsetSum _ fun B hB ↦ (integrable_indicator_iff (hB_props B hB).1).2
          (integrableOn_const (hs := (hB_props B hB).2.1.ne))]
        have hsum_c : (∑ B ∈ S₀, ∫ g, (g₀ ⁻¹' {B}).indicator
            (fun _ ↦ ((‖B‖ ^ 2 / S_norm : ℝ) : ℂ)) g ∂μ) =
            (((∑ B ∈ S₀, ‖B‖ ^ 2 * (μ (g₀ ⁻¹' {B})).toReal) / S_norm : ℝ) : ℂ) := by
          rw [Finset.sum_div, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [integral_indicator (hB_props B hB).1, setIntegral_const, Measure.real_def,
            Complex.real_smul]; push_cast; ring
        rw [hsum_c, ← hS_sq, sq, mul_div_cancel_right₀ _ hS_pos.ne']
      obtain ⟨hInt_YF, _⟩ :=
        integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq_inv hY hF_car_memLp
      obtain ⟨hInt_g₀F, _⟩ :=
        integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq_inv hg₀_mem hF_car_memLp
      obtain ⟨_, hNorm_diffF⟩ :=
        integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq_inv (hY.sub hg₀_mem)
          hF_car_memLp
      have htc_pt (X : SchattenEnd ℂ K q hq) (Z : SchattenEnd ℂ K p hp) :
          (adjoint X.toContinuousLinearMap).comp Z.toContinuousLinearMap ∈
            ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
        adjoint_comp_mem_traceClass_of_holder hp hq hpq_inv X.mem_finiteSubmodule
          Z.mem_finiteSubmodule
      have hsub_int : ∫ g, ((adjoint (Y g - g₀ g).toContinuousLinearMap).comp
          (F_car g).toContinuousLinearMap).operatorTrace ∂μ =
          ∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
            (F_car g).toContinuousLinearMap).operatorTrace ∂μ -
          ∫ g, ((adjoint (g₀ g).toContinuousLinearMap).comp
            (F_car g).toContinuousLinearMap).operatorTrace ∂μ := by
        rw [← integral_sub hInt_YF hInt_g₀F]
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        have h1 := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
          (htc_pt (Y g - g₀ g) (F_car g)) (htc_pt (g₀ g) (F_car g))
        have hsum_op : (adjoint (Y g - g₀ g).toContinuousLinearMap).comp
              (F_car g).toContinuousLinearMap +
            (adjoint (g₀ g).toContinuousLinearMap).comp (F_car g).toContinuousLinearMap =
            (adjoint (Y g).toContinuousLinearMap).comp (F_car g).toContinuousLinearMap := by
          ext v; simp [OperatorGauge.Carrier.toContinuousLinearMap_sub, map_sub]
        rw [hsum_op] at h1
        exact eq_sub_of_add_eq h1.symm
      have hYF_bound : ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
          (F_car g).toContinuousLinearMap).operatorTrace ∂μ‖ ≤ M := by
        have hp_test := hpair F_test
        have hnorm_eq (g : α) : ‖F_car g‖ =
            ((OperatorIdealFamily.schatten ℂ p hp).gauge (F_test.val g)).toReal := by
          rw [SchattenSpace.norm_def, hF_car_toCLM g]
        simp_rw [← hnorm_eq, ← hF_car_toCLM] at hp_test
        exact hp_test.trans (mul_le_of_le_one_right hM hF_norm_le)
      have hdiff_bound : ‖∫ g, ((adjoint (Y g - g₀ g).toContinuousLinearMap).comp
          (F_car g).toContinuousLinearMap).operatorTrace ∂μ‖ ≤
          (∫ g, ‖(Y - ⇑g₀) g‖ ^ 2 ∂μ).sqrt :=
        hNorm_diffF.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hF_norm_le)
      have hS_le : S_norm ≤ M + (∫ g, ‖(Y - ⇑g₀) g‖ ^ 2 ∂μ).sqrt := by
        have h1 : S_norm = ‖(S_norm : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
        have hsplit_c : (S_norm : ℂ) =
            (∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
              (F_car g).toContinuousLinearMap).operatorTrace ∂μ) -
            (∫ g, ((adjoint (Y g - g₀ g).toContinuousLinearMap).comp
              (F_car g).toContinuousLinearMap).operatorTrace ∂μ) := by
          rw [← hpair_g₀, hsub_int, sub_sub_cancel]
        rw [h1, hsplit_c]
        exact (norm_sub_le _ _).trans (add_le_add hYF_bound hdiff_bound)
      rw [hS_enn, eLpNorm_two_eq_ofReal_sqrt_integral (hY.sub hg₀_mem),
        ← ENNReal.ofReal_add hM (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hS_le
    have hY_split : (Y : α → SchattenEnd ℂ K q hq) = ⇑g₀ + (Y - ⇑g₀) := by
      funext x; simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel]
    calc eLpNorm Y 2 μ
        = eLpNorm (⇑g₀ + (Y - ⇑g₀)) 2 μ := by rw [← hY_split]
      _ ≤ eLpNorm g₀ 2 μ + eLpNorm (Y - ⇑g₀) 2 μ := eLpNorm_add_le one_le_two
      _ ≤ (ENNReal.ofReal M + eLpNorm (Y - ⇑g₀) 2 μ) + eLpNorm (Y - ⇑g₀) 2 μ :=
          add_le_add hg₀_bound le_rfl
      _ ≤ ENNReal.ofReal M + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
          rw [add_assoc]; exact add_le_add le_rfl (add_le_add hY_sub_g₀ hY_sub_g₀)
      _ = ENNReal.ofReal M + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 hLHS

end BochnerSchattenL2Duality

/-! ### Section 2: Rectangular Schatten Riesz–Trace Duality (`1 < p < ∞`) -/

section RectangularSchattenDuality

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma toCLM_sum_schattenSpace {p : ℝ} {hp : 1 ≤ p} {ι : Type*} (s : Finset ι)
    (f : ι → SchattenSpace ℂ E F p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)

/-- Rectangular Schatten–Hölder trace pairing bound: `‖tr(W† A)‖ ≤ ‖W‖_{S^q} * ‖A‖_{S^p}` for
`W, A : E →L[ℂ] F` when `1 / p + 1 / q = 1`. -/
theorem norm_operatorTrace_adjoint_comp_rect_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) {W A : E →L[ℂ] F}
    (hW : IsSchatten q hq W) (hA : IsSchatten p hp A) :
    (adjoint W).comp A ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule ∧
      ‖((adjoint W).comp A).operatorTrace‖ ≤
        ((OperatorIdealFamily.schatten ℂ q hq).gauge W).toReal *
          ((OperatorIdealFamily.schatten ℂ p hp).gauge A).toReal := by
  have hW_adj : IsSchatten q hq (adjoint W) := by
    refine OperatorGauge.mem_finiteSubmodule.2 ?_
    rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
    simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hW
  have htc : (adjoint W).comp A ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    exact OperatorIdealFamily.comp_mem_finiteSubmodule_schatten (p := q) (q := p) (r := 1)
      hq hp le_rfl (by linarith) hW_adj hA
  refine ⟨htc, (ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm htc).trans ?_⟩
  rw [← OperatorIdealFamily.gauge_traceClass, ← OperatorIdealFamily.schatten_one,
    ← ENNReal.toReal_mul]
  have hW_lt : (OperatorIdealFamily.schatten ℂ q hq).gauge W < ∞ := by
    simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hW
  have hA_lt : (OperatorIdealFamily.schatten ℂ p hp).gauge A < ∞ := by
    simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1 hA
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hW_lt.ne hA_lt.ne) ?_
  simpa [gauge_schatten_adjoint] using
    OperatorIdealFamily.gauge_schatten_comp_le hq hp le_rfl (by linarith) (adjoint W) A

/-- **Riesz–Schatten trace representation (`thm:gr-schatten-trace-duality`).**
For `1 < p < ∞` with `p.HolderConjugate q` and any continuous linear functional
`φ : StrongDual ℂ (SchattenSpace ℂ E F p hpq.lt.le)`, there exists `W : SchattenSpace ℂ E F q`
satisfying `‖W‖ ≤ ‖φ‖` and `φ A = tr(W† A)` for every `A : SchattenSpace ℂ E F p hpq.lt.le`. -/
theorem exists_schatten_dual_representation {p q : ℝ} (hpq : p.HolderConjugate q)
    (φ : StrongDual ℂ (SchattenSpace ℂ E F p hpq.lt.le)) :
    ∃ W : SchattenSpace ℂ E F q hpq.symm.lt.le,
      ‖W‖ ≤ ‖φ‖ ∧
      ∀ A : SchattenSpace ℂ E F p hpq.lt.le,
        φ A = ((adjoint W.toContinuousLinearMap).comp A.toContinuousLinearMap).operatorTrace := by
  classical
  have hp : 1 ≤ p := hpq.lt.le
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hpq_inv : 1 / p + 1 / q = 1 := holderConjugate_inv_sum hpq
  let l_u (u : E) : StrongDual ℂ F :=
    LinearMap.mkContinuous
      { toFun v := φ (SchattenSpace.rankOne p hp u v)
        map_add' v₁ v₂ := by
          have hadd : SchattenSpace.rankOne (𝕜 := ℂ) p hp u (v₁ + v₂) =
              SchattenSpace.rankOne p hp u v₁ + SchattenSpace.rankOne p hp u v₂ := by
            ext x; simp [smul_add]
          rw [hadd, map_add]
        map_smul' c v := by
          have hsmul : SchattenSpace.rankOne (𝕜 := ℂ) p hp u (c • v) =
              c • SchattenSpace.rankOne p hp u v := by
            ext x
            simp only [SchattenSpace.toContinuousLinearMap_rankOne,
              OperatorGauge.Carrier.toContinuousLinearMap_smul, smulRight_apply, smul_apply]
            exact smul_comm _ _ _
          rw [hsmul, map_smul]; rfl }
      (‖φ‖ * ‖u‖) fun v ↦ by
        refine (φ.le_opNorm _).trans ?_
        rw [SchattenSpace.norm_rankOne, mul_assoc]
  let W₀ : E →L[ℂ] F :=
    LinearMap.mkContinuous
      { toFun u := (InnerProductSpace.toDual ℂ F).symm (l_u u)
        map_add' u₁ u₂ := by
          have hlu : l_u (u₁ + u₂) = l_u u₁ + l_u u₂ := by
            ext v
            have hadd : SchattenSpace.rankOne (𝕜 := ℂ) p hp (u₁ + u₂) v =
                SchattenSpace.rankOne p hp u₁ v + SchattenSpace.rankOne p hp u₂ v := by
              ext x; simp [add_smul]
            change φ (SchattenSpace.rankOne p hp (u₁ + u₂) v) =
              φ (SchattenSpace.rankOne p hp u₁ v) + φ (SchattenSpace.rankOne p hp u₂ v)
            rw [hadd, map_add]
          rw [hlu, map_add]
        map_smul' c u := by
          have hlu : l_u (c • u) = starRingEnd ℂ c • l_u u := by
            ext v
            have hsmul : SchattenSpace.rankOne (𝕜 := ℂ) p hp (c • u) v =
                starRingEnd ℂ c • SchattenSpace.rankOne p hp u v := by
              ext x; simp [mul_smul]
            change φ (SchattenSpace.rankOne p hp (c • u) v) =
              starRingEnd ℂ c * φ (SchattenSpace.rankOne p hp u v)
            rw [hsmul, map_smul]; rfl
          rw [hlu, map_smulₛₗ, Complex.conj_conj]; rfl }
      ‖φ‖ fun u ↦ by
        change ‖(InnerProductSpace.toDual ℂ F).symm (l_u u)‖ ≤ ‖φ‖ * ‖u‖
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg u)) _
  have hW₀_inner (u : E) (v : F) :
      ⟪W₀ u, v⟫_ℂ = φ (SchattenSpace.rankOne p hp u v) := by
    change ⟪(InnerProductSpace.toDual ℂ F).symm (l_u u), v⟫_ℂ = _
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hW₀_rankOne (u : E) (v : F) :
      φ (SchattenSpace.rankOne p hp u v) =
        ((adjoint W₀).comp
          (SchattenSpace.rankOne p hp u v).toContinuousLinearMap).operatorTrace := by
    have hclm : (adjoint W₀).comp (SchattenSpace.rankOne p hp u v).toContinuousLinearMap =
        InnerProductSpace.rankOne ℂ (adjoint W₀ v) u := by
      ext x; simp [SchattenSpace.toContinuousLinearMap_rankOne, InnerProductSpace.rankOne_apply]
    rw [hclm, ContinuousLinearMap.operatorTrace_rankOne, adjoint_inner_right, ← hW₀_inner u v]
  have hortho_bound {m : ℕ} {e : Fin m → E} {v : Fin m → F}
      (he : Orthonormal ℂ e) (hv : Orthonormal ℂ v) :
      ∑ k : Fin m, ‖⟪v k, W₀ (e k)⟫_ℂ‖ ^ q ≤ ‖φ‖ ^ q := by
    set S : ℝ := ∑ k : Fin m, ‖⟪v k, W₀ (e k)⟫_ℂ‖ ^ q
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0]; exact Real.rpow_nonneg (norm_nonneg φ) q
    let z (k : Fin m) : ℂ := φ (SchattenSpace.rankOne p hp (e k) (v k))
    have hz_norm (k : Fin m) : ‖z k‖ = ‖⟪v k, W₀ (e k)⟫_ℂ‖ := by
      dsimp only [z]; rw [← hW₀_inner, norm_inner_symm]
    let c (k : Fin m) : ℂ :=
      if z k = 0 then 0 else ((‖z k‖ ^ (q - 1) : ℝ) : ℂ) * (star (z k) / (‖z k‖ : ℂ))
    have hc_norm (k : Fin m) : ‖c k‖ = ‖z k‖ ^ (q - 1) := by
      dsimp only [c]
      by_cases h0 : z k = 0
      · rw [ite_eq_left h0, h0, norm_zero, Real.zero_rpow (sub_pos.2 hpq.symm.lt).ne']
      · rw [ite_eq_right h0, norm_mul, norm_div, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 h0), mul_one]
    have hcz (k : Fin m) : c k * z k = ((‖z k‖ ^ q : ℝ) : ℂ) := by
      dsimp only [c]
      by_cases h0 : z k = 0
      · rw [ite_eq_left h0, h0, zero_mul, norm_zero, Real.zero_rpow hq_pos.ne',
          Complex.ofReal_zero]
      · rw [ite_eq_right h0, mul_assoc, div_mul_eq_mul_div, mul_comm (star (z k)) (z k),
          Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)),
          ← Complex.ofReal_mul, ← Real.rpow_add_one (norm_ne_zero_iff.2 h0), sub_add_cancel]
    let T_test : SchattenSpace ℂ E F p hp :=
      ∑ k : Fin m, c k • SchattenSpace.rankOne p hp (e k) (v k)
    have hT_norm : ‖T_test‖ = S ^ (1 / p) := by
      rw [SchattenSpace.norm_def, toCLM_sum_schattenSpace]
      have hclm : (∑ k : Fin m,
            (c k • SchattenSpace.rankOne p hp (e k) (v k)).toContinuousLinearMap) =
          ∑ k : Fin m, c k • InnerProductSpace.rankOne ℂ (v k) (e k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [OperatorGauge.Carrier.toContinuousLinearMap_smul,
          SchattenSpace.toContinuousLinearMap_rankOne]
        ext x; simp [InnerProductSpace.rankOne_apply]
      rw [hclm, gauge_schatten_sum_rankOne p hp he hv c]
      have hsum_enn : (∑ k : Fin m, ‖c k‖ₑ ^ p) = ENNReal.ofReal S := by
        dsimp only [S]
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← ofReal_norm, hc_norm k, hz_norm k,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp_pos.le,
          ← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj]
      rw [hsum_enn, ENNReal.ofReal_rpow_of_nonneg hS_nn (one_div_nonneg.2 hp_pos.le),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hS_nn _)]
    have hφT : φ T_test = (S : ℂ) := by
      dsimp only [T_test, S]
      rw [map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, hcz k, hz_norm k]
    have hle : S ≤ ‖φ‖ * S ^ (1 / p) := by
      have h1 := φ.le_opNorm T_test
      rw [hφT, Complex.norm_real, Real.norm_of_nonneg hS_nn, hT_norm] at h1
      exact h1
    have hSp_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
    have hSq_le : S ^ (1 / q) ≤ ‖φ‖ := by
      have hdiv : S / S ^ (1 / p) ≤ ‖φ‖ := (div_le_iff₀ hSp_pos).2 (by linarith)
      have hsub : S / S ^ (1 / p) = S ^ (1 / q) := by
        nth_rw 1 [← Real.rpow_one S]
        rw [← Real.rpow_sub hS_pos, show 1 - 1 / p = 1 / q by linarith]
      rwa [hsub] at hdiv
    calc S = (S ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ ‖φ‖ ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hSq_le hq_pos.le
  have hW₀_gauge : (OperatorIdealFamily.schatten ℂ q hq).gauge W₀ ≤ ENNReal.ofReal ‖φ‖ := by
    rw [OperatorIdealFamily.gauge_schatten]
    suffices htsum : ∑' n : ℕ, (W₀.singularValue n : ℝ≥0∞) ^ q ≤ ENNReal.ofReal (‖φ‖ ^ q) by
      refine (ENNReal.rpow_le_rpow htsum (one_div_nonneg.2 hq_pos.le)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg φ) _)
          (one_div_nonneg.2 hq_pos.le),
        ← Real.rpow_mul (norm_nonneg φ), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨N, hs_sub⟩ : ∃ N : ℕ, s ⊆ Finset.range N :=
      ⟨s.sup id + 1, fun n hn ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))⟩
    refine (Finset.sum_le_sum_of_subset hs_sub).trans ?_
    have hreal_sum : ∑ n ∈ Finset.range N, (W₀.singularValue n : ℝ) ^ q ≤ ‖φ‖ ^ q := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let fn (δ : ℝ) : ℝ := ∑ n ∈ Finset.range N, max 0 ((W₀.singularValue n : ℝ) - δ) ^ q
      have hcont : Continuous fn :=
        continuous_finsetSum _ fun n _ ↦
          (continuous_const.max (continuous_const.sub continuous_id)).rpow_const
            fun _ ↦ Or.inr hq_pos.le
      have hfn0 : fn 0 = ∑ n ∈ Finset.range N, (W₀.singularValue n : ℝ) ^ q := by
        dsimp only [fn]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sub_zero, max_eq_right (NNReal.coe_nonneg _)]
      obtain ⟨δ₀, hδ₀_pos, hδ₀_close⟩ :=
        Metric.continuousAt_iff.1 hcont.continuousAt ε hε
      set δ : ℝ := δ₀ / 2
      have hδ_pos : 0 < δ := half_pos hδ₀_pos
      have hδ_close : |fn δ - fn 0| < ε := by
        have hdist : dist δ 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀_pos
        simpa [Real.dist_eq] using hδ₀_close hdist
      obtain ⟨V, _, hcomp_sv⟩ :=
        (HasMinMaxLowerBound.of_completeSpace (𝕜 := ℂ) (E := E) (F := F)
          ).exists_singularValue_le_compression W₀ N hδ_pos
      let U : Submodule ℂ F := V.map (W₀ : E →ₗ[ℂ] F)
      have : FiniteDimensional ℂ U := Module.Finite.map V (W₀ : E →ₗ[ℂ] F)
      let C_op : V →L[ℂ] U := U.orthogonalProjectionOnto.comp (W₀.comp V.subtypeL)
      have hC_comp : IsCompactOperator C_op :=
        (LinearMap.hasFiniteRange_iff_range.2 (Module.Finite.iff_fg.1
          (inferInstance : Module.Finite ℂ (LinearMap.range (C_op : V →ₗ[ℂ] U))))).isCompactOperator
      obtain ⟨ι, eV, uU, σ, _, heV, huU, hσ_pos, hσ_null, hC_sum, hC_sing⟩ :=
        hC_comp.exists_orthonormal_hasSum_rankOne
      have hι_fin : Finite ι := heV.linearIndependent.finite
      cases nonempty_fintype ι
      let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let eE : Fin (Fintype.card ι) → E := fun k ↦ (eV (eqv k) : E)
      let uF : Fin (Fintype.card ι) → F := fun k ↦ (uU (eqv k) : F)
      have heE : Orthonormal ℂ eE :=
        (V.subtypeₗᵢ.orthonormal_comp_iff.2 heV).comp eqv eqv.injective
      have huF : Orthonormal ℂ uF :=
        (U.subtypeₗᵢ.orthonormal_comp_iff.2 huU).comp eqv eqv.injective
      have hinner_eq (k : Fin (Fintype.card ι)) :
          ⟪uF k, W₀ (eE k)⟫_ℂ = (σ (eqv k) : ℂ) := by
        have hW_mem : W₀ (eE k) ∈ U := Submodule.mem_map_of_mem (eV (eqv k)).property
        have h1 : ⟪uU (eqv k), C_op (eV (eqv k))⟫_ℂ = ⟪uF k, W₀ (eE k)⟫_ℂ := by
          change ⟪uU (eqv k), U.orthogonalProjectionOnto (W₀ (eE k))⟫_ℂ = _
          rw [U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hW_mem⟩]
          rfl
        rw [← h1]
        have hCe : C_op (eV (eqv k)) = (σ (eqv k) : ℂ) • uU (eqv k) :=
          (hC_sum.mapL (ContinuousLinearMap.apply ℂ U (eV (eqv k)))).unique <| by
            convert hasSum_ite_eq (eqv k) ((σ (eqv k) : ℂ) • uU (eqv k)) with j
            by_cases hjk : j = eqv k
            · subst hjk
              rw [ContinuousLinearMap.apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
                inner_self_eq_norm_sq_to_K, heV.1 (eqv k)]
              simp
            · simp [InnerProductSpace.rankOne_apply, heV.2 hjk, hjk]
        rw [hCe, inner_smul_right, inner_self_eq_norm_sq_to_K, huU.1 (eqv k)]; simp
      have hσ_sum_le : ∑ i : ι, σ i ^ q ≤ ‖φ‖ ^ q := by
        rw [← eqv.sum_comp (fun i ↦ σ i ^ q)]
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le (hortho_bound heE huF)
        rw [hinner_eq k, Complex.norm_real, Real.norm_of_nonneg (hσ_pos _).le]
      have hC_sv_sum : ∑ n ∈ Finset.range N, (C_op.singularValue n : ℝ) ^ q ≤ ∑ i : ι, σ i ^ q := by
        have henn : ENNReal.ofReal (∑ n ∈ Finset.range N, (C_op.singularValue n : ℝ) ^ q) ≤
            ENNReal.ofReal (∑ i : ι, σ i ^ q) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) q,
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hσ_pos i).le q]
          calc ∑ n ∈ Finset.range N, ENNReal.ofReal ((C_op.singularValue n : ℝ) ^ q)
              = ∑ n ∈ Finset.range N, ENNReal.ofReal (decreasingRearrangement σ n) ^ q := by
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hq_pos.le, hC_sing n]
            _ ≤ ∑' n : ℕ, ENNReal.ofReal (decreasingRearrangement σ n) ^ q :=
                _root_.sum_le_tsum (Finset.range N)
            _ = ∑' i : ι, ENNReal.ofReal (σ i) ^ q :=
                tsum_ofReal_decreasingRearrangement_rpow (fun i ↦ (hσ_pos i).le) hσ_null hq_pos
            _ = ∑ i : ι, ENNReal.ofReal (σ i ^ q) := by
                rw [tsum_fintype]
                exact Finset.sum_congr rfl fun i _ ↦
                  ENNReal.ofReal_rpow_of_nonneg (hσ_pos i).le hq_pos.le
        exact (ENNReal.ofReal_le_ofReal_iff
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ_pos i).le q)).1 henn
      have hfn_le : fn δ ≤ ∑ n ∈ Finset.range N, (C_op.singularValue n : ℝ) ^ q := by
        dsimp only [fn]
        refine Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow (le_max_left _ _) ?_ hq_pos.le
        exact max_le (NNReal.coe_nonneg _) (by linarith [hcomp_sv n (Finset.mem_range.1 hn)])
      have hfn0_le : fn 0 ≤ fn δ + ε := by linarith [(abs_lt.1 hδ_close).1]
      linarith [hfn0]
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le
      ((ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Real.rpow_nonneg (NNReal.coe_nonneg _) q).symm.trans_le
          (ENNReal.ofReal_le_ofReal hreal_sum))
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hq_pos.le]
  have hW₀_mem : IsSchatten q hq W₀ := by
    refine OperatorGauge.mem_finiteSubmodule.2 ?_
    rw [OperatorIdealFamily.operatorGauge_apply]
    exact hW₀_gauge.trans_lt ENNReal.ofReal_lt_top
  let W : SchattenSpace ℂ E F q hq := ⟨W₀, hW₀_mem⟩
  have hW_norm : ‖W‖ ≤ ‖φ‖ := by
    rw [SchattenSpace.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW₀_gauge).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg φ))
  refine ⟨W, hW_norm, fun A ↦ ?_⟩
  have hclose : ∀ ε > 0,
      ‖φ A - ((adjoint W₀).comp A.toContinuousLinearMap).operatorTrace‖ ≤ ε := fun ε hε ↦ by
    set δ : ℝ := ε / (‖φ‖ + ‖W‖ + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨R, hR_fin, hR_lt⟩ := A.exists_finiteRank_norm_sub_lt hδ_pos
    have hR_comp : IsCompactOperator R.toContinuousLinearMap :=
      LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hR_fin)
    obtain ⟨ι, eR, vR, σR, _, heR, hvR, hσR_pos, _, hR_sum, _⟩ :=
      hR_comp.exists_orthonormal_hasSum_rankOne
    have hι_fin : Finite ι := by
      let f' : ι → LinearMap.range (R.toContinuousLinearMap : E →ₗ[ℂ] F) := fun i ↦
        ⟨vR i, ⟨((σR i)⁻¹ : ℂ) • eR i, by
          have hRe : R.toContinuousLinearMap (eR i) = (σR i : ℂ) • vR i :=
            (hR_sum.mapL (ContinuousLinearMap.apply ℂ F (eR i))).unique <| by
              convert hasSum_ite_eq i ((σR i : ℂ) • vR i) with j
              by_cases hji : j = i
              · subst hji
                rw [ContinuousLinearMap.apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
                  inner_self_eq_norm_sq_to_K, heR.1 j]
                simp
              · simp [InnerProductSpace.rankOne_apply, heR.2 hji, hji]
          change R.toContinuousLinearMap (((σR i)⁻¹ : ℂ) • eR i) = vR i
          rw [map_smul, hRe, smul_smul,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hσR_pos i).ne'), one_smul]⟩⟩
      exact (LinearIndependent.of_comp (v := f')
        (LinearMap.range (R.toContinuousLinearMap : E →ₗ[ℂ] F)).subtype
        hvR.linearIndependent).finite
    cases nonempty_fintype ι
    have hR_eq : R = ∑ i : ι, (σR i : ℂ) • SchattenSpace.rankOne p hp (eR i) (vR i) := by
      ext x
      have h1 : R.toContinuousLinearMap x =
          ∑ i : ι, ((σR i : ℂ) • InnerProductSpace.rankOne ℂ (vR i) (eR i)) x :=
        (hR_sum.mapL (ContinuousLinearMap.apply ℂ F x)).unique (hasSum_fintype _)
      rw [h1, toCLM_sum_schattenSpace, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [OperatorGauge.Carrier.toContinuousLinearMap_smul,
        SchattenSpace.toContinuousLinearMap_rankOne, InnerProductSpace.rankOne_apply]
    have hcomp_sum : (adjoint W₀).comp (∑ i : ι,
          ((σR i : ℂ) • SchattenSpace.rankOne p hp (eR i) (vR i)).toContinuousLinearMap) =
        ∑ i : ι, (adjoint W₀).comp
          ((σR i : ℂ) • SchattenSpace.rankOne p hp (eR i) (vR i)).toContinuousLinearMap := by
      ext x; simp
    have hφR : φ R = ((adjoint W₀).comp R.toContinuousLinearMap).operatorTrace := by
      rw [hR_eq, map_sum, toCLM_sum_schattenSpace, hcomp_sum,
        ContinuousLinearMap.operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, OperatorGauge.Carrier.toContinuousLinearMap_smul,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.operatorTrace_smul,
          hW₀_rankOne (eR i) (vR i)]
      · intro i _
        refine ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass ?_
          (exists_hilbertBasis ℂ E).choose_spec.choose
        exact (norm_operatorTrace_adjoint_comp_rect_le hp hq hpq_inv hW₀_mem
          ((σR i : ℂ) • SchattenSpace.rankOne p hp (eR i) (vR i)).mem_finiteSubmodule).1
    have htc_R := (norm_operatorTrace_adjoint_comp_rect_le hp hq hpq_inv hW₀_mem
      R.mem_finiteSubmodule).1
    obtain ⟨htc_sub, hbd_sub⟩ := norm_operatorTrace_adjoint_comp_rect_le hp hq hpq_inv hW₀_mem
      (A - R).mem_finiteSubmodule
    have htr_diff : ((adjoint W₀).comp A.toContinuousLinearMap).operatorTrace -
        ((adjoint W₀).comp R.toContinuousLinearMap).operatorTrace =
        ((adjoint W₀).comp (A - R).toContinuousLinearMap).operatorTrace := by
      have h1 := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass htc_sub htc_R
      have hsum_op : (adjoint W₀).comp (A - R).toContinuousLinearMap +
          (adjoint W₀).comp R.toContinuousLinearMap =
          (adjoint W₀).comp A.toContinuousLinearMap := by
        ext v; simp [OperatorGauge.Carrier.toContinuousLinearMap_sub]
      rw [hsum_op] at h1
      exact (eq_sub_of_add_eq h1.symm).symm
    have hdiff_eq : φ A - ((adjoint W₀).comp A.toContinuousLinearMap).operatorTrace =
        φ (A - R) - ((adjoint W₀).comp (A - R).toContinuousLinearMap).operatorTrace := by
      rw [map_sub, hφR, ← htr_diff]; ring
    rw [hdiff_eq]
    have hbd1 : ‖φ (A - R)‖ ≤ ‖φ‖ * ‖A - R‖ := φ.le_opNorm (A - R)
    have hbd2 : ‖((adjoint W₀).comp (A - R).toContinuousLinearMap).operatorTrace‖ ≤
        ‖W‖ * ‖A - R‖ := by
      simpa [SchattenSpace.norm_def, W] using hbd_sub
    calc ‖φ (A - R) - ((adjoint W₀).comp (A - R).toContinuousLinearMap).operatorTrace‖
        ≤ ‖φ‖ * ‖A - R‖ + ‖W‖ * ‖A - R‖ := (norm_sub_le _ _).trans (add_le_add hbd1 hbd2)
      _ = (‖φ‖ + ‖W‖) * ‖A - R‖ := by ring
      _ ≤ (‖φ‖ + ‖W‖ + 1) * δ := by
          nlinarith [norm_nonneg φ, norm_nonneg W, norm_nonneg (A - R), hR_lt.le]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hzero : ‖φ A - ((adjoint W₀).comp A.toContinuousLinearMap).operatorTrace‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by linarith [hclose ε hε]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end RectangularSchattenDuality

end TauCeti
