/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Extended Logarithmic Potentials and the Unconditional Principle of Descent

Extended `[-\infty, +\infty]`-valued logarithmic potentials `U_*^\mu(z)` of Borel measures on `ℂ`
and `ℝ` via the extended positive kernel `K_+(z, w)`, together with unconditional lower
semicontinuity and the extended Principle of Descent for weakly/vaguely convergent compactly
supported finite Borel measures without atom-free or integrability hypotheses.

## Main declarations

* `MeasureTheory.extLogPosKernel`: the `[0, \infty]`-valued extended positive logarithmic kernel
  `K_+(z, w)` (`⊤` on `z = w`, `ENNReal.ofReal (log⁺ ‖z - w‖⁻¹)` off the diagonal).
* `MeasureTheory.extLogPotentialℂ`, `MeasureTheory.extLogPotential`: the `EReal`-valued extended
  logarithmic potentials `U_*^\mu(z)` for measures on `ℂ` and `ℝ`.
* `MeasureTheory.bochnerComplexLogPotential`: the Bochner complex logarithmic potential
  `∫ w, -Real.log ‖z - w‖ ∂μ`.
* `MeasureTheory.extLogPotentialℂ_eq_top_of_pos`, `MeasureTheory.extLogPotentialℂ_lt_top_iff`,
  `MeasureTheory.extLogPotentialℂ_eq_bochner_of_integrable`,
  `MeasureTheory.extLogPotential_eq_coe_logPotential_of_integrable`: atom and integrability
  criteria relating `U_*^\mu(z)` to `U_{\mathrm{B}}^\mu(z)` and `MeasureTheory.logPotential`.
* `MeasureTheory.extLogPotential_witness_zero_eq_top`,
  `MeasureTheory.logPotential_witness_zero_eq`: concrete witness `δ_{-3/2} + δ_{3/2} + (1/10)•δ_0`
  separating `U_*^\nu(0) = ⊤` from Bochner totalization `U^\nu(0) = -\log(9/4) < 0`.
* `MeasureTheory.extLogPotentialℂ_le_liminf_of_tendsto`,
  `MeasureTheory.extLogPotential_le_liminf_of_tendsto`,
  `MeasureTheory.extLogPotential_le_liminf_of_tendsto_bcf`,
  `MeasureTheory.lowerSemicontinuous_extLogPotentialℂ`,
  `MeasureTheory.lowerSemicontinuous_extLogPotential`: unconditional extended Principle of Descent
  and lower semicontinuity.

## References

* Arno B. J. Kuijlaars, *Extremal polynomials on the $n$-grid*, arXiv:2301.01591 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real BoundedContinuousFunction CompactlySupported

namespace MeasureTheory

/-! ### Part 1: Extended positive kernel `K_+(z, w)` -/

/-- The extended positive logarithmic kernel $K_+(z, w) \in [0, \infty]$: $+\infty$ at $z = w$,
and $\log^+(\|z - w\|^{-1}) = (-\log\|z - w\|)_+$ for $z \neq w$. -/
noncomputable def extLogPosKernel (z w : ℂ) : ℝ≥0∞ :=
  if z = w then ⊤ else ENNReal.ofReal (log⁺ ‖z - w‖⁻¹)

/-- Definitional unfolding of `MeasureTheory.extLogPosKernel`. -/
theorem extLogPosKernel_def (z w : ℂ) :
    extLogPosKernel z w = if z = w then ⊤ else ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) := rfl

/-- On the diagonal $z = w$, `extLogPosKernel z z = ⊤`. -/
@[simp, grind =]
theorem extLogPosKernel_self (z : ℂ) : extLogPosKernel z z = ⊤ := by
  dsimp only [extLogPosKernel]; simp

/-- Off the diagonal ($z \neq w$), `extLogPosKernel z w = ENNReal.ofReal (log⁺ ‖z - w‖⁻¹)`. -/
theorem extLogPosKernel_of_ne {z w : ℂ} (hzw : z ≠ w) :
    extLogPosKernel z w = ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) := by
  dsimp only [extLogPosKernel]; simp [hzw]

/-- Off the diagonal ($z \neq w$),
`extLogPosKernel z w = ENNReal.ofReal (max (-Real.log ‖z - w‖) 0)`. -/
theorem extLogPosKernel_of_ne_eq_neg_log {z w : ℂ} (hzw : z ≠ w) :
    extLogPosKernel z w = ENNReal.ofReal (max (-Real.log ‖z - w‖) 0) := by
  rw [extLogPosKernel_of_ne hzw, Real.posLog_apply, Real.log_inv, max_comm]

/-- Symmetry of the extended positive logarithmic kernel: $K_+(z, w) = K_+(w, z)$. -/
theorem extLogPosKernel_symm (z w : ℂ) : extLogPosKernel z w = extLogPosKernel w z := by
  by_cases h : z = w
  · subst h; simp
  · rw [extLogPosKernel_of_ne h, extLogPosKernel_of_ne (Ne.symm h), norm_sub_rev]

/-- Conjugation invariance in the first argument against real second arguments. -/
theorem extLogPosKernel_conj (z : ℂ) (t : ℝ) :
    extLogPosKernel (starRingEnd ℂ z) (t : ℂ) = extLogPosKernel z (t : ℂ) := by
  have hnorm : ‖starRingEnd ℂ z - (t : ℂ)‖ = ‖z - (t : ℂ)‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_ofReal, Complex.conj_conj]
  have heq : starRingEnd ℂ z = (t : ℂ) ↔ z = (t : ℂ) := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := z), ← norm_eq_zero, ← norm_eq_zero (a := z - t), hnorm]
  by_cases hz : z = (t : ℂ)
  · simp [hz]
  · rw [extLogPosKernel_of_ne (mt heq.mp hz), extLogPosKernel_of_ne hz, hnorm]

/-- Joint measurability of `extLogPosKernel` on `ℂ × ℂ`. -/
@[fun_prop]
theorem measurable_extLogPosKernel_prod : Measurable (Function.uncurry extLogPosKernel) := by
  have hdiag : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hcont : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (log⁺ ‖p.1 - p.2‖⁻¹)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_posLog.measurable.comp
        (Measurable.inv (continuous_fst.sub continuous_snd).norm.measurable))
  refine Measurable.ite hdiag measurable_const hcont

/-- Measurability of `extLogPosKernel z` for fixed `z : ℂ`. -/
@[fun_prop]
theorem measurable_extLogPosKernel (z : ℂ) : Measurable (extLogPosKernel z) :=
  measurable_extLogPosKernel_prod.comp (measurable_const.prodMk measurable_id)

/-! ### Part 2: Extended logarithmic potentials and complex Bochner potential -/

/-- Extended $[-\infty, +\infty]$-valued logarithmic potential of a measure $\mu$ on $\mathbb{C}$:
$U_*^\mu(z) = \int_{\mathbb{C}} K_+(z, w)\,d\mu(w) - \int_{\mathbb{C}} \log^+\|z - w\|\,d\mu(w)$. -/
noncomputable def extLogPotentialℂ (μ : Measure ℂ) (z : ℂ) : EReal :=
  ((∫⁻ w, extLogPosKernel z w ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `MeasureTheory.extLogPotentialℂ`. -/
theorem extLogPotentialℂ_def (μ : Measure ℂ) (z : ℂ) : extLogPotentialℂ μ z =
    ((∫⁻ w, extLogPosKernel z w ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ : ℝ≥0∞) : EReal) := rfl

/-- Extended logarithmic potential $U_*^\nu(z)$ of a real Borel measure $\nu$, defined via
pushforward along `Complex.ofReal : ℝ → ℂ`. -/
noncomputable def extLogPotential (ν : Measure ℝ) (z : ℂ) : EReal :=
  extLogPotentialℂ (ν.map Complex.ofReal) z

/-- Definitional unfolding of `MeasureTheory.extLogPotential`. -/
theorem extLogPotential_def (ν : Measure ℝ) (z : ℂ) :
    extLogPotential ν z = extLogPotentialℂ (ν.map Complex.ofReal) z := rfl

/-- Real-valued Bochner complex logarithmic potential
$U_{\mathrm{B}}^\mu(z) = \int_{\mathbb{C}} -\log\|z - w\|\,d\mu(w)$. -/
noncomputable def bochnerComplexLogPotential (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w, -Real.log ‖z - w‖ ∂μ

/-- Definitional unfolding of `MeasureTheory.bochnerComplexLogPotential`. -/
theorem bochnerComplexLogPotential_def (μ : Measure ℂ) (z : ℂ) :
    bochnerComplexLogPotential μ z = ∫ w, -Real.log ‖z - w‖ ∂μ := rfl

/-- Pushforward relation for Bochner complex and real logarithmic potentials. -/
theorem bochnerComplexLogPotential_map_ofReal (ν : Measure ℝ) (z : ℂ) :
    bochnerComplexLogPotential (ν.map Complex.ofReal) z = logPotential ν z := by
  rw [bochnerComplexLogPotential_def, logPotential_def,
    integral_map Complex.measurable_ofReal.aemeasurable
      ((by fun_prop : Measurable fun w : ℂ ↦ -Real.log ‖z - w‖).aestronglyMeasurable)]

/-- The extended complex logarithmic potential of the zero measure vanishes identically. -/
@[simp, grind =]
theorem extLogPotentialℂ_zero (z : ℂ) : extLogPotentialℂ 0 z = 0 := by
  simp [extLogPotentialℂ_def]

/-- The extended real logarithmic potential of the zero measure vanishes identically. -/
@[simp, grind =]
theorem extLogPotential_zero (z : ℂ) : extLogPotential 0 z = 0 := by
  simp [extLogPotential_def]

/-- Conjugation symmetry of the extended logarithmic potential on `ℝ`:
$U_*^\nu(\bar{z}) = U_*^\nu(z)$. -/
@[simp, grind =]
theorem extLogPotential_conj (ν : Measure ℝ) (z : ℂ) :
    extLogPotential ν (starRingEnd ℂ z) = extLogPotential ν z := by
  have hmeas_p : Measurable fun w : ℂ ↦ ENNReal.ofReal (log⁺ ‖starRingEnd ℂ z - w‖) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_posLog.measurable.comp (continuous_const.sub continuous_id).norm.measurable)
  have hmeas_q : Measurable fun w : ℂ ↦ ENNReal.ofReal (log⁺ ‖z - w‖) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_posLog.measurable.comp (continuous_const.sub continuous_id).norm.measurable)
  rw [extLogPotential_def, extLogPotential_def, extLogPotentialℂ_def, extLogPotentialℂ_def,
    lintegral_map (measurable_extLogPosKernel _) Complex.measurable_ofReal,
    lintegral_map (measurable_extLogPosKernel _) Complex.measurable_ofReal,
    lintegral_map hmeas_p Complex.measurable_ofReal,
    lintegral_map hmeas_q Complex.measurable_ofReal]
  have h1 : (fun t : ℝ ↦ extLogPosKernel (starRingEnd ℂ z) (t : ℂ)) =
      fun t : ℝ ↦ extLogPosKernel z (t : ℂ) := funext (extLogPosKernel_conj z)
  have h2 : (fun t : ℝ ↦ ENNReal.ofReal (log⁺ ‖starRingEnd ℂ z - (t : ℂ)‖)) =
      fun t : ℝ ↦ ENNReal.ofReal (log⁺ ‖z - (t : ℂ)‖) := funext fun t ↦ by
    congr 2
    rw [← Complex.norm_conj, map_sub, Complex.conj_ofReal, Complex.conj_conj]
  rw [h1, h2]

/-- Extended potential of a Dirac mass $\delta_a$ on `ℂ` is `⊤` at $a$ and
`((-Real.log ‖z - a‖ : ℝ) : EReal)` for $z \neq a$. -/
theorem extLogPotentialℂ_dirac (a z : ℂ) :
    extLogPotentialℂ (Measure.dirac a) z =
      if z = a then ⊤ else ((-Real.log ‖z - a‖ : ℝ) : EReal) := by
  have hmeas : Measurable fun w : ℂ ↦ ENNReal.ofReal (log⁺ ‖z - w‖) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_posLog.measurable.comp (continuous_const.sub continuous_id).norm.measurable)
  rw [extLogPotentialℂ_def, lintegral_dirac' _ (measurable_extLogPosKernel z),
    lintegral_dirac' _ hmeas]
  by_cases h : z = a
  · subst h; simp
  · rw [ite_eq_right (fun heq ↦ absurd heq h), extLogPosKernel_of_ne h]
    have h1 : 0 ≤ log⁺ ‖z - a‖⁻¹ := Real.posLog_nonneg
    have h2 : 0 ≤ log⁺ ‖z - a‖ := Real.posLog_nonneg
    rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left h1, max_eq_left h2,
      ← EReal.coe_sub]
    have hsub : log⁺ ‖z - a‖⁻¹ - log⁺ ‖z - a‖ = -Real.log ‖z - a‖ := by
      have := Real.posLog_sub_posLog_inv (x := ‖z - a‖)
      linarith
    rw [hsub]

/-- Extended potential of a real Dirac mass $\delta_a$ is `⊤` at $(a : ℂ)$ and
`((-Real.log ‖z - (a : ℂ)‖ : ℝ) : EReal)` for $z \neq (a : ℂ)$. -/
theorem extLogPotential_dirac (a : ℝ) (z : ℂ) :
    extLogPotential (Measure.dirac a) z =
      if z = (a : ℂ) then ⊤ else ((-Real.log ‖z - (a : ℂ)‖ : ℝ) : EReal) := by
  rw [extLogPotential_def, Measure.map_dirac' Complex.continuous_ofReal.measurable a,
    extLogPotentialℂ_dirac]

/-! ### Part 3: Compact support finiteness, atom criteria, and Bochner comparison -/

private lemma map_ofReal_compl_null {ν : Measure ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hν : ν Kᶜ = 0) : (ν.map Complex.ofReal) (Complex.ofReal '' K)ᶜ = 0 := by
  rw [Measure.map_apply Complex.measurable_ofReal
    (hK.image Complex.continuous_ofReal).isClosed.isOpen_compl.measurableSet]
  have hsub : Complex.ofReal ⁻¹' (Complex.ofReal '' K)ᶜ ⊆ Kᶜ :=
    fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩
  exact measure_mono_null hsub hν

private lemma posLog_norm_sub_le_of_mem_compact {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, log⁺ ‖z - w‖ ≤ C := by
  rcases hK.isBounded.exists_norm_le with ⟨R, hR⟩
  refine ⟨log⁺ (‖z‖ + R), Real.posLog_nonneg, fun w hw ↦ ?_⟩
  refine Real.posLog_le_posLog (by linarith [norm_nonneg (z - w)]) ?_
  calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    _ ≤ ‖z‖ + R := add_le_add_right (hR w hw) _

/-- For a compactly supported finite Borel measure $\mu$ on $\mathbb{C}$,
$\int_{\mathbb{C}} \log^+\|z - w\|\,d\mu(w) < \infty$ for every $z \in \mathbb{C}$. -/
theorem lintegral_posLog_lt_top_of_compact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) :
    ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ < ⊤ := by
  obtain ⟨C, _, hC⟩ := posLog_norm_sub_le_of_mem_compact hK z
  calc ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ
      ≤ ∫⁻ _w, ENNReal.ofReal C ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [mem_ae_iff.mpr hμ] with w hw using ENNReal.ofReal_le_ofReal (hC w hw)
    _ = ENNReal.ofReal C * μ Set.univ := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

/-- Integrability of `w ↦ log⁺ ‖z - w‖` for compactly supported finite measures $\mu$ on `ℂ`. -/
theorem integrable_posLog_norm_sub_of_compact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) :
    Integrable (fun w : ℂ ↦ log⁺ ‖z - w‖) μ := by
  obtain ⟨C, _, hC⟩ := posLog_norm_sub_le_of_mem_compact hK z
  have hmeas : Measurable fun w : ℂ ↦ log⁺ ‖z - w‖ :=
    Real.continuous_posLog.measurable.comp (continuous_const.sub continuous_id).norm.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hμ] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  exact hC w hw

/-- For a compactly supported finite Borel measure $\mu$, $U_*^\mu(z) > -\infty$ everywhere. -/
theorem bot_lt_extLogPotentialℂ_of_compact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) :
    ⊥ < extLogPotentialℂ μ z := by
  have hfin := lintegral_posLog_lt_top_of_compact hK hμ z
  rw [extLogPotentialℂ_def]
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ to ℝ≥0 using hfin.ne with b
  rw [EReal.coe_nnreal_eq_coe_real, bot_lt_iff_ne_bot, sub_eq_add_neg, EReal.add_ne_bot_iff]
  exact ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot _⟩

/-- For a compactly supported finite real measure $\nu$, $U_*^\nu(z) > -\infty$ everywhere. -/
theorem bot_lt_extLogPotential_of_compact {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hν : ν Kᶜ = 0) (z : ℂ) :
    ⊥ < extLogPotential ν z :=
  bot_lt_extLogPotentialℂ_of_compact (hK.image Complex.continuous_ofReal)
    (map_ofReal_compl_null hK hν) z

/-- Scaling law for extended potentials of compactly supported finite measures by `c : ℝ≥0`. -/
theorem extLogPotentialℂ_smul_of_compact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (c : ℝ≥0) (z : ℂ) :
    extLogPotentialℂ ((c : ℝ≥0∞) • μ) z = (c : EReal) * extLogPotentialℂ μ z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hfin : ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ ≠ ⊤ :=
    (lintegral_posLog_lt_top_of_compact hK hμ z).ne
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ to ℝ≥0 using hfin with b hb
  rw [extLogPotentialℂ_def, extLogPotentialℂ_def, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, ← hb, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul]
  simp only [EReal.coe_nnreal_eq_coe_real]
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc_pos.le) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_neg]

/-- Scaling law for extended potentials of compactly supported finite real measures by `c : ℝ≥0`. -/
theorem extLogPotential_smul_of_compact {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hν : ν Kᶜ = 0) (c : ℝ≥0) (z : ℂ) :
    extLogPotential ((c : ℝ≥0∞) • ν) z = (c : EReal) * extLogPotential ν z := by
  rw [extLogPotential_def, extLogPotential_def, Measure.map_smul]
  · exact extLogPotentialℂ_smul_of_compact (hK.image Complex.continuous_ofReal)
      (map_ofReal_compl_null hK hν) c z
  · exact Complex.measurable_ofReal.aemeasurable

/-- Additivity of extended logarithmic potentials for compactly supported finite measures. -/
theorem extLogPotentialℂ_add_of_compact {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) (z : ℂ) :
    extLogPotentialℂ (μ + ν) z = extLogPotentialℂ μ z + extLogPotentialℂ ν z := by
  have hfin_μ := (lintegral_posLog_lt_top_of_compact hK hμ z).ne
  have hfin_ν := (lintegral_posLog_lt_top_of_compact hK hν z).ne
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ to ℝ≥0 using hfin_μ with b₁ hb₁
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂ν to ℝ≥0 using hfin_ν with b₂ hb₂
  rw [extLogPotentialℂ_def, extLogPotentialℂ_def, extLogPotentialℂ_def,
    lintegral_add_measure, lintegral_add_measure, EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    ← hb₁, ← hb₂]
  simp only [EReal.coe_nnreal_eq_coe_real]
  by_cases hI₁ : ∫⁻ w, extLogPosKernel z w ∂μ = ⊤
  · have hI₂_ne : (((∫⁻ w, extLogPosKernel z w ∂ν : ℝ≥0∞) : EReal) - (b₂ : ℝ)) ≠ ⊥ := by
      rw [sub_eq_add_neg, ne_eq, EReal.add_eq_bot_iff]
      simp [EReal.coe_ennreal_ne_bot]
    rw [hI₁, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _),
      EReal.top_sub_coe, ← EReal.coe_add, EReal.top_sub_coe, EReal.top_add_of_ne_bot hI₂_ne]
  · lift ∫⁻ w, extLogPosKernel z w ∂μ to ℝ≥0 using hI₁ with a₁
    by_cases hI₂ : ∫⁻ w, extLogPosKernel z w ∂ν = ⊤
    · simp only [hI₂, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real, EReal.coe_add_top,
        EReal.top_sub_coe, ← EReal.coe_add, ← EReal.coe_sub]
    · lift ∫⁻ w, extLogPosKernel z w ∂ν to ℝ≥0 using hI₂ with a₂
      simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, ← EReal.coe_sub]
      congr 1; ring

/-- Additivity of extended logarithmic potentials for compactly supported finite real measures. -/
theorem extLogPotential_add_of_compact {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) (z : ℂ) :
    extLogPotential (μ + ν) z = extLogPotential μ z + extLogPotential ν z := by
  rw [extLogPotential_def, extLogPotential_def, extLogPotential_def,
    Measure.map_add _ _ Complex.measurable_ofReal]
  exact extLogPotentialℂ_add_of_compact (hK.image Complex.continuous_ofReal)
    (map_ofReal_compl_null hK hμ) (map_ofReal_compl_null hK hν) z

/-- Whenever a compactly supported finite measure $\mu$ puts positive mass at $z$,
$U_*^\mu(z) = +\infty$. -/
theorem extLogPotentialℂ_eq_top_of_pos {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) {z : ℂ} (hz : 0 < μ {z}) :
    extLogPotentialℂ μ z = ⊤ := by
  have hfin := (lintegral_posLog_lt_top_of_compact hK hμ z).ne
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ to ℝ≥0 using hfin with b hb
  have hpos_top : ∫⁻ w, extLogPosKernel z w ∂μ = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = (⊤ : ℝ≥0∞) * μ {z} := (ENNReal.top_mul hz.ne').symm
      _ = ∫⁻ _w in {z}, extLogPosKernel z z ∂μ := by rw [extLogPosKernel_self, setLIntegral_const]
      _ = ∫⁻ w in {z}, extLogPosKernel z w ∂μ := by
          refine setLIntegral_congr_fun (measurableSet_singleton z) fun w hw ↦ ?_
          rw [mem_singleton_iff.mp hw]
      _ ≤ ∫⁻ w, extLogPosKernel z w ∂μ := setLIntegral_le_lintegral _ _
  rw [extLogPotentialℂ_def, hpos_top, ← hb, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real]
  simp [sub_eq_add_neg]

/-- Whenever a compactly supported finite real measure $\nu$ puts positive mass at $t$,
$U_*^\nu(t) = +\infty$. -/
theorem extLogPotential_eq_top_of_pos {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hν : ν Kᶜ = 0) {t : ℝ} (ht : 0 < ν {t}) :
    extLogPotential ν (t : ℂ) = ⊤ := by
  refine extLogPotentialℂ_eq_top_of_pos (hK.image Complex.continuous_ofReal)
    (map_ofReal_compl_null hK hν) ?_
  rw [Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton (t : ℂ))]
  have hpre : Complex.ofReal ⁻¹' ({(t : ℂ)} : Set ℂ) = {t} := by ext s; simp
  rwa [hpre]

private lemma abs_eq_max_add_max_neg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]

private lemma integrable_neg_log_norm_sub_iff_lintegral {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) :
    Integrable (fun w : ℂ ↦ -Real.log ‖z - w‖) μ ↔
      ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) ∂μ < ⊤ := by
  have hmeas : Measurable (fun w : ℂ ↦ -Real.log ‖z - w‖) := by fun_prop
  have hneg_part : ∀ w : ℂ, ENNReal.ofReal (max (-(-Real.log ‖z - w‖)) 0) =
      ENNReal.ofReal (log⁺ ‖z - w‖) := fun w ↦ by
    congr 1; rw [neg_neg]
    by_cases hw : w = z
    · subst hw; simp
    · rw [Real.posLog_apply, max_comm]
  have hpos_part : ∀ w : ℂ, ENNReal.ofReal (max (-Real.log ‖z - w‖) 0) =
      ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) := fun w ↦ by
    congr 1
    by_cases hw : w = z
    · subst hw; simp
    · rw [Real.posLog_apply, Real.log_inv, max_comm]
  constructor
  · intro hint
    have hpos_int : HasFiniteIntegral (fun w : ℂ ↦ max (-Real.log ‖z - w‖) 0) μ :=
      hint.pos_part.hasFiniteIntegral
    have hae : (fun w : ℂ ↦ ‖max (-Real.log ‖z - w‖) 0‖ₑ) =
        fun w ↦ ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) := by
      funext w
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right (-Real.log ‖z - w‖) 0),
        hpos_part]
    rw [HasFiniteIntegral, hae] at hpos_int
    exact hpos_int
  · intro hlt
    have habs : ∀ w : ℂ, ‖-Real.log ‖z - w‖‖ₑ =
        ENNReal.ofReal (max (-Real.log ‖z - w‖) 0) +
          ENNReal.ofReal (max (-(-Real.log ‖z - w‖)) 0) := fun w ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        abs_eq_max_add_max_neg]
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [habs]
    have hmeas_pos : Measurable fun w : ℂ ↦ ENNReal.ofReal (max (-Real.log ‖z - w‖) 0) := by
      fun_prop
    rw [lintegral_add_left hmeas_pos]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · simp_rw [hpos_part]; exact hlt
    · simp_rw [hneg_part]; exact lintegral_posLog_lt_top_of_compact hK hμ z

/-- Characterization of finiteness of $U_*^\mu(z)$ for compactly supported finite $\mu$:
$U_*^\mu(z) < +\infty$ iff $\mu(\{z\}) = 0$ and $w \mapsto -\log\|z - w\| \in L^1(\mu)$. -/
theorem extLogPotentialℂ_lt_top_iff {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) :
    extLogPotentialℂ μ z < ⊤ ↔ μ {z} = 0 ∧ Integrable (fun w ↦ -Real.log ‖z - w‖) μ := by
  have hfin := (lintegral_posLog_lt_top_of_compact hK hμ z).ne
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ to ℝ≥0 using hfin with b hb
  have hlt_top_eq : extLogPotentialℂ μ z < ⊤ ↔ ∫⁻ w, extLogPosKernel z w ∂μ < ⊤ := by
    rw [extLogPotentialℂ_def, ← hb, EReal.coe_nnreal_eq_coe_real, sub_eq_add_neg, ← EReal.coe_neg,
      lt_top_iff_ne_top, lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _)
        (EReal.coe_ne_top _), ne_eq, EReal.coe_ennreal_eq_top_iff]
  rw [hlt_top_eq, integrable_neg_log_norm_sub_iff_lintegral hK hμ z]
  constructor
  · intro hlt
    have hzero : μ {z} = 0 := by
      by_contra hne
      have htop : extLogPotentialℂ μ z = ⊤ :=
        extLogPotentialℂ_eq_top_of_pos hK hμ (pos_iff_ne_zero.mpr hne)
      rw [← hlt_top_eq, htop] at hlt
      exact (lt_irrefl ⊤) hlt
    have hae : (fun w ↦ ENNReal.ofReal (log⁺ ‖z - w‖⁻¹)) =ᵐ[μ] extLogPosKernel z := by
      filter_upwards [compl_mem_ae_iff.mpr (by simpa using hzero)] with w hw
      rw [extLogPosKernel_of_ne (Ne.symm (mem_compl_singleton_iff.mp hw))]
    exact ⟨hzero, by rwa [lintegral_congr_ae hae]⟩
  · rintro ⟨hzero, hlt⟩
    have hae : extLogPosKernel z =ᵐ[μ] fun w ↦ ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) := by
      filter_upwards [compl_mem_ae_iff.mpr (by simpa using hzero)] with w hw
      rw [extLogPosKernel_of_ne (Ne.symm (mem_compl_singleton_iff.mp hw))]
    rwa [lintegral_congr_ae hae]

/-- Agreement of $U_*^\mu(z)$ with the Bochner potential $U_{\mathrm{B}}^\mu(z)$ when
$\mu(\{z\}) = 0$ and $w \mapsto -\log\|z - w\| \in L^1(\mu)$. -/
theorem extLogPotentialℂ_eq_bochner_of_integrable {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) {z : ℂ} (hzero : μ {z} = 0)
    (hint : Integrable (fun w ↦ -Real.log ‖z - w‖) μ) :
    extLogPotentialℂ μ z = (bochnerComplexLogPotential μ z : EReal) := by
  have hmeas_inv : Measurable fun w : ℂ ↦ log⁺ ‖z - w‖⁻¹ :=
    Real.continuous_posLog.measurable.comp
      (Measurable.inv (continuous_const.sub continuous_id).norm.measurable)
  have hpos_int : Integrable (fun w ↦ log⁺ ‖z - w‖⁻¹) μ := by
    have hlt := (integrable_neg_log_norm_sub_iff_lintegral hK hμ z).mp hint
    exact ⟨hmeas_inv.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg Real.posLog_nonneg] using hlt⟩
  have hneg_int : Integrable (fun w ↦ log⁺ ‖z - w‖) μ :=
    integrable_posLog_norm_sub_of_compact hK hμ z
  have hpos_eq : ((∫⁻ w, extLogPosKernel z w ∂μ : ℝ≥0∞) : EReal) =
      ((∫ w, log⁺ ‖z - w‖⁻¹ ∂μ : ℝ) : EReal) := by
    have hae : extLogPosKernel z =ᵐ[μ] fun w ↦ ENNReal.ofReal (log⁺ ‖z - w‖⁻¹) := by
      filter_upwards [compl_mem_ae_iff.mpr (by simpa using hzero)] with w hw
      rw [extLogPosKernel_of_ne (Ne.symm (mem_compl_singleton_iff.mp hw))]
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal hpos_int
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg),
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun _ ↦ Real.posLog_nonneg)]
  have hneg_eq : ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂μ : ℝ≥0∞) : EReal) =
      ((∫ w, log⁺ ‖z - w‖ ∂μ : ℝ) : EReal) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hneg_int
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg),
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun _ ↦ Real.posLog_nonneg)]
  have hae_diff : (fun w ↦ log⁺ ‖z - w‖⁻¹ - log⁺ ‖z - w‖) =ᵐ[μ]
      fun w ↦ -Real.log ‖z - w‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using hzero)] with w _
    have := Real.posLog_sub_posLog_inv (x := ‖z - w‖)
    linarith
  rw [extLogPotentialℂ_def, hpos_eq, hneg_eq, ← EReal.coe_sub, ← integral_sub hpos_int hneg_int,
    integral_congr_ae hae_diff, bochnerComplexLogPotential_def]

/-- Two-way characterization of $U_*^\mu(z) = (U_{\mathrm{B}}^\mu(z) : \mathrm{EReal})$ for
compactly supported finite measures on $\mathbb{C}$. -/
theorem extLogPotentialℂ_eq_bochner_iff {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) :
    extLogPotentialℂ μ z = (bochnerComplexLogPotential μ z : EReal) ↔
      μ {z} = 0 ∧ Integrable (fun w ↦ -Real.log ‖z - w‖) μ := by
  refine ⟨fun h ↦ (extLogPotentialℂ_lt_top_iff hK hμ z).mp (h ▸ EReal.coe_lt_top _),
    fun ⟨hzero, hint⟩ ↦ extLogPotentialℂ_eq_bochner_of_integrable hK hμ hzero hint⟩

/-- If a compactly supported finite measure $\mu$ on $\mathbb{C}$ satisfies $U_*^\mu(z) < \top$,
then $U_*^\mu(z) = (U_{\mathrm{B}}^\mu(z) : \mathrm{EReal})$. -/
theorem extLogPotentialℂ_eq_bochner_of_lt_top {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) {z : ℂ} (hlt : extLogPotentialℂ μ z < ⊤) :
    extLogPotentialℂ μ z = (bochnerComplexLogPotential μ z : EReal) := by
  obtain ⟨hzero, hint⟩ := (extLogPotentialℂ_lt_top_iff hK hμ z).mp hlt
  exact extLogPotentialℂ_eq_bochner_of_integrable hK hμ hzero hint

/-- Real-measure version of `extLogPotentialℂ_eq_bochner_of_integrable` connecting
`MeasureTheory.extLogPotential` to `MeasureTheory.logPotential`. -/
theorem extLogPotential_eq_coe_logPotential_of_integrable {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hν : ν Kᶜ = 0) {z : ℂ}
    (hnoatom : ∀ᵐ t : ℝ ∂ν, z ≠ (t : ℂ))
    (hint : Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) ν) :
    extLogPotential ν z = (logPotential ν z : EReal) := by
  have hKC : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
  have hmap_supp := map_ofReal_compl_null hK hν
  have hzero : (ν.map Complex.ofReal) {z} = 0 := by
    have hset : Complex.ofReal ⁻¹' ({z} : Set ℂ) = {t : ℝ | ¬z ≠ (t : ℂ)} := by
      ext t; simp [eq_comm]
    rw [Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton z), hset]
    exact ae_iff.mp hnoatom
  have hintC : Integrable (fun w : ℂ ↦ -Real.log ‖z - w‖) (ν.map Complex.ofReal) := by
    rw [integrable_map_measure
      (by fun_prop : Measurable fun w ↦ -Real.log ‖z - w‖).aestronglyMeasurable
      Complex.measurable_ofReal.aemeasurable]
    exact hint
  rw [extLogPotential_def, extLogPotentialℂ_eq_bochner_of_integrable hKC hmap_supp hzero hintC,
    bochnerComplexLogPotential_map_ofReal]

/-- Finiteness of `extLogPotential ν z` forces atomlessness at `z` and equality with
`(logPotential ν z : EReal)`. -/
theorem extLogPotential_eq_coe_logPotential_of_lt_top {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hν : ν Kᶜ = 0) {z : ℂ} (hlt : extLogPotential ν z < ⊤) :
    (∀ᵐ t : ℝ ∂ν, z ≠ (t : ℂ)) ∧ Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) ν ∧
      extLogPotential ν z = (logPotential ν z : EReal) := by
  have hKC : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
  have hmap_supp := map_ofReal_compl_null hK hν
  obtain ⟨hzero, hintC⟩ := (extLogPotentialℂ_lt_top_iff hKC hmap_supp z).mp hlt
  have hnoatom : ∀ᵐ t : ℝ ∂ν, z ≠ (t : ℂ) := by
    have hset : Complex.ofReal ⁻¹' ({z} : Set ℂ) = {t : ℝ | ¬z ≠ (t : ℂ)} := by
      ext t; simp [eq_comm]
    rw [Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton z), hset] at hzero
    exact ae_iff.mpr hzero
  have hint : Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) ν := by
    rwa [integrable_map_measure
      (by fun_prop : Measurable fun w ↦ -Real.log ‖z - w‖).aestronglyMeasurable
      Complex.measurable_ofReal.aemeasurable] at hintC
  exact ⟨hnoatom, hint, extLogPotential_eq_coe_logPotential_of_integrable hK hν hnoatom hint⟩

/-- Off the support $[-1, 1]$, `extLogPotential ν z = (logPotential ν z : EReal)`. -/
theorem extLogPotential_eq_coe_logPotential_of_notMem_Icc {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (-1 : ℝ) 1)ᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    extLogPotential ν z = (logPotential ν z : EReal) := by
  refine extLogPotential_eq_coe_logPotential_of_integrable isCompact_Icc hν ?_
    (integrable_neg_log_norm_sub_of_notMem_Icc hν hz)
  filter_upwards [mem_ae_iff.mpr hν] with t ht heq
  exact hz ⟨t, ht, heq.symm⟩

/-! ### Part 4: Concrete witness separating extended and Bochner potentials -/

/-- Witness measure $\nu = \delta_{-3/2} + \delta_{3/2} + \frac{1}{10}\delta_0$ on `ℝ`. -/
noncomputable def atomicMismatchWitnessMeasure : Measure ℝ :=
  Measure.dirac (-3 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ) +
    (1 / 10 : ℝ≥0∞) • Measure.dirac (0 : ℝ)

/-- Definitional unfolding of `MeasureTheory.atomicMismatchWitnessMeasure`. -/
theorem atomicMismatchWitnessMeasure_def :
    atomicMismatchWitnessMeasure =
      Measure.dirac (-3 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ) +
        (1 / 10 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := rfl

/-- `MeasureTheory.atomicMismatchWitnessMeasure` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureAtomicMismatchWitnessMeasure :
    IsFiniteMeasure atomicMismatchWitnessMeasure := by
  refine ⟨?_⟩
  simp only [atomicMismatchWitnessMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩, ?_⟩
  exact ENNReal.div_lt_top (by simp) (by norm_num)

/-- Concrete separation witness (first half):
`extLogPotential atomicMismatchWitnessMeasure 0 = ⊤`. -/
theorem extLogPotential_witness_zero_eq_top :
    extLogPotential atomicMismatchWitnessMeasure 0 = ⊤ := by
  have hsupp : atomicMismatchWitnessMeasure (Icc (-2 : ℝ) 2)ᶜ = 0 := by
    simp only [atomicMismatchWitnessMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (isClosed_Icc.isOpen_compl.measurableSet)]
    have h1 : (-3 / 2 : ℝ) ∉ (Icc (-2 : ℝ) 2)ᶜ := by simp; norm_num
    have h2 : (3 / 2 : ℝ) ∉ (Icc (-2 : ℝ) 2)ᶜ := by simp; norm_num
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [extLogPotential_def]
  refine extLogPotentialℂ_eq_top_of_pos (isCompact_Icc.image Complex.continuous_ofReal)
    (map_ofReal_compl_null isCompact_Icc hsupp) ?_
  rw [Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton 0)]
  have h0 : (0 : ℝ) ∈ Complex.ofReal ⁻¹' ({0} : Set ℂ) := by simp
  calc (0 : ℝ≥0∞) < (1 / 10 : ℝ≥0∞) := by norm_num
    _ = ((1 / 10 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Complex.ofReal ⁻¹' {0}) := by
        simp [Measure.dirac_apply_of_mem h0]
    _ ≤ atomicMismatchWitnessMeasure (Complex.ofReal ⁻¹' {0}) := by
        simp [atomicMismatchWitnessMeasure]

/-- Concrete separation witness (second half): the totalized Bochner integral at $0$ is
$-\log(9/4) < 0$. -/
theorem logPotential_witness_zero_eq :
    logPotential atomicMismatchWitnessMeasure 0 = -Real.log (9 / 4) ∧
      logPotential atomicMismatchWitnessMeasure 0 < 0 := by
  have hint1 : Integrable (fun t : ℝ ↦ -Real.log ‖(0 : ℂ) - (t : ℂ)‖)
      (Measure.dirac (-3 / 2 : ℝ)) := integrable_dirac (by simp)
  have hint2 : Integrable (fun t : ℝ ↦ -Real.log ‖(0 : ℂ) - (t : ℂ)‖)
      (Measure.dirac (3 / 2 : ℝ)) := integrable_dirac (by simp)
  have hint3 : Integrable (fun t : ℝ ↦ -Real.log ‖(0 : ℂ) - (t : ℂ)‖)
      ((1 / 10 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [logPotential_def, atomicMismatchWitnessMeasure,
    integral_add_measure (hint1.add_measure hint2) hint3,
    integral_add_measure hint1 hint2, integral_smul_measure]
  simp only [integral_dirac, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  norm_num [abs_of_neg, abs_of_pos, ENNReal.toReal_div]
  have hlog : Real.log (9 / 4 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log (3 / 2 : ℝ) := by
    rw [show (9 / 4 : ℝ) = (3 / 2) * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog_pos : 0 < Real.log (9 / 4 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-! ### Part 5: Truncated kernels and unconditional Principle of Descent -/

/-- Continuous truncated logarithmic kernel $K_M(z, w) = -\log \max(e^{-M}, \|z - w\|)$. -/
noncomputable def truncLogKernelℂ (M : ℕ) (z w : ℂ) : ℝ :=
  -Real.log (max (Real.exp (-(M : ℝ))) ‖z - w‖)

/-- Definitional unfolding of `MeasureTheory.truncLogKernelℂ`. -/
theorem truncLogKernelℂ_def (M : ℕ) (z w : ℂ) :
    truncLogKernelℂ M z w = -Real.log (max (Real.exp (-(M : ℝ))) ‖z - w‖) := rfl

private noncomputable def truncLogPosKernelℂ (M : ℕ) (z w : ℂ) : ℝ :=
  -Real.log (min 1 (max (Real.exp (-(M : ℝ))) ‖z - w‖))

private lemma truncLogKernelℂ_eq_truncLogPosKernelℂ_sub_posLog (M : ℕ) (z w : ℂ) :
    truncLogKernelℂ M z w = truncLogPosKernelℂ M z w - log⁺ ‖z - w‖ := by
  dsimp only [truncLogKernelℂ, truncLogPosKernelℂ]
  have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
  rcases le_or_gt ‖z - w‖ 1 with h1 | h1
  · have hmax : max (Real.exp (-(M : ℝ))) ‖z - w‖ ≤ 1 := max_le hexp_le h1
    rw [min_eq_right hmax, (Real.posLog_eq_zero_iff ‖z - w‖).mpr
      (by rwa [abs_of_nonneg (norm_nonneg _)]), sub_zero]
  · have hmax : max (Real.exp (-(M : ℝ))) ‖z - w‖ = ‖z - w‖ := max_eq_right (hexp_le.trans h1.le)
    have hmin : min 1 (max (Real.exp (-(M : ℝ))) ‖z - w‖) = 1 :=
      min_eq_left (le_max_of_le_right h1.le)
    rw [hmin, Real.log_one, neg_zero, zero_sub, hmax,
      Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le)]

private lemma truncLogPosKernelℂ_nonneg (M : ℕ) (z w : ℂ) : 0 ≤ truncLogPosKernelℂ M z w := by
  dsimp only [truncLogPosKernelℂ]
  rw [neg_nonneg]
  exact Real.log_nonpos (lt_min one_pos ((Real.exp_pos _).trans_le (le_max_left _ _))).le
    (min_le_left _ _)

private lemma truncLogPosKernelℂ_mono {M N : ℕ} (hMN : M ≤ N) (z w : ℂ) :
    truncLogPosKernelℂ M z w ≤ truncLogPosKernelℂ N z w := by
  dsimp only [truncLogPosKernelℂ]
  rw [neg_le_neg_iff]
  have hexp : Real.exp (-(N : ℝ)) ≤ Real.exp (-(M : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hMN))
  exact Real.log_le_log (lt_min one_pos ((Real.exp_pos _).trans_le (le_max_left _ _)))
    (min_le_min le_rfl (max_le_max hexp le_rfl))

private lemma iSup_ofReal_truncLogPosKernelℂ (z w : ℂ) :
    ⨆ M : ℕ, ENNReal.ofReal (truncLogPosKernelℂ M z w) = extLogPosKernel z w := by
  by_cases hzw : z = w
  · subst hzw
    rw [extLogPosKernel_self]
    have heq (M : ℕ) : ENNReal.ofReal (truncLogPosKernelℂ M z z) = (M : ℝ≥0∞) := by
      simp only [truncLogPosKernelℂ, sub_self, norm_zero,
        max_eq_left (Real.exp_pos _).le, min_eq_right (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (Nat.cast_nonneg M))), Real.log_exp, neg_neg, ENNReal.ofReal_natCast]
    simp_rw [heq]
    exact ENNReal.iSup_natCast
  · have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    rw [extLogPosKernel_of_ne_eq_neg_log hzw]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_
      dsimp only [truncLogPosKernelℂ]
      rcases le_or_gt ‖z - w‖ 1 with h1 | h1
      · have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
        rw [min_eq_right (max_le hexp_le h1)]
        exact le_max_of_le_left (neg_le_neg (Real.log_le_log hpos (le_max_right _ _)))
      · rw [min_eq_left (le_max_of_le_right h1.le), Real.log_one, neg_zero]
        exact le_max_right _ _
    · obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, Real.exp (-(M₀ : ℝ)) ≤ ‖z - w‖ := by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge (-Real.log ‖z - w‖)
        refine ⟨M₀, ?_⟩
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr (by linarith)
      refine le_iSup_of_le M₀ (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [truncLogPosKernelℂ]
      rw [max_eq_right hM₀]
      rcases le_or_gt ‖z - w‖ 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_left (neg_nonneg.mpr (Real.log_nonpos hpos.le h1))]
      · rw [min_eq_left h1.le, Real.log_one, neg_zero,
          max_eq_right (neg_nonpos.mpr (Real.log_nonneg h1.le))]

private lemma continuous_truncLogKernelℂ (M : ℕ) :
    Continuous (fun p : ℂ × ℂ ↦ truncLogKernelℂ M p.1 p.2) := by
  dsimp only [truncLogKernelℂ]
  refine Continuous.neg (Continuous.log ?_ fun p ↦
    ((Real.exp_pos _).trans_le (le_max_left _ _)).ne')
  fun_prop

private lemma continuous_truncLogPosKernelℂ_snd (M : ℕ) (z : ℂ) :
    Continuous (fun w : ℂ ↦ truncLogPosKernelℂ M z w) := by
  dsimp only [truncLogPosKernelℂ]
  refine Continuous.neg (Continuous.log ?_ fun w ↦
    (lt_min one_pos ((Real.exp_pos _).trans_le (le_max_left _ _))).ne')
  fun_prop

private lemma bcf_integrable {μ : Measure ℂ} [IsFiniteMeasure μ] (f : ℂ →ᵇ ℝ) :
    Integrable f μ := f.integrable μ

private lemma continuous_integrable_of_compact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμK : μ Kᶜ = 0) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [mem_ae_iff.mpr hμK] with w hw
  exact hB w hw

/-- Vanishing of the limit measure outside a compact set `K` whenever the approximating sequence
vanishes outside `K` eventually and converges against `C_c(ℂ, ℝ)`. -/
theorem measure_compl_eq_zero_of_tendsto_compactlySupported {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμs : ∀ᶠ i in l, (μs i) Kᶜ = 0)
    (htend : ∀ f : C_c(ℂ, ℝ), Tendsto (fun i ↦ ∫ w, f w ∂(μs i)) l (𝓝 (∫ w, f w ∂μ))) :
    μ Kᶜ = 0 := by
  classical
  have hstep : ∀ x ∈ Kᶜ, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ Kᶜ ∧ μ U = 0 := by
    intro x hx
    obtain ⟨g, hgx, hg_comp, hg_supp, hg_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
        hK.isClosed.isOpen_compl (singleton_subset_iff.mpr hx)
    let φ : C_c(ℂ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg_comp⟩
    have hzero_on_K : ∀ w ∈ K, φ w = 0 := fun w hw ↦
      image_eq_zero_of_notMem_tsupport fun hw_supp ↦ hg_supp hw_supp hw
    have hint_ev : ∀ᶠ i in l, ∫ w, φ w ∂(μs i) = 0 := by
      filter_upwards [hμs] with i hi
      refine integral_eq_zero_of_ae ?_
      filter_upwards [mem_ae_iff.mpr hi] with w hw
      exact hzero_on_K w hw
    have hint_lim : ∫ w, φ w ∂μ = 0 :=
      tendsto_nhds_unique (htend φ) (tendsto_const_nhds.congr' (hint_ev.mono fun _ h ↦ h.symm))
    have hnonneg : 0 ≤ (φ : ℂ → ℝ) := fun w ↦ (hg_Icc w).1
    have hint_φ : Integrable (φ : ℂ → ℝ) μ := φ.toBoundedContinuousFunction.integrable μ
    have hae0 : (φ : ℂ → ℝ) =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hnonneg hint_φ).mp hint_lim
    let U : Set ℂ := {w : ℂ | 0 < φ w}
    refine ⟨U, isOpen_lt continuous_const φ.continuous, ?_, ?_, ?_⟩
    · have : φ x = 1 := hgx (mem_singleton x)
      simp [U, this]
    · intro w hw
      exact hg_supp (subset_tsupport _ (ne_of_gt hw))
    · refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hae0)
      exact ne_of_gt hw
  choose U hU using fun x : ℂ ↦
    show ∃ U : Set ℂ, x ∈ Kᶜ → IsOpen U ∧ x ∈ U ∧ U ⊆ Kᶜ ∧ μ U = 0 from
      if hx : x ∈ Kᶜ then let ⟨V, hV⟩ := hstep x hx; ⟨V, fun _ ↦ hV⟩
      else ⟨∅, fun h ↦ absurd h hx⟩
  have hU_nhds : ∀ x ∈ Kᶜ, U x ∈ 𝓝[Kᶜ] x := fun x hx ↦
    nhdsWithin_le_nhds ((hU x hx).1.mem_nhds (hU x hx).2.1)
  obtain ⟨t, ht_sub, ht_cnt, ht_cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU_nhds
  have : Countable t := ht_cnt.to_subtype
  refine measure_mono_null ht_cov ?_
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun x ↦ (hU x.val (ht_sub x.property)).2.2.2

private lemma exists_cutoff_compactlySupported_one_on (K : Set ℂ) (hK : IsCompact K) :
    ∃ χ : C_c(ℂ, ℝ), Set.EqOn χ 1 K ∧ ∀ w, χ w ∈ Set.Icc 0 1 := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max r 0 + 1
  have hKR : K ⊆ ball (0 : ℂ) R := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    calc ‖w‖ ≤ r := hr w hw
      _ ≤ max r 0 := le_max_left _ _
      _ < max r 0 + 1 := lt_add_one _
  obtain ⟨g, h1, hcomp, _, hIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_ball hKR
  exact ⟨⟨g, hasCompactSupport_def.mpr hcomp⟩, h1, hIcc⟩

/-- Convergence of integrals of truncated continuous kernels `truncLogKernelℂ M (z i) ·` against
`μs i` whenever `μs i` eventually vanishes outside a compact set `K`, converges on `C_c(ℂ, ℝ)` to
`μ`, and `z i → zStar`. -/
theorem tendsto_integral_truncLogKernelℂ {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμs_fin : ∀ᶠ i in l, IsFiniteMeasure (μs i))
    (hμs : ∀ᶠ i in l, (μs i) Kᶜ = 0)
    (htend : ∀ f : C_c(ℂ, ℝ), Tendsto (fun i ↦ ∫ w, f w ∂(μs i)) l (𝓝 (∫ w, f w ∂μ)))
    {z : ι → ℂ} {zStar : ℂ} (hz : Tendsto z l (𝓝 zStar)) (M : ℕ) :
    Tendsto (fun i ↦ ∫ w, truncLogKernelℂ M (z i) w ∂(μs i)) l
      (𝓝 (∫ w, truncLogKernelℂ M zStar w ∂μ)) := by
  have hμK : μ Kᶜ = 0 := measure_compl_eq_zero_of_tendsto_compactlySupported hK hμs htend
  obtain ⟨χ, hχ1, hχIcc⟩ := exists_cutoff_compactlySupported_one_on K hK
  let fM : C_c(ℂ, ℝ) :=
    { toFun := fun w ↦ χ w * truncLogKernelℂ M zStar w
      continuous_toFun := χ.continuous.mul
        ((continuous_truncLogKernelℂ M).comp (continuous_const.prodMk continuous_id))
      hasCompactSupport' := χ.hasCompactSupport.mul_right }
  have hfM_tend : Tendsto (fun i ↦ ∫ w, fM w ∂(μs i)) l (𝓝 (∫ w, fM w ∂μ)) := htend fM
  have hfM_μ : ∫ w, fM w ∂μ = ∫ w, truncLogKernelℂ M zStar w ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hμK] with w hw
    simp [fM, hχ1 hw]
  have hfM_μs : ∀ᶠ i in l, ∫ w, fM w ∂(μs i) = ∫ w, truncLogKernelℂ M zStar w ∂(μs i) := by
    filter_upwards [hμs] with i hi
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hi] with w hw
    simp [fM, hχ1 hw]
  have hkm_star : Tendsto (fun i ↦ ∫ w, truncLogKernelℂ M zStar w ∂(μs i)) l
      (𝓝 (∫ w, truncLogKernelℂ M zStar w ∂μ)) := by
    rw [← hfM_μ]; exact hfM_tend.congr' hfM_μs
  have hmass_bdd : ∀ᶠ i in l, (μs i).real K ≤ ∫ w, χ w ∂μ + 1 := by
    have hχ_tend := (Metric.tendsto_nhds.mp (htend χ)) 1 one_pos
    filter_upwards [hχ_tend, hμs_fin] with i hi hi_fin
    have hχ_int : Integrable (χ : ℂ → ℝ) (μs i) :=
      @bcf_integrable (μs i) hi_fin χ.toBoundedContinuousFunction
    have hle : (μs i).real K ≤ ∫ w, χ w ∂(μs i) := by
      calc (μs i).real K = ∫ _w in K, (1 : ℝ) ∂(μs i) := by simp [Measure.real]
        _ = ∫ w in K, χ w ∂(μs i) := setIntegral_congr_fun hK.measurableSet fun w hw ↦ (hχ1 hw).symm
        _ ≤ ∫ w, χ w ∂(μs i) :=
            setIntegral_le_integral hχ_int (Eventually.of_forall fun w ↦ (hχIcc w).1)
    rw [Real.dist_eq] at hi
    linarith [(abs_lt.mp hi).2]
  have hdiff_zero : Tendsto (fun i ↦
      (∫ w, truncLogKernelℂ M (z i) w ∂(μs i)) - ∫ w, truncLogKernelℂ M zStar w ∂(μs i))
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := max (∫ w, χ w ∂μ + 1) 1
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    let η : ℝ := ε / (2 * C)
    have hη_pos : 0 < η := div_pos hε (mul_pos two_pos hC_pos)
    have hK_unif : ∀ᶠ p : ℂ in 𝓝 zStar, ∀ w ∈ K,
        |truncLogKernelℂ M p w - truncLogKernelℂ M zStar w| ≤ η := by
      have hcont : ContinuousOn (fun q : ℂ × ℂ ↦ truncLogKernelℂ M q.1 q.2)
          (closedBall zStar 1 ×ˢ K) := (continuous_truncLogKernelℂ M).continuousOn
      have huc := ((isCompact_closedBall zStar 1).prod hK).uniformContinuousOn_of_continuous hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
      filter_upwards [closedBall_mem_nhds zStar zero_lt_one, ball_mem_nhds zStar hδ_pos]
        with p hp1 hpδ w hw
      have hdist : dist (p, w) (zStar, w) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨mem_ball.mp hpδ, by simpa using hδ_pos⟩
      have hle := hδ (p, w) ⟨hp1, hw⟩ (zStar, w) ⟨mem_closedBall_self zero_le_one, hw⟩ hdist
      rw [Real.dist_eq] at hle
      exact hle.le
    filter_upwards [hz.eventually hK_unif, hμs_fin, hμs, hmass_bdd]
      with i hi_unif hi_fin hi_supp hi_mass
    have hint1 : Integrable (fun w ↦ truncLogKernelℂ M (z i) w) (μs i) :=
      @continuous_integrable_of_compact (μs i) hi_fin K hK hi_supp _
        ((continuous_truncLogKernelℂ M).comp (continuous_const.prodMk continuous_id))
    have hint2 : Integrable (fun w ↦ truncLogKernelℂ M zStar w) (μs i) :=
      @continuous_integrable_of_compact (μs i) hi_fin K hK hi_supp _
        ((continuous_truncLogKernelℂ M).comp (continuous_const.prodMk continuous_id))
    rw [Real.dist_eq, sub_zero, ← integral_sub hint1 hint2]
    have hμK_ne : (μs i) K ≠ ⊤ :=
      ((measure_mono (subset_univ K)).trans_lt hi_fin.measure_univ_lt_top).ne
    have hnorm_le : ‖∫ w, (truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w) ∂(μs i)‖ ≤
        η * (μs i).real K := by
      calc ‖∫ w, (truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w) ∂(μs i)‖
          ≤ ∫ w, ‖truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w‖ ∂(μs i) :=
            norm_integral_le_integral_norm _
        _ = ∫ w in K, ‖truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w‖ ∂(μs i) := by
            have hae : (fun w ↦ ‖truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w‖) =ᵐ[μs i]
                Set.indicator K
                  (fun w ↦ ‖truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w‖) := by
              filter_upwards [mem_ae_iff.mpr hi_supp] with w hw
              simp [Set.indicator_of_mem hw]
            rw [integral_congr_ae hae, integral_indicator hK.measurableSet]
        _ ≤ ∫ _w in K, η ∂(μs i) :=
            setIntegral_mono_on (hint1.sub hint2).norm.integrableOn
              (integrableOn_const (C := η) hμK_ne) hK.measurableSet
              fun w hw ↦ (Real.norm_eq_abs _).le.trans (hi_unif w hw)
        _ = η * (μs i).real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc |∫ w, (truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w) ∂(μs i)|
        = ‖∫ w, (truncLogKernelℂ M (z i) w - truncLogKernelℂ M zStar w) ∂(μs i)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ η * (μs i).real K := hnorm_le
      _ ≤ η * C := mul_le_mul_of_nonneg_left (hi_mass.trans (le_max_left _ _)) hη_pos.le
      _ = ε / 2 := by dsimp [η]; field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  simpa using hdiff_zero.add hkm_star

/-- **Extended Principle of Descent** (complex measures): without any non-atomic or integrability
assumptions, `extLogPotentialℂ μ zStar ≤ Filter.liminf (fun i ↦ extLogPotentialℂ (μs i) (z i)) l`
for every compactly supported weakly/vaguely convergent net of finite Borel measures. -/
theorem extLogPotentialℂ_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμs_fin : ∀ᶠ i in l, IsFiniteMeasure (μs i))
    (hμs : ∀ᶠ i in l, (μs i) Kᶜ = 0)
    (htend : ∀ f : C_c(ℂ, ℝ), Tendsto (fun i ↦ ∫ w, f w ∂(μs i)) l (𝓝 (∫ w, f w ∂μ)))
    {z : ι → ℂ} {zStar : ℂ} (hz : Tendsto z l (𝓝 zStar)) :
    extLogPotentialℂ μ zStar ≤ Filter.liminf (fun i ↦ extLogPotentialℂ (μs i) (z i)) l := by
  have hμK : μ Kᶜ = 0 := measure_compl_eq_zero_of_tendsto_compactlySupported hK hμs htend
  have hneg_fin : ∫⁻ w, ENNReal.ofReal (log⁺ ‖zStar - w‖) ∂μ < ⊤ :=
    lintegral_posLog_lt_top_of_compact hK hμK zStar
  lift ∫⁻ w, ENNReal.ofReal (log⁺ ‖zStar - w‖) ∂μ to ℝ≥0 using hneg_fin.ne with b hb
  have hb_eq : ∫ w, log⁺ ‖zStar - w‖ ∂μ = (b : ℝ) := by
    have hint := integrable_posLog_norm_sub_of_compact hK hμK zStar
    have heq := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
    rw [← hb] at heq
    have hnn : 0 ≤ ∫ w, log⁺ ‖zStar - w‖ ∂μ := integral_nonneg fun _ ↦ Real.posLog_nonneg
    calc ∫ w, log⁺ ‖zStar - w‖ ∂μ
        = (ENNReal.ofReal (∫ w, log⁺ ‖zStar - w‖ ∂μ)).toReal := (ENNReal.toReal_ofReal hnn).symm
      _ = ((b : ℝ≥0∞)).toReal := by rw [heq]
      _ = (b : ℝ) := by simp
  have hM_bound : ∀ M : ℕ,
      ((∫ w, truncLogKernelℂ M zStar w ∂μ : ℝ) : EReal) ≤
        Filter.liminf (fun i ↦ extLogPotentialℂ (μs i) (z i)) l := by
    intro M
    have htM := tendsto_integral_truncLogKernelℂ hK hμs_fin hμs htend hz M
    have htM_E : Tendsto (fun i ↦ ((∫ w, truncLogKernelℂ M (z i) w ∂(μs i) : ℝ) : EReal)) l
        (𝓝 ((∫ w, truncLogKernelℂ M zStar w ∂μ : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr htM
    rw [← htM_E.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hμs_fin, hμs] with i hi_fin hi_supp
    have hpos_i : Integrable (fun w ↦ truncLogPosKernelℂ M (z i) w) (μs i) :=
      @continuous_integrable_of_compact (μs i) hi_fin K hK hi_supp _
        (continuous_truncLogPosKernelℂ_snd M (z i))
    have hneg_i : Integrable (fun w ↦ log⁺ ‖z i - w‖) (μs i) :=
      @integrable_posLog_norm_sub_of_compact (μs i) hi_fin K hK hi_supp (z i)
    have hsplit_i : ∫ w, truncLogKernelℂ M (z i) w ∂(μs i) =
        (∫ w, truncLogPosKernelℂ M (z i) w ∂(μs i)) - ∫ w, log⁺ ‖z i - w‖ ∂(μs i) := by
      simp_rw [truncLogKernelℂ_eq_truncLogPosKernelℂ_sub_posLog]
      exact integral_sub hpos_i hneg_i
    have hpos_lint_le : ((∫ w, truncLogPosKernelℂ M (z i) w ∂(μs i) : ℝ) : EReal) ≤
        ((∫⁻ w, extLogPosKernel (z i) w ∂(μs i) : ℝ≥0∞) : EReal) := by
      have h1 : ENNReal.ofReal (∫ w, truncLogPosKernelℂ M (z i) w ∂(μs i)) =
          ∫⁻ w, ENNReal.ofReal (truncLogPosKernelℂ M (z i) w) ∂(μs i) :=
        ofReal_integral_eq_lintegral_ofReal hpos_i
          (Eventually.of_forall fun w ↦ truncLogPosKernelℂ_nonneg M (z i) w)
      have h2 : ∫⁻ w, ENNReal.ofReal (truncLogPosKernelℂ M (z i) w) ∂(μs i) ≤
          ∫⁻ w, extLogPosKernel (z i) w ∂(μs i) := by
        refine lintegral_mono fun w ↦ ?_
        rw [← iSup_ofReal_truncLogPosKernelℂ (z i) w]
        exact le_iSup (fun n : ℕ ↦ ENNReal.ofReal (truncLogPosKernelℂ n (z i) w)) M
      have h3 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h1.trans_le h2)
      rwa [EReal.coe_ennreal_ofReal,
        max_eq_left (integral_nonneg fun w ↦ truncLogPosKernelℂ_nonneg M (z i) w)] at h3
    have hneg_lint_eq : ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z i - w‖) ∂(μs i) : ℝ≥0∞) : EReal) =
        ((∫ w, log⁺ ‖z i - w‖ ∂(μs i) : ℝ) : EReal) := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hneg_i
        (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
      rw [← h1, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun _ ↦ Real.posLog_nonneg)]
    rw [hsplit_i, EReal.coe_sub, extLogPotentialℂ_def, hneg_lint_eq]
    exact EReal.sub_le_sub hpos_lint_le le_rfl
  have hM_eq (M : ℕ) : ((∫ w, truncLogKernelℂ M zStar w ∂μ : ℝ) : EReal) =
      ((∫⁻ w, ENNReal.ofReal (truncLogPosKernelℂ M zStar w) ∂μ : ℝ≥0∞) : EReal) -
        ((b : ℝ) : EReal) := by
    have hpos_s : Integrable (fun w ↦ truncLogPosKernelℂ M zStar w) μ :=
      continuous_integrable_of_compact hK hμK (continuous_truncLogPosKernelℂ_snd M zStar)
    have hneg_s := integrable_posLog_norm_sub_of_compact hK hμK zStar
    simp_rw [truncLogKernelℂ_eq_truncLogPosKernelℂ_sub_posLog]
    rw [integral_sub hpos_s hneg_s, hb_eq, EReal.coe_sub,
      ← ofReal_integral_eq_lintegral_ofReal hpos_s
        (Eventually.of_forall fun w ↦ truncLogPosKernelℂ_nonneg M zStar w),
      EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg fun w ↦ truncLogPosKernelℂ_nonneg M zStar w)]
  have hmon : Monotone (fun M w ↦ ENNReal.ofReal (truncLogPosKernelℂ M zStar w)) :=
    fun _ _ hMN w ↦ ENNReal.ofReal_le_ofReal (truncLogPosKernelℂ_mono hMN zStar w)
  have hmeas_M (M : ℕ) : Measurable (fun w ↦ ENNReal.ofReal (truncLogPosKernelℂ M zStar w)) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_truncLogPosKernelℂ_snd M zStar).measurable
  have hiSup_lint : ⨆ M : ℕ, ∫⁻ w, ENNReal.ofReal (truncLogPosKernelℂ M zStar w) ∂μ =
      ∫⁻ w, extLogPosKernel zStar w ∂μ := by
    rw [← lintegral_iSup hmeas_M hmon]
    refine lintegral_congr fun w ↦ ?_
    exact iSup_ofReal_truncLogPosKernelℂ zStar w
  have hiSup_le : ((∫⁻ w, extLogPosKernel zStar w ∂μ : ℝ≥0∞) : EReal) ≤
      Filter.liminf (fun i ↦ extLogPotentialℂ (μs i) (z i)) l + ((b : ℝ) : EReal) := by
    rw [← hiSup_lint]
    have hsup_tend : Tendsto (fun M : ℕ ↦
        ((∫⁻ w, ENNReal.ofReal (truncLogPosKernelℂ M zStar w) ∂μ : ℝ≥0∞) : EReal)) atTop
        (𝓝 (((⨆ M : ℕ,
          ∫⁻ w, ENNReal.ofReal (truncLogPosKernelℂ M zStar w) ∂μ : ℝ≥0∞) : EReal))) := by
      rw [EReal.tendsto_coe_ennreal]
      exact tendsto_atTop_iSup fun _ _ h ↦ lintegral_mono (hmon h)
    refine le_of_tendsto hsup_tend (Eventually.of_forall fun M ↦ ?_)
    have h1 := hM_bound M
    rw [hM_eq M] at h1
    exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot b))
      (Or.inl (EReal.coe_ne_top b))).mp h1
  have hres := EReal.sub_le_sub hiSup_le (le_rfl : ((b : ℝ) : EReal) ≤ b)
  rw [extLogPotentialℂ_def, ← hb, EReal.coe_nnreal_eq_coe_real]
  calc ((∫⁻ w, extLogPosKernel zStar w ∂μ : ℝ≥0∞) : EReal) - ((b : ℝ) : EReal)
      ≤ (Filter.liminf (fun i ↦ extLogPotentialℂ (μs i) (z i)) l + ((b : ℝ) : EReal)) -
          ((b : ℝ) : EReal) := hres
    _ = Filter.liminf (fun i ↦ extLogPotentialℂ (μs i) (z i)) l := EReal.add_sub_cancel_right

/-- Lower semicontinuity of `extLogPotentialℂ η` on `ℂ` for any fixed compactly supported finite
Borel measure `η` on `ℂ` (`(i)`). -/
theorem lowerSemicontinuous_extLogPotentialℂ {η : Measure ℂ} [IsFiniteMeasure η]
    {K : Set ℂ} (hK : IsCompact K) (hη : η Kᶜ = 0) :
    LowerSemicontinuous (extLogPotentialℂ η) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro zStar
  exact extLogPotentialℂ_le_liminf_of_tendsto (l := 𝓝 zStar) hK
    (Eventually.of_forall fun _ ↦ inferInstance) (Eventually.of_forall fun _ ↦ hη)
    (fun _ ↦ tendsto_const_nhds) tendsto_id

/-- **Extended Principle of Descent** (real measures via `C_c(ℝ, ℝ)` convergence). -/
theorem extLogPotential_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {νs : ι → Measure ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hνs_fin : ∀ᶠ i in l, IsFiniteMeasure (νs i))
    (hνs : ∀ᶠ i in l, (νs i) Kᶜ = 0)
    (htend : ∀ f : C_c(ℝ, ℝ), Tendsto (fun i ↦ ∫ t, f t ∂(νs i)) l (𝓝 (∫ t, f t ∂ν)))
    {z : ι → ℂ} {zStar : ℂ} (hz : Tendsto z l (𝓝 zStar)) :
    extLogPotential ν zStar ≤ Filter.liminf (fun i ↦ extLogPotential (νs i) (z i)) l := by
  have hKC : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
  have hfinC : ∀ᶠ i in l, IsFiniteMeasure ((νs i).map Complex.ofReal) :=
    hνs_fin.mono fun i hi ↦ @Measure.isFiniteMeasure_map ℝ ℂ _ _ (νs i) hi Complex.ofReal
  have hsuppC : ∀ᶠ i in l, ((νs i).map Complex.ofReal) (Complex.ofReal '' K)ᶜ = 0 :=
    hνs.mono fun _ hi ↦ map_ofReal_compl_null hK hi
  have htendC : ∀ f : C_c(ℂ, ℝ),
      Tendsto (fun i ↦ ∫ w, f w ∂((νs i).map Complex.ofReal)) l
        (𝓝 (∫ w, f w ∂(ν.map Complex.ofReal))) := by
    intro f
    have hcomp_supp : HasCompactSupport (fun t : ℝ ↦ f (t : ℂ)) :=
      f.hasCompactSupport.comp_isClosedEmbedding Complex.isometry_ofReal.isClosedEmbedding
    let fR : C_c(ℝ, ℝ) :=
      { toFun := fun t ↦ f (t : ℂ)
        continuous_toFun := f.continuous.comp Complex.continuous_ofReal
        hasCompactSupport' := hcomp_supp }
    have hmap_ν : ∫ w, f w ∂(ν.map Complex.ofReal) = ∫ t, fR t ∂ν :=
      integral_map Complex.measurable_ofReal.aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hmap_νs (i : ι) : ∫ w, f w ∂((νs i).map Complex.ofReal) = ∫ t, fR t ∂(νs i) :=
      integral_map Complex.measurable_ofReal.aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    simp_rw [hmap_νs, hmap_ν]
    exact htend fR
  exact extLogPotentialℂ_le_liminf_of_tendsto hKC hfinC hsuppC htendC hz

/-- **Extended Principle of Descent** (real measures via weak-* convergence on `ℝ →ᵇ ℝ`). -/
theorem extLogPotential_le_liminf_of_tendsto_bcf {ι : Type*} {l : Filter ι} [l.NeBot]
    {νs : ι → Measure ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (hK : IsCompact K) (hνs_fin : ∀ᶠ i in l, IsFiniteMeasure (νs i))
    (hνs : ∀ᶠ i in l, (νs i) Kᶜ = 0)
    (htend : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i ↦ ∫ t, f t ∂(νs i)) l (𝓝 (∫ t, f t ∂ν)))
    {z : ι → ℂ} {zStar : ℂ} (hz : Tendsto z l (𝓝 zStar)) :
    extLogPotential ν zStar ≤ Filter.liminf (fun i ↦ extLogPotential (νs i) (z i)) l :=
  extLogPotential_le_liminf_of_tendsto hK hνs_fin hνs
    (fun f ↦ htend f.toBoundedContinuousFunction) hz

/-- Lower semicontinuity of `extLogPotential η` on `ℂ` for any fixed compactly supported finite
Borel measure `η` on `ℝ`. -/
theorem lowerSemicontinuous_extLogPotential {η : Measure ℝ} [IsFiniteMeasure η]
    {K : Set ℝ} (hK : IsCompact K) (hη : η Kᶜ = 0) :
    LowerSemicontinuous (extLogPotential η) :=
  lowerSemicontinuous_extLogPotentialℂ (hK.image Complex.continuous_ofReal)
    (map_ofReal_compl_null hK hη)

end MeasureTheory
