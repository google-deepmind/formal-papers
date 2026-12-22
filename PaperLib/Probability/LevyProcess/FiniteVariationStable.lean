/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LevyProcess.FiniteVariationProcess

import PaperLib.Probability.LevyProcess.FiniteVariationJumps
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Finite-Variation Two-Sided $\alpha$-Stable Lévy Processes ($0 < \alpha < 1$)

Canonical Poisson random measure construction and scaling theory for finite-variation two-sided
$\alpha$-stable Lévy processes ($0 < \alpha < 1$, $d_1, d_2 \ge 0$, linear drift $a \in \mathbb{R}$)
under `twoSidedStableLevyMeasure α d₁ d₂`:
$$\nu(du) = \left(\mathbf{1}_{\{u > 0\}} \frac{d_1}{u^{1+\alpha}}
  + \mathbf{1}_{\{u < 0\}} \frac{d_2}{|u|^{1+\alpha}}\right) du.$$
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `ProbabilityTheory.fvStableIntensity`: space-time Poisson intensity
  `(volume.restrict (Ioi 0)).prod (twoSidedStableLevyMeasure α d₁ d₂)`.
- `ProbabilityTheory.fvStableLaw`: canonical Poisson random measure law on `Measure (ℝ × ℝ)` for
  `twoSidedStableLevyMeasure α d₁ d₂`.
- `ProbabilityTheory.fvStableScaleMap`: space-time rescaling `(s, u) ↦ (ε ^ α * s, ε * u)`.
- `ProbabilityTheory.fvPrmRescaledD01`: time-rescaled `SkorokhodD01` trajectory
  `t ↦ fvPrmProcess a S (c * t) ω` for `c ≥ 0`.

## Main results

- `ProbabilityTheory.isPoissonRandomMeasure_fvStableLaw`,
  `ProbabilityTheory.isLevyProcess_fvPrmProcess_fvStableLaw`:
  canonical PRM intensity, probability law, and càdlàg Lévy process property for `0 < α < 1`.
- `ProbabilityTheory.twoSidedStableLevyMeasure_Ioi`,
  `ProbabilityTheory.twoSidedStableLevyMeasure_Iio`,
  `ProbabilityTheory.twoSidedStableLevyMeasure_abs_gt`,
  `ProbabilityTheory.hasLaw_jumpCountGt_fvStableLaw`:
  exact half-line and tail intensities `(d₁ + d₂) / α * r ^ (-α)` and exact Poisson jump-count
  laws on `[0, 1]`.
- `ProbabilityTheory.lintegral_abs_Icc_twoSidedStableLevyMeasure`,
  `ProbabilityTheory.integrable_fvPrmProcess_small_fvStableLaw`,
  `ProbabilityTheory.integral_abs_fvPrmProcess_small_le_fvStableLaw`:
  exact small-jump first-moment formula `(d₁ + d₂) / (1 - α) * ε ^ (1 - α)` and $L^1$ bound
  `E |X_ε(t)| ≤ t * ((d₁ + d₂) / (1 - α) * ε ^ (1 - α))`.
- `ProbabilityTheory.map_fvStableIntensity_fvStableScaleMap`,
  `ProbabilityTheory.map_fvStableLaw_fvStableScaleMap`,
  `ProbabilityTheory.identDistrib_fvPrmD01_small_scaling`:
  exact $1 / \alpha$-self-similarity on configuration space and `SkorokhodD01` without drift.
- `ProbabilityTheory.identDistrib_restrict_Ioc_one_finitePoissonLaw`:
  exact distributional representation of `(0, 1] × B` large-jump point configurations via
  `TauCeti.Probability.finitePoissonLaw`.

## References

- G. Samorodnitsky and M. S. Taqqu, *Stable Non-Gaussian Random Processes*, CRC Press, 2017,
  `doi:10.1201/9780203738818`.
- D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press,
  2009, `doi:10.1017/cbo9780511809781`.
- A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  `doi:10.1007/978-3-642-37632-0`.
- J. Rosiński, *Tempering stable processes*, Stochastic Process. Appl. **117** (2007), 677–707,
  `doi:10.1016/j.spa.2006.10.003`.
- W. E. Pruitt, *The growth of random walks and Lévy processes*, Ann. Probab. **9** (1981),
  948–956, `doi:10.1214/aop/1176994266`.
* Viktor Khamzin, Mikhail Lifshits, *Estimates of $mm$-entropy of a stable Lévy process*,
  arXiv:2605.28204 (2026) (source licensed under CC BY 4.0).

## Tags

Lévy process, alpha-stable process, finite variation, Poisson random measure, self-similarity,
Skorokhod space
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure finitePoissonLaw
  isPoissonRandomMeasure_finitePoissonLaw)
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace ProbabilityTheory

/-! ### Stable PRM intensity, law, and exact tail / small-jump moments -/

section StableTailAndL1

/-- Space-time Poisson intensity
`(volume.restrict (Ioi 0)).prod (twoSidedStableLevyMeasure α d₁ d₂)`. -/
@[expose] def fvStableIntensity (α d₁ d₂ : ℝ) : Measure (ℝ × ℝ) :=
  fvPrmIntensity (twoSidedStableLevyMeasure α d₁ d₂)

/-- Definitional unfolding of `ProbabilityTheory.fvStableIntensity`. -/
theorem fvStableIntensity_def (α d₁ d₂ : ℝ) :
    fvStableIntensity α d₁ d₂ = fvPrmIntensity (twoSidedStableLevyMeasure α d₁ d₂) := rfl

instance instSigmaFiniteFvStableIntensity (α d₁ d₂ : ℝ) :
    SigmaFinite (fvStableIntensity α d₁ d₂) := by
  rw [fvStableIntensity_def]; infer_instance

/-- Canonical Poisson random measure law on `Measure (ℝ × ℝ)` for a two-sided `α`-stable
Lévy measure. -/
@[expose] def fvStableLaw (α d₁ d₂ : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  fvPrmLaw (twoSidedStableLevyMeasure α d₁ d₂)

/-- Definitional unfolding of `ProbabilityTheory.fvStableLaw`. -/
theorem fvStableLaw_def (α d₁ d₂ : ℝ) :
    fvStableLaw α d₁ d₂ = fvPrmLaw (twoSidedStableLevyMeasure α d₁ d₂) := rfl

instance instIsProbabilityMeasureFvStableLaw (α d₁ d₂ : ℝ) :
    IsProbabilityMeasure (fvStableLaw α d₁ d₂) := by
  rw [fvStableLaw_def]; infer_instance

/-- Under `fvStableLaw α d₁ d₂`, the identity coordinate map is a Poisson random measure with
intensity `fvStableIntensity α d₁ d₂`. -/
theorem isPoissonRandomMeasure_fvStableLaw (α d₁ d₂ : ℝ) :
    IsPoissonRandomMeasure (fvStableLaw α d₁ d₂) id (fvStableIntensity α d₁ d₂) :=
  isPoissonRandomMeasure_fvPrmLaw (twoSidedStableLevyMeasure α d₁ d₂)

/-- For `0 < α < 1` and `d₁, d₂ ≥ 0`, `fvPrmProcess a S` is a càdlàg Lévy process under
`fvStableLaw α d₁ d₂`. -/
theorem isLevyProcess_fvPrmProcess_fvStableLaw {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    IsLevyProcess (fvStableLaw α d₁ d₂) (fvPrmProcess a S) :=
  isLevyProcess_fvPrmProcess (isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1
    hd₁ hd₂) a hS

/-- Exact positive-tail measure of `alphaStableLevyMeasure α c` above `r > 0`:
`c / α * r ^ (-α)`. -/
theorem alphaStableLevyMeasure_Ioi {α c r : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hc : 0 ≤ c)
    (hr : 0 < r) :
    alphaStableLevyMeasure α c (Ioi r) = ENNReal.ofReal (c / α * r ^ (-α)) := by
  rcases hc.eq_or_lt with rfl | hcp
  · have hzero : alphaStableLevyMeasure α 0 = 0 := by
      rw [alphaStableLevyMeasure_def]
      exact (withDensity_congr_ae (ae_of_all _ fun _ ↦ by
        simp [alphaStableLevyDensity_def])).trans withDensity_zero
    simp [hzero]
  · have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
    rw [alphaStableLevyMeasure_eq_smul_stableLevyMeasure hα0 hα2 hcp, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul,
      TauCeti.Probability.stableLevyMeasure_Ioi ⟨hα0, hα2⟩ (by norm_num) hr,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hcp.le Real.pi_pos.le)
        (mul_nonneg (mul_nonneg (by norm_num) hΓ_pos.le) hsin_pos.le))]
    congr 1
    have hsin : Real.sin (Real.pi * α / 2) ≠ 0 := hsin_pos.ne'
    have hΓ : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
    rw [Real.rpow_neg hr.le]
    field_simp [hsin, hΓ, hpi, hα0.ne', hrα]
    ring

/-- The one-sided `alphaStableLevyMeasure α c` assigns zero mass to `(-∞, 0]`. -/
theorem alphaStableLevyMeasure_Iic_zero (α c : ℝ) :
    alphaStableLevyMeasure α c (Iic (0 : ℝ)) = 0 := by
  rw [alphaStableLevyMeasure_def, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by
    simp [alphaStableLevyDensity_of_nonpos hx]

/-- Exact positive-tail measure of `twoSidedStableLevyMeasure α d₁ d₂` above `r > 0`. -/
theorem twoSidedStableLevyMeasure_Ioi {α d₁ d₂ r : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd₁ : 0 ≤ d₁)
    (hr : 0 < r) :
    twoSidedStableLevyMeasure α d₁ d₂ (Ioi r) = ENNReal.ofReal (d₁ / α * r ^ (-α)) := by
  rw [twoSidedStableLevyMeasure_eq_add, add_apply,
    Measure.map_apply measurable_neg measurableSet_Ioi]
  have hzero : alphaStableLevyMeasure α d₂ (Neg.neg ⁻¹' Ioi r) = 0 := by
    refine le_antisymm ?_ zero_le
    calc alphaStableLevyMeasure α d₂ (Neg.neg ⁻¹' Ioi r)
        ≤ alphaStableLevyMeasure α d₂ (Iic (0 : ℝ)) :=
          measure_mono fun x hx ↦ (mem_Iic).mpr (by linarith [show r < -x from hx])
      _ = 0 := alphaStableLevyMeasure_Iic_zero α d₂
  rw [hzero, add_zero]
  exact alphaStableLevyMeasure_Ioi hα0 hα2 hd₁ hr

/-- Exact negative-tail measure of `twoSidedStableLevyMeasure α d₁ d₂` below `-r < 0`. -/
theorem twoSidedStableLevyMeasure_Iio {α d₁ d₂ r : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd₂ : 0 ≤ d₂)
    (hr : 0 < r) :
    twoSidedStableLevyMeasure α d₁ d₂ (Iio (-r)) = ENNReal.ofReal (d₂ / α * r ^ (-α)) := by
  rw [twoSidedStableLevyMeasure_eq_add, add_apply,
    Measure.map_apply measurable_neg measurableSet_Iio]
  have hzero : alphaStableLevyMeasure α d₁ (Iio (-r)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc alphaStableLevyMeasure α d₁ (Iio (-r))
        ≤ alphaStableLevyMeasure α d₁ (Iic (0 : ℝ)) :=
          measure_mono fun x hx ↦ (mem_Iic).mpr (by linarith [show x < -r from hx])
      _ = 0 := alphaStableLevyMeasure_Iic_zero α d₁
  have hpre : Neg.neg ⁻¹' Iio (-r) = Ioi r := by ext x; simp
  rw [hzero, zero_add, hpre]
  exact alphaStableLevyMeasure_Ioi hα0 hα2 hd₂ hr

/-- Exact total tail measure `G(r) = (d₁ + d₂) / α * r ^ (-α)` of jumps of magnitude strictly
exceeding `r > 0` under `twoSidedStableLevyMeasure α d₁ d₂`. -/
theorem twoSidedStableLevyMeasure_abs_gt {α d₁ d₂ r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hr : 0 < r) :
    twoSidedStableLevyMeasure α d₁ d₂ {u : ℝ | r < |u|} =
      ENNReal.ofReal ((d₁ + d₂) / α * r ^ (-α)) := by
  have hset : {u : ℝ | r < |u|} = Iio (-r) ∪ Ioi r := by
    ext u; simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg, or_comm]
  have hdisj : Disjoint (Iio (-r)) (Ioi r) :=
    disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [show u < -r from hu1, show r < u from hu2]
  rw [hset, measure_union hdisj measurableSet_Ioi,
    twoSidedStableLevyMeasure_Iio hα0 hα2 hd₂ hr,
    twoSidedStableLevyMeasure_Ioi hα0 hα2 hd₁ hr,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Finiteness of the tail Lévy measure `{u | r < |u|}` for `0 < α < 2` and `r > 0`. -/
theorem twoSidedStableLevyMeasure_abs_gt_ne_top {α d₁ d₂ r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hr : 0 < r) :
    twoSidedStableLevyMeasure α d₁ d₂ {u : ℝ | r < |u|} ≠ ∞ := by
  rw [twoSidedStableLevyMeasure_abs_gt hα0 hα2 hd₁ hd₂ hr]
  exact ENNReal.ofReal_ne_top

/-- Strict positivity of the tail Lévy measure `{u | r < |u|}` when `0 < d₁ + d₂` and `r > 0`. -/
theorem twoSidedStableLevyMeasure_abs_gt_pos {α d₁ d₂ r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (hr : 0 < r) :
    0 < twoSidedStableLevyMeasure α d₁ d₂ {u : ℝ | r < |u|} := by
  rw [twoSidedStableLevyMeasure_abs_gt hα0 hα2 hd₁ hd₂ hr]
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- Under `fvStableLaw α d₁ d₂`, the jump count `(fvPrmD01 a S ω).jumpCountGt r` on `[0, 1]`
follows a Poisson law with mean `(d₁ + d₂) / α * r ^ (-α)` whenever `{u | r < |u|} ⊆ S`. -/
theorem hasLaw_jumpCountGt_fvStableLaw {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {r : ℝ}
    (hr : 0 < r) (hsub : {u : ℝ | r < |u|} ⊆ S) :
    HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (fvPrmD01 a S ω).jumpCountGt r)
      (poissonMeasure (Real.toNNReal ((d₁ + d₂) / α * r ^ (-α)))) (fvStableLaw α d₁ d₂) := by
  have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
  have hlaw := hasLaw_jumpCountGt_fvPrmD01 hfv a hS hr
  rw [inter_eq_right.mpr hsub,
    twoSidedStableLevyMeasure_abs_gt hα0 (by linarith) hd₁ hd₂ hr] at hlaw
  rw [fvStableLaw_def]
  simpa [ENNReal.ofReal] using hlaw

private lemma lintegral_abs_Ioc_alphaStableLevyMeasure {α c ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    ∫⁻ u in Ioc (0 : ℝ) ε, ENNReal.ofReal |u| ∂(alphaStableLevyMeasure α c) =
      ENNReal.ofReal (c / (1 - α) * ε ^ (1 - α)) := by
  rcases eq_or_lt_of_le hε with rfl | hεp
  · simp [Real.zero_rpow (sub_pos.mpr hα1).ne']
  have hrhs_eq :
      ∫⁻ u in Ioo (0 : ℝ) ε, ENNReal.ofReal (c * u ^ (-α)) ∂(volume : Measure ℝ) =
        ENNReal.ofReal (c / (1 - α) * ε ^ (1 - α)) := by
    have hint : IntegrableOn (fun u : ℝ ↦ c * u ^ (-α)) (Ioo 0 ε) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hεp).mpr (by linarith)).const_mul c
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) ε)] fun u ↦ c * u ^ (-α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg hc (Real.rpow_nonneg hu.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)), Real.zero_rpow (by linarith),
      sub_zero, show -α + 1 = 1 - α by ring]
    ring
  have hres_eq : (volume : Measure ℝ).restrict (Ioc 0 ε) = volume.restrict (Ioo 0 ε) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [alphaStableLevyMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) measurableSet_Ioc,
    hres_eq, ← hrhs_eq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  simp only [Pi.mul_apply, abs_of_pos hu.1]
  rcases hc.eq_or_lt with rfl | hcp
  · simp [alphaStableLevyDensity_def]
  · rw [alphaStableLevyDensity_of_pos hα0 (by linarith) hcp hu.1,
      ← ENNReal.ofReal_mul (div_nonneg hc (Real.rpow_nonneg hu.1.le _))]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg hu.1.le, mul_assoc, ← Real.rpow_add_one hu.1.ne']
    ring_nf

/-- Exact small-jump $L^1$ Lévy integral on `{u : ℝ | |u| ≤ ε}`:
`∫_{|u| ≤ ε} |u| dν = (d₁ + d₂) / (1 - α) * ε ^ (1 - α)` for `0 < α < 1`, `d₁, d₂ ≥ 0`,
and `ε ≥ 0`. -/
theorem lintegral_abs_Icc_twoSidedStableLevyMeasure {α d₁ d₂ ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hε : 0 ≤ ε) :
    ∫⁻ u in {u : ℝ | |u| ≤ ε}, ENNReal.ofReal |u| ∂(twoSidedStableLevyMeasure α d₁ d₂) =
      ENNReal.ofReal ((d₁ + d₂) / (1 - α) * ε ^ (1 - α)) := by
  have hsplit : {u : ℝ | |u| ≤ ε} = {0} ∪ (Ico (-ε) 0 ∪ Ioc 0 ε) := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, mem_Ico, mem_Ioc, abs_le]
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact ⟨fun ⟨h1, _⟩ ↦ Or.inr (Or.inl ⟨h1, hlt⟩),
        fun h ↦ h.elim (fun h0 ↦ absurd h0 hlt.ne)
          (fun h1 ↦ h1.elim (fun h2 ↦ ⟨h2.1, h2.2.le.trans hε⟩)
            fun h2 ↦ absurd hlt (not_lt_of_gt h2.1))⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨neg_nonpos.mpr hε, hε⟩⟩
    · exact ⟨fun ⟨_, h2⟩ ↦ Or.inr (Or.inr ⟨hgt, h2⟩),
        fun h ↦ h.elim (fun h0 ↦ absurd h0 hgt.ne')
          (fun h1 ↦ h1.elim (fun h2 ↦ absurd hgt (not_lt_of_gt h2.2))
            fun h2 ↦ ⟨(neg_nonpos.mpr hε).trans h2.1.le, h2.2⟩)⟩
  have hdisj1 : Disjoint ({(0 : ℝ)}) (Ico (-ε) 0 ∪ Ioc 0 ε) :=
    disjoint_singleton_left.mpr fun h ↦ h.elim (fun h1 ↦ h1.2.ne rfl) (fun h1 ↦ h1.1.ne' rfl)
  have hdisj2 : Disjoint (Ico (-ε) 0) (Ioc 0 ε) :=
    disjoint_left.mpr fun u h1 h2 ↦ not_lt_of_ge h1.2.le h2.1
  have h0_zero : ∫⁻ u in ({(0 : ℝ)} : Set ℝ), ENNReal.ofReal |u|
      ∂(twoSidedStableLevyMeasure α d₁ d₂) = 0 := by
    rw [lintegral_singleton]; simp
  have hpos_part : ∫⁻ u in Ioc (0 : ℝ) ε, ENNReal.ofReal |u|
      ∂(twoSidedStableLevyMeasure α d₁ d₂) = ENNReal.ofReal (d₁ / (1 - α) * ε ^ (1 - α)) := by
    rw [twoSidedStableLevyMeasure_eq_add, Measure.restrict_add, lintegral_add_measure,
      lintegral_abs_Ioc_alphaStableLevyMeasure hα0 hα1 hd₁ hε]
    have hzero : ∫⁻ u in Ioc (0 : ℝ) ε, ENNReal.ofReal |u|
        ∂((alphaStableLevyMeasure α d₂).map Neg.neg) = 0 := by
      rw [setLIntegral_map measurableSet_Ioc (by fun_prop) measurable_neg]
      refine le_antisymm ?_ zero_le
      calc ∫⁻ u in Neg.neg ⁻¹' Ioc 0 ε, ENNReal.ofReal |-u| ∂alphaStableLevyMeasure α d₂
          ≤ ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal |-u| ∂alphaStableLevyMeasure α d₂ :=
            lintegral_mono_set fun u hu ↦ (mem_Iic).mpr (by linarith [show 0 < -u from hu.1])
        _ = 0 := setLIntegral_measure_zero _ _ (alphaStableLevyMeasure_Iic_zero α d₂)
    rw [hzero, add_zero]
  have hneg_part : ∫⁻ u in Ico (-ε) 0, ENNReal.ofReal |u|
      ∂(twoSidedStableLevyMeasure α d₁ d₂) = ENNReal.ofReal (d₂ / (1 - α) * ε ^ (1 - α)) := by
    rw [twoSidedStableLevyMeasure_eq_add, Measure.restrict_add, lintegral_add_measure]
    have hzero : ∫⁻ u in Ico (-ε) 0, ENNReal.ofReal |u| ∂alphaStableLevyMeasure α d₁ = 0 := by
      refine le_antisymm ?_ zero_le
      calc ∫⁻ u in Ico (-ε) 0, ENNReal.ofReal |u| ∂alphaStableLevyMeasure α d₁
          ≤ ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal |u| ∂alphaStableLevyMeasure α d₁ :=
            lintegral_mono_set fun u hu ↦ (mem_Iic).mpr hu.2.le
        _ = 0 := setLIntegral_measure_zero _ _ (alphaStableLevyMeasure_Iic_zero α d₁)
    have hpre : Neg.neg ⁻¹' Ico (-ε) 0 = Ioc (0 : ℝ) ε := by
      ext u; simp only [mem_preimage, mem_Ico, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hzero, zero_add, setLIntegral_map measurableSet_Ico (by fun_prop) measurable_neg, hpre]
    simp_rw [abs_neg]
    exact lintegral_abs_Ioc_alphaStableLevyMeasure hα0 hα1 hd₂ hε
  rw [hsplit, lintegral_union (measurableSet_Ico.union measurableSet_Ioc) hdisj1,
    lintegral_union measurableSet_Ioc hdisj2, h0_zero, zero_add, hneg_part, hpos_part,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Bochner integrability of the small-jump stable process `fvPrmProcess 0 {u | |u| ≤ ε} t`. -/
theorem integrable_fvPrmProcess_small_fvStableLaw {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    Integrable (fvPrmProcess 0 {u : ℝ | |u| ≤ ε} t) (fvStableLaw α d₁ d₂) := by
  refine integrable_fvPrmProcess_zero (measurableSet_le continuous_abs.measurable measurable_const)
    ht ?_
  rw [lintegral_abs_Icc_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂ hε]
  exact ENNReal.ofReal_lt_top

/-- Exact first-moment $L^1$ bound for the small-jump stable process:
`E |X_ε(t)| ≤ t * ((d₁ + d₂) / (1 - α) * ε ^ (1 - α))`. -/
theorem integral_abs_fvPrmProcess_small_le_fvStableLaw {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    ∫ ω, |fvPrmProcess 0 {u : ℝ | |u| ≤ ε} t ω| ∂fvStableLaw α d₁ d₂ ≤
      t * ((d₁ + d₂) / (1 - α) * ε ^ (1 - α)) := by
  have hfin : ∫⁻ u in {u : ℝ | |u| ≤ ε}, ENNReal.ofReal |u|
      ∂(twoSidedStableLevyMeasure α d₁ d₂) < ∞ := by
    rw [lintegral_abs_Icc_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂ hε]
    exact ENNReal.ofReal_lt_top
  have hle := integral_abs_fvPrmProcess_zero_le
    (measurableSet_le continuous_abs.measurable measurable_const) ht hfin
  rw [lintegral_abs_Icc_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂ hε,
    ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

end StableTailAndL1

/-! ### Self-similarity on space-time Poisson configurations and $\mathcal{D}[0, 1]$ -/

section SelfSimilarity

/-- Space-time rescaling `(s, u) ↦ (ε ^ α * s, ε * u)` preserving `fvStableIntensity α d₁ d₂`. -/
@[expose] def fvStableScaleMap (α ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (ε ^ α * p.1, ε * p.2)

/-- Definitional unfolding of `ProbabilityTheory.fvStableScaleMap`. -/
theorem fvStableScaleMap_def (α ε : ℝ) (p : ℝ × ℝ) :
    fvStableScaleMap α ε p = (ε ^ α * p.1, ε * p.2) := rfl

@[fun_prop]
theorem measurable_fvStableScaleMap (α ε : ℝ) : Measurable (fvStableScaleMap α ε) :=
  (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)

/-- Scaling pushforward of `twoSidedStableLevyMeasure α d₁ d₂` under `u ↦ ε * u` (`ε > 0`). -/
theorem map_twoSidedStableLevyMeasure_mul {α d₁ d₂ ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hε : 0 < ε) :
    (twoSidedStableLevyMeasure α d₁ d₂).map (ε * ·) =
      ENNReal.ofReal (ε ^ α) • twoSidedStableLevyMeasure α d₁ d₂ := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul ε) hA, twoSidedStableLevyMeasure_def,
    withDensity_apply _ ((measurable_const_mul ε) hA),
    ← lintegral_indicator ((measurable_const_mul ε) hA), smul_apply, smul_eq_mul,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hcongr_lhs :
      ∫⁻ x, ((ε * ·) ⁻¹' A).indicator
          (fun x ↦ ENNReal.ofReal (twoSidedStableLevyDensity α d₁ d₂ x)) x ∂volume =
        ∫⁻ x, (fun y ↦ A.indicator
            (fun y ↦ ENNReal.ofReal (twoSidedStableLevyDensity α d₁ d₂ (ε⁻¹ * y))) y)
          (ε * x) ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : ε * x ∈ A
    · have hx' : x ∈ (ε * ·) ⁻¹' A := hx
      simp [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hε.ne']
    · have hx' : x ∉ (ε * ·) ⁻¹' A := hx
      simp [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hmeas_g : Measurable (fun y : ℝ ↦ A.indicator
      (fun y ↦ ENNReal.ofReal (twoSidedStableLevyDensity α d₁ d₂ (ε⁻¹ * y))) y) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_twoSidedStableLevyDensity α d₁ d₂).comp
      (measurable_const_mul ε⁻¹)))).indicator hA
  have hmeas_rhs : Measurable (fun a : ℝ ↦
      A.indicator (fun y ↦ ENNReal.ofReal (twoSidedStableLevyDensity α d₁ d₂ y)) a) :=
    (ENNReal.measurable_ofReal.comp (measurable_twoSidedStableLevyDensity α d₁ d₂)).indicator hA
  rw [hcongr_lhs, ← lintegral_map hmeas_g (measurable_const_mul ε),
    Real.map_volume_mul_left hε.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hε), ← lintegral_const_mul _ hmeas_g,
    ← lintegral_const_mul _ hmeas_rhs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A
  · simp only [Set.indicator_of_mem hy,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le α)]
    congr 1
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hinv_neg : ε⁻¹ * y < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hε) hy_neg
      rw [twoSidedStableLevyDensity_of_neg hα0 hα2 hd₂ hinv_neg,
        twoSidedStableLevyDensity_of_neg hα0 hα2 hd₂ hy_neg,
        abs_mul, abs_of_pos (inv_pos.mpr hε), Real.mul_rpow (inv_nonneg.mpr hε.le) (abs_nonneg y),
        Real.inv_rpow hε.le, Real.rpow_add hε, Real.rpow_one]
      have hεα : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε α).ne'
      have hyα : |y| ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hy_neg.ne) _).ne'
      field_simp [hε.ne', hεα, hyα]
    · simp
    · have hinv_pos : 0 < ε⁻¹ * y := mul_pos (inv_pos.mpr hε) hy_pos
      rw [twoSidedStableLevyDensity_of_pos hα0 hα2 hd₁ hinv_pos,
        twoSidedStableLevyDensity_of_pos hα0 hα2 hd₁ hy_pos,
        Real.mul_rpow (inv_nonneg.mpr hε.le) hy_pos.le,
        Real.inv_rpow hε.le, Real.rpow_add hε, Real.rpow_one]
      have hεα : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε α).ne'
      have hyα : y ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
      field_simp [hε.ne', hεα, hyα]
  · simp [Set.indicator_of_notMem hy]

/-- Exact invariance of `fvStableIntensity α d₁ d₂` under `fvStableScaleMap α ε` (`ε > 0`). -/
theorem map_fvStableIntensity_fvStableScaleMap {α d₁ d₂ ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hε : 0 < ε) :
    (fvStableIntensity α d₁ d₂).map (fvStableScaleMap α ε) = fvStableIntensity α d₁ d₂ := by
  have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  have htime : (volume.restrict (Ioi (0 : ℝ))).map (ε ^ α * ·) =
      ENNReal.ofReal (ε ^ (-α)) • volume.restrict (Ioi (0 : ℝ)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul _) hs,
      Measure.restrict_apply ((measurable_const_mul _) hs), smul_apply, smul_eq_mul,
      Measure.restrict_apply hs,
      show (ε ^ α * ·) ⁻¹' s ∩ Ioi 0 = (ε ^ α * ·) ⁻¹' (s ∩ Ioi 0) by
        ext x; simp [mul_pos_iff_of_pos_left hεα_pos],
      ← Measure.map_apply (measurable_const_mul _) (hs.inter measurableSet_Ioi),
      Real.map_volume_mul_left hεα_pos.ne', smul_apply, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hεα_pos), Real.rpow_neg hε.le]
  have hspace := map_twoSidedStableLevyMeasure_mul hα0 hα2 hd₁ hd₂ hε
  rw [fvStableIntensity_def, fvPrmIntensity_def,
    show fvStableScaleMap α ε = Prod.map (ε ^ α * ·) (ε * ·) from rfl,
    ← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
    htime, hspace, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), Real.rpow_neg hε.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hε α).ne', ENNReal.ofReal_one, one_smul]

/-- The configuration-space pushforward `ω ↦ ω.map (fvStableScaleMap α ε)` preserves
`fvStableLaw α d₁ d₂`. -/
theorem map_fvStableLaw_fvStableScaleMap {α d₁ d₂ ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hε : 0 < ε) :
    (fvStableLaw α d₁ d₂).map (fun ω : Measure (ℝ × ℝ) ↦ ω.map (fvStableScaleMap α ε)) =
      fvStableLaw α d₁ d₂ := by
  have hprm := (isPoissonRandomMeasure_fvStableLaw α d₁ d₂).map (measurable_fvStableScaleMap α ε)
  rw [map_fvStableIntensity_fvStableScaleMap hα0 hα2 hd₁ hd₂ hε] at hprm
  exact (hprm.identDistrib (isPoissonRandomMeasure_fvStableLaw α d₁ d₂)).map_eq.trans
    (by simp)

private lemma setLIntegral_pos_map_fvStableScaleMap {α ε : ℝ} (hε : 0 ≤ ε)
    {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (ω : Measure (ℝ × ℝ)) :
    ∫⁻ p in T, ENNReal.ofReal p.2 ∂(ω.map (fvStableScaleMap α ε)) =
      ENNReal.ofReal ε * ∫⁻ p in fvStableScaleMap α ε ⁻¹' T, ENNReal.ofReal p.2 ∂ω := by
  rw [setLIntegral_map hT (by fun_prop) (measurable_fvStableScaleMap α ε),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hT.preimage (measurable_fvStableScaleMap α ε)) fun p _ ↦ ?_
  simp only [fvStableScaleMap_def, ENNReal.ofReal_mul hε]

private lemma setLIntegral_neg_map_fvStableScaleMap {α ε : ℝ} (hε : 0 ≤ ε)
    {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (ω : Measure (ℝ × ℝ)) :
    ∫⁻ p in T, ENNReal.ofReal (-p.2) ∂(ω.map (fvStableScaleMap α ε)) =
      ENNReal.ofReal ε * ∫⁻ p in fvStableScaleMap α ε ⁻¹' T, ENNReal.ofReal (-p.2) ∂ω := by
  rw [setLIntegral_map hT (by fun_prop) (measurable_fvStableScaleMap α ε),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hT.preimage (measurable_fvStableScaleMap α ε)) fun p _ ↦ ?_
  simp only [fvStableScaleMap_def, show -(ε * p.2) = ε * (-p.2) by ring, ENNReal.ofReal_mul hε]

private lemma mul_rpow_pos_mem_Ioc_iff {α ε t s : ℝ} (hε : 0 < ε) :
    (0 < ε ^ α * s ∧ ε ^ α * s ≤ t) ↔ (0 < s ∧ s ≤ ε ^ (-α) * t) := by
  have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  have hε_neg_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mul_pos_iff_of_pos_left hεα_pos).mp h1, ?_⟩
    calc s = ε ^ (-α) * (ε ^ α * s) := by
          rw [← mul_assoc, Real.rpow_neg hε.le, inv_mul_cancel₀ hεα_pos.ne', one_mul]
      _ ≤ ε ^ (-α) * t := mul_le_mul_of_nonneg_left h2 hε_neg_pos.le
  · rintro ⟨h1, h2⟩
    refine ⟨mul_pos hεα_pos h1, ?_⟩
    calc ε ^ α * s ≤ ε ^ α * (ε ^ (-α) * t) := mul_le_mul_of_nonneg_left h2 hεα_pos.le
      _ = t := by
          rw [← mul_assoc, Real.rpow_neg hε.le, mul_inv_cancel₀ hεα_pos.ne', one_mul]

/-- `fvPrmGood` is preserved in both directions by `ω ↦ ω.map (fvStableScaleMap α ε)`. -/
theorem fvPrmGood_map_fvStableScaleMap_iff {α ε : ℝ} (hε : 0 < ε)
    {ω : Measure (ℝ × ℝ)} :
    fvPrmGood (ω.map (fvStableScaleMap α ε)) ↔ fvPrmGood ω := by
  have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  have hε_inv_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  constructor
  · intro hω
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨m, hm_ge⟩ := exists_nat_ge (ε ^ α * n)
      have hpre : Ioc (0 : ℝ) (n : ℝ) ×ˢ Ioi 0 ⊆
          fvStableScaleMap α ε ⁻¹' (Ioc (0 : ℝ) (m : ℝ) ×ˢ Ioi 0) := by
        rintro ⟨s, u⟩ ⟨⟨hs0, hsn⟩, hu0⟩
        exact ⟨⟨mul_pos hεα_pos hs0, (mul_le_mul_of_nonneg_left hsn hεα_pos.le).trans hm_ge⟩,
          mul_pos hε hu0⟩
      have hle : ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω ≤
          (ENNReal.ofReal ε)⁻¹ *
            ∫⁻ p in Ioc (0 : ℝ) m ×ˢ Ioi 0,
              ENNReal.ofReal p.2 ∂(ω.map (fvStableScaleMap α ε)) := by
        rw [setLIntegral_pos_map_fvStableScaleMap hε.le (measurableSet_Ioc.prod measurableSet_Ioi),
          ← mul_assoc, ENNReal.inv_mul_cancel hε_inv_pos.ne' ENNReal.ofReal_ne_top, one_mul]
        exact lintegral_mono_set hpre
      exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hε_inv_pos) (hω.1 m))
    · obtain ⟨m, hm_ge⟩ := exists_nat_ge (ε ^ α * n)
      have hpre : Ioc (0 : ℝ) (n : ℝ) ×ˢ Iio 0 ⊆
          fvStableScaleMap α ε ⁻¹' (Ioc (0 : ℝ) (m : ℝ) ×ˢ Iio 0) := by
        rintro ⟨s, u⟩ ⟨⟨hs0, hsn⟩, hu0⟩
        exact ⟨⟨mul_pos hεα_pos hs0, (mul_le_mul_of_nonneg_left hsn hεα_pos.le).trans hm_ge⟩,
          mul_neg_of_pos_of_neg hε hu0⟩
      have hle : ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Iio 0, ENNReal.ofReal (-p.2) ∂ω ≤
          (ENNReal.ofReal ε)⁻¹ *
            ∫⁻ p in Ioc (0 : ℝ) m ×ˢ Iio 0,
              ENNReal.ofReal (-p.2) ∂(ω.map (fvStableScaleMap α ε)) := by
        rw [setLIntegral_neg_map_fvStableScaleMap hε.le (measurableSet_Ioc.prod measurableSet_Iio),
          ← mul_assoc, ENNReal.inv_mul_cancel hε_inv_pos.ne' ENNReal.ofReal_ne_top, one_mul]
        exact lintegral_mono_set hpre
      exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hε_inv_pos) (hω.2 m))
  · intro hω
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨m, hm_ge⟩ := exists_nat_ge (ε ^ (-α) * n)
      have hpre : fvStableScaleMap α ε ⁻¹' (Ioc (0 : ℝ) (n : ℝ) ×ˢ Ioi 0) ⊆
          Ioc (0 : ℝ) (m : ℝ) ×ˢ Ioi 0 := by
        rintro ⟨s, u⟩ ⟨hs, hu⟩
        have hs' := (mul_rpow_pos_mem_Ioc_iff hε).mp hs
        exact ⟨⟨hs'.1, hs'.2.trans hm_ge⟩, (mul_pos_iff_of_pos_left hε).mp hu⟩
      rw [setLIntegral_pos_map_fvStableScaleMap hε.le (measurableSet_Ioc.prod measurableSet_Ioi)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hpre).trans_lt (hω.1 m))
    · obtain ⟨m, hm_ge⟩ := exists_nat_ge (ε ^ (-α) * n)
      have hpre : fvStableScaleMap α ε ⁻¹' (Ioc (0 : ℝ) (n : ℝ) ×ˢ Iio 0) ⊆
          Ioc (0 : ℝ) (m : ℝ) ×ˢ Iio 0 := by
        rintro ⟨s, u⟩ ⟨hs, hu⟩
        have hs' := (mul_rpow_pos_mem_Ioc_iff hε).mp hs
        exact ⟨⟨hs'.1, hs'.2.trans hm_ge⟩,
          (mul_neg_iff.mp hu).elim (fun h ↦ h.2) fun h ↦ absurd h.1 (lt_asymm hε)⟩
      rw [setLIntegral_neg_map_fvStableScaleMap hε.le (measurableSet_Ioc.prod measurableSet_Iio)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hpre).trans_lt (hω.2 m))

/-- Pathwise scaling identity for the driftless small-jump process:
`X_0^{|u| ≤ ε}(t, ω.map (fvStableScaleMap α ε)) = ε * X_0^{|u| ≤ 1}(ε ^ (-α) * t, ω)`
everywhere on `Measure (ℝ × ℝ)` and `t : ℝ`. -/
theorem fvPrmProcess_small_map_fvStableScaleMap {α ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (ω : Measure (ℝ × ℝ)) :
    fvPrmProcess 0 {u : ℝ | |u| ≤ ε} t (ω.map (fvStableScaleMap α ε)) =
      ε * fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (ε ^ (-α) * t) ω := by
  have hSε : MeasurableSet {u : ℝ | |u| ≤ ε} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hε_neg_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  by_cases ht : 0 ≤ t
  · have ht' : 0 ≤ ε ^ (-α) * t := mul_nonneg hε_neg_pos.le ht
    by_cases hω : fvPrmGood ω
    · have hω' : fvPrmGood (ω.map (fvStableScaleMap α ε)) :=
        (fvPrmGood_map_fvStableScaleMap_iff hε).mpr hω
      rw [fvPrmProcess_pos hSε ht hω', fvPrmProcess_pos
          (measurableSet_le continuous_abs.measurable measurable_const) ht' hω,
        zero_mul, zero_add, zero_mul, zero_add, mul_sub]
      have hpre_pos : fvStableScaleMap α ε ⁻¹' (Ioc 0 t ×ˢ ({u : ℝ | |u| ≤ ε} ∩ Ioi 0)) =
          Ioc 0 (ε ^ (-α) * t) ×ˢ ({u : ℝ | |u| ≤ 1} ∩ Ioi 0) := by
        ext ⟨s, u⟩
        simp only [fvStableScaleMap_def, mem_preimage, mem_prod, mem_Ioc, mem_inter_iff,
          mem_ofPred_eq, mem_Ioi, abs_mul, abs_of_pos hε]
        refine and_congr (mul_rpow_pos_mem_Ioc_iff hε) ⟨?_, ?_⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_le_iff_le_one_right hε).mp h1, (mul_pos_iff_of_pos_left hε).mp h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_le_iff_le_one_right hε).mpr h1, mul_pos hε h2⟩
      have hpre_neg : fvStableScaleMap α ε ⁻¹' (Ioc 0 t ×ˢ ({u : ℝ | |u| ≤ ε} ∩ Iio 0)) =
          Ioc 0 (ε ^ (-α) * t) ×ˢ ({u : ℝ | |u| ≤ 1} ∩ Iio 0) := by
        ext ⟨s, u⟩
        simp only [fvStableScaleMap_def, mem_preimage, mem_prod, mem_Ioc, mem_inter_iff,
          mem_ofPred_eq, mem_Iio, abs_mul, abs_of_pos hε]
        refine and_congr (mul_rpow_pos_mem_Ioc_iff hε) ⟨?_, ?_⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_le_iff_le_one_right hε).mp h1,
            (mul_neg_iff.mp h2).elim (fun h ↦ h.2) fun h ↦ absurd h.1 (lt_asymm hε)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_le_iff_le_one_right hε).mpr h1, mul_neg_of_pos_of_neg hε h2⟩
      rw [setLIntegral_pos_map_fvStableScaleMap hε.le
          (measurableSet_Ioc.prod (hSε.inter measurableSet_Ioi)),
        hpre_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
        setLIntegral_neg_map_fvStableScaleMap hε.le
          (measurableSet_Ioc.prod (hSε.inter measurableSet_Iio)),
        hpre_neg, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
    · have hω' : ¬ fvPrmGood (ω.map (fvStableScaleMap α ε)) :=
        fun h ↦ hω ((fvPrmGood_map_fvStableScaleMap_iff hε).mp h)
      rw [fvPrmProcess_of_not_good _ _ _ hω', fvPrmProcess_of_not_good _ _ _ hω, mul_zero]
  · have ht_neg : t ≤ 0 := (not_le.mp ht).le
    have ht'_neg : ε ^ (-α) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_neg_pos.le ht_neg
    rw [fvPrmProcess_of_nonpos _ _ ht_neg, fvPrmProcess_of_nonpos _ _ ht'_neg, mul_zero]

/-- Rescaling time by a nonnegative constant `c ≥ 0` preserves `IsCadlagOnIcc` on `[0, 1]`. -/
theorem isCadlagOnIcc_comp_mul_nonneg {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {c : ℝ} (hc : 0 ≤ c) :
    IsCadlagOnIcc (fun t : I ↦ f (c * (t : ℝ))) := by
  rcases eq_or_lt_of_le hc with rfl | hcp
  · convert isCadlagOnIcc_const (f 0) using 1
    ext t; simp
  · let φ : I → ℝ≥0 := fun t ↦ ⟨c * (t : ℝ), mul_nonneg hc t.property.1⟩
    have hφ_cont : Continuous φ := (continuous_const.mul continuous_subtypeVal).nnRealMk _
    have hφ_strict : StrictMono φ := fun s t hst ↦
      NNReal.coe_lt_coe.mp (mul_lt_mul_of_pos_left hst hcp)
    refine ⟨fun t _ ↦ (hf.isRightContinuous (φ t)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within φ
          ((hφ_cont.tendsto t).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ h ↦ hφ_strict h)),
      fun t _ ↦ let ⟨L, hL⟩ := hf.tendsto_nhdsLT (φ t); ⟨L, hL.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within φ
          ((hφ_cont.tendsto t).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ h ↦ hφ_strict h))⟩⟩

/-- Time-rescaled `SkorokhodD01` trajectory `t ↦ fvPrmProcess a S (c * t) ω` (`c ≥ 0`). -/
@[expose] def fvPrmRescaledD01 (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    SkorokhodD01 :=
  ⟨fun t : I ↦ fvPrmProcess a S (c * (t : ℝ)) ω,
    isCadlagOnIcc_comp_mul_nonneg (f := fun r ↦ fvPrmProcess a S r ω)
      (isCadlag_fvPrmProcess a S ω) hc⟩

/-- Evaluation of `ProbabilityTheory.fvPrmRescaledD01` at `t : I`. -/
@[simp, grind =]
theorem fvPrmRescaledD01_apply (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (S : Set ℝ)
    (ω : Measure (ℝ × ℝ)) (t : I) :
    fvPrmRescaledD01 c hc a S ω t = fvPrmProcess a S (c * (t : ℝ)) ω := rfl

@[fun_prop]
theorem measurable_fvPrmRescaledD01 (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (S : Set ℝ) :
    Measurable (fvPrmRescaledD01 c hc a S) :=
  SkorokhodD01.measurable_of_eval fun t ↦ by
    simpa only [fvPrmRescaledD01_apply] using measurable_fvPrmProcess a S (c * (t : ℝ))

/-- Exact $1 / \alpha$-self-similarity on `SkorokhodD01` under `fvStableLaw α d₁ d₂`:
`fvPrmD01 0 {u | |u| ≤ ε}` has the same law in `SkorokhodD01` as
`ω ↦ ε • fvPrmRescaledD01 (ε ^ (-α)) _ 0 {u | |u| ≤ 1} ω`. -/
theorem identDistrib_fvPrmD01_small_scaling {α d₁ d₂ ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hε : 0 < ε) :
    IdentDistrib (fvPrmD01 0 {u : ℝ | |u| ≤ ε})
      (fun ω : Measure (ℝ × ℝ) ↦
        ε • fvPrmRescaledD01 (ε ^ (-α)) (Real.rpow_nonneg hε.le _) 0 {u : ℝ | |u| ≤ 1} ω)
      (fvStableLaw α d₁ d₂) (fvStableLaw α d₁ d₂) := by
  let SMap := fun ω : Measure (ℝ × ℝ) ↦ ω.map (fvStableScaleMap α ε)
  have hmSMap : Measurable SMap := Measure.measurable_map _ (measurable_fvStableScaleMap α ε)
  have hid_map : IdentDistrib SMap id (fvStableLaw α d₁ d₂) (fvStableLaw α d₁ d₂) :=
    ⟨hmSMap.aemeasurable, measurable_id.aemeasurable,
      (map_fvStableLaw_fvStableScaleMap hα0 hα2 hd₁ hd₂ hε).trans Measure.map_id.symm⟩
  have heq : (fun ω ↦ fvPrmD01 0 {u : ℝ | |u| ≤ ε} (SMap ω)) =
      fun ω ↦ ε • fvPrmRescaledD01 (ε ^ (-α)) (Real.rpow_nonneg hε.le _) 0
        {u : ℝ | |u| ≤ 1} ω := by
    ext ω t
    change fvPrmProcess 0 {u : ℝ | |u| ≤ ε} (t : ℝ) (ω.map (fvStableScaleMap α ε)) =
      ε * fvPrmProcess 0 {u : ℝ | |u| ≤ 1} (ε ^ (-α) * (t : ℝ)) ω
    exact fvPrmProcess_small_map_fvStableScaleMap hε (t : ℝ) ω
  rw [← heq]
  exact (hid_map.comp (measurable_fvPrmD01 0 {u : ℝ | |u| ≤ ε})).symm

end SelfSimilarity

/-! ### Finite Poisson sampling equivalence on `(0, 1] × B` -/

section FinitePoissonSampling

/-- For any `σ`-finite measure `ν` on `ℝ` and measurable jump-size set `B` with `0 < ν B < ∞`,
the restricted point configuration `ω ↦ ω.restrict (Ioc 0 1 ×ˢ B)` under `fvPrmLaw ν` has the
exact law of `TauCeti.Probability.finitePoissonLaw (ν B).toNNReal ((volume.restrict (Ioc 0 1)).prod
(cond ν B))`. -/
theorem identDistrib_restrict_Ioc_one_finitePoissonLaw {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hB_pos : 0 < ν B) (hB_fin : ν B < ∞) :
    IdentDistrib (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc (0 : ℝ) 1 ×ˢ B)) id
      (fvPrmLaw ν)
      (finitePoissonLaw (ν B).toNNReal
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (cond ν B))) := by
  have hm_res : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ B) := measurableSet_Ioc.prod hB
  have hprm1 : IsPoissonRandomMeasure (fvPrmLaw ν)
      (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc (0 : ℝ) 1 ×ˢ B))
      ((fvPrmIntensity ν).restrict (Ioc (0 : ℝ) 1 ×ˢ B)) :=
    (isPoissonRandomMeasure_fvPrmLaw ν).restrict hm_res
  let Q : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) 1)).prod (cond ν B)
  have hQ_prob_time : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have hQ_prob_space : IsProbabilityMeasure (cond ν B) :=
    cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_fin.ne
  have hQ_prob : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hΛ_eq : (((ν B).toNNReal : ℝ≥0) : ℝ≥0∞) • Q =
      (fvPrmIntensity ν).restrict (Ioc (0 : ℝ) 1 ×ˢ B) := by
    rw [ENNReal.coe_toNNReal hB_fin.ne]
    dsimp only [Q]
    have hcond : cond ν B = (ν B)⁻¹ • ν.restrict B := rfl
    rw [hcond, Measure.prod_smul_right,
      smul_smul, ENNReal.mul_inv_cancel hB_pos.ne' hB_fin.ne, one_smul,
      fvPrmIntensity_def, ← Measure.prod_restrict,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  have hprm2 : IsPoissonRandomMeasure
      (finitePoissonLaw (ν B).toNNReal Q) id
      ((fvPrmIntensity ν).restrict (Ioc (0 : ℝ) 1 ×ˢ B)) := by
    rw [← hΛ_eq]
    exact isPoissonRandomMeasure_finitePoissonLaw (ν B).toNNReal Q
  exact hprm1.identDistrib hprm2

end FinitePoissonSampling

end ProbabilityTheory
