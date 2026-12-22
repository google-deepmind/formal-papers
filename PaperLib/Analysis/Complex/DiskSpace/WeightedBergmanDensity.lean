/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import Mathlib.Analysis.Complex.Liouville

/-!
# Radial Dilations, Polynomial Density, and Hardy Inclusion in $A_\alpha^p(\mathbb{D})$

Develops the contractive radial dilation operators `Complex.DiskWeightedBergmanSpace.radDil` on
`Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$), strong continuity as
$r \to 1^-$, norm-density of analytic polynomials (`dense_span_monomial`), and the sharp continuous
inclusion `Complex.DiskHardySpace.toWeightedBergman` from $H^p(\mathbb{D})$ into
$A_\alpha^p(\mathbb{D})$ of operator norm at most $(\alpha + 1)^{-1/p}$.

## Main declarations

* `Complex.DiskWeightedBergmanSpace.radDil`,
  `Complex.DiskWeightedBergmanSpace.norm_radDil_le`,
  `Complex.DiskWeightedBergmanSpace.tendsto_radDil`:
  contractive radial dilations and strong convergence as $r \to 1^-$.
* `Complex.DiskWeightedBergmanSpace.dense_span_monomial`:
  norm-density of the complex linear span of analytic monomials in $A_\alpha^p(\mathbb{D})$.
* `Complex.DiskHardySpace.toWeightedBergman`,
  `Complex.DiskHardySpace.norm_toWeightedBergman_le`:
  sharp continuous complex-linear inclusion
  $H^p(\mathbb{D}) \hookrightarrow A_\alpha^p(\mathbb{D})$.

## References

* Jean-Pierre Gazeau, Mariano A. del Olmo, Hamed Pejhan, *Holomorphic Discrete Series of
  SU(1,1): Orthogonality Relations, Character Formulas, and Multiplicities in Tensor Product
  Decompositions*, arXiv:2504.03901 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

/-! ### Contractive Radial Dilations and Polynomial Density -/

section RadialDilations

private lemma p_pos_density {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero_density {p : ℝ} [Fact (1 ≤ p)] : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (p_pos_density (p := p))).ne'

private lemma mapsTo_radDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_left (norm_nonneg z) hr1).trans_lt (mem_ball_zero_iff.mp hz)

private lemma circleAverage_radDil_eq (p : ℝ) (f : ℂ → ℂ) {r ρ : ℝ} :
    Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (r * ρ) := by
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 2; ext θ; simp [circleMap, mul_assoc]

/-- Radial dilation by `r ∈ [0, 1]` preserves holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_radDil {p α : ℝ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) :
    DifferentiableOn ℂ (fun z ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
  f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
    (mapsTo_radDil hr0 hr1)

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Radial dilation by `r ∈ [0, 1]` preserves `L^p(weightedDiskAreaMeasure α)` membership. -/
theorem memLp_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) :
    MemLp (fun z ↦ f ((r : ℂ) * z)) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := p_pos_density
  have hdiff := differentiableOn_radDil r hr0 hr1 f
  have hmeas : AEStronglyMeasurable (fun z ↦ f ((r : ℂ) * z)) (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hdiff.continuousOn
  rw [← integrable_norm_rpow_iff hmeas ofReal_p_ne_zero_density ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simpa using f.integrable_norm_rpow
  · obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (p := p) (α := α)
      (isCompact_closedBall 0 r) (closedBall_subset_ball hr_lt)
    have hpow_meas : AEStronglyMeasurable (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p)
        (weightedDiskAreaMeasure α) :=
      aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (hdiff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    have hbd : ∀ᵐ z ∂weightedDiskAreaMeasure α, ‖f ((r : ℂ) * z)‖ ^ p ≤ (C * ‖f‖) ^ p :=
      (ae_norm_lt_one_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        have hrz : (r : ℂ) * z ∈ closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
          exact mul_le_of_le_one_right hr0 hz.le
        exact Real.rpow_le_rpow (norm_nonneg _) (hC f _ hrz) hp0.le
    exact (integrable_const ((C * ‖f‖) ^ p)).mono' hpow_meas
      (hbd.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hz)

private lemma norm_mkOfDifferentiableOn_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) :
    ‖mkOfDifferentiableOn p α (fun z ↦ f ((r : ℂ) * z))
      (differentiableOn_radDil r hr0 hr1 f) (memLp_radDil r hr0 hr1 f)‖ ≤ ‖f‖ := by
  let F : DiskWeightedBergmanSpace p α := mkOfDifferentiableOn p α (fun z ↦ f ((r : ℂ) * z))
    (differentiableOn_radDil r hr0 hr1 f) (memLp_radDil r hr0 hr1 f)
  have hpow : ‖F‖ ^ p ≤ ‖f‖ ^ p := by
    rw [norm_rpow_eq_integral, norm_rpow_eq_integral,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real F.integrable_norm_rpow,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage_weighted F.integrable_norm_rpow)
      (integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow) measurableSet_Ioo
      fun ρ ⟨hρ0, hρ1⟩ ↦ ?_
    have hcongr : Real.circleAverage (fun z ↦ ‖F z‖ ^ p) 0 ρ =
        Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ :=
      Real.circleAverage_congr_sphere fun w hw ↦ by
        have hwn : ‖w‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using hw
        have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hρ1
        simp [F, hwm]
    rw [hcongr, circleAverage_radDil_eq]
    exact mul_le_mul_of_nonneg_left
      (DiskBergmanSpace.circleAverage_norm_rpow_mono (p := p) f.differentiableOn
        (mul_nonneg hr0 hρ0.le) (mul_le_of_le_one_left hρ0.le hr1) hρ1)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
  exact (Real.rpow_le_rpow_iff (norm_nonneg F) (norm_nonneg f) p_pos_density).mp hpow

end RadialDilations

section RadDilDef

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Contractive radial dilation operator `f ↦ (z ↦ f (r * z))` on `DiskWeightedBergmanSpace p α`
for `0 ≤ r ≤ 1`. -/
def radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p α (fun z ↦ f ((r : ℂ) * z))
        (differentiableOn_radDil r hr0 hr1 f) (memLp_radDil r hr0 hr1 f)
      map_add' := fun f g ↦ by ext z hz; simp [hz]
      map_smul' := fun c f ↦ by ext z hz; simp [hz] }
    1 (fun f ↦ by simpa using norm_mkOfDifferentiableOn_radDil_le r hr0 hr1 f)

end RadDilDef

section RadialDensity

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Definitional expansion of `DiskWeightedBergmanSpace.radDil`. -/
theorem radDil_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    radDil p α r hr0 hr1 f z = (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z := rfl

@[simp, grind =]
theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radDil p α r hr0 hr1 f z = f ((r : ℂ) * z) := by
  rw [radDil_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `radDil p α r hr0 hr1 f` vanishes. -/
@[grind =]
theorem radDil_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    radDil p α r hr0 hr1 f z = 0 := by
  rw [radDil_def, indicator_of_notMem hz]

/-- Radial dilations are contractions on `DiskWeightedBergmanSpace p α`:
`‖radDil p α r hr0 hr1 f‖ ≤ ‖f‖`. -/
theorem norm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) :
    ‖radDil p α r hr0 hr1 f‖ ≤ ‖f‖ :=
  norm_mkOfDifferentiableOn_radDil_le r hr0 hr1 f

private lemma circleAverage_radDil_sub_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskWeightedBergmanSpace p α) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖(radDil p α r hr0 hr1 f - f) z‖ ^ p) 0 ρ ≤
      2 ^ (p + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
  have hp0 : 0 < p := p_pos_density
  have hball_sub : sphere (0 : ℂ) |ρ| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hρ0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)
  have hci_diff : CircleIntegrable (fun z ↦ ‖(radDil p α r hr0 hr1 f - f) z‖ ^ p) 0 ρ :=
    (((radDil p α r hr0 hr1 f - f).continuousOn.mono hball_sub).norm.rpow_const
      fun _ _ ↦ Or.inr hp0.le).circleIntegrable'
  have hci_dil : CircleIntegrable (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ :=
    (((differentiableOn_radDil r hr0 hr1 f).continuousOn.mono hball_sub).norm.rpow_const
      fun _ _ ↦ Or.inr hp0.le).circleIntegrable'
  have hci_f : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 ρ :=
    ((f.continuousOn.mono hball_sub).norm.rpow_const fun _ _ ↦ Or.inr hp0.le).circleIntegrable'
  have havg_le : Real.circleAverage (fun z ↦ ‖(radDil p α r hr0 hr1 f - f) z‖ ^ p) 0 ρ ≤
      2 ^ p * (Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ +
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
    rw [← Real.circleAverage_add hci_dil hci_f, ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono hci_diff ((hci_dil.add hci_f).smul _) fun z hz ↦ ?_
    have hzB := hball_sub hz
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_apply,
      radDil_apply_of_mem _ _ _ _ hzB]
    have htri : ‖f ((r : ℂ) * z) - f z‖ ≤ 2 * max ‖f ((r : ℂ) * z)‖ ‖f z‖ := by
      have := norm_sub_le (f ((r : ℂ) * z)) (f z)
      linarith [le_max_left ‖f ((r : ℂ) * z)‖ ‖f z‖, le_max_right ‖f ((r : ℂ) * z)‖ ‖f z‖]
    calc ‖f ((r : ℂ) * z) - f z‖ ^ p ≤ (2 * max ‖f ((r : ℂ) * z)‖ ‖f z‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      _ = 2 ^ p * (max ‖f ((r : ℂ) * z)‖ ‖f z‖) ^ p :=
          Real.mul_rpow zero_le_two (le_max_of_le_right (norm_nonneg _))
      _ ≤ 2 ^ p * (‖f ((r : ℂ) * z)‖ ^ p + ‖f z‖ ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total ‖f ((r : ℂ) * z)‖ ‖f z‖ with hle | hle
          · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (f ((r : ℂ) * z))) p]
          · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (f z)) p]
  have hmono : Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
    rw [circleAverage_radDil_eq]
    exact DiskBergmanSpace.circleAverage_norm_rpow_mono (p := p) f.differentiableOn
      (mul_nonneg hr0 hρ0.le) (mul_le_of_le_one_left hρ0.le hr1) hρ1
  have h2pow : (2 : ℝ) ^ p * 2 = 2 ^ (p + 1) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  calc Real.circleAverage (fun z ↦ ‖(radDil p α r hr0 hr1 f - f) z‖ ^ p) 0 ρ
      ≤ 2 ^ p * (2 * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) :=
        havg_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 2 ^ (p + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by rw [← h2pow]; ring

private lemma setIntegral_Ioo_split {g : ℝ → ℝ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1) volume) :
    ∫ ρ in Ioo (0 : ℝ) 1, g ρ = (∫ ρ in Ioo (0 : ℝ) R, g ρ) + ∫ ρ in Ioo R 1, g ρ := by
  have hunion : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) R ∪ Ioo R 1 := by
    have hdiff : (Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) R ∪ Ioo R 1)) ⊆ {R} := fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx
      exact mem_singleton_iff.mpr (le_antisymm
        (hx.2.2.resolve_right (not_le.mpr hx.1.2))
        (hx.2.1.resolve_left (not_le.mpr hx.1.1)))
    have hdiff_empty : (Ioo (0 : ℝ) R ∪ Ioo R 1) \ Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
        hx.2 ((union_subset (Ioo_subset_Ioo_right hR1.le) (Ioo_subset_Ioo_left hR0.le)) hx.1)
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton R),
      by rw [hdiff_empty, measure_empty]⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ioo R 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2.le hx2.1
  rw [setIntegral_congr_set hunion, setIntegral_union hdisj measurableSet_Ioo
    (hg.mono_set (Ioo_subset_Ioo_right hR1.le)) (hg.mono_set (Ioo_subset_Ioo_left hR0.le))]

/-- Strong continuity of radial dilations as `r → 1⁻` in `DiskWeightedBergmanSpace p α`. -/
theorem tendsto_radDil (f : DiskWeightedBergmanSpace p α) :
    Tendsto (fun r : ℝ ↦ if h : 0 ≤ r ∧ r ≤ 1 then radDil p α r h.1 h.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hp0 : 0 < p := p_pos_density
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  let M : ℝ → ℝ := fun ρ ↦
    2 * ρ * (1 - ρ ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ
  have hM_int : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow
  have htail_lim : Tendsto (fun R : ℝ ↦ ∫ ρ in Ioo R 1, M ρ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcongr : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ),
        ∫ ρ in Ioo R 1, M ρ = ∫ ρ in Ioo (0 : ℝ) 1, (Ioo R 1).indicator M ρ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R ⟨hR0, _⟩
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo hR0.le le_rfl)]
    refine Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
    have hdom : Tendsto (fun R : ℝ ↦ ∫ ρ in Ioo (0 : ℝ) 1, (Ioo R 1).indicator M ρ)
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ _ρ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ρ ↦ ‖M ρ‖)
        (Eventually.of_forall fun R ↦ hM_int.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun ρ ↦ norm_indicator_le_norm_self _ _)
        hM_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ ⟨_, hρ1⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hρ1] with R ⟨hRρ, _⟩
      exact (indicator_of_notMem (fun hmem ↦ not_lt.mpr hRρ.le (mem_Ioo.mp hmem).1) M).symm
    simpa using hdom
  let η : ℝ := ε ^ p / (2 * 2 ^ (p + 1))
  obtain ⟨R, hR_tail, hR0, hR1⟩ :=
    ((Metric.tendsto_nhds.mp htail_lim η (div_pos hεp (by positivity))).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hR_tail_lt : ∫ ρ in Ioo R 1, M ρ < η := by
    have hnn : 0 ≤ ∫ ρ in Ioo R 1, M ρ := setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (mul_nonneg (by linarith [hR0.trans hρ.1])
        (Real.rpow_nonneg (by nlinarith [hR0.trans hρ.1, hρ.2]) _))
        (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hR_tail
  have hunif : UniformContinuousOn (f : ℂ → ℂ) (closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
      (f.continuousOn.mono (closedBall_subset_ball hR1))
  let δ₀ : ℝ := ((α + 1) * (ε ^ p / 2)) ^ (1 / p)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif δ₀
    (Real.rpow_pos_of_pos (mul_pos hα1 (half_pos hεp)) _)
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ_pos))] with r ⟨hr_lo, hr1⟩
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr_lo.le
  have hr_close : 1 - r < δ := by linarith [le_max_right (0 : ℝ) (1 - δ)]
  split_ifs with hcond
  · rw [dist_eq_norm]
    refine (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp0).mp ?_
    rw [norm_rpow_eq_integral, integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      (radDil p α r hcond.1 hcond.2 f - f).integrable_norm_rpow]
    let g : ℝ → ℝ := fun ρ ↦ 2 * ρ * (1 - ρ ^ 2) ^ α *
      Real.circleAverage (fun z ↦ ‖(radDil p α r hcond.1 hcond.2 f - f) z‖ ^ p) 0 ρ
    have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
      integrableOn_radial_circleAverage_weighted
        (radDil p α r hcond.1 hcond.2 f - f).integrable_norm_rpow
    have h1_le : ∫ ρ in Ioo (0 : ℝ) R, g ρ ≤ ε ^ p / 2 := by
      have hpt : ∀ ρ ∈ Ioo (0 : ℝ) R,
          g ρ ≤ 2 * ρ * (1 - ρ ^ 2) ^ α * ((α + 1) * (ε ^ p / 2)) := fun ρ ⟨hρ0, hρR⟩ ↦ by
        have hci : CircleIntegrable
            (fun z ↦ ‖(radDil p α r hcond.1 hcond.2 f - f) z‖ ^ p) 0 ρ :=
          (((radDil p α r hcond.1 hcond.2 f - f).continuousOn.mono (by
            rw [abs_of_pos hρ0]
            exact sphere_subset_closedBall.trans
              (closedBall_subset_ball (hρR.trans hR1)))).norm.rpow_const
            fun _ _ ↦ Or.inr hp0.le).circleIntegrable'
        refine mul_le_mul_of_nonneg_left (Real.circleAverage_mono_on_of_le_circle hci fun z hz ↦ ?_)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith [hρR.trans hR1]) _))
        have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using hz
        have hzB : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hρR.trans hR1
        have hzR : z ∈ closedBall (0 : ℂ) R := by rw [mem_closedBall_zero_iff, hzn]; exact hρR.le
        have hrzR : (r : ℂ) * z ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, hzn]; nlinarith
        have hdist : dist ((r : ℂ) * z) z < δ := by
          rw [dist_eq_norm, show (r : ℂ) * z - z = ((r - 1 : ℝ) : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), hzn]
          nlinarith [hρR.trans hR1]
        rw [sub_apply, radDil_apply_of_mem _ _ _ _ hzB, ← dist_eq_norm]
        calc dist (f ((r : ℂ) * z)) (f z) ^ p ≤ δ₀ ^ p :=
              Real.rpow_le_rpow dist_nonneg (hδ _ hrzR _ hzR hdist).le hp0.le
          _ = (α + 1) * (ε ^ p / 2) := by
              rw [← Real.rpow_mul (mul_pos hα1 (half_pos hεp)).le,
                one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hw_cont : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ α) (Icc 0 R) :=
        (continuous_const.mul continuous_id).continuousOn.mul
          ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun ρ hρ ↦
            Or.inl (by nlinarith [hρ.1, hρ.2] : 0 < 1 - ρ ^ 2).ne')
      have hw_int : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ α) (Ioo 0 R) volume :=
        (hw_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hw_le : ∫ ρ in Ioo (0 : ℝ) R, 2 * ρ * (1 - ρ ^ 2) ^ α ≤ (α + 1)⁻¹ := by
        rw [setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow hα hR0 hR1, div_eq_mul_inv]
        calc (1 - (1 - R ^ 2) ^ (α + 1)) * (α + 1)⁻¹
            ≤ 1 * (α + 1)⁻¹ := mul_le_mul_of_nonneg_right
              (by linarith [Real.rpow_nonneg (show 0 ≤ 1 - R ^ 2 by nlinarith) (α + 1)])
              (inv_nonneg.mpr hα1.le)
          _ = (α + 1)⁻¹ := one_mul _
      calc ∫ ρ in Ioo (0 : ℝ) R, g ρ
          ≤ ∫ ρ in Ioo (0 : ℝ) R, (2 * ρ * (1 - ρ ^ 2) ^ α) * ((α + 1) * (ε ^ p / 2)) :=
            setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo_right hR1.le))
              (hw_int.mul_const _) measurableSet_Ioo hpt
        _ = (∫ ρ in Ioo (0 : ℝ) R, 2 * ρ * (1 - ρ ^ 2) ^ α) * ((α + 1) * (ε ^ p / 2)) :=
            integral_mul_const _ _
        _ ≤ (α + 1)⁻¹ * ((α + 1) * (ε ^ p / 2)) :=
            mul_le_mul_of_nonneg_right hw_le (mul_nonneg hα1.le (half_pos hεp).le)
        _ = ε ^ p / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hα1.ne', one_mul]
    have h2_lt : ∫ ρ in Ioo R 1, g ρ < ε ^ p / 2 := by
      have hpt : ∀ ρ ∈ Ioo R 1, g ρ ≤ 2 ^ (p + 1) * M ρ := fun ρ ⟨hRρ, hρ1⟩ ↦ by
        have hnn : 0 ≤ 2 * ρ * (1 - ρ ^ 2) ^ α :=
          mul_nonneg (by linarith [hR0.trans hRρ])
            (Real.rpow_nonneg (by nlinarith [hR0.trans hRρ, hρ1]) _)
        have hmul := mul_le_mul_of_nonneg_left
          (circleAverage_radDil_sub_le r hcond.1 hcond.2 f (hR0.trans hRρ) hρ1) hnn
        simpa [g, M, mul_assoc, mul_left_comm, mul_comm] using hmul
      calc ∫ ρ in Ioo R 1, g ρ ≤ ∫ ρ in Ioo R 1, 2 ^ (p + 1) * M ρ :=
            setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo_left hR0.le))
              ((hM_int.mono_set (Ioo_subset_Ioo_left hR0.le)).const_mul _) measurableSet_Ioo hpt
        _ = 2 ^ (p + 1) * ∫ ρ in Ioo R 1, M ρ := integral_const_mul _ _
        _ < 2 ^ (p + 1) * η := mul_lt_mul_of_pos_left hR_tail_lt (by positivity)
        _ = ε ^ p / 2 := by dsimp only [η]; field_simp
    linarith [setIntegral_Ioo_split hR0 hR1 hg_int, h1_le, h2_lt]
  · exact absurd ⟨hr0, hr1.le⟩ hcond

omit [Fact (1 ≤ p)] in
private lemma sum_smul_monomial_apply (s : Finset ℕ) (c : ℕ → ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (∑ n ∈ s, c n • monomial p α n) z = ∑ n ∈ s, c n * z ^ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, smul_apply,
      monomial_apply_of_mem p α a hz, ih]

/-- Polynomials (the `ℂ`-linear span of `DiskWeightedBergmanSpace.monomial p α`) are dense in
`DiskWeightedBergmanSpace p α`. -/
theorem dense_span_monomial :
    Dense (Submodule.span ℂ (Set.range (monomial p α)) :
      Set (DiskWeightedBergmanSpace p α)) := by
  have hp0 : 0 < p := p_pos_density
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨r, hr_dist, hr0, hr1⟩ :=
    ((Metric.tendsto_nhds.mp (tendsto_radDil f) (ε / 2) (half_pos hε)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hrad_eq : (if h : 0 ≤ r ∧ r ≤ 1 then radDil p α r h.1 h.2 f else f) =
      radDil p α r hr0.le hr1.le f := by
    split_ifs with h
    · rfl
    · exact absurd ⟨hr0.le, hr1.le⟩ h
  rw [hrad_eq, dist_eq_norm] at hr_dist
  let R : ℝ := (1 + r) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let C : ℝ := (α + 1) ^ (1 / p) * (1 - R ^ 2) ^ (-((α + 2) / p)) * ‖f‖
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hα1.le _) (Real.rpow_nonneg (by nlinarith) _))
      (norm_nonneg _)
  let a : ℕ → ℂ := fun n ↦ taylorCoeffCLM p α n f * (r : ℂ) ^ n
  have hcoeff : ∀ n : ℕ, ‖a n‖ ≤ C * (r / R) ^ n := fun n ↦ by
    have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) R) :=
      ⟨f.differentiableOn.mono (ball_subset_ball hR_lt.le),
        f.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt))⟩
    have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff
      (C := C) fun w hw ↦ by
        have hwn : ‖w‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hw
        have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hwn]; exact hR_lt)
        rwa [hwn] at hev
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    dsimp only [a]
    rw [taylorCoeffCLM_apply, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
      Complex.norm_of_nonneg hr0.le, div_pow]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖ * r ^ n
        ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * C / R ^ n) * r ^ n := by gcongr
      _ = C * (r ^ n / R ^ n) := by field_simp [hfac.ne', (pow_pos hR_pos n).ne']
  have hgeom : Summable (fun n : ℕ ↦ C * (r / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hR_pos.le)
      ((div_lt_one hR_pos).mpr (by dsimp only [R]; linarith))).mul_left C
  let M_unif : ℝ := (α + 1) ^ (1 / p) * (ε / 2)
  have hM_unif_pos : 0 < M_unif := mul_pos (Real.rpow_pos_of_pos hα1 _) (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp
    (tendsto_sum_nat_add (fun n : ℕ ↦ C * (r / R) ^ n)) M_unif hM_unif_pos).exists
  let q : DiskWeightedBergmanSpace p α := ∑ n ∈ Finset.range N, a n • monomial p α n
  have hq_norm : ‖radDil p α r hr0.le hr1.le f - q‖ ≤ ε / 2 := by
    have h1 : ‖radDil p α r hr0.le hr1.le f - q‖ ≤ (α + 1) ^ (-(1 / p)) * M_unif := by
      refine norm_le_of_forall_mem_ball_norm_le hM_unif_pos.le fun z hz ↦ ?_
      have hsum' : HasSum (fun n : ℕ ↦ a n * z ^ n) (f ((r : ℂ) * z)) :=
        (f.hasSum_taylorCoeffCLM_mul_pow (mapsTo_radDil hr0.le hr1.le hz)).congr_fun fun n ↦ by
          dsimp only [a]; rw [mul_pow]; ring
      rw [sub_apply, radDil_apply_of_mem _ _ _ _ hz, sum_smul_monomial_apply (Finset.range N) a hz]
      have hsub_sum := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ a n * z ^ n) N).mpr hsum'
      have hterm_le : ∀ n : ℕ, ‖a (n + N) * z ^ (n + N)‖ ≤ C * (r / R) ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖a (n + N)‖ * ‖z‖ ^ (n + N) ≤ (C * (r / R) ^ (n + N)) * 1 :=
              mul_le_mul (hcoeff (n + N))
                (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
                (pow_nonneg (norm_nonneg _) _) (mul_nonneg hC_nn (pow_nonneg (by positivity) _))
          _ = C * (r / R) ^ (n + N) := mul_one _
      have hsumm_norm : Summable (fun n : ℕ ↦ ‖a (n + N) * z ^ (n + N)‖) :=
        ((summable_nat_add_iff N).mpr hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      have hle_tail : ‖f ((r : ℂ) * z) - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
          ∑' n : ℕ, C * (r / R) ^ (n + N) := by
        rw [← hsub_sum.tsum_eq]
        exact (norm_tsum_le_tsum_norm hsumm_norm).trans
          (Summable.tsum_le_tsum hterm_le hsumm_norm ((summable_nat_add_iff N).mpr hgeom))
      have hnn : 0 ≤ ∑' n : ℕ, C * (r / R) ^ (n + N) :=
        tsum_nonneg fun n ↦ mul_nonneg hC_nn (pow_nonneg (by positivity) _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN
      exact hle_tail.trans hN.le
    have hcancel : (α + 1) ^ (-(1 / p)) * M_unif = ε / 2 := by
      dsimp only [M_unif]
      rw [← mul_assoc, ← Real.rpow_add hα1, neg_add_cancel, Real.rpow_zero, one_mul]
    rwa [hcancel] at h1
  refine ⟨q, ?_, Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨n, rfl⟩)⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  calc ‖f - q‖ = ‖(f - radDil p α r hr0.le hr1.le f) +
          (radDil p α r hr0.le hr1.le f - q)‖ := by congr 1; abel
    _ ≤ ‖f - radDil p α r hr0.le hr1.le f‖ + ‖radDil p α r hr0.le hr1.le f - q‖ :=
        norm_add_le _ _
    _ = ‖radDil p α r hr0.le hr1.le f - f‖ + ‖radDil p α r hr0.le hr1.le f - q‖ := by
        rw [norm_sub_rev f _]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hr_dist hq_norm
    _ = ε := add_halves ε

end RadialDensity

end DiskWeightedBergmanSpace

/-! ### Continuous Inclusion $H^p(\mathbb{D}) \hookrightarrow A_\alpha^p(\mathbb{D})$ -/

namespace DiskHardySpace

section WeightedBergmanInclusion

variable {p α : ℝ} [Fact (1 ≤ p)]

private lemma p_pos_hardy : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

omit [Fact (1 ≤ p)] in
private lemma circleAverage_norm_rpow_eq_radialMean (f : DiskHardySpace p) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = radialMean p f r := by
  rw [radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [circleMap, zero_add, mul_comm (θ : ℂ) Complex.I]

/-- Every `f : DiskHardySpace p` belongs to `MemLp _ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`
whenever `-1 < α`. -/
theorem memLp_weightedDiskAreaMeasure [Fact (-1 < α)] (f : DiskHardySpace p) :
    MemLp (f : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := p_pos_hardy (p := p)
  have hα : -1 < α := Fact.out
  have hf_meas : Measurable (f : ℂ → ℂ) := by
    classical
    have hpw : (ball (0 : ℂ) 1).piecewise (f : ℂ → ℂ) 0 = (f : ℂ → ℂ) := funext fun z ↦ by
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · rw [Set.piecewise_eq_of_mem _ _ _ hz]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hz, f.eq_zero_of_notMem hz]; rfl
    rw [← hpw]
    exact f.continuousOn.measurable_piecewise continuous_zero.continuousOn
      isOpen_ball.measurableSet
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hint_meas : Measurable (fun z : ℂ ↦ ‖f z‖ₑ ^ p * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    (hf_meas.eNorm.pow_const p).mul hw_meas
  have hlint_lt : ∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α < ⊤ := by
    rw [weightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas (hf_meas.eNorm.pow_const p),
      show (∫⁻ a, ((fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) *
          fun z ↦ ‖f z‖ₑ ^ p) a ∂diskAreaMeasure) =
        ∫⁻ z, ‖f z‖ₑ ^ p * ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) ∂diskAreaMeasure from
        lintegral_congr fun _ ↦ mul_comm _ _,
      lintegral_diskAreaMeasure_eq_polar _ hint_meas]
    have hle_polar :
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ‖f (circleMap 0 r θ)‖ₑ ^ p * ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) ≤
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * Real.pi * r * (1 - r ^ 2) ^ α * ‖f‖ ^ p) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r ⟨hr0, hr1⟩ ↦ ?_)
      have hnorm_circ : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
        rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
      have hinner : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ‖f (circleMap 0 r θ)‖ₑ ^ p * ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) =
          ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * Real.pi * radialMean p f r) := by
        simp_rw [hnorm_circ, mul_comm _ (ENNReal.ofReal ((1 - r ^ 2) ^ α))]
        rw [lintegral_const_mul (f := fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ₑ ^ p) _
          ((hf_meas.comp (continuous_circleMap 0 r).measurable).eNorm.pow_const p)]
        congr 1
        have hf_circ_cont : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ p) := by
          have hsub : sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
            rw [abs_of_pos hr0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
          exact ((f.continuousOn.mono hsub).comp_continuous (continuous_circleMap 0 r)
            fun θ ↦ circleMap_mem_sphere' 0 r θ).norm.rpow_const fun _ ↦ Or.inr hp0.le
        have hint_eq : ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap 0 r θ)‖ ^ p =
            2 * Real.pi * radialMean p f r := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ p) (2 * Real.pi) :=
            fun θ ↦ by dsimp only; rw [periodic_circleMap]
          have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
          rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
          rw [hshift, ← circleAverage_norm_rpow_eq_radialMean, Real.circleAverage_def, smul_eq_mul,
            ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
        rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal
          (hf_circ_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
            Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hinner]
      have hmean_le := radialMean_le_norm_rpow f ⟨hr0.le, hr1⟩
      have hr_le : ENNReal.ofReal r *
            (ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * Real.pi * radialMean p f r)) ≤
          ENNReal.ofReal r *
            (ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * Real.pi * ‖f‖ ^ p)) := by
        gcongr
      refine hr_le.trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith) _), ← ENNReal.ofReal_mul hr0.le]
      congr 1; ring
    have hconst :
        ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * Real.pi * r * (1 - r ^ 2) ^ α * ‖f‖ ^ p) =
          ENNReal.ofReal (Real.pi * ‖f‖ ^ p) *
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) := by
      have hcongr :
          ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (2 * Real.pi * r * (1 - r ^ 2) ^ α * ‖f‖ ^ p) =
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (Real.pi * ‖f‖ ^ p) * ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) :=
        setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          rw [← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
          congr 1; ring
      rw [hcongr, lintegral_const_mul (f := fun r : ℝ ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)) _
        (((continuous_const.mul continuous_id).measurable.mul
          ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)).ennreal_ofReal)]
    have hbound :
        ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                ‖f (circleMap 0 r θ)‖ₑ ^ p * ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) ≤
          ENNReal.ofReal (‖f‖ ^ p * (α + 1)⁻¹) := by
      calc _ ≤ ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ r in Ioo (0 : ℝ) 1,
                ENNReal.ofReal (2 * Real.pi * r * (1 - r ^ 2) ^ α * ‖f‖ ^ p) :=
            mul_le_mul_of_nonneg_left hle_polar bot_le
        _ = ENNReal.ofReal (‖f‖ ^ p) *
              ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) := by
            rw [hconst, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
              show Real.pi⁻¹ * (Real.pi * ‖f‖ ^ p) = ‖f‖ ^ p by field_simp [Real.pi_ne_zero]]
        _ = ENNReal.ofReal (‖f‖ ^ p * (α + 1)⁻¹) := by
            rw [setLIntegral_two_mul_r_mul_one_sub_sq_rpow hα,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn f.continuousOn),
    ENNReal.toReal_ofReal hp0.le]
  exact hlint_lt

/-- Sharp norm bound for `DiskWeightedBergmanSpace.mkOfDifferentiableOn` applied to
`f : DiskHardySpace p`. -/
theorem norm_mkOfDifferentiableOn_weightedBergman_le [Fact (-1 < α)] (f : DiskHardySpace p) :
    ‖DiskWeightedBergmanSpace.mkOfDifferentiableOn p α f f.differentiableOn
      (memLp_weightedDiskAreaMeasure f)‖ ≤ (α + 1) ^ (-(1 / p)) * ‖f‖ := by
  have hp0 : 0 < p := p_pos_hardy (p := p)
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  let F : DiskWeightedBergmanSpace p α :=
    DiskWeightedBergmanSpace.mkOfDifferentiableOn p α f f.differentiableOn
      (memLp_weightedDiskAreaMeasure f)
  have hpow : ‖F‖ ^ p ≤ ((α + 1) ^ (-(1 / p)) * ‖f‖) ^ p := by
    rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real F.integrable_norm_rpow,
      Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg f),
      ← Real.rpow_mul hα1.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
    have hconst : Integrable (fun _ : ℂ ↦ ‖f‖ ^ p) (weightedDiskAreaMeasure α) :=
      integrable_const _
    calc ∫ r in Ioo (0 : ℝ) 1,
          2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖F z‖ ^ p) 0 r
        ≤ ∫ r in Ioo (0 : ℝ) 1,
            2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun _ ↦ ‖f‖ ^ p) 0 r := by
          refine setIntegral_mono_on
            (integrableOn_radial_circleAverage_weighted F.integrable_norm_rpow)
            (integrableOn_radial_circleAverage_weighted hconst) measurableSet_Ioo
            fun r ⟨hr0, hr1⟩ ↦ ?_
          have hcongr : Real.circleAverage (fun z ↦ ‖F z‖ ^ p) 0 r =
              Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
            Real.circleAverage_congr_sphere fun w hw ↦ by
              have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
              have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hr1
              simp [F, hwm]
          rw [hcongr, circleAverage_norm_rpow_eq_radialMean, Real.circleAverage_const]
          exact mul_le_mul_of_nonneg_left (radialMean_le_norm_rpow f ⟨hr0.le, hr1⟩)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) _))
      _ = ∫ _z, ‖f‖ ^ p ∂weightedDiskAreaMeasure α :=
          (integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hconst).symm
      _ = (α + 1)⁻¹ * ‖f‖ ^ p := by
          rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hα1.le _) (norm_nonneg f)) hp0).mp hpow

end WeightedBergmanInclusion

section WeightedBergmanInclusionDef

variable (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- The continuous complex-linear inclusion
`DiskHardySpace.toWeightedBergman : DiskHardySpace p →L[ℂ] DiskWeightedBergmanSpace p α`
with operator norm at most `(α + 1) ^ (-(1 / p))`. -/
def toWeightedBergman : DiskHardySpace p →L[ℂ] DiskWeightedBergmanSpace p α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn p α f f.differentiableOn
        (memLp_weightedDiskAreaMeasure f)
      map_add' := fun f g ↦ by ext z hz; simp [hz]
      map_smul' := fun c f ↦ by ext z hz; simp [hz] }
    ((α + 1) ^ (-(1 / p))) (fun f ↦ norm_mkOfDifferentiableOn_weightedBergman_le f)

end WeightedBergmanInclusionDef

section WeightedBergmanInclusionLemmas

variable {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]

/-- Definitional expansion of `DiskHardySpace.toWeightedBergman`. -/
theorem toWeightedBergman_def (f : DiskHardySpace p) (z : ℂ) :
    toWeightedBergman p α f z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =]
theorem toWeightedBergman_apply_of_mem (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : toWeightedBergman p α f z = f z := by
  rw [toWeightedBergman_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `toWeightedBergman p α f` vanishes. -/
@[grind =]
theorem toWeightedBergman_apply_of_notMem (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : toWeightedBergman p α f z = 0 := by
  rw [toWeightedBergman_def, indicator_of_notMem hz]

/-- Sharp norm bound for the Hardy-to-weighted-Bergman inclusion:
`‖toWeightedBergman p α f‖ ≤ (α + 1) ^ (-(1 / p)) * ‖f‖`. -/
theorem norm_toWeightedBergman_le (f : DiskHardySpace p) :
    ‖toWeightedBergman p α f‖ ≤ (α + 1) ^ (-(1 / p)) * ‖f‖ :=
  norm_mkOfDifferentiableOn_weightedBergman_le f

end WeightedBergmanInclusionLemmas

end DiskHardySpace

end Complex
