module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Inversion
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Closure, Composition, Bounded Duality, and Limit Properties of Stieltjes and CBFs

This module extends `TauCeti.IsStieltjesFunction` and `TauCeti.IsCompleteBernsteinFunction` with
the classical structural closure properties from Chapters 2, 6, and 7 of Schilling–Song–Vondraček
(*Bernstein Functions: Theory and Applications*, 2nd ed., 2012), proved under standard Lean axioms:

- **Pointwise limit closure**: `CompletelyMonotone.isStieltjesFunction_of_tendsto` and
  `CompletelyMonotone.isCompleteBernsteinFunction_of_tendsto` via compactification on $[0, 1]$ and
  Prokhorov compactness.
- **Pick holomorphic sufficiency for Stieltjes functions**:
  `CompletelyMonotone.isStieltjesFunction_of_analyticOnNhd_im_nonpos`.
- **Power functions, scaling, and constant subtraction**:
  `CompletelyMonotone.isCompleteBernsteinFunction_rpow`,
  `CompletelyMonotone.isStieltjesFunction_rpow_neg`,
  `TauCeti.IsCompleteBernsteinFunction.comp_mul_const`,
  `TauCeti.IsStieltjesFunction.comp_mul_const`,
  `TauCeti.IsCompleteBernsteinFunction.sub_const`.
- **Composition closure**: `TauCeti.IsCompleteBernsteinFunction.comp`,
  `TauCeti.IsCompleteBernsteinFunction.comp_isStieltjesFunction`, and
  `TauCeti.IsStieltjesFunction.comp_isCompleteBernsteinFunction`.
- **Inversion and shift characterizations**:
  `TauCeti.IsCompleteBernsteinFunction.exists_isCompleteBernsteinFunction_eqOn_inv_comp_inv`,
  `CompletelyMonotone.isCompleteBernsteinFunction_iff_inv_comp_inv`,
  `TauCeti.IsCompleteBernsteinFunction.isStieltjesFunction_add_inv`, and
  `CompletelyMonotone.isCompleteBernsteinFunction_iff_forall_add_inv_isStieltjesFunction`.
- **Bounded Stieltjes / complete Bernstein duality**:
  `TauCeti.IsStieltjesFunction.exists_isCompleteBernsteinFunction_eqOn_sub_of_bddAbove`,
  `TauCeti.IsCompleteBernsteinFunction.exists_isStieltjesFunction_eqOn_sub_of_bddAbove`, and
  `TauCeti.IsCompleteBernsteinFunction.isStieltjesFunction_const_sub_of_tendsto_atTop`.
- **Positivity of continuous Laplace densities**:
  `CompletelyMonotone.nonneg_of_realLaplaceTransform_isCompletelyMonotoneOnIoi`.

## References

* K. Górska, A. Horzela, *Non-Debye relaxations: two types of memories and their Stieltjes
  character*, arXiv:2104.04973 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal NNReal

/-! ### Section 1: Compactified Stieltjes kernel and pointwise limit closure -/

namespace CompletelyMonotone

/-- Clamped kernel $y \mapsto (s u + (1 - u))^{-1}$ where $u = \max(0, \min(1, y))$, used to
compactify Stieltjes representations onto $[0, 1]$. -/
private def compactStieltjesKernel (s y : ℝ) : ℝ :=
  (s * max 0 (min 1 y) + (1 - max 0 (min 1 y)))⁻¹

private lemma compactStieltjesKernel_denom_ge (s y : ℝ) :
    min s 1 ≤ s * max 0 (min 1 y) + (1 - max 0 (min 1 y)) := by
  set u : ℝ := max 0 (min 1 y)
  have hu0 : 0 ≤ u := le_max_left 0 _
  have hu1 : u ≤ 1 := max_le zero_le_one (min_le_left 1 y)
  have h1 : min s 1 * u ≤ s * u := mul_le_mul_of_nonneg_right (min_le_left s 1) hu0
  have h2 : min s 1 * (1 - u) ≤ 1 * (1 - u) :=
    mul_le_mul_of_nonneg_right (min_le_right s 1) (sub_nonneg.mpr hu1)
  linarith

private lemma compactStieltjesKernel_denom_pos {s : ℝ} (hs : 0 < s) (y : ℝ) :
    0 < s * max 0 (min 1 y) + (1 - max 0 (min 1 y)) :=
  (lt_min hs one_pos).trans_le (compactStieltjesKernel_denom_ge s y)

private lemma compactStieltjesKernel_eq_of_mem_Icc {s y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    compactStieltjesKernel s y = (s * y + (1 - y))⁻¹ := by
  have hmin : min (1 : ℝ) y = y := min_eq_right hy.2
  have hmax : max (0 : ℝ) y = y := max_eq_right hy.1
  simp [compactStieltjesKernel, hmin, hmax]

private lemma compactStieltjesKernel_zero (s : ℝ) : compactStieltjesKernel s 0 = 1 := by
  rw [compactStieltjesKernel_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num

private lemma compactStieltjesKernel_one (s : ℝ) : compactStieltjesKernel s 1 = s⁻¹ := by
  rw [compactStieltjesKernel_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; simp

private lemma compactStieltjesKernel_at_one (y : ℝ) : compactStieltjesKernel 1 y = 1 := by
  simp [compactStieltjesKernel]

private lemma continuous_compactStieltjesKernel {s : ℝ} (hs : 0 < s) :
    Continuous (compactStieltjesKernel s) := by
  refine Continuous.inv₀ ?_ fun y ↦ (compactStieltjesKernel_denom_pos hs y).ne'
  have hclamp : Continuous (fun y : ℝ ↦ max (0 : ℝ) (min 1 y)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact (continuous_const.mul hclamp).add (continuous_const.sub hclamp)

private def compactStieltjesKernelBCF {s : ℝ} (hs : 0 < s) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (compactStieltjesKernel s)
    (continuous_compactStieltjesKernel hs) (min s 1)⁻¹ fun y ↦ by
      have hpos := compactStieltjesKernel_denom_pos hs y
      have hge := compactStieltjesKernel_denom_ge s y
      rw [compactStieltjesKernel, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_anti₀ (lt_min hs one_pos) hge

private def stieltjesCompactMeasure (μ : Measure ℝ≥0) (a b : ℝ≥0) : Measure ℝ :=
  (b : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (a : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
    (μ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (TauCeti.stieltjesWeight x)).map
      (fun x : ℝ≥0 ↦ (1 + (x : ℝ))⁻¹)

private lemma isFiniteMeasure_withDensity_stieltjesWeight {μ : Measure ℝ≥0}
    (hμ : Integrable TauCeti.stieltjesWeight μ) :
    IsFiniteMeasure (μ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (TauCeti.stieltjesWeight x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnn : 0 ≤ᵐ[μ] TauCeti.stieltjesWeight :=
    .of_forall fun x ↦ by rw [TauCeti.stieltjesWeight_apply]; positivity
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hμ.2

private lemma isFiniteMeasure_stieltjesCompactMeasure {μ : Measure ℝ≥0}
    (hμ : Integrable TauCeti.stieltjesWeight μ) (a b : ℝ≥0) :
    IsFiniteMeasure (stieltjesCompactMeasure μ a b) := by
  have : IsFiniteMeasure
      (μ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (TauCeti.stieltjesWeight x)) :=
    isFiniteMeasure_withDensity_stieltjesWeight hμ
  have : IsFiniteMeasure ((b : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  have : IsFiniteMeasure ((a : ℝ≥0∞) • Measure.dirac (1 : ℝ)) := ⟨by simp⟩
  have : IsFiniteMeasure
      ((μ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (TauCeti.stieltjesWeight x)).map
        (fun x : ℝ≥0 ↦ (1 + (x : ℝ))⁻¹)) :=
    Measure.isFiniteMeasure_map _ _
  dsimp only [stieltjesCompactMeasure]
  infer_instance

private lemma stieltjesCompactMeasure_compl_Icc (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    stieltjesCompactMeasure μ a b (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hφ : Measurable (fun x : ℝ≥0 ↦ (1 + (x : ℝ))⁻¹) := by fun_prop
  have hpre : (fun x : ℝ≥0 ↦ (1 + (x : ℝ))⁻¹) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [x.coe_nonneg])⟩
  simp only [stieltjesCompactMeasure, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
    Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
    Measure.map_apply hφ isClosed_Icc.measurableSet.compl, hpre]
  simp

private lemma integral_compactStieltjesKernel_stieltjesCompactMeasure
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ} (h : TauCeti.RepresentsStieltjes μ a b g)
    {s : ℝ} (hs : 0 < s) :
    ∫ y, compactStieltjesKernel s y ∂(stieltjesCompactMeasure μ a b) = g s := by
  set ν₁ : Measure ℝ := (b : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  set ν₂ : Measure ℝ := (a : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  set μw : Measure ℝ≥0 := μ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (TauCeti.stieltjesWeight x)
  set φ : ℝ≥0 → ℝ := fun x ↦ (1 + (x : ℝ))⁻¹
  set ν₃ : Measure ℝ := μw.map φ
  have : IsFiniteMeasure μw := isFiniteMeasure_withDensity_stieltjesWeight h.integrable_weight
  have : IsFiniteMeasure ν₁ := ⟨by simp [ν₁]⟩
  have : IsFiniteMeasure ν₂ := ⟨by simp [ν₂]⟩
  have : IsFiniteMeasure ν₃ := Measure.isFiniteMeasure_map _ _
  have hint : ∀ (m : Measure ℝ) [IsFiniteMeasure m], Integrable (compactStieltjesKernel s) m :=
    fun m _ ↦ (compactStieltjesKernelBCF hs).integrable (μ := m)
  have h1 : ∫ y, compactStieltjesKernel s y ∂ν₁ = (b : ℝ) := by
    rw [integral_smul_measure, integral_dirac, compactStieltjesKernel_zero]
    simp [ENNReal.coe_toReal]
  have h2 : ∫ y, compactStieltjesKernel s y ∂ν₂ = (a : ℝ) / s := by
    rw [integral_smul_measure, integral_dirac, compactStieltjesKernel_one]
    simp [ENNReal.coe_toReal, div_eq_mul_inv]
  have h3 : ∫ y, compactStieltjesKernel s y ∂ν₃ = ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ := by
    have hφm : Measurable φ := by fun_prop
    rw [integral_map hφm.aemeasurable (continuous_compactStieltjesKernel hs).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hx : (0 : ℝ) ≤ (x : ℝ) := x.coe_nonneg
    have hmem : φ x ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    rw [TauCeti.stieltjesWeight_apply, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      compactStieltjesKernel_eq_of_mem_Icc hmem]
    dsimp only [φ]
    have h1x : (0 : ℝ) < 1 + (x : ℝ) := by positivity
    have hsx : (0 : ℝ) < s + (x : ℝ) := by positivity
    have hden : s * (1 + (x : ℝ))⁻¹ + (1 - (1 + (x : ℝ))⁻¹) = (s + (x : ℝ)) / (1 + (x : ℝ)) := by
      field_simp
      ring
    rw [hden]
    field_simp
  rw [stieltjesCompactMeasure, integral_add_measure (hint (ν₁ + ν₂)) (hint ν₃),
    integral_add_measure (hint ν₁) (hint ν₂), h1, h2, h3,
    h.eq_div_add_add_integral_inv_add hs]
  ring

private lemma stieltjesCompactMeasure_real_univ {μ : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b g) :
    (stieltjesCompactMeasure μ a b).real univ = g 1 := by
  have : IsFiniteMeasure (stieltjesCompactMeasure μ a b) :=
    isFiniteMeasure_stieltjesCompactMeasure h.integrable_weight a b
  have h1 := integral_compactStieltjesKernel_stieltjesCompactMeasure h one_pos
  simp only [compactStieltjesKernel_at_one, integral_const, smul_eq_mul, mul_one] at h1
  exact h1

private lemma representsStieltjes_of_integral_compactStieltjesKernel {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hsupp : ν (Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ}
    (hf : ∀ s : ℝ, 0 < s → f s = ∫ y, compactStieltjesKernel s y ∂ν) :
    TauCeti.IsStieltjesFunction f := by
  set a : ℝ≥0 := ⟨ν.real {1}, measureReal_nonneg⟩
  set b : ℝ≥0 := ⟨ν.real {0}, measureReal_nonneg⟩
  set ψ : ℝ → ℝ≥0 := fun y ↦ ((1 - y) / y).toNNReal
  have hψm : Measurable ψ := by fun_prop
  set m₀ : Measure ℝ := (ν.restrict (Ioo (0 : ℝ) 1)).withDensity (fun y ↦ ENNReal.ofReal y⁻¹)
  set μ : Measure ℝ≥0 := m₀.map ψ
  have hμ0 : μ {0} = 0 := by
    rw [Measure.map_apply hψm (measurableSet_singleton 0),
      withDensity_apply _ (hψm (measurableSet_singleton 0)),
      Measure.restrict_restrict (hψm (measurableSet_singleton 0))]
    have hempty : ψ ⁻¹' {0} ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      intro hy0 hy1 hy2
      have hpos : 0 < (1 - y) / y := div_pos (sub_pos.mpr hy2) hy1
      exact absurd (Real.toNNReal_pos.mpr hpos) (by simp [ψ, hy0])
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hμw : Integrable TauCeti.stieltjesWeight μ := by
    refine ⟨TauCeti.measurable_stieltjesWeight.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_map (by fun_prop) hψm,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have hle : ∫⁻ y, ENNReal.ofReal y⁻¹ * ‖TauCeti.stieltjesWeight (ψ y)‖ₑ ∂ν.restrict (Ioo 0 1) ≤
        ∫⁻ _y, (1 : ℝ≥0∞) ∂ν.restrict (Ioo 0 1) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun y hy ↦ ?_)
      have hy0 : 0 < y := hy.1
      have h1y : 0 < 1 - y := sub_pos.mpr hy.2
      have hψy : (ψ y : ℝ) = (1 - y) / y := Real.coe_toNNReal _ (div_pos h1y hy0).le
      have hsw : TauCeti.stieltjesWeight (ψ y) = y := by
        rw [TauCeti.stieltjesWeight_apply, hψy]
        field_simp
        ring
      rw [hsw, Real.eNorm_eq_ofReal hy0.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hy0.le),
        inv_mul_cancel₀ hy0.ne', ENNReal.ofReal_one]
    exact hle.trans_lt (by simp [measure_lt_top])
  rw [TauCeti.isStieltjesFunction_iff]
  refine ⟨a, b, μ, TauCeti.representsStieltjes_iff.mpr ⟨hμ0, hμw, fun s hs ↦ ?_⟩⟩
  rw [hf s hs]
  have hIcc : Icc (0 : ℝ) 1 = {(0 : ℝ)} ∪ ({(1 : ℝ)} ∪ Ioo (0 : ℝ) 1) := by
    ext y
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩
      rcases h0.eq_or_lt with rfl | h0'
      · exact Or.inl rfl
      · rcases h1.eq_or_lt with rfl | h1'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h0', h1'⟩)
    · rintro (rfl | rfl | ⟨h0, h1⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨h0.le, h1.le⟩
  have hdisj1 : Disjoint ({(0 : ℝ)} : Set ℝ) ({(1 : ℝ)} ∪ Ioo (0 : ℝ) 1) := by
    rw [Set.disjoint_singleton_left]; simp
  have hdisj2 : Disjoint ({(1 : ℝ)} : Set ℝ) (Ioo (0 : ℝ) 1) := by
    rw [Set.disjoint_singleton_left]; simp
  have hint_all : Integrable (compactStieltjesKernel s) ν :=
    (compactStieltjesKernelBCF hs).integrable (μ := ν)
  have hsplit : ∫ y, compactStieltjesKernel s y ∂ν =
      (b : ℝ) + (a : ℝ) / s + ∫ y in Ioo (0 : ℝ) 1, compactStieltjesKernel s y ∂ν := by
    have hrest : ν = ν.restrict (Icc (0 : ℝ) 1) :=
      (Measure.restrict_eq_self_of_ae_mem
        ((measure_eq_zero_iff_ae_notMem.mp hsupp).mono fun _ h ↦ not_not.mp h)).symm
    conv_lhs => rw [hrest]
    rw [hIcc,
      setIntegral_union hdisj1 ((measurableSet_singleton 1).union measurableSet_Ioo)
        hint_all.integrableOn hint_all.integrableOn,
      setIntegral_union hdisj2 measurableSet_Ioo hint_all.integrableOn hint_all.integrableOn,
      integral_singleton, integral_singleton, compactStieltjesKernel_zero,
      compactStieltjesKernel_one]
    have ha : (a : ℝ) = ν.real {1} := rfl
    have hb : (b : ℝ) = ν.real {0} := rfl
    simp only [smul_eq_mul, mul_one, ha, hb, div_eq_mul_inv]
    ring
  have hIoo : ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ =
      ∫ y in Ioo (0 : ℝ) 1, compactStieltjesKernel s y ∂ν := by
    rw [integral_map hψm.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have hψy : (ψ y : ℝ) = (1 - y) / y := Real.coe_toNNReal _ (div_pos h1y hy0).le
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hy0.le), smul_eq_mul, hψy,
      compactStieltjesKernel_eq_of_mem_Icc ⟨hy0.le, hy.2.le⟩]
    have hden : 0 < s * y + (1 - y) := by nlinarith
    field_simp
  rw [hsplit, hIoo]
  ring

/-- **Pointwise limit closure for Stieltjes functions** (Schilling–Song–Vondraček 2012,
Theorem 2.2(iii)): if a family of Stieltjes functions converges pointwise on $(0, \infty)$ along a
proper filter `L`, then the limit is a Stieltjes function. -/
theorem isStieltjesFunction_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ᶠ i in L, TauCeti.IsStieltjesFunction (F i))
    (hlim : ∀ s : ℝ, 0 < s → Tendsto (fun i ↦ F i s) L (𝓝 (f s))) :
    TauCeti.IsStieltjesFunction f := by
  classical
  have hrep_ex : ∀ i, ∃ ν : FiniteMeasure ℝ,
      TauCeti.IsStieltjesFunction (F i) →
        (ν : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
        (ν : Measure ℝ).real univ = F i 1 ∧
        ∀ s : ℝ, 0 < s → ∫ y, compactStieltjesKernel s y ∂(ν : Measure ℝ) = F i s := by
    intro i
    by_cases hi : TauCeti.IsStieltjesFunction (F i)
    · obtain ⟨a, b, μ, hrep⟩ := TauCeti.isStieltjesFunction_iff.mp hi
      exact ⟨⟨stieltjesCompactMeasure μ a b,
          isFiniteMeasure_stieltjesCompactMeasure hrep.integrable_weight a b⟩, fun _ ↦
        ⟨stieltjesCompactMeasure_compl_Icc μ a b, stieltjesCompactMeasure_real_univ hrep,
          fun s hs ↦ integral_compactStieltjesKernel_stieltjesCompactMeasure hrep hs⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose νs hνs_prop using hrep_ex
  let U : Ultrafilter ι := Ultrafilter.of L
  have hUL : (U : Filter ι) ≤ L := Ultrafilter.of_le L
  have hbdd1 : ∀ᶠ i in L, F i 1 ≤ f 1 + 1 :=
    (hlim 1 one_pos).eventually (Iic_mem_nhds (by linarith))
  have hU_ev : ∀ᶠ i in U,
      (νs i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧ (νs i : Measure ℝ).real univ ≤ f 1 + 1 :=
    hUL <| (hF.and hbdd1).mono fun i ⟨hi, hle⟩ ↦
      ⟨(hνs_prop i hi).1, (hνs_prop i hi).2.1.trans_le hle⟩
  obtain ⟨ν, hνsupp, hνlim⟩ :=
    TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero isCompact_Icc hU_ev
  refine representsStieltjes_of_integral_compactStieltjesKernel hνsupp fun s hs ↦ ?_
  have hlim_int : Tendsto (fun i ↦ ∫ y, compactStieltjesKernel s y ∂(νs i : Measure ℝ))
      (U : Filter ι) (𝓝 (∫ y, compactStieltjesKernel s y ∂(ν : Measure ℝ))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hνlim) (compactStieltjesKernelBCF hs)
  have hlim_f : Tendsto (fun i ↦ F i s) (U : Filter ι) (𝓝 (f s)) :=
    (hlim s hs).mono_left hUL
  have hcongr : (fun i ↦ ∫ y, compactStieltjesKernel s y ∂(νs i : Measure ℝ)) =ᶠ[U]
      fun i ↦ F i s :=
    hUL <| hF.mono fun i hi ↦ (hνs_prop i hi).2.2 s hs
  exact tendsto_nhds_unique hlim_f (hlim_int.congr' hcongr)

/-- **Pointwise limit closure for complete Bernstein functions** (Schilling–Song–Vondraček 2012,
Corollary 7.6): if a family of complete Bernstein functions converges pointwise on $(0, \infty)$
along a proper filter `L` to a function `f` that is right-continuous at `0`, then `f` is a
complete Bernstein function. -/
theorem isCompleteBernsteinFunction_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ᶠ i in L, TauCeti.IsCompleteBernsteinFunction (F i))
    (hlim : ∀ s : ℝ, 0 < s → Tendsto (fun i ↦ F i s) L (𝓝 (f s)))
    (hzero : ContinuousWithinAt f (Ici 0) 0) :
    TauCeti.IsCompleteBernsteinFunction f := by
  have hS : TauCeti.IsStieltjesFunction (fun s ↦ f s / s) :=
    isStieltjesFunction_of_tendsto (F := fun i s ↦ F i s / s)
      (hF.mono fun i hi ↦ hi.isStieltjesFunction_div)
      (fun s hs ↦ (hlim s hs).div_const s)
  obtain ⟨g, hg, hgf⟩ :=
    TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp hS
  have hgf_Ioi : EqOn g f (Ioi 0) := fun s hs ↦ by
    have h1 := hgf hs
    dsimp only at h1
    rw [h1, mul_div_cancel₀ _ (mem_Ioi.mp hs).ne']
  have hg0 : g 0 = f 0 := by
    have hgt : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      ((hg.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)).mono
        Ioi_subset_Ici_self).tendsto
    have hft : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (continuousWithinAt_Ioi_iff_Ici.mpr hzero).tendsto
    exact tendsto_nhds_unique' (nhdsGT_neBot (0 : ℝ))
      (hgt.congr' (hgf_Ioi.eventuallyEq_of_mem self_mem_nhdsWithin)) hft
  refine hg.congr fun s hs ↦ ?_
  rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs'
  · exact hg0.symm
  · exact (hgf_Ioi hs').symm

/-! ### Section 2: Pick holomorphic sufficiency for Stieltjes functions -/

/-- Schwarz reflection on the slit plane: a holomorphic function on `slitPlane` that takes real
values on $(0, \infty)$ commutes with complex conjugation throughout `slitPlane`. -/
private lemma map_conj_of_analyticOnNhd_slitPlane {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (hFf : ∀ t : ℝ, 0 < t → F t = f t)
    {z : ℂ} (hz : z ∈ slitPlane) : F (conj z) = conj (F z) := by
  have hconj_slit : ∀ w ∈ slitPlane, conj w ∈ slitPlane := fun w hw ↦ by
    rw [mem_slitPlane_iff] at hw ⊢
    simpa [conj_re, conj_im] using hw
  have hdiff : DifferentiableOn ℂ (fun w ↦ conj (F (conj w))) slitPlane := by
    intro w hw
    have hFw : HasDerivAt F (deriv F (conj w)) (conj w) :=
      (hF (conj w) (hconj_slit w hw)).differentiableAt.hasDerivAt
    have hconj_nhds : Tendsto (fun t : ℂ ↦ conj t) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa [Function.comp_def] using Complex.continuous_conj.tendsto (0 : ℂ) :
            Tendsto (fun t : ℂ ↦ conj t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht⟩
    have hslope := (Complex.conjCLE.continuous.tendsto (deriv F (conj w))).comp
      ((hasDerivAt_iff_tendsto_slope_zero.mp hFw).comp hconj_nhds)
    have hderiv : HasDerivAt (fun u ↦ conj (F (conj u))) (conj (deriv F (conj w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine hslope.congr fun t ↦ ?_
      simp only [Function.comp_def, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
        Complex.conjCLE_apply, starRingEnd_self_apply]
    exact hderiv.differentiableAt.differentiableWithinAt
  have heq := (hdiff.analyticOnNhd isOpen_slitPlane).eqOn_slitPlane_of_ofReal_pos_eq hF
    fun t ht ↦ by simp [hFf t ht]
  have h1 := heq hz
  simpa using congrArg (starRingEnd ℂ) h1

/-- Dichotomy for a holomorphic function on the upper half-plane with nonpositive imaginary part:
either its imaginary part is strictly negative throughout the upper half-plane, or it is constant
on the upper half-plane. -/
private lemma im_neg_or_const_on_upperHalfPlane {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (F z).im ≤ 0) :
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (F z).im < 0) ∨
      ∃ c : ℂ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F z = c := by
  have hV_diff : DifferentiableOn ℂ (fun z ↦ -F z) UpperHalfPlane.upperHalfPlaneSet :=
    (hF.differentiableOn.mono fun z hz ↦ mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hz))).neg
  have hV_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (-F z).im := fun z hz ↦ by
    simpa using neg_nonneg.mpr (him z hz)
  obtain ⟨ρ, b, hρfin, hb, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hV_diff hV_im
  let _ : IsFiniteMeasure ρ := hρfin
  by_cases hzero : b = 0 ∧ ρ = 0
  · obtain ⟨rfl, rfl⟩ := hzero
    refine Or.inr ⟨-((-F I).re : ℂ), fun z hz ↦ ?_⟩
    have h1 := hrep z hz
    simp only [ofReal_zero, zero_mul, zero_add, integral_zero_measure] at h1
    exact neg_eq_iff_eq_neg.mp h1
  · refine Or.inl fun z hz ↦ ?_
    have hz_pos : 0 < z.im := hz
    have hpk (x : ℝ) : 0 < (TauCeti.nevanlinnaKernel z x).im := by
      rw [TauCeti.nevanlinnaKernel_im]
      exact div_pos (mul_pos hz_pos (by positivity))
        (normSq_pos.mpr fun h0 ↦ hz_pos.ne' (by simpa [sub_im] using congrArg Complex.im h0))
    have him_eq : (-F z).im =
        b * z.im + ∫ x : ℝ, (TauCeti.nevanlinnaKernel z x).im ∂ρ := by
      rw [hrep z hz, add_im, add_im, im_ofReal_mul, ofReal_im, add_zero,
        show (∫ x : ℝ, TauCeti.nevanlinnaKernel z x ∂ρ).im =
          ∫ x : ℝ, (TauCeti.nevanlinnaKernel z x).im ∂ρ by
            simpa [RCLike.im_to_complex] using
              (integral_im (TauCeti.integrable_nevanlinnaKernel hz_pos ρ)).symm]
    have hpos_im : 0 < (-F z).im := by
      rw [him_eq]
      by_cases hb0 : b = 0
      · rw [hb0, zero_mul, zero_add]
        exact lt_of_not_ge fun hle ↦ hzero ⟨hb0,
          TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos (.of_forall hpk)
            (TauCeti.integrable_nevanlinnaKernel hz_pos ρ).im
            (le_antisymm hle (integral_nonneg fun _ ↦ (hpk _).le))⟩
      · linarith [mul_pos (hb.lt_of_ne' hb0) hz_pos,
          integral_nonneg (μ := ρ) fun x ↦ (hpk x).le]
    simpa using hpos_im

/-- **Holomorphic Pick sufficiency for Stieltjes functions** (Schilling–Song–Vondraček 2012,
Theorem 7.3): a nonnegative function on $(0, \infty)$ that extends holomorphically to the slit
plane $\mathbb{C} \setminus (-\infty, 0]$ and maps the upper half-plane into the closed lower
half-plane is a Stieltjes function. -/
theorem isStieltjesFunction_of_analyticOnNhd_im_nonpos {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (hFf : ∀ t : ℝ, 0 < t → F t = f t)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (F z).im ≤ 0)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ f t) :
    TauCeti.IsStieltjesFunction f := by
  rcases im_neg_or_const_on_upperHalfPlane hF him with hstrict | ⟨c, hc⟩
  · have hshift : ∀ ε : ℝ, 0 < ε → TauCeti.IsStieltjesFunction (fun t ↦ f t + ε) := by
      intro ε hε
      let G : ℂ → ℂ := fun z ↦ F z + (ε : ℂ)
      have hG_an : AnalyticOnNhd ℂ G slitPlane := hF.add analyticOnNhd_const
      have hG_ne : ∀ z ∈ slitPlane, G z ≠ 0 := by
        intro z hz h0
        rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
        · have hconj_pos : (conj z) ∈ UpperHalfPlane.upperHalfPlaneSet := by
            change 0 < (conj z).im; simp [him_neg]
          have h1 := hstrict (conj z) hconj_pos
          rw [map_conj_of_analyticOnNhd_slitPlane hF hFf hz, conj_im] at h1
          have h2 : (G z).im = 0 := by rw [h0, zero_im]
          simp only [G, add_im, ofReal_im, add_zero] at h2
          linarith
        · have hre : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr him_zero)
          have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him_zero])
          rw [hzeq] at h0
          simp only [G, hFf z.re hre, ← ofReal_add, ofReal_eq_zero] at h0
          linarith [hpos z.re hre]
        · have h1 := hstrict z him_pos
          have h2 : (G z).im = 0 := by rw [h0, zero_im]
          simp only [G, add_im, ofReal_im, add_zero] at h2
          linarith
      obtain ⟨g, hg, hgf⟩ := TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd
        (f := fun t ↦ (f t + ε)⁻¹) (F := fun z ↦ (G z)⁻¹)
        (hG_an.inv hG_ne)
        (fun t ht ↦ by simp [G, hFf t ht])
        (fun z hz ↦ by
          rw [inv_im]
          have hGim : (G z).im ≤ 0 := by simpa [G] using him z hz
          exact div_nonneg (neg_nonneg.mpr hGim) (normSq_nonneg _))
        (fun t ht ↦ inv_nonneg.mpr (add_nonneg (hpos t ht) hε.le))
      exact TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mpr
        ⟨g, hg, hgf⟩
    refine isStieltjesFunction_of_tendsto (L := 𝓝[>] (0 : ℝ))
      (F := fun ε t ↦ f t + ε)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ hshift ε hε) fun s _ ↦ ?_
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id (x := 𝓝 (0 : ℝ)))).const_add (f s)
  · have hconst : ∀ t : ℝ, 0 < t → (f t : ℂ) = c := by
      intro t ht
      have htend : Tendsto (fun n : ℕ ↦ (t : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop
          (𝓝 (t : ℂ)) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hmul : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp hinv).mul_const I
        simpa using hmul.const_add (t : ℂ)
      have hFcont : ContinuousAt F (t : ℂ) :=
        (hF (t : ℂ) (ofReal_mem_slitPlane.mpr ht)).continuousAt
      have hlim1 : Tendsto (fun n : ℕ ↦ F ((t : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)) atTop
          (𝓝 (f t : ℂ)) := by
        rw [← hFf t ht]; exact hFcont.tendsto.comp htend
      have hlim2 : Tendsto (fun n : ℕ ↦ F ((t : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)) atTop
          (𝓝 c) :=
        tendsto_const_nhds.congr fun n ↦ (hc _ (by
          change 0 < ((t : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          positivity)).symm
      exact tendsto_nhds_unique hlim1 hlim2
    refine (TauCeti.isStieltjesFunction_const (hpos 1 one_pos)).congr fun t ht ↦ ?_
    exact ofReal_injective ((hconst t ht).trans (hconst 1 one_pos).symm)

/-! ### Section 3: Power functions, scaling, and constant subtraction -/

/-- **Power functions $s \mapsto s^\alpha$ for $\alpha \in [0, 1]$ are complete Bernstein
functions** (Schilling–Song–Vondraček 2012, Chapter 6). -/
theorem isCompleteBernsteinFunction_rpow {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ s ^ α) := by
  rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  refine ⟨(Real.continuous_rpow_const h0).continuousWithinAt,
    fun t ht ↦ Real.rpow_nonneg ht.le α, fun z ↦ z ^ (α : ℂ), ?_, ?_, ?_⟩
  · exact (DifferentiableOn.cpow_const differentiableOn_id fun _ hz ↦ hz).analyticOnNhd
      isOpen_slitPlane
  · intro t ht
    exact (Complex.ofReal_cpow ht.le α).symm
  · intro z hz
    have hz_pos : 0 < z.im := hz
    rw [Complex.cpow_ofReal_im]
    have harg0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz_pos.le
    have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) α)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg harg0 h0) (by nlinarith [Real.pi_pos]))

/-- **Negative power functions $s \mapsto s^{-\alpha}$ for $\alpha \in [0, 1]$ are Stieltjes
functions.** -/
theorem isStieltjesFunction_rpow_neg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    TauCeti.IsStieltjesFunction (fun s : ℝ ↦ s ^ (-α)) :=
  (isCompleteBernsteinFunction_rpow h0 h1).isStieltjesFunction_inv.congr fun _ ht ↦
    Real.rpow_neg (mem_Ioi.mp ht).le α

end CompletelyMonotone

namespace TauCeti.IsCompleteBernsteinFunction

/-- Complete Bernstein functions are closed under nonnegative input scaling $s \mapsto f(c s)$. -/
theorem comp_mul_const {f : ℝ → ℝ} (hf : IsCompleteBernsteinFunction f) {c : ℝ} (hc : 0 ≤ c) :
    IsCompleteBernsteinFunction (fun s ↦ f (c * s)) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simpa using isCompleteBernsteinFunction_const (hf.isBernsteinFunction.nonneg le_rfl)
  · rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
    obtain ⟨G, hG, hGf, hGim⟩ := hf.exists_analyticOnNhd_slitPlane
    have hcont : ContinuousWithinAt (fun s ↦ f (c * s)) (Ici 0) 0 := by
      have hmul : ContinuousWithinAt (fun s : ℝ ↦ c * s) (Ici 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ ↦ c * s) (Ici 0) (Ici 0) :=
        fun s hs ↦ mul_nonneg hc (mem_Ici.mp hs)
      have hf0 : ContinuousWithinAt f (Ici 0) (c * 0) := by
        simpa using hf.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)
      exact hf0.comp hmul hmaps
    refine ⟨hcont, fun t ht ↦ hf.isBernsteinFunction.nonneg (mul_nonneg hc ht.le),
      fun z ↦ G ((c : ℂ) * z),
      hG.comp (analyticOnNhd_const.mul analyticOnNhd_id)
        (fun z hz ↦ ofReal_mul_mem_slitPlane hcpos hz),
      fun t ht ↦ by simpa [ofReal_mul] using hGf (c * t) (mul_pos hcpos ht),
      fun z hz ↦ ?_⟩
    have hz_pos : 0 < z.im := hz
    have hcz_im : 0 < ((c : ℂ) * z).im := by rw [im_ofReal_mul]; exact mul_pos hcpos hz_pos
    exact nonneg_of_mul_nonneg_right
      (hGim _ (mem_slitPlane_iff.mpr (Or.inr hcz_im.ne'))) hcz_im

/-- Subtracting a constant $c \in [0, f(0)]$ from a complete Bernstein function yields a complete
Bernstein function. -/
theorem sub_const {f : ℝ → ℝ} (hf : IsCompleteBernsteinFunction f) {c : ℝ}
    (hc0 : 0 ≤ c) (hcf : c ≤ f 0) :
    IsCompleteBernsteinFunction (fun s ↦ f s - c) := by
  obtain ⟨a, b, μ, hrep⟩ := isCompleteBernsteinFunction_iff.mp hf
  have hca : c.toNNReal ≤ a := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc0, ← hrep.apply_zero]
    exact hcf
  rw [isCompleteBernsteinFunction_iff]
  refine ⟨a - c.toNNReal, b, μ, representsCompleteBernstein_iff.mpr
    ⟨hrep.measure_singleton_zero, hrep.integrable_weight, fun t ht ↦ ?_⟩⟩
  dsimp only
  rw [hrep.eq_stieltjesBernsteinTransform ht, stieltjesBernsteinTransform_apply,
    stieltjesBernsteinTransform_apply, NNReal.coe_sub hca, Real.coe_toNNReal c hc0]
  ring

end TauCeti.IsCompleteBernsteinFunction

namespace TauCeti.IsStieltjesFunction

/-- Stieltjes functions are closed under positive input scaling $s \mapsto f(c s)$. -/
theorem comp_mul_const {f : ℝ → ℝ} (hf : IsStieltjesFunction f) {c : ℝ} (hc : 0 < c) :
    IsStieltjesFunction (fun s ↦ f (c * s)) := by
  obtain ⟨g, hg, hgf⟩ := isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp hf
  refine isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mpr
    ⟨c⁻¹ • (fun s ↦ g (c * s)), (hg.comp_mul_const hc.le).smul (inv_nonneg.mpr hc.le),
      fun s hs ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hgf (mul_pos hc (mem_Ioi.mp hs))]
  field_simp

end TauCeti.IsStieltjesFunction

/-! ### Section 4: Composition closure of complete Bernstein and Stieltjes functions -/

namespace CompletelyMonotone

/-- Strict-imaginary dichotomy for a complete Bernstein function: either it is constant on
$[0, \infty)$, or its slit-plane holomorphic extension maps the slit plane into itself and the
upper half-plane strictly into the upper half-plane. -/
private lemma cbf_const_or_strict_pick {f : ℝ → ℝ}
    (hf : TauCeti.IsCompleteBernsteinFunction f) :
    (∃ c : ℝ, 0 ≤ c ∧ EqOn f (fun _ ↦ c) (Ici 0)) ∨
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitPlane ∧
        (∀ t : ℝ, 0 < t → F t = f t) ∧ (∀ t : ℝ, 0 < t → 0 < f t) ∧
        (∀ z ∈ slitPlane, F z ∈ slitPlane) ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (F z).im := by
  obtain ⟨a, b, μ, hrep⟩ := TauCeti.isCompleteBernsteinFunction_iff.mp hf
  have hμ := hrep.integrable_weight
  by_cases hdata : b = 0 ∧ μ = 0
  · obtain ⟨rfl, rfl⟩ := hdata
    refine Or.inl ⟨a, a.coe_nonneg, fun t ht ↦ ?_⟩
    rw [hrep.eq_stieltjesBernsteinTransform ht, TauCeti.stieltjesBernsteinTransform_apply]
    simp
  · have hfpos : ∀ t : ℝ, 0 < t → 0 < f t := by
      intro t ht
      rw [hrep.eq_stieltjesBernsteinTransform ht.le, TauCeti.stieltjesBernsteinTransform_apply]
      have hpos_int : ∀ x : ℝ≥0, 0 < t / (t + (x : ℝ)) := fun x ↦ div_pos ht (by positivity)
      have hint_div : Integrable (fun x : ℝ≥0 ↦ t / (t + (x : ℝ))) μ :=
        ((TauCeti.integrable_inv_add hμ ht).const_mul t).congr
          (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
      by_cases hb0 : b = 0
      · have hμne : μ ≠ 0 := fun h0 ↦ hdata ⟨hb0, h0⟩
        have hI : 0 < ∫ x : ℝ≥0, t / (t + (x : ℝ)) ∂μ := lt_of_not_ge fun hle ↦ hμne
          (TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
            (.of_forall hpos_int) hint_div
            (le_antisymm hle (integral_nonneg fun x ↦ (hpos_int x).le)))
        linarith [a.coe_nonneg, mul_nonneg b.coe_nonneg ht.le]
      · have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
        linarith [a.coe_nonneg, mul_pos hbpos ht,
          integral_nonneg (μ := μ) fun x ↦ (hpos_int x).le]
    have him_pos : ∀ z : ℂ, z.im ≠ 0 →
        0 < (b : ℝ) + ∫ x : ℝ≥0, (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) ∂μ := by
      intro z hz
      have hzs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz)
      have hint_x : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) / normSq (z + ((x : ℝ) : ℂ))) μ := by
        have h1 := ((TauCeti.integrable_inv_add_of_mem_slitPlane hμ hzs).const_mul z).im
        have h2 : Integrable
            (fun x : ℝ≥0 ↦ (z * (z + ((x : ℝ) : ℂ))⁻¹).im * z.im⁻¹) μ :=
          h1.mul_const z.im⁻¹
        refine h2.congr (.of_forall fun x ↦ ?_)
        have hne : z + ((x : ℝ) : ℂ) ≠ 0 := by
          intro h0; exact hz (by simpa using congrArg Complex.im h0)
        have hsplit : z * (z + ((x : ℝ) : ℂ))⁻¹ =
            1 - ((x : ℝ) : ℂ) * (z + ((x : ℝ) : ℂ))⁻¹ := by
          field_simp; ring
        simp only [hsplit, sub_im, one_im, im_ofReal_mul, inv_im, add_im, ofReal_im, add_zero]
        field_simp
        ring
      have hμne0 : ∀ᵐ x : ℝ≥0 ∂μ, x ≠ 0 := by
        simpa [ae_iff] using hrep.measure_singleton_zero
      have hae_pos : ∀ᵐ x : ℝ≥0 ∂μ, 0 < (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) := by
        filter_upwards [hμne0] with x hx
        have hx_pos : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
        have hns_pos : 0 < normSq (z + ((x : ℝ) : ℂ)) :=
          normSq_pos.mpr fun h0 ↦ hz (by simpa using congrArg Complex.im h0)
        exact div_pos hx_pos hns_pos
      have hInt_nn : 0 ≤ ∫ x : ℝ≥0, (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) ∂μ :=
        integral_nonneg fun x ↦ div_nonneg x.coe_nonneg (normSq_nonneg _)
      by_cases hb0 : b = 0
      · have hμne : μ ≠ 0 := fun h0 ↦ hdata ⟨hb0, h0⟩
        have hI : 0 < ∫ x : ℝ≥0, (x : ℝ) / normSq (z + ((x : ℝ) : ℂ)) ∂μ :=
          lt_of_not_ge fun hle ↦ hμne
            (TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos hae_pos hint_x
              (le_antisymm hle hInt_nn))
        simpa [hb0] using hI
      · have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
        linarith
    refine Or.inr ⟨fun z ↦ z * TauCeti.stieltjesExtension μ a b z,
      analyticOnNhd_id.mul TauCeti.analyticOnNhd_stieltjesExtension,
      fun t ht ↦ hrep.ofReal_mul_stieltjesExtension ht, hfpos, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases eq_or_ne z.im 0 with him0 | himne
      · have hre : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr him0)
        have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
        dsimp only
        rw [hzeq, hrep.ofReal_mul_stieltjesExtension hre, ofReal_mem_slitPlane]
        exact hfpos z.re hre
      · refine mem_slitPlane_iff.mpr (Or.inr ?_)
        dsimp only
        rw [TauCeti.im_mul_stieltjesExtension hμ]
        exact mul_ne_zero himne (him_pos z himne).ne'
    · have hz_pos : 0 < z.im := hz
      dsimp only
      rw [TauCeti.im_mul_stieltjesExtension hμ]
      exact mul_pos hz_pos (him_pos z hz_pos.ne')

end CompletelyMonotone

namespace TauCeti.IsCompleteBernsteinFunction

/-- **Composition of complete Bernstein functions** (Schilling–Song–Vondraček 2012,
Corollary 7.9): if `g` and `f` are complete Bernstein functions, then `g ∘ f` is a complete
Bernstein function. -/
theorem comp {g f : ℝ → ℝ} (hg : IsCompleteBernsteinFunction g)
    (hf : IsCompleteBernsteinFunction f) :
    IsCompleteBernsteinFunction (g ∘ f) := by
  rcases CompletelyMonotone.cbf_const_or_strict_pick hf with
    ⟨c, hc, hfc⟩ | ⟨F, hF, hFf, hfpos, hFslit, hFuhp⟩
  · refine (isCompleteBernsteinFunction_const (hg.isBernsteinFunction.nonneg hc)).congr
      fun t ht ↦ ?_
    simp [hfc ht]
  · rw [isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
    obtain ⟨G, hG, hGg, hGim⟩ := hg.exists_analyticOnNhd_slitPlane
    have hcont : ContinuousWithinAt (g ∘ f) (Ici 0) 0 :=
      (hg.isBernsteinFunction.continuousOn.continuousWithinAt
        (mem_Ici.mpr (hf.isBernsteinFunction.nonneg le_rfl))).comp
        (hf.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl))
        (fun t ht ↦ hf.isBernsteinFunction.nonneg (mem_Ici.mp ht))
    refine ⟨hcont, fun t ht ↦ hg.isBernsteinFunction.nonneg (hf.isBernsteinFunction.nonneg ht.le),
      G ∘ F, hG.comp hF hFslit,
      fun t ht ↦ by simp only [Function.comp_def, hFf t ht, hGg (f t) (hfpos t ht)],
      fun z hz ↦ ?_⟩
    have hFz_im : 0 < (F z).im := hFuhp z hz
    exact nonneg_of_mul_nonneg_right
      (hGim (F z) (mem_slitPlane_iff.mpr (Or.inr hFz_im.ne'))) hFz_im

/-- **Composition of a complete Bernstein function with a Stieltjes function**
(Schilling–Song–Vondraček 2012, Corollary 7.9): if `f` is complete Bernstein and `g` is Stieltjes,
then `f ∘ g` is Stieltjes. -/
theorem comp_isStieltjesFunction {f g : ℝ → ℝ} (hf : IsCompleteBernsteinFunction f)
    (hg : IsStieltjesFunction g) :
    IsStieltjesFunction (f ∘ g) := by
  obtain ⟨a, b, μ, hrep⟩ := isStieltjesFunction_iff.mp hg
  by_cases hzero : a = 0 ∧ b = 0 ∧ μ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hzero
    refine (isStieltjesFunction_const (hf.isBernsteinFunction.nonneg le_rfl)).congr fun t ht ↦ ?_
    simp [hrep.eq_div_add_add_integral_inv_add ht]
  · have hgpos : ∀ t : ℝ, 0 < t → 0 < g t := fun t ht ↦ by
      have hne : stieltjesExtension μ a b t ≠ 0 :=
        fun h0 ↦ hzero ((stieltjesExtension_eq_zero_iff hrep.integrable_weight
          (ofReal_mem_slitPlane.mpr ht)).mp h0)
      rw [hrep.stieltjesExtension_ofReal ht, ofReal_ne_zero] at hne
      exact (hg.nonneg ht).lt_of_ne' hne
    obtain ⟨k, hk, hkg⟩ := isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mp hg
    obtain ⟨f', hf', hff'⟩ :=
      isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_comp_inv.mp
        hf.isStieltjesFunction_inv
    refine isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mpr
      ⟨f' ∘ k, hf'.comp hk, fun t ht ↦ ?_⟩
    have hkt_pos : 0 < k t := by
      rw [hkg ht]
      exact inv_pos.mpr (hgpos t ht)
    have h1 := hff' hkt_pos
    have h2 := hkg ht
    dsimp only [Function.comp_def] at h1 h2 ⊢
    rw [h1, h2, inv_inv]

end TauCeti.IsCompleteBernsteinFunction

namespace TauCeti.IsStieltjesFunction

/-- **Composition of a Stieltjes function with a strictly positive complete Bernstein function**
(Schilling–Song–Vondraček 2012, Corollary 7.9): if `g` is Stieltjes and `f` is complete Bernstein
with `f s > 0` on $(0, \infty)$, then `g ∘ f` is Stieltjes. -/
theorem comp_isCompleteBernsteinFunction {g f : ℝ → ℝ} (hg : IsStieltjesFunction g)
    (hf : IsCompleteBernsteinFunction f) (hpos : ∀ s : ℝ, 0 < s → 0 < f s) :
    IsStieltjesFunction (g ∘ f) := by
  obtain ⟨k, hk, hkg⟩ := isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mp hg
  exact isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_inv.mpr
    ⟨k ∘ f, hk.comp hf, fun s hs ↦ hkg (hpos s hs)⟩

end TauCeti.IsStieltjesFunction

/-! ### Section 5: Inversion and shift characterizations -/

namespace TauCeti.IsCompleteBernsteinFunction

/-- **Inversion duality for complete Bernstein functions** (Schilling–Song–Vondraček 2012,
Proposition 7.1): if `f` is complete Bernstein, then $s \mapsto f(s^{-1})^{-1}$ on $(0, \infty)$
extends to a complete Bernstein function on $[0, \infty)$. Adopting `TauCeti`'s totalized convention
$0^{-1} := 0$, no nonvanishing hypothesis is required (for $f \equiv 0$, $g \equiv 0$ works). -/
theorem exists_isCompleteBernsteinFunction_eqOn_inv_comp_inv {f : ℝ → ℝ}
    (hf : IsCompleteBernsteinFunction f) :
    ∃ g : ℝ → ℝ, IsCompleteBernsteinFunction g ∧ EqOn g (fun s ↦ (f s⁻¹)⁻¹) (Ioi 0) :=
  isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_comp_inv.mp
    hf.isStieltjesFunction_inv

/-- **Shifted reciprocal of a complete Bernstein function**: if `f` is complete Bernstein and
$u > 0$, then $s \mapsto (u + f(s))^{-1}$ is a Stieltjes function. -/
theorem isStieltjesFunction_add_inv {f : ℝ → ℝ} (hf : IsCompleteBernsteinFunction f)
    {u : ℝ} (hu : 0 < u) :
    IsStieltjesFunction (fun s ↦ (u + f s)⁻¹) :=
  ((isCompleteBernsteinFunction_const hu.le).add hf).isStieltjesFunction_inv

end TauCeti.IsCompleteBernsteinFunction

namespace CompletelyMonotone

/-- **Inversion characterization of complete Bernstein functions** (Schilling–Song–Vondraček 2012,
Proposition 7.1): `f` is complete Bernstein if and only if it is right-continuous at `0` and
$s \mapsto f(s^{-1})^{-1}$ extends on $(0, \infty)$ to a complete Bernstein function. Adopting
`TauCeti`'s totalized convention $0^{-1} := 0$, both sides also hold for $f \equiv 0$. -/
theorem isCompleteBernsteinFunction_iff_inv_comp_inv (f : ℝ → ℝ) :
    TauCeti.IsCompleteBernsteinFunction f ↔
      ContinuousWithinAt f (Ici 0) 0 ∧
        ∃ g : ℝ → ℝ, TauCeti.IsCompleteBernsteinFunction g ∧
          EqOn g (fun s ↦ (f s⁻¹)⁻¹) (Ioi 0) := by
  rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_isStieltjesFunction_inv,
    TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_comp_inv]

/-- **Shift-reciprocal characterization of complete Bernstein functions**
(Schilling–Song–Vondraček 2012, Theorem 7.5): `f` is complete Bernstein if and only if it is
right-continuous at `0` and $s \mapsto (u + f(s))^{-1}$ is Stieltjes for every $u > 0$. -/
theorem isCompleteBernsteinFunction_iff_forall_add_inv_isStieltjesFunction (f : ℝ → ℝ) :
    TauCeti.IsCompleteBernsteinFunction f ↔
      ContinuousWithinAt f (Ici 0) 0 ∧
        ∀ u : ℝ, 0 < u → TauCeti.IsStieltjesFunction (fun s ↦ (u + f s)⁻¹) := by
  refine ⟨fun hf ↦ ⟨hf.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl),
    fun _ hu ↦ hf.isStieltjesFunction_add_inv hu⟩, fun ⟨hcont, hshift⟩ ↦ ?_⟩
  have hf_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ f s := by
    intro s hs
    by_contra! hneg
    have hpos : 0 < -(f s) / 2 := by linarith
    have hnn : 0 ≤ (-(f s) / 2 + f s)⁻¹ := (hshift (-(f s) / 2) hpos).nonneg hs
    have hnn' : 0 ≤ -(f s) / 2 + f s := inv_nonneg.mp hnn
    linarith
  have hf0 : 0 ≤ f 0 :=
    ge_of_tendsto (continuousWithinAt_Ioi_iff_Ici.mpr hcont).tendsto
      (eventually_mem_nhdsWithin.mono fun s hs ↦ hf_nonneg s hs)
  have h1 : TauCeti.IsCompleteBernsteinFunction (fun s ↦ 1 + f s) :=
    (TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_isStieltjesFunction_inv _).mpr
      ⟨continuousWithinAt_const.add hcont, hshift 1 one_pos⟩
  exact (h1.sub_const zero_le_one (by linarith)).congr fun s _ ↦ by ring

end CompletelyMonotone

/-! ### Section 6: Bounded Stieltjes and complete Bernstein duality -/

namespace TauCeti.IsStieltjesFunction

/-- **Bounded Stieltjes functions yield complete Bernstein complements**
(Schilling–Song–Vondraček 2012, Proposition 7.7): if `g` is a Stieltjes function bounded above on
$(0, \infty)$, then $L := \lim_{s \to 0^+} g(s)$ exists and $s \mapsto L - g(s)$ extends on
$(0, \infty)$ to a complete Bernstein function. -/
theorem exists_isCompleteBernsteinFunction_eqOn_sub_of_bddAbove {g : ℝ → ℝ}
    (hg : IsStieltjesFunction g) (hbdd : BddAbove (g '' Ioi 0)) :
    ∃ L : ℝ, Tendsto g (𝓝[>] 0) (𝓝 L) ∧
      ∃ h : ℝ → ℝ, IsCompleteBernsteinFunction h ∧ EqOn h (fun s ↦ L - g s) (Ioi 0) := by
  obtain ⟨a, b, μ, hrep⟩ := isStieltjesFunction_iff.mp hg
  obtain ⟨M, hM⟩ := hbdd
  have hg_le : ∀ t : ℝ, 0 < t → g t ≤ M := fun t ht ↦ hM ⟨t, ht, rfl⟩
  have ha0 : a = 0 := by
    by_contra ha
    have hapos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    let t : ℝ := (a : ℝ) / (max M 0 + 1)
    have ht : 0 < t := div_pos hapos (by linarith [le_max_right M 0])
    have hle := hg_le t ht
    rw [hrep.eq_div_add_add_integral_inv_add ht] at hle
    have hint_nn : 0 ≤ ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := integral_nonneg fun x ↦ by positivity
    have hdiv : (a : ℝ) / t = max M 0 + 1 := by
      dsimp only [t]
      field_simp
    linarith [b.coe_nonneg, le_max_left M 0]
  have hM_nn : 0 ≤ M := (hg.nonneg one_pos).trans (hg_le 1 one_pos)
  have hlint : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)⁻¹ ∂μ ≤ ENNReal.ofReal M := by
    refine lintegral_inv_le_of_eventually_integral_inv_add_le hrep.integrable_weight
      (g := fun _ ↦ M) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hle := hg_le t ht
    rw [hrep.eq_div_add_add_integral_inv_add ht, ha0, NNReal.coe_zero, zero_div, zero_add] at hle
    linarith [b.coe_nonneg]
  have hμne0 : ∀ᵐ x : ℝ≥0 ∂μ, x ≠ 0 := by
    simpa [ae_iff] using hrep.measure_singleton_zero
  have hint_inv : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)⁻¹) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ x : ℝ≥0, ‖(x : ℝ)⁻¹‖ₑ ∂μ = ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)⁻¹ ∂μ := by
      refine lintegral_congr_ae (hμne0.mono fun x hx ↦ ?_)
      dsimp only
      have hxpos : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
      rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hxpos.le),
        ENNReal.ofReal_inv_of_pos hxpos, ENNReal.ofReal_coe_nnreal]
    rw [heq]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  set L : ℝ := (b : ℝ) + ∫ x : ℝ≥0, (x : ℝ)⁻¹ ∂μ
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    have hint_lim : Tendsto (fun t : ℝ ↦ ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ≥0, (x : ℝ)⁻¹ ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ≥0 ↦ (x : ℝ)⁻¹)
        (Eventually.of_forall fun t ↦ by fun_prop) ?_ hint_inv ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards [hμne0] with x hx
        have htpos : 0 < t := mem_Ioi.mp ht
        have hxpos : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
        have htx : 0 < t + (x : ℝ) := add_pos htpos hxpos
        rw [Real.norm_of_nonneg (inv_nonneg.mpr htx.le)]
        exact inv_anti₀ hxpos (by linarith)
      · filter_upwards [hμne0] with x hx
        have hxne : (x : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hx
        have h1 : Tendsto (fun t : ℝ ↦ t + (x : ℝ)) (𝓝[>] 0) (𝓝 (x : ℝ)) := by
          simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
            (tendsto_id (x := 𝓝 (0 : ℝ)))).add_const (x : ℝ)
        exact h1.inv₀ hxne
    have hcongr : g =ᶠ[𝓝[>] 0] fun t ↦ (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hrep.eq_div_add_add_integral_inv_add ht, ha0, NNReal.coe_zero, zero_div, zero_add]
    exact (hint_lim.const_add (b : ℝ)).congr' hcongr.symm
  set ν : Measure ℝ≥0 := μ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (x : ℝ)⁻¹
  have hν0 : ν {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
    simp [hrep.measure_singleton_zero]
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hle : ∫⁻ x : ℝ≥0, ENNReal.ofReal (x : ℝ)⁻¹ ∂μ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)⁻¹ ∂μ := by
      refine lintegral_mono_ae (hμne0.mono fun x hx ↦ ?_)
      have hxpos : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
      rw [ENNReal.ofReal_inv_of_pos hxpos, ENNReal.ofReal_coe_nnreal]
    exact (hle.trans hlint).trans_lt ENNReal.ofReal_lt_top
  refine ⟨L, hlim, stieltjesBernsteinTransform ν 0 0,
    isCompleteBernsteinFunction_stieltjesBernsteinTransform hν0, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := mem_Ioi.mp hs
  dsimp only
  rw [stieltjesBernsteinTransform_apply, NNReal.coe_zero, zero_mul, add_zero, zero_add,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    hrep.eq_div_add_add_integral_inv_add hs_pos, ha0, NNReal.coe_zero, zero_div, zero_add]
  have hsub : L - ((b : ℝ) + ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ) =
      ∫ x : ℝ≥0, ((x : ℝ)⁻¹ - (s + (x : ℝ))⁻¹) ∂μ := by
    rw [integral_sub hint_inv (integrable_inv_add hrep.integrable_weight hs_pos)]
    dsimp only [L]
    ring
  rw [hsub]
  refine integral_congr_ae (hμne0.mono fun x hx ↦ ?_)
  dsimp only
  have hxpos : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hxpos.le), smul_eq_mul]
  have hsx : 0 < s + (x : ℝ) := by linarith
  field_simp
  ring

end TauCeti.IsStieltjesFunction

namespace TauCeti.IsCompleteBernsteinFunction

/-- **Bounded complete Bernstein functions decompose as $c - g$ with $g$ Stieltjes**
(Schilling–Song–Vondraček 2012, Proposition 7.7): if `f` is a complete Bernstein function bounded
above on $(0, \infty)$, then there exist $c \ge 0$ and a bounded Stieltjes function `g` with
$g(s) \to 0$ as $s \to \infty$, $g(s) \to c - f(0)$ as $s \to 0^+$, and $f(s) = c - g(s)$ on
$(0, \infty)$. -/
theorem exists_isStieltjesFunction_eqOn_sub_of_bddAbove {f : ℝ → ℝ}
    (hf : IsCompleteBernsteinFunction f) (hbdd : BddAbove (f '' Ioi 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ g : ℝ → ℝ, IsStieltjesFunction g ∧
      BddAbove (g '' Ioi 0) ∧ Tendsto g atTop (𝓝 0) ∧
      Tendsto g (𝓝[>] 0) (𝓝 (c - f 0)) ∧ EqOn f (fun s ↦ c - g s) (Ioi 0) := by
  obtain ⟨a, b, μ, hrep⟩ := isCompleteBernsteinFunction_iff.mp hf
  obtain ⟨M, hM⟩ := hbdd
  have hf_le : ∀ t : ℝ, 0 < t → f t ≤ M := fun t ht ↦ hM ⟨t, ht, rfl⟩
  have hb0 : b = 0 := by
    by_contra hb
    have hbpos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
    let t : ℝ := (max M 0 + 1) / (b : ℝ)
    have ht : 0 < t := div_pos (by linarith [le_max_right M 0]) hbpos
    have hle := hf_le t ht
    rw [hrep.eq_stieltjesBernsteinTransform ht.le, stieltjesBernsteinTransform_apply] at hle
    have hint_nn : 0 ≤ ∫ x : ℝ≥0, t / (t + (x : ℝ)) ∂μ :=
      integral_nonneg fun x ↦ div_nonneg ht.le (by positivity)
    have hmul : (b : ℝ) * t = max M 0 + 1 := mul_div_cancel₀ _ hbpos.ne'
    linarith [a.coe_nonneg, le_max_left M 0]
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    have hlim_pt : ∀ x : ℝ≥0,
        Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t / (t + (x : ℝ)))) atTop (𝓝 1) := by
      intro x
      have hreal : Tendsto (fun t : ℝ ↦ t / (t + (x : ℝ))) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun t : ℝ ↦ (x : ℝ) / t) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (x : ℝ)
        have h1 : Tendsto (fun t : ℝ ↦ (1 + (x : ℝ) / t)⁻¹) atTop (𝓝 1) := by
          simpa using (hdiv.const_add (1 : ℝ)).inv₀ (by norm_num)
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htx : (0 : ℝ) < t + (x : ℝ) := by positivity
        field_simp
      simpa using ENNReal.tendsto_ofReal hreal
    have hbound : ∀ᶠ t : ℝ in atTop,
        (∫⁻ x : ℝ≥0, ENNReal.ofReal (t / (t + (x : ℝ))) ∂μ) ≤ ENNReal.ofReal M := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hint_div : Integrable (fun x : ℝ≥0 ↦ t / (t + (x : ℝ))) μ :=
        ((integrable_inv_add hrep.integrable_weight ht).const_mul t).congr
          (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_div
        (.of_forall fun x ↦ div_nonneg ht.le (by positivity))]
      have hle := hf_le t ht
      rw [hrep.eq_stieltjesBernsteinTransform ht.le, stieltjesBernsteinTransform_apply, hb0,
        NNReal.coe_zero, zero_mul, add_zero] at hle
      exact ENNReal.ofReal_le_ofReal (by linarith [a.coe_nonneg])
    have hfatou : μ univ ≤ ENNReal.ofReal M :=
      calc μ univ = ∫⁻ _x : ℝ≥0, (1 : ℝ≥0∞) ∂μ := by simp
        _ = ∫⁻ x : ℝ≥0, liminf (fun t : ℝ ↦ ENNReal.ofReal (t / (t + (x : ℝ)))) atTop ∂μ :=
            lintegral_congr fun x ↦ (hlim_pt x).liminf_eq.symm
        _ ≤ liminf (fun t : ℝ ↦ ∫⁻ x : ℝ≥0, ENNReal.ofReal (t / (t + (x : ℝ))) ∂μ) atTop :=
            lintegral_liminf_le fun _ ↦ by fun_prop
        _ ≤ liminf (fun _ : ℝ ↦ ENNReal.ofReal M) atTop := liminf_le_liminf hbound
        _ = ENNReal.ofReal M := liminf_const _
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  set c : ℝ := (a : ℝ) + μ.real univ
  set ν : Measure ℝ≥0 := μ.withDensity fun x : ℝ≥0 ↦ (x : ℝ≥0∞)
  have hν0 : ν {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
    simp
  have hνw : Integrable stieltjesWeight ν := by
    refine ⟨measurable_stieltjesWeight.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have hle : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) * ‖stieltjesWeight x‖ₑ ∂μ ≤ ∫⁻ _x : ℝ≥0, (1 : ℝ≥0∞) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      rw [stieltjesWeight_apply, Real.eNorm_eq_ofReal (by positivity),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul x.coe_nonneg, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    exact hle.trans_lt (by simp [measure_lt_top])
  set g : ℝ → ℝ := fun s ↦ ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂ν
  have hg_sf : IsStieltjesFunction g :=
    isStieltjesFunction_iff.mpr ⟨0, 0, ν, representsStieltjes_iff.mpr
      ⟨hν0, hνw, fun s _ ↦ by simp [g]⟩⟩
  have heq : EqOn f (fun s ↦ c - g s) (Ioi 0) := by
    intro s hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hg_eq : g s = ∫ x : ℝ≥0, (x : ℝ) * (s + (x : ℝ))⁻¹ ∂μ := by
      dsimp only [g, ν]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.coe_lt_top)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [smul_eq_mul]
    have hint1 : Integrable (fun x : ℝ≥0 ↦ s / (s + (x : ℝ))) μ :=
      ((integrable_inv_add hrep.integrable_weight hs_pos).const_mul s).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hint2 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) * (s + (x : ℝ))⁻¹) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have hsum : (∫ x : ℝ≥0, s / (s + (x : ℝ)) ∂μ) + g s = μ.real univ := by
      rw [hg_eq, ← integral_add hint1 hint2]
      have h1 : (∫ x : ℝ≥0, (s / (s + (x : ℝ)) + (x : ℝ) * (s + (x : ℝ))⁻¹) ∂μ) =
          ∫ _x : ℝ≥0, (1 : ℝ) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by
          have hsx : (0 : ℝ) < s + (x : ℝ) := by positivity
          field_simp)
      rw [h1, integral_const, smul_eq_mul, mul_one]
    rw [hrep.eq_stieltjesBernsteinTransform hs_pos.le, stieltjesBernsteinTransform_apply, hb0]
    simp only [NNReal.coe_zero, zero_mul, add_zero]
    dsimp only [c]
    linarith
  have hg_bdd : BddAbove (g '' Ioi 0) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hfs := heq hs
    linarith [hf.isBernsteinFunction.nonneg (mem_Ioi.mp hs).le]
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 (c - f 0)) := by
    have hft : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      ((hf.isBernsteinFunction.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)).mono
        Ioi_subset_Ici_self).tendsto
    refine (tendsto_const_nhds.sub hft).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    linarith [heq hs]
  exact ⟨c, add_nonneg a.coe_nonneg measureReal_nonneg, g, hg_sf, hg_bdd,
    tendsto_integral_inv_add_atTop_nhds_zero hνw, hg_zero, heq⟩

/-- If a complete Bernstein function `f` tends to a finite limit `c` at $+\infty$, then
$s \mapsto c - f(s)$ is a Stieltjes function. -/
theorem isStieltjesFunction_const_sub_of_tendsto_atTop {f : ℝ → ℝ} {c : ℝ}
    (hf : IsCompleteBernsteinFunction f) (hc : Tendsto f atTop (𝓝 c)) :
    IsStieltjesFunction (fun s ↦ c - f s) := by
  have hbdd : BddAbove (f '' Ioi 0) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    refine ge_of_tendsto hc ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    exact hf.isBernsteinFunction.monotoneOn (mem_Ioi.mp hs).le
      ((mem_Ioi.mp hs).le.trans hst) hst
  obtain ⟨c', -, g, hg, -, hgatTop, -, heq⟩ :=
    hf.exists_isStieltjesFunction_eqOn_sub_of_bddAbove hbdd
  have hfc' : Tendsto f atTop (𝓝 c') := by
    have h1 : Tendsto (fun s ↦ c' - g s) atTop (𝓝 c') := by
      simpa using tendsto_const_nhds.sub hgatTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using (heq hs).symm
  have hcc' : c' = c := tendsto_nhds_unique hfc' hc
  subst hcc'
  exact hg.congr fun s hs ↦ by linarith [heq hs]

end TauCeti.IsCompleteBernsteinFunction

/-! ### Section 7: Positivity of continuous Laplace densities -/

namespace CompletelyMonotone

/-- **Positivity of a continuous Laplace density from complete monotonicity**: if $f$ is
continuous on $(0, \infty)$, $t \mapsto e^{-s t} f(t)$ is integrable on $(0, \infty)$ for every
$s > 0$, and the unilateral Laplace transform $\mathcal{L}_{\mathbb{R}}\{f\}$ is completely
monotone on $(0, \infty)$, then $f(t) \ge 0$ for all $t > 0$. -/
theorem nonneg_of_realLaplaceTransform_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0))
    (hint : ∀ s : ℝ, 0 < s → IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hcm : TauCeti.IsCompletelyMonotoneOnIoi (LaplaceTransform.realLaplaceTransform f)) :
    ∀ t : ℝ, 0 < t → 0 ≤ f t := by
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t)) * f t) (Ioi 0) := by
    simpa [neg_mul] using hint 1 one_pos
  have hμ1 : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(1 * (p : ℝ)))) μ := hμ.integrable one_pos
  have hpoly : ∀ P : Polynomial ℝ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t) =
        ∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂μ := by
    intro P
    have hL : (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * ∫ t in Ioi (0 : ℝ), Real.exp (-((1 + (n : ℝ)) * t)) * f t := by
      simp_rw [laplace_shift_polynomial_integrand_eq]
      rw [integral_finsetSum _ fun n _ ↦
        (integrableOn_exp_neg_mul_of_le hint1 (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul
          _]
      exact Finset.sum_congr rfl fun n _ ↦ MeasureTheory.integral_const_mul _ _
    have hR : (∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂μ) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * ∫ p : ℝ≥0, Real.exp (-((1 + (n : ℝ)) * (p : ℝ))) ∂μ := by
      have hexpand : ∀ p : ℝ≥0,
          Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) =
            ∑ n ∈ Finset.range (P.natDegree + 1),
              P.coeff n * Real.exp (-((1 + (n : ℝ)) * (p : ℝ))) := fun p ↦ by
        simpa using laplace_shift_polynomial_integrand_eq P (fun _ ↦ 1) 1 (p : ℝ)
      simp_rw [hexpand]
      rw [integral_finsetSum (s := Finset.range (P.natDegree + 1))
        (f := fun n (p : ℝ≥0) ↦ P.coeff n * Real.exp (-((1 + (n : ℝ)) * (p : ℝ))))
        fun n _ ↦ (hμ.integrable (by positivity : (0 : ℝ) < 1 + (n : ℝ))).const_mul _]
      exact Finset.sum_congr rfl fun n _ ↦ MeasureTheory.integral_const_mul _ _
    rw [hL, hR]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    have hn : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hEq := hμ.eq_laplaceTransform hn
    rw [LaplaceTransform.realLaplaceTransform_def, TauCeti.laplaceTransform_apply] at hEq
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hEq
    congr 2; ring
  have hcont_eq : ∀ ψ : ℝ → ℝ, Continuous ψ →
      (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * ψ (Real.exp (-t)) * f t) =
        ∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂μ := by
    intro ψ hψ
    have hint_ψf := integrableOn_exp_neg_mul_comp_exp_of_continuous hψ hint1
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hψ.continuousOn
    have hint_ψμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))))
        μ := by
      refine (hμ1.norm.const_mul (max C 0)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
      have hmem : Real.exp (-(p : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)⟩
      calc ‖Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ)))‖
          = ‖ψ (Real.exp (-(p : ℝ)))‖ * ‖Real.exp (-(1 * (p : ℝ)))‖ := by
            rw [norm_mul, mul_comm]
        _ ≤ max C 0 * ‖Real.exp (-(1 * (p : ℝ)))‖ :=
            mul_le_mul_of_nonneg_right ((hC _ hmem).trans (le_max_left C 0)) (norm_nonneg _)
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    rw [zero_add]
    let M₁ := ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(1 * t)) * f t‖
    let M₂ := ∫ p : ℝ≥0, ‖Real.exp (-(1 * (p : ℝ)))‖ ∂μ
    let M := M₁ + M₂ + 1
    have hM₁ : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
    have hM₂ : 0 ≤ M₂ := integral_nonneg fun _ ↦ norm_nonneg _
    have hM : 0 < M := by dsimp only [M]; linarith
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn
      (ε / M) (div_pos hε hM)
    have hint_Pf := integrableOn_laplace_shift_polynomial hint1 P
    have hint_Pμ : Integrable
        (fun p : ℝ≥0 ↦ Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ)))) μ := by
      have hexpand : (fun p : ℝ≥0 ↦ Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ)))) =
          fun p : ℝ≥0 ↦ ∑ n ∈ Finset.range (P.natDegree + 1),
            P.coeff n * Real.exp (-((1 + (n : ℝ)) * (p : ℝ))) := funext fun p ↦ by
        simpa using laplace_shift_polynomial_integrand_eq P (fun _ ↦ 1) 1 (p : ℝ)
      rw [hexpand]
      exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
        (hμ.integrable (by positivity : (0 : ℝ) < 1 + (n : ℝ))).const_mul _
    have hbound1 : ‖(∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * ψ (Real.exp (-t)) * f t) -
        (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t)‖ ≤
        (ε / M) * M₁ := by
      rw [← integral_sub hint_ψf hint_Pf]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : (∫ t in Ioi (0 : ℝ),
            ‖Real.exp (-(1 * t)) * ψ (Real.exp (-t)) * f t -
              Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t‖) ≤
          ∫ t in Ioi (0 : ℝ), (ε / M) * ‖Real.exp (-(1 * t)) * f t‖ := by
        refine integral_mono_ae (hint_ψf.sub hint_Pf).norm (hint1.norm.const_mul (ε / M)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hmem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp ht])⟩
        have hdiff : Real.exp (-(1 * t)) * ψ (Real.exp (-t)) * f t -
            Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t =
            (ψ (Real.exp (-t)) - P.eval (Real.exp (-t))) * (Real.exp (-(1 * t)) * f t) := by ring
        rw [hdiff, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hP _ hmem).le (norm_nonneg _)
      exact hle.trans (by rw [MeasureTheory.integral_const_mul])
    have hbound2 : ‖(∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) ∂μ) -
        (∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂μ)‖ ≤
        (ε / M) * M₂ := by
      rw [← integral_sub hint_Pμ hint_ψμ]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : (∫ p : ℝ≥0,
            ‖Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) -
              Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ)))‖ ∂μ) ≤
          ∫ p : ℝ≥0, (ε / M) * ‖Real.exp (-(1 * (p : ℝ)))‖ ∂μ := by
        refine integral_mono_ae (hint_Pμ.sub hint_ψμ).norm (hμ1.norm.const_mul (ε / M))
          (.of_forall fun p ↦ ?_)
        dsimp only
        have hmem : Real.exp (-(p : ℝ)) ∈ Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)⟩
        have hdiff : Real.exp (-(1 * (p : ℝ))) * P.eval (Real.exp (-(p : ℝ))) -
            Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) =
            (P.eval (Real.exp (-(p : ℝ))) - ψ (Real.exp (-(p : ℝ)))) *
              Real.exp (-(1 * (p : ℝ))) := by ring
        rw [hdiff, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hP _ hmem).le (norm_nonneg _)
      exact hle.trans (by rw [MeasureTheory.integral_const_mul])
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * ψ (Real.exp (-t)) * f t)
      (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t)
      (∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂μ)
    have hbound2' : ‖(∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t)) * P.eval (Real.exp (-t)) * f t) -
        (∫ p : ℝ≥0, Real.exp (-(1 * (p : ℝ))) * ψ (Real.exp (-(p : ℝ))) ∂μ)‖ ≤
        (ε / M) * M₂ := by
      rw [hpoly P]
      exact hbound2
    have hsum_le : (ε / M) * M₁ + (ε / M) * M₂ ≤ ε := by
      have h1 : (ε / M) * M₁ + (ε / M) * M₂ = ε * ((M₁ + M₂) / M) := by ring
      rw [h1]
      have hfrac : (M₁ + M₂) / M ≤ 1 := (div_le_one hM).mpr (by dsimp only [M]; linarith)
      nlinarith
    exact htri.trans ((add_le_add hbound1 hbound2').trans hsum_le)
  intro t₀ ht₀
  by_contra! hneg
  have hnhds : {t : ℝ | f t < 0} ∩ Ioi 0 ∈ 𝓝 t₀ :=
    Filter.inter_mem
      ((hcont.continuousAt (Ioi_mem_nhds ht₀)).preimage_mem_nhds (Iio_mem_nhds hneg))
      (Ioi_mem_nhds ht₀)
  obtain ⟨a, b, ht₀_ab, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(1 * t)) * laplaceBump a b (Real.exp (-t)) * f t
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_exp_neg_mul_comp_exp_of_continuous (continuous_laplaceBump a b) hint1
  have hg_nonneg_int : 0 ≤ ∫ t in Ioi (0 : ℝ), g t := by
    rw [hcont_eq (laplaceBump a b) (continuous_laplaceBump a b)]
    exact integral_nonneg fun p ↦ mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)
  have hneg_g_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ -g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    by_cases ht : t ∈ Ioo a b
    · have hf_neg : f t < 0 := (hab_sub ht).1
      have hprod : g t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)) hf_neg.le
      simp only [Pi.zero_apply]; linarith
    · simp only [Pi.zero_apply, g,
        laplaceBump_exp_eq_zero_of_notMem_Ioo (ht₀_ab.1.trans ht₀_ab.2).le ht,
        mul_zero, zero_mul, neg_zero, le_refl]
  have hneg_g_zero : ∫ t in Ioi (0 : ℝ), (-g t) = 0 := by
    rw [integral_neg]
    have hnonpos : ∫ t in Ioi (0 : ℝ), g t ≤ 0 := by
      have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (-g t) := integral_nonneg_of_ae hneg_g_nn
      rw [integral_neg] at h0
      linarith
    linarith
  have hneg_ae := (setIntegral_eq_zero_iff_of_nonneg_ae hneg_g_nn hg_int.neg).mp hneg_g_zero
  have hg_cont : ContinuousOn (fun t ↦ -g t) (Ioi 0) :=
    (((Continuous.continuousOn (by fun_prop)).mul
      ((continuous_laplaceBump a b).comp (by fun_prop)).continuousOn).mul hcont).neg
  have hg_t₀ : -g t₀ = 0 :=
    Measure.eqOn_open_of_ae_eq hneg_ae isOpen_Ioi hg_cont continuousOn_const ht₀
  have hg_t₀_neg : g t₀ < 0 :=
    mul_neg_of_pos_of_neg
      (mul_pos (Real.exp_pos _) (laplaceBump_exp_pos_of_mem_Ioo ht₀_ab)) hneg
  linarith

end CompletelyMonotone

end

end
