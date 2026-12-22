module

public import PaperLib.Probability.ExtremeValue.GarchVolatility.Basic
public import PaperLib.Probability.Renewal.TwoSidedRenewal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Kesten–Goldie Perpetuity Tail Asymptotics for GARCH(1,1) Volatility

Proves the Kesten (1973) and Goldie (1991, Theorem 4.1) perpetuity tail asymptotics for the
stationary causal $\mathrm{GARCH}(1,1)$ squared-volatility perpetuity
`ProbabilityTheory.garchSqSeries` and volatility `ProbabilityTheory.garchVol`. Under Kesten–Goldie
conditions on i.i.d. innovations $(\xi_v)_{v \in \mathbb{Z}}$ with
$\mathbb{P} \circ \xi_0^{-1} \ll \lambda$, negative drift $\mathbb{E}[\log A_0] < 0$, and Kesten
exponent $\alpha \in (0, \kappa_0)$ with $\mathbb{E}[A_0^\alpha] = 1$, we construct the tilted
increment law $\nu = (\log A_0)_\#(A_0^\alpha \, \mathrm{d}\mathbb{P})$, prove fractional moment
finiteness $Z_0^{2s} \in L^1(\mathbb{P})$ for $s \in (0, \alpha)$, establish integrability and
positivity of Goldie's remainder $g$, derive the exponentially smoothed renewal equation, apply
`ProbabilityTheory.tendsto_twoSidedRenewal_tsum_integral`, and recover exact power-law tail
asymptotics and regular variation of index $-2\alpha$ via Goldie's monotonicity Tauberian argument.

## Main declarations

- Tilted law: `kestenTiltedLaw`, `kestenTiltedLaw_def`, `kestenTiltedLaw_zero`,
  `isProbabilityMeasure_kestenTiltedLaw`, `kestenTiltedLaw_garchFactor_absolutelyContinuous`,
  `integrable_id_kestenTiltedLaw`, `integral_id_kestenTiltedLaw`, `integral_id_kestenTiltedLaw_pos`.
- Fractional moments: `integrable_garchSqSeries_rpow`, `integrable_garchSqSeries_rpow_of_mem_Ioo`.
- Goldie remainder: `garchTailScaled`, `garchTailScaled_def`, `garchTailScaled_measure_zero`,
  `garchGoldieRemainder`, `garchGoldieRemainder_def`, `garchGoldieRemainder_measure_zero`,
  `garchGoldieRemainder_nonneg`, `lintegral_garchGoldieRemainder`,
  `integrable_garchGoldieRemainder`, `integral_garchGoldieRemainder_pos`.
- Renewal equation, tail asymptotics, and witness:
  `garchTailScaled_eq_add_integral_kestenTiltedLaw`, `tendsto_garchTailScaled_atTop`,
  `tendsto_rpow_mul_tail_garchSqSeries`, `tendsto_rpow_mul_tail_garchVol`,
  `isRegularlyVarying_garchVol_tail`, `exists_kestenExponent_tail_garchVol`,
  `exists_kestenGoldie_garchVol_witness`.

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. Exponentially Tilted Logarithmic-Increment Law -/

/-- Exponentially tilted logarithmic-increment law
$\nu = (\log A)_\# (A^\alpha \, \mathrm{d}\mathbb{P})$ for a positive random variable $A$. -/
def kestenTiltedLaw (A : Ω → ℝ) (P : Measure Ω) (α : ℝ) : Measure ℝ :=
  (P.withDensity (fun ω ↦ ENNReal.ofReal ((A ω) ^ α))).map (fun ω ↦ Real.log (A ω))

/-- Definitional unfolding of `ProbabilityTheory.kestenTiltedLaw`. -/
theorem kestenTiltedLaw_def (A : Ω → ℝ) (P : Measure Ω) (α : ℝ) :
    kestenTiltedLaw A P α =
      (P.withDensity (fun ω ↦ ENNReal.ofReal ((A ω) ^ α))).map (fun ω ↦ Real.log (A ω)) := rfl

/-- At tilt exponent `0`, `kestenTiltedLaw A P 0` is the pushforward law of `log A`. -/
@[simp]
theorem kestenTiltedLaw_zero (A : Ω → ℝ) (P : Measure Ω) :
    kestenTiltedLaw A P 0 = P.map (fun ω ↦ Real.log (A ω)) := by
  simp [kestenTiltedLaw_def]

/-- `kestenTiltedLaw A P α` is a probability measure whenever `E[A ^ α] = 1`. -/
theorem isProbabilityMeasure_kestenTiltedLaw {P : Measure Ω} {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω) {α : ℝ}
    (hA_int : Integrable (fun ω ↦ (A ω) ^ α) P) (hα_eq : kestenMomentFun A P α = 1) :
    IsProbabilityMeasure (kestenTiltedLaw A P α) := by
  have hwd : IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal ((A ω) ^ α))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hA_int
        (ae_of_all P fun ω ↦ Real.rpow_nonneg (hA_pos ω).le α),
      ← kestenMomentFun_apply, hα_eq, ENNReal.ofReal_one]⟩
  exact (Measure.isProbabilityMeasure_map_iff hA_meas.log.aemeasurable).mpr hwd

private lemma volume_inter_preimage_null_of_hasDerivAt {ψ ψ' : ℝ → ℝ} {s N : Set ℝ}
    (hψ_m : Measurable ψ) (hψ'_m : Measurable ψ') (hs : MeasurableSet s) (hN : MeasurableSet N)
    (hN0 : volume N = 0) (hderiv : ∀ u ∈ s, HasDerivAt ψ (ψ' u) u) (hinj : Set.InjOn ψ s)
    (hne : ∀ u ∈ s, ψ' u ≠ 0) : volume (ψ ⁻¹' N ∩ s) = 0 := by
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul (f := ψ) (f' := ψ') (s := ψ ⁻¹' N ∩ s)
    ((hN.preimage hψ_m).inter hs) (fun u hu ↦ (hderiv u hu.2).hasDerivWithinAt)
    (hinj.mono inter_subset_right) (fun _ ↦ 1)
  simp only [mul_one, setLIntegral_one] at hjac
  have hzero : (volume.restrict (ψ ⁻¹' N ∩ s)) (ψ ⁻¹' N ∩ s) = 0 := measure_mono_null
    (fun u hu ↦ (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hne u hu.2))).ne')
    (ae_iff.mp <| (lintegral_eq_zero_iff (continuous_abs.measurable.comp hψ'_m).ennreal_ofReal).mp
      (hjac.symm.trans (measure_mono_null (fun _ ⟨_, ⟨huN, _⟩, hy⟩ ↦ hy ▸ huN) hN0)))
  rwa [Measure.restrict_apply_self] at hzero

private lemma volume_map_log_garchQuad_ac {α₁ β₁ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) :
    volume.map (fun u : ℝ ↦ Real.log (α₁ * u ^ 2 + β₁)) ≪ volume := by
  let ψ : ℝ → ℝ := fun u ↦ Real.log (α₁ * u ^ 2 + β₁)
  have hψm : Measurable ψ := by unfold ψ; fun_prop
  have hpos (u : ℝ) : 0 < α₁ * u ^ 2 + β₁ := by positivity
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_
  rw [Measure.map_apply hψm hN]
  have hbr {s : Set ℝ} (hs : MeasurableSet s) (hsgn : ∀ u ∈ s, u ≠ 0)
      (hinj : ∀ u₁ ∈ s, ∀ u₂ ∈ s, u₁ ^ 2 = u₂ ^ 2 → u₁ = u₂) : volume (ψ ⁻¹' N ∩ s) = 0 :=
    volume_inter_preimage_null_of_hasDerivAt hψm
      (by fun_prop : Measurable fun u : ℝ ↦ (2 * α₁ * u) / (α₁ * u ^ 2 + β₁)) hs hN hN0
      (fun u _ ↦ (by
        convert (((by simpa using hasDerivAt_pow 2 u :
          HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u).const_mul α₁).add_const β₁) using 1
        ring : HasDerivAt (fun x : ℝ ↦ α₁ * x ^ 2 + β₁) (2 * α₁ * u) u).log (hpos u).ne')
      (fun u₁ hu₁ u₂ hu₂ heq ↦ hinj u₁ hu₁ u₂ hu₂ <|
        mul_left_cancel₀ hα₁.ne' (by linarith [Real.log_injOn_pos (hpos u₁) (hpos u₂) heq]))
      (fun u hu ↦ div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα₁.ne') (hsgn u hu))
        (hpos u).ne')
  exact measure_mono_null (fun u hu ↦ by
      rcases lt_trichotomy u 0 with h | rfl | h
      exacts [Or.inr (Or.inr ⟨hu, h⟩), Or.inl rfl, Or.inr (Or.inl ⟨hu, h⟩)])
    (measure_union_null Real.volume_singleton (measure_union_null
      (hbr measurableSet_Ioi (fun _ h ↦ (mem_Ioi.mp h).ne')
        (fun _ h₁ _ h₂ _ ↦ by nlinarith [mem_Ioi.mp h₁, mem_Ioi.mp h₂]))
      (hbr measurableSet_Iio (fun _ h ↦ (mem_Iio.mp h).ne)
        (fun _ h₁ _ h₂ _ ↦ by nlinarith [mem_Iio.mp h₁, mem_Iio.mp h₂]))))

/-- Absolute continuity `kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α ≪ volume` whenever
`0 < α₁`, `0 < β₁`, and `P.map (ξ 0) ≪ volume`. -/
theorem kestenTiltedLaw_garchFactor_absolutelyContinuous {P : Measure Ω} {α₁ β₁ α : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ} (hξ0 : Measurable (ξ 0))
    (hξ_ac : P.map (ξ 0) ≪ volume) :
    kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α ≪ volume := by
  let ψ : ℝ → ℝ := fun u ↦ Real.log (α₁ * u ^ 2 + β₁)
  have hψm : Measurable ψ := by unfold ψ; fun_prop
  rw [kestenTiltedLaw_def, show (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) = ψ ∘ ξ 0 from rfl]
  exact (((withDensity_absolutelyContinuous P _).map (hψm.comp hξ0)).trans
    ((Measure.map_map hψm hξ0).symm ▸ hξ_ac.map hψm)).trans (volume_map_log_garchQuad_ac hα₁ hβ₁)

/-- First-moment integrability of `kestenTiltedLaw A P α` whenever `A ^ α * log A ∈ L¹(P)`. -/
theorem integrable_id_kestenTiltedLaw {P : Measure Ω} {A : Ω → ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ ω, 0 < A ω) {α : ℝ}
    (hA_log_int : Integrable (fun ω ↦ (A ω) ^ α * Real.log (A ω)) P) :
    Integrable id (kestenTiltedLaw A P α) := by
  rw [kestenTiltedLaw_def, integrable_map_measure aemeasurable_id.aestronglyMeasurable
      hA_meas.log.aemeasurable,
    show (fun ω ↦ ENNReal.ofReal ((A ω) ^ α)) = fun ω ↦ (Real.toNNReal ((A ω) ^ α) : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul (hA_meas.pow_const α).real_toNNReal]
  exact hA_log_int.congr (ae_of_all P fun ω ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg (hA_pos ω).le α)])

/-- Exact mean `∫ x, x ∂(kestenTiltedLaw A P α) = ∫ ω, (A ω) ^ α * Real.log (A ω) ∂P`. -/
theorem integral_id_kestenTiltedLaw {P : Measure Ω} {A : Ω → ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ ω, 0 < A ω) (α : ℝ) :
    ∫ x, x ∂(kestenTiltedLaw A P α) = ∫ ω, (A ω) ^ α * Real.log (A ω) ∂P := by
  rw [kestenTiltedLaw_def, integral_map (f := fun x : ℝ ↦ x) hA_meas.log.aemeasurable
      aemeasurable_id.aestronglyMeasurable,
    show (fun ω ↦ ENNReal.ofReal ((A ω) ^ α)) = fun ω ↦ (Real.toNNReal ((A ω) ^ α) : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul (hA_meas.pow_const α).real_toNNReal]
  exact integral_congr_ae (ae_of_all P fun ω ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg (hA_pos ω).le α)])

/-- Strict positivity of the mean `∫ x, x ∂(kestenTiltedLaw A P α) > 0` at the Kesten exponent. -/
theorem integral_id_kestenTiltedLaw_pos {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P) (hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0)
    {κ₀ : ℝ} (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun A P α = 1) :
    0 < ∫ x, x ∂(kestenTiltedLaw A P α) :=
  (integral_id_kestenTiltedLaw hA_meas hA_pos α).symm ▸
    kestenLogMoment_pos hA_meas hA_pos hlog_int hlog_neg (hα.1.trans hα.2) hA_int hα hα_eq

/-! ### 2. Fractional Moment Finiteness of the GARCH(1,1) Perpetuity -/

private lemma lintegral_range_sum {μ : Measure Ω} {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (N : ℕ) :
    ∫⁻ ω, ∑ k ∈ Finset.range N, f k ω ∂μ = ∑ k ∈ Finset.range N, ∫⁻ ω, f k ω ∂μ := by
  induction N with
  | zero => simp
  | succ N ih => simp_rw [Finset.sum_range_succ]; rw [lintegral_add_right _ (hf N), ih]

private lemma one_add_sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    1 + ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [show 1 + ∑ k ∈ Finset.range N, r ^ (k + 1) = ∑ k ∈ Finset.range (N + 1), r ^ k by
      rw [Finset.sum_range_succ', pow_zero, add_comm],
    geom_sum_eq hr1.ne, show (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) by
      field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 _)) h1r.le

/-- Fractional moment finiteness `garchSqSeries α₀ α₁ β₁ ξ 0 ^ s ∈ L¹(P)` for every `s > 0`
satisfying the contraction `E[A₀ ^ s] < 1`. -/
theorem integrable_garchSqSeries_rpow {P : Measure Ω} {α₀ α₁ β₁ s : ℝ} (hα₀ : 0 ≤ α₀)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hs : 0 < s) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ s) P)
    (hA_lt : ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P < 1) :
    Integrable (fun ω ↦ (garchSqSeries α₀ α₁ β₁ ξ 0 ω) ^ s) P := by
  have := hξ_ind.isProbabilityMeasure; have hA_pos := garchFactor_pos hα₁ hβ₁ ξ
  have hmA : Measurable (fun x : ℝ ↦ α₁ * x ^ 2 + β₁) := by fun_prop
  let f (k : ℕ) (ω : Ω) : ℝ :=
    ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (0 - 1 - (j : ℤ)) ω
  have hf_nn (k : ℕ) (ω : Ω) : 0 ≤ f k ω := Finset.prod_nonneg fun _ _ ↦ (hA_pos _ ω).le
  have hfm (k : ℕ) : Measurable (f k) :=
    Finset.measurable_fun_prod _ fun _ _ ↦ measurable_garchFactor α₁ β₁ hξ_meas _
  set r : ℝ := ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P
  have hr_nn : 0 ≤ r := integral_nonneg fun ω ↦ Real.rpow_nonneg (hA_pos 0 ω).le s
  have hterm (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ s) ∂P = ENNReal.ofReal (r ^ (k + 1)) := by
    have hX_ind : iIndepFun (fun (j : ℕ) (ω : Ω) ↦
        ENNReal.ofReal ((garchFactor α₁ β₁ ξ (0 - 1 - (j : ℤ)) ω) ^ s)) P :=
      ((hξ_ind.comp (fun _ x ↦ α₁ * x ^ 2 + β₁) (fun _ ↦ hmA)).precomp
        (fun _ _ h ↦ by dsimp at h; omega)).comp (fun _ a ↦ ENNReal.ofReal (a ^ s))
        (fun _ ↦ by fun_prop)
    rw [lintegral_congr (g := fun ω ↦ ∏ j ∈ Finset.range (k + 1),
          ENNReal.ofReal ((garchFactor α₁ β₁ ξ (0 - 1 - (j : ℤ)) ω) ^ s)) fun ω ↦ by
        dsimp only [f]; rw [finset_prod_rpow_of_pos _ (fun _ _ ↦ hA_pos _ ω),
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hA_pos _ ω).le s],
      lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (k + 1)) _ hX_ind
        (fun _ ↦ ((measurable_garchFactor α₁ β₁ hξ_meas _).pow_const s).ennreal_ofReal),
      Finset.prod_congr rfl fun (j : ℕ) _ ↦ show ∫⁻ ω,
          ENNReal.ofReal ((garchFactor α₁ β₁ ξ (0 - 1 - (j : ℤ)) ω) ^ s) ∂P = ENNReal.ofReal r by
        have hid : IdentDistrib (fun ω ↦ (garchFactor α₁ β₁ ξ (0 - 1 - (j : ℤ)) ω) ^ s)
            (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ s) P P :=
          ((hξ_id (0 - 1 - (j : ℤ)) 0).comp hmA).comp (measurable_id.pow_const s)
        rw [← ofReal_integral_eq_lintegral_ofReal (hid.integrable_iff.mpr hA_int)
          (ae_of_all P fun ω ↦ Real.rpow_nonneg (hA_pos _ ω).le s), hid.integral_eq],
      Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow hr_nn]
  let S (N : ℕ) (ω : Ω) : ℝ := 1 + ∑ k ∈ Finset.range N, f k ω
  have hS_nn (N : ℕ) (ω : Ω) : 0 ≤ S N ω :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ hf_nn _ ω)
  have hS_m (N : ℕ) : Measurable (S N) :=
    measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦ hfm k)
  let g_seq (N : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((S N ω) ^ s)
  have hg_mono : Monotone g_seq := fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal <|
    Real.rpow_le_rpow (hS_nn m ω) (add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ hf_nn _ ω)) hs.le
  have hofReal_sum (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
      ENNReal.ofReal (1 + ∑ k ∈ Finset.range N, a k) =
        1 + ∑ k ∈ Finset.range N, ENNReal.ofReal (a k) := by
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ ↦ ha k), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha k]
  obtain ⟨C, hC_lt, hC_bd⟩ : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N : ℕ, ∫⁻ ω, g_seq N ω ∂P ≤ C := by
    rcases le_or_gt s 1 with hs1 | hs1
    · have hrpow_sum (ω : Ω) (N : ℕ) : (S N ω) ^ s ≤ 1 + ∑ k ∈ Finset.range N, (f k ω) ^ s := by
        induction N with
        | zero => simp [S]
        | succ N ih =>
          simp only [S, Finset.sum_range_succ, ← add_assoc] at ih ⊢
          exact (Real.rpow_add_le_add_rpow (hS_nn N ω) (hf_nn N ω) hs.le hs1).trans
            (add_le_add ih le_rfl)
      refine ⟨ENNReal.ofReal (1 / (1 - r)), ENNReal.ofReal_lt_top, fun N ↦
        (lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hrpow_sum ω N)).trans_eq
          (hofReal_sum _ (fun k ↦ Real.rpow_nonneg (hf_nn k ω) s) N)).trans ?_⟩
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_range_sum (fun k ↦ ((hfm k).pow_const s).ennreal_ofReal),
        show (1 : ℝ≥0∞) + ∑ k ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ s) ∂P =
          ENNReal.ofReal (1 + ∑ k ∈ Finset.range N, r ^ (k + 1)) by
            rw [hofReal_sum _ (fun k ↦ pow_nonneg hr_nn _) N]
            exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ hterm k)]
      exact ENNReal.ofReal_le_ofReal (one_add_sum_geom_le hr_nn hA_lt N)
    · set p : ℝ≥0∞ := ENNReal.ofReal s; set ρ : ℝ := r ^ (1 / s)
      have hp1 : 1 ≤ p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hs1.le
      have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hr_nn _
      have hρ_lt : ρ < 1 := Real.rpow_lt_one hr_nn hA_lt (one_div_pos.mpr hs)
      have heLp {h : Ω → ℝ} (hm : Measurable h) (hnn : ∀ ω, 0 ≤ h ω) :
          eLpNorm h p P = (∫⁻ ω, ENNReal.ofReal ((h ω) ^ s) ∂P) ^ (1 / s) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne'
            ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le]
        exact congr_arg (· ^ (1 / s)) <| lintegral_congr fun ω ↦ by
          rw [Real.eNorm_eq_ofReal (hnn ω), ENNReal.ofReal_rpow_of_nonneg (hnn ω) hs.le]
      have htri (N : ℕ) : eLpNorm (S N) p P ≤
          eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p P + ∑ k ∈ Finset.range N, eLpNorm (f k) p P := by
        induction N with
        | zero => simp [S]
        | succ N ih =>
          rw [show S (N + 1) = S N + f N from by ext ω; simp [S, Finset.sum_range_succ, add_assoc],
            Finset.sum_range_succ, ← add_assoc]
          exact (eLpNorm_add_le hp1).trans (add_le_add ih le_rfl)
      refine ⟨ENNReal.ofReal ((1 / (1 - ρ)) ^ s), ENNReal.ofReal_lt_top, fun N ↦ ?_⟩
      have hpow := ENNReal.rpow_le_rpow (show eLpNorm (S N) p P ≤ ENNReal.ofReal (1 / (1 - ρ)) from
        (htri N).trans <| by
          rw [heLp measurable_const (fun _ ↦ zero_le_one),
            show ∫⁻ _ : Ω, ENNReal.ofReal ((1 : ℝ) ^ s) ∂P = 1 by simp, ENNReal.one_rpow,
            show (1 : ℝ≥0∞) + ∑ k ∈ Finset.range N, eLpNorm (f k) p P =
                ENNReal.ofReal (1 + ∑ k ∈ Finset.range N, ρ ^ (k + 1)) by
              rw [hofReal_sum _ (fun k ↦ pow_nonneg hρ_nn _) N]
              refine congr_arg _ <| Finset.sum_congr rfl fun k _ ↦ ?_
              rw [heLp (hfm k) (hf_nn k), hterm k,
                ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr_nn _) (one_div_nonneg.mpr hs.le),
                ← Real.rpow_natCast r, ← Real.rpow_mul hr_nn, mul_comm, Real.rpow_mul hr_nn,
                Real.rpow_natCast]]
          exact ENNReal.ofReal_le_ofReal (one_add_sum_geom_le hρ_nn hρ_lt N)) hs.le
      rwa [heLp (hS_m N) (hS_nn N), ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one (sub_pos.mpr hρ_lt).le) hs.le]
        at hpow
  refine ⟨((measurable_garchSqSeries α₀ hα₁ hβ₁.le hξ_meas 0).pow_const s).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal
    (Real.rpow_nonneg (hα₀.trans (garchSqSeries_ge hα₀ hα₁ hβ₁.le ξ 0 ω)) s)]
  refine ((lintegral_mono fun ω ↦ ?_).trans_eq <| by
      rw [lintegral_const_mul (ENNReal.ofReal (α₀ ^ s))
          (Measurable.iSup fun N ↦ ((hS_m N).pow_const s).ennreal_ofReal),
        lintegral_iSup (fun N ↦ ((hS_m N).pow_const s).ennreal_ofReal) hg_mono]).trans_lt <|
    (mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (α₀ ^ s)) (iSup_le hC_bd) bot_le).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_lt)
  rw [garchSqSeries_apply, Real.mul_rpow hα₀ (add_nonneg zero_le_one
      (tsum_nonneg fun k ↦ hf_nn k ω)), ENNReal.ofReal_mul (Real.rpow_nonneg hα₀ s)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  by_cases hsum : Summable (fun k ↦ f k ω)
  · exact (tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp <|
      ((Real.continuous_rpow_const hs.le).tendsto _).comp
        (tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat))
      (tendsto_atTop_iSup fun _ _ hmn ↦ hg_mono hmn ω)).le
  · rw [tsum_eq_zero_of_not_summable hsum, add_zero]; exact le_iSup_of_le 0 (by simp [S])

/-- Fractional moment finiteness `garchSqSeries α₀ α₁ β₁ ξ 0 ^ s ∈ L¹(P)` for every
`s ∈ Set.Ioo 0 α` below the Kesten exponent `α`. -/
theorem integrable_garchSqSeries_rpow_of_mem_Ioo {P : Measure Ω} {α₀ α₁ β₁ κ₀ α s : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1)
    (hs : s ∈ Set.Ioo 0 α) :
    Integrable (fun ω ↦ (garchSqSeries α₀ α₁ β₁ ξ 0 ω) ^ s) P :=
  have := hξ_ind.isProbabilityMeasure
  integrable_garchSqSeries_rpow hα₀ hα₁ hβ₁ hs.1 hξ_meas hξ_ind hξ_id
    (integrable_rpow_of_mem_Icc (measurable_garchFactor α₁ β₁ hξ_meas 0)
      (fun ω ↦ (garchFactor_pos hα₁ hβ₁ ξ 0 ω).le) hA_int ⟨hs.1.le, (hs.2.trans hα.2).le⟩)
    (kestenMomentFun_lt_one_of_mem_Ioo (measurable_garchFactor α₁ β₁ hξ_meas 0)
      (garchFactor_pos hα₁ hβ₁ ξ 0) hlog_int hlog_neg (hα.1.trans hα.2) hA_int hα hα_eq hs)

/-! ### 3. Goldie's Implicit Renewal Remainder and Integrability -/

/-- Exponentially scaled log-tail function
`r(t) = exp(α * t) * P.real {ω | exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω}`. -/
def garchTailScaled (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  Real.exp (α * t) * P.real {ω | Real.exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω}

/-- Definitional unfolding of `ProbabilityTheory.garchTailScaled`. -/
theorem garchTailScaled_def (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    garchTailScaled α₀ α₁ β₁ α ξ P t =
      Real.exp (α * t) * P.real {ω | Real.exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω} := rfl

/-- `garchTailScaled` vanishes on the zero measure. -/
@[simp]
theorem garchTailScaled_measure_zero (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (t : ℝ) :
    garchTailScaled α₀ α₁ β₁ α ξ (0 : Measure Ω) t = 0 := by simp [garchTailScaled_def]

/-- Goldie's implicit renewal forcing function
`g(t) = exp(α * t) * (P(Z₀² > e^t) - P(A_{-1} Z_{-1}² > e^t))`. -/
def garchGoldieRemainder (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  Real.exp (α * t) *
    (P.real {ω | Real.exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω} -
      P.real {ω | Real.exp t < garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω})

/-- Definitional unfolding of `ProbabilityTheory.garchGoldieRemainder`. -/
theorem garchGoldieRemainder_def (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    garchGoldieRemainder α₀ α₁ β₁ α ξ P t =
      Real.exp (α * t) * (P.real {ω | Real.exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω} -
        P.real {ω | Real.exp t < garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω}) :=
  rfl

/-- `garchGoldieRemainder` vanishes on the zero measure. -/
@[simp]
theorem garchGoldieRemainder_measure_zero (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (t : ℝ) :
    garchGoldieRemainder α₀ α₁ β₁ α ξ (0 : Measure Ω) t = 0 := by simp [garchGoldieRemainder_def]

private lemma measurable_exp_tail {P : Measure Ω} [IsFiniteMeasure P] (f : Ω → ℝ) :
    Measurable (fun t : ℝ ↦ P.real {ω | Real.exp t < f ω}) :=
  Antitone.measurable fun _ _ ht ↦ measureReal_mono fun _ hω ↦ (Real.exp_le_exp.mpr ht).trans_lt hω

private lemma measurable_garchTailScaled {P : Measure Ω} [IsFiniteMeasure P]
    (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) : Measurable (garchTailScaled α₀ α₁ β₁ α ξ P) :=
  ((measurable_const.mul measurable_id).exp).mul (measurable_exp_tail _)

private lemma measurable_garchGoldieRemainder {P : Measure Ω} [IsFiniteMeasure P]
    (α₀ α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) : Measurable (garchGoldieRemainder α₀ α₁ β₁ α ξ P) :=
  ((measurable_const.mul measurable_id).exp).mul
    ((measurable_exp_tail _).sub (measurable_exp_tail _))

private lemma identDistrib_garchSqSeries_eval {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ} (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (h : ℤ) :
    IdentDistrib (garchSqSeries α₀ α₁ β₁ ξ h) (garchSqSeries α₀ α₁ β₁ ξ 0) P P := by
  have hc :=
    (identDistrib_garchSqSeries_shift α₀ hα₁ hβ₁ hξ_ind hξ_id h).comp (measurable_pi_apply 0)
  rwa [show (fun f : ℤ → ℝ ↦ f 0) ∘ (fun ω v ↦ garchSqSeries α₀ α₁ β₁ ξ (v + h) ω) =
    garchSqSeries α₀ α₁ β₁ ξ h from by ext ω; simp only [Function.comp_apply, zero_add]] at hc

private lemma ae_garchSqSeries_zero_eq_recurrence {P : Measure Ω} {α₀ α₁ β₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ} (hξ_m : ∀ u, Measurable (ξ u))
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0) :
    ∀ᵐ ω ∂P, garchSqSeries α₀ α₁ β₁ ξ 0 ω =
      α₀ + garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω := by
  filter_upwards [ae_garchVol_sq_recurrence hα₀ hα₁ hβ₁.le
    (ae_summable_garchSqTerms_of_integral_log_neg hα₁ hβ₁ hξ_m hξ_ind hξ_id hlog_int hlog_neg)]
    with ω hω
  have h0 := hω 0
  rwa [garchVol_sq hα₀ hα₁ hβ₁.le, garchVol_sq hα₀ hα₁ hβ₁.le, zero_sub, mul_comm] at h0

private lemma indepFun_garchFactor_garchSqSeries_neg_one {P : Measure Ω} {α₀ α₁ β₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_m : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P) :
    IndepFun (garchFactor α₁ β₁ ξ (-1)) (garchSqSeries α₀ α₁ β₁ ξ (-1)) P :=
  indepFun_of_measurable_blockSigma (S := {u : ℤ | -1 ≤ u}) (T := {u : ℤ | u < -1})
    (hξ_ind.precomp Subtype.val_injective) (fun u _ ↦ hξ_m u)
    (Set.disjoint_left.mpr fun _ (h1 : -1 ≤ _) (h2 : _ < -1) ↦ h2.not_ge h1)
    (by
      let _ : MeasurableSpace Ω := blockSigma ξ {u : ℤ | -1 ≤ u}
      exact (((measurable_blockSigma_of_mem (Z := ξ) (Set.mem_ofPred.mpr le_rfl)).pow_const
        2).const_mul α₁).add_const β₁)
    (by
      rw [show garchSqSeries α₀ α₁ β₁ ξ (-1) = fun ω ↦ (garchVol α₀ α₁ β₁ ξ (-1) ω) ^ 2 from
        funext fun ω ↦ (garchVol_sq hα₀ hα₁ hβ₁ ξ (-1) ω).symm]
      exact (measurable_garchVol_blockSigma α₀ hα₁ hβ₁ (-1)).pow_const 2)

/-- Nonnegativity `0 ≤ garchGoldieRemainder α₀ α₁ β₁ α ξ P t` for all `t : ℝ`. -/
theorem garchGoldieRemainder_nonneg {P : Measure Ω} {α₀ α₁ β₁ α : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u))
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0) (t : ℝ) :
    0 ≤ garchGoldieRemainder α₀ α₁ β₁ α ξ P t := by
  have := hξ_ind.isProbabilityMeasure; rw [garchGoldieRemainder_def]
  refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)))
  filter_upwards [ae_garchSqSeries_zero_eq_recurrence hα₀.le hα₁ hβ₁ hξ_meas hξ_ind hξ_id
    hlog_int hlog_neg] with ω hω hlt
  have hlt' : Real.exp t < garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω := hlt
  change Real.exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω; rw [hω]; linarith

/-- Exact Tonelli/layer-cake identity for the Lebesgue integral of `garchGoldieRemainder`:
`∫⁻ t, ENNReal.ofReal (g t) = ENNReal.ofReal α⁻¹ * ∫⁻ ω, ENNReal.ofReal ((α₀ + X ω)^α - (X ω)^α)`
where `X ω = A_{-1} ω * Z_{-1}² ω`. -/
theorem lintegral_garchGoldieRemainder {P : Measure Ω} {α₀ α₁ β₁ α : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0) :
    ∫⁻ t : ℝ, ENNReal.ofReal (garchGoldieRemainder α₀ α₁ β₁ α ξ P t) ∂volume =
      ENNReal.ofReal α⁻¹ * ∫⁻ ω, ENNReal.ofReal
        ((α₀ + garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω) ^ α -
          (garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω) ^ α) ∂P := by
  have := hξ_ind.isProbabilityMeasure
  let X (ω : Ω) : ℝ := garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω
  have hXm : Measurable X := (measurable_garchFactor α₁ β₁ hξ_meas (-1)).mul
    (measurable_garchSqSeries α₀ hα₁ hβ₁.le hξ_meas (-1))
  have hX_pos (ω : Ω) : 0 < X ω := mul_pos (garchFactor_pos hα₁ hβ₁ ξ (-1) ω)
    (lt_of_lt_of_le hα₀ (garchSqSeries_ge hα₀.le hα₁ hβ₁.le ξ (-1) ω))
  have hY_gt (ω : Ω) : X ω < α₀ + X ω := lt_add_of_pos_left (X ω) hα₀
  have hae :=
    ae_garchSqSeries_zero_eq_recurrence hα₀.le hα₁ hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  rw [lintegral_congr fun t ↦ show ENNReal.ofReal (garchGoldieRemainder α₀ α₁ β₁ α ξ P t) =
        ∫⁻ ω, (if X ω ≤ Real.exp t ∧ Real.exp t < α₀ + X ω
          then ENNReal.ofReal (Real.exp (α * t)) else 0) ∂P by
        have hP0 : P {ω | Real.exp t < garchSqSeries α₀ α₁ β₁ ξ 0 ω} =
            P {ω | Real.exp t < α₀ + X ω} :=
          measure_congr (hae.mono fun ω hω ↦ by dsimp only [X, mem_ofPred_eq]; rw [hω])
        rw [garchGoldieRemainder_def, Measure.real_def, Measure.real_def, hP0, ← Measure.real_def,
          ← Measure.real_def, ← measureReal_sdiff (fun ω h ↦ lt_trans h (hY_gt ω))
            (measurableSet_lt measurable_const hXm),
          show {ω | Real.exp t < α₀ + X ω} \ {ω | Real.exp t < X ω} =
              {ω | X ω ≤ Real.exp t} ∩ {ω | Real.exp t < α₀ + X ω} by
            ext ω; simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_ofPred_eq, not_lt]; tauto,
          ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top P _), ← setLIntegral_const,
          ← lintegral_indicator ((measurableSet_le hXm measurable_const).inter
            (measurableSet_lt measurable_const (hXm.const_add α₀)))]
        exact lintegral_congr fun ω ↦ by
          by_cases h : X ω ≤ Real.exp t ∧ Real.exp t < α₀ + X ω <;> simp [h],
    lintegral_lintegral_swap (Measurable.ite
      ((measurableSet_le (hXm.comp measurable_snd) (Real.measurable_exp.comp measurable_fst)).inter
        (measurableSet_lt (Real.measurable_exp.comp measurable_fst)
          ((hXm.comp measurable_snd).const_add α₀)))
      ((measurable_const.mul measurable_fst).exp.ennreal_ofReal) measurable_const).aemeasurable,
    ← lintegral_const_mul (f := fun ω ↦ ENNReal.ofReal ((α₀ + X ω) ^ α - (X ω) ^ α)) _
      ((((measurable_const.add hXm).pow_const α).sub (hXm.pow_const α)).ennreal_ofReal)]
  refine lintegral_congr fun ω ↦ ?_
  rw [show (fun t : ℝ ↦ if X ω ≤ Real.exp t ∧ Real.exp t < α₀ + X ω
          then ENNReal.ofReal (Real.exp (α * t)) else 0) =
        (Set.Ico (Real.log (X ω)) (Real.log (α₀ + X ω))).indicator
          (fun t ↦ ENNReal.ofReal (Real.exp (α * t))) from funext fun t ↦ by
      have hiff : X ω ≤ Real.exp t ∧ Real.exp t < α₀ + X ω ↔
          Real.log (X ω) ≤ t ∧ t < Real.log (α₀ + X ω) := by
        rw [Real.log_le_iff_le_exp (hX_pos ω), Real.lt_log_iff_exp_lt ((hX_pos ω).trans (hY_gt ω))]
      by_cases h : Real.log (X ω) ≤ t ∧ t < Real.log (α₀ + X ω) <;> simp [h, hiff],
    lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ Real.exp (α * t))
      (((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (α * t)).continuousOn.integrableOn_Icc)
        |>.mono_set Ico_subset_Icc_self) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Real.log_le_log (hX_pos ω) (hY_gt ω).le),
    TauCeti.integral_exp_mul hα.ne', div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hα.le)]
  congr 2; rw [mul_comm α, ← Real.rpow_def_of_pos ((hX_pos ω).trans (hY_gt ω)),
    mul_comm α, ← Real.rpow_def_of_pos (hX_pos ω)]

section GoldieIntegrability

variable {P : Measure Ω} {α₀ α₁ β₁ κ₀ α : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
  {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
  (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
  (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
  (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
  (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
  (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1)
include hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg hA_int hα hα_eq

/-- Lebesgue integrability `Integrable (garchGoldieRemainder α₀ α₁ β₁ α ξ P) volume`. -/
theorem integrable_garchGoldieRemainder :
    Integrable (garchGoldieRemainder α₀ α₁ β₁ α ξ P) volume := by
  have := hξ_ind.isProbabilityMeasure
  have hg_nn :=
    garchGoldieRemainder_nonneg (α := α) hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  refine ⟨(measurable_garchGoldieRemainder α₀ α₁ β₁ α ξ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hg_nn t),
    lintegral_garchGoldieRemainder hα₀ hα₁ hβ₁ hα.1 hξ_meas hξ_ind hξ_id hlog_int hlog_neg]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  let X (ω : Ω) : ℝ := garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω
  have hX_nn (ω : Ω) : 0 ≤ X ω := mul_nonneg (garchFactor_pos hα₁ hβ₁ ξ (-1) ω).le
    (hα₀.le.trans (garchSqSeries_ge hα₀.le hα₁ hβ₁.le ξ (-1) ω))
  rcases le_or_gt α 1 with hα1 | hα1
  · refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (α₀ ^ α)) fun ω ↦ ENNReal.ofReal_le_ofReal
      (by linarith [Real.rpow_add_le_add_rpow hα₀.le (hX_nn ω) hα.1.le hα1])).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  · have hα_sub : α - 1 ∈ Set.Ioo 0 α := ⟨sub_pos.mpr hα1, sub_lt_self α zero_lt_one⟩
    let C : ℝ := α * α₀ * 2 ^ (α - 1)
    have hX_sub : Integrable (fun ω ↦ (X ω) ^ (α - 1)) P :=
      (((indepFun_garchFactor_garchSqSeries_neg_one hα₀.le hα₁ hβ₁.le hξ_meas hξ_ind).comp
        (measurable_id.pow_const (α - 1)) (measurable_id.pow_const (α - 1))).integrable_mul
        (((hξ_id (-1) 0).comp (by fun_prop : Measurable fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ (α - 1)))
          |>.integrable_iff.mpr <| integrable_rpow_of_mem_Icc
            (measurable_garchFactor α₁ β₁ hξ_meas 0)
            (fun ω ↦ (garchFactor_pos hα₁ hβ₁ ξ 0 ω).le) hA_int
            ⟨hα_sub.1.le, (hα_sub.2.trans hα.2).le⟩)
        (((identDistrib_garchSqSeries_eval α₀ hα₁ hβ₁.le hξ_ind hξ_id (-1)).comp
          (measurable_id.pow_const (α - 1))).integrable_iff.mpr <|
          integrable_garchSqSeries_rpow_of_mem_Ioo hα₀.le hα₁ hβ₁ hξ_meas hξ_ind hξ_id
            hlog_int hlog_neg hA_int hα hα_eq hα_sub)).congr (ae_of_all P fun ω ↦ (Real.mul_rpow
          (garchFactor_pos hα₁ hβ₁ ξ (-1) ω).le
          (hα₀.le.trans (garchSqSeries_ge hα₀.le hα₁ hβ₁.le ξ (-1) ω))).symm)
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (show (α₀ + X ω) ^ α - (X ω) ^ α ≤
        C * (α₀ ^ (α - 1) + (X ω) ^ (α - 1)) by
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ α)
        (fun t ↦ α * t ^ (α - 1)) (by linarith : X ω < X ω + α₀)
        (Real.continuous_rpow_const hα.1.le).continuousOn
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (hX_nn ω) ht.1).ne'))
      rw [add_sub_cancel_left] at hsl; dsimp only [C]
      rw [show (α₀ + X ω) ^ α - (X ω) ^ α = (α * α₀) * c ^ (α - 1) by
          rw [add_comm α₀ (X ω), ← (eq_div_iff hα₀.ne').mp hsl]; ring, mul_assoc (α * α₀)]
      refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (y := 2 * max α₀ (X ω))
        ((hX_nn ω).trans hc.1.le) (by linarith [hc.2, le_max_left α₀ (X ω), le_max_right α₀ (X ω)])
        hα_sub.1.le).trans <| by
        rw [Real.mul_rpow zero_le_two (le_max_of_le_right (hX_nn ω))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rcases le_total α₀ (X ω) with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hα₀.le _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hX_nn ω) _))
        (by positivity))).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ C * (α₀ ^ (α - 1) + (X ω) ^ (α - 1)))
      (((integrable_const _).add hX_sub).const_mul C)
      (ae_of_all P fun ω ↦ by dsimp only [C]; have := hX_nn ω; positivity)]
    exact ENNReal.ofReal_lt_top

/-- Strict positivity `0 < ∫ t, garchGoldieRemainder α₀ α₁ β₁ α ξ P t ∂volume`. -/
theorem integral_garchGoldieRemainder_pos :
    0 < ∫ t : ℝ, garchGoldieRemainder α₀ α₁ β₁ α ξ P t ∂volume := by
  have := hξ_ind.isProbabilityMeasure
  have hg_nn :=
    garchGoldieRemainder_nonneg (α := α) hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  by_contra! hle
  have hlint0 : ENNReal.ofReal α⁻¹ * ∫⁻ ω, ENNReal.ofReal
      ((α₀ + garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω) ^ α -
        (garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω) ^ α) ∂P = 0 := by
    rw [← lintegral_garchGoldieRemainder hα₀ hα₁ hβ₁ hα.1 hξ_meas hξ_ind hξ_id hlog_int hlog_neg,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_garchGoldieRemainder hα₀ hα₁ hβ₁ hξ_meas
        hξ_ind hξ_id hlog_int hlog_neg hA_int hα hα_eq) (ae_of_all _ hg_nn),
      le_antisymm hle (integral_nonneg hg_nn), ENNReal.ofReal_zero]
  have hmX : Measurable (fun ω ↦ garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω) :=
    (measurable_garchFactor α₁ β₁ hξ_meas (-1)).mul
      (measurable_garchSqSeries α₀ hα₁ hβ₁.le hξ_meas (-1))
  have hfalse : ∀ᵐ ω ∂P, False := ((lintegral_eq_zero_iff
      ((((measurable_const.add hmX).pow_const α).sub (hmX.pow_const α)).ennreal_ofReal)).mp <|
      (mul_eq_zero.mp hlint0).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hα.1)).ne').mono
    fun ω hω ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.rpow_lt_rpow
      (mul_nonneg (garchFactor_pos hα₁ hβ₁ ξ (-1) ω).le
        (hα₀.le.trans (garchSqSeries_ge hα₀.le hα₁ hβ₁.le ξ (-1) ω)))
      (lt_add_of_pos_left _ hα₀) hα.1))).ne' hω
  simp [ae_iff] at hfalse

end GoldieIntegrability

/-! ### 4. Renewal Equation, Exponential Smoothing, and Kesten–Goldie Tail Asymptotics -/

private lemma isProbabilityMeasure_convolutionPower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (N : ℕ) : IsProbabilityMeasure (ν.convolutionPower N) := by
  induction N with
  | zero => rw [Measure.convolutionPower_zero]; infer_instance
  | succ N _ => rw [Measure.convolutionPower_succ]; infer_instance

private lemma kestenTiltedLaw_eq_of_identDistrib {P : Measure Ω} {A B : Ω → ℝ} {α : ℝ}
    (hA : Measurable A) (hB : Measurable B) (hid : IdentDistrib A B P P) :
    kestenTiltedLaw A P α = kestenTiltedLaw B P α := by
  refine Measure.ext fun s hs ↦ ?_
  let φ : ℝ → ℝ≥0∞ := (Real.log ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (x ^ α))
  have heq (f : Ω → ℝ) (hf : Measurable f) : kestenTiltedLaw f P α s = ∫⁻ x, φ x ∂(P.map f) := by
    rw [kestenTiltedLaw_def, Measure.map_apply hf.log hs, withDensity_apply _ (hs.preimage hf.log),
      ← lintegral_indicator (hs.preimage hf.log), lintegral_map (f := φ)
        (((measurable_id.pow_const α).ennreal_ofReal).indicator (hs.preimage Real.measurable_log))
        hf]
    exact lintegral_congr fun ω ↦ by by_cases h : Real.log (f ω) ∈ s <;> simp [φ, h]
  rw [heq A hA, heq B hB, hid.map_eq]

private lemma lintegral_tailL_kestenTiltedLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {A Y : Ω → ℝ} {α : ℝ} (hA_m : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hY_m : Measurable Y) (hind : IndepFun A Y P) (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (α * (t - z))) * P {ω | Real.exp (t - z) < Y ω}
        ∂(kestenTiltedLaw A P α) =
      ENNReal.ofReal (Real.exp (α * t)) * P {ω | Real.exp t < A ω * Y ω} := by
  have hm_f : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (α * (t - z))) *
      P {ω | Real.exp (t - z) < Y ω}) :=
    (by fun_prop : Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp (α * (t - z)))).mul <| by
      rw [show (fun z : ℝ ↦ P {ω | Real.exp (t - z) < Y ω}) =
          fun z ↦ ENNReal.ofReal (P.real {ω | Real.exp (t - z) < Y ω}) from
        funext fun z ↦ by rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]]
      exact ((measurable_exp_tail Y).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  let S : Set (ℝ × ℝ) := {p | Real.exp t < p.1 * p.2}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  rw [kestenTiltedLaw_def, lintegral_map hm_f hA_m.log,
    lintegral_withDensity_eq_lintegral_mul (g := fun ω ↦
      ENNReal.ofReal (Real.exp (α * (t - Real.log (A ω)))) *
        P {ω' | Real.exp (t - Real.log (A ω)) < Y ω'})
      _ ((hA_m.pow_const α).ennreal_ofReal) (hm_f.comp hA_m.log)]
  simp_rw [Pi.mul_apply, fun ω ↦ show ENNReal.ofReal ((A ω) ^ α) *
      (ENNReal.ofReal (Real.exp (α * (t - Real.log (A ω)))) *
        P {ω' | Real.exp (t - Real.log (A ω)) < Y ω'}) =
      ENNReal.ofReal (Real.exp (α * t)) *
        ∫⁻ y, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (A ω, y) ∂(P.map Y) by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hA_pos ω).le α),
      show (A ω) ^ α * Real.exp (α * (t - Real.log (A ω))) = Real.exp (α * t) by
        rw [Real.rpow_def_of_pos (hA_pos ω), ← Real.exp_add]; congr 1; ring,
      lintegral_map (f := fun y ↦ S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (A ω, y))
        ((measurable_const.indicator hSm).comp (measurable_const.prodMk measurable_id)) hY_m,
      show P {ω' | Real.exp (t - Real.log (A ω)) < Y ω'} = P {ω' | Real.exp t < A ω * Y ω'} by
        congr 1; ext ω'; simp only [mem_ofPred_eq, Real.exp_sub, Real.exp_log (hA_pos ω),
          div_lt_iff₀ (hA_pos ω), mul_comm],
      ← lintegral_indicator_one (measurableSet_lt measurable_const (hY_m.const_mul (A ω)))]
    exact congr_arg _ (lintegral_congr fun ω' ↦ by
      by_cases h : Real.exp t < A ω * Y ω' <;> simp [S, h])]
  rw [lintegral_const_mul (f := fun ω ↦ ∫⁻ y, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (A ω, y) ∂(P.map Y)) _
      (((measurable_const.indicator hSm).lintegral_prod_right').comp hA_m),
    ← lintegral_map (f := fun x ↦ ∫⁻ y, S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂(P.map Y))
      ((measurable_const.indicator hSm).lintegral_prod_right') hA_m,
    ← lintegral_prod (S.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (measurable_const.indicator hSm).aemeasurable,
    ← hind.map_prod_eq_prod_map_map hA_m.aemeasurable hY_m.aemeasurable,
    lintegral_indicator_one hSm, Measure.map_apply (hA_m.prodMk hY_m) hSm]; rfl

section RenewalStep

variable {P : Measure Ω} {α₀ α₁ β₁ α : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
  {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
  (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
include hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id

private lemma lintegral_garchTailScaled_one_step (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (garchTailScaled α₀ α₁ β₁ α ξ P (t - z))
        ∂(kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α) =
      ENNReal.ofReal (Real.exp (α * t)) *
        P {ω | Real.exp t < garchFactor α₁ β₁ ξ (-1) ω * garchSqSeries α₀ α₁ β₁ ξ (-1) ω} := by
  have := hξ_ind.isProbabilityMeasure
  rw [kestenTiltedLaw_eq_of_identDistrib (α := α) (measurable_garchFactor α₁ β₁ hξ_meas 0)
    (measurable_garchFactor α₁ β₁ hξ_meas (-1))
    ((hξ_id 0 (-1)).comp (by fun_prop : Measurable fun u : ℝ ↦ α₁ * u ^ 2 + β₁))]
  have heq (z : ℝ) : P {ω | Real.exp (t - z) < garchSqSeries α₀ α₁ β₁ ξ 0 ω} =
      P {ω | Real.exp (t - z) < garchSqSeries α₀ α₁ β₁ ξ (-1) ω} :=
    ((identDistrib_garchSqSeries_eval α₀ hα₁ hβ₁.le hξ_ind hξ_id (-1)).measure_mem_eq
      measurableSet_Ioi).symm
  simp_rw [garchTailScaled_def, ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top P _), heq]
  exact lintegral_tailL_kestenTiltedLaw (measurable_garchFactor α₁ β₁ hξ_meas (-1))
    (garchFactor_pos hα₁ hβ₁ ξ (-1)) (measurable_garchSqSeries α₀ hα₁ hβ₁.le hξ_meas (-1))
    (indepFun_garchFactor_garchSqSeries_neg_one hα₀.le hα₁ hβ₁.le hξ_meas hξ_ind) t

/-- One-step Goldie renewal equation `r(t) = g(t) + ∫ r(t - z) dν(z)`. -/
theorem garchTailScaled_eq_add_integral_kestenTiltedLaw
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ α) P)
    (hα_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1) (t : ℝ) :
    garchTailScaled α₀ α₁ β₁ α ξ P t =
      garchGoldieRemainder α₀ α₁ β₁ α ξ P t +
        ∫ z, garchTailScaled α₀ α₁ β₁ α ξ P (t - z)
          ∂(kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α) := by
  have := hξ_ind.isProbabilityMeasure
  have := isProbabilityMeasure_kestenTiltedLaw (measurable_garchFactor α₁ β₁ hξ_meas 0)
    (garchFactor_pos hα₁ hβ₁ ξ 0) hA_int hα_eq
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z ↦ garchTailScaled α₀ α₁ β₁ α ξ P (t - z))
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      ((measurable_garchTailScaled α₀ α₁ β₁ α ξ).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable,
    lintegral_garchTailScaled_one_step hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id t,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Measure.real_def,
    garchTailScaled_def, garchGoldieRemainder_def]; ring

private lemma lintegral_garchTailScaled_nstep_renewal
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ α) P)
    (hα_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1) (N : ℕ) (t : ℝ) :
    ENNReal.ofReal (garchTailScaled α₀ α₁ β₁ α ξ P t) =
      (∑ k ∈ Finset.range N, ∫⁻ z, ENNReal.ofReal (garchGoldieRemainder α₀ α₁ β₁ α ξ P (t - z))
          ∂((kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α).convolutionPower k)) +
        ∫⁻ z, ENNReal.ofReal (garchTailScaled α₀ α₁ β₁ α ξ P (t - z))
          ∂((kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α).convolutionPower N) := by
  have := hξ_ind.isProbabilityMeasure; let ν := kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α
  have hν_prob := isProbabilityMeasure_kestenTiltedLaw (measurable_garchFactor α₁ β₁ hξ_meas 0)
    (garchFactor_pos hα₁ hβ₁ ξ 0) hA_int hα_eq
  let r := garchTailScaled α₀ α₁ β₁ α ξ P; let g := garchGoldieRemainder α₀ α₁ β₁ α ξ P
  have hg_nn :=
    garchGoldieRemainder_nonneg (α := α) hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  induction N with
  | zero => simp
  | succ N ih =>
    have := isProbabilityMeasure_convolutionPower (ν := ν) N
    rw [ih, Finset.sum_range_succ, add_assoc]; congr 1
    rw [lintegral_congr (μ := ν.convolutionPower N) fun z ↦ show ENNReal.ofReal (r (t - z)) =
          ENNReal.ofReal (g (t - z)) + ∫⁻ y, ENNReal.ofReal (r (t - z - y)) ∂ν by
        rw [lintegral_garchTailScaled_one_step hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id (t - z),
          ← ENNReal.ofReal_toReal (measure_ne_top P _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (hg_nn _) (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
        congr 1; simp only [r, garchTailScaled_def, garchGoldieRemainder_def, Measure.real_def]
        ring,
      lintegral_add_left (f := fun z ↦ ENNReal.ofReal (g (t - z)))
        (((measurable_garchGoldieRemainder α₀ α₁ β₁ α ξ).comp
          (measurable_const.sub measurable_id)).ennreal_ofReal),
      Measure.lintegral_convolutionPower_succ ν N (fun z ↦ ENNReal.ofReal (r (t - z)))
        (((measurable_garchTailScaled α₀ α₁ β₁ α ξ).comp
          (measurable_const.sub measurable_id)).ennreal_ofReal)]
    exact congr_arg _ <| lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by rw [sub_add_eq_sub_sub]

end RenewalStep

private def expSmooth (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Iic t, Real.exp (-(t - u)) * f u ∂volume

private lemma expSmooth_integrableOn {g : ℝ → ℝ} (hg_m : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_int : Integrable g volume) (t : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-(t - u)) * g u) (Set.Iic t) volume :=
  hg_int.integrableOn.mono'
    (((measurable_const.sub measurable_id).neg.exp).mul hg_m).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun u hu ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn u))]
      exact mul_le_of_le_one_left (hg_nn u) (Real.exp_le_one_iff.mpr (by linarith [mem_Iic.mp hu])))

private lemma expSmooth_props {g : ℝ → ℝ} (hg_m : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_int : Integrable g volume) :
    Measurable (expSmooth g) ∧ (∀ t, 0 ≤ expSmooth g t) ∧ (∃ M : ℝ, ∀ t, |expSmooth g t| ≤ M) ∧
      Integrable (expSmooth g) volume ∧ ∫ t : ℝ, expSmooth g t ∂volume = ∫ u : ℝ, g u ∂volume ∧
      Tendsto (expSmooth g) atTop (𝓝 0) := by
  have hint_t := expSmooth_integrableOn hg_m hg_nn hg_int
  have hnn (t : ℝ) : 0 ≤ expSmooth g t :=
    setIntegral_nonneg measurableSet_Iic fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hg_nn u)
  have hmeas : Measurable (expSmooth g) := by
    rw [show expSmooth g = fun t ↦ Real.exp (-t) * ∫ u in Set.Iic t, Real.exp u * g u ∂volume
      from funext fun t ↦ by
        rw [expSmooth, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact (Real.measurable_exp.comp measurable_neg).mul (Monotone.measurable fun _ t₂ ht ↦
      setIntegral_mono_set ((hg_int.const_mul (Real.exp t₂)).integrableOn.mono'
        (Real.measurable_exp.mul hg_m).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Iic fun u hu ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn u))]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (hg_nn u)))
        (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (hg_nn u))
        (Eventually.of_forall (Set.Iic_subset_Iic.mpr ht)))
  have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (expSmooth g t) ∂volume =
      ∫⁻ u : ℝ, ENNReal.ofReal (g u) ∂volume := by
    rw [lintegral_congr fun t ↦ show ENNReal.ofReal (expSmooth g t) =
        ∫⁻ u : ℝ, (if u ≤ t then ENNReal.ofReal (Real.exp (-(t - u))) *
          ENNReal.ofReal (g u) else 0) ∂volume by
          rw [expSmooth, ofReal_integral_eq_lintegral_ofReal (hint_t t)
              (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (hg_nn u)),
            ← lintegral_indicator measurableSet_Iic]
          exact lintegral_congr fun u ↦ by
            by_cases h : u ≤ t <;> simp [h, ENNReal.ofReal_mul (Real.exp_pos _).le],
      lintegral_lintegral_swap (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (((measurable_fst.sub measurable_snd).neg.exp.ennreal_ofReal).mul
          ((hg_m.comp measurable_snd).ennreal_ofReal)) measurable_const).aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    let ψ : ℝ → ℝ≥0∞ := (Set.Ici u).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-(t - u))))
    have hrew' : (fun t : ℝ ↦ Real.exp (-(t - u))) = fun t ↦ Real.exp u * Real.exp ((-1 : ℝ) * t) :=
      funext fun t ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [show (fun t : ℝ ↦ if u ≤ t then ENNReal.ofReal (Real.exp (-(t - u))) *
          ENNReal.ofReal (g u) else 0) = fun t ↦ ENNReal.ofReal (g u) * ψ t from funext fun t ↦ by
        by_cases h : u ≤ t <;> simp [ψ, h, mul_comm],
      lintegral_const_mul _ ((by fun_prop : Measurable fun t : ℝ ↦
        ENNReal.ofReal (Real.exp (-(t - u)))).indicator measurableSet_Ici),
      lintegral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal
        (hrew' ▸ (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u).const_mul _)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hrew', integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u,
      show Real.exp u * (-Real.exp (-1 * u) / -1) = 1 by
        rw [neg_div_neg_eq, div_one, neg_one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero],
      ENNReal.ofReal_one, mul_one]
  refine ⟨hmeas, hnn, ⟨∫ u : ℝ, g u ∂volume, fun t ↦ (abs_of_nonneg (hnn t)).symm ▸
      (setIntegral_mono_on (hint_t t) hg_int.integrableOn measurableSet_Iic fun u hu ↦
        mul_le_of_le_one_left (hg_nn u)
          (Real.exp_le_one_iff.mpr (by linarith [mem_Iic.mp hu]))).trans
        (setIntegral_le_integral hg_int (ae_of_all _ hg_nn))⟩,
    ⟨hmeas.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hnn t), hlint,
        ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
      exact ENNReal.ofReal_lt_top⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable, hlint,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_m.aestronglyMeasurable], ?_⟩
  rw [show expSmooth g = fun t ↦ ∫ u : ℝ, (if u ≤ t then Real.exp (-(t - u)) * g u else 0) ∂volume
    from funext fun t ↦ by
      rw [expSmooth, ← integral_indicator measurableSet_Iic]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by by_cases h : u ≤ t <;> simp [h]),
    show (0 : ℝ) = ∫ _u : ℝ, (0 : ℝ) ∂volume from (integral_zero ℝ ℝ).symm]
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun _ ↦ (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (((measurable_const.sub measurable_id).neg.exp).mul hg_m)
      measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun u ↦ by
      by_cases h : u ≤ t
      · simp only [h, ↓reduceIte, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn u))]
        exact mul_le_of_le_one_left (hg_nn u) (Real.exp_le_one_iff.mpr (by linarith))
      · simp [h, hg_nn u])
    hg_int (ae_of_all _ fun u ↦ (by
      simpa only [mul_zero, zero_mul, Function.comp_apply] using ((Real.tendsto_exp_atBot.comp
        tendsto_neg_atTop_atBot).const_mul (Real.exp u)).mul_const (g u) :
        Tendsto (fun t : ℝ ↦ Real.exp u * Real.exp (-t) * g u) atTop (𝓝 0)).congr'
      ((eventually_ge_atTop u).mono fun t ht ↦ by
        simp only [ht, ↓reduceIte]; rw [← Real.exp_add]; congr 2; ring))

private lemma exp_smooth_tauberian {r : ℝ → ℝ} {α c : ℝ} (hα : 0 < α)
    (hr_anti : Antitone (fun u ↦ Real.exp (-(α * u)) * r u)) (hr_nn : ∀ u, 0 ≤ r u)
    (hr_int : ∀ t, IntegrableOn (fun u ↦ Real.exp (-(t - u)) * r u) (Set.Iic t) volume)
    (hlim : Tendsto (expSmooth r) atTop (𝓝 c)) : Tendsto r atTop (𝓝 c) := by
  have hmono_bounds (t δ : ℝ) (hδ : 0 < δ) :
      (1 - Real.exp (-δ)) * (Real.exp (-(α * δ)) * r (t + δ)) ≤
          expSmooth r (t + δ) - Real.exp (-δ) * expSmooth r t ∧
      expSmooth r (t + δ) - Real.exp (-δ) * expSmooth r t ≤
          (1 - Real.exp (-δ)) * (Real.exp (α * δ) * r t) := by
    have hdiff : expSmooth r (t + δ) - Real.exp (-δ) * expSmooth r t =
        ∫ u in Set.Ioc t (t + δ), Real.exp (-(t + δ - u)) * r u ∂volume := by
      refine sub_eq_of_eq_add' ?_
      rw [expSmooth, (Set.Iic_union_Ioc_eq_Iic (by linarith : t ≤ t + δ)).symm,
        setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ t) (h2 : t < _ ∧ _) ↦
            h2.1.not_ge h1) measurableSet_Ioc
          ((hr_int (t + δ)).mono_set (Set.Iic_subset_Iic.mpr (by linarith)))
          ((hr_int (t + δ)).mono_set Set.Ioc_subset_Iic_self),
        show ∫ u in Set.Iic t, Real.exp (-(t + δ - u)) * r u ∂volume =
            Real.exp (-δ) * expSmooth r t by
          rw [expSmooth, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
    have hw_int :
        ∫ u in Set.Ioc t (t + δ), Real.exp (-(t + δ - u)) ∂volume = 1 - Real.exp (-δ) := by
      rw [← intervalIntegral.integral_of_le (by linarith : t ≤ t + δ),
        show (fun u : ℝ ↦ Real.exp (-(t + δ - u))) = fun u ↦ Real.exp (-(t + δ)) * Real.exp (1 * u)
          from funext fun u ↦ by rw [← Real.exp_add]; congr 1; ring,
        intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul one_ne_zero]
      simp only [one_mul, div_one, mul_sub, ← Real.exp_add]
      rw [show -(t + δ) + (t + δ) = 0 by ring, show -(t + δ) + t = -δ by ring, Real.exp_zero]
    have hw_m : IntegrableOn (fun u : ℝ ↦ Real.exp (-(t + δ - u))) (Set.Ioc t (t + δ)) volume :=
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(t + δ - u))).continuousOn.integrableOn_Icc)
        |>.mono_set Ioc_subset_Icc_self
    have hpt (u : ℝ) (hu : u ∈ Set.Ioc t (t + δ)) :
        Real.exp (-(α * δ)) * r (t + δ) ≤ r u ∧ r u ≤ Real.exp (α * δ) * r t := by
      have hlo := mul_le_mul_of_nonneg_left (hr_anti hu.2) (Real.exp_pos (α * u)).le
      have hhi := mul_le_mul_of_nonneg_left (hr_anti hu.1.le) (Real.exp_pos (α * u)).le
      dsimp only at hlo hhi
      simp_rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hlo hhi
      exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hu.1, hα]))
          (hr_nn _)).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hu.2, hα]))
          (hr_nn _))⟩
    rw [hdiff, ← hw_int, ← integral_mul_const, ← integral_mul_const]
    exact ⟨setIntegral_mono_on (hw_m.mul_const _)
        ((hr_int (t + δ)).mono_set Set.Ioc_subset_Iic_self) measurableSet_Ioc fun u hu ↦
          mul_le_mul_of_nonneg_left (hpt u hu).1 (Real.exp_pos _).le,
      setIntegral_mono_on ((hr_int (t + δ)).mono_set Set.Ioc_subset_Iic_self) (hw_m.mul_const _)
        measurableSet_Ioc fun u hu ↦ mul_le_mul_of_nonneg_left (hpt u hu).2 (Real.exp_pos _).le⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcont (s d : ℝ) : Tendsto (fun δ : ℝ ↦ Real.exp (s * δ) * d) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ Real.exp (s * δ) * d).continuousAt (x := 0)
      |>.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
  obtain ⟨δ, hδ_pos, hδ_hi, hδ_lo⟩ := (eventually_mem_nhdsWithin.and
    (((hcont (-α) (c + ε)).eventually (Ioi_mem_nhds (by linarith : c < c + ε))).and
      ((hcont α (c - ε)).eventually (Iio_mem_nhds (by linarith : c - ε < c))))).exists
  have h1e : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos))
  have hdiff_lim (a : ℝ) : Tendsto (fun t : ℝ ↦
      expSmooth r (t + a) - Real.exp (-δ) * expSmooth r (t + a - δ))
      atTop (𝓝 ((1 - Real.exp (-δ)) * c)) := by
    simpa only [sub_mul, one_mul, Function.comp_apply, id_eq] using
      (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := a)))).sub
        ((hlim.comp ((show (fun t : ℝ ↦ t + a - δ) = fun t ↦ t + (a - δ) by ext t; ring) ▸
          tendsto_id.atTop_add tendsto_const_nhds)).const_mul (Real.exp (-δ)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    ((hdiff_lim 0).eventually (Iio_mem_nhds <| mul_lt_mul_of_pos_left (by
      simpa only [neg_mul] using mem_Ioi.mp hδ_hi : c < Real.exp (-(α * δ)) * (c + ε)) h1e)).and
    ((hdiff_lim δ).eventually (Ioi_mem_nhds <| mul_lt_mul_of_pos_left (mem_Iio.mp hδ_lo) h1e))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨hhi_t, hlo_t⟩ := hT t ht; simp only [add_zero, add_sub_cancel_right] at hhi_t hlo_t
  have hhi_bd := (hmono_bounds (t - δ) δ hδ_pos).1; rw [sub_add_cancel] at hhi_bd
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left
      (hlo_t.trans_le (hmono_bounds t δ hδ_pos).2) h1e.le) (Real.exp_pos _).le],
    by linarith [lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left
      (hhi_bd.trans_lt hhi_t) h1e.le) (Real.exp_pos _).le]⟩

private lemma expSmooth_convolutionPower_swap {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg_m : Measurable g) (hg_nn : ∀ u, 0 ≤ g u) (hg_int : Integrable g volume)
    (t : ℝ) (k : ℕ) :
    (∫⁻ u in Set.Iic t, ENNReal.ofReal (Real.exp (-(t - u))) *
        ∫⁻ z, ENNReal.ofReal (g (u - z)) ∂(ν.convolutionPower k)) =
      ∫⁻ z, ENNReal.ofReal (expSmooth g (t - z)) ∂(ν.convolutionPower k) := by
  have hk_prob := isProbabilityMeasure_convolutionPower (ν := ν) k
  rw [setLIntegral_congr_fun measurableSet_Iic fun u _ ↦ (lintegral_const_mul
      (f := fun z ↦ ENNReal.ofReal (g (u - z))) _
      ((hg_m.comp (measurable_const.sub measurable_id)).ennreal_ofReal)).symm,
    lintegral_lintegral_swap ((((measurable_const.sub measurable_fst).neg.exp.ennreal_ofReal).mul
      ((hg_m.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)).aemeasurable)]
  refine lintegral_congr fun z ↦ ?_
  rw [expSmooth, ofReal_integral_eq_lintegral_ofReal (expSmooth_integrableOn hg_m hg_nn hg_int
        (t - z)) (ae_of_all _ fun w ↦ mul_nonneg (Real.exp_pos _).le (hg_nn w)),
    ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Iic,
    ← lintegral_add_right_eq_self _ z]
  refine lintegral_congr fun w ↦ ?_
  by_cases h : w ≤ t - z
  · simp only [mem_Iic, h, le_sub_iff_add_le.mp h, indicator_of_mem,
      ENNReal.ofReal_mul (Real.exp_pos _).le, add_sub_cancel_right]
    rw [show -(t - (w + z)) = -((t - z) - w) by ring]
  · simp [h, show ¬ w + z ≤ t from fun h' ↦ h (le_sub_iff_add_le.mpr h')]

private lemma integrableOn_exp_tail_dom {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(t - u)) * Real.exp (β * u)) (Set.Iic t) volume := by
  rw [show (fun u : ℝ ↦ Real.exp (-(t - u)) * Real.exp (β * u)) = fun u ↦
      Real.exp (-t) * Real.exp ((1 + β) * u) from funext fun u ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  exact (integrableOn_exp_mul_Iic (by linarith : 0 < 1 + β) t).const_mul _

private lemma integrableOn_exp_garchTailScaled {α : ℝ} (hα : 0 < α) (α₀ α₁ β₁ : ℝ)
    (ξ : ℤ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-(t - u)) * garchTailScaled α₀ α₁ β₁ α ξ P u)
      (Set.Iic t) volume :=
  (integrableOn_exp_tail_dom hα t).mono' (((measurable_const.sub measurable_id).neg.exp).mul
      (measurable_garchTailScaled α₀ α₁ β₁ α ξ)).aestronglyMeasurable (ae_of_all _ fun u ↦ by
    rw [garchTailScaled_def, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le measureReal_nonneg))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)) (Real.exp_pos _).le)

private lemma tendsto_rpow_mul_tail_garchVol_of_sq {P : Measure Ω} {α₀ α₁ β₁ α c : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < garchSqSeries α₀ α₁ β₁ ξ 0 ω})
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ x ^ (2 * α) * P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω}) atTop (𝓝 c) :=
  (hlim.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [show (x ^ (2 : ℕ)) ^ α = x ^ (2 * α) by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; norm_cast,
        show {ω | x ^ (2 : ℕ) < garchSqSeries α₀ α₁ β₁ ξ 0 ω} =
            {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω} by
          ext ω; simp only [mem_ofPred_eq, garchVol_apply]
          exact ⟨fun h ↦ Real.sqrt_sq hx.le ▸ Real.sqrt_lt_sqrt (sq_nonneg x) h,
            fun h ↦ Real.sq_sqrt (hα₀.trans (garchSqSeries_ge hα₀ hα₁ hβ₁ ξ 0 ω)) ▸
              sq_lt_sq' (by linarith [Real.sqrt_nonneg (garchSqSeries α₀ α₁ β₁ ξ 0 ω)]) h⟩])

section KestenTailAsymptotics

variable {P : Measure Ω} {α₀ α₁ β₁ κ₀ α : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
  {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
  (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (hξ_ac : P.map (ξ 0) ≪ volume)
  (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
  (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
  (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
  (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1)
include hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hξ_ac hlog_int hlog_neg hA_int hα hα_eq

private lemma expSmooth_garchTailScaled_eq_tsum (t : ℝ) :
    expSmooth (garchTailScaled α₀ α₁ β₁ α ξ P) t =
      ∑' k : ℕ, ∫ z, expSmooth (garchGoldieRemainder α₀ α₁ β₁ α ξ P) (t - z)
        ∂((kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α).convolutionPower k) := by
  have := hξ_ind.isProbabilityMeasure; have hA₀_m := measurable_garchFactor α₁ β₁ hξ_meas 0
  have hA₀_pos := garchFactor_pos hα₁.le hβ₁ ξ 0
  have hAα_int :=
    integrable_rpow_of_mem_Icc hA₀_m (fun ω ↦ (hA₀_pos ω).le) hA_int ⟨hα.1.le, hα.2.le⟩
  let ν := kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α
  have hν_prob := isProbabilityMeasure_kestenTiltedLaw hA₀_m hA₀_pos hAα_int hα_eq
  let r := garchTailScaled α₀ α₁ β₁ α ξ P; let g := garchGoldieRemainder α₀ α₁ β₁ α ξ P
  have hr_nn (u : ℝ) : 0 ≤ r u := mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have hg_m : Measurable g := measurable_garchGoldieRemainder α₀ α₁ β₁ α ξ
  have hg_nn :=
    garchGoldieRemainder_nonneg (α := α) hα₀ hα₁.le hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  have hg_int := integrable_garchGoldieRemainder hα₀ hα₁.le hβ₁ hξ_meas hξ_ind hξ_id hlog_int
    hlog_neg hA_int hα hα_eq
  obtain ⟨hgHat_m, hgHat_nn, hgHat_bdd, hgHat_int, _, _⟩ := expSmooth_props hg_m hg_nn hg_int
  set s : ℝ := α / 2; have hs : s ∈ Set.Ioo 0 α := ⟨half_pos hα.1, half_lt_self hα.1⟩
  set ρ : ℝ := ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P
  set C_s : ℝ := ∫ ω, (garchSqSeries α₀ α₁ β₁ ξ 0 ω) ^ s ∂P
  have hρ_nn : 0 ≤ ρ := integral_nonneg fun ω ↦ Real.rpow_nonneg (hA₀_pos ω).le s
  have hρ_lt : ρ < 1 := kestenMomentFun_lt_one_of_mem_Ioo hA₀_m hA₀_pos hlog_int hlog_neg
    (hα.1.trans hα.2) hA_int hα hα_eq hs
  have hR_nn (ω : Ω) : 0 ≤ garchSqSeries α₀ α₁ β₁ ξ 0 ω :=
    hα₀.le.trans (garchSqSeries_ge hα₀.le hα₁.le hβ₁.le ξ 0 ω)
  have hCs_nn : 0 ≤ C_s := integral_nonneg fun ω ↦ Real.rpow_nonneg (hR_nn ω) s
  have hm_es : Measurable (fun z : ℝ ↦ ENNReal.ofReal (Real.exp (-(s * z)))) := by fun_prop
  have hr_bd (u : ℝ) : ENNReal.ofReal (r u) ≤
      ENNReal.ofReal (Real.exp (s * u)) * ENNReal.ofReal C_s := by
    rw [show r u = Real.exp (s * u) *
        (Real.exp (s * u) * P.real {ω | Real.exp u < garchSqSeries α₀ α₁ β₁ ξ 0 ω}) by
        dsimp only [r]; rw [garchTailScaled_def, ← mul_assoc, ← Real.exp_add,
          show s * u + s * u = α * u by simp [s]; ring],
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (measure_mono fun ω hω ↦
      ENNReal.ofReal_le_ofReal <| (show Real.exp (s * u) = (Real.exp u) ^ s by
        rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]) ▸
        Real.rpow_le_rpow (Real.exp_pos u).le (Set.mem_ofPred.mp hω).le hs.1.le) bot_le).trans <|
      (mul_meas_ge_le_lintegral₀ (((measurable_garchSqSeries α₀ hα₁.le hβ₁.le hξ_meas 0).pow_const
        s).ennreal_ofReal.aemeasurable) _).trans_eq (ofReal_integral_eq_lintegral_ofReal
        (integrable_garchSqSeries_rpow_of_mem_Ioo hα₀.le hα₁.le hβ₁ hξ_meas hξ_ind hξ_id hlog_int
          hlog_neg hA_int hα hα_eq hs) (ae_of_all P fun ω ↦ Real.rpow_nonneg (hR_nn ω) s)).symm)
      bot_le
  have hν_lap : ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂ν = ENNReal.ofReal ρ := by
    dsimp only [ν]; rw [kestenTiltedLaw_def, lintegral_map hm_es hA₀_m.log,
      lintegral_withDensity_eq_lintegral_mul (g := fun ω ↦ ENNReal.ofReal
          (Real.exp (-(s * Real.log (garchFactor α₁ β₁ ξ 0 ω))))) _
        ((hA₀_m.pow_const α).ennreal_ofReal) (hm_es.comp hA₀_m.log),
      ofReal_integral_eq_lintegral_ofReal (integrable_rpow_of_mem_Icc hA₀_m
        (fun ω ↦ (hA₀_pos ω).le) hA_int ⟨hs.1.le, (hs.2.trans hα.2).le⟩)
        (ae_of_all P fun ω ↦ Real.rpow_nonneg (hA₀_pos ω).le s)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hA₀_pos ω).le α),
      show Real.exp (-(s * Real.log (garchFactor α₁ β₁ ξ 0 ω))) = (garchFactor α₁ β₁ ξ 0 ω) ^ (-s)
        by rw [Real.rpow_def_of_pos (hA₀_pos ω)]; congr 1; ring,
      ← Real.rpow_add (hA₀_pos ω), show α + -s = s by simp [s]; ring]
  have hνN_lap (N : ℕ) : ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * z))) ∂(ν.convolutionPower N) =
      ENNReal.ofReal (ρ ^ N) := by
    induction N with
    | zero => rw [Measure.convolutionPower_zero, lintegral_dirac' _ hm_es]; simp
    | succ N ih =>
      have := isProbabilityMeasure_convolutionPower (ν := ν) N
      rw [Measure.lintegral_convolutionPower_succ ν N _ hm_es, pow_succ,
        ENNReal.ofReal_mul (pow_nonneg hρ_nn N), ← ih, ← hν_lap]
      simp_rw [show ∀ x y : ℝ, ENNReal.ofReal (Real.exp (-(s * (x + y)))) =
          ENNReal.ofReal (Real.exp (-(s * x))) * ENNReal.ofReal (Real.exp (-(s * y))) from
        fun x y ↦ by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring,
        lintegral_const_mul _ hm_es, lintegral_mul_const _ hm_es]
  let rem (N : ℕ) : ℝ≥0∞ := ∫⁻ u in Set.Iic t, ENNReal.ofReal (Real.exp (-(t - u))) *
    ∫⁻ z, ENNReal.ofReal (r (u - z)) ∂(ν.convolutionPower N)
  let I : ℝ := ∫ u in Set.Iic t, Real.exp (-(t - u)) * Real.exp (s * u) ∂volume
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity
  have hrem_bd (N : ℕ) : rem N ≤ ENNReal.ofReal (I * (C_s * ρ ^ N)) :=
    (setLIntegral_mono_ae' measurableSet_Iic <| ae_of_all _ fun u _ ↦
      (mul_le_mul_of_nonneg_left ((lintegral_mono fun z ↦ (hr_bd (u - z)).trans_eq <| by
        rw [show Real.exp (s * (u - z)) = Real.exp (s * u) * Real.exp (-(s * z)) by
            rw [← Real.exp_add]; congr 1; ring,
          ENNReal.ofReal_mul (Real.exp_pos _).le, mul_right_comm]).trans_eq <| by
        rw [lintegral_const_mul _ hm_es, hνN_lap N, mul_assoc, ← ENNReal.ofReal_mul hCs_nn])
        bot_le).trans_eq <| by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]).trans_eq <| by
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun u : ℝ ↦
              ENNReal.ofReal (Real.exp (-(t - u)) * Real.exp (s * u))),
          ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_tail_dom hs.1 t)
            (ae_of_all _ fun _ ↦ by positivity), ENNReal.ofReal_mul hI_nn]
  have hN_eq (N : ℕ) : expSmooth r t =
      (∑ k ∈ Finset.range N, ∫ z, expSmooth g (t - z) ∂(ν.convolutionPower k)) +
        (rem N).toReal := by
    have hgm_k (k : ℕ) : Measurable (fun u ↦ ENNReal.ofReal (Real.exp (-(t - u))) *
        ∫⁻ z, ENNReal.ofReal (g (u - z)) ∂(ν.convolutionPower k)) :=
      have := isProbabilityMeasure_convolutionPower (ν := ν) k
      ((measurable_const.sub measurable_id).neg.exp.ennreal_ofReal).mul
        ((hg_m.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.lintegral_prod_right')
    have hlin : ENNReal.ofReal (expSmooth r t) =
        (∑ k ∈ Finset.range N, ∫⁻ z, ENNReal.ofReal (expSmooth g (t - z)) ∂(ν.convolutionPower k)) +
          rem N := by
      rw [expSmooth, ofReal_integral_eq_lintegral_ofReal
          (integrableOn_exp_garchTailScaled hα.1 α₀ α₁ β₁ ξ P t)
          (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (hr_nn u)),
        setLIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
            lintegral_garchTailScaled_nstep_renewal hα₀ hα₁.le hβ₁ hξ_meas hξ_ind hξ_id
              hlog_int hlog_neg hAα_int hα_eq N u, mul_add, Finset.mul_sum],
        lintegral_add_left (Finset.measurable_fun_sum _ fun k _ ↦ hgm_k k),
        lintegral_range_sum hgm_k N]
      exact congr_arg (· + _) <| Finset.sum_congr rfl fun k _ ↦
        expSmooth_convolutionPower_swap hg_m hg_nn hg_int t k
    have hsum_ne : (∑ k ∈ Finset.range N,
        ∫⁻ z, ENNReal.ofReal (expSmooth g (t - z)) ∂(ν.convolutionPower k)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlin ▸ le_self_add)
    rw [← ENNReal.toReal_ofReal (show 0 ≤ expSmooth r t from setIntegral_nonneg measurableSet_Iic
        fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hr_nn u)), hlin,
      ENNReal.toReal_add hsum_ne (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrem_bd N)),
      ENNReal.toReal_sum fun k hk ↦
        ne_top_of_le_ne_top hsum_ne (Finset.single_le_sum (fun _ _ ↦ bot_le) hk)]
    exact congr_arg (· + _) <| Finset.sum_congr rfl fun k _ ↦
      (integral_eq_lintegral_of_nonneg_ae (f := fun z ↦ expSmooth g (t - z))
        (ae_of_all _ fun _ ↦ hgHat_nn _)
        (hgHat_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).symm
  have hrem0 : Tendsto (fun N ↦ (rem N).toReal) atTop (𝓝 0) := squeeze_zero
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun N ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrem_bd N)).trans_eq <|
      ENNReal.toReal_ofReal (mul_nonneg hI_nn (mul_nonneg hCs_nn (pow_nonneg hρ_nn N))))
    (by simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul C_s).const_mul I)
  exact tendsto_nhds_unique
    (((by simpa only [sub_zero] using (tendsto_const_nhds (x := expSmooth r t)).sub hrem0 :
      Tendsto (fun N ↦ expSmooth r t - (rem N).toReal) atTop (𝓝 (expSmooth r t))).congr
      fun N ↦ by linarith [hN_eq N]))
    (summable_integral_sub_convolutionPower ν
      (kestenTiltedLaw_garchFactor_absolutelyContinuous (α := α) hα₁ hβ₁ (hξ_meas 0) hξ_ac)
      (integrable_id_kestenTiltedLaw hA₀_m hA₀_pos
        (integrable_rpow_mul_log hA₀_m hA₀_pos hlog_int hA_int hα.1.le hα.2))
      (integral_id_kestenTiltedLaw_pos hA₀_m hA₀_pos hlog_int hlog_neg hA_int hα hα_eq)
      hgHat_m hgHat_bdd hgHat_int t).hasSum.tendsto_sum_nat

/-- **Kesten–Goldie scaled log-tail limit**:
`garchTailScaled α₀ α₁ β₁ α ξ P t → (∫ x, x ∂ν)⁻¹ * ∫ u, g u` as `t → +∞`. -/
theorem tendsto_garchTailScaled_atTop :
    Tendsto (garchTailScaled α₀ α₁ β₁ α ξ P) atTop
      (𝓝 ((∫ x, x ∂(kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α))⁻¹ *
        ∫ u : ℝ, garchGoldieRemainder α₀ α₁ β₁ α ξ P u ∂volume)) := by
  have := hξ_ind.isProbabilityMeasure; have hA₀_m := measurable_garchFactor α₁ β₁ hξ_meas 0
  have hA₀_pos := garchFactor_pos hα₁.le hβ₁ ξ 0
  let ν := kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α
  have hν_prob := isProbabilityMeasure_kestenTiltedLaw hA₀_m hA₀_pos
    (integrable_rpow_of_mem_Icc hA₀_m (fun ω ↦ (hA₀_pos ω).le) hA_int ⟨hα.1.le, hα.2.le⟩) hα_eq
  obtain ⟨hgHat_m, _, hgHat_bdd, hgHat_int, hgHat_integral, hgHat_lim⟩ := expSmooth_props
    (measurable_garchGoldieRemainder α₀ α₁ β₁ α ξ)
    (garchGoldieRemainder_nonneg (α := α) hα₀ hα₁.le hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg)
    (integrable_garchGoldieRemainder hα₀ hα₁.le hβ₁ hξ_meas hξ_ind hξ_id
      hlog_int hlog_neg hA_int hα hα_eq)
  refine exp_smooth_tauberian hα.1 (fun u₁ u₂ hu ↦ ?_)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (integrableOn_exp_garchTailScaled hα.1 α₀ α₁ β₁ ξ P) <| by
    rw [← hgHat_integral]
    exact (tendsto_twoSidedRenewal_tsum_integral ν
      (kestenTiltedLaw_garchFactor_absolutelyContinuous (α := α) hα₁ hβ₁ (hξ_meas 0) hξ_ac)
      (integrable_id_kestenTiltedLaw hA₀_m hA₀_pos
        (integrable_rpow_mul_log hA₀_m hA₀_pos hlog_int hA_int hα.1.le hα.2))
      (integral_id_kestenTiltedLaw_pos hA₀_m hA₀_pos hlog_int hlog_neg hA_int hα hα_eq)
      hgHat_m hgHat_bdd hgHat_int hgHat_lim).congr fun t ↦
        (expSmooth_garchTailScaled_eq_tsum hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hξ_ac
          hlog_int hlog_neg hA_int hα hα_eq t).symm
  have hrew (u : ℝ) : Real.exp (-(α * u)) * garchTailScaled α₀ α₁ β₁ α ξ P u =
      P.real {ω | Real.exp u < garchSqSeries α₀ α₁ β₁ ξ 0 ω} := by
    rw [garchTailScaled_def, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  dsimp only; rw [hrew u₁, hrew u₂]
  exact measureReal_mono fun _ hω ↦ lt_of_le_of_lt (Real.exp_le_exp.mpr hu) hω

/-- **Kesten (1973) / Goldie (1991, Theorem 4.1) perpetuity tail asymptotics for the squared
GARCH(1,1) volatility `garchSqSeries`**: there exists `c > 0` such that
`x ^ α * P.real {ω | x < garchSqSeries α₀ α₁ β₁ ξ 0 ω} → c` as `x → +∞`. -/
theorem tendsto_rpow_mul_tail_garchSqSeries :
    ∃ c > 0, Tendsto
      (fun x : ℝ ↦ x ^ α * P.real {ω | x < garchSqSeries α₀ α₁ β₁ ξ 0 ω}) atTop (𝓝 c) :=
  have := hξ_ind.isProbabilityMeasure
  ⟨(∫ x, x ∂(kestenTiltedLaw (garchFactor α₁ β₁ ξ 0) P α))⁻¹ *
      ∫ u : ℝ, garchGoldieRemainder α₀ α₁ β₁ α ξ P u ∂volume,
    mul_pos (inv_pos.mpr (integral_id_kestenTiltedLaw_pos (measurable_garchFactor α₁ β₁ hξ_meas 0)
        (garchFactor_pos hα₁.le hβ₁ ξ 0) hlog_int hlog_neg hA_int hα hα_eq))
      (integral_garchGoldieRemainder_pos hα₀ hα₁.le hβ₁ hξ_meas hξ_ind hξ_id hlog_int hlog_neg
        hA_int hα hα_eq),
    ((tendsto_garchTailScaled_atTop hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hξ_ac
      hlog_int hlog_neg hA_int hα hα_eq).comp Real.tendsto_log_atTop).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          dsimp only [Function.comp_apply, garchTailScaled]
          rw [mul_comm α (Real.log x), ← Real.rpow_def_of_pos hx, Real.exp_log hx])⟩

/-- **Kesten (1973) / Goldie (1991, Theorem 4.1) tail asymptotics for GARCH(1,1) volatility
`garchVol`**: there exists `c > 0` such that
`x ^ (2 * α) * P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω} → c` as `x → +∞`. -/
theorem tendsto_rpow_mul_tail_garchVol :
    ∃ c > 0, Tendsto
      (fun x : ℝ ↦ x ^ (2 * α) * P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω}) atTop (𝓝 c) :=
  let ⟨c, hc, hlim⟩ := tendsto_rpow_mul_tail_garchSqSeries hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id
    hξ_ac hlog_int hlog_neg hA_int hα hα_eq
  ⟨c, hc, tendsto_rpow_mul_tail_garchVol_of_sq hα₀.le hα₁.le hβ₁.le hlim⟩

/-- **Regular variation of the GARCH(1,1) volatility tail**: under the Kesten–Goldie conditions,
`x ↦ P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω}` is regularly varying of index `-(2 * α)`. -/
theorem isRegularlyVarying_garchVol_tail :
    Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω}) (-(2 * α)) := by
  obtain ⟨c, hc, hlim⟩ := tendsto_rpow_mul_tail_garchVol hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id
    hξ_ac hlog_int hlog_neg hA_int hα hα_eq
  rw [Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul, neg_neg]
  exact Asymptotics.IsSlowlyVarying.of_tendsto_nhds hc hlim

end KestenTailAsymptotics

/-- Bundled Kesten–Goldie perpetuity tail theorem starting from `1 < E[A₀ ^ κ₀]`:
produces the unique Kesten exponent `α ∈ (0, κ₀)` together with `c > 0` yielding both power-law
tail limits and `-(2 * α)`-regular variation of `garchVol`. -/
theorem exists_kestenExponent_tail_garchVol {P : Measure Ω} {α₀ α₁ β₁ κ₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hκ₀ : 0 < κ₀) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (hξ_ac : P.map (ξ 0) ≪ volume)
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_gt : 1 < ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀ ∂P) :
    ∃ α ∈ Set.Ioo 0 κ₀, kestenMomentFun (garchFactor α₁ β₁ ξ 0) P α = 1 ∧
      (∃ c > 0,
        Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < garchSqSeries α₀ α₁ β₁ ξ 0 ω})
          atTop (𝓝 c) ∧
        Tendsto (fun x : ℝ ↦ x ^ (2 * α) * P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω})
          atTop (𝓝 c)) ∧
      Asymptotics.IsRegularlyVarying
        (fun x : ℝ ↦ P.real {ω | x < garchVol α₀ α₁ β₁ ξ 0 ω}) (-(2 * α)) := by
  have := hξ_ind.isProbabilityMeasure
  obtain ⟨α, ⟨hα, hα_eq⟩, _⟩ := existsUnique_kestenExponent
    (measurable_garchFactor α₁ β₁ hξ_meas 0) (garchFactor_pos hα₁.le hβ₁ ξ 0)
    hlog_int hlog_neg hκ₀ hA_int hA_gt
  obtain ⟨c, hc, hsq_lim⟩ := tendsto_rpow_mul_tail_garchSqSeries hα₀ hα₁ hβ₁ hξ_meas hξ_ind
    hξ_id hξ_ac hlog_int hlog_neg hA_int hα hα_eq
  exact ⟨α, hα, hα_eq,
    ⟨c, hc, hsq_lim, tendsto_rpow_mul_tail_garchVol_of_sq hα₀.le hα₁.le hβ₁.le hsq_lim⟩,
    isRegularlyVarying_garchVol_tail hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hξ_ac
      hlog_int hlog_neg hA_int hα hα_eq⟩

/-! ### 5. Non-Vacuity Witness on Exponential Innovations -/

/-- Non-vacuity witness: on `ℤ → ℝ` with i.i.d. unit exponential `Exp(1)` innovations, the
$\mathrm{GARCH}(1,1)$ model with `α₀ = 1`, `α₁ = 1/4`, `β₁ = 1/4` satisfies all Kesten–Goldie
hypotheses at `κ₀ = 2`, yielding a Kesten exponent `α ∈ (1, 2)` and `c > 0` with power-law tail
asymptotics and `-(2 * α)`-regular variation for `garchVol`. -/
theorem exists_kestenGoldie_garchVol_witness :
    ∃ (P : Measure (ℤ → ℝ)), IsProbabilityMeasure P ∧
      iIndepFun (fun (u : ℤ) (ω : ℤ → ℝ) ↦ ω u) P ∧
      (∀ u w : ℤ, IdentDistrib (fun ω : ℤ → ℝ ↦ ω u) (fun ω : ℤ → ℝ ↦ ω w) P P) ∧
      P.map (fun ω : ℤ → ℝ ↦ ω 0) ≪ volume ∧
      ∃ α ∈ Set.Ioo (1 : ℝ) 2,
        kestenMomentFun (garchFactor (1 / 4) (1 / 4) (fun u ω ↦ ω u) 0) P α = 1 ∧
        (∃ c > 0,
          Tendsto (fun x : ℝ ↦ x ^ α *
              P.real {ω | x < garchSqSeries 1 (1 / 4) (1 / 4) (fun u ω ↦ ω u) 0 ω})
            atTop (𝓝 c) ∧
          Tendsto (fun x : ℝ ↦ x ^ (2 * α) *
              P.real {ω | x < garchVol 1 (1 / 4) (1 / 4) (fun u ω ↦ ω u) 0 ω})
            atTop (𝓝 c)) ∧
        Asymptotics.IsRegularlyVarying
          (fun x : ℝ ↦ P.real {ω | x < garchVol 1 (1 / 4) (1 / 4) (fun u ω ↦ ω u) 0 ω})
          (-(2 * α)) := by
  let μ : Measure ℝ := expMeasure 1
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have hμ_ac : μ ≪ volume := by
    dsimp only [μ]; rw [expMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  let P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ μ)
  let ξ (u : ℤ) (ω : ℤ → ℝ) : ℝ := ω u; let gA (u : ℝ) : ℝ := (1 / 4 : ℝ) * u ^ 2 + 1 / 4
  have hξ_m : ∀ u, Measurable (ξ u) := measurable_pi_apply
  have hξ_ind : iIndepFun ξ P := iIndepFun_eval_infinitePi (fun _ : ℤ ↦ μ)
  have hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P := Measure.identDistrib_eval_infinitePi μ
  have hmap0 : P.map (ξ 0) = μ := Measure.infinitePi_map_eval (fun _ : ℤ ↦ μ) 0
  have hpow2 := integrable_pow_expMeasure zero_lt_one 2
  have hpow4 := integrable_pow_expMeasure zero_lt_one 4
  have hgA_m : Measurable gA := by unfold gA; fun_prop
  have hpull {f : ℝ → ℝ} (hm : Measurable f) (hi : Integrable f μ) :
      Integrable (fun ω ↦ f (ξ 0 ω)) P ∧ ∫ ω, f (ξ 0 ω) ∂P = ∫ x, f x ∂μ :=
    ⟨(integrable_map_measure hm.aestronglyMeasurable (hξ_m 0).aemeasurable).mp (hmap0.symm ▸ hi),
      by rw [← integral_map (hξ_m 0).aemeasurable hm.aestronglyMeasurable, hmap0]⟩
  have hgA_p := hpull hgA_m ((hpow2.const_mul (1 / 4)).add (integrable_const _))
  have hgA_int : Integrable (garchFactor (1 / 4) (1 / 4) ξ 0) P := hgA_p.1
  have hgA_val : ∫ ω, garchFactor (1 / 4) (1 / 4) ξ 0 ω ∂P = 3 / 4 := by
    rw [show ∫ ω, garchFactor (1 / 4) (1 / 4) ξ 0 ω ∂P = ∫ ω, gA (ξ 0 ω) ∂P from rfl, hgA_p.2,
      show ∫ x, gA x ∂μ = ∫ x, (1 / 4 : ℝ) * x ^ 2 + 1 / 4 ∂μ from rfl,
      integral_add (hpow2.const_mul (1 / 4)) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_pow_expMeasure zero_lt_one 2]
    norm_num [Nat.factorial]
  have hlog_int : Integrable (fun ω ↦ Real.log (garchFactor (1 / 4) (1 / 4) ξ 0 ω)) P :=
    ((integrable_const |Real.log (1 / 4 : ℝ)|).add hgA_int).mono'
      (measurable_garchFactor (1 / 4) (1 / 4) hξ_m 0).log.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        have hge : (1 / 4 : ℝ) ≤ garchFactor (1 / 4) (1 / 4) ξ 0 ω :=
          garchFactor_ge (by norm_num) ξ 0 ω
        rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
        exact ⟨by linarith [Real.log_le_log (by norm_num) hge, neg_abs_le (Real.log (1 / 4 : ℝ))],
          by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hge),
            abs_nonneg (Real.log (1 / 4 : ℝ))]⟩)
  have hlog_neg : ∫ ω, Real.log (garchFactor (1 / 4) (1 / 4) ξ 0 ω) ∂P < 0 := by
    have hle := integral_mono hlog_int (hgA_int.sub (integrable_const (1 : ℝ))) fun ω ↦
      Real.log_le_sub_one_of_pos (garchFactor_pos (by norm_num) (by norm_num) ξ 0 ω)
    dsimp only [Pi.sub_apply] at hle
    rw [integral_sub hgA_int (integrable_const 1), integral_const, probReal_univ, one_smul,
      hgA_val] at hle; linarith
  have hgA2_eq : (fun u : ℝ ↦ (gA u) ^ (2 : ℝ)) =
      fun u ↦ ((1 / 16 : ℝ) * u ^ 4 + (1 / 8 : ℝ) * u ^ 2) + (1 / 16 : ℝ) := by
    ext u; dsimp only [gA]; rw [Real.rpow_two]; ring
  have h42 : Integrable (fun u : ℝ ↦ (1 / 16 : ℝ) * u ^ 4 + (1 / 8 : ℝ) * u ^ 2) μ :=
    (hpow4.const_mul (1 / 16)).add (hpow2.const_mul (1 / 8))
  have hA2_p := hpull (hgA_m.pow_const (2 : ℝ)) (hgA2_eq.symm ▸ h42.add (integrable_const _))
  have hA2_gt : 1 < ∫ ω, (garchFactor (1 / 4) (1 / 4) ξ 0 ω) ^ (2 : ℝ) ∂P := by
    rw [show ∫ ω, (garchFactor (1 / 4) (1 / 4) ξ 0 ω) ^ (2 : ℝ) ∂P = ∫ ω, (gA (ξ 0 ω)) ^ (2 : ℝ) ∂P
      from rfl, hA2_p.2, hgA2_eq, integral_add h42 (integrable_const _),
      integral_add (hpow4.const_mul _) (hpow2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_pow_expMeasure zero_lt_one 4,
      integral_pow_expMeasure zero_lt_one 2]; norm_num [Nat.factorial]
  obtain ⟨α, hα, hα_eq, htail, hrv⟩ := exists_kestenExponent_tail_garchVol (α₀ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2) hξ_m hξ_ind hξ_id (hmap0.symm ▸ hμ_ac)
    hlog_int hlog_neg hA2_p.1 hA2_gt
  exact ⟨P, inferInstance, hξ_ind, hξ_id, hmap0.symm ▸ hμ_ac, α,
    ⟨one_lt_kestenExponent_of_integral_lt_one (measurable_garchFactor (1 / 4) (1 / 4) hξ_m 0)
        (garchFactor_pos (by norm_num) (by norm_num) ξ 0) hlog_int hlog_neg (by norm_num) hA2_p.1
        hα hα_eq (by norm_num) (by linarith [hgA_val]), hα.2⟩, hα_eq, htail, hrv⟩

end ProbabilityTheory
