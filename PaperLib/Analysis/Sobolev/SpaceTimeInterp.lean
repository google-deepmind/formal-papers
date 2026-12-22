module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Cazenave--Lions Space--Time Interpolation

Proves the space--time interpolation inequality of Cazenave and Lions (1984) on a finite measure
space `(Ω, μ)`: if `1 < α, β, γ, δ` with `δ ≤ β`, `γ' = γ / (γ - 1)`, and
`0 < lam < (α + γ') * β * δ / (γ' * β + α * δ)`, then a space--time function
`v ∈ L^α([t₀, t₀ + 1]; L^β(μ))` whose time derivative `dv` lies in `L^γ([t₀, t₀ + 1]; L^δ(μ))`
(via the fundamental theorem of calculus for `μ`-a.e. `x`) belongs to `L^lam(μ)` at every
`t ∈ [t₀, t₀ + 1]` with the uniform homogeneous estimate
`‖v t‖_{L^lam(μ)} ≤ C * (‖v‖_{L^α L^β} + ‖dv‖_{L^γ L^δ})`, where `C > 0` depends only on
`(α, β, γ, δ, lam, μ(Ω))` and is independent of `t₀`, `v`, and `dv`. When `1 ≤ lam`, the curve
`t ↦ v t` is continuous on `[t₀, t₀ + 1]` into the Banach space `Lp ℝ (ENNReal.ofReal lam) μ`.

The proof decomposes `v t` via a one-sided Steklov time average of width `h ∈ (0, 1 / 2]` into an
`L^β` piece and an `L^δ` remainder, bounds each piece by Minkowski's integral inequality
(`TauCeti.lintegral_Lp_lintegral_le`) and Hölder's inequality in time, optimizes `h` level by
level in Chebyshev--Markov tail bounds, and integrates via the layer-cake formula
(`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`).

We also provide the inhomogeneous `+ 1` integral bound, a specialization to Euclidean balls
`Metric.ball 0 R ⊆ EuclideanSpace ℝ (Fin N)`, a classical-derivative FTC bridge, a nontrivial
positive witness, and two sharpness counterexamples showing (1) failure of the un-normalized
integral inequality without the `+ 1` (or `1 / α, 1 / γ` roots) as `v → 0`, and (2) failure of
the exponent range `β < lam < cazenaveLionsExponent α β γ δ < δ` when `β < δ`.

## Main declarations

* `MeasureTheory.cazenaveLionsExponent`, `MeasureTheory.cazenaveLionsExponent_def`,
  `MeasureTheory.cazenaveLionsExponent_pos`, `MeasureTheory.cazenaveLionsExponent_le_max`,
  `MeasureTheory.min_le_cazenaveLionsExponent`, `MeasureTheory.cazenaveLionsExponent_le_of_le`,
  `MeasureTheory.cazenaveLionsExponent_of_gamma_two_delta_two`:
  critical Cazenave--Lions exponent and its algebraic properties.
* `MeasureTheory.exists_cazenaveLions_bound`:
  main uniform `L^lam(μ)` estimate across `[t₀, t₀ + 1]` for `δ ≤ β` and
  `0 < lam < cazenaveLionsExponent α β γ δ`.
* `MeasureTheory.tendsto_eLpNorm_sub_of_cazenaveLions`,
  `MeasureTheory.continuousOn_toLp_of_cazenaveLions`:
  time continuity in `L^lam(μ)` and in `Lp ℝ (ENNReal.ofReal lam) μ` for `1 ≤ lam`.
* `MeasureTheory.exists_cazenaveLions_integral_add_one_bound`:
  inhomogeneous integral corollary with `C * (1 + ∫ (‖v τ‖_β^α + ‖dv τ‖_δ^γ))`.
* `MeasureTheory.exists_cazenaveLions_bound_ball`:
  Euclidean ball specialization on `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R`.
* `MeasureTheory.ftc_of_hasDerivAt_continuousOn`:
  classical-derivative bridge producing the a.e. FTC hypothesis.
* `MeasureTheory.cazenaveLions_nonvacuous_witness`,
  `MeasureTheory.not_cazenaveLions_without_add_one`,
  `MeasureTheory.not_cazenaveLions_of_lt_delta`:
  non-vacuity witness and sharpness counterexamples.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Interval

namespace MeasureTheory

/-! ### Critical Cazenave--Lions Exponent -/

section Exponent

/-- The critical Cazenave--Lions space--time interpolation exponent
`(α + γ') * β * δ / (γ' * β + α * δ)`, where `γ' = γ / (γ - 1)` is the Hölder conjugate
of `γ`. -/
@[expose] def cazenaveLionsExponent (α β γ δ : ℝ) : ℝ :=
  let γ' := γ / (γ - 1)
  (α + γ') * β * δ / (γ' * β + α * δ)

/-- Definitional unfolding of `MeasureTheory.cazenaveLionsExponent`. -/
theorem cazenaveLionsExponent_def (α β γ δ : ℝ) :
    cazenaveLionsExponent α β γ δ =
      (α + γ / (γ - 1)) * β * δ / ((γ / (γ - 1)) * β + α * δ) := rfl

/-- Positivity of `cazenaveLionsExponent` for `α, β, δ > 0` and `γ > 1`. -/
theorem cazenaveLionsExponent_pos {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 1 < γ) (hδ : 0 < δ) : 0 < cazenaveLionsExponent α β γ δ := by
  rw [cazenaveLionsExponent_def]
  have hγ' : 0 < γ / (γ - 1) := div_pos (by linarith) (by linarith)
  positivity

/-- The Cazenave--Lions exponent is bounded below by `min β δ`. -/
theorem min_le_cazenaveLionsExponent {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 1 < γ) (hδ : 0 < δ) : min β δ ≤ cazenaveLionsExponent α β γ δ := by
  rw [cazenaveLionsExponent_def]
  set γ' := γ / (γ - 1)
  have hγ' : 0 < γ' := div_pos (by linarith) (by linarith)
  have hden : 0 < γ' * β + α * δ := by positivity
  rw [le_div_iff₀ hden]
  rcases le_total β δ with h | h
  · rw [min_eq_left h]
    have hdiff : 0 ≤ γ' * β * (δ - β) := mul_nonneg (mul_nonneg hγ'.le hβ.le) (sub_nonneg.2 h)
    linarith
  · rw [min_eq_right h]
    have hdiff : 0 ≤ α * δ * (β - δ) := mul_nonneg (mul_nonneg hα.le hδ.le) (sub_nonneg.2 h)
    linarith

/-- The Cazenave--Lions exponent is bounded above by `max β δ`. -/
theorem cazenaveLionsExponent_le_max {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 1 < γ) (hδ : 0 < δ) : cazenaveLionsExponent α β γ δ ≤ max β δ := by
  rw [cazenaveLionsExponent_def]
  set γ' := γ / (γ - 1)
  have hγ' : 0 < γ' := div_pos (by linarith) (by linarith)
  have hden : 0 < γ' * β + α * δ := by positivity
  rw [div_le_iff₀ hden]
  rcases le_total β δ with h | h
  · rw [max_eq_right h]
    have hdiff : 0 ≤ α * δ * (δ - β) := mul_nonneg (mul_nonneg hα.le hδ.le) (sub_nonneg.2 h)
    linarith
  · rw [max_eq_left h]
    have hdiff : 0 ≤ γ' * β * (β - δ) := mul_nonneg (mul_nonneg hγ'.le hβ.le) (sub_nonneg.2 h)
    linarith

/-- When `δ ≤ β`, the Cazenave--Lions exponent satisfies `cazenaveLionsExponent α β γ δ ≤ β`. -/
theorem cazenaveLionsExponent_le_of_le {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 1 < γ) (hδ : 0 < δ) (hδβ : δ ≤ β) :
    cazenaveLionsExponent α β γ δ ≤ β := by
  simpa [max_eq_left hδβ] using cazenaveLionsExponent_le_max hα hβ hγ hδ

/-- Strict upper bound when `δ < β`: `cazenaveLionsExponent α β γ δ < β`. -/
theorem cazenaveLionsExponent_lt_of_lt {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 1 < γ) (hδ : 0 < δ) (hδβ : δ < β) :
    cazenaveLionsExponent α β γ δ < β := by
  rw [cazenaveLionsExponent_def]
  set γ' := γ / (γ - 1)
  have hγ' : 0 < γ' := div_pos (by linarith) (by linarith)
  have hden : 0 < γ' * β + α * δ := by positivity
  rw [div_lt_iff₀ hden]
  have hdiff : 0 < γ' * β * (β - δ) := mul_pos (mul_pos hγ' hβ) (sub_pos.2 hδβ)
  linarith

/-- Strict lower bound when `β < δ`: `β < cazenaveLionsExponent α β γ δ`. -/
theorem lt_cazenaveLionsExponent_of_lt {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 1 < γ) (hδ : 0 < δ) (hβδ : β < δ) :
    β < cazenaveLionsExponent α β γ δ := by
  rw [cazenaveLionsExponent_def]
  set γ' := γ / (γ - 1)
  have hγ' : 0 < γ' := div_pos (by linarith) (by linarith)
  have hden : 0 < γ' * β + α * δ := by positivity
  rw [lt_div_iff₀ hden]
  have hdiff : 0 < γ' * β * (δ - β) := mul_pos (mul_pos hγ' hβ) (sub_pos.2 hβδ)
  linarith

/-- Explicit formula when `γ = 2`, `δ = 2`, and `α = q * β`:
`cazenaveLionsExponent (q * β) β 2 2 = β - (β - 2) / (q + 1)`. -/
theorem cazenaveLionsExponent_of_gamma_two_delta_two {q β : ℝ} (hq : q + 1 ≠ 0) (hβ : β ≠ 0) :
    cazenaveLionsExponent (q * β) β 2 2 = β - (β - 2) / (q + 1) := by
  rw [cazenaveLionsExponent_def]
  have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [h2]
  have hden : 2 * β + q * β * 2 ≠ 0 := by
    have : 2 * β + q * β * 2 = 2 * β * (q + 1) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hβ) hq
  rw [eq_sub_iff_add_eq, div_add_div _ _ hden hq, div_eq_iff (mul_ne_zero hden hq)]
  ring

end Exponent

/-! ### Private Helpers: Steklov Decomposition, Minkowski/Hölder Bounds, and Layer-Cake -/

section Helpers

/-- Hölder inequality on a subinterval `I` of length `h > 0` for a nonnegative `ℝ≥0∞` function:
`∫⁻ τ in I, g τ ≤ (volume I) ^ (1 / p') * (∫⁻ τ in I, g τ ^ p) ^ (1 / p)`. -/
private lemma setLIntegral_le_rpow_mul_rpow {g : ℝ → ℝ≥0∞} {s : Set ℝ}
    (hg : AEMeasurable g (volume.restrict s)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ τ in s, g τ ≤
      (volume s) ^ (1 - 1 / p) * (∫⁻ τ in s, g τ ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  have h1 : 1 / p.conjExponent = 1 - 1 / p := by
    have hinv := hpq.inv_add_inv_eq_one
    linarith [one_div p, one_div p.conjExponent]
  calc ∫⁻ τ in s, g τ = ∫⁻ τ in s, g τ * 1 := by simp
    _ ≤ (∫⁻ τ in s, g τ ^ p) ^ (1 / p) *
          (∫⁻ _ in s, (1 : ℝ≥0∞) ^ p.conjExponent) ^ (1 / p.conjExponent) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hpq hg aemeasurable_const
    _ = (volume s) ^ (1 - 1 / p) * (∫⁻ τ in s, g τ ^ p) ^ (1 / p) := by
        simp [h1, mul_comm]

/-- Relating `(∫⁻ τ in s, eLpNorm (f τ) (ofReal r) μ ^ p).toReal` to the Bochner integral
`∫ τ in s, (eLpNorm (f τ) (ofReal r) μ).toReal ^ p`. -/
private lemma lintegral_eLpNorm_rpow_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℝ → Ω → ℝ} {s : Set ℝ} {p r : ℝ} (hp : 0 < p)
    (hmem : ∀ᵐ τ ∂volume.restrict s, MemLp (f τ) (ENNReal.ofReal r) μ)
    (hint : IntegrableOn (fun τ ↦ (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p) s volume) :
    ∫⁻ τ in s, eLpNorm (f τ) (ENNReal.ofReal r) μ ^ p =
      ENNReal.ofReal (∫ τ in s, (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p) := by
  have hnn : 0 ≤ᵐ[volume.restrict s]
      fun τ ↦ (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p :=
    .of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine lintegral_congr_ae ?_
  filter_upwards [hmem] with τ hτ
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ENNReal.ofReal_toReal hτ.eLpNorm_ne_top]

/-- Minkowski's integral inequality applied to `x ↦ ∫⁻ τ in J, ‖f τ x‖ₑ` in `L^r(μ)` for `1 < r`,
combined with Hölder's inequality over the interval `J ⊆ s` of length `h > 0`. -/
private lemma lintegral_rpow_setLIntegral_enorm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℝ → Ω → ℝ} {s J : Set ℝ}
    (hJsub : J ⊆ s)
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict s).prod μ))
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hmem : ∀ᵐ τ ∂volume.restrict s, MemLp (f τ) (ENNReal.ofReal r) μ)
    (hint : IntegrableOn (fun τ ↦ (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p) s volume) :
    (∫⁻ x, (∫⁻ τ in J, ‖f τ x‖ₑ) ^ r ∂μ) ^ (1 / r) ≤
      (volume J) ^ (1 - 1 / p) *
        ENNReal.ofReal
          ((∫ τ in s, (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_ne_zero : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hr_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  -- Joint a.e. measurability of `(x, τ) ↦ ‖f τ x‖ₑ` on `μ.prod (volume.restrict J)`.
  have hfJ : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict J).prod μ) :=
    hf.mono_measure (Measure.prod_mono (Measure.restrict_mono hJsub le_rfl) le_rfl)
  have hf_swap : AEMeasurable (Function.uncurry (fun x τ ↦ ‖f τ x‖ₑ))
      (μ.prod (volume.restrict J)) :=
    hfJ.eNorm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := volume.restrict J)).quasiMeasurePreserving
  -- Minkowski's integral inequality in `ℝ≥0∞`.
  have hmink : (∫⁻ x, (∫⁻ τ in J, ‖f τ x‖ₑ) ^ r ∂μ) ^ (1 / r) ≤
      ∫⁻ τ in J, (∫⁻ x, ‖f τ x‖ₑ ^ r ∂μ) ^ (1 / r) :=
    TauCeti.lintegral_Lp_lintegral_le (μ := μ) (ν := volume.restrict J)
      (f := fun x τ ↦ ‖f τ x‖ₑ) hf_swap hr.le
  -- Identify `(∫⁻ x, ‖f τ x‖ₑ ^ r ∂μ) ^ (1 / r) = eLpNorm (f τ) (ofReal r) μ` for a.e. `τ ∈ J`.
  have hmemJ : ∀ᵐ τ ∂volume.restrict J, MemLp (f τ) (ENNReal.ofReal r) μ :=
    ae_restrict_of_ae_restrict_of_subset hJsub hmem
  have hslice_eq : (fun τ ↦ (∫⁻ x, ‖f τ x‖ₑ ^ r ∂μ) ^ (1 / r)) =ᵐ[volume.restrict J]
      fun τ ↦ eLpNorm (f τ) (ENNReal.ofReal r) μ := by
    filter_upwards [hmemJ] with τ hτ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top hτ.aestronglyMeasurable,
      hr_toReal]
  have hmeas_norm : AEMeasurable (fun τ ↦ eLpNorm (f τ) (ENNReal.ofReal r) μ)
      (volume.restrict J) :=
    (((hfJ.eNorm.pow_const r).lintegral_prod_right').pow_const (1 / r)).congr hslice_eq
  -- Apply Hölder in `τ ∈ J`, monotonicity `J ⊆ s`, and rewrite as Bochner integral.
  have hI_nonneg : 0 ≤ ∫ τ in s, (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  calc (∫⁻ x, (∫⁻ τ in J, ‖f τ x‖ₑ) ^ r ∂μ) ^ (1 / r)
      ≤ ∫⁻ τ in J, (∫⁻ x, ‖f τ x‖ₑ ^ r ∂μ) ^ (1 / r) := hmink
    _ = ∫⁻ τ in J, eLpNorm (f τ) (ENNReal.ofReal r) μ := lintegral_congr_ae hslice_eq
    _ ≤ (volume J) ^ (1 - 1 / p) *
          (∫⁻ τ in J, eLpNorm (f τ) (ENNReal.ofReal r) μ ^ p) ^ (1 / p) :=
        setLIntegral_le_rpow_mul_rpow hmeas_norm hp
    _ ≤ (volume J) ^ (1 - 1 / p) *
          (∫⁻ τ in s, eLpNorm (f τ) (ENNReal.ofReal r) μ ^ p) ^ (1 / p) := by
        gcongr
    _ = (volume J) ^ (1 - 1 / p) *
          ENNReal.ofReal
            ((∫ τ in s, (eLpNorm (f τ) (ENNReal.ofReal r) μ).toReal ^ p) ^ (1 / p)) := by
        rw [lintegral_eLpNorm_rpow_eq_ofReal_integral hp0 hmem hint,
          ENNReal.ofReal_rpow_of_nonneg hI_nonneg (one_div_nonneg.2 hp0.le)]

/-- Bounding the `ℝ≥0∞`-norm of an interval integral by the Lebesgue integral over an enclosing
closed interval `Icc a b`. -/
private lemma enorm_intervalIntegral_le_setLIntegral {f : ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    ‖∫ s in t₁..t₂, f s‖ₑ ≤ ∫⁻ s in Icc a b, ‖f s‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs]
  have h1 : |∫ s in t₁..t₂, f s| ≤ ∫ s in Ι t₁ t₂, |f s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm_uIoc
        (a := t₁) (b := t₂) (f := f) (μ := volume)
  have hsub : Ι t₁ t₂ ⊆ Icc a b := by
    intro s hs
    rw [mem_uIoc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ht₁.1.trans h1.le, h2.trans ht₂.2⟩
    · exact ⟨ht₂.1.trans h1.le, h2.trans ht₁.2⟩
  have h2 : ENNReal.ofReal |∫ s in t₁..t₂, f s| ≤ ENNReal.ofReal (∫ s in Ι t₁ t₂, |f s|) :=
    ENNReal.ofReal_le_ofReal h1
  have h3 : ENNReal.ofReal (∫ s in Ι t₁ t₂, |f s|) ≤ ∫⁻ s in Ι t₁ t₂, ‖f s‖ₑ := by
    have h4 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Ι t₁ t₂)) (fun s ↦ |f s|)
    have hnn : 0 ≤ ∫ s in Ι t₁ t₂, |f s| := integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn] at h4
    simpa only [Real.eNorm_eq_ofReal_abs, abs_abs] using h4
  exact (h2.trans h3).trans (lintegral_mono_set hsub)

/-- Pointwise Steklov bound on a subinterval `J = Icc a b ⊆ Icc t₀ (t₀ + 1)` containing `t`
of length `h = b - a > 0`: for a.e. `x`,
`‖v t x‖ₑ ≤ ENNReal.ofReal h⁻¹ * ∫⁻ τ in J, ‖v τ x‖ₑ + ∫⁻ s in J, ‖dv s x‖ₑ`. -/
private lemma ae_enorm_le_steklov_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {t₀ t a b : ℝ} {v dv : ℝ → Ω → ℝ}
    (htJ : t ∈ Icc a b) (hJsub : Icc a b ⊆ Icc t₀ (t₀ + 1)) (hab : a < b)
    (hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ dv s x) volume t₀ (t₀ + 1) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        v t₂ x - v t₁ x = ∫ s in t₁..t₂, dv s x) :
    ∀ᵐ x ∂μ, ‖v t x‖ₑ ≤
      ENNReal.ofReal ((b - a)⁻¹) * (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) +
        ∫⁻ s in Icc a b, ‖dv s x‖ₑ := by
  have hlen : 0 < b - a := sub_pos.2 hab
  have hvol : volume (Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  filter_upwards [hftc] with x ⟨_, hdiff⟩
  have hpt : ∀ τ ∈ Icc a b, ‖v t x‖ₑ ≤ ‖v τ x‖ₑ + ∫⁻ s in Icc a b, ‖dv s x‖ₑ := by
    intro τ hτ
    have hv_eq : v t x = v τ x + ∫ s in τ..t, dv s x := by
      have := hdiff τ (hJsub hτ) t (hJsub htJ)
      linarith
    calc ‖v t x‖ₑ = ‖v τ x + ∫ s in τ..t, dv s x‖ₑ := by rw [hv_eq]
      _ ≤ ‖v τ x‖ₑ + ‖∫ s in τ..t, dv s x‖ₑ := eNorm_add_le _ _
      _ ≤ ‖v τ x‖ₑ + ∫⁻ s in Icc a b, ‖dv s x‖ₑ := by
          gcongr; exact enorm_intervalIntegral_le_setLIntegral hτ htJ
  -- Integrate `hpt` over `τ ∈ Icc a b` and divide by `b - a`.
  have hint_const : ∫⁻ _ in Icc a b, ‖v t x‖ₑ = ENNReal.ofReal (b - a) * ‖v t x‖ₑ := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol, mul_comm]
  have hint_le : ENNReal.ofReal (b - a) * ‖v t x‖ₑ ≤
      (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) +
        ENNReal.ofReal (b - a) * (∫⁻ s in Icc a b, ‖dv s x‖ₑ) := by
    calc ENNReal.ofReal (b - a) * ‖v t x‖ₑ
        = ∫⁻ _ in Icc a b, ‖v t x‖ₑ := hint_const.symm
      _ ≤ ∫⁻ τ in Icc a b, (‖v τ x‖ₑ + ∫⁻ s in Icc a b, ‖dv s x‖ₑ) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) +
            ∫⁻ _ in Icc a b, (∫⁻ s in Icc a b, ‖dv s x‖ₑ) :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) +
            ENNReal.ofReal (b - a) * (∫⁻ s in Icc a b, ‖dv s x‖ₑ) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol,
            mul_comm]
  have hmul : ENNReal.ofReal (b - a)⁻¹ * ENNReal.ofReal (b - a) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hlen.le), inv_mul_cancel₀ hlen.ne', ENNReal.ofReal_one]
  calc ‖v t x‖ₑ
      = ENNReal.ofReal (b - a)⁻¹ * (ENNReal.ofReal (b - a) * ‖v t x‖ₑ) := by
          rw [← mul_assoc, hmul, one_mul]
    _ ≤ ENNReal.ofReal (b - a)⁻¹ *
          ((∫⁻ τ in Icc a b, ‖v τ x‖ₑ) +
            ENNReal.ofReal (b - a) * (∫⁻ s in Icc a b, ‖dv s x‖ₑ)) := by gcongr
    _ = ENNReal.ofReal (b - a)⁻¹ * (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) +
          ∫⁻ s in Icc a b, ‖dv s x‖ₑ := by
          rw [mul_add, ← mul_assoc, hmul, one_mul]

/-- Tail-measure bound for `v t` at any level `s > 0` and any step `h ∈ (0, 1 / 2]`:
`μ {x | ENNReal.ofReal (2 * s) < ‖v t x‖ₑ} ≤
  ENNReal.ofReal (s ^ (-β) * h ^ (-β / α) * N₁ ^ β + s ^ (-δ) * h ^ (δ * (1 - 1 / γ)) * N₂ ^ δ)`.
-/
private lemma measure_gt_two_mul_le_of_step {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {α β γ δ : ℝ} (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ)
    {t₀ t h s : ℝ} (ht : t ∈ Icc t₀ (t₀ + 1)) (hh0 : 0 < h) (hh2 : h ≤ 1 / 2) (hs : 0 < s)
    {v dv : ℝ → Ω → ℝ}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hdv_meas : AEStronglyMeasurable (Function.uncurry dv)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x)
    (hv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ)
    (hv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume)
    (hdv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ)
    (hdv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume) :
    let N₁ := (∫ τ in Icc t₀ (t₀ + 1),
      (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) ^ (1 / α)
    let N₂ := (∫ τ in Icc t₀ (t₀ + 1),
      (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)
    μ {x | ENNReal.ofReal (2 * s) < ‖v t x‖ₑ} ≤
      ENNReal.ofReal (s ^ (-β) * h ^ (-β / α) * N₁ ^ β) +
        ENNReal.ofReal (s ^ (-δ) * h ^ (δ * (1 - 1 / γ)) * N₂ ^ δ) := by
  intro N₁ N₂
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hN₁_nn : 0 ≤ N₁ := Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α) _
  have hN₂_nn : 0 ≤ N₂ := Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg γ) _
  -- Choose `J = Icc a b ⊆ Icc t₀ (t₀ + 1)` containing `t` of length `b - a = h`.
  have hexJ : ∃ a b : ℝ, t ∈ Icc a b ∧ Icc a b ⊆ Icc t₀ (t₀ + 1) ∧ b - a = h := by
    by_cases hmid : t ≤ t₀ + 1 / 2
    · refine ⟨t, t + h, ⟨le_rfl, by linarith⟩, ?_, by ring⟩
      intro u hu; exact ⟨ht.1.trans hu.1, by linarith [hu.2, hmid, hh2]⟩
    · refine ⟨t - h, t, ⟨by linarith, le_rfl⟩, ?_, by ring⟩
      intro u hu; exact ⟨by linarith [hu.1, hmid, hh2], hu.2.trans ht.2⟩
  rcases hexJ with ⟨a, b, htJ, hJsub, hlen⟩
  have hab : a < b := by linarith
  have hvolJ : volume (Icc a b) = ENNReal.ofReal h := by rw [Real.volume_Icc, hlen]
  -- Define the `ℝ≥0∞`-valued Steklov pieces `A, B`.
  set A : Ω → ℝ≥0∞ := fun x ↦ ENNReal.ofReal h⁻¹ * ∫⁻ τ in Icc a b, ‖v τ x‖ₑ
  set B : Ω → ℝ≥0∞ := fun x ↦ ∫⁻ τ in Icc a b, ‖dv τ x‖ₑ
  have hdecomp : ∀ᵐ x ∂μ, ‖v t x‖ₑ ≤ A x + B x := by
    simpa [A, B, hlen] using ae_enorm_le_steklov_decomp htJ hJsub hab hftc
  -- Inclusion of superlevel sets up to a null set.
  have htail_sub : μ {x | ENNReal.ofReal (2 * s) < ‖v t x‖ₑ} ≤
      μ {x | ENNReal.ofReal s ≤ A x} + μ {x | ENNReal.ofReal s ≤ B x} := by
    have hle : μ {x | ENNReal.ofReal (2 * s) < ‖v t x‖ₑ} ≤
        μ ({x | ENNReal.ofReal s ≤ A x} ∪ {x | ENNReal.ofReal s ≤ B x}) := by
      refine measure_mono_ae ?_
      filter_upwards [hdecomp] with x hx hgt
      change ENNReal.ofReal (2 * s) < ‖v t x‖ₑ at hgt
      change ENNReal.ofReal s ≤ A x ∨ ENNReal.ofReal s ≤ B x
      by_contra hnot
      push Not at hnot
      have hsum : A x + B x ≤ ENNReal.ofReal s + ENNReal.ofReal s :=
        add_le_add hnot.1.le hnot.2.le
      rw [← ENNReal.ofReal_add hs.le hs.le, ← two_mul] at hsum
      exact hgt.not_ge (hx.trans hsum)
    exact hle.trans (measure_union_le _ _)
  -- Measurability of `A` and `B`.
  have hvJ : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Icc a b)).prod μ) :=
    hv_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hJsub le_rfl) le_rfl)
  have hdvJ : AEStronglyMeasurable (Function.uncurry dv) ((volume.restrict (Icc a b)).prod μ) :=
    hdv_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hJsub le_rfl) le_rfl)
  have hA_meas : AEMeasurable A μ :=
    aemeasurable_const.mul hvJ.eNorm.lintegral_prod_left'
  have hB_meas : AEMeasurable B μ :=
    hdvJ.eNorm.lintegral_prod_left'
  -- Minkowski + Hölder bounds on `∫⁻ x, A x ^ β ∂μ` and `∫⁻ x, B x ^ δ ∂μ`.
  have hA_Lp : (∫⁻ x, (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) ^ β ∂μ) ^ (1 / β) ≤
      ENNReal.ofReal h ^ (1 - 1 / α) * ENNReal.ofReal N₁ := by
    simpa [hvolJ, N₁] using lintegral_rpow_setLIntegral_enorm_le hJsub hv_meas hα hβ hv_mem hv_int
  have hB_Lp : (∫⁻ x, B x ^ δ ∂μ) ^ (1 / δ) ≤
      ENNReal.ofReal h ^ (1 - 1 / γ) * ENNReal.ofReal N₂ := by
    simpa [B, hvolJ, N₂] using lintegral_rpow_setLIntegral_enorm_le hJsub hdv_meas hγ hδ hdv_mem
      hdv_int
  have hA_int : ∫⁻ x, A x ^ β ∂μ ≤ ENNReal.ofReal (h ^ (-β / α) * N₁ ^ β) := by
    have hpow : ∫⁻ x, (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) ^ β ∂μ ≤
        (ENNReal.ofReal h ^ (1 - 1 / α) * ENNReal.ofReal N₁) ^ β := by
      have := ENNReal.rpow_le_rpow hA_Lp hβ0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hβ0.ne', ENNReal.rpow_one] at this
    calc ∫⁻ x, A x ^ β ∂μ
        = ∫⁻ x, ENNReal.ofReal h⁻¹ ^ β * (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) ^ β ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            exact ENNReal.mul_rpow_of_nonneg _ _ hβ0.le
      _ = ENNReal.ofReal h⁻¹ ^ β * ∫⁻ x, (∫⁻ τ in Icc a b, ‖v τ x‖ₑ) ^ β ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hβ0.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal h⁻¹ ^ β *
            (ENNReal.ofReal h ^ (1 - 1 / α) * ENNReal.ofReal N₁) ^ β := by gcongr
      _ = ENNReal.ofReal (h ^ (-β / α) * N₁ ^ β) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hβ0.le, ← ENNReal.rpow_mul,
              ENNReal.ofReal_rpow_of_pos (inv_pos.2 hh0),
              ENNReal.ofReal_rpow_of_pos hh0,
              ENNReal.ofReal_rpow_of_nonneg hN₁_nn hβ0.le,
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, ← Real.rpow_add hh0]
            congr 2
            field_simp [hα0.ne']
            ring
  have hB_int : ∫⁻ x, B x ^ δ ∂μ ≤ ENNReal.ofReal (h ^ (δ * (1 - 1 / γ)) * N₂ ^ δ) := by
    have hpow : ∫⁻ x, B x ^ δ ∂μ ≤
        (ENNReal.ofReal h ^ (1 - 1 / γ) * ENNReal.ofReal N₂) ^ δ := by
      have := ENNReal.rpow_le_rpow hB_Lp hδ0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hδ0.ne', ENNReal.rpow_one] at this
    refine hpow.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0.le, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_pos hh0,
      ENNReal.ofReal_rpow_of_nonneg hN₂_nn hδ0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_comm (1 - 1 / γ) δ]
  -- Apply Markov's inequality to `A ^ β` and `B ^ δ`.
  have hmarkov : ∀ {F : Ω → ℝ≥0∞} {p K : ℝ}, AEMeasurable F μ → 0 < p → 0 ≤ K →
      ∫⁻ x, F x ^ p ∂μ ≤ ENNReal.ofReal K →
      μ {x | ENNReal.ofReal s ≤ F x} ≤ ENNReal.ofReal (s ^ (-p) * K) := by
    intro F p K hFm hp0 hK hI
    have hset : {x | ENNReal.ofReal s ≤ F x} = {x | ENNReal.ofReal s ^ p ≤ F x ^ p} :=
      Set.ext fun x ↦ (ENNReal.rpow_le_rpow_iff hp0).symm
    have hs_pos : ENNReal.ofReal s ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hs) ENNReal.ofReal_ne_top).ne'
    have hs_top : ENNReal.ofReal s ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    rw [hset]
    calc μ {x | ENNReal.ofReal s ^ p ≤ F x ^ p}
        ≤ (∫⁻ x, F x ^ p ∂μ) / ENNReal.ofReal s ^ p :=
          meas_ge_le_lintegral_div (hFm.pow_const p) hs_pos hs_top
      _ ≤ ENNReal.ofReal K / ENNReal.ofReal s ^ p := by gcongr
      _ = ENNReal.ofReal (s ^ (-p) * K) := by
          rw [ENNReal.ofReal_rpow_of_pos hs, div_eq_mul_inv,
            ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hs p),
            ← ENNReal.ofReal_mul hK, ← Real.rpow_neg hs.le, mul_comm]
  have hmarkovA := hmarkov hA_meas hβ0 (by positivity) hA_int
  have hmarkovB := hmarkov hB_meas hδ0 (by positivity) hB_int
  rw [← mul_assoc] at hmarkovA hmarkovB
  exact htail_sub.trans (add_le_add hmarkovA hmarkovB)

/-- Pointwise algebraic optimization of the two-term Markov bound for `s > S > 0` when `δ ≤ β`,
choosing `h = (1 / 2) * (S / s) ^ ((β - δ) / (β / α + δ * (1 - 1 / γ))) ∈ (0, 1 / 2]`. -/
private lemma tail_bound_large_of_step {α β γ δ N₁ N₂ s : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hS_pos : 0 < N₁ + N₂) (hsS : N₁ + N₂ < s)
    {m : ℝ → ℝ≥0∞}
    (hm_step : ∀ h > 0, h ≤ 1 / 2 → ∀ s > 0,
      m (2 * s) ≤ ENNReal.ofReal (s ^ (-β) * h ^ (-β / α) * N₁ ^ β) +
        ENNReal.ofReal (s ^ (-δ) * h ^ (δ * (1 - 1 / γ)) * N₂ ^ δ)) :
    let lam₀ := cazenaveLionsExponent α β γ δ
    m (2 * s) ≤ ENNReal.ofReal ((2 ^ (β / α) + 1) * (N₁ + N₂) ^ lam₀ * s ^ (-lam₀)) := by
  intro lam₀
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hs : 0 < s := hS_pos.trans hsS
  set S := N₁ + N₂
  set A : ℝ := β / α
  set B : ℝ := δ * (1 - 1 / γ)
  have hA : 0 < A := div_pos hβ0 hα0
  have hB : 0 < B := mul_pos hδ0 (sub_pos.2 ((div_lt_one hγ0).2 hγ))
  have hAB : 0 < A + B := add_pos hA hB
  set θ : ℝ := (β - δ) / (A + B)
  have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.2 hδβ) hAB.le
  have hlam₀_eq : (A * δ + B * β) / (A + B) = lam₀ := by
    rw [show lam₀ = cazenaveLionsExponent α β γ δ from rfl, cazenaveLionsExponent_def]
    set γ' := γ / (γ - 1)
    have hγ' : 0 < γ' := div_pos hγ0 (by linarith)
    have hB_eq : B = δ / γ' := by
      dsimp only [B, γ']
      have hγ1 : γ - 1 ≠ 0 := by linarith
      field_simp [hγ0.ne', hγ1]
    have hden : γ' * β + α * δ ≠ 0 := by positivity
    rw [show A = β / α from rfl, hB_eq]
    field_simp [hα0.ne', hγ'.ne', hden]
    ring
  have hexpA : β - A * θ = lam₀ := by rw [← hlam₀_eq]; dsimp only [θ]; field_simp [hAB.ne']; ring
  have hexpB : δ + B * θ = lam₀ := by rw [← hlam₀_eq]; dsimp only [θ]; field_simp [hAB.ne']; ring
  have hrat_pos : 0 < S / s := div_pos hS_pos hs
  have hrat_le : S / s ≤ 1 := (div_le_one hs).2 hsS.le
  set h : ℝ := (1 / 2) * (S / s) ^ θ
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / 2 := by
    have hpow : (S / s) ^ θ ≤ 1 := Real.rpow_le_one hrat_pos.le hrat_le hθ_nn
    dsimp only [h]
    linarith
  have hstep := hm_step h hh_pos hh_le s hs
  have hterm1 : s ^ (-β) * h ^ (-A) * N₁ ^ β ≤ 2 ^ A * S ^ lam₀ * s ^ (-lam₀) := by
    have hN1_le : N₁ ^ β ≤ S ^ β := Real.rpow_le_rpow hN₁ (by linarith) hβ0.le
    calc s ^ (-β) * h ^ (-A) * N₁ ^ β ≤ s ^ (-β) * h ^ (-A) * S ^ β := by gcongr
      _ = 2 ^ A * S ^ lam₀ * s ^ (-lam₀) := by
          have hpow_h : h ^ (-A) = 2 ^ A * (S ^ (-(A * θ)) / s ^ (-(A * θ))) := by
            dsimp only [h]
            rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow two_pos.le,
              ← Real.rpow_neg two_pos.le, neg_neg, ← Real.rpow_mul hrat_pos.le,
              Real.div_rpow hS_pos.le hs.le]
            ring_nf
          rw [hpow_h]
          have hS_comb : S ^ β * S ^ (-(A * θ)) = S ^ lam₀ := by
            rw [← Real.rpow_add hS_pos, ← sub_eq_add_neg, hexpA]
          have hs_comb : s ^ (-β) / s ^ (-(A * θ)) = s ^ (-lam₀) := by
            rw [← Real.rpow_sub hs, show -β - -(A * θ) = -(β - A * θ) by ring, hexpA]
          calc s ^ (-β) * (2 ^ A * (S ^ (-(A * θ)) / s ^ (-(A * θ)))) * S ^ β
              = 2 ^ A * (S ^ β * S ^ (-(A * θ))) * (s ^ (-β) / s ^ (-(A * θ))) := by ring
            _ = 2 ^ A * S ^ lam₀ * s ^ (-lam₀) := by rw [hS_comb, hs_comb]
  have hterm2 : s ^ (-δ) * h ^ B * N₂ ^ δ ≤ S ^ lam₀ * s ^ (-lam₀) := by
    have hN2_le : N₂ ^ δ ≤ S ^ δ := Real.rpow_le_rpow hN₂ (by linarith) hδ0.le
    have h2B : (1 / 2 : ℝ) ^ B ≤ 1 := Real.rpow_le_one (by positivity) (by norm_num) hB.le
    calc s ^ (-δ) * h ^ B * N₂ ^ δ ≤ s ^ (-δ) * h ^ B * S ^ δ := by gcongr
      _ = (1 / 2 : ℝ) ^ B * (S ^ lam₀ * s ^ (-lam₀)) := by
          have hpow_h : h ^ B = (1 / 2 : ℝ) ^ B * (S ^ (B * θ) / s ^ (B * θ)) := by
            dsimp only [h]
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hrat_pos.le,
              Real.div_rpow hS_pos.le hs.le]
            ring_nf
          rw [hpow_h]
          have hS_comb : S ^ δ * S ^ (B * θ) = S ^ lam₀ := by rw [← Real.rpow_add hS_pos, hexpB]
          have hs_comb : s ^ (-δ) / s ^ (B * θ) = s ^ (-lam₀) := by
            rw [← Real.rpow_sub hs, show -δ - B * θ = -(δ + B * θ) by ring, hexpB]
          calc s ^ (-δ) * ((1 / 2 : ℝ) ^ B * (S ^ (B * θ) / s ^ (B * θ))) * S ^ δ
              = (1 / 2 : ℝ) ^ B * ((S ^ δ * S ^ (B * θ)) * (s ^ (-δ) / s ^ (B * θ))) := by ring
            _ = (1 / 2 : ℝ) ^ B * (S ^ lam₀ * s ^ (-lam₀)) := by rw [hS_comb, hs_comb]
      _ ≤ 1 * (S ^ lam₀ * s ^ (-lam₀)) := by gcongr
      _ = S ^ lam₀ * s ^ (-lam₀) := one_mul _
  calc m (2 * s)
      ≤ ENNReal.ofReal (s ^ (-β) * h ^ (-A) * N₁ ^ β) +
          ENNReal.ofReal (s ^ (-δ) * h ^ B * N₂ ^ δ) := by simpa only [A, B, neg_div] using hstep
    _ ≤ ENNReal.ofReal (2 ^ A * S ^ lam₀ * s ^ (-lam₀)) +
          ENNReal.ofReal (S ^ lam₀ * s ^ (-lam₀)) := by gcongr
    _ = ENNReal.ofReal ((2 ^ A + 1) * S ^ lam₀ * s ^ (-lam₀)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Pure real-analytic layer-cake integration of a Steklov tail family when `δ ≤ β` and
`0 < lam < cazenaveLionsExponent α β γ δ`. -/
private lemma layercake_bound_of_tail_family {α β γ δ lam M N₁ N₂ : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ)
    (hM : 0 ≤ M) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    {m : ℝ → ℝ≥0∞}
    (hm_le : ∀ u > 0, m u ≤ ENNReal.ofReal M)
    (hm_step : ∀ h > 0, h ≤ 1 / 2 → ∀ s > 0,
      m (2 * s) ≤ ENNReal.ofReal (s ^ (-β) * h ^ (-β / α) * N₁ ^ β) +
        ENNReal.ofReal (s ^ (-δ) * h ^ (δ * (1 - 1 / γ)) * N₂ ^ δ)) :
    let lam₀ := cazenaveLionsExponent α β γ δ
    let C₁ := 2 * (M + (2 ^ (β / α) + 1) * (lam / (lam₀ - lam)) + 1) ^ (1 / lam)
    ENNReal.ofReal lam * ∫⁻ u in Ioi (0 : ℝ), m u * ENNReal.ofReal (u ^ (lam - 1)) ≤
      ENNReal.ofReal ((C₁ * (N₁ + N₂)) ^ lam) := by
  intro lam₀ C₁
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hlam₀_sub_lam : 0 < lam₀ - lam := sub_pos.2 hlam
  have hscale :
      ∫⁻ u in Ioi (0 : ℝ), m u * ENNReal.ofReal (u ^ (lam - 1)) =
        ENNReal.ofReal (2 ^ lam) *
          ∫⁻ s in Ioi (0 : ℝ), m (2 * s) * ENNReal.ofReal (s ^ (lam - 1)) := by
    have hcomp := TauCeti.setLIntegral_comp_mul_left_mul_rpow m two_pos measurableSet_Ioi
      (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ))
      (fun s ↦ by simp [mul_pos_iff_of_pos_left (two_pos : (0 : ℝ) < 2)])
      (fun s hs ↦ le_of_lt hs) (lam - 1)
    rw [sub_add_cancel] at hcomp
    have h2 : ENNReal.ofReal (2 ^ lam) * ENNReal.ofReal (2 ^ (-lam)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]; simp
    rw [hcomp, ← mul_assoc, h2, one_mul]
  set S := N₁ + N₂
  have hS_nn : 0 ≤ S := add_nonneg hN₁ hN₂
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hN₁0 : N₁ = 0 := by linarith
    have hN₂0 : N₂ = 0 := by linarith
    have hm0 : ∀ s > 0, m (2 * s) = 0 := fun s hs ↦ by
      have hle := hm_step (1 / 2) (by norm_num) le_rfl s hs
      rw [hN₁0, hN₂0, Real.zero_rpow hβ0.ne', Real.zero_rpow hδ0.ne'] at hle
      simpa using hle
    have hint0 : ∫⁻ s in Ioi (0 : ℝ), m (2 * s) * ENNReal.ofReal (s ^ (lam - 1)) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
        (fun s hs ↦ by simp [hm0 s hs])]
      simp
    rw [hscale, hint0, mul_zero, mul_zero]; exact zero_le
  set A : ℝ := β / α
  have hsplit :
      ∫⁻ s in Ioi (0 : ℝ), m (2 * s) * ENNReal.ofReal (s ^ (lam - 1)) =
        (∫⁻ s in Ioo (0 : ℝ) S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1))) +
          ∫⁻ s in Ioi S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1)) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 S ∪ Ioi S := (Ioc_union_Ioi_eq_Ioi hS_pos.le).symm
    rw [hunion, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have hsmall :
      ∫⁻ s in Ioo (0 : ℝ) S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1)) ≤
        ENNReal.ofReal (M * (S ^ lam / lam)) := by
    calc ∫⁻ s in Ioo (0 : ℝ) S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1))
        ≤ ∫⁻ s in Ioo (0 : ℝ) S, ENNReal.ofReal M * ENNReal.ofReal (s ^ (lam - 1)) :=
            setLIntegral_mono' measurableSet_Ioo fun s hs ↦
              mul_le_mul_left (hm_le (2 * s) (mul_pos two_pos hs.1)) _
      _ = ENNReal.ofReal M * ∫⁻ s in Ioo (0 : ℝ) S, ENNReal.ofReal (s ^ (lam - 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ENNReal.ofReal (S ^ lam / lam) := by
            rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hS_pos.le, sub_add_cancel]
      _ = ENNReal.ofReal (M * (S ^ lam / lam)) := (ENNReal.ofReal_mul hM).symm
  have hlarge :
      ∫⁻ s in Ioi S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1)) ≤
        ENNReal.ofReal ((2 ^ A + 1) * S ^ lam / (lam₀ - lam)) := by
    calc ∫⁻ s in Ioi S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1))
        ≤ ∫⁻ s in Ioi S, ENNReal.ofReal ((2 ^ A + 1) * S ^ lam₀) *
            ENNReal.ofReal (s ^ (lam - lam₀ - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
            have hs0 : 0 < s := hS_pos.trans hs
            calc m (2 * s) * ENNReal.ofReal (s ^ (lam - 1))
                ≤ ENNReal.ofReal ((2 ^ A + 1) * S ^ lam₀ * s ^ (-lam₀)) *
                    ENNReal.ofReal (s ^ (lam - 1)) := by
                    gcongr
                    exact tail_bound_large_of_step hα hβ hγ hδ hδβ hN₁ hN₂ hS_pos hs hm_step
              _ = ENNReal.ofReal ((2 ^ A + 1) * S ^ lam₀) *
                    ENNReal.ofReal (s ^ (lam - lam₀ - 1)) := by
                    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                      mul_assoc, ← Real.rpow_add hs0]
                    congr 3; ring
      _ = ENNReal.ofReal ((2 ^ A + 1) * S ^ lam₀) *
            ∫⁻ s in Ioi S, ENNReal.ofReal (s ^ (lam - lam₀ - 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 ^ A + 1) * S ^ lam₀) *
            ENNReal.ofReal (-(S ^ (lam - lam₀)) / (lam - lam₀)) := by
            rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hS_pos]; congr 2; ring_nf
      _ = ENNReal.ofReal ((2 ^ A + 1) * S ^ lam / (lam₀ - lam)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hScomb : S ^ lam₀ * S ^ (lam - lam₀) = S ^ lam := by
              rw [← Real.rpow_add hS_pos, add_sub_cancel]
            have hneg : -(S ^ (lam - lam₀)) / (lam - lam₀) = S ^ (lam - lam₀) / (lam₀ - lam) := by
              have hne : lam₀ - lam ≠ 0 := hlam₀_sub_lam.ne'
              have hne' : lam - lam₀ ≠ 0 := by linarith
              field_simp [hne, hne']; ring
            rw [hneg, mul_div_assoc', mul_assoc (2 ^ A + 1), hScomb]
  -- Combine small and large parts and compare with `(C₁ * S) ^ lam`.
  have hD_pos : 0 < M + (2 ^ A + 1) * (lam / (lam₀ - lam)) + 1 := by positivity
  have hC₁_pow : (C₁ * S) ^ lam =
      2 ^ lam * (M + (2 ^ A + 1) * (lam / (lam₀ - lam)) + 1) * S ^ lam := by
    dsimp only [C₁, A]
    rw [Real.mul_rpow (by positivity) hS_pos.le,
      Real.mul_rpow two_pos.le (by positivity),
      ← Real.rpow_mul hD_pos.le, one_div_mul_cancel hlam0.ne', Real.rpow_one]
  rw [hscale, hsplit]
  calc ENNReal.ofReal lam * (ENNReal.ofReal (2 ^ lam) *
          ((∫⁻ s in Ioo (0 : ℝ) S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1))) +
            ∫⁻ s in Ioi S, m (2 * s) * ENNReal.ofReal (s ^ (lam - 1))))
      ≤ ENNReal.ofReal lam * (ENNReal.ofReal (2 ^ lam) *
          (ENNReal.ofReal (M * (S ^ lam / lam)) +
            ENNReal.ofReal ((2 ^ A + 1) * S ^ lam / (lam₀ - lam)))) := by gcongr
    _ = ENNReal.ofReal (2 ^ lam * (M + (2 ^ A + 1) * (lam / (lam₀ - lam))) * S ^ lam) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlam0.le]
          congr 1
          field_simp [hlam0.ne', hlam₀_sub_lam.ne']
    _ ≤ ENNReal.ofReal ((C₁ * S) ^ lam) := by
          rw [hC₁_pow]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : M + (2 ^ A + 1) * (lam / (lam₀ - lam)) ≤
              M + (2 ^ A + 1) * (lam / (lam₀ - lam)) + 1 := by linarith
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ lam := by positivity
          have h3 : 0 ≤ S ^ lam := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- Explicit constant in the Cazenave--Lions interpolation estimate for `0 < lam < lam₀`. -/
private def cazenaveLionsConst (α β γ δ lam M : ℝ) : ℝ :=
  let lam₀ := cazenaveLionsExponent α β γ δ
  2 * (M + (2 ^ (β / α) + 1) * (lam / (lam₀ - lam)) + 1) ^ (1 / lam)

private lemma cazenaveLionsConst_pos {α β γ δ lam M : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ) (hM : 0 ≤ M) :
    0 < cazenaveLionsConst α β γ δ lam M := by
  dsimp only [cazenaveLionsConst]
  have hsub : 0 < cazenaveLionsExponent α β γ δ - lam := sub_pos.2 hlam
  positivity

/-- Core pointwise-in-time Cazenave--Lions estimate with the explicit constant
`cazenaveLionsConst α β γ δ lam (μ.real univ)`. -/
private lemma memLp_and_eLpNorm_le_cazenaveLionsConst {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {α β γ δ lam : ℝ} (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ)
    {t₀ t : ℝ} (ht : t ∈ Icc t₀ (t₀ + 1)) {v dv : ℝ → Ω → ℝ}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hdv_meas : AEStronglyMeasurable (Function.uncurry dv)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hv_t_meas : AEStronglyMeasurable (v t) μ)
    (hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x)
    (hv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ)
    (hv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume)
    (hdv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ)
    (hdv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume) :
    MemLp (v t) (ENNReal.ofReal lam) μ ∧
      (eLpNorm (v t) (ENNReal.ofReal lam) μ).toReal ≤
        cazenaveLionsConst α β γ δ lam (μ.real univ) *
          ((∫ τ in Icc t₀ (t₀ + 1),
              (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) ^ (1 / α) +
            (∫ τ in Icc t₀ (t₀ + 1),
              (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)) := by
  set N₁ := (∫ τ in Icc t₀ (t₀ + 1), (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) ^ (1 / α)
  set N₂ := (∫ τ in Icc t₀ (t₀ + 1), (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)
  set C := cazenaveLionsConst α β γ δ lam (μ.real univ)
  have hN₁_nn : 0 ≤ N₁ := Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α) _
  have hN₂_nn : 0 ≤ N₂ := Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg γ) _
  have hC_pos : 0 < C := cazenaveLionsConst_pos hlam0 hlam measureReal_nonneg
  have hm_le : ∀ u > 0, μ {x | ENNReal.ofReal u < ‖v t x‖ₑ} ≤ ENNReal.ofReal (μ.real univ) :=
    fun _ _ ↦ by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      exact measure_mono (subset_univ _)
  have hm_step := fun (h : ℝ) (hh0 : 0 < h) (hh2 : h ≤ 1 / 2) (s : ℝ) (hs : 0 < s) ↦
    measure_gt_two_mul_le_of_step hα hβ hγ hδ ht hh0 hh2 hs
      hv_meas hdv_meas hftc hv_mem hv_int hdv_mem hdv_int
  have hlint : ∫⁻ x, ‖v t x‖ₑ ^ lam ∂μ ≤ ENNReal.ofReal ((C * (N₁ + N₂)) ^ lam) := by
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hv_t_meas.eNorm hlam0]
    exact layercake_bound_of_tail_family hα hβ hγ hδ hδβ hlam0 hlam
      measureReal_nonneg hN₁_nn hN₂_nn hm_le hm_step
  have heLp_le : eLpNorm (v t) (ENNReal.ofReal lam) μ ≤ ENNReal.ofReal (C * (N₁ + N₂)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hlam0).ne'
      ENNReal.ofReal_ne_top hv_t_meas, ENNReal.toReal_ofReal hlam0.le]
    calc (∫⁻ x, ‖v t x‖ₑ ^ lam ∂μ) ^ (1 / lam)
        ≤ (ENNReal.ofReal ((C * (N₁ + N₂)) ^ lam)) ^ (1 / lam) := by gcongr
      _ = ENNReal.ofReal (C * (N₁ + N₂)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hlam0.le),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hlam0.ne', Real.rpow_one]
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hlam0)).2
      (heLp_le.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

end Helpers

/-! ### Main Cazenave--Lions Interpolation Theorem and Time Continuity -/

section MainTheorems

/-- **Cazenave--Lions space--time interpolation inequality.**
On a finite measure space `(Ω, μ)`, let `1 < α, β, γ, δ` satisfy `δ ≤ β`, and let
`0 < lam < cazenaveLionsExponent α β γ δ`. Then there exists a constant `C > 0` depending only
on `(α, β, γ, δ, lam, μ(Ω))` such that for every `t₀ : ℝ` and every jointly measurable pair
`v, dv : ℝ → Ω → ℝ` linked by the fundamental theorem of calculus on `[t₀, t₀ + 1]` for `μ`-a.e.
`x`, with `v ∈ L^α([t₀, t₀ + 1]; L^β(μ))` and `dv ∈ L^γ([t₀, t₀ + 1]; L^δ(μ))`, every time slice
`v t` (`t ∈ [t₀, t₀ + 1]`) lies in `L^lam(μ)` and satisfies
`‖v t‖_{L^lam(μ)} ≤ C * (‖v‖_{L^α L^β} + ‖dv‖_{L^γ L^δ})`. -/
theorem exists_cazenaveLions_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {α β γ δ lam : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ) :
    ∃ C > 0, ∀ (t₀ : ℝ) (v dv : ℝ → Ω → ℝ),
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ) →
      AEStronglyMeasurable (Function.uncurry dv) ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ) →
      (∀ t ∈ Icc t₀ (t₀ + 1), AEStronglyMeasurable (v t) μ) →
      (∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
        ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
          v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x) →
      (∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ) →
      IntegrableOn
        (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume →
      (∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ) →
      IntegrableOn
        (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume →
      ∀ t ∈ Icc t₀ (t₀ + 1),
        MemLp (v t) (ENNReal.ofReal lam) μ ∧
        (eLpNorm (v t) (ENNReal.ofReal lam) μ).toReal ≤
          C * ((∫ τ in Icc t₀ (t₀ + 1),
              (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) ^ (1 / α) +
            (∫ τ in Icc t₀ (t₀ + 1),
              (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)) := by
  refine ⟨cazenaveLionsConst α β γ δ lam (μ.real univ),
    cazenaveLionsConst_pos hlam0 hlam measureReal_nonneg, ?_⟩
  intro t₀ v dv hv_meas hdv_meas hv_t_meas hftc hv_mem hv_int hdv_mem hdv_int t ht
  exact memLp_and_eLpNorm_le_cazenaveLionsConst hα hβ hγ hδ hδβ hlam0 hlam ht
    hv_meas hdv_meas (hv_t_meas t ht) hftc hv_mem hv_int hdv_mem hdv_int

/-- `L^δ(μ)` Hölder modulus of continuity of `v t₂ - v t₁` from the FTC relation and
`dv ∈ L^γ([t₀, t₀ + 1]; L^δ(μ))`. -/
private lemma eLpNorm_sub_le_of_ftc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {γ δ : ℝ} (hγ : 1 < γ) (hδ : 1 < δ) {t₀ t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc t₀ (t₀ + 1)) (ht₂ : t₂ ∈ Icc t₀ (t₀ + 1)) {v dv : ℝ → Ω → ℝ}
    (hdv_meas : AEStronglyMeasurable (Function.uncurry dv)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hv_t₁_meas : AEStronglyMeasurable (v t₁) μ) (hv_t₂_meas : AEStronglyMeasurable (v t₂) μ)
    (hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
      ∀ s₁ ∈ Icc t₀ (t₀ + 1), ∀ s₂ ∈ Icc t₀ (t₀ + 1),
        v s₂ x - v s₁ x = ∫ τ in s₁..s₂, dv τ x)
    (hdv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ)
    (hdv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume) :
    eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal δ) μ ≤
      ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) *
        (∫ τ in Icc t₀ (t₀ + 1),
          (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ_sub : 0 < 1 - 1 / γ := sub_pos.2 ((div_lt_one hγ0).2 hγ)
  set a := min t₁ t₂
  set b := max t₁ t₂
  have hJsub : Icc a b ⊆ Icc t₀ (t₀ + 1) := fun _ hτ ↦
    ⟨le_trans (le_min ht₁.1 ht₂.1) hτ.1, le_trans hτ.2 (max_le ht₁.2 ht₂.2)⟩
  have hpt : ∀ᵐ x ∂μ, ‖v t₂ x - v t₁ x‖ₑ ≤ ∫⁻ τ in Icc a b, ‖dv τ x‖ₑ := by
    filter_upwards [hftc] with x ⟨_, hdiff⟩
    rw [hdiff t₁ ht₁ t₂ ht₂]
    exact enorm_intervalIntegral_le_setLIntegral ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩
  have hmeas_diff : AEStronglyMeasurable (fun x ↦ v t₂ x - v t₁ x) μ := hv_t₂_meas.sub hv_t₁_meas
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hδ0).ne'
    ENNReal.ofReal_ne_top hmeas_diff, ENNReal.toReal_ofReal hδ0.le]
  have hmink := lintegral_rpow_setLIntegral_enorm_le hJsub hdv_meas hγ hδ hdv_mem hdv_int
  have hvol : volume (Icc a b) = ENNReal.ofReal |t₂ - t₁| := by
    rw [Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
  calc (∫⁻ x, ‖v t₂ x - v t₁ x‖ₑ ^ δ ∂μ) ^ (1 / δ)
      ≤ (∫⁻ x, (∫⁻ τ in Icc a b, ‖dv τ x‖ₑ) ^ δ ∂μ) ^ (1 / δ) :=
          ENNReal.rpow_le_rpow
            (lintegral_mono_ae (hpt.mono fun x hx ↦ ENNReal.rpow_le_rpow hx hδ0.le))
            (one_div_nonneg.2 hδ0.le)
    _ ≤ (volume (Icc a b)) ^ (1 - 1 / γ) * ENNReal.ofReal
          ((∫ τ in Icc t₀ (t₀ + 1),
            (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)) := hmink
    _ = ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) *
          (∫ τ in Icc t₀ (t₀ + 1),
            (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)) := by
          rw [hvol, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hγ_sub.le,
            ← ENNReal.ofReal_mul (by positivity)]

/-- Strong `L^lam(μ)` time continuity: under the hypotheses of `exists_cazenaveLions_bound`,
`eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal lam) μ → 0` as `t₂ → t₁` inside `[t₀, t₀ + 1]`.
-/
theorem tendsto_eLpNorm_sub_of_cazenaveLions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {α β γ δ lam : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ)
    {t₀ : ℝ} {v dv : ℝ → Ω → ℝ}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hdv_meas : AEStronglyMeasurable (Function.uncurry dv)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hv_t_meas : ∀ t ∈ Icc t₀ (t₀ + 1), AEStronglyMeasurable (v t) μ)
    (hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x)
    (hv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ)
    (hv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume)
    (hdv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ)
    (hdv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ (t₀ + 1)) :
    Tendsto (fun t₂ ↦ eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal lam) μ)
      (𝓝[Icc t₀ (t₀ + 1)] t₁) (𝓝 0) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hγ_sub : 0 < 1 - 1 / γ := sub_pos.2 ((div_lt_one hγ0).2 hγ)
  set lam₀ := cazenaveLionsExponent α β γ δ
  set q : ℝ := (lam + lam₀) / 2
  have hlam_lt_q : lam < q := by dsimp only [q]; linarith
  have hq_lt_lam₀ : q < lam₀ := by dsimp only [q]; linarith
  have hq0 : 0 < q := hlam0.trans hlam_lt_q
  set Cq := cazenaveLionsConst α β γ δ q (μ.real univ)
  set N₁ := (∫ τ in Icc t₀ (t₀ + 1),
    (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) ^ (1 / α)
  set N₂ := (∫ τ in Icc t₀ (t₀ + 1),
    (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)
  have hMemQ : ∀ t ∈ Icc t₀ (t₀ + 1),
      eLpNorm (v t) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (Cq * (N₁ + N₂)) := fun t ht ↦ by
    have h := memLp_and_eLpNorm_le_cazenaveLionsConst hα hβ hγ hδ hδβ hq0 hq_lt_lam₀ ht
      hv_meas hdv_meas (hv_t_meas t ht) hftc hv_mem hv_int hdv_mem hdv_int
    rw [← ENNReal.ofReal_toReal h.1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h.2
  have hLδ_diff : ∀ t₂ ∈ Icc t₀ (t₀ + 1),
      eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal δ) μ ≤
        ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂) := fun t₂ ht₂ ↦
    eLpNorm_sub_le_of_ftc hγ hδ ht₁ ht₂ hdv_meas (hv_t_meas t₁ ht₁) (hv_t_meas t₂ ht₂)
      hftc hdv_mem hdv_int
  have hof : Tendsto (fun t₂ : ℝ ↦ ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂))
      (𝓝[Icc t₀ (t₀ + 1)] t₁) (𝓝 0) := by
    have hcont : Continuous (fun t₂ : ℝ ↦ |t₂ - t₁| ^ (1 - 1 / γ) * N₂) :=
      ((continuous_id.sub continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr hγ_sub.le)).mul continuous_const
    have hlim : Tendsto (fun t₂ : ℝ ↦ |t₂ - t₁| ^ (1 - 1 / γ) * N₂)
        (𝓝[Icc t₀ (t₀ + 1)] t₁) (𝓝 0) := by
      have hval : |t₁ - t₁| ^ (1 - 1 / γ) * N₂ = 0 := by
        rw [sub_self, abs_zero, Real.zero_rpow hγ_sub.ne', zero_mul]
      rw [← hval]
      exact (hcont.tendsto t₁).mono_left nhdsWithin_le_nhds
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rwa [ENNReal.ofReal_zero] at hcomp
  rcases le_or_gt lam δ with hlam_le_δ | hδ_lt_lam
  · have hbound : ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal lam) μ ≤
          ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂) * μ univ ^ (lam⁻¹ - δ⁻¹) := by
      intro t₂ ht₂
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ) (ENNReal.ofReal_le_ofReal hlam_le_δ) ((hv_t_meas t₂ ht₂).sub (hv_t_meas t₁ ht₁))
      rw [ENNReal.toReal_ofReal hlam0.le, ENNReal.toReal_ofReal hδ0.le, one_div, one_div] at hcomp
      exact hcomp.trans (mul_le_mul_left (hLδ_diff t₂ ht₂) _)
    have hfin : μ univ ^ (lam⁻¹ - δ⁻¹) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (inv_anti₀ hlam0 hlam_le_δ))
        (measure_ne_top μ univ)
    have hlim_enn : Tendsto (fun t₂ : ℝ ↦ ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂) *
        μ univ ^ (lam⁻¹ - δ⁻¹)) (𝓝[Icc t₀ (t₀ + 1)] t₁) (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t₂ ht₂ using hbound t₂ ht₂
  · set θ : ℝ := (1 / δ - 1 / lam) / (1 / δ - 1 / q)
    have hden : 0 < 1 / δ - 1 / q :=
      sub_pos.2 (one_div_lt_one_div_of_lt hδ0 (hδ_lt_lam.trans hlam_lt_q))
    have hθ_pos : 0 < θ := div_pos (sub_pos.2 (one_div_lt_one_div_of_lt hδ0 hδ_lt_lam)) hden
    have hθ_lt_one : θ < 1 := by
      rw [div_lt_one hden]; linarith [one_div_lt_one_div_of_lt hlam0 hlam_lt_q]
    have h1mθ_pos : 0 < 1 - θ := sub_pos.2 hθ_lt_one
    have hinv_eq : (ENNReal.ofReal lam)⁻¹ =
        ENNReal.ofReal (1 - θ) * (ENNReal.ofReal δ)⁻¹ +
          ENNReal.ofReal θ * (ENNReal.ofReal q)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hlam0, ← ENNReal.ofReal_inv_of_pos hδ0,
        ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_mul h1mθ_pos.le,
        ← ENNReal.ofReal_mul hθ_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hqδ : q - δ ≠ 0 := sub_ne_zero.2 (hδ_lt_lam.trans hlam_lt_q).ne'
      congr 1; dsimp only [θ]; field_simp [hδ0.ne', hq0.ne', hlam0.ne', hden.ne', hqδ]; ring
    set Bq : ℝ≥0∞ := (ENNReal.ofReal q).LpAddConst *
      (ENNReal.ofReal (Cq * (N₁ + N₂)) + ENNReal.ofReal (Cq * (N₁ + N₂)))
    have hBq_ne_top : Bq ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top (ENNReal.ofReal q)).ne
        (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    have hinterp : ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal lam) μ ≤
          ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂) ^ (1 - θ) * Bq ^ θ := fun t₂ ht₂ ↦ by
      have hLq : eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal q) μ ≤ Bq :=
        (eLpNorm_sub_le' (μ := μ) (f := v t₂) (g := v t₁) (ENNReal.ofReal q)).trans
          (by dsimp only [Bq]; gcongr; exacts [hMemQ t₂ ht₂, hMemQ t₁ ht₁])
      have hstep := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := μ)
        (f := fun x ↦ v t₂ x - v t₁ x) ⟨hθ_pos.le, hθ_lt_one.le⟩ hinv_eq
      exact hstep.trans (mul_le_mul' (ENNReal.rpow_le_rpow (hLδ_diff t₂ ht₂) h1mθ_pos.le)
        (ENNReal.rpow_le_rpow hLq hθ_pos.le))
    have hlim_pow : Tendsto
        (fun t₂ : ℝ ↦ ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂) ^ (1 - θ))
        (𝓝[Icc t₀ (t₀ + 1)] t₁) (𝓝 0) := by
      have hrpow := (ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos h1mθ_pos] at hrpow
      exact hrpow.comp hof
    have hlim_enn : Tendsto
        (fun t₂ : ℝ ↦ ENNReal.ofReal (|t₂ - t₁| ^ (1 - 1 / γ) * N₂) ^ (1 - θ) * Bq ^ θ)
        (𝓝[Icc t₀ (t₀ + 1)] t₁) (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hlim_pow
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ_pos.le hBq_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t₂ ht₂ using hinterp t₂ ht₂

/-- Continuity into the Banach space `Lp ℝ (ENNReal.ofReal lam) μ` on `[t₀, t₀ + 1]` when
`1 ≤ lam < cazenaveLionsExponent α β γ δ` and `δ ≤ β`. -/
theorem continuousOn_toLp_of_cazenaveLions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {α β γ δ lam : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam1 : 1 ≤ lam) (hlam : lam < cazenaveLionsExponent α β γ δ)
    {t₀ : ℝ} {v dv : ℝ → Ω → ℝ}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hdv_meas : AEStronglyMeasurable (Function.uncurry dv)
      ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ))
    (hv_t_meas : ∀ t ∈ Icc t₀ (t₀ + 1), AEStronglyMeasurable (v t) μ)
    (hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x)
    (hv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ)
    (hv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume)
    (hdv_mem : ∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ)
    (hdv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume)
    (hmem_lam : ∀ t ∈ Icc t₀ (t₀ + 1), MemLp (v t) (ENNReal.ofReal lam) μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal lam) := ⟨by simpa using ENNReal.ofReal_le_ofReal hlam1⟩
    ContinuousOn
      (fun t ↦ if ht : t ∈ Icc t₀ (t₀ + 1) then (hmem_lam t ht).toLp (v t) else 0)
      (Icc t₀ (t₀ + 1)) := by
  intro _ t₁ ht₁
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam1
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_eLpNorm_sub_of_cazenaveLions hα hβ hγ hδ hδβ hlam0 hlam
    hv_meas hdv_meas hv_t_meas hftc hv_mem hv_int hdv_mem hdv_int ht₁
  have hlt : ∀ᶠ t₂ in 𝓝[Icc t₀ (t₀ + 1)] t₁,
      eLpNorm (fun x ↦ v t₂ x - v t₁ x) (ENNReal.ofReal lam) μ < ENNReal.ofReal ε :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  filter_upwards [self_mem_nhdsWithin, hlt] with t₂ ht₂ hsmall
  simp only [ht₁, ht₂, ↓reduceDIte]
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  exact ENNReal.toReal_lt_of_lt_ofReal hsmall

end MainTheorems

/-! ### Inhomogeneous `+ 1` Integral Bound, Euclidean Ball Specialization, and FTC Bridge -/

section Corollaries

/-- Inhomogeneous `+ 1` integral form of Cazenave--Lions interpolation: using `x ^ (1 / p) ≤ 1 + x`
for `p > 1` and `x ≥ 0`, the uniform `L^lam(μ)` bound takes the form
`‖v t‖_{L^lam(μ)} ≤ C * (1 + ∫ τ in Icc t₀ (t₀ + 1), (‖v τ‖_β ^ α + ‖dv τ‖_δ ^ γ))`. -/
theorem exists_cazenaveLions_integral_add_one_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {α β γ δ lam : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ) :
    ∃ C > 0, ∀ (t₀ : ℝ) (v dv : ℝ → Ω → ℝ),
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ) →
      AEStronglyMeasurable (Function.uncurry dv) ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ) →
      (∀ t ∈ Icc t₀ (t₀ + 1), AEStronglyMeasurable (v t) μ) →
      (∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
        ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
          v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x) →
      (∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ) →
      IntegrableOn
        (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume →
      (∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ) →
      IntegrableOn
        (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume →
      ∀ t ∈ Icc t₀ (t₀ + 1),
        MemLp (v t) (ENNReal.ofReal lam) μ ∧
        (eLpNorm (v t) (ENNReal.ofReal lam) μ).toReal ≤
          C * (1 + ∫ τ in Icc t₀ (t₀ + 1),
            ((eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α +
              (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_cazenaveLions_bound (μ := μ) hα hβ hγ hδ hδβ hlam0 hlam
  have rpow_inv_le_one_add : ∀ {p x : ℝ}, 1 < p → 0 ≤ x → x ^ (1 / p) ≤ 1 + x := by
    intro p x hp hx
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hinv_nn : 0 ≤ 1 / p := one_div_nonneg.2 hp0.le
    have hinv_le : 1 / p ≤ 1 := (div_le_one hp0).2 hp.le
    rcases le_total x 1 with hx1 | hx1
    · exact (Real.rpow_le_one hx hx1 hinv_nn).trans (by linarith)
    · calc x ^ (1 / p) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hinv_le
        _ = x := Real.rpow_one x
        _ ≤ 1 + x := by linarith
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro t₀ v dv hv_meas hdv_meas hv_t_meas hftc hv_mem hv_int hdv_mem hdv_int t ht
  obtain ⟨hmem, hle⟩ := hbound t₀ v dv hv_meas hdv_meas hv_t_meas hftc
    hv_mem hv_int hdv_mem hdv_int t ht
  refine ⟨hmem, hle.trans ?_⟩
  set I₁ := ∫ τ in Icc t₀ (t₀ + 1), (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α
  set I₂ := ∫ τ in Icc t₀ (t₀ + 1), (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg γ
  have hsum : ∫ τ in Icc t₀ (t₀ + 1),
      ((eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α +
        (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) = I₁ + I₂ :=
    integral_add hv_int hdv_int
  rw [hsum]
  have h1 := rpow_inv_le_one_add hα hI₁
  have h2 := rpow_inv_le_one_add hγ hI₂
  nlinarith

/-- Euclidean ball specialization of the Cazenave--Lions interpolation inequality on
`Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R` with Lebesgue measure. -/
theorem exists_cazenaveLions_bound_ball (N : ℕ) (R : ℝ)
    {α β γ δ lam : ℝ} (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hδβ : δ ≤ β)
    (hlam0 : 0 < lam) (hlam : lam < cazenaveLionsExponent α β γ δ) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (Metric.ball 0 R)
    ∃ C > 0, ∀ (t₀ : ℝ) (v dv : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ) →
      AEStronglyMeasurable (Function.uncurry dv) ((volume.restrict (Icc t₀ (t₀ + 1))).prod μ) →
      (∀ t ∈ Icc t₀ (t₀ + 1), AEStronglyMeasurable (v t) μ) →
      (∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
        ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
          v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x) →
      (∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (v τ) (ENNReal.ofReal β) μ) →
      IntegrableOn
        (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc t₀ (t₀ + 1)) volume →
      (∀ᵐ τ ∂volume.restrict (Icc t₀ (t₀ + 1)), MemLp (dv τ) (ENNReal.ofReal δ) μ) →
      IntegrableOn
        (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc t₀ (t₀ + 1)) volume →
      ∀ t ∈ Icc t₀ (t₀ + 1),
        MemLp (v t) (ENNReal.ofReal lam) μ ∧
        (eLpNorm (v t) (ENNReal.ofReal lam) μ).toReal ≤
          C * ((∫ τ in Icc t₀ (t₀ + 1),
              (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) ^ (1 / α) +
            (∫ τ in Icc t₀ (t₀ + 1),
              (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) ^ (1 / γ)) := by
  have : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (Metric.ball 0 R)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_ball_lt_top⟩
  exact exists_cazenaveLions_bound hα hβ hγ hδ hδβ hlam0 hlam

/-- Classical-derivative bridge: if for `μ`-a.e. `x` the function `τ ↦ v τ x` has derivative
`dv t x` at every `t ∈ [t₀, t₀ + 1]` and `τ ↦ dv τ x` is continuous on `[t₀, t₀ + 1]`, then the
a.e. fundamental theorem of calculus hypothesis of `exists_cazenaveLions_bound` holds. -/
theorem ftc_of_hasDerivAt_continuousOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {t₀ : ℝ} {v dv : ℝ → Ω → ℝ}
    (hderiv : ∀ᵐ x ∂μ, ∀ t ∈ Icc t₀ (t₀ + 1), HasDerivAt (fun τ ↦ v τ x) (dv t x) t)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun τ ↦ dv τ x) (Icc t₀ (t₀ + 1))) :
    ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume t₀ (t₀ + 1) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + 1), ∀ t₂ ∈ Icc t₀ (t₀ + 1),
        v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x := by
  filter_upwards [hderiv, hcont] with x hdx hcx
  have hle : t₀ ≤ t₀ + 1 := by linarith
  have hIcc_eq : uIcc t₀ (t₀ + 1) = Icc t₀ (t₀ + 1) := uIcc_of_le hle
  refine ⟨hcx.intervalIntegrable_of_Icc hle, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hsub : uIcc t₁ t₂ ⊆ Icc t₀ (t₀ + 1) := by
    rw [← hIcc_eq]
    exact uIcc_subset_uIcc (hIcc_eq ▸ ht₁) (hIcc_eq ▸ ht₂)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hdx t (hsub ht))
    ((hcx.mono hsub).intervalIntegrable)).symm

end Corollaries

/-! ### Non-Vacuity Witness and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Positive non-vacuity witness on `(0, 1)` with Lebesgue measure: the smooth space--time function
`v(t, x) = (1 + t) * x` with derivative `dv(t, x) = x` jointly satisfies every hypothesis of
`exists_cazenaveLions_bound` for `α = 6, β = 4, γ = 2, δ = 2, lam = 3` (where
`cazenaveLionsExponent 6 4 2 2 = 16 / 5 > 3`), and produces a strictly positive `L^3` norm. -/
theorem cazenaveLions_nonvacuous_witness :
    let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
    let v : ℝ → ℝ → ℝ := fun t x ↦ (1 + t) * x
    let dv : ℝ → ℝ → ℝ := fun _ x ↦ x
    (3 : ℝ) < cazenaveLionsExponent 6 4 2 2 ∧
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) ∧
      AEStronglyMeasurable (Function.uncurry dv) ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (v t) μ) ∧
      (∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume 0 1 ∧
        ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x) ∧
      (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (v τ) (ENNReal.ofReal 4) μ) ∧
      IntegrableOn
        (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal 4) μ).toReal ^ (6 : ℝ)) (Icc (0 : ℝ) 1) volume ∧
      (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (dv τ) (ENNReal.ofReal 2) μ) ∧
      IntegrableOn
        (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ)) (Icc (0 : ℝ) 1) volume ∧
      0 < (eLpNorm (v 0) (ENNReal.ofReal 3) μ).toReal := by
  intro μ v dv
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hexp : (3 : ℝ) < cazenaveLionsExponent 6 4 2 2 := by
    rw [cazenaveLionsExponent_def]; norm_num
  have hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) :=
    ((continuous_const.add continuous_fst).mul continuous_snd).aestronglyMeasurable
  have hdv_meas : AEStronglyMeasurable (Function.uncurry dv)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) := continuous_snd.aestronglyMeasurable
  have hv_t_meas : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (v t) μ := fun _ _ ↦
    (continuous_const.mul continuous_id).aestronglyMeasurable
  have hftc : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume 0 1 ∧
      ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x := by
    have h := ftc_of_hasDerivAt_continuousOn (μ := μ) (t₀ := 0) (v := v) (dv := dv)
      (.of_forall fun x t _ ↦ by
        simpa [v, dv] using ((hasDerivAt_id t).const_add 1).mul_const x)
      (.of_forall fun _ ↦ continuousOn_const)
    simpa only [zero_add] using h
  have hmem_id : ∀ {r : ℝ}, 0 < r → MemLp (fun x : ℝ ↦ x) (ENNReal.ofReal r) μ := fun _ ↦
    MemLp.of_bound continuous_id.aestronglyMeasurable 1 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le
  have hv_mem : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (v τ) (ENNReal.ofReal 4) μ :=
    .of_forall fun τ ↦ (hmem_id (by norm_num : (0 : ℝ) < 4)).const_mul (1 + τ)
  have hdv_mem : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (dv τ) (ENNReal.ofReal 2) μ :=
    .of_forall fun _ ↦ hmem_id (by norm_num : (0 : ℝ) < 2)
  have hv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal 4) μ).toReal ^ (6 : ℝ)) (Icc (0 : ℝ) 1) volume := by
    have hrew : (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal 4) μ).toReal ^ (6 : ℝ)) =
        fun τ ↦ (|1 + τ| * (eLpNorm (fun x : ℝ ↦ x) (ENNReal.ofReal 4) μ).toReal) ^ (6 : ℝ) := by
      ext τ
      have hsmul := eLpNorm_const_smul (1 + τ) (fun x : ℝ ↦ x) (ENNReal.ofReal 4) μ
      have hmul : (fun x : ℝ ↦ (1 + τ) * x) = (1 + τ) • (fun x : ℝ ↦ x) := rfl
      rw [show v τ = (1 + τ) • (fun x : ℝ ↦ x) from hmul, hsmul, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [hrew]
    refine ContinuousOn.integrableOn_Icc ?_
    exact (((continuous_const.add continuous_id).abs.mul continuous_const).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).continuousOn
  have hdv_int : IntegrableOn
      (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ)) (Icc (0 : ℝ) 1) volume := by
    simpa only [dv] using (continuousOn_const
      (c := (eLpNorm (fun x : ℝ ↦ x) (ENNReal.ofReal 2) μ).toReal ^ (2 : ℝ))).integrableOn_Icc
  have hpos : 0 < (eLpNorm (v 0) (ENNReal.ofReal 3) μ).toReal := by
    have hmem3 : MemLp (v 0) (ENNReal.ofReal 3) μ := by
      simpa [v] using hmem_id (by norm_num : (0 : ℝ) < 3)
    refine ENNReal.toReal_pos ?_ hmem3.eLpNorm_ne_top
    intro hzero
    have hae : v 0 =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (f := v 0) (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 3)).ne').1
        hzero
    have hzero_set : μ (Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun x hx ↦ show v 0 x ≠ 0 by simp [v]; linarith [hx.1])
        (by simpa [EventuallyEq, ae_iff] using hae)
    have hvol1 : μ (Ioo (0 : ℝ) 1) = 1 := by simp [μ]
    exact one_ne_zero (hvol1 ▸ hzero_set)
  exact ⟨hexp, hv_meas, hdv_meas, hv_t_meas, hftc, hv_mem, hv_int, hdv_mem, hdv_int, hpos⟩

/-- **Sharpness counterexample 1 (homogeneity / necessity of roots or `+ 1`).**
For any `1 < α, β, γ, δ` and `0 < lam`, there is NO constant `C` such that
`‖v 0‖_{L^lam(0,1)} ≤ C * ∫ τ in [0, 1], (‖v τ‖_{L^β(0,1)} ^ α + ‖dv τ‖_{L^δ(0,1)} ^ γ)`
for all constant functions `v(t, x) = c` (`c > 0`, `dv = 0`): the left-hand side scales linearly
as `c` while the right-hand side scales as `C * c ^ α = o(c)` as `c → 0⁺`. -/
theorem not_cazenaveLions_without_add_one {α β γ lam : ℝ} (δ : ℝ)
    (hα : 1 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) :
    let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
    ¬ ∃ C : ℝ, ∀ (c : ℝ), 0 < c →
      (eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal lam) μ).toReal ≤
        C * ∫ _ in Icc (0 : ℝ) 1,
          ((eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal β) μ).toReal ^ α +
            (eLpNorm (fun _ : ℝ ↦ (0 : ℝ)) (ENNReal.ofReal δ) μ).toReal ^ γ) := by
  intro μ ⟨C, hC⟩
  have hμ1 : μ univ = 1 := by simp [μ]
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have := congrArg (fun m : Measure ℝ ↦ m univ) h0
    simp [hμ1] at this
  have heLp_const : ∀ {r c : ℝ}, 0 < r → 0 < c →
      (eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal r) μ).toReal = c := by
    intro r c hr hc
    rw [eLpNorm_const c (ENNReal.ofReal_pos.2 hr).ne' hμ_ne,
      hμ1, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_pos hc,
      ENNReal.toReal_ofReal hc.le]
  have h0_norm : (eLpNorm (fun _ : ℝ ↦ (0 : ℝ)) (ENNReal.ofReal δ) μ).toReal ^ γ = 0 := by
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero, ENNReal.toReal_zero,
      Real.zero_rpow hγ.ne']
  -- For any `c > 0`, `hC c hc` simplifies to `c ≤ C * c ^ α`.
  have hineq : ∀ c : ℝ, 0 < c → c ≤ C * c ^ α := by
    intro c hc
    have h := hC c hc
    rw [heLp_const hlam hc, heLp_const hβ hc, h0_norm, add_zero,
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at h
    exact h
  have hαm1 : 0 < α - 1 := sub_pos.2 hα
  set M := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hC_le : C ≤ M := (le_max_left C 0).trans (by linarith)
  set c : ℝ := (2 * M) ^ (-(1 / (α - 1)))
  have hc_pos : 0 < c := by positivity
  have hc_pow : c ^ (α - 1) = (2 * M)⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hαm1.ne', Real.rpow_neg_one]
  have hle : c ≤ C * (c * (2 * M)⁻¹) := by
    have h := hineq c hc_pos
    rw [show c ^ α = c * c ^ (α - 1) by
      rw [← Real.rpow_one_add' hc_pos.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring,
      hc_pow] at h
    exact h
  have hle' : c ≤ c / 2 := by
    calc c ≤ C * (c * (2 * M)⁻¹) := hle
      _ ≤ M * (c * (2 * M)⁻¹) := by gcongr
      _ = c / 2 := by field_simp [hM_pos.ne']
  linarith

/-- **Sharpness counterexample 2 (necessity of `δ ≤ β`, or `lam ≤ β` when `β < δ`).**
Whenever `1 < α, β, γ, δ` satisfy `β < δ`, the Cazenave--Lions exponent satisfies
`β < cazenaveLionsExponent α β γ δ`, and for every `lam` in the open interval
`(β, cazenaveLionsExponent α β γ δ)` there exists a time-independent function
`v(t, x) = x ^ (-r)` on `(0, 1)` (with `dv = 0`) that satisfies ALL space--time integrability
and FTC hypotheses on `[0, 1] × (0, 1)` yet fails to belong to `L^lam(0, 1)`. -/
theorem not_cazenaveLions_of_lt_delta {α β γ δ lam : ℝ}
    (hα : 1 < α) (hβ : 1 < β) (hγ : 1 < γ) (hδ : 1 < δ) (hβδ : β < δ)
    (hlam_gt : β < lam) :
    let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
    β < cazenaveLionsExponent α β γ δ ∧
      ∃ (v dv : ℝ → ℝ → ℝ),
        AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) ∧
        AEStronglyMeasurable (Function.uncurry dv) ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (v t) μ) ∧
        (∀ᵐ x ∂μ, IntervalIntegrable (fun τ ↦ dv τ x) volume 0 1 ∧
          ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
            v t₂ x - v t₁ x = ∫ τ in t₁..t₂, dv τ x) ∧
        (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (v τ) (ENNReal.ofReal β) μ) ∧
        IntegrableOn
          (fun τ ↦ (eLpNorm (v τ) (ENNReal.ofReal β) μ).toReal ^ α) (Icc (0 : ℝ) 1) volume ∧
        (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), MemLp (dv τ) (ENNReal.ofReal δ) μ) ∧
        IntegrableOn
          (fun τ ↦ (eLpNorm (dv τ) (ENNReal.ofReal δ) μ).toReal ^ γ) (Icc (0 : ℝ) 1) volume ∧
        ¬ MemLp (v 0) (ENNReal.ofReal lam) μ := by
  intro μ
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hlam0 : 0 < lam := hβ0.trans hlam_gt
  refine ⟨lt_cazenaveLionsExponent_of_lt hα0 hβ0 hγ hδ0 hβδ, ?_⟩
  set r : ℝ := (1 / lam + 1 / β) / 2
  have h1lam_lt_1β : 1 / lam < 1 / β := one_div_lt_one_div_of_lt hβ0 hlam_gt
  have hr_gt : 1 / lam < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 / β := by dsimp only [r]; linarith
  have hr_β : -1 < -r * β := by linarith [(lt_div_iff₀ hβ0).1 hr_lt]
  have hr_lam : -r * lam ≤ -1 := by linarith [(div_lt_iff₀ hlam0).1 hr_gt]
  let g : ℝ → ℝ := fun x ↦ x ^ (-r)
  let v : ℝ → ℝ → ℝ := fun _ x ↦ g x
  let dv : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hg_meas : Measurable g := measurable_id.pow_const (-r)
  have hpow_int : ∀ p : ℝ,
      ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-r * p)) := fun p ↦
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 (-r)),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx.1 (-r)), ← Real.rpow_mul hx.1.le]
  have hg_mem_β : MemLp g (ENNReal.ofReal β) μ := by
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hβ0),
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hβ0).ne'
        ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hβ0.le,
      hpow_int β, TauCeti.lintegral_ofReal_rpow_Ioo hr_β zero_le_one]
    exact ENNReal.ofReal_lt_top
  have hg_not_lam : ¬ MemLp g (ENNReal.ofReal lam) μ := by
    intro hmem
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hlam0).ne'
      ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable).1 hmem.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hlam0.le, hpow_int lam] at hlt
    have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ (-r * lam) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using Real.rpow_nonneg hx.1.le _
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-r * lam)) (Ioo 0 1) volume :=
      (lintegral_ofReal_ne_top_iff_integrable
        (measurable_id.pow_const (-r * lam)).aestronglyMeasurable hnn).1 hlt.ne
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hint]
  refine ⟨v, dv, (hg_meas.comp measurable_snd).aestronglyMeasurable,
    aestronglyMeasurable_const, fun _ _ ↦ hg_meas.aestronglyMeasurable, ?_,
    .of_forall fun _ ↦ hg_mem_β,
    (continuousOn_const (c := (eLpNorm g (ENNReal.ofReal β) μ).toReal ^ α)).integrableOn_Icc,
    .of_forall fun _ ↦ MemLp.zero,
    (continuousOn_const
      (c := (eLpNorm (fun _ : ℝ ↦ (0 : ℝ)) (ENNReal.ofReal δ) μ).toReal ^ γ)).integrableOn_Icc,
    hg_not_lam⟩
  exact .of_forall fun x ↦ ⟨intervalIntegrable_const, fun _ _ _ _ ↦ by simp [v, dv]⟩

end WitnessesAndSharpness

end MeasureTheory

