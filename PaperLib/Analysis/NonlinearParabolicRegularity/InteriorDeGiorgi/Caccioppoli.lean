module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.CompactSupport

/-!
# Classical Parabolic Drift Solutions and Local Truncation Caccioppoli Estimates

Introduces `PDE.IsClassicalParabolicDriftSolOn` on
`Ioi 0 ×ˢ ball 0 R ⊆ ℝ × EuclideanSpace ℝ (Fin N)` (with time-shifted
`PDE.IsClassicalParabolicDriftSolOnIoi`) and proves the localized upper-truncation Caccioppoli
energy estimate for interior parabolic De Giorgi regularity.

## Main declarations

* `PDE.IsClassicalParabolicDriftSolOnIoi`, `PDE.isClassicalParabolicDriftSolOnIoi_def`,
  `PDE.IsClassicalParabolicDriftSolOnIoi.neg`, `PDE.IsClassicalParabolicDriftSolOnIoi.timeShift`
* `PDE.IsClassicalParabolicDriftSolOn`, `PDE.isClassicalParabolicDriftSolOn_def`,
  `PDE.IsClassicalParabolicDriftSolOn.neg`, `PDE.IsClassicalParabolicDriftSolOn.timeShift`
* `PDE.smoothPosPart`, `PDE.smoothPosPartDeriv`, `PDE.smoothPosPartPrim`
* `PDE.caccioppoliSpatialCutoff`, `PDE.caccioppoliTimeCutoff`, `PDE.caccioppoliCutoffConst`,
  `PDE.caccioppoli_energy_truncation`

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Classical parabolic drift-diffusion solution predicate -/

section ClassicalPredicate

/-- Time-shifted classical solution predicate for `∂_t v - Δ v + ⟪b, ∇ v⟫ = H` on the open
parabolic cylinder `Ioi s₀ ×ˢ ball 0 R` in `ℝ × EuclideanSpace ℝ (Fin N)`. -/
@[expose] def IsClassicalParabolicDriftSolOnIoi {N : ℕ} (s₀ R : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Ioi s₀ ×ˢ ball 0 R) ∧
  (∀ t > s₀, ContDiffOn ℝ 2 (v t) (ball 0 R)) ∧
  ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (v z.1) z.2) (Ioi s₀ ×ˢ ball 0 R) ∧
  ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (v z.1) z.2) (Ioi s₀ ×ˢ ball 0 R) ∧
  ∃ vt : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
    ContinuousOn (Function.uncurry vt) (Ioi s₀ ×ˢ ball 0 R) ∧
    (∀ t > s₀, ∀ x ∈ ball 0 R, HasDerivAt (fun s ↦ v s x) (vt t x) t) ∧
    (∀ t > s₀, ∀ x ∈ ball 0 R, vt t x - Δ (v t) x + ⟪b t x, ∇ (v t) x⟫_ℝ = H t x)

/-- Definitional unfolding of `IsClassicalParabolicDriftSolOnIoi`. -/
theorem isClassicalParabolicDriftSolOnIoi_def {N : ℕ} (s₀ R : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalParabolicDriftSolOnIoi s₀ R b H v =
      (ContinuousOn (Function.uncurry v) (Ioi s₀ ×ˢ ball 0 R) ∧
      (∀ t > s₀, ContDiffOn ℝ 2 (v t) (ball 0 R)) ∧
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (v z.1) z.2) (Ioi s₀ ×ˢ ball 0 R) ∧
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (v z.1) z.2) (Ioi s₀ ×ˢ ball 0 R) ∧
      ∃ vt : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
        ContinuousOn (Function.uncurry vt) (Ioi s₀ ×ˢ ball 0 R) ∧
        (∀ t > s₀, ∀ x ∈ ball 0 R, HasDerivAt (fun s ↦ v s x) (vt t x) t) ∧
        (∀ t > s₀, ∀ x ∈ ball 0 R, vt t x - Δ (v t) x + ⟪b t x, ∇ (v t) x⟫_ℝ = H t x)) := rfl

/-- Classical solution predicate for `∂_t v - Δ v + ⟪b, ∇ v⟫ = H` on `Ioi 0 ×ˢ ball 0 R`. -/
@[expose] def IsClassicalParabolicDriftSolOn {N : ℕ} (R : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsClassicalParabolicDriftSolOnIoi 0 R b H v

/-- Definitional unfolding of `IsClassicalParabolicDriftSolOn`. -/
theorem isClassicalParabolicDriftSolOn_def {N : ℕ} (R : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalParabolicDriftSolOn R b H v = IsClassicalParabolicDriftSolOnIoi 0 R b H v := rfl

/-- Sign reversal on `Ioi s₀ ×ˢ ball 0 R`: if `v` solves with `(b, H)`, then `-v` solves with
`(b, -H)`. -/
theorem IsClassicalParabolicDriftSolOnIoi.neg {N : ℕ} {s₀ R : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOnIoi s₀ R b H v) :
    IsClassicalParabolicDriftSolOnIoi s₀ R b (fun t x ↦ -H t x) (fun t x ↦ -v t x) := by
  rcases hv with ⟨hcont, hc2, hgrad, hlap, vt, hvt_cont, hvt_deriv, hpde⟩
  refine ⟨hcont.neg, fun t ht ↦ (hc2 t ht).neg, ?_, ?_, fun t x ↦ -vt t x, hvt_cont.neg,
    fun t ht x hx ↦ (hvt_deriv t ht x hx).neg, fun t ht x hx ↦ ?_⟩
  · exact hgrad.neg.congr fun z _ ↦ TauCeti.gradient_neg
  · exact hlap.neg.congr fun z _ ↦ by
      change Δ (-(v z.1)) z.2 = -Δ (v z.1) z.2; simp [laplacian_neg]
  · change -vt t x - Δ (-(v t)) x + ⟪b t x, ∇ (-(v t)) x⟫_ℝ = -H t x
    rw [laplacian_neg, Pi.neg_apply, TauCeti.gradient_neg, inner_neg_right]
    linarith [hpde t ht x hx]

/-- Sign reversal on `Ioi 0 ×ˢ ball 0 R`. -/
theorem IsClassicalParabolicDriftSolOn.neg {N : ℕ} {R : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v) :
    IsClassicalParabolicDriftSolOn R b (fun t x ↦ -H t x) (fun t x ↦ -v t x) :=
  IsClassicalParabolicDriftSolOnIoi.neg hv

/-- Time-shift invariance: shifting a solution on `Ioi s₀ ×ˢ ball 0 R` by `s₀` produces a
solution on `Ioi 0 ×ˢ ball 0 R`. -/
theorem IsClassicalParabolicDriftSolOnIoi.timeShift {N : ℕ} {s₀ R : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOnIoi s₀ R b H v) :
    IsClassicalParabolicDriftSolOn R (fun t x ↦ b (t + s₀) x) (fun t x ↦ H (t + s₀) x)
      (fun t x ↦ v (t + s₀) x) := by
  rcases hv with ⟨hcont, hc2, hgrad, hlap, vt, hvt_cont, hvt_deriv, hpde⟩
  let shift : ℝ × EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin N) := fun z ↦ (z.1 + s₀, z.2)
  have hsc : Continuous shift := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hsm : MapsTo shift (Ioi 0 ×ˢ ball 0 R) (Ioi s₀ ×ˢ ball 0 R) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    ⟨show s₀ < t + s₀ by linarith [mem_Ioi.mp ht], hx⟩
  refine ⟨ContinuousOn.comp (f := shift) (g := Function.uncurry v) hcont hsc.continuousOn hsm,
    fun t ht ↦ hc2 (t + s₀) (by linarith),
    ContinuousOn.comp (f := shift) (g := fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (v z.1) z.2)
      hgrad hsc.continuousOn hsm,
    ContinuousOn.comp (f := shift) (g := fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (v z.1) z.2)
      hlap hsc.continuousOn hsm,
    fun t x ↦ vt (t + s₀) x,
    ContinuousOn.comp (f := shift) (g := Function.uncurry vt) hvt_cont hsc.continuousOn hsm,
    fun t ht x hx ↦ by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hvt_deriv (t + s₀) (by linarith) x hx).comp t ((hasDerivAt_id t).add_const s₀),
    fun t ht x hx ↦ hpde (t + s₀) (by linarith) x hx⟩

/-- Alias for time-shifting a solution from `Ioi s₀ ×ˢ ball 0 R` to `Ioi 0 ×ˢ ball 0 R`. -/
theorem IsClassicalParabolicDriftSolOn.timeShift {N : ℕ} {s₀ R : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOnIoi s₀ R b H v) :
    IsClassicalParabolicDriftSolOn R (fun t x ↦ b (t + s₀) x) (fun t x ↦ H (t + s₀) x)
      (fun t x ↦ v (t + s₀) x) :=
  hv.timeShift

end ClassicalPredicate

/-! ### Smooth `C^1` approximation to the positive part `(u)_+` -/

section SmoothPosPart

/-- Smooth `C^1` monotone approximation `h_ε(u) = (√(u² + ε²) - ε) 1_{u > 0}` to `max u 0`. -/
@[expose] def smoothPosPart (ε u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.sqrt (u ^ 2 + ε ^ 2) - ε

/-- Derivative `h_ε'(u) = (u / √(u² + ε²)) 1_{u > 0}` of `smoothPosPart ε`. -/
@[expose] def smoothPosPartDeriv (ε u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u / Real.sqrt (u ^ 2 + ε ^ 2)

/-- Antiderivative `H_ε(u) = ∫_0^u h_ε(r) dr` of `smoothPosPart ε`. -/
@[expose] def smoothPosPartPrim (ε u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..u, smoothPosPart ε r

@[simp] lemma smoothPosPart_zero (ε : ℝ) : smoothPosPart ε 0 = 0 := by simp [smoothPosPart]

@[simp] lemma smoothPosPartDeriv_zero (ε : ℝ) : smoothPosPartDeriv ε 0 = 0 := by
  simp [smoothPosPartDeriv]

@[simp] lemma smoothPosPartPrim_zero (ε : ℝ) : smoothPosPartPrim ε 0 = 0 := by
  simp [smoothPosPartPrim]

lemma smoothPosPart_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 ≤ smoothPosPart ε u := by
  unfold smoothPosPart; split_ifs with h
  · exact le_rfl
  · have : Real.sqrt (ε ^ 2) ≤ Real.sqrt (u ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq hε.le] at this; linarith

lemma smoothPosPart_le_max {ε : ℝ} (hε : 0 < ε) (u : ℝ) : smoothPosPart ε u ≤ max u 0 := by
  unfold smoothPosPart; split_ifs with h
  · exact le_max_right _ _
  · have hu : 0 < u := lt_of_not_ge h
    have hsq : Real.sqrt (u ^ 2 + ε ^ 2) ≤ u + ε :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact (by linarith : Real.sqrt (u ^ 2 + ε ^ 2) - ε ≤ u).trans (le_max_left _ _)

lemma smoothPosPartDeriv_nonneg {ε : ℝ} (u : ℝ) : 0 ≤ smoothPosPartDeriv ε u := by
  unfold smoothPosPartDeriv; split_ifs with h
  · exact le_rfl
  · have hu : 0 < u := lt_of_not_ge h; positivity

lemma smoothPosPartDeriv_le_one {ε : ℝ} (hε : 0 < ε) (u : ℝ) : smoothPosPartDeriv ε u ≤ 1 := by
  unfold smoothPosPartDeriv; split_ifs with h
  · exact zero_le_one
  · have hu : 0 < u := lt_of_not_ge h
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), Real.le_sqrt hu.le (by positivity)]
    nlinarith

/-- Singularity-free Young ratio bound `h_ε(u)^2 ≤ h_ε'(u) * (max u 0)^2` for all `ε > 0`. -/
lemma smoothPosPart_sq_le_deriv_mul_max_sq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    smoothPosPart ε u ^ 2 ≤ smoothPosPartDeriv ε u * (max u 0) ^ 2 := by
  unfold smoothPosPart smoothPosPartDeriv; split_ifs with h
  · simp
  · have hu : 0 < u := lt_of_not_ge h
    set r : ℝ := Real.sqrt (u ^ 2 + ε ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = u ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have hu_le_r : u ≤ r := by rw [Real.le_sqrt hu.le (by positivity)]; nlinarith
    have hrat : r - ε = u ^ 2 / (r + ε) := by rw [eq_div_iff (by linarith)]; nlinarith
    rw [max_eq_left hu.le, hrat, div_pow, div_mul_eq_mul_div,
      div_le_div_iff₀ (sq_pos_of_pos (by linarith)) hr_pos]
    have h2 : r ^ 2 ≤ (r + ε) ^ 2 := by nlinarith
    have h3 : u ^ 2 * r ≤ r ^ 2 * u := by
      have : u * r ≤ r * r := mul_le_mul_of_nonneg_right hu_le_r hr_pos.le
      nlinarith
    calc (u ^ 2) ^ 2 * r = u ^ 2 * (u ^ 2 * r) := by ring
      _ ≤ u ^ 2 * (r ^ 2 * u) := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
      _ = u * u ^ 2 * r ^ 2 := by ring
      _ ≤ u * u ^ 2 * (r + ε) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma hasDerivAt_smoothPosPart {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (smoothPosPart ε) (smoothPosPartDeriv ε u) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hev : smoothPosPart ε =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun y hy ↦ by
        simp [smoothPosPart, (mem_Iio.mp hy).le]
    rw [smoothPosPartDeriv, ite_eq_left hneg.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [smoothPosPartDeriv, ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t _ ↦ ?_))
      (by simpa using ((continuous_abs.tendsto (0 : ℝ)).div_const ε).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, smoothPosPart, le_refl, ↓reduceIte, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv]
    split_ifs with ht
    · rw [abs_zero, mul_zero]; positivity
    · have ht_pos : 0 < t := lt_of_not_ge ht
      set r : ℝ := Real.sqrt (t ^ 2 + ε ^ 2)
      have hr_ge : ε ≤ r := by
        have : Real.sqrt (ε ^ 2) ≤ Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hε.le] at this
      have hr_sub : r - ε = t ^ 2 / (r + ε) := by
        rw [eq_div_iff (by linarith)]
        have : r ^ 2 = t ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      rw [abs_of_nonneg (sub_nonneg.mpr hr_ge), abs_of_pos ht_pos, hr_sub,
        show t⁻¹ * (t ^ 2 / (r + ε)) = t / (r + ε) by field_simp]
      exact div_le_div_of_nonneg_left ht_pos.le hε (by linarith)
  · have hev : smoothPosPart ε =ᶠ[𝓝 u] fun y ↦ Real.sqrt (y ^ 2 + ε ^ 2) - ε :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ by
        simp [smoothPosPart, not_le.mpr (mem_Ioi.mp hy)]
    rw [smoothPosPartDeriv, ite_eq_right (not_le.mpr hpos)]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ε ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const (ε ^ 2))
    have hrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + ε ^ 2) - ε)
        (2 * u / (2 * Real.sqrt (u ^ 2 + ε ^ 2))) u := by
      simpa using (hsq.sqrt (by positivity)).sub_const ε
    refine (hrt.congr_deriv ?_).congr_of_eventuallyEq hev
    have hr : Real.sqrt (u ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp

lemma continuous_smoothPosPartDeriv {ε : ℝ} (hε : 0 < ε) : Continuous (smoothPosPartDeriv ε) := by
  have h1 : Continuous (fun u : ℝ ↦ max u 0 / Real.sqrt ((max u 0) ^ 2 + ε ^ 2)) :=
    (continuous_id.max continuous_const).div
      ((((continuous_id.max continuous_const).pow 2).add continuous_const).sqrt)
      fun u ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine h1.congr fun u ↦ ?_
  unfold smoothPosPartDeriv; split_ifs with h
  · simp [max_eq_right h]
  · simp [max_eq_left (lt_of_not_ge h).le]

lemma contDiff_smoothPosPart {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (smoothPosPart ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_smoothPosPart hε u).differentiableAt, ?_⟩
  rw [show deriv (smoothPosPart ε) = smoothPosPartDeriv ε from
    funext fun u ↦ (hasDerivAt_smoothPosPart hε u).deriv]
  exact continuous_smoothPosPartDeriv hε

lemma hasDerivAt_smoothPosPartPrim {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (smoothPosPartPrim ε) (smoothPosPart ε u) u := by
  have hcont : Continuous (smoothPosPart ε) := (contDiff_smoothPosPart hε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt

lemma continuous_smoothPosPartPrim {ε : ℝ} (hε : 0 < ε) : Continuous (smoothPosPartPrim ε) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_smoothPosPartPrim hε u).continuousAt

lemma smoothPosPartPrim_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 ≤ smoothPosPartPrim ε u := by
  unfold smoothPosPartPrim
  rcases le_or_gt u 0 with h | h
  · rw [intervalIntegral.integral_of_ge h,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [smoothPosPart, hx.2], neg_zero]
  · exact intervalIntegral.integral_nonneg h.le fun r _ ↦ smoothPosPart_nonneg hε r

lemma smoothPosPartPrim_le_half_max_sq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    smoothPosPartPrim ε u ≤ (1 / 2) * (max u 0) ^ 2 := by
  unfold smoothPosPartPrim
  rcases le_or_gt u 0 with h | h
  · rw [intervalIntegral.integral_of_ge h,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [smoothPosPart, hx.2], neg_zero]
    positivity
  · rw [max_eq_left h.le]
    have hle : ∫ r in (0 : ℝ)..u, smoothPosPart ε r ≤ ∫ r in (0 : ℝ)..u, r :=
      intervalIntegral.integral_mono_on h.le
        ((contDiff_smoothPosPart hε).continuous.intervalIntegrable 0 u)
        (continuous_id.intervalIntegrable 0 u) fun r hr ↦
        (smoothPosPart_le_max hε r).trans_eq (max_eq_left hr.1)
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ (1 / 2) * r ^ 2) (f' := fun r : ℝ ↦ r)
      (fun x _ ↦ ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 u)
    linarith

lemma half_max_sq_sub_le_smoothPosPartPrim {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (1 / 2) * (max u 0) ^ 2 - ε * max u 0 ≤ smoothPosPartPrim ε u := by
  unfold smoothPosPartPrim
  rcases le_or_gt u 0 with h | h
  · rw [max_eq_right h, intervalIntegral.integral_of_ge h,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [smoothPosPart, hx.2]]
    norm_num
  · rw [max_eq_left h.le]
    have hge : ∫ r in (0 : ℝ)..u, (r - ε) ≤ ∫ r in (0 : ℝ)..u, smoothPosPart ε r :=
      intervalIntegral.integral_mono_on h.le
        ((continuous_id.sub continuous_const).intervalIntegrable 0 u)
        ((contDiff_smoothPosPart hε).continuous.intervalIntegrable 0 u) fun r hr ↦ by
        unfold smoothPosPart; split_ifs with hr0
        · linarith
        · have : r ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
            rw [Real.le_sqrt hr.1 (by positivity)]; nlinarith
          linarith
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ (1 / 2) * r ^ 2 - ε * r) (f' := fun r : ℝ ↦ r - ε)
      (fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_id x).const_mul ε)).congr_deriv (by ring))
      ((continuous_id.sub continuous_const).intervalIntegrable 0 u)
    linarith

lemma tendsto_smoothPosPartPrim {u : ℝ} :
    Tendsto (fun n : ℕ ↦ smoothPosPartPrim (1 / ((n : ℝ) + 1)) u) atTop
      (𝓝 ((1 / 2) * (max u 0) ^ 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ ↦ (1 / 2) * (max u 0) ^ 2 - (1 / ((n : ℝ) + 1)) * max u 0)
    (h := fun _ ↦ (1 / 2) * (max u 0) ^ 2) ?_ tendsto_const_nhds
    (fun n ↦ half_max_sq_sub_le_smoothPosPartPrim (by positivity) u)
    (fun n ↦ smoothPosPartPrim_le_half_max_sq (by positivity) u)
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (max u 0))

lemma tendsto_smoothPosPartDeriv {u : ℝ} :
    Tendsto (fun n : ℕ ↦ smoothPosPartDeriv (1 / ((n : ℝ) + 1)) u) atTop
      (𝓝 (if u ≤ 0 then 0 else 1)) := by
  by_cases h : u ≤ 0
  · simp [smoothPosPartDeriv, h]
  · simp only [smoothPosPartDeriv, h, ↓reduceIte]
    have hu : 0 < u := lt_of_not_ge h
    have hrad0 : Tendsto (fun n : ℕ ↦ Real.sqrt (u ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (Real.sqrt (u ^ 2 + 0 ^ 2))) :=
      ((tendsto_const_nhds (x := u ^ 2)).add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)).sqrt
    have hrad : Tendsto (fun n : ℕ ↦ Real.sqrt (u ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 u) := by
      simpa [Real.sqrt_sq hu.le] using hrad0
    have hdiv := (tendsto_const_nhds (x := u)).div hrad hu.ne'
    rwa [div_self hu.ne'] at hdiv

end SmoothPosPart

/-! ### Smooth radial spatial and temporal cutoffs for Caccioppoli -/

section Cutoffs

/-- Smooth radial spatial cutoff equal to `1` on `closedBall 0 r₁` and `0` outside `ball 0 r₂`. -/
@[expose] def caccioppoliSpatialCutoff {N : ℕ} (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

/-- Smooth temporal ramp equal to `0` on `(-∞, t_a]` and `1` on `[t_a', ∞)`. -/
@[expose] def caccioppoliTimeCutoff (t_a t_a' t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t_a) / (t_a' - t_a))

lemma exists_smoothTransition_deriv_bound :
    ∃ M > 0, ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M := by
  have h1_supp : ∀ t ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition t = 0 := fun t ht ↦ by
    rcases not_and_or.mp ht with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds (lt_of_not_ge hlt)) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds (lt_of_not_ge hgt)) fun s hs ↦
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
  have hc1 : Continuous (deriv Real.smoothTransition) :=
    ((Real.smoothTransition.contDiff (n := 2)).deriv' (n := 1)).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc1.continuousOn (s := Icc 0 1))
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (show |deriv Real.smoothTransition t| ≤ M by
      simpa only [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
  · rw [h1_supp t ht, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)

/-- Named universal constant `caccioppoliCutoffConst > 0` bounding first derivatives of
`caccioppoliSpatialCutoff` and `caccioppoliTimeCutoff`. -/
@[expose] def caccioppoliCutoffConst : ℝ :=
  2 * Classical.choose exists_smoothTransition_deriv_bound

lemma caccioppoliCutoffConst_pos : 0 < caccioppoliCutoffConst := by
  unfold caccioppoliCutoffConst
  have := (Classical.choose_spec exists_smoothTransition_deriv_bound).1
  positivity

lemma abs_deriv_smoothTransition_le (u : ℝ) :
    |deriv Real.smoothTransition u| ≤ caccioppoliCutoffConst / 2 := by
  unfold caccioppoliCutoffConst
  have := (Classical.choose_spec exists_smoothTransition_deriv_bound).2 u
  linarith

lemma contDiff_caccioppoliSpatialCutoff {N : ℕ} (r₁ r₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (caccioppoliSpatialCutoff (N := N) r₁ r₂) := by
  unfold caccioppoliSpatialCutoff
  have hnorm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnorm_sq).div_const _)

lemma caccioppoliSpatialCutoff_mem_Icc {N : ℕ} (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    caccioppoliSpatialCutoff r₁ r₂ x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma caccioppoliSpatialCutoff_eq_one {N : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ‖x‖ ≤ r₁) : caccioppoliSpatialCutoff r₁ r₂ x = 1 := by
  unfold caccioppoliSpatialCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith : 0 < r₂ ^ 2 - r₁ ^ 2), one_mul]; nlinarith [norm_nonneg x]

lemma caccioppoliSpatialCutoff_eq_zero {N : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : r₂ ≤ ‖x‖) : caccioppoliSpatialCutoff r₁ r₂ x = 0 := by
  unfold caccioppoliSpatialCutoff
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith : 0 ≤ r₂ ^ 2 - r₁ ^ 2)

lemma tsupport_caccioppoliSpatialCutoff_subset_closedBall {N : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    tsupport (caccioppoliSpatialCutoff (N := N) r₁ r₂) ⊆ closedBall 0 r₂ := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
  by_contra h; exact hx (caccioppoliSpatialCutoff_eq_zero hr₁ hlt (lt_of_not_ge h).le)

lemma hasCompactSupport_caccioppoliSpatialCutoff {N : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hlt : r₁ < r₂) :
    HasCompactSupport (caccioppoliSpatialCutoff (N := N) r₁ r₂) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hlt)

lemma norm_gradient_caccioppoliSpatialCutoff_le {N : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hlt : r₁ < r₂) (x : EuclideanSpace ℝ (Fin N)) :
    ‖∇ (caccioppoliSpatialCutoff r₁ r₂) x‖ ≤ caccioppoliCutoffConst / (r₂ - r₁) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  set δ : ℝ := r₂ ^ 2 - r₁ ^ 2
  have hδ_pos : 0 < δ := by nlinarith
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ from
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
    exact ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [real_inner_comm]; ring)
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (r₂ ^ 2 - ‖y‖ ^ 2) / δ)
      ((-(2 * δ⁻¹)) • innerSL ℝ x) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ r₂ ^ 2 - ‖y‖ ^ 2)
        (0 - (2 : ℝ) • innerSL ℝ x) x := (hasFDerivAt_const (r₂ ^ 2) x).sub hsq
    have h1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (r₂ ^ 2 - ‖y‖ ^ 2) / δ)
        (δ⁻¹ • (0 - (2 : ℝ) • innerSL ℝ x)) x := by
      simpa only [← div_eq_inv_mul] using hsub.const_mul δ⁻¹
    refine h1'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, sub_apply, zero_apply, smul_eq_mul]; ring
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / δ)) ((r₂ ^ 2 - ‖x‖ ^ 2) / δ) :=
    ((Real.smoothTransition.contDiff (n := 2)).differentiable (by decide) _).hasDerivAt
  have hcomp : HasFDerivAt (caccioppoliSpatialCutoff r₁ r₂)
      (deriv Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / δ) • ((-(2 * δ⁻¹)) • innerSL ℝ x)) x :=
    hT.comp_hasFDerivAt x harg
  rw [hcomp.fderiv]
  by_cases hx : ‖x‖ ≤ r₂
  · have hr₂_pos : 0 < r₂ := lt_trans hr₁ hlt
    have hLx : ‖innerSL ℝ x‖ ≤ r₂ :=
      ContinuousLinearMap.opNorm_le_bound _ hr₂_pos.le fun v ↦ by
        rw [Real.norm_eq_abs, innerSL_apply_apply]
        exact (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
    have hsm : ‖deriv Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / δ) •
        ((-(2 * δ⁻¹)) • innerSL ℝ x)‖ ≤
        |deriv Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / δ)| * (2 * δ⁻¹ * r₂) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * δ⁻¹)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLx (by positivity : 0 ≤ 2 * δ⁻¹)) (abs_nonneg _)
    refine hsm.trans ?_
    have hratio : 2 * δ⁻¹ * r₂ ≤ 2 / (r₂ - r₁) := by
      rw [show 2 * δ⁻¹ * r₂ = (2 * r₂) / δ by ring, div_le_div_iff₀ hδ_pos (sub_pos.mpr hlt)]
      dsimp [δ]; nlinarith
    calc |deriv Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / δ)| * (2 * δ⁻¹ * r₂)
        ≤ (caccioppoliCutoffConst / 2) * (2 / (r₂ - r₁)) :=
          mul_le_mul (abs_deriv_smoothTransition_le _) hratio
            (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hδ_pos.le)) hr₂_pos.le)
            (by linarith [caccioppoliCutoffConst_pos])
      _ = caccioppoliCutoffConst / (r₂ - r₁) := by ring
  · have hx_gt : r₂ < ‖x‖ := lt_of_not_ge hx
    have hneg : (r₂ ^ 2 - ‖x‖ ^ 2) / δ < 0 := div_neg_of_neg_of_pos (by nlinarith) hδ_pos
    have h0 : deriv Real.smoothTransition ((r₂ ^ 2 - ‖x‖ ^ 2) / δ) = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 ((r₂ ^ 2 - ‖x‖ ^ 2) / δ)] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun u hu ↦
          Real.smoothTransition.zero_of_nonpos hu.le
      rw [hev.deriv_eq, deriv_const]
    rw [h0, zero_smul, norm_zero]
    exact div_nonneg caccioppoliCutoffConst_pos.le (sub_pos.mpr hlt).le

lemma contDiff_caccioppoliTimeCutoff (t_a t_a' : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (caccioppoliTimeCutoff t_a t_a') :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma caccioppoliTimeCutoff_mem_Icc (t_a t_a' t : ℝ) :
    caccioppoliTimeCutoff t_a t_a' t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma caccioppoliTimeCutoff_eq_zero {t_a t_a' t : ℝ} (hlt : t_a < t_a') (ht : t ≤ t_a) :
    caccioppoliTimeCutoff t_a t_a' t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma caccioppoliTimeCutoff_eq_one {t_a t_a' t : ℝ} (hlt : t_a < t_a') (ht : t_a' ≤ t) :
    caccioppoliTimeCutoff t_a t_a' t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith))

lemma abs_deriv_caccioppoliTimeCutoff_le {t_a t_a' : ℝ} (hlt : t_a < t_a') (t : ℝ) :
    |deriv (caccioppoliTimeCutoff t_a t_a') t| ≤ caccioppoliCutoffConst / (t_a' - t_a) := by
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - t_a) / (t_a' - t_a))) ((t - t_a) / (t_a' - t_a)) :=
    ((Real.smoothTransition.contDiff (n := 2)).differentiable (by decide) _).hasDerivAt
  have harg : HasDerivAt (fun s : ℝ ↦ (s - t_a) / (t_a' - t_a)) (1 / (t_a' - t_a)) t := by
    simpa using ((hasDerivAt_id t).sub_const t_a).div_const (t_a' - t_a)
  have hcomp : HasDerivAt (caccioppoliTimeCutoff t_a t_a')
      (deriv Real.smoothTransition ((t - t_a) / (t_a' - t_a)) * (1 / (t_a' - t_a))) t :=
    hT.comp t harg
  rw [hcomp.deriv, abs_mul, abs_of_pos (one_div_pos.mpr (sub_pos.mpr hlt))]
  have hpos : 0 < caccioppoliCutoffConst / (t_a' - t_a) :=
    div_pos caccioppoliCutoffConst_pos (sub_pos.mpr hlt)
  calc |deriv Real.smoothTransition ((t - t_a) / (t_a' - t_a))| * (1 / (t_a' - t_a))
      ≤ (caccioppoliCutoffConst / 2) * (1 / (t_a' - t_a)) :=
        mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (by positivity)
    _ = (caccioppoliCutoffConst / (t_a' - t_a)) / 2 := by ring
    _ ≤ caccioppoliCutoffConst / (t_a' - t_a) := by linarith

end Cutoffs

/-! ### Green's identity on a ball and local truncation Caccioppoli estimate -/

section Caccioppoli

/-- Green's first identity on `ball 0 R`: if `u` is `C^2` on `ball 0 R` and `ψ` is `C^1` on
`EuclideanSpace ℝ (Fin N)` with `tsupport ψ ⊆ ball 0 R`, then
`∫ x in ball 0 R, ⟪∇ u x, ∇ ψ x⟫ = -∫ x in ball 0 R, ψ x * Δ u x`. -/
lemma setIntegral_inner_gradient_eq_neg_mul_laplacian_ball {N : ℕ} {R : ℝ}
    {u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (hψ : ContDiff ℝ 1 ψ)
    (hψ_supp : tsupport ψ ⊆ ball 0 R) (hψ_cpt : HasCompactSupport ψ) :
    ∫ x in ball 0 R, ⟪∇ u x, ∇ ψ x⟫_ℝ = -∫ x in ball 0 R, ψ x * Δ u x := by
  have hgreen := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun x hx ↦ hu.contDiffAt (isOpen_ball.mem_nhds (hψ_supp hx))) hψ hψ_cpt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hψ_supp h), inner_zero_right],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp h), zero_mul],
    hgreen]

private lemma integrableOn_ball_of_continuousOn_closedBall {N : ℕ} {r₂ R : ℝ} (hr₂R : r₂ < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closedBall 0 r₂))
    (h0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, f x = 0) :
    IntegrableOn f (ball 0 R) volume := by
  have hcl : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).indicator f) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.integrableOn_compact (μ := volume) (isCompact_closedBall _ r₂))
  rw [← integrable_indicator_iff measurableSet_ball]
  refine hcl.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
  · simp [indicator_of_mem hx, indicator_of_mem (closedBall_subset_ball hr₂R hx)]
  · by_cases hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
    · simp [indicator_of_notMem hx, indicator_of_mem hxB, h0 x hx]
    · simp [indicator_of_notMem hx, indicator_of_notMem hxB]

private lemma setIntegral_ball_eq_closedBall {N : ℕ} {r₂ R : ℝ} (hr₂R : r₂ < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, f x = 0) :
    ∫ x in ball 0 R, f x = ∫ x in closedBall 0 r₂, f x := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
  · simp [indicator_of_mem hx, indicator_of_mem (closedBall_subset_ball hr₂R hx)]
  · by_cases hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R
    · simp [indicator_of_notMem hx, indicator_of_mem hxB, h0 x hx]
    · simp [indicator_of_notMem hx, indicator_of_notMem hxB]

private lemma prod_restrict_eq_volume_restrict {N : ℕ} (s : Set ℝ)
    (t : Set (EuclideanSpace ℝ (Fin N))) :
    (volume.restrict s).prod (volume.restrict t) =
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin N))).restrict (s ×ˢ t) := by
  change (volume.restrict s).prod (volume.restrict t) = (volume.prod volume).restrict (s ×ˢ t)
  exact Measure.prod_restrict s t

private lemma sq_mul_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (a * b) ^ 2 ≤ 1 := by
  have h1 : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  have h2 : a * b ≤ 1 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  nlinarith

/-- Purely algebraic pointwise Young absorption for the Caccioppoli test integrand. -/
private lemma caccioppoli_pointwise_young
    {u h_e h_e' H_e gv gη ζ ζ' η μ₁ b_gv H_val g_val v_abs gη_inner : ℝ}
    (hζ_nn : 0 ≤ ζ) (hη_nn : 0 ≤ η) (hμ₁ : 0 ≤ μ₁) (hgv_nn : 0 ≤ gv) (hgη_nn : 0 ≤ gη)
    (hhe_nn : 0 ≤ h_e) (hhe'_nn : 0 ≤ h_e') (hhe_le : h_e ≤ max u 0)
    (hhe_sq : h_e ^ 2 ≤ h_e' * (max u 0) ^ 2) (hHe_nn : 0 ≤ H_e)
    (hHe_le : 2 * H_e ≤ (max u 0) ^ 2) (hb_le : -b_gv ≤ μ₁ * gv)
    (hH_le : H_val ≤ g_val * (v_abs + 1)) (hg_nn : 0 ≤ g_val) (hv_abs_nn : 0 ≤ v_abs)
    (hinner_le : -gη_inner ≤ gv * gη) :
    -(3 / 4) * (h_e' * gv ^ 2 * (ζ * η) ^ 2) - 2 * h_e * ζ ^ 2 * η * gη_inner -
      h_e * b_gv * (ζ * η) ^ 2 + h_e * H_val * (ζ * η) ^ 2 + 2 * H_e * ζ * ζ' * η ^ 2 ≤
    (8 * gη ^ 2 * ζ ^ 2 + |ζ'| * ζ * η ^ 2 + 2 * μ₁ ^ 2 * (ζ * η) ^ 2) * (max u 0) ^ 2 +
      g_val * (v_abs + 1) * max u 0 * (ζ * η) ^ 2 := by
  set φ := ζ * η; set um := max u 0; set s := Real.sqrt h_e'
  have hum_nn : 0 ≤ um := le_max_right _ _
  have hhe_sqrt : h_e ≤ s * um := by
    have h1 := Real.sqrt_le_sqrt hhe_sq
    rwa [Real.sqrt_sq hhe_nn, Real.sqrt_mul hhe'_nn, Real.sqrt_sq hum_nn] at h1
  have hsq' : s ^ 2 = h_e' := Real.sq_sqrt hhe'_nn
  have ht1 : -2 * h_e * ζ ^ 2 * η * gη_inner ≤
      (1 / 4) * (h_e' * gv ^ 2 * φ ^ 2) + 4 * gη ^ 2 * ζ ^ 2 * um ^ 2 := by
    have h1 : -2 * h_e * ζ ^ 2 * η * gη_inner ≤ 2 * (s * um) * ζ ^ 2 * η * (gv * gη) := by
      have : 0 ≤ 2 * h_e * ζ ^ 2 * η := by positivity
      have : 0 ≤ ζ ^ 2 * η * (gv * gη) := by positivity
      nlinarith
    have h3 : (s * gv * (ζ * η) / 2 - 2 * gη * ζ * um) ^ 2 ≥ 0 := sq_nonneg _
    have h4 : (s * gv * (ζ * η) / 2 - 2 * gη * ζ * um) ^ 2 =
        (1 / 4) * (h_e' * gv ^ 2 * (ζ * η) ^ 2) + 4 * gη ^ 2 * ζ ^ 2 * um ^ 2 -
          2 * (s * um) * ζ ^ 2 * η * (gv * gη) := by
      calc _ = s ^ 2 * gv ^ 2 * (ζ * η) ^ 2 / 4 + 4 * gη ^ 2 * ζ ^ 2 * um ^ 2 -
              2 * (s * um) * ζ ^ 2 * η * (gv * gη) := by ring
        _ = _ := by rw [hsq']; ring
    linarith
  have ht2 : -h_e * b_gv * φ ^ 2 ≤
      (1 / 2) * (h_e' * gv ^ 2 * φ ^ 2) + (1 / 2) * μ₁ ^ 2 * φ ^ 2 * um ^ 2 := by
    have h1 : -h_e * b_gv * φ ^ 2 ≤ (s * um) * (μ₁ * gv) * φ ^ 2 := by
      have : 0 ≤ h_e * φ ^ 2 := by positivity
      have : 0 ≤ μ₁ * gv * φ ^ 2 := by positivity
      nlinarith
    have h3 : (s * gv * φ - μ₁ * φ * um) ^ 2 ≥ 0 := sq_nonneg _
    have h4 : (s * gv * φ - μ₁ * φ * um) ^ 2 =
        h_e' * gv ^ 2 * φ ^ 2 + μ₁ ^ 2 * φ ^ 2 * um ^ 2 - 2 * ((s * um) * (μ₁ * gv) * φ ^ 2) := by
      calc _ = s ^ 2 * gv ^ 2 * φ ^ 2 + μ₁ ^ 2 * φ ^ 2 * um ^ 2 -
              2 * ((s * um) * (μ₁ * gv) * φ ^ 2) := by ring
        _ = _ := by rw [hsq']
    linarith
  have ht3 : h_e * H_val * φ ^ 2 ≤ g_val * (v_abs + 1) * um * φ ^ 2 := by
    have hgv1 : 0 ≤ g_val * (v_abs + 1) := mul_nonneg hg_nn (by linarith)
    calc h_e * H_val * φ ^ 2 ≤ h_e * (g_val * (v_abs + 1)) * φ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le hhe_nn) (sq_nonneg _)
      _ = (g_val * (v_abs + 1)) * h_e * φ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhe_le hgv1) (sq_nonneg _)
  have ht4 : 2 * H_e * ζ * ζ' * η ^ 2 ≤ |ζ'| * ζ * η ^ 2 * um ^ 2 := by
    have : 0 ≤ 2 * H_e * ζ * η ^ 2 := by positivity
    have : 0 ≤ ζ * |ζ'| * η ^ 2 := by positivity
    nlinarith [le_abs_self ζ', hHe_le]
  have : 0 ≤ gη ^ 2 * ζ ^ 2 * um ^ 2 := by positivity
  have : 0 ≤ μ₁ ^ 2 * φ ^ 2 * um ^ 2 := by positivity
  linarith

/-- Single time-slice Caccioppoli inequality for the `C^1` positive-part approximation `h_ε`. -/
private lemma caccioppoli_slice_approx {N : ℕ} {R μ₁ k r₁ r₂ t_a t_a' s ε : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H g v vt : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hc2 : ContDiffOn ℝ 2 (v s) (ball 0 R))
    (hgrad_c : ContinuousOn (∇ (v s)) (ball 0 R))
    (hlap_c : ContinuousOn (Δ (v s)) (ball 0 R))
    (hvt_c : ContinuousOn (vt s) (ball 0 R))
    (hpde : ∀ x ∈ ball 0 R, vt s x - Δ (v s) x + ⟪b s x, ∇ (v s) x⟫_ℝ = H s x)
    (hμ₁ : 0 ≤ μ₁)
    (hb : ∀ x ∈ ball 0 R, ‖b s x‖ ≤ μ₁)
    (hH : ∀ x ∈ ball 0 R, |H s x| ≤ g s x * (|v s x| + 1))
    (hg_nn : ∀ x ∈ ball 0 R, 0 ≤ g s x)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (hε : 0 < ε)
    (hgs_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      g s x * (|v s x| + 1) * max (v s x - k) 0 *
        (caccioppoliTimeCutoff t_a t_a' s * caccioppoliSpatialCutoff r₁ r₂ x) ^ 2)
      (ball 0 R) volume) :
    let η := caccioppoliSpatialCutoff (N := N) r₁ r₂
    let ζ := caccioppoliTimeCutoff t_a t_a'
    let F' : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      smoothPosPart ε (v s x - k) * vt s x * (ζ s * η x) ^ 2 +
        smoothPosPartPrim ε (v s x - k) * (2 * ζ s * deriv ζ s * (η x) ^ 2)
    (∫ x in ball 0 R, F' x) +
      (1 / 4) * (∫ x in ball 0 R,
        smoothPosPartDeriv ε (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2) ≤
    (∫ x in ball 0 R,
        (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
          2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) +
    (∫ x in ball 0 R,
        g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2) := by
  classical
  intro η ζ F'
  let h_e := smoothPosPart ε
  let h_e' := smoothPosPartDeriv ε
  let H_e := smoothPosPartPrim ε
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_caccioppoliSpatialCutoff r₁ r₂
  have hη_cd1 : ContDiff ℝ 1 η := hη_cd.of_le (by simp)
  have hη_ts_cl : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  have hη_ts_B : tsupport η ⊆ ball 0 R := hη_ts_cl.trans (closedBall_subset_ball hr₂R)
  have hη_Icc : ∀ x, η x ∈ Icc (0 : ℝ) 1 := caccioppoliSpatialCutoff_mem_Icc r₁ r₂
  have hζ_Icc : ζ s ∈ Icc (0 : ℝ) 1 := caccioppoliTimeCutoff_mem_Icc t_a t_a' s
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ if x ∈ ball 0 R then h_e (v s x - k) * (ζ s * η x) ^ 2 else 0
  have hψ_c1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport η
    · have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R := hη_ts_B hx
      have hev : ψ =ᶠ[𝓝 x] fun y ↦ h_e (v s y - k) * (ζ s * η y) ^ 2 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hxB) fun y hy ↦ ite_eq_left hy
      have hv1 : ContDiffAt ℝ 1 (v s) x :=
        (hc2.of_le one_le_two).contDiffAt (isOpen_ball.mem_nhds hxB)
      exact (((contDiff_smoothPosPart hε).contDiffAt.comp x (hv1.sub contDiffAt_const)).mul
        ((contDiffAt_const.mul hη_cd1.contDiffAt).pow 2)).congr_of_eventuallyEq hev
    · have hev : ψ =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by
        simp only [ψ, Pi.zero_apply] at hy ⊢; split_ifs <;> simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ_ts_cl : tsupport ψ ⊆ closedBall 0 r₂ := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hx
    by_contra h
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ h (hη_ts_cl hm)
    exact hx (by simp [ψ, hη0])
  have hψ_ts_B : tsupport ψ ⊆ ball 0 R := hψ_ts_cl.trans (closedBall_subset_ball hr₂R)
  have hψ_cpt : HasCompactSupport ψ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).of_isClosed_subset
      (isClosed_tsupport _) hψ_ts_cl
  have hψ_grad : ∀ x ∈ ball 0 R,
      ∇ ψ x = (h_e' (v s x - k) * (ζ s * η x) ^ 2) • ∇ (v s) x +
        (2 * h_e (v s x - k) * (ζ s) ^ 2 * η x) • ∇ η x := fun x hxB ↦ by
    have hev : ψ =ᶠ[𝓝 x] fun y ↦ h_e (v s y - k) * (ζ s * η y) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hxB) fun y hy ↦ ite_eq_left hy
    have hvf : HasFDerivAt (v s) (fderiv ℝ (v s) x) x :=
      ((hc2.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hxB)).hasFDerivAt
    have hηf : HasFDerivAt η (fderiv ℝ η x) x := (hη_cd1.differentiable one_ne_zero x).hasFDerivAt
    have h1 : HasFDerivAt (fun y ↦ h_e (v s y - k)) (h_e' (v s x - k) • fderiv ℝ (v s) x) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_smoothPosPart hε (v s x - k)).comp_hasFDerivAt x (hvf.sub_const k)
    have h2 : HasFDerivAt (fun y ↦ (ζ s * η y) ^ 2) ((2 * (ζ s) ^ 2 * η x) • fderiv ℝ η x) x := by
      have ha : HasFDerivAt (fun y ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x := by
        simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
          (hasDerivAt_pow 2 (η x)).comp_hasFDerivAt x hηf
      have hb' := ha.const_mul ((ζ s) ^ 2)
      rw [show (fun y ↦ (ζ s) ^ 2 * (η y) ^ 2) = fun y ↦ (ζ s * η y) ^ 2 from
        funext fun y ↦ by ring] at hb'
      exact hb'.congr_fderiv (by ext w; simp [smul_apply]; ring)
    have hprod : HasFDerivAt (fun y ↦ h_e (v s y - k) * (ζ s * η y) ^ 2)
        (h_e (v s x - k) • ((2 * (ζ s) ^ 2 * η x) • fderiv ℝ η x) +
          (ζ s * η x) ^ 2 • (h_e' (v s x - k) • fderiv ℝ (v s) x)) x :=
      h1.mul h2
    have hfd_eq : fderiv ℝ ψ x =
        (h_e' (v s x - k) * (ζ s * η x) ^ 2) • fderiv ℝ (v s) x +
        (2 * h_e (v s x - k) * (ζ s) ^ 2 * η x) • fderiv ℝ η x := by
      rw [hev.fderiv_eq, hprod.fderiv]
      ext w; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    simp only [gradient, hfd_eq, map_add, map_smul]
  have hgreen := setIntegral_inner_gradient_eq_neg_mul_laplacian_ball hc2 hψ_c1 hψ_ts_B hψ_cpt
  have hgreen' : ∫ x in ball 0 R, h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2 =
      -∫ x in ball 0 R, ⟪∇ (v s) x, ∇ ψ x⟫_ℝ := by
    have h1 : ∫ x in ball 0 R, ψ x * Δ (v s) x =
        ∫ x in ball 0 R, h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by simp only [ψ, ite_eq_left hx]; ring
    linarith
  have hη0_out : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  have hηg0_out : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, ∇ η x = 0 := fun x hx ↦
    TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  have hvs_c : ContinuousOn (v s) (closedBall 0 r₂) :=
    hc2.continuousOn.mono (closedBall_subset_ball hr₂R)
  have hgv_c : ContinuousOn (∇ (v s)) (closedBall 0 r₂) :=
    hgrad_c.mono (closedBall_subset_ball hr₂R)
  have hhe_c : ContinuousOn (fun x ↦ h_e (v s x - k)) (closedBall 0 r₂) :=
    (contDiff_smoothPosPart hε).continuous.comp_continuousOn (hvs_c.sub continuousOn_const)
  have hhe'_c : ContinuousOn (fun x ↦ h_e' (v s x - k)) (closedBall 0 r₂) :=
    (continuous_smoothPosPartDeriv hε).comp_continuousOn (hvs_c.sub continuousOn_const)
  have hHe_c : ContinuousOn (fun x ↦ H_e (v s x - k)) (closedBall 0 r₂) :=
    (continuous_smoothPosPartPrim hε).comp_continuousOn (hvs_c.sub continuousOn_const)
  have hηg_c : Continuous (∇ η) := hη_cd1.continuous_gradient one_ne_zero
  have hF'_int_s : IntegrableOn F' (ball 0 R) volume :=
    integrableOn_ball_of_continuousOn_closedBall hr₂R
      (((hhe_c.mul (hvt_c.mono (closedBall_subset_ball hr₂R))).mul
          ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2)).add
        (hHe_c.mul (continuousOn_const.mul (hη_cd.continuous.continuousOn.pow 2))))
      fun x hx ↦ by simp [F', hη0_out x hx]
  have hgrad_int_s : IntegrableOn (fun x ↦ h_e' (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2)
      (ball 0 R) volume :=
    integrableOn_ball_of_continuousOn_closedBall hr₂R
      ((hhe'_c.mul (hgv_c.norm.pow 2)).mul
        ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2))
      fun x hx ↦ by simp [hη0_out x hx]
  have hlap_int_s : IntegrableOn (fun x ↦ h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2)
      (ball 0 R) volume :=
    integrableOn_ball_of_continuousOn_closedBall hr₂R
      ((hhe_c.mul (hlap_c.mono (closedBall_subset_ball hr₂R))).mul
        ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2))
      fun x hx ↦ by simp [hη0_out x hx]
  have hinner_int_s : IntegrableOn (fun x ↦ ⟪∇ (v s) x, ∇ ψ x⟫_ℝ) (ball 0 R) volume :=
    integrableOn_ball_of_continuousOn_closedBall hr₂R
      (hgv_c.inner (hψ_c1.continuous_gradient one_ne_zero).continuousOn)
      fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hψ_ts_cl h), inner_zero_right]
  have hmax_rhs_int_s : IntegrableOn (fun x ↦
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) (ball 0 R) volume :=
    integrableOn_ball_of_continuousOn_closedBall hr₂R
      (((((continuousOn_const.mul (hηg_c.continuousOn.norm.pow 2)).mul continuousOn_const).add
        (continuousOn_const.mul (hη_cd.continuous.continuousOn.pow 2))).add
        (continuousOn_const.mul ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2))).mul
        (((continuous_id.max continuous_const).comp_continuousOn
          (hvs_c.sub continuousOn_const)).pow 2))
      fun x hx ↦ by simp [hη0_out x hx, hηg0_out x hx]
  have hpt : ∀ x ∈ ball 0 R,
      (F' x - h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2 - ⟪∇ (v s) x, ∇ ψ x⟫_ℝ +
        (1 / 4) * (h_e' (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2)) ≤
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2 +
      g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2 := fun x hxB ↦ by
    have hinner_exp : ⟪∇ (v s) x, ∇ ψ x⟫_ℝ =
        h_e' (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2 +
          2 * h_e (v s x - k) * (ζ s) ^ 2 * η x * ⟪∇ (v s) x, ∇ η x⟫_ℝ := by
      rw [hψ_grad x hxB, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    have hpde_x : vt s x - Δ (v s) x = H s x - ⟪b s x, ∇ (v s) x⟫_ℝ := by linarith [hpde x hxB]
    have hcomb : F' x - h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2 - ⟪∇ (v s) x, ∇ ψ x⟫_ℝ +
        (1 / 4) * (h_e' (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2) =
        -(3 / 4) * (h_e' (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2)
          - 2 * h_e (v s x - k) * (ζ s) ^ 2 * η x * ⟪∇ (v s) x, ∇ η x⟫_ℝ
          - h_e (v s x - k) * ⟪b s x, ∇ (v s) x⟫_ℝ * (ζ s * η x) ^ 2
          + h_e (v s x - k) * H s x * (ζ s * η x) ^ 2
          + 2 * H_e (v s x - k) * ζ s * deriv ζ s * (η x) ^ 2 := by
      rw [hinner_exp]; dsimp only [F', h_e, h_e', H_e]
      rw [show smoothPosPart ε (v s x - k) * vt s x * (ζ s * η x) ^ 2 +
          smoothPosPartPrim ε (v s x - k) * (2 * ζ s * deriv ζ s * (η x) ^ 2) -
          smoothPosPart ε (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2 =
          smoothPosPart ε (v s x - k) * (vt s x - Δ (v s) x) * (ζ s * η x) ^ 2 +
          2 * smoothPosPartPrim ε (v s x - k) * ζ s * deriv ζ s * (η x) ^ 2 by ring, hpde_x]
      ring
    rw [hcomb]
    exact caccioppoli_pointwise_young hζ_Icc.1 (hη_Icc x).1 hμ₁ (norm_nonneg _) (norm_nonneg _)
      (smoothPosPart_nonneg hε _) (smoothPosPartDeriv_nonneg _) (smoothPosPart_le_max hε _)
      (smoothPosPart_sq_le_deriv_mul_max_sq hε _) (smoothPosPartPrim_nonneg hε _)
      (by linarith [smoothPosPartPrim_le_half_max_sq hε (v s x - k)])
      ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb x hxB) (norm_nonneg _))))
      ((le_abs_self _).trans (hH x hxB)) (hg_nn x hxB) (abs_nonneg _)
      ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))
  have hsub1 : IntegrableOn (fun x ↦
      F' x - h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2) (ball 0 R) volume :=
    hF'_int_s.sub hlap_int_s
  have hsub2 : IntegrableOn (fun x ↦
      F' x - h_e (v s x - k) * Δ (v s) x * (ζ s * η x) ^ 2 - ⟪∇ (v s) x, ∇ ψ x⟫_ℝ)
      (ball 0 R) volume :=
    hsub1.sub hinner_int_s
  have hle_int := integral_mono_ae (hsub2.add (hgrad_int_s.const_mul (1 / 4)))
    (hmax_rhs_int_s.add hgs_int)
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB using hpt x hxB)
  simp only [Pi.add_apply] at hle_int
  rw [integral_add hsub2 (hgrad_int_s.const_mul (1 / 4)), integral_sub hsub1 hinner_int_s,
    integral_sub hF'_int_s hlap_int_s, integral_const_mul,
    integral_add hmax_rhs_int_s hgs_int] at hle_int
  linarith [hgreen']

/-- Time derivative of the smooth truncated energy `s ↦ ∫_{B_R} H_ε(v(s) - k) (ζ(s) η)²`. -/
private lemma hasDerivAt_smooth_energy {N : ℕ} {R k r₁ r₂ t_a t_a' t_b s ε : ℝ}
    {v vt : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ ball 0 R))
    (hc2 : ∀ t > 0, ContDiffOn ℝ 2 (v t) (ball 0 R))
    (hvt_cont : ContinuousOn (Function.uncurry vt) (Ioi 0 ×ˢ ball 0 R))
    (hvt_deriv : ∀ t > 0, ∀ x ∈ ball 0 R, HasDerivAt (fun r ↦ v r x) (vt t x) t)
    (hk : 0 ≤ k) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (ht_a : 0 < t_a) (ht_a' : t_a < t_a') (hε : 0 < ε) (hs : s ∈ Icc t_a t_b) :
    let η := caccioppoliSpatialCutoff (N := N) r₁ r₂
    let ζ := caccioppoliTimeCutoff t_a t_a'
    HasDerivAt
      (fun r ↦ ∫ x in ball 0 R, smoothPosPartPrim ε (v r x - k) * (ζ r * η x) ^ 2)
      (∫ x in ball 0 R, (smoothPosPart ε (v s x - k) * vt s x * (ζ s * η x) ^ 2 +
        smoothPosPartPrim ε (v s x - k) * (2 * ζ s * deriv ζ s * (η x) ^ 2))) s := by
  intro η ζ
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_caccioppoliSpatialCutoff r₁ r₂
  have hη_ts_cl : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  have hη_Icc : ∀ x, η x ∈ Icc (0 : ℝ) 1 := caccioppoliSpatialCutoff_mem_Icc r₁ r₂
  have hζ_cd1 : ContDiff ℝ 1 ζ := (contDiff_caccioppoliTimeCutoff t_a t_a').of_le (by simp)
  have hζ_Icc : ∀ r, ζ r ∈ Icc (0 : ℝ) 1 := caccioppoliTimeCutoff_mem_Icc t_a t_a'
  have hη0_out : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  have hs_pos : 0 < s := lt_of_lt_of_le ht_a hs.1
  set δ : ℝ := min (t_a / 2) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  let K_s : Set (ℝ × EuclideanSpace ℝ (Fin N)) := closedBall s δ ×ˢ closedBall 0 r₂
  have hKs_cpt : IsCompact K_s := (isCompact_closedBall s δ).prod (isCompact_closedBall 0 r₂)
  have hKs_sub : K_s ⊆ Ioi 0 ×ˢ ball 0 R := by
    rintro ⟨r, x⟩ ⟨hr, hx⟩
    have hr' : -δ ≤ r - s ∧ r - s ≤ δ := by simpa [mem_closedBall, Real.dist_eq, abs_le] using hr
    have hδ_le : δ ≤ t_a / 2 := min_le_left _ _
    have hr_pos : 0 < r := by linarith [hs.1]
    exact ⟨hr_pos, closedBall_subset_ball hr₂R hx⟩
  obtain ⟨Mv_s, hMv_s⟩ := hKs_cpt.exists_bound_of_continuousOn (hcont.mono hKs_sub)
  obtain ⟨Mvt_s, hMvt_s⟩ := hKs_cpt.exists_bound_of_continuousOn (hvt_cont.mono hKs_sub)
  set C_dt : ℝ := caccioppoliCutoffConst / (t_a' - t_a)
  have hC_dt_nn : 0 ≤ C_dt := div_nonneg caccioppoliCutoffConst_pos.le (sub_pos.mpr ht_a').le
  let B_s : ℝ := (max Mv_s 0 + k) * max Mvt_s 0 + ((1 / 2) * (max Mv_s 0 + k) ^ 2) * (2 * C_dt)
  have hBs_nn : 0 ≤ B_s := by
    have := le_max_right Mv_s 0; have := le_max_right Mvt_s 0; dsimp [B_s]; positivity
  let F : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun r x ↦ smoothPosPartPrim ε (v r x - k) * (ζ r * η x) ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun r x ↦
    smoothPosPart ε (v r x - k) * vt r x * (ζ r * η x) ^ 2 +
      smoothPosPartPrim ε (v r x - k) * (2 * ζ r * deriv ζ r * (η x) ^ 2)
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (volume.restrict (ball 0 R)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with r hr
    exact (((continuous_smoothPosPartPrim hε).comp_continuousOn
        ((hc2 r hr).continuousOn.sub continuousOn_const)).mul
      ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2)).aestronglyMeasurable
      measurableSet_ball
  have hF_int : Integrable (F s) (volume.restrict (ball 0 R)) :=
    integrableOn_ball_of_continuousOn_closedBall hr₂R
      (((continuous_smoothPosPartPrim hε).comp_continuousOn
          (((hc2 s hs_pos).continuousOn.mono (closedBall_subset_ball hr₂R)).sub
            continuousOn_const)).mul
        ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2))
      fun x hx ↦ by simp [F, hη0_out x hx]
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (ball 0 R)) := by
    have hvtr : ContinuousOn (vt s) (ball 0 R) :=
      ContinuousOn.comp (f := fun x ↦ (s, x)) (g := Function.uncurry vt) hvt_cont
        (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs_pos, hx⟩
    exact (((((contDiff_smoothPosPart hε).continuous.comp_continuousOn
        ((hc2 s hs_pos).continuousOn.sub continuousOn_const)).mul hvtr).mul
        ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2)).add
      (((continuous_smoothPosPartPrim hε).comp_continuousOn
          ((hc2 s hs_pos).continuousOn.sub continuousOn_const)).mul
        (continuousOn_const.mul (hη_cd.continuous.continuousOn.pow 2)))).aestronglyMeasurable
      measurableSet_ball
  have hF_dom : ∀ᵐ x ∂volume.restrict (ball 0 R), ∀ r ∈ ball s δ, ‖F' r x‖ ≤ B_s := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _ r hr
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
    · have hrK : (r, x) ∈ K_s := ⟨ball_subset_closedBall hr, hx⟩
      have hv_bd : |v r x| ≤ max Mv_s 0 :=
        (show |v r x| ≤ Mv_s by simpa [Real.norm_eq_abs] using hMv_s (r, x) hrK).trans
          (le_max_left _ _)
      have hvt_bd : |vt r x| ≤ max Mvt_s 0 :=
        (show |vt r x| ≤ Mvt_s by simpa [Real.norm_eq_abs] using hMvt_s (r, x) hrK).trans
          (le_max_left _ _)
      have hmax_bd : max (v r x - k) 0 ≤ max Mv_s 0 + k :=
        max_le (by linarith [le_abs_self (v r x)]) (by linarith [le_max_right Mv_s 0])
      have hhe_bd : |smoothPosPart ε (v r x - k)| ≤ max Mv_s 0 + k := by
        rw [abs_of_nonneg (smoothPosPart_nonneg hε _)]
        exact (smoothPosPart_le_max hε _).trans hmax_bd
      have hHe_bd : |smoothPosPartPrim ε (v r x - k)| ≤ (1 / 2) * (max Mv_s 0 + k) ^ 2 := by
        rw [abs_of_nonneg (smoothPosPartPrim_nonneg hε _)]
        refine (smoothPosPartPrim_le_half_max_sq hε _).trans ?_
        have : 0 ≤ max (v r x - k) 0 := le_max_right _ _
        gcongr
      have hφ2_le1 := sq_mul_le_one_of_mem_Icc (hζ_Icc r) (hη_Icc x)
      have hη2_le1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_Icc x).1, (hη_Icc x).2]
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ζ r * η x))]
        calc |smoothPosPart ε (v r x - k)| * |vt r x| * (ζ r * η x) ^ 2
            ≤ |smoothPosPart ε (v r x - k)| * |vt r x| * 1 :=
              mul_le_mul_of_nonneg_left hφ2_le1 (by positivity)
          _ ≤ (max Mv_s 0 + k) * max Mvt_s 0 := by
              rw [mul_one]
              exact mul_le_mul hhe_bd hvt_bd (abs_nonneg _) (by linarith [le_max_right Mv_s 0])
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two,
          abs_of_nonneg (hζ_Icc r).1, abs_of_nonneg (sq_nonneg (η x))]
        have h2bd : 2 * ζ r * |deriv ζ r| * (η x) ^ 2 ≤ 2 * C_dt := by
          have h1 : 2 * ζ r * |deriv ζ r| ≤ 2 * C_dt := by
            have := abs_deriv_caccioppoliTimeCutoff_le ht_a' r
            have := (hζ_Icc r).2; have := (hζ_Icc r).1; nlinarith
          have hnn : 0 ≤ 2 * ζ r * |deriv ζ r| :=
            mul_nonneg (mul_nonneg zero_le_two (hζ_Icc r).1) (abs_nonneg _)
          nlinarith [sq_nonneg (η x), hη2_le1]
        have hnn2 : 0 ≤ 2 * ζ r * |deriv ζ r| * (η x) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hζ_Icc r).1) (abs_nonneg _)) (sq_nonneg _)
        exact mul_le_mul hHe_bd h2bd hnn2 (by linarith [sq_nonneg (max Mv_s 0 + k)])
    · simp only [F', hη0_out x hx, mul_zero, zero_pow two_ne_zero, add_zero, norm_zero]
      exact hBs_nn
  have hF_hasDeriv : ∀ᵐ x ∂volume.restrict (ball 0 R), ∀ r ∈ ball s δ,
      HasDerivAt (fun y ↦ F y x) (F' r x) r := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB r hr
    have hr_pos : 0 < r := by
      have hr' : -δ < r - s ∧ r - s < δ := by simpa [mem_ball, Real.dist_eq, abs_lt] using hr
      have hδ_le : δ ≤ t_a / 2 := min_le_left _ _
      linarith [hs.1]
    have hH_d : HasDerivAt (fun y ↦ smoothPosPartPrim ε (v y x - k))
        (smoothPosPart ε (v r x - k) * vt r x) r := by
      have hsub := (hvt_deriv r hr_pos x hxB).sub_const k
      simpa only [Function.comp_def] using
        (hasDerivAt_smoothPosPartPrim hε (v r x - k)).comp r hsub
    have hζ_d : HasDerivAt ζ (deriv ζ r) r := (hζ_cd1.differentiable one_ne_zero r).hasDerivAt
    have hφ2_d : HasDerivAt (fun y ↦ (ζ y * η x) ^ 2) (2 * ζ r * deriv ζ r * (η x) ^ 2) r :=
      ((hζ_d.mul_const (η x)).pow 2).congr_deriv (by ring)
    exact hH_d.mul hφ2_d
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hδ_pos)
    hF_meas hF_int hF'_meas hF_dom
    (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)) hF_hasDeriv).2

/-- Approximate `ε`-regularized Caccioppoli energy inequality integrated over `(t_a, t)`. -/
private lemma caccioppoli_energy_approx {N : ℕ} {R μ₁ k r₁ r₂ t_a t_a' t_b t ε : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H g v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hμ₁ : 0 ≤ μ₁)
    (hb : ∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁)
    (hH : ∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1))
    (hg_nn : ∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x)
    (hk : 0 ≤ k) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (ht_a : 0 < t_a) (ht_a' : t_a < t_a') (ht_gt : t_a < t) (ht_le : t ≤ t_b) (hε : 0 < ε)
    (hg_int : IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      g z.1 z.2 * (|v z.1 z.2| + 1) * max (v z.1 z.2 - k) 0 *
        (caccioppoliTimeCutoff t_a t_a' z.1 * caccioppoliSpatialCutoff r₁ r₂ z.2) ^ 2)
      (Ioo t_a t_b ×ˢ ball 0 R) volume) :
    let η : EuclideanSpace ℝ (Fin N) → ℝ := caccioppoliSpatialCutoff r₁ r₂
    let ζ : ℝ → ℝ := caccioppoliTimeCutoff t_a t_a'
    2 * (∫ x in ball 0 R, smoothPosPartPrim ε (v t x - k) * (ζ t * η x) ^ 2) +
      (1 / 2) * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
        smoothPosPartDeriv ε (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2) ≤
    2 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
        (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
          2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) +
    2 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
        g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2) := by
  intro η ζ
  rcases hv with ⟨hcont, hc2, hgrad, hlap, vt, hvt_cont, hvt_deriv, hpde⟩
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_caccioppoliSpatialCutoff r₁ r₂
  have hη_ts_cl : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ := contDiff_caccioppoliTimeCutoff t_a t_a'
  have hζ_0 : ζ t_a = 0 := caccioppoliTimeCutoff_eq_zero ht_a' le_rfl
  have hζ'_cont : Continuous (deriv ζ) :=
    ((hζ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv' (n := 1)).continuous
  have hηg_c : Continuous (∇ η) :=
    (hη_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_gradient one_ne_zero
  have hη0_out : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  have hηg0_out : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, ∇ η x = 0 := fun x hx ↦
    TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Icc t_a t_b ×ˢ closedBall 0 r₂
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 r₂)
  have hK_sub : K ⊆ Ioi 0 ×ˢ ball 0 R := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨lt_of_lt_of_le ht_a hs.1, closedBall_subset_ball hr₂R hx⟩
  let μQ : Measure (ℝ × EuclideanSpace ℝ (Fin N)) :=
    (volume.restrict (Ioo t_a t)).prod (volume.restrict (ball 0 R))
  have hμQ_eq : μQ = volume.restrict (Ioo t_a t ×ˢ ball (0 : EuclideanSpace ℝ (Fin N)) R) :=
    prod_restrict_eq_volume_restrict _ _
  have : IsFiniteMeasure (volume.restrict (Ioo t_a t)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hsub_open : Ioo t_a t ×ˢ ball (0 : EuclideanSpace ℝ (Fin N)) R ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_trans ht_a hs.1) subset_rfl
  have hg_prod_sub : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      g z.1 z.2 * (|v z.1 z.2| + 1) * max (v z.1 z.2 - k) 0 * (ζ z.1 * η z.2) ^ 2) μQ := by
    rw [hμQ_eq]
    exact hg_int.mono_set (Set.prod_mono (Ioo_subset_Ioo le_rfl ht_le) subset_rfl)
  have hint_prod_K : ∀ f : ℝ × EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn f (Ioo t_a t ×ˢ ball 0 R) → ContinuousOn f K →
      (∀ s x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂ → f (s, x) = 0) →
      Integrable f μQ := fun f hf_open hf_K hf_zero ↦ by
    obtain ⟨Mf, hMf⟩ := hK_cpt.exists_bound_of_continuousOn hf_K
    have hm : AEStronglyMeasurable f μQ := by
      rw [hμQ_eq]; exact hf_open.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
    refine (integrable_const (max Mf 0)).mono' hm ?_
    rw [hμQ_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with ⟨s, x⟩ ⟨hs, _⟩
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
    · exact (hMf (s, x) ⟨⟨hs.1.le, hs.2.le.trans ht_le⟩, hx⟩).trans (le_max_left _ _)
    · rw [hf_zero s x hx, norm_zero]; exact le_max_right _ _
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x ↦
    smoothPosPart ε (v s x - k) * vt s x * (ζ s * η x) ^ 2 +
      smoothPosPartPrim ε (v s x - k) * (2 * ζ s * deriv ζ s * (η x) ^ 2)
  have hF'_int_cont : ContinuousOn (fun s ↦ ∫ x in ball 0 R, F' s x) (Icc t_a t) := by
    have hF'_joint : ContinuousOn (Function.uncurry F') K :=
      (((((contDiff_smoothPosPart hε).continuous.comp_continuousOn
          ((hcont.mono hK_sub).sub continuousOn_const)).mul (hvt_cont.mono hK_sub)).mul
          (((hζ_cd.continuous.comp continuous_fst).mul
            (hη_cd.continuous.comp continuous_snd)).pow 2).continuousOn).add
        (((continuous_smoothPosPartPrim hε).comp_continuousOn
            ((hcont.mono hK_sub).sub continuousOn_const)).mul
          (((continuous_const.mul (hζ_cd.continuous.comp continuous_fst)).mul
            (hζ'_cont.comp continuous_fst)).mul
            ((hη_cd.continuous.comp continuous_snd).pow 2)).continuousOn))
    refine ContinuousOn.congr ?_ (fun s _ ↦ setIntegral_ball_eq_closedBall hr₂R
      fun x hx ↦ by simp [F', hη0_out x hx])
    obtain ⟨MF', hMF'⟩ := hK_cpt.exists_bound_of_continuousOn hF'_joint
    have hcl_fin : (volume : Measure (EuclideanSpace ℝ (Fin N))) (closedBall 0 r₂) ≠ (∞ : ℝ≥0∞) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂).measure_lt_top.ne
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (μ := volume.restrict (closedBall 0 r₂))
      (bound := fun _ ↦ max MF' 0) ?_ ?_ (integrableOn_const (hs := hcl_fin)) ?_
    · intro ⟨s, hs⟩
      exact (hF'_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨⟨hs.1, hs.2.trans ht_le⟩, hx⟩).aestronglyMeasurable measurableSet_closedBall
    · intro ⟨s, hs⟩
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      exact (hMF' (s, x) ⟨⟨hs.1, hs.2.trans ht_le⟩, hx⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      have hcx : ContinuousOn (fun s : ℝ ↦ F' s x) (Icc t_a t) :=
        hF'_joint.comp (continuousOn_id.prodMk continuousOn_const)
          fun s (hs : s ∈ Icc t_a t) ↦ ⟨⟨hs.1, hs.2.trans ht_le⟩, hx⟩
      exact continuousOn_iff_continuous_domRestrict.mp hcx
  have hE_ftc : ∫ x in ball 0 R, smoothPosPartPrim ε (v t x - k) * (ζ t * η x) ^ 2 =
      ∫ s in Ioo t_a t, ∫ x in ball 0 R, F' s x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le ht_gt.le] at hs
        exact hasDerivAt_smooth_energy hcont hc2 hvt_cont hvt_deriv hk hr₁ hr₁₂ hr₂R ht_a ht_a'
          hε ⟨hs.1, hs.2.trans ht_le⟩)
      (hF'_int_cont.intervalIntegrable_of_Icc ht_gt.le)
    have hEa : ∫ x in ball 0 R, smoothPosPartPrim ε (v t_a x - k) * (ζ t_a * η x) ^ 2 = 0 := by
      simp [hζ_0]
    rw [intervalIntegral.integral_of_le ht_gt.le, integral_Ioc_eq_integral_Ioo] at h
    linarith
  have hslice_ae : ∀ᵐ s ∂volume.restrict (Ioo t_a t),
      (∫ x in ball 0 R, F' s x) +
        (1 / 4) * (∫ x in ball 0 R,
          smoothPosPartDeriv ε (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2) ≤
      (∫ x in ball 0 R,
          (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
            2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) +
      (∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ((integrable_prod_iff hg_prod_sub.aestronglyMeasurable).mp hg_prod_sub).1] with s hs hgs_int
    have hs_pos : 0 < s := lt_trans ht_a hs.1
    have hmap : MapsTo (fun x : EuclideanSpace ℝ (Fin N) ↦ (s, x)) (ball 0 R)
        (Ioi 0 ×ˢ ball 0 R) := fun x hx ↦ ⟨hs_pos, hx⟩
    have hsec : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (s, x)) (ball 0 R) :=
      continuousOn_const.prodMk continuousOn_id
    have hgc : ContinuousOn (∇ (v s)) (ball 0 R) :=
      ContinuousOn.comp (f := fun x ↦ (s, x))
        (g := fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (v z.1) z.2) hgrad hsec hmap
    have hlc : ContinuousOn (Δ (v s)) (ball 0 R) :=
      ContinuousOn.comp (f := fun x ↦ (s, x))
        (g := fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (v z.1) z.2) hlap hsec hmap
    have hvtc : ContinuousOn (vt s) (ball 0 R) :=
      ContinuousOn.comp (f := fun x ↦ (s, x)) (g := Function.uncurry vt) hvt_cont hsec hmap
    exact caccioppoli_slice_approx (hc2 s hs_pos) hgc hlc hvtc (hpde s hs_pos) hμ₁ (hb s hs_pos)
      (hH s hs_pos) (hg_nn s hs_pos) hr₁ hr₁₂ hr₂R hε hgs_int
  have hgrad_joint_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      smoothPosPartDeriv ε (v z.1 z.2 - k) * ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2) μQ :=
    hint_prod_K _
      ((((continuous_smoothPosPartDeriv hε).comp_continuousOn
          ((hcont.mono hsub_open).sub continuousOn_const)).mul
        ((hgrad.mono hsub_open).norm.pow 2)).mul
        (((hζ_cd.continuous.comp continuous_fst).mul
          (hη_cd.continuous.comp continuous_snd)).pow 2).continuousOn)
      ((((continuous_smoothPosPartDeriv hε).comp_continuousOn
          ((hcont.mono hK_sub).sub continuousOn_const)).mul
        ((hgrad.mono hK_sub).norm.pow 2)).mul
        (((hζ_cd.continuous.comp continuous_fst).mul
          (hη_cd.continuous.comp continuous_snd)).pow 2).continuousOn)
      fun _ x hx ↦ by simp [hη0_out x hx]
  have hmax_joint_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (8 * ‖∇ η z.2‖ ^ 2 * (ζ z.1) ^ 2 + |deriv ζ z.1| * ζ z.1 * (η z.2) ^ 2 +
        2 * μ₁ ^ 2 * (ζ z.1 * η z.2) ^ 2) * (max (v z.1 z.2 - k) 0) ^ 2) μQ := by
    have hcoeff_c : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
        8 * ‖∇ η z.2‖ ^ 2 * (ζ z.1) ^ 2 + |deriv ζ z.1| * ζ z.1 * (η z.2) ^ 2 +
          2 * μ₁ ^ 2 * (ζ z.1 * η z.2) ^ 2) :=
      (((continuous_const.mul ((hηg_c.comp continuous_snd).norm.pow 2)).mul
          ((hζ_cd.continuous.comp continuous_fst).pow 2)).add
        (((hζ'_cont.comp continuous_fst).abs.mul (hζ_cd.continuous.comp continuous_fst)).mul
          ((hη_cd.continuous.comp continuous_snd).pow 2))).add
        (continuous_const.mul (((hζ_cd.continuous.comp continuous_fst).mul
          (hη_cd.continuous.comp continuous_snd)).pow 2))
    exact hint_prod_K _
      (hcoeff_c.continuousOn.mul
        (((continuous_id.max continuous_const).comp_continuousOn
          ((hcont.mono hsub_open).sub continuousOn_const)).pow 2))
      (hcoeff_c.continuousOn.mul
        (((continuous_id.max continuous_const).comp_continuousOn
          ((hcont.mono hK_sub).sub continuousOn_const)).pow 2))
      fun _ x hx ↦ by simp [hη0_out x hx, hηg0_out x hx]
  have hF'_slice_int : IntegrableOn (fun s ↦ ∫ x in ball 0 R, F' s x) (Ioo t_a t) volume :=
    (hF'_int_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hgrad_slice_int : IntegrableOn (fun s ↦ ∫ x in ball 0 R,
      smoothPosPartDeriv ε (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2) (Ioo t_a t) volume :=
    hgrad_joint_int.integral_prod_left
  have hmax_slice_int : IntegrableOn (fun s ↦ ∫ x in ball 0 R,
      (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
        2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) (Ioo t_a t) volume :=
    hmax_joint_int.integral_prod_left
  have hg_slice_int : IntegrableOn (fun s ↦ ∫ x in ball 0 R,
      g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2) (Ioo t_a t) volume :=
    hg_prod_sub.integral_prod_left
  have hlhs_int : IntegrableOn (fun s ↦
      (∫ x in ball 0 R, F' s x) + (1 / 4) * ∫ x in ball 0 R,
        smoothPosPartDeriv ε (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2) (Ioo t_a t) volume :=
    hF'_slice_int.add (hgrad_slice_int.const_mul (1 / 4))
  have hrhs_int : IntegrableOn (fun s ↦
      (∫ x in ball 0 R,
          (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
            2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) +
      (∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2)) (Ioo t_a t) volume :=
    hmax_slice_int.add hg_slice_int
  have hint_s := integral_mono_ae hlhs_int hrhs_int hslice_ae
  rw [integral_add hF'_slice_int (hgrad_slice_int.const_mul (1 / 4)), integral_const_mul,
    integral_add hmax_slice_int hg_slice_int] at hint_s
  linarith

/-- **Localized smooth-cutoff parabolic Caccioppoli energy estimate for upper truncations.** -/
theorem caccioppoli_energy_truncation {N : ℕ} {R μ₁ k r₁ r₂ t_a t_a' t_b : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {H g v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : IsClassicalParabolicDriftSolOn R b H v)
    (hμ₁ : 0 ≤ μ₁)
    (hb : ∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁)
    (hH : ∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1))
    (hg_nn : ∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x)
    (hk : 0 ≤ k)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (ht_a : 0 < t_a) (ht_a' : t_a < t_a') (_ht_b : t_a' ≤ t_b)
    (hg_int : IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
      g z.1 z.2 * (|v z.1 z.2| + 1) * max (v z.1 z.2 - k) 0 *
        (caccioppoliTimeCutoff t_a t_a' z.1 * caccioppoliSpatialCutoff r₁ r₂ z.2) ^ 2)
      (Ioo t_a t_b ×ˢ ball 0 R) volume) :
    let η : EuclideanSpace ℝ (Fin N) → ℝ := caccioppoliSpatialCutoff r₁ r₂
    let ζ : ℝ → ℝ := caccioppoliTimeCutoff t_a t_a'
    ∀ t ∈ Icc t_a t_b,
      (∫ x in ball 0 R, (max (v t x - k) 0 * (ζ t * η x)) ^ 2) +
        ∫ s in Ioo t_a t, ∫ x in ball 0 R,
          (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 ≤
      4 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
          (8 * ‖∇ η x‖ ^ 2 * (ζ s) ^ 2 + |deriv ζ s| * ζ s * (η x) ^ 2 +
            2 * μ₁ ^ 2 * (ζ s * η x) ^ 2) * (max (v s x - k) 0) ^ 2) +
      4 * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
          g s x * (|v s x| + 1) * max (v s x - k) 0 * (ζ s * η x) ^ 2) := by
  intro η ζ t ht
  have hζ_0 : ζ t_a = 0 := caccioppoliTimeCutoff_eq_zero ht_a' le_rfl
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · simp [hζ_0]
  have hcont := hv.1; have hc2 := hv.2.1; have hgrad := hv.2.2.1
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_caccioppoliSpatialCutoff r₁ r₂
  have hη_ts_cl : tsupport η ⊆ closedBall 0 r₂ :=
    tsupport_caccioppoliSpatialCutoff_subset_closedBall hr₁ hr₁₂
  have hη_Icc : ∀ x, η x ∈ Icc (0 : ℝ) 1 := caccioppoliSpatialCutoff_mem_Icc r₁ r₂
  have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ := contDiff_caccioppoliTimeCutoff t_a t_a'
  have hζ_Icc : ∀ s, ζ s ∈ Icc (0 : ℝ) 1 := caccioppoliTimeCutoff_mem_Icc t_a t_a'
  have hη0_out : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη_ts_cl h)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Icc t_a t_b ×ˢ closedBall 0 r₂
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 r₂)
  have hK_sub : K ⊆ Ioi 0 ×ˢ ball 0 R := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨lt_of_lt_of_le ht_a hs.1, closedBall_subset_ball hr₂R hx⟩
  obtain ⟨Mv, hMv⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.mono hK_sub)
  obtain ⟨Mgv, hMgv⟩ := hK_cpt.exists_bound_of_continuousOn (hgrad.mono hK_sub)
  have hMv_nn : 0 ≤ max Mv 0 := le_max_right _ _
  let μQ : Measure (ℝ × EuclideanSpace ℝ (Fin N)) :=
    (volume.restrict (Ioo t_a t)).prod (volume.restrict (ball 0 R))
  have hμQ_eq : μQ = volume.restrict (Ioo t_a t ×ˢ ball (0 : EuclideanSpace ℝ (Fin N)) R) :=
    prod_restrict_eq_volume_restrict _ _
  have : IsFiniteMeasure (volume.restrict (Ioo t_a t)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hsub_open : Ioo t_a t ×ˢ ball (0 : EuclideanSpace ℝ (Fin N)) R ⊆ Ioi 0 ×ˢ ball 0 R :=
    Set.prod_mono (fun s hs ↦ lt_trans ht_a hs.1) subset_rfl
  have hlim_t : Tendsto (fun n : ℕ ↦
      ∫ x in ball 0 R, smoothPosPartPrim (1 / ((n : ℝ) + 1)) (v t x - k) * (ζ t * η x) ^ 2)
      atTop (𝓝 (∫ x in ball 0 R, (1 / 2) * (max (v t x - k) 0) ^ 2 * (ζ t * η x) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / 2) * (max Mv 0 + k) ^ 2)
      (fun n ↦ (((continuous_smoothPosPartPrim
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).comp_continuousOn
          ((hc2 t (lt_trans ht_a ht_gt)).continuousOn.sub continuousOn_const)).mul
          ((continuousOn_const.mul hη_cd.continuous.continuousOn).pow 2)).aestronglyMeasurable
        measurableSet_ball)
      (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)) (fun n ↦ ?_)
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x _
          exact tendsto_smoothPosPartPrim.mul_const _)
    have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
    · have hv_bd : |v t x| ≤ max Mv 0 :=
        (show |v t x| ≤ Mv by simpa [Real.norm_eq_abs] using hMv (t, x) ⟨ht, hx⟩).trans
          (le_max_left _ _)
      have hmax_bd : max (v t x - k) 0 ≤ max Mv 0 + k :=
        max_le (by linarith [le_abs_self (v t x)]) (by linarith [hMv_nn])
      rw [Real.norm_of_nonneg (mul_nonneg (smoothPosPartPrim_nonneg hεn _) (sq_nonneg _))]
      calc smoothPosPartPrim (1 / ((n : ℝ) + 1)) (v t x - k) * (ζ t * η x) ^ 2
          ≤ smoothPosPartPrim (1 / ((n : ℝ) + 1)) (v t x - k) * 1 :=
            mul_le_mul_of_nonneg_left (sq_mul_le_one_of_mem_Icc (hζ_Icc t) (hη_Icc x))
              (smoothPosPartPrim_nonneg hεn _)
        _ ≤ (1 / 2) * (max (v t x - k) 0) ^ 2 := by
            rw [mul_one]; exact smoothPosPartPrim_le_half_max_sq hεn _
        _ ≤ (1 / 2) * (max Mv 0 + k) ^ 2 := by
            have : 0 ≤ max (v t x - k) 0 := le_max_right _ _; gcongr
    · rw [hη0_out x hx, mul_zero, zero_pow two_ne_zero, mul_zero, norm_zero]; positivity
  have hlim_grad : Tendsto (fun n : ℕ ↦
      ∫ s in Ioo t_a t, ∫ x in ball 0 R,
        smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2)
      atTop (𝓝 (∫ s in Ioo t_a t, ∫ x in ball 0 R,
        (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2)) := by
    have hdom_n : ∀ n : ℕ,
        ∀ᵐ z ∂μQ, ‖smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v z.1 z.2 - k) *
          ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2‖ ≤ (max Mgv 0) ^ 2 := fun n ↦ by
      have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [hμQ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨s, x⟩ ⟨hs, _⟩
      dsimp only
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
      · have hgv_bd : ‖∇ (v s) x‖ ≤ max Mgv 0 :=
          (hMgv (s, x) ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hx⟩).trans (le_max_left _ _)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (smoothPosPartDeriv_nonneg _)
          (sq_nonneg _)) (sq_nonneg _))]
        have h1 : smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v s x - k) * ‖∇ (v s) x‖ ^ 2 ≤
            ‖∇ (v s) x‖ ^ 2 := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (smoothPosPartDeriv_le_one hεn (v s x - k)) (sq_nonneg _)
        have h2 := mul_le_mul h1 (sq_mul_le_one_of_mem_Icc (hζ_Icc s) (hη_Icc x))
          (sq_nonneg _) (sq_nonneg _)
        have hsqle : ‖∇ (v s) x‖ ^ 2 ≤ (max Mgv 0) ^ 2 := by gcongr
        linarith
      · simp [hη0_out x hx]
    have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
        smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v z.1 z.2 - k) *
          ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2) μQ := fun n ↦ by
      rw [hμQ_eq]
      exact ((((continuous_smoothPosPartDeriv
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).comp_continuousOn
          ((hcont.mono hsub_open).sub continuousOn_const)).mul
        ((hgrad.mono hsub_open).norm.pow 2)).mul
        (((hζ_cd.continuous.comp continuous_fst).mul
          (hη_cd.continuous.comp continuous_snd)).pow 2).continuousOn).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)
    have hlim_prod : Tendsto (fun n : ℕ ↦
        ∫ z, smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v z.1 z.2 - k) *
          ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2 ∂μQ)
        atTop (𝓝 (∫ z, (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) *
          (ζ z.1 * η z.2) ^ 2 ∂μQ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max Mgv 0) ^ 2)
        hmeas_n (integrable_const _) hdom_n (Eventually.of_forall fun ⟨s, x⟩ ↦ ?_)
      have hlim1 := ((tendsto_smoothPosPartDeriv (u := v s x - k)).mul_const
        (‖∇ (v s) x‖ ^ 2)).mul_const ((ζ s * η x) ^ 2)
      have hEq : (if v s x - k ≤ 0 then (0 : ℝ) else 1) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2 =
          (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 := by
        by_cases hlt : k < v s x
        · simp [hlt, show ¬ (v s x - k ≤ 0) by linarith]
        · simp [hlt, show v s x - k ≤ 0 by linarith]
      rwa [hEq] at hlim1
    have hprod_eq_n : ∀ n : ℕ,
        ∫ z, smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v z.1 z.2 - k) *
          ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2 ∂μQ =
        ∫ s in Ioo t_a t, ∫ x in ball 0 R,
          smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v s x - k) *
            ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2 := fun n ↦
      integral_prod _ ((integrable_const ((max Mgv 0) ^ 2)).mono' (hmeas_n n) (hdom_n n))
    have hprod_eq_lim :
        ∫ z, (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) * (ζ z.1 * η z.2) ^ 2 ∂μQ =
        ∫ s in Ioo t_a t, ∫ x in ball 0 R,
          (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2 := by
      have hmeas_v : AEStronglyMeasurable
          (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦ v z.1 z.2) μQ := by
        rw [hμQ_eq]
        exact (hcont.mono hsub_open).aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_ball)
      have hmeas_g : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
          ‖∇ (v z.1) z.2‖ ^ 2 * (ζ z.1 * η z.2) ^ 2) μQ := by
        rw [hμQ_eq]
        exact (((hgrad.mono hsub_open).norm.pow 2).mul
          (((hζ_cd.continuous.comp continuous_fst).mul
            (hη_cd.continuous.comp continuous_snd)).pow 2).continuousOn).aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_ball)
      have hmeas_lim : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
          (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) * (ζ z.1 * η z.2) ^ 2) μQ := by
        have hset : NullMeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin N) | k < v z.1 z.2} μQ :=
          nullMeasurableSet_lt (aemeasurable_const (b := k)) hmeas_v.aemeasurable
        refine (hmeas_g.indicator₀ hset).congr
          (Eventually.of_forall fun z ↦ by by_cases h : k < v z.1 z.2 <;> simp [h])
      have hint_lim : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin N) ↦
          (if k < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0) * (ζ z.1 * η z.2) ^ 2) μQ := by
        refine (integrable_const ((max Mgv 0) ^ 2)).mono' hmeas_lim ?_
        rw [hμQ_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
          with ⟨s, x⟩ ⟨hs, _⟩
        dsimp only
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r₂
        · have hgv_bd : ‖∇ (v s) x‖ ≤ max Mgv 0 :=
            (hMgv (s, x) ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hx⟩).trans (le_max_left _ _)
          have hφ2 := sq_mul_le_one_of_mem_Icc (hζ_Icc s) (hη_Icc x)
          split_ifs
          · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            have hsqle : ‖∇ (v s) x‖ ^ 2 ≤ (max Mgv 0) ^ 2 := by gcongr
            nlinarith [sq_nonneg ‖∇ (v s) x‖, sq_nonneg (ζ s * η x)]
          · simp
        · simp [hη0_out x hx]
      exact integral_prod _ hint_lim
    simpa only [hprod_eq_n, hprod_eq_lim] using hlim_prod
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      2 * (∫ x in ball 0 R, smoothPosPartPrim (1 / ((n : ℝ) + 1)) (v t x - k) * (ζ t * η x) ^ 2) +
        (1 / 2) * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
          smoothPosPartDeriv (1 / ((n : ℝ) + 1)) (v s x - k) * ‖∇ (v s) x‖ ^ 2 * (ζ s * η x) ^ 2))
      atTop (𝓝 (2 * (∫ x in ball 0 R, (1 / 2) * (max (v t x - k) 0) ^ 2 * (ζ t * η x) ^ 2) +
        (1 / 2) * (∫ s in Ioo t_a t, ∫ x in ball 0 R,
          (if k < v s x then ‖∇ (v s) x‖ ^ 2 else 0) * (ζ s * η x) ^ 2))) :=
    (hlim_t.const_mul 2).add (hlim_grad.const_mul (1 / 2))
  have hle_lim := le_of_tendsto hlim_lhs (Eventually.of_forall fun n ↦
    caccioppoli_energy_approx hv hμ₁ hb hH hg_nn hk hr₁ hr₁₂ hr₂R ht_a ht_a' ht_gt ht.2
      (by positivity) hg_int)
  have ht_eq : 2 * (∫ x in ball 0 R, (1 / 2) * (max (v t x - k) 0) ^ 2 * (ζ t * η x) ^ 2) =
      ∫ x in ball 0 R, (max (v t x - k) 0 * (ζ t * η x)) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
  rw [ht_eq] at hle_lim
  have hterm1_nn : 0 ≤ ∫ x in ball 0 R, (max (v t x - k) 0 * (ζ t * η x)) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  dsimp only [η, ζ] at hle_lim hterm1_nn ⊢
  linarith

end Caccioppoli

end PDE
