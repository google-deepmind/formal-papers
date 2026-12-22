module

public import PaperLib.Analysis.MetricMeasure.HajlaszSobolev
public import PaperLib.Analysis.MetricMeasure.MaximalFunction
public import TauCeti.Analysis.GradientFlow.UpperGradient
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Metric Poincaré Inequalities, Maximal Oscillation, and Sobolev–Morrey–BMO Embeddings

This module formalizes ball `(q, p)`-Poincaré pairs and spaces supporting a `(q, p)`-Poincaré
inequality, proves exponent monotonicity with the `(ℝ, vol)` witness and `{0, 1} ⊆ ℝ`
counterexample, establishes the Hajłasz–Koskela oscillation and $M^{1,p}$ Sobolev embedding on
globally doubling spaces, and proves the critical $\mathrm{BMO}$ and supercritical Morrey–Hölder
embeddings.

## Main declarations

* `MeasureTheory.SatisfiesBallPoincareWith`, `MeasureTheory.SupportsPoincareInequalityWith`,
  `MeasureTheory.SupportsPoincareInequality`.
* `MeasureTheory.SatisfiesBallPoincareWith.mono`, `Real.instSupportsPoincareInequalityOneOneVolume`,
  `MeasureTheory.not_supportsPoincareInequalityWith_count_zero_one`.
* `MeasureTheory.IsOpenBallLebesguePoint`, `MeasureTheory.isOpenBallLebesguePoint_id_real`,
  `MeasureTheory.not_isOpenBallLebesguePoint_singleton_indicator_real`,
  `MeasureTheory.exists_isOpenBallLebesguePoint_and_not_real`,
  `MeasureTheory.hajlaszKoskelaConst`,
  `MeasureTheory.IsDoublingMeasureWith.enorm_sub_le_maximalFunction`,
  `MeasureTheory.IsDoublingMeasureWith.memHajlaszSobolev_of_satisfiesBallPoincareWith`.
* `MeasureTheory.bmoSeminorm_le_eLpNorm_of_satisfiesBallPoincareWith`,
  `MeasureTheory.memBMO_of_satisfiesBallPoincareWith`, `MeasureTheory.morreyHolderConst`,
  `MeasureTheory.IsDoublingMeasureWith.norm_sub_le_of_satisfiesBallPoincareWith`,
  `MeasureTheory.IsDoublingMeasureWith.holderWith_of_continuous`.

## References

* Sylvester Eriksson-Bique, Khanh Nguyen, Pekka Koskela, *On Limits at Infinity of Weighted
  Sobolev Functions*, arXiv:2201.10876 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-! ### 1. Ball `(q, p)`-Poincaré Pairs and Metric Poincaré Spaces (`def:mm-poincare`) -/

section BallPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(u, g)` *satisfies the ball `(q, p)`-Poincaré inequality with `(τ, C)`* if
`(⨍⁻_{B(x, r)} ‖u - u_{B(x, r)}‖ₑ ^ q) ^ (1 / q) ≤ C * r * (⨍⁻_{B(x, τ r)} g ^ p) ^ (1 / p)`. -/
def SatisfiesBallPoincareWith (q p τ : ℝ) (C : ℝ≥0) (μ : Measure X) (u : X → E) (g : X → ℝ≥0∞) :
    Prop := ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * (⨍⁻ z in ball x (τ * r), g z ^ p ∂μ) ^ (1 / p)

/-- Definitional unfolding of `MeasureTheory.SatisfiesBallPoincareWith`. -/
theorem satisfiesBallPoincareWith_def (q p τ : ℝ) (C : ℝ≥0) (μ : Measure X) (u : X → E)
    (g : X → ℝ≥0∞) : SatisfiesBallPoincareWith q p τ C μ u g = (∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * (⨍⁻ z in ball x (τ * r), g z ^ p ∂μ) ^ (1 / p)) := rfl

/-- Logical characterization of `MeasureTheory.SatisfiesBallPoincareWith`. -/
@[grind =]
theorem satisfiesBallPoincareWith_iff {q p τ : ℝ} {C : ℝ≥0} {μ : Measure X} {u : X → E}
    {g : X → ℝ≥0∞} : SatisfiesBallPoincareWith q p τ C μ u g ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * (⨍⁻ z in ball x (τ * r), g z ^ p ∂μ) ^ (1 / p) := Iff.rfl

/-- Ball-oscillation bound extracted from `SatisfiesBallPoincareWith`. -/
theorem SatisfiesBallPoincareWith.setLAverage_rpow_le {q p τ : ℝ} {C : ℝ≥0} {μ : Measure X}
    {u : X → E} {g : X → ℝ≥0∞} (h : SatisfiesBallPoincareWith q p τ C μ u g) (x : X) {r : ℝ}
    (hr : 0 < r) : (⨍⁻ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ₑ ^ q ∂μ) ^ (1 / q) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal r * (⨍⁻ z in ball x (τ * r), g z ^ p ∂μ) ^ (1 / p) := h x hr

/-- Specialization of `SatisfiesBallPoincareWith` to `q = 1`. -/
theorem satisfiesBallPoincareWith_one_iff {p τ : ℝ} {C : ℝ≥0} {μ : Measure X} {u : X → E}
    {g : X → ℝ≥0∞} : SatisfiesBallPoincareWith 1 p τ C μ u g ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      ⨍⁻ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ₑ ∂μ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * (⨍⁻ z in ball x (τ * r), g z ^ p ∂μ) ^ (1 / p) := by
  simp [satisfiesBallPoincareWith_iff]

/-- Specialization of `SatisfiesBallPoincareWith` to `(q, p) = (1, 1)`. -/
theorem satisfiesBallPoincareWith_one_one_iff {τ : ℝ} {C : ℝ≥0} {μ : Measure X} {u : X → E}
    {g : X → ℝ≥0∞} : SatisfiesBallPoincareWith 1 1 τ C μ u g ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      ⨍⁻ z in ball x r, ‖u z - ⨍ w in ball x r, u w ∂μ‖ₑ ∂μ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * ⨍⁻ z in ball x (τ * r), g z ∂μ := by
  simp [satisfiesBallPoincareWith_iff]

/-- Almost-everywhere congruence of `SatisfiesBallPoincareWith` in both `u` and `g`. -/
theorem SatisfiesBallPoincareWith.congr_ae {q p τ : ℝ} {C : ℝ≥0} {μ : Measure X} {u₁ u₂ : X → E}
    {g₁ g₂ : X → ℝ≥0∞} (h : SatisfiesBallPoincareWith q p τ C μ u₁ g₁) (hu : u₁ =ᵐ[μ] u₂)
    (hg : g₁ =ᵐ[μ] g₂) : SatisfiesBallPoincareWith q p τ C μ u₂ g₂ := fun x r hr ↦ by
  have hu_res : u₁ =ᵐ[μ.restrict (ball x r)] u₂ := ae_restrict_of_ae hu
  have hg_res : g₁ =ᵐ[μ.restrict (ball x (τ * r))] g₂ := ae_restrict_of_ae hg
  rw [← average_congr hu_res,
    laverage_congr (hu_res.symm.mono fun _ hz ↦ congrArg (fun v ↦ ‖v - _‖ₑ ^ q) hz),
    laverage_congr (hg_res.symm.mono fun _ hz ↦ congrArg (· ^ p) hz)]; exact h x hr

variable [CompleteSpace E]

/-- Constant maps into a real Banach space `E` satisfy `SatisfiesBallPoincareWith` (`0 < q`). -/
theorem satisfiesBallPoincareWith_const {q : ℝ} (hq : 0 < q) (p τ : ℝ) (C : ℝ≥0)
    (μ : Measure X) (c : E) (g : X → ℝ≥0∞) : SatisfiesBallPoincareWith q p τ C μ (fun _ ↦ c) g :=
  fun x r _ ↦ by
    rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0; · simp [Measure.restrict_eq_zero.2 h0, hq]
    rcases eq_or_ne (μ (ball x r)) ⊤ with htop | htop <;>
      simp [setLAverage_eq, htop, hq, setAverage_const h0]

/-- Every Hajłasz gradient `g` of `u : X → E` into a real Banach space `E` satisfies
`(1, p)`-Poincaré (`1 ≤ p`). -/
theorem IsHajlaszGradient.satisfiesBallPoincareWith_one {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞} (hg : IsHajlaszGradient μ u g)
    (hu : AEStronglyMeasurable u μ) (hg_meas : AEMeasurable g μ) :
    SatisfiesBallPoincareWith 1 p 1 4 μ u g := satisfiesBallPoincareWith_one_iff.mpr fun x r _ ↦ by
  simpa only [one_mul, ENNReal.coe_ofNat] using
    hg.setLAverage_enorm_sub_setAverage_ball_le_rpow hp x r hu.restrict hg_meas.restrict

end BallPoincare

/-- `(X, d, μ)` *supports a `(q, p)`-Poincaré inequality with `(τ, C)`* if every ball-integrable
`u : X → ℝ` and measurable strong upper gradient `g` satisfy `SatisfiesBallPoincareWith`. -/
def SupportsPoincareInequalityWith (q p τ : ℝ) (C : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ ⦃u : X → ℝ⦄, (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (ball x r) μ) → ∀ ⦃g : X → ℝ≥0∞⦄,
    Measurable g → TauCeti.IsStrongUpperGradient (fun x ↦ (u x : EReal)) g →
      SatisfiesBallPoincareWith q p τ C μ u g

/-- Definitional unfolding of `MeasureTheory.SupportsPoincareInequalityWith`. -/
theorem supportsPoincareInequalityWith_def (q p τ : ℝ) (C : ℝ≥0) (μ : Measure X) :
    SupportsPoincareInequalityWith q p τ C μ = (∀ ⦃u : X → ℝ⦄,
      (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (ball x r) μ) → ∀ ⦃g : X → ℝ≥0∞⦄,
        Measurable g → TauCeti.IsStrongUpperGradient (fun x ↦ (u x : EReal)) g →
          SatisfiesBallPoincareWith q p τ C μ u g) := rfl

/-- Logical characterization of `MeasureTheory.SupportsPoincareInequalityWith`. -/
@[grind =]
theorem supportsPoincareInequalityWith_iff {q p τ : ℝ} {C : ℝ≥0} {μ : Measure X} :
    SupportsPoincareInequalityWith q p τ C μ ↔ ∀ ⦃u : X → ℝ⦄,
      (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (ball x r) μ) → ∀ ⦃g : X → ℝ≥0∞⦄,
        Measurable g → TauCeti.IsStrongUpperGradient (fun x ↦ (u x : EReal)) g →
          SatisfiesBallPoincareWith q p τ C μ u g := Iff.rfl

/-- Applies `SupportsPoincareInequalityWith` to a ball-integrable `u` and measurable strong upper
gradient `g`. -/
theorem SupportsPoincareInequalityWith.satisfiesBallPoincareWith {q p τ : ℝ} {C : ℝ≥0}
    {μ : Measure X} (h : SupportsPoincareInequalityWith q p τ C μ) {u : X → ℝ}
    (hu : ∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn u (ball x r) μ) {g : X → ℝ≥0∞}
    (hg_meas : Measurable g) (hg : TauCeti.IsStrongUpperGradient (fun x ↦ (u x : EReal)) g) :
    SatisfiesBallPoincareWith q p τ C μ u g := h hu hg_meas hg

/-- Typeclass asserting that `(X, d, μ)` supports a `(q, p)`-Poincaré inequality (`1 ≤ τ`). -/
class SupportsPoincareInequality (q p : ℝ) (μ : Measure X) : Prop where
  /-- Existence of parameters `1 ≤ τ` and `C : ℝ≥0` witnessing `SupportsPoincareInequalityWith`. -/
  exists_supportsPoincareInequalityWith :
    ∃ (τ : ℝ) (C : ℝ≥0), 1 ≤ τ ∧ SupportsPoincareInequalityWith q p τ C μ

/-- Logical characterization of `MeasureTheory.SupportsPoincareInequality`. -/
theorem supportsPoincareInequality_iff {q p : ℝ} {μ : Measure X} :
    SupportsPoincareInequality q p μ ↔
      ∃ (τ : ℝ) (C : ℝ≥0), 1 ≤ τ ∧ SupportsPoincareInequalityWith q p τ C μ :=
  ⟨fun h ↦ h.exists_supportsPoincareInequalityWith, fun h ↦ ⟨h⟩⟩

/-- Introduces `SupportsPoincareInequality` from `SupportsPoincareInequalityWith` (`1 ≤ τ`). -/
theorem SupportsPoincareInequalityWith.supportsPoincareInequality {q p τ : ℝ} {C : ℝ≥0}
    {μ : Measure X} (hτ : 1 ≤ τ) (h : SupportsPoincareInequalityWith q p τ C μ) :
    SupportsPoincareInequality q p μ := ⟨⟨τ, C, hτ, h⟩⟩

/-! ### 2. Exponent Monotonicity and Witnesses (`prop:mm-poincare-monotonicity`) -/

private lemma rpow_one_div_laverage_rpow_mono {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ≥0∞) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    (⨍⁻ z, f z ^ r₁ ∂ν) ^ (1 / r₁) ≤ (⨍⁻ z, f z ^ r₂ ∂ν) ^ (1 / r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  have hj := ENNReal.rpow_le_rpow (TauCeti.rpow_laverage_le_laverage_rpow (μ := ν)
    (u := fun z ↦ f z ^ r₁) ((one_le_div hr₁).mpr hr)) (one_div_nonneg.mpr hr₂.le)
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀' hr₂.ne'] at hj
  exact hj.trans_eq (by simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr₁.ne'])

section Monotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Monotonicity of ball `(q, p)`-Poincaré pairs** (`0 < q₁ ≤ q₂`, `0 < p₁ ≤ p₂`, `C₁ ≤ C₂`). -/
theorem SatisfiesBallPoincareWith.mono {q₁ q₂ p₁ p₂ τ : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    {u : X → E} {g : X → ℝ≥0∞} (h : SatisfiesBallPoincareWith q₂ p₁ τ C₁ μ u g)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hC : C₁ ≤ C₂) :
    SatisfiesBallPoincareWith q₁ p₂ τ C₂ μ u g := fun x _ hr ↦
  (rpow_one_div_laverage_rpow_mono _ _ hq₁ hq).trans <| (h x hr).trans <|
    mul_le_mul' (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)
      (rpow_one_div_laverage_rpow_mono _ _ hp₁ hp)

/-- **Monotonicity of `SupportsPoincareInequalityWith` in `(C, p, q)`.** -/
theorem SupportsPoincareInequalityWith.mono {q₁ q₂ p₁ p₂ τ : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure X}
    (h : SupportsPoincareInequalityWith q₂ p₁ τ C₁ μ) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hC : C₁ ≤ C₂) : SupportsPoincareInequalityWith q₁ p₂ τ C₂ μ :=
  fun _ hu _ hg_meas hg ↦ (h hu hg_meas hg).mono hq₁ hq hp₁ hp hC

/-- **Monotonicity of `SupportsPoincareInequality` in `(p, q)`.** -/
theorem SupportsPoincareInequality.mono {q₁ q₂ p₁ p₂ : ℝ} {μ : Measure X}
    (h : SupportsPoincareInequality q₂ p₁ μ) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) : SupportsPoincareInequality q₁ p₂ μ :=
  let ⟨τ, C, hτ, hP⟩ := h.exists_supportsPoincareInequalityWith
  ⟨⟨τ, C, hτ, hP.mono hq₁ hq hp₁ hp le_rfl⟩⟩

end Monotonicity

/-- **Euclidean line `(1, 1)`-Poincaré inequality** (`τ = 1`, `C = 2`). -/
theorem supportsPoincareInequalityWith_one_one_volume_real :
    SupportsPoincareInequalityWith 1 1 1 2 (volume : Measure ℝ) := by
  rintro u hu g - hg; rw [satisfiesBallPoincareWith_one_one_iff]; intro x₀ r hr
  set B : Set ℝ := ball x₀ r; set I : ℝ≥0∞ := ∫⁻ s in B, g s ∂volume
  have hvolB : volume B = 2 * ENNReal.ofReal r := by
    dsimp only [B]; rw [Real.ball_eq_Ioo, Real.volume_Ioo, show x₀ + r - (x₀ - r) = 2 * r by ring,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hB0 : volume B ≠ 0 := hvolB ▸ mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr hr).ne'
  have hBtop : volume B ≠ ⊤ := hvolB ▸ ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  have hpair : ∀ x ∈ B, ∀ y ∈ B, ‖u x - u y‖ₑ ≤ I := fun x hx y hy ↦ by
    have hsub : Ι x y ⊆ B := fun s hs ↦ by
      dsimp only [B] at hx hy ⊢; rw [Real.ball_eq_Ioo, mem_Ioo] at hx hy ⊢; rw [mem_uIoc] at hs
      rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
    refine (eDist_eq_eNorm_sub (u x) (u y)).symm.trans_le <|
      (hg.edist_le_lintegral LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).trans
        ?_; simpa [(hasDerivAt_id _).metricDerivative_eq] using lintegral_mono_set hsub
  refine (TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage
    (hu x₀ hr).aestronglyMeasurable).trans <|
    (laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      (laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
        hpair x hx y hy)).trans_eq (setLAverage_const hB0 hBtop I))).trans_eq ?_
  dsimp only [I] at *; rw [setLAverage_const hB0 hBtop, one_mul,
    ← measure_mul_setLAverage g hBtop, hvolB, ENNReal.coe_ofNat]

/-- `(ℝ, volume)` is an instance of `MeasureTheory.SupportsPoincareInequality 1 1`. -/
instance _root_.Real.instSupportsPoincareInequalityOneOneVolume :
    SupportsPoincareInequality 1 1 (volume : Measure ℝ) :=
  supportsPoincareInequalityWith_one_one_volume_real.supportsPoincareInequality le_rfl

/-- `(ℝ, volume)` supports a `(1, p)`-Poincaré inequality with `(τ, C) = (1, 2)` (`1 ≤ p`). -/
theorem supportsPoincareInequalityWith_one_volume_real {p : ℝ} (hp : 1 ≤ p) :
    SupportsPoincareInequalityWith 1 p 1 2 (volume : Measure ℝ) :=
  supportsPoincareInequalityWith_one_one_volume_real.mono zero_lt_one le_rfl zero_lt_one hp le_rfl

/-- **Disconnected two-point counterexample** on `({0, 1} : Set ℝ)` with counting measure. -/
theorem not_supportsPoincareInequalityWith_count_zero_one {q p τ : ℝ} (hq : 0 < q) (hp : 0 < p)
    (C : ℝ≥0) :
    ¬ SupportsPoincareInequalityWith q p τ C (Measure.count : Measure ({0, 1} : Set ℝ)) := by
  intro hP
  let p₀ : ({0, 1} : Set ℝ) := ⟨0, Or.inl rfl⟩; let p₁ : ({0, 1} : Set ℝ) := ⟨1, Or.inr rfl⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have hval : ∀ z : ({0, 1} : Set ℝ), z.val = 0 ∨ z.val = 1 := fun z ↦ z.property
  have hball : ball p₀ (2 : ℝ) = {p₀} ∪ {p₁} := by
    ext z; simp only [mem_ball, Subtype.dist_eq, Real.dist_eq, mem_union, mem_singleton_iff]
    rcases hval z with hz0 | hz1
    · exact ⟨fun _ ↦ Or.inl (Subtype.ext hz0), fun _ ↦ by simp [p₀, hz0]⟩
    · exact ⟨fun _ ↦ Or.inr (Subtype.ext hz1), fun _ ↦ by simp [p₀, hz1]⟩
  have hres : (Measure.count : Measure ({0, 1} : Set ℝ)).restrict (ball p₀ 2) =
      Measure.dirac p₀ + Measure.dirac p₁ := by
    rw [hball, Measure.restrict_union (Set.disjoint_singleton.mpr hp01)
      (measurableSet_singleton p₁), Measure.restrict_singleton, Measure.restrict_singleton,
      Measure.count_singleton, Measure.count_singleton, one_smul, one_smul]
  have : Finite ({0, 1} : Set ℝ) := Set.Finite.to_subtype ((finite_singleton 1).insert 0)
  let u : ({0, 1} : Set ℝ) → ℝ := Subtype.val
  have hu_int : ∀ (x : ({0, 1} : Set ℝ)) {r : ℝ}, 0 < r → IntegrableOn u (ball x r) Measure.count :=
    fun _ _ _ ↦ (Integrable.of_bound continuous_subtypeVal.aestronglyMeasurable 1
      (.of_forall fun z ↦ by rcases hval z with h | h <;> simp [h])).integrableOn
  have hg_sug : TauCeti.IsStrongUpperGradient (fun z : ({0, 1} : Set ℝ) ↦ (u z : EReal)) 0 := by
    rw [TauCeti.isStrongUpperGradient_iff]; intro γ a b hγ
    have heq : (γ a).val = (γ b).val := by
      by_contra hne
      have hmem : (1 / 2 : ℝ) ∈ uIcc ((γ a).val) ((γ b).val) := by
        rcases hval (γ a) with ha | ha <;> rcases hval (γ b) with hb | hb
        · exact (hne (ha.trans hb.symm)).elim
        · rw [ha, hb, uIcc_of_le zero_le_one]; norm_num
        · rw [ha, hb, uIcc_of_ge zero_le_one]; norm_num
        · exact (hne (ha.trans hb.symm)).elim
      obtain ⟨t, _, ht⟩ :=
        intermediate_value_uIcc (continuous_subtypeVal.comp_continuousOn hγ.continuousOn') hmem
      rcases hval (γ t) with ht0 | ht1 <;> rw [Function.comp_apply] at ht <;> linarith
    simp [u, heq]
  have hball_ineq := (hP hu_int measurable_const hg_sug).setLAverage_rpow_le p₀ zero_lt_two
  have hrhs : (C : ℝ≥0∞) * ENNReal.ofReal 2 * (⨍⁻ z in ball p₀ (τ * 2),
      (0 : ({0, 1} : Set ℝ) → ℝ≥0∞) z ^ p ∂Measure.count) ^ (1 / p) = 0 := by
    rw [show (⨍⁻ z in ball p₀ (τ * 2), (0 : ({0, 1} : Set ℝ) → ℝ≥0∞) z ^ p ∂Measure.count) = 0 by
      simp [ENNReal.zero_rpow_of_pos hp], ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), mul_zero]
  have hmass : (Measure.dirac p₀ + Measure.dirac p₁) univ = 2 := by
    rw [add_apply, Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]; simp; norm_num
  have havg_u : ⨍ w in ball p₀ 2, u w ∂Measure.count = 1 / 2 := by
    rw [average_eq, hres, measureReal_def, hmass, integral_add_measure
      (integrable_dirac (by simp [u, p₀])) (integrable_dirac (by simp [u, p₁]))]; simp [u, p₀, p₁]
  have hlhs : (⨍⁻ z in ball p₀ 2, ‖u z - ⨍ w in ball p₀ 2, u w ∂Measure.count‖ₑ ^ q
      ∂Measure.count) ^ (1 / q) = ENNReal.ofReal (1 / 2) := by
    rw [havg_u, laverage_eq, hres, hmass, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [Real.eNorm_eq_ofReal_abs, u, p₀, p₁]; norm_num
    rw [← mul_two, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).not_ge (hlhs ▸ hrhs ▸ hball_ineq)

/-- `({0, 1} : Set ℝ)` with counting measure fails `SupportsPoincareInequality q p` (`0 < q, p`). -/
theorem not_supportsPoincareInequality_count_zero_one {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    ¬ SupportsPoincareInequality q p (Measure.count : Measure ({0, 1} : Set ℝ)) :=
  fun ⟨_, C, _, hP⟩ ↦ not_supportsPoincareInequalityWith_count_zero_one hq hp C hP

/-- Positive witness on `ℝ`: `(id, 1 / 2)` satisfies `SatisfiesBallPoincareWith 1 p 1 4 volume`. -/
theorem satisfiesBallPoincareWith_id_half_volume_real {p : ℝ} (hp : 1 ≤ p) :
    SatisfiesBallPoincareWith 1 p 1 4 (volume : Measure ℝ) (id : ℝ → ℝ) (fun _ ↦ 1 / 2) :=
  (LipschitzWith.id.isHajlaszGradient volume).satisfiesBallPoincareWith_one hp
    continuous_id.aestronglyMeasurable aemeasurable_const

/-- Negative witness on `ℝ`: `(id, 0)` fails `SatisfiesBallPoincareWith q p τ C volume`. -/
theorem not_satisfiesBallPoincareWith_id_zero_volume_real {q p τ : ℝ} (hq : 0 < q) (hp : 0 < p)
    (C : ℝ≥0) : ¬ SatisfiesBallPoincareWith q p τ C (volume : Measure ℝ) (id : ℝ → ℝ) 0 := by
  intro h; have h1 := h.setLAverage_rpow_le 0 zero_lt_one
  rw [show (⨍⁻ z in ball (0 : ℝ) (τ * 1), (0 : ℝ → ℝ≥0∞) z ^ p ∂volume) = 0 by
    simp [ENNReal.zero_rpow_of_pos hp], ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), mul_zero,
    nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at h1
  set c : ℝ := ⨍ w in ball (0 : ℝ) 1, w ∂volume
  have hvolB : volume (ball (0 : ℝ) 1) = 2 := by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
  have havg0 : ⨍⁻ z in ball (0 : ℝ) 1, ‖z - c‖ₑ ^ q ∂volume = 0 :=
    h1.elim And.left fun htop ↦ absurd htop.2 (one_div_pos.mpr hq).not_gt
  rw [setLAverage_eq, hvolB, ENNReal.div_eq_zero_iff] at havg0
  have hae := (lintegral_eq_zero_iff
    (((continuous_id.sub continuous_const).eNorm).measurable.pow_const q)).mp
    (havg0.resolve_right ENNReal.ofNat_ne_top)
  have hcompl : (volume.restrict (ball (0 : ℝ) 1)) {c}ᶜ = 0 := ae_iff.mp (hae.mono fun z h0 ↦
    sub_eq_zero.mp (eNorm_eq_zero.mp
      ((ENNReal.rpow_eq_zero_iff.mp h0).elim And.left fun ht ↦ absurd ht.2 hq.not_gt)))
  rw [Measure.restrict_apply (measurableSet_singleton c).compl, inter_comm, ← Set.sdiff_eq,
    measure_sdiff_null (measure_singleton c), hvolB] at hcompl; exact two_ne_zero hcompl

/-- `[Nontrivial]` positive and negative witnesses for `SatisfiesBallPoincareWith` on `ℝ`. -/
theorem exists_satisfiesBallPoincareWith_and_not_real {p : ℝ} (hp : 1 ≤ p) :
    (∃ g : ℝ → ℝ≥0∞, SatisfiesBallPoincareWith 1 p 1 4 (volume : Measure ℝ) id g) ∧
      ∃ g : ℝ → ℝ≥0∞, ¬ SatisfiesBallPoincareWith 1 p 1 4 (volume : Measure ℝ) id g :=
  ⟨⟨fun _ ↦ 1 / 2, satisfiesBallPoincareWith_id_half_volume_real hp⟩,
    ⟨0, not_satisfiesBallPoincareWith_id_zero_volume_real zero_lt_one (zero_lt_one.trans_le hp) 4⟩⟩

/-- `[Nontrivial]` positive and negative space witnesses for `SupportsPoincareInequality`. -/
theorem exists_nontrivial_supportsPoincareInequality_and_not {p : ℝ} (hp : 1 ≤ p) :
    (∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (μ : Measure X),
      Nontrivial X ∧ SupportsPoincareInequality 1 p μ) ∧
    (∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (μ : Measure X),
      Nontrivial X ∧ ¬ SupportsPoincareInequality 1 p μ) :=
  ⟨⟨ℝ, inferInstance, inferInstance, volume, inferInstance,
      (supportsPoincareInequalityWith_one_volume_real hp).supportsPoincareInequality le_rfl⟩,
    ⟨({0, 1} : Set ℝ), inferInstance, inferInstance, Measure.count,
      ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
      not_supportsPoincareInequality_count_zero_one zero_lt_one (zero_lt_one.trans_le hp)⟩⟩

/-! ### 3. Ball-Chain Oscillation and Hajłasz–Koskela (`thm:mm-hajlasz-koskela`) -/

section OpenBallLebesguePoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a locally finite globally doubling space, every closed ball has finite measure. -/
theorem IsDoublingMeasureWith.measure_closedBall_lt_top {C : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (h : IsDoublingMeasureWith C μ) (x : X) (r : ℝ) :
    μ (closedBall x r) < ⊤ := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  obtain ⟨r₀, hr₀, hsub₀⟩ := nhds_basis_closedBall.mem_iff.mp hs_nhds
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / r₀) one_lt_two
  exact ((measure_mono (closedBall_subset_closedBall ((div_lt_iff₀ hr₀).mp hk).le)).trans
    (h.measure_closedBall_two_pow_mul_le k x hr₀)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      ((measure_mono hsub₀).trans_lt hs_lt))

/-- On a locally finite globally doubling space, every open ball has finite measure. -/
theorem IsDoublingMeasureWith.measure_ball_lt_top {C : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (h : IsDoublingMeasureWith C μ) (x : X) (r : ℝ) :
    μ (ball x r) < ⊤ :=
  (measure_mono ball_subset_closedBall).trans_lt (h.measure_closedBall_lt_top x r)

/-- `x` is an *open-ball Lebesgue point* of `u : X → E` if `⨍_{B(x, r)} u → u x` as `r → 0⁺`. -/
def IsOpenBallLebesguePoint (μ : Measure X) (u : X → E) (x : X) : Prop :=
  Tendsto (fun r ↦ ⨍ z in ball x r, u z ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (u x))

/-- Definitional unfolding of `MeasureTheory.IsOpenBallLebesguePoint`. -/
theorem isOpenBallLebesguePoint_def (μ : Measure X) (u : X → E) (x : X) :
    IsOpenBallLebesguePoint μ u x = Tendsto (fun r ↦ ⨍ z in ball x r, u z ∂μ) (𝓝[>] 0) (𝓝 (u x)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsOpenBallLebesguePoint`. -/
@[simp, grind =]
theorem isOpenBallLebesguePoint_iff {μ : Measure X} {u : X → E} {x : X} :
    IsOpenBallLebesguePoint μ u x ↔ Tendsto (fun r ↦ ⨍ z in ball x r, u z ∂μ) (𝓝[>] 0) (𝓝 (u x)) :=
  Iff.rfl

private lemma eq_of_dist_eq_zero_of_isOpenBallLebesguePoint {μ : Measure X} {u : X → E} {x y : X}
    (hxy : dist x y = 0) (hx : IsOpenBallLebesguePoint μ u x)
    (hy : IsOpenBallLebesguePoint μ u y) : u x = u y := by
  have hballs : ∀ r : ℝ, ball x r = ball y r := fun r ↦ by
    ext z; simp only [mem_ball]
    rw [le_antisymm ((dist_triangle z y x).trans_eq (by rw [dist_comm y x, hxy, add_zero]))
      ((dist_triangle z x y).trans_eq (by rw [hxy, add_zero]))]
  have hfun : (fun r ↦ ⨍ z in ball x r, u z ∂μ) = fun r ↦ ⨍ z in ball y r, u z ∂μ := by
    ext r; rw [hballs r]
  have := nhdsWithin_Ioi_neBot (le_rfl : (0 : ℝ) ≤ 0)
  exact tendsto_nhds_unique hx (hfun ▸ hy)

private lemma enorm_sub_le_enorm_sub_add₃ {G : Type*} [SeminormedAddCommGroup G] (a b c d : G) :
    ‖a - d‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ + ‖c - d‖ₑ := by
  simpa only [eDist_eq_eNorm_sub] using edist_triangle4 a b c d

/-- Explicit constant `2 * C_P * C_d ^ 2 * (2 + C_d ^ 2)` in the Hajłasz–Koskela bound. -/
def hajlaszKoskelaConst (C_d C_P : ℝ≥0) : ℝ≥0 := 2 * C_P * C_d ^ 2 * (2 + C_d ^ 2)

/-- Evaluation formula for `MeasureTheory.hajlaszKoskelaConst`. -/
@[simp, grind =]
theorem hajlaszKoskelaConst_apply (C_d C_P : ℝ≥0) :
    hajlaszKoskelaConst C_d C_P = 2 * C_P * C_d ^ 2 * (2 + C_d ^ 2) := rfl

variable [CompleteSpace E]

/-- For maps into a real Banach space `E`, vanishing of `⨍⁻_{B(x, r)} ‖u - u x‖ₑ` as `r → 0⁺`
implies `IsOpenBallLebesguePoint`. -/
theorem isOpenBallLebesguePoint_of_tendsto_setLAverage {μ : Measure X} {u : X → E}
    {x : X} (hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ⊤)
    (hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable u (μ.restrict (ball x r)))
    (hlim : Tendsto (fun r ↦ ⨍⁻ z in ball x r, ‖u z - u x‖ₑ ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsOpenBallLebesguePoint μ u x := by
  rw [isOpenBallLebesguePoint_iff, tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hball, hmeas] with r ⟨h0, htop⟩ hmr
  rw [eDist_eq_eNorm_sub]; exact TauCeti.enorm_setAverage_sub_le_setLAverage hmr h0 htop (u x)

/-- Continuity of `u : X → E` at `x` into a real Banach space `E` implies
`IsOpenBallLebesguePoint`. -/
theorem _root_.ContinuousAt.isOpenBallLebesguePoint [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {u : X → E} {x : X}
    (hu_cont : ContinuousAt u x)
    (hu_meas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable u (μ.restrict (ball x r))) :
    IsOpenBallLebesguePoint μ u x := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := nhds_basis_ball.mem_iff.mp hs_nhds
  refine isOpenBallLebesguePoint_of_tendsto_setLAverage ?_ hu_meas ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ₀] with r hr
    exact ⟨(Metric.measure_ball_pos μ x hr.1).ne',
      ((measure_mono ((ball_subset_ball hr.2.le).trans hsub₀)).trans_lt hs_lt).ne⟩
  · rw [ENNReal.tendsto_nhds_zero]; intro ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := nhds_basis_ball.mem_iff.mp
      ((continuous_eNorm.continuousAt.comp (hu_cont.sub (continuousAt_const (y := u x)))).eventually
        (Iio_mem_nhds (by simpa using hε)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁)] with r hr
    exact (laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦
      (hsub₁ (ball_subset_ball (hr.2.trans_le (min_le_right _ _)).le hz)).le)).trans_eq
      (setLAverage_const (Metric.measure_ball_pos μ x hr.1).ne'
        ((measure_mono ((ball_subset_ball (hr.2.trans_le (min_le_left _ _)).le).trans
          hsub₀)).trans_lt hs_lt).ne ε)

/-- **Lebesgue differentiation at open balls** for maps into a real Banach space `E` under a
globally doubling measure. -/
theorem IsDoublingMeasureWith.ae_isOpenBallLebesguePoint [SecondCountableTopology X] [BorelSpace X]
    {C_d : ℝ≥0} {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {u : X → E} (hu : LocallyIntegrable u μ) :
    ∀ᵐ x ∂μ, IsOpenBallLebesguePoint μ u x := by
  have : IsDoublingMeasure μ := h_doub.isDoublingMeasure
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub μ hu] with x hx
  rcases hu x with ⟨s, hs_nhds, hus⟩
  obtain ⟨δ, hδ, hsub_δ⟩ := nhds_basis_closedBall.mem_iff.mp hs_nhds
  refine isOpenBallLebesguePoint_of_tendsto_setLAverage ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨(Metric.measure_ball_pos μ x hr).ne', (h_doub.measure_ball_lt_top x r).ne⟩
  · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact (hus.mono_set (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall hr.2.le).trans hsub_δ))).aestronglyMeasurable
  · have hlim : Tendsto
        (fun r ↦ (C_d : ℝ≥0∞) * ENNReal.ofReal (⨍ y in closedBall x r, ‖u y - u x‖ ∂μ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hx) (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hcb_top : μ (closedBall x r) ≠ ⊤ := (h_doub.measure_closedBall_lt_top x r).ne
    have hint_cb : IntegrableOn (fun y ↦ u y - u x) (closedBall x r) μ :=
      (hus.mono_set ((closedBall_subset_closedBall hr.2.le).trans hsub_δ)).sub
        (integrableOn_const hcb_top)
    refine (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset ball_subset_closedBall
      hcb_top).trans ?_
    rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint_cb]
    exact mul_le_mul_left
      (ENNReal.div_le_of_le_mul (h_doub.measure_closedBall_le_mul_ball x hr.1)) _

private lemma enorm_sub_setAverage_ball_le_of_dyadic_decay {C_d : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {u : X → E}
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ) {x : X}
    (hx : IsOpenBallLebesguePoint μ u x) {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα : 0 < α) {M : ℝ≥0∞}
    (hdecay : ∀ k : ℕ,
      ⨍⁻ z in ball x (r₀ * (2⁻¹ : ℝ) ^ k), ‖u z - ⨍ w in ball x (r₀ * (2⁻¹ : ℝ) ^ k), u w ∂μ‖ₑ ∂μ ≤
        M * ENNReal.ofReal ((r₀ * (2⁻¹ : ℝ) ^ k) ^ α)) :
    ‖u x - ⨍ w in ball x r₀, u w ∂μ‖ₑ ≤
      (C_d : ℝ≥0∞) ^ 2 * M * ENNReal.ofReal (r₀ ^ α / (1 - (2 : ℝ) ^ (-α))) := by
  let r : ℕ → ℝ := fun k ↦ r₀ * (2⁻¹ : ℝ) ^ k; let a : ℕ → E := fun k ↦ ⨍ w in ball x (r k), u w ∂μ
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ mul_pos hr₀ (by positivity)
  let q : ℝ := (2 : ℝ) ^ (-α); have hq_nonneg : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ₑ ≤
      ((C_d : ℝ≥0∞) ^ 2 * M * ENNReal.ofReal (r₀ ^ α)) * (ENNReal.ofReal q) ^ k := fun k ↦ by
    have hr_rel : r k = 2 * r (k + 1) := by dsimp [r]; rw [pow_succ']; ring
    have hrpow_eq : (r k) ^ α = r₀ ^ α * q ^ k := by
      dsimp [r, q]; rw [Real.mul_rpow hr₀.le (by positivity), ← Real.rpow_natCast (2⁻¹ : ℝ) k,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
        ← Real.rpow_mul zero_le_two, show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two]; congr 2; ring
    refine (TauCeti.enorm_setAverage_sub_le_of_subset
      (ball_subset_ball (by linarith [hr_pos (k + 1)]))
      (Metric.measure_ball_pos μ x (hr_pos (k + 1))).ne' (h_doub.measure_ball_lt_top x (r k)).ne
      (hu x (hr_pos (k + 1))).aestronglyMeasurable (a k)).trans
      ((mul_le_mul' (ENNReal.div_le_of_le_mul (hr_rel ▸ h_doub.measure_ball_two_mul_le x
        (hr_pos (k + 1)))) (hdecay k)).trans_eq ?_)
    rw [hrpow_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_nonneg]; ring
  have hfin : ∀ N : ℕ, ‖a N - a 0‖ₑ ≤ ∑ k ∈ Finset.range N, ‖a (k + 1) - a k‖ₑ := fun N ↦ by
    induction N with | zero => simp | succ N ih =>
      rw [Finset.sum_range_succ, show a (N + 1) - a 0 = (a N - a 0) + (a (N + 1) - a N) by abel]
      exact (eNorm_add_le _ _).trans (add_le_add_left ih _)
  have htsum : ∑' k : ℕ, ((C_d : ℝ≥0∞) ^ 2 * M * ENNReal.ofReal (r₀ ^ α)) *
      (ENNReal.ofReal q) ^ k = (C_d : ℝ≥0∞) ^ 2 * M * ENNReal.ofReal (r₀ ^ α / (1 - q)) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hq_nonneg, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt_one),
      mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le _), ← div_eq_mul_inv]
  have hr_tend : Tendsto r atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num)).const_mul r₀, .of_forall hr_pos⟩
  have hnorm_tend : Tendsto (fun N ↦ ‖a N - a 0‖ₑ) atTop (𝓝 ‖u x - a 0‖ₑ) := by
    simp_rw [← eDist_eq_eNorm_sub]; exact (hx.comp hr_tend).edist tendsto_const_nhds
  simpa [a, r] using le_of_tendsto' hnorm_tend fun N ↦
    (hfin N).trans <| (Finset.sum_le_sum fun k _ ↦ hstep k).trans <|
      (sum_le_tsum (Finset.range N)).trans_eq htsum

private lemma enorm_setAverage_ball_sub_setAverage_ball_le {C_d : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {u : X → E}
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ) {x y : X} (hr₀ : 0 < dist x y) :
    ‖(⨍ w in ball x (dist x y), u w ∂μ) - ⨍ w in ball y (dist x y), u w ∂μ‖ₑ ≤
      ((C_d : ℝ≥0∞) ^ 2 + (C_d : ℝ≥0∞) ^ 4) *
        ⨍⁻ z in ball x (2 * dist x y), ‖u z - ⨍ w in ball x (2 * dist x y), u w ∂μ‖ₑ ∂μ := by
  set r₀ : ℝ := dist x y; set B : Set X := ball x (2 * r₀); set c₀ : E := ⨍ w in B, u w ∂μ
  have hsub_y : ball y r₀ ⊆ B := fun z hz ↦ mem_ball.mpr <| by
    have := mem_ball.mp hz; have h := dist_triangle z y x; rw [dist_comm y x] at h; linarith
  have hvol_y : μ B ≤ (C_d : ℝ≥0∞) ^ 4 * μ (ball y r₀) :=
    (measure_mono fun z hz ↦ mem_ball.mpr <| by
      have hz' := mem_ball.mp hz; have htri := dist_triangle z x y; linarith).trans <|
      (h_doub.measure_ball_two_mul_le y (by positivity : 0 < 2 * r₀)).trans <|
        (mul_le_mul_right (h_doub.measure_ball_two_mul_le y hr₀) _).trans_eq (by ring)
  have hx_bound : ‖(⨍ w in ball x r₀, u w ∂μ) - c₀‖ₑ ≤
      (C_d : ℝ≥0∞) ^ 2 * ⨍⁻ z in B, ‖u z - c₀‖ₑ ∂μ :=
    (TauCeti.enorm_setAverage_sub_le_of_subset (ball_subset_ball (by linarith))
      (Metric.measure_ball_pos μ x hr₀).ne' (h_doub.measure_ball_lt_top x (2 * r₀)).ne
      (hu x hr₀).aestronglyMeasurable c₀).trans
      (mul_le_mul_left (ENNReal.div_le_of_le_mul (h_doub.measure_ball_two_mul_le x hr₀)) _)
  have hy_bound : ‖c₀ - ⨍ w in ball y r₀, u w ∂μ‖ₑ ≤
      (C_d : ℝ≥0∞) ^ 4 * ⨍⁻ z in B, ‖u z - c₀‖ₑ ∂μ := by
    rw [eNorm_sub_rev]; exact (TauCeti.enorm_setAverage_sub_le_of_subset hsub_y
      (Metric.measure_ball_pos μ y hr₀).ne' (h_doub.measure_ball_lt_top x (2 * r₀)).ne
      (hu y hr₀).aestronglyMeasurable c₀).trans
      (mul_le_mul_left (ENNReal.div_le_of_le_mul hvol_y) _)
  have htri_avg : ‖(⨍ w in ball x r₀, u w ∂μ) - ⨍ w in ball y r₀, u w ∂μ‖ₑ ≤
      ‖(⨍ w in ball x r₀, u w ∂μ) - c₀‖ₑ + ‖c₀ - ⨍ w in ball y r₀, u w ∂μ‖ₑ := by
    simpa only [sub_add_sub_cancel] using
      eNorm_add_le ((⨍ w in ball x r₀, u w ∂μ) - c₀) (c₀ - ⨍ w in ball y r₀, u w ∂μ)
  exact htri_avg.trans ((add_le_add hx_bound hy_bound).trans_eq (add_mul _ _ _).symm)

/-- **Hajłasz–Koskela pointwise maximal oscillation bound** at open-ball Lebesgue points for maps
into a real Banach space `E`. -/
theorem IsDoublingMeasureWith.enorm_sub_le_maximalFunction {C_d C_P : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (h_doub : IsDoublingMeasureWith C_d μ)
    {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) {u : X → E} {g : X → ℝ≥0∞}
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p τ C_P μ u g) {x y : X}
    (hx : IsOpenBallLebesguePoint μ u x) (hy : IsOpenBallLebesguePoint μ u y) :
    ‖u x - u y‖ₑ ≤ (hajlaszKoskelaConst C_d C_P : ℝ≥0∞) * edist x y *
      (TauCeti.maximalFunction μ (fun z ↦ g z ^ p) x ^ (1 / p) +
        TauCeti.maximalFunction μ (fun z ↦ g z ^ p) y ^ (1 / p)) := by
  rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hxy0 | hr₀
  · rw [eq_of_dist_eq_zero_of_isOpenBallLebesguePoint hxy0.symm hx hy]; simp
  set r₀ : ℝ := dist x y
  set Mx : ℝ≥0∞ := TauCeti.maximalFunction μ (fun z ↦ g z ^ p) x ^ (1 / p)
  set My : ℝ≥0∞ := TauCeti.maximalFunction μ (fun z ↦ g z ^ p) y ^ (1 / p)
  have hosc : ∀ (z₀ : X) {ρ : ℝ}, 0 < ρ → ⨍⁻ z in ball z₀ ρ, ‖u z - ⨍ w in ball z₀ ρ, u w ∂μ‖ₑ ∂μ ≤
      (C_P : ℝ≥0∞) * TauCeti.maximalFunction μ (fun z ↦ g z ^ p) z₀ ^ (1 / p) * ENNReal.ofReal ρ :=
    fun z₀ ρ hρ ↦ ((satisfiesBallPoincareWith_one_iff.mp hP) z₀ hρ).trans <|
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (by simpa only [eNorm_eq_self] using
          TauCeti.setLAverage_le_maximalFunction μ (fun z ↦ g z ^ p) z₀ (mul_pos hτ hρ))
        (one_div_nonneg.mpr hp.le))).trans_eq (by ring)
  have htail : ∀ z : X, IsOpenBallLebesguePoint μ u z → ‖u z - ⨍ w in ball z r₀, u w ∂μ‖ₑ ≤
      2 * (C_P : ℝ≥0∞) * (C_d : ℝ≥0∞) ^ 2 * ENNReal.ofReal r₀ *
        TauCeti.maximalFunction μ (fun w ↦ g w ^ p) z ^ (1 / p) := fun z hz ↦ by
    refine (enorm_sub_setAverage_ball_le_of_dyadic_decay h_doub hu hz hr₀ zero_lt_one
      (M := (C_P : ℝ≥0∞) * TauCeti.maximalFunction μ (fun w ↦ g w ^ p) z ^ (1 / p))
      fun k ↦ by rw [Real.rpow_one]; exact hosc z (mul_pos hr₀ (by positivity))).trans_eq ?_
    rw [show r₀ ^ (1 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 2 * r₀ by norm_num; ring,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
  have hy_tail : ‖(⨍ w in ball y r₀, u w ∂μ) - u y‖ₑ ≤
      2 * (C_P : ℝ≥0∞) * (C_d : ℝ≥0∞) ^ 2 * ENNReal.ofReal r₀ * My := by
    rw [eNorm_sub_rev]; exact htail y hy
  have hmid : ‖(⨍ w in ball x r₀, u w ∂μ) - ⨍ w in ball y r₀, u w ∂μ‖ₑ ≤
      2 * (C_P : ℝ≥0∞) * ((C_d : ℝ≥0∞) ^ 2 + (C_d : ℝ≥0∞) ^ 4) * ENNReal.ofReal r₀ * Mx :=
    ((enorm_setAverage_ball_sub_setAverage_ball_le h_doub hu hr₀).trans
      (mul_le_mul_right (hosc x (by positivity : 0 < 2 * r₀)) _)).trans_eq <| by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; dsimp [Mx]; ring
  rw [edist_dist, ← show r₀ = dist x y from rfl,
    show ((hajlaszKoskelaConst C_d C_P : ℝ≥0) : ℝ≥0∞) =
      2 * (C_P : ℝ≥0∞) * (C_d : ℝ≥0∞) ^ 2 * (2 + (C_d : ℝ≥0∞) ^ 2) by simp]
  refine (enorm_sub_le_enorm_sub_add₃ _ _ _ _).trans
    ((add_le_add (add_le_add (htail x hx) hmid) hy_tail).trans ?_)
  exact (le_self_add (b := 2 * (C_P : ℝ≥0∞) * (1 + (C_d : ℝ≥0∞) ^ 2) * (C_d : ℝ≥0∞) ^ 2 *
    ENNReal.ofReal r₀ * My)).trans_eq (by ring)

end OpenBallLebesguePoint

/-- Positive witness on `(ℝ, volume)`: every `x : ℝ` is an open-ball Lebesgue point of `id`. -/
theorem isOpenBallLebesguePoint_id_real (x : ℝ) :
    IsOpenBallLebesguePoint (volume : Measure ℝ) (id : ℝ → ℝ) x :=
  continuous_id.continuousAt.isOpenBallLebesguePoint
    (.of_forall fun _ ↦ continuous_id.aestronglyMeasurable.restrict)

/-- Negative witness on `ℝ`: `0` is not an open-ball Lebesgue point of `{0}.indicator 1`. -/
theorem not_isOpenBallLebesguePoint_singleton_indicator_real :
    ¬ IsOpenBallLebesguePoint (volume : Measure ℝ) (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) 0 := by
  intro h
  have hu0 : (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) =ᵐ[volume] 0 :=
    indicator_ae_eq_zero.mpr (measure_inter_null_of_null_left _ (measure_singleton 0))
  have havg : (fun r : ℝ ↦
      ⨍ z in ball (0 : ℝ) r, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) z ∂volume) = fun _ ↦ 0 :=
    funext fun r ↦ (average_congr (ae_restrict_of_ae hu0)).trans (average_zero _)
  rw [isOpenBallLebesguePoint_iff, havg, indicator_of_mem (mem_singleton 0), Pi.one_apply] at h
  have := nhdsWithin_Ioi_neBot (le_rfl : (0 : ℝ) ≤ 0)
  exact one_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

/-- `[Nontrivial]` positive and negative witnesses for `IsOpenBallLebesguePoint` on `ℝ`. -/
theorem exists_isOpenBallLebesguePoint_and_not_real :
    (∃ u : ℝ → ℝ, IsOpenBallLebesguePoint (volume : Measure ℝ) u 0) ∧
      ∃ u : ℝ → ℝ, ¬ IsOpenBallLebesguePoint (volume : Measure ℝ) u 0 :=
  ⟨⟨id, isOpenBallLebesguePoint_id_real 0⟩,
    ⟨({0} : Set ℝ).indicator 1, not_isOpenBallLebesguePoint_singleton_indicator_real⟩⟩

section SobolevEmbedding

variable {E : Type*} [SecondCountableTopology X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Borel measurability of `x ↦ hajlaszKoskelaConst C_d C_P * M_μ(g ^ p₀)(x) ^ (1 / p₀)`. -/
theorem measurable_hajlaszKoskelaGradient (C_d C_P : ℝ≥0) {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {p₀ : ℝ} {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    Measurable fun x ↦ (hajlaszKoskelaConst C_d C_P : ℝ≥0∞) *
      TauCeti.maximalFunction μ (fun z ↦ g z ^ p₀) x ^ (1 / p₀) :=
  ((TauCeti.measurable_maximalFunction_of_sFinite
    (by simpa only [eNorm_eq_self] using hg.pow_const p₀)).pow_const (1 / p₀)).const_mul _

/-- **Hajłasz–Koskela maximal gradient theorem** for maps into a real Banach space `E`. -/
theorem IsDoublingMeasureWith.isHajlaszGradient_maximalFunction {C_d C_P : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (h_doub : IsDoublingMeasureWith C_d μ)
    {p₀ τ : ℝ} (hp₀ : 0 < p₀) (hτ : 0 < τ) {u : X → E} {g : X → ℝ≥0∞}
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p₀ τ C_P μ u g) :
    IsHajlaszGradient μ u fun x ↦ (hajlaszKoskelaConst C_d C_P : ℝ≥0∞) *
      TauCeti.maximalFunction μ (fun z ↦ g z ^ p₀) x ^ (1 / p₀) := by
  have hae := h_doub.ae_isOpenBallLebesguePoint
    (fun z ↦ ⟨ball z 1, ball_mem_nhds z zero_lt_one, hu z zero_lt_one⟩)
  refine isHajlaszGradient_iff.mpr ⟨{x | ¬ IsOpenBallLebesguePoint μ u x}, ae_iff.mp hae,
    fun x hx y hy ↦ ?_⟩
  exact eDist_eq_eNorm_sub (u x) (u y) ▸ (h_doub.enorm_sub_le_maximalFunction hp₀ hτ hu hP
    (not_not.mp hx) (not_not.mp hy)).trans_eq (by ring)

/-- **Hajłasz–Koskela $M^{1,p}$ seminorm bound** above the Poincaré exponent (`0 < p₀ < p`) for maps
into a real Banach space `E`. -/
theorem IsDoublingMeasureWith.hajlaszSeminorm_le_of_satisfiesBallPoincareWith {C_d C_P : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {p₀ p τ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ < p) (hτ : 0 < τ)
    {u : X → E} {g : X → ℝ≥0∞} (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p₀ τ C_P μ u g) (hg_meas : AEMeasurable g μ) :
    hajlaszSeminorm (ENNReal.ofReal p) μ u ≤ (hajlaszKoskelaConst C_d C_P : ℝ≥0∞) *
      (ENNReal.ofReal ((p / p₀) * 2 ^ (p / p₀) / ((p / p₀) - 1)) * (C_d : ℝ≥0∞) ^ 3) ^ (1 / p) *
      eLpNorm g (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := hp₀.trans hp; set q : ℝ := p / p₀
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  let m : X → ℝ≥0∞ := fun x ↦ TauCeti.maximalFunction μ (fun z ↦ g z ^ p₀) x ^ (1 / p₀)
  have hm_meas : Measurable m := (TauCeti.measurable_maximalFunction_of_sFinite
    (by simpa only [eNorm_eq_self] using hg_meas.pow_const p₀)).pow_const (1 / p₀)
  have hint_m : ∫⁻ x, m x ^ p ∂μ ≤
      ENNReal.ofReal (q * 2 ^ q / (q - 1)) * (C_d : ℝ≥0∞) ^ 3 * ∫⁻ x, g x ^ p ∂μ := by
    have hlhs : (fun x ↦ m x ^ p) = fun x ↦ TauCeti.maximalFunction μ (fun z ↦ g z ^ p₀) x ^ q := by
      ext x; dsimp [m, q]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    have hrhs : (fun x ↦ (g x ^ p₀) ^ q) = fun x ↦ g x ^ p := by
      ext x; dsimp [q]; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₀.ne']
    rw [hlhs, ← hrhs]
    exact h_doub.lintegral_rpow_maximalFunction_ennreal_le (hg_meas.pow_const p₀)
      ((one_lt_div hp₀).mpr hp)
  have hm_lp : eLpNorm m (ENNReal.ofReal p) μ ≤
      (ENNReal.ofReal (q * 2 ^ q / (q - 1)) * (C_d : ℝ≥0∞) ^ 3) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hm_meas.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
        ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
    simp_rw [eNorm_eq_self]; exact (ENNReal.rpow_le_rpow hint_m
      (one_div_nonneg.mpr hp_pos.le)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le))
  refine (hajlaszSeminorm_le (measurable_hajlaszKoskelaGradient C_d C_P hg_meas).aemeasurable
    (h_doub.isHajlaszGradient_maximalFunction hp₀ hτ hu hP)).trans ?_
  rw [eLpNorm_const_mul_ennreal hm_meas.aestronglyMeasurable]
  exact (mul_le_mul_right hm_lp _).trans_eq (by ring)

/-- **Hajłasz–Koskela $M^{1,p}$ embedding** above the Poincaré exponent (`1 ≤ p₀ < p`) for maps
into a real Banach space `E`. -/
theorem IsDoublingMeasureWith.memHajlaszSobolev_of_satisfiesBallPoincareWith {C_d C_P : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {p₀ p τ : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ < p) (hτ : 0 < τ)
    {u : X → E} {g : X → ℝ≥0∞} (hu_lp : MemLp u (ENNReal.ofReal p) μ)
    (hP : SatisfiesBallPoincareWith 1 p₀ τ C_P μ u g)
    (hg_lp : eLpNorm g (ENNReal.ofReal p) μ < ⊤) : MemHajlaszSobolev (ENNReal.ofReal p) μ u := by
  have hu_ball : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ := fun z ρ _ ↦
    have := isFiniteMeasure_restrict.mpr (h_doub.measure_ball_lt_top z ρ).ne
    (hu_lp.restrict (ball z ρ)).integrable (ENNReal.one_le_ofReal.mpr (hp₀.trans hp.le))
  have hg_meas : AEMeasurable g μ := (by_contra fun hnot ↦
    lt_irrefl ⊤ (eLpNorm_of_not_aestronglyMeasurable hnot ▸ hg_lp) :
      AEStronglyMeasurable g μ).aemeasurable
  refine memHajlaszSobolev_iff_hajlaszSeminorm_lt_top.mpr ⟨hu_lp,
    (h_doub.hajlaszSeminorm_le_of_satisfiesBallPoincareWith (zero_lt_one.trans_le hp₀) hp hτ
      hu_ball hP hg_meas).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ((zero_lt_one.trans_le hp₀).trans hp).le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)))) hg_lp

end SobolevEmbedding

/-! ### 4. Critical BMO and Morrey–Hölder Continuity (`thm:mm-morrey-bmo`) -/

section MorreyBMO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma rpow_setLAverage_le_of_measure_ball_ge {μ : Measure X} {g : X → ℝ≥0∞} {Q p c ρ : ℝ}
    {z : X} (hp : 0 < p) (hc : 0 < c) (hρ : 0 < ρ)
    (hvol : ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q ≤ μ (ball z ρ)) :
    (⨍⁻ w in ball z ρ, g w ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (c ^ (-1 / p) * ρ ^ (-Q / p)) * (∫⁻ w, g w ^ p ∂μ) ^ (1 / p) := by
  have havg : ⨍⁻ w in ball z ρ, g w ^ p ∂μ ≤
      (∫⁻ w, g w ^ p ∂μ) / (ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q) := by
    rw [setLAverage_eq]; exact ENNReal.div_le_div (setLIntegral_le_lintegral _ _) hvol
  refine (ENNReal.rpow_le_rpow havg (one_div_nonneg.mpr hp.le)).trans_eq ?_
  rw [ENNReal.div_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul, mul_one_div,
    ENNReal.ofReal_rpow_of_pos hc, ENNReal.ofReal_rpow_of_pos hρ,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 2; rw [mul_inv, show -1 / p = -(1 / p) by ring, show -Q / p = -(Q / p) by ring,
    Real.rpow_neg hc.le, Real.rpow_neg hρ.le]

/-- **Critical $p = Q$ bounded mean oscillation seminorm bound (`lintegral` form).** -/
theorem bmoSeminorm_le_lintegral_of_satisfiesBallPoincareWith {Q τ c : ℝ} {C_P : ℝ≥0}
    {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞} (hQ : 0 < Q) (hτ : 0 < τ) (hc : 0 < c)
    (hvol : ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal c * ENNReal.ofReal (τ * r) ^ Q ≤ μ (ball x (τ * r)))
    (hP : SatisfiesBallPoincareWith 1 Q τ C_P μ u g) :
    TauCeti.bmoSeminorm u μ ≤ (C_P : ℝ≥0∞) * ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (c ^ (-1 / Q)) *
      (∫⁻ z, g z ^ Q ∂μ) ^ (1 / Q) := by
  refine TauCeti.bmoSeminorm_le fun x r ↦ ?_
  rcases le_or_gt r 0 with hr | hr; · simp [ball_eq_empty.mpr hr]
  refine (((satisfiesBallPoincareWith_one_iff.mp hP) x hr).trans (mul_le_mul' le_rfl
    (rpow_setLAverage_le_of_measure_ball_ge hQ hc (mul_pos hτ hr) (hvol x hr)))).trans_eq ?_
  have hcancel : ENNReal.ofReal r * ENNReal.ofReal (c ^ (-1 / Q) * (τ * r) ^ (-Q / Q)) =
      ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (c ^ (-1 / Q)) := by
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le)]
    congr 1; rw [neg_div_self hQ.ne', Real.rpow_neg_one, mul_inv]; field_simp [hr.ne']
  rw [mul_assoc (C_P : ℝ≥0∞), ← mul_assoc (ENNReal.ofReal r), hcancel]; ring

/-- **Critical $p = Q$ bounded mean oscillation seminorm bound (`eLpNorm` form).** -/
theorem bmoSeminorm_le_eLpNorm_of_satisfiesBallPoincareWith {Q τ c : ℝ} {C_P : ℝ≥0} {μ : Measure X}
    {u : X → E} {g : X → ℝ≥0∞} (hQ : 0 < Q) (hτ : 0 < τ) (hc : 0 < c)
    (hvol : ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal c * ENNReal.ofReal (τ * r) ^ Q ≤ μ (ball x (τ * r)))
    (hP : SatisfiesBallPoincareWith 1 Q τ C_P μ u g) :
    TauCeti.bmoSeminorm u μ ≤ (C_P : ℝ≥0∞) * ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (c ^ (-1 / Q)) *
      eLpNorm g (ENNReal.ofReal Q) μ := by
  have hlint := bmoSeminorm_le_lintegral_of_satisfiesBallPoincareWith hQ hτ hc hvol hP
  rcases eq_or_ne C_P 0 with rfl | hCP; · exact (hlint.trans_eq (by simp)).trans zero_le
  by_cases hgm : AEStronglyMeasurable g μ
  · rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hQ).ne'
      ENNReal.ofReal_ne_top hgm, ENNReal.toReal_ofReal hQ.le,
      show (fun z ↦ ‖g z‖ₑ ^ Q) = fun z ↦ g z ^ Q by ext z; simp]
  · rw [eLpNorm_of_not_aestronglyMeasurable hgm, ENNReal.mul_top (mul_ne_zero (mul_ne_zero
      (ENNReal.coe_ne_zero.mpr hCP) (ENNReal.ofReal_pos.mpr (inv_pos.mpr hτ)).ne')
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne')]; exact le_top

/-- **Critical $p = Q$ $\mathrm{BMO}$ embedding.** -/
theorem memBMO_of_satisfiesBallPoincareWith {Q τ c : ℝ} {C_P : ℝ≥0} {μ : Measure X} {u : X → E}
    {g : X → ℝ≥0∞} (hQ : 0 < Q) (hτ : 0 < τ) (hc : 0 < c)
    (hvol : ∀ (x : X) {r : ℝ}, 0 < r →
      ENNReal.ofReal c * ENNReal.ofReal (τ * r) ^ Q ≤ μ (ball x (τ * r)))
    (hu : LocallyIntegrable u μ) (hP : SatisfiesBallPoincareWith 1 Q τ C_P μ u g)
    (hg : eLpNorm g (ENNReal.ofReal Q) μ < ⊤) : TauCeti.MemBMO u μ :=
  TauCeti.memBMO_iff.mpr ⟨hu,
    (bmoSeminorm_le_eLpNorm_of_satisfiesBallPoincareWith hQ hτ hc hvol hP).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) hg⟩

/-- Supercritical Morrey–Hölder constant for `0 < Q < p`. -/
noncomputable def morreyHolderConst (C_d C_P : ℝ≥0) (Q p τ c : ℝ) : ℝ :=
  (C_P : ℝ) * τ ^ (-Q / p) * c ^ (-1 / p) * (C_d : ℝ) ^ 2 *
    (2 / (1 - (2 : ℝ) ^ (-(1 - Q / p))) + (1 + (C_d : ℝ) ^ 2) * (2 : ℝ) ^ (1 - Q / p))

/-- Evaluation formula for `MeasureTheory.morreyHolderConst`. -/
@[simp, grind =]
theorem morreyHolderConst_apply (C_d C_P : ℝ≥0) (Q p τ c : ℝ) : morreyHolderConst C_d C_P Q p τ c =
    (C_P : ℝ) * τ ^ (-Q / p) * c ^ (-1 / p) * (C_d : ℝ) ^ 2 *
      (2 / (1 - (2 : ℝ) ^ (-(1 - Q / p))) + (1 + (C_d : ℝ) ^ 2) * (2 : ℝ) ^ (1 - Q / p)) := rfl

/-- Nonnegativity of `morreyHolderConst` in the supercritical regime `0 < Q < p`, `0 ≤ τ, c`. -/
theorem morreyHolderConst_nonneg (C_d C_P : ℝ≥0) {Q p τ c : ℝ} (hQ : 0 < Q) (hQp : Q < p)
    (hτ : 0 ≤ τ) (hc : 0 ≤ c) : 0 ≤ morreyHolderConst C_d C_P Q p τ c := by
  have hα : 0 < 1 - Q / p := sub_pos.mpr ((div_lt_one (hQ.trans hQp)).mpr hQp)
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(1 - Q / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  rw [morreyHolderConst_apply]; positivity

private lemma morrey_ball_oscillation_le {C_P : ℝ≥0} {μ : Measure X} {Q p τ c R : ℝ}
    (hQ : 0 < Q) (hQp : Q < p) (hτ : 0 < τ) (hc : 0 < c) (hR : 0 < R)
    (hvol : ∀ (z : X) {ρ : ℝ}, 0 < ρ → ρ ≤ 4 * τ * R →
      ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q ≤ μ (ball z ρ))
    {u : X → E} {g : X → ℝ≥0∞} (hP : SatisfiesBallPoincareWith 1 p τ C_P μ u g)
    (hg : eLpNorm g (ENNReal.ofReal p) μ < ⊤) (z : X) {s : ℝ} (hs : 0 < s) (hsR : s ≤ 2 * R) :
    ⨍⁻ w in ball z s, ‖u w - ⨍ v in ball z s, u v ∂μ‖ₑ ∂μ ≤
      ENNReal.ofReal ((C_P : ℝ) * τ ^ (-Q / p) * c ^ (-1 / p) *
        (eLpNorm g (ENNReal.ofReal p) μ).toReal) * ENNReal.ofReal (s ^ (1 - Q / p)) := by
  have hp : 0 < p := hQ.trans hQp
  have hgm : AEStronglyMeasurable g μ :=
    by_contra fun hnot ↦ lt_irrefl ⊤ (eLpNorm_of_not_aestronglyMeasurable hnot ▸ hg)
  have hlp_eq : (∫⁻ w, g w ^ p ∂μ) ^ (1 / p) =
      ENNReal.ofReal (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
    rw [ENNReal.ofReal_toReal hg.ne, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hgm, ENNReal.toReal_ofReal hp.le]
    simp_rw [eNorm_eq_self]
  refine (((satisfiesBallPoincareWith_one_iff.mp hP) z hs).trans (mul_le_mul' le_rfl
    (rpow_setLAverage_le_of_measure_ball_ge hp hc (mul_pos hτ hs)
      (hvol z (mul_pos hτ hs) (by nlinarith))))).trans_eq ?_
  rw [hlp_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [Real.mul_rpow hτ.le hs.le,
    show (C_P : ℝ) * s * (c ^ (-1 / p) * (τ ^ (-Q / p) * s ^ (-Q / p)) *
      (eLpNorm g (ENNReal.ofReal p) μ).toReal) = (C_P : ℝ) * τ ^ (-Q / p) * c ^ (-1 / p) *
      (eLpNorm g (ENNReal.ofReal p) μ).toReal * (s * s ^ (-Q / p)) by ring,
    show s * s ^ (-Q / p) = s ^ (1 : ℝ) * s ^ (-(Q / p)) by rw [Real.rpow_one]; ring_nf,
    ← Real.rpow_add hs, sub_eq_add_neg]

variable [CompleteSpace E]

/-- **Supercritical Morrey–Hölder bound** at open-ball Lebesgue points (`0 < Q < p`) for maps into
a real Banach space `E`. -/
theorem IsDoublingMeasureWith.norm_sub_le_of_satisfiesBallPoincareWith {C_d C_P : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {Q p τ c R : ℝ} (hQ : 0 < Q) (hQp : Q < p) (hτ : 0 < τ)
    (hc : 0 < c) (hR : 0 < R) (hvol : ∀ (z : X) {ρ : ℝ}, 0 < ρ → ρ ≤ 4 * τ * R →
      ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q ≤ μ (ball z ρ))
    {u : X → E} {g : X → ℝ≥0∞} (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p τ C_P μ u g) (hg : eLpNorm g (ENNReal.ofReal p) μ < ⊤)
    {x y : X} (hx : IsOpenBallLebesguePoint μ u x) (hy : IsOpenBallLebesguePoint μ u y)
    (hxy : dist x y ≤ R) :
    ‖u x - u y‖ ≤ morreyHolderConst C_d C_P Q p τ c * (eLpNorm g (ENNReal.ofReal p) μ).toReal *
      dist x y ^ (1 - Q / p) := by
  have hα : 0 < 1 - Q / p := sub_pos.mpr ((div_lt_one (hQ.trans hQp)).mpr hQp)
  have hK_nonneg : 0 ≤ morreyHolderConst C_d C_P Q p τ c *
      (eLpNorm g (ENNReal.ofReal p) μ).toReal * dist x y ^ (1 - Q / p) :=
    mul_nonneg (mul_nonneg (morreyHolderConst_nonneg C_d C_P hQ hQp hτ.le hc.le)
      ENNReal.toReal_nonneg) (Real.rpow_nonneg dist_nonneg _)
  rcases eq_or_lt_of_le (@dist_nonneg _ _ x y) with hxy0 | hr₀
  · rw [eq_of_dist_eq_zero_of_isOpenBallLebesguePoint hxy0.symm hx hy, sub_self, norm_zero]
    exact hK_nonneg
  set r₀ : ℝ := dist x y; set α : ℝ := 1 - Q / p
  set A : ℝ := (C_P : ℝ) * τ ^ (-Q / p) * c ^ (-1 / p)
  set G : ℝ := (eLpNorm g (ENNReal.ofReal p) μ).toReal; have hAG_nonneg : 0 ≤ A * G := by positivity
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  have hdyadic : ∀ z : X, IsOpenBallLebesguePoint μ u z → ‖u z - ⨍ w in ball z r₀, u w ∂μ‖ₑ ≤
      ENNReal.ofReal ((C_d : ℝ) ^ 2 * (A * G) * (r₀ ^ α / (1 - (2 : ℝ) ^ (-α)))) := fun z hz ↦ by
    refine (enorm_sub_setAverage_ball_le_of_dyadic_decay h_doub hu hz hr₀ hα
      (M := ENNReal.ofReal (A * G)) fun k ↦ ?_).trans_eq ?_
    · exact morrey_ball_oscillation_le hQ hQp hτ hc hR hvol hP hg z (mul_pos hr₀ (by positivity))
        ((mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
          (hxy.trans (by linarith)))
    · rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  have hy_tail : ‖(⨍ w in ball y r₀, u w ∂μ) - u y‖ₑ ≤
      ENNReal.ofReal ((C_d : ℝ) ^ 2 * (A * G) * (r₀ ^ α / (1 - (2 : ℝ) ^ (-α)))) := by
    rw [eNorm_sub_rev]; exact hdyadic y hy
  have hmid : ‖(⨍ w in ball x r₀, u w ∂μ) - ⨍ w in ball y r₀, u w ∂μ‖ₑ ≤
      ENNReal.ofReal (((C_d : ℝ) ^ 2 + (C_d : ℝ) ^ 4) * (A * G) * ((2 : ℝ) ^ α * r₀ ^ α)) := by
    refine (enorm_setAverage_ball_sub_setAverage_ball_le h_doub hu hr₀).trans <|
      (mul_le_mul_right (morrey_ball_oscillation_le hQ hQp hτ hc hR hvol hP hg x
        (by positivity : 0 < 2 * r₀) (by linarith : 2 * r₀ ≤ 2 * R)) _).trans_eq ?_
    rw [show (C_d : ℝ≥0∞) ^ 2 + (C_d : ℝ≥0∞) ^ 4 = ENNReal.ofReal ((C_d : ℝ) ^ 2 + (C_d : ℝ) ^ 4) by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [← ENNReal.coe_pow, ENNReal.ofReal_coe_nnreal], Real.mul_rpow zero_le_two hr₀.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have htot : ‖u x - u y‖ₑ ≤ ENNReal.ofReal (morreyHolderConst C_d C_P Q p τ c * G * r₀ ^ α) :=
    (enorm_sub_le_enorm_sub_add₃ _ _ _ _).trans <|
      (add_le_add (add_le_add (hdyadic x hx) hmid) hy_tail).trans_eq <| by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [morreyHolderConst_apply]; dsimp [A, α]; ring
  rw [← eDist_eq_eNorm_sub, edist_dist, dist_eq_norm] at htot
  exact (ENNReal.ofReal_le_ofReal_iff hK_nonneg).mp htot

/-- **Local Morrey–Hölder continuity** for continuous maps into a real Banach space `E`
(`dist x y ≤ R`, `0 < Q < p`). -/
theorem IsDoublingMeasureWith.norm_sub_le_of_continuous [OpensMeasurableSpace X] {C_d C_P : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {Q p τ c R : ℝ} (hQ : 0 < Q) (hQp : Q < p) (hτ : 0 < τ)
    (hc : 0 < c) (hR : 0 < R) (hvol : ∀ (z : X) {ρ : ℝ}, 0 < ρ → ρ ≤ 4 * τ * R →
      ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q ≤ μ (ball z ρ))
    {u : X → E} {g : X → ℝ≥0∞} (hu_cont : Continuous u)
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p τ C_P μ u g) (hg : eLpNorm g (ENNReal.ofReal p) μ < ⊤)
    {x y : X} (hxy : dist x y ≤ R) :
    ‖u x - u y‖ ≤ morreyHolderConst C_d C_P Q p τ c * (eLpNorm g (ENNReal.ofReal p) μ).toReal *
      dist x y ^ (1 - Q / p) := by
  have hleb : ∀ z : X, IsOpenBallLebesguePoint μ u z := fun z ↦
    hu_cont.continuousAt.isOpenBallLebesguePoint
      (eventually_mem_nhdsWithin.mono fun r hr ↦ (hu z hr).aestronglyMeasurable)
  exact h_doub.norm_sub_le_of_satisfiesBallPoincareWith hQ hQp hτ hc hR hvol hu hP hg
    (hleb x) (hleb y) hxy

/-- **Global Morrey–Hölder continuity** (`0 < Q < p`) for continuous maps into a real Banach
space `E`. -/
theorem IsDoublingMeasureWith.norm_sub_le_of_continuous_of_forall_pos [OpensMeasurableSpace X]
    {C_d C_P : ℝ≥0} {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {Q p τ c : ℝ} (hQ : 0 < Q) (hQp : Q < p) (hτ : 0 < τ)
    (hc : 0 < c) (hvol : ∀ (z : X) {ρ : ℝ}, 0 < ρ →
      ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q ≤ μ (ball z ρ))
    {u : X → E} {g : X → ℝ≥0∞} (hu_cont : Continuous u)
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p τ C_P μ u g) (hg : eLpNorm g (ENNReal.ofReal p) μ < ⊤)
    (x y : X) :
    ‖u x - u y‖ ≤ morreyHolderConst C_d C_P Q p τ c * (eLpNorm g (ENNReal.ofReal p) μ).toReal *
      dist x y ^ (1 - Q / p) :=
  h_doub.norm_sub_le_of_continuous hQ hQp hτ hc (lt_max_of_lt_right zero_lt_one)
    (fun z _ hρ _ ↦ hvol z hρ) hu_cont hu hP hg (le_max_left (dist x y) 1)

/-- Bundled `HolderWith` form of `IsDoublingMeasureWith.norm_sub_le_of_continuous_of_forall_pos`
into a real Banach space `E`. -/
theorem IsDoublingMeasureWith.holderWith_of_continuous [OpensMeasurableSpace X] {C_d C_P : ℝ≥0}
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h_doub : IsDoublingMeasureWith C_d μ) {Q p τ c : ℝ} (hQ : 0 < Q) (hQp : Q < p) (hτ : 0 < τ)
    (hc : 0 < c) (hvol : ∀ (z : X) {ρ : ℝ}, 0 < ρ →
      ENNReal.ofReal c * ENNReal.ofReal ρ ^ Q ≤ μ (ball z ρ))
    {u : X → E} {g : X → ℝ≥0∞} (hu_cont : Continuous u)
    (hu : ∀ (z : X) {ρ : ℝ}, 0 < ρ → IntegrableOn u (ball z ρ) μ)
    (hP : SatisfiesBallPoincareWith 1 p τ C_P μ u g) (hg : eLpNorm g (ENNReal.ofReal p) μ < ⊤) :
    HolderWith
      (morreyHolderConst C_d C_P Q p τ c * (eLpNorm g (ENNReal.ofReal p) μ).toReal).toNNReal
      (1 - Q / p).toNNReal u := fun x y ↦ by
  have hα : 0 ≤ 1 - Q / p := (sub_pos.mpr ((div_lt_one (hQ.trans hQp)).mpr hQp)).le
  have hC : 0 ≤ morreyHolderConst C_d C_P Q p τ c * (eLpNorm g (ENNReal.ofReal p) μ).toReal :=
    mul_nonneg (morreyHolderConst_nonneg C_d C_P hQ hQp hτ.le hc.le) ENNReal.toReal_nonneg
  rw [edist_dist, dist_eq_norm, edist_dist, Real.coe_toNNReal _ hα,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hC, ← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal
      (h_doub.norm_sub_le_of_continuous_of_forall_pos hQ hQp hτ hc hvol hu_cont hu hP hg x y)

end MorreyBMO

end MeasureTheory
