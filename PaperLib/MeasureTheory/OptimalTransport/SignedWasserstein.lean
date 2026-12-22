module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Signed Wasserstein Cost, Overlap-Dropping Decomposition, and $W_1$ Duality

Develops Mainini's signed $p$-Wasserstein cost `MeasureTheory.signedWassersteinEDist` and its
real-valued specialization `MeasureTheory.signedWassersteinDist` on `MeasureTheory.SignedMeasure`,
finitely supported discrete signed measures on finite measurable-singleton spaces, Mainini's
overlap-dropping comparison inequality, signed difference bounds, Kantorovich–Rubinstein duality
and metric triangle inequality for $W_1^\pm$, and explicit sharpness and counterexample witnesses on
$\mathbb{R}$.

## Main declarations

- `MeasureTheory.signedWassersteinEDist`, `MeasureTheory.signedWassersteinEDist_def`,
  `MeasureTheory.signedWassersteinDist`, `MeasureTheory.signedWassersteinDist_def`,
  `MeasureTheory.signedWassersteinDist_nonneg`, `MeasureTheory.signedWassersteinEDist_self`,
  `MeasureTheory.signedWassersteinEDist_self_of_measurable_edist`,
  `MeasureTheory.signedWassersteinDist_self`,
  `MeasureTheory.signedWassersteinDist_self_of_measurable_edist`,
  `MeasureTheory.signedWassersteinEDist_comm`, `MeasureTheory.signedWassersteinDist_comm`,
  `MeasureTheory.signedWassersteinEDist_neg_neg`,
  `MeasureTheory.signedWassersteinEDist_of_toSignedMeasure`,
  `MeasureTheory.signedWassersteinDist_of_toSignedMeasure`,
  `MeasureTheory.signedWassersteinEDist_eq_top_of_univ_ne`,
  `MeasureTheory.signedWassersteinEDist_ne_top_of_hasFiniteMoment`,
  `MeasureTheory.signedWassersteinEDist_ne_top_of_measurable`,
  `MeasureTheory.signedWassersteinEDist_ne_top`.
- `MeasureTheory.discreteSignedMeasure`, `MeasureTheory.discreteSignedMeasure_def`,
  `MeasureTheory.discreteSignedMeasure_apply`, `MeasureTheory.discreteSignedMeasure_univ`,
  `MeasureTheory.discreteSignedMeasure_singleton`, `MeasureTheory.discreteSignedMeasure_zero`,
  `MeasureTheory.discreteSignedMeasure_add`, `MeasureTheory.discreteSignedMeasure_neg`,
  `MeasureTheory.discreteSignedMeasure_sub`, `MeasureTheory.discreteSignedMeasure_smul`,
  `MeasureTheory.discreteSignedMeasure_posPart`, `MeasureTheory.discreteSignedMeasure_negPart`.
- `MeasureTheory.wassersteinEDist_le_jordanDecomposition_sub`,
  `MeasureTheory.wassersteinEDist_rpow_le_jordanDecomposition_sub`,
  `MeasureTheory.wassersteinDist_le_jordanDecomposition_sub`,
  `MeasureTheory.wassersteinDist_le_jordanDecomposition_sub_of_boundedSpace`,
  `MeasureTheory.signedWassersteinEDist_le_jordanDecomposition_sub`,
  `MeasureTheory.signedWassersteinDist_le_jordanDecomposition_sub`,
  `MeasureTheory.signedWassersteinDist_le_jordanDecomposition_sub_of_boundedSpace`,
  `MeasureTheory.signedWassersteinEDist_add_right_le`,
  `MeasureTheory.signedWassersteinDist_add_right_le`,
  `MeasureTheory.signedWassersteinDist_add_right_le_of_boundedSpace`,
  `MeasureTheory.signedWassersteinEDist_add_le_sub`,
  `MeasureTheory.signedWassersteinDist_add_le_sub`,
  `MeasureTheory.signedWassersteinDist_add_le_sub_of_boundedSpace`.
- `MeasureTheory.signedWassersteinEDist_one_eq_iSup`,
  `MeasureTheory.signedWassersteinEDist_one_eq_iSup_of_boundedSpace`,
  `MeasureTheory.signedWassersteinEDist_one_eq_jordanDecomposition`,
  `MeasureTheory.signedWassersteinEDist_one_eq_jordanDecomposition_of_boundedSpace`,
  `MeasureTheory.signedWassersteinEDist_one_triangle`,
  `MeasureTheory.signedWassersteinDist_one_triangle`,
  `MeasureTheory.signedWassersteinEDist_one_triangle_of_boundedSpace`,
  `MeasureTheory.signedWassersteinDist_one_triangle_of_boundedSpace`,
  `MeasureTheory.signedWassersteinEDist_one_add_le`,
  `MeasureTheory.wassersteinEDist_one_jordanDecomposition_add_le`,
  `MeasureTheory.wassersteinEDist_one_jordanDecomposition_add_le_of_boundedSpace`,
  `MeasureTheory.wassersteinDist_one_jordanDecomposition_add_le`.
- `MeasureTheory.signedWassersteinEDist_one_dirac_zero_one_two`,
  `MeasureTheory.signedWassersteinDist_one_dirac_zero_one_two`,
  `MeasureTheory.signedWassersteinDist_one_signed_triangle_eq_witness`,
  `MeasureTheory.exists_strict_wassersteinDist_two_lt_jordanDecomposition_sub`,
  `MeasureTheory.not_triangle_signedWassersteinDist_witness`,
  `MeasureTheory.exists_not_triangle_signedWassersteinDist`.

## References

* Erik Lager, Gilles Mordant, Amit Moscovich, *Quantifying the noise sensitivity of the
  Wasserstein metric for images*, arXiv:2510.01015 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Signed Jordan–Hahn mass and dominance helpers -/

section JordanHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma toJordanDecomposition_toSignedMeasure_posPart (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.posPart = μ := by
  have h := Measure.toJordanDecomposition_toSignedMeasure_sub (μ := μ) (ν := 0)
  rw [Measure.toSignedMeasure_zero, sub_zero] at h
  rw [h, Measure.jordanDecompositionOfToSignedMeasureSub_posPart, Measure.sub_zero]

private lemma toJordanDecomposition_toSignedMeasure_negPart (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  have h := Measure.toJordanDecomposition_toSignedMeasure_sub (μ := μ) (ν := 0)
  rw [Measure.toSignedMeasure_zero, sub_zero] at h
  rw [h, Measure.jordanDecompositionOfToSignedMeasureSub_negPart, Measure.zero_sub]

private lemma toSignedMeasure_posPart_add_negPart_sub (μ ν : SignedMeasure X) :
    (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart).toSignedMeasure -
      (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart).toSignedMeasure =
      μ - ν := by
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  conv_rhs =>
    rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition μ,
      ← SignedMeasure.toSignedMeasure_toJordanDecomposition ν]
  simp only [JordanDecomposition.toSignedMeasure, sub_eq_add_neg, neg_add, neg_neg]
  abel

private lemma posPart_add_negPart_univ_eq_iff (μ ν : SignedMeasure X) :
    (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart) Set.univ =
      (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) Set.univ ↔
      μ Set.univ = ν Set.univ := by
  have hμ := μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  have hν := ν.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  have heq :
      (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart) Set.univ =
        (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) Set.univ ↔
      (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart).real Set.univ =
        (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart).real Set.univ := by
    rw [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [heq, measureReal_add_apply, measureReal_add_apply, hμ, hν]
  constructor <;> intro h <;> linarith

private lemma sub_toJordanDecomposition_posPart_le (μ ν : SignedMeasure X) :
    (μ - ν).toJordanDecomposition.posPart ≤
      μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart := by
  rw [← toSignedMeasure_posPart_add_negPart_sub μ ν,
    Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart]
  exact Measure.sub_le

private lemma sub_toJordanDecomposition_negPart_le (μ ν : SignedMeasure X) :
    (μ - ν).toJordanDecomposition.negPart ≤
      ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart := by
  rw [← toSignedMeasure_posPart_add_negPart_sub μ ν,
    Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact Measure.sub_le

private lemma sub_toJordanDecomposition_univ_eq (μ ν : SignedMeasure X)
    (hmass : μ Set.univ = ν Set.univ) :
    (μ - ν).toJordanDecomposition.posPart Set.univ =
      (μ - ν).toJordanDecomposition.negPart Set.univ := by
  have h0 : (μ - ν) Set.univ = 0 := by rw [_root_.sub_apply, hmass, sub_self]
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ MeasurableSet.univ, sub_eq_zero,
    measureReal_def, measureReal_def] at h0
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h0

private lemma sub_toJordanDecomposition_posPart_add_eq (μ ν : SignedMeasure X) :
    (μ - ν).toJordanDecomposition.posPart +
        (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) =
      (μ - ν).toJordanDecomposition.negPart +
        (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart) := by
  rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff]
  simp only [Measure.toSignedMeasure_add]
  have h1 := toSignedMeasure_posPart_add_negPart_sub μ ν
  conv_rhs at h1 => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition (μ - ν)]
  simp only [Measure.toSignedMeasure_add, JordanDecomposition.toSignedMeasure] at h1
  rw [← sub_eq_zero] at h1 ⊢
  rw [← neg_eq_zero, ← h1]
  abel

end JordanHelpers

/-! ### 2. Signed Wasserstein cost definition and basic API -/

section Definitions

variable {X : Type*} [MeasurableSpace X] [EDist X]

/-- **Mainini's signed $p$-Wasserstein extended cost** between two signed measures `μ` and `ν`,
defined as the ordinary $p$-Wasserstein distance between `μ_+ + ν_-` and `ν_+ + μ_-`. -/
def signedWassersteinEDist (p : ℝ≥0∞) (μ ν : SignedMeasure X) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist p
    (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart)
    (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart)

/-- **Mainini's real-valued signed $p$-Wasserstein cost**
`(signedWassersteinEDist p μ ν).toReal`. -/
def signedWassersteinDist (p : ℝ≥0∞) (μ ν : SignedMeasure X) : ℝ :=
  (signedWassersteinEDist p μ ν).toReal

/-- Unfolding formula for `MeasureTheory.signedWassersteinEDist`. -/
theorem signedWassersteinEDist_def (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    signedWassersteinEDist p μ ν =
      TauCeti.wassersteinEDist p
        (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart)
        (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) := rfl

/-- Unfolding formula for `MeasureTheory.signedWassersteinDist`. -/
theorem signedWassersteinDist_def (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    signedWassersteinDist p μ ν = (signedWassersteinEDist p μ ν).toReal := rfl

/-- The real-valued signed Wasserstein cost is always nonnegative. -/
theorem signedWassersteinDist_nonneg (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    0 ≤ signedWassersteinDist p μ ν := ENNReal.toReal_nonneg

/-- Taking opposite signs swaps the two arguments of `signedWassersteinEDist`. -/
theorem signedWassersteinEDist_neg_neg (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    signedWassersteinEDist p (-μ) (-ν) = signedWassersteinEDist p ν μ := by
  simp only [signedWassersteinEDist_def, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart, add_comm]

/-- On nonnegative finite measures coerced to signed measures, `signedWassersteinEDist` recovers
`TauCeti.wassersteinEDist`. -/
theorem signedWassersteinEDist_of_toSignedMeasure (p : ℝ≥0∞) (μ₀ ν₀ : Measure X)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] :
    signedWassersteinEDist p μ₀.toSignedMeasure ν₀.toSignedMeasure =
      TauCeti.wassersteinEDist p μ₀ ν₀ := by
  rw [signedWassersteinEDist_def, toJordanDecomposition_toSignedMeasure_posPart,
    toJordanDecomposition_toSignedMeasure_posPart, toJordanDecomposition_toSignedMeasure_negPart,
    toJordanDecomposition_toSignedMeasure_negPart, add_zero, add_zero]

/-- Real-valued version of `signedWassersteinEDist_of_toSignedMeasure`. -/
theorem signedWassersteinDist_of_toSignedMeasure (p : ℝ≥0∞) (μ₀ ν₀ : Measure X)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] :
    signedWassersteinDist p μ₀.toSignedMeasure ν₀.toSignedMeasure =
      (TauCeti.wassersteinEDist p μ₀ ν₀).toReal := by
  rw [signedWassersteinDist_def, signedWassersteinEDist_of_toSignedMeasure]

/-- Signed measures of unequal total mass have extended signed Wasserstein cost `⊤`. -/
theorem signedWassersteinEDist_eq_top_of_univ_ne (p : ℝ≥0∞) {μ ν : SignedMeasure X}
    (h : μ Set.univ ≠ ν Set.univ) : signedWassersteinEDist p μ ν = ⊤ := by
  rw [signedWassersteinEDist_def]
  refine TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling ?_ p
  rw [TauCeti.exists_isCoupling_iff, posPart_add_negPart_univ_eq_iff]
  exact h

end Definitions

section DiagonalAndSymmetry

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableSpace X]

/-- Under a measurable diagonal, `signedWassersteinEDist p μ μ = 0`. -/
@[simp]
theorem signedWassersteinEDist_self [MeasurableEq X] (p : ℝ≥0∞) (μ : SignedMeasure X) :
    signedWassersteinEDist p μ μ = 0 := by
  rw [signedWassersteinEDist_def, TauCeti.wassersteinEDist_self]

/-- Version of `signedWassersteinEDist_self` using joint measurability of `edist`. -/
theorem signedWassersteinEDist_self_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) (μ : SignedMeasure X) :
    signedWassersteinEDist p μ μ = 0 := by
  rw [signedWassersteinEDist_def, TauCeti.wassersteinEDist_self_of_measurable_edist hd]

/-- Under a measurable diagonal, `signedWassersteinDist p μ μ = 0`. -/
@[simp]
theorem signedWassersteinDist_self [MeasurableEq X] (p : ℝ≥0∞) (μ : SignedMeasure X) :
    signedWassersteinDist p μ μ = 0 := by
  rw [signedWassersteinDist_def, signedWassersteinEDist_self, ENNReal.toReal_zero]

/-- Version of `signedWassersteinDist_self` using joint measurability of `edist`. -/
theorem signedWassersteinDist_self_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) (μ : SignedMeasure X) :
    signedWassersteinDist p μ μ = 0 := by
  rw [signedWassersteinDist_def, signedWassersteinEDist_self_of_measurable_edist hd,
    ENNReal.toReal_zero]

/-- Symmetry of `signedWassersteinEDist` when the ground extended distance is measurable. -/
theorem signedWassersteinEDist_comm (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    signedWassersteinEDist p μ ν = signedWassersteinEDist p ν μ := by
  rw [signedWassersteinEDist_def, signedWassersteinEDist_def, TauCeti.wassersteinEDist_comm hd]

/-- Symmetry of `signedWassersteinDist` when the ground extended distance is measurable. -/
theorem signedWassersteinDist_comm (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    signedWassersteinDist p μ ν = signedWassersteinDist p ν μ := by
  rw [signedWassersteinDist_def, signedWassersteinDist_def, signedWassersteinEDist_comm hd]

end DiagonalAndSymmetry

section Finiteness

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma hasFiniteMoment_add_of_measurable
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} {μ ν : Measure X}
    [IsFiniteMeasure ν] (hμ : TauCeti.HasFiniteMoment p μ)
    (hν : TauCeti.HasFiniteMoment p ν) : TauCeti.HasFiniteMoment p (μ + ν) := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  have hsec : AEStronglyMeasurable (fun y ↦ edist x₀ y) ν :=
    (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact TauCeti.hasFiniteMoment_def.2 ⟨x₀, memLp_dist_iff_memLp_edist.1 <|
    (memLp_dist_iff_memLp_edist.2 hx₀).add_measure (memLp_dist_iff_memLp_edist.2 (hν.memLp hsec))⟩

private lemma hasFiniteMoment_mono_measure {p : ℝ≥0∞} {μ ν : Measure X}
    (hle : μ ≤ ν) (hν : TauCeti.HasFiniteMoment p ν) : TauCeti.HasFiniteMoment p μ :=
  let ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hν
  TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_measure hle⟩

private lemma add_hasFiniteMoment_posPart
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {μ ε : SignedMeasure X}
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hεp : TauCeti.HasFiniteMoment 1 ε.toJordanDecomposition.posPart) :
    TauCeti.HasFiniteMoment 1 (μ + ε).toJordanDecomposition.posPart := by
  have hle : (μ + ε).toJordanDecomposition.posPart ≤
      μ.toJordanDecomposition.posPart + ε.toJordanDecomposition.posPart := by
    rw [show μ + ε = μ - (-ε) by abel]
    simpa [SignedMeasure.toJordanDecomposition_neg] using
      sub_toJordanDecomposition_posPart_le μ (-ε)
  exact hasFiniteMoment_mono_measure hle (hasFiniteMoment_add_of_measurable hd hμp hεp)

private lemma add_hasFiniteMoment_negPart
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {μ ε : SignedMeasure X}
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hεn : TauCeti.HasFiniteMoment 1 ε.toJordanDecomposition.negPart) :
    TauCeti.HasFiniteMoment 1 (μ + ε).toJordanDecomposition.negPart := by
  have hle : (μ + ε).toJordanDecomposition.negPart ≤
      ε.toJordanDecomposition.negPart + μ.toJordanDecomposition.negPart := by
    rw [show μ + ε = μ - (-ε) by abel]
    simpa [SignedMeasure.toJordanDecomposition_neg] using
      sub_toJordanDecomposition_negPart_le μ (-ε)
  exact hasFiniteMoment_mono_measure hle (hasFiniteMoment_add_of_measurable hd hεn hμn)

private lemma wassersteinEDist_ne_top_of_hasFiniteMoment_aux
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ)
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    TauCeti.wassersteinEDist p μ ν ≠ ⊤ := by
  by_cases hμ0 : μ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 (hmass ▸ Measure.measure_univ_eq_zero.2 hμ0)
    subst hμ0 hν0
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist hd]
    exact ENNReal.zero_ne_top
  · have hν0 : ν ≠ 0 := fun h0 ↦
      hμ0 (Measure.measure_univ_eq_zero.1 (hmass.trans (by simp [h0])))
    have hm0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ0
    have hmtop : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
    let _ : NeZero μ := ⟨hμ0⟩; let _ : NeZero ν := ⟨hν0⟩
    let μ' : Measure X := (μ Set.univ)⁻¹ • μ; let ν' : Measure X := (μ Set.univ)⁻¹ • ν
    have hμ' : IsProbabilityMeasure μ' := inferInstance
    have hν' : IsProbabilityMeasure ν' := ⟨by simp [ν', ← hmass, ENNReal.inv_mul_cancel hm0 hmtop]⟩
    have hW' : TauCeti.wassersteinEDist p μ' ν' ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd
        (hμ.smul_measure (ENNReal.inv_ne_top.2 hm0))).1
        (hν.smul_measure (ENNReal.inv_ne_top.2 hm0))
    have hμ_eq : μ Set.univ • μ' = μ := by simp [μ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
    have hν_eq : μ Set.univ • ν' = ν := by simp [ν', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
    rw [← hμ_eq, ← hν_eq, TauCeti.wassersteinEDist_smul hm0 hmtop]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hmtop) hW'

/-- Equal-mass signed measures whose positive and negative parts have finite `p`-moment lie at
finite signed `p`-Wasserstein cost. -/
theorem signedWassersteinEDist_ne_top_of_hasFiniteMoment
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) {μ ν : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ)
    (hμp : TauCeti.HasFiniteMoment p μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment p μ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment p ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment p ν.toJordanDecomposition.negPart) :
    signedWassersteinEDist p μ ν ≠ ⊤ :=
  wassersteinEDist_ne_top_of_hasFiniteMoment_aux hd ((posPart_add_negPart_univ_eq_iff μ ν).2 hmass)
    (hasFiniteMoment_add_of_measurable hd hμp hνn) (hasFiniteMoment_add_of_measurable hd hνp hμn)

private lemma wassersteinEDist_ne_top_of_boundedSpace [BoundedSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.wassersteinEDist p μ ν ≠ ⊤ := by
  by_cases hμ0 : μ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 (hmass ▸ Measure.measure_univ_eq_zero.2 hμ0)
    subst hμ0 hν0
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist hd]
    exact ENNReal.zero_ne_top
  · obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.1 ‹BoundedSpace X›
    have hm0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ0
    let π : Measure (X × X) := (μ Set.univ)⁻¹ • μ.prod ν
    have hπ : TauCeti.IsCoupling π μ ν := TauCeti.isCoupling_inv_smul_prod hmass
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hπ0 : π ≠ 0 := fun h0 ↦
      hm0 (by have hu := hπ.measure_univ_left; rwa [h0, FunLike.coe_zero, Pi.zero_apply] at hu)
    have hle : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ≤
        eLpNorm (fun _ : X × X ↦ ENNReal.ofReal C) p π :=
      eLpNorm_mono_eNorm hd.aestronglyMeasurable fun z ↦ by
        simpa only [eNorm_eq_self, edist_dist] using ENNReal.ofReal_le_ofReal (hC z.1 z.2)
    have hbound_top : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal C) p π ≠ ⊤ := by
      by_cases hp0 : p = 0
      · subst hp0; rw [eLpNorm_exponent_zero aestronglyMeasurable_const]; exact ENNReal.zero_ne_top
      · rw [eLpNorm_const _ hp0 hπ0]
        exact ENNReal.mul_ne_top (by simp)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top π _))
    exact ne_top_of_le_ne_top hbound_top ((TauCeti.wassersteinEDist_le hπ p).trans hle)

/-- Equal-mass signed measures on a bounded pseudometric space with measurable ground distance have
finite signed `p`-Wasserstein cost for every exponent `p : ℝ≥0∞`. -/
theorem signedWassersteinEDist_ne_top_of_measurable [BoundedSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞) {μ ν : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ) : signedWassersteinEDist p μ ν ≠ ⊤ :=
  wassersteinEDist_ne_top_of_boundedSpace hd p ((posPart_add_negPart_univ_eq_iff μ ν).2 hmass)

/-- Equal-mass signed measures on a second-countable bounded pseudometric space with open sets
measurable have finite signed `p`-Wasserstein cost for every exponent `p : ℝ≥0∞`. -/
theorem signedWassersteinEDist_ne_top [OpensMeasurableSpace X] [SecondCountableTopology X]
    [BoundedSpace X] (p : ℝ≥0∞) {μ ν : SignedMeasure X} (hmass : μ Set.univ = ν Set.univ) :
    signedWassersteinEDist p μ ν ≠ ⊤ :=
  signedWassersteinEDist_ne_top_of_measurable measurable_edist p hmass

end Finiteness

/-! ### 3. Finitely supported discrete signed measures -/

section DiscreteSignedMeasureDef

variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- The discrete signed measure on a finite measurable space associated to `f : X → ℝ`,
constructed as the difference of finite Dirac sums for the positive and negative parts of `f`. -/
def discreteSignedMeasure (f : X → ℝ) : SignedMeasure X :=
  let _ : IsFiniteMeasure (∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x) :=
    ⟨by simp [ENNReal.sum_lt_top]⟩
  let _ : IsFiniteMeasure (∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x) :=
    ⟨by simp [ENNReal.sum_lt_top]⟩
  (∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x).toSignedMeasure -
    (∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x).toSignedMeasure

/-- Unfolding formula for `MeasureTheory.discreteSignedMeasure`. -/
theorem discreteSignedMeasure_def (f : X → ℝ) :
    discreteSignedMeasure f =
      let _ : IsFiniteMeasure (∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x) :=
        ⟨by simp [ENNReal.sum_lt_top]⟩
      let _ : IsFiniteMeasure (∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x) :=
        ⟨by simp [ENNReal.sum_lt_top]⟩
      (∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x).toSignedMeasure -
        (∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x).toSignedMeasure := rfl

end DiscreteSignedMeasureDef

section DiscreteSignedMeasureAPI

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Evaluation of `MeasureTheory.discreteSignedMeasure` on any set `s : Set X`. -/
@[simp, grind =]
theorem discreteSignedMeasure_apply (f : X → ℝ) (s : Set X) :
    discreteSignedMeasure f s = ∑ x : X, s.indicator f x := by
  classical
  have hs : MeasurableSet s := s.toFinite.measurableSet
  let μp : Measure X := ∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x
  let μn : Measure X := ∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x
  let _ : IsFiniteMeasure μp := ⟨by simp [μp, ENNReal.sum_lt_top]⟩
  let _ : IsFiniteMeasure μn := ⟨by simp [μn, ENNReal.sum_lt_top]⟩
  rw [discreteSignedMeasure_def]
  change (μp.toSignedMeasure - μn.toSignedMeasure) s = _
  rw [Measure.toSignedMeasure_sub_apply hs]
  simp only [μp, μn, measureReal_def, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp),
    ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · simp only [hx, ↓reduceIte, ENNReal.toReal_ofReal (le_max_right _ _)]
    rcases le_total (f x) 0 with h | h <;> simp [h]
  · simp [hx]

/-- Total mass of `MeasureTheory.discreteSignedMeasure`. -/
theorem discreteSignedMeasure_univ (f : X → ℝ) :
    discreteSignedMeasure f Set.univ = ∑ x : X, f x := by simp

/-- Evaluation of `MeasureTheory.discreteSignedMeasure` on a singleton `{x}`. -/
theorem discreteSignedMeasure_singleton (f : X → ℝ) (x : X) :
    discreteSignedMeasure f {x} = f x := by
  classical rw [discreteSignedMeasure_apply]; simp [Set.indicator_apply]

/-- The discrete signed measure of the zero function is `0`. -/
@[simp, grind =]
theorem discreteSignedMeasure_zero : discreteSignedMeasure (0 : X → ℝ) = 0 := by ext s _; simp

/-- Additivity of `MeasureTheory.discreteSignedMeasure`. -/
@[simp, grind =]
theorem discreteSignedMeasure_add (f g : X → ℝ) :
    discreteSignedMeasure (f + g) = discreteSignedMeasure f + discreteSignedMeasure g := by
  ext s _
  simp only [discreteSignedMeasure_apply, _root_.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Negation of `MeasureTheory.discreteSignedMeasure`. -/
@[simp, grind =]
theorem discreteSignedMeasure_neg (f : X → ℝ) :
    discreteSignedMeasure (-f) = -discreteSignedMeasure f := by
  ext s _
  simp only [discreteSignedMeasure_apply, neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Subtraction of `MeasureTheory.discreteSignedMeasure`. -/
@[simp, grind =]
theorem discreteSignedMeasure_sub (f g : X → ℝ) :
    discreteSignedMeasure (f - g) = discreteSignedMeasure f - discreteSignedMeasure g := by
  ext s _
  simp only [discreteSignedMeasure_apply, _root_.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Real scalar multiplication of `MeasureTheory.discreteSignedMeasure`. -/
@[simp, grind =]
theorem discreteSignedMeasure_smul (c : ℝ) (f : X → ℝ) :
    discreteSignedMeasure (c • f) = c • discreteSignedMeasure f := by
  ext s _
  simp only [discreteSignedMeasure_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma discreteSignedMeasure_mutuallySingular (f : X → ℝ) :
    (∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x) ⟂ₘ
      (∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x) := by
  classical
  let S : Set X := {x : X | f x ≤ 0}
  refine ⟨S, S.toFinite.measurableSet, ?_, ?_⟩
  · simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · have hfx : f x ≤ 0 := by simpa [S] using hx
      simp [hx, max_eq_right hfx]
    · simp [hx]
  · simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ Sᶜ
    · have hfx : 0 < f x := lt_of_not_ge (by simpa [S] using hx)
      simp [hx, max_eq_right (by linarith : -f x ≤ 0)]
    · simp [hx]

private lemma discreteSignedMeasure_jordan_eq (f : X → ℝ) :
    let _ : IsFiniteMeasure (∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x) :=
      ⟨by simp [ENNReal.sum_lt_top]⟩
    let _ : IsFiniteMeasure (∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x) :=
      ⟨by simp [ENNReal.sum_lt_top]⟩
    (discreteSignedMeasure f).toJordanDecomposition =
      { posPart := ∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x
        negPart := ∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x
        mutuallySingular := discreteSignedMeasure_mutuallySingular f } := by
  refine SignedMeasure.toJordanDecomposition_eq ?_
  ext s hs
  rw [discreteSignedMeasure_def, JordanDecomposition.toSignedMeasure]

/-- Positive part of the Jordan decomposition of `discreteSignedMeasure f`. -/
@[simp, grind =]
theorem discreteSignedMeasure_posPart (f : X → ℝ) :
    (discreteSignedMeasure f).toJordanDecomposition.posPart =
      ∑ x : X, ENNReal.ofReal (max (f x) 0) • Measure.dirac x := by
  simpa using congrArg JordanDecomposition.posPart (discreteSignedMeasure_jordan_eq f)

/-- Negative part of the Jordan decomposition of `discreteSignedMeasure f`. -/
@[simp, grind =]
theorem discreteSignedMeasure_negPart (f : X → ℝ) :
    (discreteSignedMeasure f).toJordanDecomposition.negPart =
      ∑ x : X, ENNReal.ofReal (max (-f x) 0) • Measure.dirac x := by
  simpa using congrArg JordanDecomposition.negPart (discreteSignedMeasure_jordan_eq f)

end DiscreteSignedMeasureAPI

/-! ### 4. Mainini overlap-dropping decomposition and signed difference bounds -/

section MaininiOverlapDropping

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableSpace X]

/-- **Mainini overlap-dropping decomposition (`ℝ≥0∞`)**: dropping the common lattice meet `μ ⊓ ν`
cannot decrease the $p$-Wasserstein distance between finite measures `μ` and `ν`. -/
theorem wassersteinEDist_le_jordanDecomposition_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ≤
      TauCeti.wassersteinEDist p
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart := by
  refine TauCeti.le_wassersteinEDist fun π' hπ' ↦ ?_
  set σ : Measure X := μ ⊓ ν
  have hπ : TauCeti.IsCoupling (σ.diagonalCoupling + π') μ ν := by
    have hadd := σ.isCoupling_diagonalCoupling.add hπ'
    rwa [ProbabilityTheory.inf_add_toJordanDecomposition_posPart,
      ProbabilityTheory.inf_add_toJordanDecomposition_negPart] at hadd
  refine (TauCeti.wassersteinEDist_le hπ p).trans ?_
  have hdiag0 : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p σ.diagonalCoupling = 0 := by
    rw [← σ.measurePreserving_diagonal.map_eq,
      eLpNorm_map_measure hd.aestronglyMeasurable
        (measurable_id'.prodMk measurable_id').aemeasurable]
    exact eLpNorm_eq_zero_of_ae_zero (.of_forall fun x ↦ by simp)
  by_cases hp0 : p = 0
  · subst hp0; rw [eLpNorm_exponent_zero hd.aestronglyMeasurable]; exact zero_le
  · by_cases hp : p = ∞
    · subst hp
      rw [eLpNorm_exponent_top hd.aestronglyMeasurable,
        eLpNorm_exponent_top hd.aestronglyMeasurable, eLpNormEssSup_add_measure,
        ← eLpNorm_exponent_top hd.aestronglyMeasurable, hdiag0]
      exact max_le zero_le le_rfl
    · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      have hpow := eLpNorm_add_measure_rpow_le (p := p) (fun z : X × X ↦ edist z.1 z.2)
        σ.diagonalCoupling π'
      rw [hdiag0, ENNReal.zero_rpow_of_pos hr, zero_add] at hpow
      exact (ENNReal.rpow_le_rpow_iff hr).1 hpow

/-- **Mainini overlap-dropping decomposition (power form)**: for all exponents `p : ℝ≥0∞`,
`W_p(μ, ν) ^ p.toReal ≤ W_p((μ - ν)_+, (μ - ν)_-) ^ p.toReal`. -/
theorem wassersteinEDist_rpow_le_jordanDecomposition_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤
      TauCeti.wassersteinEDist p
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ^ p.toReal :=
  ENNReal.rpow_le_rpow (wassersteinEDist_le_jordanDecomposition_sub hd p μ ν)
    ENNReal.toReal_nonneg

/-- **Mainini overlap-dropping decomposition (`ℝ`)** when the residual Wasserstein distance is
finite. -/
theorem wassersteinDist_le_jordanDecomposition_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : TauCeti.wassersteinEDist p
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
      (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ≠ ⊤) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤
      (TauCeti.wassersteinEDist p
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart).toReal :=
  ENNReal.toReal_mono hfin (wassersteinEDist_le_jordanDecomposition_sub hd p μ ν)

/-- **Signed Wasserstein difference bound (`ℝ≥0∞`)**: for arbitrary signed measures `μ` and `ν`,
`W_p^±(μ, ν) ≤ W_p((μ - ν)_+, (μ - ν)_-)`. -/
theorem signedWassersteinEDist_le_jordanDecomposition_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν : SignedMeasure X) :
    signedWassersteinEDist p μ ν ≤
      TauCeti.wassersteinEDist p
        (μ - ν).toJordanDecomposition.posPart
        (μ - ν).toJordanDecomposition.negPart := by
  rw [signedWassersteinEDist_def]
  have hle := wassersteinEDist_le_jordanDecomposition_sub hd p
    (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart)
    (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart)
  rwa [toSignedMeasure_posPart_add_negPart_sub] at hle

/-- **Signed Wasserstein difference bound (`ℝ`)** when `W_p((μ - ν)_+, (μ - ν)_-)` is finite. -/
theorem signedWassersteinDist_le_jordanDecomposition_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) {μ ν : SignedMeasure X}
    (hfin : TauCeti.wassersteinEDist p
      (μ - ν).toJordanDecomposition.posPart
      (μ - ν).toJordanDecomposition.negPart ≠ ⊤) :
    signedWassersteinDist p μ ν ≤
      (TauCeti.wassersteinEDist p
        (μ - ν).toJordanDecomposition.posPart
        (μ - ν).toJordanDecomposition.negPart).toReal :=
  ENNReal.toReal_mono hfin (signedWassersteinEDist_le_jordanDecomposition_sub hd p μ ν)

/-- **Additive noise bound (`ℝ≥0∞`)**: `W_p^±(μ, μ + ε) ≤ W_p(ε_-, ε_+)`. -/
theorem signedWassersteinEDist_add_right_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ε : SignedMeasure X) :
    signedWassersteinEDist p μ (μ + ε) ≤
      TauCeti.wassersteinEDist p
        ε.toJordanDecomposition.negPart
        ε.toJordanDecomposition.posPart := by
  have h := signedWassersteinEDist_le_jordanDecomposition_sub hd p μ (μ + ε)
  have hsub : μ - (μ + ε) = -ε := by abel
  simpa [hsub, SignedMeasure.toJordanDecomposition_neg] using h

/-- **Additive noise bound (`ℝ`)** when `W_p(ε_-, ε_+)` is finite. -/
theorem signedWassersteinDist_add_right_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ε : SignedMeasure X)
    (hfin : TauCeti.wassersteinEDist p
      ε.toJordanDecomposition.negPart
      ε.toJordanDecomposition.posPart ≠ ⊤) :
    signedWassersteinDist p μ (μ + ε) ≤
      (TauCeti.wassersteinEDist p
        ε.toJordanDecomposition.negPart
        ε.toJordanDecomposition.posPart).toReal :=
  ENNReal.toReal_mono hfin (signedWassersteinEDist_add_right_le hd p μ ε)

/-- **Perturbed pair difference bound (`ℝ≥0∞`)**:
`W_p^±(μ + ε₁, ν + ε₂) ≤ W_p((μ + ε₁ - (ν + ε₂))_+, (μ + ε₁ - (ν + ε₂))_-)`. -/
theorem signedWassersteinEDist_add_le_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν ε₁ ε₂ : SignedMeasure X) :
    signedWassersteinEDist p (μ + ε₁) (ν + ε₂) ≤
      TauCeti.wassersteinEDist p
        ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.posPart
        ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.negPart :=
  signedWassersteinEDist_le_jordanDecomposition_sub hd p (μ + ε₁) (ν + ε₂)

/-- **Perturbed pair difference bound (`ℝ`)** when the residual distance is finite. -/
theorem signedWassersteinDist_add_le_sub
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (p : ℝ≥0∞) (μ ν ε₁ ε₂ : SignedMeasure X)
    (hfin : TauCeti.wassersteinEDist p
      ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.posPart
      ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.negPart ≠ ⊤) :
    signedWassersteinDist p (μ + ε₁) (ν + ε₂) ≤
      (TauCeti.wassersteinEDist p
        ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.posPart
        ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.negPart).toReal :=
  ENNReal.toReal_mono hfin (signedWassersteinEDist_add_le_sub hd p μ ν ε₁ ε₂)

end MaininiOverlapDropping

section MaininiBoundedSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [BoundedSpace X]

/-- Bounded-space specialization of `wassersteinDist_le_jordanDecomposition_sub` for equal-mass
finite measures. -/
theorem wassersteinDist_le_jordanDecomposition_sub_of_boundedSpace
    (p : ℝ≥0∞) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤
      (TauCeti.wassersteinEDist p
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart
        (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart).toReal := by
  refine wassersteinDist_le_jordanDecomposition_sub measurable_edist p ?_
  have hmass' : μ.toSignedMeasure Set.univ = ν.toSignedMeasure Set.univ := by
    simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def, hmass]
  exact wassersteinEDist_ne_top_of_boundedSpace measurable_edist p
    (sub_toJordanDecomposition_univ_eq μ.toSignedMeasure ν.toSignedMeasure hmass')

/-- Bounded-space specialization of `signedWassersteinDist_le_jordanDecomposition_sub` for
equal-mass signed measures. -/
theorem signedWassersteinDist_le_jordanDecomposition_sub_of_boundedSpace
    (p : ℝ≥0∞) {μ ν : SignedMeasure X} (hmass : μ Set.univ = ν Set.univ) :
    signedWassersteinDist p μ ν ≤
      (TauCeti.wassersteinEDist p
        (μ - ν).toJordanDecomposition.posPart
        (μ - ν).toJordanDecomposition.negPart).toReal :=
  signedWassersteinDist_le_jordanDecomposition_sub measurable_edist p <|
    wassersteinEDist_ne_top_of_boundedSpace measurable_edist p
      (sub_toJordanDecomposition_univ_eq μ ν hmass)

/-- Bounded-space specialization of `signedWassersteinDist_add_right_le` when `ε Set.univ = 0`. -/
theorem signedWassersteinDist_add_right_le_of_boundedSpace
    (p : ℝ≥0∞) (μ : SignedMeasure X) {ε : SignedMeasure X} (hε : ε Set.univ = 0) :
    signedWassersteinDist p μ (μ + ε) ≤
      (TauCeti.wassersteinEDist p
        ε.toJordanDecomposition.negPart
        ε.toJordanDecomposition.posPart).toReal := by
  refine signedWassersteinDist_add_right_le measurable_edist p μ ε ?_
  have hmass : ε.toJordanDecomposition.negPart Set.univ =
      ε.toJordanDecomposition.posPart Set.univ := by
    simpa [SignedMeasure.toJordanDecomposition_neg] using
      sub_toJordanDecomposition_univ_eq 0 ε (by simp [hε])
  exact wassersteinEDist_ne_top_of_boundedSpace measurable_edist p hmass

/-- Bounded-space specialization of `signedWassersteinDist_add_le_sub` when
`μ Set.univ = ν Set.univ` and `ε₁ Set.univ = ε₂ Set.univ`. -/
theorem signedWassersteinDist_add_le_sub_of_boundedSpace
    (p : ℝ≥0∞) {μ ν ε₁ ε₂ : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ) (hε : ε₁ Set.univ = ε₂ Set.univ) :
    signedWassersteinDist p (μ + ε₁) (ν + ε₂) ≤
      (TauCeti.wassersteinEDist p
        ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.posPart
        ((μ + ε₁) - (ν + ε₂)).toJordanDecomposition.negPart).toReal :=
  signedWassersteinDist_add_le_sub measurable_edist p μ ν ε₁ ε₂ <|
    wassersteinEDist_ne_top_of_boundedSpace measurable_edist p
      (sub_toJordanDecomposition_univ_eq (μ + ε₁) (ν + ε₂) (by simp [hmass, hε]))

end MaininiBoundedSpace

/-! ### 5. Signed $W_1$ Kantorovich–Rubinstein duality and triangle inequality -/

section SignedW1Duality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]

private lemma wassersteinEDist_one_eq_iSup_of_isFiniteMeasure {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦
    TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf
      (hμ.integrable_of_lipschitzWith hf) (hν.integrable_of_lipschitzWith hf))
  by_cases hμ0 : μ = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 (hmass ▸ Measure.measure_univ_eq_zero.2 hμ0)
    subst hμ0 hν0
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
    exact zero_le
  · have hν0 : ν ≠ 0 := fun h0 ↦
      hμ0 (Measure.measure_univ_eq_zero.1 (hmass.trans (by simp [h0])))
    have hm0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ0
    have hmtop : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
    let _ : NeZero μ := ⟨hμ0⟩; let _ : NeZero ν := ⟨hν0⟩
    let μ' : Measure X := (μ Set.univ)⁻¹ • μ; let ν' : Measure X := (μ Set.univ)⁻¹ • ν
    have hμ' : IsProbabilityMeasure μ' := inferInstance
    have hν' : IsProbabilityMeasure ν' := ⟨by simp [ν', ← hmass, ENNReal.inv_mul_cancel hm0 hmtop]⟩
    have hμ_eq : μ Set.univ • μ' = μ := by simp [μ', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
    have hν_eq : μ Set.univ • ν' = ν := by simp [ν', smul_smul, ENNReal.mul_inv_cancel hm0 hmtop]
    have hW : TauCeti.wassersteinEDist 1 μ ν = μ Set.univ * TauCeti.wassersteinEDist 1 μ' ν' := by
      conv_lhs => rw [← hμ_eq, ← hν_eq]
      rw [TauCeti.wassersteinEDist_smul hm0 hmtop]; simp
    rw [hW, TauCeti.wassersteinEDist_one_eq_iSup (hμ.smul_measure (ENNReal.inv_ne_top.2 hm0))
      (hν.smul_measure (ENNReal.inv_ne_top.2 hm0)), ENNReal.mul_iSup]
    refine iSup_le fun f ↦ ?_
    by_cases hf : LipschitzWith 1 f
    · rw [iSup_pos hf]
      have hint (ρ : Measure X) :
          ∫ x, f x ∂(μ Set.univ • ρ) = (μ Set.univ).toReal * ∫ x, f x ∂ρ :=
        integral_smul_measure _ _
      have heq : μ Set.univ * ENNReal.ofReal (∫ x, f x ∂μ' - ∫ x, f x ∂ν') =
          ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
        rw [← ENNReal.ofReal_toReal hmtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_sub,
          ← hint μ', ← hint ν', hμ_eq, hν_eq]
      rw [heq]
      exact le_iSup₂_of_le f hf le_rfl
    · simp [hf]

/-- **Signed $W_1$ Kantorovich–Rubinstein duality**: under equal total mass and finite first
moments on the positive and negative parts, `signedWassersteinEDist 1 μ ν` is the supremum of
`(∫ f dμ_+ - ∫ f dμ_-) - (∫ f dν_+ - ∫ f dν_-)` over all `1`-Lipschitz functions `f : X → ℝ`. -/
theorem signedWassersteinEDist_one_eq_iSup {μ ν : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart) :
    signedWassersteinEDist 1 μ ν =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal
          ((∫ x, f x ∂μ.toJordanDecomposition.posPart -
              ∫ x, f x ∂μ.toJordanDecomposition.negPart) -
            (∫ x, f x ∂ν.toJordanDecomposition.posPart -
              ∫ x, f x ∂ν.toJordanDecomposition.negPart)) := by
  rw [signedWassersteinEDist_def, wassersteinEDist_one_eq_iSup_of_isFiniteMeasure
    ((posPart_add_negPart_univ_eq_iff μ ν).2 hmass)
    (hasFiniteMoment_add_of_measurable measurable_edist hμp hνn)
    (hasFiniteMoment_add_of_measurable measurable_edist hνp hμn)]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  rw [integral_add_measure (hμp.integrable_of_lipschitzWith hf)
      (hνn.integrable_of_lipschitzWith hf),
    integral_add_measure (hνp.integrable_of_lipschitzWith hf)
      (hμn.integrable_of_lipschitzWith hf)]
  congr 1; ring

/-- **Signed $W_1$ Jordan–Wasserstein identity**: under equal total mass and finite first moments,
`W_1^±(μ, ν) = W_1((μ - ν)_+, (μ - ν)_-)`. -/
theorem signedWassersteinEDist_one_eq_jordanDecomposition {μ ν : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart) :
    signedWassersteinEDist 1 μ ν =
      TauCeti.wassersteinEDist 1
        (μ - ν).toJordanDecomposition.posPart
        (μ - ν).toJordanDecomposition.negPart := by
  have hPp := hasFiniteMoment_mono_measure (sub_toJordanDecomposition_posPart_le μ ν)
    (hasFiniteMoment_add_of_measurable measurable_edist hμp hνn)
  have hPn := hasFiniteMoment_mono_measure (sub_toJordanDecomposition_negPart_le μ ν)
    (hasFiniteMoment_add_of_measurable measurable_edist hνp hμn)
  rw [signedWassersteinEDist_one_eq_iSup hmass hμp hμn hνp hνn,
    wassersteinEDist_one_eq_iSup_of_isFiniteMeasure (sub_toJordanDecomposition_univ_eq μ ν hmass)
      hPp hPn]
  refine iSup_congr fun f ↦ iSup_congr fun hf ↦ ?_
  have heq := congrArg (fun m : Measure X ↦ ∫ x, f x ∂m)
    (sub_toJordanDecomposition_posPart_add_eq μ ν)
  rw [integral_add_measure (hPp.integrable_of_lipschitzWith hf)
      ((hνp.integrable_of_lipschitzWith hf).add_measure (hμn.integrable_of_lipschitzWith hf)),
    integral_add_measure (hPn.integrable_of_lipschitzWith hf)
      ((hμp.integrable_of_lipschitzWith hf).add_measure (hνn.integrable_of_lipschitzWith hf)),
    integral_add_measure (hνp.integrable_of_lipschitzWith hf) (hμn.integrable_of_lipschitzWith hf),
    integral_add_measure (hμp.integrable_of_lipschitzWith hf) (hνn.integrable_of_lipschitzWith hf)]
    at heq
  congr 1; linarith

/-- **Triangle inequality for $W_1^\pm$ (`ℝ≥0∞`)** under equal total mass and finite first
moments. -/
theorem signedWassersteinEDist_one_triangle {μ ρ ν : SignedMeasure X}
    (hμρ : μ Set.univ = ρ Set.univ) (hρν : ρ Set.univ = ν Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hρp : TauCeti.HasFiniteMoment 1 ρ.toJordanDecomposition.posPart)
    (hρn : TauCeti.HasFiniteMoment 1 ρ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart) :
    signedWassersteinEDist 1 μ ν ≤
      signedWassersteinEDist 1 μ ρ + signedWassersteinEDist 1 ρ ν := by
  rw [signedWassersteinEDist_one_eq_iSup (hμρ.trans hρν) hμp hμn hνp hνn,
    signedWassersteinEDist_one_eq_iSup hμρ hμp hμn hρp hρn,
    signedWassersteinEDist_one_eq_iSup hρν hρp hρn hνp hνn]
  refine iSup₂_le fun f hf ↦ ?_
  let I (g : X → ℝ) (s : SignedMeasure X) :=
    ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart
  change ENNReal.ofReal (I f μ - I f ν) ≤
    (⨆ (g : X → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal (I g μ - I g ρ)) +
      (⨆ (g : X → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal (I g ρ - I g ν))
  calc ENNReal.ofReal (I f μ - I f ν)
      = ENNReal.ofReal ((I f μ - I f ρ) + (I f ρ - I f ν)) := by congr 1; ring
    _ ≤ ENNReal.ofReal (I f μ - I f ρ) + ENNReal.ofReal (I f ρ - I f ν) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)

/-- **Triangle inequality for $W_1^\pm$ (`ℝ`)** under equal total mass and finite first moments. -/
theorem signedWassersteinDist_one_triangle {μ ρ ν : SignedMeasure X}
    (hμρ : μ Set.univ = ρ Set.univ) (hρν : ρ Set.univ = ν Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hρp : TauCeti.HasFiniteMoment 1 ρ.toJordanDecomposition.posPart)
    (hρn : TauCeti.HasFiniteMoment 1 ρ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart) :
    signedWassersteinDist 1 μ ν ≤
      signedWassersteinDist 1 μ ρ + signedWassersteinDist 1 ρ ν := by
  have h1 := signedWassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist 1
    hμρ hμp hμn hρp hρn
  have h2 := signedWassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist 1
    hρν hρp hρn hνp hνn
  rw [signedWassersteinDist_def, signedWassersteinDist_def, signedWassersteinDist_def,
    ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (signedWassersteinEDist_one_triangle hμρ hρν hμp hμn hρp hρn hνp hνn)

/-- **Subadditivity of $W_1^\pm$ under additive perturbations**:
`W_1^±(μ + ε₁, ν + ε₂) ≤ W_1^±(μ, ν) + W_1^±(ε₁, ε₂)`. -/
theorem signedWassersteinEDist_one_add_le {μ ν ε₁ ε₂ : SignedMeasure X}
    (hμν : μ Set.univ = ν Set.univ) (hε : ε₁ Set.univ = ε₂ Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart)
    (hε₁p : TauCeti.HasFiniteMoment 1 ε₁.toJordanDecomposition.posPart)
    (hε₁n : TauCeti.HasFiniteMoment 1 ε₁.toJordanDecomposition.negPart)
    (hε₂p : TauCeti.HasFiniteMoment 1 ε₂.toJordanDecomposition.posPart)
    (hε₂n : TauCeti.HasFiniteMoment 1 ε₂.toJordanDecomposition.negPart) :
    signedWassersteinEDist 1 (μ + ε₁) (ν + ε₂) ≤
      signedWassersteinEDist 1 μ ν + signedWassersteinEDist 1 ε₁ ε₂ := by
  have hm : (μ + ε₁) Set.univ = (ν + ε₂) Set.univ := by simp [hμν, hε]
  rw [signedWassersteinEDist_one_eq_iSup hm
      (add_hasFiniteMoment_posPart measurable_edist hμp hε₁p)
      (add_hasFiniteMoment_negPart measurable_edist hμn hε₁n)
      (add_hasFiniteMoment_posPart measurable_edist hνp hε₂p)
      (add_hasFiniteMoment_negPart measurable_edist hνn hε₂n),
    signedWassersteinEDist_one_eq_iSup hμν hμp hμn hνp hνn,
    signedWassersteinEDist_one_eq_iSup hε hε₁p hε₁n hε₂p hε₂n]
  refine iSup₂_le fun f hf ↦ ?_
  let I (g : X → ℝ) (s : SignedMeasure X) :=
    ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart
  have hlin (s t : SignedMeasure X)
      (hsp : TauCeti.HasFiniteMoment 1 s.toJordanDecomposition.posPart)
      (hsn : TauCeti.HasFiniteMoment 1 s.toJordanDecomposition.negPart)
      (htp : TauCeti.HasFiniteMoment 1 t.toJordanDecomposition.posPart)
      (htn : TauCeti.HasFiniteMoment 1 t.toJordanDecomposition.negPart) :
      I f (s + t) = I f s + I f t := by
    have hadd_eq : (s + t).toJordanDecomposition.posPart +
          (s.toJordanDecomposition.negPart + t.toJordanDecomposition.negPart) =
        (s + t).toJordanDecomposition.negPart +
          (s.toJordanDecomposition.posPart + t.toJordanDecomposition.posPart) := by
      rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff]
      simp only [Measure.toSignedMeasure_add]
      have hst : (s + t).toJordanDecomposition.posPart.toSignedMeasure -
          (s + t).toJordanDecomposition.negPart.toSignedMeasure = s + t := by
        simpa [JordanDecomposition.toSignedMeasure] using
          SignedMeasure.toSignedMeasure_toJordanDecomposition (s + t)
      conv_rhs at hst =>
        rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition s,
          ← SignedMeasure.toSignedMeasure_toJordanDecomposition t]
      simp only [JordanDecomposition.toSignedMeasure] at hst
      rw [← sub_eq_zero] at hst ⊢; rw [← hst]; abel
    have hi_stp :=
      (add_hasFiniteMoment_posPart measurable_edist hsp htp).integrable_of_lipschitzWith hf
    have hi_stn :=
      (add_hasFiniteMoment_negPart measurable_edist hsn htn).integrable_of_lipschitzWith hf
    have hi_sn := hsn.integrable_of_lipschitzWith hf
    have hi_tn := htn.integrable_of_lipschitzWith hf
    have hi_sp := hsp.integrable_of_lipschitzWith hf
    have hi_tp := htp.integrable_of_lipschitzWith hf
    have hint := congrArg (fun m : Measure X ↦ ∫ x, f x ∂m) hadd_eq
    rw [integral_add_measure hi_stp (hi_sn.add_measure hi_tn),
      integral_add_measure hi_stn (hi_sp.add_measure hi_tp),
      integral_add_measure hi_sn hi_tn, integral_add_measure hi_sp hi_tp] at hint
    dsimp only [I]; linarith
  change ENNReal.ofReal (I f (μ + ε₁) - I f (ν + ε₂)) ≤
    (⨆ (g : X → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal (I g μ - I g ν)) +
      (⨆ (g : X → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal (I g ε₁ - I g ε₂))
  calc ENNReal.ofReal (I f (μ + ε₁) - I f (ν + ε₂))
      = ENNReal.ofReal ((I f μ - I f ν) + (I f ε₁ - I f ε₂)) := by
        rw [hlin μ ε₁ hμp hμn hε₁p hε₁n, hlin ν ε₂ hνp hνn hε₂p hε₂n]; congr 1; ring
    _ ≤ ENNReal.ofReal (I f μ - I f ν) + ENNReal.ofReal (I f ε₁ - I f ε₂) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)

/-- **Jordan-part $W_1$ decomposition bound for additive perturbations**:
`W_1((μ + ε₁ - ν - ε₂)_+, (ν + ε₂ - μ - ε₁)_+) ≤ W_1^±(μ, ν) + W_1((ε₁ - ε₂)_+, (ε₁ - ε₂)_-)`. -/
theorem wassersteinEDist_one_jordanDecomposition_add_le
    {μ ν ε₁ ε₂ : SignedMeasure X}
    (hμν : μ Set.univ = ν Set.univ) (hε : ε₁ Set.univ = ε₂ Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart)
    (hε₁p : TauCeti.HasFiniteMoment 1 ε₁.toJordanDecomposition.posPart)
    (hε₁n : TauCeti.HasFiniteMoment 1 ε₁.toJordanDecomposition.negPart)
    (hε₂p : TauCeti.HasFiniteMoment 1 ε₂.toJordanDecomposition.posPart)
    (hε₂n : TauCeti.HasFiniteMoment 1 ε₂.toJordanDecomposition.negPart) :
    TauCeti.wassersteinEDist 1
        (μ + ε₁ - ν - ε₂).toJordanDecomposition.posPart
        (ν + ε₂ - μ - ε₁).toJordanDecomposition.posPart ≤
      signedWassersteinEDist 1 μ ν +
        TauCeti.wassersteinEDist 1
          (ε₁ - ε₂).toJordanDecomposition.posPart
          (ε₁ - ε₂).toJordanDecomposition.negPart := by
  have hneg1 : ν + ε₂ - μ - ε₁ = -((μ + ε₁) - (ν + ε₂)) := by abel
  have hsub1 : μ + ε₁ - ν - ε₂ = (μ + ε₁) - (ν + ε₂) := by abel
  rw [hsub1, hneg1, SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
    ← signedWassersteinEDist_one_eq_jordanDecomposition (by simp [hμν, hε])
      (add_hasFiniteMoment_posPart measurable_edist hμp hε₁p)
      (add_hasFiniteMoment_negPart measurable_edist hμn hε₁n)
      (add_hasFiniteMoment_posPart measurable_edist hνp hε₂p)
      (add_hasFiniteMoment_negPart measurable_edist hνn hε₂n),
    ← signedWassersteinEDist_one_eq_jordanDecomposition hε hε₁p hε₁n hε₂p hε₂n]
  exact signedWassersteinEDist_one_add_le hμν hε hμp hμn hνp hνn hε₁p hε₁n hε₂p hε₂n

/-- Real-valued version of `wassersteinEDist_one_jordanDecomposition_add_le`. -/
theorem wassersteinDist_one_jordanDecomposition_add_le
    {μ ν ε₁ ε₂ : SignedMeasure X}
    (hμν : μ Set.univ = ν Set.univ) (hε : ε₁ Set.univ = ε₂ Set.univ)
    (hμp : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.posPart)
    (hμn : TauCeti.HasFiniteMoment 1 μ.toJordanDecomposition.negPart)
    (hνp : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.posPart)
    (hνn : TauCeti.HasFiniteMoment 1 ν.toJordanDecomposition.negPart)
    (hε₁p : TauCeti.HasFiniteMoment 1 ε₁.toJordanDecomposition.posPart)
    (hε₁n : TauCeti.HasFiniteMoment 1 ε₁.toJordanDecomposition.negPart)
    (hε₂p : TauCeti.HasFiniteMoment 1 ε₂.toJordanDecomposition.posPart)
    (hε₂n : TauCeti.HasFiniteMoment 1 ε₂.toJordanDecomposition.negPart) :
    (TauCeti.wassersteinEDist 1
        (μ + ε₁ - ν - ε₂).toJordanDecomposition.posPart
        (ν + ε₂ - μ - ε₁).toJordanDecomposition.posPart).toReal ≤
      signedWassersteinDist 1 μ ν +
        (TauCeti.wassersteinEDist 1
          (ε₁ - ε₂).toJordanDecomposition.posPart
          (ε₁ - ε₂).toJordanDecomposition.negPart).toReal := by
  have h1 := signedWassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist 1
    hμν hμp hμn hνp hνn
  have h2 : TauCeti.wassersteinEDist 1
      (ε₁ - ε₂).toJordanDecomposition.posPart (ε₁ - ε₂).toJordanDecomposition.negPart ≠ ⊤ := by
    rw [← signedWassersteinEDist_one_eq_jordanDecomposition hε hε₁p hε₁n hε₂p hε₂n]
    exact signedWassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist 1 hε hε₁p hε₁n hε₂p hε₂n
  rw [signedWassersteinDist_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (wassersteinEDist_one_jordanDecomposition_add_le hμν hε hμp hμn hνp hνn hε₁p hε₁n hε₂p hε₂n)

end SignedW1Duality

section SignedW1BoundedSpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [BoundedSpace X]

omit [StandardBorelSpace X] [BoundedSpace X] in
private lemma signedWassersteinEDist_one_bounded_empty [IsEmpty X] (μ ν : SignedMeasure X) :
    signedWassersteinEDist 1 μ ν = 0 := by
  have hμ : μ = 0 := VectorMeasure.eq_zero_of_isEmpty μ
  have hν : ν = 0 := VectorMeasure.eq_zero_of_isEmpty ν
  subst hμ hν; exact signedWassersteinEDist_self_of_measurable_edist measurable_edist 1 0

/-- Bounded-space specialization of `signedWassersteinEDist_one_eq_iSup`. -/
theorem signedWassersteinEDist_one_eq_iSup_of_boundedSpace {μ ν : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ) :
    signedWassersteinEDist 1 μ ν =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal
          ((∫ x, f x ∂μ.toJordanDecomposition.posPart -
              ∫ x, f x ∂μ.toJordanDecomposition.negPart) -
            (∫ x, f x ∂ν.toJordanDecomposition.posPart -
              ∫ x, f x ∂ν.toJordanDecomposition.negPart)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [signedWassersteinEDist_one_bounded_empty]
    simp [Measure.eq_zero_of_isEmpty μ.toJordanDecomposition.posPart,
      Measure.eq_zero_of_isEmpty μ.toJordanDecomposition.negPart,
      Measure.eq_zero_of_isEmpty ν.toJordanDecomposition.posPart,
      Measure.eq_zero_of_isEmpty ν.toJordanDecomposition.negPart]
  · exact signedWassersteinEDist_one_eq_iSup hmass
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)

/-- Bounded-space specialization of `signedWassersteinEDist_one_eq_jordanDecomposition`. -/
theorem signedWassersteinEDist_one_eq_jordanDecomposition_of_boundedSpace {μ ν : SignedMeasure X}
    (hmass : μ Set.univ = ν Set.univ) :
    signedWassersteinEDist 1 μ ν =
      TauCeti.wassersteinEDist 1
        (μ - ν).toJordanDecomposition.posPart
        (μ - ν).toJordanDecomposition.negPart := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [signedWassersteinEDist_one_bounded_empty,
      Measure.eq_zero_of_isEmpty (μ - ν).toJordanDecomposition.posPart,
      Measure.eq_zero_of_isEmpty (μ - ν).toJordanDecomposition.negPart,
      TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
  · exact signedWassersteinEDist_one_eq_jordanDecomposition hmass
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)

/-- Bounded-space specialization of `signedWassersteinEDist_one_triangle`. -/
theorem signedWassersteinEDist_one_triangle_of_boundedSpace {μ ρ ν : SignedMeasure X}
    (hμρ : μ Set.univ = ρ Set.univ) (hρν : ρ Set.univ = ν Set.univ) :
    signedWassersteinEDist 1 μ ν ≤
      signedWassersteinEDist 1 μ ρ + signedWassersteinEDist 1 ρ ν := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [signedWassersteinEDist_one_bounded_empty]
  · exact signedWassersteinEDist_one_triangle hμρ hρν
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)

/-- Bounded-space specialization of `signedWassersteinDist_one_triangle`. -/
theorem signedWassersteinDist_one_triangle_of_boundedSpace {μ ρ ν : SignedMeasure X}
    (hμρ : μ Set.univ = ρ Set.univ) (hρν : ρ Set.univ = ν Set.univ) :
    signedWassersteinDist 1 μ ν ≤
      signedWassersteinDist 1 μ ρ + signedWassersteinDist 1 ρ ν := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [signedWassersteinDist_def, signedWassersteinEDist_one_bounded_empty]
  · exact signedWassersteinDist_one_triangle hμρ hρν
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)

/-- Bounded-space specialization of `wassersteinEDist_one_jordanDecomposition_add_le`. -/
theorem wassersteinEDist_one_jordanDecomposition_add_le_of_boundedSpace
    {μ ν ε₁ ε₂ : SignedMeasure X}
    (hμν : μ Set.univ = ν Set.univ) (hε : ε₁ Set.univ = ε₂ Set.univ) :
    TauCeti.wassersteinEDist 1
        (μ + ε₁ - ν - ε₂).toJordanDecomposition.posPart
        (ν + ε₂ - μ - ε₁).toJordanDecomposition.posPart ≤
      signedWassersteinEDist 1 μ ν +
        TauCeti.wassersteinEDist 1
          (ε₁ - ε₂).toJordanDecomposition.posPart
          (ε₁ - ε₂).toJordanDecomposition.negPart := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Measure.eq_zero_of_isEmpty (μ + ε₁ - ν - ε₂).toJordanDecomposition.posPart,
      Measure.eq_zero_of_isEmpty (ν + ε₂ - μ - ε₁).toJordanDecomposition.posPart,
      TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
    exact zero_le
  · exact wassersteinEDist_one_jordanDecomposition_add_le hμν hε
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)
      (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _)

end SignedW1BoundedSpace

/-! ### 6. Positive and negative witnesses on `ℝ` -/

section Witnesses

private lemma mutuallySingular_dirac_half_three_half_one :
    (Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)) ⟂ₘ Measure.dirac (1 : ℝ) := by
  refine ⟨{(1 : ℝ)}, measurableSet_singleton (1 : ℝ), ?_, ?_⟩
  · rw [add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]; norm_num
  · simp

private lemma signed_witness_rho_jordan :
    ((Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
        (Measure.dirac (1 : ℝ)).toSignedMeasure).toJordanDecomposition =
      { posPart := Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)
        negPart := Measure.dirac (1 : ℝ)
        mutuallySingular := mutuallySingular_dirac_half_three_half_one } := by
  refine SignedMeasure.toJordanDecomposition_eq ?_
  ext s hs; simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs]

private lemma isCoupling_witness_left :
    TauCeti.IsCoupling
      (Measure.dirac ((0 : ℝ), (1 / 2 : ℝ)) + Measure.dirac ((1 : ℝ), (3 / 2 : ℝ)))
      ((Measure.dirac (0 : ℝ)).toSignedMeasure.toJordanDecomposition.posPart +
        ((Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
          (Measure.dirac (1 : ℝ)).toSignedMeasure).toJordanDecomposition.negPart)
      (((Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
          (Measure.dirac (1 : ℝ)).toSignedMeasure).toJordanDecomposition.posPart +
        (Measure.dirac (0 : ℝ)).toSignedMeasure.toJordanDecomposition.negPart) := by
  rw [toJordanDecomposition_toSignedMeasure_posPart, toJordanDecomposition_toSignedMeasure_negPart,
    signed_witness_rho_jordan, add_zero]
  exact (TauCeti.isCoupling_dirac_dirac (0 : ℝ) (1 / 2 : ℝ)).add
    (TauCeti.isCoupling_dirac_dirac (1 : ℝ) (3 / 2 : ℝ))

private lemma isCoupling_witness_right :
    TauCeti.IsCoupling
      (Measure.dirac ((1 / 2 : ℝ), (1 : ℝ)) + Measure.dirac ((3 / 2 : ℝ), (2 : ℝ)))
      (((Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
          (Measure.dirac (1 : ℝ)).toSignedMeasure).toJordanDecomposition.posPart +
        (Measure.dirac (2 : ℝ)).toSignedMeasure.toJordanDecomposition.negPart)
      ((Measure.dirac (2 : ℝ)).toSignedMeasure.toJordanDecomposition.posPart +
        ((Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
          (Measure.dirac (1 : ℝ)).toSignedMeasure).toJordanDecomposition.negPart) := by
  rw [toJordanDecomposition_toSignedMeasure_posPart, toJordanDecomposition_toSignedMeasure_negPart,
    signed_witness_rho_jordan, add_zero, add_comm (Measure.dirac (2 : ℝ))]
  exact (TauCeti.isCoupling_dirac_dirac (1 / 2 : ℝ) (1 : ℝ)).add
    (TauCeti.isCoupling_dirac_dirac (3 / 2 : ℝ) (2 : ℝ))

/-- **Positive witness on `ℝ` (`ℝ≥0∞`)**: exact $W_1^\pm$ triangle equality for point masses at
`0`, `1`, `2`. -/
theorem signedWassersteinEDist_one_dirac_zero_one_two :
    signedWassersteinEDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
        (Measure.dirac (2 : ℝ)).toSignedMeasure = 2 ∧
      signedWassersteinEDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
          (Measure.dirac (1 : ℝ)).toSignedMeasure = 1 ∧
      signedWassersteinEDist 1 (Measure.dirac (1 : ℝ)).toSignedMeasure
          (Measure.dirac (2 : ℝ)).toSignedMeasure = 1 ∧
      signedWassersteinEDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
          (Measure.dirac (2 : ℝ)).toSignedMeasure =
        signedWassersteinEDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
            (Measure.dirac (1 : ℝ)).toSignedMeasure +
          signedWassersteinEDist 1 (Measure.dirac (1 : ℝ)).toSignedMeasure
            (Measure.dirac (2 : ℝ)).toSignedMeasure := by
  have hval (a b : ℝ) : signedWassersteinEDist 1 (Measure.dirac a).toSignedMeasure
      (Measure.dirac b).toSignedMeasure = ENNReal.ofReal |a - b| := by
    rw [signedWassersteinEDist_of_toSignedMeasure, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero,
      edist_dist, Real.dist_eq]
  have h02 : signedWassersteinEDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
      (Measure.dirac (2 : ℝ)).toSignedMeasure = 2 := by rw [hval]; norm_num
  have h01 : signedWassersteinEDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
      (Measure.dirac (1 : ℝ)).toSignedMeasure = 1 := by rw [hval]; norm_num
  have h12 : signedWassersteinEDist 1 (Measure.dirac (1 : ℝ)).toSignedMeasure
      (Measure.dirac (2 : ℝ)).toSignedMeasure = 1 := by rw [hval]; norm_num
  refine ⟨h02, h01, h12, ?_⟩
  rw [h02, h01, h12]; norm_num

/-- **Positive witness on `ℝ` (`ℝ`)**: exact $W_1^\pm$ triangle equality for point masses at `0`,
`1`, `2`. -/
theorem signedWassersteinDist_one_dirac_zero_one_two :
    signedWassersteinDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
        (Measure.dirac (2 : ℝ)).toSignedMeasure = 2 ∧
      signedWassersteinDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
          (Measure.dirac (1 : ℝ)).toSignedMeasure = 1 ∧
      signedWassersteinDist 1 (Measure.dirac (1 : ℝ)).toSignedMeasure
          (Measure.dirac (2 : ℝ)).toSignedMeasure = 1 ∧
      signedWassersteinDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
          (Measure.dirac (2 : ℝ)).toSignedMeasure =
        signedWassersteinDist 1 (Measure.dirac (0 : ℝ)).toSignedMeasure
            (Measure.dirac (1 : ℝ)).toSignedMeasure +
          signedWassersteinDist 1 (Measure.dirac (1 : ℝ)).toSignedMeasure
            (Measure.dirac (2 : ℝ)).toSignedMeasure := by
  rcases signedWassersteinEDist_one_dirac_zero_one_two with ⟨h02, h01, h12, _⟩
  simp only [signedWassersteinDist_def, h02, h01, h12, ENNReal.toReal_ofNat]; norm_num

/-- **Positive signed witness on `ℝ`**: at `p = 1`, `W_1^±` satisfies the triangle equality even
when the intermediate measure `ρ = δ_{1/2} + δ_{3/2} - δ_1` has a nontrivial negative part. -/
theorem signedWassersteinDist_one_signed_triangle_eq_witness :
    let μ : SignedMeasure ℝ := (Measure.dirac (0 : ℝ)).toSignedMeasure
    let ρ : SignedMeasure ℝ :=
      (Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
        (Measure.dirac (1 : ℝ)).toSignedMeasure
    let ν : SignedMeasure ℝ := (Measure.dirac (2 : ℝ)).toSignedMeasure
    signedWassersteinDist 1 μ ρ = 1 ∧ signedWassersteinDist 1 ρ ν = 1 ∧
      signedWassersteinDist 1 μ ν = 2 ∧
      signedWassersteinDist 1 μ ρ + signedWassersteinDist 1 ρ ν =
        signedWassersteinDist 1 μ ν := by
  intro μ ρ ν
  have hge_id (a b c d : ℝ) : ENNReal.ofReal ((a + b) - (c + d)) ≤
      TauCeti.wassersteinEDist 1 (Measure.dirac a + Measure.dirac b)
        (Measure.dirac c + Measure.dirac d) := by
    have hdual := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := Measure.dirac a + Measure.dirac b) (ν := Measure.dirac c + Measure.dirac d)
      (f := id) LipschitzWith.id
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
    rwa [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, integral_dirac, integral_dirac] at hdual
  have hμρ_le : signedWassersteinEDist 1 μ ρ ≤ 1 := by
    rw [signedWassersteinEDist_def]
    refine (TauCeti.wassersteinEDist_le isCoupling_witness_left 1).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
      lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [eNorm_eq_self, edist_dist, Real.dist_eq]
    rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num, show |(1 : ℝ) - 3 / 2| = 1 / 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hμρ_ge : (1 : ℝ≥0∞) ≤ signedWassersteinEDist 1 μ ρ := by
    rw [signedWassersteinEDist_comm measurable_edist, signedWassersteinEDist_def,
      toJordanDecomposition_toSignedMeasure_posPart, toJordanDecomposition_toSignedMeasure_negPart,
      signed_witness_rho_jordan, add_zero]
    exact (le_of_eq (by norm_num)).trans (hge_id (1 / 2) (3 / 2) 0 1)
  have hρν_le : signedWassersteinEDist 1 ρ ν ≤ 1 := by
    rw [signedWassersteinEDist_def]
    refine (TauCeti.wassersteinEDist_le isCoupling_witness_right 1).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
      lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [eNorm_eq_self, edist_dist, Real.dist_eq]
    rw [show |(1 / 2 : ℝ) - 1| = 1 / 2 by norm_num, show |(3 / 2 : ℝ) - 2| = 1 / 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hρν_ge : (1 : ℝ≥0∞) ≤ signedWassersteinEDist 1 ρ ν := by
    rw [signedWassersteinEDist_comm measurable_edist, signedWassersteinEDist_def,
      toJordanDecomposition_toSignedMeasure_posPart, toJordanDecomposition_toSignedMeasure_negPart,
      signed_witness_rho_jordan, add_zero]
    exact (le_of_eq (by norm_num)).trans (hge_id 2 1 (1 / 2) (3 / 2))
  have hμρ : signedWassersteinDist 1 μ ρ = 1 := by
    rw [signedWassersteinDist_def, le_antisymm hμρ_le hμρ_ge, ENNReal.toReal_one]
  have hρν : signedWassersteinDist 1 ρ ν = 1 := by
    rw [signedWassersteinDist_def, le_antisymm hρν_le hρν_ge, ENNReal.toReal_one]
  have hμν : signedWassersteinDist 1 μ ν = 2 := signedWassersteinDist_one_dirac_zero_one_two.1
  exact ⟨hμρ, hρν, hμν, by linarith⟩

/-- **Strict Mainini overlap-dropping gap witness on `ℝ`**: at `p = 2`,
`W_2(δ_0 + δ_1, δ_1 + δ_2) ≤ √2 < 2 = W_2((δ_0 + δ_1 - δ_1 - δ_2)_+, (δ_0 + δ_1 - δ_1 - δ_2)_-)`. -/
theorem exists_strict_wassersteinDist_two_lt_jordanDecomposition_sub :
    ∃ μ ν : FiniteMeasure ℝ, (μ : Measure ℝ) Set.univ = (ν : Measure ℝ) Set.univ ∧
      (TauCeti.wassersteinEDist 2 (μ : Measure ℝ) (ν : Measure ℝ)).toReal <
        (TauCeti.wassersteinEDist 2
          ((μ : Measure ℝ).toSignedMeasure -
            (ν : Measure ℝ).toSignedMeasure).toJordanDecomposition.posPart
          ((μ : Measure ℝ).toSignedMeasure -
            (ν : Measure ℝ).toSignedMeasure).toJordanDecomposition.negPart).toReal := by
  let μ₀ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
  let ν₀ : Measure ℝ := Measure.dirac (1 : ℝ) + Measure.dirac (2 : ℝ)
  let μ : FiniteMeasure ℝ := ⟨μ₀, by dsimp [μ₀]; infer_instance⟩
  let ν : FiniteMeasure ℝ := ⟨ν₀, by dsimp [ν₀]; infer_instance⟩
  refine ⟨μ, ν, by simp [μ, ν, μ₀, ν₀], ?_⟩
  let π : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (1 : ℝ)) + Measure.dirac ((1 : ℝ), (2 : ℝ))
  have hπ : TauCeti.IsCoupling π (μ : Measure ℝ) (ν : Measure ℝ) :=
    (TauCeti.isCoupling_dirac_dirac (0 : ℝ) (1 : ℝ)).add
      (TauCeti.isCoupling_dirac_dirac (1 : ℝ) (2 : ℝ))
  have hpow : TauCeti.wassersteinEDist 2 (μ : Measure ℝ) (ν : Measure ℝ) ^ (2 : ℝ) ≤ 2 := by
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top hπ
    rw [ENNReal.toReal_ofNat] at hle
    refine hle.trans_eq ?_
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [edist_dist, Real.dist_eq]; norm_num
  have hW_le : TauCeti.wassersteinEDist 2 (μ : Measure ℝ) (ν : Measure ℝ) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
    refine (ENNReal.rpow_le_rpow_iff (by positivity : (0 : ℝ) < 2)).1 ?_
    refine hpow.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg 2) (by norm_num),
      Real.rpow_two, Real.sq_sqrt (by norm_num), ENNReal.ofReal_ofNat]
  have hW_real : (TauCeti.wassersteinEDist 2 (μ : Measure ℝ) (ν : Measure ℝ)).toReal ≤
      Real.sqrt 2 := by
    simpa [ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_le
  have hms : Measure.dirac (0 : ℝ) ⟂ₘ Measure.dirac (2 : ℝ) := by
    refine ⟨{(2 : ℝ)}, measurableSet_singleton (2 : ℝ), ?_, ?_⟩
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
      norm_num
    · simp
  have hj : ((μ : Measure ℝ).toSignedMeasure -
      (ν : Measure ℝ).toSignedMeasure).toJordanDecomposition =
      { posPart := Measure.dirac (0 : ℝ)
        negPart := Measure.dirac (2 : ℝ)
        mutuallySingular := hms } := by
    refine SignedMeasure.toJordanDecomposition_eq ?_
    ext s hs
    simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hs]
    change μ₀.real s - ν₀.real s = (Measure.dirac (0 : ℝ)).real s - (Measure.dirac (2 : ℝ)).real s
    dsimp only [μ₀, ν₀]
    rw [measureReal_add_apply, measureReal_add_apply]; ring
  have hdrop : (TauCeti.wassersteinEDist 2
      ((μ : Measure ℝ).toSignedMeasure -
        (ν : Measure ℝ).toSignedMeasure).toJordanDecomposition.posPart
      ((μ : Measure ℝ).toSignedMeasure -
        (ν : Measure ℝ).toSignedMeasure).toJordanDecomposition.negPart).toReal = 2 := by
    rw [hj, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq]; norm_num
  have hsqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- **Negative witness on `ℝ`**: for every real `p > 1`, the equal-mass signed measures
`μ = δ_0`, `ρ = δ_{1/2} + δ_{3/2} - δ_1`, and `ν = δ_2` violate the triangle inequality for
`signedWassersteinDist (ENNReal.ofReal p)`. -/
theorem not_triangle_signedWassersteinDist_witness {p : ℝ} (hp : 1 < p) :
    let μ : SignedMeasure ℝ := (Measure.dirac (0 : ℝ)).toSignedMeasure
    let ρ : SignedMeasure ℝ :=
      (Measure.dirac (1 / 2 : ℝ) + Measure.dirac (3 / 2 : ℝ)).toSignedMeasure -
        (Measure.dirac (1 : ℝ)).toSignedMeasure
    let ν : SignedMeasure ℝ := (Measure.dirac (2 : ℝ)).toSignedMeasure
    μ Set.univ = 1 ∧ ρ Set.univ = 1 ∧ ν Set.univ = 1 ∧
      signedWassersteinDist (ENNReal.ofReal p) μ ρ +
          signedWassersteinDist (ENNReal.ofReal p) ρ ν <
        signedWassersteinDist (ENNReal.ofReal p) μ ν := by
  intro μ ρ ν
  have hp0_real : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0_real).ne'
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0_real.le
  have hμu : μ Set.univ = 1 := by simp [μ]
  have hρu : ρ Set.univ = 1 := by
    simp only [ρ, _root_.sub_apply, Measure.toSignedMeasure_add, _root_.add_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def,
      measure_univ, ENNReal.toReal_one]
    norm_num
  have hνu : ν Set.univ = 1 := by simp [ν]
  have hμν : signedWassersteinDist (ENNReal.ofReal p) μ ν = 2 := by
    rw [signedWassersteinDist_of_toSignedMeasure,
      TauCeti.wassersteinEDist_dirac_dirac hq0, edist_dist, Real.dist_eq]; norm_num
  have hbound_val : ((2 : ℝ) * (1 / 2 : ℝ) ^ p) ^ (1 / p) = (2 : ℝ) ^ (1 / p) / 2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp0_real.ne', Real.rpow_one]; ring
  have hμρ_pow : signedWassersteinEDist (ENNReal.ofReal p) μ ρ ^ p ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ p) := by
    rw [signedWassersteinEDist_def]
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hq0
      ENNReal.ofReal_ne_top isCoupling_witness_left
    rw [hq_toReal] at hle
    refine hle.trans_eq ?_
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [edist_dist, Real.dist_eq]
    rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num, show |(1 : ℝ) - 3 / 2| = 1 / 2 by norm_num,
      ← two_mul, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0_real.le, ENNReal.ofReal_ofNat]
  have hρν_pow : signedWassersteinEDist (ENNReal.ofReal p) ρ ν ^ p ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ p) := by
    rw [signedWassersteinEDist_def]
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hq0
      ENNReal.ofReal_ne_top isCoupling_witness_right
    rw [hq_toReal] at hle
    refine hle.trans_eq ?_
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [edist_dist, Real.dist_eq]
    rw [show |(1 / 2 : ℝ) - 1| = 1 / 2 by norm_num, show |(3 / 2 : ℝ) - 2| = 1 / 2 by norm_num,
      ← two_mul, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0_real.le, ENNReal.ofReal_ofNat]
  have hto_real_le (a : ℝ≥0∞) (ha : a ^ p ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ p)) :
      a.toReal ≤ (2 : ℝ) ^ (1 / p) / 2 := by
    have ha_ed : a ≤ ENNReal.ofReal ((2 * (1 / 2 : ℝ) ^ p) ^ (1 / p)) := by
      have h := ENNReal.rpow_le_rpow ha (by positivity : (0 : ℝ) ≤ 1 / p)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0_real.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha_ed
    rwa [ENNReal.toReal_ofReal (by positivity), hbound_val] at hreal
  have hμρ_le := hto_real_le _ hμρ_pow
  have hρν_le := hto_real_le _ hρν_pow
  have h2pow : (2 : ℝ) ^ (1 / p) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      ((div_lt_one hp0_real).2 hp)
  refine ⟨hμu, hρu, hνu, ?_⟩
  rw [hμν, signedWassersteinDist_def, signedWassersteinDist_def]
  linarith

/-- For every real `p > 1`, `signedWassersteinDist (ENNReal.ofReal p)` fails the triangle
inequality on equal-mass signed measures on `ℝ`. -/
theorem exists_not_triangle_signedWassersteinDist {p : ℝ} (hp : 1 < p) :
    ∃ μ ρ ν : SignedMeasure ℝ,
      μ Set.univ = 1 ∧ ρ Set.univ = 1 ∧ ν Set.univ = 1 ∧
        signedWassersteinDist (ENNReal.ofReal p) μ ρ +
            signedWassersteinDist (ENNReal.ofReal p) ρ ν <
          signedWassersteinDist (ENNReal.ofReal p) μ ν :=
  ⟨_, _, _, not_triangle_signedWassersteinDist_witness hp⟩

end Witnesses

end MeasureTheory
