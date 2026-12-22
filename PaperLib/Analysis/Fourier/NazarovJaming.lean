module

public import PaperLib.Analysis.Fourier.Uncertainty.Support
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Topology.EMetricSpace.Diam
import PaperLib.Analysis.Fourier.NazarovJaming.MeanWidth

/-!
# Nazarov–Jaming Quantitative Uncertainty Principle in Higher Dimensions

This module defines the extended-real spherical mean width `MeasureTheory.setMeanWidth` of a
subset `S : Set E` in a finite-dimensional real inner product space `E`, proves the quantitative
Nazarov–Jaming uncertainty principle on `L²(E; ℂ)` (`MeasureTheory.nazarov_jaming_uncertainty`)
unconditionally under standard Lean axioms via `PaperLib.Analysis.Fourier.NazarovJaming.MeanWidth`,
deduces the quantitative support-uniqueness corollary
`MeasureTheory.nazarov_jaming_support_uniqueness`, and also proves three direct theorems under
standard Lean axioms: the Matolcsi–Szűcs small-product `L²` support-uniqueness base case
`MeasureTheory.matolcsi_szucs_support_uniqueness`, the zero-measure base case
`MeasureTheory.nazarov_jaming_uncertainty_of_measure_zero`, and the hypothesis-sharpness
counterexample `MeasureTheory.exists_nonzero_Lp_violating_nazarov_jaming_without_finite_measure`
showing that finite Lebesgue measure cannot be dropped.

## Main declarations

* `MeasureTheory.setMeanWidth`, `MeasureTheory.setMeanWidth_def`,
  `MeasureTheory.setMeanWidth_empty`, `MeasureTheory.setMeanWidth_singleton`,
  `MeasureTheory.setMeanWidth_mono`: extended-real spherical mean width of `S : Set E`
  integrated against `TauCeti.Probability.uniformSphereMeasure E`.
* `MeasureTheory.nazarov_jaming_uncertainty`: Nazarov–Jaming quantitative uncertainty principle
  (Nazarov 1993; Jaming 2007), proved unconditionally under standard Lean axioms.
* `MeasureTheory.nazarov_jaming_support_uniqueness`: support-uniqueness corollary for
  finite-measure sets.
* `MeasureTheory.matolcsi_szucs_support_uniqueness`: unconditional `L²` support-uniqueness base
  case under standard Lean axioms when `volume A * volume B < 1`.
* `MeasureTheory.nazarov_jaming_uncertainty_of_measure_zero`: unconditional base case under
  standard Lean axioms when `volume A = 0`.
* `MeasureTheory.exists_nonzero_Lp_violating_nazarov_jaming_without_finite_measure`: unconditional
  sharpness counterexample under standard Lean axioms showing that both support uniqueness and any
  linear complement-energy bound fail when `volume A ≠ ⊤` and `volume B ≠ ⊤` are omitted.

## References

* K. Mahesh Krishna, *Functional Ghobber-Jaming Uncertainty Principle*, arXiv:2306.01014 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

section MeanWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The extended-real spherical mean width of a subset `S : Set E`:
`w(S) = ∫⁻ u : sphere (0 : E) 1, Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S) ∂σ`,
where `σ = TauCeti.Probability.uniformSphereMeasure E`. -/
def setMeanWidth (S : Set E) : ℝ≥0∞ :=
  ∫⁻ u : sphere (0 : E) 1, Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S)
    ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional unfolding of `MeasureTheory.setMeanWidth`. -/
lemma setMeanWidth_def (S : Set E) :
    setMeanWidth S =
      ∫⁻ u : sphere (0 : E) 1, Metric.ediam ((fun x : E ↦ ⟪u.val, x⟫_ℝ) '' S)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [setMeanWidth]

/-- The spherical mean width of the empty set is `0`. -/
@[simp]
lemma setMeanWidth_empty : setMeanWidth (∅ : Set E) = 0 := by
  simp [setMeanWidth_def]

/-- The spherical mean width of a singleton set is `0`. -/
@[simp]
lemma setMeanWidth_singleton (x : E) : setMeanWidth ({x} : Set E) = 0 := by
  simp [setMeanWidth_def]

/-- Monotonicity of `MeasureTheory.setMeanWidth` under set inclusion. -/
lemma setMeanWidth_mono {S T : Set E} (hST : S ⊆ T) :
    setMeanWidth S ≤ setMeanWidth T := by
  rw [setMeanWidth_def, setMeanWidth_def]
  exact lintegral_mono fun u ↦ Metric.ediam_mono (Set.image_mono hST)

end MeanWidth

section NazarovJamingPillar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma norm_sq_eq_integral_norm_sq (f : Lp (α := E) ℂ 2 volume) :
    ‖f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

/-- **Nazarov–Jaming Quantitative Uncertainty Principle** (Nazarov 1993, *Algebra i Analiz* 5(4),
3–66; Jaming 2007, *J. Approx. Theory* 149(1), 30–41): on any nontrivial finite-dimensional real
inner product space `E` of dimension `d = Module.finrank ℝ E`, there exists a universal constant
`C ≥ 1` (depending only on `d`) such that for any measurable subsets `A, B : Set E` of finite
Lebesgue measure and every `f : Lp (α := E) ℂ 2 volume`,
`∫ x : E, ‖f x‖ ^ 2 ≤ C * exp (C * min (m(A) * m(B)) (m(A)^(1/d) * w(B)) (m(B)^(1/d) * w(A))) *`
`(∫ x in Aᶜ, ‖f x‖ ^ 2 + ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2)`. -/
theorem nazarov_jaming_uncertainty [Nontrivial E] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {A B : Set E}, MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ → volume B ≠ ⊤ →
        ∀ f : Lp (α := E) ℂ 2 volume,
          ∫ x : E, ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (min (volume A * volume B)
                (min (volume A ^ (1 / (Module.finrank ℝ E : ℝ)) * setMeanWidth B)
                  (volume B ^ (1 / (Module.finrank ℝ E : ℝ)) * setMeanWidth A))).toReal) *
              ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2) := by
  simpa only [setMeanWidth_def] using PaperLib.nazarov_jaming_uncertainty_proof (E := E)

/-- **Nazarov–Jaming support-uniqueness corollary**: if `A, B : Set E` are measurable subsets of
finite Lebesgue measure on a nontrivial finite-dimensional real inner product space `E` and
`f : Lp (α := E) ℂ 2 volume` vanishes almost everywhere outside `A` while its Fourier transform
vanishes almost everywhere outside `B`, then `f = 0`. -/
theorem nazarov_jaming_support_uniqueness [Nontrivial E] {A B : Set E}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤) (hB_fin : volume B ≠ ⊤)
    {f : Lp (α := E) ℂ 2 volume}
    (hA : ∀ᵐ x ∂volume, x ∉ A → f x = 0)
    (hB : ∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ f) ξ = 0) :
    f = 0 := by
  obtain ⟨C, _, hbound⟩ := nazarov_jaming_uncertainty (E := E)
  have hintA : ∫ x in Aᶜ, ‖f x‖ ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hA] with x hx hxAc
    simp [hx hxAc]
  have hintB : ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hB] with ξ hξ hξBc
    rw [hξ hξBc]
    simp
  have hineq := hbound hA_meas hB_meas hA_fin hB_fin f
  rw [hintA, hintB, add_zero, mul_zero, ← norm_sq_eq_integral_norm_sq f] at hineq
  exact norm_le_zero_iff.mp (le_of_eq (sq_eq_zero_iff.mp (le_antisymm hineq (sq_nonneg ‖f‖))))

end NazarovJamingPillar

section BaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional small-measure base case (Matolcsi–Szűcs)**: under standard Lean axioms, if
`A, B : Set E` are measurable subsets with `volume A ≠ ⊤` and `volume A * volume B < 1`, and
`f : Lp (α := E) ℂ 2 volume` vanishes almost everywhere outside `A` while `𝓕 f` vanishes almost
everywhere outside `B`, then `f = 0`. -/
theorem matolcsi_szucs_support_uniqueness {A B : Set E}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_fin : volume A ≠ ⊤) (hAB : volume A * volume B < 1)
    {f : Lp (α := E) ℂ 2 volume}
    (hA : ∀ᵐ x ∂volume, x ∉ A → f x = 0)
    (hB : ∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ f) ξ = 0) :
    f = 0 := by
  have hf₂ : MemLp (f : E → ℂ) 2 volume := Lp.memLp f
  have hf₁ : Integrable (f : E → ℂ) volume := by
    have h1 : eLpNorm (f : E → ℂ) 1 volume ≤
        volume A ^ (1 / (2 : ℝ)) * eLpNorm (f : E → ℂ) 2 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf₂.aestronglyMeasurable]
      have hsupp : ∫⁻ x, ‖f x‖ₑ = ∫⁻ x, A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x * ‖f x‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hA] with x hx
        by_cases hxA : x ∈ A
        · simp [hxA]
        · simp [hxA, hx hxA]
      rw [hsupp]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (f := A.indicator fun _ : E ↦ (1 : ℝ≥0∞)) (g := fun x : E ↦ ‖f x‖ₑ)
        ((measurable_const : Measurable fun _ : E ↦ (1 : ℝ≥0∞)).indicator hA_meas).aemeasurable
        hf₂.aestronglyMeasurable.eNorm
      refine hcs.trans ?_
      gcongr
      · have hind : (fun x : E ↦ A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x ^ (2 : ℝ)) =
            A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) := by
          ext x; by_cases hxA : x ∈ A <;> simp [hxA]
        rw [hind, lintegral_indicator hA_meas, setLIntegral_const, one_mul]
      · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hf₂.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    refine ⟨hf₂.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm hf₂.aestronglyMeasurable]
    exact lt_of_le_of_lt h1
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_fin)
        hf₂.eLpNorm_lt_top)
  have htoLp_eq : hf₂.toLp (f : E → ℂ) = f := Lp.toLp_coeFn f hf₂
  have hF_ae : (⇑(Lp.fourierTransformₗᵢ E ℂ f) : E → ℂ) =ᵐ[volume] 𝓕 (f : E → ℂ) := by
    have h0 := MeasureTheory.Integrable.coeFn_fourier_toLp hf₁ hf₂
    rwa [htoLp_eq] at h0
  have hB' : ∀ᵐ ξ ∂volume, ξ ∉ B → 𝓕 (f : E → ℂ) ξ = 0 := by
    filter_upwards [hB, hF_ae] with ξ hξ hFeq hξB
    exact (hFeq.symm).trans (hξ hξB)
  by_contra hf_ne
  have hf_pos : 0 < eLpNorm (f : E → ℂ) 2 volume := by
    have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    rw [Lp.norm_def, ENNReal.toReal_pos_iff] at hnorm_pos
    exact hnorm_pos.1
  have h1 := one_le_measure_mul_measure_of_ae_support_fourier hA_meas hB_meas hf₁ hf₂ hf_pos hA hB'
  exact not_lt_of_ge h1 hAB

/-- **Unconditional zero-measure base case**: under standard Lean axioms, when `volume A = 0`,
the Nazarov–Jaming inequality holds with constant `C = 1` for every `B : Set E` and
`f : Lp (α := E) ℂ 2 volume`. -/
theorem nazarov_jaming_uncertainty_of_measure_zero {A : Set E} (hA0 : volume A = 0)
    (B : Set E) (f : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, ‖f x‖ ^ 2 ≤
      1 * Real.exp (1 *
        (min (volume A * volume B)
          (min (volume A ^ (1 / (Module.finrank ℝ E : ℝ)) * setMeanWidth B)
            (volume B ^ (1 / (Module.finrank ℝ E : ℝ)) * setMeanWidth A))).toReal) *
        ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
          ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2) := by
  have hrest : volume.restrict Aᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hA0))
  have hint_eq : ∫ x in Aᶜ, ‖f x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    rw [hrest]
  have hexp_ge : 1 ≤ Real.exp (1 *
      (min (volume A * volume B)
        (min (volume A ^ (1 / (Module.finrank ℝ E : ℝ)) * setMeanWidth B)
          (volume B ^ (1 / (Module.finrank ℝ E : ℝ)) * setMeanWidth A))).toReal) :=
    Real.one_le_exp (mul_nonneg zero_le_one ENNReal.toReal_nonneg)
  have hB_nn : 0 ≤ ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2 :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hA_nn : 0 ≤ ∫ x : E, ‖f x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hint_eq, one_mul]
  calc
    ∫ x : E, ‖f x‖ ^ 2
      = 1 * ∫ x : E, ‖f x‖ ^ 2 := (one_mul _).symm
    _ ≤ Real.exp _ * ∫ x : E, ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hexp_ge hA_nn
    _ ≤ Real.exp _ * ((∫ x : E, ‖f x‖ ^ 2) +
          ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) (Real.exp_pos _).le

/-- **Hypothesis-sharpness counterexample (necessity of finite Lebesgue measure)**: on any
finite-dimensional real inner product space `E`, omitting `volume A ≠ ⊤` and `volume B ≠ ⊤`
allows measurable sets `A = B = Set.univ` and a nonzero `f : Lp (α := E) ℂ 2 volume` vanishing
outside `A` with Fourier transform vanishing outside `B` for which every linear complement-energy
bound `∫ ‖f‖ ^ 2 ≤ K * (∫_{Aᶜ} ‖f‖ ^ 2 + ∫_{Bᶜ} ‖𝓕 f‖ ^ 2)` fails. -/
theorem exists_nonzero_Lp_violating_nazarov_jaming_without_finite_measure :
    ∃ (A B : Set E) (f : Lp (α := E) ℂ 2 volume),
      MeasurableSet A ∧ MeasurableSet B ∧
      (∀ᵐ x ∂volume, x ∉ A → f x = 0) ∧
      (∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ f) ξ = 0) ∧
      f ≠ 0 ∧
      ∀ K : ℝ,
        ¬ (∫ x : E, ‖f x‖ ^ 2 ≤
            K * ((∫ x in Aᶜ, ‖f x‖ ^ 2) +
              ∫ ξ in Bᶜ, ‖(Lp.fourierTransformₗᵢ E ℂ f) ξ‖ ^ 2)) := by
  let s : Set E := Metric.ball (0 : E) 1
  have hs_meas : MeasurableSet s := measurableSet_ball
  have hs_lt_top : volume s < ⊤ := measure_ball_lt_top
  have hs_pos : 0 < volume s := Metric.measure_ball_pos volume (0 : E) zero_lt_one
  let f : Lp (α := E) ℂ 2 volume := indicatorConstLp 2 hs_meas hs_lt_top.ne (1 : ℂ)
  have hf_norm_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    have htoReal_pos : 0 < (volume s).toReal :=
      ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
    simp only [norm_one, ENNReal.toReal_ofNat, one_mul]
    exact Real.rpow_pos_of_pos htoReal_pos _
  have hf_ne : f ≠ 0 := norm_pos_iff.mp hf_norm_pos
  refine ⟨Set.univ, Set.univ, f, MeasurableSet.univ, MeasurableSet.univ,
    Filter.Eventually.of_forall fun _ hx ↦ (hx (Set.mem_univ _)).elim,
    Filter.Eventually.of_forall fun _ hξ ↦ (hξ (Set.mem_univ _)).elim,
    hf_ne, fun K hle ↦ ?_⟩
  rw [Set.compl_univ, setIntegral_empty, setIntegral_empty, add_zero, mul_zero,
    ← norm_sq_eq_integral_norm_sq f] at hle
  exact not_lt_of_ge hle (sq_pos_of_pos hf_norm_pos)

end BaseCases

end MeasureTheory
