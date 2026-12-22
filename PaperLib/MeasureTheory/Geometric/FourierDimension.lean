module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.Support

/-!
# Fourier Dimension of Subsets of the Real Line

This module defines the Fourier transform `MeasureTheory.realMeasureFourier` of a Borel measure on
`ℝ` and the Fourier dimension `MeasureTheory.fourierDim E` of an arbitrary set `E : Set ℝ`:
$$
  \dim_{\mathbb{F}}(E) = \sup \bigl\{ \beta \in [0, 1] :
    \exists \mu \in \mathcal{P}(\mathbb{R}),\; C > 0,\;
    \mathrm{supp}(\mu) \subseteq E,\;
    \forall \xi \in \mathbb{R},\;
    |\widehat{\mu}(\xi)| \le C (1 + |\xi|)^{-\beta / 2} \bigr\}.
$$

## Main declarations

* `MeasureTheory.realMeasureFourier`: Fourier transform `ξ ↦ ∫ x, exp (-2 * π * x * ξ * I) ∂μ` of a
  Borel measure on `ℝ`, together with `realMeasureFourier_eq_charFun`, `norm_realMeasureFourier_le`,
  `norm_realMeasureFourier_le_one`, `realMeasureFourier_map_affine`,
  `realMeasureFourier_withDensity`, and `continuous_realMeasureFourier`.
* `MeasureTheory.fourierDim`: Fourier dimension of `E : Set ℝ`, with `fourierDim_nonneg`,
  `fourierDim_le_one`, `fourierDim_empty`, `fourierDim_mono`, `le_fourierDim_of_decay`,
  `fourierDim_image_affine`, `fourierDim_singleton`, and `fourierDim_unitInterval`.
* `MeasureTheory.ennreal_ofReal_fourierDim_le_dimH`: the comparison inequality
  `ENNReal.ofReal (fourierDim E) ≤ dimH E` via Gaussian heat-kernel Fourier inversion and Riesz
  `s`-energy bounds.

## References

* Angel D. Cruz, *Fourier Dimension and Translation Invariant Linear Equations*,
  arXiv:2411.06302 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology FourierTransform

namespace MeasureTheory

/-! ### 1. Fourier transform of finite Borel measures on `ℝ` -/

/-- Fourier transform of a Borel measure `μ` on `ℝ` under the harmonic-analysis normalization
`ξ ↦ ∫ x, exp (-2 * π * x * ξ * I) ∂μ`. -/
noncomputable def realMeasureFourier (μ : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x, Complex.exp (-((2 * π * x * ξ : ℝ) : ℂ) * Complex.I) ∂μ

lemma realMeasureFourier_def (μ : Measure ℝ) (ξ : ℝ) :
    realMeasureFourier μ ξ = ∫ x, Complex.exp (-((2 * π * x * ξ : ℝ) : ℂ) * Complex.I) ∂μ := rfl

@[simp, grind =]
lemma realMeasureFourier_eq_charFun (μ : Measure ℝ) (ξ : ℝ) :
    realMeasureFourier μ ξ = charFun μ (-2 * π * ξ) := by
  simp only [realMeasureFourier_def, charFun_apply_real]
  congr 1 with x
  congr 1
  push_cast
  ring

lemma realMeasureFourier_zero (μ : Measure ℝ) : realMeasureFourier μ 0 = μ.real Set.univ := by
  simp [realMeasureFourier_eq_charFun, charFun_zero]

lemma realMeasureFourier_neg (μ : Measure ℝ) (ξ : ℝ) :
    realMeasureFourier μ (-ξ) = starRingEnd ℂ (realMeasureFourier μ ξ) := by
  rw [realMeasureFourier_eq_charFun, realMeasureFourier_eq_charFun,
    show -2 * π * -ξ = -(-2 * π * ξ) by ring, charFun_neg]

lemma norm_realMeasureFourier_le (μ : Measure ℝ) (ξ : ℝ) :
    ‖realMeasureFourier μ ξ‖ ≤ μ.real Set.univ := by
  rw [realMeasureFourier_eq_charFun]
  exact norm_charFun_le _

lemma norm_realMeasureFourier_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    ‖realMeasureFourier μ ξ‖ ≤ 1 := by
  rw [realMeasureFourier_eq_charFun]
  exact norm_charFun_le_one _

@[fun_prop]
lemma continuous_realMeasureFourier (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (realMeasureFourier μ) := by
  have heq : realMeasureFourier μ = fun ξ ↦ charFun μ (-2 * π * ξ) :=
    funext (realMeasureFourier_eq_charFun μ)
  rw [heq]
  exact (continuous_charFun (μ := μ)).comp (continuous_const.mul continuous_id)

lemma realMeasureFourier_map_affine (μ : Measure ℝ) (a b ξ : ℝ) :
    realMeasureFourier (μ.map fun x ↦ a * x + b) ξ =
      Complex.exp (-((2 * π * b * ξ : ℝ) : ℂ) * Complex.I) * realMeasureFourier μ (a * ξ) := by
  rw [realMeasureFourier_def, realMeasureFourier_def]
  have hae : AEMeasurable (fun x : ℝ ↦ a * x + b) μ := (by fun_prop : Continuous _).aemeasurable
  have hint : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (-((2 * π * y * ξ : ℝ) : ℂ) * Complex.I))
      (μ.map fun x ↦ a * x + b) := (by fun_prop : Continuous _).aestronglyMeasurable
  rw [integral_map hae hint, ← integral_const_mul]
  congr 1 with x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma realMeasureFourier_withDensity {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (ξ : ℝ) :
    realMeasureFourier (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ξ =
      𝓕 (fun x ↦ (g x : ℂ)) ξ := by
  rw [realMeasureFourier_def, Real.fourier_real_eq_integral_exp_smul]
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with x
  rw [ENNReal.toReal_ofReal (hg_nn x), Complex.real_smul, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-! ### 2. Fourier dimension and basic properties -/

/-- The Fourier dimension of a subset `E : Set ℝ`. -/
noncomputable def fourierDim (E : Set ℝ) : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ E ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}

lemma fourierDim_def (E : Set ℝ) :
    fourierDim E = sSup {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
      (μ : Measure ℝ).support ⊆ E ∧
      ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)} := rfl

lemma fourierDim_nonneg (E : Set ℝ) : 0 ≤ fourierDim E := by
  rw [fourierDim]
  set S := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ E ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
  by_cases hne : S.Nonempty
  · obtain ⟨β, hβ⟩ := hne
    exact hβ.1.trans (le_csSup ⟨1, fun _ hx ↦ hx.2.1⟩ hβ)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma fourierDim_le_one (E : Set ℝ) : fourierDim E ≤ 1 := by
  rw [fourierDim]
  set S := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ E ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ hx ↦ hx.2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

@[simp]
lemma fourierDim_empty : fourierDim (∅ : Set ℝ) = 0 := by
  have h : {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
      (μ : Measure ℝ).support ⊆ (∅ : Set ℝ) ∧
      ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)} = ∅ := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ _ μ _ _ hsupp _
    have hcomp : ((μ : Measure ℝ).support)ᶜ = Set.univ := by
      rw [Set.subset_empty_iff.mp hsupp, Set.compl_empty]
    have h0 : (μ : Measure ℝ) Set.univ = 0 := by
      rw [← hcomp]
      exact Measure.measure_compl_support (μ := (μ : Measure ℝ))
    have h1 : (μ : Measure ℝ) Set.univ = 1 := measure_univ
    exact one_ne_zero (h1.symm.trans h0)
  rw [fourierDim, h, Real.sSup_empty]

lemma fourierDim_mono {E F : Set ℝ} (hEF : E ⊆ F) : fourierDim E ≤ fourierDim F := by
  rw [fourierDim, fourierDim]
  set S := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ E ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun β hβ ↦
      le_csSup ⟨1, fun _ hx ↦ hx.2.1⟩
        ⟨hβ.1, hβ.2.1, let ⟨μ, C, hC, hsupp, hdec⟩ := hβ.2.2; ⟨μ, C, hC, hsupp.trans hEF, hdec⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact fourierDim_nonneg F

lemma le_fourierDim_of_decay {E : Set ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {μ : ProbabilityMeasure ℝ} (hsupp : (μ : Measure ℝ).support ⊆ E) {C : ℝ} (hC : 0 < C)
    (hdec : ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)) :
    β ≤ fourierDim E :=
  le_csSup ⟨1, fun _ hx ↦ hx.2.1⟩ ⟨hβ0, hβ1, μ, C, hC, hsupp, hdec⟩

/-- Nondegenerate affine homeomorphism `x ↦ a * x + b` on `ℝ`. -/
private noncomputable def affineHomeomorph {a : ℝ} (ha : a ≠ 0) (b : ℝ) : ℝ ≃ₜ ℝ where
  toFun := fun x ↦ a * x + b
  invFun := fun y ↦ (y - b) / a
  left_inv := fun x ↦ by field_simp; ring
  right_inv := fun y ↦ by field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma fourierDim_image_affine_le {E : Set ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    fourierDim E ≤ fourierDim ((fun x ↦ a * x + b) '' E) := by
  set S := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ E ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun β hβ ↦ ?_
    obtain ⟨hβ0, hβ1, μ, C, hC, hsupp, hdec⟩ := hβ
    let e := affineHomeomorph ha b
    let ν : ProbabilityMeasure ℝ := μ.map (fun x : ℝ ↦ a * x + b)
    have hν_supp : (ν : Measure ℝ).support ⊆ (fun x ↦ a * x + b) '' E := by
      rw [ProbabilityMeasure.toMeasure_map]
      change (Measure.map e (μ : Measure ℝ)).support ⊆ e '' E
      rw [Measure.support_map_homeomorph (μ : Measure ℝ) e]
      exact Set.image_mono hsupp
    let K : ℝ := C * (max 1 |a|⁻¹) ^ (β / 2)
    have hK_pos : 0 < K := by positivity
    refine le_fourierDim_of_decay hβ0 hβ1 hν_supp hK_pos fun ξ ↦ ?_
    rw [ProbabilityMeasure.toMeasure_map, realMeasureFourier_map_affine, norm_mul]
    have hphase : ‖Complex.exp (-((2 * π * b * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show -((2 * π * b * ξ : ℝ) : ℂ) * Complex.I = (-(2 * π * b * ξ) : ℝ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, one_mul]
    refine (hdec (a * ξ)).trans ?_
    have h1a : 1 + |ξ| ≤ max 1 |a|⁻¹ * (1 + |a * ξ|) := by
      have ha_pos : 0 < |a| := abs_pos.mpr ha
      have h1 : 1 ≤ max 1 |a|⁻¹ := le_max_left _ _
      have h2 : |ξ| ≤ max 1 |a|⁻¹ * |a * ξ| := by
        rw [abs_mul, ← mul_assoc]
        calc |ξ| = |a|⁻¹ * |a| * |ξ| := by rw [inv_mul_cancel₀ ha_pos.ne', one_mul]
          _ ≤ max 1 |a|⁻¹ * |a| * |ξ| := by gcongr; exact le_max_right _ _
      calc 1 + |ξ| ≤ max 1 |a|⁻¹ + max 1 |a|⁻¹ * |a * ξ| := add_le_add h1 h2
        _ = max 1 |a|⁻¹ * (1 + |a * ξ|) := by ring
    have hrpow : (1 + |a * ξ|) ^ (-β / 2) ≤ (max 1 |a|⁻¹) ^ (β / 2) * (1 + |ξ|) ^ (-β / 2) := by
      have h1_pos : 0 < 1 + |ξ| := by positivity
      have h1a_pos : 0 < 1 + |a * ξ| := by positivity
      have hm_pos : 0 < max 1 |a|⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hpow_le : (1 + |ξ|) ^ (β / 2) ≤ (max 1 |a|⁻¹) ^ (β / 2) * (1 + |a * ξ|) ^ (β / 2) := by
        rw [← Real.mul_rpow hm_pos.le h1a_pos.le]
        exact Real.rpow_le_rpow h1_pos.le h1a (by positivity)
      rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg h1a_pos.le,
        Real.rpow_neg h1_pos.le, inv_le_iff_one_le_mul₀ (by positivity)]
      calc 1 = (1 + |ξ|) ^ (β / 2) * ((1 + |ξ|) ^ (β / 2))⁻¹ :=
            (mul_inv_cancel₀ (Real.rpow_pos_of_pos h1_pos _).ne').symm
        _ ≤ ((max 1 |a|⁻¹) ^ (β / 2) * (1 + |a * ξ|) ^ (β / 2)) * ((1 + |ξ|) ^ (β / 2))⁻¹ := by
            gcongr
        _ = (max 1 |a|⁻¹) ^ (β / 2) * ((1 + |ξ|) ^ (β / 2))⁻¹ * (1 + |a * ξ|) ^ (β / 2) := by
            ring
    calc C * (1 + |a * ξ|) ^ (-β / 2)
        ≤ C * ((max 1 |a|⁻¹) ^ (β / 2) * (1 + |ξ|) ^ (-β / 2)) := by gcongr
      _ = K * (1 + |ξ|) ^ (-β / 2) := by ring
  · have hempty : {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
        (μ : Measure ℝ).support ⊆ E ∧
        ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [fourierDim, hempty, Real.sSup_empty]
    exact fourierDim_nonneg _

theorem fourierDim_image_affine (E : Set ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    fourierDim ((fun x ↦ a * x + b) '' E) = fourierDim E := by
  refine le_antisymm ?_ (fourierDim_image_affine_le ha b)
  have hinv : E = (fun y ↦ a⁻¹ * y + (-b / a)) '' ((fun x ↦ a * x + b) '' E) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · intro hx
      refine ⟨a * x + b, ⟨x, hx, rfl⟩, ?_⟩
      field_simp; ring
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      convert hx' using 1
      field_simp; ring
  calc fourierDim ((fun x ↦ a * x + b) '' E)
      ≤ fourierDim ((fun y ↦ a⁻¹ * y + (-b / a)) '' ((fun x ↦ a * x + b) '' E)) :=
        fourierDim_image_affine_le (inv_ne_zero ha) _
    _ = fourierDim E := by rw [← hinv]

theorem fourierDim_singleton (x : ℝ) : fourierDim ({x} : Set ℝ) = 0 := by
  refine le_antisymm ?_ (fourierDim_nonneg _)
  rw [fourierDim]
  set S := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ ({x} : Set ℝ) ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun β hβ ↦ ?_
    obtain ⟨_, _, μ, C, _, hsupp, hdec⟩ := hβ
    by_contra! hβ_pos
    have hcompl : ({x} : Set ℝ)ᶜ ⊆ (μ : Measure ℝ).supportᶜ := Set.compl_subset_compl.mpr hsupp
    have hμ_compl : (μ : Measure ℝ) ({x} : Set ℝ)ᶜ = 0 :=
      measure_mono_null hcompl (Measure.measure_compl_support (μ := (μ : Measure ℝ)))
    have hμ_eq : (μ : Measure ℝ) = Measure.dirac x := by
      refine Measure.ext fun s hs ↦ ?_
      by_cases hx : x ∈ s
      · have hsub : ({x} : Set ℝ)ᶜ ⊇ sᶜ :=
          Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)
        have hs0 : (μ : Measure ℝ) sᶜ = 0 := measure_mono_null hsub hμ_compl
        have h1 : (μ : Measure ℝ) s = 1 := by
          have := measure_add_measure_compl (μ := (μ : Measure ℝ)) hs
          rw [hs0, add_zero, measure_univ] at this
          exact this
        rw [h1, Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
      · have hsub : s ⊆ ({x} : Set ℝ)ᶜ := Set.subset_compl_singleton_iff.mpr hx
        rw [measure_mono_null hsub hμ_compl, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
    have hnorm1 : ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ = 1 := fun ξ ↦ by
      rw [realMeasureFourier_def, hμ_eq, integral_dirac]
      have : -((2 * π * x * ξ : ℝ) : ℂ) * Complex.I = (-(2 * π * x * ξ) : ℝ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    have htend : Tendsto (fun ξ : ℝ ↦ C * (1 + |ξ|) ^ (-β / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun ξ : ℝ ↦ 1 + |ξ|) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
          ⟨|B|, fun ξ hξ ↦ by linarith [le_abs_self ξ, le_abs_self B]⟩
      have hpow : Tendsto (fun ξ : ℝ ↦ (1 + |ξ|) ^ (-(β / 2))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < β / 2)).comp hlin
      simpa [neg_div] using hpow.const_mul C
    obtain ⟨ξ, hξ⟩ := (htend.eventually (gt_mem_nhds one_half_pos)).exists
    have := (hnorm1 ξ).symm.trans_le (hdec ξ)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem fourierDim_unitInterval : fourierDim (Set.Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm (fourierDim_le_one _) ?_
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨by simp [ν]⟩
  let μ : ProbabilityMeasure ℝ := ⟨ν, hν_prob⟩
  have hsupp : (μ : Measure ℝ).support ⊆ Set.Icc (0 : ℝ) 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc (ae_restrict_mem measurableSet_Icc)
  refine le_fourierDim_of_decay zero_le_one le_rfl hsupp (C := 2) (by norm_num) fun ξ ↦ ?_
  have h1 : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ 1 := norm_realMeasureFourier_le_one _ ξ
  have hdec : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ 2 * (1 + |ξ|) ^ (-(1 : ℝ) / 2) := by
    by_cases hξ : |ξ| ≤ 1
    · have hle : (1 : ℝ) ≤ 2 * (1 + |ξ|) ^ (-(1 : ℝ) / 2) := by
        have h1ξ : (1 + |ξ|) ^ (-(1 : ℝ) / 2) ≥ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg zero_le_two]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        have h2 : (2 : ℝ) ^ (2 : ℝ)⁻¹ ≤ 2 := by
          rw [← one_div]
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow zero_le_two (by norm_num) (by norm_num)
            _ = 2 := by norm_num
        have hsq : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≥ 1 / 2 := by
          rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg zero_le_two]
          exact (one_div (2 : ℝ)).symm ▸ inv_anti₀ (by positivity) h2
        linarith
      exact h1.trans hle
    · push Not at hξ
      have hξ_ne : ξ ≠ 0 := fun h ↦ by simp [h] at hξ; norm_num at hξ
      have hc_ne : -((2 * π * ξ : ℝ) : ℂ) * Complex.I ≠ 0 := by
        simp [hξ_ne, Real.pi_ne_zero, Complex.I_ne_zero]
      have hint : realMeasureFourier (μ : Measure ℝ) ξ =
          (Complex.exp (-((2 * π * ξ : ℝ) : ℂ) * Complex.I) - 1) /
            (-((2 * π * ξ : ℝ) : ℂ) * Complex.I) := by
        rw [realMeasureFourier_def]
        change ∫ x in Set.Icc (0 : ℝ) 1,
            Complex.exp (-((2 * π * x * ξ : ℝ) : ℂ) * Complex.I) = _
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]
        have heq : (fun x : ℝ ↦ Complex.exp (-((2 * π * x * ξ : ℝ) : ℂ) * Complex.I)) =
            fun x : ℝ ↦ Complex.exp ((-((2 * π * ξ : ℝ) : ℂ) * Complex.I) * x) := by
          ext x; congr 1; push_cast; ring
        rw [heq, integral_exp_mul_complex hc_ne, Complex.ofReal_one, Complex.ofReal_zero,
          mul_one, mul_zero, Complex.exp_zero]
      have hbound : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ 1 / (π * |ξ|) := by
        rw [hint, norm_div]
        have hnum : ‖Complex.exp (-((2 * π * ξ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          have hn : ‖Complex.exp (-((2 * π * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
            rw [show -((2 * π * ξ : ℝ) : ℂ) * Complex.I = (-(2 * π * ξ) : ℝ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hn, norm_one]; norm_num
        have hden : ‖-((2 * π * ξ : ℝ) : ℂ) * Complex.I‖ = 2 * π * |ξ| := by
          rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos (by positivity)]
        rw [hden]
        calc ‖Complex.exp (-((2 * π * ξ : ℝ) : ℂ) * Complex.I) - 1‖ / (2 * π * |ξ|)
            ≤ 2 / (2 * π * |ξ|) := by gcongr
          _ = 1 / (π * |ξ|) := by ring
      have hle2 : 1 / (π * |ξ|) ≤ 2 * (1 + |ξ|) ^ (-(1 : ℝ) / 2) := by
        have h1ξ_pos : 0 < 1 + |ξ| := by positivity
        have hsqrt : (1 + |ξ|) ^ (1 / 2 : ℝ) ≤ 2 * |ξ| := by
          have h12 : 1 + |ξ| ≤ 2 * |ξ| := by linarith
          have h22 : 2 * |ξ| ≤ (2 * |ξ|) ^ 2 := by nlinarith
          calc (1 + |ξ|) ^ (1 / 2 : ℝ) ≤ ((2 * |ξ|) ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (h12.trans h22) (by norm_num)
            _ = 2 * |ξ| := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
        rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg h1ξ_pos.le,
          ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 1 * (1 + |ξ|) ^ (1 / 2 : ℝ) = (1 + |ξ|) ^ (1 / 2 : ℝ) := one_mul _
          _ ≤ 2 * |ξ| := hsqrt
          _ ≤ 2 * (π * |ξ|) := by nlinarith [Real.two_le_pi]
      exact hbound.trans hle2
  exact hdec

/-! ### 3. Comparison with Hausdorff dimension via Gaussian Riesz energy -/

section DimHBound

/-- Gaussian heat-kernel expectation identity: for `t > 0`,
`∫ x, ∫ y, exp (-π * t * (x - y) ^ 2) ∂μ ∂μ =`
`t ^ (-1 / 2) * ∫ ξ, exp (-π * ξ ^ 2 / t) * ‖μ̂(ξ)‖ ^ 2`. -/
private lemma gaussian_energy_fourier_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ∫ x, ∫ y, Real.exp (-π * t * (x - y) ^ 2) ∂μ ∂μ =
      t ^ (-(1 / 2 : ℝ)) * ∫ ξ, Real.exp (-π * ξ ^ 2 / t) * ‖realMeasureFourier μ ξ‖ ^ 2 := by
  let b : ℝ := t⁻¹
  have hb : 0 < b := inv_pos.mpr ht
  have hgauss : ∀ z : ℝ,
      ((Real.exp (-π * t * z ^ 2) : ℝ) : ℂ) =
        ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ∫ ξ : ℝ, Complex.exp (-((π * b * ξ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-((2 * π * z * ξ : ℝ) : ℂ) * Complex.I) := fun z ↦ by
    have hfg := congrFun (fourier_gaussian_pi (b := (b : ℂ)) (by simpa using hb)) z
    rw [Real.fourier_real_eq_integral_exp_smul] at hfg
    have h1 : (b : ℂ) ^ (1 / 2 : ℂ) = ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hb.le]
    have h2 : Complex.exp (-↑π / (b : ℂ) * (z : ℂ) ^ 2) =
        ((Real.exp (-π * t * z ^ 2) : ℝ) : ℂ) := by
      rw [show (-↑π / (b : ℂ) * (z : ℂ) ^ 2) = ((-π * t * z ^ 2 : ℝ) : ℂ) by
        simp [b, div_inv_eq_mul], Complex.ofReal_exp]
    have hmul : ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (1 / (b : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-↑π / (b : ℂ) * (z : ℂ) ^ 2)) =
        ((Real.exp (-π * t * z ^ 2) : ℝ) : ℂ) := by
      rw [← h1, ← h2]
      have hne : (b : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [h1]
        exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hb _).ne'
      field_simp
    rw [← hmul, ← hfg]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hker_int : Integrable (fun ξ : ℝ ↦ Real.exp (-π * b * ξ ^ 2)) volume := by
    have h0 := integrable_cexp_quadratic (b := (π * b : ℂ))
      (by simpa using mul_pos Real.pi_pos hb) 0 0
    have heq : (fun ξ : ℝ ↦ ‖Complex.exp (-(↑π * ↑b) * (ξ : ℂ) ^ 2 + 0 * ξ + 0)‖) =
        fun ξ : ℝ ↦ Real.exp (-π * b * ξ ^ 2) := by
      ext ξ
      rw [add_zero, zero_mul, add_zero, show -(↑π * (b : ℂ)) * (ξ : ℂ) ^ 2 =
        ((-π * b * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    rw [← heq]
    exact h0.norm
  let F : ℝ × ℝ → ℝ → ℂ := fun p ξ ↦
    Complex.exp (-((π * b * ξ ^ 2 : ℝ) : ℂ)) *
      Complex.exp (-((2 * π * (p.1 - p.2) * ξ : ℝ) : ℂ) * Complex.I)
  have hF_int : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F) ((μ.prod μ).prod volume) :=
      (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
    have hbound : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ Real.exp (-π * b * q.2 ^ 2))
        ((μ.prod μ).prod volume) :=
      (integrable_const (1 : ℝ) (μ := μ.prod μ)).mul_prod hker_int |>.congr
        (ae_of_all _ fun _ ↦ by simp)
    refine hbound.mono' hmeas (ae_of_all _ fun ⟨⟨x, y⟩, ξ⟩ ↦ ?_)
    simp only [Function.uncurry, F, norm_mul]
    have hn1 : ‖Complex.exp (-((π * b * ξ ^ 2 : ℝ) : ℂ))‖ = Real.exp (-π * b * ξ ^ 2) := by
      rw [show -((π * b * ξ ^ 2 : ℝ) : ℂ) = ((-π * b * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    have hn2 : ‖Complex.exp (-((2 * π * (x - y) * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show -((2 * π * (x - y) * ξ : ℝ) : ℂ) * Complex.I =
        (-(2 * π * (x - y) * ξ) : ℝ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hn1, hn2, mul_one]
  have hint_xy : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-π * t * (p.1 - p.2) ^ 2)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun ⟨x, y⟩ ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
          show -π * t * (x - y) ^ 2 = -(π * t * (x - y) ^ 2) by ring]
        exact neg_nonpos.mpr (by positivity))
  have hLHS : ((∫ x, ∫ y, Real.exp (-π * t * (x - y) ^ 2) ∂μ ∂μ : ℝ) : ℂ) =
      ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∫ p : ℝ × ℝ, ∫ ξ : ℝ, F p ξ ∂volume ∂(μ.prod μ) := by
    rw [← integral_prod (fun p : ℝ × ℝ ↦ Real.exp (-π * t * (p.1 - p.2) ^ 2)) hint_xy]
    change ((∫ p : ℝ × ℝ, Real.exp (-π * t * (p.1 - p.2) ^ 2) ∂(μ.prod μ) : ℝ) : ℂ) = _
    rw [← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ hgauss (x - y))
  have hswap := integral_integral_swap hF_int
  have hRHS : ∫ ξ : ℝ, ∫ p : ℝ × ℝ, F p ξ ∂(μ.prod μ) ∂volume =
      ((∫ ξ : ℝ, Real.exp (-π * ξ ^ 2 / t) * ‖realMeasureFourier μ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have hinner : ∫ p : ℝ × ℝ, F p ξ ∂(μ.prod μ) =
        Complex.exp (-((π * b * ξ ^ 2 : ℝ) : ℂ)) *
          ((realMeasureFourier μ ξ) * starRingEnd ℂ (realMeasureFourier μ ξ)) := by
      have hint_p : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (-((2 * π * p.1 * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * π * p.2 * ξ : ℝ) : ℂ) * Complex.I)) (μ.prod μ) :=
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (ae_of_all _ fun ⟨x, y⟩ ↦ by
            rw [norm_mul, show -((2 * π * x * ξ : ℝ) : ℂ) * Complex.I =
              (-(2 * π * x * ξ) : ℝ) * Complex.I by push_cast; ring,
              show ((2 * π * y * ξ : ℝ) : ℂ) * Complex.I = (2 * π * y * ξ : ℝ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one])
      have hsplit : (fun p : ℝ × ℝ ↦ F p ξ) = fun p : ℝ × ℝ ↦
          Complex.exp (-((π * b * ξ ^ 2 : ℝ) : ℂ)) *
            (Complex.exp (-((2 * π * p.1 * ξ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * π * p.2 * ξ : ℝ) : ℂ) * Complex.I)) := by
        ext ⟨x, y⟩; dsimp only [F]; congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit, integral_const_mul, integral_prod _ hint_p]
      congr 1
      have hy : ∀ x : ℝ, ∫ y : ℝ, Complex.exp (-((2 * π * x * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * π * y * ξ : ℝ) : ℂ) * Complex.I) ∂μ =
          Complex.exp (-((2 * π * x * ξ : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (realMeasureFourier μ ξ) := fun x ↦ by
        rw [integral_const_mul, ← realMeasureFourier_neg, realMeasureFourier_def]
        congr 2; ext y; congr 1; push_cast; ring
      simp_rw [hy, integral_mul_const, realMeasureFourier_def]
    rw [hinner, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show Complex.exp (-((π * b * ξ ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-π * ξ ^ 2 / t) : ℝ) : ℂ) by
      rw [show -((π * b * ξ ^ 2 : ℝ) : ℂ) = ((-π * ξ ^ 2 / t : ℝ) : ℂ) by
        simp [b]; ring, Complex.ofReal_exp]]
    rw [← Complex.ofReal_mul]
  have hcomp := hLHS.trans (congrArg _ hswap) |>.trans (congrArg _ hRHS)
  rw [← Complex.ofReal_mul] at hcomp
  have hr := Complex.ofReal_injective hcomp
  simpa [b, Real.inv_rpow ht.le, Real.rpow_neg ht.le] using hr

/-- Elementary `lintegral` lower bound for the Gaussian heat-kernel integral over `t > 0`. -/
private lemma edist_rpow_le_lintegral_gaussian {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x y : ℝ) :
    ENNReal.ofReal (Real.exp (-2 * π) * (2 : ℝ) ^ (s / 2 - 1)) * edist x y ^ (-s) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2)) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0)]
    have hc_pos : 0 < ENNReal.ofReal (Real.exp (-2 * π) * (2 : ℝ) ^ (s / 2 - 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    rw [ENNReal.mul_top hc_pos.ne']
    have htop : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) = ⊤ := by
      by_contra hlt
      have hcon : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) =
          ∫⁻ t in Set.Ioi (1 : ℝ), ‖t ^ (s / 2 - 1)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one ht).le _)]
      have hint : IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1)) (Set.Ioi 1) := by
        refine ⟨ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi, ?_⟩
        · exact continuousOn_of_forall_continuousAt fun t ht ↦
            continuousAt_id.rpow_const (Or.inl (lt_trans zero_lt_one ht).ne')
        · rw [HasFiniteIntegral, ← hcon]
          exact lt_top_iff_ne_top.mpr hlt
      exact (not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith)) hint
    rw [top_le_iff]
    refine top_unique (htop.symm.trans_le ?_)
    refine lintegral_mono_set (Set.Ioi_subset_Ioi zero_le_one) |>.trans' ?_
    refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
    simp only [sub_self, sq, mul_zero, Real.exp_zero, mul_one, le_refl]
  · have hd_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    let a : ℝ := |x - y| ^ (-2 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hd_pos _
    have hsub : Set.Icc a (2 * a) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    have hconst : ∀ t ∈ Set.Icc a (2 * a),
        ENNReal.ofReal (Real.exp (-2 * π) * (2 * a) ^ (s / 2 - 1)) ≤
          ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hrpow_le : (2 * a) ^ (s / 2 - 1) ≤ t ^ (s / 2 - 1) := by
        have hexp : 0 ≤ 1 - s / 2 := by linarith
        rw [show s / 2 - 1 = -(1 - s / 2) by ring, Real.rpow_neg ht_pos.le,
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow ht_pos.le ht.2 hexp)
      have hexp_le : Real.exp (-2 * π) ≤ Real.exp (-π * t * (x - y) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : t * (x - y) ^ 2 ≤ 2 := by
          have hinv : a * (x - y) ^ 2 = 1 := by
            simp only [a, Real.rpow_neg hd_pos.le]
            rw [← sq_abs (x - y), ← Real.rpow_natCast]
            simp only [Nat.cast_ofNat]
            have hne : (|x - y| ^ (2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
            rw [inv_mul_cancel₀ hne]
          have hpos2 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
          calc t * (x - y) ^ 2 ≤ (2 * a) * (x - y) ^ 2 := mul_le_mul_of_nonneg_right ht.2 hpos2
            _ = 2 * (a * (x - y) ^ 2) := by ring
            _ = 2 := by rw [hinv, mul_one]
        nlinarith [Real.pi_pos]
      exact (mul_le_mul hexp_le hrpow_le (by positivity) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc hconst)
    rw [setLIntegral_const, Real.volume_Icc, show 2 * a - a = a by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    have hed : edist x y ^ (-s) = ENNReal.ofReal (|x - y| ^ (-s)) := by
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_rpow_of_pos hd_pos]
    rw [hed, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h2a : (2 * a) ^ (s / 2 - 1) * a = (2 : ℝ) ^ (s / 2 - 1) * |x - y| ^ (-s) := by
      rw [Real.mul_rpow zero_le_two ha_pos.le, mul_assoc, ← Real.rpow_add_one ha_pos.ne']
      congr 1
      simp only [a, ← Real.rpow_mul hd_pos.le]
      congr 1
      ring
    calc Real.exp (-2 * π) * (2 : ℝ) ^ (s / 2 - 1) * |x - y| ^ (-s)
        = Real.exp (-2 * π) * ((2 : ℝ) ^ (s / 2 - 1) * |x - y| ^ (-s)) := by ring
      _ = Real.exp (-2 * π) * ((2 * a) ^ (s / 2 - 1) * a) := by rw [h2a]
      _ = Real.exp (-2 * π) * (2 * a) ^ (s / 2 - 1) * a := by ring

/-- Finite `lintegral` bound for the scaled frequency integral
`∫⁻ u > 0, u^(s/2 - 3/2) exp (-π / u)`. -/
private lemma lintegral_u_kernel_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (s / 2 - 3 / 2) * Real.exp (-π / u)) < ⊤ := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; rcases le_or_gt u 1 with h1 | h1 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr h1]
    · rintro (⟨h0, _⟩ | h1) <;> linarith
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (u ^ (s / 2 - 3 / 2) * Real.exp (-π / u)) ≤
          ENNReal.ofReal ((2 / π ^ 2) * u ^ (s / 2 + 1 / 2)) := fun u hu ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hu_pos : 0 < u := hu.1
      have hexp : Real.exp (-π / u) ≤ 2 * (u / π) ^ 2 := by
        have hpos : 0 ≤ π / u := by positivity
        have hquad : (π / u) ^ 2 / 2 ≤ Real.exp (π / u) := by
          have := Real.sum_le_exp_of_nonneg hpos 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
            Nat.factorial_two, Nat.cast_ofNat] at this
          linarith
        have hexp_inv : Real.exp (-π / u) = (Real.exp (π / u))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp_inv]
        refine (inv_anti₀ (by positivity) hquad).trans_eq ?_
        field_simp
      calc u ^ (s / 2 - 3 / 2) * Real.exp (-π / u)
          ≤ u ^ (s / 2 - 3 / 2) * (2 * (u / π) ^ 2) := by gcongr
        _ = (2 / π ^ 2) * (u ^ (s / 2 - 3 / 2) * u ^ (2 : ℝ)) := by
            rw [Real.rpow_ofNat]; ring
        _ = (2 / π ^ 2) * u ^ (s / 2 + 1 / 2) := by
            rw [← Real.rpow_add hu_pos]; congr 2; ring
    refine (setLIntegral_mono' measurableSet_Ioc hbound).trans_lt ?_
    have hconst : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((2 / π ^ 2) * u ^ (s / 2 + 1 / 2)) ≤ ENNReal.ofReal (2 / π ^ 2) :=
      fun u hu ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have : u ^ (s / 2 + 1 / 2) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by linarith)
      exact mul_le_of_le_one_right (by positivity) this
    refine (setLIntegral_mono' measurableSet_Ioc hconst).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_lt_top
  · have hbound : ∀ u ∈ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (u ^ (s / 2 - 3 / 2) * Real.exp (-π / u)) ≤
          ENNReal.ofReal (u ^ (s / 2 - 3 / 2)) := fun u hu ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hu_pos : 0 < u := lt_trans zero_lt_one hu
      have hexp1 : Real.exp (-π / u) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hu_pos.le)
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu_pos.le _) hexp1
    refine (setLIntegral_mono' measurableSet_Ioi hbound).trans_lt ?_
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (s / 2 - 3 / 2)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
    have hcon : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (s / 2 - 3 / 2)) =
        ∫⁻ u in Set.Ioi (1 : ℝ), ‖u ^ (s / 2 - 3 / 2)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hu).le _)]
    rw [hcon]
    exact hint.2

/-- Scaling identity on `Ioi (0 : ℝ)` for `lintegral`: for `c > 0`,
`∫⁻ t in Set.Ioi 0, f (c * t) = ENNReal.ofReal c⁻¹ * ∫⁻ u in Set.Ioi 0, f u`. -/
private lemma setLIntegral_Ioi_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ t in Set.Ioi (0 : ℝ), f (c * t) =
      ENNReal.ofReal c⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ), f u := by
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext t; simp [mul_pos_iff_of_pos_left hc]
  have hmap : Measure.map (fun t : ℝ ↦ c * t) (volume.restrict (Set.Ioi 0)) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Set.Ioi 0) := by
    have h1 := Real.map_volume_mul_left hc.ne'
    have h2 : Measure.map (fun t : ℝ ↦ c * t) (volume.restrict (Set.Ioi 0)) =
        (Measure.map (fun t : ℝ ↦ c * t) volume).restrict (Set.Ioi 0) := by
      conv_lhs => rw [← hpre]
      exact (Measure.restrict_map (measurable_const_mul c) measurableSet_Ioi).symm
    rw [h2, h1, Measure.restrict_smul, abs_of_pos (inv_pos.mpr hc)]
  rw [← lintegral_map hf (measurable_const_mul c), hmap, lintegral_smul_measure]
  rfl

/-- Integrability of `|ξ| ^ (s - 1) * ‖μ̂(ξ)‖ ^ 2` when `0 < s < β` and
`‖μ̂(ξ)‖ ≤ C (1 + |ξ|)^(-β/2)`. -/
private lemma lintegral_fourier_riesz_lt_top (μ : ProbabilityMeasure ℝ) {C β s : ℝ}
    (hC : 0 < C) (hs0 : 0 < s) (hsβ : s < β)
    (hdec : ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) < ⊤ := by
  let S₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc
  have huniv :
      ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) =
      (∫⁻ ξ in S₁, ENNReal.ofReal (|ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2)) +
      (∫⁻ ξ in S₁ᶜ, ENNReal.ofReal (|ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2)) :=
    (lintegral_add_compl _ hS₁).symm
  rw [huniv]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hbd :
        ∫⁻ ξ in S₁, ENNReal.ofReal (|ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) ≤
        ∫⁻ ξ in S₁, ENNReal.ofReal (|ξ| ^ (s - 1)) := by
      refine setLIntegral_mono' hS₁ fun ξ _ ↦ ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2 ≤ 1 := by
        have := norm_realMeasureFourier_le_one (μ : Measure ℝ) ξ
        nlinarith [norm_nonneg (realMeasureFourier (μ : Measure ℝ) ξ)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) h1
    refine hbd.trans_lt ?_
    have hint01 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (s - 1)) (Set.Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    have h01 : ∫⁻ ξ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ξ ^ (s - 1)) < ⊤ := by
      have hcon : ∫⁻ ξ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ξ ^ (s - 1)) =
          ∫⁻ ξ in Set.Ioo (0 : ℝ) 1, ‖ξ ^ (s - 1)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hξ.1.le _)]
      rw [hcon]
      exact hint01.2
    have hneg01 : ∫⁻ ξ in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal ((-ξ) ^ (s - 1)) < ⊤ := by
      have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
      have hmap : Measure.map Neg.neg (volume.restrict (Set.Ioo (-1 : ℝ) 0)) =
          volume.restrict (Set.Ioo 0 1) := by
        rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioo,
          Measure.map_neg_eq_self]
      rw [← hmap, lintegral_map (by fun_prop : Measurable _).ennreal_ofReal measurable_neg] at h01
      exact h01
    have hS1_eq : (∫⁻ ξ in S₁, ENNReal.ofReal (|ξ| ^ (s - 1))) ≤
        (∫⁻ ξ in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal ((-ξ) ^ (s - 1))) +
          (∫⁻ ξ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (ξ ^ (s - 1))) := by
      have hcov : S₁ ⊆ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 ∪ {(-1 : ℝ), 0, 1} := by
        intro x hx
        rcases eq_or_ne x (-1) with rfl | h1
        · exact Or.inr (by simp)
        rcases eq_or_ne x 0 with rfl | h0
        · exact Or.inr (by simp)
        rcases eq_or_ne x 1 with rfl | h2
        · exact Or.inr (by simp)
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · exact Or.inl (Or.inl ⟨lt_of_le_of_ne hx.1 h1.symm, hneg⟩)
        · exact Or.inl (Or.inr ⟨hpos, lt_of_le_of_ne hx.2 h2⟩)
      have hnull : volume ({(-1 : ℝ), 0, 1} : Set ℝ) = 0 := by
        simp [Set.Finite.measure_zero (Set.toFinite _)]
      have hfin : ∫⁻ ξ in ({(-1 : ℝ), 0, 1} : Set ℝ), ENNReal.ofReal (|ξ| ^ (s - 1)) = 0 := by
        rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
      refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
      rw [hfin, add_zero]
      refine (lintegral_union_le _ _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      · refine setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        rw [abs_of_neg hξ.2]
      · refine setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        rw [abs_of_pos hξ.1]
    exact hS1_eq.trans_lt (ENNReal.add_lt_top.mpr ⟨hneg01, h01⟩)
  · have hcompl : S₁ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
      ext x; simp only [S₁, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
    have hbd :
        ∫⁻ ξ in S₁ᶜ, ENNReal.ofReal (|ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) ≤
        ∫⁻ ξ in S₁ᶜ, ENNReal.ofReal (C ^ 2 * |ξ| ^ (s - β - 1)) := by
      refine setLIntegral_mono' hS₁.compl fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
      have hξ1 : 1 < |ξ| := by
        rw [hcompl] at hξ
        rcases hξ with h | h
        · have hm : ξ < -1 := Set.mem_Iio.mp h
          rw [abs_of_neg (by linarith)]; linarith
        · have hp : 1 < ξ := Set.mem_Ioi.mp h
          rw [abs_of_pos (by linarith)]; exact hp
      have hdec2 : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2 ≤ C ^ 2 * |ξ| ^ (-β) := by
        have hβ0 : 0 ≤ β := (hs0.trans hsβ).le
        have h1 : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * |ξ| ^ (-β / 2) := by
          refine (hdec ξ).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          rw [show (-β / 2 : ℝ) = -(β / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        calc ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2
            ≤ (C * |ξ| ^ (-β / 2)) ^ 2 := by gcongr
          _ = C ^ 2 * (|ξ| ^ (-β / 2)) ^ (2 : ℝ) := by rw [Real.rpow_ofNat]; ring
          _ = C ^ 2 * |ξ| ^ (-β) := by
              rw [← Real.rpow_mul (abs_nonneg _)]; congr 2; ring
      calc |ξ| ^ (s - 1) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2
          ≤ |ξ| ^ (s - 1) * (C ^ 2 * |ξ| ^ (-β)) := by gcongr
        _ = C ^ 2 * (|ξ| ^ (s - 1) * |ξ| ^ (-β)) := by ring
        _ = C ^ 2 * |ξ| ^ (s - β - 1) := by
            rw [← Real.rpow_add (by positivity)]; congr 2; ring
    refine hbd.trans_lt ?_
    rw [hcompl]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hint1 : IntegrableOn (fun ξ : ℝ ↦ C ^ 2 * ξ ^ (s - β - 1)) (Set.Ioi 1) :=
        ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
      have hpos : ∫⁻ ξ in Set.Ioi (1 : ℝ), ENNReal.ofReal (C ^ 2 * ξ ^ (s - β - 1)) < ⊤ := by
        have hcon : ∫⁻ ξ in Set.Ioi (1 : ℝ), ENNReal.ofReal (C ^ 2 * ξ ^ (s - β - 1)) =
            ∫⁻ ξ in Set.Ioi (1 : ℝ), ‖C ^ 2 * ξ ^ (s - β - 1)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (sq_nonneg C)
            (Real.rpow_nonneg (lt_trans zero_lt_one hξ).le _))]
        rw [hcon]
        exact hint1.2
      have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        constructor <;> intro h <;> linarith
      have hmap : Measure.map Neg.neg (volume.restrict (Set.Iio (-1 : ℝ))) =
          volume.restrict (Set.Ioi 1) := by
        rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioi,
          Measure.map_neg_eq_self]
      rw [← hmap,
        lintegral_map (by fun_prop : Measurable _).ennreal_ofReal measurable_neg] at hpos
      refine (setLIntegral_congr_fun measurableSet_Iio fun ξ hξ ↦ ?_).trans_lt hpos
      rw [abs_of_neg (by linarith [Set.mem_Iio.mp hξ])]
    · have hint1 : IntegrableOn (fun ξ : ℝ ↦ C ^ 2 * ξ ^ (s - β - 1)) (Set.Ioi 1) :=
        ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
      have hcon : ∫⁻ ξ in Set.Ioi (1 : ℝ), ENNReal.ofReal (C ^ 2 * |ξ| ^ (s - β - 1)) =
          ∫⁻ ξ in Set.Ioi (1 : ℝ), ‖C ^ 2 * ξ ^ (s - β - 1)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
        rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hξ]), ← ofReal_norm,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg C)
            (Real.rpow_nonneg (lt_trans zero_lt_one hξ).le _))]
      rw [hcon]
      exact hint1.2

/-- **Fourier dimension is bounded above by Hausdorff dimension** for every subset `E ⊆ ℝ`. -/
theorem ennreal_ofReal_fourierDim_le_dimH (E : Set ℝ) :
    ENNReal.ofReal (fourierDim E) ≤ dimH E := by
  by_cases h0 : fourierDim E ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr h0]; exact zero_le
  push Not at h0
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hle_eps : fourierDim E ≤ (ε : ℝ)
  · calc ENNReal.ofReal (fourierDim E)
        ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle_eps
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ dimH E + ε := le_add_self
  push Not at hle_eps
  let s : ℝ := fourierDim E - ε
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs_lt : s < fourierDim E := by
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    dsimp only [s]; linarith
  set S := {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
    (μ : Measure ℝ).support ⊆ E ∧
    ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)}
  have hne : S.Nonempty := by
    by_contra hempty
    have hempty' : {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ ∃ (μ : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
        (μ : Measure ℝ).support ⊆ E ∧
        ∀ ξ : ℝ, ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ≤ C * (1 + |ξ|) ^ (-β / 2)} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hempty
    rw [fourierDim, hempty', Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  obtain ⟨β, hβmem, hsβ⟩ := (lt_csSup_iff ⟨1, fun _ (hx : _ ∈ S) ↦ hx.2.1⟩ hne).mp hs_lt
  obtain ⟨_, hβ1, μ, C, hC, hsupp, hdec⟩ := hβmem
  have hs1 : s < 1 := lt_of_lt_of_le hsβ hβ1
  let K : Set ℝ := (μ : Measure ℝ).support
  have hK_meas : MeasurableSet K := Measure.isClosed_support.measurableSet
  have hμK_eq : (μ : Measure ℝ) K = 1 := by
    have hadd := measure_add_measure_compl (μ := (μ : Measure ℝ)) hK_meas
    rw [Measure.measure_compl_support, add_zero, measure_univ] at hadd
    exact hadd
  have hμ0 : (μ : Measure ℝ) K ≠ 0 := by rw [hμK_eq]; exact one_ne_zero
  have hμtop : (μ : Measure ℝ) K ≠ ⊤ := by rw [hμK_eq]; exact ENNReal.one_ne_top
  have hI : ∫⁻ x in K, ∫⁻ y in K, edist x y ^ (-s) ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) < ⊤ := by
    let c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * π) * (2 : ℝ) ^ (s / 2 - 1))
    have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (by positivity)
    let M : ℝ≥0∞ := ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2))
        ∂(μ : Measure ℝ) ∂(μ : Measure ℝ)
    have hM_ge : c₀ * ∫⁻ x in K, ∫⁻ y in K, edist x y ^ (-s)
        ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) ≤ M := by
      have hsub : ∫⁻ x in K, ∫⁻ y in K, edist x y ^ (-s) ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) ≤
          ∫⁻ x : ℝ, ∫⁻ y : ℝ, edist x y ^ (-s) ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) :=
        (setLIntegral_mono' hK_meas fun x _ ↦ setLIntegral_le_lintegral _ _).trans
          (setLIntegral_le_lintegral K _)
      refine (mul_le_mul_of_nonneg_left hsub (zero_le : 0 ≤ c₀)).trans ?_
      rw [← lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ ↦
        ∫⁻ y : ℝ, edist x y ^ (-s) ∂(μ : Measure ℝ))]
      have hswap1 :
          ∫⁻ x : ℝ, c₀ * ∫⁻ y : ℝ, edist x y ^ (-s) ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) ≤
          ∫⁻ x : ℝ, ∫⁻ y : ℝ, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2)))
            ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) := by
        refine lintegral_mono (μ := (μ : Measure ℝ))
          (f := fun x : ℝ ↦ c₀ * ∫⁻ y : ℝ, edist x y ^ (-s) ∂(μ : Measure ℝ))
          (g := fun x : ℝ ↦ ∫⁻ y : ℝ, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2)))
            ∂(μ : Measure ℝ))
          fun x ↦ ?_
        dsimp only
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono (μ := (μ : Measure ℝ))
          (f := fun y : ℝ ↦ c₀ * edist x y ^ (-s))
          (g := fun y : ℝ ↦ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2)))
          fun y ↦ edist_rpow_le_lintegral_gaussian hs0 hs1 x y
      refine hswap1.trans_eq ?_
      let G : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (q.1 - q.2) ^ 2))
      have hG0 :
          (∫⁻ x : ℝ, ∫⁻ y : ℝ, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2)))
            ∂(μ : Measure ℝ) ∂(μ : Measure ℝ)) =
          ∫⁻ q : ℝ × ℝ, G q ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) := by
        simpa only [G] using
          (lintegral_prod (μ := (μ : Measure ℝ)) (ν := (μ : Measure ℝ)) G (by fun_prop)).symm
      rw [hG0]
      have hG : (∫⁻ q : ℝ × ℝ, G q ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ q : ℝ × ℝ,
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (q.1 - q.2) ^ 2))
            ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) := by
        simpa only [G] using lintegral_lintegral_swap (μ := (μ : Measure ℝ).prod (μ : Measure ℝ))
          (ν := volume.restrict (Set.Ioi (0 : ℝ)))
          (f := fun q t ↦ ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (q.1 - q.2) ^ 2)))
          (by fun_prop)
      rw [hG]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      exact lintegral_prod (μ := (μ : Measure ℝ)) (ν := (μ : Measure ℝ)) (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (q.1 - q.2) ^ 2))) (by fun_prop)
    have hM_lt : M < ⊤ := by
      have hM_eq : M = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ξ : ℝ,
          ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t) *
            ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        have heq_t : ∫⁻ x : ℝ, ∫⁻ y : ℝ,
            ENNReal.ofReal (t ^ (s / 2 - 1) * Real.exp (-π * t * (x - y) ^ 2))
            ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) =
            ENNReal.ofReal (t ^ (s / 2 - 1)) * ENNReal.ofReal
              (∫ x : ℝ, ∫ y : ℝ, Real.exp (-π * t * (x - y) ^ 2) ∂(μ : Measure ℝ)
                ∂(μ : Measure ℝ)) := by
          have hint_xy : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-π * t * (p.1 - p.2) ^ 2))
              ((μ : Measure ℝ).prod (μ : Measure ℝ)) :=
            Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
              (ae_of_all _ fun ⟨x, y⟩ ↦ by
                dsimp only
                rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
                  show -π * t * (x - y) ^ 2 = -(π * t * (x - y) ^ 2) by ring]
                exact neg_nonpos.mpr (by positivity))
          rw [ofReal_integral_eq_lintegral_ofReal (hint_xy.integral_prod_left)
            (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ (Real.exp_pos _).le)]
          have hinner : ∀ x : ℝ, ENNReal.ofReal (∫ y : ℝ, Real.exp (-π * t * (x - y) ^ 2)
              ∂(μ : Measure ℝ)) =
              ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-π * t * (x - y) ^ 2)) ∂(μ : Measure ℝ) :=
            fun x ↦ ofReal_integral_eq_lintegral_ofReal
              (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
                (ae_of_all _ fun y ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
                    show -π * t * (x - y) ^ 2 = -(π * t * (x - y) ^ 2) by ring]
                  exact neg_nonpos.mpr (by positivity)))
              (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
          simp_rw [hinner]
          have hm_x : Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ,
              ENNReal.ofReal (Real.exp (-π * t * (x - y) ^ 2)) ∂(μ : Measure ℝ)) :=
            Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
              ENNReal.ofReal (Real.exp (-π * t * (p.1 - p.2) ^ 2))) (by fun_prop)
          rw [← lintegral_const_mul _ hm_x]
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)]
        rw [heq_t, gaussian_energy_fourier_eq (μ : Measure ℝ) ht_pos]
        have hfreq_int : Integrable (fun ξ : ℝ ↦
            Real.exp (-π * ξ ^ 2 / t) * ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) := by
          have hgauss : Integrable (fun ξ : ℝ ↦ Real.exp (-π * t⁻¹ * ξ ^ 2)) := by
            have := integrable_cexp_quadratic (b := ((π * t⁻¹ : ℝ) : ℂ))
              (by simpa using mul_pos Real.pi_pos (inv_pos.mpr ht_pos)) 0 0
            have heq : (fun ξ : ℝ ↦
                ‖Complex.exp (-((π * t⁻¹ : ℝ) : ℂ) * (ξ : ℂ) ^ 2 + 0 * ξ + 0)‖) =
                fun ξ : ℝ ↦ Real.exp (-π * t⁻¹ * ξ ^ 2) := by
              ext ξ
              rw [add_zero, zero_mul, add_zero, show -((π * t⁻¹ : ℝ) : ℂ) * (ξ : ℂ) ^ 2 =
                ((-π * t⁻¹ * ξ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
            rw [← heq]
            exact this.norm
          refine hgauss.mono' ((by fun_prop : Continuous _).aestronglyMeasurable)
            (ae_of_all _ fun ξ ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
            show -π * ξ ^ 2 / t = -π * t⁻¹ * ξ ^ 2 by ring]
          have h1 : ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2 ≤ 1 := by
            have := norm_realMeasureFourier_le_one (μ : Measure ℝ) ξ
            nlinarith [norm_nonneg (realMeasureFourier (μ : Measure ℝ) ξ)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le h1
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
          ofReal_integral_eq_lintegral_ofReal hfreq_int
            (ae_of_all _ fun ξ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_add ht_pos,
          show s / 2 - 1 + -(1 / 2 : ℝ) = s / 2 - 3 / 2 by ring,
          ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), mul_assoc]
      rw [hM_eq, lintegral_lintegral_swap (by fun_prop)]
      let I₀ : ℝ≥0∞ := ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (s / 2 - 3 / 2) * Real.exp (-π / u))
      have hI₀_lt : I₀ < ⊤ := lintegral_u_kernel_lt_top hs0 hs1
      have hξ_ae : ∀ᵐ ξ ∂volume, ξ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      have hinner_eq : ∫⁻ ξ : ℝ, ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t) *
            ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) =
          I₀ * ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| ^ (s - 1) *
            ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr_ae (hξ_ae.mono fun ξ hξ ↦ ?_)
        have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
        have hmul_const : ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t) *
              ‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) =
            ENNReal.ofReal (‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t)) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _),
            mul_comm (‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2)]
        dsimp only
        rw [hmul_const]
        have hscale : ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t)) =
            ENNReal.ofReal (|ξ| ^ (s - 1)) * I₀ := by
          have hξ2i_pos : 0 < (ξ ^ 2)⁻¹ := inv_pos.mpr hξ2_pos
          have hsub := setLIntegral_Ioi_mul_left hξ2i_pos
            (fun u : ℝ ↦ ENNReal.ofReal (u ^ (s / 2 - 3 / 2) * Real.exp (-π / u)))
            (by fun_prop)
          rw [inv_inv] at hsub
          have hrew : ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (((ξ ^ 2)⁻¹ * t) ^ (s / 2 - 3 / 2) *
                Real.exp (-π / ((ξ ^ 2)⁻¹ * t))) =
              ENNReal.ofReal ((ξ ^ 2) ^ (-(s / 2 - 3 / 2))) *
                ∫⁻ t in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t)) := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
            have ht_pos : 0 < t := ht
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hξ2_pos.le _)]
            congr 1
            rw [Real.mul_rpow hξ2i_pos.le ht_pos.le, Real.inv_rpow hξ2_pos.le,
              ← Real.rpow_neg hξ2_pos.le,
              show -π / ((ξ ^ 2)⁻¹ * t) = -π * ξ ^ 2 / t by field_simp]
            ring
          rw [hrew] at hsub
          have hmul_eq : ENNReal.ofReal ((ξ ^ 2) ^ (s / 2 - 3 / 2)) *
              (ENNReal.ofReal ((ξ ^ 2) ^ (-(s / 2 - 3 / 2))) *
                ∫⁻ t in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (t ^ (s / 2 - 3 / 2) * Real.exp (-π * ξ ^ 2 / t))) =
              ENNReal.ofReal ((ξ ^ 2) ^ (s / 2 - 3 / 2)) * (ENNReal.ofReal (ξ ^ 2) * I₀) :=
            congrArg (ENNReal.ofReal ((ξ ^ 2) ^ (s / 2 - 3 / 2)) * ·) hsub
          have hcancel : ENNReal.ofReal ((ξ ^ 2) ^ (s / 2 - 3 / 2)) *
              ENNReal.ofReal ((ξ ^ 2) ^ (-(s / 2 - 3 / 2))) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hξ2_pos.le _),
              ← Real.rpow_add hξ2_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
          rw [← mul_assoc, hcancel, one_mul] at hmul_eq
          rw [hmul_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hξ2_pos.le _)]
          congr 2
          rw [← Real.rpow_add_one hξ2_pos.ne', show s / 2 - 3 / 2 + 1 = (s - 1) / 2 by ring,
            ← sq_abs ξ, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring
        rw [hscale, ← mul_assoc, mul_comm _ I₀,
          mul_comm (ENNReal.ofReal (‖realMeasureFourier (μ : Measure ℝ) ξ‖ ^ 2)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [hinner_eq]
      exact ENNReal.mul_lt_top hI₀_lt (lintegral_fourier_riesz_lt_top μ hC hs0 hsβ hdec)
    have hlt_mul :
        c₀ * ∫⁻ x in K, ∫⁻ y in K, edist x y ^ (-s) ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) < ⊤ :=
      hM_ge.trans_lt hM_lt
    rcases ENNReal.mul_lt_top_iff.mp hlt_mul with ⟨_, hlt⟩ | h0' | h0'
    · exact hlt
    · exact absurd h0' hc₀_pos.ne'
    · rw [h0']; exact ENNReal.zero_lt_top
  have hdimK : ENNReal.ofReal s ≤ dimH K :=
    ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs0.le hK_meas hμ0 hμtop hI
  calc ENNReal.ofReal (fourierDim E)
      ≤ ENNReal.ofReal (s + ε) := ENNReal.ofReal_le_ofReal (by dsimp only [s]; linarith)
    _ = ENNReal.ofReal s + ENNReal.ofReal ε := ENNReal.ofReal_add hs0.le (NNReal.coe_nonneg ε)
    _ ≤ dimH K + ε := add_le_add hdimK (le_of_eq ENNReal.ofReal_coe_nnreal)
    _ ≤ dimH E + ε := add_le_add (dimH_mono hsupp) le_rfl

end DimHBound

end MeasureTheory
