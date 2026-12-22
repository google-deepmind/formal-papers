module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Performative Distribution Sensitivity and Parametric Minimizer Stability

This module establishes performative distribution sensitivity directly on `TauCeti`'s canonical
coupling-based `1`-Wasserstein extended distance `TauCeti.wassersteinEDist 1`, derives scalar and
inner-product-valued Kantorovich–Rubinstein expectation and mean-vector shift bounds, shows that
integration against probability measures preserves strong convexity and gradient Lipschitzness, and
proves first-order variational optimality on convex sets together with fixed-constraint parametric
minimizer sensitivity under strong convexity.

## Main declarations

- `Performative.IsEpsilonSensitive`: `ε`-sensitivity of a measure-valued map `D : X → Measure Z`
  with respect to `TauCeti.wassersteinEDist 1`, together with `isEpsilonSensitive_def`,
  `isEpsilonSensitive_iff`, `IsEpsilonSensitive.nonneg`, `IsEpsilonSensitive.wassersteinEDist_le`,
  `isEpsilonSensitive_const`, `IsEpsilonSensitive.mono`,
  `isEpsilonSensitive_dirac_of_lipschitzWith`, `isEpsilonSensitive_dirac_iff`, and
  `isEpsilonSensitive_map_of_lipschitzWith`.
- `Performative.abs_integral_sub_integral_le_of_lipschitz`,
  `Performative.abs_integral_sub_integral_le_of_isEpsilonSensitive`: scalar Kantorovich–Rubinstein
  expectation sensitivity bounds for `L`-Lipschitz real functions (`0 ≤ L`, including `L = 0`).
- `Performative.norm_integral_sub_integral_le_of_wassersteinEDist_le`,
  `Performative.norm_integral_sub_integral_le_of_isEpsilonSensitive`: real inner-product-space
  Bochner expectation sensitivity bounds via unit-vector testing and Cauchy–Schwarz.
- `Performative.meanVec`: Bochner mean vector `∫ z, z ∂μ` on a real normed space, with
  `meanVec_def`, `meanVec_dirac`, `norm_meanVec_sub_le_of_wassersteinEDist_le`, and
  `norm_meanVec_sub_le_of_isEpsilonSensitive`.
- `Performative.strongConvexOn_integral`, `Performative.norm_integral_sub_integral_le_of_pointwise`,
  `Performative.norm_integral_grad_sub_le_of_isEpsilonSensitive`: preservation of strong convexity
  and gradient Lipschitzness under probability-measure expectations and distribution shifts.
- `Performative.IsFirstOrderOptimalOn`: first-order variational optimality on a set `s` for a
  gradient field `g : E → E`, with `isFirstOrderOptimalOn_def`, `isFirstOrderOptimalOn_iff`,
  `isFirstOrderOptimalOn_of_isMinOn`, `quadratic_growth_of_isFirstOrderOptimalOn`,
  `isMinOn_of_isFirstOrderOptimalOn`, and `eq_of_isMinOn_of_strongConvexOn`.
- `Performative.norm_sub_le_of_isFirstOrderOptimalOn_strongConvex`,
  `Performative.norm_sub_le_of_isMinOn_expected_loss`: fixed-constraint parametric minimizer
  sensitivity under strong convexity and its performative expected-loss specialization.
- `Performative.exists_isEpsilonSensitive_and_not`,
  `Performative.exists_isFirstOrderOptimalOn_and_not_isMinOn`: nontrivial positive and negative
  separation witnesses.

## References

* Joshua Cutler, Dmitriy Drusvyatskiy, Zaid Harchaoui, *Stochastic Optimization under
  Distributional Drift*, arXiv:2108.07356 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Performative

/-! ### `ε`-Sensitivity of distribution maps -/

section EpsilonSensitive

/-- A measure-valued map `D : X → Measure Z` is `ε`-sensitive if `0 ≤ ε` and for all `x, x'`,
the coupling-based `1`-Wasserstein extended distance `TauCeti.wassersteinEDist 1 (D x) (D x')` is
at most `ENNReal.ofReal (ε * dist x x')`. -/
def IsEpsilonSensitive {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] (D : X → Measure Z) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
    ∀ x x' : X, TauCeti.wassersteinEDist 1 (D x) (D x') ≤ ENNReal.ofReal (ε * dist x x')

/-- Definitional unfolding of `IsEpsilonSensitive`. -/
theorem isEpsilonSensitive_def {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] (D : X → Measure Z) (ε : ℝ) :
    IsEpsilonSensitive D ε ↔
      0 ≤ ε ∧ ∀ x x' : X,
        TauCeti.wassersteinEDist 1 (D x) (D x') ≤ ENNReal.ofReal (ε * dist x x') :=
  Iff.rfl

@[simp, grind =]
theorem isEpsilonSensitive_iff {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] {D : X → Measure Z} {ε : ℝ} :
    IsEpsilonSensitive D ε ↔
      0 ≤ ε ∧ ∀ x x' : X,
        TauCeti.wassersteinEDist 1 (D x) (D x') ≤ ENNReal.ofReal (ε * dist x x') :=
  Iff.rfl

/-- An `ε`-sensitive distribution map has nonnegative sensitivity parameter `0 ≤ ε`. -/
theorem IsEpsilonSensitive.nonneg {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] {D : X → Measure Z} {ε : ℝ} (hD : IsEpsilonSensitive D ε) :
    0 ≤ ε :=
  hD.1

/-- Pointwise `1`-Wasserstein bound extracted from `IsEpsilonSensitive`. -/
theorem IsEpsilonSensitive.wassersteinEDist_le {X Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoEMetricSpace Z] {D : X → Measure Z} {ε : ℝ}
    (hD : IsEpsilonSensitive D ε) (x x' : X) :
    TauCeti.wassersteinEDist 1 (D x) (D x') ≤ ENNReal.ofReal (ε * dist x x') :=
  hD.2 x x'

/-- Any constant distribution map is `0`-sensitive on a space with measurable diagonal. -/
theorem isEpsilonSensitive_const {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] [MeasurableEq Z] (μ : Measure Z) :
    IsEpsilonSensitive (fun _ : X ↦ μ) 0 := by
  refine ⟨le_rfl, fun x x' ↦ ?_⟩
  simp

/-- `ε`-sensitivity is monotone in the sensitivity constant `ε`. -/
theorem IsEpsilonSensitive.mono {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoEMetricSpace Z] {D : X → Measure Z} {ε₁ ε₂ : ℝ}
    (hD : IsEpsilonSensitive D ε₁) (hε : ε₁ ≤ ε₂) :
    IsEpsilonSensitive D ε₂ := by
  refine ⟨hD.1.trans hε, fun x x' ↦ (hD.2 x x').trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hε dist_nonneg)

/-- A Dirac distribution map `x ↦ Measure.dirac (h x)` along a `K`-Lipschitz map `h : X → Z` is
`(K : ℝ)`-sensitive when singletons in `Z` are measurable. -/
theorem isEpsilonSensitive_dirac_of_lipschitzWith {X Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoMetricSpace Z] [MeasurableSingletonClass Z] {K : ℝ≥0}
    {h : X → Z} (hh : LipschitzWith K h) :
    IsEpsilonSensitive (fun x ↦ Measure.dirac (h x)) (K : ℝ) := by
  refine ⟨K.coe_nonneg, fun x x' ↦ ?_⟩
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist]
  exact ENNReal.ofReal_le_ofReal (hh.dist_le_mul x x')

/-- Characterization of `ε`-sensitivity for a Dirac distribution map `x ↦ Measure.dirac (h x)`
between pseudometric spaces with measurable singletons in the target: it holds if and only if
`0 ≤ ε` and `h` is `ε`-Lipschitz in distance. -/
theorem isEpsilonSensitive_dirac_iff {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace Z]
    [PseudoMetricSpace Z] [MeasurableSingletonClass Z] {h : X → Z} {ε : ℝ} :
    IsEpsilonSensitive (fun x ↦ Measure.dirac (h x)) ε ↔
      0 ≤ ε ∧ ∀ x x' : X, dist (h x) (h x') ≤ ε * dist x x' := by
  rw [isEpsilonSensitive_iff]
  refine and_congr_right fun hε ↦ forall₂_congr fun x x' ↦ ?_
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε dist_nonneg)]

/-- Pushing forward an `ε`-sensitive family of probability measures along a measurable
`K`-Lipschitz map `φ : Z → W` scales the sensitivity constant by `K`. -/
theorem isEpsilonSensitive_map_of_lipschitzWith {X Z W : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoEMetricSpace Z] [MeasurableSpace W] [PseudoEMetricSpace W]
    {D : X → Measure Z} {ε : ℝ} [∀ x, IsProbabilityMeasure (D x)]
    (hD : IsEpsilonSensitive D ε) {K : ℝ≥0} {φ : Z → W}
    (hdW : Measurable fun z : W × W ↦ edist z.1 z.2) (hφ : Measurable φ)
    (hLip : LipschitzWith K φ) :
    IsEpsilonSensitive (fun x ↦ (D x).map φ) ((K : ℝ) * ε) := by
  refine ⟨mul_nonneg K.coe_nonneg hD.1, fun x x' ↦ ?_⟩
  calc
    TauCeti.wassersteinEDist 1 ((D x).map φ) ((D x').map φ)
        ≤ (K : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (D x) (D x') :=
      TauCeti.wassersteinEDist_map_le_mul hdW hφ hLip (D x) (D x')
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (ε * dist x x') := by
      gcongr
      exact hD.2 x x'
    _ = ENNReal.ofReal ((K : ℝ) * ε * dist x x') := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg, mul_assoc]

end EpsilonSensitive

/-! ### Kantorovich–Rubinstein expectation and vector mean sensitivity -/

section KantorovichRubinstein

private lemma lipschitzWith_one_inv_mul {Z : Type*} [PseudoMetricSpace Z] {L : ℝ} (hL : 0 < L)
    {f : Z → ℝ} (hf : ∀ z₁ z₂ : Z, |f z₁ - f z₂| ≤ L * dist z₁ z₂) :
    LipschitzWith 1 (fun z ↦ L⁻¹ * f z) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    calc
      L⁻¹ * |f z₁ - f z₂| ≤ L⁻¹ * (L * dist z₁ z₂) :=
        mul_le_mul_of_nonneg_left (hf z₁ z₂) (inv_nonneg.mpr hL.le)
      _ = dist z₁ z₂ := by field_simp [hL.ne']

/-- **Scalar Kantorovich–Rubinstein expectation sensitivity**: if `0 ≤ L`, `0 ≤ r`, `f : Z → ℝ`
satisfies `|f z₁ - f z₂| ≤ L * dist z₁ z₂` for all `z₁, z₂` and is integrable against `μ` and `ν`,
and `TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r`, then
`|∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ L * r`. Covers the degenerate case `L = 0` via constant functions
and equal total mass of coupled measures. -/
theorem abs_integral_sub_integral_le_of_lipschitz {Z : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] {μ ν : Measure Z} {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    {f : Z → ℝ} (hf : ∀ z₁ z₂ : Z, |f z₁ - f z₂| ≤ L * dist z₁ z₂)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ L * r := by
  rcases hL.eq_or_lt with rfl | hLpos
  · rcases isEmpty_or_nonempty Z with hEmpty | ⟨⟨z₀⟩⟩
    · simp [Subsingleton.elim μ 0, Subsingleton.elim ν 0]
    · have hfconst : ∀ z : Z, f z = f z₀ := fun z ↦ by
        have h0 : |f z - f z₀| ≤ 0 := by simpa using hf z z₀
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
      have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
      obtain ⟨π, hπ⟩ := TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hfin
      have hmass : μ.real univ = ν.real univ := by
        simp only [Measure.real, hπ.measure_univ_eq]
      have hIntμ : ∫ z, f z ∂μ = μ.real univ • f z₀ := by
        simp [hfconst]
      have hIntν : ∫ z, f z ∂ν = ν.real univ • f z₀ := by
        simp [hfconst]
      rw [hIntμ, hIntν, hmass, sub_self, abs_zero, zero_mul]
  · have h1Lip : LipschitzWith 1 (fun z ↦ L⁻¹ * f z) := lipschitzWith_one_inv_mul hLpos hf
    have hμ' : Integrable (fun z ↦ L⁻¹ * f z) μ := hμ.const_mul L⁻¹
    have hν' : Integrable (fun z ↦ L⁻¹ * f z) ν := hν.const_mul L⁻¹
    have hfwd : ∫ z, L⁻¹ * f z ∂μ - ∫ z, L⁻¹ * f z ∂ν ≤ r := by
      have hkr :=
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one h1Lip hμ' hν').trans hW
      exact (ENNReal.ofReal_le_ofReal_iff hr).mp hkr
    have hbwd : ∫ z, L⁻¹ * f z ∂ν - ∫ z, L⁻¹ * f z ∂μ ≤ r := by
      have hW' : TauCeti.wassersteinEDist 1 ν μ ≤ ENNReal.ofReal r := by
        rwa [TauCeti.wassersteinEDist_comm hd]
      have hkr :=
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one h1Lip hν' hμ').trans hW'
      exact (ENNReal.ofReal_le_ofReal_iff hr).mp hkr
    rw [integral_const_mul, integral_const_mul, ← mul_sub] at hfwd hbwd
    have hpos_le : ∫ z, f z ∂μ - ∫ z, f z ∂ν ≤ L * r := by
      have hmul := mul_le_mul_of_nonneg_left hfwd hLpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
    have hneg_le : -(L * r) ≤ ∫ z, f z ∂μ - ∫ z, f z ∂ν := by
      have hmul := mul_le_mul_of_nonneg_left hbwd hLpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
      linarith
    exact abs_le.mpr ⟨hneg_le, hpos_le⟩

/-- Scalar Kantorovich–Rubinstein expectation sensitivity for an `ε`-sensitive distribution map
`D : X → Measure Z`. -/
theorem abs_integral_sub_integral_le_of_isEpsilonSensitive {X Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoMetricSpace Z] {D : X → Measure Z} {ε L : ℝ}
    (hD : IsEpsilonSensitive D ε) (hL : 0 ≤ L) {f : Z → ℝ}
    (hf : ∀ z₁ z₂ : Z, |f z₁ - f z₂| ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {x x' : X} (hx : Integrable f (D x)) (hx' : Integrable f (D x')) :
    |∫ z, f z ∂(D x) - ∫ z, f z ∂(D x')| ≤ L * ε * dist x x' := by
  have h := abs_integral_sub_integral_le_of_lipschitz hL (mul_nonneg hD.1 dist_nonneg) hf hx hx'
    hd (hD.2 x x')
  rwa [← mul_assoc] at h

/-- **Inner-product-space Kantorovich–Rubinstein expectation sensitivity**: if `F` is a real inner
product space, `0 ≤ L`, `0 ≤ r`, `f : Z → F` is `L`-Lipschitz and Bochner integrable against `μ`
and `ν`, and `TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r`, then
`‖∫ z, f z ∂μ - ∫ z, f z ∂ν‖ ≤ L * r`. -/
theorem norm_integral_sub_integral_le_of_wassersteinEDist_le {Z F : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ ν : Measure Z}
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) {f : Z → F}
    (hf : ∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ L * dist z₁ z₂)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r) :
    ‖∫ z, f z ∂μ - ∫ z, f z ∂ν‖ ≤ L * r := by
  by_cases hComp : CompleteSpace F
  · set v : F := ∫ z, f z ∂μ - ∫ z, f z ∂ν
    by_cases hv : v = 0
    · rw [hv, norm_zero]
      exact mul_nonneg hL hr
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : F := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hu_inner : ⟪u, v⟫_ℝ = ‖v‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_pos.ne', one_mul]
      let φ : F →L[ℝ] ℝ := innerSL ℝ u
      have hφ_lip : ∀ z₁ z₂ : Z, |φ (f z₁) - φ (f z₂)| ≤ L * dist z₁ z₂ := by
        intro z₁ z₂
        rw [← map_sub, innerSL_apply_apply]
        calc
          |⟪u, f z₁ - f z₂⟫_ℝ| ≤ ‖u‖ * ‖f z₁ - f z₂‖ :=
            abs_real_inner_le_norm u (f z₁ - f z₂)
          _ = ‖f z₁ - f z₂‖ := by rw [hu_norm, one_mul]
          _ ≤ L * dist z₁ z₂ := hf z₁ z₂
      have hφ_int_μ : Integrable (fun z ↦ φ (f z)) μ := φ.integrable_comp hμ
      have hφ_int_ν : Integrable (fun z ↦ φ (f z)) ν := φ.integrable_comp hν
      have hcomm_μ : ∫ z, φ (f z) ∂μ = φ (∫ z, f z ∂μ) := φ.integral_comp_comm hμ
      have hcomm_ν : ∫ z, φ (f z) ∂ν = φ (∫ z, f z ∂ν) := φ.integral_comp_comm hν
      have hscalar :=
        abs_integral_sub_integral_le_of_lipschitz hL hr hφ_lip hφ_int_μ hφ_int_ν hd hW
      rw [hcomm_μ, hcomm_ν, ← map_sub, innerSL_apply_apply, hu_inner,
        abs_of_nonneg (norm_nonneg v)] at hscalar
      exact hscalar
  · simp [integral_of_not_completeSpace hComp, mul_nonneg hL hr]

/-- Inner-product-space Kantorovich–Rubinstein expectation sensitivity for an `ε`-sensitive
distribution map `D : X → Measure Z`. -/
theorem norm_integral_sub_integral_le_of_isEpsilonSensitive {X Z F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoMetricSpace Z] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : X → Measure Z} {ε L : ℝ} (hD : IsEpsilonSensitive D ε) (hL : 0 ≤ L) {f : Z → F}
    (hf : ∀ z₁ z₂ : Z, ‖f z₁ - f z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {x x' : X} (hx : Integrable f (D x)) (hx' : Integrable f (D x')) :
    ‖∫ z, f z ∂(D x) - ∫ z, f z ∂(D x')‖ ≤ L * ε * dist x x' := by
  have h := norm_integral_sub_integral_le_of_wassersteinEDist_le hL
    (mul_nonneg hD.1 dist_nonneg) hf hx hx' hd (hD.2 x x')
  rwa [← mul_assoc] at h

/-- The Bochner mean vector `∫ z, z ∂μ` of a measure `μ` on a real normed space `F`. When `id` is
not Bochner integrable against `μ` (or `F` is incomplete), Mathlib's Bochner integral defaults to
`0`; quantitative bounds below guard against this via `TauCeti.HasFiniteMoment 1`. -/
noncomputable def meanVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] (μ : Measure F) : F :=
  ∫ z, z ∂μ

/-- Definitional unfolding of `meanVec`. -/
theorem meanVec_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] (μ : Measure F) :
    meanVec μ = ∫ z, z ∂μ :=
  rfl

/-- The mean vector of a Dirac measure `Measure.dirac z₀` on a complete real normed space with
measurable singletons is `z₀`. -/
@[simp, grind =]
theorem meanVec_dirac {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (z₀ : F) :
    meanVec (Measure.dirac z₀) = z₀ := by
  rw [meanVec_def, integral_dirac]

/-- **Mean-vector shift bound under `W₁`**: if `μ` and `ν` are finite measures with finite first
moments on a second-countable real inner product space `F` with open sets measurable and
`TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r` (`0 ≤ r`), then
`‖meanVec μ - meanVec ν‖ ≤ r`. -/
theorem norm_meanVec_sub_le_of_wassersteinEDist_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [SecondCountableTopology F] {μ ν : Measure F} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {r : ℝ} (hr : 0 ≤ r) (hW : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal r) :
    ‖meanVec μ - meanVec ν‖ ≤ r := by
  have hintμ : Integrable (fun z : F ↦ z) μ := memLp_one_iff_integrable.mp hμ.memLp_id
  have hintν : Integrable (fun z : F ↦ z) ν := memLp_one_iff_integrable.mp hν.memLp_id
  have hlip : ∀ z₁ z₂ : F, ‖z₁ - z₂‖ ≤ 1 * dist z₁ z₂ := fun z₁ z₂ ↦ by
    rw [one_mul, dist_eq_norm]
  rw [meanVec_def, meanVec_def]
  simpa only [one_mul] using
    norm_integral_sub_integral_le_of_wassersteinEDist_le zero_le_one hr hlip hintμ hintν
      measurable_edist hW

/-- Mean-vector shift bound for an `ε`-sensitive family of finite measures with finite first
moments on a second-countable real inner product space `F` with open sets measurable. -/
theorem norm_meanVec_sub_le_of_isEpsilonSensitive {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [SecondCountableTopology F] {D : X → Measure F} {ε : ℝ}
    (hD : IsEpsilonSensitive D ε) {x x' : X}
    [IsFiniteMeasure (D x)] [IsFiniteMeasure (D x')]
    (hx : TauCeti.HasFiniteMoment 1 (D x)) (hx' : TauCeti.HasFiniteMoment 1 (D x')) :
    ‖meanVec (D x) - meanVec (D x')‖ ≤ ε * dist x x' :=
  norm_meanVec_sub_le_of_wassersteinEDist_le hx hx' (mul_nonneg hD.1 dist_nonneg) (hD.2 x x')

end KantorovichRubinstein

/-! ### Preservation of strong convexity and smoothness under expectations -/

section ExpectedObjective

/-- **Preservation of strong convexity under expectation**: if `ℓ · z` is `γ`-strongly convex on
a convex set `s` for every `z : Z`, `μ` is a probability measure on `Z`, and `ℓ x` is integrable
against `μ` for every `x ∈ s`, then `x ↦ ∫ z, ℓ x z ∂μ` is `γ`-strongly convex on `s`. -/
theorem strongConvexOn_integral {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {s : Set E} {γ : ℝ}
    {ℓ : E → Z → ℝ} (hs : Convex ℝ s)
    (hℓ : ∀ z : Z, StrongConvexOn s γ (fun x ↦ ℓ x z))
    (hint : ∀ x ∈ s, Integrable (ℓ x) μ) :
    StrongConvexOn s γ (fun x ↦ ∫ z, ℓ x z ∂μ) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy_mem : a • x + b • y ∈ s := hs hx hy ha hb hab
  have hleft : Integrable (fun z ↦ ℓ (a • x + b • y) z) μ := hint _ hxy_mem
  have ha_int : Integrable (fun z ↦ a * ℓ x z) μ := (hint x hx).const_mul a
  have hb_int : Integrable (fun z ↦ b * ℓ y z) μ := (hint y hy).const_mul b
  have hab_int : Integrable (fun z ↦ a * ℓ x z + b * ℓ y z) μ := ha_int.add hb_int
  have hright : Integrable
      (fun z ↦ a * ℓ x z + b * ℓ y z - a * b * (γ / 2 * ‖x - y‖ ^ 2)) μ :=
    hab_int.sub (integrable_const _)
  have hpt : ∀ z : Z,
      ℓ (a • x + b • y) z ≤ a * ℓ x z + b * ℓ y z - a * b * (γ / 2 * ‖x - y‖ ^ 2) := by
    intro z
    simpa only [smul_eq_mul] using (hℓ z).2 hx hy ha hb hab
  have hmono := integral_mono hleft hright hpt
  rw [integral_sub hab_int (integrable_const _), integral_add ha_int hb_int,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  simpa only [smul_eq_mul] using hmono

/-- **Preservation of gradient Lipschitzness under expectation**: if
`‖g x z - g y z‖ ≤ β * ‖x - y‖` for every `z : Z`, `μ` is a probability measure on `Z`, and
`g x`, `g y` are Bochner integrable against `μ`, then
`‖∫ z, g x z ∂μ - ∫ z, g y z ∂μ‖ ≤ β * ‖x - y‖`. -/
theorem norm_integral_sub_integral_le_of_pointwise {E F Z : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {g : E → Z → F} {β : ℝ} {x y : E}
    (hg : ∀ z : Z, ‖g x z - g y z‖ ≤ β * ‖x - y‖)
    (hx : Integrable (g x) μ) (hy : Integrable (g y) μ) :
    ‖∫ z, g x z ∂μ - ∫ z, g y z ∂μ‖ ≤ β * ‖x - y‖ := by
  rw [← integral_sub hx hy]
  calc
    ‖∫ z, (g x z - g y z) ∂μ‖ ≤ ∫ z, ‖g x z - g y z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _z, β * ‖x - y‖ ∂μ :=
      integral_mono (hx.sub hy).norm (integrable_const _) hg
    _ = β * ‖x - y‖ := by rw [integral_const, probReal_univ, one_smul]

/-- **Expected gradient shift under `ε`-sensitive distributions**: if `D : X → Measure Z` is
`ε`-sensitive, `0 ≤ β_z`, `g x` is `β_z`-Lipschitz in `z` and integrable against `D y₁` and
`D y₂`, then `‖∫ z, g x z ∂(D y₁) - ∫ z, g x z ∂(D y₂)‖ ≤ β_z * ε * dist y₁ y₂`. -/
theorem norm_integral_grad_sub_le_of_isEpsilonSensitive {X E F Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoMetricSpace Z] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : X → Measure Z} {ε β_z : ℝ} (hD : IsEpsilonSensitive D ε) (hβ : 0 ≤ β_z)
    {g : E → Z → F} {x : E}
    (hg : ∀ z₁ z₂ : Z, ‖g x z₁ - g x z₂‖ ≤ β_z * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {y₁ y₂ : X} (hy₁ : Integrable (g x) (D y₁)) (hy₂ : Integrable (g x) (D y₂)) :
    ‖∫ z, g x z ∂(D y₁) - ∫ z, g x z ∂(D y₂)‖ ≤ β_z * ε * dist y₁ y₂ :=
  norm_integral_sub_integral_le_of_isEpsilonSensitive hD hβ hg hd hy₁ hy₂

end ExpectedObjective

/-! ### First-order optimality on convex sets and parametric minimizer sensitivity -/

section ParametricMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `x : E` is first-order optimal for a gradient field `g : E → E` on a set `s : Set E`
if `x ∈ s` and `0 ≤ ⟪g x, y - x⟫_ℝ` for every `y ∈ s`. -/
def IsFirstOrderOptimalOn (s : Set E) (g : E → E) (x : E) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, 0 ≤ ⟪g x, y - x⟫_ℝ

/-- Definitional unfolding of `IsFirstOrderOptimalOn`. -/
theorem isFirstOrderOptimalOn_def (s : Set E) (g : E → E) (x : E) :
    IsFirstOrderOptimalOn s g x ↔ x ∈ s ∧ ∀ y ∈ s, 0 ≤ ⟪g x, y - x⟫_ℝ :=
  Iff.rfl

@[simp, grind =]
theorem isFirstOrderOptimalOn_iff {s : Set E} {g : E → E} {x : E} :
    IsFirstOrderOptimalOn s g x ↔ x ∈ s ∧ ∀ y ∈ s, 0 ≤ ⟪g x, y - x⟫_ℝ :=
  Iff.rfl

/-- **First-order necessary condition on a convex set**: if `s` is convex, `x ∈ s` minimizes `f`
on `s`, and `f` has Fréchet gradient `g x` at `x`, then `x` is first-order optimal for `g` on `s`.
-/
theorem isFirstOrderOptimalOn_of_isMinOn {s : Set E} {f : E → ℝ} {g : E → E} {x : E}
    (hs : Convex ℝ s) (hx : x ∈ s) (hmin : IsMinOn f s x)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsFirstOrderOptimalOn s g x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hline : HasDerivWithinAt (f ∘ γ) ⟪g x, y - x⟫_ℝ (Ioi (0 : ℝ)) 0 := by
    have hhd :
        HasDerivWithinAt (fun t : ℝ ↦ f (x + t • (y - x))) ((innerSL ℝ (g x)) (y - x))
          (Ioi (0 : ℝ)) 0 :=
      HasDerivWithinAt.mono_of_mem_nhdsWithin (hf.hasFDerivWithinAt.hasLineDerivWithinAt (y - x))
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
          fun _ ht ↦ hs.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht))
    simpa only [γ, Function.comp_def, innerSL_apply_apply] using hhd
  have htend : Tendsto (slope (f ∘ γ) 0) (𝓝[>] 0) (𝓝 ⟪g x, y - x⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (f ∘ γ) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : γ t ∈ s := hs.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
    have hle : f x ≤ f (γ t) := isMinOn_iff.mp hmin (γ t) hmem
    have hγ0 : γ 0 = x := by simp [γ]
    rw [slope_def_field]
    simp only [Function.comp_apply, hγ0, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hle) ht.1.le
  exact ge_of_tendsto htend hnonneg

/-- **Quadratic growth from first-order optimality under strong convexity**: if `f` is `γ`-strongly
convex on `s`, has Fréchet gradient `g x` at `x`, and `x` is first-order optimal for `g` on `s`,
then `f x + (γ / 2) * ‖y - x‖ ^ 2 ≤ f y` for every `y ∈ s`. -/
theorem quadratic_growth_of_isFirstOrderOptimalOn {s : Set E} {γ : ℝ} {f : E → ℝ}
    {g : E → E} {x : E} (hconv : StrongConvexOn s γ f)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) (hopt : IsFirstOrderOptimalOn s g x) :
    ∀ y ∈ s, f x + (γ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  intro y hy
  have htan := hconv.add_add_le_of_hasFDerivWithinAt hopt.1 hy hf.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at htan
  linarith [hopt.2 y hy]

/-- **First-order sufficiency on convex sets**: if `f` is `γ`-strongly convex on `s` with
`0 ≤ γ`, has Fréchet gradient `g x` at `x`, and `x` is first-order optimal for `g` on `s`, then
`x` minimizes `f` on `s`. -/
theorem isMinOn_of_isFirstOrderOptimalOn {s : Set E} {γ : ℝ} {f : E → ℝ} {g : E → E}
    {x : E} (hγ : 0 ≤ γ) (hconv : StrongConvexOn s γ f)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) (hopt : IsFirstOrderOptimalOn s g x) :
    IsMinOn f s x := by
  refine isMinOn_iff.mpr fun y hy ↦ ?_
  have hq := quadratic_growth_of_isFirstOrderOptimalOn hconv hf hopt y hy
  have hnn : 0 ≤ (γ / 2) * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- **Uniqueness of minimizers for strongly convex functions**: if `f` is `γ`-strongly convex on
`s` with `0 < γ`, then any two minimizers `x₁, x₂ ∈ s` of `f` on `s` coincide. -/
theorem eq_of_isMinOn_of_strongConvexOn {s : Set E} {γ : ℝ} {f : E → ℝ} {x₁ x₂ : E}
    (hγ : 0 < γ) (hconv : StrongConvexOn s γ f) (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (hmin₁ : IsMinOn f s x₁) (hmin₂ : IsMinOn f s x₂) :
    x₁ = x₂ := by
  have hmid_mem : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ s :=
    hconv.1 hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hsc :=
    hconv.2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hle₁ : f x₁ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) :=
    isMinOn_iff.mp hmin₁ _ hmid_mem
  have hle₂ : f x₂ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) :=
    isMinOn_iff.mp hmin₂ _ hmid_mem
  have hfeq : f x₁ = f x₂ :=
    le_antisymm (isMinOn_iff.mp hmin₁ x₂ hx₂) (isMinOn_iff.mp hmin₂ x₁ hx₁)
  simp only [smul_eq_mul] at hsc
  have hnorm_sq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_zero : ‖x₁ - x₂‖ = 0 := by
    have hsq0 : ‖x₁ - x₂‖ ^ 2 = 0 := le_antisymm hnorm_sq (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- **Fixed-constraint parametric minimizer sensitivity**: if `f₁` is `γ`-strongly convex on `s`
(`0 < γ`) with Fréchet gradients `g₁ x₁` at `x₁` and `g₁ x₂` at `x₂`, `x₁` is first-order optimal
for `g₁` on `s`, `x₂` is first-order optimal for `g₂` on `s`, and `‖g₁ x₂ - g₂ x₂‖ ≤ M`, then
`‖x₁ - x₂‖ ≤ M / γ`. -/
theorem norm_sub_le_of_isFirstOrderOptimalOn_strongConvex {s : Set E} {γ M : ℝ}
    {f₁ : E → ℝ} {g₁ g₂ : E → E} {x₁ x₂ : E} (hγ : 0 < γ) (hconv : StrongConvexOn s γ f₁)
    (hf₁ : HasFDerivAt f₁ (innerSL ℝ (g₁ x₁)) x₁)
    (hf₂ : HasFDerivAt f₁ (innerSL ℝ (g₁ x₂)) x₂)
    (hopt₁ : IsFirstOrderOptimalOn s g₁ x₁) (hopt₂ : IsFirstOrderOptimalOn s g₂ x₂)
    (hM : ‖g₁ x₂ - g₂ x₂‖ ≤ M) :
    ‖x₁ - x₂‖ ≤ M / γ := by
  have h1 := hconv.add_add_le_of_hasFDerivWithinAt hopt₁.1 hopt₂.1 hf₁.hasFDerivWithinAt
  have h2 := hconv.add_add_le_of_hasFDerivWithinAt hopt₂.1 hopt₁.1 hf₂.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at h1 h2
  rw [norm_sub_rev x₂ x₁] at h1
  have hmono : γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g₁ x₁ - g₁ x₂, x₁ - x₂⟫_ℝ := by
    have hneg : ⟪g₁ x₁, x₂ - x₁⟫_ℝ = -⟪g₁ x₁, x₁ - x₂⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left]
    linarith
  have ho1 : 0 ≤ ⟪g₁ x₁, x₂ - x₁⟫_ℝ := hopt₁.2 x₂ hopt₂.1
  have ho2 : 0 ≤ ⟪g₂ x₂, x₁ - x₂⟫_ℝ := hopt₂.2 x₁ hopt₁.1
  have hbound : γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g₂ x₂ - g₁ x₂, x₁ - x₂⟫_ℝ := by
    have hneg : ⟪g₁ x₁, x₂ - x₁⟫_ℝ = -⟪g₁ x₁, x₁ - x₂⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left] at hmono ⊢
    linarith
  have hcs : ⟪g₂ x₂ - g₁ x₂, x₁ - x₂⟫_ℝ ≤ M * ‖x₁ - x₂‖ := by
    calc
      ⟪g₂ x₂ - g₁ x₂, x₁ - x₂⟫_ℝ
          ≤ ‖g₂ x₂ - g₁ x₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
      _ = ‖g₁ x₂ - g₂ x₂‖ * ‖x₁ - x₂‖ := by rw [norm_sub_rev]
      _ ≤ M * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  have hsq : γ * ‖x₁ - x₂‖ ^ 2 ≤ M * ‖x₁ - x₂‖ := hbound.trans hcs
  by_cases hzero : ‖x₁ - x₂‖ = 0
  · rw [hzero]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
    exact div_nonneg hM0 hγ.le
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [le_div_iff₀ hγ]
    have hmul : (‖x₁ - x₂‖ * γ) * ‖x₁ - x₂‖ ≤ M * ‖x₁ - x₂‖ := by
      linarith [sq (‖x₁ - x₂‖)]
    exact le_of_mul_le_mul_right hmul hpos

/-- **Performative expected-loss minimizer sensitivity**: if `D : X → Measure Z` is `ε`-sensitive,
`ℓ · z` is `γ`-strongly convex on a convex set `s` (`0 < γ`), the expected objectives
`x ↦ ∫ z, ℓ x z ∂(D y₁)` and `x ↦ ∫ z, ℓ x z ∂(D y₂)` have expected gradients
`x ↦ ∫ z, g x z ∂(D y₁)` and `x ↦ ∫ z, g x z ∂(D y₂)` at the minimizers `x₁, x₂ ∈ s` (and the
first objective has gradient `∫ z, g x₂ z ∂(D y₁)` at `x₂`), and `z ↦ g x₂ z` is `β_z`-Lipschitz
and integrable against `D y₁` and `D y₂`, then `‖x₁ - x₂‖ ≤ (β_z * ε / γ) * dist y₁ y₂`. -/
theorem norm_sub_le_of_isMinOn_expected_loss {X Z : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Z] [PseudoMetricSpace Z] {D : X → Measure Z} {ε γ β_z : ℝ}
    {s : Set E} {ℓ : E → Z → ℝ} {g : E → Z → E} {y₁ y₂ : X} {x₁ x₂ : E}
    [IsProbabilityMeasure (D y₁)]
    (hs : Convex ℝ s) (hγ : 0 < γ) (hβ : 0 ≤ β_z) (hD : IsEpsilonSensitive D ε)
    (hℓ : ∀ z : Z, StrongConvexOn s γ (fun x ↦ ℓ x z))
    (hintℓ : ∀ x ∈ s, Integrable (ℓ x) (D y₁))
    (hg_lip : ∀ z₁ z₂ : Z, ‖g x₂ z₁ - g x₂ z₂‖ ≤ β_z * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintg₁ : Integrable (g x₂) (D y₁)) (hintg₂ : Integrable (g x₂) (D y₂))
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (hmin₁ : IsMinOn (fun x ↦ ∫ z, ℓ x z ∂(D y₁)) s x₁)
    (hmin₂ : IsMinOn (fun x ↦ ∫ z, ℓ x z ∂(D y₂)) s x₂)
    (hf₁_x₁ :
      HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D y₁)) (innerSL ℝ (∫ z, g x₁ z ∂(D y₁))) x₁)
    (hf₁_x₂ :
      HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D y₁)) (innerSL ℝ (∫ z, g x₂ z ∂(D y₁))) x₂)
    (hf₂_x₂ :
      HasFDerivAt (fun x ↦ ∫ z, ℓ x z ∂(D y₂)) (innerSL ℝ (∫ z, g x₂ z ∂(D y₂))) x₂) :
    ‖x₁ - x₂‖ ≤ (β_z * ε / γ) * dist y₁ y₂ := by
  have hsc : StrongConvexOn s γ (fun x ↦ ∫ z, ℓ x z ∂(D y₁)) :=
    strongConvexOn_integral hs hℓ hintℓ
  have hopt₁ : IsFirstOrderOptimalOn s (fun x ↦ ∫ z, g x z ∂(D y₁)) x₁ :=
    isFirstOrderOptimalOn_of_isMinOn hs hx₁ hmin₁ hf₁_x₁
  have hopt₂ : IsFirstOrderOptimalOn s (fun x ↦ ∫ z, g x z ∂(D y₂)) x₂ :=
    isFirstOrderOptimalOn_of_isMinOn hs hx₂ hmin₂ hf₂_x₂
  have hgrad :
      ‖∫ z, g x₂ z ∂(D y₁) - ∫ z, g x₂ z ∂(D y₂)‖ ≤ β_z * ε * dist y₁ y₂ :=
    norm_integral_grad_sub_le_of_isEpsilonSensitive hD hβ hg_lip hd hintg₁ hintg₂
  have hsens := norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hγ hsc hf₁_x₁ hf₁_x₂
    hopt₁ hopt₂ hgrad
  simpa only [mul_div_right_comm] using hsens

end ParametricMinimizer

/-! ### Nontrivial positive and negative separation witnesses -/

section Witnesses

/-- **Nontrivial separation witness for `IsEpsilonSensitive`**: on `ℝ`, the Dirac map
`x ↦ Measure.dirac (2 * x)` is `2`-sensitive and NOT `1`-sensitive. -/
theorem exists_isEpsilonSensitive_and_not :
    ∃ D : ℝ → Measure ℝ, IsEpsilonSensitive D 2 ∧ ¬ IsEpsilonSensitive D 1 := by
  refine ⟨fun x : ℝ ↦ Measure.dirac (2 * x), ?_, ?_⟩
  · rw [isEpsilonSensitive_dirac_iff]
    refine ⟨by norm_num, fun x x' ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [isEpsilonSensitive_dirac_iff]
    intro h
    have h01 := h.2 1 0
    norm_num [Real.dist_eq] at h01

/-- **Nontrivial separation witness for `IsFirstOrderOptimalOn` versus `IsMinOn`**: on `ℝ`, the
concave quadratic `f x = -x ^ 2` has Fréchet gradient `g x = -2 * x`, so `0` is first-order
optimal for `g` on `Set.univ` yet is NOT a minimizer of `f` on `Set.univ`. -/
theorem exists_isFirstOrderOptimalOn_and_not_isMinOn :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ),
      HasFDerivAt f (innerSL ℝ (g x)) x ∧
      IsFirstOrderOptimalOn Set.univ g x ∧
      ¬ IsMinOn f Set.univ x := by
  refine ⟨fun t : ℝ ↦ -(t ^ 2), fun t : ℝ ↦ -2 * t, 0, ?_, ?_, ?_⟩
  · have hmul : HasFDerivAt (fun t : ℝ ↦ -(t ^ 2)) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
      rw [hasFDerivAt_iff_tendsto]
      have hfun : (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ *
          ‖(-(x' ^ 2) : ℝ) - -(0 ^ 2) - (0 : ℝ →L[ℝ] ℝ) (x' - 0)‖) = abs := by
        ext x'
        by_cases hx : x' = 0
        · simp [hx]
        · rw [show (0 : ℝ →L[ℝ] ℝ) (x' - 0) = 0 from rfl]
          simp only [sub_zero, Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, neg_zero, norm_neg, norm_pow, sq_abs]
          rw [← sq_abs x', sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hx), one_mul]
      rw [hfun]
      exact continuous_abs.tendsto' 0 0 abs_zero
    have hinner : innerSL ℝ (-2 * (0 : ℝ)) = (0 : ℝ →L[ℝ] ℝ) := by simp
    rwa [hinner]
  · simp [isFirstOrderOptimalOn_iff]
  · intro hmin
    have h1 := isMinOn_iff.mp hmin (1 : ℝ) (mem_univ 1)
    norm_num at h1

end Witnesses

end Performative
