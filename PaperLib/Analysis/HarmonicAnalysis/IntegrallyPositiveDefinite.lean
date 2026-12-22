module

public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.IntegrallyPosDef
public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.ContinuousModification
public import PaperLib.RepresentationTheory.PositiveDefinite.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import PaperLib.RepresentationTheory.PositiveDefinite.Basic

/-!
# `L²` Autocorrelation and Integrally Positive Definite `L∞` Functions

This module develops two core tools of abstract harmonic analysis on locally compact Hausdorff
topological groups `G` with left Haar measure `μ`:

1. **`L²` Autocorrelation (`Folland`, Corollary 3.16)**: for any `f : Lp ℂ 2 μ`, the
   autocorrelation function `x ↦ ⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ` is continuous and of
   positive type (`Group.IsPositiveType`). For any square-integrable representative
   `f₀ : G → ℂ` (`MemLp f₀ 2 μ`), it equals `∫ y, f₀ y * star (f₀ (x⁻¹ * y)) ∂μ`.
2. **Integrally Positive Definite `L∞` Functions (`Folland`, Proposition 3.35)**: factored onto
   the canonical carrier `PaperLib.MeasureTheory.IsIntegrallyPositiveType` and continuous
   modification theorems in
   `PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.IntegrallyPosDef`
   and `PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.ContinuousModification`.

## Main declarations

* `MeasureTheory.Lp.isPositiveType_inner_leftTranslation`,
  `MeasureTheory.Lp.continuous_inner_leftTranslation`,
  `MeasureTheory.Lp.inner_leftTranslation_eq_integral`: positive definiteness, continuity, and
  integral formula for `L²` autocorrelations.
* `MeasureTheory.IsIntegrallyPositiveType`, `MeasureTheory.isIntegrallyPositiveType_iff`,
  `MeasureTheory.isIntegrallyPositiveType_iff_involution_conv`,
  `MeasureTheory.IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_restrict_eq`,
  `MeasureTheory.IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_eq`,
  `MeasureTheory.IsIntegrallyPositiveType.exists_continuous_real_isPositiveType_ae_eq`:
  integrally positive definite `L∞` functions agree almost everywhere with continuous functions
  of positive type.

## References

* Mita D. Ramabulana, *Delsarte-type extremal problems and convolution roots on homogeneous
  spaces*, arXiv:2511.13908 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. `L²` Autocorrelation -/

namespace MeasureTheory.Lp

section Autocorrelation

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant]

private lemma isPositiveType_inner_right_leftTranslation (f : Lp ℂ 2 μ) :
    Group.IsPositiveType (fun x : G ↦ ⟪f, leftTranslation μ 2 ℂ x f⟫_ℂ) := by
  rw [Group.isPositiveType_iff]
  intro n g c
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n,
          c i * star (c j) * ⟪f, leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f⟫_ℂ =
        ⟪∑ j : Fin n, c j • leftTranslation μ 2 ℂ (g j) f,
          ∑ i : Fin n, c i • leftTranslation μ 2 ℂ (g i) f⟫_ℂ := by
    rw [inner_sum]
    simp_rw [sum_inner, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g j) f) = f := by
      rw [← leftTranslation_symm]
      exact (leftTranslation μ 2 ℂ (g j)).symm_apply_apply f
    have h2 : leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g i) f) =
        leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f := by
      rw [map_mul]
      rfl
    have hinv : ⟪leftTranslation μ 2 ℂ (g j) f, leftTranslation μ 2 ℂ (g i) f⟫_ℂ =
        ⟪f, leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f⟫_ℂ := by
      calc ⟪leftTranslation μ 2 ℂ (g j) f, leftTranslation μ 2 ℂ (g i) f⟫_ℂ
          = ⟪leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g j) f),
              leftTranslation μ 2 ℂ (g j)⁻¹ (leftTranslation μ 2 ℂ (g i) f)⟫_ℂ :=
            ((leftTranslation μ 2 ℂ (g j)⁻¹).inner_map_map
              (leftTranslation μ 2 ℂ (g j) f) (leftTranslation μ 2 ℂ (g i) f)).symm
        _ = ⟪f, leftTranslation μ 2 ℂ ((g j)⁻¹ * g i) f⟫_ℂ := by rw [h1, h2]
    rw [hinv, RCLike.star_def]
    ring
  rw [hsum_eq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  exact ⟨by simp [← Complex.ofReal_pow], by
    rw [← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
    exact sq_nonneg _⟩

/-- The autocorrelation function `x ↦ ⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ` of any `f : Lp ℂ 2 μ`
is of positive type on `G`. -/
theorem isPositiveType_inner_leftTranslation (f : Lp ℂ 2 μ) :
    Group.IsPositiveType (fun x : G ↦ ⟪leftTranslation μ 2 ℂ x f, f⟫_ℂ) := by
  have hconj : (fun x : G ↦ ⟪leftTranslation μ 2 ℂ x f, f⟫_ℂ) =
      fun x : G ↦ star ⟪f, leftTranslation μ 2 ℂ x f⟫_ℂ := funext fun x ↦ by
    rw [Complex.star_def, inner_conj_symm]
  rw [hconj]
  exact (isPositiveType_inner_right_leftTranslation f).conj

/-- The autocorrelation function `x ↦ ⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ` of any `f : Lp ℂ 2 μ`
is continuous when `μ` is locally finite and inner regular on finite-measure compact sets. -/
theorem continuous_inner_leftTranslation [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] (f : Lp ℂ 2 μ) :
    Continuous fun x : G ↦ ⟪leftTranslation μ 2 ℂ x f, f⟫_ℂ :=
  (continuous_leftTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 2) (by norm_num) f).inner
    continuous_const

/-- Integral representation of the `L²` autocorrelation `⟪Lp.leftTranslation μ 2 ℂ x f, f⟫_ℂ`
against any square-integrable representative `f₀ : G → ℂ` (`MemLp f₀ 2 μ`). -/
theorem inner_leftTranslation_eq_integral {f₀ : G → ℂ} (hf₀ : MemLp f₀ 2 μ) (x : G) :
    ⟪leftTranslation μ 2 ℂ x (hf₀.toLp f₀), hf₀.toLp f₀⟫_ℂ =
      ∫ y, f₀ y * star (f₀ (x⁻¹ * y)) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_leftTranslation (𝕜 := ℂ) x (hf₀.toLp f₀), hf₀.coeFn_toLp,
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae hf₀.coeFn_toLp]
    with y hL hy hx
  rw [hL, hx, hy, RCLike.inner_apply, Complex.star_def, mul_comm]

end Autocorrelation

end MeasureTheory.Lp

/-! ### 2. Integrally Positive Definite `L∞` Functions -/

namespace MeasureTheory

section IntegrallyPositiveDefinite

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A function `f : G → ℂ` is *integrally positive definite* with respect to `μ : Measure G` if
it belongs to `L∞(μ)` (is `AEStronglyMeasurable` and essentially bounded) and satisfies
`0 ≤ ∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ` (in the complex order: zero imaginary part
and nonnegative real part) for every compactly supported continuous function `φ ∈ C_c(G, ℂ)`.
Canonical carrier: `PaperLib.MeasureTheory.IsIntegrallyPositiveType`. -/
abbrev IsIntegrallyPositiveType (μ : Measure G) (f : G → ℂ) : Prop :=
  PaperLib.MeasureTheory.IsIntegrallyPositiveType μ f

/-- Definitional characterization of `MeasureTheory.IsIntegrallyPositiveType`. -/
theorem isIntegrallyPositiveType_iff (μ : Measure G) (f : G → ℂ) :
    IsIntegrallyPositiveType μ f ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        ∀ φ : C_c(G, ℂ),
          (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).im = 0 ∧
            0 ≤ (∫ y, ∫ x, star (φ y) * φ x * f (y⁻¹ * x) ∂μ ∂μ).re :=
  PaperLib.MeasureTheory.isIntegrallyPositiveType_iff μ f

/-- Equivalence between the double-integral form of `MeasureTheory.IsIntegrallyPositiveType`
and the `L¹`-involution convolution form `0 ≤ ∫ x, (φ* ⋆ φ) x * f x ∂μ` where
`φ*(y) = (Measure.modularCharacter y : ℝ) • star (φ y⁻¹)` (recall Mathlib's `modularCharacter y`
equals the reciprocal modular function `Δ_G(y⁻¹)`). -/
theorem isIntegrallyPositiveType_iff_involution_conv
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (f : G → ℂ) :
    IsIntegrallyPositiveType μ f ↔
      AEStronglyMeasurable f μ ∧ (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) ∧
        ∀ φ : C_c(G, ℂ),
          let I := ∫ x,
            (∫ y, ((Measure.modularCharacter y : ℝ) : ℂ) * star (φ y⁻¹) * φ (y⁻¹ * x) ∂μ) *
              f x ∂μ
          I.im = 0 ∧ 0 ≤ I.re :=
  PaperLib.MeasureTheory.isIntegrallyPositiveType_iff_involution_conv μ f

/-- **Integrally positive definite `L∞` functions agree locally almost everywhere with a
continuous function of positive type** (Folland, Proposition 3.35, local version without
`σ`-compactness). -/
theorem IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_restrict_eq
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : IsIntegrallyPositiveType μ f) :
    ∃ φ : G → ℂ, Continuous φ ∧ Group.IsPositiveType φ ∧
      (∀ C : ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ x : G, ‖φ x‖ ≤ max C 0) ∧
      (∀ s : Set G, SigmaFinite (μ.restrict s) → f =ᵐ[μ.restrict s] φ) :=
  PaperLib.MeasureTheory.IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_restrict_eq
    hf

/-- **Integrally positive definite `L∞` functions on `σ`-compact LCH groups** agree `μ`-almost
everywhere with a bounded continuous function of positive type (Folland, Proposition 3.35). -/
theorem IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_eq
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    [SigmaCompactSpace G] {f : G → ℂ} (hf : IsIntegrallyPositiveType μ f) :
    ∃ φ : G → ℂ, Continuous φ ∧ Group.IsPositiveType φ ∧
      (∀ C : ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ C) → ∀ x : G, ‖φ x‖ ≤ max C 0) ∧
      f =ᵐ[μ] φ :=
  PaperLib.MeasureTheory.IsIntegrallyPositiveType.exists_continuous_isPositiveType_ae_eq hf

/-- **Real-valued integrally positive definite `L∞` functions on `σ`-compact LCH groups** agree
`μ`-almost everywhere with a bounded continuous real-valued function of positive type. -/
theorem IsIntegrallyPositiveType.exists_continuous_real_isPositiveType_ae_eq
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    [SigmaCompactSpace G] {f : G → ℝ}
    (hf : IsIntegrallyPositiveType μ (fun x ↦ (f x : ℂ))) :
    ∃ φ : G → ℝ, Continuous φ ∧ Group.IsPositiveType (fun x ↦ (φ x : ℂ)) ∧
      (∀ C : ℝ, (∀ᵐ x ∂μ, |f x| ≤ C) → ∀ x : G, |φ x| ≤ max C 0) ∧
      f =ᵐ[μ] φ :=
  PaperLib.MeasureTheory.IsIntegrallyPositiveType.exists_continuous_real_isPositiveType_ae_eq hf

end IntegrallyPositiveDefinite

end MeasureTheory
