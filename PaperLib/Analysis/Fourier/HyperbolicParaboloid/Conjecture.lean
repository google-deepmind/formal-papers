/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Basic
public import Mathlib.Analysis.Fourier.LpSpace

import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Hyperbolic Paraboloid Fourier Extension Operator, Restriction Conjecture, and Base Cases

On `EuclideanSpace ℝ (Fin (m + 1))` (ambient dimension `d = m + 1`), the oscillatory Fourier
extension operator associated to a sign-vector hyperbolic paraboloid `Q_v(ξ') = ∑ i, v_i ξ'_i^2`
over a frequency domain `U ⊆ EuclideanSpace ℝ (Fin m)` is

`hpExtOn U v f x = ∫ ξ' in U, 𝐞 ⟪x, hpLift v ξ'⟫ • f ξ'`,

with canonical unit-cube specialization `hpExt v f = hpExtOn (hpUnitCube m) v f`.

Following the `RiemannHypothesis` `Prop`-predicate pattern under standard Lean axioms, we define
the object-wise extension bound predicate `MeasureTheory.IsHpExtensionBoundOn`, its unit-cube case
`MeasureTheory.IsHpExtensionBound`, and the open **Hyperbolic Paraboloid Restriction Conjecture**
(`MeasureTheory.HyperbolicParaboloidRestrictionConjectureFor`,
`MeasureTheory.HyperbolicParaboloidRestrictionConjectureAt`,
`MeasureTheory.HyperbolicParaboloidRestrictionConjecture`), asserting that for `1 ≤ m`,
`IsSignVec v`, and `2 + 2 / m < p`, `IsHpExtensionBound m v p p` holds.

We prove four unconditional families of results under standard Lean axioms corresponding to
:
* the `(1, ∞)` and `(∞, ∞)` endpoint bounds (`isHpExtensionBoundOn_one_top`,
  `isHpExtensionBound_one_top`, `isHpExtensionBound_top_top`);
* Riesz–Thorin interpolation from `(1, ∞)` with explicit constant `M₁ ^ θ`
  (`eLpNorm_hpExtOn_le_rpow_of_interp_one_top`, `isHpExtensionBoundOn_interp_one_top`,
  `isHpExtensionBound_interp_one_top`);
* sign negation invariance `v ↦ -v` (`eLpNorm_hpExtOn_neg`, `isHpExtensionBound_neg_iff`) via
  spatial reflection `(x', t) ↦ (x', -t)`, and parameter-cube translation invariance `U ↦ a +ᵥ U`
  (`eLpNorm_hpExtOn_vadd`, `isHpExtensionBoundOn_vadd_iff`) via the unimodular shear
  `(x', t) ↦ (x' + t • ∇Q_v(a), t)`;
* unconditional failure at `(p, q) = (2, 2)` (`not_memLp_hpExt_one_two`,
  `not_isHpExtensionBound_two_two`) via time-slice Plancherel (`eLpNorm_hpExt_hpSnoc_two`) and
  Tonelli integration in the last coordinate, together with concrete positive, negative, and
  non-vacuity witnesses.

## Main declarations

* `MeasureTheory.hpExtOn`, `MeasureTheory.hpExt`: hyperbolic paraboloid extension operators.
* `MeasureTheory.hpExtOn_hpSnoc`, `MeasureTheory.hpExt_hpSnoc`: time-slice inverse Fourier
  representations.
* `MeasureTheory.IsHpExtensionBoundOn`, `MeasureTheory.IsHpExtensionBound`: `L^p → L^q` extension
  estimate predicates.
* `MeasureTheory.HyperbolicParaboloidRestrictionConjectureFor`,
  `MeasureTheory.HyperbolicParaboloidRestrictionConjectureAt`,
  `MeasureTheory.HyperbolicParaboloidRestrictionConjecture`: canonical open conjecture predicates.
* `MeasureTheory.isHpExtensionBoundOn_one_top`, `MeasureTheory.isHpExtensionBound_one_top`,
  `MeasureTheory.isHpExtensionBound_top_top`: unconditional `(1, ∞)` and `(∞, ∞)` bounds.
* `MeasureTheory.eLpNorm_hpExtOn_le_rpow_of_interp_one_top`,
  `MeasureTheory.isHpExtensionBoundOn_interp_one_top`,
  `MeasureTheory.isHpExtensionBound_interp_one_top`: Riesz–Thorin convexity from `(1, ∞)`.
* `MeasureTheory.eLpNorm_hpExtOn_neg`, `MeasureTheory.isHpExtensionBound_neg_iff`,
  `MeasureTheory.eLpNorm_hpExtOn_vadd`, `MeasureTheory.isHpExtensionBoundOn_vadd_iff`:
  sign-negation and parameter-translation invariances.
* `MeasureTheory.eLpNorm_hpExt_hpSnoc_two`, `MeasureTheory.not_memLp_hpExt_one_two`,
  `MeasureTheory.not_isHpExtensionBound_two_two`: time-slice Plancherel identity and `(2, 2)`
  failure.
* `MeasureTheory.hyperbolicParaboloidRestrictionConjectureFor_zero`,
  `MeasureTheory.not_isHpExtensionBound_two_two_saddle`,
  `MeasureTheory.isHpExtensionBound_one_top_saddle`, `MeasureTheory.hpExt_saddle_one_zero`:
  positive, negative, and non-vacuity witnesses.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise

namespace MeasureTheory

/-! ### Oscillatory hyperbolic paraboloid extension operator -/

section Operator

/-- **The hyperbolic paraboloid Fourier extension operator** over a frequency subset
`U ⊆ EuclideanSpace ℝ (Fin m)` associated to signature vector `v : Fin m → ℝ`:
`hpExtOn U v f x = ∫ ξ' in U, 𝐞 ⟪x, hpLift v ξ'⟫ • f ξ'`. -/
def hpExtOn {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℂ :=
  ∫ ξ' in U, Real.fourierChar ⟪x, hpLift v ξ'⟫ • f ξ'

theorem hpExtOn_def {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U v f x = ∫ ξ' in U, Real.fourierChar ⟪x, hpLift v ξ'⟫ • f ξ' :=
  rfl

/-- **The hyperbolic paraboloid Fourier extension operator** on the unit cube `hpUnitCube m`:
`hpExt v f x = hpExtOn (hpUnitCube m) v f x`. -/
def hpExt {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℂ :=
  hpExtOn (hpUnitCube m) v f x

theorem hpExt_def {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt v f x = hpExtOn (hpUnitCube m) v f x :=
  rfl

theorem hpExt_eq {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    hpExt v f = hpExtOn (hpUnitCube m) v f :=
  rfl

@[simp, grind =]
theorem hpExtOn_empty {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn ∅ v f x = 0 := by
  simp [hpExtOn]

@[simp, grind =]
theorem hpExtOn_zero {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U v (0 : EuclideanSpace ℝ (Fin m) → ℂ) x = 0 := by
  simp [hpExtOn]

@[simp, grind =]
theorem hpExt_zero {m : ℕ} (v : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt v (0 : EuclideanSpace ℝ (Fin m) → ℂ) x = 0 := by
  simp [hpExt]

@[simp, grind =]
theorem hpExtOn_smul {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ) (c : ℂ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U v (c • f) x = c • hpExtOn U v f x := by
  simp only [hpExtOn, Pi.smul_apply, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ' ↦ ?_)
  ring

@[simp, grind =]
theorem hpExt_smul {m : ℕ} (v : Fin m → ℝ) (c : ℂ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt v (c • f) x = c • hpExt v f x :=
  hpExtOn_smul (hpUnitCube m) v c f x

private theorem integrableOn_hpExtIntegrand {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (v : Fin m → ℝ) {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : IntegrableOn f U volume)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    IntegrableOn (fun ξ' ↦ Real.fourierChar ⟪x, hpLift v ξ'⟫ • f ξ') U volume := by
  have hcont : Continuous fun ξ' ↦ (Real.fourierChar ⟪x, hpLift v ξ'⟫ : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner (continuous_hpLift v)))
  refine hf.norm.mono' ?_ (ae_of_all _ fun ξ' ↦ by simp [Circle.norm_smul])
  have hmul : AEStronglyMeasurable
      (fun ξ' ↦ (Real.fourierChar ⟪x, hpLift v ξ'⟫ : ℂ) * f ξ') (volume.restrict U) :=
    hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  simpa only [Circle.smul_def, smul_eq_mul] using hmul

theorem hpExtOn_add {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (v : Fin m → ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf₁ : IntegrableOn f₁ U volume) (hf₂ : IntegrableOn f₂ U volume)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U v (f₁ + f₂) x = hpExtOn U v f₁ x + hpExtOn U v f₂ x := by
  simp only [hpExtOn, Pi.add_apply, smul_add]
  exact integral_add (integrableOn_hpExtIntegrand v hf₁ x)
    (integrableOn_hpExtIntegrand v hf₂ x)

theorem hpExtOn_sub {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (v : Fin m → ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf₁ : IntegrableOn f₁ U volume) (hf₂ : IntegrableOn f₂ U volume)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U v (f₁ - f₂) x = hpExtOn U v f₁ x - hpExtOn U v f₂ x := by
  simp only [hpExtOn, Pi.sub_apply, smul_sub]
  exact integral_sub (integrableOn_hpExtIntegrand v hf₁ x)
    (integrableOn_hpExtIntegrand v hf₂ x)

theorem hpExt_add {m : ℕ} (v : Fin m → ℝ) {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf₁ : IntegrableOn f₁ (hpUnitCube m) volume)
    (hf₂ : IntegrableOn f₂ (hpUnitCube m) volume)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt v (f₁ + f₂) x = hpExt v f₁ x + hpExt v f₂ x :=
  hpExtOn_add v hf₁ hf₂ x

theorem hpExt_sub {m : ℕ} (v : Fin m → ℝ) {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf₁ : IntegrableOn f₁ (hpUnitCube m) volume)
    (hf₂ : IntegrableOn f₂ (hpUnitCube m) volume)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt v (f₁ - f₂) x = hpExt v f₁ x - hpExt v f₂ x :=
  hpExtOn_sub v hf₁ hf₂ x

theorem hpExtOn_congr_ae {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (v : Fin m → ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℂ} (h : f₁ =ᵐ[volume.restrict U] f₂)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U v f₁ x = hpExtOn U v f₂ x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ' hξ'
  rw [hξ']

theorem hpExt_congr_ae {m : ℕ} (v : Fin m → ℝ) {f₁ f₂ : EuclideanSpace ℝ (Fin m) → ℂ}
    (h : f₁ =ᵐ[volume.restrict (hpUnitCube m)] f₂) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt v f₁ x = hpExt v f₂ x :=
  hpExtOn_congr_ae v h x

/-- For `f` integrable on `U`, `hpExtOn U v f` is continuous on `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem continuous_hpExtOn {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (v : Fin m → ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : IntegrableOn f U volume) :
    Continuous (hpExtOn U v f) := by
  refine continuous_of_dominated
    (F := fun x ξ' ↦ Real.fourierChar ⟪x, hpLift v ξ'⟫ • f ξ') (bound := fun ξ' ↦ ‖f ξ'‖)
    (fun x ↦ (integrableOn_hpExtIntegrand v hf x).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp [Circle.norm_smul]) hf.norm ?_
  refine ae_of_all _ fun ξ' ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (Real.fourierChar ⟪x, hpLift v ξ'⟫ : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))
  simp only [Circle.smul_def, smul_eq_mul]
  exact hcont.mul continuous_const

/-- For `f` integrable on `hpUnitCube m`, `hpExt v f` is continuous. -/
theorem continuous_hpExt {m : ℕ} (v : Fin m → ℝ) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : IntegrableOn f (hpUnitCube m) volume) :
    Continuous (hpExt v f) :=
  continuous_hpExtOn v hf

/-- Time-slice representation of `hpExtOn`: on a measurable set `U`, `hpExtOn U v f (hpSnoc x' t)`
equals the inverse Fourier transform `𝓕⁻` of `U.indicator (fun ξ' ↦ 𝐞 (t * Q_v(ξ')) • f ξ')`. -/
theorem hpExtOn_hpSnoc {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : MeasurableSet U)
    (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpExtOn U v f (hpSnoc x' t) =
      𝓕⁻ (U.indicator fun ξ' ↦ Real.fourierChar (t * hpQuadForm v ξ') • f ξ') x' := by
  rw [hpExtOn_def, Real.fourierInv_eq, ← integral_indicator hU]
  refine integral_congr_ae (ae_of_all _ fun ξ' ↦ ?_)
  by_cases hξ' : ξ' ∈ U
  · simp only [Set.indicator_of_mem hξ', hpLift_def, inner_hpSnoc, real_inner_comm x' ξ',
      Real.fourierChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul]
    ring
  · simp [hξ']

/-- Time-slice representation of `hpExt`: `hpExt v f (hpSnoc x' t)` equals the inverse Fourier
transform `𝓕⁻` of the `hpUnitCube m`-truncated modulated profile. -/
@[simp, grind =]
theorem hpExt_hpSnoc {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hpExt v f (hpSnoc x' t) =
      𝓕⁻ ((hpUnitCube m).indicator fun ξ' ↦ Real.fourierChar (t * hpQuadForm v ξ') • f ξ') x' :=
  hpExtOn_hpSnoc (measurableSet_hpUnitCube m) v f x' t

/-- Pointwise `L¹(U) → L^∞` bound for `hpExtOn`. -/
theorem norm_hpExtOn_le {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖hpExtOn U v f x‖ ≤ ∫ ξ' in U, ‖f ξ'‖ := by
  calc ‖hpExtOn U v f x‖
      ≤ ∫ ξ' in U, ‖Real.fourierChar ⟪x, hpLift v ξ'⟫ • f ξ'‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ' in U, ‖f ξ'‖ := by simp [Circle.norm_smul]

/-- Pointwise `L¹([0, 1]^m) → L^∞` bound for `hpExt`. -/
theorem norm_hpExt_le {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖hpExt v f x‖ ≤ ∫ ξ' in hpUnitCube m, ‖f ξ'‖ :=
  norm_hpExtOn_le (hpUnitCube m) v f x

/-- **`L¹(U) → L^∞` contraction bound for `hpExtOn`.** -/
theorem eLpNorm_hpExtOn_top_le {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (v : Fin m → ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : IntegrableOn f U volume) :
    eLpNorm (hpExtOn U v f) ∞ volume ≤ eLpNorm f 1 (volume.restrict U) := by
  have h1 : ENNReal.ofReal (∫ ξ' in U, ‖f ξ'‖) = eLpNorm f 1 (volume.restrict U) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf]
  rw [eLpNorm_exponent_top (continuous_hpExtOn v hf).aestronglyMeasurable, ← h1]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ norm_hpExtOn_le U v f x)

/-- **`L¹([0, 1]^m) → L^∞` contraction bound for `hpExt`.** -/
theorem eLpNorm_hpExt_top_le {m : ℕ} (v : Fin m → ℝ) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : IntegrableOn f (hpUnitCube m) volume) :
    eLpNorm (hpExt v f) ∞ volume ≤ eLpNorm f 1 (volume.restrict (hpUnitCube m)) :=
  eLpNorm_hpExtOn_top_le v hf

end Operator

/-! ### Canonical hyperbolic paraboloid extension bound and restriction conjecture -/

section Conjecture

/-- **Object-wise hyperbolic paraboloid Fourier extension bound** on `U ⊆ EuclideanSpace ℝ (Fin m)`
from `L^p(U)` to `L^q(ℝ^{m + 1})`: there exists `C : ℝ≥0` such that every `f` integrable on `U`
satisfies `eLpNorm (hpExtOn U v f) q volume ≤ C * eLpNorm f p (volume.restrict U)`. -/
def IsHpExtensionBoundOn {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn f U volume →
    eLpNorm (hpExtOn U v f) q volume ≤ (C : ℝ≥0∞) * eLpNorm f p (volume.restrict U)

theorem isHpExtensionBoundOn_def {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (p q : ℝ≥0∞) :
    IsHpExtensionBoundOn U v p q =
      (∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn f U volume →
        eLpNorm (hpExtOn U v f) q volume ≤ (C : ℝ≥0∞) * eLpNorm f p (volume.restrict U)) :=
  rfl

@[grind =]
theorem isHpExtensionBoundOn_iff {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (p q : ℝ≥0∞) :
    IsHpExtensionBoundOn U v p q ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn f U volume →
        eLpNorm (hpExtOn U v f) q volume ≤ (C : ℝ≥0∞) * eLpNorm f p (volume.restrict U) :=
  Iff.rfl

/-- **Hyperbolic paraboloid Fourier extension bound on the unit cube `hpUnitCube m`.** -/
def IsHpExtensionBound (m : ℕ) (v : Fin m → ℝ) (p q : ℝ≥0∞) : Prop :=
  IsHpExtensionBoundOn (hpUnitCube m) v p q

theorem isHpExtensionBound_def (m : ℕ) (v : Fin m → ℝ) (p q : ℝ≥0∞) :
    IsHpExtensionBound m v p q = IsHpExtensionBoundOn (hpUnitCube m) v p q :=
  rfl

@[grind =]
theorem isHpExtensionBound_iff (m : ℕ) (v : Fin m → ℝ) (p q : ℝ≥0∞) :
    IsHpExtensionBound m v p q ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn f (hpUnitCube m) volume →
        eLpNorm (hpExt v f) q volume ≤
          (C : ℝ≥0∞) * eLpNorm f p (volume.restrict (hpUnitCube m)) :=
  Iff.rfl

/-- On a finite-measure set `U` and for `1 ≤ p`, `IsHpExtensionBoundOn U v p q` is equivalent to
quantifying over all `f` with `MemLp f p (volume.restrict U)`. -/
theorem isHpExtensionBoundOn_iff_memLp_of_measure_lt_top {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hUfin : volume U < ∞) (v : Fin m → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (q : ℝ≥0∞) :
    IsHpExtensionBoundOn U v p q ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, MemLp f p (volume.restrict U) →
        eLpNorm (hpExtOn U v f) q volume ≤ (C : ℝ≥0∞) * eLpNorm f p (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hUfin]⟩
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun f hf ↦ ?_⟩
    exact hC f (memLp_one_iff_integrable.1 (hf.mono_exponent hp))
  · rintro ⟨C, hC⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨0, fun f hf1 ↦ by
        simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
        exact eLpNorm_exponent_zero (continuous_hpExtOn v hf1).aestronglyMeasurable⟩
    refine ⟨max C 1, fun f hf1 ↦ ?_⟩
    by_cases hfp : MemLp f p (volume.restrict U)
    · refine (hC f hfp).trans ?_
      gcongr
      exact_mod_cast le_max_left C 1
    · have htop : eLpNorm f p (volume.restrict U) = ∞ := by
        simpa [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne'] using hfp
      have hpos : ((max C 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans_le (le_max_right C 1)).ne'
      rw [htop, ENNReal.mul_top hpos]
      exact le_top

/-- On a bounded set `U` and for `1 ≤ p`, `IsHpExtensionBoundOn U v p q` is equivalent to
quantifying over `MemLp f p (volume.restrict U)`. -/
theorem isHpExtensionBoundOn_iff_memLp {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hUb : Bornology.IsBounded U) (v : Fin m → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (q : ℝ≥0∞) :
    IsHpExtensionBoundOn U v p q ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, MemLp f p (volume.restrict U) →
        eLpNorm (hpExtOn U v f) q volume ≤ (C : ℝ≥0∞) * eLpNorm f p (volume.restrict U) :=
  isHpExtensionBoundOn_iff_memLp_of_measure_lt_top hUb.measure_lt_top v hp q

/-- On `hpUnitCube m` and for `1 ≤ p`, `IsHpExtensionBound m v p q` is equivalent to quantifying
over `MemLp f p (volume.restrict (hpUnitCube m))`. -/
theorem isHpExtensionBound_iff_memLp {m : ℕ} (v : Fin m → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (q : ℝ≥0∞) :
    IsHpExtensionBound m v p q ↔
      ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, MemLp f p (volume.restrict (hpUnitCube m)) →
        eLpNorm (hpExt v f) q volume ≤
          (C : ℝ≥0∞) * eLpNorm f p (volume.restrict (hpUnitCube m)) :=
  isHpExtensionBoundOn_iff_memLp_of_measure_lt_top
    (by rw [volume_hpUnitCube]; exact ENNReal.one_lt_top) v hp q

/-- **Hyperbolic Paraboloid Restriction Conjecture for `(m, v)`**
: if `1 ≤ m` and `IsSignVec v`, then
`IsHpExtensionBound m v p p` holds for every `p > 2 + 2 / m` (i.e. `p > 2d / (d - 1)` in ambient
dimension `d = m + 1`). -/
def HyperbolicParaboloidRestrictionConjectureFor (m : ℕ) (v : Fin m → ℝ) : Prop :=
  1 ≤ m → IsSignVec v → ∀ p : ℝ≥0∞, 2 + (2 : ℝ≥0∞) / m < p → IsHpExtensionBound m v p p

theorem hyperbolicParaboloidRestrictionConjectureFor_def (m : ℕ) (v : Fin m → ℝ) :
    HyperbolicParaboloidRestrictionConjectureFor m v =
      (1 ≤ m → IsSignVec v → ∀ p : ℝ≥0∞, 2 + (2 : ℝ≥0∞) / m < p →
        IsHpExtensionBound m v p p) :=
  rfl

@[grind =]
theorem hyperbolicParaboloidRestrictionConjectureFor_iff (m : ℕ) (v : Fin m → ℝ) :
    HyperbolicParaboloidRestrictionConjectureFor m v ↔
      (1 ≤ m → IsSignVec v → ∀ p : ℝ≥0∞, 2 + (2 : ℝ≥0∞) / m < p →
        IsHpExtensionBound m v p p) :=
  Iff.rfl

/-- **Hyperbolic Paraboloid Restriction Conjecture in dimension `m`** (`d = m + 1`). -/
def HyperbolicParaboloidRestrictionConjectureAt (m : ℕ) : Prop :=
  ∀ v : Fin m → ℝ, HyperbolicParaboloidRestrictionConjectureFor m v

theorem hyperbolicParaboloidRestrictionConjectureAt_def (m : ℕ) :
    HyperbolicParaboloidRestrictionConjectureAt m =
      (∀ v : Fin m → ℝ, HyperbolicParaboloidRestrictionConjectureFor m v) :=
  rfl

@[grind =]
theorem hyperbolicParaboloidRestrictionConjectureAt_iff (m : ℕ) :
    HyperbolicParaboloidRestrictionConjectureAt m ↔
      (∀ v : Fin m → ℝ, HyperbolicParaboloidRestrictionConjectureFor m v) :=
  Iff.rfl

/-- **The Hyperbolic Paraboloid Restriction Conjecture** across all dimensions `m` and sign
vectors `v`. -/
def HyperbolicParaboloidRestrictionConjecture : Prop :=
  ∀ m : ℕ, HyperbolicParaboloidRestrictionConjectureAt m

theorem hyperbolicParaboloidRestrictionConjecture_def :
    HyperbolicParaboloidRestrictionConjecture =
      (∀ m : ℕ, HyperbolicParaboloidRestrictionConjectureAt m) :=
  rfl

@[grind =]
theorem hyperbolicParaboloidRestrictionConjecture_iff :
    HyperbolicParaboloidRestrictionConjecture ↔
      (∀ m : ℕ, HyperbolicParaboloidRestrictionConjectureAt m) :=
  Iff.rfl

end Conjecture

/-! ### Endpoints `(1, ∞)`, `(∞, ∞)` and Riesz–Thorin interpolation -/

section EndpointsAndInterpolation

/-- **Unconditional `(1, ∞)` endpoint (`(a)`):**
`IsHpExtensionBoundOn U v 1 ∞` holds for every set `U` and vector `v`, with constant `1`. -/
theorem isHpExtensionBoundOn_one_top {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (v : Fin m → ℝ) :
    IsHpExtensionBoundOn U v 1 ∞ :=
  ⟨1, fun _ hf ↦ by simpa using eLpNorm_hpExtOn_top_le v hf⟩

/-- **Unconditional `(1, ∞)` endpoint on `hpUnitCube m`.** -/
theorem isHpExtensionBound_one_top (m : ℕ) (v : Fin m → ℝ) :
    IsHpExtensionBound m v 1 ∞ :=
  isHpExtensionBoundOn_one_top (hpUnitCube m) v

/-- **Unconditional `(∞, ∞)` endpoint (`(a)`):**
`IsHpExtensionBound m v ∞ ∞` holds for all `m` and `v`, with constant `1` since
`volume (hpUnitCube m) = 1`. -/
theorem isHpExtensionBound_top_top (m : ℕ) (v : Fin m → ℝ) :
    IsHpExtensionBound m v ∞ ∞ := by
  refine ⟨1, fun f hf ↦ ?_⟩
  have : IsProbabilityMeasure (volume.restrict (hpUnitCube m)) := ⟨by simp [volume_hpUnitCube]⟩
  calc eLpNorm (hpExt v f) ∞ volume
      ≤ eLpNorm f 1 (volume.restrict (hpUnitCube m)) := eLpNorm_hpExt_top_le v hf
    _ ≤ eLpNorm f ∞ (volume.restrict (hpUnitCube m)) := eLpNorm_le_eLpNorm_of_exponent_le le_top
    _ = ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f ∞ (volume.restrict (hpUnitCube m)) := by simp

/-- Real-exponent characterization of `HyperbolicParaboloidRestrictionConjectureFor`: since `(∞, ∞)`
holds unconditionally, quantifying over `p : ℝ≥0∞` with `2 + 2 / m < p` is equivalent to
quantifying over finite real `p > 2 + 2 / m`. -/
theorem hyperbolicParaboloidRestrictionConjectureFor_iff_real (m : ℕ) (v : Fin m → ℝ) :
    HyperbolicParaboloidRestrictionConjectureFor m v ↔
      (1 ≤ m → IsSignVec v → ∀ p : ℝ, 2 + 2 / (m : ℝ) < p →
        IsHpExtensionBound m v (ENNReal.ofReal p) (ENNReal.ofReal p)) := by
  constructor
  · intro h hm hv p hp
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hthr : (2 : ℝ≥0∞) + (2 : ℝ≥0∞) / m = ENNReal.ofReal (2 + 2 / (m : ℝ)) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast m,
        ← ENNReal.ofReal_div_of_pos hm0, ← ENNReal.ofReal_add zero_le_two (by positivity)]
    have hp_pos : 0 < p := lt_trans (by positivity) hp
    rw [hyperbolicParaboloidRestrictionConjectureFor_def] at h
    refine h hm hv (ENNReal.ofReal p) ?_
    rw [hthr, ENNReal.ofReal_lt_ofReal_iff hp_pos]
    exact hp
  · intro h hm hv p hp
    rcases eq_or_ne p ∞ with rfl | hptop
    · exact isHpExtensionBound_top_top m v
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hthr : (2 : ℝ≥0∞) + (2 : ℝ≥0∞) / m = ENNReal.ofReal (2 + 2 / (m : ℝ)) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast m,
        ← ENNReal.ofReal_div_of_pos hm0, ← ENNReal.ofReal_add zero_le_two (by positivity)]
    have hp0 : p ≠ 0 := (lt_of_le_of_lt zero_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [hthr, ← ENNReal.ofReal_toReal hptop, ENNReal.ofReal_lt_ofReal_iff hp_pos] at hp
    simpa [ENNReal.ofReal_toReal hptop] using h hm hv p.toReal hp

private theorem integrableOn_simpleFunc_of_measure_lt_top {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hUfin : volume U < ∞)
    (s : SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ) :
    IntegrableOn s U volume := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hUfin]⟩
  exact memLp_one_iff_integrable.1 ((s.memLp_top (volume.restrict U)).mono_exponent le_top)

/-- On a finite-measure set `U`, `hpExtOn U v` defines a `ℂ`-linear map from simple functions to
almost-everywhere classes on `EuclideanSpace ℝ (Fin (m + 1))`. -/
private def hpExtOnSimpleLM {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (hUfin : volume U < ∞)
    (v : Fin m → ℝ) :
    SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ →ₗ[ℂ]
      (EuclideanSpace ℝ (Fin (m + 1)) →ₘ[volume] ℂ) where
  toFun s :=
    AEEqFun.mk (hpExtOn U v s)
      (continuous_hpExtOn v
        (integrableOn_simpleFunc_of_measure_lt_top U hUfin s)).aestronglyMeasurable
  map_add' s₁ s₂ := by
    apply AEEqFun.ext
    have hs₁ := integrableOn_simpleFunc_of_measure_lt_top U hUfin s₁
    have hs₂ := integrableOn_simpleFunc_of_measure_lt_top U hUfin s₂
    have hs12 : (⇑(s₁ + s₂) : EuclideanSpace ℝ (Fin m) → ℂ) = ⇑s₁ + ⇑s₂ := rfl
    filter_upwards [AEEqFun.coeFn_mk (hpExtOn U v ⇑(s₁ + s₂)) _,
      AEEqFun.coeFn_add
        (AEEqFun.mk (hpExtOn U v s₁) (continuous_hpExtOn v hs₁).aestronglyMeasurable)
        (AEEqFun.mk (hpExtOn U v s₂) (continuous_hpExtOn v hs₂).aestronglyMeasurable),
      AEEqFun.coeFn_mk (hpExtOn U v ⇑s₁) _,
      AEEqFun.coeFn_mk (hpExtOn U v ⇑s₂) _] with x h1 h2 h3 h4
    change _ = _ at h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, hs12]
    exact hpExtOn_add v hs₁ hs₂ x
  map_smul' c s := by
    apply AEEqFun.ext
    have hs := integrableOn_simpleFunc_of_measure_lt_top U hUfin s
    have hcs : (⇑(c • s) : EuclideanSpace ℝ (Fin m) → ℂ) = c • ⇑s := rfl
    filter_upwards [AEEqFun.coeFn_mk (hpExtOn U v ⇑(c • s)) _,
      AEEqFun.coeFn_smul c
        (AEEqFun.mk (hpExtOn U v s) (continuous_hpExtOn v hs).aestronglyMeasurable),
      AEEqFun.coeFn_mk (hpExtOn U v ⇑s) _] with x h1 h2 h3
    change _ = _ at h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hcs]
    exact hpExtOn_smul U v c s x

private theorem tendsto_hpExtOn_approxOn {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (hUfin : volume U < ∞) (v : Fin m → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (hφ_sm : StronglyMeasurable φ) (hφ1 : IntegrableOn φ U volume)
    (htend_1 : Tendsto (fun k ↦ eLpNorm
      (⇑(SimpleFunc.approxOn φ hφ_sm.measurable (Set.range φ ∪ {0}) 0 (by simp) k) - φ)
      1 (volume.restrict U)) atTop (𝓝 0))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Tendsto (fun k ↦ hpExtOn U v
      (SimpleFunc.approxOn φ hφ_sm.measurable (Set.range φ ∪ {0}) 0 (by simp) k) x)
      atTop (𝓝 (hpExtOn U v φ x)) := by
  have := hφ_sm.separableSpace_range_union_singleton (b := 0)
  set s : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ :=
    fun k ↦ SimpleFunc.approxOn φ hφ_sm.measurable (Set.range φ ∪ {0}) 0 (by simp) k
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_real :
      Tendsto (fun k ↦ (eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_1
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_real ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsk1 : IntegrableOn (s k) U volume := integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k)
  rw [dist_eq_norm, ← hpExtOn_sub v hsk1 hφ1 x]
  refine (norm_hpExtOn_le U v _ x).trans_lt ?_
  have hnorm : ∫ ξ' in U, ‖(⇑(s k) - φ) ξ'‖ =
      (eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)).toReal := by
    have hint : IntegrableOn (⇑(s k) - φ) U volume := hsk1.sub hφ1
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [hnorm]
  have hNk := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNk
  exact hNk

/-- **Quantitative Riesz–Thorin interpolation with `(1, ∞)`**
(`(b)`): if `volume U < ∞` and `hpExtOn U v` maps
`L^{p₁}(U) → L^{q₁}(ℝ^{m + 1})` with constant `M₁` (`1 ≤ p₁`, `1 ≤ q₁`), then for every
`θ ∈ (0, 1)` and interpolated pair `1 / p = (1 - θ) + θ / p₁`, `1 / q = θ / q₁`, `hpExtOn U v`
maps `L^p(U) → L^q(ℝ^{m + 1})` with explicit constant `M₁ ^ θ`. -/
theorem eLpNorm_hpExtOn_le_rpow_of_interp_one_top {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hUfin : volume U < ∞) (v : Fin m → ℝ) {p₁ q₁ p q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₁ : ℝ≥0}
    (hM₁ : ∀ f : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn f U volume →
      eLpNorm (hpExtOn U v f) q₁ volume ≤ (M₁ : ℝ≥0∞) * eLpNorm f p₁ (volume.restrict U))
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf1 : IntegrableOn f U volume) :
    eLpNorm (hpExtOn U v f) q volume ≤
      ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm f p (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hUfin]⟩
  let T := hpExtOnSimpleLM U hUfin v
  have hT_top : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ,
      eLpNorm (T s) ∞ volume ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm s 1 (volume.restrict U) := by
    intro s
    have hs := integrableOn_simpleFunc_of_measure_lt_top U hUfin s
    calc eLpNorm (T s) ∞ volume
        = eLpNorm (hpExtOn U v s) ∞ volume := eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm s 1 (volume.restrict U) := by
          simpa using eLpNorm_hpExtOn_top_le v hs
  have hT_one : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ,
      eLpNorm (T s) q₁ volume ≤ (M₁ : ℝ≥0∞) * eLpNorm s p₁ (volume.restrict U) := by
    intro s
    have hs := integrableOn_simpleFunc_of_measure_lt_top U hUfin s
    calc eLpNorm (T s) q₁ volume
        = eLpNorm (hpExtOn U v s) q₁ volume := eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
      _ ≤ (M₁ : ℝ≥0∞) * eLpNorm s p₁ (volume.restrict U) := hM₁ s hs
  have hRT : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ,
      eLpNorm (hpExtOn U v s) q volume ≤
        ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm s p (volume.restrict U) := by
    intro s
    have hbound := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (T := T)
      (μ := volume.restrict U) (ν := volume) le_top hq₁ hθ hp hq hT_top hT_one s
    have hcoe : eLpNorm (T s) q volume = eLpNorm (hpExtOn U v s) q volume :=
      eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
    rw [hcoe, NNReal.one_rpow, one_mul] at hbound
    exact hbound
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq le_rfl hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hptop : p ≠ ∞ := by
    intro htop
    exact ENNReal.one_ne_top ((TauCeti.eq_top_iff_of_inv_eq hθ hp).1 htop).1
  have hfm := hf1.aestronglyMeasurable
  set φ := hfm.mk f
  have hφ_sm : StronglyMeasurable φ := hfm.stronglyMeasurable_mk
  have hφ : Measurable φ := hφ_sm.measurable
  have := hφ_sm.separableSpace_range_union_singleton (b := 0)
  have hfφ : f =ᵐ[volume.restrict U] φ := hfm.ae_eq_mk
  have hφ1 : IntegrableOn φ U volume := hf1.congr_fun_ae hfφ
  have heq_f : hpExtOn U v f = hpExtOn U v φ := by
    ext x
    exact hpExtOn_congr_ae v hfφ x
  set s : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ :=
    fun k ↦ SimpleFunc.approxOn φ hφ (Set.range φ ∪ {0}) 0 (by simp) k
  by_cases hfp : MemLp f p (volume.restrict U)
  · have hφp : MemLp φ p (volume.restrict U) := hfp.ae_eq hfφ
    have hsp : ∀ k, MemLp (s k) p (volume.restrict U) :=
      SimpleFunc.memLp_approxOn_range hφ hφp
    have htend_p : Tendsto (fun k ↦ eLpNorm (⇑(s k) - φ) p (volume.restrict U)) atTop (𝓝 0) :=
      SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hptop hφ hφp.eLpNorm_lt_top
    have htend_1 : Tendsto (fun k ↦ eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)) atTop (𝓝 0) := by
      have hvol_ne_top :
          (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg
          (sub_nonneg.2 (one_div_le_one_div_of_le one_pos
            (by simpa using ENNReal.toReal_mono hptop hp1)))
          (by simpa using hUfin.ne)
      have hmul_zero : Tendsto
          (fun k ↦ eLpNorm (⇑(s k) - φ) p (volume.restrict U) *
            (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal))
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const htend_p (Or.inr hvol_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_zero
        (fun _ ↦ by simp) (fun k ↦ ?_)
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 ((hsp k).sub hφp).aestronglyMeasurable
    have hptwise := tendsto_hpExtOn_approxOn U hUfin v φ hφ_sm hφ1 htend_1
    have hlim_rhs : Tendsto
        (fun k ↦ ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
          (eLpNorm f p (volume.restrict U) + eLpNorm (⇑(s k) - φ) p (volume.restrict U)))
        atTop (𝓝 (((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * (eLpNorm f p (volume.restrict U) + 0))) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add htend_p) (Or.inr ENNReal.coe_ne_top)
    rw [heq_f]
    calc eLpNorm (hpExtOn U v φ) q volume
        ≤ atTop.liminf fun k ↦ eLpNorm (hpExtOn U v (s k)) q volume := by
          refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ ?_) _ ?_ (ae_of_all _ hptwise)
          · exact (continuous_hpExtOn v
              (integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k))).aestronglyMeasurable
          · exact (continuous_hpExtOn v hφ1).aestronglyMeasurable
      _ ≤ atTop.liminf fun k ↦ ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
            (eLpNorm f p (volume.restrict U) + eLpNorm (⇑(s k) - φ) p (volume.restrict U)) := by
          refine liminf_le_liminf (Eventually.of_forall fun k ↦ (hRT (s k)).trans ?_)
          gcongr
          calc eLpNorm (s k) p (volume.restrict U)
              = eLpNorm (φ + (⇑(s k) - φ)) p (volume.restrict U) := by
                congr 1; ext ξ'; simp
            _ ≤ eLpNorm φ p (volume.restrict U) +
                  eLpNorm (⇑(s k) - φ) p (volume.restrict U) := eLpNorm_add_le hp1
            _ = eLpNorm f p (volume.restrict U) +
                  eLpNorm (⇑(s k) - φ) p (volume.restrict U) := by
                rw [eLpNorm_congr_ae hfφ.symm]
      _ = ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm f p (volume.restrict U) := by
          rw [hlim_rhs.liminf_eq, add_zero]
  · have htop : eLpNorm f p (volume.restrict U) = ∞ := by
      simpa [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne'] using hfp
    rcases eq_or_ne (M₁ ^ θ) 0 with hM0 | hM0
    · have h0 : ∀ s₀ : SimpleFunc (EuclideanSpace ℝ (Fin m)) ℂ,
          eLpNorm (hpExtOn U v s₀) q volume = 0 := by
        intro s₀
        have := hRT s₀
        rwa [hM0, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at this
      have htend_1 : Tendsto (fun k ↦ eLpNorm (⇑(s k) - φ) 1 (volume.restrict U)) atTop (𝓝 0) :=
        SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.one_ne_top hφ
          (memLp_one_iff_integrable.2 hφ1).eLpNorm_lt_top
      have hptwise := tendsto_hpExtOn_approxOn U hUfin v φ hφ_sm hφ1 htend_1
      rw [heq_f]
      calc eLpNorm (hpExtOn U v φ) q volume
          ≤ atTop.liminf fun k ↦ eLpNorm (hpExtOn U v (s k)) q volume := by
            refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ ?_) _ ?_ (ae_of_all _ hptwise)
            · exact (continuous_hpExtOn v
                (integrableOn_simpleFunc_of_measure_lt_top U hUfin (s k))).aestronglyMeasurable
            · exact (continuous_hpExtOn v hφ1).aestronglyMeasurable
        _ = 0 := by simp [h0]
        _ ≤ _ := by simp
    · rw [htop, ENNReal.mul_top (by exact_mod_cast hM0)]
      exact le_top

/-- **Riesz–Thorin convexity on finite-measure sets `U`:** interpolating
`IsHpExtensionBoundOn U v p₁ q₁` with the unconditional `(1, ∞)` bound yields
`IsHpExtensionBoundOn U v p q`. -/
theorem isHpExtensionBoundOn_interp_one_top {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hUfin : volume U < ∞) (v : Fin m → ℝ) {p₁ q₁ p q : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (h1 : IsHpExtensionBoundOn U v p₁ q₁) :
    IsHpExtensionBoundOn U v p q := by
  obtain ⟨M₁, hM₁⟩ := h1
  exact ⟨M₁ ^ θ, fun _ hf1 ↦
    eLpNorm_hpExtOn_le_rpow_of_interp_one_top hUfin v hp₁ hq₁ hθ hp hq hM₁ hf1⟩

/-- **Riesz–Thorin convexity on `hpUnitCube m`:** interpolating `IsHpExtensionBound m v p₁ q₁`
with `(1, ∞)` yields `IsHpExtensionBound m v p q`. -/
theorem isHpExtensionBound_interp_one_top {m : ℕ} (v : Fin m → ℝ) {p₁ q₁ p q : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (h1 : IsHpExtensionBound m v p₁ q₁) :
    IsHpExtensionBound m v p q :=
  isHpExtensionBoundOn_interp_one_top (by rw [volume_hpUnitCube]; exact ENNReal.one_lt_top)
    v hp₁ hq₁ hθ hp hq h1

/-- **Conditional off-diagonal corollary (under standard Lean axioms):** under
`HyperbolicParaboloidRestrictionConjectureFor m v`, any diagonal exponent `p₁ > 2 + 2 / m`
interpolates with `(1, ∞)` to yield `IsHpExtensionBound m v p q`. -/
theorem isHpExtensionBound_interp_of_conjecture {m : ℕ} {v : Fin m → ℝ}
    (hConj : HyperbolicParaboloidRestrictionConjectureFor m v) (hm : 1 ≤ m) (hv : IsSignVec v)
    {p₁ p q : ℝ≥0∞} (hp₁_gt : 2 + (2 : ℝ≥0∞) / m < p₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    IsHpExtensionBound m v p q := by
  have hp₁ : 1 ≤ p₁ := le_trans (le_trans one_le_two le_self_add) hp₁_gt.le
  exact isHpExtensionBound_interp_one_top v hp₁ hp₁ hθ hp hq (hConj hm hv p₁ hp₁_gt)

end EndpointsAndInterpolation

/-! ### Sign negation and parameter-cube translation invariances -/

section Symmetries

/-- Spatial reflection `(x', t) ↦ (x', -t)` as a linear isometry equivalence. -/
private def hpLastNeg (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := hpSnoc (hpHorizProj x) (-hpLastCoord x)
  map_add' x y := by
    simp only [map_add, neg_add, hpSnoc_add]
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, ← mul_neg, hpSnoc_smul, RingHom.id_apply]
  invFun x := hpSnoc (hpHorizProj x) (-hpLastCoord x)
  left_inv x := by
    simp only [hpHorizProj_hpSnoc, hpLastCoord_hpSnoc, neg_neg,
      hpSnoc_hpHorizProj_hpLastCoord]
  right_inv x := by
    simp only [hpHorizProj_hpSnoc, hpLastCoord_hpSnoc, neg_neg,
      hpSnoc_hpHorizProj_hpLastCoord]
  norm_map' x := by
    change ‖hpSnoc (hpHorizProj x) (-hpLastCoord x)‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), norm_sq_hpSnoc, neg_sq]
    conv_rhs => rw [← hpSnoc_hpHorizProj_hpLastCoord x, norm_sq_hpSnoc]

/-- Negating the sign vector `v ↦ -v` reflects the last spatial coordinate in `hpExtOn`. -/
theorem hpExtOn_neg_apply {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn U (-v) f x = hpExtOn U v f (hpSnoc (hpHorizProj x) (-hpLastCoord x)) := by
  rw [hpExtOn_def, hpExtOn_def]
  refine integral_congr_ae (ae_of_all _ fun ξ' ↦ ?_)
  have hinner : ⟪x, hpLift (-v) ξ'⟫ = ⟪hpSnoc (hpHorizProj x) (-hpLastCoord x), hpLift v ξ'⟫ := by
    conv_lhs =>
      rw [← hpSnoc_hpHorizProj_hpLastCoord x, hpLift_def, inner_hpSnoc, hpQuadForm_neg_vec]
    rw [hpLift_def, inner_hpSnoc]
    ring
  simp only [hinner]

/-- Negating the sign vector `v ↦ -v` reflects the last spatial coordinate in `hpExt`. -/
theorem hpExt_neg_apply {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExt (-v) f x = hpExt v f (hpSnoc (hpHorizProj x) (-hpLastCoord x)) :=
  hpExtOn_neg_apply (hpUnitCube m) v f x

/-- **Sign negation invariance (`(c)`):**
`‖hpExtOn U (-v) f‖_q = ‖hpExtOn U v f‖_q`. -/
theorem eLpNorm_hpExtOn_neg {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (q : ℝ≥0∞) :
    eLpNorm (hpExtOn U (-v) f) q volume = eLpNorm (hpExtOn U v f) q volume := by
  have heq : hpExtOn U (-v) f = hpExtOn U v f ∘ hpLastNeg m := by
    ext x
    exact hpExtOn_neg_apply U v f x
  rw [heq]
  have hmp : MeasurePreserving (hpLastNeg m) volume volume := (hpLastNeg m).measurePreserving
  have hemb : MeasurableEmbedding (hpLastNeg m) :=
    (hpLastNeg m).toHomeomorph.measurableEmbedding
  rw [← hemb.eLpNorm_map_measure, hmp.map_eq]

/-- **Sign negation invariance on `hpUnitCube m`:** `‖hpExt (-v) f‖_q = ‖hpExt v f‖_q`. -/
theorem eLpNorm_hpExt_neg {m : ℕ} (v : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (q : ℝ≥0∞) :
    eLpNorm (hpExt (-v) f) q volume = eLpNorm (hpExt v f) q volume :=
  eLpNorm_hpExtOn_neg (hpUnitCube m) v f q

theorem isHpExtensionBoundOn_neg_iff {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (p q : ℝ≥0∞) :
    IsHpExtensionBoundOn U (-v) p q ↔ IsHpExtensionBoundOn U v p q := by
  simp only [isHpExtensionBoundOn_def, eLpNorm_hpExtOn_neg]

theorem isHpExtensionBound_neg_iff (m : ℕ) (v : Fin m → ℝ) (p q : ℝ≥0∞) :
    IsHpExtensionBound m (-v) p q ↔ IsHpExtensionBound m v p q :=
  isHpExtensionBoundOn_neg_iff (hpUnitCube m) v p q

theorem isHpExtensionBound_neg {m : ℕ} {v : Fin m → ℝ} {p q : ℝ≥0∞}
    (h : IsHpExtensionBound m v p q) :
    IsHpExtensionBound m (-v) p q :=
  (isHpExtensionBound_neg_iff m v p q).2 h

theorem hyperbolicParaboloidRestrictionConjectureFor_neg_iff (m : ℕ) (v : Fin m → ℝ) :
    HyperbolicParaboloidRestrictionConjectureFor m (-v) ↔
      HyperbolicParaboloidRestrictionConjectureFor m v := by
  have hsign : IsSignVec (-v) ↔ IsSignVec v :=
    ⟨fun h ↦ by simpa using h.neg, IsSignVec.neg⟩
  simp only [hyperbolicParaboloidRestrictionConjectureFor_def, hsign, isHpExtensionBound_neg_iff]

/-- Shear equivalence `(x', t) ↦ (x' + t • ∇Q_v(a), t)` on `EuclideanSpace ℝ (Fin m) × ℝ`. -/
private def hpShearProdEquiv {m : ℕ} (v : Fin m → ℝ) (a : EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun p := (p.1 + p.2 • hpGradQuad v a, p.2)
  invFun p := (p.1 - p.2 • hpGradQuad v a, p.2)
  left_inv p := Prod.ext (by simp) rfl
  right_inv p := Prod.ext (by simp) rfl
  measurable_toFun := (measurable_fst.add (measurable_snd.smul_const _)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (measurable_snd.smul_const _)).prodMk measurable_snd

/-- The shear `(x', t) ↦ (x' + t • ∇Q_v(a), t)` preserves product Lebesgue measure via Tonelli
and horizontal translation invariance. -/
private theorem measurePreserving_hpShearProdEquiv {m : ℕ} (v : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    MeasurePreserving (hpShearProdEquiv v a) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(hpShearProdEquiv v a).measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (hpShearProdEquiv v a).measurable hs]
  have hind : (volume.prod volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ))
      (hpShearProdEquiv v a ⁻¹' s) =
      ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
        s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞) (hpShearProdEquiv v a p)
          ∂(volume.prod volume) := by
    rw [← lintegral_indicator_one (hs.preimage (hpShearProdEquiv v a).measurable)]
    rfl
  have hind_rhs : (volume.prod volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) s =
      ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
        s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞) p ∂(volume.prod volume) :=
    (lintegral_indicator_one hs).symm
  rw [hind, hind_rhs]
  have hmeas1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞) (hpShearProdEquiv v a p))
      (volume.prod volume) :=
    (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
      (hpShearProdEquiv v a).measurable).aemeasurable
  have hmeas2 : AEMeasurable
      (s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞)) (volume.prod volume) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).aemeasurable
  rw [lintegral_prod_symm _ hmeas1, lintegral_prod_symm _ hmeas2]
  refine lintegral_congr fun t ↦ ?_
  exact lintegral_add_right_eq_self
    (fun x' ↦ s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞) (x', t))
    (t • hpGradQuad v a)

/-- Unimodular shear on `EuclideanSpace ℝ (Fin (m + 1))` induced by `hpShearProdEquiv v a`. -/
private def hpShearEquiv {m : ℕ} (v : Fin m → ℝ) (a : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (hpSnocMeasEquiv m).trans ((hpShearProdEquiv v a).trans (hpSnocMeasEquiv m).symm)

private theorem hpShearEquiv_apply {m : ℕ} (v : Fin m → ℝ) (a : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpShearEquiv v a x =
      hpSnoc (hpHorizProj x + hpLastCoord x • hpGradQuad v a) (hpLastCoord x) :=
  rfl

private theorem measurePreserving_hpShearEquiv {m : ℕ} (v : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    MeasurePreserving (hpShearEquiv v a) volume volume :=
  (measurePreserving_hpSnocMeasEquiv m).symm.comp
    ((measurePreserving_hpShearProdEquiv v a).comp (measurePreserving_hpSnocMeasEquiv m))

/-- Pointwise translation formula for `hpExtOn` under `U ↦ a +ᵥ U`: a unimodular character
factors out and the argument undergoes the shear `hpSnoc (x' + t • ∇Q_v(a)) t`. -/
theorem hpExtOn_vadd_apply {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    hpExtOn (a +ᵥ U) v f x =
      Real.fourierChar ⟪x, hpLift v a⟫ •
        hpExtOn U v (fun ζ' ↦ f (a + ζ'))
          (hpSnoc (hpHorizProj x + hpLastCoord x • hpGradQuad v a) (hpLastCoord x)) := by
  have hmp : MeasurePreserving (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ a + ζ') volume volume :=
    measurePreserving_add_left volume a
  have hemb : MeasurableEmbedding (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ a + ζ') :=
    (MeasurableEquiv.addLeft a).measurableEmbedding
  have himg : (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ a + ζ') '' U = a +ᵥ U := by
    ext ξ'
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, eq_comm]
  rw [hpExtOn_def, ← himg, hmp.setIntegral_image_emb hemb, hpExtOn_def]
  change _ = (Real.fourierChar ⟪x, hpLift v a⟫ : ℂ) * ∫ ζ' in U, _
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ' ↦ ?_)
  dsimp only
  have hphase : ⟪x, hpLift v (a + ζ')⟫ =
      ⟪x, hpLift v a⟫ +
        ⟪hpSnoc (hpHorizProj x + hpLastCoord x • hpGradQuad v a) (hpLastCoord x),
          hpLift v ζ'⟫ := by
    calc ⟪x, hpLift v (a + ζ')⟫
        = ⟪hpSnoc (hpHorizProj x) (hpLastCoord x),
            hpSnoc (a + ζ') (hpQuadForm v (a + ζ'))⟫ := by
          rw [hpSnoc_hpHorizProj_hpLastCoord, hpLift_def]
      _ = ⟪hpHorizProj x, a + ζ'⟫ + hpLastCoord x * hpQuadForm v (a + ζ') :=
          inner_hpSnoc _ _ _ _
      _ = ⟪hpHorizProj x, a⟫ + ⟪hpHorizProj x, ζ'⟫ +
            hpLastCoord x * (hpQuadForm v ζ' + hpQuadForm v a + ⟪ζ', hpGradQuad v a⟫) := by
          rw [inner_add_right, add_comm a ζ', hpQuadForm_add_eq]
      _ = (⟪hpHorizProj x, a⟫ + hpLastCoord x * hpQuadForm v a) +
            (⟪hpHorizProj x + hpLastCoord x • hpGradQuad v a, ζ'⟫ +
              hpLastCoord x * hpQuadForm v ζ') := by
          rw [inner_add_left, real_inner_smul_left, real_inner_comm (hpGradQuad v a) ζ']
          ring
      _ = ⟪hpSnoc (hpHorizProj x) (hpLastCoord x), hpSnoc a (hpQuadForm v a)⟫ +
            ⟪hpSnoc (hpHorizProj x + hpLastCoord x • hpGradQuad v a) (hpLastCoord x),
              hpSnoc ζ' (hpQuadForm v ζ')⟫ := by
          rw [inner_hpSnoc, inner_hpSnoc]
      _ = ⟪x, hpLift v a⟫ +
            ⟪hpSnoc (hpHorizProj x + hpLastCoord x • hpGradQuad v a) (hpLastCoord x),
              hpLift v ζ'⟫ := by
          rw [hpSnoc_hpHorizProj_hpLastCoord, hpLift_def, hpLift_def]
  change (Real.fourierChar ⟪x, hpLift v (a + ζ')⟫ : ℂ) * f (a + ζ') =
    (Real.fourierChar ⟪x, hpLift v a⟫ : ℂ) *
      ((Real.fourierChar
        ⟪hpSnoc (hpHorizProj x + hpLastCoord x • hpGradQuad v a) (hpLastCoord x),
          hpLift v ζ'⟫ : ℂ) * f (a + ζ'))
  rw [hphase, Real.fourierChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

/-- **Parameter-cube translation invariance (`(c)`):**
`‖hpExtOn (a +ᵥ U) v f‖_q = ‖hpExtOn U v (fun ζ' ↦ f (a + ζ'))‖_q`. -/
theorem eLpNorm_hpExtOn_vadd {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℂ) (q : ℝ≥0∞) :
    eLpNorm (hpExtOn (a +ᵥ U) v f) q volume =
      eLpNorm (hpExtOn U v fun ζ' ↦ f (a + ζ')) q volume := by
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    hpExtOn U v (fun ζ' ↦ f (a + ζ')) ∘ hpShearEquiv v a
  let c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
    fun x ↦ (Real.fourierChar ⟪x, hpLift v a⟫ : ℂ)
  have hc_cont : Continuous c :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))
  have hc_inv_cont : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (Real.fourierChar (-⟪x, hpLift v a⟫) : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)
  have hpt : ∀ x, hpExtOn (a +ᵥ U) v f x = c x * g x := by
    intro x
    simpa [g, c, hpShearEquiv_apply, Circle.smul_def, smul_eq_mul] using
      hpExtOn_vadd_apply U v a f x
  have hpt_inv : ∀ x, g x = (Real.fourierChar (-⟪x, hpLift v a⟫) : ℂ) *
      hpExtOn (a +ᵥ U) v f x := by
    intro x
    rw [hpt x, ← mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
      neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  have hmeas_iff : AEStronglyMeasurable (hpExtOn (a +ᵥ U) v f) volume ↔
      AEStronglyMeasurable g volume := by
    constructor
    · intro h
      have heq : g = fun x ↦
          (Real.fourierChar (-⟪x, hpLift v a⟫) : ℂ) * hpExtOn (a +ᵥ U) v f x :=
        funext hpt_inv
      rw [heq]
      exact hc_inv_cont.aestronglyMeasurable.mul h
    · intro h
      have heq : hpExtOn (a +ᵥ U) v f = fun x ↦ c x * g x := funext hpt
      rw [heq]
      exact hc_cont.aestronglyMeasurable.mul h
  have heq_norm : eLpNorm (hpExtOn (a +ᵥ U) v f) q volume = eLpNorm g q volume := by
    by_cases hg : AEStronglyMeasurable g volume
    · have hf_meas : AEStronglyMeasurable (hpExtOn (a +ᵥ U) v f) volume := hmeas_iff.2 hg
      refine eLpNorm_congr_eNorm_ae hf_meas hg (ae_of_all _ fun x ↦ ?_)
      rw [hpt x, eNorm_eq_iff_norm_eq]
      simp [c, Circle.norm_coe]
    · have hf_not : ¬ AEStronglyMeasurable (hpExtOn (a +ᵥ U) v f) volume :=
        fun h ↦ hg (hmeas_iff.1 h)
      rw [eLpNorm_of_not_aestronglyMeasurable hf_not, eLpNorm_of_not_aestronglyMeasurable hg]
  rw [heq_norm, ← (hpShearEquiv v a).measurableEmbedding.eLpNorm_map_measure,
    (measurePreserving_hpShearEquiv v a).map_eq]

/-- **Parameter-cube translation invariance of `IsHpExtensionBoundOn`:**
`IsHpExtensionBoundOn (a +ᵥ U) v p q ↔ IsHpExtensionBoundOn U v p q`. -/
theorem isHpExtensionBoundOn_vadd_iff {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (v : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (p q : ℝ≥0∞) :
    IsHpExtensionBoundOn (a +ᵥ U) v p q ↔ IsHpExtensionBoundOn U v p q := by
  have hmp : MeasurePreserving (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ a + ζ')
      (volume.restrict U) (volume.restrict (a +ᵥ U)) := by
    have himg : (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ a + ζ') '' U = a +ᵥ U := by
      ext ξ'
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, eq_comm]
    rw [← himg]
    exact (measurePreserving_add_left volume a).restrict_image_emb
      (MeasurableEquiv.addLeft a).measurableEmbedding U
  have hemb : MeasurableEmbedding (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ a + ζ') :=
    (MeasurableEquiv.addLeft a).measurableEmbedding
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun g hg ↦ ?_⟩
    let f : EuclideanSpace ℝ (Fin m) → ℂ := fun ξ' ↦ g (ξ' - a)
    have hfg : (fun ζ' ↦ f (a + ζ')) = g := by
      ext ζ'; simp [f]
    have hf : IntegrableOn f (a +ᵥ U) volume := by
      rw [IntegrableOn, ← hmp.integrable_comp_emb hemb]
      simpa only [IntegrableOn, Function.comp_def, hfg] using hg
    have h1 := hC f hf
    rw [eLpNorm_hpExtOn_vadd, hfg] at h1
    have h2 : eLpNorm f p (volume.restrict (a +ᵥ U)) = eLpNorm g p (volume.restrict U) := by
      rw [← hmp.map_eq, hemb.eLpNorm_map_measure]
      simp [Function.comp_def, hfg]
    rwa [h2] at h1
  · rintro ⟨C, hC⟩
    refine ⟨C, fun f hf ↦ ?_⟩
    have hg : IntegrableOn (fun ζ' ↦ f (a + ζ')) U volume :=
      (hmp.integrable_comp_emb hemb).mpr hf
    have h1 := hC (fun ζ' ↦ f (a + ζ')) hg
    have h2 : eLpNorm f p (volume.restrict (a +ᵥ U)) =
        eLpNorm (fun ζ' ↦ f (a + ζ')) p (volume.restrict U) := by
      rw [← hmp.map_eq, hemb.eLpNorm_map_measure]
      rfl
    rw [eLpNorm_hpExtOn_vadd, h2]
    exact h1

theorem isHpExtensionBoundOn_vadd {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} {v : Fin m → ℝ}
    (a : EuclideanSpace ℝ (Fin m)) {p q : ℝ≥0∞} (h : IsHpExtensionBoundOn U v p q) :
    IsHpExtensionBoundOn (a +ᵥ U) v p q :=
  (isHpExtensionBoundOn_vadd_iff U v a p q).2 h

end Symmetries

/-! ### Unconditional `(2, 2)` failure via time-slice Plancherel and witnesses -/

section TwoTwoFailureAndWitnesses

/-- **Time-slice Plancherel identity:** for every `f ∈ L²([0, 1]^m)` and every `t : ℝ`,
`‖fun x' ↦ hpExt v f (hpSnoc x' t)‖_{L²(ℝ^m)} = ‖f‖_{L²([0, 1]^m)}`. -/
theorem eLpNorm_hpExt_hpSnoc_two {m : ℕ} (v : Fin m → ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf2 : MemLp f 2 (volume.restrict (hpUnitCube m)))
    (t : ℝ) :
    eLpNorm (fun x' ↦ hpExt v f (hpSnoc x' t)) 2 volume =
      eLpNorm f 2 (volume.restrict (hpUnitCube m)) := by
  have : IsFiniteMeasure (volume.restrict (hpUnitCube m)) :=
    ⟨by simp [volume_hpUnitCube]⟩
  have hf1 : IntegrableOn f (hpUnitCube m) volume :=
    memLp_one_iff_integrable.1 (hf2.mono_exponent one_le_two)
  let g : EuclideanSpace ℝ (Fin m) → ℂ :=
    (hpUnitCube m).indicator fun ξ' ↦ Real.fourierChar (t * hpQuadForm v ξ') • f ξ'
  have hcont : Continuous fun ξ' ↦ (Real.fourierChar (t * hpQuadForm v ξ') : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul (continuous_hpQuadForm v)))
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff (measurableSet_hpUnitCube m)]
    refine hf1.norm.mono' ?_ (ae_of_all _ fun ξ' ↦ by simp [Circle.norm_smul])
    have hmul : AEStronglyMeasurable
        (fun ξ' ↦ (Real.fourierChar (t * hpQuadForm v ξ') : ℂ) * f ξ')
        (volume.restrict (hpUnitCube m)) :=
      hcont.aestronglyMeasurable.mul hf1.aestronglyMeasurable
    simpa only [Circle.smul_def, smul_eq_mul] using hmul
  have hind2 : MemLp ((hpUnitCube m).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_hpUnitCube m).nullMeasurableSet).2 hf2
  have hg2_eq : eLpNorm g 2 volume = eLpNorm f 2 (volume.restrict (hpUnitCube m)) := by
    have hnorm : ∀ ξ', ‖g ξ'‖ₑ = ‖(hpUnitCube m).indicator f ξ'‖ₑ := by
      intro ξ'
      by_cases hξ' : ξ' ∈ hpUnitCube m
      · simp [g, hξ']
      · simp [g, hξ']
    rw [eLpNorm_congr_eNorm_ae hg_int.aestronglyMeasurable hind2.aestronglyMeasurable
      (ae_of_all _ hnorm)]
    exact eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_hpUnitCube m).nullMeasurableSet
  have hg2 : MemLp g 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hg2_eq.symm ▸ hf2.eLpNorm_lt_top)
  have hslice : (fun x' ↦ hpExt v f (hpSnoc x' t)) = 𝓕 g ∘ fun x' ↦ -x' := by
    ext x'
    rw [hpExt_hpSnoc, Function.comp_apply, Real.fourierInv_eq_fourier_neg]
  rw [hslice, eLpNorm_comp_measurePreserving hg_int.continuous_fourier.aestronglyMeasurable
    (Measure.measurePreserving_neg volume), hg_int.eLpNorm_fourier_two_eq hg2, hg2_eq]

/-- Any nonzero `f ∈ L²([0, 1]^m)` produces an extension `hpExt v f ∉ L²(ℝ^{m + 1})`. -/
theorem not_memLp_hpExt_two_of_ne_zero {m : ℕ} (v : Fin m → ℝ)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf2 : MemLp f 2 (volume.restrict (hpUnitCube m)))
    (hf_ne : eLpNorm f 2 (volume.restrict (hpUnitCube m)) ≠ 0) :
    ¬ MemLp (hpExt v f) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (hpUnitCube m)) :=
    ⟨by simp [volume_hpUnitCube]⟩
  have hf1 : IntegrableOn f (hpUnitCube m) volume :=
    memLp_one_iff_integrable.1 (hf2.mono_exponent one_le_two)
  intro hmem
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hmem.eLpNorm_lt_top
  simp only [ENNReal.toReal_ofNat] at hlt
  have heq_mp : (∫⁻ x, ‖hpExt v f x‖ₑ ^ (2 : ℝ) ∂volume) =
      ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
        ‖hpExt v f (hpSnoc p.1 p.2)‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
    have hmp := (measurePreserving_hpSnocMeasEquiv m).symm
    have hemb := (hpSnocMeasEquiv m).symm.measurableEmbedding
    rw [← hmp.map_eq, hemb.lintegral_map]
    rfl
  have hcont_prod : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      hpExt v f (hpSnoc p.1 p.2) :=
    (continuous_hpExt v hf1).comp continuous_hpSnoc
  have hmeas_prod : AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      ‖hpExt v f (hpSnoc p.1 p.2)‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
    (hcont_prod.measurable.eNorm.pow_const 2).aemeasurable
  have hslice_int : ∀ t : ℝ,
      (∫⁻ x', ‖hpExt v f (hpSnoc x' t)‖ₑ ^ (2 : ℝ) ∂volume) =
        eLpNorm f 2 (volume.restrict (hpUnitCube m)) ^ (2 : ℝ) := by
    intro t
    have hslice_eLp := eLpNorm_hpExt_hpSnoc_two v hf2 t
    have hmeas_slice : AEStronglyMeasurable (fun x' ↦ hpExt v f (hpSnoc x' t)) volume :=
      ((continuous_hpExt v hf1).comp
        (continuous_hpSnoc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_slice]
      at hslice_eLp
    simp only [ENNReal.toReal_ofNat, one_div] at hslice_eLp
    calc (∫⁻ x', ‖hpExt v f (hpSnoc x' t)‖ₑ ^ (2 : ℝ) ∂volume)
        = ((∫⁻ x', ‖hpExt v f (hpSnoc x' t)‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      _ = eLpNorm f 2 (volume.restrict (hpUnitCube m)) ^ (2 : ℝ) := by
          rw [hslice_eLp]
  have hpos : eLpNorm f 2 (volume.restrict (hpUnitCube m)) ^ (2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hf_ne) hf2.eLpNorm_lt_top.ne).ne'
  have htop : (∫⁻ x, ‖hpExt v f x‖ₑ ^ (2 : ℝ) ∂volume) = ∞ := by
    rw [heq_mp, lintegral_prod_symm _ hmeas_prod]
    simp_rw [hslice_int]
    rw [lintegral_const, Real.volume_univ, ENNReal.mul_top hpos]
  exact hlt.ne htop

/-- The constant profile `1` on `hpUnitCube m` has `hpExt v (fun _ ↦ 1) ∉ L²(ℝ^{m + 1})`. -/
theorem not_memLp_hpExt_one_two (m : ℕ) (v : Fin m → ℝ) :
    ¬ MemLp (hpExt v fun _ ↦ (1 : ℂ)) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (hpUnitCube m)) :=
    ⟨by simp [volume_hpUnitCube]⟩
  have hf2 : MemLp (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℂ)) 2
      (volume.restrict (hpUnitCube m)) :=
    memLp_const (1 : ℂ)
  have hne : volume.restrict (hpUnitCube m) ≠ 0 := by
    intro h
    have h1 : (volume.restrict (hpUnitCube m)) Set.univ = 0 := by simp [h]
    simp [volume_hpUnitCube] at h1
  have hf_ne : eLpNorm (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℂ)) 2
      (volume.restrict (hpUnitCube m)) ≠ 0 := by
    rw [eLpNorm_const (1 : ℂ) two_ne_zero hne]
    simp [volume_hpUnitCube]
  exact not_memLp_hpExt_two_of_ne_zero v hf2 hf_ne

/-- **Unconditional failure at `(2, 2)` (`(d)`):**
`IsHpExtensionBound m v 2 2` fails for every `m: ℕ` and every `v: Fin m → ℝ`. -/
theorem not_isHpExtensionBound_two_two (m : ℕ) (v : Fin m → ℝ) :
    ¬ IsHpExtensionBound m v 2 2 := by
  rintro ⟨C, hC⟩
  have : IsFiniteMeasure (volume.restrict (hpUnitCube m)) :=
    ⟨by simp [volume_hpUnitCube]⟩
  let f : EuclideanSpace ℝ (Fin m) → ℂ := fun _ ↦ (1 : ℂ)
  have hf2 : MemLp f 2 (volume.restrict (hpUnitCube m)) := memLp_const (1 : ℂ)
  have hf1 : IntegrableOn f (hpUnitCube m) volume :=
    memLp_one_iff_integrable.1 (hf2.mono_exponent one_le_two)
  have hmem : MemLp (hpExt v f) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((hC f hf1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf2.eLpNorm_lt_top))
  exact not_memLp_hpExt_one_two m v hmem

/-- Concrete negative witness at `m = 2`, saddle signature `![1, -1]`, and `(p, q) = (2, 2)`. -/
theorem not_isHpExtensionBound_two_two_saddle :
    ¬ IsHpExtensionBound 2 ![1, -1] 2 2 :=
  not_isHpExtensionBound_two_two 2 ![1, -1]

/-- Base-case witness at `m = 0`: `HyperbolicParaboloidRestrictionConjectureFor 0 v` holds. -/
theorem hyperbolicParaboloidRestrictionConjectureFor_zero (v : Fin 0 → ℝ) :
    HyperbolicParaboloidRestrictionConjectureFor 0 v := by
  intro hm
  omega

/-- Base-case witness at `m = 0`: `HyperbolicParaboloidRestrictionConjectureAt 0` holds. -/
theorem hyperbolicParaboloidRestrictionConjectureAt_zero :
    HyperbolicParaboloidRestrictionConjectureAt 0 :=
  fun v ↦ hyperbolicParaboloidRestrictionConjectureFor_zero v

/-- Concrete positive `(1, ∞)` witness in dimension `3` (`m = 2`) with saddle `![1, -1]`. -/
theorem isHpExtensionBound_one_top_saddle :
    IsHpExtensionBound 2 ![1, -1] 1 ∞ :=
  isHpExtensionBound_one_top 2 ![1, -1]

/-- Concrete positive `(∞, ∞)` witness in dimension `3` (`m = 2`) with saddle `![1, -1]`. -/
theorem isHpExtensionBound_top_top_saddle :
    IsHpExtensionBound 2 ![1, -1] ∞ ∞ :=
  isHpExtensionBound_top_top 2 ![1, -1]

/-- Non-vacuity witness: `hpExt ![1, -1] 1 0 = 1`. -/
theorem hpExt_saddle_one_zero :
    hpExt (m := 2) ![1, -1] (fun _ ↦ (1 : ℂ)) 0 = 1 := by
  rw [hpExt_def, hpExtOn_def]
  simp only [inner_zero_left, AddChar.map_zero_eq_one, one_smul]
  rw [setIntegral_const, Complex.real_smul, mul_one]
  simp [Measure.real, volume_hpUnitCube]

end TwoTwoFailureAndWitnesses

end MeasureTheory

end
