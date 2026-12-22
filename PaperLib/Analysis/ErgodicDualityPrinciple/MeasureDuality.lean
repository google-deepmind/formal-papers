module

public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Integral.ContinuousMap

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Dynamics.Ergodic.Extreme
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Order.PositiveLinearMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Measure-Theoretic Ergodic Optimization and Oxtoby Duality on Compact Hausdorff Spaces

On a compact Hausdorff Borel space `X` equipped with a continuous self-map `τ : C(X, X)`, the
Riesz–Markov–Kakutani representation theorem identifies `ContinuousMap.koopman τ`-invariant states
on `(C(X, ℝ), 1)` with regular `τ`-invariant Borel probability measures on `X`. Combining
Banach–Alaoglu weak-star compactness of the invariant-state simplex in `WeakDual ℝ C(X, ℝ)`, the
Krein–Milman theorem on exposed maximizing faces, Radon regularity inheritance under absolute
continuity, and the characterization of ergodic probability measures as extreme points of invariant
probability measures yields ergodic maximizing and minimizing regular Borel probability measures
for every observable `f : C(X, ℝ)`.

This establishes the measure-theoretic ergodic optimization variational formulas and the Oxtoby
criteria equating constant integrals across all invariant or ergodic Borel probability measures with
equality of the lower and upper cohomological ergodic envelopes, illustrated on `Bool` under the
identity map and boolean negation.

## Main declarations

* `MeasureTheory.integrable_continuousMap`: every continuous real-valued function on a compact
  Borel space is integrable against any finite measure.
* `MeasureTheory.isInvariantState_integralPositiveLinearMap`: a `τ`-invariant probability measure
  induces a `ContinuousMap.koopman τ`-invariant state on `(C(X, ℝ), 1)` via
  `ContinuousMap.integralPositiveLinearMap`.
* `MeasureTheory.eq_of_regular_forall_integral_continuousMap_eq`: two regular Borel measures on a
  compact Hausdorff space having equal integrals on all `C(X, ℝ)` coincide.
* `MeasureTheory.existsUnique_regular_measurePreserving_isProbabilityMeasure_of_isInvariantState`:
  every `ContinuousMap.koopman τ`-invariant state on a compact Hausdorff Borel space is represented
  by a unique regular `τ`-invariant Borel probability measure.
* `MeasureTheory.exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope`,
  `MeasureTheory.exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicLowerEnvelope`:
  attainment of the upper and lower cohomological ergodic envelopes by ergodic regular Borel
  probability measures.
* `MeasureTheory.exists_ergodic_regular_isProbabilityMeasure`: Krylov–Bogoliubov existence of an
  ergodic regular `τ`-invariant Borel probability measure on a nonempty compact Hausdorff space.
* `MeasureTheory.integral_le_ergodicUpperEnvelope_of_measurePreserving`,
  `MeasureTheory.ergodicLowerEnvelope_le_integral_of_measurePreserving`,
  `MeasureTheory.sSup_integral_measurePreserving_eq_ergodicUpperEnvelope`,
  `MeasureTheory.sSup_integral_ergodic_eq_ergodicUpperEnvelope`,
  `MeasureTheory.sInf_integral_measurePreserving_eq_ergodicLowerEnvelope`,
  `MeasureTheory.sInf_integral_ergodic_eq_ergodicLowerEnvelope`: variational identities over all
  invariant and all ergodic Borel probability measures.
* `MeasureTheory.forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq`,
  `MeasureTheory.forall_ergodic_integral_eq_iff_ergodicEnvelopes_eq`: Oxtoby unique-mean
  characterizations across invariant measures, ergodic measures, and cohomological envelopes.
* `MeasureTheory.indicatorTrueContinuousMap`, `MeasureTheory.swapBoolContinuousMap`,
  `MeasureTheory.ergodic_continuousMap_id_dirac_bool`,
  `MeasureTheory.dirac_true_ne_dirac_false_bool`,
  `MeasureTheory.ergodicEnvelopes_id_indicatorTrue_bool`,
  `MeasureTheory.ergodicEnvelopes_swapBoolContinuousMap`,
  `MeasureTheory.integral_eq_of_measurePreserving_swapBoolContinuousMap`,
  `MeasureTheory.existsUnique_measurePreserving_isProbabilityMeasure_swapBool`: finite-space
  contrast witnesses on `Bool`.
-/

public section

open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Riesz–Markov–Kakutani correspondence for invariant states and Borel probability measures -/

section CompactBorel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every continuous real-valued function on a compact Borel space is integrable with respect to
any finite measure. -/
theorem integrable_continuousMap {μ : Measure X} [IsFiniteMeasure μ] (h : C(X, ℝ)) :
    Integrable h μ :=
  h.integrable μ

/-- Integration against a `τ`-invariant Borel probability measure `μ` on a compact space `X` forms
a `ContinuousMap.koopman τ`-invariant state with respect to `1 : C(X, ℝ)`. -/
theorem isInvariantState_integralPositiveLinearMap {τ : C(X, X)} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving τ μ μ) :
    PositiveLinearMap.IsInvariantState (ContinuousMap.koopman τ) 1
      (ContinuousMap.integralPositiveLinearMap μ) := by
  rw [PositiveLinearMap.isInvariantState_iff]
  refine ⟨by simp, ?_⟩
  ext h
  change ContinuousMap.integralPositiveLinearMap μ (ContinuousMap.koopman τ h) =
    ContinuousMap.integralPositiveLinearMap μ h
  rw [ContinuousMap.integralPositiveLinearMap_apply, ContinuousMap.integralPositiveLinearMap_apply]
  calc
    ∫ x, ContinuousMap.koopman τ h x ∂μ = ∫ x, h (τ x) ∂μ := by simp
    _ = ∫ y, h y ∂(μ.map τ) :=
      (integral_map hμ.measurable.aemeasurable h.continuous.aestronglyMeasurable).symm
    _ = ∫ y, h y ∂μ := by rw [hμ.map_eq]

/-- On a compact Borel space `X`, the integral of `f : C(X, ℝ)` against any `τ`-invariant
probability measure is bounded above by the upper cohomological ergodic envelope. -/
theorem integral_le_ergodicUpperEnvelope_of_measurePreserving {τ : C(X, X)} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving τ μ μ) (f : C(X, ℝ)) :
    ∫ x, f x ∂μ ≤ PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f := by
  simpa only [ContinuousMap.integralPositiveLinearMap_apply] using
    (isInvariantState_integralPositiveLinearMap hμ).apply_le_ergodicUpperEnvelope
      ContinuousMap.isOrderUnit_one f

/-- On a compact Borel space `X`, the integral of `f : C(X, ℝ)` against any `τ`-invariant
probability measure is bounded below by the lower cohomological ergodic envelope. -/
theorem ergodicLowerEnvelope_le_integral_of_measurePreserving {τ : C(X, X)} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving τ μ μ) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f ≤ ∫ x, f x ∂μ := by
  simpa only [ContinuousMap.integralPositiveLinearMap_apply] using
    (isInvariantState_integralPositiveLinearMap hμ).ergodicLowerEnvelope_le_apply
      ContinuousMap.isOrderUnit_one f

end CompactBorel

section RieszCorrespondence

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

/-- Two regular Borel measures on a compact Hausdorff space that assign the same integral to every
continuous real-valued function are equal. -/
theorem eq_of_regular_forall_integral_continuousMap_eq {μ ν : Measure X} [μ.Regular] [ν.Regular]
    (h : ∀ f : C(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h f.toContinuousMap

/-- **Riesz–Markov–Kakutani correspondence for invariant states**: on a compact Hausdorff Borel
space `X`, every `ContinuousMap.koopman τ`-invariant state `L` on `(C(X, ℝ), 1)` is represented by
a unique regular `τ`-invariant Borel probability measure `μ` on `X`. -/
theorem existsUnique_regular_measurePreserving_isProbabilityMeasure_of_isInvariantState
    (τ : C(X, X)) {L : C(X, ℝ) →ₚ[ℝ] ℝ}
    (hL : PositiveLinearMap.IsInvariantState (ContinuousMap.koopman τ) 1 L) :
    ∃! μ : Measure X, MeasurePreserving τ μ μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ h : C(X, ℝ), ∫ x, h x ∂μ = L h := by
  have hL1 : L.toLinearMap 1 = 1 := hL.map_unit
  obtain ⟨ν, hprob, hreg, hν⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    L.toLinearMap (by linarith) (fun f hf ↦ map_nonneg L hf)
  have hν_eq : ∀ h : C(X, ℝ), ∫ x, h x ∂ν = L h := fun h ↦ by
    simpa [hL1] using hν h
  have hmap_inner : (ν.map τ).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous τ.continuous
  have hmap_reg : (ν.map τ).Regular := inferInstance
  have hmap : ν.map τ = ν := by
    refine eq_of_regular_forall_integral_continuousMap_eq fun h ↦ ?_
    calc
      ∫ x, h x ∂(ν.map τ) = ∫ x, h (τ x) ∂ν :=
        integral_map τ.continuous.aemeasurable h.continuous.aestronglyMeasurable
      _ = ∫ x, ContinuousMap.koopman τ h x ∂ν := by simp
      _ = L (ContinuousMap.koopman τ h) := hν_eq (ContinuousMap.koopman τ h)
      _ = L h := hL.map_apply h
      _ = ∫ x, h x ∂ν := (hν_eq h).symm
  refine ⟨ν, ⟨⟨τ.continuous.measurable, hmap⟩, hreg, hprob, hν_eq⟩, ?_⟩
  rintro μ ⟨-, hμreg, -, hμ_eq⟩
  exact eq_of_regular_forall_integral_continuousMap_eq fun h ↦ (hμ_eq h).trans (hν_eq h).symm

end RieszCorrespondence

/-! ### Weak-star Krein–Milman attainment and ergodic optimization duality -/

section WeakDualState

private noncomputable def invariantStateToWeakDual {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (L : C(X, ℝ) →ₚ[ℝ] ℝ) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual (L.toLinearMap.mkContinuous ‖L 1‖ fun g ↦ by
    have hdom : ∀ h : C(X, ℝ), h ≤ ‖h‖ • (1 : C(X, ℝ)) := fun h x ↦ by
      simpa using h.apply_le_norm x
    have habs := PositiveLinearMap.abs_apply_le_mul_norm L (fun _ _ ↦ map_rel L) hdom g
    simpa [Real.norm_eq_abs] using habs.trans
      (mul_le_mul_of_nonneg_right (le_abs_self (L 1)) (norm_nonneg g)))

private noncomputable def weakDualToPositiveLinearMap {X : Type*} [TopologicalSpace X]
    (ψ : WeakDual ℝ C(X, ℝ)) (hpos : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g) : C(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (WeakDual.toStrongDual ψ).toLinearMap hpos

@[simp]
private lemma weakDualToPositiveLinearMap_apply {X : Type*} [TopologicalSpace X]
    (ψ : WeakDual ℝ C(X, ℝ)) (hpos : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g) (g : C(X, ℝ)) :
    weakDualToPositiveLinearMap ψ hpos g = ψ g := rfl

private def weakDualInvariantStateSet {X : Type*} [TopologicalSpace X] (τ : C(X, X)) :
    Set (WeakDual ℝ C(X, ℝ)) :=
  {ψ : WeakDual ℝ C(X, ℝ) |
    ψ 1 = 1 ∧ (∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g) ∧
      ∀ g : C(X, ℝ), ψ (ContinuousMap.koopman τ g) = ψ g}

private lemma isCompact_weakDualInvariantStateSet {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (τ : C(X, X)) : IsCompact (weakDualInvariantStateSet τ) := by
  have hsub : weakDualInvariantStateSet τ ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
    rintro ψ ⟨hψ1, hψpos, -⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual ψ)]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    let L : C(X, ℝ) →ₚ[ℝ] ℝ := weakDualToPositiveLinearMap ψ hψpos
    have hdom : ∀ h : C(X, ℝ), h ≤ ‖h‖ • (1 : C(X, ℝ)) := fun h x ↦ by
      simpa using h.apply_le_norm x
    have habs := PositiveLinearMap.abs_apply_le_mul_norm L (fun _ _ ↦ map_rel L) hdom g
    simpa [L, Real.norm_eq_abs, hψ1] using habs
  have hclosed : IsClosed (weakDualInvariantStateSet τ) := by
    have hc1 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) | ψ 1 = 1} :=
      isClosed_eq (WeakDual.continuous_eval continuous_id 1) continuous_const
    have hc2 : IsClosed {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g} := by
      have h2 : {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ψ g} =
          ⋂ g : C(X, ℝ), ⋂ (_ : 0 ≤ g), {ψ : WeakDual ℝ C(X, ℝ) | 0 ≤ ψ g} := by
        ext ψ; simp
      rw [h2]
      exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.continuous_eval continuous_id g)
    have hc3 : IsClosed
        {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), ψ (ContinuousMap.koopman τ g) = ψ g} := by
      have h3 : {ψ : WeakDual ℝ C(X, ℝ) | ∀ g : C(X, ℝ), ψ (ContinuousMap.koopman τ g) = ψ g} =
          ⋂ g : C(X, ℝ), {ψ : WeakDual ℝ C(X, ℝ) | ψ (ContinuousMap.koopman τ g) = ψ g} := by
        ext ψ; simp
      rw [h3]
      exact isClosed_iInter fun g ↦
        isClosed_eq (WeakDual.continuous_eval continuous_id (ContinuousMap.koopman τ g))
          (WeakDual.continuous_eval continuous_id g)
    exact hc1.inter (hc2.inter hc3)
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    hclosed hsub

private lemma exists_extreme_weakDualInvariantState_apply_eq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (τ : C(X, X)) (f : C(X, ℝ)) :
    ∃ ψ ∈ Set.extremePoints ℝ (weakDualInvariantStateSet τ),
      ψ f = PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f := by
  let S := weakDualInvariantStateSet τ
  let evalF : StrongDual ℝ (WeakDual ℝ C(X, ℝ)) :=
    { toFun := fun ψ ↦ ψ f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := WeakDual.continuous_eval continuous_id f }
  let Fset : Set (WeakDual ℝ C(X, ℝ)) := evalF.toExposed S
  have hexp : IsExposed ℝ S Fset := ContinuousLinearMap.toExposed.isExposed
  have hcompF : IsCompact Fset := hexp.isCompact (isCompact_weakDualInvariantStateSet τ)
  obtain ⟨L₀, hL₀, hL₀f⟩ :=
    PositiveLinearMap.exists_isInvariantState_apply_eq_ergodicUpperEnvelope
      ContinuousMap.isOrderUnit_one (ContinuousMap.koopman_one τ) f
  let ψ₀ : WeakDual ℝ C(X, ℝ) := invariantStateToWeakDual L₀
  have hψ₀S : ψ₀ ∈ S :=
    ⟨hL₀.map_unit, fun g hg ↦ map_nonneg L₀ hg, fun g ↦ hL₀.map_apply g⟩
  have hψ₀_max : ∀ φ ∈ S, evalF φ ≤ evalF ψ₀ := by
    rintro φ ⟨hφ1, hφpos, hφinv⟩
    let Lφ : C(X, ℝ) →ₚ[ℝ] ℝ := weakDualToPositiveLinearMap φ hφpos
    have hLφ : PositiveLinearMap.IsInvariantState (ContinuousMap.koopman τ) 1 Lφ := by
      rw [PositiveLinearMap.isInvariantState_iff]
      refine ⟨hφ1, ?_⟩
      ext g
      exact hφinv g
    calc
      evalF φ = Lφ f := rfl
      _ ≤ PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f :=
        hLφ.apply_le_ergodicUpperEnvelope ContinuousMap.isOrderUnit_one f
      _ = L₀ f := hL₀f.symm
      _ = evalF ψ₀ := rfl
  have hψ₀F : ψ₀ ∈ Fset := ⟨hψ₀S, hψ₀_max⟩
  obtain ⟨ψ_star, hψ_star⟩ := hcompF.extremePoints_nonempty ⟨ψ₀, hψ₀F⟩
  have hψ_star_ext : ψ_star ∈ Set.extremePoints ℝ S :=
    hexp.isExtreme.extremePoints_subset_extremePoints hψ_star
  have hψ_star_F : ψ_star ∈ Fset := extremePoints_subset hψ_star
  have heq : ψ_star f = ψ₀ f :=
    le_antisymm (hψ₀_max ψ_star hψ_star_F.1) (hψ_star_F.2 ψ₀ hψ₀S)
  exact ⟨ψ_star, hψ_star_ext, heq.trans hL₀f⟩

end WeakDualState

section ErgodicOptimizationDuality

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [Nonempty X]

/-- **Ergodic optimization duality (upper attainment)**: for every continuous self-map `τ : C(X, X)`
and observable `f : C(X, ℝ)` on a nonempty compact Hausdorff Borel space `X`, there exists an
ergodic, regular, `τ`-invariant Borel probability measure `μ` attaining
`PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f`. -/
theorem exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope
    (τ : C(X, X)) (f : C(X, ℝ)) :
    ∃ μ : Measure X, Ergodic τ μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∫ x, f x ∂μ = PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f := by
  obtain ⟨ψ_star, hψ_ext, hψ_f⟩ := exists_extreme_weakDualInvariantState_apply_eq τ f
  rcases hψ_ext.1 with ⟨hψ1, hψpos, hψinv⟩
  let L_star : C(X, ℝ) →ₚ[ℝ] ℝ := weakDualToPositiveLinearMap ψ_star hψpos
  have hL_star : PositiveLinearMap.IsInvariantState (ContinuousMap.koopman τ) 1 L_star := by
    rw [PositiveLinearMap.isInvariantState_iff]
    refine ⟨hψ1, ?_⟩
    ext g
    exact hψinv g
  obtain ⟨μ_star, ⟨hμ_mp, hμ_reg, hμ_prob, hμ_int⟩, hμ_uniq⟩ :=
    existsUnique_regular_measurePreserving_isProbabilityMeasure_of_isInvariantState τ hL_star
  have hμ_ext : μ_star ∈ Set.extremePoints ℝ≥0∞
      {ν : Measure X | MeasurePreserving τ ν ν ∧ IsProbabilityMeasure ν} := by
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨hμ_mp, hμ_prob⟩, ?_⟩
    rintro ν₁ ⟨hν₁_mp, hν₁_prob⟩ ν₂ ⟨hν₂_mp, hν₂_prob⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have ha_top : a ≠ ⊤ := fun htop ↦ by simp [htop] at hab
    have hb_top : b ≠ ⊤ := fun htop ↦ by simp [htop] at hab
    have hac₁ : ν₁ ≪ μ_star := by
      rw [← hcomb]
      exact (Measure.absolutelyContinuous_smul ha.ne').add_right (b • ν₂)
    have hν₁_reg : ν₁.Regular := Measure.AbsolutelyContinuous.regular hac₁
    let ψ₁ : WeakDual ℝ C(X, ℝ) :=
      invariantStateToWeakDual (ContinuousMap.integralPositiveLinearMap ν₁)
    let ψ₂ : WeakDual ℝ C(X, ℝ) :=
      invariantStateToWeakDual (ContinuousMap.integralPositiveLinearMap ν₂)
    have hL₁ := isInvariantState_integralPositiveLinearMap hν₁_mp
    have hL₂ := isInvariantState_integralPositiveLinearMap hν₂_mp
    have hψ₁_mem : ψ₁ ∈ weakDualInvariantStateSet τ :=
      ⟨hL₁.map_unit, fun g hg ↦ map_nonneg (ContinuousMap.integralPositiveLinearMap ν₁) hg,
        fun g ↦ hL₁.map_apply g⟩
    have hψ₂_mem : ψ₂ ∈ weakDualInvariantStateSet τ :=
      ⟨hL₂.map_unit, fun g hg ↦ map_nonneg (ContinuousMap.integralPositiveLinearMap ν₂) hg,
        fun g ↦ hL₂.map_apply g⟩
    have hψ_seg : ψ_star ∈ openSegment ℝ ψ₁ ψ₂ := by
      refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha_top,
        ENNReal.toReal_pos hb.ne' hb_top, ?_, ?_⟩
      · rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
      · refine DFunLike.ext _ _ fun g ↦ ?_
        have hψ₁g : ψ₁ g = ∫ x, g x ∂ν₁ := ContinuousMap.integralPositiveLinearMap_apply ν₁ g
        have hψ₂g : ψ₂ g = ∫ x, g x ∂ν₂ := ContinuousMap.integralPositiveLinearMap_apply ν₂ g
        have hfin₁ : IsFiniteMeasure (a • ν₁) := ⟨by simp [ha_top.lt_top]⟩
        have hfin₂ : IsFiniteMeasure (b • ν₂) := ⟨by simp [hb_top.lt_top]⟩
        calc
          (a.toReal • ψ₁ + b.toReal • ψ₂) g
              = a.toReal * (∫ x, g x ∂ν₁) + b.toReal * (∫ x, g x ∂ν₂) := by
                simp [hψ₁g, hψ₂g]
          _ = (∫ x, g x ∂(a • ν₁)) + (∫ x, g x ∂(b • ν₂)) := by
                simp [integral_smul_measure]
          _ = ∫ x, g x ∂(a • ν₁ + b • ν₂) :=
                (integral_add_measure (g.integrable _) (g.integrable _)).symm
          _ = ∫ x, g x ∂μ_star := by rw [hcomb]
          _ = L_star g := hμ_int g
          _ = ψ_star g := rfl
    have hψ₁_eq : ψ₁ = ψ_star := hψ_ext.2 hψ₁_mem hψ₂_mem hψ_seg
    exact hμ_uniq ν₁ ⟨hν₁_mp, hν₁_reg, hν₁_prob, fun g ↦ by
      have h : ContinuousMap.integralPositiveLinearMap ν₁ g = L_star g :=
        DFunLike.congr_fun hψ₁_eq g
      rwa [ContinuousMap.integralPositiveLinearMap_apply] at h⟩
  exact ⟨μ_star, Ergodic.of_mem_extremePoints hμ_ext, hμ_reg, hμ_prob, (hμ_int f).trans hψ_f⟩

/-- **Ergodic optimization duality (lower attainment)**: for every continuous self-map `τ : C(X, X)`
and observable `f : C(X, ℝ)` on a nonempty compact Hausdorff Borel space `X`, there exists an
ergodic, regular, `τ`-invariant Borel probability measure `μ` attaining
`PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f`. -/
theorem exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicLowerEnvelope
    (τ : C(X, X)) (f : C(X, ℝ)) :
    ∃ μ : Measure X, Ergodic τ μ ∧ μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∫ x, f x ∂μ = PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f := by
  obtain ⟨μ, hμ_erg, hμ_reg, hμ_prob, hμ_int⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ (-f)
  refine ⟨μ, hμ_erg, hμ_reg, hμ_prob, ?_⟩
  rw [PositiveLinearMap.ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg, ← hμ_int]
  change ∫ x, f x ∂μ = -∫ x, (-f x) ∂μ
  rw [integral_neg, neg_neg]

/-- **Krylov–Bogoliubov ergodic measure existence**: every continuous self-map `τ : C(X, X)` on a
nonempty compact Hausdorff Borel space `X` admits an ergodic, regular Borel probability measure. -/
theorem exists_ergodic_regular_isProbabilityMeasure (τ : C(X, X)) :
    ∃ μ : Measure X, Ergodic τ μ ∧ μ.Regular ∧ IsProbabilityMeasure μ := by
  obtain ⟨μ, hμ_erg, hμ_reg, hμ_prob, -⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ 0
  exact ⟨μ, hμ_erg, hμ_reg, hμ_prob⟩

/-- Supremum of `∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures `μ` equals the
upper cohomological ergodic envelope. -/
theorem sSup_integral_measurePreserving_eq_ergodicUpperEnvelope (τ : C(X, X)) (f : C(X, ℝ)) :
    sSup {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f := by
  obtain ⟨μ₀, hμ₀_erg, -, hμ₀_prob, hμ₀_int⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ f
  refine IsLUB.sSup_eq ⟨?_, ?_⟩
  · rintro _ ⟨μ, hμ_mp, hμ_prob, rfl⟩
    exact integral_le_ergodicUpperEnvelope_of_measurePreserving hμ_mp f
  · intro b hb
    exact hμ₀_int ▸ hb ⟨μ₀, hμ₀_erg.toMeasurePreserving, hμ₀_prob, rfl⟩

/-- Supremum of `∫ x, f x ∂μ` over all ergodic `τ`-invariant Borel probability measures `μ` equals
the upper cohomological ergodic envelope. -/
theorem sSup_integral_ergodic_eq_ergodicUpperEnvelope (τ : C(X, X)) (f : C(X, ℝ)) :
    sSup {r : ℝ | ∃ μ : Measure X, Ergodic τ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f := by
  obtain ⟨μ₀, hμ₀_erg, -, hμ₀_prob, hμ₀_int⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ f
  refine IsLUB.sSup_eq ⟨?_, ?_⟩
  · rintro _ ⟨μ, hμ_erg, hμ_prob, rfl⟩
    exact integral_le_ergodicUpperEnvelope_of_measurePreserving hμ_erg.toMeasurePreserving f
  · intro b hb
    exact hμ₀_int ▸ hb ⟨μ₀, hμ₀_erg, hμ₀_prob, rfl⟩

/-- Infimum of `∫ x, f x ∂μ` over all `τ`-invariant Borel probability measures `μ` equals the
lower cohomological ergodic envelope. -/
theorem sInf_integral_measurePreserving_eq_ergodicLowerEnvelope (τ : C(X, X)) (f : C(X, ℝ)) :
    sInf {r : ℝ | ∃ μ : Measure X, MeasurePreserving τ μ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f := by
  obtain ⟨μ₀, hμ₀_erg, -, hμ₀_prob, hμ₀_int⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicLowerEnvelope τ f
  refine IsGLB.sInf_eq ⟨?_, ?_⟩
  · rintro _ ⟨μ, hμ_mp, hμ_prob, rfl⟩
    exact ergodicLowerEnvelope_le_integral_of_measurePreserving hμ_mp f
  · intro b hb
    exact hμ₀_int ▸ hb ⟨μ₀, hμ₀_erg.toMeasurePreserving, hμ₀_prob, rfl⟩

/-- Infimum of `∫ x, f x ∂μ` over all ergodic `τ`-invariant Borel probability measures `μ` equals
the lower cohomological ergodic envelope. -/
theorem sInf_integral_ergodic_eq_ergodicLowerEnvelope (τ : C(X, X)) (f : C(X, ℝ)) :
    sInf {r : ℝ | ∃ μ : Measure X, Ergodic τ μ ∧ IsProbabilityMeasure μ ∧
      r = ∫ x, f x ∂μ} =
      PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f := by
  obtain ⟨μ₀, hμ₀_erg, -, hμ₀_prob, hμ₀_int⟩ :=
    exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicLowerEnvelope τ f
  refine IsGLB.sInf_eq ⟨?_, ?_⟩
  · rintro _ ⟨μ, hμ_erg, hμ_prob, rfl⟩
    exact ergodicLowerEnvelope_le_integral_of_measurePreserving hμ_erg.toMeasurePreserving f
  · intro b hb
    exact hμ₀_int ▸ hb ⟨μ₀, hμ₀_erg, hμ₀_prob, rfl⟩

/-- **Oxtoby invariant-mean collapse criterion**: every `τ`-invariant Borel probability measure `μ`
satisfies `∫ x, f x ∂μ = c` if and only if both the lower and upper cohomological ergodic envelopes
of `f` equal `c`. -/
theorem forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq
    (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    (∀ μ : Measure X, MeasurePreserving τ μ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c) ↔
      PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f = c ∧
        PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f = c := by
  constructor
  · intro h
    obtain ⟨μ₁, hμ₁_erg, -, hμ₁_prob, hμ₁_int⟩ :=
      exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicLowerEnvelope τ f
    obtain ⟨μ₂, hμ₂_erg, -, hμ₂_prob, hμ₂_int⟩ :=
      exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ f
    exact ⟨hμ₁_int.symm.trans (h μ₁ hμ₁_erg.toMeasurePreserving hμ₁_prob),
      hμ₂_int.symm.trans (h μ₂ hμ₂_erg.toMeasurePreserving hμ₂_prob)⟩
  · rintro ⟨hlo, hhi⟩ μ hμ_mp hμ_prob
    have h₁ : c ≤ ∫ x, f x ∂μ :=
      hlo ▸ ergodicLowerEnvelope_le_integral_of_measurePreserving hμ_mp f
    have h₂ : ∫ x, f x ∂μ ≤ c :=
      hhi ▸ integral_le_ergodicUpperEnvelope_of_measurePreserving hμ_mp f
    exact le_antisymm h₂ h₁

/-- **Oxtoby ergodic-mean collapse criterion**: every ergodic `τ`-invariant Borel probability
measure `μ` satisfies `∫ x, f x ∂μ = c` if and only if both the lower and upper cohomological
ergodic envelopes of `f` equal `c`. -/
theorem forall_ergodic_integral_eq_iff_ergodicEnvelopes_eq
    (τ : C(X, X)) (f : C(X, ℝ)) (c : ℝ) :
    (∀ μ : Measure X, Ergodic τ μ → IsProbabilityMeasure μ → ∫ x, f x ∂μ = c) ↔
      PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman τ) 1 f = c ∧
        PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman τ) 1 f = c := by
  constructor
  · intro h
    obtain ⟨μ₁, hμ₁_erg, -, hμ₁_prob, hμ₁_int⟩ :=
      exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicLowerEnvelope τ f
    obtain ⟨μ₂, hμ₂_erg, -, hμ₂_prob, hμ₂_int⟩ :=
      exists_ergodic_regular_isProbabilityMeasure_integral_eq_ergodicUpperEnvelope τ f
    exact ⟨hμ₁_int.symm.trans (h μ₁ hμ₁_erg hμ₁_prob),
      hμ₂_int.symm.trans (h μ₂ hμ₂_erg hμ₂_prob)⟩
  · rintro ⟨hlo, hhi⟩ μ hμ_erg hμ_prob
    exact (forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq τ f c).mpr ⟨hlo, hhi⟩
      μ hμ_erg.toMeasurePreserving hμ_prob

end ErgodicOptimizationDuality

/-! ### Finite-space contrast witnesses on `Bool` -/

/-- Indicator observable `b ↦ if b then 1 else 0` in `C(Bool, ℝ)`. -/
def indicatorTrueContinuousMap : C(Bool, ℝ) where
  toFun b := if b then 1 else 0
  continuous_toFun := continuous_of_discreteTopology

/-- Definitional unfolding of `indicatorTrueContinuousMap`. -/
lemma indicatorTrueContinuousMap_def :
    indicatorTrueContinuousMap =
      ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩ := by rfl

/-- Evaluation of `indicatorTrueContinuousMap` on `b : Bool`. -/
@[simp, grind =]
lemma indicatorTrueContinuousMap_apply (b : Bool) :
    indicatorTrueContinuousMap b = if b then 1 else 0 := by rfl

/-- Boolean negation `b ↦ !b` as a continuous self-map `C(Bool, Bool)`. -/
def swapBoolContinuousMap : C(Bool, Bool) where
  toFun b := !b
  continuous_toFun := continuous_of_discreteTopology

/-- Definitional unfolding of `swapBoolContinuousMap`. -/
lemma swapBoolContinuousMap_def :
    swapBoolContinuousMap = ⟨fun b ↦ !b, continuous_of_discreteTopology⟩ := by rfl

/-- Evaluation of `swapBoolContinuousMap` on `b : Bool`. -/
@[simp, grind =]
lemma swapBoolContinuousMap_apply (b : Bool) :
    swapBoolContinuousMap b = !b := by rfl

/-- Under `ContinuousMap.id Bool`, both Dirac measures `Measure.dirac true` and
`Measure.dirac false` are ergodic probability measures on `Bool`. -/
theorem ergodic_continuousMap_id_dirac_bool (b : Bool) :
    Ergodic (ContinuousMap.id Bool) (Measure.dirac b) := by
  refine Ergodic.of_preimage_eq (MeasurePreserving.id (Measure.dirac b)) ?_
  intro s hs _
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_cases hb : b ∈ s
  · left
    exact (mem_ae_dirac_iff hs).mpr hb
  · right
    exact (mem_ae_dirac_iff hs.compl).mpr hb

/-- The Dirac measures `Measure.dirac true` and `Measure.dirac false` on `Bool` are distinct. -/
theorem dirac_true_ne_dirac_false_bool :
    (Measure.dirac true : Measure Bool) ≠ Measure.dirac false := by
  intro h
  have h1 : (Measure.dirac true : Measure Bool) {true} =
      (Measure.dirac false : Measure Bool) {true} := by rw [h]
  simp at h1

/-- Under `ContinuousMap.id Bool`, `indicatorTrueContinuousMap` has distinct integrals `0 < 1`
against `Measure.dirac false` and `Measure.dirac true`, and its lower and upper cohomological
ergodic envelopes equal `0` and `1` respectively. -/
theorem ergodicEnvelopes_id_indicatorTrue_bool :
    ∫ x, indicatorTrueContinuousMap x ∂(Measure.dirac false) = 0 ∧
      ∫ x, indicatorTrueContinuousMap x ∂(Measure.dirac true) = 1 ∧
      PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman (ContinuousMap.id Bool)) 1
        indicatorTrueContinuousMap = 0 ∧
      PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman (ContinuousMap.id Bool)) 1
        indicatorTrueContinuousMap = 1 := by
  have hf0 : ∫ x, indicatorTrueContinuousMap x ∂(Measure.dirac false) = 0 := by simp
  have hf1 : ∫ x, indicatorTrueContinuousMap x ∂(Measure.dirac true) = 1 := by simp
  have hu : IsOrderUnit (1 : C(Bool, ℝ)) := ContinuousMap.isOrderUnit_one
  have hTu : ContinuousMap.koopman (ContinuousMap.id Bool) 1 = 1 :=
    ContinuousMap.koopman_one (ContinuousMap.id Bool)
  have hlo_le : PositiveLinearMap.ergodicLowerEnvelope
      (ContinuousMap.koopman (ContinuousMap.id Bool)) 1 indicatorTrueContinuousMap ≤ 0 := by
    simpa [hf0] using ergodicLowerEnvelope_le_integral_of_measurePreserving
      (τ := ContinuousMap.id Bool) (ergodic_continuousMap_id_dirac_bool false).toMeasurePreserving
      indicatorTrueContinuousMap
  have hlo_ge : 0 ≤ PositiveLinearMap.ergodicLowerEnvelope
      (ContinuousMap.koopman (ContinuousMap.id Bool)) 1 indicatorTrueContinuousMap :=
    PositiveLinearMap.le_ergodicLowerEnvelope_of_le_add_map_sub hu hTu (g := 0) fun b ↦ by
      cases b <;> simp
  have hhi_le : PositiveLinearMap.ergodicUpperEnvelope
      (ContinuousMap.koopman (ContinuousMap.id Bool)) 1 indicatorTrueContinuousMap ≤ 1 :=
    PositiveLinearMap.ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu (g := 0) fun b ↦ by
      cases b <;> simp
  have hhi_ge : 1 ≤ PositiveLinearMap.ergodicUpperEnvelope
      (ContinuousMap.koopman (ContinuousMap.id Bool)) 1 indicatorTrueContinuousMap := by
    simpa [hf1] using integral_le_ergodicUpperEnvelope_of_measurePreserving
      (τ := ContinuousMap.id Bool) (ergodic_continuousMap_id_dirac_bool true).toMeasurePreserving
      indicatorTrueContinuousMap
  exact ⟨hf0, hf1, le_antisymm hlo_le hlo_ge, le_antisymm hhi_le hhi_ge⟩

/-- Under `swapBoolContinuousMap`, every observable `f : C(Bool, ℝ)` has collapsed lower and upper
cohomological ergodic envelopes both equal to `(f true + f false) / 2`. -/
theorem ergodicEnvelopes_swapBoolContinuousMap (f : C(Bool, ℝ)) :
    PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman swapBoolContinuousMap) 1 f =
      (f true + f false) / 2 ∧
    PositiveLinearMap.ergodicUpperEnvelope (ContinuousMap.koopman swapBoolContinuousMap) 1 f =
      (f true + f false) / 2 := by
  let g : C(Bool, ℝ) :=
    ⟨fun b ↦ if b then (f true - f false) / 4 else (f false - f true) / 4,
      continuous_of_discreteTopology⟩
  have hcob : f + ContinuousMap.koopman swapBoolContinuousMap g - g =
      ((f true + f false) / 2) • (1 : C(Bool, ℝ)) := by
    ext b
    cases b <;> simp [g] <;> ring
  have hu : IsOrderUnit (1 : C(Bool, ℝ)) := ContinuousMap.isOrderUnit_one
  have hTu : ContinuousMap.koopman swapBoolContinuousMap 1 = 1 :=
    ContinuousMap.koopman_one swapBoolContinuousMap
  have hlo : (f true + f false) / 2 ≤
      PositiveLinearMap.ergodicLowerEnvelope (ContinuousMap.koopman swapBoolContinuousMap) 1 f :=
    PositiveLinearMap.le_ergodicLowerEnvelope_of_le_add_map_sub hu hTu hcob.ge
  have hhi : PositiveLinearMap.ergodicUpperEnvelope
      (ContinuousMap.koopman swapBoolContinuousMap) 1 f ≤ (f true + f false) / 2 :=
    PositiveLinearMap.ergodicUpperEnvelope_le_of_add_map_sub_le hu hTu hcob.le
  have hle := PositiveLinearMap.ergodicLowerEnvelope_le_ergodicUpperEnvelope hu hTu f
  exact ⟨le_antisymm (hle.trans hhi) hlo, le_antisymm hhi (hlo.trans hle)⟩

/-- Every `swapBoolContinuousMap`-invariant probability measure `μ` on `Bool` assigns integral
`(f true + f false) / 2` to every observable `f : C(Bool, ℝ)`. -/
theorem integral_eq_of_measurePreserving_swapBoolContinuousMap {μ : Measure Bool}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving swapBoolContinuousMap μ μ)
    (f : C(Bool, ℝ)) :
    ∫ x, f x ∂μ = (f true + f false) / 2 :=
  (forall_measurePreserving_integral_eq_iff_ergodicEnvelopes_eq swapBoolContinuousMap f
    ((f true + f false) / 2)).mpr (ergodicEnvelopes_swapBoolContinuousMap f) μ hμ inferInstance

/-- `(2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)` is the unique
`swapBoolContinuousMap`-invariant probability measure on `Bool`. -/
theorem existsUnique_measurePreserving_isProbabilityMeasure_swapBool :
    ∃! μ : Measure Bool, MeasurePreserving swapBoolContinuousMap μ μ ∧ IsProbabilityMeasure μ := by
  let μ₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hmp₀ : MeasurePreserving swapBoolContinuousMap μ₀ μ₀ := by
    refine ⟨swapBoolContinuousMap.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply swapBoolContinuousMap.continuous.measurable hs]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [μ₀, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ (swapBoolContinuousMap.continuous.measurable hs), ht, hf, add_comm]
  refine ⟨μ₀, ⟨hmp₀, hprob₀⟩, ?_⟩
  rintro μ ⟨hμ_mp, hμ_prob⟩
  have htf : μ {true} = μ {false} := by
    have hpre : swapBoolContinuousMap ⁻¹' ({false} : Set Bool) = {true} := by
      ext b; cases b <;> simp
    rw [← hpre, hμ_mp.measure_preimage (measurableSet_singleton false).nullMeasurableSet]
  have huniv : μ {true} + μ {false} = 1 := by
    have hu : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext b; cases b <;> simp
    have hd : Disjoint ({true} : Set Bool) {false} := by simp
    rw [← measure_union hd (measurableSet_singleton false), hu, measure_univ]
  have h2t : (2 : ℝ≥0∞) * μ {true} = 1 := by
    rw [two_mul, ← huniv, htf]
  have ht_val : μ {true} = (2 : ℝ≥0∞)⁻¹ := by
    calc
      μ {true} = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * μ {true}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2t, mul_one]
  have hf_val : μ {false} = (2 : ℝ≥0∞)⁻¹ := htf.symm.trans ht_val
  ext s _
  have hsum := Measure.sum_smul_dirac μ
  rw [← hsum]
  simp [μ₀, ht_val, hf_val, smul_add]

end MeasureTheory

end
