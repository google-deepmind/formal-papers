/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.Symbol
public import PaperLib.Analysis.OperatorBV.TraceBase
public import PaperLib.Analysis.OperatorBV.VariationMeasure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.FrontierTrace
import PaperLib.Analysis.BoundedVariation.OperatorBV.StrictDensity
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Strict Smooth Density, Boundary Trace, and Zero-Extension Formula for $\mathrm{BV}^{\mathbb{A}}$

For a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ and a constant-coefficient
homogeneous first-order differential symbol $\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$, this
module develops (entirely under standard Lean axioms):

1. **Smooth Gauss–Green jump formula and Reshetnyak tightness**:
   `OperatorBV.hasADerivMeasure_top_indicator_testFunction` proves the exact distributional
   $\mathbb{A}$-derivative measure formula for $\mathbf{1}_\Omega \psi$
   ($\psi \in \mathscr{D}(\mathbb{R}^d; V)$) from
   `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal` (in
   `PaperLib.Geometry.MeasureTheory`),
   and `OperatorBV.tendsto_integral_aDerivMeasure_of_strictTendsto` proves weak* convergence of
   `aDerivMeasure` against global test functions under strict convergence in
   $\mathrm{BV}^{\mathbb{A}}(\Omega)$.
2. **Breit–Diening–Gmeineder strict smooth density and $\mathbb{C}$-elliptic boundary trace**:
   `OperatorBV.bva_exists_testFunction_strictTendsto` and
   `OperatorBV.bva_exists_frontierTraceCLM`, yielding the canonical boundary trace operator
   `OperatorBV.bvaFrontierTraceCLM`, sequential strict continuity, and uniqueness
   `OperatorBV.eq_bvaFrontierTraceCLM`.
3. **Extension-by-zero jump measure and total-variation identities**:
   `OperatorBV.hasADerivMeasure_top_indicator_bva`, `OperatorBV.memBVA_top_indicator_bva`,
   `OperatorBV.aTotalVariationOn_top_indicator_bva`, and
   `OperatorBV.aTotalVariationOn_top_indicator_bva_le_add_enorm_trace`.

Unconditional one-dimensional jump witnesses and the planar $\bar{\partial}$ trace-impossibility
obstruction are proved in `PaperLib.Analysis.OperatorBV.TraceBase`.

## Main declarations

* `OperatorBV.hasADerivMeasure_top_indicator_testFunction`,
  `OperatorBV.tendsto_integral_aDerivMeasure_of_strictTendsto`
* `OperatorBV.bva_exists_testFunction_strictTendsto`,
  `OperatorBV.bva_exists_frontierTraceCLM`
* `OperatorBV.bvaFrontierTraceCLM`,
  `OperatorBV.bvaFrontierTraceCLM_ae_eq_of_continuousOn`,
  `OperatorBV.bvaFrontierTraceCLM_tendsto_of_strictTendsto`,
  `OperatorBV.eq_bvaFrontierTraceCLM`
* `OperatorBV.hasADerivMeasure_top_indicator_bva`,
  `OperatorBV.memBVA_top_indicator_bva`,
  `OperatorBV.aTotalVariationOn_top_indicator_bva`,
  `OperatorBV.aTotalVariationOn_top_indicator_bva_le_add_enorm_trace`

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Smooth Gauss–Green Jump Formula and Reshetnyak Tightness -/

section SmoothGaussGreenAndTightness

private theorem norm_innerSL_le_one' {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ by
      simpa only [one_mul, innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm w₁ w₂

private theorem isFiniteMeasure_frontier_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  hΩ.isLipschitzHypersurface_frontier.isFiniteMeasure_restrict_of_isBounded
    ((isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset frontier_subset_closure)

private theorem frontier_restrict_eq_reducedBoundary_restrict {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
    ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (TauCeti.reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  simpa only [euclideanSurfaceMeasure_def] using
    hΩ.euclideanSurfaceMeasure_eq_restrict_reducedBoundary

private theorem norm_outerNormal_ae_eq_one_frontier {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) x‖ = 1 := by
  rw [frontier_restrict_eq_reducedBoundary_restrict hΩ]
  exact (ae_restrict_mem TauCeti.measurableSet_reducedBoundary).mono fun x hx ↦
    TauCeti.norm_outerNormal hx

private theorem integrable_symbol_outerNormal_frontier {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → V}
    (hg : Integrable g ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    Integrable
      (fun x ↦ A (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) x) (g x))
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
  let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
  have hmeas : AEStronglyMeasurable (fun x ↦ A (ν x) (g x)) σ := by
    have hcont : Continuous (fun p : E × V ↦ A p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp ((A.continuous.comp continuous_fst).prodMk
        continuous_snd)
    exact hcont.comp_aestronglyMeasurable
      (TauCeti.measurable_outerNormal.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine (hg.norm.const_mul ‖A‖).mono' hmeas ?_
  filter_upwards [norm_outerNormal_ae_eq_one_frontier hΩ] with x hx
  calc ‖A (ν x) (g x)‖
      ≤ ‖A (ν x)‖ * ‖g x‖ := (A (ν x)).le_opNorm (g x)
    _ ≤ (‖A‖ * ‖ν x‖) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm (ν x)) (norm_nonneg (g x))
    _ = ‖A‖ * ‖g x‖ := by rw [hx, mul_one]

/-- **Smooth Gauss–Green jump formula (under standard Lean axioms)**:
for every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, every symbol
`A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)`, and every smooth test field
`ψ ∈ 𝓓(⊤, V)`, the zero-extension `(Ω : Set _).indicator ψ` has distributional
$\mathbb{A}$-derivative measure on $\mathbb{R}^d$ equal to
`(volume.restrict Ω).withDensityᵥ (firstOrderApply A ψ) - σ.withDensityᵥ (x ↦ A (ν x) (ψ x))`,
where `ν = TauCeti.outerNormal volume ⊤ Ω` is the unit outer normal of `Ω`. -/
theorem hasADerivMeasure_top_indicator_testFunction {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V)) :
    let E := EuclideanSpace ℝ (Fin d)
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    HasADerivMeasure A volume (⊤ : Opens E) ((Ω : Set E).indicator (ψ : E → V))
      ((volume.restrict (Ω : Set E)).withDensityᵥ (firstOrderApply A (ψ : E → V)) -
        σ.withDensityᵥ (fun x ↦ A (ν x) (ψ x))) := by
  intro E σ ν
  have _ : IsFiniteMeasure σ := isFiniteMeasure_frontier_of_isBoundedLipschitzDomain hΩ
  have hψ_int : IntegrableOn (ψ : E → V) (Ω : Set E) volume :=
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).integrableOn
  have hψ_c1 : ContDiff ℝ (1 : ℕ∞) (ψ : E → V) := ψ.contDiff.of_le (by simp)
  have hAψ_cont : Continuous (firstOrderApply A (ψ : E → V)) := by
    have hfd := hψ_c1.continuous_fderiv one_ne_zero
    simp_rw [funext (firstOrderApply_def A (ψ : E → V))]; fun_prop
  have hAψ_int : IntegrableOn (firstOrderApply A (ψ : E → V)) (Ω : Set E) volume :=
    (hAψ_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_firstOrderApply A ψ.hasCompactSupport)).integrableOn
  have hψ_σ : Integrable (ψ : E → V) σ :=
    Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ.toBoundedContinuousFunction‖
      (.of_forall fun x ↦ ψ.toBoundedContinuousFunction.norm_coe_le_norm x)
  have hjump_int : Integrable (fun x ↦ A (ν x) (ψ x)) σ :=
    integrable_symbol_outerNormal_frontier A hΩ hψ_σ
  refine (hasADerivMeasure_iff_testFunction (A := A) (μ := volume) (Ω := ⊤)).mpr
    ⟨(hψ_int.integrable_indicator Ω.isOpen.measurableSet).integrableOn,
      fun s _ ↦ by simp, fun φ ↦ ?_⟩
  have hφ_c1 : ContDiff ℝ (1 : ℕ∞) (φ : E → W) := φ.contDiff.of_le (by simp)
  let bE := stdOrthonormalBasis ℝ E
  let f (i : Fin (Module.finrank ℝ E)) (x : E) : ℝ := ⟪A (bE i) (ψ x), φ x⟫_ℝ
  let Φ : E → E := fun x ↦ ∑ i, f i x • bE i
  have hf_cd (i) : ContDiff ℝ (1 : ℕ∞) (f i) :=
    (((A (bE i)).contDiff.comp hψ_c1).inner ℝ hφ_c1)
  have hΦ_cd : ContDiff ℝ (1 : ℕ∞) Φ :=
    ContDiff.sum fun i _ ↦ (hf_cd i).smul contDiff_const
  have hΦ_cs : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hxφ
      exact hx (by simp [Φ, f, image_eq_zero_of_notMem_tsupport hxφ])
  have hf_fderiv (i) (x : E) :
      fderiv ℝ (f i) x (bE i) =
        ⟪A (bE i) (fderiv ℝ (ψ : E → V) x (bE i)), φ x⟫_ℝ +
        ⟪ψ x, adjointSymbolCLM A (bE i) (fderiv ℝ (φ : E → W) x (bE i))⟫_ℝ := by
    have h1 : HasFDerivAt (fun y ↦ A (bE i) (ψ y))
        ((A (bE i)).comp (fderiv ℝ (ψ : E → V) x)) x :=
      (A (bE i)).hasFDerivAt.comp x (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (φ : E → W) (fderiv ℝ (φ : E → W) x) x :=
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hfd := (h1.inner ℝ h2).fderiv
    have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (bE i)) hfd
    dsimp only [f] at heval ⊢
    rw [heval]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, adjointSymbolCLM_apply, inner_adjointSymbol_right]
    ring
  have hinner_Φ (j) (y : E) : ⟪bE j, Φ y⟫_ℝ = f j y := by
    simp [Φ, inner_sum, real_inner_smul_right, bE.inner_eq_ite]
  have htrace (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) =
        ⟪firstOrderApply A (ψ : E → V) x, φ x⟫_ℝ +
        ⟪ψ x, firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner _ bE]
    have hterm (j) : ⟪bE j, (fderiv ℝ Φ x : E →ₗ[ℝ] E) (bE j)⟫_ℝ = fderiv ℝ (f j) x (bE j) := by
      rw [ContinuousLinearMap.coe_coe]
      have hc : HasFDerivAt (fun y ↦ ⟪bE j, Φ y⟫_ℝ)
          ((innerSL ℝ (bE j)).comp (fderiv ℝ Φ x)) x :=
        (innerSL ℝ (bE j)).hasFDerivAt.comp x (hΦ_cd.differentiable one_ne_zero x).hasFDerivAt
      rw [funext (hinner_Φ j)] at hc
      simpa using (congrArg (fun L : E →L[ℝ] ℝ ↦ L (bE j)) hc.fderiv).symm
    dsimp only [bE] at hterm hf_fderiv ⊢
    rw [Finset.sum_congr rfl fun j _ ↦ (hterm j).trans (hf_fderiv j x),
      Finset.sum_add_distrib, firstOrderApply_def, firstOrderApply_def, sum_inner, inner_sum]
  have hgg := hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    hΦ_cd hΦ_cs (subset_univ _)
  have hΦ_ν (y : E) : ⟪Φ y, ν y⟫_ℝ = ⟪A (ν y) (ψ y), φ y⟫_ℝ := by
    calc ⟪Φ y, ν y⟫_ℝ
        = ∑ i, ⟪bE i, ν y⟫_ℝ * ⟪A (bE i) (ψ y), φ y⟫_ℝ := by
            simp only [Φ, f, sum_inner, real_inner_smul_left]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ⟪∑ i, ⟪bE i, ν y⟫_ℝ • A (bE i) (ψ y), φ y⟫_ℝ := by
            simp [sum_inner, real_inner_smul_left]
      _ = ⟪A (∑ i, ⟪bE i, ν y⟫_ℝ • bE i) (ψ y), φ y⟫_ℝ := by
            congr 1
            have hsum := map_sum (A.flip (ψ y)) (fun i ↦ ⟪bE i, ν y⟫_ℝ • bE i) Finset.univ
            dsimp only [ContinuousLinearMap.flip_apply] at hsum
            simp only [map_smul] at hsum
            exact hsum.symm
      _ = ⟪A (ν y) (ψ y), φ y⟫_ℝ := by rw [bE.sum_repr' (ν y)]
  have hrhs_gg :
      (∫ y in TauCeti.reducedBoundary volume ⊤ (Ω : Set E),
        ⟪Φ y, ν y⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]) =
      ∫ y, ⟪φ y, A (ν y) (ψ y)⟫_ℝ ∂σ := by
    have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    rw [hfin, show (∫ y in TauCeti.reducedBoundary volume ⊤ (Ω : Set E),
        ⟪Φ y, ν y⟫_ℝ ∂μHE[d - 1]) =
        ∫ y, ⟪Φ y, ν y⟫_ℝ ∂((μHE[d - 1] : Measure E).restrict
          (TauCeti.reducedBoundary volume ⊤ (Ω : Set E))) from rfl,
      ← frontier_restrict_eq_reducedBoundary_restrict hΩ]
    exact integral_congr_ae (.of_forall fun y ↦ (hΦ_ν y).trans (real_inner_comm _ _))
  have hlhs_int1 : IntegrableOn (fun x ↦ ⟪firstOrderApply A (ψ : E → V) x, φ x⟫_ℝ)
      (Ω : Set E) volume :=
    (hAψ_int.norm.const_mul ‖φ.toBoundedContinuousFunction‖).mono'
      (continuous_inner.comp_aestronglyMeasurable₂ hAψ_int.aestronglyMeasurable
        φ.continuous.aestronglyMeasurable.restrict)
      (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
          (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have hBφ_cont : Continuous (firstOrderApply (adjointSymbolCLM A) (φ : E → W)) := by
    have hfd := hφ_c1.continuous_fderiv one_ne_zero
    simp_rw [funext (firstOrderApply_def (adjointSymbolCLM A) (φ : E → W))]; fun_prop
  obtain ⟨CB, hCB⟩ := hBφ_cont.bounded_above_of_compact_support
    (hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ.hasCompactSupport)
  have hlhs_int2 : IntegrableOn
      (fun x ↦ ⟪ψ x, firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ) (Ω : Set E) volume :=
    (hψ_int.norm.const_mul CB).mono'
      (continuous_inner.comp_aestronglyMeasurable₂ hψ_int.aestronglyMeasurable
        hBφ_cont.aestronglyMeasurable.restrict)
      (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hCB x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have hgg_lhs : (∫ x in (Ω : Set E), LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E)) =
      ∫ x in (Ω : Set E), (⟪firstOrderApply A (ψ : E → V) x, φ x⟫_ℝ +
        ⟪ψ x, firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ) :=
    integral_congr_ae (.of_forall htrace)
  change (∫ x in (Ω : Set E), LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E)) = _ at hgg
  rw [hgg_lhs, integral_add hlhs_int1 hlhs_int2, hrhs_gg] at hgg
  have hind_eq : ∫ x : E, ⟪(Ω : Set E).indicator (ψ : E → V) x,
      firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ =
      ∫ x in (Ω : Set E), ⟪ψ x, firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ := by
    have hfn (x : E) : ⟪(Ω : Set E).indicator (ψ : E → V) x,
        firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ =
        (Ω : Set E).indicator (fun y ↦ ⟪ψ y,
          firstOrderApply (adjointSymbolCLM A) (φ : E → W) y⟫_ℝ) x := by
      by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
    exact (integral_congr_ae (.of_forall hfn)).trans (integral_indicator Ω.isOpen.measurableSet)
  let m₁ : VectorMeasure E W :=
    (volume.restrict (Ω : Set E)).withDensityᵥ (firstOrderApply A (ψ : E → V))
  let m₂ : VectorMeasure E W := σ.withDensityᵥ (fun x ↦ A (ν x) (ψ x))
  have hφ_m₁ : m₁.Integrable (φ : E → W) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound φ.continuous.aestronglyMeasurable
      ‖φ.toBoundedContinuousFunction‖
      (.of_forall fun x ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm x)
  have hφ_m₂ : m₂.Integrable (φ : E → W) :=
    VectorMeasure.integrable_withDensityᵥ_of_bound φ.continuous.aestronglyMeasurable
      ‖φ.toBoundedContinuousFunction‖
      (.of_forall fun x ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm x)
  rw [hind_eq, VectorMeasure.integral_sub_vectorMeasure hφ_m₁ hφ_m₂,
    VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hAψ_int hφ_m₁,
    VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hjump_int hφ_m₂]
  have hcomm1 : (∫ x in (Ω : Set E), ⟪φ x, firstOrderApply A (ψ : E → V) x⟫_ℝ) =
      ∫ x in (Ω : Set E), ⟪firstOrderApply A (ψ : E → V) x, φ x⟫_ℝ :=
    integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  change (∫ x in (Ω : Set E), ⟪firstOrderApply A (ψ : E → V) x, φ x⟫_ℝ) +
      ∫ x in (Ω : Set E), ⟪ψ x, firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ =
    ∫ y, ⟪φ y, A (ν y) (ψ y)⟫_ℝ ∂σ at hgg
  change ∫ x in (Ω : Set E), ⟪ψ x, firstOrderApply (adjointSymbolCLM A) (φ : E → W) x⟫_ℝ =
    -((∫ x in (Ω : Set E), ⟪φ x, firstOrderApply A (ψ : E → V) x⟫_ℝ) -
      ∫ x, ⟪φ x, A (ν x) (ψ x)⟫_ℝ ∂σ)
  linarith

/-- **Reshetnyak weak* tightness for `aDerivMeasure` under strict convergence**
(proved under standard Lean axioms): if `u_n → u` strictly in $\mathrm{BV}^{\mathbb{A}}(\Omega)$,
then `∫ᵛ φ ∂[innerSL ℝ; aDerivMeasure A volume Ω (u_n n)]` converges to
`∫ᵛ φ ∂[innerSL ℝ; aDerivMeasure A volume Ω u]` for every global test field `φ ∈ 𝓓(⊤, W)`. -/
theorem tendsto_integral_aDerivMeasure_of_strictTendsto {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    {u : ℕ → E → V} {u₀ : E → V}
    (hu : ∀ n, MemBVA A volume Ω (u n)) (hu₀ : MemBVA A volume Ω u₀)
    (hstrict : StrictTendstoBVA A volume Ω u u₀ atTop)
    (φ : 𝓓((⊤ : Opens E), W)) :
    Tendsto (fun n ↦ ∫ᵛ x, φ x ∂[innerSL ℝ; aDerivMeasure A volume Ω (u n)]) atTop
      (𝓝 (∫ᵛ x, φ x ∂[innerSL ℝ; aDerivMeasure A volume Ω u₀])) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  rcases (strictTendstoBVA_iff A volume Ω u u₀ atTop).mp hstrict with ⟨hstrict_L1, hstrict_tv⟩
  let m : ℕ → VectorMeasure E W := fun n ↦ aDerivMeasure A volume Ω (u n)
  let m₀ : VectorMeasure E W := aDerivMeasure A volume Ω u₀
  have _ (n : ℕ) : IsFiniteMeasure (m n).variation :=
    isFiniteMeasure_variation_of_finiteDimensional (m n)
  have _ : IsFiniteMeasure m₀.variation := isFiniteMeasure_variation_of_finiteDimensional m₀
  have _ : m₀.variation.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let M : ℝ := ‖φ.toBoundedContinuousFunction‖ + 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_add_of_nonneg_left (norm_nonneg _))
  have hφM (x : E) : ‖φ x‖ ≤ M :=
    (φ.toBoundedContinuousFunction.norm_coe_le_norm x).trans (by dsimp [M]; linarith)
  let δ : ℝ := ε₀ / (6 * M)
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  obtain ⟨K, hKΩ, hK, hKm₀⟩ := Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt
    (μ := m₀.variation) (measure_ne_top m₀.variation _) (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) hK hKΩ
  let V₀ : Opens E := ⟨interior {x : E | χ x = 1} ∩ (Ω : Set E), isOpen_interior.inter Ω.isOpen⟩
  have hKV₀ : K ⊆ (V₀ : Set E) :=
    subset_inter (subset_interior_iff_mem_nhdsSet.mpr hχ1) hKΩ
  have hV₀Ω : V₀ ≤ Ω := inter_subset_right
  let φ_in : 𝓓(Ω, W) :=
    ⟨fun x ↦ χ x • φ x, χ.contDiff.smul φ.contDiff, χ.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left _ _).trans χ.tsupport_subset⟩
  let φ_out : E → W := fun x ↦ (1 - χ x) • φ x
  have hφ_split : (φ : E → W) = (φ_in : E → W) + φ_out := funext fun x ↦ by
    change φ x = χ x • φ x + (1 - χ x) • φ x; rw [← add_smul, add_sub_cancel, one_smul]
  have hφ_out_V₀ {x : E} (hx : x ∈ (V₀ : Set E)) : φ_out x = 0 := by
    have h1 : χ x = 1 := interior_subset hx.1
    simp [φ_out, h1]
  have hφ_out_norm (x : E) : ‖φ_out x‖ ≤ M := by
    have h1 := hχ01 x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [h1.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h1.1])).trans (hφM x)
  have h_out_bound (νm : VectorMeasure E W) [IsFiniteMeasure νm.variation]
      (hcompl : νm.variation (Ω : Set E)ᶜ = 0) :
      ‖∫ᵛ x, φ_out x ∂[innerSL ℝ; νm]‖ ≤ M * νm.variation.real ((Ω : Set E) \ (V₀ : Set E)) := by
    have hmeas_diff : MeasurableSet ((Ω : Set E) \ (V₀ : Set E)) :=
      Ω.isOpen.measurableSet.diff V₀.isOpen.measurableSet
    have hae_Ω : ∀ᵐ x ∂νm.variation, x ∈ (Ω : Set E) := by
      rw [ae_iff]
      convert hcompl using 2
    calc ‖∫ᵛ x, φ_out x ∂[innerSL ℝ; νm]‖
        ≤ ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ * ∫ x, ‖φ_out x‖ ∂νm.variation :=
          VectorMeasure.norm_integral_le_integral_norm
      _ ≤ 1 * ∫ x, ((Ω : Set E) \ (V₀ : Set E)).indicator (fun _ ↦ M) x ∂νm.variation := by
          refine mul_le_mul norm_innerSL_le_one'
            (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_const M).indicator hmeas_diff) (hae_Ω.mono fun x hxΩ ↦ ?_))
            (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
          dsimp only
          by_cases hxV : x ∈ (V₀ : Set E)
          · have hnot : x ∉ (Ω : Set E) \ (V₀ : Set E) := fun h ↦ h.2 hxV
            rw [hφ_out_V₀ hxV, norm_zero, Set.indicator_of_notMem hnot]
          · have hxmem : x ∈ (Ω : Set E) \ (V₀ : Set E) := ⟨hxΩ, hxV⟩
            rw [Set.indicator_of_mem hxmem]; exact hφ_out_norm x
      _ = M * νm.variation.real ((Ω : Set E) \ (V₀ : Set E)) := by
          rw [one_mul, integral_indicator hmeas_diff, setIntegral_const, smul_eq_mul, mul_comm]
  have h_in_tendsto : Tendsto (fun n ↦ ∫ᵛ x, φ_in x ∂[innerSL ℝ; m n]) atTop
      (𝓝 (∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀])) := by
    let φ_in1 : 𝓓^{1}(Ω, W) :=
      ⟨φ_in, φ_in.contDiff.of_le (by simp),
        φ_in.hasCompactSupport, φ_in.tsupport_subset⟩
    have heq_n (n) : ∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] =
        -∫ x, ⟪u n x, firstOrderApply (adjointSymbolCLM A) φ_in1 x⟫_ℝ := by
      have h := (hasADerivMeasure_iff.mp (hu n).hasADerivMeasure).2.2 φ_in1
      change ∫ x, ⟪u n x, firstOrderApply (adjointSymbolCLM A) φ_in1 x⟫_ℝ =
        -∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] at h
      linarith
    have heq_0 : ∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀] =
        -∫ x, ⟪u₀ x, firstOrderApply (adjointSymbolCLM A) φ_in1 x⟫_ℝ := by
      have h := (hasADerivMeasure_iff.mp hu₀.hasADerivMeasure).2.2 φ_in1
      change ∫ x, ⟪u₀ x, firstOrderApply (adjointSymbolCLM A) φ_in1 x⟫_ℝ =
        -∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀] at h
      linarith
    simp_rw [heq_n, heq_0]
    refine Filter.Tendsto.neg ?_
    set ψ_adj := firstOrderApply (adjointSymbolCLM A) φ_in1
    have hψc : Continuous ψ_adj := by
      have hfd := φ_in1.contDiff.continuous_fderiv one_ne_zero
      simp_rw [ψ_adj, funext (firstOrderApply_def (adjointSymbolCLM A) φ_in1)]; fun_prop
    have hψs := hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ_in1.hasCompactSupport
    obtain ⟨Cψ, hCψ⟩ := hψc.bounded_above_of_compact_support hψs
    have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
    have hsupp_sub : tsupport ψ_adj ⊆ (Ω : Set E) :=
      ((closure_mono (support_firstOrderApply_subset _ _)).trans
        (tsupport_fderiv_subset ℝ)).trans φ_in1.tsupport_subset
    have hint_w {w : E → V} (hw : IntegrableOn w Ω volume) :
        Integrable (fun x ↦ ⟪w x, ψ_adj x⟫_ℝ) volume :=
      (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ_adj) fun x hx ↦ by
        by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])).mp <|
        ((hw.mono_set hsupp_sub).norm.const_mul Cψ).mono'
          (continuous_inner.comp_aestronglyMeasurable₂
            (hw.mono_set hsupp_sub).aestronglyMeasurable hψc.aestronglyMeasurable.restrict)
          (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left (hCψ x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    rw [tendsto_iff_edist_tendsto_0]
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Cψ) hstrict_L1
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eDist_eq_eNorm_sub, ← integral_sub (hint_w (hu n).integrableOn) (hint_w hu₀.integrableOn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator Ω.isOpen.measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    dsimp only; rw [← inner_sub_left]
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
        ← ENNReal.ofReal_mul hCψ0]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hCψ x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    · have h0 : ψ_adj x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp_sub hm)
      simp [hx, h0]
  have hvarΩ_tendsto : Tendsto (fun n ↦ (m n).variation.real (Ω : Set E)) atTop
      (𝓝 (m₀.variation.real (Ω : Set E))) := by
    have h1 : ∀ n, (m n).variation (Ω : Set E) = aTotalVariationOn A volume Ω (u n) :=
      fun n ↦ (hu n).aDerivMeasure_variation_eq le_rfl
    have h0 : m₀.variation (Ω : Set E) = aTotalVariationOn A volume Ω u₀ :=
      hu₀.aDerivMeasure_variation_eq le_rfl
    simp_rw [Measure.real, h1, h0]
    exact (ENNReal.tendsto_toReal hu₀.aTotalVariationOn_lt_top.ne).comp hstrict_tv
  have hvarV₀_ev : ∀ᶠ n in atTop,
      m₀.variation.real (V₀ : Set E) - δ ≤ (m n).variation.real (V₀ : Set E) := by
    by_cases hle : m₀.variation.real (V₀ : Set E) ≤ δ
    · exact .of_forall fun n ↦ (by linarith : m₀.variation.real (V₀ : Set E) - δ ≤ 0).trans
        measureReal_nonneg
    · push Not at hle
      have hliminf : aTotalVariationOn A volume V₀ u₀ ≤
          liminf (fun n ↦ aTotalVariationOn A volume V₀ (u n)) atTop :=
        aTotalVariationOn_le_liminf
          (.of_forall fun n ↦ ((hu n).mono hV₀Ω).integrableOn.locallyIntegrableOn)
          (hu₀.mono hV₀Ω).integrableOn.locallyIntegrableOn fun K' _ hK'V ↦
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstrict_L1
              (fun _ ↦ zero_le) (fun _ ↦ lintegral_mono_set (hK'V.trans hV₀Ω))
      have hlt_tv : ENNReal.ofReal (m₀.variation.real (V₀ : Set E) - δ) <
          aTotalVariationOn A volume V₀ u₀ := by
        rw [← hu₀.aDerivMeasure_variation_eq hV₀Ω]
        change ENNReal.ofReal (m₀.variation.real (V₀ : Set E) - δ) < m₀.variation (V₀ : Set E)
        rw [← ENNReal.ofReal_toReal (measure_ne_top m₀.variation (V₀ : Set E))]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (show 0 < (m₀.variation (V₀ : Set E)).toReal from hδ.trans hle)).mpr
          (by rw [← measureReal_def]; linarith)
      filter_upwards [eventually_lt_of_lt_liminf (hlt_tv.trans_le hliminf)] with n hn
      have hn' : ENNReal.ofReal (m₀.variation.real (V₀ : Set E) - δ) <
          (m n).variation (V₀ : Set E) := by
        dsimp only [m]
        rwa [(hu n).aDerivMeasure_variation_eq hV₀Ω]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (m n).variation _)).mp hn'.le
  have hm₀_diff_le : m₀.variation.real ((Ω : Set E) \ (V₀ : Set E)) ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hδ.le
      ((measure_mono (sdiff_subset_sdiff_right hKV₀)).trans hKm₀.le)
  have hdiff_eq (νm : VectorMeasure E W) [IsFiniteMeasure νm.variation] :
      νm.variation.real ((Ω : Set E) \ (V₀ : Set E)) =
        νm.variation.real (Ω : Set E) - νm.variation.real (V₀ : Set E) := by
    simp only [Measure.real, measure_sdiff hV₀Ω V₀.isOpen.measurableSet.nullMeasurableSet
      (measure_ne_top νm.variation _),
      ENNReal.toReal_sub_of_le (measure_mono hV₀Ω) (measure_ne_top νm.variation _)]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_in_tendsto (M * δ) (mul_pos hM_pos hδ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hvarΩ_tendsto δ hδ
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hvarV₀_ev
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have h_mn_diff : (m n).variation.real ((Ω : Set E) \ (V₀ : Set E)) ≤ 3 * δ := by
    have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₂ n hn2)
    have h3 := hN₃ n hn3
    rw [hdiff_eq (m n)]
    have h0eq := hdiff_eq m₀
    linarith
  have hint_in (νm : VectorMeasure E W) [IsFiniteMeasure νm.variation] :
      νm.Integrable (φ_in : E → W) :=
    φ_in.continuous.integrable_of_hasCompactSupport φ_in.hasCompactSupport
  have hint_out (νm : VectorMeasure E W) [IsFiniteMeasure νm.variation] :
      νm.Integrable φ_out :=
    Integrable.of_bound ((continuous_const.sub χ.continuous).smul φ.continuous).aestronglyMeasurable
      M (.of_forall hφ_out_norm)
  have hsplit_int (νm : VectorMeasure E W) [IsFiniteMeasure νm.variation] :
      ∫ᵛ x, φ x ∂[innerSL ℝ; νm] =
        ∫ᵛ x, φ_in x ∂[innerSL ℝ; νm] + ∫ᵛ x, φ_out x ∂[innerSL ℝ; νm] := by
    conv_lhs => rw [hφ_split]
    exact VectorMeasure.integral_fun_add (hint_in νm) (hint_out νm)
  rw [Real.dist_eq, hsplit_int (m n), hsplit_int m₀]
  have htri : |(∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] + ∫ᵛ x, φ_out x ∂[innerSL ℝ; m n]) -
      (∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀] + ∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀])| ≤
      |∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀]| +
      |∫ᵛ x, φ_out x ∂[innerSL ℝ; m n]| + |∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀]| := by
    calc |(∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] + ∫ᵛ x, φ_out x ∂[innerSL ℝ; m n]) -
            (∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀] + ∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀])|
        = |(∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀]) +
            (∫ᵛ x, φ_out x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀])| := by ring_nf
      _ ≤ |∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀]| +
            |∫ᵛ x, φ_out x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀]| := abs_add_le _ _
      _ ≤ |∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀]| +
            (|∫ᵛ x, φ_out x ∂[innerSL ℝ; m n]| + |∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀]|) :=
          add_le_add_right (abs_sub _ _) _
      _ = _ := by ring
  have hb_in : |∫ᵛ x, φ_in x ∂[innerSL ℝ; m n] - ∫ᵛ x, φ_in x ∂[innerSL ℝ; m₀]| < M * δ := by
    simpa [Real.dist_eq] using hN₁ n hn1
  have hb_out_n : |∫ᵛ x, φ_out x ∂[innerSL ℝ; m n]| ≤ M * (3 * δ) := by
    have h1 := h_out_bound (m n) (hu n).hasADerivMeasure.variation_compl_domain_eq_zero
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h_mn_diff hM_pos.le)
  have hb_out_0 : |∫ᵛ x, φ_out x ∂[innerSL ℝ; m₀]| ≤ M * δ := by
    have h1 := h_out_bound m₀ hu₀.hasADerivMeasure.variation_compl_domain_eq_zero
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hm₀_diff_le hM_pos.le)
  have hsum_δ : 5 * (M * δ) < ε₀ := by
    have hMδ : M * δ = ε₀ / 6 := by
      have hM0 : M ≠ 0 := hM_pos.ne'
      dsimp [δ]; field_simp
    rw [hMδ]; linarith
  linarith

end SmoothGaussGreenAndTightness

/-! ### Section 2: Breit–Diening–Gmeineder Strict Density and Boundary Trace Theorems -/

section TraceTheoremsAndCorollaries

/-- **Breit–Diening–Gmeineder strict smooth approximation theorem**
(D. Breit, L. Diening, and F. Gmeineder, *On the trace operator for functions of bounded
$\mathbb{A}$-variation*, *Analysis & PDE* **13** (2020), no. 2, 559--594, Theorem 2.8):
for every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, every homogeneous first-order
constant-coefficient symbol `A`, and every `u : BVA A volume Ω`, there exists a sequence of smooth
compactly supported fields `ψ_n ∈ 𝓓(⊤, V)` converging strictly on `Ω` to `u`. -/
theorem bva_exists_testFunction_strictTendsto {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Omega) :
    ∃ psi : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V),
      StrictTendstoBVA A volume Omega (fun n ↦ (psi n : EuclideanSpace ℝ (Fin d) → V))
        (u : EuclideanSpace ℝ (Fin d) → V) atTop :=
  PaperLib.OperatorBV.exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain A hOmega u

/-- **Breit–Diening–Gmeineder $\mathrm{BV}^{\mathbb{A}}$ boundary trace theorem**
(D. Breit, L. Diening, and F. Gmeineder, *On the trace operator for functions of bounded
$\mathbb{A}$-variation*, *Analysis & PDE* **13** (2020), no. 2, 559--594, Theorem 1.1 &
Theorem 4.10):
for every bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ and every $\mathbb{C}$-elliptic
symbol `A`, there exists a bounded linear boundary trace operator
`T : BVA A volume Ω →L[ℝ] Lp V 1 ((μHE[d - 1]).restrict (frontier Ω))` agreeing
$\mathcal{H}^{d-1} \llcorner \partial\Omega$-a.e. with continuous functions on $\overline{\Omega}$
and sequentially continuous from strict convergence in $\mathrm{BV}^{\mathbb{A}}(\Omega)$ to the
$L^1(\partial\Omega)$ norm topology. -/
theorem bva_exists_frontierTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : BVA A volume Omega →L[ℝ]
        Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (Omega : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ (u : BVA A volume Omega) (f : EuclideanSpace ℝ (Fin d) → V),
        ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) →
        (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Omega] f →
        (T u : EuclideanSpace ℝ (Fin d) → V)
          =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (frontier (Omega : Set (EuclideanSpace ℝ (Fin d))))] f) ∧
      (∀ (u : ℕ → BVA A volume Omega) (u0 : BVA A volume Omega),
        StrictTendstoBVA A volume Omega (fun n ↦ (u n : EuclideanSpace ℝ (Fin d) → V))
          (u0 : EuclideanSpace ℝ (Fin d) → V) atTop →
        Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u0))) :=
  PaperLib.OperatorBV.exists_frontierTraceCLM_of_isCEllipticSymbol hA hOmega

/-- Canonical bounded linear boundary trace operator
`BVA A volume Ω →L[ℝ] Lp V 1 ((μHE[d - 1]).restrict (frontier Ω))` on a bounded Lipschitz domain
`Ω ⊆ ℝ^d` when `A` is $\mathbb{C}$-elliptic. -/
def bvaFrontierTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    BVA A volume Ω →L[ℝ]
      Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (bva_exists_frontierTraceCLM hA hΩ).choose

/-- `bvaFrontierTraceCLM` agrees $\mathcal{H}^{d-1} \llcorner \partial\Omega$-a.e. with any
continuous representative $f \in C(\overline{\Omega}; V)$ of
$u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$. -/
theorem bvaFrontierTraceCLM_ae_eq_of_continuousOn {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : BVA A volume Ω} {f : EuclideanSpace ℝ (Fin d) → V}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Ω] f) :
    (bvaFrontierTraceCLM hA hΩ u : EuclideanSpace ℝ (Fin d) → V)
      =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))] f :=
  (bva_exists_frontierTraceCLM hA hΩ).choose_spec.1 u f hf hu

/-- Sequential strict continuity of `bvaFrontierTraceCLM`. -/
theorem bvaFrontierTraceCLM_tendsto_of_strictTendsto {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : ℕ → BVA A volume Ω} {u₀ : BVA A volume Ω}
    (h : StrictTendstoBVA A volume Ω (fun n ↦ (u n : EuclideanSpace ℝ (Fin d) → V))
      (u₀ : EuclideanSpace ℝ (Fin d) → V) atTop) :
    Tendsto (fun n ↦ bvaFrontierTraceCLM hA hΩ (u n)) atTop (𝓝 (bvaFrontierTraceCLM hA hΩ u₀)) :=
  (bva_exists_frontierTraceCLM hA hΩ).choose_spec.2 u u₀ h

private lemma memBVA_testFunction_on_bounded {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V)) :
    MemBVA A volume Ω (ψ : EuclideanSpace ℝ (Fin d) → V) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hψ_c1 : ContDiff ℝ (1 : ℕ∞) (ψ : E → V) := ψ.contDiff.of_le (by simp)
  have hψ_int : IntegrableOn (ψ : E → V) (Ω : Set E) volume :=
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).integrableOn
  have hAψ_cont : Continuous (firstOrderApply A (ψ : E → V)) := by
    have hfd := hψ_c1.continuous_fderiv one_ne_zero
    simp_rw [funext (firstOrderApply_def A (ψ : E → V))]; fun_prop
  have hAψ_int : IntegrableOn (firstOrderApply A (ψ : E → V)) (Ω : Set E) volume :=
    (hAψ_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_firstOrderApply A ψ.hasCompactSupport)).integrableOn
  exact (hasADerivMeasure_withDensityᵥ_of_contDiffOn
    hψ_c1.contDiffOn hψ_int hAψ_int).memBVA

private lemma strictTendstoBVA_congr_ae {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} {Ω : Opens E}
    {u v : ℕ → E → V} {u₀ : E → V}
    (huv : ∀ n, u n =ᵐ[μ.restrict Ω] v n)
    (h : StrictTendstoBVA A μ Ω u u₀ atTop) :
    StrictTendstoBVA A μ Ω v u₀ atTop := by
  rcases (strictTendstoBVA_iff A μ Ω u u₀ atTop).mp h with ⟨h1, h2⟩
  exact (strictTendstoBVA_iff A μ Ω v u₀ atTop).mpr
    ⟨h1.congr fun n ↦ lintegral_congr_ae ((huv n).mono fun x hx ↦ by dsimp only; rw [hx]),
      h2.congr fun n ↦ aTotalVariationOn_congr_ae (huv n)⟩

/-- **Uniqueness of the strictly continuous boundary trace on $\mathrm{BV}^{\mathbb{A}}(\Omega)$**:
any map `S : BVA A volume Ω → Lp V 1 ((μHE[d - 1]).restrict (frontier Ω))` that agrees
$\mathcal{H}^{d-1} \llcorner \partial\Omega$-a.e. with continuous functions on $\overline{\Omega}$
and is sequentially continuous with respect to strict convergence coincides with
`bvaFrontierTraceCLM hA hΩ`. -/
theorem eq_bvaFrontierTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S : BVA A volume Ω →
      Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hS_cont : ∀ (u : BVA A volume Ω) (f : EuclideanSpace ℝ (Fin d) → V),
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Ω] f →
      (S u : EuclideanSpace ℝ (Fin d) → V)
        =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))] f)
    (hS_strict : ∀ (u : ℕ → BVA A volume Ω) (u₀ : BVA A volume Ω),
      StrictTendstoBVA A volume Ω (fun n ↦ (u n : EuclideanSpace ℝ (Fin d) → V))
        (u₀ : EuclideanSpace ℝ (Fin d) → V) atTop →
      Tendsto (fun n ↦ S (u n)) atTop (𝓝 (S u₀))) :
    S = bvaFrontierTraceCLM hA hΩ := by
  funext u₀
  obtain ⟨ψ, hψ⟩ := bva_exists_testFunction_strictTendsto A hΩ u₀
  let u_n : ℕ → BVA A volume Ω := fun n ↦
    BVA.ofFunction (ψ n) (memBVA_testFunction_on_bounded A Ω (ψ n))
  have hstrict_un : StrictTendstoBVA A volume Ω
      (fun n ↦ (u_n n : EuclideanSpace ℝ (Fin d) → V)) (u₀ : EuclideanSpace ℝ (Fin d) → V) atTop :=
    strictTendstoBVA_congr_ae (fun n ↦ (BVA.coeFn_ofFunction (ψ n) _).symm) hψ
  have heq_n (n : ℕ) : S (u_n n) = bvaFrontierTraceCLM hA hΩ (u_n n) := by
    apply Lp.ext
    exact (hS_cont (u_n n) (ψ n) (ψ n).continuous.continuousOn (BVA.coeFn_ofFunction _ _)).trans
      (bvaFrontierTraceCLM_ae_eq_of_continuousOn hA hΩ (ψ n).continuous.continuousOn
        (BVA.coeFn_ofFunction _ _)).symm
  have ht1 := hS_strict u_n u₀ hstrict_un
  have ht2 := (bvaFrontierTraceCLM_tendsto_of_strictTendsto hA hΩ hstrict_un).congr
    fun n ↦ (heq_n n).symm
  exact tendsto_nhds_unique ht1 ht2

/-! ### Section 3: Extension-by-Zero Jump Formula and Total-Variation Identities -/

/-- **Extension-by-zero distributional $\mathbb{A}$-derivative measure formula**:
for a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$, a $\mathbb{C}$-elliptic symbol `A`,
and any `u : BVA A volume Ω`, extending `u` by zero outside `Ω` yields distributional
$\mathbb{A}$-derivative measure on $\mathbb{R}^d$ equal to
`aDerivMeasure A volume Ω u - σ.withDensityᵥ (x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x))`,
where `ν = TauCeti.outerNormal volume ⊤ Ω` is the unit outer normal of `Ω`. -/
theorem hasADerivMeasure_top_indicator_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    HasADerivMeasure A volume (⊤ : Opens E)
      ((Ω : Set E).indicator (u : E → V))
      (aDerivMeasure A volume Ω (u : E → V) -
        σ.withDensityᵥ (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x))) := by
  intro E σ ν
  have _ : IsFiniteMeasure σ := isFiniteMeasure_frontier_of_isBoundedLipschitzDomain hΩ
  obtain ⟨ψ, hψ_strict⟩ := bva_exists_testFunction_strictTendsto A hΩ u
  have hψ_mem (n : ℕ) : MemBVA A volume Ω (ψ n : E → V) := memBVA_testFunction_on_bounded A Ω (ψ n)
  let u_n : ℕ → BVA A volume Ω := fun n ↦ BVA.ofFunction (ψ n) (hψ_mem n)
  have hstrict_un : StrictTendstoBVA A volume Ω (fun n ↦ (u_n n : E → V)) (u : E → V) atTop :=
    strictTendstoBVA_congr_ae (fun n ↦ (BVA.coeFn_ofFunction (ψ n) _).symm) hψ_strict
  have htr_lim := bvaFrontierTraceCLM_tendsto_of_strictTendsto hA hΩ hstrict_un
  have htr_int : Integrable (bvaFrontierTraceCLM hA hΩ u : E → V) σ :=
    L1.integrable_coeFn (bvaFrontierTraceCLM hA hΩ u)
  have hjump_int : Integrable (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) σ :=
    integrable_symbol_outerNormal_frontier A hΩ htr_int
  refine (hasADerivMeasure_iff_testFunction (A := A) (μ := volume) (Ω := ⊤)).mpr
    ⟨(u.integrableOn.integrable_indicator Ω.isOpen.measurableSet).integrableOn,
      fun s _ ↦ by rw [Opens.coe_top, Set.inter_univ], fun φ ↦ ?_⟩
  have hφ_c1 : ContDiff ℝ (1 : ℕ∞) (φ : E → W) := φ.contDiff.of_le (by simp)
  have hψn_c1 (n : ℕ) : ContDiff ℝ (1 : ℕ∞) (ψ n : E → V) := (ψ n).contDiff.of_le (by simp)
  let m_u : VectorMeasure E W := aDerivMeasure A volume Ω (u : E → V)
  let j_u : VectorMeasure E W := σ.withDensityᵥ (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x))
  let m_n (n : ℕ) : VectorMeasure E W := aDerivMeasure A volume Ω (ψ n : E → V)
  let j_n (n : ℕ) : VectorMeasure E W := σ.withDensityᵥ (fun x ↦ A (ν x) (ψ n x))
  have hm_n_eq (n : ℕ) : m_n n =
      (volume.restrict (Ω : Set E)).withDensityᵥ (firstOrderApply A (ψ n : E → V)) := by
    have hAψ_cont : Continuous (firstOrderApply A (ψ n : E → V)) := by
      have hfd := (hψn_c1 n).continuous_fderiv one_ne_zero
      simp_rw [funext (firstOrderApply_def A (ψ n : E → V))]; fun_prop
    exact aDerivMeasure_eq_withDensityᵥ_of_contDiffOn
      (hψn_c1 n).contDiffOn (hψ_mem n).integrableOn
      ((hAψ_cont.integrable_of_hasCompactSupport
        (hasCompactSupport_firstOrderApply A (ψ n).hasCompactSupport)).integrableOn)
  have hstep_n (n : ℕ) :
      ∫ x : E, ⟪(Ω : Set E).indicator (ψ n : E → V) x,
        firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
      -(∫ᵛ x, φ x ∂[innerSL ℝ; m_n n] - ∫ᵛ x, φ x ∂[innerSL ℝ; j_n n]) := by
    have hgg := ((hasADerivMeasure_iff_testFunction (A := A) (μ := volume) (Ω := ⊤)).mp
      (hasADerivMeasure_top_indicator_testFunction A hΩ (ψ n))).2.2 φ
    rw [← hm_n_eq n] at hgg
    change ∫ x : E, ⟪(Ω : Set E).indicator (ψ n : E → V) x,
        firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
      -∫ᵛ x, φ x ∂[innerSL ℝ; m_n n - j_n n] at hgg
    have _ := isFiniteMeasure_variation_of_finiteDimensional (m_n n)
    have _ := isFiniteMeasure_variation_of_finiteDimensional (j_n n)
    have h1 : (m_n n).Integrable (φ : E → W) :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have h2 : (j_n n).Integrable (φ : E → W) :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    rwa [VectorMeasure.integral_sub_vectorMeasure h1 h2] at hgg
  have hlhs_lim : Tendsto
      (fun n ↦ ∫ x : E, ⟪(Ω : Set E).indicator (ψ n : E → V) x,
        firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ) atTop
      (𝓝 (∫ x : E, ⟪(Ω : Set E).indicator (u : E → V) x,
        firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ)) := by
    set g := firstOrderApply (adjointSymbolCLM A) (φ : E → W)
    have hgc : Continuous g := by
      have hfd := hφ_c1.continuous_fderiv one_ne_zero
      simp_rw [g, funext (firstOrderApply_def (adjointSymbolCLM A) (φ : E → W))]; fun_prop
    obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support
      (hasCompactSupport_firstOrderApply (adjointSymbolCLM A) φ.hasCompactSupport)
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
    have hint_ind {w : E → V} (hw : IntegrableOn w (Ω : Set E) volume) :
        Integrable (fun x ↦ ⟪(Ω : Set E).indicator w x, g x⟫_ℝ) volume := by
      have hwi := hw.integrable_indicator Ω.isOpen.measurableSet
      exact (hwi.norm.const_mul Cg).mono'
        (continuous_inner.comp_aestronglyMeasurable₂ hwi.aestronglyMeasurable
          hgc.aestronglyMeasurable)
        (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hCg x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    rw [tendsto_iff_edist_tendsto_0]
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Cg)
      ((strictTendstoBVA_iff A volume Ω _ _ atTop).mp hψ_strict).1
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eDist_eq_eNorm_sub, ← integral_sub (hint_ind (hψ_mem n).integrableOn)
      (hint_ind u.integrableOn), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator Ω.isOpen.measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    dsimp only; rw [← inner_sub_left]
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx,
        Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul hCg0]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hCg x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    · simp [hx]
  have hm_lim := tendsto_integral_aDerivMeasure_of_strictTendsto hψ_mem u.memBVA hψ_strict φ
  have hj_lim : Tendsto (fun n ↦ ∫ᵛ x, φ x ∂[innerSL ℝ; j_n n]) atTop
      (𝓝 (∫ᵛ x, φ x ∂[innerSL ℝ; j_u])) := by
    have hφ_ju : j_u.Integrable (φ : E → W) :=
      VectorMeasure.integrable_withDensityᵥ_of_bound φ.continuous.aestronglyMeasurable
        ‖φ.toBoundedContinuousFunction‖
        (.of_forall fun x ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm x)
    have heq_ju : ∫ᵛ x, φ x ∂[innerSL ℝ; j_u] =
        ∫ x, ⟪φ x, A (ν x) (bvaFrontierTraceCLM hA hΩ u x)⟫_ℝ ∂σ :=
      VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hjump_int hφ_ju
    have heq_jn (n : ℕ) : ∫ᵛ x, φ x ∂[innerSL ℝ; j_n n] =
        ∫ x, ⟪φ x, A (ν x) (ψ n x)⟫_ℝ ∂σ := by
      have hψ_σ : Integrable (ψ n : E → V) σ :=
        Integrable.of_bound (ψ n).continuous.aestronglyMeasurable
          ‖(ψ n).toBoundedContinuousFunction‖
          (.of_forall fun x ↦ (ψ n).toBoundedContinuousFunction.norm_coe_le_norm x)
      have hjn_int := integrable_symbol_outerNormal_frontier A hΩ hψ_σ
      have hφ_jn : (j_n n).Integrable (φ : E → W) :=
        VectorMeasure.integrable_withDensityᵥ_of_bound φ.continuous.aestronglyMeasurable
          ‖φ.toBoundedContinuousFunction‖
          (.of_forall fun x ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm x)
      exact VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hjn_int hφ_jn
    rw [heq_ju]
    refine (tendsto_congr heq_jn).mpr ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htr_norm : Tendsto (fun n ↦ ‖bvaFrontierTraceCLM hA hΩ (u_n n) -
        bvaFrontierTraceCLM hA hΩ u‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htr_lim
    let K_φA : ℝ := ‖φ.toBoundedContinuousFunction‖ * ‖A‖
    have hK_lim := htr_norm.const_mul K_φA
    rw [mul_zero] at hK_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hK_lim
    have hψ_σ : Integrable (ψ n : E → V) σ :=
      Integrable.of_bound (ψ n).continuous.aestronglyMeasurable
        ‖(ψ n).toBoundedContinuousFunction‖
        (.of_forall fun x ↦ (ψ n).toBoundedContinuousFunction.norm_coe_le_norm x)
    have hjn_int := integrable_symbol_outerNormal_frontier A hΩ hψ_σ
    have hint1 : Integrable (fun x ↦ ⟪φ x, A (ν x) (ψ n x)⟫_ℝ) σ :=
      (hjn_int.norm.const_mul ‖φ.toBoundedContinuousFunction‖).mono'
        (continuous_inner.comp_aestronglyMeasurable₂ φ.continuous.aestronglyMeasurable
          hjn_int.aestronglyMeasurable)
        (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
            (norm_nonneg _)))
    have hint2 : Integrable (fun x ↦ ⟪φ x, A (ν x) (bvaFrontierTraceCLM hA hΩ u x)⟫_ℝ) σ :=
      (hjump_int.norm.const_mul ‖φ.toBoundedContinuousFunction‖).mono'
        (continuous_inner.comp_aestronglyMeasurable₂ φ.continuous.aestronglyMeasurable
          hjump_int.aestronglyMeasurable)
        (.of_forall fun x ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
            (norm_nonneg _)))
    rw [← integral_sub hint1 hint2]
    have htr_n_ae := bvaFrontierTraceCLM_ae_eq_of_continuousOn hA hΩ
      (ψ n).continuous.continuousOn (BVA.coeFn_ofFunction (ψ n) (hψ_mem n))
    let diff_tr : Lp V 1 σ := bvaFrontierTraceCLM hA hΩ (u_n n) - bvaFrontierTraceCLM hA hΩ u
    have hdiff_int : Integrable (diff_tr : E → V) σ := L1.integrable_coeFn diff_tr
    have hdiff_norm : ∫ x, ‖(diff_tr : E → V) x‖ ∂σ = ‖diff_tr‖ :=
      (L1.norm_eq_integral_norm diff_tr).symm
    calc ‖∫ x, (⟪φ x, A (ν x) (ψ n x)⟫_ℝ - ⟪φ x, A (ν x) (bvaFrontierTraceCLM hA hΩ u x)⟫_ℝ) ∂σ‖
        ≤ ∫ x, (K_φA * ‖(diff_tr : E → V) x‖) ∂σ := by
          refine norm_integral_le_of_norm_le (hdiff_int.norm.const_mul K_φA) ?_
          filter_upwards [htr_n_ae, Lp.coeFn_sub (bvaFrontierTraceCLM hA hΩ (u_n n))
              (bvaFrontierTraceCLM hA hΩ u), norm_outerNormal_ae_eq_one_frontier hΩ]
            with x hx_tr hx_sub hx_ν
          rw [← inner_sub_right, ← map_sub]
          have hsub_eq : ψ n x - bvaFrontierTraceCLM hA hΩ u x = (diff_tr : E → V) x := by
            rw [← hx_tr]; exact hx_sub.symm
          rw [hsub_eq, Real.norm_eq_abs]
          calc |⟪φ x, A (ν x) (diff_tr x)⟫_ℝ|
              ≤ ‖φ x‖ * ‖A (ν x) (diff_tr x)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖φ.toBoundedContinuousFunction‖ * ((‖A‖ * ‖ν x‖) * ‖diff_tr x‖) :=
                mul_le_mul (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
                  (((A (ν x)).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)))
                  (norm_nonneg _) (norm_nonneg _)
            _ = K_φA * ‖diff_tr x‖ := by rw [hx_ν, mul_one]; ring
      _ = K_φA * ‖diff_tr‖ := by rw [integral_const_mul, hdiff_norm]
  have hrhs_lim := (hm_lim.sub hj_lim).neg
  have heq_lim := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hstep_n n).symm)
  have _ := isFiniteMeasure_variation_of_finiteDimensional m_u
  have _ := isFiniteMeasure_variation_of_finiteDimensional j_u
  have h1 : m_u.Integrable (φ : E → W) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h2 : j_u.Integrable (φ : E → W) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rwa [VectorMeasure.integral_sub_vectorMeasure h1 h2]

/-- Extending `u : BVA A volume Ω` by zero outside a bounded Lipschitz domain `Ω` gives a
function in `MemBVA A volume ⊤` when `A` is $\mathbb{C}$-elliptic. -/
theorem memBVA_top_indicator_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Ω) :
    MemBVA A volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (u : EuclideanSpace ℝ (Fin d) → V)) :=
  (hasADerivMeasure_top_indicator_bva hA hΩ u).memBVA

/-- **Exact total-variation identity for extension by zero**:
`aTotalVariationOn A volume ⊤ (1_Ω u)` equals
`aTotalVariationOn A volume Ω u + ∫⁻_{∂Ω} ‖A[ν](tr u)‖ₑ dσ`. -/
theorem aTotalVariationOn_top_indicator_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    aTotalVariationOn A volume (⊤ : Opens E) ((Ω : Set E).indicator (u : E → V)) =
      aTotalVariationOn A volume Ω (u : E → V) +
        ∫⁻ x, ‖A (ν x) (bvaFrontierTraceCLM hA hΩ u x)‖ₑ ∂σ := by
  intro E σ ν
  have hm := hasADerivMeasure_top_indicator_bva hA hΩ u
  let m₁ : VectorMeasure E W := aDerivMeasure A volume Ω (u : E → V)
  let g : E → W := fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)
  let m₂ : VectorMeasure E W := σ.withDensityᵥ g
  have hdisj : Disjoint (Ω : Set E) (frontier (Ω : Set E)) := by
    rw [frontier, Ω.isOpen.interior_eq]; exact disjoint_sdiff_self_right
  have hσ_Ω : σ.restrict (Ω : Set E) = 0 := by
    dsimp only [σ]
    rw [Measure.restrict_restrict Ω.isOpen.measurableSet, hdisj.inter_eq, Measure.restrict_empty]
  have hm₂_Ω : m₂.variation (Ω : Set E) = 0 := by
    refine le_antisymm ?_ zero_le
    calc m₂.variation (Ω : Set E)
        ≤ (σ.withDensity fun x ↦ ‖g x‖ₑ) (Ω : Set E) :=
          Measure.le_iff'.1 (Measure.variation_withDensityᵥ_le σ g) (Ω : Set E)
      _ = ∫⁻ x in (Ω : Set E), ‖g x‖ₑ ∂σ := withDensity_apply _ Ω.isOpen.measurableSet
      _ = 0 := by rw [hσ_Ω, lintegral_zero_measure]
  have hvar_split : (m₁ - m₂).variation = m₁.variation + m₂.variation :=
    variation_sub_eq_of_disjoint_support Ω.isOpen.measurableSet
      u.memBVA.hasADerivMeasure.variation_compl_domain_eq_zero hm₂_Ω
  have hg_int : Integrable g σ :=
    integrable_symbol_outerNormal_frontier A hΩ (L1.integrable_coeFn (bvaFrontierTraceCLM hA hΩ u))
  have hm₂_univ : m₂.variation Set.univ = ∫⁻ x, ‖g x‖ₑ ∂σ := by
    rw [Measure.variation_withDensityᵥ hg_int, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  rw [← hm.variation_univ, hvar_split, add_apply, u.memBVA.aDerivMeasure_variation_univ,
    hm₂_univ]

/-- **Norm upper bound on the zero-extension total variation**:
`aTotalVariationOn A volume ⊤ (1_Ω u) ≤ aTotalVariationOn A volume Ω u + ‖A‖ₑ * ‖tr u‖ₑ`. -/
theorem aTotalVariationOn_top_indicator_bva_le_add_enorm_trace {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Ω) :
    aTotalVariationOn A volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (u : EuclideanSpace ℝ (Fin d) → V)) ≤
      aTotalVariationOn A volume Ω (u : EuclideanSpace ℝ (Fin d) → V) +
        ‖A‖ₑ * ‖bvaFrontierTraceCLM hA hΩ u‖ₑ := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
  let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
  rw [aTotalVariationOn_top_indicator_bva hA hΩ u]
  refine add_le_add_right ?_ _
  have htr_enorm : ‖bvaFrontierTraceCLM hA hΩ u‖ₑ =
      ∫⁻ x, ‖(bvaFrontierTraceCLM hA hΩ u : E → V) x‖ₑ ∂σ := by
    rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  rw [htr_enorm, ← lintegral_const_mul' _ _ eNorm_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [norm_outerNormal_ae_eq_one_frontier hΩ] with x hx
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg A)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖A (ν x) (bvaFrontierTraceCLM hA hΩ u x)‖
      ≤ ‖A (ν x)‖ * ‖bvaFrontierTraceCLM hA hΩ u x‖ := (A (ν x)).le_opNorm _
    _ ≤ (‖A‖ * ‖ν x‖) * ‖bvaFrontierTraceCLM hA hΩ u x‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖bvaFrontierTraceCLM hA hΩ u x‖ := by rw [hx, mul_one]

end TraceTheoremsAndCorollaries

end OperatorBV
