/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.Distribution

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Distributional First-Order Operators, Polynomial Maps, and Distributional Poincaré Lemma

For finite-dimensional real inner product spaces `E`, real normed spaces `V` and `W`, an open set
`Ω : Opens E`, and a constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)`, this module develops:

1. `OperatorBV.firstOrderDist`: distributional operator `A(D) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, W)`,
   orthonormal-basis independence, commutation with `lineDerivCLM`, consistency with
   `firstOrderApply A` on `C¹(Ω)`, equivalence with `HasWeakFirstOrderDerivOn`, and equivalence
   between `aTotalVariationOn = 0` and distributional `A(D) u = 0`.
2. `OperatorBV.iteratedCoordDeriv` and `OperatorBV.polyMapSubmodule`: multi-index distributional
   coordinate derivatives, finite-dimensional submodules of polynomial maps `E → V` of degree
   `≤ l`, smoothness/analyticity, vanishing of higher Haar-null polynomial maps, and the
   connected-open distributional Poincaré lemma.

## Main declarations

* `OperatorBV.firstOrderDist`, `OperatorBV.firstOrderDist_def`,
  `OperatorBV.firstOrderDist_apply_apply`, `OperatorBV.firstOrderDist_eq_sum`,
  `OperatorBV.firstOrderDist_lineDerivCLM`, `OperatorBV.lineDerivCLM_ofFun_contDiffOn`,
  `OperatorBV.firstOrderDist_ofFun_contDiffOn`, `OperatorBV.firstOrderDist_ofFun_eq_zero_iff`,
  `OperatorBV.firstOrderDist_ofFun_eq_ofFun_iff`,
  `OperatorBV.aTotalVariationOn_eq_zero_iff_firstOrderDist_eq_zero`.
* `OperatorBV.iteratedCoordDeriv`, `OperatorBV.polyMapSubmodule`,
  `OperatorBV.finiteDimensional_polyMapSubmodule`, `OperatorBV.polyMapSubmodule_mono`,
  `OperatorBV.contDiff_of_mem_polyMapSubmodule`,
  `OperatorBV.analyticOnNhd_of_mem_polyMapSubmodule`,
  `OperatorBV.iteratedFDeriv_succ_eq_zero_of_mem_polyMapSubmodule`,
  `OperatorBV.polyMap_eq_zero_of_ae_zero_of_isAddHaarMeasure`,
  `OperatorBV.polyMap_eq_zero_of_measure_pos`,
  `OperatorBV.exists_mem_polyMapSubmodule_of_forall_iteratedCoordDeriv_eq_zero`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BoundedContinuousFunction ContDiff Distributions InnerProductSpace Matrix Topology

namespace OperatorBV

/-! ### Section 1: Distributional First-Order Operator -/

section OfFunSum

private theorem ofFun_finset_sum {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) {Ω : Opens E} {ι : Type*} (s : Finset ι) (f : ι → E → V)
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) Ω μ) :
    Distribution.ofFun Ω (∑ i ∈ s, f i) μ ⊤ = ∑ i ∈ s, Distribution.ofFun Ω (f i) μ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Distribution.ofFun_zero]
  | @insert a s ha ih =>
    have hs : LocallyIntegrableOn (∑ i ∈ s, f i) Ω μ := by
      rw [show (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x from funext fun _ ↦ Finset.sum_apply _ _ _]
      exact locallyIntegrableOn_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Distribution.ofFun_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end OfFunSum

section FirstOrderDist

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The distributional first-order operator `A(D) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, W)`. -/
def firstOrderDist (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, W) :=
  ∑ i : Fin (Module.finrank ℝ E), Distribution.mapCLM (A (stdOrthonormalBasis ℝ E i)) ∘L
    (Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))

/-- Definitional expansion of `firstOrderDist`. -/
theorem firstOrderDist_def (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) :
    firstOrderDist A Ω = ∑ i : Fin (Module.finrank ℝ E),
      Distribution.mapCLM (A (stdOrthonormalBasis ℝ E i)) ∘L
        (Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) :
          𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) := (rfl)

/-- Pointwise evaluation of `firstOrderDist A Ω u` on a test function `φ : 𝓓(Ω, ℝ)`. -/
@[simp, grind =]
theorem firstOrderDist_apply_apply (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E)
    (u : 𝓓'(Ω, V)) (φ : 𝓓(Ω, ℝ)) :
    firstOrderDist A Ω u φ = -∑ i : Fin (Module.finrank ℝ E),
      A (stdOrthonormalBasis ℝ E i) (u (∂_{stdOrthonormalBasis ℝ E i} φ)) := by
  simp only [firstOrderDist_def, sum_apply, ContinuousLinearMap.comp_apply,
    Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply, map_neg, Finset.sum_neg_distrib]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem sum_bilinear_orthonormalBasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) (B : E → E → W)
    (hadd₁ : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul₁ : ∀ (c : ℝ) x z, B (c • x) z = c • B x z)
    (hadd₂ : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmul₂ : ∀ (c : ℝ) x z, B x (c • z) = c • B x z) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  let B₁ (z : E) : E →+ W :=
    { toFun := fun x ↦ B x z
      map_zero' := by simpa using hsmul₁ 0 0 z
      map_add' := fun x y ↦ hadd₁ x y z }
  let B₂ (x : E) : E →+ W :=
    { toFun := fun z ↦ B x z
      map_zero' := by simpa using hsmul₂ 0 x 0
      map_add' := fun y z ↦ hadd₂ x y z }
  calc ∑ i, B (b₁ i) (b₁ i)
      = ∑ i, ∑ j, ⟪b₂ j, b₁ i⟫_ℝ • B (b₁ i) (b₂ j) := Finset.sum_congr rfl fun i _ ↦ by
        conv_lhs => arg 2; rw [← b₂.sum_repr' (b₁ i)]
        change (B₂ (b₁ i)) (∑ j, ⟪b₂ j, b₁ i⟫_ℝ • b₂ j) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hsmul₂ _ _ _
    _ = ∑ j, ∑ i, ⟪b₁ i, b₂ j⟫_ℝ • B (b₁ i) (b₂ j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    _ = ∑ j, B (b₂ j) (b₂ j) := Finset.sum_congr rfl fun j _ ↦ by
        conv_rhs => arg 1; rw [← b₁.sum_repr' (b₂ j)]
        change _ = (B₁ (b₂ j)) (∑ i, ⟪b₁ i, b₂ j⟫_ℝ • b₁ i)
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hsmul₁ _ _ _).symm

/-- `firstOrderDist A Ω` is independent of the choice of orthonormal basis of `E`. -/
theorem firstOrderDist_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E) :
    firstOrderDist A Ω = ∑ i : ι, Distribution.mapCLM (A (b i)) ∘L
      (Distribution.lineDerivCLM (b i) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) := by
  ext u φ
  simp only [firstOrderDist_def, sum_apply, ContinuousLinearMap.comp_apply,
    Distribution.mapCLM_apply]
  refine sum_bilinear_orthonormalBasis (stdOrthonormalBasis ℝ E) b
    (fun ξ η ↦ A ξ ((Distribution.lineDerivCLM (k := ⊤) (n := ⊤) η u) φ))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [Distribution.lineDerivCLM_add, add_apply, add_apply, map_add])
    (fun _ _ _ ↦ by rw [Distribution.lineDerivCLM_smul, smul_apply, smul_apply, map_smul])

omit [FiniteDimensional ℝ E] in
private theorem distribution_lineDerivCLM_comm {Ω : Opens E} (v w : E) (u : 𝓓'(Ω, V)) :
    (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))
        ((Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u) =
      (Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))
        ((Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u) := by
  ext φ; simp only [Distribution.lineDerivCLM_apply, neg_neg]
  change u (∂_{w} (∂_{v} φ)) = u (∂_{v} (∂_{w} φ)); rw [TestFunction.lineDerivOp_comm]

omit [FiniteDimensional ℝ E] in
private theorem distribution_mapCLM_lineDerivCLM {Ω : Opens E} (L : V →L[ℝ] W) (v : E)
    (u : 𝓓'(Ω, V)) :
    Distribution.mapCLM L ((Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u) =
      (Distribution.lineDerivCLM v : 𝓓'(Ω, W) →L[ℝ] 𝓓'(Ω, W)) (Distribution.mapCLM L u) := by
  ext φ; simp only [Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply, map_neg]

/-- `firstOrderDist A Ω` commutes with distributional directional derivatives. -/
theorem firstOrderDist_lineDerivCLM (A : E →L[ℝ] (V →L[ℝ] W)) (Ω : Opens E)
    (v : E) (u : 𝓓'(Ω, V)) :
    firstOrderDist A Ω ((Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u) =
      (Distribution.lineDerivCLM v : 𝓓'(Ω, W) →L[ℝ] 𝓓'(Ω, W)) (firstOrderDist A Ω u) := by
  ext φ; simp only [firstOrderDist_def, sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    distribution_lineDerivCLM_comm, distribution_mapCLM_lineDerivCLM]

/-- For a `C¹` function `u` on `Ω` and additive Haar measure `μ`, the distributional directional
derivative of `Distribution.ofFun Ω u μ ⊤` equals the distribution of `fderiv ℝ u · v`. -/
theorem lineDerivCLM_ofFun_contDiffOn [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) (v : E) :
    (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) (Distribution.ofFun Ω u μ ⊤) =
      Distribution.ofFun Ω (fun x ↦ fderiv ℝ u x v) μ ⊤ := by
  have hu_loc : LocallyIntegrableOn u Ω μ :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hdu_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ u x v) Ω μ :=
    ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
  ext φ; rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hu_loc,
    Distribution.ofFun_apply hdu_loc]
  have hφ_deriv (x : E) : (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x =
      fderiv ℝ (φ : E → ℝ) x v := by
    rw [← TestFunction.lineDerivOp_eq_lineDerivCLM, TestFunction.lineDerivOp_apply_eq_fderiv]
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := (φ : E → ℝ))
    (f' := fun x ↦ fderiv ℝ (φ : E → ℝ) x v) (g := u) (g' := fun x ↦ fderiv ℝ u x v)
    (v := v) (by simpa only [← hφ_deriv, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul hu_loc)
    (by simpa using φ.integrable_smul hdu_loc) (by simpa using φ.integrable_smul hu_loc)
    (fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
    (fun x hx ↦ ((hu.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).hasFDerivAt.hasLineDerivAt v)
  simp only [ContinuousLinearMap.lsmul_apply] at hibp
  change -∫ x, (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x • u x ∂μ =
    ∫ x, φ x • fderiv ℝ u x v ∂μ
  simp_rw [hφ_deriv]; rw [hibp]

/-- On `C¹(Ω)` functions, `firstOrderDist A Ω` coincides with `firstOrderApply A`. -/
theorem firstOrderDist_ofFun_contDiffOn [CompleteSpace V] [CompleteSpace W]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (A : E →L[ℝ] (V →L[ℝ] W)) {Ω : Opens E} {u : E → V} (hu : ContDiffOn ℝ 1 u Ω) :
    firstOrderDist A Ω (Distribution.ofFun Ω u μ ⊤) =
      Distribution.ofFun Ω (firstOrderApply A u) μ ⊤ := by
  have hdu_loc (i : Fin (Module.finrank ℝ E)) :
      LocallyIntegrableOn (fun x ↦ fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) Ω μ :=
    ((hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
  have hAu_loc (i : Fin (Module.finrank ℝ E)) :
      LocallyIntegrableOn (fun x ↦ A (stdOrthonormalBasis ℝ E i)
        (fderiv ℝ u x (stdOrthonormalBasis ℝ E i))) Ω μ :=
    (A (stdOrthonormalBasis ℝ E i)).locallyIntegrableOn_comp (hdu_loc i)
  have hsum_loc : LocallyIntegrableOn (firstOrderApply A u) Ω μ := by
    simpa only [funext (firstOrderApply_def A u)] using
      locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦ hAu_loc i
  ext φ; simp only [firstOrderDist_def, sum_apply, ContinuousLinearMap.comp_apply,
    Distribution.mapCLM_apply, lineDerivCLM_ofFun_contDiffOn hu]
  rw [Distribution.ofFun_apply hsum_loc]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      A (stdOrthonormalBasis ℝ E i) (Distribution.ofFun Ω
        (fun x ↦ fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) μ ⊤ φ) =
      ∫ x, φ x • A (stdOrthonormalBasis ℝ E i) (fderiv ℝ u x (stdOrthonormalBasis ℝ E i)) ∂μ := by
    rw [Distribution.ofFun_apply (hdu_loc i),
      ← (A (stdOrthonormalBasis ℝ E i)).integral_comp_comm (φ.integrable_smul (hdu_loc i))]
    congr 1 with x; simp
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ φ.integrable_smul (hAu_loc i)]
  congr 1 with x; simp [firstOrderApply_def, Finset.smul_sum]

end FirstOrderDist

section FirstOrderDistInner

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem inner_firstOrderDist_ofFun_eq (A : E →L[ℝ] (V →L[ℝ] W)) {μ : Measure E}
    {Ω : Opens E} {u : E → V} (hu : LocallyIntegrableOn u Ω μ) (ψ : 𝓓(Ω, ℝ)) (w : W) :
    ⟪firstOrderDist A Ω (Distribution.ofFun Ω u μ ⊤) ψ, w⟫_ℝ =
      -∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A)
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) ψ) x⟫_ℝ ∂μ := by
  let φ : 𝓓(Ω, W) := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) ψ
  have hderiv (i : Fin (Module.finrank ℝ E)) (x : E) :
      fderiv ℝ (φ : E → W) x (stdOrthonormalBasis ℝ E i) =
        ∂_{stdOrthonormalBasis ℝ E i} ψ x • w := by
    have hfd := ((ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt.comp x
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (φ : E → W) = ⇑(ContinuousLinearMap.toSpanSingleton ℝ w) ∘ ⇑ψ from rfl, hfd,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ← TestFunction.lineDerivOp_apply_eq_fderiv]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ⟪A (stdOrthonormalBasis ℝ E i)
          (Distribution.ofFun Ω u μ ⊤ (∂_{stdOrthonormalBasis ℝ E i} ψ)), w⟫_ℝ =
        ∫ x, ⟪u x, adjointSymbolCLM A (stdOrthonormalBasis ℝ E i)
          (fderiv ℝ (φ : E → W) x (stdOrthonormalBasis ℝ E i))⟫_ℝ ∂μ := by
    rw [Distribution.ofFun_apply hu]
    have h1 := ((innerSLFlip ℝ w).comp (A (stdOrthonormalBasis ℝ E i))).integral_comp_comm
      ((∂_{stdOrthonormalBasis ℝ E i} ψ).integrable_smul hu)
    simp only [ContinuousLinearMap.comp_apply, innerSLFlip_apply_apply] at h1
    rw [← h1]; congr 1 with x
    rw [map_smul, real_inner_smul_left, hderiv, adjointSymbolCLM_apply,
      inner_adjointSymbol_right, real_inner_smul_right]
  have hint (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ ⟪u x, adjointSymbolCLM A (stdOrthonormalBasis ℝ E i)
        (fderiv ℝ (φ : E → W) x (stdOrthonormalBasis ℝ E i))⟫_ℝ) μ := by
    refine (((innerSLFlip ℝ w).comp (A (stdOrthonormalBasis ℝ E i))).integrable_comp
      ((∂_{stdOrthonormalBasis ℝ E i} ψ).integrable_smul hu)).congr (.of_forall fun x ↦ ?_)
    simp [innerSLFlip_apply_apply, hderiv, real_inner_smul_right, adjointSymbolCLM_apply,
      inner_adjointSymbol_right]
  rw [firstOrderDist_apply_apply, inner_neg_left, sum_inner]
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  congr 2 with x; rw [firstOrderApply_def, inner_sum]

omit [FiniteDimensional ℝ E] in
private theorem inner_ofFun_eq {μ : Measure E} {Ω : Opens E} {g : E → W}
    (hg : LocallyIntegrableOn g Ω μ) (ψ : 𝓓(Ω, ℝ)) (w : W) :
    ⟪Distribution.ofFun Ω g μ ⊤ ψ, w⟫_ℝ =
      ∫ x, ⟪g x, TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) ψ x⟫_ℝ ∂μ := by
  rw [Distribution.ofFun_apply hg, ← innerSLFlip_apply_apply ℝ w,
    ← (innerSLFlip ℝ w).integral_comp_comm (ψ.integrable_smul hg)]
  congr 1 with x; rw [innerSLFlip_apply_apply, real_inner_smul_left,
    show TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) ψ x = ψ x • w from rfl,
    real_inner_smul_right]

private theorem integrable_inner_compact {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure E} {Ω : Opens E} {u g : E → F} (hu : LocallyIntegrableOn u Ω μ)
    (hg : Continuous g) (hgs : HasCompactSupport g) (hgΩ : tsupport g ⊆ (Ω : Set E)) :
    Integrable (fun x ↦ ⟪u x, g x⟫_ℝ) μ := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
  have huK := hu.integrableOn_compact_subset hgΩ hgs.isCompact
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport g) fun x hx ↦ by
    by_contra hxK; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])).mp ?_
  exact Integrable.mono' (huK.norm.const_mul C) (continuous_inner.comp_aestronglyMeasurable₂
    huK.aestronglyMeasurable hg.aestronglyMeasurable.restrict) (.of_forall fun x ↦
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans_eq
      (mul_comm _ _)))

/-- For locally integrable `u` and `g` on `Ω`, `firstOrderDist A Ω (ofFun Ω u μ ⊤) = ofFun Ω g μ ⊤`
is equivalent to `HasWeakFirstOrderDerivOn A μ Ω u g`. -/
theorem firstOrderDist_ofFun_eq_ofFun_iff (A : E →L[ℝ] (V →L[ℝ] W)) {μ : Measure E}
    {Ω : Opens E} {u : E → V} {g : E → W}
    (hu : LocallyIntegrableOn u Ω μ) (hg : LocallyIntegrableOn g Ω μ) :
    firstOrderDist A Ω (Distribution.ofFun Ω u μ ⊤) = Distribution.ofFun Ω g μ ⊤ ↔
      HasWeakFirstOrderDerivOn A μ Ω u g := by
  let bW := stdOrthonormalBasis ℝ W
  rw [hasWeakFirstOrderDerivOn_iff_testFunction hu hg]; constructor
  · intro heq φ
    let ψ : Fin (Module.finrank ℝ W) → 𝓓(Ω, ℝ) := fun j ↦
      TestFunction.postcompCLM ((bW.toBasis.coord j).toContinuousLinearMap) φ
    let T : Fin (Module.finrank ℝ W) → 𝓓(Ω, W) := fun j ↦
      TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (bW j)) (ψ j)
    have hsum : ∑ j, T j = φ := TestFunction.sum_postcompCLM_toSpanSingleton_coord bW.toBasis φ
    have hsum_apply (x : E) : (φ : E → W) x = ∑ j, (T j : E → W) x := by
      conv_lhs => rw [← hsum]; simp
    have hfirst (x : E) : firstOrderApply (adjointSymbolCLM A) φ x =
        ∑ j, firstOrderApply (adjointSymbolCLM A) (T j) x := by
      conv_lhs => rw [← hsum]
      rw [firstOrderApply_def, show (⇑(∑ i, T i : 𝓓(Ω, W)) : E → W) = fun y ↦ ∑ i, (T i : E → W) y
        from funext fun y ↦ by simp, fderiv_fun_sum fun i _ ↦ (T i).contDiff.differentiable
          (by simp) x]
      simp only [sum_apply, map_sum, firstOrderApply_def]; exact Finset.sum_comm
    have hint_first (j : Fin (Module.finrank ℝ W)) :
        Integrable (fun x ↦ ⟪u x, firstOrderApply (adjointSymbolCLM A) (T j) x⟫_ℝ) μ := by
      refine integrable_inner_compact hu ?_
        (hasCompactSupport_firstOrderApply _ (T j).hasCompactSupport)
        ((closure_mono (support_firstOrderApply_subset _ _)).trans
          ((tsupport_fderiv_subset ℝ).trans (T j).tsupport_subset))
      simp_rw [funext (firstOrderApply_def _ _)]
      exact continuous_finsetSum Finset.univ fun i _ ↦ (adjointSymbolCLM A
        (stdOrthonormalBasis ℝ E i)).continuous.comp (((T j).contDiff.continuous_fderiv
          (by simp)).clm_apply continuous_const)
    simp_rw [hfirst, inner_sum]; rw [integral_finsetSum Finset.univ fun j _ ↦ hint_first j]
    conv_rhs => arg 1; arg 2; ext x; rw [hsum_apply x, inner_sum]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_inner_compact hg (T j).continuous
      (T j).hasCompactSupport (T j).tsupport_subset, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hL := inner_firstOrderDist_ofFun_eq A hu (ψ j) (bW j)
    have hR := inner_ofFun_eq hg (ψ j) (bW j)
    rw [heq] at hL; linarith
  · intro h; ext ψ; apply ext_inner_right ℝ; intro w
    rw [inner_firstOrderDist_ofFun_eq A hu ψ w, inner_ofFun_eq hg ψ w,
      h (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) ψ), neg_neg]

/-- For `u` locally integrable on `Ω`, `firstOrderDist A Ω (ofFun Ω u μ ⊤) = 0` iff `u` pairs to
`0` against `firstOrderApply (adjointSymbolCLM A) φ` for every smooth test field `φ : 𝓓(Ω, W)`. -/
theorem firstOrderDist_ofFun_eq_zero_iff (A : E →L[ℝ] (V →L[ℝ] W)) {μ : Measure E}
    {Ω : Opens E} {u : E → V} (hu : LocallyIntegrableOn u Ω μ) :
    firstOrderDist A Ω (Distribution.ofFun Ω u μ ⊤) = 0 ↔
      ∀ φ : 𝓓(Ω, W), ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ ∂μ = 0 := by
  have h := firstOrderDist_ofFun_eq_ofFun_iff A hu (locallyIntegrableOn_zero (μ := μ) (s := Ω))
  change firstOrderDist A Ω (Distribution.ofFun Ω u μ ⊤) =
      Distribution.ofFun Ω (0 : E → W) μ ⊤ ↔ HasWeakFirstOrderDerivOn A μ Ω u 0 at h
  have hz : LocallyIntegrableOn (0 : E → W) Ω μ := locallyIntegrableOn_zero
  rw [Distribution.ofFun_zero, hasWeakFirstOrderDerivOn_iff_testFunction hu hz] at h
  simpa using h

/-- For locally integrable `u` on `Ω`, vanishing of the variational `A`-total variation is
equivalent to vanishing of the distributional derivative `firstOrderDist A Ω (ofFun Ω u μ ⊤)`. -/
theorem aTotalVariationOn_eq_zero_iff_firstOrderDist_eq_zero (A : E →L[ℝ] (V →L[ℝ] W))
    {μ : Measure E} {Ω : Opens E} {u : E → V} (hu : LocallyIntegrableOn u Ω μ) :
    aTotalVariationOn A μ Ω u = 0 ↔ firstOrderDist A Ω (Distribution.ofFun Ω u μ ⊤) = 0 := by
  rw [firstOrderDist_ofFun_eq_zero_iff A hu]; constructor
  · intro htv φ
    let φ₁ : 𝓓^{1}(Ω, W) := ⟨φ, φ.contDiff.of_le (by simp), φ.hasCompactSupport, φ.tsupport_subset⟩
    have hle := ofReal_abs_integral_le_ofReal_mul_aTotalVariationOn (A := A) (μ := μ) (u := u)
      φ₁ (fun x ↦ by
        change ‖φ x‖ ≤ _
        simpa [TestFunction.coe_toBoundedContinuousFunction] using
          φ.toBoundedContinuousFunction.norm_coe_le_norm x)
    rw [htv, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro h; rw [aTotalVariationOn_eq_iSup_testFunction hu]; simp [h]

end FirstOrderDistInner

/-! ### Section 2: Iterated Coordinate Derivatives, Polynomial Maps, and Poincaré Lemma -/

section IteratedCoordDeriv

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Ω : Opens E}

/-- Iterated coordinate directional derivative `∂^α : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)` along the
standard orthonormal basis of `E`. -/
def iteratedCoordDeriv (α : Fin (Module.finrank ℝ E) → ℕ) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V) :=
  (List.finRange (Module.finrank ℝ E)).foldr (fun i T ↦
    ((Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) :
      𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ^ α i) ∘L T) (ContinuousLinearMap.id ℝ 𝓓'(Ω, V))

/-- Definitional expansion of `iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_def (α : Fin (Module.finrank ℝ E) → ℕ) :
    (iteratedCoordDeriv α : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) =
      (List.finRange (Module.finrank ℝ E)).foldr (fun i T ↦
        ((Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) :
          𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ^ α i) ∘L T) (ContinuousLinearMap.id ℝ 𝓓'(Ω, V)) := (rfl)

omit [FiniteDimensional ℝ E] in
private theorem lineDerivCLM_comp_pow_comm (v w : E) (k : ℕ) :
    (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ∘L
      ((Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ^ k) =
    ((Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ^ k) ∘L
      (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) := by
  induction k with
  | zero => ext u φ; simp
  | succ k ih =>
    have hc : (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ∘L
        (Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) =
        (Distribution.lineDerivCLM w : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ∘L
        (Distribution.lineDerivCLM v : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) := by
      ext u φ; exact congrArg (fun S : 𝓓'(Ω, V) ↦ S φ) (distribution_lineDerivCLM_comm v w u)
    rw [pow_succ', ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hc,
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]

/-- Zero multi-index derivative is the identity operator on distributions. -/
@[simp, grind =]
theorem iteratedCoordDeriv_zero (u : 𝓓'(Ω, V)) :
    iteratedCoordDeriv (0 : Fin (Module.finrank ℝ E) → ℕ) u = u := by
  rw [iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin (Module.finrank ℝ E)),
      l.foldr (fun i T ↦ ((Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) :
        𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) ^ (0 : Fin (Module.finrank ℝ E) → ℕ) i) ∘L T)
        (ContinuousLinearMap.id ℝ 𝓓'(Ω, V)) u = u from this _
  intro l; induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldr_cons, Pi.zero_apply, pow_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; exact ih

private theorem list_foldr_congr {α β : Type*} (l : List α) {F₁ F₂ : α → β → β} (b : β)
    (h : ∀ x ∈ l, F₁ x = F₂ x) : l.foldr F₁ b = l.foldr F₂ b := by
  induction l with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, h a List.mem_cons_self,
    ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

/-- Adding a unit multi-index `Pi.single i 1` composes `iteratedCoordDeriv` with
`Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i)`. -/
theorem iteratedCoordDeriv_add_single (α : Fin (Module.finrank ℝ E) → ℕ)
    (i : Fin (Module.finrank ℝ E)) (u : 𝓓'(Ω, V)) :
    iteratedCoordDeriv (α + Pi.single i 1) u =
      (Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))
        (iteratedCoordDeriv α u) := by
  classical
  let D : Fin (Module.finrank ℝ E) → 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V) :=
    fun j ↦ Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E j)
  suffices h : ∀ (l : List (Fin (Module.finrank ℝ E))), l.Nodup → i ∈ l →
      l.foldr (fun k T ↦ (D k ^ ((α + Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) k)) ∘L T)
        (ContinuousLinearMap.id ℝ 𝓓'(Ω, V)) =
      D i ∘L l.foldr (fun k T ↦ (D k ^ α k) ∘L T) (ContinuousLinearMap.id ℝ 𝓓'(Ω, V)) by
    exact congrArg (fun T : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V) ↦ T u)
      (h (List.finRange _) (List.nodup_finRange _) (List.mem_finRange i))
  intro l hnd hi; induction l with
  | nil => simp at hi
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    rcases List.mem_cons.mp hi with rfl | hitl
    · have heq : tl.foldr
          (fun k T ↦ (D k ^ ((α + Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) k)) ∘L T)
          (ContinuousLinearMap.id ℝ 𝓓'(Ω, V)) =
          tl.foldr (fun k T ↦ (D k ^ α k) ∘L T) (ContinuousLinearMap.id ℝ 𝓓'(Ω, V)) := by
        apply list_foldr_congr; intro k hk
        have hki : k ≠ i := fun h0 ↦ ha_not (h0 ▸ hk); simp [hki]
      rw [List.foldr_cons, heq, Pi.add_apply, Pi.single_eq_same, pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      conv_rhs => rw [List.foldr_cons]
    · have hai : a ≠ i := fun h0 ↦ ha_not (h0 ▸ hitl)
      rw [List.foldr_cons, Pi.add_apply, Pi.single_eq_of_ne hai, add_zero, ih htl_nd hitl]
      conv_rhs => rw [List.foldr_cons]
      dsimp only [D]; rw [← ContinuousLinearMap.comp_assoc, ← lineDerivCLM_comp_pow_comm,
        ContinuousLinearMap.comp_assoc]

/-- Single-coordinate derivative `iteratedCoordDeriv (Pi.single i 1)`. -/
@[simp] theorem iteratedCoordDeriv_single (i : Fin (Module.finrank ℝ E)) (u : 𝓓'(Ω, V)) :
    iteratedCoordDeriv (Pi.single i 1) u =
      (Distribution.lineDerivCLM (stdOrthonormalBasis ℝ E i) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u := by
  simpa using iteratedCoordDeriv_add_single (0 : Fin (Module.finrank ℝ E) → ℕ) i u

private theorem exists_multiIndex_eq_add_single {d n : ℕ} {α : Fin d → ℕ}
    (hα : ∑ i, α i = n + 1) :
    ∃ (i : Fin d) (α' : Fin d → ℕ), (∑ j, α' j = n) ∧ α = α' + Pi.single i 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! hall; rw [Finset.sum_eq_zero fun i _ ↦ hall i] at hα; omega
  let α' : Fin d → ℕ := Function.update α i (α i - 1)
  have hα_eq : α = α' + Pi.single i 1 := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [α', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
    · simp [α', hj]
  have hsum : ∑ j, α j = ∑ j, α' j + ∑ j, (Pi.single i 1 : Fin d → ℕ) j := by
    conv_lhs => rw [hα_eq]; exact Finset.sum_add_distrib
  have h1 : ∑ j, (Pi.single i 1 : Fin d → ℕ) j = 1 := by simp [Pi.single_apply]
  rw [h1] at hsum; exact ⟨i, α', by omega, hα_eq⟩

private theorem multiIndex_eq_zero_of_sum_eq_zero {d : ℕ} {α : Fin d → ℕ} (hα : ∑ i, α i = 0) :
    α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
  (hα ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private theorem iteratedCoordDeriv_add_aux : ∀ (n : ℕ) (α β : Fin (Module.finrank ℝ E) → ℕ),
    (∑ i, α i = n) → ∀ (u : 𝓓'(Ω, V)),
      iteratedCoordDeriv (α + β) u = iteratedCoordDeriv α (iteratedCoordDeriv β u)
  | 0, α, β, hα, u => by
    rw [multiIndex_eq_zero_of_sum_eq_zero hα, zero_add, iteratedCoordDeriv_zero]
  | n + 1, α, β, hα, u => by
    obtain ⟨i, α', hα', hα_eq⟩ := exists_multiIndex_eq_add_single hα
    rw [hα_eq, add_assoc, add_comm (Pi.single i 1), ← add_assoc, iteratedCoordDeriv_add_single,
      iteratedCoordDeriv_add_aux n α' β hα', iteratedCoordDeriv_add_single]

/-- Additivity of `iteratedCoordDeriv` in the multi-index. -/
theorem iteratedCoordDeriv_add (α β : Fin (Module.finrank ℝ E) → ℕ) (u : 𝓓'(Ω, V)) :
    iteratedCoordDeriv (α + β) u = iteratedCoordDeriv α (iteratedCoordDeriv β u) :=
  iteratedCoordDeriv_add_aux (∑ i, α i) α β rfl u

private theorem iteratedCoordDeriv_mapCLM_aux (L : V →L[ℝ] W) (u : 𝓓'(Ω, V)) :
    ∀ (n : ℕ) (γ : Fin (Module.finrank ℝ E) → ℕ), (∑ i, γ i = n) →
      iteratedCoordDeriv γ (Distribution.mapCLM L u) =
        Distribution.mapCLM L (iteratedCoordDeriv γ u)
  | 0, γ, hγ => by rw [multiIndex_eq_zero_of_sum_eq_zero hγ, iteratedCoordDeriv_zero,
      iteratedCoordDeriv_zero]
  | n + 1, γ, hγ => by
    obtain ⟨i, γ', hγ', hγ_eq⟩ := exists_multiIndex_eq_add_single hγ
    rw [hγ_eq, iteratedCoordDeriv_add_single, iteratedCoordDeriv_mapCLM_aux L u n γ' hγ',
      ← distribution_mapCLM_lineDerivCLM, ← iteratedCoordDeriv_add_single]

/-- `iteratedCoordDeriv` commutes with `Distribution.mapCLM`. -/
theorem iteratedCoordDeriv_mapCLM (L : V →L[ℝ] W) (α : Fin (Module.finrank ℝ E) → ℕ)
    (u : 𝓓'(Ω, V)) :
    iteratedCoordDeriv α (Distribution.mapCLM L u) =
      Distribution.mapCLM L (iteratedCoordDeriv α u) :=
  iteratedCoordDeriv_mapCLM_aux L u (∑ i, α i) α rfl

end IteratedCoordDeriv

section PolyMapSubmodule

variable (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V]

/-- The real vector space of polynomial maps `E → V` of total degree at most `l`. -/
def polyMapSubmodule (l : ℕ) : Submodule ℝ (E → V) :=
  Submodule.span ℝ { f : E → V | ∃ (α : Fin (Module.finrank ℝ E) → ℕ) (v : V),
    (∑ i, α i ≤ l) ∧ f = fun x ↦ (∏ i, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (α i)) • v }

variable {E V}

/-- Membership characterization for `polyMapSubmodule`. -/
theorem polyMapSubmodule_def (l : ℕ) : polyMapSubmodule E V l = Submodule.span ℝ
    { f : E → V | ∃ (α : Fin (Module.finrank ℝ E) → ℕ) (v : V),
      (∑ i, α i ≤ l) ∧ f = fun x ↦ (∏ i, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (α i)) • v } := (rfl)

/-- Monotonicity of `polyMapSubmodule` in the degree bound `l`. -/
theorem polyMapSubmodule_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    polyMapSubmodule E V l₁ ≤ polyMapSubmodule E V l₂ :=
  Submodule.span_mono fun _ ⟨α, v, hα, hf⟩ ↦ ⟨α, v, hα.trans h, hf⟩

/-- Every constant map lies in `polyMapSubmodule E V l`. -/
theorem const_mem_polyMapSubmodule (v : V) (l : ℕ) : (fun _ : E ↦ v) ∈ polyMapSubmodule E V l :=
  Submodule.subset_span ⟨0, v, by simp, funext fun _ ↦ by simp⟩

private theorem finite_multiIndex_sum_le (d l : ℕ) : ({ α : Fin d → ℕ | ∑ i, α i ≤ l }).Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Iic l).subset fun _ hα i ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα

/-- `polyMapSubmodule E V l` is finite-dimensional whenever `V` is finite-dimensional. -/
theorem finiteDimensional_polyMapSubmodule [FiniteDimensional ℝ V] (l : ℕ) :
    FiniteDimensional ℝ (polyMapSubmodule E V l) := by
  let bE := stdOrthonormalBasis ℝ E; let bV := Module.finBasis ℝ V
  let S_deg : Set (Fin (Module.finrank ℝ E) → ℕ) := { α | ∑ i, α i ≤ l }
  let _ : Finite S_deg := (finite_multiIndex_sum_le _ l).to_subtype
  let gen : S_deg × Fin (Module.finrank ℝ V) → (E → V) :=
    fun p x ↦ (∏ i, ⟪bE i, x⟫_ℝ ^ (p.1.val i)) • bV p.2
  have hspan : polyMapSubmodule E V l = Submodule.span ℝ (Set.range gen) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨α, v, hα, rfl⟩
      rw [show (fun x ↦ (∏ i, ⟪bE i, x⟫_ℝ ^ (α i)) • v) =
          ∑ j, bV.repr v j • gen (⟨α, hα⟩, j) from funext fun x ↦ by
        conv_lhs => rw [← bV.sum_repr v]
        simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, gen]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rintro _ ⟨⟨⟨α, hα⟩, j⟩, rfl⟩; exact Submodule.subset_span ⟨α, bV j, hα, rfl⟩
  rw [hspan]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)

end PolyMapSubmodule

section PolyMapCalculus

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every polynomial map in `polyMapSubmodule E V l` is `C^∞`. -/
theorem contDiff_of_mem_polyMapSubmodule {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) : ContDiff ℝ ∞ P := by
  induction hP using Submodule.span_induction with
  | mem _ h => rcases h with ⟨α, v, _, rfl⟩; exact (contDiff_prod fun i _ ↦
      ((innerSL ℝ (stdOrthonormalBasis ℝ E i)).contDiff).pow (α i)).smul contDiff_const
  | zero => exact contDiff_const (c := (0 : V))
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul c _ _ hf => exact hf.const_smul c

omit [FiniteDimensional ℝ E] in
private theorem analyticOnNhd_finset_prod {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ ∏ i ∈ s, f i x) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every polynomial map in `polyMapSubmodule E V l` is real-analytic everywhere on `E`. -/
theorem analyticOnNhd_of_mem_polyMapSubmodule {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) : AnalyticOnNhd ℝ P Set.univ := by
  induction hP using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨α, v, _, rfl⟩
    exact (analyticOnNhd_finset_prod Finset.univ fun i _ ↦
      ((innerSL ℝ (stdOrthonormalBasis ℝ E i)).analyticOnNhd Set.univ).pow (α i)).smul
      (analyticOnNhd_const (v := v))
  | zero => exact analyticOnNhd_const
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul _ _ _ hf => exact analyticOnNhd_const.smul hf

/-- Postcomposing a polynomial map with a continuous linear map preserves `polyMapSubmodule`. -/
theorem comp_mem_polyMapSubmodule (L : V →L[ℝ] W) {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) : (fun x ↦ L (P x)) ∈ polyMapSubmodule E W l := by
  induction hP using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨α, v, hα, rfl⟩
    rw [polyMapSubmodule_def]
    exact Submodule.subset_span ⟨α, L v, hα, funext fun x ↦ by simp [map_smul]⟩
  | zero => rw [show (fun x : E ↦ L ((0 : E → V) x)) = 0 from funext fun _ ↦ map_zero L]
            exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    rw [show (fun x ↦ L ((f + g) x)) = (fun x ↦ L (f x)) + (fun x ↦ L (g x)) from
      funext fun x ↦ map_add L (f x) (g x)]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    rw [show (fun x ↦ L ((c • f) x)) = c • (fun x ↦ L (f x)) from
      funext fun x ↦ map_smul L c (f x)]; exact Submodule.smul_mem _ c hf

/-- Any `P ∈ polyMapSubmodule E V 0` is a constant function. -/
theorem exists_eq_const_of_mem_polyMapSubmodule_zero {P : E → V}
    (hP : P ∈ polyMapSubmodule E V 0) : ∃ c : V, P = fun _ ↦ c := by
  induction hP using Submodule.span_induction with
  | mem _ h => rcases h with ⟨α, v, hα, rfl⟩; exact ⟨v, funext fun x ↦ by
      simp [multiIndex_eq_zero_of_sum_eq_zero (Nat.eq_zero_of_le_zero hα)]⟩
  | zero => exact ⟨0, rfl⟩
  | add _ _ _ _ hf hg => rcases hf with ⟨c₁, rfl⟩; rcases hg with ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, rfl⟩
  | smul r _ _ hf => rcases hf with ⟨c, rfl⟩; exact ⟨r • c, rfl⟩

private theorem hasFDerivAt_coordProd (α : Fin (Module.finrank ℝ E) → ℕ) (x : E) :
    HasFDerivAt (fun z : E ↦ ∏ i, ⟪stdOrthonormalBasis ℝ E i, z⟫_ℝ ^ (α i))
      (∑ i : Fin (Module.finrank ℝ E),
        ((∏ j ∈ Finset.univ.erase i, ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ (α j)) *
          ((α i : ℝ) * ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (α i - 1))) •
          innerSL ℝ (stdOrthonormalBasis ℝ E i)) x := by
  have hfac (i : Fin (Module.finrank ℝ E)) := by
    simpa [nsmul_eq_mul] using
      ((innerSL ℝ (stdOrthonormalBasis ℝ E i)).hasFDerivAt (x := x)).pow (α i)
  simpa only [smul_smul] using HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hfac i)

/-- The directional derivative of `P ∈ polyMapSubmodule E V (l + 1)` lies in
`polyMapSubmodule E V l`. -/
theorem fderiv_apply_mem_polyMapSubmodule_of_mem_succ {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V (l + 1)) (y : E) :
    (fun x ↦ fderiv ℝ P x y) ∈ polyMapSubmodule E V l := by
  classical
  let bE := stdOrthonormalBasis ℝ E
  induction hP using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨α, v, hα, rfl⟩
    have hfd (x : E) : fderiv ℝ (fun z : E ↦ (∏ i, ⟪bE i, z⟫_ℝ ^ (α i)) • v) x y =
        ∑ i : Fin (Module.finrank ℝ E), if α i = 0 then 0 else ((α i : ℝ) * ⟪bE i, y⟫_ℝ) •
          ((∏ j, ⟪bE j, x⟫_ℝ ^ (Function.update α i (α i - 1) j)) • v) := by
      rw [((hasFDerivAt_coordProd α x).smul_const v).fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, sum_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : α i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hpe : (∏ j ∈ Finset.univ.erase i, ⟪bE j, x⟫_ℝ ^ (α j)) * ⟪bE i, x⟫_ℝ ^ (α i - 1) =
            ∏ j, ⟪bE j, x⟫_ℝ ^ (Function.update α i (α i - 1) j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
            mul_comm]
          exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])
        simp only [smul_smul]; congr 1; dsimp only [bE] at hpe ⊢; rw [← hpe]; ring
    rw [show (fun x ↦ fderiv ℝ (fun z ↦ (∏ i, ⟪bE i, z⟫_ℝ ^ (α i)) • v) x y) =
        ∑ i : Fin (Module.finrank ℝ E), fun x ↦ if α i = 0 then 0 else
          ((α i : ℝ) * ⟪bE i, y⟫_ℝ) •
            ((∏ j, ⟪bE j, x⟫_ℝ ^ (Function.update α i (α i - 1) j)) • v) from
      funext fun x ↦ by simp [hfd x]]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : α i = 0
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
    · simp only [hi, ↓reduceIte]
      refine Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Function.update α i (α i - 1), v, ?_, rfl⟩)
      have heq : ∑ j ∈ Finset.univ.erase i, Function.update α i (α i - 1) j =
          ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      have hsum : ∑ j, Function.update α i (α i - 1) j + 1 = ∑ j, α j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ α (Finset.mem_univ i), Function.update_self, heq]; omega
      omega
  | zero => rw [show (fun x ↦ fderiv ℝ (0 : E → V) x y) = 0 from funext fun x ↦ by simp]
            exact Submodule.zero_mem _
  | add f g hf hg ihf ihg =>
    rw [show (fun x ↦ fderiv ℝ (f + g) x y) = (fun x ↦ fderiv ℝ f x y) + (fun x ↦ fderiv ℝ g x y)
      from funext fun x ↦ by simp [fderiv_add ((contDiff_of_mem_polyMapSubmodule hf).differentiable
        (by simp) x) ((contDiff_of_mem_polyMapSubmodule hg).differentiable (by simp) x)]]
    exact Submodule.add_mem _ ihf ihg
  | smul c f hf ihf =>
    rw [show (fun x ↦ fderiv ℝ (c • f) x y) = c • (fun x ↦ fderiv ℝ f x y) from funext fun x ↦ by
      simp [fderiv_const_smul ((contDiff_of_mem_polyMapSubmodule hf).differentiable (by simp) x)]]
    exact Submodule.smul_mem _ _ ihf

/-- The `(l + 1)`-st iterated Fréchet derivative of any `P ∈ polyMapSubmodule E V l` vanishes. -/
theorem iteratedFDeriv_succ_eq_zero_of_mem_polyMapSubmodule {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) : iteratedFDeriv ℝ (l + 1) P = 0 := by
  induction l generalizing P with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_eq_const_of_mem_polyMapSubmodule_zero hP
    rw [show (fun _ : E ↦ c) = Function.const E c from rfl]
    exact iteratedFDeriv_const_of_ne (Nat.succ_ne_zero 0) c
  | succ l ih =>
    ext x m; rw [iteratedFDeriv_succ_apply_right]
    let g := ContinuousLinearMap.apply ℝ V (m (Fin.last (l + 1)))
    have hcd : ContDiffAt ℝ (l + 1) (fderiv ℝ P) x :=
      ((contDiff_of_mem_polyMapSubmodule hP).fderiv_right (m := ↑(l + 1)) (by simp)).contDiffAt
    have hcomp := congrFun (congrArg DFunLike.coe (g.iteratedFDeriv_comp_left hcd le_rfl))
      (Fin.init m)
    have hzero := ih (fderiv_apply_mem_polyMapSubmodule_of_mem_succ hP (m (Fin.last (l + 1))))
    have heval : iteratedFDeriv ℝ (l + 1) (g ∘ fderiv ℝ P) x (Fin.init m) = 0 := by
      rw [show (g ∘ fderiv ℝ P) = fun y ↦ fderiv ℝ P y (m (Fin.last (l + 1))) from rfl, hzero]
      simp
    rw [hcomp] at heval; simpa [g] using heval

/-- Every `P ∈ polyMapSubmodule E V l` has `firstOrderApply A P ∈ polyMapSubmodule E W l`. -/
theorem firstOrderApply_mem_polyMapSubmodule (A : E →L[ℝ] (V →L[ℝ] W)) {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) : firstOrderApply A P ∈ polyMapSubmodule E W l := by
  rw [show firstOrderApply A P = ∑ i : Fin (Module.finrank ℝ E),
      fun x ↦ A (stdOrthonormalBasis ℝ E i) (fderiv ℝ P x (stdOrthonormalBasis ℝ E i)) from
    funext fun x ↦ by simp [firstOrderApply_def]]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  cases l with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_eq_const_of_mem_polyMapSubmodule_zero hP
    rw [show (fun x : E ↦ A (stdOrthonormalBasis ℝ E i)
        (fderiv ℝ (fun _ ↦ c) x (stdOrthonormalBasis ℝ E i))) = 0 from funext fun x ↦ by simp]
    exact Submodule.zero_mem _
  | succ l =>
    exact polyMapSubmodule_mono (Nat.le_succ l)
      (comp_mem_polyMapSubmodule (A (stdOrthonormalBasis ℝ E i))
        (fderiv_apply_mem_polyMapSubmodule_of_mem_succ hP (stdOrthonormalBasis ℝ E i)))

end PolyMapCalculus

section PolyMapMeasureZero

private theorem exists_mvPolynomial_of_mem_polyMapSubmodule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {l : ℕ} {P : E → ℝ} (hP : P ∈ polyMapSubmodule E ℝ l) :
    ∃ p : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ,
      ∀ x : E, P x = MvPolynomial.eval (fun i ↦ ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ) p := by
  induction hP using Submodule.span_induction with
  | mem _ h => rcases h with ⟨α, r, _, rfl⟩
               exact ⟨MvPolynomial.C r * ∏ i, (MvPolynomial.X i) ^ (α i),
                 fun x ↦ by simp [mul_comm]⟩
  | zero => exact ⟨0, fun _ ↦ by simp⟩
  | add _ _ _ _ hf hg =>
    rcases hf with ⟨p, hp⟩; rcases hg with ⟨q, hq⟩; exact ⟨p + q, fun x ↦ by simp [hp x, hq x]⟩
  | smul c _ _ hf =>
    rcases hf with ⟨p, hp⟩; exact ⟨MvPolynomial.C c * p, fun x ↦ by simp [hp x]⟩

/-- Any polynomial map `P ∈ polyMapSubmodule E V l` vanishing almost everywhere on a set `S` of
positive additive Haar measure vanishes identically on `E`. -/
theorem polyMap_eq_zero_of_ae_zero_of_isAddHaarMeasure
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure E} [μ.IsAddHaarMeasure] {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) {S : Set E} (hS : μ S ≠ 0)
    (hPS : P =ᵐ[μ.restrict S] 0) : P = 0 := by
  let bE := stdOrthonormalBasis ℝ E
  let φ : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := bE.toBasis.equivFunL
  have hφ_apply (x : E) (i : Fin (Module.finrank ℝ E)) : φ x i = ⟪bE i, x⟫_ℝ := by
    simp [φ, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hqmp := φ.toContinuousAddEquiv.quasiMeasurePreserving_addHaar μ volume
  have hdual : ∀ ℓ : StrongDual ℝ V, ∀ x : E, ℓ (P x) = 0 := by
    intro ℓ
    obtain ⟨p, hp⟩ := exists_mvPolynomial_of_mem_polyMapSubmodule (comp_mem_polyMapSubmodule ℓ hP)
    let Z : Set E := {x | ℓ (P x) = 0}
    have hZ_closed : IsClosed Z :=
      isClosed_eq (ℓ.continuous.comp (contDiff_of_mem_polyMapSubmodule hP).continuous)
        continuous_const
    have hZc_null : μ (Zᶜ ∩ S) = 0 := by
      rw [← Measure.restrict_apply hZ_closed.measurableSet.compl, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hPS] with x hx; simp [Z, hx]
    have hZ_pos : μ Z ≠ 0 := by
      intro hZ0
      have hsub : S ⊆ Z ∪ (Zᶜ ∩ S) := fun x hx ↦ by by_cases hxZ : x ∈ Z <;> simp [hxZ, hx]
      exact hS (le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans <| by
        rw [hZ0, hZc_null, add_zero])) zero_le)
    have hZ_eq : Z = φ ⁻¹' {y : Fin (Module.finrank ℝ E) → ℝ | MvPolynomial.eval y p = 0} := by
      ext x
      have hcoord : (fun i ↦ ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ) = φ x :=
        funext fun i ↦ (hφ_apply x i).symm
      simp [Z, hp x, hcoord]
    have hp0 : p = 0 := by
      by_contra hne
      exact hZ_pos (hZ_eq ▸ hqmp.preimage_null (MvPolynomial.volume_setOfPred_eval_eq_zero p hne))
    intro x; rw [hp x, hp0, map_zero]
  ext x; exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ hdual ℓ x

/-- Any polynomial map `P ∈ polyMapSubmodule E V l` vanishing almost everywhere on a set `S` of
positive Lebesgue measure (`volume S ≠ 0`) vanishes identically on `E`. -/
theorem polyMap_eq_zero_of_measure_pos
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : ℕ} {P : E → V} (hP : P ∈ polyMapSubmodule E V l) {S : Set E}
    (hS : (volume : Measure E) S ≠ 0) (hPS : P =ᵐ[(volume : Measure E).restrict S] 0) : P = 0 :=
  polyMap_eq_zero_of_ae_zero_of_isAddHaarMeasure hP hS hPS

end PolyMapMeasureZero

section DistributionalPoincare

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def taylorPolyMap (β : Fin (Module.finrank ℝ E) → ℕ) (c : V) (x : E) : V :=
  (∏ i, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (β i) / ((β i).factorial : ℝ)) • c

private theorem contDiff_taylorPolyMap (β : Fin (Module.finrank ℝ E) → ℕ) (c : V) :
    ContDiff ℝ ∞ (taylorPolyMap (E := E) β c) :=
  (contDiff_prod fun i _ ↦
    ((innerSL ℝ (stdOrthonormalBasis ℝ E i)).contDiff.pow (β i)).div_const _).smul contDiff_const

private theorem taylorPolyMap_mem (β : Fin (Module.finrank ℝ E) → ℕ) (c : V) :
    taylorPolyMap (E := E) β c ∈ polyMapSubmodule E V (∑ i, β i) := by
  rw [show taylorPolyMap (E := E) β c = (∏ i, ((β i).factorial : ℝ)⁻¹) •
      (fun x ↦ (∏ i, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (β i)) • c) from funext fun x ↦ by
    simp only [taylorPolyMap, Pi.smul_apply, smul_smul, Finset.prod_inv_distrib,
      div_eq_mul_inv, Finset.prod_mul_distrib]; ring_nf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, c, le_rfl, rfl⟩)

private theorem fderiv_taylorPolyMap_basis (β : Fin (Module.finrank ℝ E) → ℕ) (c : V)
    (j : Fin (Module.finrank ℝ E)) (x : E) :
    fderiv ℝ (taylorPolyMap (E := E) β c) x (stdOrthonormalBasis ℝ E j) =
      if β j = 0 then 0 else taylorPolyMap (E := E) (Function.update β j (β j - 1)) c x := by
  have heq : taylorPolyMap (E := E) β c = (∏ i, ((β i).factorial : ℝ)⁻¹) •
      fun z ↦ (∏ i, ⟪stdOrthonormalBasis ℝ E i, z⟫_ℝ ^ (β i)) • c := funext fun z ↦ by
    simp only [taylorPolyMap, Pi.smul_apply, smul_smul, Finset.prod_inv_distrib, div_eq_mul_inv,
      Finset.prod_mul_distrib]; ring_nf
  have hfd_sm := ((hasFDerivAt_coordProd β x).smul_const c).const_smul
    (∏ i, ((β i).factorial : ℝ)⁻¹)
  rw [heq, hfd_sm.fderiv]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, sum_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [(stdOrthonormalBasis ℝ E).inner_eq_one, mul_one]
    by_cases hj : β j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hfac_eq : (∏ i, ((β i).factorial : ℝ)⁻¹) * (β j : ℝ) =
          ∏ i, ((Function.update β j (β j - 1) i).factorial : ℝ)⁻¹ := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hpe_fac : ∏ i ∈ Finset.univ.erase j,
              ((Function.update β j (β j - 1) i).factorial : ℝ)⁻¹ =
            ∏ i ∈ Finset.univ.erase j, ((β i).factorial : ℝ)⁻¹ :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ
            (fun i ↦ ((Function.update β j (β j - 1) i).factorial : ℝ)⁻¹) (Finset.mem_univ j),
          hpe_fac, Function.update_self, hk, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      have hprod_eq : (∏ i ∈ Finset.univ.erase j, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (β i)) *
            ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ (β j - 1) =
          ∏ i, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (Function.update β j (β j - 1) i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
          mul_comm]
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      have hRHS : taylorPolyMap (E := E) (Function.update β j (β j - 1)) c x =
          ((∏ i, ((Function.update β j (β j - 1) i).factorial : ℝ)⁻¹) *
            ∏ i, ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ ^ (Function.update β j (β j - 1) i)) • c := by
        simp only [taylorPolyMap, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
          mul_comm]
      rw [hRHS, ← hfac_eq, ← hprod_eq, smul_smul]; congr 1; ring
  · intro i _ hij; simp [(stdOrthonormalBasis ℝ E).inner_eq_zero hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem iteratedCoordDeriv_ofFun_taylorPolyMap [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E} (c : V) :
    ∀ (n : ℕ) (γ : Fin (Module.finrank ℝ E) → ℕ), (∑ i, γ i = n) →
      ∀ (β : Fin (Module.finrank ℝ E) → ℕ),
        iteratedCoordDeriv γ (Distribution.ofFun Ω (taylorPolyMap (E := E) β c) μ ⊤) =
          if ∀ i, γ i ≤ β i then Distribution.ofFun Ω (taylorPolyMap (E := E) (β - γ) c) μ ⊤
          else 0
  | 0, γ, hγ, β => by
    have h0 := multiIndex_eq_zero_of_sum_eq_zero hγ; subst h0
    have hsub0 : β - (0 : Fin (Module.finrank ℝ E) → ℕ) = β := funext fun _ ↦ Nat.sub_zero _
    rw [hsub0]; simp
  | n + 1, γ, hγ, β => by
    classical
    obtain ⟨j, γ', hγ', hγ_eq⟩ := exists_multiIndex_eq_add_single hγ
    rw [hγ_eq, iteratedCoordDeriv_add_single,
      iteratedCoordDeriv_ofFun_taylorPolyMap μ c n γ' hγ' β]
    by_cases hnot : ∀ i, (γ' + Pi.single j 1 : Fin (Module.finrank ℝ E) → ℕ) i ≤ β i
    · have hle : ∀ i, γ' i ≤ β i := fun i ↦ le_trans (Nat.le_add_right (γ' i) _) (hnot i)
      rw [ite_eq_left hle, ite_eq_left hnot]
      rw [lineDerivCLM_ofFun_contDiffOn
        ((contDiff_taylorPolyMap (β - γ') c).of_le (by simp)).contDiffOn]
      have hderiv : (fun x ↦ fderiv ℝ (taylorPolyMap (E := E) (β - γ') c) x
          (stdOrthonormalBasis ℝ E j)) = if β j - γ' j = 0 then (0 : E → V)
          else taylorPolyMap (E := E) (Function.update (β - γ') j ((β - γ') j - 1)) c := by
        ext x; rw [fderiv_taylorPolyMap_basis, Pi.sub_apply]; split_ifs <;> rfl
      rw [hderiv]
      have hne0 : β j - γ' j ≠ 0 := by
        have hj := hnot j; simp only [Pi.add_apply, Pi.single_eq_same] at hj; omega
      have hupd : Function.update (β - γ') j ((β - γ') j - 1) = β - (γ' + Pi.single j 1) := by
        ext i; by_cases hij : i = j
        · subst hij; simp only [Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; omega
        · simp [hij]
      rw [ite_eq_right hne0, hupd]
    · rw [ite_eq_right hnot]
      by_cases hle : ∀ i, γ' i ≤ β i
      · rw [ite_eq_left hle]
        rw [lineDerivCLM_ofFun_contDiffOn
          ((contDiff_taylorPolyMap (β - γ') c).of_le (by simp)).contDiffOn]
        have hderiv : (fun x ↦ fderiv ℝ (taylorPolyMap (E := E) (β - γ') c) x
            (stdOrthonormalBasis ℝ E j)) = if β j - γ' j = 0 then (0 : E → V)
            else taylorPolyMap (E := E) (Function.update (β - γ') j ((β - γ') j - 1)) c := by
          ext x; rw [fderiv_taylorPolyMap_basis, Pi.sub_apply]; split_ifs <;> rfl
        have hsub0 : β j - γ' j = 0 := by
          by_contra hne0
          apply hnot; intro i; by_cases hij : i = j
          · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
          · simp [hij, hle i]
        rw [hderiv, ite_eq_left hsub0, Distribution.ofFun_zero]
      · rw [ite_eq_right hle, map_zero]

/-- **Connected-open distributional Poincaré lemma**: if `Ω` is nonempty and connected, `μ` is an
additive Haar measure, `V` is complete, and all `(l + 1)`-st coordinate derivatives of `u` vanish
on `Ω`, then `u` is integration against a polynomial map in `polyMapSubmodule E V l`. -/
theorem exists_mem_polyMapSubmodule_of_forall_iteratedCoordDeriv_eq_zero
    [CompleteSpace V] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩ : IsConnected (Ω : Set E)) (l : ℕ) (u : 𝓓'(Ω, V))
    (hu : ∀ α : Fin (Module.finrank ℝ E) → ℕ, (∑ i, α i = l + 1) → iteratedCoordDeriv α u = 0) :
    ∃ P ∈ polyMapSubmodule E V l, u = Distribution.ofFun Ω P μ ⊤ := by
  classical
  let bE := stdOrthonormalBasis ℝ E
  induction l generalizing u with
  | zero =>
    have hconst : ∀ v : E, ∂_{v} u = 0 := fun v ↦ by
      rw [← bE.sum_repr' v, lineDerivOp_left_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [lineDerivOp_left_smul]
      have h0 := hu (Pi.single i 1) (by simp [Pi.single_apply])
      rw [iteratedCoordDeriv_single] at h0
      change ⟪bE i, v⟫_ℝ • (Distribution.lineDerivCLM (bE i) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V)) u = 0
      rw [h0, smul_zero]
    obtain ⟨c, hc, -⟩ := u.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero μ hΩ hconst
    exact ⟨fun _ ↦ c, const_mem_polyMapSubmodule c 0, hc⟩
  | succ l ih =>
    let S_deg : Set (Fin (Module.finrank ℝ E) → ℕ) := { β | ∑ i, β i = l + 1 }
    have hS_fin : S_deg.Finite := (finite_multiIndex_sum_le _ (l + 1)).subset fun _ hβ ↦ le_of_eq hβ
    have hcoeff : ∀ β ∈ hS_fin.toFinset, ∃ c : V,
        iteratedCoordDeriv β u = Distribution.ofFun Ω (fun _ ↦ c) μ ⊤ := fun β hβ ↦ by
      have hβ_sum : ∑ i, β i = l + 1 := (Set.Finite.mem_toFinset hS_fin).mp hβ
      have hconst : ∀ v : E, ∂_{v} (iteratedCoordDeriv β u) = 0 := fun v ↦ by
        rw [← bE.sum_repr' v, lineDerivOp_left_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [lineDerivOp_left_smul]
        have hsum : ∑ j, (β + Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) j = (l + 1) + 1 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, hβ_sum]
          rw [show ∑ j, (Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) j = 1 by
            simp [Pi.single_apply]]
        have h0 := hu (β + Pi.single i 1) hsum
        rw [iteratedCoordDeriv_add_single] at h0
        change ⟪bE i, v⟫_ℝ • (Distribution.lineDerivCLM (bE i) : 𝓓'(Ω, V) →L[ℝ] 𝓓'(Ω, V))
          (iteratedCoordDeriv β u) = 0
        rw [h0, smul_zero]
      obtain ⟨c, hc, -⟩ :=
        (iteratedCoordDeriv β u).existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero
          μ hΩ hconst
      exact ⟨c, hc⟩
    choose c hc using hcoeff
    let Q : E → V :=
      fun x ↦ ∑ β ∈ hS_fin.toFinset.attach, taylorPolyMap (E := E) β.val (c β.val β.property) x
    have hQ_eq : Q = ∑ β ∈ hS_fin.toFinset.attach, taylorPolyMap (E :=
        E) β.val (c β.val β.property) :=
      funext fun x ↦ by simp [Q]
    have hQ_mem : Q ∈ polyMapSubmodule E V (l + 1) := by
      rw [hQ_eq]; refine Submodule.sum_mem _ fun β _ ↦ ?_
      rw [← (Set.Finite.mem_toFinset hS_fin).mp β.property]; exact taylorPolyMap_mem β.val
          (c β.val β.property)
    have hQ_ofFun : Distribution.ofFun Ω Q μ ⊤ = ∑ β ∈ hS_fin.toFinset.attach,
        Distribution.ofFun Ω (taylorPolyMap (E := E) β.val (c β.val β.property)) μ ⊤ := by
      rw [hQ_eq]; exact ofFun_finset_sum μ hS_fin.toFinset.attach _ fun β _ ↦
        (contDiff_taylorPolyMap β.val _).continuous.continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet
    have hQ_deriv : ∀ γ : Fin (Module.finrank ℝ E) → ℕ, (∑ i, γ i = l + 1) →
        iteratedCoordDeriv γ (Distribution.ofFun Ω Q μ ⊤) = iteratedCoordDeriv γ u := fun γ hγ ↦ by
      have hγ_mem : γ ∈ hS_fin.toFinset := (Set.Finite.mem_toFinset hS_fin).mpr hγ
      rw [hQ_ofFun, map_sum]
      have hterm (β : { β // β ∈ hS_fin.toFinset }) :
          iteratedCoordDeriv γ
              (Distribution.ofFun Ω (taylorPolyMap (E := E) β.val (c β.val β.property)) μ ⊤) =
            if γ = β.val then Distribution.ofFun Ω (fun _ ↦ c β.val β.property) μ ⊤ else 0 := by
        rw [iteratedCoordDeriv_ofFun_taylorPolyMap μ (c β.val β.property) (l + 1) γ hγ β.val]
        have hβ_sum : ∑ i, β.val i = l + 1 := (Set.Finite.mem_toFinset hS_fin).mp β.property
        by_cases hγβ : γ = β.val
        · subst hγβ
          simp only [le_rfl, implies_true, ↓reduceIte,
            show β.val - β.val = 0 from funext fun _ ↦ Nat.sub_self _]
          exact congrArg (fun f ↦ Distribution.ofFun Ω f μ ⊤)
            (funext fun x ↦ by simp [taylorPolyMap])
        · have hnot : ¬ ∀ i, γ i ≤ β.val i := fun hle ↦
            hγβ ((Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp
              (hγ.trans hβ_sum.symm) |> fun h ↦ funext fun i ↦ h i (Finset.mem_univ i))
          simp only [hγβ, hnot, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_eq_single ⟨γ, hγ_mem⟩]
      · simp [hc γ hγ_mem]
      · intro β _ hne; simp [show γ ≠ β.val from fun h0 ↦ hne (Subtype.ext h0.symm)]
      · intro hmem; exact absurd (Finset.mem_attach _ ⟨γ, hγ_mem⟩) hmem
    obtain ⟨P₀, hP₀_mem, hP₀_eq⟩ := ih (u - Distribution.ofFun Ω Q μ ⊤) fun γ hγ ↦ by
      rw [map_sub, hQ_deriv γ hγ, sub_self]
    refine ⟨P₀ + Q, Submodule.add_mem _ (polyMapSubmodule_mono (Nat.le_succ l) hP₀_mem) hQ_mem, ?_⟩
    rw [Distribution.ofFun_add
        ((contDiff_of_mem_polyMapSubmodule hP₀_mem).continuous.continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet)
        ((contDiff_of_mem_polyMapSubmodule hQ_mem).continuous.continuousOn.locallyIntegrableOn
          Ω.isOpen.measurableSet),
      ← hP₀_eq, sub_add_cancel]

end DistributionalPoincare

end OperatorBV

end
