module

public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Diagonal Pseudo-Riemannian Metrics, Euler–Lagrange Calculus, and Clairaut Conservation

This module develops smooth coordinate diagonal pseudo-Riemannian metrics on open coordinate
domains $U \subseteq \mathbb{R}^n$, their Euler–Lagrange geodesic equivalence, Noether / Clairaut
conservation laws, a general Clairaut converse for 1D-dependent diagonal metrics, the reduced 1D
radial energy equation, and non-vacuity and sharpness witnesses.

## Main declarations

- `PaperLib.PseudoEuclidean.diagBilinCLM`, `PaperLib.PseudoEuclidean.diagBilinCLM_apply`,
  `PaperLib.PseudoEuclidean.isSymm_diagBilinCLM`,
  `PaperLib.PseudoEuclidean.nondegenerate_diagBilinCLM`,
  `PaperLib.PseudoEuclidean.diagContMDiffMetric`,
  `PaperLib.PseudoEuclidean.diagContMDiffMetric_apply`,
  `PaperLib.PseudoEuclidean.diagContMDiffMetric_chartMetric`: smooth diagonal coordinate metric
  carrier on an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`.
- `PaperLib.PseudoEuclidean.diagLagrangian`, `PaperLib.PseudoEuclidean.diagMomentum`,
  `PaperLib.PseudoEuclidean.hasDerivAt_diagMomentum`,
  `PaperLib.PseudoEuclidean.hasDerivAt_diagLagrangian`,
  `PaperLib.PseudoEuclidean.diagContMDiffMetric_curveVelocityWithin`,
  `PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange`,
  `PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_iff_accel`: Lagrangian, conjugate
  momenta, curve speed pairing, and equivalence with the coordinate Euler–Lagrange equations.
- `PaperLib.PseudoEuclidean.diagMetric_hasDerivAt_lagrangian_eq_zero`,
  `PaperLib.PseudoEuclidean.diagMetric_lagrangian_const_on_Ioo`,
  `PaperLib.PseudoEuclidean.diagMetric_cyclic_momentum_const_on_Ioo`,
  `PaperLib.PseudoEuclidean.dense_deriv_ne_zero_iff_not_eqOn_const`,
  `PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_of_cyclic`,
  `PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_of_clairaut_on`,
  `PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_of_clairaut`,
  `PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_of_clairaut_dense`,
  `PaperLib.PseudoEuclidean.diagMetric_reduced_radial_energy`: energy conservation, Noether
  cyclic-momentum conservation, the general Clairaut converse, and the reduced radial energy
  identity.
- `PaperLib.PseudoEuclidean.exists_diagMetric_geodesic_nonconst_noncyclic_momentum`: non-vacuity
  witness for a Lorentzian warped metric geodesic with non-constant non-cyclic momentum.

## References

* Fatma Almaz, *The physical approach on the surfaces of rotation in E24*, arXiv:2108.06064
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Bundle Manifold PseudoEuclidean TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

namespace PaperLib.PseudoEuclidean

section DiagonalBilinear

/-- Continuous bilinear form `(u, v) ↦ ∑ i, w i * u i * v i` on `Fin n → ℝ`. -/
@[expose] noncomputable def diagBilinCLM {n : ℕ} (w : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, w i •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.diagBilinCLM`. -/
theorem diagBilinCLM_def {n : ℕ} (w : Fin n → ℝ) :
    diagBilinCLM w = ∑ i : Fin n, w i •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) := rfl

/-- Coordinate sum formula for `PaperLib.PseudoEuclidean.diagBilinCLM`. -/
@[simp, grind =] theorem diagBilinCLM_apply {n : ℕ} (w u v : Fin n → ℝ) :
    diagBilinCLM w u v = ∑ i : Fin n, w i * u i * v i := by
  simp [diagBilinCLM_def, mul_assoc]

/-- Identification of `(diagBilinCLM w).toBilinForm` with `PseudoEuclidean.signedBilinForm w`. -/
theorem diagBilinCLM_toBilinForm {n : ℕ} (w : Fin n → ℝ) :
    (diagBilinCLM w).toBilinForm = signedBilinForm w := by ext u v; simp

/-- Identification of `diagBilinCLM w u v` with `PseudoEuclidean.signedInner w u v`. -/
theorem diagBilinCLM_eq_signedInner {n : ℕ} (w u v : Fin n → ℝ) :
    diagBilinCLM w u v = signedInner w u v := by simp

/-- Symmetry of `PaperLib.PseudoEuclidean.diagBilinCLM` for every weight vector `w`. -/
theorem isSymm_diagBilinCLM {n : ℕ} (w : Fin n → ℝ) : (diagBilinCLM w).toBilinForm.IsSymm := by
  rw [diagBilinCLM_toBilinForm]; exact isSymm_signedBilinForm w

/-- Nondegeneracy characterization of `PaperLib.PseudoEuclidean.diagBilinCLM`:
`(diagBilinCLM w).toBilinForm` is nondegenerate if and only if every weight `w i` is nonzero. -/
@[simp, grind =] theorem nondegenerate_diagBilinCLM {n : ℕ} (w : Fin n → ℝ) :
    (diagBilinCLM w).toBilinForm.Nondegenerate ↔ ∀ i : Fin n, w i ≠ 0 := by
  classical
  constructor
  · intro hnd i hwi
    have h0 := congr_fun (hnd.1 (Pi.single i 1) fun v ↦ by
      simp [ContinuousLinearMap.toBilinForm_apply, Pi.single_apply, hwi]) i
    simp at h0
  · intro hw
    have hleft : ∀ u : Fin n → ℝ,
        (∀ v : Fin n → ℝ, (diagBilinCLM w).toBilinForm u v = 0) → u = 0 := by
      intro u hu; ext i
      have hi := hu (Pi.single i 1)
      simp [ContinuousLinearMap.toBilinForm_apply, Pi.single_apply] at hi
      exact hi.resolve_left (hw i)
    exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (isSymm_diagBilinCLM w).eq v u ▸ hv u⟩

end DiagonalBilinear

section DiagonalMetricManifold

private noncomputable def coordTangentEquiv {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (x : U) : TangentSpace 𝓘(ℝ, Fin n → ℝ) x ≃L[ℝ] (Fin n → ℝ) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).trans
    (NormedSpace.fromTangentSpace (x : Fin n → ℝ))

private lemma coordTangentEquiv_apply {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    coordTangentEquiv x v =
      NormedSpace.fromTangentSpace (x : Fin n → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x v) := rfl

private noncomputable def diagMetricBilinAt {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ :=
  (coordTangentEquiv x).symm.arrowCongr
    ((coordTangentEquiv x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (diagBilinCLM (g x))

private lemma diagMetricBilinAt_apply {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    diagMetricBilinAt g U x u v =
      diagBilinCLM (g x) (coordTangentEquiv x u) (coordTangentEquiv x v) := rfl

private lemma extChartAt_opens_eq_coe {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (x y : U) : extChartAt 𝓘(ℝ, Fin n → ℝ) x y = (y : Fin n → ℝ) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma mem_baseSet_trivializationAt_opens {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (x₀ y : U) :
    y ∈ (trivializationAt (Fin n → ℝ)
      (TangentSpace 𝓘(ℝ, Fin n → ℝ) : U → Type _) x₀).baseSet := by
  simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

private lemma trivializationAt_symm_opens_eq {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (x₀ y : U) (u : Fin n → ℝ) :
    NormedSpace.fromTangentSpace (y : Fin n → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) y
        ((trivializationAt (Fin n → ℝ)
          (TangentSpace 𝓘(ℝ, Fin n → ℝ) : U → Type _) x₀).symm y u)) = u := by
  have hy₀ : y ∈ (chartAt (Fin n → ℝ) x₀).source := by
    simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  have hsymm : (trivializationAt (Fin n → ℝ)
      (TangentSpace 𝓘(ℝ, Fin n → ℝ) : U → Type _) x₀).symm y u =
      (trivializationAt (Fin n → ℝ)
        (TangentSpace 𝓘(ℝ, Fin n → ℝ) : U → Type _) x₀).symmL ℝ y u :=
    (Trivialization.symmL_apply _ (mem_baseSet_trivializationAt_opens U x₀ y) u).symm
  rw [hsymm, TangentBundle.symmL_trivializationAt_eq_core hy₀,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  change ((tangentBundleCore 𝓘(ℝ, Fin n → ℝ) U).coordChange (achart (Fin n → ℝ) x₀)
    (achart (Fin n → ℝ) y) y) u = u
  have htc : tangentCoordChange 𝓘(ℝ, Fin n → ℝ) x₀ y y = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [tangentCoordChange_def]
    have heq : (extChartAt 𝓘(ℝ, Fin n → ℝ) y ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm) =ᶠ[
        nhds (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ y)] id := by
      have hU : (U : Set (Fin n → ℝ)) ∈ nhds (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ y) := by
        rw [extChartAt_opens_eq_coe]; exact U.isOpen.mem_nhds y.property
      filter_upwards [hU] with z _
      have hzt : z ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target := by
        rwa [Opens.extChartAt_opens_target]
      have hcoe : ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z : Fin n → ℝ) = z := by
        rw [Opens.coe_extChartAt_symm_apply U x₀ hzt]; simp
      rw [Function.comp_apply, extChartAt_opens_eq_coe, hcoe, id_eq]
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, heq.fderiv_eq, fderiv_id]
  rw [tangentBundleCore_coordChange_achart, ← tangentCoordChange_def, htc,
    ContinuousLinearMap.id_apply]

private lemma contDiffOn_sum_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U : Set E}
    {f : E → Fin n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (B : Fin n → F) :
    ContDiffOn ℝ ∞ (fun q ↦ ∑ i : Fin n, f q i • B i) U := by
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hi : ContDiffOn ℝ ∞ (fun q ↦ f q i) U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp_contDiffOn hf
  exact hi.smul contDiffOn_const

private lemma contDiffOn_diagBilinCLM {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun q ↦ diagBilinCLM (g q)) U :=
  contDiffOn_sum_smul hg fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)

private lemma contMDiff_diagMetricBilinAt {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ)
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)) ∞
      (fun x : U ↦ TotalSpace.mk' ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) x
        (diagMetricBilinAt g U x)) := by
  intro x₀; rw [contMDiffAt_section_iff]; simp only [hom_trivializationAt_apply]
  have heq : (fun y : U ↦
      ContinuousLinearMap.inCoordinates (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ))
        ((Fin n → ℝ) →L[ℝ] ℝ) (fun z : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) z →L[ℝ] ℝ)
        x₀ y x₀ y (diagMetricBilinAt g U y)) = fun y : U ↦ diagBilinCLM (g y) := by
    funext y; ext u v
    have hy₀ := mem_baseSet_trivializationAt_opens U x₀ y
    rw [inCoordinates_apply_eq₂ hy₀ hy₀ (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rw [diagMetricBilinAt_apply, coordTangentEquiv_apply, coordTangentEquiv_apply,
      trivializationAt_symm_opens_eq, trivializationAt_symm_opens_eq]
  rw [heq]
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin n → ℝ)
      𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ∞
      (fun q : Fin n → ℝ ↦ diagBilinCLM (g q)) (x₀ : Fin n → ℝ) :=
    ((contDiffOn_diagBilinCLM hg).contDiffAt (U.isOpen.mem_nhds x₀.property)).contMDiffAt
  exact hcomp.comp x₀ (contMDiff_subtypeVal x₀)

/-- Smooth nondegenerate coordinate diagonal metric on an open subset
`U : TopologicalSpace.Opens (Fin n → ℝ)` induced by `g : (Fin n → ℝ) → Fin n → ℝ` that is
smooth and entrywise nonzero on `U`. -/
noncomputable def diagContMDiffMetric {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (hg : ContDiffOn ℝ ∞ g U)
    (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U) where
  toContMDiffSection := ⟨diagMetricBilinAt g U, contMDiff_diagMetricBilinAt hg⟩
  symm x := ⟨fun u v ↦ (isSymm_diagBilinCLM (g x)).eq _ _⟩
  nondegenerate x := by
    have hnd_x := (nondegenerate_diagBilinCLM (g x)).mpr (hnd x.val x.property)
    have hleft : ∀ u : TangentSpace 𝓘(ℝ, Fin n → ℝ) x,
        (∀ v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x, diagMetricBilinAt g U x u v = 0) → u = 0 := by
      intro u hu; apply (coordTangentEquiv x).injective; rw [map_zero]
      refine hnd_x.1 (coordTangentEquiv x u) fun w ↦ ?_
      simpa [diagMetricBilinAt] using hu ((coordTangentEquiv x).symm w)
    exact ⟨fun u hu ↦ hleft u fun v ↦ hu v,
      fun v hv ↦ hleft v fun u ↦ (isSymm_diagBilinCLM (g x)).eq _ _ ▸ hv u⟩

/-- Pointwise evaluation formula for `PaperLib.PseudoEuclidean.diagContMDiffMetric`. -/
@[simp] theorem diagContMDiffMetric_apply {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (hg : ContDiffOn ℝ ∞ g U)
    (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    diagContMDiffMetric g U hg hnd x u v =
      diagBilinCLM (g x)
        (NormedSpace.fromTangentSpace (x : Fin n → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x u))
        (NormedSpace.fromTangentSpace (x : Fin n → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x v)) := by
  rfl

/-- Chart reading of `PaperLib.PseudoEuclidean.diagContMDiffMetric`: on `U`, the chart metric at
any point `x₀ : U` reduces identically to `diagBilinCLM (g z)`. -/
@[simp] theorem diagContMDiffMetric_chartMetric {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (hg : ContDiffOn ℝ ∞ g U)
    (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0) (x₀ : U) {z : Fin n → ℝ} (hz : z ∈ U) :
    (diagContMDiffMetric g U hg hnd).chartMetric x₀ z = diagBilinCLM (g z) := by
  have hzt : z ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).target := by rwa [Opens.extChartAt_opens_target]
  have hcoe : ((extChartAt 𝓘(ℝ, Fin n → ℝ) x₀).symm z : Fin n → ℝ) = z := by
    rw [Opens.coe_extChartAt_symm_apply U x₀ hzt]; simp
  ext u v
  rw [(diagContMDiffMetric g U hg hnd).chartMetric_apply hzt u v, diagContMDiffMetric_apply,
    trivializationAt_symm_opens_eq, trivializationAt_symm_opens_eq, hcoe]

end DiagonalMetricManifold

section EulerLagrangeCalculus

/-- Kinetic Lagrangian `L(q, v) = (1 / 2) * ∑ i, g q i * v i ^ 2` of a diagonal metric `g`. -/
@[expose] noncomputable def diagLagrangian {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (q v : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, g q i * v i ^ 2

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.diagLagrangian`. -/
theorem diagLagrangian_def {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q v : Fin n → ℝ) :
    diagLagrangian g q v = (1 / 2 : ℝ) * ∑ i : Fin n, g q i * v i ^ 2 := rfl

/-- Vanishing of `diagLagrangian` at zero velocity. -/
@[simp] theorem diagLagrangian_zero_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ) :
    diagLagrangian g q 0 = 0 := by simp [diagLagrangian_def]

/-- Homogeneity of degree `2` of `diagLagrangian` in the velocity argument. -/
@[simp] theorem diagLagrangian_smul_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ)
    (c : ℝ) (v : Fin n → ℝ) :
    diagLagrangian g q (c • v) = c ^ 2 * diagLagrangian g q v := by
  simp only [diagLagrangian_def, Pi.smul_apply, smul_eq_mul, mul_pow]
  have h : ∑ i : Fin n, g q i * (c ^ 2 * v i ^ 2) = c ^ 2 * ∑ i : Fin n, g q i * v i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]; ring

/-- Sign invariance of `diagLagrangian` under velocity negation. -/
@[simp] theorem diagLagrangian_neg_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q v : Fin n → ℝ) :
    diagLagrangian g q (-v) = diagLagrangian g q v := by simp [diagLagrangian_def]

/-- Relation between `diagLagrangian` and `diagBilinCLM`. -/
theorem diagLagrangian_eq_half_diagBilinCLM {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (q v : Fin n → ℝ) :
    diagLagrangian g q v = (1 / 2 : ℝ) * diagBilinCLM (g q) v v := by
  simp only [diagLagrangian_def, diagBilinCLM_apply]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Conjugate momentum `p_k = ∂L / ∂v^k = g q k * v k` of a diagonal metric `g`. -/
@[expose] noncomputable def diagMomentum {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q v : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  g q k * v k

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.diagMomentum`. -/
theorem diagMomentum_def {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q v : Fin n → ℝ) (k : Fin n) :
    diagMomentum g q v k = g q k * v k := rfl

/-- Vanishing of `diagMomentum` at zero velocity. -/
@[simp] theorem diagMomentum_zero_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ)
    (k : Fin n) : diagMomentum g q 0 k = 0 := by simp [diagMomentum_def]

/-- Velocity additivity of `diagMomentum`. -/
@[simp] theorem diagMomentum_add_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ)
    (q v₁ v₂ : Fin n → ℝ) (k : Fin n) :
    diagMomentum g q (v₁ + v₂) k = diagMomentum g q v₁ k + diagMomentum g q v₂ k := by
  simp [diagMomentum_def, mul_add]

/-- Velocity scalar homogeneity of `diagMomentum`. -/
@[simp] theorem diagMomentum_smul_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ)
    (c : ℝ) (v : Fin n → ℝ) (k : Fin n) :
    diagMomentum g q (c • v) k = c * diagMomentum g q v k := by
  simp only [diagMomentum_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Velocity negation equivariance of `diagMomentum`. -/
@[simp] theorem diagMomentum_neg_vel {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q v : Fin n → ℝ)
    (k : Fin n) : diagMomentum g q (-v) k = -diagMomentum g q v k := by simp [diagMomentum_def]

/-- Pairing momenta with velocity recovers twice the Lagrangian. -/
theorem sum_diagMomentum_mul {n : ℕ} (g : (Fin n → ℝ) → Fin n → ℝ) (q v : Fin n → ℝ) :
    ∑ k : Fin n, diagMomentum g q v k * v k = 2 * diagLagrangian g q v := by
  simp only [diagMomentum_def, diagLagrangian_def]
  rw [show ∑ k : Fin n, g q k * v k * v k = ∑ k : Fin n, g q k * v k ^ 2 from
    Finset.sum_congr rfl fun k _ ↦ by ring]
  ring

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (Function.update x j) (Pi.single j 1) (x j) := by
  classical
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa using hasDerivAt_id' (x i)
  · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (x j) (x i)

/-- For a differentiable scalar function `f : (Fin n → ℝ) → ℝ`, its Fréchet derivative on a
coordinate basis vector `Pi.single j 1` equals `coordPartialScalar j f x`. -/
theorem fderiv_pi_single_eq_coordPartialScalar {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    fderiv ℝ f x (Pi.single j 1) = coordPartialScalar j f x := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x j) (hasDerivAt_update x j)
    (Function.update_eq_self j x).symm
  exact hcomp.coordPartialScalar_eq.symm

/-- Coordinate expansion of the Fréchet derivative of a differentiable scalar function
`f : (Fin n → ℝ) → ℝ` via `PseudoEuclidean.coordPartialScalar`. -/
theorem fderiv_apply_eq_sum_coordPartialScalar {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ j : Fin n, coordPartialScalar j f x * v j := by
  classical
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, fderiv_pi_single_eq_coordPartialScalar hf j, mul_comm]

/-- Chain rule along a curve `q : ℝ → Fin n → ℝ` for a differentiable scalar function
`f : (Fin n → ℝ) → ℝ`, expressed in terms of `PseudoEuclidean.coordPartialScalar`. -/
theorem hasDerivAt_comp_coordPartialScalar {n : ℕ} {f : (Fin n → ℝ) → ℝ} {q : ℝ → Fin n → ℝ}
    {v : Fin n → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f (q s)) (hq : HasDerivAt q v s) :
    HasDerivAt (fun r ↦ f (q r)) (∑ j : Fin n, coordPartialScalar j f (q s) * v j) s := by
  rw [← fderiv_apply_eq_sum_coordPartialScalar hf v]
  exact hf.hasFDerivAt.comp_hasDerivAt s hq

private lemma contDiffAt_deriv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ → E} {s : ℝ} (hq : ContDiffAt ℝ 2 q s) :
    ContDiffAt ℝ 1 (deriv q) s := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hq.fderiv_right (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private lemma hasDerivAt_metric_comp {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U)
    {q : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {s : ℝ} (hqU : q s ∈ U) (hq : HasDerivAt q v s)
    (k : Fin n) :
    HasDerivAt (fun r ↦ g (q r) k)
      (∑ j : Fin n, coordPartialScalar j (fun y ↦ g y k) (q s) * v j) s :=
  hasDerivAt_comp_coordPartialScalar
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).differentiableAt.comp
      (q s) ((hg.contDiffAt (U.isOpen.mem_nhds hqU)).differentiableAt (by simp))) hq

/-- Exact derivative formula for the conjugate momentum `s ↦ diagMomentum g (q s) (deriv q s) k`
along a `C²` curve `q : ℝ → Fin n → ℝ` passing through `U`. -/
theorem hasDerivAt_diagMomentum {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U)
    {q : ℝ → Fin n → ℝ} {s : ℝ} (hqU : q s ∈ U) (hq : ContDiffAt ℝ 2 q s) (k : Fin n) :
    HasDerivAt (fun r ↦ diagMomentum g (q r) (deriv q r) k)
      (g (q s) k * deriv (deriv q) s k +
        (∑ j : Fin n, coordPartialScalar j (fun y ↦ g y k) (q s) * deriv q s j) *
          deriv q s k) s := by
  have hq1 := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hqd := ((contDiffAt_deriv_of_contDiffAt_two hq).differentiableAt one_ne_zero).hasDerivAt
  refine ((hasDerivAt_metric_comp hg hqU hq1 k).mul (hasDerivAt_pi.mp hqd k)).congr_deriv ?_
  ring

/-- General Euler–Lagrange energy identity along any `C²` curve `q : ℝ → Fin n → ℝ` into `U`:
the derivative of `diagLagrangian g (q r) (deriv q r)` equals `∑ k, EL_k * deriv q s k`. -/
theorem hasDerivAt_diagLagrangian {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U)
    {q : ℝ → Fin n → ℝ} {s : ℝ} (hqU : q s ∈ U) (hq : ContDiffAt ℝ 2 q s) :
    HasDerivAt (fun r ↦ diagLagrangian g (q r) (deriv q r))
      (∑ k : Fin n,
        (deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s -
          (1 / 2 : ℝ) * ∑ j : Fin n,
            coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) *
          deriv q s k) s := by
  have hq1 := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hqd := ((contDiffAt_deriv_of_contDiffAt_two hq).differentiableAt one_ne_zero).hasDerivAt
  have hterm : ∀ i : Fin n, HasDerivAt (fun r ↦ g (q r) i * deriv q r i ^ 2)
      ((∑ k : Fin n, coordPartialScalar k (fun y ↦ g y i) (q s) * deriv q s k) *
          deriv q s i ^ 2 +
        g (q s) i * (2 * deriv q s i ^ 1 * deriv (deriv q) s i)) s := fun i ↦
    (hasDerivAt_metric_comp hg hqU hq1 i).mul ((hasDerivAt_pi.mp hqd i).pow 2)
  have hL : HasDerivAt (fun r ↦ diagLagrangian g (q r) (deriv q r))
      ((1 / 2 : ℝ) * ∑ i : Fin n,
        ((∑ k : Fin n, coordPartialScalar k (fun y ↦ g y i) (q s) * deriv q s k) *
            deriv q s i ^ 2 +
          g (q s) i * (2 * deriv q s i ^ 1 * deriv (deriv q) s i))) s := by
    simpa only [diagLagrangian_def] using
      (HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (1 / 2 : ℝ)
  refine hL.congr_deriv ?_
  have hmom : ∀ k, deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s = _ :=
    fun k ↦ (hasDerivAt_diagMomentum hg hqU hq k).deriv
  simp_rw [hmom, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hswap : ∑ k : Fin n, (∑ j : Fin n,
      coordPartialScalar j (fun y ↦ g y k) (q s) * deriv q s j) * deriv q s k * deriv q s k =
      ∑ i : Fin n, (∑ k : Fin n,
        coordPartialScalar k (fun y ↦ g y i) (q s) * deriv q s k) * deriv q s i ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hswap2 : ∑ k : Fin n, ((1 / 2 : ℝ) * ∑ j : Fin n,
      coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) * deriv q s k =
      (1 / 2 : ℝ) * ∑ i : Fin n, (∑ k : Fin n,
        coordPartialScalar k (fun y ↦ g y i) (q s) * deriv q s k) * deriv q s i ^ 2 := by
    calc ∑ k : Fin n, ((1 / 2 : ℝ) * ∑ j : Fin n,
          coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) * deriv q s k
        = ∑ k : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) *
            (coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2 * deriv q s k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n, ∑ k : Fin n, (1 / 2 : ℝ) *
          (coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2 * deriv q s k) :=
          Finset.sum_comm
    _ = (1 / 2 : ℝ) * ∑ i : Fin n, (∑ k : Fin n,
          coordPartialScalar k (fun y ↦ g y i) (q s) * deriv q s k) * deriv q s i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin : ∑ i : Fin n, g (q s) i * (2 * deriv q s i ^ 1 * deriv (deriv q) s i) =
      2 * ∑ k : Fin n, g (q s) k * deriv (deriv q) s k * deriv q s k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [mul_add, hlin, hswap, hswap2]; ring

private lemma fderiv_diagBilinCLM_comp {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U) {y : Fin n → ℝ} (hy : y ∈ U)
    (u v w : Fin n → ℝ) :
    fderiv ℝ (fun z ↦ diagBilinCLM (g z)) y u v w =
      ∑ i : Fin n, coordPartialScalar i (fun z ↦ ∑ j : Fin n, g z j * v j * w j) y * u i := by
  have hdiff : DifferentiableAt ℝ (fun z ↦ diagBilinCLM (g z)) y :=
    ((contDiffOn_diagBilinCLM hg).contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hdiff]
  have hsc : DifferentiableAt ℝ (fun z ↦ diagBilinCLM (g z) v w) y :=
    (hdiff.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  have hfn : (fun z ↦ diagBilinCLM (g z) v w) = fun z ↦ ∑ j : Fin n, g z j * v j * w j := by
    ext z; simp [diagBilinCLM_apply]
  rw [hfn] at hsc ⊢
  exact fderiv_apply_eq_sum_coordPartialScalar hsc u

private lemma coordPartialScalar_sum_diag {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U) {y : Fin n → ℝ} (hy : y ∈ U)
    (i : Fin n) (v w : Fin n → ℝ) :
    coordPartialScalar i (fun z ↦ ∑ j : Fin n, g z j * v j * w j) y =
      ∑ j : Fin n, coordPartialScalar i (fun z ↦ g z j) y * v j * w j := by
  have hdiff_g : ∀ j : Fin n, DifferentiableAt ℝ (fun z ↦ g z j) y := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.comp y
      ((hg.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp))
  have hsum : HasDerivAt (fun t ↦ ∑ j : Fin n, g (Function.update y i t) j * v j * w j)
      (∑ j : Fin n, coordPartialScalar i (fun z ↦ g z j) y * v j * w j) (y i) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hs := (hdiff_g j).hasFDerivAt.comp_hasDerivAt_of_eq (y i) (hasDerivAt_update y i)
      (Function.update_eq_self i y).symm
    rw [fderiv_pi_single_eq_coordPartialScalar (hdiff_g j) i] at hs
    exact (hs.mul_const (v j)).mul_const (w j)
  exact hsum.coordPartialScalar_eq

private lemma diagContMDiffMetric_chart_accel_pairing {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    {γ : ℝ → U} {a b s : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 γ (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b)
    (k : Fin n) :
    let q := Subtype.val ∘ γ
    let G := diagContMDiffMetric g U hg hnd
    diagBilinCLM (g (q s))
        (derivWithin (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ) (Set.Ioo a b))
            (Set.Ioo a b) s +
          TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (Fin n → ℝ))
            (G.leviCivitaConnection.isCovariantDerivativeOn
              (s := (trivializationAt (Fin n → ℝ)
                (TangentSpace 𝓘(ℝ, Fin n → ℝ)) (γ s)).baseSet))
            (γ s)
            (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ) (Set.Ioo a b) s)
            (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ) (Set.Ioo a b) s))
        (Pi.single k 1) =
      deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s -
        (1 / 2 : ℝ) * ∑ j : Fin n,
          coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2 := by
  classical
  dsimp only
  let q : ℝ → Fin n → ℝ := Subtype.val ∘ γ
  let G := diagContMDiffMetric g U hg hnd
  have hqsU : q s ∈ U := (γ s).property
  have hchart_eq : extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ = q := by
    funext r; exact extChartAt_opens_eq_coe U (γ s) (γ r)
  have hq_cont : ContDiffOn ℝ 2 q (Set.Ioo a b) := contMDiffOn_iff_contDiffOn.mp
    ((TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Set.Ioo a b)).mpr hγ)
  have hqs_cd : ContDiffAt ℝ 2 q s := hq_cont.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hIoo_nhds : Set.Ioo a b ∈ nhds s := isOpen_Ioo.mem_nhds hs
  have hdw₁ : derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ) (Set.Ioo a b) s = deriv q s := by
    rw [hchart_eq, derivWithin_of_mem_nhds hIoo_nhds]
  have hdw_ev : derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ) (Set.Ioo a b) =ᶠ[nhds s]
      deriv q := Filter.eventually_of_mem hIoo_nhds fun r hr ↦ by
    rw [hchart_eq, derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)]
  have hdw₂ : derivWithin (derivWithin (extChartAt 𝓘(ℝ, Fin n → ℝ) (γ s) ∘ γ) (Set.Ioo a b))
      (Set.Ioo a b) s = deriv (deriv q) s := by
    rw [derivWithin_of_mem_nhds hIoo_nhds, hdw_ev.deriv_eq]
  rw [hdw₁, hdw₂]
  have hchris :=
    G.isLeviCivitaConnection_leviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind
      (Module.finBasis ℝ (Fin n → ℝ)) (mem_extChartAt_source (γ s)) (by simp)
      (deriv q s) (deriv q s)
  rw [hchris, extChartAt_opens_eq_coe U (γ s) (γ s)]
  change diagBilinCLM (g (q s)) (deriv (deriv q) s +
    TauCeti.Manifold.christoffelSecondKind (G.chartMetric (γ s)) (q s)
      (deriv q s) (deriv q s)) (Pi.single k 1) = _
  have hcm_eq_s : G.chartMetric (γ s) (q s) = diagBilinCLM (g (q s)) :=
    diagContMDiffMetric_chartMetric g U hg hnd (γ s) hqsU
  have hcm_nhds : G.chartMetric (γ s) =ᶠ[nhds (q s)] fun z ↦ diagBilinCLM (g z) :=
    Filter.eventually_of_mem (U.isOpen.mem_nhds hqsU) fun z hz ↦
      diagContMDiffMetric_chartMetric g U hg hnd (γ s) hz
  have hnd_cm : (G.chartMetric (γ s) (q s)).toBilinForm.Nondegenerate := by
    rw [hcm_eq_s]; exact (nondegenerate_diagBilinCLM (g (q s))).mpr (hnd (q s) hqsU)
  have hadd := ContinuousLinearMap.ext_iff.mp (map_add (diagBilinCLM (g (q s)))
    (deriv (deriv q) s) (TauCeti.Manifold.christoffelSecondKind (G.chartMetric (γ s)) (q s)
      (deriv q s) (deriv q s))) (Pi.single k 1)
  simp only [add_apply] at hadd
  rw [hadd]
  have hfirst : diagBilinCLM (g (q s)) (deriv (deriv q) s) (Pi.single k 1) =
      g (q s) k * deriv (deriv q) s k := by simp [diagBilinCLM_apply, Pi.single_apply]
  have hsecond : diagBilinCLM (g (q s)) (TauCeti.Manifold.christoffelSecondKind
      (G.chartMetric (γ s)) (q s) (deriv q s) (deriv q s)) (Pi.single k 1) =
      TauCeti.Manifold.christoffelFirstKind (G.chartMetric (γ s)) (q s)
        (deriv q s) (deriv q s) (Pi.single k 1) := by
    rw [← hcm_eq_s]
    exact TauCeti.Manifold.apply_christoffelSecondKind
      hnd_cm (deriv q s) (deriv q s) (Pi.single k 1)
  rw [hfirst, hsecond, TauCeti.Manifold.christoffelFirstKind_apply, hcm_nhds.fderiv_eq]
  have hfd₁ : fderiv ℝ (fun z ↦ diagBilinCLM (g z)) (q s) (deriv q s) (deriv q s)
      (Pi.single k 1) = (∑ j : Fin n, coordPartialScalar j (fun y ↦ g y k) (q s) *
        deriv q s j) * deriv q s k := by
    rw [fderiv_diagBilinCLM_comp hg hqsU]
    have hsum_single : (fun z ↦ ∑ j : Fin n, g z j * deriv q s j *
        (Pi.single k (1 : ℝ) : Fin n → ℝ) j) = fun z ↦ g z k * deriv q s k := by
      ext z; simp [Pi.single_apply]
    simp_rw [hsum_single]
    have hpull : ∀ i : Fin n, coordPartialScalar i (fun z ↦ g z k * deriv q s k) (q s) =
        coordPartialScalar i (fun z ↦ g z k) (q s) * deriv q s k := fun i ↦ by
      have hd : DifferentiableAt ℝ (fun z ↦ g z k) (q s) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).differentiableAt.comp
          (q s) ((hg.contDiffAt (U.isOpen.mem_nhds hqsU)).differentiableAt (by simp)))
      have hs' := hd.hasFDerivAt.comp_hasDerivAt_of_eq (q s i) (hasDerivAt_update (q s) i)
        (Function.update_eq_self i (q s)).symm
      rw [fderiv_pi_single_eq_coordPartialScalar hd i] at hs'
      exact (hs'.mul_const (deriv q s k)).coordPartialScalar_eq
    simp_rw [hpull, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hfd₂ : fderiv ℝ (fun z ↦ diagBilinCLM (g z)) (q s) (Pi.single k 1) (deriv q s)
      (deriv q s) = ∑ j : Fin n, coordPartialScalar k (fun y ↦ g y j) (q s) *
        deriv q s j ^ 2 := by
    rw [fderiv_diagBilinCLM_comp hg hqsU, Finset.sum_eq_single k]
    · rw [coordPartialScalar_sum_diag hg hqsU]
      simp [sq, mul_assoc]
    · intro i _ hik; simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hfd₁, hfd₂, (hasDerivAt_diagMomentum hg hqsU hqs_cd k).deriv]; ring

/-- **Euler–Lagrange characterization of geodesics of a diagonal metric**: a `C²` curve `γ` into
`U` on `Set.Ioo a b` is a pseudo-Riemannian geodesic of `diagContMDiffMetric g U hg hnd` if and
only if its coordinate representation `q = Subtype.val ∘ γ` satisfies the Euler–Lagrange equations
`d/ds (g_k(q(s)) q'_k(s)) = (1/2) ∑ j, ∂_k g_j(q(s)) (q'_j(s))²` at every `s ∈ Set.Ioo a b`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    {γ : ℝ → U} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 γ (Set.Ioo a b)) :
    (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b) ↔
      ∀ s ∈ Set.Ioo a b, ∀ k : Fin n,
        HasDerivAt (fun r ↦ diagMomentum g ((Subtype.val ∘ γ) r) (deriv (Subtype.val ∘ γ) r) k)
          ((1 / 2 : ℝ) * ∑ j : Fin n,
            coordPartialScalar k (fun y ↦ g y j) ((Subtype.val ∘ γ) s) *
              deriv (Subtype.val ∘ γ) s j ^ 2) s := by
  classical
  set q : ℝ → Fin n → ℝ := Subtype.val ∘ γ
  rw [CovariantDerivative.isGeodesicOn_iff_chart (uniqueDiffOn_Ioo a b)]
  refine ⟨fun ⟨_, hchart⟩ s hs k ↦ ?_, fun hel ↦ ⟨hγ, fun s hs ↦ ?_⟩⟩
  · have hq_cont : ContDiffOn ℝ 2 q (Set.Ioo a b) := contMDiffOn_iff_contDiffOn.mp
      ((TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Set.Ioo a b)).mpr hγ)
    have hpair := diagContMDiffMetric_chart_accel_pairing hg hnd hγ hs k
    dsimp only at hpair
    rw [hchart s hs, map_zero, zero_apply] at hpair
    have hmom := hasDerivAt_diagMomentum hg (γ s).property (hq_cont.contDiffAt
        (isOpen_Ioo.mem_nhds hs)) k
    have hderiv_eq : deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s = (1 / 2 : ℝ) *
        ∑ j : Fin n, coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2 := by
      linarith [hpair]
    rwa [← hderiv_eq, hmom.deriv]
  · refine ((nondegenerate_diagBilinCLM (g (q s))).mpr (hnd (q s) (γ s).property)).1 _ fun v ↦ ?_
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
    have hpair := diagContMDiffMetric_chart_accel_pairing hg hnd hγ hs k
    dsimp only at hpair; rw [(hel s hs k).deriv, sub_self] at hpair; rw [hpair, mul_zero]

/-- Explicit second-order acceleration form of the Euler–Lagrange characterization for geodesics
of a diagonal metric on `Set.Ioo a b`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_iff_accel {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    {γ : ℝ → U} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 γ (Set.Ioo a b)) :
    (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b) ↔
      ∀ s ∈ Set.Ioo a b, ∀ k : Fin n,
        g ((Subtype.val ∘ γ) s) k * deriv (deriv (Subtype.val ∘ γ)) s k +
            (∑ j : Fin n,
              coordPartialScalar j (fun y ↦ g y k) ((Subtype.val ∘ γ) s) *
                deriv (Subtype.val ∘ γ) s j) *
              deriv (Subtype.val ∘ γ) s k =
          (1 / 2 : ℝ) * ∑ j : Fin n,
            coordPartialScalar k (fun y ↦ g y j) ((Subtype.val ∘ γ) s) *
              deriv (Subtype.val ∘ γ) s j ^ 2 := by
  set q : ℝ → Fin n → ℝ := Subtype.val ∘ γ
  have hq_cont : ContDiffOn ℝ 2 q (Set.Ioo a b) := contMDiffOn_iff_contDiffOn.mp
    ((TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Set.Ioo a b)).mpr hγ)
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange hg hnd hγ]
  refine forall₂_congr fun s hs ↦ forall_congr' fun k ↦ ?_
  have hmom := hasDerivAt_diagMomentum hg (γ s).property (hq_cont.contDiffAt
      (isOpen_Ioo.mem_nhds hs)) k
  exact ⟨fun h ↦ hmom.unique h, fun h ↦ by rwa [← h]⟩

end EulerLagrangeCalculus

section ConservationAndClairaut

/-- Evaluation of `diagContMDiffMetric` on the velocity of a curve `γ` at `s ∈ Set.Ioo a b`
equals twice `diagLagrangian g ((Subtype.val ∘ γ) s) (deriv (Subtype.val ∘ γ) s)`. -/
theorem diagContMDiffMetric_curveVelocityWithin {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    {γ : ℝ → U} {a b s : ℝ}
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) γ (Set.Ioo a b))
    (hs : s ∈ Set.Ioo a b) :
    diagContMDiffMetric g U hg hnd (γ s)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Set.Ioo a b) s)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Set.Ioo a b) s) =
      2 * diagLagrangian g ((Subtype.val ∘ γ) s) (deriv (Subtype.val ∘ γ) s) := by
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (Subtype.val : U → Fin n → ℝ) (γ s) :=
    (contMDiff_subtypeVal (n := ∞) (γ s)).mdifferentiableAt (by simp)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hsub ((uniqueDiffOn_Ioo a b) s hs)
    (hγ s hs)
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
    derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)] at hmap
  have hvel : NormedSpace.fromTangentSpace (γ s : Fin n → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) (γ s)
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin n → ℝ) γ (Set.Ioo a b) s)) =
      deriv (Subtype.val ∘ γ) s := by
    rw [← hmap]; rfl
  rw [diagContMDiffMetric_apply, hvel, diagLagrangian_eq_half_diagBilinCLM]
  dsimp only [Function.comp_apply]; ring

/-- **Energy conservation along geodesics**: along any pseudo-Riemannian geodesic of
`diagContMDiffMetric g U hg hnd` on `Set.Ioo a b`, the metric Lagrangian has zero derivative. -/
theorem diagMetric_hasDerivAt_lagrangian_eq_zero {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {hg : ContDiffOn ℝ ∞ g U} {hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0}
    {γ : ℝ → U} {a b s : ℝ}
    (hgeo : (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b))
    (hs : s ∈ Set.Ioo a b) :
    HasDerivAt
      (fun r ↦ diagLagrangian g ((Subtype.val ∘ γ) r) (deriv (Subtype.val ∘ γ) r)) 0 s := by
  set q : ℝ → Fin n → ℝ := Subtype.val ∘ γ
  have hq_cont : ContDiffOn ℝ 2 q (Set.Ioo a b) := contMDiffOn_iff_contDiffOn.mp
    ((TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Set.Ioo a b)).mpr hgeo.contMDiffOn)
  have hel :=
    (diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange hg hnd hgeo.contMDiffOn).mp hgeo s hs
  have hL := hasDerivAt_diagLagrangian hg (γ s).property (hq_cont.contDiffAt
      (isOpen_Ioo.mem_nhds hs))
  have hsum : (∑ k : Fin n,
      (deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s -
        (1 / 2 : ℝ) * ∑ j : Fin n,
          coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) *
        deriv q s k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [(hel k).deriv, sub_self, zero_mul]
  rwa [hsum] at hL

/-- **Energy constancy on `Set.Ioo a b`**: along any geodesic of `diagContMDiffMetric g U hg hnd`
on `Set.Ioo a b`, the metric Lagrangian `s ↦ diagLagrangian g (q s) (deriv q s)` is constant. -/
theorem diagMetric_lagrangian_const_on_Ioo {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {hg : ContDiffOn ℝ ∞ g U} {hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0}
    {γ : ℝ → U} {a b s₁ s₂ : ℝ}
    (hgeo : (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b))
    (hs₁ : s₁ ∈ Set.Ioo a b) (hs₂ : s₂ ∈ Set.Ioo a b) :
    diagLagrangian g ((Subtype.val ∘ γ) s₁) (deriv (Subtype.val ∘ γ) s₁) =
      diagLagrangian g ((Subtype.val ∘ γ) s₂) (deriv (Subtype.val ∘ γ) s₂) :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun _ hs ↦ (diagMetric_hasDerivAt_lagrangian_eq_zero
      hgeo hs).differentiableAt.differentiableWithinAt)
    (fun _ hs ↦ (diagMetric_hasDerivAt_lagrangian_eq_zero hgeo hs).deriv) hs₁ hs₂

/-- If `g y i = w i (y n₀)` on an open set `U`, then `coordPartialScalar k (fun z ↦ g z j) y = 0`
for every `k ≠ n₀` and `y ∈ U`. -/
theorem coordPartialScalar_metric_eq_zero_of_oneDim {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} {w : Fin n → ℝ → ℝ} {n₀ k : Fin n}
    (hk : k ≠ n₀) (hw : ∀ y ∈ U, ∀ i : Fin n, g y i = w i (y n₀))
    {y : Fin n → ℝ} (hy : y ∈ U) (j : Fin n) :
    coordPartialScalar k (fun z ↦ g z j) y = 0 := by
  have hcont : Continuous (Function.update y k) := continuous_pi fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa using continuous_id'
    · simpa [hik] using continuous_const
  have hmem : (Function.update y k) ⁻¹' (U : Set (Fin n → ℝ)) ∈ nhds (y k) :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa [Function.update_eq_self] using U.isOpen.mem_nhds hy)
  exact ((hasDerivAt_const (y k) (g y j)).congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem fun t ht ↦ by
      rw [hw _ ht j, Function.update_of_ne hk.symm, hw y hy j])).coordPartialScalar_eq

/-- **Cyclic momentum conservation (Noether)**: if `∀ y ∈ U, ∀ j, coordPartialScalar k (fun z ↦
g z j) y = 0`, then `s ↦ diagMomentum g (q s) (deriv q s) k` is constant along any geodesic on
`Set.Ioo a b`. -/
theorem diagMetric_cyclic_momentum_const_on_Ioo {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {hg : ContDiffOn ℝ ∞ g U} {hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0}
    {γ : ℝ → U} {a b : ℝ}
    (hgeo : (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b))
    {k : Fin n} (hcyc : ∀ y ∈ U, ∀ j : Fin n, coordPartialScalar k (fun z ↦ g z j) y = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo a b) (hs₂ : s₂ ∈ Set.Ioo a b) :
    diagMomentum g ((Subtype.val ∘ γ) s₁) (deriv (Subtype.val ∘ γ) s₁) k =
      diagMomentum g ((Subtype.val ∘ γ) s₂) (deriv (Subtype.val ∘ γ) s₂) k := by
  have hel := (diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange hg hnd hgeo.contMDiffOn).mp hgeo
  have hzero : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun r ↦
      diagMomentum g ((Subtype.val ∘ γ) r) (deriv (Subtype.val ∘ γ) r) k) 0 s := fun s hs ↦ by
    simpa [hcyc _ (γ s).property] using hel s hs k
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun s hs ↦ (hzero s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hzero s hs).deriv) hs₁ hs₂

private lemma continuousOn_coordPartialScalar_comp {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U)
    {q : ℝ → Fin n → ℝ} {a b : ℝ} (hq : ContDiffOn ℝ 2 q (Set.Ioo a b))
    (hqU : ∀ s ∈ Set.Ioo a b, q s ∈ U) (i j : Fin n) :
    ContinuousOn (fun s ↦ coordPartialScalar i (fun y ↦ g y j) (q s)) (Set.Ioo a b) := by
  have hcont_g : ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ g z j) y (Pi.single i 1)) U := by
    intro y hy
    have hg_at : ContDiffAt ℝ ∞ (fun z ↦ g z j) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp y
        (hg.contDiffAt (U.isOpen.mem_nhds hy))
    exact ((hg_at.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  refine (hcont_g.comp hq.continuousOn hqU).congr fun s hs ↦ ?_
  have hgj : DifferentiableAt ℝ (fun z ↦ g z j) (q s) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.comp
      (q s) ((hg.contDiffAt (U.isOpen.mem_nhds (hqU s hs))).differentiableAt (by simp)))
  exact (fderiv_pi_single_eq_coordPartialScalar hgj i).symm

private lemma continuousOn_fin_sum {n : ℕ} {f : Fin n → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) s := by
  classical
  have h : ∀ t : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a t ha ih => simpa only [Finset.sum_insert ha] using (hf a).fun_add ih
  exact h Finset.univ

private lemma continuousOn_eulerLagrangeResidual {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)} (hg : ContDiffOn ℝ ∞ g U)
    {q : ℝ → Fin n → ℝ} {a b : ℝ} (hq : ContDiffOn ℝ 2 q (Set.Ioo a b))
    (hqU : ∀ s ∈ Set.Ioo a b, q s ∈ U) (k : Fin n) :
    ContinuousOn (fun s ↦
      deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s -
        (1 / 2 : ℝ) * ∑ j : Fin n,
          coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) (Set.Ioo a b) := by
  have hq1 := hq.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hq2 := (hq.deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen
    isOpen_Ioo le_rfl
  have hexpl : ContinuousOn (fun s ↦
      g (q s) k * deriv (deriv q) s k +
        (∑ j : Fin n, coordPartialScalar j (fun y ↦ g y k) (q s) * deriv q s j) *
          deriv q s k -
        (1 / 2 : ℝ) * ∑ j : Fin n,
          coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) (Set.Ioo a b) :=
    ((((continuous_apply k).comp_continuousOn (hg.continuousOn.comp hq.continuousOn hqU)).mul
      ((continuous_apply k).comp_continuousOn hq2)).add
      ((continuousOn_fin_sum fun j ↦ (continuousOn_coordPartialScalar_comp hg hq hqU j k).mul
        ((continuous_apply j).comp_continuousOn hq1)).mul
        ((continuous_apply k).comp_continuousOn hq1))).sub
      (continuousOn_const.mul (continuousOn_fin_sum fun j ↦
        (continuousOn_coordPartialScalar_comp hg hq hqU k j).mul
          (((continuous_apply j).comp_continuousOn hq1).pow 2)))
  exact hexpl.congr fun s hs ↦ by
    rw [(hasDerivAt_diagMomentum hg (hqU s hs) (hq.contDiffAt (isOpen_Ioo.mem_nhds hs)) k).deriv]

/-- Equivalence between density of `{s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}` inside `Set.Ioo a b`,
closure inclusion `Set.Ioo a b ⊆ closure {s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}`, and the
classical non-parallel condition on open subintervals `(u, v) ⊆ (a, b)`. -/
theorem dense_deriv_ne_zero_iff_not_eqOn_const {n : ℕ} {q : ℝ → Fin n → ℝ} {a b : ℝ}
    (n₀ : Fin n) (hq : DifferentiableOn ℝ q (Set.Ioo a b)) :
    (Dense {s : Set.Ioo a b | deriv q s.val n₀ ≠ 0} ↔
      Set.Ioo a b ⊆ closure {s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}) ∧
    (Set.Ioo a b ⊆ closure {s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0} ↔
      ∀ u v : ℝ, a < u → u < v → v < b →
        ¬ Set.EqOn (fun s ↦ q s n₀) (fun _ ↦ q u n₀) (Set.Ioo u v)) := by
  set S : Set ℝ := {s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}
  have hAB : Dense {s : Set.Ioo a b | deriv q s.val n₀ ≠ 0} ↔ Set.Ioo a b ⊆ closure S := by
    constructor
    · intro hdense x hx; rw [mem_closure_iff]; intro o ho hxo
      obtain ⟨⟨y, hy_ab⟩, hyo, hyn⟩ := hdense.inter_open_nonempty _
        (ho.preimage continuous_subtypeVal) ⟨⟨x, hx⟩, hxo⟩
      exact ⟨y, hyo, hy_ab, hyn⟩
    · intro hsub; rw [dense_iff_inter_open]; rintro U' hU' ⟨⟨x, hx⟩, hxU⟩
      rw [isOpen_induced_iff] at hU'; obtain ⟨o, ho, rfl⟩ := hU'
      obtain ⟨y, ⟨hyo, hy_ab⟩, hyS⟩ :=
        mem_closure_iff.mp (hsub hx) (o ∩ Set.Ioo a b) (ho.inter isOpen_Ioo) ⟨hxU, hx⟩
      exact ⟨⟨y, hy_ab⟩, hyo, hyS.2⟩
  refine ⟨hAB, ⟨fun hsub u v hau huv hvb hconst ↦ ?_, fun hno s hs ↦ ?_⟩⟩
  · obtain ⟨s, hs_uv, hs_ab, hs_ne⟩ := mem_closure_iff.mp
      (hsub ⟨by linarith, by linarith⟩ : (u + v) / 2 ∈ closure S)
      (Set.Ioo u v) isOpen_Ioo ⟨by linarith, by linarith⟩
    have hderiv_proj :=
      hasDerivAt_pi.mp (hq.differentiableAt (isOpen_Ioo.mem_nhds hs_ab)).hasDerivAt n₀
    have hconst_d := (hasDerivAt_const s (q u n₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_uv) fun r hr ↦ hconst hr)
    exact hs_ne (hderiv_proj.unique hconst_d)
  · by_contra hs_ncl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl s hs_ncl
    have h1 : max a (s - ε) < s := max_lt hs.1 (by linarith)
    have h2 : s < min b (s + ε) := lt_min hs.2 (by linarith)
    set u : ℝ := (max a (s - ε) + s) / 2
    set v : ℝ := (s + min b (s + ε)) / 2
    have hau : a < u := by dsimp only [u]; linarith [h1, le_max_left a (s - ε)]
    have huv : u < v := by dsimp only [u, v]; linarith [h1, h2]
    have hvb : v < b := by dsimp only [v]; linarith [h2, min_le_left b (s + ε)]
    refine hno u v hau huv hvb fun r hr ↦ ?_
    have hir : Set.Icc u r ⊆ Set.Ioo a b := fun t ht ↦
      ⟨hau.trans_le ht.1, ht.2.trans_lt (hr.2.trans hvb)⟩
    have hcont : ContinuousOn (fun t ↦ q t n₀) (Set.Icc u r) :=
      ((continuous_apply n₀).comp_continuousOn hq.continuousOn).mono hir
    have hdiff_on : DifferentiableOn ℝ (fun t ↦ q t n₀) (Set.Ioo u r) := fun t ht ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) n₀).differentiableAt.comp t
        (hq.differentiableAt
          (isOpen_Ioo.mem_nhds (hir (Set.Ioo_subset_Icc_self ht))))).differentiableWithinAt
    obtain ⟨c, hc_ur, hc_slope⟩ := exists_deriv_eq_slope (fun t ↦ q t n₀) hr.1 hcont hdiff_on
    have hc_ab : c ∈ Set.Ioo a b := hir (Set.Ioo_subset_Icc_self hc_ur)
    have hc_ball : c ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h_ur := hc_ur.1
      have h_cv := hc_ur.2.trans hr.2
      dsimp only [u, v] at h_ur h_cv
      have := le_max_right a (s - ε); have := min_le_right b (s + ε)
      constructor <;> linarith
    have hc_zero : deriv q c n₀ = 0 := by
      by_contra hne; exact hball hc_ball (subset_closure ⟨hc_ab, hne⟩)
    have hderiv_c : deriv (fun t ↦ q t n₀) c = 0 := by
      rw [(hasDerivAt_pi.mp (hq.differentiableAt
        (isOpen_Ioo.mem_nhds hc_ab)).hasDerivAt n₀).deriv, hc_zero]
    rw [hderiv_c, eq_comm, div_eq_zero_iff] at hc_slope
    rcases hc_slope with hsub0 | hden0 <;> linarith [hr.1]

/-- **General cyclic-coordinate Clairaut converse**: if every coordinate `k ≠ n₀` is cyclic for
`g` on `U`, and along a `C²` curve `γ : ℝ → U` on `Set.Ioo a b` all cyclic momenta `k ≠ n₀` and
the Lagrangian are constant on `Set.Ioo a b`, while `{s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}` is
dense in `Set.Ioo a b`, then `γ` is a pseudo-Riemannian geodesic of `diagContMDiffMetric`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_of_cyclic {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    (n₀ : Fin n)
    (hcyc : ∀ y ∈ U, ∀ k ≠ n₀, ∀ j : Fin n, coordPartialScalar k (fun z ↦ g z j) y = 0)
    {γ : ℝ → U} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 γ (Set.Ioo a b))
    (hmom : ∀ k ≠ n₀, ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      diagMomentum g ((Subtype.val ∘ γ) s₁) (deriv (Subtype.val ∘ γ) s₁) k =
        diagMomentum g ((Subtype.val ∘ γ) s₂) (deriv (Subtype.val ∘ γ) s₂) k)
    (hlag : ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      diagLagrangian g ((Subtype.val ∘ γ) s₁) (deriv (Subtype.val ∘ γ) s₁) =
        diagLagrangian g ((Subtype.val ∘ γ) s₂) (deriv (Subtype.val ∘ γ) s₂))
    (hdense : Set.Ioo a b ⊆ closure {s ∈ Set.Ioo a b | deriv (Subtype.val ∘ γ) s n₀ ≠ 0}) :
    (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b) := by
  set q : ℝ → Fin n → ℝ := Subtype.val ∘ γ
  have hq_cont : ContDiffOn ℝ 2 q (Set.Ioo a b) := contMDiffOn_iff_contDiffOn.mp
    ((TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Set.Ioo a b)).mpr hγ)
  rw [diagMetric_isPseudoGeodesicCurveOn_iff_eulerLagrange hg hnd hγ]
  have hcyc_el : ∀ k ≠ n₀, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r ↦ diagMomentum g (q r) (deriv q r) k)
        ((1 / 2 : ℝ) * ∑ j : Fin n, coordPartialScalar k (fun y ↦ g y j) (q s) *
          deriv q s j ^ 2) s := fun k hk s hs ↦ by
    rw [show (1 / 2 : ℝ) * ∑ j : Fin n, coordPartialScalar k (fun y ↦ g y j) (q s) *
        deriv q s j ^ 2 = 0 from by
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [hcyc (q s)
          (γ s).property k hk j, zero_mul], mul_zero]]
    exact (hasDerivAt_const s (diagMomentum g (q s) (deriv q s) k)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hmom k hk r hr s hs)
  set elN₀ : ℝ → ℝ := fun s ↦
    deriv (fun r ↦ diagMomentum g (q r) (deriv q r) n₀) s -
      (1 / 2 : ℝ) * ∑ j : Fin n, coordPartialScalar n₀ (fun y ↦ g y j) (q s) * deriv q s j ^ 2
  have hel_zero_on : ∀ s ∈ {s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}, elN₀ s = 0 := by
    rintro s ⟨hs, hsn₀⟩
    have hL := hasDerivAt_diagLagrangian hg (γ s).property (hq_cont.contDiffAt
        (isOpen_Ioo.mem_nhds hs))
    have hL_const := (hasDerivAt_const s (diagLagrangian g (q s) (deriv q s))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hlag r hr s hs)
    have hsum0 := hL.unique hL_const
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n₀)] at hsum0
    have hrest : ∑ k ∈ Finset.univ.erase n₀,
        (deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s -
          (1 / 2 : ℝ) * ∑ j : Fin n,
            coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2) *
          deriv q s k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [(hcyc_el k (Finset.mem_erase.mp hk).1 s hs).deriv, sub_self, zero_mul]
    rw [hrest, add_zero] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_right hsn₀
  have hel_cont := continuousOn_eulerLagrangeResidual hg hq_cont (fun s _ ↦ (γ s).property) n₀
  have hel_all : ∀ s ∈ Set.Ioo a b, elN₀ s = 0 := fun s hs ↦ by
    have : Filter.NeBot (𝓝[{s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0}] s) :=
      mem_closure_iff_nhdsWithin_neBot.mp (hdense hs)
    exact tendsto_nhds_unique
      (hel_cont.continuousAt (isOpen_Ioo.mem_nhds hs)).continuousWithinAt.tendsto
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hel_zero_on r hr).symm))
  intro s hs k
  by_cases hk : k = n₀
  · subst hk
    have hmom := hasDerivAt_diagMomentum hg (γ s).property
      (hq_cont.contDiffAt (isOpen_Ioo.mem_nhds hs)) k
    have hderiv_eq : deriv (fun r ↦ diagMomentum g (q r) (deriv q r) k) s = (1 / 2 : ℝ) *
        ∑ j : Fin n, coordPartialScalar k (fun y ↦ g y j) (q s) * deriv q s j ^ 2 :=
      sub_eq_zero.mp (hel_all s hs)
    rwa [← hderiv_eq, hmom.deriv]
  · exact hcyc_el k hk s hs

/-- **General Clairaut converse for 1D-dependent diagonal metrics** (open-interval restriction
form): when `g y i = w i (y n₀)` on `U`, if `q` maps `Set.Ioo a b` into `U`, is `C²` on
`Set.Ioo a b`, `γ : ℝ → U` agrees with `q` on `Set.Ioo a b`, every cyclic momentum
`s ↦ w i (q s n₀) * deriv q s i` (`i ≠ n₀`) and `s ↦ diagLagrangian g (q s) (deriv q s)` are
constant on `Set.Ioo a b`, and no nontrivial open subinterval `(u, v) ⊆ (a, b)` has constant
`q · n₀`, then `γ` is a genuine geodesic (`CovariantDerivative.IsGeodesicOn`) of
`(diagContMDiffMetric g U hg hnd).leviCivitaConnection`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_of_clairaut_on {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    (w : Fin n → ℝ → ℝ) (n₀ : Fin n)
    (hw : ∀ y ∈ U, ∀ i : Fin n, g y i = w i (y n₀))
    {q : ℝ → Fin n → ℝ} {γ : ℝ → U} {a b : ℝ}
    (hq : ContDiffOn ℝ 2 q (Set.Ioo a b))
    (hEq : Set.EqOn (Subtype.val ∘ γ) q (Set.Ioo a b))
    (hmom : ∀ i ≠ n₀, ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      w i (q s₁ n₀) * deriv q s₁ i = w i (q s₂ n₀) * deriv q s₂ i)
    (hlag : ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      diagLagrangian g (q s₁) (deriv q s₁) = diagLagrangian g (q s₂) (deriv q s₂))
    (hno_par : ∀ u v : ℝ, a < u → u < v → v < b →
      ¬ Set.EqOn (fun s ↦ q s n₀) (fun _ ↦ q u n₀) (Set.Ioo u v)) :
    (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) 2 γ (Set.Ioo a b) :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff U γ (Set.Ioo a b)).mp
      (contMDiffOn_iff_contDiffOn.mpr (hq.congr hEq))
  have hderiv_eq : ∀ s ∈ Set.Ioo a b, deriv (Subtype.val ∘ γ) s = deriv q s := fun s hs ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hEq)
  have hdense_q := (dense_deriv_ne_zero_iff_not_eqOn_const n₀
    (hq.differentiableOn (by norm_num))).2.mpr hno_par
  have hset : {s ∈ Set.Ioo a b | deriv (Subtype.val ∘ γ) s n₀ ≠ 0} =
      {s ∈ Set.Ioo a b | deriv q s n₀ ≠ 0} := by
    ext s; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    exact fun hs ↦ by rw [hderiv_eq s hs]
  have hdense_γ : Set.Ioo a b ⊆
      closure {s ∈ Set.Ioo a b | deriv (Subtype.val ∘ γ) s n₀ ≠ 0} := by
    rwa [hset]
  refine diagMetric_isPseudoGeodesicCurveOn_of_cyclic hg hnd n₀
    (fun y hy k hk j ↦ coordPartialScalar_metric_eq_zero_of_oneDim hk hw hy j) hγ ?_ ?_ hdense_γ
  · intro k hk s₁ hs₁ s₂ hs₂
    simp only [diagMomentum_def, hEq hs₁, hEq hs₂, hderiv_eq s₁ hs₁, hderiv_eq s₂ hs₂,
      hw (q s₁) (hEq hs₁ ▸ (γ s₁).property) k, hw (q s₂) (hEq hs₂ ▸ (γ s₂).property) k]
    exact hmom k hk s₁ hs₁ s₂ hs₂
  · intro s₁ hs₁ s₂ hs₂
    simp only [hEq hs₁, hEq hs₂, hderiv_eq s₁ hs₁, hderiv_eq s₂ hs₂]
    exact hlag s₁ hs₁ s₂ hs₂

/-- **General Clairaut converse for 1D-dependent diagonal metrics** (global-codomain form):
when `g y i = w i (y n₀)` on `U`, `q : ℝ → Fin n → ℝ` takes values in `U`, is `C²` on
`Set.Ioo a b`, every cyclic momentum `s ↦ w i (q s n₀) * deriv q s i` (`i ≠ n₀`) and the
Lagrangian are constant on `Set.Ioo a b`, and no nontrivial open subinterval `(u, v) ⊆ (a, b)` has
constant `q · n₀`, the lifted curve `fun s ↦ ⟨q s, hqU s⟩` is a genuine geodesic
(`CovariantDerivative.IsGeodesicOn`) of
`(diagContMDiffMetric g U hg hnd).leviCivitaConnection`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_of_clairaut {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    (w : Fin n → ℝ → ℝ) (n₀ : Fin n)
    (hw : ∀ y ∈ U, ∀ i : Fin n, g y i = w i (y n₀))
    {q : ℝ → Fin n → ℝ} (hqU : ∀ s : ℝ, q s ∈ U) {a b : ℝ}
    (hq : ContDiffOn ℝ 2 q (Set.Ioo a b))
    (hmom : ∀ i ≠ n₀, ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      w i (q s₁ n₀) * deriv q s₁ i = w i (q s₂ n₀) * deriv q s₂ i)
    (hlag : ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      diagLagrangian g (q s₁) (deriv q s₁) = diagLagrangian g (q s₂) (deriv q s₂))
    (hno_par : ∀ u v : ℝ, a < u → u < v → v < b →
      ¬ Set.EqOn (fun s ↦ q s n₀) (fun _ ↦ q u n₀) (Set.Ioo u v)) :
    (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn
      (fun s ↦ (⟨q s, hqU s⟩ : U)) (Set.Ioo a b) :=
  diagMetric_isPseudoGeodesicCurveOn_of_clairaut_on hg hnd w n₀ hw hq
    (fun _ _ ↦ rfl) hmom hlag hno_par

/-- Dense-set formulation of
`PaperLib.PseudoEuclidean.diagMetric_isPseudoGeodesicCurveOn_of_clairaut`. -/
theorem diagMetric_isPseudoGeodesicCurveOn_of_clairaut_dense {n : ℕ}
    {g : (Fin n → ℝ) → Fin n → ℝ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
    (w : Fin n → ℝ → ℝ) (n₀ : Fin n)
    (hw : ∀ y ∈ U, ∀ i : Fin n, g y i = w i (y n₀))
    {q : ℝ → Fin n → ℝ} (hqU : ∀ s : ℝ, q s ∈ U) {a b : ℝ}
    (hq : ContDiffOn ℝ 2 q (Set.Ioo a b))
    (hmom : ∀ i ≠ n₀, ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      w i (q s₁ n₀) * deriv q s₁ i = w i (q s₂ n₀) * deriv q s₂ i)
    (hlag : ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b,
      diagLagrangian g (q s₁) (deriv q s₁) = diagLagrangian g (q s₂) (deriv q s₂))
    (hdense : Dense {s : Set.Ioo a b | deriv q s.val n₀ ≠ 0}) :
    (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn
      (fun s ↦ (⟨q s, hqU s⟩ : U)) (Set.Ioo a b) := by
  have heq := dense_deriv_ne_zero_iff_not_eqOn_const n₀ (hq.differentiableOn (by norm_num))
  exact diagMetric_isPseudoGeodesicCurveOn_of_clairaut hg hnd w n₀ hw hqU hq hmom hlag
    (heq.2.mp (heq.1.mp hdense))

/-- **Reduced 1D radial energy equation**: eliminating the cyclic velocities `deriv q s i`
(`i ≠ n₀`) in favor of the conserved momenta `p i = w i (q s n₀) * deriv q s i` reduces the
Lagrangian energy equation to `(σ / 2) * (q'_{n₀})² + (1 / 2) * ∑_{i ≠ n₀} p_i² / w_i = E`. -/
theorem diagMetric_reduced_radial_energy {n : ℕ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {w : Fin n → ℝ → ℝ} {n₀ : Fin n} {σ : ℝ} {q : ℝ → Fin n → ℝ} {s : ℝ}
    {p : Fin n → ℝ} {E : ℝ}
    (hg_eq : ∀ i : Fin n, g (q s) i = w i (q s n₀))
    (hw_n0 : w n₀ (q s n₀) = σ)
    (hw_ne : ∀ i ≠ n₀, w i (q s n₀) ≠ 0)
    (hp : ∀ i ≠ n₀, w i (q s n₀) * deriv q s i = p i)
    (hE : diagLagrangian g (q s) (deriv q s) = E) :
    (σ / 2) * deriv q s n₀ ^ 2 +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase n₀, p i ^ 2 / w i (q s n₀) = E := by
  rw [← hE, diagLagrangian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n₀),
    mul_add, hg_eq n₀, hw_n0]
  have hsum : ∑ i ∈ Finset.univ.erase n₀, g (q s) i * deriv q s i ^ 2 =
      ∑ i ∈ Finset.univ.erase n₀, p i ^ 2 / w i (q s n₀) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hine := (Finset.mem_erase.mp hi).1
      rw [hg_eq i, ← hp i hine]; field_simp [hw_ne i hine]
  rw [hsum]; ring

end ConservationAndClairaut

section NontrivialWitnesses

/-- **Non-vacuity witness**: on the 3D Lorentzian warped metric
`![Real.sinh (q 2) ^ 2, -(Real.cosh (q 2) ^ 2), -1]` over `{q | 0 < q 2}`, the explicit curve
`t(s) = Real.arcosh (Real.exp s)`, `α(s) = 0`, `x(s) = (1 / 2) * Real.log (1 - Real.exp (-2 * s))`
(`x'(s) = 1 / (Real.exp (2 * s) - 1)`) on `(0, 3)` is a genuine unit-speed timelike geodesic
whose non-cyclic `q 2` momentum `s ↦ -deriv t s` is strictly non-constant. -/
theorem exists_diagMetric_geodesic_nonconst_noncyclic_momentum :
    ∃ (g : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : TopologicalSpace.Opens (Fin 3 → ℝ))
      (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0)
      (γ : ℝ → U) (a b : ℝ), a < b ∧
      (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b,
        diagContMDiffMetric g U hg hnd (γ s)
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin 3 → ℝ) γ (Set.Ioo a b) s)
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin 3 → ℝ) γ (Set.Ioo a b) s) = -1) ∧
      (∃ s₁ ∈ Set.Ioo a b, ∃ s₂ ∈ Set.Ioo a b,
        diagMomentum g ((Subtype.val ∘ γ) s₁) (deriv (Subtype.val ∘ γ) s₁) 2 ≠
          diagMomentum g ((Subtype.val ∘ γ) s₂) (deriv (Subtype.val ∘ γ) s₂) 2) := by
  let g₁ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun q ↦
    ![Real.sinh (q 2) ^ 2, -(Real.cosh (q 2) ^ 2), -1]
  let U₁ : TopologicalSpace.Opens (Fin 3 → ℝ) :=
    ⟨{q : Fin 3 → ℝ | 0 < q 2}, isOpen_lt continuous_const (continuous_apply 2)⟩
  have hg₁ : ContDiffOn ℝ ∞ g₁ U₁ := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
    fin_cases i
    · exact (Real.contDiff_sinh.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)).pow 2
    · exact ((Real.contDiff_cosh.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)).pow 2).neg
    · exact contDiff_const
  have hnd₁ : ∀ q ∈ U₁, ∀ i : Fin 3, g₁ q i ≠ 0 := fun q hq i ↦ by
    fin_cases i
    · exact pow_ne_zero 2 (Real.sinh_pos_iff.mpr hq).ne'
    · exact neg_ne_zero.mpr (pow_ne_zero 2 (Real.cosh_pos (q 2)).ne')
    · norm_num [g₁]
  let q₁ : ℝ → Fin 3 → ℝ := fun s ↦
    ![(1 / 2 : ℝ) * Real.log (1 - Real.exp (-2 * s)), 0, Real.arcosh (Real.exp s)]
  let v₁ : ℝ → Fin 3 → ℝ := fun s ↦
    ![1 / (Real.exp (2 * s) - 1), 0, Real.exp s / √(Real.exp (2 * s) - 1)]
  let γ₁ : ℝ → U₁ := fun s ↦ if hs : 0 < s then
    ⟨q₁ s, Real.arcosh_pos (Real.one_lt_exp_iff.mpr hs)⟩ else ⟨![0, 0, 1], by simp [U₁]⟩
  have hEq : Set.EqOn (Subtype.val ∘ γ₁) q₁ (Set.Ioo (0 : ℝ) 3) := fun s hs ↦ by simp [γ₁, hs.1]
  have harg_pos : ∀ {s : ℝ}, 0 < s → 0 < 1 - Real.exp (-2 * s) := fun {s} hs ↦ by
    have : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hderiv : ∀ {s : ℝ}, 0 < s → HasDerivAt q₁ (v₁ s) s := fun {s} hs ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · have hlin : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      have hlog := (((hasDerivAt_const s (1 : ℝ)).fun_sub hlin.exp).log
        (harg_pos hs).ne').const_mul (1 / 2 : ℝ)
      refine hlog.congr_deriv ?_; change _ = 1 / (Real.exp (2 * s) - 1)
      have h1m : 1 - (Real.exp (2 * s))⁻¹ ≠ 0 := by
        simpa [neg_mul, Real.exp_neg] using (harg_pos hs).ne'
      rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
      field_simp [(Real.exp_pos (2 * s)).ne',
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 2 * s))).ne', h1m]; ring
    · exact hasDerivAt_const s 0
    · refine ((Real.hasDerivAt_arcosh (Real.one_lt_exp_iff.mpr hs)).comp s
        (Real.hasDerivAt_exp s)).congr_deriv ?_
      change _ = Real.exp s / √(Real.exp (2 * s) - 1)
      rw [show Real.exp s ^ 2 = Real.exp (2 * s) by rw [sq, ← Real.exp_add, two_mul],
        div_eq_inv_mul]
  have hq₁_cd : ContDiffOn ℝ 2 q₁ (Set.Ioo (0 : ℝ) 3) := fun s hs ↦ by
    refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr (harg_pos hs.1).ne').comp s
        (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).exp)))
    · exact contDiffAt_const
    · exact (Real.contDiffAt_arcosh (Real.one_lt_exp_iff.mpr hs.1)).comp s contDiffAt_id.exp
  have hg₁_eval : ∀ {s : ℝ}, 0 < s → g₁ (q₁ s) 0 = Real.exp (2 * s) - 1 ∧
      g₁ (q₁ s) 1 = -Real.exp (2 * s) ∧ g₁ (q₁ s) 2 = -1 := fun {s} hs ↦ by
    have h1 := (Real.one_lt_exp_iff.mpr hs).le
    have hsq : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [sq, ← Real.exp_add, two_mul]
    have hnn : 0 ≤ Real.exp (2 * s) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * s)]
    refine ⟨?_, ?_, rfl⟩
    · change Real.sinh (Real.arcosh (Real.exp s)) ^ 2 = Real.exp (2 * s) - 1
      rw [Real.sinh_arcosh h1, hsq, Real.sq_sqrt hnn]
    · change -(Real.cosh (Real.arcosh (Real.exp s)) ^ 2) = -Real.exp (2 * s)
      rw [Real.cosh_arcosh h1, hsq]
  have hlag_val : ∀ s ∈ Set.Ioo (0 : ℝ) 3, diagLagrangian g₁ (q₁ s) (deriv q₁ s) = -1 / 2 := by
    intro s hs
    have h2e1 : 0 < Real.exp (2 * s) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hs.1]))
    rw [diagLagrangian_def, Fin.sum_univ_three, (hderiv hs.1).deriv, (hg₁_eval hs.1).1,
      (hg₁_eval hs.1).2.1, (hg₁_eval hs.1).2.2]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp_rw [div_pow]
    rw [Real.sq_sqrt h2e1.le,
      show Real.exp s ^ 2 = Real.exp (2 * s) by rw [sq, ← Real.exp_add, two_mul]]
    field_simp [h2e1.ne']; ring
  let w₁ : Fin 3 → ℝ → ℝ := ![fun t ↦ Real.sinh t ^ 2, fun t ↦ -(Real.cosh t ^ 2), fun _ ↦ -1]
  have hgeo : (diagContMDiffMetric g₁ U₁ hg₁ hnd₁).leviCivitaConnection.IsGeodesicOn γ₁
      (Set.Ioo (0 : ℝ) 3) := by
    refine diagMetric_isPseudoGeodesicCurveOn_of_clairaut_on hg₁ hnd₁ w₁ 2
      (fun y _ i ↦ by fin_cases i <;> rfl) hq₁_cd hEq ?_
      (fun s₁ hs₁ s₂ hs₂ ↦ by rw [hlag_val s₁ hs₁, hlag_val s₂ hs₂]) ?_
    · intro i hi s₁ hs₁ s₂ hs₂; fin_cases i
      · have h1ne : Real.exp (2 * s₁) - 1 ≠ 0 :=
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hs₁.1]))).ne'
        have h2ne : Real.exp (2 * s₂) - 1 ≠ 0 :=
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hs₂.1]))).ne'
        change g₁ (q₁ s₁) 0 * deriv q₁ s₁ 0 = g₁ (q₁ s₂) 0 * deriv q₁ s₂ 0
        rw [(hg₁_eval hs₁.1).1, (hg₁_eval hs₂.1).1, (hderiv hs₁.1).deriv, (hderiv hs₂.1).deriv]
        simp only [v₁, Matrix.cons_val_zero]; rw [mul_one_div_cancel h1ne, mul_one_div_cancel h2ne]
      · rw [(hderiv hs₁.1).deriv, (hderiv hs₂.1).deriv]; simp [v₁]
      · exact absurd rfl hi
    · intro u v hau huv _ hconst
      have hm : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
      have hm0 : 0 < (u + v) / 2 := hau.trans hm.1
      have hv0 := (hasDerivAt_pi.mp (hderiv hm0) 2).unique
        ((hasDerivAt_const _ (q₁ u 2)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun r hr ↦ hconst hr))
      have hv0' : Real.exp ((u + v) / 2) / √(Real.exp (2 * ((u + v) / 2)) - 1) = 0 := by
        simpa [v₁] using hv0
      have h2e1_m : 0 < Real.exp (2 * ((u + v) / 2)) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      have hv_pos : 0 < Real.exp ((u + v) / 2) / √(Real.exp (2 * ((u + v) / 2)) - 1) :=
        div_pos (Real.exp_pos ((u + v) / 2)) (Real.sqrt_pos.mpr h2e1_m)
      linarith [hv_pos, hv0']
  refine ⟨g₁, U₁, hg₁, hnd₁, γ₁, 0, 3, by norm_num, hgeo, fun s hs ↦ ?_, 1, ⟨by norm_num, by
      norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [diagContMDiffMetric_curveVelocityWithin hg₁ hnd₁ hgeo.mdifferentiableOn hs,
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hEq),
      hEq hs, hlag_val s hs]; ring
  · have h1m : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    have h2m : (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    rw [diagMomentum_def, diagMomentum_def, hEq h1m, hEq h2m,
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h1m) hEq),
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h2m) hEq),
      (hderiv (by norm_num : (0 : ℝ) < 1)).deriv, (hderiv (by norm_num : (0 : ℝ) < 2)).deriv,
      (hg₁_eval (by norm_num : (0 : ℝ) < 1)).2.2, (hg₁_eval (by norm_num : (0 : ℝ) < 2)).2.2]
    intro heq
    have hsq := congrArg (fun x ↦ x ^ 2) (show v₁ 1 2 = v₁ 2 2 by linarith)
    have h2e2 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2 * 1))
    have h2e4 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2 * 2))
    simp only [v₁, Matrix.cons_val, div_pow, Real.sq_sqrt h2e2.le, Real.sq_sqrt h2e4.le] at hsq
    rw [show Real.exp 1 ^ 2 = Real.exp 2 by rw [sq, ← Real.exp_add]; norm_num,
      show Real.exp 2 ^ 2 = Real.exp 4 by rw [sq, ← Real.exp_add]; norm_num,
      show (2 * (1 : ℝ)) = 2 by norm_num, show (2 * (2 : ℝ)) = 4 by norm_num] at hsq
    have hexp2_ne : Real.exp 2 - 1 ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
    have hexp4_ne : Real.exp 4 - 1 ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)]
    have hcross : Real.exp 2 * (Real.exp 4 - 1) = Real.exp 4 * (Real.exp 2 - 1) := by
      field_simp [hexp2_ne, hexp4_ne] at hsq; linarith
    exact (Real.exp_strictMono (by norm_num : (2 : ℝ) < 4)).ne (by linarith)

/-- **Sharpness witness for the Clairaut converse**: on the 2D `S²` surface metric
`![Real.cos (q 1) ^ 2, 1]` (in longitude/latitude `(q 0, q 1)`), the parallel `q s = ![s, π / 4]`
has constant cyclic momentum `1 / 2` and constant energy `1 / 4`, yet is NOT a geodesic because
`deriv q s 1 = 0` everywhere, proving the dense non-parallel hypothesis in the Clairaut converse
is sharp. -/
private theorem not_isPseudoGeodesicCurveOn_parallel_witness :
    ∃ (g : (Fin 2 → ℝ) → Fin 2 → ℝ) (U : TopologicalSpace.Opens (Fin 2 → ℝ))
      (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ q ∈ U, ∀ i, g q i ≠ 0) (γ : ℝ → U),
      (∀ y ∈ U, g y = ![Real.cos (y 1) ^ 2, 1]) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, (γ s : Fin 2 → ℝ) = ![s, Real.pi / 4]) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ (Set.Ioo 0 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        diagMomentum g ((Subtype.val ∘ γ) s) (deriv (Subtype.val ∘ γ) s) 0 = 1 / 2) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        diagLagrangian g ((Subtype.val ∘ γ) s) (deriv (Subtype.val ∘ γ) s) = 1 / 4) ∧
      ¬ (diagContMDiffMetric g U hg hnd).leviCivitaConnection.IsGeodesicOn γ (Set.Ioo 0 1) := by
  let g₂ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun q ↦ ![Real.cos (q 1) ^ 2, 1]
  let U₂ : TopologicalSpace.Opens (Fin 2 → ℝ) :=
    ⟨{q : Fin 2 → ℝ | q 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)},
      isOpen_Ioo.preimage (continuous_apply 1)⟩
  have hg₂ : ContDiffOn ℝ ∞ g₂ U₂ := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
    fin_cases i
    · exact (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).pow 2
    · exact contDiff_const
  have hnd₂ : ∀ q ∈ U₂, ∀ i : Fin 2, g₂ q i ≠ 0 := fun q hq i ↦ by
    fin_cases i
    · exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo hq).ne'
    · norm_num [g₂]
  let γ₂ : ℝ → U₂ := fun s ↦ ⟨![s, Real.pi / 4],
    ⟨by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [Real.pi_pos],
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [Real.pi_pos]⟩⟩
  have hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 γ₂ (Set.Ioo 0 1) := by
    refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff U₂ γ₂ (Set.Ioo 0 1)).mp ?_
    rw [contMDiffOn_iff_contDiffOn]
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  have hderiv_q₂ : ∀ s : ℝ, deriv (Subtype.val ∘ γ₂) s = ![1, 0] := fun s ↦
    (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hasDerivAt_id s
      · exact hasDerivAt_const s (Real.pi / 4)).deriv
  have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨g₂, U₂, hg₂, hnd₂, γ₂, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hγ₂,
    fun s _ ↦ by
      rw [diagMomentum_def, hderiv_q₂ s]
      dsimp only [γ₂, g₂, Function.comp_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      exact hcos_sq,
    fun s _ ↦ by
      rw [diagLagrangian_def, Fin.sum_univ_two, hderiv_q₂ s]
      dsimp only [γ₂, g₂, Function.comp_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero, hcos_sq]
      norm_num,
    fun hgeo ↦ ?_⟩
  have hel := (diagMetric_isPseudoGeodesicCurveOn_iff_accel hg₂ hnd₂ hγ₂).mp
    hgeo (1 / 2) ⟨by norm_num, by norm_num⟩ 1
  have hd2 : deriv (deriv (Subtype.val ∘ γ₂)) (1 / 2) = 0 := by
    rw [show deriv (Subtype.val ∘ γ₂) = fun _ ↦ ![1, 0] from funext hderiv_q₂]
    exact deriv_const (1 / 2) _
  have hc10 : coordPartialScalar 1 (fun y ↦ g₂ y 0) ((Subtype.val ∘ γ₂) (1 / 2)) = -1 := by
    have h0 : HasDerivAt (fun t ↦ g₂ (Function.update ((Subtype.val ∘ γ₂) (1 / 2)) 1 t) 0)
        (2 * Real.cos (Real.pi / 4) ^ 1 * (-Real.sin (Real.pi / 4))) (Real.pi / 4) := by
      refine ((Real.hasDerivAt_cos (Real.pi / 4)).pow 2).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun t ↦ by simp [g₂]
    have hupd : HasDerivAt
        (fun t ↦ g₂ (Function.update ((Subtype.val ∘ γ₂) (1 / 2)) 1 t) 0)
        (2 * Real.cos (Real.pi / 4) ^ 1 * (-Real.sin (Real.pi / 4)))
        ((Subtype.val ∘ γ₂) (1 / 2) 1) := by
      simpa [γ₂] using h0
    have hcp := HasDerivAt.coordPartialScalar_eq (i := 1) (f := fun y ↦ g₂ y 0)
      (x := (Subtype.val ∘ γ₂) (1 / 2)) hupd
    rw [hcp, pow_one, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hd2, Fin.sum_univ_two, Fin.sum_univ_two, hderiv_q₂ (1 / 2), hc10] at hel
  simp only [g₂, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hel
  norm_num at hel

end NontrivialWitnesses

end PaperLib.PseudoEuclidean
