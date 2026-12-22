/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import TauCeti.Analysis.Fredholm.LevelSet.Inclusion
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Oblique Manifold and Its Extrinsic Riemannian Calculus

For a real inner product space `E` and a finite index set `J`, the *oblique manifold*
`Optimization.obliqueManifold E J` is the subset of the Hilbert direct sum `WithLp 2 (J → E)`
consisting of families `X` of unit vectors (`∀ j: J, ‖X.ofLp j‖ = 1`). When
`E = EuclideanSpace ℝ I` with `I` finite, `Matrix.obliqueAmbientEquiv I J` identifies
`Matrix I J ℝ` linearly with `WithLp 2 (J → EuclideanSpace ℝ I)` so that the ambient inner product
is the Frobenius inner product `(Aᵀ * B).trace` and membership in the oblique manifold is the
unit-column condition `Matrix.IsOblique Z` (equivalently `(Zᵀ * Z).diag = 1`).

Using the implicit-function level-set atlas (`TauCeti.levelSetChartedSpace`) for the column
squared-norm map `X ↦ fun j ↦ ⟪X.ofLp j, X.ofLp j⟫_ℝ` and the induced Riemannian metric
(`TauCeti.inducedRiemannianMetric`), this module equips `Optimization.obliqueManifold E J` with
its analytic manifold structure and induced Riemannian metric, and establishes the extrinsic
formulas for its tangent space, orthogonal tangent projection, Riemannian gradient, and Riemannian
Hessian of smoothly extended ambient functions.

## Main declarations

- `Optimization.columnNormSq`, `Optimization.columnNormSqDeriv`: the smooth column squared-norm map
  on `WithLp 2 (J → E)` and its strict Fréchet derivative.
- `Optimization.obliqueManifold`, `Optimization.obliqueModel`: the oblique manifold as a regular
  level set in `WithLp 2 (J → E)` and its model with corners
  `𝓘(ℝ, Fin (Fintype.card J * (Module.finrank ℝ E - 1)) → ℝ)`.
- `Optimization.obliqueRoundMetric`, `Optimization.obliqueManifold.instChartedSpace`,
  `Optimization.obliqueManifold.instIsManifold`,
  `Optimization.obliqueManifold.instRiemannianBundle`,
  `Optimization.obliqueManifold.instIsContMDiffRiemannianBundle`,
  `Optimization.obliqueManifold.instIsContinuousRiemannianBundle`: smooth atlas and induced
  analytic Riemannian metric on `Optimization.obliqueManifold E J`.
- `Optimization.obliqueTangentSubmodule`, `Optimization.obliqueTangentEquiv`,
  `Optimization.obliqueTangentProj`: columnwise orthogonal tangent subspace, isometric tangent
  identification, and orthogonal projection `Z ↦ fun j ↦ Z_j - ⟪X_j, Z_j⟫ X_j`.
- `Optimization.mvfderiv_coe_mgradient_comp_coe_obliqueManifold`,
  `Optimization.mgradient_comp_coe_obliqueManifold_eq_zero_iff`: extrinsic Riemannian gradient
  projection formula and first-order stationarity characterization.
- `Optimization.hessian_comp_coe_obliqueManifold`,
  `Optimization.hessian_comp_coe_obliqueManifold_self`: extrinsic-to-intrinsic Riemannian Hessian
  formula subtracting `∑ j, ⟪(U₁)_j, (U₂)_j⟫ * ⟪(∇F X)_j, X_j⟫`.
- `Matrix.ddiag`, `Matrix.IsOblique`, `Matrix.toObliqueAmbient`, `Matrix.ofObliqueAmbient`,
  `Matrix.obliqueAmbientEquiv`: matrix diagonal-part operator and Frobenius ambient bridge.

## Source correspondence

- oblique manifold geometry and extrinsic calculus (Absil,
  Mahony, and Sepulchre, *Optimization Algorithms on Matrix Manifolds*, Princeton University Press,
  2008, §3.3; Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University
  Press, 2023, §7.4).
- `Optimization.columnNormSq`,
  `Optimization.columnNormSqDeriv`, `Optimization.obliqueManifold`, `Optimization.obliqueModel`,
  `Optimization.obliqueRoundMetric`, `Optimization.obliqueTangentSubmodule`,
  `Optimization.obliqueTangentEquiv`, `Optimization.obliqueTangentProj`, `Matrix.ddiag`,
  `Matrix.IsOblique`, `Matrix.toObliqueAmbient`, `Matrix.ofObliqueAmbient`,
  `Matrix.obliqueAmbientEquiv`.
- `Optimization.mem_obliqueManifold_iff`,
  `Optimization.isCompact_obliqueManifold`, `Optimization.nonempty_obliqueManifold_iff`,
  `Optimization.contMDiff_coe_obliqueManifold`, `Optimization.range_mfderiv_coe_obliqueManifold`,
  `Optimization.injective_mfderiv_coe_obliqueManifold`,
  `Optimization.inner_tangentSpace_obliqueManifold`,
  `Optimization.norm_tangentSpace_obliqueManifold`.
-
  `Optimization.mvfderiv_coe_mgradient_comp_coe_obliqueManifold`,
  `Optimization.mgradient_comp_coe_obliqueManifold_eq_zero_iff`,
  `Optimization.hessian_comp_coe_obliqueManifold`,
  `Optimization.hessian_comp_coe_obliqueManifold_self`,
  `Matrix.ofObliqueAmbient_obliqueTangentProj`,
  `Optimization.exists_obliqueManifold_fin_two_witness`.

## References

* Can Yaras, Peng Wang, Zhihui Zhu, Laura Balzano, Qing Qu, *Neural Collapse with Normalized
  Features: A Geometric Analysis over the Riemannian Manifold*, arXiv:2209.09211 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

universe u v w

namespace Optimization

section CarrierDefs

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : Type v)

/-- The column squared-norm map sending `X : WithLp 2 (J → E)` to `j ↦ ⟪X.ofLp j, X.ofLp j⟫_ℝ`. -/
def columnNormSq (X : WithLp 2 (J → E)) : J → ℝ :=
  fun j ↦ ⟪X.ofLp j, X.ofLp j⟫_ℝ

variable {E J} in
@[simp]
theorem columnNormSq_apply (X : WithLp 2 (J → E)) (j : J) :
    columnNormSq E J X j = ⟪X.ofLp j, X.ofLp j⟫_ℝ := by
  rw [columnNormSq]

/-- The **oblique manifold** `OB(E, J)` of `J`-indexed families of unit vectors in `E`, realized as
the regular level set `{X : WithLp 2 (J → E) | columnNormSq E J X = fun _ ↦ 1}`. -/
@[expose] def obliqueManifold : Set (WithLp 2 (J → E)) :=
  {X | columnNormSq E J X = fun _ ↦ 1}

variable {E J} in
/-- Membership in `Optimization.obliqueManifold` is equivalent to every column having unit norm. -/
theorem mem_obliqueManifold_iff {X : WithLp 2 (J → E)} :
    X ∈ obliqueManifold E J ↔ ∀ j : J, ‖X.ofLp j‖ = 1 := by
  rw [obliqueManifold, Set.mem_ofPred_eq, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [columnNormSq_apply, real_inner_self_eq_norm_sq,
    sq_eq_one_iff, or_iff_left (by linarith [norm_nonneg (X.ofLp j)])]

variable {E J} in
/-- Every column of a point in `Optimization.obliqueManifold` has norm `1`. -/
theorem norm_ofLp_of_mem_obliqueManifold {X : WithLp 2 (J → E)}
    (hX : X ∈ obliqueManifold E J) (j : J) : ‖X.ofLp j‖ = 1 :=
  (mem_obliqueManifold_iff.1 hX) j

end CarrierDefs

section LevelSet

section TopologicalOblique

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : Type v)

/-- `Optimization.obliqueManifold E J` is closed in `WithLp 2 (J → E)`. -/
theorem isClosed_obliqueManifold : IsClosed (obliqueManifold E J) := by
  have hcont : Continuous (columnNormSq E J) :=
    continuous_pi fun j ↦
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ E))).inner
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ E)))
  exact isClosed_eq hcont continuous_const

end TopologicalOblique

section FintypeLevelSet

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (J : Type v) [Fintype J]

omit [Fintype J] in
private def evalColCLM (j : J) : WithLp 2 (J → E) →L[ℝ] E :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ E) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ E)).toContinuousLinearMap

omit [Fintype J] in
private theorem evalColCLM_apply (j : J) (X : WithLp 2 (J → E)) :
    evalColCLM E J j X = X.ofLp j := rfl

/-- Smoothness of `Optimization.columnNormSq`. -/
theorem contDiff_columnNormSq {r : WithTop ℕ∞} : ContDiff ℝ r (columnNormSq E J) := by
  refine contDiff_pi.2 fun j ↦ ?_
  exact (evalColCLM E J j).contDiff.inner ℝ (evalColCLM E J j).contDiff

/-- Analyticity / arbitrary `ℕ∞ω`-smoothness of `Optimization.columnNormSq`. -/
theorem contDiff_columnNormSq_omega {r : ℕ∞ω} : ContDiff ℝ r (columnNormSq E J) := by
  refine contDiff_pi.2 fun j ↦ ?_
  exact (evalColCLM E J j).contDiff.inner ℝ (evalColCLM E J j).contDiff

omit [Fintype J] in
/-- The Fréchet derivative of `Optimization.columnNormSq` at `X`, sending `U` to
`j ↦ 2 * ⟪X.ofLp j, U.ofLp j⟫_ℝ`. -/
def columnNormSqDeriv (X : WithLp 2 (J → E)) : WithLp 2 (J → E) →L[ℝ] J → ℝ :=
  ContinuousLinearMap.pi fun j ↦
    (2 : ℝ) • ((innerSL ℝ (X.ofLp j)).comp (evalColCLM E J j))

omit [Fintype J] in
variable {E J} in
@[simp]
theorem columnNormSqDeriv_apply (X U : WithLp 2 (J → E)) (j : J) :
    columnNormSqDeriv E J X U j = 2 * ⟪X.ofLp j, U.ofLp j⟫_ℝ := by
  simp [columnNormSqDeriv, evalColCLM_apply]

omit [Fintype J] in
/-- Strict differentiability of `Optimization.columnNormSq` at every `X`. -/
theorem hasStrictFDerivAt_columnNormSq [Finite J] (X : WithLp 2 (J → E)) :
    HasStrictFDerivAt (columnNormSq E J) (columnNormSqDeriv E J X) X := by
  cases nonempty_fintype J
  refine hasStrictFDerivAt_pi'.2 fun j ↦ ?_
  have hj : HasStrictFDerivAt (evalColCLM E J j) (evalColCLM E J j) X :=
    (evalColCLM E J j).hasStrictFDerivAt
  refine (hj.inner ℝ hj).congr_fderiv ?_
  ext U
  simp only [ContinuousLinearMap.proj_apply, columnNormSqDeriv_apply,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    evalColCLM_apply, real_inner_comm (U.ofLp j) (X.ofLp j)]
  ring

omit [Fintype J] in
variable {E J} in
/-- Surjectivity of `Optimization.columnNormSqDeriv` at any family `X` of unit vectors. -/
theorem columnNormSqDeriv_surjective {X : WithLp 2 (J → E)}
    (hX : ∀ j : J, ‖X.ofLp j‖ = 1) :
    Surjective (columnNormSqDeriv E J X) := by
  intro t
  refine ⟨WithLp.toLp 2 (fun j ↦ (t j / 2) • X.ofLp j), ?_⟩
  ext j
  have hj : ⟪X.ofLp j, X.ofLp j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hX j, one_pow]
  rw [columnNormSqDeriv_apply, WithLp.ofLp_toLp, real_inner_smul_right, hj]
  ring

private theorem finrank_withLp_pi [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (J → E)) = Fintype.card J * Module.finrank ℝ E := by
  rw [(WithLp.linearEquiv 2 ℝ (J → E)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {E J} in
/-- Fredholm index of `Optimization.columnNormSqDeriv` at a family of unit vectors. -/
theorem index_columnNormSqDeriv [FiniteDimensional ℝ E] {X : WithLp 2 (J → E)}
    (hX : ∀ j : J, ‖X.ofLp j‖ = 1) :
    (columnNormSqDeriv E J X).index =
      (Fintype.card J * (Module.finrank ℝ E - 1) : ℕ) := by
  have h₁ := (columnNormSqDeriv E J X).index_of_surjective (columnNormSqDeriv_surjective hX)
  have h₂ := (columnNormSqDeriv E J X).index_eq_of_finiteDimensional
  rw [finrank_withLp_pi, Module.finrank_fintype_fun_eq_card] at h₂
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    have hne : X.ofLp j₀ ≠ 0 := by
      intro h0
      have := hX j₀
      simp [h0] at this
    have hpos : 1 ≤ Module.finrank ℝ E :=
      Module.finrank_pos_iff.2 ⟨⟨X.ofLp j₀, 0, hne⟩⟩
    have hmul : Fintype.card J * (Module.finrank ℝ E - 1) + Fintype.card J =
        Fintype.card J * Module.finrank ℝ E := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
    omega
  · have hcard : Fintype.card J = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hJ)
    simp [hcard] at h₂ ⊢
    omega

variable {E J} in
/-- Squared ambient norm of `X ∈ obliqueManifold E J` equals `Fintype.card J`. -/
theorem norm_sq_of_mem_obliqueManifold {X : WithLp 2 (J → E)}
    (hX : X ∈ obliqueManifold E J) : ‖X‖ ^ 2 = Fintype.card J := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [norm_ofLp_of_mem_obliqueManifold hX]

omit [Fintype J] in
/-- When `E` is finite-dimensional, `Optimization.obliqueManifold E J` is compact. -/
theorem isCompact_obliqueManifold [Finite J] [FiniteDimensional ℝ E] :
    IsCompact (obliqueManifold E J) := by
  let _ : Fintype J := Fintype.ofFinite J
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_obliqueManifold E J)
    ((Metric.isBounded_closedBall (x := (0 : WithLp 2 (J → E)))
      (r := Real.sqrt (Fintype.card J))).subset fun X hX ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg X),
    norm_sq_of_mem_obliqueManifold hX]

omit [Fintype J] in
/-- Characterization of nonemptiness of `Optimization.obliqueManifold E J`. -/
theorem nonempty_obliqueManifold_iff [FiniteDimensional ℝ E] :
    (obliqueManifold E J).Nonempty ↔ IsEmpty J ∨ 1 ≤ Module.finrank ℝ E := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hJ : IsEmpty J
    · exact Or.inl hJ
    · rw [not_isEmpty_iff] at hJ
      obtain ⟨j₀⟩ := hJ
      have hne : X.ofLp j₀ ≠ 0 := by
        intro h0
        have := norm_ofLp_of_mem_obliqueManifold hX j₀
        simp [h0] at this
      exact Or.inr (Module.finrank_pos_iff.2 ⟨⟨X.ofLp j₀, 0, hne⟩⟩)
  · rcases h with hJ | hpos
    · exact ⟨0, mem_obliqueManifold_iff.2 fun j ↦ hJ.elim j⟩
    · have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine ⟨WithLp.toLp 2 (fun _ : J ↦ (‖v‖⁻¹ : ℝ) • v), mem_obliqueManifold_iff.2 fun _ ↦ ?_⟩
      rw [WithLp.ofLp_toLp, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Model space dimension `|J| * (dim E - 1)` of `Optimization.obliqueManifold E J`. -/
abbrev obliqueDim : ℕ :=
  Fintype.card J * (Module.finrank ℝ E - 1)

/-- Boundaryless Euclidean model with corners for `Optimization.obliqueManifold E J`. -/
abbrev obliqueModel :
    ModelWithCorners ℝ (Fin (obliqueDim E J) → ℝ) (Fin (obliqueDim E J) → ℝ) :=
  𝓘(ℝ, Fin (obliqueDim E J) → ℝ)

namespace obliqueManifold

omit [Fintype J] in
/-- Compactness instance on `Optimization.obliqueManifold E J`. -/
instance instCompactSpace [Finite J] [FiniteDimensional ℝ E] : CompactSpace (obliqueManifold E J) :=
  isCompact_iff_compactSpace.1 (isCompact_obliqueManifold E J)

/-- Regular level-set charted space structure on `Optimization.obliqueManifold E J`. -/
instance instChartedSpace [FiniteDimensional ℝ E] :
    ChartedSpace (Fin (obliqueDim E J) → ℝ) (obliqueManifold E J) :=
  TauCeti.levelSetChartedSpace (fun X _ ↦ hasStrictFDerivAt_columnNormSq E J X)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
    (fun _ hX ↦ columnNormSqDeriv_surjective (mem_obliqueManifold_iff.1 hX))
    (fun _ hX ↦ index_columnNormSqDeriv (mem_obliqueManifold_iff.1 hX))

/-- Smooth and analytic (`r : ℕ∞ω`) manifold instance on `Optimization.obliqueManifold E J`. -/
instance instIsManifold [FiniteDimensional ℝ E] (r : ℕ∞ω) :
    IsManifold (obliqueModel E J) r (obliqueManifold E J) :=
  TauCeti.isManifold_levelSet _ _ _ _ fun _ _ ↦ (contDiff_columnNormSq_omega E J).contDiffAt

end obliqueManifold

/-- Smoothness of the ambient inclusion `obliqueManifold E J → WithLp 2 (J → E)`. -/
theorem contMDiff_coe_obliqueManifold [FiniteDimensional ℝ E] {r : ℕ∞ω} :
    ContMDiff (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E)) r
      ((↑) : obliqueManifold E J → WithLp 2 (J → E)) :=
  TauCeti.contMDiff_coe_levelSet _ _ _ _ fun _ _ ↦ (contDiff_columnNormSq_omega E J).contDiffAt

variable {E J} in
/-- Smoothness of codomain-restricted maps into `Optimization.obliqueManifold E J`. -/
theorem contMDiff_codRestrict_obliqueManifold [FiniteDimensional ℝ E]
    {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] {r : ℕ∞ω}
    {g : M → WithLp 2 (J → E)} (hg : ContMDiff I' 𝓘(ℝ, WithLp 2 (J → E)) r g)
    (hmem : ∀ x, g x ∈ obliqueManifold E J) :
    ContMDiff I' (obliqueModel E J) r (fun x ↦ (⟨g x, hmem x⟩ : obliqueManifold E J)) :=
  ContMDiff.codRestrict_levelSet (fun X _ ↦ hasStrictFDerivAt_columnNormSq E J X)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
    (fun _ hX ↦ columnNormSqDeriv_surjective (mem_obliqueManifold_iff.1 hX))
    (fun _ hX ↦ index_columnNormSqDeriv (mem_obliqueManifold_iff.1 hX)) hg hmem

variable {E J} in
/-- The differential of the ambient inclusion has range `ker (columnNormSqDeriv E J X.1)`. -/
theorem range_mfderiv_coe_obliqueManifold [FiniteDimensional ℝ E] (X : obliqueManifold E J) :
    (mfderiv (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E))
      ((↑) : obliqueManifold E J → WithLp 2 (J → E)) X).range =
      (columnNormSqDeriv E J X.val).ker :=
  TauCeti.range_mfderiv_coe_levelSet (fun Y _ ↦ hasStrictFDerivAt_columnNormSq E J Y)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
    (fun _ hY ↦ columnNormSqDeriv_surjective (mem_obliqueManifold_iff.1 hY))
    (fun _ hY ↦ index_columnNormSqDeriv (mem_obliqueManifold_iff.1 hY)) X

variable {E J} in
/-- Injectivity of the differential of the ambient inclusion of `obliqueManifold E J`. -/
theorem injective_mfderiv_coe_obliqueManifold [FiniteDimensional ℝ E] (X : obliqueManifold E J) :
    Injective (mfderiv (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E))
      ((↑) : obliqueManifold E J → WithLp 2 (J → E)) X) :=
  TauCeti.injective_mfderiv_coe_levelSet (fun Y _ ↦ hasStrictFDerivAt_columnNormSq E J Y)
    (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _)
    (fun _ hY ↦ columnNormSqDeriv_surjective (mem_obliqueManifold_iff.1 hY))
    (fun _ hY ↦ index_columnNormSqDeriv (mem_obliqueManifold_iff.1 hY)) X

variable {E J} in
/-- Injectivity of `mvfderiv` of the ambient inclusion of `obliqueManifold E J`. -/
theorem injective_mvfderiv_coe_obliqueManifold [FiniteDimensional ℝ E] (X : obliqueManifold E J) :
    Injective (mvfderiv (obliqueModel E J)
      ((↑) : obliqueManifold E J → WithLp 2 (J → E)) X) := by
  intro v w hvw
  apply injective_mfderiv_coe_obliqueManifold X
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, hvw]

/-- Analytic Riemannian metric on `Optimization.obliqueManifold E J` induced by the ambient
Hilbert direct sum `WithLp 2 (J → E)`. -/
def obliqueRoundMetric [FiniteDimensional ℝ E] :
    ContMDiffRiemannianMetric (obliqueModel E J) ω (Fin (obliqueDim E J) → ℝ)
      (fun X : obliqueManifold E J ↦ TangentSpace (obliqueModel E J) X) :=
  TauCeti.inducedRiemannianMetric (n := ω)
    ((↑) : obliqueManifold E J → WithLp 2 (J → E))
    (contMDiff_coe_obliqueManifold E J)
    injective_mvfderiv_coe_obliqueManifold

namespace obliqueManifold

/-- Induced Riemannian bundle instance on `Optimization.obliqueManifold E J`. -/
instance instRiemannianBundle [FiniteDimensional ℝ E] :
    RiemannianBundle (fun X : obliqueManifold E J ↦ TangentSpace (obliqueModel E J) X) :=
  ⟨(obliqueRoundMetric E J).toRiemannianMetric⟩

/-- Analyticity of the induced Riemannian bundle on `Optimization.obliqueManifold E J`. -/
instance instIsContMDiffRiemannianBundle [FiniteDimensional ℝ E] :
    IsContMDiffRiemannianBundle (obliqueModel E J) ω (Fin (obliqueDim E J) → ℝ)
      (fun X : obliqueManifold E J ↦ TangentSpace (obliqueModel E J) X) :=
  Bundle.instIsContMDiffRiemannianBundle (obliqueRoundMetric E J)

/-- Continuity of the induced Riemannian bundle on `Optimization.obliqueManifold E J`. -/
instance instIsContinuousRiemannianBundle [FiniteDimensional ℝ E] :
    IsContinuousRiemannianBundle (Fin (obliqueDim E J) → ℝ)
      (fun X : obliqueManifold E J ↦ TangentSpace (obliqueModel E J) X) :=
  Bundle.instIsContinuousRiemannianBundle (obliqueRoundMetric E J).toContinuousRiemannianMetric

end obliqueManifold

end FintypeLevelSet

end LevelSet

section TangentProj

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type v}

/-- Orthogonal projection of an ambient vector `Z : WithLp 2 (J → E)` onto the extrinsic tangent
space at `X : obliqueManifold E J`, acting columnwise by
`j ↦ Z.ofLp j - ⟪X.1.ofLp j, Z.ofLp j⟫_ℝ • X.1.ofLp j`. -/
def obliqueTangentProj (X : obliqueManifold E J) (Z : WithLp 2 (J → E)) : WithLp 2 (J → E) :=
  WithLp.toLp 2 fun j ↦ Z.ofLp j - ⟪X.val.ofLp j, Z.ofLp j⟫_ℝ • X.val.ofLp j

theorem obliqueTangentProj_def (X : obliqueManifold E J) (Z : WithLp 2 (J → E)) :
    obliqueTangentProj X Z =
      WithLp.toLp 2 fun j ↦ Z.ofLp j - ⟪X.val.ofLp j, Z.ofLp j⟫_ℝ • X.val.ofLp j := by
  rw [obliqueTangentProj]

@[simp]
theorem ofLp_obliqueTangentProj (X : obliqueManifold E J) (Z : WithLp 2 (J → E)) (j : J) :
    (obliqueTangentProj X Z).ofLp j = Z.ofLp j - ⟪X.val.ofLp j, Z.ofLp j⟫_ℝ • X.val.ofLp j := by
  rw [obliqueTangentProj, WithLp.ofLp_toLp]

/-- Extrinsic tangent subspace `{U : WithLp 2 (J → E) | ∀ j, ⟪X.1.ofLp j, U.ofLp j⟫_ℝ = 0}` at
`X : obliqueManifold E J`. -/
def obliqueTangentSubmodule (X : obliqueManifold E J) : Submodule ℝ (WithLp 2 (J → E)) :=
  (columnNormSqDeriv E J X.val).ker

@[simp]
theorem mem_obliqueTangentSubmodule_iff {X : obliqueManifold E J} {U : WithLp 2 (J → E)} :
    U ∈ obliqueTangentSubmodule X ↔ ∀ j : J, ⟪X.val.ofLp j, U.ofLp j⟫_ℝ = 0 := by
  rw [obliqueTangentSubmodule, LinearMap.mem_ker, funext_iff]
  simp [columnNormSqDeriv_apply]

/-- `Optimization.obliqueTangentProj X Z` belongs to `Optimization.obliqueTangentSubmodule X`. -/
theorem obliqueTangentProj_mem (X : obliqueManifold E J) (Z : WithLp 2 (J → E)) :
    obliqueTangentProj X Z ∈ obliqueTangentSubmodule X := by
  rw [mem_obliqueTangentSubmodule_iff]
  intro j
  have hnorm : ⟪X.val.ofLp j, X.val.ofLp j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_ofLp_of_mem_obliqueManifold X.property j, one_pow]
  rw [ofLp_obliqueTangentProj, inner_sub_right, real_inner_smul_right, hnorm]
  ring

@[simp]
theorem obliqueTangentProj_eq_self_of_mem {X : obliqueManifold E J} {U : WithLp 2 (J → E)}
    (hU : U ∈ obliqueTangentSubmodule X) : obliqueTangentProj X U = U := by
  ext j
  simp [mem_obliqueTangentSubmodule_iff.1 hU j]

section FintypeTangent

variable [Fintype J]

theorem inner_obliqueTangentProj_of_mem {X : obliqueManifold E J} (Z : WithLp 2 (J → E))
    {U : WithLp 2 (J → E)} (hU : U ∈ obliqueTangentSubmodule X) :
    ⟪obliqueTangentProj X Z, U⟫_ℝ = ⟪Z, U⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofLp_obliqueTangentProj, inner_sub_left, real_inner_smul_left,
    mem_obliqueTangentSubmodule_iff.1 hU j, mul_zero, sub_zero]

end FintypeTangent

end TangentProj

section ExtrinsicCalculus

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : Type v} [Fintype J]

local notation "ιOB" => ((↑) : obliqueManifold E J → WithLp 2 (J → E))

/-- The Riemannian inner product of tangent vectors on `Optimization.obliqueManifold E J` equals
the ambient `WithLp 2 (J → E)` inner product of their images. -/
@[simp]
theorem inner_tangentSpace_obliqueManifold (X : obliqueManifold E J)
    (v w : TangentSpace (obliqueModel E J) X) :
    inner ℝ v w =
      inner ℝ (mvfderiv (obliqueModel E J) ιOB X v) (mvfderiv (obliqueModel E J) ιOB X w) :=
  TauCeti.inducedRiemannianMetric_inner _ _ _ X v w

/-- The Riemannian norm of a tangent vector on `Optimization.obliqueManifold E J` equals the
ambient `WithLp 2 (J → E)` norm of its image. -/
@[simp]
theorem norm_tangentSpace_obliqueManifold (X : obliqueManifold E J)
    (v : TangentSpace (obliqueModel E J) X) :
    ‖v‖ = ‖mvfderiv (obliqueModel E J) ιOB X v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_obliqueManifold]

private theorem range_mvfderiv_coe_obliqueManifold (X : obliqueManifold E J) :
    LinearMap.range (mvfderiv (obliqueModel E J) ιOB X).toLinearMap =
      obliqueTangentSubmodule X := by
  ext U
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, obliqueTangentSubmodule,
    ← range_mfderiv_coe_obliqueManifold X]
  refine exists_congr fun v ↦ ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  rfl

/-- Every tangent vector to `obliqueManifold E J` is columnwise orthogonal to `X`. -/
theorem inner_ofLp_mvfderiv_coe_obliqueManifold (X : obliqueManifold E J)
    (v : TangentSpace (obliqueModel E J) X) (j : J) :
    ⟪X.val.ofLp j, (mvfderiv (obliqueModel E J) ιOB X v).ofLp j⟫_ℝ = 0 := by
  have hmem : mvfderiv (obliqueModel E J) ιOB X v ∈ obliqueTangentSubmodule X := by
    rw [← range_mvfderiv_coe_obliqueManifold X]
    exact LinearMap.mem_range_self _ v
  exact mem_obliqueTangentSubmodule_iff.1 hmem j

/-- Linear isometric equivalence between `TangentSpace (obliqueModel E J) X` and the columnwise
orthogonal subspace `Optimization.obliqueTangentSubmodule X`. -/
def obliqueTangentEquiv (X : obliqueManifold E J) :
    TangentSpace (obliqueModel E J) X ≃ₗᵢ[ℝ] ↥(obliqueTangentSubmodule X) :=
  let L : TangentSpace (obliqueModel E J) X →ₗᵢ[ℝ] WithLp 2 (J → E) :=
    { toLinearMap := (mvfderiv (obliqueModel E J) ιOB X).toLinearMap
      norm_map' := fun v ↦ (norm_tangentSpace_obliqueManifold X v).symm }
  L.equivRange.trans (LinearIsometryEquiv.ofEq _ _ (range_mvfderiv_coe_obliqueManifold X))

@[simp]
theorem coe_obliqueTangentEquiv_apply (X : obliqueManifold E J)
    (v : TangentSpace (obliqueModel E J) X) :
    ((obliqueTangentEquiv X v : ↥(obliqueTangentSubmodule X)) : WithLp 2 (J → E)) =
      mvfderiv (obliqueModel E J) ιOB X v := by
  simp only [obliqueTangentEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_ofEq_apply]
  exact LinearIsometry.equivRange_apply_coe _ v

theorem mvfderiv_coe_obliqueTangentEquiv_symm (X : obliqueManifold E J)
    (U : ↥(obliqueTangentSubmodule X)) :
    mvfderiv (obliqueModel E J) ιOB X ((obliqueTangentEquiv X).symm U) = U.val := by
  rw [← coe_obliqueTangentEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Differential of the ambient linear functional `Y ↦ ⟪A, Y.1⟫_ℝ` on `obliqueManifold E J`. -/
theorem mvfderiv_inner_coe_obliqueManifold (A : WithLp 2 (J → E)) (X : obliqueManifold E J)
    (v : TangentSpace (obliqueModel E J) X) :
    mvfderiv (obliqueModel E J) (fun Y : obliqueManifold E J ↦ ⟪A, Y.val⟫_ℝ) X v =
      ⟪A, mvfderiv (obliqueModel E J) ιOB X v⟫_ℝ := by
  have h : (fun Y : obliqueManifold E J ↦ ⟪A, Y.val⟫_ℝ) = innerSL ℝ A ∘ ιOB :=
    funext fun Y ↦ (innerSL_apply_apply ℝ A Y.val).symm
  rw [h, (innerSL ℝ A).mvfderiv_comp_apply
    ((contMDiff_coe_obliqueManifold E J (r := 1) X).mdifferentiableAt one_ne_zero),
    innerSL_apply_apply]

/-- Riemannian gradient of a linear height function `Y ↦ ⟪A, Y.1⟫_ℝ` on `obliqueManifold E J`. -/
theorem mvfderiv_coe_mgradient_inner_coe_obliqueManifold (A : WithLp 2 (J → E))
    (X : obliqueManifold E J) :
    mvfderiv (obliqueModel E J) ιOB X
      (TauCeti.Manifold.mgradient (obliqueModel E J)
        (fun Y : obliqueManifold E J ↦ ⟪A, Y.val⟫_ℝ) X) =
      obliqueTangentProj X A := by
  let u : TangentSpace (obliqueModel E J) X :=
    (obliqueTangentEquiv X).symm ⟨obliqueTangentProj X A, obliqueTangentProj_mem X A⟩
  have hu : mvfderiv (obliqueModel E J) ιOB X u = obliqueTangentProj X A :=
    mvfderiv_coe_obliqueTangentEquiv_symm X _
  have hgrad : TauCeti.Manifold.mgradient (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ ⟪A, Y.val⟫_ℝ) X = u := by
    refine (TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    have hv : mvfderiv (obliqueModel E J) ιOB X v ∈ obliqueTangentSubmodule X :=
      mem_obliqueTangentSubmodule_iff.2 (inner_ofLp_mvfderiv_coe_obliqueManifold X v)
    rw [inner_tangentSpace_obliqueManifold, hu, inner_obliqueTangentProj_of_mem A hv,
      mvfderiv_inner_coe_obliqueManifold]
  rw [hgrad, hu]

/-- **Extrinsic Riemannian gradient formula on the oblique manifold.** For any ambient function
`F : WithLp 2 (J → E) → ℝ` differentiable at `X.1`, the Riemannian gradient of `F ∘ (↑)` at `X`,
read in `WithLp 2 (J → E)`, is `obliqueTangentProj X (gradient F X.1)`. -/
theorem mvfderiv_coe_mgradient_comp_coe_obliqueManifold
    {F : WithLp 2 (J → E) → ℝ} {X : obliqueManifold E J} (hF : DifferentiableAt ℝ F X.val) :
    mvfderiv (obliqueModel E J) ιOB X
      (TauCeti.Manifold.mgradient (obliqueModel E J) (F ∘ ιOB) X) =
      obliqueTangentProj X (gradient F X.val) := by
  let u : TangentSpace (obliqueModel E J) X :=
    (obliqueTangentEquiv X).symm
      ⟨obliqueTangentProj X (gradient F X.val), obliqueTangentProj_mem X (gradient F X.val)⟩
  have hu : mvfderiv (obliqueModel E J) ιOB X u = obliqueTangentProj X (gradient F X.val) :=
    mvfderiv_coe_obliqueTangentEquiv_symm X _
  have hι : MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E)) ιOB X :=
    (contMDiff_coe_obliqueManifold E J (r := 1) X).mdifferentiableAt one_ne_zero
  have hgrad : TauCeti.Manifold.mgradient (obliqueModel E J) (F ∘ ιOB) X = u := by
    refine (TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    have hv : mvfderiv (obliqueModel E J) ιOB X v ∈ obliqueTangentSubmodule X :=
      mem_obliqueTangentSubmodule_iff.2 (inner_ofLp_mvfderiv_coe_obliqueManifold X v)
    have hdual : ⟪gradient F X.val, mvfderiv (obliqueModel E J) ιOB X v⟫_ℝ =
        fderiv ℝ F X.val (mvfderiv (obliqueModel E J) ιOB X v) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [inner_tangentSpace_obliqueManifold, hu, inner_obliqueTangentProj_of_mem _ hv,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hF hι v, ← hdual]
  rw [hgrad, hu]

/-- First-order Riemannian criticality on `Optimization.obliqueManifold E J` is equivalent to
vanishing of `obliqueTangentProj X (gradient F X.1)`. -/
theorem mgradient_comp_coe_obliqueManifold_eq_zero_iff
    {F : WithLp 2 (J → E) → ℝ} {X : obliqueManifold E J} (hF : DifferentiableAt ℝ F X.val) :
    TauCeti.Manifold.mgradient (obliqueModel E J) (F ∘ ιOB) X = 0 ↔
      obliqueTangentProj X (gradient F X.val) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mvfderiv_coe_mgradient_comp_coe_obliqueManifold hF, h, map_zero]
  · apply injective_mvfderiv_coe_obliqueManifold X
    rw [mvfderiv_coe_mgradient_comp_coe_obliqueManifold hF, h, map_zero]

private def heightObliqueField (A : WithLp 2 (J → E)) (X : obliqueManifold E J) :
    TangentSpace (obliqueModel E J) X :=
  TauCeti.Manifold.mgradient (obliqueModel E J)
    (fun Y : obliqueManifold E J ↦ ⟪A, Y.val⟫_ℝ) X

private theorem contMDiff_heightOblique (A : WithLp 2 (J → E)) :
    ContMDiff (obliqueModel E J) 𝓘(ℝ) ω (fun Y : obliqueManifold E J ↦ ⟪A, Y.val⟫_ℝ) :=
  (innerSL ℝ A).contDiff.contMDiff.comp (contMDiff_coe_obliqueManifold E J)

private theorem contMDiff_heightObliqueField (A : WithLp 2 (J → E)) :
    ContMDiff (obliqueModel E J) (obliqueModel E J).tangent ∞
      (fun Y ↦ (⟨Y, heightObliqueField A Y⟩ : TangentBundle (obliqueModel E J)
        (obliqueManifold E J))) :=
  TauCeti.Manifold.contMDiff_mgradient ((contMDiff_heightOblique A).of_le le_top)

private theorem mdifferentiableAt_heightObliqueField (A : WithLp 2 (J → E))
    (X : obliqueManifold E J) :
    MDifferentiableAt (obliqueModel E J) (obliqueModel E J).tangent
      (fun Y ↦ (⟨Y, heightObliqueField A Y⟩ : TangentBundle (obliqueModel E J)
        (obliqueManifold E J))) X :=
  (contMDiff_heightObliqueField A X).mdifferentiableAt (by simp)

private theorem heightObliqueField_mvfderiv_coe (X : obliqueManifold E J)
    (w : TangentSpace (obliqueModel E J) X) :
    heightObliqueField (mvfderiv (obliqueModel E J) ιOB X w) X = w := by
  apply injective_mvfderiv_coe_obliqueManifold X
  have hw : mvfderiv (obliqueModel E J) ιOB X w ∈ obliqueTangentSubmodule X :=
    mem_obliqueTangentSubmodule_iff.2 (inner_ofLp_mvfderiv_coe_obliqueManifold X w)
  rw [heightObliqueField, mvfderiv_coe_mgradient_inner_coe_obliqueManifold,
    obliqueTangentProj_eq_self_of_mem hw]

variable (E J) in
omit [FiniteDimensional ℝ E] [Fintype J] in
private def embedColCLM [DecidableEq J] (j : J) : E →L[ℝ] WithLp 2 (J → E) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : J ↦ E) j)

omit [FiniteDimensional ℝ E] [Fintype J] in
private theorem ofLp_embedColCLM [DecidableEq J] (j j' : J) (e : E) :
    (embedColCLM E J j e).ofLp j' = Pi.single (M := fun _ : J ↦ E) j e j' := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J] in
private theorem ofLp_sum_withLp {ι : Type*} (s : Finset ι) (f : ι → WithLp 2 (J → E)) (j : J) :
    (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private theorem mvfderiv_mvfderiv_coe_heightObliqueField (B : WithLp 2 (J → E))
    (X : obliqueManifold E J) (v : TangentSpace (obliqueModel E J) X) :
    mvfderiv (obliqueModel E J)
      (fun Y ↦ mvfderiv (obliqueModel E J) ιOB Y (heightObliqueField B Y)) X v =
      WithLp.toLp 2 fun j ↦
        -(⟪(mvfderiv (obliqueModel E J) ιOB X v).ofLp j, B.ofLp j⟫_ℝ • X.val.ofLp j +
          ⟪X.val.ofLp j, B.ofLp j⟫_ℝ • (mvfderiv (obliqueModel E J) ιOB X v).ofLp j) := by
  classical
  have heq : (fun Y ↦ mvfderiv (obliqueModel E J) ιOB Y (heightObliqueField B Y)) =
      fun Y : obliqueManifold E J ↦
        B - ∑ j : J, ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j) := by
    funext Y
    rw [heightObliqueField, mvfderiv_coe_mgradient_inner_coe_obliqueManifold]
    ext j'
    simp [ofLp_obliqueTangentProj, ofLp_sum_withLp, ofLp_embedColCLM, Pi.single_apply,
      real_inner_comm]
  have hι : MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E)) ιOB X :=
    (contMDiff_coe_obliqueManifold E J (r := 1) X).mdifferentiableAt one_ne_zero
  have hcol : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, E)
      (fun Y : obliqueManifold E J ↦ Y.val.ofLp j) X := fun j ↦
    (evalColCLM E J j).mdifferentiableAt.comp X hι
  have hsc : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ)
      (fun Y : obliqueManifold E J ↦ ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ) X := fun j ↦
    (innerSL ℝ (B.ofLp j)).mdifferentiableAt.comp X (hcol j)
  have hvec : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E))
      (fun Y : obliqueManifold E J ↦ embedColCLM E J j (Y.val.ofLp j)) X := fun j ↦
    (embedColCLM E J j).mdifferentiableAt.comp X (hcol j)
  have hterm : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E))
      (fun Y : obliqueManifold E J ↦
        ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j)) X :=
    fun j ↦ (hsc j).smul (hvec j)
  have hsum : MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E))
      (fun Y : obliqueManifold E J ↦
        ∑ j : J, ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j)) X := by
    have hfun : (fun Y : obliqueManifold E J ↦
        ∑ j : J, ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j)) =
        ∑ j : J, fun Y : obliqueManifold E J ↦
          ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j) := by
      ext Y j'
      simp [ofLp_sum_withLp]
    rw [hfun]
    exact (HasMFDerivAt.sum fun j _ ↦ (hterm j).hasMFDerivAt).mdifferentiableAt
  rw [heq, mvfderiv_fun_sub mdifferentiableAt_const hsum, mvfderiv_const,
    TauCeti.mvfderiv_fun_sum (fun j _ ↦ hterm j)]
  simp only [zero_sub, neg_apply, FunLike.coe_sum, Finset.sum_apply]
  ext j'
  rw [WithLp.ofLp_neg, Pi.neg_apply, ofLp_sum_withLp, WithLp.ofLp_toLp]
  change -∑ j : J, (mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦
        ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j)) X v).ofLp j' =
    -(⟪(mvfderiv (obliqueModel E J) ιOB X v).ofLp j', B.ofLp j'⟫_ℝ • X.val.ofLp j' +
      ⟪X.val.ofLp j', B.ofLp j'⟫_ℝ • (mvfderiv (obliqueModel E J) ιOB X v).ofLp j')
  congr 1
  have hmv_col : ∀ j : J, mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ Y.val.ofLp j) X v =
        (mvfderiv (obliqueModel E J) ιOB X v).ofLp j := fun j ↦
    (evalColCLM E J j).mvfderiv_comp_apply hι v
  have hmv_sc : ∀ j : J, mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ) X v =
        ⟪B.ofLp j, (mvfderiv (obliqueModel E J) ιOB X v).ofLp j⟫_ℝ := fun j ↦ by
    have h1 := (innerSL ℝ (B.ofLp j)).mvfderiv_comp_apply (hcol j) v
    rw [hmv_col j, innerSL_apply_apply] at h1
    exact h1
  have hmv_vec : ∀ j : J, mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ embedColCLM E J j (Y.val.ofLp j)) X v =
        embedColCLM E J j ((mvfderiv (obliqueModel E J) ιOB X v).ofLp j) := fun j ↦ by
    have h1 := (embedColCLM E J j).mvfderiv_comp_apply (hcol j) v
    rw [hmv_col j] at h1
    exact h1
  have hstep : ∀ j : J, (mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j))
      X v).ofLp j' =
      (⟪(mvfderiv (obliqueModel E J) ιOB X v).ofLp j, B.ofLp j⟫_ℝ •
          (embedColCLM E J j (X.val.ofLp j)).ofLp j' +
        ⟪X.val.ofLp j, B.ofLp j⟫_ℝ •
          (embedColCLM E J j ((mvfderiv (obliqueModel E J) ιOB X v).ofLp j)).ofLp j') := by
    intro j
    rw [mvfderiv_fun_smul (hsc j) (hvec j)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hmv_sc j, hmv_vec j,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, real_inner_comm (B.ofLp j)]
    rw [add_comm]
  simp_rw [hstep, ofLp_embedColCLM]
  simp [Finset.sum_add_distrib, Pi.single_apply]

private theorem leviCivitaConnection_heightObliqueField_of_mem
    {B : WithLp 2 (J → E)} {X : obliqueManifold E J} (hB : B ∈ obliqueTangentSubmodule X)
    (A : WithLp 2 (J → E)) :
    CovariantDerivative.leviCivitaConnection (obliqueModel E J) (obliqueManifold E J)
      (heightObliqueField B) X (heightObliqueField A X) = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [(CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
        (I := obliqueModel E J)).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_obliqueManifold E J (r := 2) X)
      (Filter.Eventually.of_forall inner_tangentSpace_obliqueManifold)
      (mdifferentiableAt_heightObliqueField A X) (mdifferentiableAt_heightObliqueField B X),
    mvfderiv_mvfderiv_coe_heightObliqueField, PiLp.inner_apply, inner_zero_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, mem_obliqueTangentSubmodule_iff.1 hB j, zero_smul, add_zero,
    inner_neg_left, real_inner_smul_left,
    inner_ofLp_mvfderiv_coe_obliqueManifold X w j, mul_zero, neg_zero]

/-- **Extrinsic-to-intrinsic Riemannian Hessian formula on the oblique manifold.** For any ambient
function `F : WithLp 2 (J → E) → ℝ` that is `C²` at `X.1` and any tangent vectors `v₁, v₂` at `X`
with ambient images `U₁ = mvfderiv _ (↑) X v₁` and `U₂ = mvfderiv _ (↑) X v₂`,
`hessian _ (F ∘ (↑)) X v₁ v₂` equals the ambient second derivative `D²F(X.1)(U₁, U₂)` minus the
columnwise radial curvature term
`∑ j, ⟪(U₁).ofLp j, (U₂).ofLp j⟫_ℝ * ⟪(∇F X.1).ofLp j, X.1.ofLp j⟫_ℝ`. -/
theorem hessian_comp_coe_obliqueManifold
    {F : WithLp 2 (J → E) → ℝ} {X : obliqueManifold E J} (hF : ContDiffAt ℝ 2 F X.val)
    (v₁ v₂ : TangentSpace (obliqueModel E J) X) :
    TauCeti.Manifold.hessian (obliqueModel E J) (F ∘ ιOB) X v₁ v₂ =
      fderiv ℝ (fderiv ℝ F) X.val
        (mvfderiv (obliqueModel E J) ιOB X v₁) (mvfderiv (obliqueModel E J) ιOB X v₂) -
      ∑ j : J,
        ⟪(mvfderiv (obliqueModel E J) ιOB X v₁).ofLp j,
          (mvfderiv (obliqueModel E J) ιOB X v₂).ofLp j⟫_ℝ *
        ⟪(gradient F X.val).ofLp j, X.val.ofLp j⟫_ℝ := by
  classical
  set A : WithLp 2 (J → E) := mvfderiv (obliqueModel E J) ιOB X v₁
  set B : WithLp 2 (J → E) := mvfderiv (obliqueModel E J) ιOB X v₂
  have hA : heightObliqueField A X = v₁ := heightObliqueField_mvfderiv_coe X v₁
  have hB : heightObliqueField B X = v₂ := heightObliqueField_mvfderiv_coe X v₂
  have hBmem : B ∈ obliqueTangentSubmodule X :=
    mem_obliqueTangentSubmodule_iff.2 (inner_ofLp_mvfderiv_coe_obliqueManifold X v₂)
  have hι : ContMDiff (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E)) 2 ιOB :=
    contMDiff_coe_obliqueManifold E J
  have hι_md : ∀ Y, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E)) ιOB Y := fun Y ↦
    (contMDiff_coe_obliqueManifold E J (r := 1) Y).mdifferentiableAt one_ne_zero
  have hf : ContMDiffAt (obliqueModel E J) 𝓘(ℝ) 2 (F ∘ ιOB) X := hF.contMDiffAt.comp X (hι X)
  have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub X hf
    (heightObliqueField A) (heightObliqueField B) (mdifferentiableAt_heightObliqueField B X)
  rw [leviCivitaConnection_heightObliqueField_of_mem hBmem A, map_zero, sub_zero, hA, hB] at hhess
  have hF_ev : ∀ᶠ y in 𝓝 X.val, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hev : (fun Y ↦ mvfderiv (obliqueModel E J) (F ∘ ιOB) Y (heightObliqueField B Y)) =ᶠ[𝓝 X]
      fun Y : obliqueManifold E J ↦
        fderiv ℝ F Y.val B -
          ∑ j : J, ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ * fderiv ℝ F Y.val (embedColCLM E J j
              (Y.val.ofLp j)) := by
    filter_upwards [(hι_md X).continuousAt.tendsto.eventually hF_ev] with Y hY
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hY (hι_md Y) (heightObliqueField B Y),
      heightObliqueField, mvfderiv_coe_mgradient_inner_coe_obliqueManifold]
    have hlin : obliqueTangentProj Y B =
        B - ∑ j : J, ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ • embedColCLM E J j (Y.val.ofLp j) := by
      ext j'
      simp [ofLp_obliqueTangentProj, ofLp_sum_withLp, ofLp_embedColCLM, Pi.single_apply]
    rw [hlin, map_sub, map_sum]
    simp [map_smul, smul_eq_mul]
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) X.val :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDF_md : MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E) →L[ℝ] ℝ)
      (fun Y : obliqueManifold E J ↦ fderiv ℝ F Y.val) X :=
    hDF_diff.mdifferentiableAt.comp X (hι_md X)
  have hcol_md : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, E)
      (fun Y : obliqueManifold E J ↦ Y.val.ofLp j) X := fun j ↦
    (evalColCLM E J j).mdifferentiableAt.comp X (hι_md X)
  have hsc_md : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ)
      (fun Y : obliqueManifold E J ↦ ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ) X := fun j ↦ by
    have hfn : (fun Y : obliqueManifold E J ↦ ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ) =
        fun Y : obliqueManifold E J ↦ ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ :=
      funext fun Y ↦ real_inner_comm _ _
    rw [hfn]
    exact (innerSL ℝ (B.ofLp j)).mdifferentiableAt.comp X (hcol_md j)
  have hemb_md : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ, WithLp 2 (J → E))
      (fun Y : obliqueManifold E J ↦ embedColCLM E J j (Y.val.ofLp j)) X := fun j ↦
    (embedColCLM E J j).mdifferentiableAt.comp X (hcol_md j)
  have hDFj_md : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ)
      (fun Y : obliqueManifold E J ↦ fderiv ℝ F Y.val (embedColCLM E J j (Y.val.ofLp j))) X :=
    fun j ↦ hDF_md.clm_apply (hemb_md j)
  have hmul_md : ∀ j : J, MDifferentiableAt (obliqueModel E J) 𝓘(ℝ)
      (fun Y : obliqueManifold E J ↦
        ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ * fderiv ℝ F Y.val (embedColCLM E J j (Y.val.ofLp j))) X :=
    fun j ↦ (hsc_md j).mul (hDFj_md j)
  have hsum_md : MDifferentiableAt (obliqueModel E J) 𝓘(ℝ)
      (fun Y : obliqueManifold E J ↦
        ∑ j : J, ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ * fderiv ℝ F Y.val (embedColCLM E J j
            (Y.val.ofLp j))) X := by
    have hfun : (fun Y : obliqueManifold E J ↦
        ∑ j : J, ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ * fderiv ℝ F Y.val (embedColCLM E J j (Y.val.ofLp j))) =
        ∑ j : J, fun Y : obliqueManifold E J ↦
          ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ * fderiv ℝ F Y.val (embedColCLM E J j (Y.val.ofLp j)) := by
      ext Y
      simp
    rw [hfun]
    exact (HasMFDerivAt.sum fun j _ ↦ (hmul_md j).hasMFDerivAt).mdifferentiableAt
  have hDFB_md : MDifferentiableAt (obliqueModel E J) 𝓘(ℝ)
      (fun Y : obliqueManifold E J ↦ fderiv ℝ F Y.val B) X :=
    hDF_md.clm_apply mdifferentiableAt_const
  have hDF_comp : mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ fderiv ℝ F Y.val) X v₁ =
      fderiv ℝ (fderiv ℝ F) X.val A :=
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hDF_diff (hι_md X) v₁
  rw [hhess, hev.mvfderiv_eq, mvfderiv_fun_sub hDFB_md hsum_md,
    sub_apply, TauCeti.mvfderiv_clm_apply_const hDF_md B v₁, hDF_comp,
    TauCeti.mvfderiv_fun_sum (fun j _ ↦ hmul_md j)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mvfderiv_fun_mul (hsc_md j) (hDFj_md j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mem_obliqueTangentSubmodule_iff.1 hBmem j, zero_mul, zero_add]
  have hsc_val : mvfderiv (obliqueModel E J)
      (fun Y : obliqueManifold E J ↦ ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ) X v₁ =
        ⟪A.ofLp j, B.ofLp j⟫_ℝ := by
    have hfn : (fun Y : obliqueManifold E J ↦ ⟪Y.val.ofLp j, B.ofLp j⟫_ℝ) =
        fun Y : obliqueManifold E J ↦ ⟪B.ofLp j, Y.val.ofLp j⟫_ℝ :=
      funext fun Y ↦ real_inner_comm _ _
    rw [hfn]
    have h1 := (innerSL ℝ (B.ofLp j)).mvfderiv_comp_apply (hcol_md j) v₁
    have h2 : mvfderiv (obliqueModel E J)
        (fun Y : obliqueManifold E J ↦ Y.val.ofLp j) X v₁ = A.ofLp j :=
      (evalColCLM E J j).mvfderiv_comp_apply (hι_md X) v₁
    rw [h2, innerSL_apply_apply, real_inner_comm] at h1
    exact h1
  have hgrad_val : fderiv ℝ F X.val (embedColCLM E J j (X.val.ofLp j)) =
      ⟪(gradient F X.val).ofLp j, X.val.ofLp j⟫_ℝ := by
    have hdual : ⟪gradient F X.val, embedColCLM E J j (X.val.ofLp j)⟫_ℝ =
        fderiv ℝ F X.val (embedColCLM E J j (X.val.ofLp j)) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [← hdual, PiLp.inner_apply, Fintype.sum_eq_single j fun x hxj ↦ ?_]
    · simp [ofLp_embedColCLM]
    · simp [ofLp_embedColCLM, hxj]
  rw [hsc_val, hgrad_val, mul_comm]

/-- Quadratic-form specialization of `Optimization.hessian_comp_coe_obliqueManifold`. -/
theorem hessian_comp_coe_obliqueManifold_self
    {F : WithLp 2 (J → E) → ℝ} {X : obliqueManifold E J} (hF : ContDiffAt ℝ 2 F X.val)
    (v : TangentSpace (obliqueModel E J) X) :
    TauCeti.Manifold.hessian (obliqueModel E J) (F ∘ ιOB) X v v =
      fderiv ℝ (fderiv ℝ F) X.val
        (mvfderiv (obliqueModel E J) ιOB X v) (mvfderiv (obliqueModel E J) ιOB X v) -
      ∑ j : J, ‖(mvfderiv (obliqueModel E J) ιOB X v).ofLp j‖ ^ 2 *
        ⟪(gradient F X.val).ofLp j, X.val.ofLp j⟫_ℝ := by
  rw [hessian_comp_coe_obliqueManifold hF v v]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

end ExtrinsicCalculus

end Optimization

namespace Matrix

section ObliqueMatrixBridge

variable {I : Type u} {J : Type v}

/-- Diagonal-part operator `Matrix.ddiag A` setting all off-diagonal entries of `A` to `0`. -/
def ddiag {R : Type w} [Zero R] [DecidableEq I] (A : Matrix I I R) : Matrix I I R :=
  Matrix.diagonal A.diag

theorem ddiag_def {R : Type w} [Zero R] [DecidableEq I] (A : Matrix I I R) :
    ddiag A = Matrix.diagonal A.diag := by
  rw [ddiag]

@[simp]
theorem ddiag_apply_self {R : Type w} [Zero R] [DecidableEq I] (A : Matrix I I R) (i : I) :
    ddiag A i i = A i i := by
  simp [ddiag]

@[simp]
theorem ddiag_apply_of_ne {R : Type w} [Zero R] [DecidableEq I] (A : Matrix I I R) {i j : I}
    (hij : i ≠ j) : ddiag A i j = 0 := by
  simp [ddiag, hij]

/-- Predicate that a real matrix `Z : Matrix I J ℝ` lies on the oblique manifold, i.e., every
column `Matrix.frameCol Z j` has unit Euclidean norm. -/
def IsOblique [Fintype I] (Z : Matrix I J ℝ) : Prop :=
  ∀ j : J, ‖Matrix.frameCol Z j‖ = 1

theorem isOblique_def [Fintype I] (Z : Matrix I J ℝ) :
    IsOblique Z = ∀ j : J, ‖Matrix.frameCol Z j‖ = 1 := by
  rw [IsOblique]

@[simp]
theorem isOblique_iff [Fintype I] {Z : Matrix I J ℝ} :
    IsOblique Z ↔ ∀ j : J, ‖Matrix.frameCol Z j‖ = 1 := by
  rw [IsOblique]

theorem isOblique_iff_diag_transpose_mul_self [Fintype I] {Z : Matrix I J ℝ} :
    IsOblique Z ↔ (Zᵀ * Z).diag = fun _ ↦ 1 := by
  rw [isOblique_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hsq : ‖Matrix.frameCol Z j‖ ^ 2 = (Zᵀ * Z).diag j := by
    rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [← hsq, sq_eq_one_iff, or_iff_left (by linarith [norm_nonneg (Matrix.frameCol Z j)])]

/-- Embeds `Z : Matrix I J ℝ` columnwise into the Frobenius Hilbert space
`WithLp 2 (J → EuclideanSpace ℝ I)`. -/
def toObliqueAmbient (Z : Matrix I J ℝ) : WithLp 2 (J → EuclideanSpace ℝ I) :=
  WithLp.toLp 2 (Matrix.frameCol Z)

theorem toObliqueAmbient_def (Z : Matrix I J ℝ) :
    toObliqueAmbient Z = WithLp.toLp 2 (Matrix.frameCol Z) := by
  rw [toObliqueAmbient]

@[simp]
theorem ofLp_toObliqueAmbient (Z : Matrix I J ℝ) (j : J) :
    (toObliqueAmbient Z).ofLp j = Matrix.frameCol Z j := by
  rw [toObliqueAmbient, WithLp.ofLp_toLp]

/-- Extracts the underlying `Matrix I J ℝ` from `X : WithLp 2 (J → EuclideanSpace ℝ I)`. -/
def ofObliqueAmbient (X : WithLp 2 (J → EuclideanSpace ℝ I)) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ X.ofLp j i

theorem ofObliqueAmbient_def (X : WithLp 2 (J → EuclideanSpace ℝ I)) :
    ofObliqueAmbient X = Matrix.of fun i j ↦ X.ofLp j i := by
  rw [ofObliqueAmbient]

@[simp]
theorem ofObliqueAmbient_apply (X : WithLp 2 (J → EuclideanSpace ℝ I)) (i : I) (j : J) :
    ofObliqueAmbient X i j = X.ofLp j i := by
  simp [ofObliqueAmbient]

@[simp]
theorem frameCol_ofObliqueAmbient (X : WithLp 2 (J → EuclideanSpace ℝ I)) (j : J) :
    Matrix.frameCol (ofObliqueAmbient X) j = X.ofLp j := by
  ext i
  simp [Matrix.frameCol_apply]

@[simp]
theorem ofObliqueAmbient_toObliqueAmbient (Z : Matrix I J ℝ) :
    ofObliqueAmbient (toObliqueAmbient Z) = Z := by
  ext i j
  simp [Matrix.frameCol_apply]

@[simp]
theorem toObliqueAmbient_ofObliqueAmbient (X : WithLp 2 (J → EuclideanSpace ℝ I)) :
    toObliqueAmbient (ofObliqueAmbient X) = X := by
  ext j i
  simp

/-- Linear equivalence between `Matrix I J ℝ` and `WithLp 2 (J → EuclideanSpace ℝ I)`. -/
def obliqueAmbientEquiv (I : Type u) (J : Type v) :
    Matrix I J ℝ ≃ₗ[ℝ] WithLp 2 (J → EuclideanSpace ℝ I) where
  toFun := toObliqueAmbient
  invFun := ofObliqueAmbient
  left_inv := ofObliqueAmbient_toObliqueAmbient
  right_inv := toObliqueAmbient_ofObliqueAmbient
  map_add' _ _ := by ext j i; rfl
  map_smul' _ _ := by ext j i; rfl

@[simp]
theorem obliqueAmbientEquiv_apply (Z : Matrix I J ℝ) :
    obliqueAmbientEquiv I J Z = toObliqueAmbient Z := by
  rw [obliqueAmbientEquiv]; rfl

@[simp]
theorem obliqueAmbientEquiv_symm_apply (X : WithLp 2 (J → EuclideanSpace ℝ I)) :
    (obliqueAmbientEquiv I J).symm X = ofObliqueAmbient X := by
  rw [obliqueAmbientEquiv]; rfl

/-- The inner product on `WithLp 2 (J → EuclideanSpace ℝ I)` equals the Frobenius trace inner
product `(Aᵀ * B).trace` on `Matrix I J ℝ`. -/
theorem inner_toObliqueAmbient [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    ⟪toObliqueAmbient A, toObliqueAmbient B⟫_ℝ = (Aᵀ * B).trace := by
  rw [PiLp.inner_apply, Matrix.trace]
  simp only [ofLp_toObliqueAmbient, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Matrix.frameCol_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm (B i j) (A i j)

/-- Squared norm on `WithLp 2 (J → EuclideanSpace ℝ I)` equals `∑ i, ∑ j, Z i j ^ 2`. -/
theorem norm_sq_toObliqueAmbient [Fintype I] [Fintype J] (Z : Matrix I J ℝ) :
    ‖toObliqueAmbient Z‖ ^ 2 = ∑ i : I, ∑ j : J, Z i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toObliqueAmbient, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp [sq]

theorem toObliqueAmbient_mem_obliqueManifold_iff [Fintype I] {Z : Matrix I J ℝ} :
    toObliqueAmbient Z ∈ Optimization.obliqueManifold (EuclideanSpace ℝ I) J ↔ IsOblique Z := by
  simp [Optimization.mem_obliqueManifold_iff, IsOblique]

/-- Matrix representation of the orthogonal tangent projection on the oblique manifold:
`ofObliqueAmbient (obliqueTangentProj X (toObliqueAmbient G)) = G - X_mat * ddiag (X_matᵀ * G)`. -/
theorem ofObliqueAmbient_obliqueTangentProj [Fintype I] [Fintype J] [DecidableEq J]
    (X : Optimization.obliqueManifold (EuclideanSpace ℝ I) J) (G : Matrix I J ℝ) :
    ofObliqueAmbient (Optimization.obliqueTangentProj X (toObliqueAmbient G)) =
      G - ofObliqueAmbient X.val * ddiag ((ofObliqueAmbient X.val)ᵀ * G) := by
  ext i j
  rw [ofObliqueAmbient_apply, Optimization.ofLp_obliqueTangentProj]
  change (toObliqueAmbient G).ofLp j i -
      ⟪X.val.ofLp j, (toObliqueAmbient G).ofLp j⟫_ℝ * X.val.ofLp j i =
    (G - ofObliqueAmbient X.val * ddiag ((ofObliqueAmbient X.val)ᵀ * G)) i j
  rw [ofLp_toObliqueAmbient, Matrix.frameCol_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fintype.sum_eq_single j (fun k hkj ↦ by simp [ddiag, hkj])]
  simp only [ddiag_apply_self, ofObliqueAmbient_apply, Matrix.mul_apply,
    Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.frameCol_apply]
  congr 1
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun i' _ ↦ mul_comm (G i' j) (X.val.ofLp j i')

end ObliqueMatrixBridge

end Matrix

namespace Optimization

/-- Concrete non-vacuity and sharpness witness on `OB(ℝ², 2)`: the `2 × 2` identity matrix lies in
the oblique manifold while the `2 × 2` all-ones matrix does not. -/
theorem exists_obliqueManifold_fin_two_witness :
    Matrix.toObliqueAmbient (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      obliqueManifold (EuclideanSpace ℝ (Fin 2)) (Fin 2) ∧
    Matrix.toObliqueAmbient (Matrix.allOnesMatrix (Fin 2) (Fin 2) : Matrix (Fin 2) (Fin 2) ℝ) ∉
      obliqueManifold (EuclideanSpace ℝ (Fin 2)) (Fin 2) := by
  rw [Matrix.toObliqueAmbient_mem_obliqueManifold_iff,
    Matrix.toObliqueAmbient_mem_obliqueManifold_iff,
    Matrix.isOblique_iff_diag_transpose_mul_self,
    Matrix.isOblique_iff_diag_transpose_mul_self]
  refine ⟨?_, ?_⟩
  · ext j
    fin_cases j <;> simp
  · intro h
    have h0 := congrFun h 0
    simp [Matrix.allOnesMatrix_apply, Matrix.mul_apply] at h0

end Optimization
