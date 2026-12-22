/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeSmooth

import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Finite Holomorphic Atlases and Simultaneous Overlap Transformation

This module packages a fixed finite holomorphic atlas (`AyHolAtlas`) on a compact complex
manifold `M`, defines its nested coordinate balls (`chartBall`, `chartOpenBall`, `chartBigBall`)
and chart maps/inverses/transitions (`chartMap`, `chartInv`, `chartTransComplex`, `chartTrans`),
and establishes simultaneous conjugation of both `chartHermitian` and `realifyLeviMatrix` by a
single invertible complex Jacobian matrix on every chart overlap:
* `chartHermitian_and_manifoldLevi_eq_conjTranspose_mul`
* `chartHermitian_and_levi_overlap`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti TauCeti.PDE
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

section HolomorphicAtlasSection

/-- A fixed finite holomorphic atlas on `M` with nested Euclidean coordinate balls of radii
`r a < (9 / 8) * r a < 4 * r a`. -/
structure AyHolAtlas (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) where
  /-- Number of coordinate charts. -/
  N : ℕ
  /-- Complex basis of the model space `E`. -/
  b : Module.Basis (Fin n) ℂ E
  /-- Chart basepoints on `M`. -/
  p : Fin N → M
  /-- Chart inner covering radii. -/
  r : Fin N → ℝ
  /-- Positivity of every chart radius. -/
  hr : ∀ a, 0 < r a
  /-- Every closed ball of radius `4 * r a` maps into the chart target. -/
  hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
    chartCenter b (p a) ((realifyComplex n).symm x) ∈ (chartAt E (p a)).target
  /-- The inner open balls of radius `r a` cover `M`. -/
  hcov : ∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
    chartPoint b (p a) ((realifyComplex n).symm y) = x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Existence of a finite holomorphic atlas on any compact complex manifold. -/
theorem ay_exists_holAtlas [CompactSpace M] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) : Nonempty (AyHolAtlas E M n) := by
  obtain ⟨N, p, r, hr, hmem, hcov⟩ := exists_finite_holomorphic_atlas (M := M) b
  exact ⟨⟨N, b, p, r, hr, hmem, hcov⟩⟩

/-- The closed ball of radius `(9 / 8) * r a`, used as the domain of chart Hölder spaces. -/
abbrev chartBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    Set (EuclideanSpace ℝ (Fin (2 * n))) :=
  closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * A.r a)

/-- The open ball of radius `(9 / 8) * r a` inside `chartBall A a`. -/
abbrev chartOpenBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    Set (EuclideanSpace ℝ (Fin (2 * n))) :=
  ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * A.r a)

/-- The large open coordinate ball of radius `4 * r a`. -/
abbrev chartBigBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    Set (EuclideanSpace ℝ (Fin (2 * n))) :=
  ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a)

/-- Real coordinate parameterization `EuclideanSpace ℝ (Fin (2 * n)) → M` of chart `a`. -/
abbrev chartMap {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : M :=
  chartPoint A.b (A.p a) ((realifyComplex n).symm x)

/-- Real coordinate inverse map `M → EuclideanSpace ℝ (Fin (2 * n))` of chart `a`. -/
abbrev chartInv {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) (q : M) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  realifyComplex n (A.b.equivFun ((chartAt E (A.p a)) q - chartAt E (A.p a) (A.p a)))

/-- Holomorphic coordinate transition map in `Fin n → ℂ` from chart `a₁` to chart `a₂`. -/
def chartTransComplex {n : ℕ} (A : AyHolAtlas E M n) (a₁ a₂ : Fin A.N)
    (w : Fin n → ℂ) : Fin n → ℂ :=
  A.b.equivFun
    ((chartAt E (A.p a₂)) (chartPoint A.b (A.p a₁) w) - chartAt E (A.p a₂) (A.p a₂))

/-- Real coordinate transition map from chart `a₁` to chart `a₂`. -/
abbrev chartTrans {n : ℕ} (A : AyHolAtlas E M n) (a₁ a₂ : Fin A.N)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  chartInv A a₂ (chartMap A a₁ x)

@[simp]
theorem chartTrans_def {n : ℕ} (A : AyHolAtlas E M n) (a₁ a₂ : Fin A.N)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    chartTrans A a₁ a₂ x = chartInv A a₂ (chartMap A a₁ x) := rfl

theorem chartOpenBall_subset_chartBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    chartOpenBall A a ⊆ chartBall A a :=
  ball_subset_closedBall

theorem chartBall_subset_bigBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    chartBall A a ⊆ chartBigBall A a :=
  closedBall_subset_ball (by linarith [A.hr a])

theorem chartBigBall_subset_closed {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    chartBigBall A a ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a) :=
  ball_subset_closedBall

theorem mem_target_of_mem_bigBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ∈ chartBigBall A a) :
    chartCenter A.b (A.p a) ((realifyComplex n).symm x) ∈ (chartAt E (A.p a)).target :=
  A.hmem a x (ball_subset_closedBall hx)

theorem mem_target_of_mem_chartBall {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ∈ chartBall A a) :
    chartCenter A.b (A.p a) ((realifyComplex n).symm x) ∈ (chartAt E (A.p a)).target :=
  A.hmem a x (ball_subset_closedBall (chartBall_subset_bigBall A a hx))

theorem chartInv_chartMap {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {x : EuclideanSpace ℝ (Fin (2 * n))}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a)) :
    chartInv A a (chartMap A a x) = x := by
  dsimp only [chartInv, chartMap]
  rw [chartPoint_def, (chartAt E (A.p a)).right_inv (A.hmem a x hx), chartCenter_def,
    add_sub_cancel_left, LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem chartMap_chartInv {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) {q : M}
    (hq : q ∈ (chartAt E (A.p a)).source) :
    chartMap A a (chartInv A a q) = q := by
  dsimp only [chartMap, chartInv]
  rw [chartPoint_def, chartCenter_def, ContinuousLinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, add_sub_cancel]
  exact (chartAt E (A.p a)).left_inv hq

theorem continuousOn_chartMap {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N) :
    ContinuousOn (chartMap A a)
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a)) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      chartCenter A.b (A.p a) ((realifyComplex n).symm x)) :=
    (contDiff_chartCenter_real A.b (A.p a)).continuous.comp (realifyComplex n).symm.continuous
  have hcomp := (chartAt E (A.p a)).continuousOn_symm.comp h1.continuousOn
    fun x hx ↦ A.hmem a x hx
  refine hcomp.congr fun x _ ↦ ?_
  simp only [Function.comp_apply, chartMap, chartPoint_def]

theorem continuousOn_chartInv [FiniteDimensional ℂ E] {n : ℕ}
    (A : AyHolAtlas E M n) (a : Fin A.N) :
    ContinuousOn (chartInv A a) (chartAt E (A.p a)).source := by
  have hlin : Continuous (fun z : E ↦
      realifyComplex n (A.b.equivFun (z - chartAt E (A.p a) (A.p a)))) :=
    (realifyComplex n).continuous.comp
      (A.b.equivFun.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const))
  exact hlin.continuousOn.comp (chartAt E (A.p a)).continuousOn (mapsTo_univ _ _)

theorem image_chartMap_eq {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {W : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hW : W ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a)) :
    chartMap A a '' W = (chartAt E (A.p a)).source ∩ chartInv A a ⁻¹' W := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [chartMap, chartPoint_def]
      exact (chartAt E (A.p a)).map_target (A.hmem a x (hW hx))
    · simpa [chartInv_chartMap A a (hW hx)] using hx
  · rintro ⟨hq, hx⟩
    exact ⟨chartInv A a q, hx, chartMap_chartInv A a hq⟩

theorem isOpen_image_chartMap [FiniteDimensional ℂ E] {n : ℕ}
    (A : AyHolAtlas E M n) (a : Fin A.N)
    {W : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hWo : IsOpen W)
    (hW : W ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r a)) :
    IsOpen (chartMap A a '' W) := by
  rw [image_chartMap_eq A a hW]
  exact (continuousOn_chartInv A a).isOpen_inter_preimage (chartAt E (A.p a)).open_source hWo

private theorem mdifferentiableAt_chartAt_symm' [IsManifold 𝓘(ℂ, E) ∞ M] (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z := by
  have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p).target := contMDiffOn_extChartAt_symm p
  have hz' : z ∈ (extChartAt 𝓘(ℂ, E) p).target := by simpa [extChartAt] using hz
  exact (h1.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hz')).mdifferentiableAt (by simp)

private theorem mdifferentiableAt_chartAt' [IsManifold 𝓘(ℂ, E) ∞ M] (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) x := by
  have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) p)
      (chartAt E p).source := contMDiffOn_extChartAt (x := p)
  exact (h1.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)).mdifferentiableAt (by simp)

private theorem mfderiv_chartAt_comp_symm' [IsManifold 𝓘(ℂ, E) ∞ M] (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) (v : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) ((chartAt E p).symm z)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v) = v := by
  have hdiff_symm := mdifferentiableAt_chartAt_symm' p hz
  have hdiff_fwd := mdifferentiableAt_chartAt' p ((chartAt E p).map_target hz)
  have hcomp := mfderiv_comp z hdiff_fwd hdiff_symm
  have hev : (fun y ↦ (chartAt E p) ((chartAt E p).symm y)) =ᶠ[𝓝 z] id := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hz] with y hy
    exact (chartAt E p).right_inv hy
  have hcomp' : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y ↦ (chartAt E p) ((chartAt E p).symm y)) z =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) ((chartAt E p).symm z)).comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z) := hcomp
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp'
  exact congrArg (fun L : TangentSpace 𝓘(ℂ, E) z →L[ℂ] TangentSpace 𝓘(ℂ, E) z ↦ L v) hcomp'.symm

private theorem mfderivWithin_extChartAt_symm_eq_complex' [IsManifold 𝓘(ℂ, E) ∞ M]
    (p : M) {z : E} (hz : z ∈ (chartAt E p).target) (v : E) :
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z v =
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z v := by
  have hsymm_eq : ((extChartAt 𝓘(ℝ, E) p).symm : E → M) = (chartAt E p).symm := by
    funext y; simp [extChartAt]
  rw [hsymm_eq, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  exact (mdifferentiableAt_chartAt_symm' p hz).mfderiv_modelWithCornersSelf_restrictScalars_apply
    ℝ v

theorem contDiffAt_chartTransComplex [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) (a₁ a₂ : Fin A.N)
    {x₁ : EuclideanSpace ℝ (Fin (2 * n))} (hx₁ : x₁ ∈ chartBigBall A a₁)
    (hq : chartMap A a₁ x₁ ∈ (chartAt E (A.p a₂)).source) :
    ContDiffAt ℂ ∞ (chartTransComplex A a₁ a₂) ((realifyComplex n).symm x₁) := by
  let w₁ : Fin n → ℂ := (realifyComplex n).symm x₁
  let z₁ : E := chartCenter A.b (A.p a₁) w₁
  have hz₁ : z₁ ∈ (chartAt E (A.p a₁)).target := mem_target_of_mem_bigBall A a₁ hx₁
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E (A.p a₁)).symm z₁ := by
    have hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) (A.p a₁)).symm
        (extChartAt 𝓘(ℂ, E) (A.p a₁)).target := contMDiffOn_extChartAt_symm (A.p a₁)
    have hz₁' : z₁ ∈ (extChartAt 𝓘(ℂ, E) (A.p a₁)).target := by simpa [extChartAt] using hz₁
    exact hs.contMDiffAt ((isOpen_extChartAt_target (A.p a₁)).mem_nhds hz₁')
  have hq' : (chartAt E (A.p a₁)).symm z₁ ∈ (chartAt E (A.p a₂)).source := by
    simpa [z₁, w₁, chartMap, chartPoint_def] using hq
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E (A.p a₂)) ((chartAt E (A.p a₁)).symm z₁) := by
    have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) (A.p a₂))
        (chartAt E (A.p a₂)).source := contMDiffOn_extChartAt (x := A.p a₂)
    exact hf.contMDiffAt ((chartAt E (A.p a₂)).open_source.mem_nhds hq')
  have htrans : ContDiffAt ℂ ∞ (fun z : E ↦ (chartAt E (A.p a₂)) ((chartAt E (A.p a₁)).symm z))
      z₁ :=
    contMDiffAt_iff_contDiffAt.mp (h2.comp z₁ h1)
  have haff2 : ContDiffAt ℂ ∞ (fun z : E ↦ A.b.equivFun (z - chartAt E (A.p a₂) (A.p a₂)))
      ((chartAt E (A.p a₂)) ((chartAt E (A.p a₁)).symm z₁)) :=
    A.b.equivFun.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      (contDiffAt_id.sub contDiffAt_const)
  have haff1 : ContDiffAt ℂ ∞ (chartCenter A.b (A.p a₁)) w₁ :=
    (contDiff_chartCenter A.b (A.p a₁)).contDiffAt
  have hcomp := (haff2.comp z₁ htrans).comp w₁ haff1
  have heq : ((fun z : E ↦ A.b.equivFun (z - chartAt E (A.p a₂) (A.p a₂))) ∘
      (fun z : E ↦ (chartAt E (A.p a₂)) ((chartAt E (A.p a₁)).symm z))) ∘
      chartCenter A.b (A.p a₁) = chartTransComplex A a₁ a₂ := by
    funext w; simp [Function.comp_def, chartTransComplex, chartPoint_def]
  rwa [heq] at hcomp

theorem contDiffAt_chartTrans [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) (a₁ a₂ : Fin A.N)
    {x₁ : EuclideanSpace ℝ (Fin (2 * n))} (hx₁ : x₁ ∈ chartBigBall A a₁)
    (hq : chartMap A a₁ x₁ ∈ (chartAt E (A.p a₂)).source) :
    ContDiffAt ℝ ∞ (chartTrans A a₁ a₂) x₁ := by
  have hc : ContDiffAt ℝ ∞ (chartTransComplex A a₁ a₂) ((realifyComplex n).symm x₁) :=
    (contDiffAt_chartTransComplex A a₁ a₂ hx₁ hq).restrict_scalars ℝ
  have h1 : ContDiffAt ℝ ∞ (realifyComplex n)
      (chartTransComplex A a₁ a₂ ((realifyComplex n).symm x₁)) :=
    (realifyComplex n).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (realifyComplex n).symm x₁ :=
    (realifyComplex n).symm.contDiff.contDiffAt
  exact (h1.comp _ hc).comp x₁ h2

theorem chartMap_comp_chartTrans_eventuallyEq {n : ℕ} (A : AyHolAtlas E M n)
    (a₁ a₂ : Fin A.N) {x₁ : EuclideanSpace ℝ (Fin (2 * n))}
    (hx₁ : x₁ ∈ chartBigBall A a₁)
    (hq : chartMap A a₁ x₁ ∈ (chartAt E (A.p a₂)).source) :
    (fun y ↦ chartMap A a₂ (chartTrans A a₁ a₂ y)) =ᶠ[𝓝 x₁] chartMap A a₁ := by
  have h1 : chartBigBall A a₁ ∈ 𝓝 x₁ := isOpen_ball.mem_nhds hx₁
  have hcont : ContinuousAt (chartMap A a₁) x₁ :=
    (continuousOn_chartMap A a₁).continuousAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx₁) ball_subset_closedBall)
  have h2 : chartMap A a₁ ⁻¹' (chartAt E (A.p a₂)).source ∈ 𝓝 x₁ :=
    hcont.preimage_mem_nhds ((chartAt E (A.p a₂)).open_source.mem_nhds hq)
  filter_upwards [h1, h2] with y _ hy2
  exact chartMap_chartInv A a₂ hy2

/-- Helper giving the explicit conjugation of `chartHermitian` by `LinearMap.toMatrix b b Jc`. -/
private theorem chartHermitian_eq_toMatrix_conj [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (p : M) {w : Fin n → ℂ}
    (hw : chartCenter b p w ∈ (chartAt E p).target)
    (τ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hτ : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    let z : E := chartCenter b p w
    let Jc : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z).toLinearMap
    let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b Jc
    chartHermitian b τ p w =
      Pᴴ * twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w)) * P := by
  intro z Jc P
  let q : M := chartPoint b p w
  let Kc : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) q).toLinearMap
  let Q : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b Kc
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := b)]
    congr 1; ext v
    change Kc (Jc v) = v
    dsimp only [Kc, Jc]
    rw [show q = (chartAt E p).symm z from chartPoint_def b p w]
    exact mfderiv_chartAt_comp_symm' p hw v
  have hPunit : IsUnit P := isUnit_iff_exists_inv'.mpr ⟨Q, hQP⟩
  have hJ_col (j : Fin n) : Jc (b j) = ∑ k, P k j • b k := by
    rw [← b.sum_repr (Jc (b j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; exact (LinearMap.toMatrix_apply b b Jc k j).symm
  ext i j
  rw [chartHermitian_apply]
  have heval (u v : E) :
      RoughForm.inChartAt τ.val p z ![u, v] = smoothTwoFormAt τ q ![Jc u, Jc v] := by
    rw [RoughForm.inChartAt_apply]
    have hfun : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z (![u, v] k)) = ![Jc u, Jc v] := by
      ext k; fin_cases k
      · exact mfderivWithin_extChartAt_symm_eq_complex' p hw u
      · exact mfderivWithin_extChartAt_symm_eq_complex' p hw v
    have hq_eq : (extChartAt 𝓘(ℝ, E) p).symm z = q := by
      simp [extChartAt, q, z, chartPoint_def]
    rw [hfun, hq_eq, smoothTwoFormAt_apply]
  have hH : hermitianFormOfTwoForm (RoughForm.inChartAt τ.val p z) (b i) (b j) =
      hermitianFormOfTwoForm (smoothTwoFormAt τ q) (Jc (b i)) (Jc (b j)) := by
    apply Complex.ext
    · rw [hermitianFormOfTwoForm_re, hermitianFormOfTwoForm_re, heval, Jc.map_smul]
    · rw [hermitianFormOfTwoForm_im, hermitianFormOfTwoForm_im, heval]
  rw [hH]
  have hbasis : basisOfUnitMatrix b hPunit = fun k ↦ Jc (b k) := by
    funext k; rw [basisOfUnitMatrix_apply, hJ_col]
  simpa [hbasis] using
    hermitianFormOfTwoForm_basisOfUnitMatrix b (invariant_coe_apply hτ q) hPunit i j

/-- Simultaneous conjugation of `chartHermitian` and `manifoldLeviMatrix` at a chart point by the
same invertible complex Jacobian matrix `P`. -/
theorem chartHermitian_and_manifoldLevi_eq_conjTranspose_mul
    [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) {w : Fin n → ℂ}
    (hw : chartCenter b p w ∈ (chartAt E p).target) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧
      (∀ τ : SmoothTwoForm 𝓘(ℝ, E) M,
        τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) →
        chartHermitian b τ p w =
          Pᴴ * twoFormMatrix b (smoothTwoFormAt τ (chartPoint b p w)) * P) ∧
      (∀ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        realifyLeviMatrix (fun x ↦ ψ (chartPoint b p ((realifyComplex n).symm x)))
            (realifyComplex n w) =
          Pᴴ * manifoldLeviMatrix b ψ (chartPoint b p w) * P) := by
  let z : E := chartCenter b p w
  let q : M := chartPoint b p w
  let Jc : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z).toLinearMap
  let Kc : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) q).toLinearMap
  let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b Jc
  let Q : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b Kc
  have hq_eq : q = (chartAt E p).symm z := chartPoint_def b p w
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := b)]
    congr 1; ext v
    change Kc (Jc v) = v
    dsimp only [Kc, Jc]
    rw [hq_eq]
    exact mfderiv_chartAt_comp_symm' p hw v
  have hPunit : IsUnit P := isUnit_iff_exists_inv'.mpr ⟨Q, hQP⟩
  have hJ_col (j : Fin n) : Jc (b j) = ∑ k, P k j • b k := by
    rw [← b.sum_repr (Jc (b j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; exact (LinearMap.toMatrix_apply b b Jc k j).symm
  refine ⟨P, hPunit, fun τ hτ ↦ chartHermitian_eq_toMatrix_conj b p hw τ hτ, fun ψ ↦ ?_⟩
  have hq_src : q ∈ (chartAt E p).source := by
    rw [hq_eq]
    exact (chartAt E p).map_target hw
  have hmem : chartAt E p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 2 M :=
    IsManifold.chart_mem_maximalAtlas p
  have hqz : (chartAt E p) q = z := by
    rw [hq_eq]
    exact (chartAt E p).right_inv hw
  have hLevi_chart (u v : E) :
      manifoldLeviForm E ψ q (Jc u) (Jc v) = leviForm (ψ ∘ (chartAt E p).symm) z u v := by
    have h1 := leviForm_comp_symm_apply_of_mem_maximalAtlas hmem hq_src
      (ψ.contMDiff.of_le (by simp) q) (Jc u) (Jc v)
    have hKJu : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) q (Jc u) = u := by
      dsimp only [Jc]; rw [hq_eq]; exact mfderiv_chartAt_comp_symm' p hw u
    have hKJv : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) q (Jc v) = v := by
      dsimp only [Jc]; rw [hq_eq]; exact mfderiv_chartAt_comp_symm' p hw v
    rw [hKJu, hKJv, hqz] at h1
    exact h1.symm
  have hLevi_lin (i j : Fin n) :
      leviForm (ψ ∘ (chartAt E p).symm) z (b i) (b j) =
        leviForm (ψ ∘ chartPoint b p) w (Pi.single i 1) (Pi.single j 1) := by
    have hψu : ContDiffAt ℝ 2 (ψ ∘ (chartAt E p).symm) z := by
      have h1 := (contMDiffAt_iff_contDiffAt_comp_extend_symm
        (IsManifold.maximalAtlas_subset_restrictScalars ℝ hmem) hq_src).mp
        (ψ.contMDiff.of_le (by simp) q)
      change ContDiffAt ℝ 2 (ψ ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p q) at h1
      have hxt : (extChartAt 𝓘(ℝ, E) p) q = z := by simpa [extChartAt] using hqz
      have hxs : ((extChartAt 𝓘(ℝ, E) p).symm : E → M) = (chartAt E p).symm := by
        funext y; simp [extChartAt]
      rw [hxt, hxs] at h1
      exact h1
    have haff : ContDiffAt ℂ 2 (chartCenter b p) w :=
      ((contDiff_chartCenter b p).of_le (by simp)).contDiffAt
    have hDf : fderiv ℂ (chartCenter b p) w =
        b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      have hhas := (b.equivFun.symm.toContinuousLinearEquiv.hasFDerivAt (x := w)).const_add
        (chartAt E p p)
      have heq : (fun u : Fin n → ℂ ↦
          chartAt E p p + b.equivFun.symm.toContinuousLinearEquiv u) = chartCenter b p := by
        funext u; exact (chartCenter_def b p u).symm
      rw [heq] at hhas
      exact hhas.fderiv
    have hcomp := TauCeti.leviForm_comp_apply (f := ψ ∘ (chartAt E p).symm)
      (g := chartCenter b p) hψu haff (Pi.single i 1) (Pi.single j 1)
    rw [hDf] at hcomp
    have hbk (k : Fin n) :
        (b.equivFun.symm.toContinuousLinearEquiv : (Fin n → ℂ) →L[ℂ] E) (Pi.single k 1) =
          b k := by
      change b.equivFun.symm (Pi.single k 1) = b k
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hcomp_f : (ψ ∘ (chartAt E p).symm) ∘ chartCenter b p = ψ ∘ chartPoint b p := by
      funext u; simp [Function.comp_def, chartPoint_def]
    rw [hcomp_f, hbk i, hbk j] at hcomp
    exact hcomp.symm
  ext i j
  have hcomp_eq : (fun x ↦ ψ (chartPoint b p ((realifyComplex n).symm x))) ∘
      realifyComplex n = ψ ∘ chartPoint b p := by
    funext u; simp
  rw [realifyLeviMatrix_def, hcomp_eq, ContinuousLinearEquiv.symm_apply_apply,
    leviMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply, ← hLevi_lin i j,
    ← hLevi_chart (b i) (b j), hJ_col i, hJ_col j]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, RingHom.id_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    manifoldLeviMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [q]
  simp only [starRingEnd_apply]
  ring

/-- Simultaneous holomorphic overlap transformation: at any overlap `chartMap A a₁ x₁ =
chartMap A a₂ x₂` in the big balls, a single invertible matrix `T` conjugates both
`chartHermitian` (for all `J_M`-invariant 2-forms) and `realifyLeviMatrix` (for all locally `C²`
functions `u : M → ℝ`). -/
theorem chartHermitian_and_levi_overlap [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
    (A : AyHolAtlas E M n) (a₁ a₂ : Fin A.N)
    {x₁ x₂ : EuclideanSpace ℝ (Fin (2 * n))}
    (hx₁ : x₁ ∈ chartBigBall A a₁) (hx₂ : x₂ ∈ chartBigBall A a₂)
    (hov : chartMap A a₁ x₁ = chartMap A a₂ x₂) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, IsUnit T ∧
      (∀ τ : SmoothTwoForm 𝓘(ℝ, E) M,
        τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) →
        chartHermitian A.b τ (A.p a₁) ((realifyComplex n).symm x₁) =
          Tᴴ * chartHermitian A.b τ (A.p a₂) ((realifyComplex n).symm x₂) * T) ∧
      (∀ u : M → ℝ, ContDiffAt ℝ 2 (u ∘ chartMap A a₂) x₂ →
        realifyLeviMatrix (u ∘ chartMap A a₁) x₁ =
          Tᴴ * realifyLeviMatrix (u ∘ chartMap A a₂) x₂ * T) := by
  let w₁ : Fin n → ℂ := (realifyComplex n).symm x₁
  let w₂ : Fin n → ℂ := (realifyComplex n).symm x₂
  let z₁ : E := chartCenter A.b (A.p a₁) w₁
  let z₂ : E := chartCenter A.b (A.p a₂) w₂
  let q : M := chartMap A a₁ x₁
  have hw₁ : z₁ ∈ (chartAt E (A.p a₁)).target := mem_target_of_mem_bigBall A a₁ hx₁
  have hw₂ : z₂ ∈ (chartAt E (A.p a₂)).target := mem_target_of_mem_bigBall A a₂ hx₂
  have hq_eq₁ : q = (chartAt E (A.p a₁)).symm z₁ := chartPoint_def A.b (A.p a₁) w₁
  have hq_eq₂ : q = (chartAt E (A.p a₂)).symm z₂ := by
    rw [show q = chartMap A a₂ x₂ from hov, chartMap, chartPoint_def]
  have hq₂ : q ∈ (chartAt E (A.p a₂)).source := by
    rw [hq_eq₂]; exact (chartAt E (A.p a₂)).map_target hw₂
  let Jc₁ : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₁)).symm z₁
  let Kc₁ : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₁)) q
  let Jc₂ : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₂)).symm z₂
  let Kc₂ : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₂)) q
  let P₁ : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix A.b A.b Jc₁.toLinearMap
  let Q₁ : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix A.b A.b Kc₁.toLinearMap
  let P₂ : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix A.b A.b Jc₂.toLinearMap
  let Q₂ : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix A.b A.b Kc₂.toLinearMap
  have hQP₁ : Q₁ * P₁ = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := A.b)]
    congr 1; ext v
    change Kc₁ (Jc₁ v) = v
    dsimp only [Kc₁, Jc₁]
    rw [hq_eq₁]
    exact mfderiv_chartAt_comp_symm' (A.p a₁) hw₁ v
  have hQP₂ : Q₂ * P₂ = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := A.b)]
    congr 1; ext v
    change Kc₂ (Jc₂ v) = v
    dsimp only [Kc₂, Jc₂]
    rw [hq_eq₂]
    exact mfderiv_chartAt_comp_symm' (A.p a₂) hw₂ v
  have hPQ₂ : P₂ * Q₂ = 1 := mul_eq_one_comm.mp hQP₂
  let T : Matrix (Fin n) (Fin n) ℂ := Q₂ * P₁
  have hTunit : IsUnit T := isUnit_iff_exists_inv'.mpr ⟨Q₁ * P₂, by
    calc (Q₁ * P₂) * (Q₂ * P₁)
        = Q₁ * (P₂ * Q₂) * P₁ := by simp only [Matrix.mul_assoc]
      _ = Q₁ * P₁ := by rw [hPQ₂, Matrix.mul_one]
      _ = 1 := hQP₁⟩
  -- Compute `fderiv ℂ (chartTransComplex A a₁ a₂) w₁` explicitly in terms of `T`.
  have hDg : fderiv ℂ (chartTransComplex A a₁ a₂) w₁ =
      (A.b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap.comp (Kc₂.comp Jc₁)).comp
        A.b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    let φ₁ := chartCenter A.b (A.p a₁)
    let φ₂ : E → E := fun z ↦ (chartAt E (A.p a₂)) ((chartAt E (A.p a₁)).symm z)
    let φ₃ : E → (Fin n → ℂ) :=
      fun z ↦ A.b.equivFun (z - chartAt E (A.p a₂) (A.p a₂))
    have hφ₁ : HasFDerivAt φ₁
        A.b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap w₁ := by
      have hhas := (A.b.equivFun.symm.toContinuousLinearEquiv.hasFDerivAt (x := w₁)).const_add
        (chartAt E (A.p a₁) (A.p a₁))
      have heq : (fun u : Fin n → ℂ ↦ chartAt E (A.p a₁) (A.p a₁) +
          A.b.equivFun.symm.toContinuousLinearEquiv u) = φ₁ := by
        funext u; exact (chartCenter_def A.b (A.p a₁) u).symm
      rwa [heq] at hhas
    have hφ₃ : HasFDerivAt φ₃
        A.b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap (φ₂ z₁) :=
      (A.b.equivFun.toContinuousLinearEquiv.hasFDerivAt (x := _)).comp _
        ((hasFDerivAt_id _).sub_const _)
    have hmd₁ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₁)).symm z₁ :=
      mdifferentiableAt_chartAt_symm' (A.p a₁) hw₁
    have hmd₂ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₂)) q :=
      mdifferentiableAt_chartAt' (A.p a₂) hq₂
    have hφ₂_md : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ₂ z₁ (Kc₂.comp Jc₁) := by
      have hq_z : (chartAt E (A.p a₁)).symm z₁ = q := hq_eq₁.symm
      have hmd₂' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₂))
          ((chartAt E (A.p a₁)).symm z₁) := hq_z.symm ▸ hmd₂
      have hcomp := hmd₂'.hasMFDerivAt.comp z₁ hmd₁.hasMFDerivAt
      have hderiv : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (A.p a₂))
          ((chartAt E (A.p a₁)).symm z₁) = Kc₂ := by rw [hq_z]
      rw [hderiv] at hcomp
      exact hcomp
    have hφ₂ : HasFDerivAt φ₂ (Kc₂.comp Jc₁) z₁ :=
      hasMFDerivAt_iff_hasFDerivAt.mp hφ₂_md
    have hfull := (hφ₃.comp z₁ hφ₂).comp w₁ hφ₁
    have heq : (φ₃ ∘ φ₂) ∘ φ₁ = chartTransComplex A a₁ a₂ := by
      funext w; simp [φ₁, φ₂, φ₃, Function.comp_def, chartTransComplex, chartPoint_def]
    rw [heq] at hfull
    exact hfull.fderiv
  have hDg_single (j : Fin n) :
      fderiv ℂ (chartTransComplex A a₁ a₂) w₁ (Pi.single j 1) =
        ∑ k : Fin n, T k j • Pi.single k (1 : ℂ) := by
    rw [hDg]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change A.b.equivFun (Kc₂ (Jc₁ (A.b.equivFun.symm (Pi.single j (1 : ℂ))))) = _
    have hbj : A.b.equivFun.symm (Pi.single j (1 : ℂ)) = A.b j := by
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hbj]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    have hT : T k j = A.b.repr ((Kc₂.toLinearMap.comp Jc₁.toLinearMap) (A.b j)) k := by
      change (Q₂ * P₁) k j = _
      rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply]
    simpa [Module.Basis.equivFun_apply] using hT.symm
  refine ⟨T, hTunit, fun τ hτ ↦ ?_, fun u hu₂ ↦ ?_⟩
  · have h1 := chartHermitian_eq_toMatrix_conj A.b (A.p a₁) hw₁ τ hτ
    have h2 := chartHermitian_eq_toMatrix_conj A.b (A.p a₂) hw₂ τ hτ
    rw [h1, h2]
    have hpt : chartPoint A.b (A.p a₂) w₂ = q := hov.symm
    rw [hpt]
    change P₁ᴴ * twoFormMatrix A.b (smoothTwoFormAt τ q) * P₁ =
      (Q₂ * P₁)ᴴ * (P₂ᴴ * twoFormMatrix A.b (smoothTwoFormAt τ q) * P₂) * (Q₂ * P₁)
    rw [Matrix.conjTranspose_mul]
    calc P₁ᴴ * twoFormMatrix A.b (smoothTwoFormAt τ q) * P₁
        = P₁ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * twoFormMatrix A.b (smoothTwoFormAt τ q) *
            (1 : Matrix (Fin n) (Fin n) ℂ) * P₁ := by
              simp [Matrix.mul_assoc]
      _ = P₁ᴴ * (P₂ * Q₂)ᴴ * twoFormMatrix A.b (smoothTwoFormAt τ q) * (P₂ * Q₂) * P₁ := by
              rw [hPQ₂]
      _ = P₁ᴴ * Q₂ᴴ * (P₂ᴴ * twoFormMatrix A.b (smoothTwoFormAt τ q) * P₂) * (Q₂ * P₁) := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  · have hg_cd : ContDiffAt ℂ 2 (chartTransComplex A a₁ a₂) w₁ :=
      (contDiffAt_chartTransComplex A a₁ a₂ hx₁ hq₂).of_le (by simp)
    have hgw₁ : chartTransComplex A a₁ a₂ w₁ = w₂ := by
      dsimp only [chartTransComplex, w₁, w₂]
      have : chartPoint A.b (A.p a₁) ((realifyComplex n).symm x₁) =
          chartPoint A.b (A.p a₂) ((realifyComplex n).symm x₂) := hov
      rw [this]
      have hinv := congrArg (realifyComplex n).symm (chartInv_chartMap A a₂
        (ball_subset_closedBall hx₂))
      simpa [chartInv, chartMap] using hinv
    have hu₂_c : ContDiffAt ℝ 2 (u ∘ chartPoint A.b (A.p a₂)) w₂ := by
      have heq : u ∘ chartPoint A.b (A.p a₂) = (u ∘ chartMap A a₂) ∘ realifyComplex n := by
        funext w; simp [Function.comp_def, chartMap]
      rw [heq]
      have hx₂_eq : realifyComplex n w₂ = x₂ := (realifyComplex n).apply_symm_apply x₂
      have hu₂' : ContDiffAt ℝ 2 (u ∘ chartMap A a₂) (realifyComplex n w₂) := hx₂_eq.symm ▸ hu₂
      exact hu₂'.comp w₂ ((realifyComplex n).contDiff.contDiffAt (x := w₂))
    have hev_u : (u ∘ chartPoint A.b (A.p a₁)) =ᶠ[𝓝 w₁]
        (u ∘ chartPoint A.b (A.p a₂)) ∘ chartTransComplex A a₁ a₂ := by
      have hev_real := chartMap_comp_chartTrans_eventuallyEq A a₁ a₂ hx₁ hq₂
      have htend : Tendsto (realifyComplex n) (𝓝 w₁) (𝓝 x₁) := by
        simpa [w₁] using (realifyComplex n).continuous.continuousAt.tendsto (x := w₁)
      have hpre := htend.eventually hev_real
      filter_upwards [hpre] with w hw
      have hw' : chartMap A a₂ (chartTrans A a₁ a₂ (realifyComplex n w)) =
          chartMap A a₁ (realifyComplex n w) := hw
      have harg : chartTrans A a₁ a₂ (realifyComplex n w) =
          realifyComplex n (chartTransComplex A a₁ a₂ w) := by
        simp [chartTrans, chartInv, chartMap, chartTransComplex]
      rw [harg] at hw'
      have hmap1 : chartMap A a₁ (realifyComplex n w) = chartPoint A.b (A.p a₁) w := by
        simp [chartMap]
      have hmap2 : chartMap A a₂ (realifyComplex n (chartTransComplex A a₁ a₂ w)) =
          chartPoint A.b (A.p a₂) (chartTransComplex A a₁ a₂ w) := by
        simp [chartMap]
      rw [hmap1, hmap2] at hw'
      exact congrArg u hw'.symm
    ext i j
    have hcomp1 : (u ∘ chartMap A a₁) ∘ realifyComplex n = u ∘ chartPoint A.b (A.p a₁) := by
      funext w; simp [Function.comp_def, chartMap]
    have hcomp2 : (u ∘ chartMap A a₂) ∘ realifyComplex n = u ∘ chartPoint A.b (A.p a₂) := by
      funext w; simp [Function.comp_def, chartMap]
    rw [realifyLeviMatrix_def, hcomp1, leviMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      TauCeti.leviForm_congr_of_eventuallyEq hev_u,
      TauCeti.leviForm_comp_apply (by rwa [hgw₁]) hg_cd, hgw₁, hDg_single i, hDg_single j]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      realifyLeviMatrix_def, hcomp2, leviMatrix_apply, Pi.basisFun_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [w₂]
    simp only [starRingEnd_apply]
    ring

end HolomorphicAtlasSection

end TauCeti.MongeAmpere
