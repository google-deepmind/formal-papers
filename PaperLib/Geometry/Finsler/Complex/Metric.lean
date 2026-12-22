module

public import PaperLib.Geometry.Finsler.Complex.Wirtinger
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Analysis.Complex.Pseudoconvex
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Complex Minkowski Norms, Complex Finsler Metrics, and the Fundamental Metric Tensor

Foundational theory of complex Minkowski norms on complex normed spaces, smooth complex Finsler
metrics on the slit holomorphic tangent bundle of a complex manifold, induced holomorphic tangent
charts, and the positive-definite Hermitian fundamental metric tensor `G_{i\overline{j}}` and its
inverse `G^{\overline{i}j}`. All results are proved under standard Lean axioms.

## Main declarations

- **Complex Minkowski norms & Finsler metrics**: `ComplexFinsler.IsComplexMinkowskiNorm`,
  `ComplexFinsler.slitTangentOpens`, `ComplexFinsler.SlitTangentBundle`,
  `ComplexFinsler.IsComplexFinslerMetric`,
  `ComplexFinsler.IsComplexFinslerMetric.isComplexMinkowskiNorm_fiber`.
- **Holomorphic tangent charts**: `ComplexFinsler.tangentHolomorphicChart`,
  `ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas`.
- **Fundamental metric tensor**: `ComplexFinsler.coordSqNorm`, `ComplexFinsler.coordSqNorm_smul`,
  `ComplexFinsler.coordSqNorm_pos`, `ComplexFinsler.contDiffAt_coordSqNorm`,
  `ComplexFinsler.metricTensor`, `ComplexFinsler.invMetricTensor`,
  `ComplexFinsler.metricTensor_posDef`, `ComplexFinsler.metricTensor_isHermitian`,
  `ComplexFinsler.invMetricTensor_posDef`, `ComplexFinsler.contDiffAt_metricTensor_entry`,
  `ComplexFinsler.contDiffAt_invMetricTensor_entry`.

## Source correspondence

- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Sections 2.1–2.3).

## References

* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Module Set Topology
open scoped ComplexOrder ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexFinsler

/-! ### 1. Complex Minkowski Norms, Slit Tangent Bundle, and Complex Finsler Metrics -/

section MinkowskiAndFinsler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A real function `F₀ : E → ℝ` on a complex normed space is a **complex Minkowski norm** if it
is nonnegative, continuous, `C^∞` and strictly positive away from `0`, absolutely complex
`1`-homogeneous (`F₀ (c • w) = ‖c‖ * F₀ w`), and `F₀ ^ 2` is strictly plurisubharmonic at every
nonzero vector. -/
@[expose]
def IsComplexMinkowskiNorm (F₀ : E → ℝ) : Prop :=
  (∀ w, 0 ≤ F₀ w) ∧ Continuous F₀ ∧ ContDiffOn ℝ ∞ F₀ {w : E | w ≠ 0} ∧
  (∀ w ≠ 0, 0 < F₀ w) ∧ (∀ (c : ℂ) (w : E), F₀ (c • w) = ‖c‖ * F₀ w) ∧
  ∀ w ≠ 0, TauCeti.IsStrictlyPlurisubharmonicAt (fun u : E ↦ (F₀ u) ^ 2) w

theorem isComplexMinkowskiNorm_def (F₀ : E → ℝ) : IsComplexMinkowskiNorm F₀ =
    ((∀ w, 0 ≤ F₀ w) ∧ Continuous F₀ ∧ ContDiffOn ℝ ∞ F₀ {w : E | w ≠ 0} ∧
      (∀ w ≠ 0, 0 < F₀ w) ∧ (∀ (c : ℂ) (w : E), F₀ (c • w) = ‖c‖ * F₀ w) ∧
      ∀ w ≠ 0, TauCeti.IsStrictlyPlurisubharmonicAt (fun u : E ↦ (F₀ u) ^ 2) w) := rfl

@[grind =] theorem isComplexMinkowskiNorm_iff (F₀ : E → ℝ) : IsComplexMinkowskiNorm F₀ ↔
    (∀ w, 0 ≤ F₀ w) ∧ Continuous F₀ ∧ ContDiffOn ℝ ∞ F₀ {w : E | w ≠ 0} ∧
      (∀ w ≠ 0, 0 < F₀ w) ∧ (∀ (c : ℂ) (w : E), F₀ (c • w) = ‖c‖ * F₀ w) ∧
      ∀ w ≠ 0, TauCeti.IsStrictlyPlurisubharmonicAt (fun u : E ↦ (F₀ u) ^ 2) w := Iff.rfl

section MinkowskiNormAPI
variable {F₀ : E → ℝ} (hF : IsComplexMinkowskiNorm F₀)
include hF
theorem IsComplexMinkowskiNorm.nonneg (w : E) : 0 ≤ F₀ w := hF.1 w

theorem IsComplexMinkowskiNorm.continuous : Continuous F₀ := hF.2.1

theorem IsComplexMinkowskiNorm.contDiffOn : ContDiffOn ℝ ∞ F₀ {w : E | w ≠ 0} := hF.2.2.1

theorem IsComplexMinkowskiNorm.pos {w : E} (hw : w ≠ 0) : 0 < F₀ w := hF.2.2.2.1 w hw

theorem IsComplexMinkowskiNorm.homog (c : ℂ) (w : E) : F₀ (c • w) = ‖c‖ * F₀ w := hF.2.2.2.2.1 c w

theorem IsComplexMinkowskiNorm.strictlyPlurisubharmonicAt {w : E} (hw : w ≠ 0) :
    TauCeti.IsStrictlyPlurisubharmonicAt (fun u : E ↦ (F₀ u) ^ 2) w := hF.2.2.2.2.2 w hw

theorem IsComplexMinkowskiNorm.map_zero : F₀ 0 = 0 := by simpa using hF.homog 0 0

theorem IsComplexMinkowskiNorm.eq_zero_iff {w : E} : F₀ w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by_contra fun hw ↦ (hF.pos hw).ne' h, fun h ↦ h ▸ hF.map_zero⟩
end MinkowskiNormAPI

variable (E) in
/-- The slit holomorphic tangent bundle as an open subset of `TangentBundle 𝓘(ℂ, E) M`. -/
@[expose]
def slitTangentOpens (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] : TopologicalSpace.Opens (TangentBundle 𝓘(ℂ, E) M) where
  carrier := {p : TangentBundle 𝓘(ℂ, E) M | p.snd ≠ 0}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]; intro p₀ hp₀; let c := chartAt (ModelProd E E) p₀
    refine ⟨c.source ∩ c ⁻¹' {q : ModelProd E E | q.2 ≠ 0}, ?_, ?_, ?_⟩
    · rintro q ⟨_, hq2⟩ hq0
      have hcoord : (c q).2 =
        (tangentCoordChange 𝓘(ℂ, E) q.proj p₀.proj q.proj : E →L[ℂ] E) q.snd :=
        TangentBundle.coe_chartAt_snd
      have hq0' : q.snd = 0 := hq0
      have h0 : (tangentCoordChange 𝓘(ℂ, E) q.proj p₀.proj q.proj : E →L[ℂ] E)
          (0 : TangentSpace 𝓘(ℂ, E) q.proj) = 0 := map_zero _
      rw [hq0', h0] at hcoord; exact hq2 hcoord
    · exact c.continuousOn.isOpen_inter_preimage c.open_source
        (continuous_snd.isOpen_preimage _ isOpen_ne)
    · refine ⟨mem_chart_source (ModelProd E E) p₀, ?_⟩
      have hcoord : (c p₀).2 = tangentCoordChange 𝓘(ℂ, E) p₀.proj p₀.proj p₀.proj p₀.snd :=
        TangentBundle.coe_chartAt_snd
      have hself : tangentCoordChange 𝓘(ℂ, E) p₀.proj p₀.proj p₀.proj p₀.snd = p₀.snd :=
        (tangentBundleCore 𝓘(ℂ, E) M).coordChange_self (achart E p₀.proj) p₀.proj
          (mem_achart_source E p₀.proj) p₀.snd
      change (c p₀).2 ≠ 0; rw [hcoord, hself]; exact hp₀

variable (E) in
/-- The **slit holomorphic tangent bundle** `{p : TangentBundle 𝓘(ℂ, E) M // p.2 ≠ 0}`. -/
abbrev SlitTangentBundle (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] := ↥(slitTangentOpens E M)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[simp] theorem mem_slitTangentOpens_iff (p : TangentBundle 𝓘(ℂ, E) M) :
    p ∈ slitTangentOpens E M ↔ p.snd ≠ 0 := Iff.rfl

/-- A function `F : TangentBundle 𝓘(ℂ, E) M → ℝ` is a **complex Finsler metric** if it is
nonnegative, continuous on `TangentBundle 𝓘(ℂ, E) M`, `C^∞` and strictly positive on the slit
tangent bundle `{p | p.2 ≠ 0}`, absolutely complex `1`-homogeneous on each fiber, and restricts to
a complex Minkowski norm on each fiber. -/
@[expose]
def IsComplexFinslerMetric (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  (∀ p, 0 ≤ F p) ∧ Continuous F ∧
  ContMDiffOn (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ) ∞ F
    {p : TangentBundle 𝓘(ℂ, E) M | p.snd ≠ 0} ∧
  (∀ p : TangentBundle 𝓘(ℂ, E) M, p.snd ≠ 0 → 0 < F p) ∧
  (∀ (z : M) (w : TangentSpace 𝓘(ℂ, E) z) (c : ℂ), F ⟨z, c • w⟩ = ‖c‖ * F ⟨z, w⟩) ∧
  ∀ (z : M) (w : TangentSpace 𝓘(ℂ, E) z), w ≠ 0 →
    TauCeti.IsStrictlyPlurisubharmonicAt
      (fun u : E ↦ (F ⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩) ^ 2)
      (tangentSpaceCastModel 𝓘(ℂ, E) z w)

theorem isComplexFinslerMetric_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : IsComplexFinslerMetric F =
    ((∀ p, 0 ≤ F p) ∧ Continuous F ∧
      ContMDiffOn (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ) ∞ F
        {p : TangentBundle 𝓘(ℂ, E) M | p.snd ≠ 0} ∧
      (∀ p : TangentBundle 𝓘(ℂ, E) M, p.snd ≠ 0 → 0 < F p) ∧
      (∀ (z : M) (w : TangentSpace 𝓘(ℂ, E) z) (c : ℂ), F ⟨z, c • w⟩ = ‖c‖ * F ⟨z, w⟩) ∧
      ∀ (z : M) (w : TangentSpace 𝓘(ℂ, E) z), w ≠ 0 →
        TauCeti.IsStrictlyPlurisubharmonicAt
          (fun u : E ↦ (F ⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩) ^ 2)
          (tangentSpaceCastModel 𝓘(ℂ, E) z w)) := rfl

@[grind =] theorem isComplexFinslerMetric_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsComplexFinslerMetric F ↔ (∀ p, 0 ≤ F p) ∧ Continuous F ∧
      ContMDiffOn (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ) ∞ F
        {p : TangentBundle 𝓘(ℂ, E) M | p.snd ≠ 0} ∧
      (∀ p : TangentBundle 𝓘(ℂ, E) M, p.snd ≠ 0 → 0 < F p) ∧
      (∀ (z : M) (w : TangentSpace 𝓘(ℂ, E) z) (c : ℂ), F ⟨z, c • w⟩ = ‖c‖ * F ⟨z, w⟩) ∧
      ∀ (z : M) (w : TangentSpace 𝓘(ℂ, E) z), w ≠ 0 →
        TauCeti.IsStrictlyPlurisubharmonicAt
          (fun u : E ↦ (F ⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩) ^ 2)
          (tangentSpaceCastModel 𝓘(ℂ, E) z w) := Iff.rfl

private theorem contMDiff_fiberInclusion (z : M) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun u : E ↦ (⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩ :
        TangentBundle 𝓘(ℂ, E) M)) := by
  intro u; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_const, ?_⟩
  have hid : (fun u' : E ↦ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) z
      (⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u'⟩ : TangentBundle 𝓘(ℂ, E) M)).2) = id := by
    ext u'
    erw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
      (tangentBundleCore 𝓘(ℂ, E) M).coordChange_self (achart E z) z (mem_achart_source E z)]
    rfl
  rw [hid]; exact contMDiffAt_id

section FinslerMetricAPI
variable {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
include hF
theorem IsComplexFinslerMetric.nonneg (p : TangentBundle 𝓘(ℂ, E) M) : 0 ≤ F p := hF.1 p

theorem IsComplexFinslerMetric.continuous : Continuous F := hF.2.1

theorem IsComplexFinslerMetric.contMDiffOn :
    ContMDiffOn (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ) ∞ F
      {p : TangentBundle 𝓘(ℂ, E) M | p.snd ≠ 0} := hF.2.2.1

theorem IsComplexFinslerMetric.pos {p : TangentBundle 𝓘(ℂ, E) M} (hp : p.snd ≠ 0) : 0 < F p :=
  hF.2.2.2.1 p hp

theorem IsComplexFinslerMetric.homog (z : M) (w : TangentSpace 𝓘(ℂ, E) z) (c : ℂ) :
    F ⟨z, c • w⟩ = ‖c‖ * F ⟨z, w⟩ := hF.2.2.2.2.1 z w c

theorem IsComplexFinslerMetric.strictlyPlurisubharmonicAt (z : M)
    {w : TangentSpace 𝓘(ℂ, E) z} (hw : w ≠ 0) :
    TauCeti.IsStrictlyPlurisubharmonicAt
      (fun u : E ↦ (F ⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩) ^ 2)
      (tangentSpaceCastModel 𝓘(ℂ, E) z w) := hF.2.2.2.2.2 z w hw

theorem IsComplexFinslerMetric.map_zero (z : M) :
    F ⟨z, (0 : TangentSpace 𝓘(ℂ, E) z)⟩ = 0 := by simpa using hF.homog z 0 0

/-- **Fiber restriction of a complex Finsler metric.** -/
theorem IsComplexFinslerMetric.isComplexMinkowskiNorm_fiber (z : M) :
    IsComplexMinkowskiNorm (fun u : E ↦ F ⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩) := by
  let ι : E → TangentBundle 𝓘(ℂ, E) M := fun u ↦ ⟨z, (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u⟩
  have hι : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ ι := contMDiff_fiberInclusion z
  refine ⟨fun u ↦ hF.nonneg (ι u), hF.continuous.comp hι.continuous, ?_, ?_, ?_, ?_⟩
  · have hιR : ContMDiff 𝓘(ℝ, E) (𝓘(ℂ, E).tangent.restrictScalars ℝ) ∞ ι := by
      simpa using hι.restrictScalars ℝ
    exact contMDiffOn_iff_contDiffOn.mp
      (hF.contMDiffOn.comp hιR.contMDiffOn fun u hu ↦ by simpa [ι] using hu)
  · intro u hu; exact hF.pos (by simpa [ι] using hu)
  · intro c u; simpa [ι, map_smul] using hF.homog z ((tangentSpaceCastModel 𝓘(ℂ, E) z).symm u) c
  · intro u hu
    have hu' : (tangentSpaceCastModel 𝓘(ℂ, E) z).symm u ≠ 0 := fun h ↦ hu (by simpa using h)
    exact hF.strictlyPlurisubharmonicAt z hu'
end FinslerMetricAPI

end MinkowskiAndFinsler

/-! ### 2. Induced Holomorphic Tangent Charts -/

section TangentCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Smoothness of the forward coordinate map of an induced holomorphic tangent chart. -/
theorem contMDiffOn_tangentChart_toFun
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    ContMDiffOn 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) ∞
      (fun p : TangentBundle 𝓘(ℂ, E) M ↦
        tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E) (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e p))
      (TotalSpace.proj ⁻¹' e.source) := by
  intro p hp
  have htm := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
    (e.open_source.mem_nhds hp)).contMDiffAt_tangentMap (m := ∞) le_rfl
  exact ((contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℂ, E))).contMDiffAt.comp p
    htm).contMDiffWithinAt

/-- Smoothness of the inverse coordinate map of an induced holomorphic tangent chart. -/
theorem contMDiffOn_tangentChart_invFun
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent ∞
      (fun q : ModelProd E E ↦
        (⟨e.symm q.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q.1 q.2⟩ : TangentBundle 𝓘(ℂ, E) M))
      (e.target ×ˢ Set.univ) := by
  intro q hq
  let q' : TangentBundle 𝓘(ℂ, E) E := (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E)).symm q
  have htm := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_target.mem_nhds hq.1)).contMDiffAt_tangentMap (X := q') (m := ∞) le_rfl
  exact (htm.comp q
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℂ, E))).contMDiffAt).contMDiffWithinAt

/-- The induced holomorphic tangent chart on `TangentBundle 𝓘(ℂ, E) M` associated to a
holomorphic chart `e : OpenPartialHomeomorph M E` in `IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M`. -/
@[expose]
noncomputable def tangentHolomorphicChart
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    OpenPartialHomeomorph (TangentBundle 𝓘(ℂ, E) M) (ModelProd E E) where
  toFun p := tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E) (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e p)
  invFun q := ⟨e.symm q.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q.1 q.2⟩
  source := TotalSpace.proj ⁻¹' e.source
  target := e.target ×ˢ Set.univ
  map_source' _ hp := ⟨e.map_source hp, mem_univ _⟩
  map_target' _ hq := e.map_target hq.1
  left_inv' p hp := by
    have he_d := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have hes_d := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt (by simp)
    have hev : e.symm ∘ e =ᶠ[𝓝 p.proj] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hp) fun _ hx ↦ e.left_inv hx
    change tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e p) = p
    rw [← tangentMap_comp_at p hes_d he_d, tangentMap, hev.mfderiv_eq, mfderiv_id]
    have h0 := hev.eq_of_nhds; rcases p with ⟨x, v⟩
    dsimp only at h0 ⊢; generalize (e.symm ∘ e) x = y at h0 ⊢; subst h0; rfl
  right_inv' q hq := by
    have hes_d := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hq.1)).mdifferentiableAt (by simp)
    have he_d := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds (e.map_target hq.1))).mdifferentiableAt (by simp)
    let q' : TangentBundle 𝓘(ℂ, E) E := (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E)).symm q
    have hev : e ∘ e.symm =ᶠ[𝓝 q.1] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hq.1) fun _ hx ↦ e.right_inv hx
    have h1 : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (e ∘ e.symm) q'.proj = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) id q'.proj :=
      hev.mfderiv_eq
    have h0 : (e ∘ e.symm) q'.proj = q'.proj := hev.eq_of_nhds
    have htm : tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q') = q' := by
      rw [← tangentMap_comp_at q' he_d hes_d, tangentMap, h1, mfderiv_id]
      rcases q' with ⟨x, v⟩; dsimp only at h0 ⊢; generalize (e ∘ e.symm) x = y at h0 ⊢; subst h0
      rfl
    change tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E)
      (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q')) = q
    rw [htm]; exact (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E)).right_inv q
  open_source := e.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E)))
  open_target := e.open_target.prod isOpen_univ
  continuousOn_toFun := (contMDiffOn_tangentChart_toFun e he).continuousOn
  continuousOn_invFun := (contMDiffOn_tangentChart_invFun e he).continuousOn

@[simp] theorem tangentHolomorphicChart_source
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    (tangentHolomorphicChart e he).source = TotalSpace.proj ⁻¹' e.source := rfl

@[simp] theorem tangentHolomorphicChart_target
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    (tangentHolomorphicChart e he).target = e.target ×ˢ Set.univ := rfl

@[simp] theorem tangentHolomorphicChart_apply
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (p : TangentBundle 𝓘(ℂ, E) M) :
    tangentHolomorphicChart e he p = (e p.proj, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e p.proj p.snd) := rfl

@[simp] theorem tangentHolomorphicChart_symm_apply
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (q : ModelProd E E) :
    (tangentHolomorphicChart e he).symm q =
      ⟨e.symm q.1, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm q.1 q.2⟩ := rfl

/-- Every induced holomorphic tangent chart belongs to the smooth holomorphic maximal atlas of
`TangentBundle 𝓘(ℂ, E) M`. -/
theorem tangentHolomorphicChart_mem_maximalAtlas
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    tangentHolomorphicChart e he ∈
      IsManifold.maximalAtlas 𝓘(ℂ, E).tangent ∞ (TangentBundle 𝓘(ℂ, E) M) := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨contMDiffOn_tangentChart_toFun e he, contMDiffOn_tangentChart_invFun e he⟩

end TangentCharts

/-! ### 3. Coordinate Squared Norm and Fundamental Metric Tensor -/

section MetricTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Coordinate squared norm `G(z, w) = F(Φ_e⁻¹(z, w))²` viewed as a complex-valued function on
`E × E`. -/
@[expose]
noncomputable def coordSqNorm (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z w : E) : ℂ := (((F ((tangentHolomorphicChart e he).symm (z, w))) ^ 2 : ℝ) : ℂ)

theorem coordSqNorm_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
    coordSqNorm F e he = fun z w ↦
      (((F ((tangentHolomorphicChart e he).symm (z, w))) ^ 2 : ℝ) : ℂ) := rfl

theorem coordSqNorm_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (z w : E) :
    coordSqNorm F e he z w = (((F ((tangentHolomorphicChart e he).symm (z, w))) ^ 2 : ℝ) : ℂ) := rfl

@[simp] theorem conj_coordSqNorm (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z w : E) : conj (coordSqNorm F e he z w) = coordSqNorm F e he z w := by
  rw [coordSqNorm_apply, Complex.conj_ofReal]

/-- Complex quadratic homogeneity `G(z, c • w) = c * conj c * G(z, w)`. -/
theorem coordSqNorm_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z : E) (c : ℂ) (w : E) :
    coordSqNorm F e he z (c • w) = c * conj c * coordSqNorm F e he z w := by
  simp only [coordSqNorm_apply, tangentHolomorphicChart_symm_apply]
  let v : TangentSpace 𝓘(ℂ, E) (e.symm z) := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w
  have hsm : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z) (c • w) = c • v := map_smul _ c w
  change (((F ⟨e.symm z, (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z) (c • w)⟩) ^ 2 : ℝ) : ℂ) =
    c * conj c * (((F ⟨e.symm z, v⟩) ^ 2 : ℝ) : ℂ)
  rw [hsm, hF.homog, mul_pow, Complex.ofReal_mul, Complex.mul_conj', ← Complex.ofReal_pow]

@[simp] theorem coordSqNorm_zero {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (z : E) : coordSqNorm F e he z 0 = 0 := by
  simpa using coordSqNorm_smul hF e he z 0 0

/-- Strict positivity of `(G(z, w)).re` for `z ∈ e.target` and `w ≠ 0`. -/
theorem coordSqNorm_pos {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) : 0 < (coordSqNorm F e he z w).re := by
  have hne : ((tangentHolomorphicChart e he).symm (z, w)).snd ≠ 0 := by
    intro h0; have h0' : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w = 0 := h0
    have h2 : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z) : E →L[ℂ] E)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w) = w :=
      congrArg Prod.snd ((tangentHolomorphicChart e he).right_inv (x := (z, w)) ⟨hz, mem_univ w⟩)
    rw [h0', map_zero] at h2; exact hw h2.symm
  rw [coordSqNorm_apply, Complex.ofReal_re]; exact sq_pos_of_pos (hF.pos hne)

/-- Nonvanishing of `G(z, w)` for `z ∈ e.target` and `w ≠ 0`. -/
theorem coordSqNorm_ne_zero {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) : coordSqNorm F e he z w ≠ 0 :=
  fun h ↦ (coordSqNorm_pos hF e he hz hw).ne' (by simp [h])

private theorem contDiffAt_of_contMDiffAt_tangent {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ModelProd E E → W} {z w : E}
    (hg : ContMDiffAt ((𝓘(ℂ, E).prod 𝓘(ℂ, E)).restrictScalars ℝ) 𝓘(ℝ, W) ∞ g (z, w)) :
    ContDiffAt ℝ ∞ (fun u : E × E ↦ g (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E) ⟨u.1, u.2⟩))
      (z, w) := by
  let toMP : E × E → ModelProd E E :=
    fun u ↦ tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E) ⟨u.1, u.2⟩
  have hid : ContMDiff 𝓘(ℝ, E × E) ((𝓘(ℂ, E).prod 𝓘(ℂ, E)).restrictScalars ℝ) ∞ toMP := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y ↦ contDiffOn_id.congr fun u _ ↦ ?_⟩
    rw [ModelWithCorners.extChartAt_restrictScalars]; rfl
  exact contMDiffAt_iff_contDiffAt.mp (hg.comp (z, w) (hid (z, w)))

/-- Smoothness of `coordSqNorm` away from the zero section. -/
theorem contDiffAt_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (coordSqNorm F e he)) (z, w) := by
  let Φ := tangentHolomorphicChart e he
  let U : Set (ModelProd E E) := e.target ×ˢ {w' : E | w' ≠ 0}
  have hU_open : IsOpen U := e.open_target.prod isOpen_ne
  have hΦ_inv : ContMDiffOn ((𝓘(ℂ, E).prod 𝓘(ℂ, E)).restrictScalars ℝ)
      (𝓘(ℂ, E).tangent.restrictScalars ℝ) ∞ Φ.symm (e.target ×ˢ Set.univ) :=
    (contMDiffOn_tangentChart_invFun e he).restrictScalars ℝ
  have hmaps : MapsTo Φ.symm U {p : TangentBundle 𝓘(ℂ, E) M | p.snd ≠ 0} := by
    rintro ⟨z', w'⟩ ⟨hz', hw'⟩ h0; have h0' : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z' w' = 0 := h0
    have h2 : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z') : E →L[ℂ] E)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z' w') = w' :=
      congrArg Prod.snd (Φ.right_inv (x := (z', w')) ⟨hz', mem_univ w'⟩)
    rw [h0', map_zero] at h2; exact hw' h2.symm
  have hF_comp := hF.contMDiffOn.comp (hΦ_inv.mono (prod_mono_right (subset_univ _))) hmaps
  have hF_cd := contDiffAt_of_contMDiffAt_tangent (hF_comp.contMDiffAt (hU_open.mem_nhds ⟨hz, hw⟩))
  have hG_eq : Function.uncurry (coordSqNorm F e he) =
      (Complex.ofRealCLM : ℝ → ℂ) ∘ (fun u : E × E ↦
        (F (Φ.symm (tangentBundleModelSpaceHomeomorph 𝓘(ℂ, E) ⟨u.1, u.2⟩))) ^ 2) := rfl
  rw [hG_eq]; exact Complex.ofRealCLM.contDiff.contDiffAt.comp (z, w) (hF_cd.pow 2)

/-- Fundamental metric tensor `G_{i\overline{j}} = ∂²G / ∂w^i ∂\bar w^j`. -/
@[expose]
noncomputable def metricTensor (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ partialW b i (partialWBar b j (coordSqNorm F e he)) z w

/-- Inverse fundamental metric tensor `G^{\overline{i}j} = (G_{i\overline{j}})⁻¹`. -/
@[expose]
noncomputable def invMetricTensor (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) : Matrix (Fin n) (Fin n) ℂ :=
  (metricTensor F e he b z w)⁻¹

theorem metricTensor_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) :
    metricTensor F e he b z w =
      Matrix.of fun i j ↦ partialW b i (partialWBar b j (coordSqNorm F e he)) z w := rfl

@[simp] theorem metricTensor_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j : Fin n) :
    metricTensor F e he b z w i j = partialW b i (partialWBar b j (coordSqNorm F e he)) z w := rfl

theorem invMetricTensor_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) :
    invMetricTensor F e he b z w = (metricTensor F e he b z w)⁻¹ := rfl

theorem invMetricTensor_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j : Fin n) :
    invMetricTensor F e he b z w i j = (metricTensor F e he b z w)⁻¹ i j := rfl

/-- Smoothness of each entry of `metricTensor` away from the zero section. -/
theorem contDiffAt_metricTensor_entry {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun q : E × E ↦ metricTensor F e he b q.1 q.2 i j) (z, w) :=
  contDiffAt_partialW b i (m := ∞)
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw) (by simp)) (by simp)

/-- **Positive definiteness of the fundamental metric tensor.** -/
theorem metricTensor_posDef {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    (metricTensor F e he b z w).PosDef := by
  let g_real : E → ℝ := fun u ↦ (coordSqNorm F e he z u).re
  have hGg : coordSqNorm F e he z = fun u ↦ (g_real u : ℂ) := by
    ext u; dsimp [g_real, coordSqNorm]
  have hg_cd : ContDiffAt ℝ 2 g_real w :=
    Complex.reCLM.contDiff.contDiffAt.comp w
      (((contDiffAt_coordSqNorm hF e he hz hw).of_le (m := 2) (by simp)).comp w
        (contDiffAt_const.prodMk contDiffAt_id))
  have hg_psh : TauCeti.IsStrictlyPlurisubharmonicAt g_real w := by
    let x := e.symm z
    let f_x : E → ℝ := fun v ↦ (F ⟨x, (tangentSpaceCastModel 𝓘(ℂ, E) x).symm v⟩) ^ 2
    let T : E →L[ℂ] E := (tangentSpaceCastModel 𝓘(ℂ, E) x).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z)
    have hf_norm := hF.isComplexMinkowskiNorm_fiber x
    have hT_inj : Function.Injective T := by
      intro u₁ u₂ hu
      have hmf : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z u₁ = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z u₂ :=
        (tangentSpaceCastModel 𝓘(ℂ, E) x).injective hu
      have hr₁ := congrArg Prod.snd
        ((tangentHolomorphicChart e he).right_inv (x := (z, u₁)) ⟨hz, mem_univ u₁⟩)
      have hr₂ := congrArg Prod.snd
        ((tangentHolomorphicChart e he).right_inv (x := (z, u₂)) ⟨hz, mem_univ u₂⟩)
      dsimp only [tangentHolomorphicChart_apply, tangentHolomorphicChart_symm_apply] at hr₁ hr₂
      rw [← hr₁, ← hr₂, hmf]
    have hTw : T w ≠ 0 := (map_ne_zero_iff T hT_inj).mpr hw
    have hf_cd : ContDiffAt ℝ 2 f_x (T w) :=
      ((hf_norm.contDiffOn.pow 2).contDiffAt (isOpen_ne.mem_nhds hTw)).of_le (m := 2) (by simp)
    have hcomp : g_real = f_x ∘ T := by
      ext u
      change ((((F ⟨x, (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z) u⟩) ^ 2 : ℝ) : ℂ)).re =
        F ⟨x, (tangentSpaceCastModel 𝓘(ℂ, E) x).symm
          ((tangentSpaceCastModel 𝓘(ℂ, E) x) ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z) u))⟩ ^ 2
      rw [Complex.ofReal_re, ContinuousLinearEquiv.symm_apply_apply]
    rw [hcomp]; refine (hf_norm.strictlyPlurisubharmonicAt hTw).comp hf_cd T.contDiff.contDiffAt ?_
    simpa [T.fderiv] using hT_inj
  have hHerm : (metricTensor F e he b z w).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_def, metricTensor_apply, partialW_apply, partialWBar_apply,
      hGg]
    rw [TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hg_cd (b i) (b j),
      TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hg_cd (b j) (b i)]
    exact (TauCeti.isSymm_leviForm hg_cd).eq (b i) (b j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun ξ hξ ↦ ?_
  let v : E := ∑ i : Fin n, conj (ξ i) • b i
  have hv : v ≠ 0 := fun hv0 ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
    have hrep : (∑ x : Fin n, conj ((Finsupp.single x (conj (ξ x))) i₀)) = 0 := by
      simpa [v] using congrArg (fun u ↦ conj (b.repr u i₀)) hv0
    simp only [Finsupp.single_apply, apply_ite conj, map_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, conj_conj] at hrep; exact hi₀ hrep
  have hbv (k : Fin n) : b.repr v k = conj (ξ k) := by simp [v, Finsupp.single_apply]
  have hsum : star ξ ⬝ᵥ (metricTensor F e he b z w *ᵥ ξ) =
      ((TauCeti.hessianQuadraticForm g_real w v +
        TauCeti.hessianQuadraticForm g_real w (I • v)) / 4 : ℝ) := by
    rw [← TauCeti.sum_wirtingerDeriv_conjWirtingerDeriv_eq_hessianQuadraticForm hg_cd b v]
    simp only [dotProduct, Matrix.mulVec, metricTensor_apply, partialW_apply, partialWBar_apply,
      hGg, hbv, conj_conj, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Complex.lt_def]; refine ⟨?_, by simp⟩
  exact div_pos
    ((TauCeti.isStrictlyPlurisubharmonicAt_iff_hessianQuadraticForm.mp hg_psh) v hv) (by norm_num)

/-- Hermitian symmetry of the fundamental metric tensor. -/
theorem metricTensor_isHermitian {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    (metricTensor F e he b z w).IsHermitian := (metricTensor_posDef hF e he b hz hw).isHermitian

/-- Positive definiteness of the inverse fundamental metric tensor. -/
theorem invMetricTensor_posDef {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    (invMetricTensor F e he b z w).PosDef := (metricTensor_posDef hF e he b hz hw).inv

/-- Invertibility of the fundamental metric tensor away from the zero section. -/
theorem metricTensor_isUnit {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    IsUnit (metricTensor F e he b z w) := (metricTensor_posDef hF e he b hz hw).isUnit

@[simp] theorem metricTensor_mul_invMetricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    metricTensor F e he b z w * invMetricTensor F e he b z w = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (metricTensor_isUnit hF e he b hz hw))

@[simp] theorem invMetricTensor_mul_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    invMetricTensor F e he b z w * metricTensor F e he b z w = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (metricTensor_isUnit hF e he b hz hw))

/-- Smoothness of a finite sum of `C^∞` complex-valued functions at a point. -/
theorem contDiffAt_sum {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) : ContDiffAt ℝ ∞ (fun y ↦ ∑ i ∈ s, f i y) x :=
  ContDiffAt.sum hf

/-- Smoothness of a finite product of `C^∞` complex-valued functions at a point. -/
theorem contDiffAt_prod {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) : ContDiffAt ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) x :=
  _root_.contDiffAt_prod hf

/-- Smoothness of each entry of `invMetricTensor` away from the zero section. -/
theorem contDiffAt_invMetricTensor_entry {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun q : E × E ↦ invMetricTensor F e he b q.1 q.2 i j) (z, w) := by
  let M_fn : E × E → Matrix (Fin n) (Fin n) ℂ := fun q ↦ metricTensor F e he b q.1 q.2
  have hdet_eq : (fun q : E × E ↦ (M_fn q).det) =
      fun q : E × E ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin n, metricTensor F e he b q.1 q.2 (σ a) a :=
    funext fun q ↦ by simp [M_fn, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hdet_cd : ContDiffAt ℝ ∞ (fun q : E × E ↦ (M_fn q).det) (z, w) := by
    rw [hdet_eq]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
      (_root_.contDiffAt_prod
        fun a _ ↦ contDiffAt_metricTensor_entry hF e he b hz hw (σ a) a)
  have hdet_ne : (M_fn (z, w)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (metricTensor_isUnit hF e he b hz hw)).ne_zero
  have hadj_eq : (fun q : E × E ↦ ((M_fn q).updateRow j (Pi.single i (1 : ℂ))).det) =
      fun q : E × E ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin n,
          (if σ a = j then Pi.single i (1 : ℂ) a else metricTensor F e he b q.1 q.2 (σ a) a) :=
    funext fun q ↦ by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_)
      by_cases ha : σ a = j <;> simp [M_fn, ha]
  have hadj_cd : ContDiffAt ℝ ∞
      (fun q : E × E ↦ ((M_fn q).updateRow j (Pi.single i (1 : ℂ))).det) (z, w) := by
    rw [hadj_eq]
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (_root_.contDiffAt_prod fun a _ ↦ ?_)
    by_cases ha : σ a = j
    · simp only [ha, ↓reduceIte]; exact contDiffAt_const
    · simp only [ha, ↓reduceIte]; exact contDiffAt_metricTensor_entry hF e he b hz hw (σ a) a
  have hentry : (fun q : E × E ↦ invMetricTensor F e he b q.1 q.2 i j) =
      fun q : E × E ↦ (M_fn q).det⁻¹ * ((M_fn q).updateRow j (Pi.single i (1 : ℂ))).det := by
    ext q
    rw [invMetricTensor_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [hentry]; exact (hdet_cd.inv hdet_ne).mul hadj_cd

end MetricTensor

end ComplexFinsler
