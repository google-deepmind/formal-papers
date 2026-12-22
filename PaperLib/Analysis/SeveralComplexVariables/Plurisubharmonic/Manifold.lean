module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.HolomorphicPullback
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Plurisubharmonic Functions on Complex Manifolds

Defines intrinsic plurisubharmonicity (`Complex.IsManifoldPlurisubharmonicOn`) on arbitrary
boundaryless complex manifolds `M` modelled on a complex normed space `E` via a model with corners
`I : ModelWithCorners ℂ E H`.

## Main declarations

* `Complex.IsManifoldPlurisubharmonicOn`, `Complex.isManifoldPlurisubharmonicOn_def`,
  `Complex.isManifoldPlurisubharmonicOn_iff`, `Complex.isManifoldPlurisubharmonicOn_modelSpace_iff`:
  extended-chart definition of plurisubharmonicity on a complex manifold and identification with
  `Complex.IsPlurisubharmonicOn` on the model space `E`.
* `Complex.isManifoldPlurisubharmonicOn_of_locally`,
  `Complex.isManifoldPlurisubharmonicOn_of_open_charts`,
  `Complex.isManifoldPlurisubharmonicOn_of_locally_manifold`,
  `Complex.isManifoldPlurisubharmonicOn_of_chart`: chart independence, open gluing, and single-chart
  lifting for manifold plurisubharmonic functions.
* `Complex.IsManifoldPlurisubharmonicOn.upperSemicontinuousOn`,
  `Complex.IsManifoldPlurisubharmonicOn.comp_mdifferentiableOn`,
  `Complex.IsManifoldPlurisubharmonicOn.comp_convexOn_monotone_pi`,
  `Complex.isManifoldPlurisubharmonicOn_sum_add_mul_sum_sq`,
  `Complex.IsManifoldPlurisubharmonicOn.regMaxTwo`: upper semicontinuity, cone/lattice laws,
  holomorphic pullback between complex manifolds, convex composition, and smooth regularized
  maxima.
* `Complex.IsManifoldPlurisubharmonicOn.eq_of_le_of_isConnected`,
  `Complex.IsManifoldPlurisubharmonicOn.eq_bot_of_eqOn_bot_of_isConnected`,
  `Complex.IsManifoldPlurisubharmonicOn.eq_const_of_compactSpace_preconnectedSpace`,
  `Complex.onePoint_eq_const_of_isManifoldPlurisubharmonicOn`: strong maximum principle, `-∞`
  identity principle, Liouville theorem on compact connected complex manifolds, and the Riemann
  sphere witness `OnePoint ℂ`.

## References

* Zbigniew Slodkowski, *Compact pseudoconcave sets*, arXiv:2211.05887 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Complex

/-! ### Manifold plurisubharmonicity and chart invariance -/

section ManifoldPsh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function `u : M → EReal` on a subset `U` of a complex manifold `M` (modelled via `I` on a
complex normed space `E`) is **plurisubharmonic on `U`** if in every preferred extended chart
`extChartAt I x`, the coordinate representative `u ∘ (extChartAt I x).symm` is plurisubharmonic on
the coordinate image `(extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U`. -/
def IsManifoldPlurisubharmonicOn (u : M → EReal) (U : Set M) : Prop :=
  ∀ x : M, IsPlurisubharmonicOn (u ∘ (extChartAt I x).symm)
    ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U)

/-- Definitional unfolding of `Complex.IsManifoldPlurisubharmonicOn`. -/
theorem isManifoldPlurisubharmonicOn_def (u : M → EReal) (U : Set M) :
    IsManifoldPlurisubharmonicOn I u U =
      (∀ x : M, IsPlurisubharmonicOn (u ∘ (extChartAt I x).symm)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U)) := by
  rfl

/-- Equivalence characterization of `Complex.IsManifoldPlurisubharmonicOn`. -/
@[simp, grind =]
theorem isManifoldPlurisubharmonicOn_iff {u : M → EReal} {U : Set M} :
    IsManifoldPlurisubharmonicOn I u U ↔
      ∀ x : M, IsPlurisubharmonicOn (u ∘ (extChartAt I x).symm)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  rfl

/-- On the model space `E` with `I = 𝓘(ℂ, E)`, manifold plurisubharmonicity coincides with
`Complex.IsPlurisubharmonicOn`. -/
theorem isManifoldPlurisubharmonicOn_modelSpace_iff {u : E → EReal} {U : Set E} :
    IsManifoldPlurisubharmonicOn 𝓘(ℂ, E) u U ↔ IsPlurisubharmonicOn u U := by
  simp [isManifoldPlurisubharmonicOn_iff]

private lemma isOpen_extChartAt_target_inter [I.Boundaryless] (x : M) {U : Set M}
    (hU : IsOpen U) :
    IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU

private noncomputable def chartTransitionPartialBiholomorphism [I.Boundaryless]
    [IsManifold I ω M] (x y : M) : PartialBiholomorphism E E :=
  PartialBiholomorphism.mkOfOpen
    (I.extendCoordChange (chartAt H x) (chartAt H y))
    (I.extendCoordChange (chartAt H y) (chartAt H x))
    (I.extendCoordChange (chartAt H x) (chartAt H y)).source
    (I.extendCoordChange (chartAt H y) (chartAt H x)).source
    I.isOpen_extendCoordChange_source
    I.isOpen_extendCoordChange_source
    (fun _ hz ↦ by
      rw [← I.extendCoordChange_symm]
      exact (I.extendCoordChange (chartAt H x) (chartAt H y)).map_source hz)
    (fun _ hz ↦ by
      rw [← I.extendCoordChange_symm]
      exact (I.extendCoordChange (chartAt H y) (chartAt H x)).map_source hz)
    (fun _ hz ↦ by
      rw [← I.extendCoordChange_symm]
      exact (I.extendCoordChange (chartAt H x) (chartAt H y)).left_inv hz)
    (fun _ hz ↦ by
      rw [← I.extendCoordChange_symm]
      exact (I.extendCoordChange (chartAt H x) (chartAt H y)).right_inv hz)
    ((I.contDiffOn_extendCoordChange (n := ω) (IsManifold.chart_mem_maximalAtlas (n := ω) x)
      (IsManifold.chart_mem_maximalAtlas (n := ω) y)).differentiableOn (by simp))
    ((I.contDiffOn_extendCoordChange (n := ω) (IsManifold.chart_mem_maximalAtlas (n := ω) y)
      (IsManifold.chart_mem_maximalAtlas (n := ω) x)).differentiableOn (by simp))

private lemma chartTransition_source_eq [I.Boundaryless] [IsManifold I ω M] (x y : M) :
    (chartTransitionPartialBiholomorphism I x y).source =
      (I.extendCoordChange (chartAt H x) (chartAt H y)).source := by
  dsimp only [chartTransitionPartialBiholomorphism]
  exact PartialBiholomorphism.mkOfOpen_source _ _ _ _ _ _ _ _ _ _ _ _

private lemma chartTransition_apply [I.Boundaryless] [IsManifold I ω M] (x y : M) (z : E) :
    chartTransitionPartialBiholomorphism I x y z =
      extChartAt I y ((extChartAt I x).symm z) := by
  dsimp only [chartTransitionPartialBiholomorphism]
  exact (PartialBiholomorphism.mkOfOpen_apply _ _ _ _ _ _ _ _ _ _ _ _ z).trans rfl

private lemma chartTransition_symm_apply [I.Boundaryless] [IsManifold I ω M] (x y : M) (z : E) :
    (chartTransitionPartialBiholomorphism I x y).symm z =
      extChartAt I x ((extChartAt I y).symm z) := by
  dsimp only [chartTransitionPartialBiholomorphism]
  exact (PartialBiholomorphism.mkOfOpen_symm_apply _ _ _ _ _ _ _ _ _ _ _ _ z).trans rfl

private lemma mem_chartTransition_source_iff {x y : M} {z : E} :
    z ∈ (I.extendCoordChange (chartAt H x) (chartAt H y)).source ↔
      z ∈ (extChartAt I x).target ∧ (extChartAt I x).symm z ∈ (extChartAt I y).source := by
  simp [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, extChartAt]

/-- **Local-to-global manifold plurisubharmonicity.** On a finite-dimensional boundaryless complex
manifold, if every point `p ∈ U` of an open set `U` has an open neighborhood `W ⊆ U` on which
`u ∘ (extChartAt I p).symm` is plurisubharmonic in the chart at `p`, then `u` is plurisubharmonic
on `U` in every chart. -/
theorem isManifoldPlurisubharmonicOn_of_locally [FiniteDimensional ℂ E] [I.Boundaryless]
    [IsManifold I ω M] {u : M → EReal} {U : Set M} (hU : IsOpen U)
    (hloc : ∀ p ∈ U, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      IsPlurisubharmonicOn (u ∘ (extChartAt I p).symm)
        ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W)) :
    IsManifoldPlurisubharmonicOn I u U := by
  intro x
  let O_x : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U
  have hO_x : IsOpen O_x := isOpen_extChartAt_target_inter I x hU
  refine isPlurisubharmonicOn_of_locally hO_x fun z hz ↦ ?_
  let p : M := (extChartAt I x).symm z
  have hpU : p ∈ U := hz.2
  have hp_src_x : p ∈ (extChartAt I x).source := (extChartAt I x).map_target hz.1
  obtain ⟨W, hW_open, hpW, hWU, huW⟩ := hloc p hpU
  let S : Set M := (extChartAt I p).source ∩ (extChartAt I x).source ∩ W
  have hS_open : IsOpen S :=
    ((isOpen_extChartAt_source p).inter (isOpen_extChartAt_source x)).inter hW_open
  have hpS : p ∈ S := ⟨⟨mem_extChartAt_source p, hp_src_x⟩, hpW⟩
  let Ω_p : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' S
  have hΩ_p_open : IsOpen Ω_p := isOpen_extChartAt_target_inter I p hS_open
  have hΩ_p_sub_W : Ω_p ⊆ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W :=
    fun w hw ↦ ⟨hw.1, hw.2.2⟩
  have hu_Ωp : IsPlurisubharmonicOn (u ∘ (extChartAt I p).symm) Ω_p := huW.mono hΩ_p_sub_W
  let e := chartTransitionPartialBiholomorphism I p x
  have hΩ_p_src : Ω_p ⊆ e.source := fun w hw ↦ by
    rw [chartTransition_source_eq, mem_chartTransition_source_iff]
    exact ⟨hw.1, hw.2.1.2⟩
  have he_img : e '' Ω_p = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvp : (extChartAt I p).symm v ∈ S := hv.2
      rw [chartTransition_apply]
      refine ⟨(extChartAt I x).map_source hvp.1.2, ?_⟩
      rw [Set.mem_preimage, (extChartAt I x).left_inv hvp.1.2]
      exact hvp
    · intro hw
      have hwx : (extChartAt I x).symm w ∈ S := hw.2
      refine ⟨extChartAt I p ((extChartAt I x).symm w),
        ⟨(extChartAt I p).map_source hwx.1.1, ?_⟩, ?_⟩
      · rw [Set.mem_preimage, (extChartAt I p).left_inv hwx.1.1]
        exact hwx
      · rw [chartTransition_apply, (extChartAt I p).left_inv hwx.1.1,
          (extChartAt I x).right_inv hw.1]
  have he_open : IsOpen (e '' Ω_p) := he_img ▸ isOpen_extChartAt_target_inter I x hS_open
  have hz_mem : z ∈ e '' Ω_p := by
    rw [he_img]
    exact ⟨hz.1, hpS⟩
  have he_sub : e '' Ω_p ⊆ O_x := by
    rw [he_img]
    intro w hw
    exact ⟨hw.1, hWU hw.2.2⟩
  have hpull : IsPlurisubharmonicOn (u ∘ (extChartAt I x).symm) (e '' Ω_p) := by
    refine ((e.isPlurisubharmonicOn_comp_symm_iff hΩ_p_open hΩ_p_src).2 hu_Ωp).congr ?_
    rintro w hw
    rw [he_img] at hw
    rw [Function.comp_apply, Function.comp_apply, chartTransition_symm_apply,
      (extChartAt I p).left_inv hw.2.1.1]
    rfl
  exact ⟨e '' Ω_p, he_open, hz_mem, he_sub, hpull⟩

/-- Checking `IsPlurisubharmonicOn` in the preferred chart at every point `p ∈ U` of an open set
`U` suffices for `IsManifoldPlurisubharmonicOn I u U`. -/
theorem isManifoldPlurisubharmonicOn_of_open_charts [FiniteDimensional ℂ E] [I.Boundaryless]
    [IsManifold I ω M] {u : M → EReal} {U : Set M} (hU : IsOpen U)
    (hcharts : ∀ p ∈ U, IsPlurisubharmonicOn (u ∘ (extChartAt I p).symm)
      ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U)) :
    IsManifoldPlurisubharmonicOn I u U :=
  isManifoldPlurisubharmonicOn_of_locally I hU fun p hp ↦ ⟨U, hU, hp, Subset.rfl, hcharts p hp⟩

/-- **Locality on a manifold.** If `U` is open and every `p ∈ U` admits an open neighborhood
`W ⊆ U` on which `u` is manifold plurisubharmonic, then `u` is manifold plurisubharmonic on `U`. -/
theorem isManifoldPlurisubharmonicOn_of_locally_manifold [FiniteDimensional ℂ E] [I.Boundaryless]
    [IsManifold I ω M] {u : M → EReal} {U : Set M} (hU : IsOpen U)
    (hloc : ∀ p ∈ U, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsManifoldPlurisubharmonicOn I u W) :
    IsManifoldPlurisubharmonicOn I u U :=
  isManifoldPlurisubharmonicOn_of_locally I hU fun p hp ↦
    let ⟨W, hW, hpW, hWU, huW⟩ := hloc p hp
    ⟨W, hW, hpW, hWU, huW p⟩

/-- If `W ⊆ (extChartAt I x).source` is open and `u ∘ (extChartAt I x).symm` is plurisubharmonic
in the chart at `x` on `W`, then `u` is manifold plurisubharmonic on `W` in every chart. -/
theorem isManifoldPlurisubharmonicOn_of_chart [FiniteDimensional ℂ E] [I.Boundaryless]
    [IsManifold I ω M] {u : M → EReal} {x : M} {W : Set M} (hW_open : IsOpen W)
    (hW_src : W ⊆ (extChartAt I x).source)
    (hu : IsPlurisubharmonicOn (u ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W)) :
    IsManifoldPlurisubharmonicOn I u W := by
  refine isManifoldPlurisubharmonicOn_of_open_charts I hW_open fun p _ ↦ ?_
  let Ω_x := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W
  let e := chartTransitionPartialBiholomorphism I x p
  have hΩ_sub_src : Ω_x ∩ (extChartAt I x).symm ⁻¹' (extChartAt I p).source ⊆ e.source := by
    intro w hw
    rw [chartTransition_source_eq, mem_chartTransition_source_iff]
    exact ⟨hw.1.1, hw.2⟩
  have hO_open : IsOpen (Ω_x ∩ (extChartAt I x).symm ⁻¹' (extChartAt I p).source) := by
    have heq : Ω_x ∩ (extChartAt I x).symm ⁻¹' (extChartAt I p).source =
        (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (W ∩ (extChartAt I p).source) := by
      ext w; simp [Ω_x, and_assoc]
    rw [heq]
    exact isOpen_extChartAt_target_inter I x (hW_open.inter (isOpen_extChartAt_source p))
  have hsub_psh := (e.isPlurisubharmonicOn_comp_symm_iff hO_open hΩ_sub_src).2
    (hu.mono inter_subset_left)
  have he_img : e '' (Ω_x ∩ (extChartAt I x).symm ⁻¹' (extChartAt I p).source) =
      (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvW : (extChartAt I x).symm v ∈ W := hv.1.2
      have hvp : (extChartAt I x).symm v ∈ (extChartAt I p).source := hv.2
      rw [chartTransition_apply]
      refine ⟨(extChartAt I p).map_source hvp, ?_⟩
      rw [Set.mem_preimage, (extChartAt I p).left_inv hvp]
      exact hvW
    · intro hw
      have hwW : (extChartAt I p).symm w ∈ W := hw.2
      have hwx : (extChartAt I p).symm w ∈ (extChartAt I x).source := hW_src hwW
      have hwp : (extChartAt I p).symm w ∈ (extChartAt I p).source :=
        (extChartAt I p).map_target hw.1
      refine ⟨extChartAt I x ((extChartAt I p).symm w),
        ⟨⟨(extChartAt I x).map_source hwx, ?_⟩, ?_⟩, ?_⟩
      · rw [Set.mem_preimage, (extChartAt I x).left_inv hwx]
        exact hwW
      · rw [Set.mem_preimage, (extChartAt I x).left_inv hwx]
        exact hwp
      · rw [chartTransition_apply, (extChartAt I x).left_inv hwx, (extChartAt I p).right_inv hw.1]
  rw [he_img] at hsub_psh
  refine hsub_psh.congr fun w hw ↦ ?_
  have hwx : (extChartAt I p).symm w ∈ (extChartAt I x).source := hW_src hw.2
  rw [Function.comp_apply, Function.comp_apply, chartTransition_symm_apply,
    (extChartAt I x).left_inv hwx]
  rfl

/-- A manifold plurisubharmonic function is strictly less than `⊤` on `U`. -/
theorem IsManifoldPlurisubharmonicOn.lt_top {u : M → EReal} {U : Set M}
    (hu : IsManifoldPlurisubharmonicOn I u U) {x : M} (hx : x ∈ U) : u x < ⊤ := by
  have hmem : extChartAt I x x ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    rw [Set.mem_preimage, (extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact hx
  have hlt := (hu x).lt_top hmem
  rwa [Function.comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)] at hlt

/-- A manifold plurisubharmonic function never takes the value `⊤` on `U`. -/
theorem IsManifoldPlurisubharmonicOn.ne_top {u : M → EReal} {U : Set M}
    (hu : IsManifoldPlurisubharmonicOn I u U) {x : M} (hx : x ∈ U) : u x ≠ ⊤ :=
  (hu.lt_top I hx).ne

/-- A manifold plurisubharmonic function on an open set `U` is upper semicontinuous on `U`. -/
theorem IsManifoldPlurisubharmonicOn.upperSemicontinuousOn [I.Boundaryless] {u : M → EReal}
    {U : Set M} (hU : IsOpen U) (hu : IsManifoldPlurisubharmonicOn I u U) :
    UpperSemicontinuousOn u U := by
  intro x hx y hy
  let S : Set M := (extChartAt I x).source ∩ U
  have hS : IsOpen S := (isOpen_extChartAt_source x).inter hU
  have hxS : x ∈ S := ⟨mem_extChartAt_source x, hx⟩
  have hchart_usc := (hu x).upperSemicontinuousOn (extChartAt I x x)
    ⟨mem_extChartAt_target x,
      by simpa [(extChartAt I x).left_inv (mem_extChartAt_source x)] using hx⟩
    y (by simpa [(extChartAt I x).left_inv (mem_extChartAt_source x)] using hy)
  have hO : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
    isOpen_extChartAt_target_inter I x hU
  rw [nhdsWithin_eq_nhds.2 (hO.mem_nhds
    ⟨mem_extChartAt_target x,
      by simpa [(extChartAt I x).left_inv (mem_extChartAt_source x)] using hx⟩)]
    at hchart_usc
  have hcomp : ∀ᶠ z in 𝓝 x, u ((extChartAt I x).symm (extChartAt I x z)) < y :=
    ((continuousAt_extChartAt x).tendsto.eventually hchart_usc)
  rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)]
  filter_upwards [hcomp, hS.mem_nhds hxS] with z hz hzS
  rwa [(extChartAt I x).left_inv hzS.1] at hz

/-- Manifold plurisubharmonicity depends only on the values of `u` on `U`. -/
theorem IsManifoldPlurisubharmonicOn.congr {u₁ u₂ : M → EReal} {U : Set M}
    (hu : IsManifoldPlurisubharmonicOn I u₁ U) (heq : EqOn u₁ u₂ U) :
    IsManifoldPlurisubharmonicOn I u₂ U := fun x ↦
  (hu x).congr fun _ hz ↦ heq hz.2

/-- Restriction to a subset preserves manifold plurisubharmonicity. -/
theorem IsManifoldPlurisubharmonicOn.mono {u : M → EReal} {U U' : Set M}
    (hu : IsManifoldPlurisubharmonicOn I u U) (hsub : U' ⊆ U) :
    IsManifoldPlurisubharmonicOn I u U' := fun x ↦
  (hu x).mono (inter_subset_inter_right _ (preimage_mono hsub))

/-- Every function is vacuously manifold plurisubharmonic on the empty set. -/
theorem isManifoldPlurisubharmonicOn_empty (u : M → EReal) :
    IsManifoldPlurisubharmonicOn I u ∅ := fun _ ↦ by
  simpa using isPlurisubharmonicOn_empty _

/-- Any constant `c < ⊤` is manifold plurisubharmonic on `U`. -/
theorem isManifoldPlurisubharmonicOn_const {c : EReal} (hc : c < ⊤) (U : Set M) :
    IsManifoldPlurisubharmonicOn I (fun _ : M ↦ c) U := fun _ ↦
  isPlurisubharmonicOn_const hc _

/-- Any real constant is manifold plurisubharmonic on `U`. -/
theorem isManifoldPlurisubharmonicOn_coe_const (r : ℝ) (U : Set M) :
    IsManifoldPlurisubharmonicOn I (fun _ : M ↦ (r : EReal)) U := fun _ ↦
  isPlurisubharmonicOn_coe_const r _

/-- Sums of manifold plurisubharmonic functions are manifold plurisubharmonic. -/
theorem IsManifoldPlurisubharmonicOn.add {u₁ u₂ : M → EReal} {U : Set M}
    (hu₁ : IsManifoldPlurisubharmonicOn I u₁ U) (hu₂ : IsManifoldPlurisubharmonicOn I u₂ U) :
    IsManifoldPlurisubharmonicOn I (u₁ + u₂) U := fun x ↦
  (hu₁ x).add (hu₂ x)

/-- Nonnegative scalar multiples of manifold plurisubharmonic functions are manifold
plurisubharmonic. -/
theorem IsManifoldPlurisubharmonicOn.const_mul {u : M → EReal} {U : Set M}
    (hu : IsManifoldPlurisubharmonicOn I u U) {c : ℝ} (hc : 0 ≤ c) :
    IsManifoldPlurisubharmonicOn I (fun z ↦ (c : EReal) * u z) U := fun x ↦
  (hu x).const_mul hc

/-- Pointwise suprema of manifold plurisubharmonic functions are manifold plurisubharmonic. -/
theorem IsManifoldPlurisubharmonicOn.sup {u₁ u₂ : M → EReal} {U : Set M}
    (hu₁ : IsManifoldPlurisubharmonicOn I u₁ U) (hu₂ : IsManifoldPlurisubharmonicOn I u₂ U) :
    IsManifoldPlurisubharmonicOn I (u₁ ⊔ u₂) U := fun x ↦
  (hu₁ x).sup (hu₂ x)

/-- Pointwise maxima of manifold plurisubharmonic functions are manifold plurisubharmonic. -/
theorem IsManifoldPlurisubharmonicOn.max {u₁ u₂ : M → EReal} {U : Set M}
    (hu₁ : IsManifoldPlurisubharmonicOn I u₁ U) (hu₂ : IsManifoldPlurisubharmonicOn I u₂ U) :
    IsManifoldPlurisubharmonicOn I (fun z ↦ max (u₁ z) (u₂ z)) U :=
  hu₁.sup I hu₂

/-- Decreasing sequential infima of manifold plurisubharmonic functions are manifold
plurisubharmonic. -/
theorem isManifoldPlurisubharmonicOn_iInf_of_antitone {u : ℕ → M → EReal} {U : Set M}
    (hu : ∀ k, IsManifoldPlurisubharmonicOn I (u k) U)
    (hanti : ∀ k, ∀ z ∈ U, u (k + 1) z ≤ u k z) :
    IsManifoldPlurisubharmonicOn I (fun z ↦ ⨅ k, u k z) U := fun x ↦
  isPlurisubharmonicOn_iInf_of_antitone (fun k ↦ hu k x) fun k _ hz ↦ hanti k _ hz.2

/-- **Holomorphic pullback between complex manifolds.** If `f : M → M'` is complex differentiable
on an open set `U₀ ⊆ M` mapping into an open set `U ⊆ M'` (with `M'` modelled on a
finite-dimensional complex space `E'`), and `u` is manifold plurisubharmonic on `U`, then `u ∘ f`
is manifold plurisubharmonic on `U₀`. -/
theorem IsManifoldPlurisubharmonicOn.comp_mdifferentiableOn
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ω M']
    [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I ω M]
    {u : M' → EReal} {U : Set M'} {U₀ : Set M} {f : M → M'}
    (hU₀ : IsOpen U₀) (hU : IsOpen U) (hu : IsManifoldPlurisubharmonicOn I' u U)
    (hf : MDifferentiableOn I I' f U₀) (hmaps : MapsTo f U₀ U) :
    IsManifoldPlurisubharmonicOn I (u ∘ f) U₀ := by
  refine isManifoldPlurisubharmonicOn_of_locally I hU₀ fun p hp ↦ ?_
  have hf_cont : ContinuousAt f p := (hf p hp).continuousWithinAt.continuousAt (hU₀.mem_nhds hp)
  have hW_pre : f ⁻¹' (extChartAt I' (f p)).source ∈ 𝓝 p :=
    hf_cont.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (f p))
  obtain ⟨W₀, hW₀_sub, hW₀_open, hpW₀⟩ := mem_nhds_iff.1 hW_pre
  let W' : Set M := U₀ ∩ (extChartAt I p).source ∩ W₀
  have hW'_open : IsOpen W' := (hU₀.inter (isOpen_extChartAt_source p)).inter hW₀_open
  have hpW' : p ∈ W' := ⟨⟨hp, mem_extChartAt_source p⟩, hpW₀⟩
  have hW'U₀ : W' ⊆ U₀ := fun _ hw ↦ hw.1.1
  let Ω_p : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' W'
  have hΩ_p_open : IsOpen Ω_p := isOpen_extChartAt_target_inter I p hW'_open
  let Ω'_fp : Set E' := (extChartAt I' (f p)).target ∩ (extChartAt I' (f p)).symm ⁻¹' U
  have hΩ'_open : IsOpen Ω'_fp := isOpen_extChartAt_target_inter I' (f p) hU
  let g : E → E' := writtenInExtChartAt I I' p f
  have hg_maps : MapsTo g Ω_p Ω'_fp := fun z hz ↦ by
    have hzW' : (extChartAt I p).symm z ∈ W' := hz.2
    have hfz_src : f ((extChartAt I p).symm z) ∈ (extChartAt I' (f p)).source :=
      hW₀_sub hzW'.2
    refine ⟨(extChartAt I' (f p)).map_source hfz_src, ?_⟩
    have hinv := (extChartAt I' (f p)).left_inv hfz_src
    change (extChartAt I' (f p)).symm (g z) ∈ U
    dsimp only [g, writtenInExtChartAt, Function.comp_apply]
    rw [hinv]
    exact hmaps (hW'U₀ hzW')
  have hg_diff : DifferentiableOn ℂ g Ω_p := by
    intro z hz
    have hzW' : (extChartAt I p).symm z ∈ W' := hz.2
    have hmd : MDifferentiableAt I I' f ((extChartAt I p).symm z) :=
      (hf _ (hW'U₀ hzW')).mdifferentiableAt (hU₀.mem_nhds (hW'U₀ hzW'))
    have hy_p : (extChartAt I p).symm z ∈ (chartAt H p).source := by
      simpa [extChartAt_source] using hzW'.1.2
    have hfy_fp : f ((extChartAt I p).symm z) ∈ (chartAt H' (f p)).source := by
      simpa [extChartAt_source] using hW₀_sub hzW'.2
    have hg_at := (mdifferentiableWithinAt_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas (f p))
      hy_p hfy_fp).1 (mdifferentiableWithinAt_univ.2 hmd)
    have hrange : (extChartAt I p).symm ⁻¹' univ ∩ range I = univ := by
      rw [preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ (I := I)]
    have heq_z : extChartAt I p ((extChartAt I p).symm z) = z := (extChartAt I p).right_inv hz.1
    have hd : DifferentiableAt ℂ g z := by
      have hd' := hg_at.2
      change DifferentiableWithinAt ℂ g ((extChartAt I p).symm ⁻¹' univ ∩ range I)
        (extChartAt I p ((extChartAt I p).symm z)) at hd'
      rw [hrange, differentiableWithinAt_univ, heq_z] at hd'
      exact hd'
    exact hd.differentiableWithinAt
  have hcomp_psh : IsPlurisubharmonicOn (fun z ↦ (u ∘ (extChartAt I' (f p)).symm) (g z)) Ω_p :=
    (hu (f p)).comp_differentiableOn hΩ_p_open hΩ'_open hg_diff hg_maps
  refine ⟨W', hW'_open, hpW', hW'U₀, hcomp_psh.congr fun z hz ↦ ?_⟩
  have hfz_src : f ((extChartAt I p).symm z) ∈ (extChartAt I' (f p)).source := hW₀_sub hz.2.2
  dsimp only [Function.comp_apply, g, writtenInExtChartAt]
  rw [(extChartAt I' (f p)).left_inv hfz_src]

/-- Multivariate convex coordinatewise-monotone composition on complex manifolds. -/
theorem IsManifoldPlurisubharmonicOn.comp_convexOn_monotone_pi
    {ι : Type*} [Finite ι] {u : ι → M → ℝ} {U : Set M} {S : Set (ι → ℝ)}
    {Φ : (ι → ℝ) → ℝ} (hS : Convex ℝ S) (hΦ_cont : ContinuousOn Φ S) (hΦ_conv : ConvexOn ℝ S Φ)
    (hΦ_mono : ∀ x ∈ S, ∀ y ∈ S, (∀ i, x i ≤ y i) → Φ x ≤ Φ y)
    (hu_cont : ∀ i, ContinuousOn (u i) U)
    (hu_psh : ∀ i, IsManifoldPlurisubharmonicOn I (fun z ↦ (u i z : EReal)) U)
    (hmaps : ∀ z ∈ U, (fun i ↦ u i z) ∈ S) :
    ContinuousOn (fun z ↦ Φ (fun i ↦ u i z)) U ∧
      IsManifoldPlurisubharmonicOn I (fun z ↦ (Φ (fun i ↦ u i z) : EReal)) U := by
  have hvec_cont : ContinuousOn (fun z i ↦ u i z) U := continuousOn_pi.2 hu_cont
  refine ⟨hΦ_cont.comp hvec_cont hmaps, fun x ↦ ?_⟩
  have hu_chart_cont : ∀ i, ContinuousOn (fun z ↦ u i ((extChartAt I x).symm z))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := fun i ↦
    (hu_cont i).comp ((continuousOn_extChartAt_symm x).mono inter_subset_left)
      fun _ hz ↦ hz.2
  exact (IsPlurisubharmonicOn.comp_convexOn_monotone_pi hS hΦ_cont hΦ_conv hΦ_mono
    hu_chart_cont (fun i ↦ hu_psh i x) fun _ hz ↦ hmaps _ hz.2).2

private lemma continuousOn_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {U : Set α} (hf : ∀ i, ContinuousOn (f i) U) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s has ih =>
    refine ((hf a).add ih).congr fun z _ ↦ ?_
    rw [Finset.sum_insert has, Pi.add_apply]

/-- Quadratic-sum perturbation on complex manifolds. -/
theorem isManifoldPlurisubharmonicOn_sum_add_mul_sum_sq {ι : Type*} [Fintype ι]
    {u : ι → M → ℝ} {U : Set M} {ε m₀ : ℝ} (hε : 0 < ε) (hm₀ : 0 ≤ 1 + 2 * ε * m₀)
    (hu_cont : ∀ i, ContinuousOn (u i) U)
    (hu_psh : ∀ i, IsManifoldPlurisubharmonicOn I (fun z ↦ (u i z : EReal)) U)
    (hlow : ∀ i, ∀ z ∈ U, m₀ ≤ u i z) :
    ContinuousOn (fun z ↦ (∑ i, u i z) + ε * ∑ i, (u i z) ^ 2) U ∧
      IsManifoldPlurisubharmonicOn I
        (fun z ↦ (((∑ i, u i z) + ε * ∑ i, (u i z) ^ 2 : ℝ) : EReal)) U := by
  have hcont : ContinuousOn (fun z ↦ (∑ i, u i z) + ε * ∑ i, (u i z) ^ 2) U :=
    (continuousOn_finset_sum_aux Finset.univ hu_cont).add
      (continuousOn_const.mul (continuousOn_finset_sum_aux Finset.univ fun i ↦ (hu_cont i).pow 2))
  refine ⟨hcont, fun x ↦ ?_⟩
  have hu_chart_cont : ∀ i, ContinuousOn (fun z ↦ u i ((extChartAt I x).symm z))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := fun i ↦
    (hu_cont i).comp ((continuousOn_extChartAt_symm x).mono inter_subset_left)
      fun _ hz ↦ hz.2
  exact (isPlurisubharmonicOn_sum_add_mul_sum_sq hε hm₀ hu_chart_cont
    (fun i ↦ hu_psh i x) fun i _ hz ↦ hlow i _ hz.2).2

/-- Smooth two-variable regularized maximum of continuous manifold plurisubharmonic functions. -/
theorem IsManifoldPlurisubharmonicOn.regMaxTwo {δ : ℝ} (hδ : 0 < δ) {u₁ u₂ : M → ℝ} {U : Set M}
    (hu₁_cont : ContinuousOn u₁ U) (hu₂_cont : ContinuousOn u₂ U)
    (hu₁_psh : IsManifoldPlurisubharmonicOn I (fun z ↦ (u₁ z : EReal)) U)
    (hu₂_psh : IsManifoldPlurisubharmonicOn I (fun z ↦ (u₂ z : EReal)) U) :
    ContinuousOn (fun z ↦ Complex.regMaxTwo δ (u₁ z, u₂ z)) U ∧
      IsManifoldPlurisubharmonicOn I (fun z ↦ (Complex.regMaxTwo δ (u₁ z, u₂ z) : EReal)) U := by
  have hcont : ContinuousOn (fun z ↦ Complex.regMaxTwo δ (u₁ z, u₂ z)) U :=
    (contDiff_regMaxTwo δ).continuous.comp_continuousOn (hu₁_cont.prodMk hu₂_cont)
  refine ⟨hcont, fun x ↦ ?_⟩
  have h1 : ContinuousOn (fun z ↦ u₁ ((extChartAt I x).symm z))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
    hu₁_cont.comp ((continuousOn_extChartAt_symm x).mono inter_subset_left) fun _ hz ↦ hz.2
  have h2 : ContinuousOn (fun z ↦ u₂ ((extChartAt I x).symm z))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
    hu₂_cont.comp ((continuousOn_extChartAt_symm x).mono inter_subset_left) fun _ hz ↦ hz.2
  exact (IsPlurisubharmonicOn.regMaxTwo hδ h1 h2 (hu₁_psh x) (hu₂_psh x)).2

end ManifoldPsh

/-! ### Maximum principle and Liouville theorem on compact connected complex manifolds -/

section MaximumAndLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Strong maximum principle on connected open subsets of a complex manifold.** -/
theorem IsManifoldPlurisubharmonicOn.eq_of_le_of_isConnected [I.Boundaryless]
    {u : M → EReal} {U : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hu : IsManifoldPlurisubharmonicOn I u U) {z₀ : M} (hz₀ : z₀ ∈ U)
    (hmax : ∀ z ∈ U, u z ≤ u z₀) : ∀ z ∈ U, u z = u z₀ := by
  let S : Set M := {z ∈ U | u z = u z₀}
  let T : Set M := {z ∈ U | u z < u z₀}
  have husc : UpperSemicontinuousOn u U := hu.upperSemicontinuousOn I hU_open
  have hT_open : IsOpen T := by
    obtain ⟨V, hV_open, hV_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 husc (u z₀)
    have heq : T = U ∩ V := by rw [← hV_eq]; rfl
    exact heq ▸ hU_open.inter hV_open
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    have hO : IsOpen ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U) :=
      isOpen_extChartAt_target_inter I p hU_open
    have hp_tgt : extChartAt I p p ∈ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U :=
      ⟨mem_extChartAt_target p,
        by simpa [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hp.1⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hO (extChartAt I p p) hp_tgt
    have hball_conn : IsConnected (ball (extChartAt I p p) r) :=
      (convex_ball _ _).isConnected (nonempty_ball.2 hr_pos)
    have hchart_max : ∀ w ∈ ball (extChartAt I p p) r,
        (u ∘ (extChartAt I p).symm) w ≤ (u ∘ (extChartAt I p).symm) (extChartAt I p p) :=
      fun w hw ↦ by
        simp only [Function.comp_apply, (extChartAt I p).left_inv (mem_extChartAt_source p), hp.2]
        exact hmax _ (hball hw).2
    have hconst := ((hu p).mono hball).eq_of_le_of_isConnected isOpen_ball hball_conn
      (mem_ball_self hr_pos) hchart_max
    let W : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' ball (extChartAt I p p) r
    have hW_open : IsOpen W := isOpen_extChartAt_preimage' p isOpen_ball
    have hpW : p ∈ W := ⟨mem_extChartAt_source p, mem_ball_self hr_pos⟩
    have hW_sub : W ⊆ S := fun y hy ↦ by
      have hy_ball : extChartAt I p y ∈ ball (extChartAt I p p) r := hy.2
      have hy_U : y ∈ U := by
        have hy' : (extChartAt I p).symm (extChartAt I p y) ∈ U := (hball hy_ball).2
        rwa [(extChartAt I p).left_inv hy.1] at hy'
      have hy_eq : u y = u z₀ := by
        have hc := hconst (extChartAt I p y) hy_ball
        simp only [Function.comp_apply, (extChartAt I p).left_inv hy.1,
          (extChartAt I p).left_inv (mem_extChartAt_source p), hp.2] at hc
        exact hc
      exact ⟨hy_U, hy_eq⟩
    exact ⟨W, hW_sub, hW_open, hpW⟩
  have hST_disj : Disjoint S T := disjoint_left.2 fun _ hS hT ↦ hT.2.ne hS.2
  have hU_cov : U ⊆ S ∪ T := fun z hz ↦ by
    rcases (hmax z hz).eq_or_lt with heq | hlt
    · exact .inl ⟨hz, heq⟩
    · exact .inr ⟨hz, hlt⟩
  rcases hU_conn.isPreconnected.subset_or_subset hS_open hT_open hST_disj hU_cov with h | h
  · exact fun z hz ↦ (h hz).2
  · exact absurd ⟨hz₀, rfl⟩ (fun hzS ↦ hST_disj.notMem_of_mem_left hzS (h hz₀))

/-- **Identity principle for the `-∞` locus on a complex manifold.** If `u` is manifold
plurisubharmonic on a connected open set `U ⊆ M` and equals `⊥` on a nonempty open subset `W ⊆ U`,
then `u` is identically `⊥` on `U`. -/
theorem IsManifoldPlurisubharmonicOn.eq_bot_of_eqOn_bot_of_isConnected [I.Boundaryless]
    {u : M → EReal} {U W : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hu : IsManifoldPlurisubharmonicOn I u U) (hW_open : IsOpen W) (hW_sub : W ⊆ U)
    (hW_ne : W.Nonempty) (hbot : ∀ z ∈ W, u z = ⊥) :
    ∀ z ∈ U, u z = ⊥ := by
  let O : Set M := interior {z ∈ U | u z = ⊥}
  have hO_open : IsOpen O := isOpen_interior
  have hO_bot : ∀ z ∈ O, u z = ⊥ := fun _ hz ↦ (interior_subset hz).2
  have hW_sub_O : W ⊆ O := interior_maximal (fun z hz ↦ ⟨hW_sub hz, hbot z hz⟩) hW_open
  have hcl_sub : ∀ w ∈ U, w ∈ closure O → w ∈ O := by
    intro w hwU hw_cl
    have hO_tgt : IsOpen ((extChartAt I w).target ∩ (extChartAt I w).symm ⁻¹' U) :=
      isOpen_extChartAt_target_inter I w hU_open
    have hw_tgt : extChartAt I w w ∈ (extChartAt I w).target ∩ (extChartAt I w).symm ⁻¹' U := by
      refine ⟨mem_extChartAt_target w, ?_⟩
      rw [Set.mem_preimage, (extChartAt I w).left_inv (mem_extChartAt_source w)]
      exact hwU
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hO_tgt (extChartAt I w w) hw_tgt
    let B : Set E := ball (extChartAt I w w) r
    let S_w : Set M := (extChartAt I w).source ∩ extChartAt I w ⁻¹' B
    have hS_w_open : IsOpen S_w := isOpen_extChartAt_preimage' w isOpen_ball
    have hw_Sw : w ∈ S_w := ⟨mem_extChartAt_source w, mem_ball_self hr_pos⟩
    obtain ⟨q, hq_Sw, hq_O⟩ := mem_closure_iff.1 hw_cl S_w hS_w_open hw_Sw
    let B₀ : Set E := (extChartAt I w).target ∩ (extChartAt I w).symm ⁻¹' (S_w ∩ O)
    have hB₀_open : IsOpen B₀ := isOpen_extChartAt_target_inter I w (hS_w_open.inter hO_open)
    have hB₀_sub : B₀ ⊆ B := by
      intro z hz
      have hz' : extChartAt I w ((extChartAt I w).symm z) ∈ B := hz.2.1.2
      rwa [(extChartAt I w).right_inv hz.1] at hz'
    have hB₀_ne : B₀.Nonempty := by
      refine ⟨extChartAt I w q, (extChartAt I w).map_source hq_Sw.1, ?_⟩
      rw [Set.mem_preimage, (extChartAt I w).left_inv hq_Sw.1]
      exact ⟨hq_Sw, hq_O⟩
    have hB₀_bot : ∀ z ∈ B₀, (u ∘ (extChartAt I w).symm) z = ⊥ := fun z hz ↦
      hO_bot _ hz.2.2
    have hball_conn : IsConnected B := (convex_ball _ _).isConnected (nonempty_ball.2 hr_pos)
    have hB_bot := ((hu w).mono hball).eq_bot_of_eqOn_bot_of_isConnected isOpen_ball hball_conn
      hB₀_open hB₀_sub hB₀_ne hB₀_bot
    have hSw_sub : S_w ⊆ {z ∈ U | u z = ⊥} := fun y hy ↦ by
      have hy_B : extChartAt I w y ∈ B := hy.2
      have hy_U : y ∈ U := by
        have hy' : (extChartAt I w).symm (extChartAt I w y) ∈ U := (hball hy_B).2
        rwa [(extChartAt I w).left_inv hy.1] at hy'
      have hy_bot : u y = ⊥ := by
        have hb := hB_bot (extChartAt I w y) hy_B
        rwa [Function.comp_apply, (extChartAt I w).left_inv hy.1] at hb
      exact ⟨hy_U, hy_bot⟩
    exact interior_maximal hSw_sub hS_w_open hw_Sw
  have hUO_open : IsOpen (U \ O) := by
    have hUO_eq : U \ O = U ∩ (closure O)ᶜ := Set.ext fun w ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (hcl_sub w h1 hcl)⟩,
        fun ⟨h1, hcl⟩ ↦ ⟨h1, fun h2 ↦ hcl (subset_closure h2)⟩⟩
    exact hUO_eq ▸ hU_open.inter isClosed_closure.isOpen_compl
  rcases hU_conn.isPreconnected.subset_or_subset hO_open hUO_open disjoint_sdiff_self_right
      (fun x hx ↦ by classical exact if h : x ∈ O then .inl h else .inr ⟨hx, h⟩) with h | h
  · exact fun z hz ↦ hO_bot z (h hz)
  · obtain ⟨z₀, hz₀⟩ := hW_ne
    exact absurd (hW_sub_O hz₀) (h (hW_sub hz₀)).2

/-- **Liouville theorem on compact connected complex manifolds.** Every globally manifold
plurisubharmonic function on a compact preconnected boundaryless complex manifold is constant. -/
theorem IsManifoldPlurisubharmonicOn.eq_const_of_compactSpace_preconnectedSpace
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] {u : M → EReal}
    (hu : IsManifoldPlurisubharmonicOn I u univ) : ∀ x y : M, u x = u y := by
  intro x y
  have husc : UpperSemicontinuousOn u univ := hu.upperSemicontinuousOn I isOpen_univ
  obtain ⟨z₀, _, hmax⟩ := husc.exists_isMaxOn ⟨x, mem_univ x⟩ isCompact_univ
  have hconst := hu.eq_of_le_of_isConnected I isOpen_univ
    ⟨⟨x, mem_univ x⟩, PreconnectedSpace.isPreconnected_univ⟩ (mem_univ z₀)
    (fun z hz ↦ isMaxOn_iff.1 hmax z hz)
  exact (hconst x (mem_univ x)).trans (hconst y (mem_univ y)).symm

/-- **Riemann sphere non-vacuity witness.** Every globally manifold plurisubharmonic function on
the Riemann sphere `OnePoint ℂ` is constant. -/
theorem onePoint_eq_const_of_isManifoldPlurisubharmonicOn {u : OnePoint ℂ → EReal}
    (hu : IsManifoldPlurisubharmonicOn 𝓘(ℂ) u univ) : ∀ x y : OnePoint ℂ, u x = u y := by
  have : PreconnectedSpace (OnePoint ℂ) :=
    (OnePoint.denseRange_coe : DenseRange ((↑) : ℂ → OnePoint ℂ)).preconnectedSpace
      OnePoint.continuous_coe
  exact hu.eq_const_of_compactSpace_preconnectedSpace 𝓘(ℂ)

end MaximumAndLiouville

end Complex
