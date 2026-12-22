module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Germ

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The Étale Space of Holomorphic Function Germs

This module constructs the Poincaré–Volterra étale space `Complex.HolomorphicGermSpace E` of
`ℂ`-valued holomorphic function germs over any complex normed space `E`, equips it with its
Hausdorff étale topology and complex-analytic manifold structure modelled on `E`, proves
holomorphicity of `proj`, `eval`, and holomorphic germ lifts, characterizes open connected
components, and constructs the canonical holomorphic germ map from any complex manifold over a
finite-dimensional complex normed space `E`.

## Main declarations

* `Complex.HolomorphicGermSpace`, `Complex.HolomorphicGermSpace.ext`,
  `Complex.HolomorphicGermSpace.eval`, `Complex.HolomorphicGermSpace.ofAnalyticAt`,
  `Complex.HolomorphicGermSpace.ofAnalyticAt_eq_iff`,
  `Complex.HolomorphicGermSpace.instNontrivial`,
  `Complex.HolomorphicGermSpace.ofAnalyticAt_const_ne`: carrier type, evaluation, germ
  constructor, and nontriviality of fibers.
* `Complex.HolomorphicGermSpace.germSection`, `Complex.HolomorphicGermSpace.germSectionBasis`,
  `Complex.HolomorphicGermSpace.instTopologicalSpace`,
  `Complex.HolomorphicGermSpace.isTopologicalBasis_germSection`,
  `Complex.HolomorphicGermSpace.continuous_proj`, `Complex.HolomorphicGermSpace.instT2Space`:
  étale topology, topological basis, continuity of projection, and Hausdorff separation.
* `Complex.HolomorphicGermSpace.germSectionChart`,
  `Complex.HolomorphicGermSpace.instChartedSpace`,
  `Complex.HolomorphicGermSpace.instIsManifold`,
  `Complex.HolomorphicGermSpace.instLocallyConnectedSpace`: analytic manifold atlas and local
  connectedness.
* `Complex.HolomorphicGermSpace.isLocalHomeomorph_proj`,
  `Complex.HolomorphicGermSpace.hasMFDerivAt_proj`,
  `Complex.HolomorphicGermSpace.mdifferentiable_proj`,
  `Complex.HolomorphicGermSpace.bijective_mfderiv_proj`,
  `Complex.HolomorphicGermSpace.mdifferentiable_eval`: local-biholomorphism and holomorphicity
  properties of `proj` and `eval`.
* `Complex.HolomorphicGermSpace.germLiftOfAnalyticOnNhd`,
  `Complex.HolomorphicGermSpace.continuous_germLiftOfAnalyticOnNhd`,
  `Complex.HolomorphicGermSpace.mdifferentiable_germLiftOfAnalyticOnNhd`: holomorphic germ lift of
  an analytic function on an open subset of `E`.
* `Complex.HolomorphicGermSpace.isOpen_connectedComponent`,
  `Complex.HolomorphicGermSpace.connectedComponentOpen`,
  `Complex.HolomorphicGermSpace.connectedSpace_connectedComponent`,
  `Complex.HolomorphicGermSpace.mdifferentiable_proj_connectedComponent`,
  `Complex.HolomorphicGermSpace.bijective_mfderiv_proj_connectedComponent`,
  `Complex.HolomorphicGermSpace.mdifferentiable_eval_connectedComponent`,
  `Complex.HolomorphicGermSpace.isOpen_range_proj_connectedComponent`: open connected-component
  submanifolds.
* `Complex.HolomorphicGermSpace.canonicalGermMap`,
  `Complex.HolomorphicGermSpace.proj_canonicalGermMap`,
  `Complex.HolomorphicGermSpace.eval_canonicalGermMap`,
  `Complex.HolomorphicGermSpace.continuous_canonicalGermMap`,
  `Complex.HolomorphicGermSpace.mdifferentiable_canonicalGermMap`,
  `Complex.HolomorphicGermSpace.canonicalGermMap_eq_ofAnalyticAt`: canonical holomorphic germ map
  over a finite-dimensional `E`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold

namespace Complex

/-- The Poincaré–Volterra étale space of `ℂ`-valued holomorphic function germs over a complex
normed space `E`. Each point consists of a base point `proj : E` together with a filter germ
`germ : Filter.Germ (𝓝 proj) ℂ` represented by a function analytic at `proj`. -/
structure HolomorphicGermSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The base point in `E` at which the holomorphic germ is centered. -/
  proj : E
  /-- The underlying filter germ at `proj`. -/
  germ : Filter.Germ (𝓝 proj) ℂ
  /-- Witness that `germ` is represented by a function analytic at `proj`. -/
  isAnalytic : ∃ f : E → ℂ, AnalyticAt ℂ f proj ∧ (f : Filter.Germ (𝓝 proj) ℂ) = germ

namespace HolomorphicGermSpace

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Two holomorphic germs are equal if they have the same base point and heterogeneously equal
underlying filter germs. -/
@[ext]
theorem ext {x y : HolomorphicGermSpace E} (hproj : x.proj = y.proj)
    (hgerm : HEq x.germ y.germ) : x = y := by
  cases x; cases y; cases hproj; cases hgerm; rfl

/-- Evaluation of a holomorphic germ at its base point. -/
@[expose] def eval (x : HolomorphicGermSpace E) : ℂ :=
  Filter.Germ.value x.germ

/-- Definitional equation for `Complex.HolomorphicGermSpace.eval`. -/
theorem eval_def (x : HolomorphicGermSpace E) : x.eval = Filter.Germ.value x.germ := rfl

/-- The point of `Complex.HolomorphicGermSpace E` determined by a function `f : E → ℂ` analytic at
a point `z : E`. -/
@[expose] def ofAnalyticAt {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) :
    HolomorphicGermSpace E :=
  ⟨z, (f : Filter.Germ (𝓝 z) ℂ), ⟨f, hf, rfl⟩⟩

/-- Definitional equation for `Complex.HolomorphicGermSpace.ofAnalyticAt`. -/
theorem ofAnalyticAt_def {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) :
    ofAnalyticAt hf = ⟨z, (f : Filter.Germ (𝓝 z) ℂ), ⟨f, hf, rfl⟩⟩ := rfl

@[simp, grind =]
theorem proj_ofAnalyticAt {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) :
    (ofAnalyticAt hf).proj = z := rfl

@[simp, grind =]
theorem germ_ofAnalyticAt {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) :
    (ofAnalyticAt hf).germ = (f : Filter.Germ (𝓝 z) ℂ) := rfl

@[simp, grind =]
theorem eval_ofAnalyticAt {f : E → ℂ} {z : E} (hf : AnalyticAt ℂ f z) :
    (ofAnalyticAt hf).eval = f z := rfl

@[simp, grind =]
theorem ofAnalyticAt_eq_iff {f g : E → ℂ} {z w : E}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g w) :
    ofAnalyticAt hf = ofAnalyticAt hg ↔ z = w ∧ f =ᶠ[𝓝 z] g := by
  constructor
  · intro h
    have hzw : z = w := congrArg proj h
    subst hzw
    injection h with _ hgerm
    exact ⟨rfl, Filter.Germ.coe_eq.mp hgerm⟩
  · rintro ⟨rfl, hfg⟩
    exact ext rfl (heq_of_eq (Filter.Germ.coe_eq.mpr hfg))

/-- Every point of `Complex.HolomorphicGermSpace E` arises from an analytic representative at its
base point. -/
theorem exists_ofAnalyticAt (x : HolomorphicGermSpace E) :
    ∃ (f : E → ℂ) (hf : AnalyticAt ℂ f x.proj), x = ofAnalyticAt hf := by
  obtain ⟨f, hf, hfg⟩ := x.isAnalytic
  exact ⟨f, hf, ext rfl (heq_of_eq hfg.symm)⟩

/-- Every point of `Complex.HolomorphicGermSpace E` is represented by a function analytic on an
open ball centered at its base point. -/
theorem exists_ball_analyticOnNhd (x : HolomorphicGermSpace E) :
    ∃ (r : ℝ) (hr : 0 < r) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f (ball x.proj r)),
      x = ofAnalyticAt (hf x.proj (mem_ball_self hr)) := by
  obtain ⟨f, hf, hxeq⟩ := x.exists_ofAnalyticAt
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  exact ⟨r, hr, f, hfr,
    hxeq.trans ((ofAnalyticAt_eq_iff hf (hfr x.proj (mem_ball_self hr))).2 ⟨rfl, EventuallyEq.rfl⟩)⟩

/-- Distinct constants at the same base point define distinct holomorphic germs. -/
theorem ofAnalyticAt_const_ne (z : E) {a b : ℂ} (hab : a ≠ b) :
    ofAnalyticAt (analyticAt_const (𝕜 := ℂ) (x := z) (v := a)) ≠
      ofAnalyticAt (analyticAt_const (𝕜 := ℂ) (x := z) (v := b)) := by
  intro h
  exact hab (by simpa using congrArg eval h)

/-- `Complex.HolomorphicGermSpace E` has at least two distinct germs over `0 : E`. -/
instance instNontrivial : Nontrivial (HolomorphicGermSpace E) :=
  ⟨⟨ofAnalyticAt (analyticAt_const (𝕜 := ℂ) (x := (0 : E)) (v := (0 : ℂ))),
    ofAnalyticAt (analyticAt_const (𝕜 := ℂ) (x := (0 : E)) (v := (1 : ℂ))),
    ofAnalyticAt_const_ne (0 : E) zero_ne_one⟩⟩

end Basic

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The basic étale germ section over `V ⊆ E` determined by a function `f : E → ℂ` analytic on
`V`: the set of all germs `ofAnalyticAt (hf z hz)` for `z ∈ V`. -/
@[expose] def germSection (V : Set E) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f V) :
    Set (HolomorphicGermSpace E) :=
  {x | ∃ hz : x.proj ∈ V, x = ofAnalyticAt (hf x.proj hz)}

/-- Definitional characterization of `Complex.HolomorphicGermSpace.germSection`. -/
theorem germSection_def (V : Set E) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f V) :
    germSection V f hf = {x | ∃ hz : x.proj ∈ V, x = ofAnalyticAt (hf x.proj hz)} := rfl

@[simp, grind =]
theorem mem_germSection_iff {V : Set E} {f : E → ℂ} {hf : AnalyticOnNhd ℂ f V}
    {x : HolomorphicGermSpace E} :
    x ∈ germSection V f hf ↔ ∃ hz : x.proj ∈ V, x = ofAnalyticAt (hf x.proj hz) := Iff.rfl

/-- The germ of `f` at a point `z ∈ V` belongs to the germ section of `f` over `V`. -/
theorem ofAnalyticAt_mem_germSection {V : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f V)
    {z : E} (hz : z ∈ V) :
    ofAnalyticAt (hf z hz) ∈ germSection V f hf :=
  ⟨hz, rfl⟩

/-- Evaluating a germ in `germSection V f hf` returns `f` at its base point. -/
theorem eval_eq_of_mem_germSection {V : Set E} {f : E → ℂ} {hf : AnalyticOnNhd ℂ f V}
    {x : HolomorphicGermSpace E} (hx : x ∈ germSection V f hf) :
    x.eval = f x.proj := by
  obtain ⟨_, hxeq⟩ := hx
  simpa using congrArg eval hxeq

/-- Shrinking the domain shrinks the germ section. -/
theorem germSection_mono {V W : Set E} (hVW : V ⊆ W) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    germSection V f (hf.mono hVW) ⊆ germSection W f hf := by
  rintro x ⟨hz, hxeq⟩
  exact ⟨hVW hz, hxeq.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl, EventuallyEq.rfl⟩)⟩

/-- Two analytic functions agreeing on an open set `V` determine the same germ section over `V`. -/
theorem germSection_congr {V : Set E} (hV : IsOpen V) {f g : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hg : AnalyticOnNhd ℂ g V) (hfg : EqOn f g V) :
    germSection V f hf = germSection V g hg := by
  ext x
  constructor
  · rintro ⟨hz, hxeq⟩
    exact ⟨hz, hxeq.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl,
      eventuallyEq_of_mem (hV.mem_nhds hz) hfg⟩)⟩
  · rintro ⟨hz, hxeq⟩
    exact ⟨hz, hxeq.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl,
      eventuallyEq_of_mem (hV.mem_nhds hz) hfg.symm⟩)⟩

/-- The projection `proj` is injective on every germ section. -/
theorem proj_injOn_germSection {V : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f V) :
    InjOn proj (germSection V f hf) := by
  rintro x ⟨hxV, hxeq⟩ y ⟨hyV, hyeq⟩ hxy
  rw [hxeq, hyeq, ofAnalyticAt_eq_iff]
  exact ⟨hxy, EventuallyEq.rfl⟩

/-- The projection maps `germSection V f hf` onto `V`. -/
theorem image_proj_germSection {V : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f V) :
    proj '' germSection V f hf = V := by
  ext z
  constructor
  · rintro ⟨x, ⟨hz, _⟩, rfl⟩
    exact hz
  · intro hz
    exact ⟨ofAnalyticAt (hf z hz), ⟨hz, rfl⟩, rfl⟩

variable (E) in
/-- The collection of all germ sections over open subsets of `E`, forming a basis for the étale
topology on `Complex.HolomorphicGermSpace E`. -/
@[expose] def germSectionBasis : Set (Set (HolomorphicGermSpace E)) :=
  {S | ∃ (V : Set E), IsOpen V ∧ ∃ (f : E → ℂ) (hf : AnalyticOnNhd ℂ f V),
    S = germSection V f hf}

/-- Definitional characterization of `Complex.HolomorphicGermSpace.germSectionBasis`. -/
theorem germSectionBasis_def :
    germSectionBasis E =
      {S | ∃ (V : Set E), IsOpen V ∧ ∃ (f : E → ℂ) (hf : AnalyticOnNhd ℂ f V),
        S = germSection V f hf} := rfl

/-- The étale topology on `Complex.HolomorphicGermSpace E`, generated by all germ sections over
open subsets of `E`. -/
instance instTopologicalSpace : TopologicalSpace (HolomorphicGermSpace E) :=
  TopologicalSpace.generateFrom (germSectionBasis E)

/-- The family of germ sections over open subsets of `E` is a topological basis for the étale
topology on `Complex.HolomorphicGermSpace E`. -/
theorem isTopologicalBasis_germSection :
    TopologicalSpace.IsTopologicalBasis (germSectionBasis E) where
  exists_subset_inter := by
    rintro t₁ ⟨V₁, hV₁, f₁, hf₁, rfl⟩ t₂ ⟨V₂, hV₂, f₂, hf₂, rfl⟩ x ⟨⟨hxV₁, hxeq₁⟩, ⟨hxV₂, hxeq₂⟩⟩
    have hfg : f₁ =ᶠ[𝓝 x.proj] f₂ :=
      ((ofAnalyticAt_eq_iff (hf₁ x.proj hxV₁) (hf₂ x.proj hxV₂)).1
        (hxeq₁.symm.trans hxeq₂)).2
    have hmem : {z | f₁ z = f₂ z} ∩ V₁ ∩ V₂ ∈ 𝓝 x.proj :=
      Filter.inter_mem (Filter.inter_mem hfg (hV₁.mem_nhds hxV₁)) (hV₂.mem_nhds hxV₂)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hballV₁ : ball x.proj r ⊆ V₁ := fun z hz ↦ (hball hz).1.2
    have hballV₂ : ball x.proj r ⊆ V₂ := fun z hz ↦ (hball hz).2
    have hballEq : EqOn f₁ f₂ (ball x.proj r) := fun z hz ↦ (hball hz).1.1
    refine ⟨germSection (ball x.proj r) f₁ (hf₁.mono hballV₁),
      ⟨ball x.proj r, isOpen_ball, f₁, hf₁.mono hballV₁, rfl⟩,
      ⟨mem_ball_self hr, hxeq₁.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl, EventuallyEq.rfl⟩)⟩, ?_⟩
    intro y hy
    refine ⟨germSection_mono hballV₁ hf₁ hy, ?_⟩
    rw [germSection_congr isOpen_ball (hf₁.mono hballV₁) (hf₂.mono hballV₂) hballEq] at hy
    exact germSection_mono hballV₂ hf₂ hy
  sUnion_eq := by
    ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨r, hr, f, hf, hxeq⟩ := x.exists_ball_analyticOnNhd
    exact ⟨germSection (ball x.proj r) f hf,
      ⟨ball x.proj r, isOpen_ball, f, hf, rfl⟩, ⟨mem_ball_self hr, hxeq⟩⟩
  eq_generateFrom := rfl

/-- Every germ section over an open set `V ⊆ E` is open in the étale topology. -/
theorem isOpen_germSection {V : Set E} (hV : IsOpen V) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f V) :
    IsOpen (germSection V f hf) :=
  isTopologicalBasis_germSection.isOpen ⟨V, hV, f, hf, rfl⟩

/-- The base-point projection `proj : HolomorphicGermSpace E → E` is continuous. -/
theorem continuous_proj : Continuous (proj : HolomorphicGermSpace E → E) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨r, hr, f, hf, hxeq⟩ := x.exists_ball_analyticOnNhd
  let δ := min r ε
  have hδ : 0 < δ := lt_min hr hε
  have hsub : ball x.proj δ ⊆ ball x.proj r := ball_subset_ball (min_le_left _ _)
  have hxmem : x ∈ germSection (ball x.proj δ) f (hf.mono hsub) :=
    ⟨mem_ball_self hδ, hxeq.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl, EventuallyEq.rfl⟩)⟩
  filter_upwards [(isOpen_germSection isOpen_ball (hf.mono hsub)).mem_nhds hxmem] with y ⟨hyδ, _⟩
  exact lt_of_lt_of_le (mem_ball.mp hyδ) (min_le_right _ _)

/-- The étale space `Complex.HolomorphicGermSpace E` is Hausdorff: distinct germs over distinct
base points are separated via `proj`, while distinct germs over the same base point are separated
by germ sections on a common convex open ball using the identity theorem for analytic functions. -/
instance instT2Space : T2Space (HolomorphicGermSpace E) where
  t2 x y hxy := by
    by_cases hproj : x.proj = y.proj
    · obtain ⟨r₁, hr₁, f₁, hf₁, hxeq⟩ := x.exists_ball_analyticOnNhd
      obtain ⟨r₂, hr₂, f₂, hf₂, hyeq⟩ := y.exists_ball_analyticOnNhd
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hf₁' : AnalyticOnNhd ℂ f₁ (ball x.proj r) :=
        hf₁.mono (ball_subset_ball (min_le_left _ _))
      have hf₂' : AnalyticOnNhd ℂ f₂ (ball x.proj r) :=
        hf₂.mono (by rw [hproj]; exact ball_subset_ball (min_le_right _ _))
      refine ⟨germSection (ball x.proj r) f₁ hf₁', germSection (ball x.proj r) f₂ hf₂',
        isOpen_germSection isOpen_ball hf₁', isOpen_germSection isOpen_ball hf₂',
        ⟨mem_ball_self hr, hxeq.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl, EventuallyEq.rfl⟩)⟩,
        ⟨hproj.symm ▸ mem_ball_self hr,
          hyeq.trans ((ofAnalyticAt_eq_iff _ _).2 ⟨rfl, EventuallyEq.rfl⟩)⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro w ⟨hw₁, hwxeq₁⟩ ⟨hw₂, hwxeq₂⟩
      have hfgw : f₁ =ᶠ[𝓝 w.proj] f₂ :=
        ((ofAnalyticAt_eq_iff (hf₁' w.proj hw₁) (hf₂' w.proj hw₂)).1
          (hwxeq₁.symm.trans hwxeq₂)).2
      have hEqOn : EqOn f₁ f₂ (ball x.proj r) :=
        hf₁'.eqOn_of_preconnected_of_eventuallyEq hf₂'
          (convex_ball x.proj r).isPreconnected hw₁ hfgw
      apply hxy
      rw [hxeq, hyeq, ofAnalyticAt_eq_iff]
      exact ⟨hproj, eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hEqOn⟩
    · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hproj
      exact ⟨proj ⁻¹' U, proj ⁻¹' V, hU.preimage continuous_proj, hV.preimage continuous_proj,
        hxU, hyV, hUV.preimage proj⟩

/-- Concrete non-membership witness: the constant-`1` germ at `0 : ℂ` does not belong to the
germ section of the zero function on `ℂ`. -/
theorem ofAnalyticAt_one_not_mem_germSection_zero :
    ofAnalyticAt (analyticAt_const (𝕜 := ℂ) (x := (0 : ℂ)) (v := (1 : ℂ))) ∉
      germSection (univ : Set ℂ) (fun _ : ℂ ↦ (0 : ℂ)) analyticOnNhd_const := by
  rintro ⟨_, h⟩
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg eval h)

end Topology

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Local inverse of `proj` associated to a germ section `germSection V f hf`, clamped to the
zero germ outside `V`. -/
noncomputable def germSectionInv {V : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f V) (z : E) :
    HolomorphicGermSpace E := by
  classical
  exact if hz : z ∈ V then ofAnalyticAt (hf z hz)
    else ofAnalyticAt (analyticAt_const (𝕜 := ℂ) (x := z) (v := (0 : ℂ)))

@[simp, grind =]
theorem germSectionInv_of_mem {V : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f V)
    {z : E} (hz : z ∈ V) :
    germSectionInv hf z = ofAnalyticAt (hf z hz) := by
  classical
  simp [germSectionInv, hz]

/-- On an open set `V`, the germ-section inverse `germSectionInv hf` is continuous at every point
of `V`. -/
theorem continuousAt_germSectionInv {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) {z : E} (hz : z ∈ V) :
    ContinuousAt (germSectionInv hf) z := by
  rw [ContinuousAt, germSectionInv_of_mem hf hz]
  refine (isTopologicalBasis_germSection.nhds_hasBasis
    (a := ofAnalyticAt (hf z hz))).tendsto_right_iff.2 ?_
  rintro S ⟨⟨W, hW, g, hg, rfl⟩, ⟨hzW, hfg⟩⟩
  have hfg' : f =ᶠ[𝓝 z] g := ((ofAnalyticAt_eq_iff (hf z hz) (hg z hzW)).1 hfg).2
  have hnhds : {w | f w = g w} ∩ V ∩ W ∈ 𝓝 z :=
    Filter.inter_mem (Filter.inter_mem hfg' (hV.mem_nhds hz)) (hW.mem_nhds hzW)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
  have hwV : w ∈ V := (hball hw).1.2
  have hwW : w ∈ W := (hball hw).2
  rw [germSectionInv_of_mem hf hwV]
  exact ⟨hwW, (ofAnalyticAt_eq_iff (hf w hwV) (hg w hwW)).2
    ⟨rfl, eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ (hball hu).1.1⟩⟩

/-- The canonical open partial homeomorphism identifying a germ section `germSection V f hf` over
an open set `V ⊆ E` with `V` via `proj`. -/
@[expose] noncomputable def germSectionChart {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) : OpenPartialHomeomorph (HolomorphicGermSpace E) E where
  toFun := proj
  invFun := germSectionInv hf
  source := germSection V f hf
  target := V
  map_source' := fun _ ⟨hz, _⟩ ↦ hz
  map_target' := fun z hz ↦ by
    rw [germSectionInv_of_mem hf hz]
    exact ofAnalyticAt_mem_germSection hf hz
  left_inv' := fun x ⟨hz, hxeq⟩ ↦ by
    rw [germSectionInv_of_mem hf hz]
    exact hxeq.symm
  right_inv' := fun z hz ↦ by
    rw [germSectionInv_of_mem hf hz, proj_ofAnalyticAt]
  open_source := isOpen_germSection hV hf
  open_target := hV
  continuousOn_toFun := continuous_proj.continuousOn
  continuousOn_invFun := fun _ hz ↦ (continuousAt_germSectionInv hV hf hz).continuousWithinAt

@[simp, grind =]
theorem germSectionChart_apply {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (x : HolomorphicGermSpace E) :
    germSectionChart hV hf x = x.proj := rfl

@[simp, grind =]
theorem germSectionChart_source {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) :
    (germSectionChart hV hf).source = germSection V f hf := rfl

@[simp, grind =]
theorem germSectionChart_target {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) :
    (germSectionChart hV hf).target = V := rfl

@[simp, grind =]
theorem germSectionChart_symm_apply {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) {z : E} (hz : z ∈ V) :
    (germSectionChart hV hf).symm z = ofAnalyticAt (hf z hz) :=
  germSectionInv_of_mem hf hz

/-- The charted-space structure on `Complex.HolomorphicGermSpace E` modelled on `E`, whose atlas
consists of all germ-section charts `germSectionChart hV hf`. -/
noncomputable instance instChartedSpace : ChartedSpace E (HolomorphicGermSpace E) where
  atlas := {e | ∃ (V : Set E) (hV : IsOpen V) (f : E → ℂ) (hf : AnalyticOnNhd ℂ f V),
    e = germSectionChart hV hf}
  chartAt x := germSectionChart isOpen_ball
    x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose_spec.choose
  mem_chart_source x :=
    ⟨mem_ball_self x.exists_ball_analyticOnNhd.choose_spec.choose,
      x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose_spec.choose_spec⟩
  chart_mem_atlas x :=
    ⟨ball x.proj x.exists_ball_analyticOnNhd.choose, isOpen_ball,
      x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose,
      x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose_spec.choose, rfl⟩

/-- Every germ-section chart belongs to the atlas of `Complex.HolomorphicGermSpace E`. -/
theorem germSectionChart_mem_atlas {V : Set E} (hV : IsOpen V) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f V) :
    germSectionChart hV hf ∈ atlas E (HolomorphicGermSpace E) :=
  ⟨V, hV, f, hf, rfl⟩

@[simp, grind =]
theorem chartAt_apply (x y : HolomorphicGermSpace E) :
    chartAt E x y = y.proj := rfl

/-- The transition map between any two germ-section charts is the identity on its open domain,
making `Complex.HolomorphicGermSpace E` a complex-analytic manifold (`IsManifold 𝓘(ℂ, E) ω`). -/
instance instHasGroupoid :
    HasGroupoid (HolomorphicGermSpace E) (contDiffGroupoid ω 𝓘(ℂ, E)) where
  compatible := by
    rintro e₁ e₂ ⟨V₁, hV₁, f₁, hf₁, rfl⟩ ⟨V₂, hV₂, f₂, hf₂, rfl⟩
    set e := (germSectionChart hV₁ hf₁).symm.trans (germSectionChart hV₂ hf₂)
    refine StructureGroupoid.mem_of_eqOnSource (contDiffGroupoid ω 𝓘(ℂ, E))
      (ofSet_mem_contDiffGroupoid (n := ω) (I := 𝓘(ℂ, E)) e.open_source) ⟨rfl, fun z hz ↦ ?_⟩
    change proj ((germSectionChart hV₁ hf₁).symm z) = z
    rw [germSectionChart_symm_apply hV₁ hf₁ hz.1, proj_ofAnalyticAt]

/-- `Complex.HolomorphicGermSpace E` is a complex-analytic manifold modelled on `𝓘(ℂ, E)`. -/
instance instIsManifold : IsManifold 𝓘(ℂ, E) ω (HolomorphicGermSpace E) :=
  IsManifold.mk' 𝓘(ℂ, E) ω (HolomorphicGermSpace E)

/-- `Complex.HolomorphicGermSpace E` is locally connected, inheriting local connectedness from `E`
via its charts. -/
instance instLocallyConnectedSpace : LocallyConnectedSpace (HolomorphicGermSpace E) := by
  have hlcE : LocallyConnectedSpace E :=
    locallyConnectedSpace_of_connected_bases (fun x r ↦ ball x r) (fun _ r ↦ 0 < r)
      (fun _ ↦ Metric.nhds_basis_ball) (fun x r _ ↦ (convex_ball x r).isPreconnected)
  exact ChartedSpace.locallyConnectedSpace E (HolomorphicGermSpace E)

end Manifold

section HolomorphicMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The base-point projection `proj : HolomorphicGermSpace E → E` is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj : HolomorphicGermSpace E → E) :=
  fun x ↦ ⟨chartAt E x, mem_chart_source E x, rfl⟩

/-- The base-point projection `proj : HolomorphicGermSpace E → E` is an open map. -/
theorem isOpenMap_proj : IsOpenMap (proj : HolomorphicGermSpace E → E) :=
  isLocalHomeomorph_proj.isOpenMap

/-- The manifold derivative of `proj : HolomorphicGermSpace E → E` at every point `x` is the
identity on `E`. -/
theorem hasMFDerivAt_proj (x : HolomorphicGermSpace E) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : HolomorphicGermSpace E → E) x
      (ContinuousLinearMap.id ℂ E) := by
  refine ⟨continuous_proj.continuousAt, ?_⟩
  have hEq : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x proj =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)] id := by
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    change proj ((chartAt E x).symm z) = z
    exact (chartAt E x).right_inv hz
  exact ((hasFDerivAt_id (extChartAt 𝓘(ℂ, E) x x)).congr_of_eventuallyEq hEq).hasFDerivWithinAt

/-- The base-point projection `proj : HolomorphicGermSpace E → E` is holomorphic. -/
theorem mdifferentiable_proj :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : HolomorphicGermSpace E → E) :=
  fun x ↦ (hasMFDerivAt_proj x).mdifferentiableAt

/-- The manifold derivative of `proj` at `x` is the identity continuous linear map on `E`. -/
theorem mfderiv_proj (x : HolomorphicGermSpace E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : HolomorphicGermSpace E → E) x =
      ContinuousLinearMap.id ℂ E :=
  (hasMFDerivAt_proj x).mfderiv

/-- The manifold derivative of `proj` is bijective at every point of `HolomorphicGermSpace E`. -/
theorem bijective_mfderiv_proj (x : HolomorphicGermSpace E) :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (proj : HolomorphicGermSpace E → E) x) := by
  rw [mfderiv_proj]
  exact Function.bijective_id

/-- The evaluation map `eval : HolomorphicGermSpace E → ℂ` is holomorphic. -/
theorem mdifferentiable_eval :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (eval : HolomorphicGermSpace E → ℂ) := by
  intro x
  set r := x.exists_ball_analyticOnNhd.choose
  have hr : 0 < r := x.exists_ball_analyticOnNhd.choose_spec.choose
  set f := x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose
  have hf_on : AnalyticOnNhd ℂ f (ball x.proj r) :=
    x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose_spec.choose
  have hxeq : x = ofAnalyticAt (hf_on x.proj (mem_ball_self hr)) :=
    x.exists_ball_analyticOnNhd.choose_spec.choose_spec.choose_spec.choose_spec
  have hf : AnalyticAt ℂ f x.proj := hf_on x.proj (mem_ball_self hr)
  have hcont : ContinuousAt (eval : HolomorphicGermSpace E → ℂ) x := by
    have hEq : (eval : HolomorphicGermSpace E → ℂ) =ᶠ[𝓝 x] f ∘ proj := by
      filter_upwards [(isOpen_germSection isOpen_ball hf_on).mem_nhds
        ⟨mem_ball_self hr, hxeq⟩] with y hy
      exact eval_eq_of_mem_germSection hy
    exact (hf.continuousAt.comp continuous_proj.continuousAt).congr hEq.symm
  refine ⟨hcont.continuousWithinAt, ?_⟩
  have hEq : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ) x eval =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)] f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    simp only [writtenInExtChartAt, mfld_simps]
    change eval ((germSectionChart isOpen_ball hf_on).symm z) = f z
    rw [germSectionChart_symm_apply isOpen_ball hf_on hz, eval_ofAnalyticAt]
  exact (hf.differentiableAt.congr_of_eventuallyEq hEq).differentiableWithinAt

/-- The evaluation map `eval : HolomorphicGermSpace E → ℂ` is continuous. -/
theorem continuous_eval : Continuous (eval : HolomorphicGermSpace E → ℂ) :=
  mdifferentiable_eval.continuous

/-- The germ lift of an analytic function `f : E → ℂ` on an open subset `U : Opens E`, sending
`z : U` to the germ of `f` at `z`. -/
@[expose] def germLiftOfAnalyticOnNhd (U : TopologicalSpace.Opens E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (z : U) : HolomorphicGermSpace E :=
  ofAnalyticAt (hf z.val z.property)

/-- Definitional equation for `Complex.HolomorphicGermSpace.germLiftOfAnalyticOnNhd`. -/
theorem germLiftOfAnalyticOnNhd_def (U : TopologicalSpace.Opens E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (z : U) :
    germLiftOfAnalyticOnNhd U hf z = ofAnalyticAt (hf z.val z.property) := rfl

@[simp, grind =]
theorem proj_germLiftOfAnalyticOnNhd (U : TopologicalSpace.Opens E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (z : U) :
    (germLiftOfAnalyticOnNhd U hf z).proj = z.val := rfl

@[simp, grind =]
theorem eval_germLiftOfAnalyticOnNhd (U : TopologicalSpace.Opens E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (z : U) :
    (germLiftOfAnalyticOnNhd U hf z).eval = f z.val := rfl

/-- The germ lift `germLiftOfAnalyticOnNhd U hf : U → HolomorphicGermSpace E` is continuous. -/
theorem continuous_germLiftOfAnalyticOnNhd (U : TopologicalSpace.Opens E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    Continuous (germLiftOfAnalyticOnNhd U hf) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hcomp : ContinuousAt (germSectionInv hf ∘ Subtype.val) z :=
    (continuousAt_germSectionInv U.isOpen hf z.property).comp continuous_subtypeVal.continuousAt
  exact hcomp.congr (Filter.Eventually.of_forall fun w ↦ germSectionInv_of_mem hf w.property)

/-- The germ lift `germLiftOfAnalyticOnNhd U hf : U → HolomorphicGermSpace E` is holomorphic. -/
theorem mdifferentiable_germLiftOfAnalyticOnNhd (U : TopologicalSpace.Opens E) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (germLiftOfAnalyticOnNhd U hf) := by
  intro z
  have hsymm : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (germSectionChart U.isOpen hf).symm z.val :=
    mdifferentiableAt_atlas_symm (germSectionChart_mem_atlas U.isOpen hf) z.property
  have hval : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (Subtype.val : U → E) z :=
    (contMDiff_subtypeVal (I := 𝓘(ℂ, E)) (n := (1 : ℕ∞ω)) (U := U)).mdifferentiable
      one_ne_zero z
  exact (hsymm.comp z hval).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (germSectionChart_symm_apply U.isOpen hf w.property).symm)

end HolomorphicMaps

section ConnectedComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every connected component of `Complex.HolomorphicGermSpace E` is open. -/
theorem isOpen_connectedComponent (x₀ : HolomorphicGermSpace E) :
    IsOpen (connectedComponent x₀) :=
  _root_.isOpen_connectedComponent

/-- The connected component of `x₀` bundled as an open subset of `Complex.HolomorphicGermSpace E`,
inheriting `T2Space`, `ChartedSpace E`, and `IsManifold 𝓘(ℂ, E) ω`. -/
@[expose] def connectedComponentOpen (x₀ : HolomorphicGermSpace E) :
    TopologicalSpace.Opens (HolomorphicGermSpace E) :=
  ⟨connectedComponent x₀, isOpen_connectedComponent x₀⟩

/-- Definitional equation for `Complex.HolomorphicGermSpace.connectedComponentOpen`. -/
theorem connectedComponentOpen_def (x₀ : HolomorphicGermSpace E) :
    connectedComponentOpen x₀ = ⟨connectedComponent x₀, isOpen_connectedComponent x₀⟩ := rfl

@[simp, grind =]
theorem coe_connectedComponentOpen (x₀ : HolomorphicGermSpace E) :
    (connectedComponentOpen x₀ : Set (HolomorphicGermSpace E)) = connectedComponent x₀ := rfl

/-- The subtype `↥(connectedComponent x₀)` is a connected topological space. -/
theorem connectedSpace_connectedComponent (x₀ : HolomorphicGermSpace E) :
    ConnectedSpace ↥(connectedComponent x₀) :=
  Subtype.connectedSpace ⟨⟨x₀, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩

/-- The open connected component `connectedComponentOpen x₀` is a connected topological space. -/
instance instConnectedSpaceConnectedComponentOpen (x₀ : HolomorphicGermSpace E) :
    ConnectedSpace (connectedComponentOpen x₀) :=
  connectedSpace_connectedComponent x₀

/-- The manifold derivative of `proj` restricted to the open connected component
`connectedComponentOpen x₀` is the identity on `E`. -/
theorem hasMFDerivAt_proj_connectedComponent (x₀ : HolomorphicGermSpace E)
    (x : connectedComponentOpen x₀) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : connectedComponentOpen x₀ ↦ y.val.proj) x
      (ContinuousLinearMap.id ℂ E) := by
  refine ⟨(continuous_proj.comp continuous_subtypeVal).continuousAt, ?_⟩
  have hsub := (connectedComponentOpen x₀).chartAt_subtypeVal_symm_eventuallyEq (H := E) (x := x)
  have hproj : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ,
    E) x (fun y : connectedComponentOpen x₀ ↦ y.val.proj)
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)] id := by
    have htarget : (chartAt E x.val).target ∈ 𝓝 (extChartAt 𝓘(ℂ, E) x x) :=
      (chartAt E x.val).open_target.mem_nhds (mem_chart_target E x.val)
    filter_upwards [hsub, htarget] with z hz hzt
    change proj ((chartAt E x).symm z).val = z
    rw [show ((chartAt E x).symm z).val = (chartAt E x.val).symm z from hz.symm]
    exact (chartAt E x.val).right_inv hzt
  exact ((hasFDerivAt_id (extChartAt 𝓘(ℂ, E) x x)).congr_of_eventuallyEq hproj).hasFDerivWithinAt

/-- The restriction of `proj` to the connected component `connectedComponentOpen x₀` is
holomorphic. -/
theorem mdifferentiable_proj_connectedComponent (x₀ : HolomorphicGermSpace E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : connectedComponentOpen x₀ ↦ y.val.proj) :=
  fun x ↦ (hasMFDerivAt_proj_connectedComponent x₀ x).mdifferentiableAt

/-- The manifold derivative of `proj` restricted to `connectedComponentOpen x₀` is the identity
continuous linear map on `E`. -/
theorem mfderiv_proj_connectedComponent (x₀ : HolomorphicGermSpace E)
    (x : connectedComponentOpen x₀) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : connectedComponentOpen x₀ ↦ y.val.proj) x =
      ContinuousLinearMap.id ℂ E :=
  (hasMFDerivAt_proj_connectedComponent x₀ x).mfderiv

/-- The manifold derivative of `proj` restricted to `connectedComponentOpen x₀` is bijective at
every point. -/
theorem bijective_mfderiv_proj_connectedComponent (x₀ : HolomorphicGermSpace E)
    (x : connectedComponentOpen x₀) :
    Function.Bijective
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : connectedComponentOpen x₀ ↦ y.val.proj) x) := by
  rw [mfderiv_proj_connectedComponent]
  exact Function.bijective_id

/-- The restriction of `eval` to the connected component `connectedComponentOpen x₀` is
holomorphic. -/
theorem mdifferentiable_eval_connectedComponent (x₀ : HolomorphicGermSpace E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun y : connectedComponentOpen x₀ ↦ y.val.eval) :=
  mdifferentiable_eval.comp
    ((contMDiff_subtypeVal (I := 𝓘(ℂ, E)) (n := (1 : ℕ∞ω))
      (U := connectedComponentOpen x₀)).mdifferentiable one_ne_zero)

/-- The image of a connected component of `Complex.HolomorphicGermSpace E` under `proj` is an open
subset of `E`. -/
theorem isOpen_range_proj_connectedComponent (x₀ : HolomorphicGermSpace E) :
    IsOpen (Set.range (fun y : ↥(connectedComponent x₀) ↦ y.val.proj)) := by
  rw [Set.range_comp', Subtype.range_coe]
  exact isOpenMap_proj _ (isOpen_connectedComponent x₀)

end ConnectedComponents

section CanonicalGermMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {R : Type*} [TopologicalSpace R] [ChartedSpace E R]

private theorem analyticOnNhd_comp_localInv {V : Set E} (hV : IsOpen V) {η : E → R}
    (hη : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) η V) {φ : R → ℂ}
    (hφ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) φ) :
    AnalyticOnNhd ℂ (φ ∘ η) V :=
  (mdifferentiableOn_iff_differentiableOn.1
    (hφ.comp_mdifferentiableOn hη)).analyticOnNhd_of_finiteDimensional hV

variable {π : R → E} {φ : R → ℂ}
  (hπ_inv : ∀ r : R, ∃ (V : Set E) (η : E → R),
    IsOpen V ∧ π r ∈ V ∧ MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) η V ∧
    η (π r) = r ∧ (∀ z ∈ V, π (η z) = z) ∧ IsOpen (η '' V) ∧
    ∀ y ∈ η '' V, η (π y) = y)
  (hφ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) φ)

/-- Canonical map sending each point `r` of a complex manifold `R` over a finite-dimensional
complex normed space `E` (equipped with local holomorphic inverses of `π : R → E` and a
holomorphic function `φ : R → ℂ`) to the holomorphic germ of `φ ∘ η` at `π r`. -/
noncomputable def canonicalGermMap (r : R) : HolomorphicGermSpace E :=
  let h := hπ_inv r
  let hspec := h.choose_spec.choose_spec
  ofAnalyticAt (analyticOnNhd_comp_localInv hspec.1 hspec.2.2.1 hφ (π r) hspec.2.1)

private theorem canonicalGermMap_eq_of_localInv {V : Set E} (hV : IsOpen V) {η : E → R}
    (hη : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) η V) (hπη : ∀ z ∈ V, π (η z) = z)
    (hηV_open : IsOpen (η '' V)) (hηπ : ∀ y ∈ η '' V, η (π y) = y)
    {y : R} (hy : y ∈ η '' V) :
    canonicalGermMap hπ_inv hφ y =
      ofAnalyticAt (analyticOnNhd_comp_localInv hV hη hφ (π y)
        (by obtain ⟨z, hz, rfl⟩ := hy; rwa [hπη z hz])) := by
  dsimp only [canonicalGermMap]
  set h := hπ_inv y
  set W := h.choose
  set ζ := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  have hζ_y : ζ (π y) = y := hspec.2.2.2.1
  have hζ_cont : ContinuousAt ζ (π y) :=
    hspec.2.2.1.continuousOn.continuousAt (hspec.1.mem_nhds hspec.2.1)
  have hpre : ζ ⁻¹' (η '' V) ∈ 𝓝 (π y) :=
    hζ_cont.preimage_mem_nhds (by rw [hζ_y]; exact hηV_open.mem_nhds hy)
  refine (ofAnalyticAt_eq_iff _ _).2 ⟨rfl, ?_⟩
  filter_upwards [Filter.inter_mem hpre (hspec.1.mem_nhds hspec.2.1)] with z hz
  change φ (ζ z) = φ (η z)
  have hζeq : η z = ζ z := by
    have h1 := hηπ (ζ z) hz.1
    rwa [hspec.2.2.2.2.1 z hz.2] at h1
  rw [hζeq]

@[simp, grind =]
theorem proj_canonicalGermMap (r : R) :
    (canonicalGermMap hπ_inv hφ r).proj = π r := by
  dsimp only [canonicalGermMap]
  exact proj_ofAnalyticAt _

@[simp, grind =]
theorem eval_canonicalGermMap (r : R) :
    (canonicalGermMap hπ_inv hφ r).eval = φ r := by
  dsimp only [canonicalGermMap]
  rw [eval_ofAnalyticAt]
  exact congrArg φ (hπ_inv r).choose_spec.choose_spec.2.2.2.1

/-- If `φ` agrees near `r` with `g ∘ π` for a function `g : E → ℂ` analytic at `π r`, then
`canonicalGermMap hπ_inv hφ r` equals `ofAnalyticAt hg`. -/
theorem canonicalGermMap_eq_ofAnalyticAt {r : R} {g : E → ℂ}
    (hg : AnalyticAt ℂ g (π r)) (hφg : φ =ᶠ[𝓝 r] g ∘ π) :
    canonicalGermMap hπ_inv hφ r = ofAnalyticAt hg := by
  dsimp only [canonicalGermMap]
  set h := hπ_inv r
  set V := h.choose
  set η := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  have hη_r : η (π r) = r := hspec.2.2.2.1
  have hη_cont : ContinuousAt η (π r) :=
    hspec.2.2.1.continuousOn.continuousAt (hspec.1.mem_nhds hspec.2.1)
  have hpull : ∀ᶠ z in 𝓝 (π r), φ (η z) = g (π (η z)) :=
    hη_cont.tendsto.eventually (by rw [hη_r]; exact hφg)
  refine (ofAnalyticAt_eq_iff _ _).2 ⟨rfl, ?_⟩
  filter_upwards [hpull, hspec.1.mem_nhds hspec.2.1] with z hz hzV
  change φ (η z) = g z
  rw [hz, hspec.2.2.2.2.1 z hzV]

/-- The canonical germ map `canonicalGermMap hπ_inv hφ : R → HolomorphicGermSpace E` is
holomorphic whenever `π : R → E` is holomorphic. -/
theorem mdifferentiable_canonicalGermMap
    (hπ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) π) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (canonicalGermMap hπ_inv hφ) := by
  intro r
  obtain ⟨V, η, hV, hπrV, hη_md, hη_r, hπη, hηV_open, hηπ⟩ := hπ_inv r
  have hφη : AnalyticOnNhd ℂ (φ ∘ η) V := analyticOnNhd_comp_localInv hV hη_md hφ
  have hsymm : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (germSectionChart hV hφη).symm (π r) :=
    mdifferentiableAt_atlas_symm (germSectionChart_mem_atlas hV hφη) hπrV
  have hcomp : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) ((germSectionChart hV hφη).symm ∘ π) r :=
    hsymm.comp r (hπ r)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hηV_open.mem_nhds ⟨π r, hπrV, hη_r⟩] with y hy
  have hπyV : π y ∈ V := by obtain ⟨z, hz, rfl⟩ := hy; rwa [hπη z hz]
  rw [canonicalGermMap_eq_of_localInv hπ_inv hφ hV hη_md hπη hηV_open hηπ hy]
  exact (germSectionChart_symm_apply hV hφη hπyV).symm

/-- The canonical germ map `canonicalGermMap hπ_inv hφ : R → HolomorphicGermSpace E` is
continuous whenever `π : R → E` is holomorphic. -/
theorem continuous_canonicalGermMap
    (hπ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) π) :
    Continuous (canonicalGermMap hπ_inv hφ) :=
  (mdifferentiable_canonicalGermMap hπ_inv hφ hπ).continuous

end CanonicalGermMap

end HolomorphicGermSpace

end Complex
