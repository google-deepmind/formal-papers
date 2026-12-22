module

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.Order.SorgenfreyLine

/-!
# Quasicontinuous Maps and Spaces of Pointwise Quasicontinuous Functions

Foundational theory of quasicontinuous maps $Q(X, Y)$ (Kempisty, Neubrunn), semi-open subsets and
semi-continuous maps (Levine), and the function space $Q_p(X, Y)$ of quasicontinuous maps equipped
with the topology of pointwise convergence inherited from the Tychonoff product $X \to Y$.

## Main declarations

* Pointwise and global quasicontinuity and semi-continuity:
  `IsQuasicontinuousAt`, `IsQuasicontinuous`, `IsSemiOpen`, `IsSemiContinuous`,
  `isQuasicontinuous_iff_isSemiContinuous`, `ContinuousAt.isQuasicontinuousAt`,
  `isQuasicontinuous_of_continuous`, `isQuasicontinuous_of_forall_mem_closure_open_const`,
  `isQuasicontinuous_ite_mem_closure_of_isOpen`, `Topology.IsInducing.isQuasicontinuous_iff`,
  `IsQuasicontinuous.comp_isOpenMap`, `isQuasicontinuous_sum_iff`, `isQuasicontinuous_sigma_iff`.
* Bundled quasicontinuous maps:
  `QuasicontinuousMap`, `QuasicontinuousMap.id`, `QuasicontinuousMap.const`,
  `QuasicontinuousMap.compContinuous`, `ContinuousMap.toQuasicontinuousMap`.
* Pointwise quasicontinuous function space $Q_p(X, Y)$:
  `PointwiseQuasicontinuousMap`, `PointwiseQuasicontinuousMap.ofQuasicontinuousMap`,
  `PointwiseQuasicontinuousMap.ofContinuousMap`, `PointwiseQuasicontinuousMap.const`,
  `PointwiseQuasicontinuousMap.instTopologicalSpace`,
  `PointwiseQuasicontinuousMap.isInducing_coeFn`, `PointwiseQuasicontinuousMap.isEmbedding_coeFn`,
  `PointwiseQuasicontinuousMap.continuous_coeFn`,
  `PointwiseQuasicontinuousMap.continuous_eval_const`,
  `PointwiseQuasicontinuousMap.continuous_iff_forall_eval`,
  `PointwiseQuasicontinuousMap.tendsto_iff_forall_eval`.
* Subbasis, cylinder bases, and separation inheritance on $Q_p(X, Y)$:
  `PointwiseQuasicontinuousMap.subbaseSet`, `PointwiseQuasicontinuousMap.isOpen_subbaseSet`,
  `PointwiseQuasicontinuousMap.instTopologicalSpace_eq_generateFrom_subbaseSet`,
  `PointwiseQuasicontinuousMap.cylinder`, `PointwiseQuasicontinuousMap.isOpen_cylinder`,
  `PointwiseQuasicontinuousMap.isTopologicalBasis_cylinder_of_isTopologicalBasis`,
  `PointwiseQuasicontinuousMap.isTopologicalBasis_cylinder_nonempty_of_isTopologicalBasis`,
  `PointwiseQuasicontinuousMap.tupleCylinder`, `PointwiseQuasicontinuousMap.isOpen_tupleCylinder`,
  `PointwiseQuasicontinuousMap.isTopologicalBasis_tupleCylinder_of_isTopologicalBasis`,
  `PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder`,
  `PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder_of_hasBasis`, and instances for `T0Space`,
  `T1Space`, `T2Space`, `RegularSpace`, `CompletelyRegularSpace`, `T35Space`,
  `TotallyDisconnectedSpace`, `TotallySeparatedSpace`.
* Canonical embeddings and homeomorphisms:
  `PointwiseQuasicontinuousMap.constMap`, `PointwiseQuasicontinuousMap.isEmbedding_constMap`,
  `PointwiseQuasicontinuousMap.isClosed_range_constMap`,
  `PointwiseQuasicontinuousMap.ofPointwiseContinuousMap`,
  `PointwiseQuasicontinuousMap.isEmbedding_ofPointwiseContinuousMap`,
  `PointwiseQuasicontinuousMap.discreteHomeomorph`, `PointwiseQuasicontinuousMap.sumHomeomorph`,
  `PointwiseQuasicontinuousMap.sigmaHomeomorph`, `PointwiseQuasicontinuousMap.congrLeft`,
  `PointwiseQuasicontinuousMap.congrRight`.
* Interpolation and separation by quasicontinuous maps:
  `exists_quasicontinuousMap_eq_on_finset`, `exists_quasicontinuousMap_eq_fin`,
  `exists_quasicontinuousMap_eq_of_isCompact_isClosed`,
  `exists_quasicontinuousMap_eq_of_isClosed`.
* Concrete witnesses:
  `isQuasicontinuous_sorgenfreyLine_ofReal`, `not_continuousAt_sorgenfreyLine_ofReal`,
  `not_isQuasicontinuousAt_indicator_singleton_zero`,
  `not_isQuasicontinuous_indicator_singleton_zero`, `isQuasicontinuous_indicator_Ici_zero`,
  `isQuasicontinuous_indicator_Ioi_zero`, `exists_isQuasicontinuous_sub_not_isQuasicontinuous`.

## References

* Mandeep Kumar, Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of
  quasicontinuous functions with the topology of pointwise convergence*, arXiv:2610.33506 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology
open scoped Topology

/-! ### Quasicontinuity, semi-open sets, and semi-continuity -/

section QuasicontinuousDefs

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` is quasicontinuous at `x : X` if for every open neighborhood `U` of `x` and
every open neighborhood `V` of `f x`, there exists a nonempty open set `G ⊆ U` with `G ⊆ f ⁻¹' V`.
-/
def IsQuasicontinuousAt (f : X → Y) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set Y, IsOpen V → f x ∈ V →
    ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ G ⊆ f ⁻¹' V

theorem isQuasicontinuousAt_def (f : X → Y) (x : X) :
    IsQuasicontinuousAt f x =
      (∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ G ⊆ f ⁻¹' V) := rfl

@[simp, grind =] theorem isQuasicontinuousAt_iff {f : X → Y} {x : X} :
    IsQuasicontinuousAt f x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ G ⊆ f ⁻¹' V := Iff.rfl

/-- A map `f : X → Y` is quasicontinuous if it is quasicontinuous at every point of `X`. -/
def IsQuasicontinuous (f : X → Y) : Prop := ∀ x : X, IsQuasicontinuousAt f x

theorem isQuasicontinuous_def (f : X → Y) :
    IsQuasicontinuous f = ∀ x : X, IsQuasicontinuousAt f x := rfl

@[simp, grind =] theorem isQuasicontinuous_iff {f : X → Y} :
    IsQuasicontinuous f ↔ ∀ x : X, IsQuasicontinuousAt f x := Iff.rfl

/-- Pointwise specialization of a globally quasicontinuous map. -/
protected theorem IsQuasicontinuous.isQuasicontinuousAt {f : X → Y} (hf : IsQuasicontinuous f)
    (x : X) : IsQuasicontinuousAt f x := hf x

/-- A subset `A` of a topological space `X` is semi-open (quasi-open) if
`A ⊆ closure (interior A)`. -/
def IsSemiOpen (A : Set X) : Prop := A ⊆ closure (interior A)

theorem isSemiOpen_def (A : Set X) : IsSemiOpen A = (A ⊆ closure (interior A)) := rfl

@[simp, grind =] theorem isSemiOpen_iff {A : Set X} :
    IsSemiOpen A ↔ A ⊆ closure (interior A) := Iff.rfl

/-- A map `f : X → Y` is semi-continuous (in the sense of Levine) if the preimage of every open
subset of `Y` is semi-open in `X`. -/
def IsSemiContinuous (f : X → Y) : Prop := ∀ V : Set Y, IsOpen V → IsSemiOpen (f ⁻¹' V)

theorem isSemiContinuous_def (f : X → Y) :
    IsSemiContinuous f = ∀ V : Set Y, IsOpen V → IsSemiOpen (f ⁻¹' V) := rfl

@[simp, grind =] theorem isSemiContinuous_iff {f : X → Y} :
    IsSemiContinuous f ↔ ∀ V : Set Y, IsOpen V → IsSemiOpen (f ⁻¹' V) := Iff.rfl

/-- A subset `A ⊆ X` is semi-open iff there exists an open set `O` with `O ⊆ A ⊆ closure O`. -/
theorem isSemiOpen_iff_exists_isOpen {A : Set X} :
    IsSemiOpen A ↔ ∃ O : Set X, IsOpen O ∧ O ⊆ A ∧ A ⊆ closure O := by
  rw [isSemiOpen_iff]
  refine ⟨fun hA ↦ ⟨interior A, isOpen_interior, interior_subset, hA⟩, ?_⟩
  rintro ⟨O, hO, hOA, hAc⟩
  exact hAc.trans (closure_mono (interior_maximal hOA hO))

/-- Arbitrary indexed unions of semi-open sets are semi-open. -/
theorem isSemiOpen_iUnion {ι : Sort*} {A : ι → Set X} (hA : ∀ i, IsSemiOpen (A i)) :
    IsSemiOpen (⋃ i, A i) := by
  rw [isSemiOpen_iff, iUnion_subset_iff]
  exact fun i ↦ (isSemiOpen_iff.mp (hA i)).trans (closure_mono (interior_mono (subset_iUnion A i)))

/-- Intersecting a semi-open set with an open set yields a semi-open set. -/
theorem IsSemiOpen.inter_isOpen {A U : Set X} (hA : IsSemiOpen A) (hU : IsOpen U) :
    IsSemiOpen (A ∩ U) := by
  rw [isSemiOpen_iff]
  rintro x ⟨hxA, hxU⟩
  rw [mem_closure_iff]
  intro W hW hxW
  rcases mem_closure_iff.mp (isSemiOpen_iff.mp hA hxA) (W ∩ U) (hW.inter hU) ⟨hxW, hxU⟩ with
    ⟨y, ⟨hyW, hyU⟩, hyInt⟩
  exact ⟨y, hyW, interior_maximal (inter_subset_inter_left U interior_subset)
    (isOpen_interior.inter hU) ⟨hyInt, hyU⟩⟩

/-- Filter-neighborhood characterization of pointwise quasicontinuity. -/
theorem isQuasicontinuousAt_iff_nhds {f : X → Y} {x : X} :
    IsQuasicontinuousAt f x ↔
      ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 (f x), ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ G ⊆ f ⁻¹' V := by
  rw [isQuasicontinuousAt_iff]
  refine ⟨fun hf U hU V hV ↦ ?_,
    fun hf U hUo hxU V hVo hfxV ↦ hf U (hUo.mem_nhds hxU) V (hVo.mem_nhds hfxV)⟩
  rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀o, hxU₀⟩
  rcases mem_nhds_iff.mp hV with ⟨V₀, hV₀V, hV₀o, hfxV₀⟩
  rcases hf U₀ hU₀o hxU₀ V₀ hV₀o hfxV₀ with ⟨G, hGo, hGne, hGU₀, hGV₀⟩
  exact ⟨G, hGo, hGne, hGU₀.trans hU₀U, hGV₀.trans (preimage_mono hV₀V)⟩

/-- Closure-interior characterization of pointwise quasicontinuity. -/
theorem isQuasicontinuousAt_iff_mem_closure_interior {f : X → Y} {x : X} :
    IsQuasicontinuousAt f x ↔
      ∀ V : Set Y, IsOpen V → f x ∈ V → x ∈ closure (interior (f ⁻¹' V)) := by
  rw [isQuasicontinuousAt_iff]
  constructor
  · intro hf V hVo hfxV
    rw [mem_closure_iff]
    intro U hUo hxU
    rcases hf U hUo hxU V hVo hfxV with ⟨G, hGo, ⟨y, hyG⟩, hGU, hGV⟩
    exact ⟨y, hGU hyG, interior_maximal hGV hGo hyG⟩
  · intro hf U hUo hxU V hVo hfxV
    rcases mem_closure_iff.mp (hf V hVo hfxV) U hUo hxU with ⟨y, hyU, hyInt⟩
    exact ⟨U ∩ interior (f ⁻¹' V), hUo.inter isOpen_interior, ⟨y, hyU, hyInt⟩, inter_subset_left,
      inter_subset_right.trans interior_subset⟩

/-- Levine's theorem: a map `f : X → Y` is quasicontinuous if and only if it is semi-continuous. -/
theorem isQuasicontinuous_iff_isSemiContinuous {f : X → Y} :
    IsQuasicontinuous f ↔ IsSemiContinuous f := by
  simp only [isQuasicontinuous_iff, isQuasicontinuousAt_iff_mem_closure_interior,
    isSemiContinuous_iff, isSemiOpen_iff, subset_def, mem_preimage]
  exact ⟨fun h V hV x hx ↦ h x V hV hx, fun h x V hV hx ↦ h V hV x hx⟩

/-- Pointwise quasicontinuity is preserved under agreement on a neighborhood. -/
theorem IsQuasicontinuousAt.congr_nhds {f g : X → Y} {x : X} (hf : IsQuasicontinuousAt f x)
    (hfg : f =ᶠ[𝓝 x] g) : IsQuasicontinuousAt g x := by
  rcases mem_nhds_iff.mp hfg with ⟨W, hWfg, hWo, hxW⟩
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hgxV
  have hfxV : f x ∈ V := by rw [show f x = g x from hWfg hxW]; exact hgxV
  rcases isQuasicontinuousAt_iff.mp hf (U ∩ W) (hUo.inter hWo) ⟨hxU, hxW⟩ V hVo hfxV with
    ⟨G, hGo, hGne, hGUW, hGV⟩
  refine ⟨G, hGo, hGne, hGUW.trans inter_subset_left, fun y hyG ↦ ?_⟩
  change g y ∈ V; rw [← show f y = g y from hWfg (hGUW hyG).2]; exact hGV hyG

/-- Two maps agreeing on a neighborhood of `x` have the same pointwise quasicontinuity at `x`. -/
theorem isQuasicontinuousAt_congr {f g : X → Y} {x : X} (hfg : f =ᶠ[𝓝 x] g) :
    IsQuasicontinuousAt f x ↔ IsQuasicontinuousAt g x :=
  ⟨fun hf ↦ hf.congr_nhds hfg, fun hg ↦ hg.congr_nhds hfg.symm⟩

/-- Every map continuous at `x` is quasicontinuous at `x`. -/
theorem ContinuousAt.isQuasicontinuousAt {f : X → Y} {x : X} (hf : ContinuousAt f x) :
    IsQuasicontinuousAt f x := by
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  rcases mem_nhds_iff.mp (hf (hVo.mem_nhds hfxV)) with ⟨W, hWV, hWo, hxW⟩
  exact ⟨U ∩ W, hUo.inter hWo, ⟨x, hxU, hxW⟩, inter_subset_left, inter_subset_right.trans hWV⟩

/-- Every continuous map is quasicontinuous. -/
theorem isQuasicontinuous_of_continuous {f : X → Y} (hf : Continuous f) : IsQuasicontinuous f :=
  fun _ ↦ hf.continuousAt.isQuasicontinuousAt

/-- Constant maps are quasicontinuous. -/
theorem isQuasicontinuous_const {y : Y} : IsQuasicontinuous (fun _ : X ↦ y) :=
  isQuasicontinuous_of_continuous continuous_const

/-- The identity map on a topological space is quasicontinuous. -/
theorem isQuasicontinuous_id : IsQuasicontinuous (id : X → X) :=
  isQuasicontinuous_of_continuous continuous_id

/-- If `x` lies in the closure of an open set `G` on which `f` takes the constant value `f x`,
then `f` is quasicontinuous at `x`. -/
theorem isQuasicontinuousAt_of_mem_closure_open_const {f : X → Y} {x : X} {G : Set X}
    (hGo : IsOpen G) (hxG : x ∈ closure G) (hconst : ∀ y ∈ G, f y = f x) :
    IsQuasicontinuousAt f x := by
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V _ hfxV
  rcases mem_closure_iff.mp hxG U hUo hxU with ⟨y, hyU, hyG⟩
  refine ⟨U ∩ G, hUo.inter hGo, ⟨y, hyU, hyG⟩, inter_subset_left, fun z hz ↦ ?_⟩
  change f z ∈ V; rwa [hconst z hz.2]

/-- Sufficient condition for global quasicontinuity: if every point `x : X` belongs to the closure
of an open set `G` on which `f` equals `f x`, then `f` is quasicontinuous. -/
theorem isQuasicontinuous_of_forall_mem_closure_open_const {f : X → Y}
    (h : ∀ x : X, ∃ G : Set X, IsOpen G ∧ x ∈ closure G ∧ ∀ y ∈ G, f y = f x) :
    IsQuasicontinuous f :=
  fun x ↦ let ⟨_, hGo, hxG, hc⟩ := h x; isQuasicontinuousAt_of_mem_closure_open_const hGo hxG hc

/-- For any open set `U ⊆ X` and any `y₁, y₂ : Y`, the two-valued function equal to `y₁` on
`closure U` and `y₂` on `(closure U)ᶜ` is quasicontinuous. -/
theorem isQuasicontinuous_ite_mem_closure_of_isOpen {U : Set X} (hU : IsOpen U)
    [DecidablePred (· ∈ closure U)] (y₁ y₂ : Y) :
    IsQuasicontinuous (fun x ↦ if x ∈ closure U then y₁ else y₂) := by
  refine isQuasicontinuous_of_forall_mem_closure_open_const fun x ↦ ?_
  by_cases hx : x ∈ closure U
  · exact ⟨U, hU, hx, fun y hy ↦ by simp [hx, subset_closure hy]⟩
  · exact ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, subset_closure hx,
      fun y hy ↦ by simp [hx, show y ∉ closure U from hy]⟩

/-- Postcomposing a map quasicontinuous at `x` with a map continuous at `f x` yields a map
quasicontinuous at `x`. -/
theorem ContinuousAt.comp_isQuasicontinuousAt {g : Y → Z} {f : X → Y} {x : X}
    (hg : ContinuousAt g (f x)) (hf : IsQuasicontinuousAt f x) :
    IsQuasicontinuousAt (g ∘ f) x := by
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU W hWo hgfxW
  rcases mem_nhds_iff.mp (hg (hWo.mem_nhds hgfxW)) with ⟨V, hVW, hVo, hfxV⟩
  rcases isQuasicontinuousAt_iff.mp hf U hUo hxU V hVo hfxV with ⟨G, hGo, hGne, hGU, hGV⟩
  exact ⟨G, hGo, hGne, hGU, hGV.trans (preimage_mono hVW)⟩

/-- Postcomposing a quasicontinuous map with a continuous map yields a quasicontinuous map. -/
theorem isQuasicontinuous_comp_continuous {g : Y → Z} {f : X → Y} (hg : Continuous g)
    (hf : IsQuasicontinuous f) : IsQuasicontinuous (g ∘ f) :=
  fun x ↦ hg.continuousAt.comp_isQuasicontinuousAt (hf x)

/-- If `ψ : Y → Z` is topologically inducing, then `ψ ∘ f` is quasicontinuous iff `f` is. -/
theorem Topology.IsInducing.isQuasicontinuous_iff {ψ : Y → Z} {f : X → Y} (hψ : IsInducing ψ) :
    IsQuasicontinuous (ψ ∘ f) ↔ IsQuasicontinuous f := by
  refine ⟨fun hψf ↦ ?_, isQuasicontinuous_comp_continuous hψ.continuous⟩
  rw [isQuasicontinuous_iff_isSemiContinuous, isSemiContinuous_iff] at hψf ⊢
  intro V hVo
  rcases hψ.isOpen_iff.mp hVo with ⟨W, hWo, rfl⟩
  exact hψf W hWo

/-- Precomposing a map quasicontinuous at `φ z` with a continuous open map `φ : Z → X` yields a map
quasicontinuous at `z`. -/
theorem IsQuasicontinuousAt.comp_isOpenMap {f : X → Y} {φ : Z → X} {z : Z}
    (hf : IsQuasicontinuousAt f (φ z)) (hφc : Continuous φ) (hφo : IsOpenMap φ) :
    IsQuasicontinuousAt (f ∘ φ) z := by
  rw [isQuasicontinuousAt_iff]
  intro U hUo hzU V hVo hfzV
  rcases isQuasicontinuousAt_iff.mp hf (φ '' U) (hφo U hUo) (mem_image_of_mem φ hzU) V hVo hfzV
    with ⟨G, hGo, ⟨w, hwG⟩, hGU, hGV⟩
  rcases hGU hwG with ⟨u, huU, rfl⟩
  exact ⟨U ∩ φ ⁻¹' G, hUo.inter (hGo.preimage hφc), ⟨u, huU, hwG⟩, inter_subset_left,
    inter_subset_right.trans (preimage_mono hGV)⟩

/-- Precomposing a quasicontinuous map with a continuous open map yields a quasicontinuous map. -/
theorem IsQuasicontinuous.comp_isOpenMap {f : X → Y} {φ : Z → X} (hf : IsQuasicontinuous f)
    (hφc : Continuous φ) (hφo : IsOpenMap φ) : IsQuasicontinuous (f ∘ φ) :=
  fun z ↦ (hf (φ z)).comp_isOpenMap hφc hφo

/-- Precomposing a quasicontinuous map with an open embedding yields a quasicontinuous map. -/
theorem isQuasicontinuous_comp_isOpenEmbedding {f : X → Y} {φ : Z → X}
    (hφ : IsOpenEmbedding φ) (hf : IsQuasicontinuous f) : IsQuasicontinuous (f ∘ φ) :=
  hf.comp_isOpenMap hφ.continuous hφ.isOpenMap

/-- Restricting the domain of a quasicontinuous map to an open subset yields a quasicontinuous map.
-/
theorem IsQuasicontinuous.domRestrict_of_isOpen {f : X → Y} {U : Set X} (hf : IsQuasicontinuous f)
    (hU : IsOpen U) : IsQuasicontinuous (U.domRestrict f) :=
  isQuasicontinuous_comp_isOpenEmbedding hU.isOpenEmbedding_subtypeVal hf

/-- Precomposition by a homeomorphism preserves and reflects quasicontinuity. -/
theorem Homeomorph.isQuasicontinuous_comp_iff (e : Z ≃ₜ X) {f : X → Y} :
    IsQuasicontinuous (f ∘ e) ↔ IsQuasicontinuous f :=
  ⟨fun h ↦ by
     simpa [Function.comp_def] using
       isQuasicontinuous_comp_isOpenEmbedding e.symm.isOpenEmbedding h,
   fun h ↦ isQuasicontinuous_comp_isOpenEmbedding e.isOpenEmbedding h⟩

/-- Postcomposition by a homeomorphism preserves and reflects quasicontinuity. -/
theorem Homeomorph.comp_isQuasicontinuous_iff (e : Y ≃ₜ Z) {f : X → Y} :
    IsQuasicontinuous (e ∘ f) ↔ IsQuasicontinuous f :=
  e.isInducing.isQuasicontinuous_iff

/-- Every map out of a discrete topological space is quasicontinuous. -/
theorem isQuasicontinuous_of_discreteTopology [DiscreteTopology X] (f : X → Y) :
    IsQuasicontinuous f :=
  isQuasicontinuous_of_continuous continuous_of_discreteTopology

end QuasicontinuousDefs

section Coproducts

variable {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]

/-- A map out of a binary disjoint union `X₁ ⊕ X₂` is quasicontinuous iff its restrictions to both
summands are quasicontinuous. -/
theorem isQuasicontinuous_sum_iff {f : X₁ ⊕ X₂ → Y} :
    IsQuasicontinuous f ↔ IsQuasicontinuous (f ∘ Sum.inl) ∧ IsQuasicontinuous (f ∘ Sum.inr) := by
  refine ⟨fun hf ↦ ⟨isQuasicontinuous_comp_isOpenEmbedding IsOpenEmbedding.inl hf,
    isQuasicontinuous_comp_isOpenEmbedding IsOpenEmbedding.inr hf⟩, fun ⟨hf₁, hf₂⟩ x ↦ ?_⟩
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  cases x with
  | inl x₁ =>
    rcases isQuasicontinuousAt_iff.mp (hf₁ x₁) (Sum.inl ⁻¹' U) (hUo.preimage continuous_inl) hxU
      V hVo hfxV with ⟨G₁, hG₁o, hG₁ne, hG₁U, hG₁V⟩
    exact ⟨Sum.inl '' G₁, isOpenMap_inl G₁ hG₁o, hG₁ne.image _, image_subset_iff.mpr hG₁U,
      image_subset_iff.mpr hG₁V⟩
  | inr x₂ =>
    rcases isQuasicontinuousAt_iff.mp (hf₂ x₂) (Sum.inr ⁻¹' U) (hUo.preimage continuous_inr) hxU
      V hVo hfxV with ⟨G₂, hG₂o, hG₂ne, hG₂U, hG₂V⟩
    exact ⟨Sum.inr '' G₂, isOpenMap_inr G₂ hG₂o, hG₂ne.image _, image_subset_iff.mpr hG₂U,
      image_subset_iff.mpr hG₂V⟩

/-- Copairing two quasicontinuous maps yields a quasicontinuous map on `X₁ ⊕ X₂`. -/
theorem IsQuasicontinuous.sumElim {f₁ : X₁ → Y} {f₂ : X₂ → Y} (hf₁ : IsQuasicontinuous f₁)
    (hf₂ : IsQuasicontinuous f₂) : IsQuasicontinuous (Sum.elim f₁ f₂) :=
  isQuasicontinuous_sum_iff.mpr ⟨hf₁, hf₂⟩

/-- A map out of an indexed disjoint union `Σ i, X i` is quasicontinuous iff each slice
`x ↦ f ⟨i, x⟩` is quasicontinuous. -/
theorem isQuasicontinuous_sigma_iff {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {f : (Σ i, X i) → Y} :
    IsQuasicontinuous f ↔ ∀ i : ι, IsQuasicontinuous (fun x : X i ↦ f ⟨i, x⟩) := by
  refine ⟨fun hf i ↦ hf.comp_isOpenMap continuous_sigmaMk isOpenMap_sigmaMk, fun hf ⟨i, x⟩ ↦ ?_⟩
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  rcases isQuasicontinuousAt_iff.mp (hf i x) (Sigma.mk i ⁻¹' U)
    (hUo.preimage continuous_sigmaMk) hxU V hVo hfxV with ⟨G, hGo, hGne, hGU, hGV⟩
  exact ⟨Sigma.mk i '' G, isOpenMap_sigmaMk G hGo, hGne.image _, image_subset_iff.mpr hGU,
    image_subset_iff.mpr hGV⟩

end Coproducts

/-! ### Bundled quasicontinuous maps $Q(X, Y)$ -/

/-- Bundled quasicontinuous map from `X` to `Y`, classically denoted $Q(X, Y)$. -/
structure QuasicontinuousMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- Proof that the underlying function is quasicontinuous. -/
  quasicontinuous_toFun : IsQuasicontinuous toFun

namespace QuasicontinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Coercion of a bundled `QuasicontinuousMap` to a function `X → Y`. -/
instance instFunLike : FunLike (QuasicontinuousMap X Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every bundled `QuasicontinuousMap` is quasicontinuous. -/
protected theorem isQuasicontinuous (f : QuasicontinuousMap X Y) : IsQuasicontinuous f :=
  f.quasicontinuous_toFun

/-- Pointwise quasicontinuity of a bundled `QuasicontinuousMap`. -/
protected theorem isQuasicontinuousAt (f : QuasicontinuousMap X Y) (x : X) :
    IsQuasicontinuousAt f x := f.quasicontinuous_toFun x

/-- Two bundled quasicontinuous maps are equal if they agree at every point. -/
@[ext] theorem ext {f g : QuasicontinuousMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem toFun_eq_coe (f : QuasicontinuousMap X Y) : f.toFun = ⇑f := rfl

@[simp, grind =] theorem coe_mk (f : X → Y) (hf : IsQuasicontinuous f) :
    ⇑(⟨f, hf⟩ : QuasicontinuousMap X Y) = f := rfl

@[grind =] theorem mk_apply (f : X → Y) (hf : IsQuasicontinuous f) (x : X) :
    (⟨f, hf⟩ : QuasicontinuousMap X Y) x = f x := rfl

variable (X) in
/-- Identity map as a bundled `QuasicontinuousMap`. -/
protected def id : QuasicontinuousMap X X := ⟨_root_.id, isQuasicontinuous_id⟩

variable (X) in
theorem id_def : QuasicontinuousMap.id X = ⟨_root_.id, isQuasicontinuous_id⟩ := rfl

@[simp, grind =] theorem id_apply (x : X) : QuasicontinuousMap.id X x = x := rfl

variable (X) in
/-- Constant map as a bundled `QuasicontinuousMap`. -/
def const (y : Y) : QuasicontinuousMap X Y := ⟨fun _ ↦ y, isQuasicontinuous_const⟩

variable (X) in
theorem const_def (y : Y) : const X y = ⟨fun _ ↦ y, isQuasicontinuous_const⟩ := rfl

@[simp, grind =] theorem const_apply (y : Y) (x : X) : const X y x = y := rfl

/-- Postcomposing a bundled `QuasicontinuousMap` with a bundled `ContinuousMap`. -/
def compContinuous (g : C(Y, Z)) (f : QuasicontinuousMap X Y) : QuasicontinuousMap X Z :=
  ⟨g ∘ f, isQuasicontinuous_comp_continuous g.continuous f.isQuasicontinuous⟩

theorem compContinuous_def (g : C(Y, Z)) (f : QuasicontinuousMap X Y) :
    f.compContinuous g =
      ⟨g ∘ f, isQuasicontinuous_comp_continuous g.continuous f.isQuasicontinuous⟩ := rfl

@[simp, grind =] theorem compContinuous_apply (g : C(Y, Z)) (f : QuasicontinuousMap X Y) (x : X) :
    f.compContinuous g x = g (f x) := rfl

/-- `QuasicontinuousMap X Y` is inhabited by a constant map when `Y` is inhabited. -/
instance instInhabited [Inhabited Y] : Inhabited (QuasicontinuousMap X Y) := ⟨const X default⟩

/-- `QuasicontinuousMap X Y` is a subsingleton when `Y` is a subsingleton. -/
instance instSubsingletonCod [Subsingleton Y] : Subsingleton (QuasicontinuousMap X Y) :=
  DFunLike.subsingleton_cod

/-- `QuasicontinuousMap X Y` is a subsingleton when `X` is empty. -/
instance instSubsingletonDom [IsEmpty X] : Subsingleton (QuasicontinuousMap X Y) :=
  DFunLike.subsingleton_dom

/-- `QuasicontinuousMap X Y` is nontrivial when `X` is nonempty and `Y` is nontrivial. -/
instance instNontrivial [Nonempty X] [Nontrivial Y] : Nontrivial (QuasicontinuousMap X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne Y
  exact ⟨⟨const X y₁, const X y₂, fun h ↦ hne (DFunLike.congr_fun h x₀)⟩⟩

end QuasicontinuousMap

/-- View a bundled continuous map `C(X, Y)` as a bundled `QuasicontinuousMap X Y`. -/
def ContinuousMap.toQuasicontinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : QuasicontinuousMap X Y :=
  ⟨f, isQuasicontinuous_of_continuous f.continuous⟩

theorem ContinuousMap.toQuasicontinuousMap_def {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    f.toQuasicontinuousMap = ⟨f, isQuasicontinuous_of_continuous f.continuous⟩ := rfl

@[simp, grind =] theorem ContinuousMap.toQuasicontinuousMap_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    f.toQuasicontinuousMap x = f x := rfl

@[simp] theorem ContinuousMap.coe_toQuasicontinuousMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : ⇑f.toQuasicontinuousMap = ⇑f := rfl

/-- `ContinuousMap.toQuasicontinuousMap` is injective. -/
theorem ContinuousMap.toQuasicontinuousMap_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] :
    Injective (ContinuousMap.toQuasicontinuousMap : C(X, Y) → QuasicontinuousMap X Y) :=
  fun _ _ h ↦ ContinuousMap.ext fun x ↦ DFunLike.congr_fun h x

/-! ### Pointwise quasicontinuous function space $Q_p(X, Y)$ -/

/-- The space of quasicontinuous maps `X → Y` equipped with the topology of pointwise convergence
(the subspace topology inherited from the product space `X → Y`), classically denoted $Q_p(X, Y)$.
-/
structure PointwiseQuasicontinuousMap (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying bundled quasicontinuous map `QuasicontinuousMap X Y`. -/
  toQuasicontinuousMap : QuasicontinuousMap X Y

namespace PointwiseQuasicontinuousMap

section Basic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Wrap a bundled `QuasicontinuousMap X Y` as an element of `PointwiseQuasicontinuousMap X Y`. -/
def ofQuasicontinuousMap (f : QuasicontinuousMap X Y) : PointwiseQuasicontinuousMap X Y := ⟨f⟩

theorem ofQuasicontinuousMap_def (f : QuasicontinuousMap X Y) :
    ofQuasicontinuousMap f = ⟨f⟩ := rfl

/-- Wrap a bundled continuous map `C(X, Y)` as an element of `PointwiseQuasicontinuousMap X Y`. -/
def ofContinuousMap (f : C(X, Y)) : PointwiseQuasicontinuousMap X Y :=
  ofQuasicontinuousMap f.toQuasicontinuousMap

theorem ofContinuousMap_def (f : C(X, Y)) :
    ofContinuousMap f = ofQuasicontinuousMap f.toQuasicontinuousMap := rfl

/-- Underlying function coercion for `PointwiseQuasicontinuousMap`. -/
instance instFunLike : FunLike (PointwiseQuasicontinuousMap X Y) X Y where
  coe f := f.toQuasicontinuousMap
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- Every element of `PointwiseQuasicontinuousMap X Y` is quasicontinuous. -/
protected theorem isQuasicontinuous (f : PointwiseQuasicontinuousMap X Y) :
    IsQuasicontinuous f := f.toQuasicontinuousMap.isQuasicontinuous

/-- Pointwise quasicontinuity of an element of `PointwiseQuasicontinuousMap X Y`. -/
protected theorem isQuasicontinuousAt (f : PointwiseQuasicontinuousMap X Y) (x : X) :
    IsQuasicontinuousAt f x := f.toQuasicontinuousMap.isQuasicontinuousAt x

/-- Two elements of `PointwiseQuasicontinuousMap X Y` are equal if they agree pointwise. -/
@[ext] theorem ext {f g : PointwiseQuasicontinuousMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- `toQuasicontinuousMap` is injective. -/
theorem toQuasicontinuousMap_injective :
    Injective (toQuasicontinuousMap : PointwiseQuasicontinuousMap X Y → QuasicontinuousMap X Y) :=
  fun f g h ↦ by cases f; cases g; cases h; rfl

/-- `ofContinuousMap` is injective. -/
theorem ofContinuousMap_injective :
    Injective (ofContinuousMap : C(X, Y) → PointwiseQuasicontinuousMap X Y) :=
  fun _ _ h ↦ ContinuousMap.ext fun x ↦ DFunLike.congr_fun h x

@[simp, grind =] theorem toQuasicontinuousMap_ofQuasicontinuousMap (f : QuasicontinuousMap X Y) :
    (ofQuasicontinuousMap f).toQuasicontinuousMap = f := rfl

@[simp, grind =] theorem ofQuasicontinuousMap_toQuasicontinuousMap
    (f : PointwiseQuasicontinuousMap X Y) : ofQuasicontinuousMap f.toQuasicontinuousMap = f := rfl

@[simp, grind =] theorem toQuasicontinuousMap_ofContinuousMap (f : C(X, Y)) :
    (ofContinuousMap f).toQuasicontinuousMap = f.toQuasicontinuousMap := rfl

@[simp, grind =] theorem mk_apply (f : QuasicontinuousMap X Y) (x : X) :
    (⟨f⟩ : PointwiseQuasicontinuousMap X Y) x = f x := rfl

@[simp, grind =] theorem ofQuasicontinuousMap_apply (f : QuasicontinuousMap X Y) (x : X) :
    ofQuasicontinuousMap f x = f x := rfl

@[simp, grind =] theorem ofContinuousMap_apply (f : C(X, Y)) (x : X) :
    ofContinuousMap f x = f x := rfl

@[simp, grind =] theorem toQuasicontinuousMap_apply (f : PointwiseQuasicontinuousMap X Y) (x : X) :
    f.toQuasicontinuousMap x = f x := rfl

@[simp] theorem coe_toQuasicontinuousMap (f : PointwiseQuasicontinuousMap X Y) :
    ⇑f.toQuasicontinuousMap = ⇑f := rfl

@[simp] theorem coe_ofQuasicontinuousMap (f : QuasicontinuousMap X Y) :
    ⇑(ofQuasicontinuousMap f) = ⇑f := rfl

@[simp] theorem coe_ofContinuousMap (f : C(X, Y)) : ⇑(ofContinuousMap f) = ⇑f := rfl

variable (X) in
/-- Constant map as an element of `PointwiseQuasicontinuousMap X Y`. -/
def const (y : Y) : PointwiseQuasicontinuousMap X Y :=
  ofQuasicontinuousMap (QuasicontinuousMap.const X y)

variable (X) in
theorem const_def (y : Y) : const X y = ofQuasicontinuousMap (QuasicontinuousMap.const X y) := rfl

@[simp, grind =] theorem const_apply (y : Y) (x : X) : const X y x = y := rfl

/-- `PointwiseQuasicontinuousMap X Y` is inhabited by a constant map when `Y` is inhabited. -/
instance instInhabited [Inhabited Y] : Inhabited (PointwiseQuasicontinuousMap X Y) :=
  ⟨const X default⟩

/-- `PointwiseQuasicontinuousMap X Y` is a subsingleton when `Y` is a subsingleton. -/
instance instSubsingletonCod [Subsingleton Y] : Subsingleton (PointwiseQuasicontinuousMap X Y) :=
  DFunLike.subsingleton_cod

/-- `PointwiseQuasicontinuousMap X Y` is a subsingleton when `X` is empty. -/
instance instSubsingletonDom [IsEmpty X] : Subsingleton (PointwiseQuasicontinuousMap X Y) :=
  DFunLike.subsingleton_dom

/-- `PointwiseQuasicontinuousMap X Y` is nontrivial when `X` is nonempty and `Y` is nontrivial. -/
instance instNontrivial [Nonempty X] [Nontrivial Y] :
    Nontrivial (PointwiseQuasicontinuousMap X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne Y
  exact ⟨⟨const X y₁, const X y₂, fun h ↦ hne (DFunLike.congr_fun h x₀)⟩⟩

/-- The topology of pointwise convergence on `PointwiseQuasicontinuousMap X Y`, induced from the
Tychonoff product `X → Y`. -/
instance instTopologicalSpace : TopologicalSpace (PointwiseQuasicontinuousMap X Y) :=
  TopologicalSpace.induced (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y)) inferInstance

/-- The coercion `PointwiseQuasicontinuousMap X Y → (X → Y)` is topologically inducing. -/
theorem isInducing_coeFn :
    IsInducing (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y)) := ⟨rfl⟩

/-- The coercion `PointwiseQuasicontinuousMap X Y → (X → Y)` is a topological embedding. -/
theorem isEmbedding_coeFn :
    IsEmbedding (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y)) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

/-- The coercion `PointwiseQuasicontinuousMap X Y → (X → Y)` is continuous. -/
theorem continuous_coeFn :
    Continuous (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y)) :=
  isInducing_coeFn.continuous

/-- Point evaluation at a fixed point `x : X` is continuous on `PointwiseQuasicontinuousMap X Y`.
-/
@[fun_prop] theorem continuous_eval_const (x : X) :
    Continuous (fun f : PointwiseQuasicontinuousMap X Y ↦ f x) :=
  (continuous_apply x).comp continuous_coeFn

/-- `PointwiseQuasicontinuousMap X Y` has continuous constant-point evaluation. -/
instance instContinuousEvalConst :
    ContinuousEvalConst (PointwiseQuasicontinuousMap X Y) X Y where
  continuous_eval_const := continuous_eval_const

/-- A map into `PointwiseQuasicontinuousMap X Y` is continuous iff all its point evaluations are.
-/
theorem continuous_iff_forall_eval {φ : Z → PointwiseQuasicontinuousMap X Y} :
    Continuous φ ↔ ∀ x : X, Continuous (fun z ↦ φ z x) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]; rfl

/-- Filter convergence in `PointwiseQuasicontinuousMap X Y` is equivalent to pointwise
convergence. -/
theorem tendsto_iff_forall_eval {ι : Type*} {l : Filter ι}
    {f : ι → PointwiseQuasicontinuousMap X Y} {g : PointwiseQuasicontinuousMap X Y} :
    Tendsto f l (𝓝 g) ↔ ∀ x : X, Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

end Basic

/-! ### Pointwise subbasis and basic cylinder API -/

section Cylinders

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointwise subbasic cylinder `[x; U] = {f ∈ Q_p(X, Y) | f x ∈ U}`. -/
def subbaseSet (x : X) (U : Set Y) : Set (PointwiseQuasicontinuousMap X Y) :=
  {f : PointwiseQuasicontinuousMap X Y | f x ∈ U}

theorem subbaseSet_def (x : X) (U : Set Y) :
    subbaseSet (X := X) x U = {f : PointwiseQuasicontinuousMap X Y | f x ∈ U} := rfl

@[simp, grind =] theorem mem_subbaseSet {x : X} {U : Set Y} {f : PointwiseQuasicontinuousMap X Y} :
    f ∈ subbaseSet x U ↔ f x ∈ U := Iff.rfl

@[simp] theorem subbaseSet_univ (x : X) :
    subbaseSet (X := X) x (Set.univ : Set Y) = Set.univ := by ext _; simp

@[simp] theorem subbaseSet_empty (x : X) :
    subbaseSet (X := X) x (∅ : Set Y) = ∅ := by ext _; simp

/-- `subbaseSet` commutes with binary intersections in the target set. -/
theorem subbaseSet_inter (x : X) (U₁ U₂ : Set Y) :
    subbaseSet (X := X) x (U₁ ∩ U₂) = subbaseSet x U₁ ∩ subbaseSet x U₂ := by ext _; simp

/-- Every pointwise subbasic cylinder `[x; U]` with `U` open is open in $Q_p(X, Y)$. -/
theorem isOpen_subbaseSet {x : X} {U : Set Y} (hU : IsOpen U) :
    IsOpen (subbaseSet (X := X) x U) := hU.preimage (continuous_eval_const x)

/-- Every pointwise subbasic cylinder `[x; F]` with `F` closed is closed in $Q_p(X, Y)$. -/
theorem isClosed_subbaseSet {x : X} {F : Set Y} (hF : IsClosed F) :
    IsClosed (subbaseSet (X := X) x F) := hF.preimage (continuous_eval_const x)

/-- The topology on `PointwiseQuasicontinuousMap X Y` is generated by the subbasic cylinders
`[x; U]` with `x : X` and `U ⊆ Y` open. -/
theorem instTopologicalSpace_eq_generateFrom_subbaseSet :
    (inferInstance : TopologicalSpace (PointwiseQuasicontinuousMap X Y)) =
      TopologicalSpace.generateFrom
        {s : Set (PointwiseQuasicontinuousMap X Y) | ∃ x U, IsOpen U ∧ s = subbaseSet x U} := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro s ⟨x, U, hU, rfl⟩
    exact isOpen_subbaseSet hU
  · change TopologicalSpace.generateFrom _ ≤
      TopologicalSpace.induced (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y))
        Pi.topologicalSpace
    rw [Pi.topologicalSpace, induced_iInf]
    refine le_iInf fun x ↦ ?_
    rw [induced_compose]
    rintro s ⟨U, hU, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, U, hU, rfl⟩

/-- Basic cylinder `[x₁, ..., xₙ; V₁, ..., Vₙ]` in $Q_p(X, Y)$ indexed by a list of pairs
`(x, V) : X × Set Y`. -/
def cylinder (l : List (X × Set Y)) : Set (PointwiseQuasicontinuousMap X Y) :=
  {f : PointwiseQuasicontinuousMap X Y | ∀ p ∈ l, f p.1 ∈ p.2}

theorem cylinder_def (l : List (X × Set Y)) :
    cylinder l = {f : PointwiseQuasicontinuousMap X Y | ∀ p ∈ l, f p.1 ∈ p.2} := rfl

@[simp, grind =] theorem mem_cylinder {l : List (X × Set Y)} {f : PointwiseQuasicontinuousMap X Y} :
    f ∈ cylinder l ↔ ∀ p ∈ l, f p.1 ∈ p.2 := Iff.rfl

@[simp] theorem cylinder_nil : cylinder ([] : List (X × Set Y)) = Set.univ := by ext _; simp

@[simp] theorem cylinder_cons (p : X × Set Y) (l : List (X × Set Y)) :
    cylinder (p :: l) = subbaseSet p.1 p.2 ∩ cylinder l := by ext _; simp

/-- Singleton list cylinder agrees with `subbaseSet`. -/
theorem cylinder_singleton (x : X) (U : Set Y) :
    cylinder [(x, U)] = subbaseSet x U := by ext _; simp

/-- Concatenating two constraint lists intersects their cylinders. -/
theorem cylinder_append (l₁ l₂ : List (X × Set Y)) :
    cylinder (l₁ ++ l₂) = cylinder l₁ ∩ cylinder l₂ := by
  ext f
  simp only [mem_cylinder, List.mem_append, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

/-- Expresses `cylinder l` as a bounded intersection of `subbaseSet`s. -/
theorem cylinder_eq_biInter (l : List (X × Set Y)) :
    cylinder l = ⋂ p ∈ l, subbaseSet p.1 p.2 := by ext _; simp

/-- Every basic cylinder whose target constraints are open in `Y` is open in $Q_p(X, Y)$. -/
theorem isOpen_cylinder {l : List (X × Set Y)} (hl : ∀ p ∈ l, IsOpen p.2) :
    IsOpen (cylinder l) := by
  induction l with
  | nil => rw [cylinder_nil]; exact isOpen_univ
  | cons p tl ih =>
    rw [cylinder_cons]
    exact (isOpen_subbaseSet (hl p List.mem_cons_self)).inter
      (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))

/-- For any topological basis `ℬ` on `Y`, the cylinders indexed by `List (X × ↥ℬ)` form a
topological basis on `PointwiseQuasicontinuousMap X Y`. -/
theorem isTopologicalBasis_cylinder_of_isTopologicalBasis {ℬ : Set (Set Y)}
    (hℬ : IsTopologicalBasis ℬ) :
    IsTopologicalBasis
      (Set.range fun l : List (X × ↥ℬ) ↦ cylinder (l.map (Prod.map id Subtype.val))) := by
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩ f hf
    refine ⟨_, ⟨l₁ ++ l₂, rfl⟩, ?_, ?_⟩
    · dsimp only; rw [List.map_append, cylinder_append]; exact hf
    · dsimp only; rw [List.map_append, cylinder_append]
  · ext f
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
    exact ⟨[], by simp⟩
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨l, rfl⟩
    refine isOpen_cylinder fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨⟨_, B⟩, -, rfl⟩
    exact hℬ.isOpen B.property
  · rw [show instTopologicalSpace = _ from
      instTopologicalSpace_eq_generateFrom_subbaseSet (X := X) (Y := Y),
      TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨x, U, hU, rfl⟩
    rw [mem_ofPred_eq, @isOpen_iff_forall_mem_open _
      (TopologicalSpace.generateFrom
        (Set.range fun l : List (X × ↥ℬ) ↦ cylinder (l.map (Prod.map id Subtype.val))))]
    intro f hfx
    rcases hℬ.exists_subset_of_mem_open hfx hU with ⟨B, hBℬ, hfxB, hBU⟩
    exact ⟨cylinder [(x, B)], fun _ hg ↦ hBU (by simpa [cylinder_singleton] using hg),
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨[(x, ⟨B, hBℬ⟩)], rfl⟩,
      by simpa [cylinder_singleton] using hfxB⟩

/-- When `X` is nonempty, for any topological basis `ℬ` on `Y`, the cylinders indexed by nonempty
lists `{l : List (X × ↥ℬ) // l ≠ []}` form a topological basis on
`PointwiseQuasicontinuousMap X Y`. -/
theorem isTopologicalBasis_cylinder_nonempty_of_isTopologicalBasis [Nonempty X]
    {ℬ : Set (Set Y)} (hℬ : IsTopologicalBasis ℬ) :
    IsTopologicalBasis
      (Set.range fun l : {l : List (X × ↥ℬ) // l ≠ []} ↦
        cylinder (l.val.map (Prod.map id Subtype.val))) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨l₁, hl₁⟩, rfl⟩ _ ⟨⟨l₂, _⟩, rfl⟩ f hf
    refine ⟨_, ⟨⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁ l₂⟩, rfl⟩, ?_, ?_⟩
    · dsimp only; rw [List.map_append, cylinder_append]; exact hf
    · dsimp only; rw [List.map_append, cylinder_append]
  · ext f
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
    have hmem : f x₀ ∈ ⋃₀ ℬ := by rw [hℬ.sUnion_eq]; exact mem_univ _
    rcases mem_sUnion.mp hmem with ⟨B, hBℬ, hfx₀⟩
    exact ⟨⟨[(x₀, ⟨B, hBℬ⟩)], List.cons_ne_nil _ _⟩, by simpa [cylinder_singleton] using hfx₀⟩
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨⟨l, _⟩, rfl⟩
    refine isOpen_cylinder fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨⟨_, B⟩, -, rfl⟩
    exact hℬ.isOpen B.property
  · rw [show instTopologicalSpace = _ from
      instTopologicalSpace_eq_generateFrom_subbaseSet (X := X) (Y := Y),
      TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨x, U, hU, rfl⟩
    rw [mem_ofPred_eq, @isOpen_iff_forall_mem_open _
      (TopologicalSpace.generateFrom
        (Set.range fun l : {l : List (X × ↥ℬ) // l ≠ []} ↦
          cylinder (l.val.map (Prod.map id Subtype.val))))]
    intro f hfx
    rcases hℬ.exists_subset_of_mem_open hfx hU with ⟨B, hBℬ, hfxB, hBU⟩
    exact ⟨cylinder [(x, B)], fun _ hg ↦ hBU (by simpa [cylinder_singleton] using hg),
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨[(x, ⟨B, hBℬ⟩)], List.cons_ne_nil _ _⟩, rfl⟩,
      by simpa [cylinder_singleton] using hfxB⟩

/-- The open cylinders `cylinder l` (with all target sets open in `Y`) form a neighborhood basis
at every `f : PointwiseQuasicontinuousMap X Y`. -/
theorem hasBasis_nhds_cylinder (f : PointwiseQuasicontinuousMap X Y) :
    (𝓝 f).HasBasis (fun l : List (X × Set Y) ↦ ∀ p ∈ l, IsOpen p.2 ∧ f p.1 ∈ p.2) cylinder := by
  have hLift : ∀ l : List (X × Set Y), (∀ p ∈ l, IsOpen p.2) →
      ∃ l' : List (X × ↥{V : Set Y | IsOpen V}), l'.map (Prod.map id Subtype.val) = l := by
    intro l
    induction l with
    | nil => exact fun _ ↦ ⟨[], rfl⟩
    | cons p tl ih =>
      intro hl
      rcases ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)) with ⟨tl', htl'⟩
      exact ⟨(p.1, ⟨p.2, hl p List.mem_cons_self⟩) :: tl', congrArg (p :: ·) htl'⟩
  have hBasis := isTopologicalBasis_cylinder_of_isTopologicalBasis
    (X := X) (isTopologicalBasis_opens (α := Y))
  rw [Filter.hasBasis_iff]
  intro S
  rw [hBasis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, hfl, hlS⟩
    refine ⟨l.map (Prod.map id Subtype.val), fun p hp ↦ ?_, hlS⟩
    rcases List.mem_map.mp hp with ⟨⟨x, V⟩, hmem, rfl⟩
    exact ⟨V.property, hfl (x, V.val) (List.mem_map_of_mem hmem)⟩
  · rintro ⟨l, hl, hlS⟩
    rcases hLift l (fun p hp ↦ (hl p hp).1) with ⟨l', hl'⟩
    exact ⟨cylinder l, ⟨l', congrArg cylinder hl'⟩, fun p hp ↦ (hl p hp).2, hlS⟩

/-- Given neighborhood bases `B x` at `f x` in `Y` for each `x : X`, finite cylinders built from
those neighborhood bases form a neighborhood basis at `f` in `PointwiseQuasicontinuousMap X Y`. -/
theorem hasBasis_nhds_cylinder_of_hasBasis {f : PointwiseQuasicontinuousMap X Y}
    {ι : X → Type*} {P : ∀ x, ι x → Prop} {B : ∀ x, ι x → Set Y}
    (hB : ∀ x, (𝓝 (f x)).HasBasis (P x) (B x)) :
    (𝓝 f).HasBasis (fun l : List (Σ x : X, ι x) ↦ ∀ q ∈ l, P q.1 q.2)
      (fun l ↦ cylinder (l.map fun q ↦ (q.1, B q.1 q.2))) := by
  have hSub : ∀ l₀ : List (X × Set Y), (∀ p ∈ l₀, IsOpen p.2 ∧ f p.1 ∈ p.2) →
      ∃ l : List (Σ x : X, ι x), (∀ q ∈ l, P q.1 q.2) ∧
        cylinder (l.map fun q ↦ (q.1, B q.1 q.2)) ⊆ cylinder l₀ := by
    intro l₀
    induction l₀ with
    | nil => exact fun _ ↦ ⟨[], by simp, Subset.rfl⟩
    | cons r tl ih =>
      intro hl₀
      rcases r with ⟨x, V⟩
      have hr := hl₀ (x, V) List.mem_cons_self
      rcases (hB x).mem_iff.mp (hr.1.mem_nhds hr.2) with ⟨i, hiP, hiV⟩
      rcases ih (fun p hp ↦ hl₀ p (List.mem_cons_of_mem _ hp)) with ⟨ltl, hltlP, hltlSub⟩
      refine ⟨⟨x, i⟩ :: ltl, fun q hq ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hqtl
        · exact hiP
        · exact hltlP q hqtl
      · simp only [List.map_cons, cylinder_cons]
        exact inter_subset_inter (fun g hg ↦ hiV hg) hltlSub
  have hMem : ∀ l : List (Σ x : X, ι x), (∀ q ∈ l, P q.1 q.2) →
      cylinder (l.map fun q ↦ (q.1, B q.1 q.2)) ∈ 𝓝 f := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q tl ih =>
      intro hlP
      simp only [List.map_cons, cylinder_cons]
      exact Filter.inter_mem
        ((continuous_eval_const q.1).continuousAt ((hB q.1).mem_of_mem (hlP q List.mem_cons_self)))
        (ih fun r hr ↦ hlP r (List.mem_cons_of_mem q hr))
  rw [Filter.hasBasis_iff]
  intro S
  refine ⟨fun hS ↦ ?_, fun ⟨l, hlP, hlS⟩ ↦ mem_of_superset (hMem l hlP) hlS⟩
  rcases (hasBasis_nhds_cylinder f).mem_iff.mp hS with ⟨l₀, hl₀, hl₀S⟩
  rcases hSub l₀ hl₀ with ⟨l, hlP, hsub⟩
  exact ⟨l, hlP, hsub.trans hl₀S⟩

/-- Basic cylinder `[x₁, ..., xₙ; V₁, ..., Vₙ]` in $Q_p(X, Y)$ indexed by `Fin n`. -/
def tupleCylinder {n : ℕ} (x : Fin n → X) (V : Fin n → Set Y) :
    Set (PointwiseQuasicontinuousMap X Y) :=
  {f : PointwiseQuasicontinuousMap X Y | ∀ i : Fin n, f (x i) ∈ V i}

theorem tupleCylinder_def {n : ℕ} (x : Fin n → X) (V : Fin n → Set Y) :
    tupleCylinder x V = {f : PointwiseQuasicontinuousMap X Y | ∀ i : Fin n, f (x i) ∈ V i} := rfl

@[simp, grind =] theorem mem_tupleCylinder {n : ℕ} {x : Fin n → X} {V : Fin n → Set Y}
    {f : PointwiseQuasicontinuousMap X Y} :
    f ∈ tupleCylinder x V ↔ ∀ i : Fin n, f (x i) ∈ V i := Iff.rfl

/-- Expresses `tupleCylinder x V` as `cylinder (List.ofFn ...)`. -/
theorem tupleCylinder_eq_cylinder_ofFn {n : ℕ} (x : Fin n → X) (V : Fin n → Set Y) :
    tupleCylinder x V = cylinder (List.ofFn fun i ↦ (x i, V i)) := by
  ext f
  simp only [mem_tupleCylinder, mem_cylinder, List.mem_ofFn]
  exact ⟨fun h p hp ↦ by rcases hp with ⟨i, rfl⟩; exact h i, fun h i ↦ h (x i, V i) ⟨i, rfl⟩⟩

/-- Expresses `cylinder l` as a `tupleCylinder` over `Fin l.length`. -/
theorem cylinder_eq_tupleCylinder (l : List (X × Set Y)) :
    cylinder l = tupleCylinder (fun i : Fin l.length ↦ (l.get i).1)
      (fun i : Fin l.length ↦ (l.get i).2) := by
  ext f
  simp only [mem_cylinder, mem_tupleCylinder, List.mem_iff_get]
  exact ⟨fun h i ↦ h (l.get i) ⟨i, rfl⟩, fun h p hp ↦ by rcases hp with ⟨i, rfl⟩; exact h i⟩

/-- Expresses `tupleCylinder x V` as an indexed intersection of `subbaseSet`s. -/
theorem tupleCylinder_eq_iInter {n : ℕ} (x : Fin n → X) (V : Fin n → Set Y) :
    tupleCylinder x V = ⋂ i : Fin n, subbaseSet (x i) (V i) := by ext _; simp

/-- Every `tupleCylinder x V` with open target sets `V i` is open in $Q_p(X, Y)$. -/
theorem isOpen_tupleCylinder {n : ℕ} {x : Fin n → X} {V : Fin n → Set Y}
    (hV : ∀ i, IsOpen (V i)) : IsOpen (tupleCylinder x V) := by
  rw [tupleCylinder_eq_iInter]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_subbaseSet (hV i)

/-- For any topological basis `ℬ` on `Y`, the `tupleCylinder`s with target sets in `ℬ` form a
topological basis on `PointwiseQuasicontinuousMap X Y`. -/
theorem isTopologicalBasis_tupleCylinder_of_isTopologicalBasis {ℬ : Set (Set Y)}
    (hℬ : IsTopologicalBasis ℬ) :
    IsTopologicalBasis
      {s : Set (PointwiseQuasicontinuousMap X Y) |
        ∃ (n : ℕ) (x : Fin n → X) (V : Fin n → Set Y),
          (∀ i, V i ∈ ℬ) ∧ s = tupleCylinder x V} := by
  have hEq : {s : Set (PointwiseQuasicontinuousMap X Y) |
        ∃ (n : ℕ) (x : Fin n → X) (V : Fin n → Set Y),
          (∀ i, V i ∈ ℬ) ∧ s = tupleCylinder x V} =
      Set.range (fun l : List (X × ↥ℬ) ↦ cylinder (l.map (Prod.map id Subtype.val))) := by
    ext s
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨n, x, V, hV, rfl⟩
      exact ⟨List.ofFn fun i ↦ (x i, (⟨V i, hV i⟩ : ↥ℬ)),
        by rw [List.map_ofFn, tupleCylinder_eq_cylinder_ofFn]; rfl⟩
    · rintro ⟨l, rfl⟩
      refine ⟨l.length, fun i ↦ (l.get i).1, fun i ↦ ((l.get i).2 : Set Y),
        fun i ↦ (l.get i).2.property, ?_⟩
      ext f
      simp only [mem_tupleCylinder, mem_cylinder, List.mem_map]
      constructor
      · intro hf i
        exact hf (Prod.map id Subtype.val (l.get i)) ⟨l.get i, List.get_mem l i, rfl⟩
      · intro hf p hp
        rcases hp with ⟨q, hq, rfl⟩
        rcases List.mem_iff_get.mp hq with ⟨i, rfl⟩
        exact hf i
  rw [hEq]
  exact isTopologicalBasis_cylinder_of_isTopologicalBasis hℬ

end Cylinders

/-! ### Separation and disconnectedness instances -/

section Separation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- $Q_p(X, Y)$ is $T_0$ whenever $Y$ is $T_0$. -/
instance instT0Space [T0Space Y] : T0Space (PointwiseQuasicontinuousMap X Y) :=
  isEmbedding_coeFn.t0Space

/-- $Q_p(X, Y)$ is $T_1$ whenever $Y$ is $T_1$. -/
instance instT1Space [T1Space Y] : T1Space (PointwiseQuasicontinuousMap X Y) :=
  isEmbedding_coeFn.t1Space

/-- $Q_p(X, Y)$ is Hausdorff whenever $Y$ is Hausdorff. -/
instance instT2Space [T2Space Y] : T2Space (PointwiseQuasicontinuousMap X Y) :=
  isEmbedding_coeFn.t2Space

/-- $Q_p(X, Y)$ is regular whenever $Y$ is regular. -/
instance instRegularSpace [RegularSpace Y] : RegularSpace (PointwiseQuasicontinuousMap X Y) :=
  isEmbedding_coeFn.regularSpace

/-- $Q_p(X, Y)$ is completely regular whenever $Y$ is completely regular. -/
instance instCompletelyRegularSpace [CompletelyRegularSpace Y] :
    CompletelyRegularSpace (PointwiseQuasicontinuousMap X Y) :=
  isInducing_coeFn.completelyRegularSpace

/-- $Q_p(X, Y)$ is Tychonoff ($T_{3.5}$) whenever $Y$ is Tychonoff. -/
instance instT35Space [T35Space Y] : T35Space (PointwiseQuasicontinuousMap X Y) :=
  isEmbedding_coeFn.t35Space

/-- $Q_p(X, Y)$ is totally disconnected whenever $Y$ is totally disconnected. -/
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace Y] :
    TotallyDisconnectedSpace (PointwiseQuasicontinuousMap X Y) :=
  isEmbedding_coeFn.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- $Q_p(X, Y)$ is totally separated whenever $Y$ is totally separated. -/
instance instTotallySeparatedSpace [TotallySeparatedSpace Y] :
    TotallySeparatedSpace (PointwiseQuasicontinuousMap X Y) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro f g hfg
  have hne : ∃ x : X, f x ≠ g x := by by_contra h; push Not at h; exact hfg (ext h)
  rcases hne with ⟨x, hx⟩
  rcases exists_isClopen_of_totally_separated hx with ⟨U, hU, hfx, hgx⟩
  exact ⟨subbaseSet x U, hU.preimage (continuous_eval_const x), hfx, hgx⟩

end Separation

/-! ### Canonical embeddings and homeomorphisms -/

section EmbeddingsAndHomeomorphisms

variable {X X₁ X₂ X₃ Y Y₁ Y₂ Y₃ : Type*}
variable [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
variable [TopologicalSpace Y] [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y₃]

/-- The constant-function map `Y → PointwiseQuasicontinuousMap X Y`, sending `y` to `const X y`. -/
def constMap (y : Y) : PointwiseQuasicontinuousMap X Y := const X y

theorem constMap_def (y : Y) : (constMap y : PointwiseQuasicontinuousMap X Y) = const X y := rfl

@[simp, grind =] theorem constMap_apply (y : Y) (x : X) :
    (constMap y : PointwiseQuasicontinuousMap X Y) x = y := rfl

/-- `constMap : Y → PointwiseQuasicontinuousMap X Y` is continuous for every `X`. -/
@[fun_prop] theorem continuous_constMap :
    Continuous (constMap : Y → PointwiseQuasicontinuousMap X Y) :=
  continuous_iff_forall_eval.mpr fun _ ↦ continuous_id

/-- When `X` is nonempty, `constMap : Y → PointwiseQuasicontinuousMap X Y` is a topological
embedding. -/
theorem isEmbedding_constMap [Nonempty X] :
    IsEmbedding (constMap : Y → PointwiseQuasicontinuousMap X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hLeft : LeftInverse (fun f : PointwiseQuasicontinuousMap X Y ↦ f x₀) constMap :=
    fun _ ↦ rfl
  exact hLeft.isEmbedding (continuous_eval_const x₀) continuous_constMap

/-- When `Y` is Hausdorff, the range of `constMap` is closed in `PointwiseQuasicontinuousMap X Y`.
-/
theorem isClosed_range_constMap [T2Space Y] :
    IsClosed (Set.range (constMap : Y → PointwiseQuasicontinuousMap X Y)) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hEq : Set.range (constMap : Y → PointwiseQuasicontinuousMap X Y) =
        ⋂ x : X, {f : PointwiseQuasicontinuousMap X Y | f x = f x₀} := by
      ext f
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨_, hy⟩ _ ↦ by rw [← hy]; rfl, fun h ↦ ⟨f x₀, ext fun x ↦ (h x).symm⟩⟩
    rw [hEq]
    exact isClosed_iInter fun x ↦ isClosed_eq (continuous_eval_const x) (continuous_eval_const x₀)
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      have hEq : Set.range (constMap : Y → PointwiseQuasicontinuousMap X Y) = Set.univ := by
        ext f; simp only [mem_range, mem_univ, iff_true]; exact ⟨y₀, ext fun x ↦ hEmpty.elim x⟩
      rw [hEq]; exact isClosed_univ
    · have : IsEmpty Y := not_nonempty_iff.mp hY
      rw [Set.range_eq_empty]; exact isClosed_empty

/-- Canonical inclusion `PointwiseContinuousMap X Y → PointwiseQuasicontinuousMap X Y` realizing
$C_p(X, Y) \subseteq Q_p(X, Y)$. -/
def ofPointwiseContinuousMap (f : PointwiseContinuousMap X Y) :
    PointwiseQuasicontinuousMap X Y :=
  ofContinuousMap f.toContinuousMap

theorem ofPointwiseContinuousMap_def (f : PointwiseContinuousMap X Y) :
    ofPointwiseContinuousMap f = ofContinuousMap f.toContinuousMap := rfl

@[simp, grind =] theorem ofPointwiseContinuousMap_apply (f : PointwiseContinuousMap X Y) (x : X) :
    ofPointwiseContinuousMap f x = f x := rfl

@[simp] theorem coe_ofPointwiseContinuousMap (f : PointwiseContinuousMap X Y) :
    ⇑(ofPointwiseContinuousMap f) = ⇑f := rfl

/-- `ofPointwiseContinuousMap` is injective. -/
theorem ofPointwiseContinuousMap_injective :
    Injective (ofPointwiseContinuousMap :
      PointwiseContinuousMap X Y → PointwiseQuasicontinuousMap X Y) :=
  fun _ _ h ↦ PointwiseContinuousMap.ext fun x ↦ DFunLike.congr_fun h x

/-- `ofPointwiseContinuousMap` is topologically inducing. -/
theorem isInducing_ofPointwiseContinuousMap :
    IsInducing (ofPointwiseContinuousMap :
      PointwiseContinuousMap X Y → PointwiseQuasicontinuousMap X Y) := by
  have hcomp : (DFunLike.coe : PointwiseQuasicontinuousMap X Y → (X → Y)) ∘
      ofPointwiseContinuousMap = (DFunLike.coe : PointwiseContinuousMap X Y → (X → Y)) := rfl
  exact (isInducing_coeFn (X := X) (Y := Y)).of_comp_iff.mp
    (hcomp ▸ PointwiseContinuousMap.isInducing_coeFn)

/-- Canonical topological embedding $C_p(X, Y) \hookrightarrow Q_p(X, Y)$. -/
theorem isEmbedding_ofPointwiseContinuousMap :
    IsEmbedding (ofPointwiseContinuousMap :
      PointwiseContinuousMap X Y → PointwiseQuasicontinuousMap X Y) :=
  ⟨isInducing_ofPointwiseContinuousMap, ofPointwiseContinuousMap_injective⟩

/-- `ofPointwiseContinuousMap` is continuous. -/
@[fun_prop] theorem continuous_ofPointwiseContinuousMap :
    Continuous (ofPointwiseContinuousMap :
      PointwiseContinuousMap X Y → PointwiseQuasicontinuousMap X Y) :=
  isInducing_ofPointwiseContinuousMap.continuous

variable (X Y) in
/-- When `X` carries the discrete topology, `PointwiseQuasicontinuousMap X Y` is homeomorphic to
the full Tychonoff product `X → Y`. -/
def discreteHomeomorph [DiscreteTopology X] :
    PointwiseQuasicontinuousMap X Y ≃ₜ (X → Y) where
  toFun f := f
  invFun g := ofQuasicontinuousMap ⟨g, isQuasicontinuous_of_discreteTopology g⟩
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl
  continuous_toFun := continuous_coeFn
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦ continuous_apply x

@[simp, grind =] theorem discreteHomeomorph_apply [DiscreteTopology X]
    (f : PointwiseQuasicontinuousMap X Y) (x : X) :
    discreteHomeomorph X Y f x = f x := rfl

@[simp, grind =] theorem discreteHomeomorph_symm_apply [DiscreteTopology X] (g : X → Y) (x : X) :
    (discreteHomeomorph X Y).symm g x = g x := rfl

variable (X₁ X₂ Y) in
/-- Canonical homeomorphism `Q_p(X₁ ⊕ X₂, Y) ≃ₜ Q_p(X₁, Y) × Q_p(X₂, Y)` induced by restriction to
summands. -/
def sumHomeomorph :
    PointwiseQuasicontinuousMap (X₁ ⊕ X₂) Y ≃ₜ
      PointwiseQuasicontinuousMap X₁ Y × PointwiseQuasicontinuousMap X₂ Y where
  toFun f :=
    (ofQuasicontinuousMap ⟨f ∘ Sum.inl, (isQuasicontinuous_sum_iff.mp f.isQuasicontinuous).1⟩,
     ofQuasicontinuousMap ⟨f ∘ Sum.inr, (isQuasicontinuous_sum_iff.mp f.isQuasicontinuous).2⟩)
  invFun p :=
    ofQuasicontinuousMap ⟨Sum.elim p.1 p.2, p.1.isQuasicontinuous.sumElim p.2.isQuasicontinuous⟩
  left_inv f := by ext x; cases x <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; ext _ <;> rfl
  continuous_toFun :=
    (continuous_iff_forall_eval.mpr fun x₁ ↦ continuous_eval_const (Sum.inl x₁)).prodMk
      (continuous_iff_forall_eval.mpr fun x₂ ↦ continuous_eval_const (Sum.inr x₂))
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦ by
    cases x with
    | inl x₁ => exact (continuous_eval_const x₁).comp continuous_fst
    | inr x₂ => exact (continuous_eval_const x₂).comp continuous_snd

@[simp, grind =] theorem sumHomeomorph_apply_fst (f : PointwiseQuasicontinuousMap (X₁ ⊕ X₂) Y)
    (x₁ : X₁) : (sumHomeomorph X₁ X₂ Y f).1 x₁ = f (Sum.inl x₁) := rfl

@[simp, grind =] theorem sumHomeomorph_apply_snd (f : PointwiseQuasicontinuousMap (X₁ ⊕ X₂) Y)
    (x₂ : X₂) : (sumHomeomorph X₁ X₂ Y f).2 x₂ = f (Sum.inr x₂) := rfl

@[simp, grind =] theorem sumHomeomorph_symm_apply_inl
    (p : PointwiseQuasicontinuousMap X₁ Y × PointwiseQuasicontinuousMap X₂ Y) (x₁ : X₁) :
    (sumHomeomorph X₁ X₂ Y).symm p (Sum.inl x₁) = p.1 x₁ := rfl

@[simp, grind =] theorem sumHomeomorph_symm_apply_inr
    (p : PointwiseQuasicontinuousMap X₁ Y × PointwiseQuasicontinuousMap X₂ Y) (x₂ : X₂) :
    (sumHomeomorph X₁ X₂ Y).symm p (Sum.inr x₂) = p.2 x₂ := rfl

variable (Y) in
/-- Canonical homeomorphism `Q_p(Σ i, S i, Y) ≃ₜ ∀ i, Q_p(S i, Y)` for an indexed disjoint union.
-/
def sigmaHomeomorph {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)] :
    PointwiseQuasicontinuousMap (Σ i, S i) Y ≃ₜ ∀ i, PointwiseQuasicontinuousMap (S i) Y where
  toFun f i :=
    ofQuasicontinuousMap ⟨fun x ↦ f ⟨i, x⟩, isQuasicontinuous_sigma_iff.mp f.isQuasicontinuous i⟩
  invFun g :=
    ofQuasicontinuousMap ⟨fun p ↦ g p.1 p.2,
      isQuasicontinuous_sigma_iff.mpr fun i ↦ (g i).isQuasicontinuous⟩
  left_inv _ := by ext ⟨_, _⟩; rfl
  right_inv _ := by ext _ _; rfl
  continuous_toFun := continuous_pi fun i ↦
    continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const (⟨i, x⟩ : Σ i, S i)
  continuous_invFun := continuous_iff_forall_eval.mpr fun p ↦
    (continuous_eval_const p.2).comp (continuous_apply p.1)

@[simp, grind =] theorem sigmaHomeomorph_apply {ι : Type*} {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] (f : PointwiseQuasicontinuousMap (Σ i, S i) Y) (i : ι) (x : S i) :
    sigmaHomeomorph Y S f i x = f ⟨i, x⟩ := rfl

@[simp, grind =] theorem sigmaHomeomorph_symm_apply {ι : Type*} {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] (g : ∀ i, PointwiseQuasicontinuousMap (S i) Y) (p : Σ i, S i) :
    (sigmaHomeomorph Y S).symm g p = g p.1 p.2 := rfl

/-- A homeomorphism `e : X₁ ≃ₜ X₂` induces a homeomorphism `Q_p(X₁, Y) ≃ₜ Q_p(X₂, Y)` by
precomposition with `e.symm`. -/
def congrLeft (e : X₁ ≃ₜ X₂) :
    PointwiseQuasicontinuousMap X₁ Y ≃ₜ PointwiseQuasicontinuousMap X₂ Y where
  toFun f :=
    ofQuasicontinuousMap ⟨f ∘ e.symm, e.symm.isQuasicontinuous_comp_iff.mpr f.isQuasicontinuous⟩
  invFun g :=
    ofQuasicontinuousMap ⟨g ∘ e, e.isQuasicontinuous_comp_iff.mpr g.isQuasicontinuous⟩
  left_inv f := by ext x; exact congrArg f (e.symm_apply_apply x)
  right_inv g := by ext y; exact congrArg g (e.apply_symm_apply y)
  continuous_toFun := continuous_iff_forall_eval.mpr fun y ↦ continuous_eval_const (e.symm y)
  continuous_invFun := continuous_iff_forall_eval.mpr fun x ↦ continuous_eval_const (e x)

@[simp, grind =] theorem congrLeft_apply (e : X₁ ≃ₜ X₂) (f : PointwiseQuasicontinuousMap X₁ Y)
    (x₂ : X₂) : congrLeft e f x₂ = f (e.symm x₂) := rfl

@[simp, grind =] theorem congrLeft_symm_apply (e : X₁ ≃ₜ X₂) (g : PointwiseQuasicontinuousMap X₂ Y)
    (x₁ : X₁) : (congrLeft e).symm g x₁ = g (e x₁) := rfl

@[simp] theorem congrLeft_refl :
    congrLeft (Y := Y) (Homeomorph.refl X) = Homeomorph.refl _ := by ext _ _; rfl

@[simp] theorem congrLeft_trans (e₁ : X₁ ≃ₜ X₂) (e₂ : X₂ ≃ₜ X₃) :
    congrLeft (Y := Y) (e₁.trans e₂) = (congrLeft e₁).trans (congrLeft e₂) := by ext _ _; rfl

variable (X) in
/-- A homeomorphism `e : Y₁ ≃ₜ Y₂` induces a homeomorphism `Q_p(X, Y₁) ≃ₜ Q_p(X, Y₂)` by
postcomposition. -/
def congrRight (e : Y₁ ≃ₜ Y₂) :
    PointwiseQuasicontinuousMap X Y₁ ≃ₜ PointwiseQuasicontinuousMap X Y₂ where
  toFun f :=
    ofQuasicontinuousMap ⟨e ∘ f, isQuasicontinuous_comp_continuous e.continuous f.isQuasicontinuous⟩
  invFun g :=
    ofQuasicontinuousMap
      ⟨e.symm ∘ g, isQuasicontinuous_comp_continuous e.symm.continuous g.isQuasicontinuous⟩
  left_inv f := by ext x; exact e.symm_apply_apply (f x)
  right_inv g := by ext x; exact e.apply_symm_apply (g x)
  continuous_toFun :=
    continuous_iff_forall_eval.mpr fun x ↦ e.continuous.comp (continuous_eval_const x)
  continuous_invFun :=
    continuous_iff_forall_eval.mpr fun x ↦ e.symm.continuous.comp (continuous_eval_const x)

@[simp, grind =] theorem congrRight_apply (e : Y₁ ≃ₜ Y₂) (f : PointwiseQuasicontinuousMap X Y₁)
    (x : X) : congrRight X e f x = e (f x) := rfl

@[simp, grind =] theorem congrRight_symm_apply (e : Y₁ ≃ₜ Y₂) (g : PointwiseQuasicontinuousMap X Y₂)
    (x : X) : (congrRight X e).symm g x = e.symm (g x) := rfl

@[simp] theorem congrRight_refl :
    congrRight X (Homeomorph.refl Y) = Homeomorph.refl _ := by ext _ _; rfl

@[simp] theorem congrRight_trans (e₁ : Y₁ ≃ₜ Y₂) (e₂ : Y₂ ≃ₜ Y₃) :
    congrRight X (e₁.trans e₂) = (congrRight X e₁).trans (congrRight X e₂) := by ext _ _; rfl

end EmbeddingsAndHomeomorphisms

end PointwiseQuasicontinuousMap

/-! ### Interpolation and separation by quasicontinuous maps -/

section SeparationByQuasicontinuousMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- On any Hausdorff space `X` and nonempty space `Y`, every function `g : X → Y` can be matched on
any finite subset `F : Finset X` by a bundled `QuasicontinuousMap X Y`. -/
theorem exists_quasicontinuousMap_eq_on_finset [T2Space X] [Nonempty Y] (F : Finset X)
    (g : X → Y) : ∃ f : QuasicontinuousMap X Y, ∀ x ∈ F, f x = g x := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨U, hU, hdisj⟩ := F.finite_toSet.t2_separation
  let fn : X → Y := fun z ↦
    if h₁ : ∃ x ∈ F, z ∈ U x then g h₁.choose
    else if h₂ : ∃ x ∈ F, z ∈ closure (U x) then g h₂.choose
    else y₀
  have hfnU : ∀ {x : X}, x ∈ F → ∀ {w : X}, w ∈ U x → fn w = g x := by
    intro x hx w hw
    have hex : ∃ x' ∈ F, w ∈ U x' := ⟨x, hx, hw⟩
    have hchoose := hex.choose_spec
    have heq : hex.choose = x := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hchoose.1 hx hne) hchoose.2 hw
    simp only [fn, dite_eq_left hex, heq]
  have hq : IsQuasicontinuous fn := by
    refine isQuasicontinuous_of_forall_mem_closure_open_const fun z ↦ ?_
    by_cases h₁ : ∃ x ∈ F, z ∈ U x
    · have hspec := h₁.choose_spec
      refine ⟨U h₁.choose, (hU h₁.choose).2, subset_closure hspec.2, fun w hw ↦ ?_⟩
      rw [hfnU hspec.1 hw]; simp only [fn, dite_eq_left h₁]
    · by_cases h₂ : ∃ x ∈ F, z ∈ closure (U x)
      · have hspec := h₂.choose_spec
        refine ⟨U h₂.choose, (hU h₂.choose).2, hspec.2, fun w hw ↦ ?_⟩
        rw [hfnU hspec.1 hw]; simp only [fn, dite_eq_right h₁, dite_eq_left h₂]
      · refine ⟨(⋃ x ∈ F, closure (U x))ᶜ,
          (F.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl,
          subset_closure (by simpa only [mem_compl_iff, mem_iUnion, exists_prop] using h₂), ?_⟩
        intro w hw
        have hw₂ : ¬ ∃ x ∈ F, w ∈ closure (U x) := by
          simpa only [mem_compl_iff, mem_iUnion, exists_prop] using hw
        have hw₁ : ¬ ∃ x ∈ F, w ∈ U x := fun ⟨x, hxF, hwU⟩ ↦ hw₂ ⟨x, hxF, subset_closure hwU⟩
        simp only [fn, dite_eq_right h₁, dite_eq_right h₂, dite_eq_right hw₁, dite_eq_right hw₂]
  exact ⟨⟨fn, hq⟩, fun x hx ↦ hfnU hx (hU x).1⟩

/-- Indexed `Fin n` version of finite-point interpolation by quasicontinuous maps on a Hausdorff
space: for any injective tuple `x : Fin n → X` and arbitrary values `y : Fin n → Y`, there exists
`f : QuasicontinuousMap X Y` with `f (x i) = y i` for all `i : Fin n`. -/
theorem exists_quasicontinuousMap_eq_fin [T2Space X] [Nonempty Y] {n : ℕ} {x : Fin n → X}
    (hx : Injective x) (y : Fin n → Y) :
    ∃ f : QuasicontinuousMap X Y, ∀ i : Fin n, f (x i) = y i := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let F : Finset X := Finset.univ.image x
  let g : X → Y := fun z ↦ if h : ∃ i : Fin n, x i = z then y h.choose else y₀
  rcases exists_quasicontinuousMap_eq_on_finset F g with ⟨f, hf⟩
  refine ⟨f, fun i ↦ ?_⟩
  rw [hf (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))]
  have hex : ∃ j : Fin n, x j = x i := ⟨i, rfl⟩
  simp only [g, dite_eq_left hex, hx hex.choose_spec]

/-- On any regular space `X`, disjoint compact and closed subsets `K` and `F` can be separated by a
two-valued bundled `QuasicontinuousMap X Y` taking any prescribed values `y₁` on `K` and `y₂` on
`F`. -/
theorem exists_quasicontinuousMap_eq_of_isCompact_isClosed [RegularSpace X] {K F : Set X}
    (hKc : IsCompact K) (hFc : IsClosed F) (hdisj : Disjoint K F) (y₁ y₂ : Y) :
    ∃ f : QuasicontinuousMap X Y, (∀ z ∈ K, f z = y₁) ∧ ∀ z ∈ F, f z = y₂ := by
  classical
  have hnhds : Fᶜ ∈ 𝓝ˢ K := hFc.isOpen_compl.mem_nhdsSet.mpr hdisj.subset_compl_right
  rcases hKc.exists_isOpen_closure_subset hnhds with ⟨U, hUo, hKU, hclUF⟩
  exact ⟨⟨fun z ↦ if z ∈ closure U then y₁ else y₂,
    isQuasicontinuous_ite_mem_closure_of_isOpen hUo y₁ y₂⟩,
    fun z hzK ↦ ite_eq_left (subset_closure (hKU hzK)),
    fun z hzF ↦ ite_eq_right fun hzc ↦ hclUF hzc hzF⟩

/-- On any regular space `X`, any closed subset `F` and point `x ∉ F` can be separated by a
two-valued bundled `QuasicontinuousMap X Y` sending `x` to `y₁` and `F` to `y₂`. -/
theorem exists_quasicontinuousMap_eq_of_isClosed [RegularSpace X] {F : Set X} (hFc : IsClosed F)
    {x : X} (hxF : x ∉ F) (y₁ y₂ : Y) :
    ∃ f : QuasicontinuousMap X Y, f x = y₁ ∧ ∀ z ∈ F, f z = y₂ := by
  rcases exists_quasicontinuousMap_eq_of_isCompact_isClosed isCompact_singleton hFc
    (disjoint_singleton_left.mpr hxF) y₁ y₂ with ⟨f, hfx, hfF⟩
  exact ⟨f, hfx x (mem_singleton x), hfF⟩

end SeparationByQuasicontinuousMaps

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The canonical identity map `SorgenfreyLine.ofReal : ℝ → SorgenfreyLine` from the Euclidean line
to the Sorgenfrey line is quasicontinuous. -/
theorem isQuasicontinuous_sorgenfreyLine_ofReal :
    IsQuasicontinuous SorgenfreyLine.ofReal := by
  intro x
  rw [isQuasicontinuousAt_iff]
  intro U hUo hxU V hVo hfxV
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε, hε, hball⟩
  rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hVo (SorgenfreyLine.ofReal x) hfxV with
    ⟨b, hxb, hIcoV⟩
  have hxb' : x < b.toReal := hxb
  let δ : ℝ := min ε (b.toReal - x)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hxb')
  refine ⟨Set.Ioo x (x + δ), isOpen_Ioo, Set.nonempty_Ioo.mpr (by linarith), ?_, ?_⟩
  · intro y hy
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2, min_le_left ε (b.toReal - x)]
  · intro y hy
    refine hIcoV ⟨SorgenfreyLine.ofReal_le_ofReal.mpr hy.1.le, ?_⟩
    rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal]
    linarith [hy.2, min_le_right ε (b.toReal - x)]

/-- The map `SorgenfreyLine.ofReal : ℝ → SorgenfreyLine` is nowhere continuous: it fails continuity
at every point `x : ℝ`. -/
theorem not_continuousAt_sorgenfreyLine_ofReal (x : ℝ) :
    ¬ ContinuousAt SorgenfreyLine.ofReal x := by
  intro hcont
  have hlt : SorgenfreyLine.ofReal x < SorgenfreyLine.ofReal (x + 1) :=
    SorgenfreyLine.ofReal_lt_ofReal.mpr (by linarith)
  have hnhds : SorgenfreyLine.ofReal ⁻¹'
      Set.Ico (SorgenfreyLine.ofReal x) (SorgenfreyLine.ofReal (x + 1)) ∈ 𝓝 x :=
    hcont ((SorgenfreyLine.isOpen_Ico _ _).mem_nhds (Set.left_mem_Ico.mpr hlt))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  have hmem : x - ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith
  linarith [SorgenfreyLine.ofReal_le_ofReal.mp (hball hmem).1]

/-- The singleton indicator `Set.indicator {(0 : ℝ)} 1 : ℝ → ℝ` is not quasicontinuous at `0`. -/
theorem not_isQuasicontinuousAt_indicator_singleton_zero :
    ¬ IsQuasicontinuousAt (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) 0 := by
  intro hq
  have h0 : Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) 0 ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
    rw [Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    constructor <;> norm_num
  rcases isQuasicontinuousAt_iff.mp hq Set.univ isOpen_univ (Set.mem_univ 0)
    (Set.Ioo (1 / 2 : ℝ) 2) isOpen_Ioo h0 with ⟨G, hGo, ⟨w, hwG⟩, -, hGV⟩
  rcases Metric.isOpen_iff.mp hGo w hwG with ⟨ε, hε, hball⟩
  let z : ℝ := if w = 0 then ε / 2 else w
  have hz0 : z ≠ 0 := by
    by_cases hw0 : w = 0
    · simp only [z, ite_eq_left hw0]; linarith
    · simp only [z, ite_eq_right hw0]; exact hw0
  have hzG : z ∈ G := by
    apply hball
    by_cases hw0 : w = 0
    · simp only [z, ite_eq_left hw0, hw0, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hε)]
      linarith
    · simp only [z, ite_eq_right hw0, Metric.mem_ball_self hε]
  have hmemV : Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) z ∈ Set.Ioo (1 / 2 : ℝ) 2 := hGV hzG
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hz0)] at hmemV
  linarith [hmemV.1]

/-- The singleton indicator `Set.indicator {(0 : ℝ)} 1 : ℝ → ℝ` is not quasicontinuous. -/
theorem not_isQuasicontinuous_indicator_singleton_zero :
    ¬ IsQuasicontinuous (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) :=
  fun hq ↦ not_isQuasicontinuousAt_indicator_singleton_zero (hq 0)

/-- The closed-ray indicator `Set.indicator (Set.Ici 0) 1 : ℝ → ℝ` is quasicontinuous. -/
theorem isQuasicontinuous_indicator_Ici_zero :
    IsQuasicontinuous (Set.indicator (Set.Ici (0 : ℝ)) (1 : ℝ → ℝ)) := by
  classical
  have heq : Set.indicator (Set.Ici (0 : ℝ)) (1 : ℝ → ℝ) =
      fun x : ℝ ↦ if x ∈ closure (Set.Ioi (0 : ℝ)) then (1 : ℝ) else 0 := by
    ext x; rw [closure_Ioi]; by_cases hx : x ∈ Set.Ici (0 : ℝ) <;> simp [hx]
  rw [heq]
  exact isQuasicontinuous_ite_mem_closure_of_isOpen isOpen_Ioi 1 0

/-- The open-ray indicator `Set.indicator (Set.Ioi 0) 1 : ℝ → ℝ` is quasicontinuous. -/
theorem isQuasicontinuous_indicator_Ioi_zero :
    IsQuasicontinuous (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) := by
  classical
  have heq : Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ) =
      fun x : ℝ ↦ if x ∈ closure (Set.Iio (0 : ℝ)) then (0 : ℝ) else 1 := by
    ext x; rw [closure_Iio]
    by_cases hx : x ≤ 0
    · simp [Set.mem_Iic.mpr hx, not_lt.mpr hx]
    · simp [hx, lt_of_not_ge hx]
  rw [heq]
  exact isQuasicontinuous_ite_mem_closure_of_isOpen isOpen_Iio 0 1

/-- Quasicontinuous real-valued functions are not closed under subtraction: there exist two
quasicontinuous functions `ℝ → ℝ` whose pointwise difference is not quasicontinuous. -/
theorem exists_isQuasicontinuous_sub_not_isQuasicontinuous :
    ∃ f g : ℝ → ℝ, IsQuasicontinuous f ∧ IsQuasicontinuous g ∧ ¬ IsQuasicontinuous (f - g) := by
  refine ⟨Set.indicator (Set.Ici (0 : ℝ)) 1, Set.indicator (Set.Ioi (0 : ℝ)) 1,
    isQuasicontinuous_indicator_Ici_zero, isQuasicontinuous_indicator_Ioi_zero, ?_⟩
  have hdiff : Set.indicator (Set.Ici (0 : ℝ)) (1 : ℝ → ℝ) -
      Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ) =
      Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) := by
    ext x; simp only [Pi.sub_apply]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · simp [not_le.mpr hlt, not_lt.mpr hlt.le, ne_of_lt hlt]
    · simp
    · simp [hgt.le, hgt, ne_of_gt hgt]
  rw [hdiff]
  exact not_isQuasicontinuous_indicator_singleton_zero

end Witnesses
