module

public import PaperLib.Analysis.MetricGraph.Laplacian

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Finite Ray Truncations and Multi-Tail Dirichlet Green Functions on Metric Graphs

Finite ray truncations of metric multigraphs with unbounded rays and multi-tail Dirichlet Green
functions on top of `PaperLib.Analysis.MetricGraph.Laplacian`:

1. **Bounded core and finite ray truncations**: `G.boundedCore`, `G.truncateRays R hR` ($\Sigma_R$),
   boundary points `G.truncateBoundary R hR r` and set `G.truncateBoundarySet R hR`, core inclusion
   `G.coreToTruncate R hR`, canonical embedding `G.truncateRaysIncl R hR`, clamping retraction
   `G.truncateRaysRetract R hR` ($q_R$), connectedness, $1$-Lipschitz continuity, piecewise-affine
   pullback, and the exact truncated Laplacian formula `paLaplacian_comp_truncateRaysIncl`.
2. **Multi-tail Dirichlet Green function and boundary measure**: under `[Finite V] [Finite BEdge]`,
   `[Fintype Ray] [Nonempty Ray] [Fact G.IsPreconnected]` and `b : G.boundedCore.Point`, existence,
   uniqueness, and nonnegativity of `G.dirichletGreen b R hR`, boundary weights
   `G.harmonicTailWeight b R hR r`, measure `G.dirichletBoundaryMeasure b R hR`, total mass
   `Fintype.card Ray`, the affine tail formula, the core representation via `twoPointGreen`, and
   uniform $R \to \infty$ asymptotics on the core, bounded-ray-coordinate sets, and compacts.
3. **Concrete $n$-ray star witness**: on `starRayGraph Ray` with base point `.vertex ()`,
   `dirichletGreen` equals `R - t` along every truncated ray, `R` at the center vertex, and
   `harmonicTailWeight = 1` identically, with nontrivial positive and negative witnesses.

## Main declarations

- `MetricGraph.boundedCore`, `MetricGraph.boundedCoreIncl`,
  `MetricGraph.isPreconnected_boundedCore_iff`, `MetricGraph.instFactIsPreconnectedBoundedCore`
- `MetricGraph.truncateRays`, `MetricGraph.isPreconnected_truncateRays`,
  `MetricGraph.instFactIsPreconnectedTruncateRays`, `MetricGraph.isCompactGraph_truncateRays`,
  `MetricGraph.truncateBoundary`, `MetricGraph.truncateBoundarySet`,
  `MetricGraph.coreToTruncate`, `MetricGraph.truncateRaysIncl`, `MetricGraph.truncateRaysRetract`
- `MetricGraph.isPiecewiseAffine_comp_truncateRaysIncl`,
  `MetricGraph.paLaplacian_comp_truncateRaysIncl_of_notMem`,
  `MetricGraph.paLaplacian_comp_truncateRaysIncl_boundary`,
  `MetricGraph.paLaplacian_comp_truncateRaysIncl`
- `MetricGraph.IsDirichletGreen`, `MetricGraph.exists_unique_isDirichletGreen`,
  `MetricGraph.dirichletGreen`, `MetricGraph.isDirichletGreen_dirichletGreen`,
  `MetricGraph.dirichletGreen_unique`, `MetricGraph.dirichletGreen_nonneg`
- `MetricGraph.harmonicTailWeight`, `MetricGraph.dirichletBoundaryMeasure`,
  `MetricGraph.paLaplacian_dirichletGreen`, `MetricGraph.harmonicTailWeight_nonneg`,
  `MetricGraph.sum_harmonicTailWeight`, `MetricGraph.dirichletGreen_edgeMap_inr`,
  `MetricGraph.harmonicTailWeight_eq_div`, `MetricGraph.dirichletGreen_core_eq`
- `MetricGraph.exists_harmonicTailWeight_sub_one_bound`,
  `MetricGraph.exists_dirichletGreen_core_sub_R_bound`,
  `MetricGraph.exists_dirichletGreen_sub_R_bound_of_rayCoord_le`,
  `MetricGraph.exists_dirichletGreen_sub_R_bound_of_isCompact`,
  `MetricGraph.exists_dirichletGreen_sub_R_bound_of_finset`
- `MetricGraph.starRayGraph`, `MetricGraph.dirichletGreen_starRayGraph_edgeMap`,
  `MetricGraph.dirichletGreen_starRayGraph_center`, `MetricGraph.harmonicTailWeight_starRayGraph`,
  `MetricGraph.exists_isDirichletGreen_nontrivial`,
  `MetricGraph.exists_not_isDirichletGreen_nontrivial`
-/

@[expose] public section

namespace MetricGraph

/-! ### 1. Bounded Core and Finite Ray Truncations -/

section BoundedCoreAndTruncation
variable {V BEdge Ray : Type*}

private lemma map_edgeMap_eq {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    {G₁ : MetricGraph V₁ B₁ R₁} {G₂ : MetricGraph V₂ B₂ R₂} (f : G₁.Point → G₂.Point)
    (e₁ : B₁) (e₂ : B₂) (hlen : G₁.edgeLen e₁ = G₂.edgeLen e₂)
    (hsrc : f (.vertex (G₁.src e₁)) = .vertex (G₂.src e₂))
    (htgt : f (.vertex (G₁.tgt e₁)) = .vertex (G₂.tgt e₂))
    (hioo : ∀ (t : ℝ) (ht : t ∈ Set.Ioo 0 (G₁.edgeLen e₁)),
      f (.edge e₁ ⟨t, ht⟩) = .edge e₂ ⟨t, hlen ▸ ht⟩) (t : ℝ) :
    f (G₁.edgeMap e₁ t) = G₂.edgeMap e₂ t := by
  by_cases ht0 : t ≤ 0
  · rw [G₁.edgeMap_of_le_zero e₁ ht0, G₂.edgeMap_of_le_zero e₂ ht0, hsrc]
  · by_cases htl : G₁.edgeLen e₁ ≤ t
    · rw [G₁.edgeMap_of_ge_edgeLen e₁ htl, G₂.edgeMap_of_ge_edgeLen e₂ (hlen ▸ htl), htgt]
    · have ht : t ∈ Set.Ioo 0 (G₁.edgeLen e₁) := ⟨not_le.mp ht0, not_le.mp htl⟩
      rw [G₁.edgeMap_of_mem_Ioo e₁ ht, G₂.edgeMap_of_mem_Ioo e₂ (hlen ▸ ht), hioo t ht]

variable (G : MetricGraph V BEdge Ray)

/-- The rayless bounded core `MetricGraph V BEdge Empty` obtained by discarding all rays. -/
def boundedCore : MetricGraph V BEdge Empty where
  src := G.src; tgt := G.tgt; edgeLenPos := G.edgeLenPos; rayOrigin := Empty.elim

lemma boundedCore_def : G.boundedCore = ⟨G.src, G.tgt, G.edgeLenPos, Empty.elim⟩ := rfl

@[simp, grind =] lemma boundedCore_src : G.boundedCore.src = G.src := rfl

@[simp, grind =] lemma boundedCore_tgt : G.boundedCore.tgt = G.tgt := rfl

@[simp, grind =] lemma boundedCore_edgeLen (e) : G.boundedCore.edgeLen e = G.edgeLen e := rfl

private def walkToBoundedCore {G : MetricGraph V BEdge Ray} {u v : V} :
    G.Walk u v → G.boundedCore.Walk u v
  | .nil w => .nil w | .consFwd e hs ht p => .consFwd e hs ht (walkToBoundedCore p)
  | .consBwd e ht hs p => .consBwd e ht hs (walkToBoundedCore p)

private def walkFromBoundedCore {G : MetricGraph V BEdge Ray} {u v : V} :
    G.boundedCore.Walk u v → G.Walk u v
  | .nil w => .nil w | .consFwd e hs ht p => .consFwd e hs ht (walkFromBoundedCore p)
  | .consBwd e ht hs p => .consBwd e ht hs (walkFromBoundedCore p)

/-- Walk-preconnectedness of `G.boundedCore` is equivalent to walk-preconnectedness of `G`. -/
@[simp, grind =] theorem isPreconnected_boundedCore_iff :
    G.boundedCore.IsPreconnected ↔ G.IsPreconnected := by
  simp only [isPreconnected_iff]
  exact ⟨fun h u v ↦ (h u v).map walkFromBoundedCore, fun h u v ↦ (h u v).map walkToBoundedCore⟩

/-- `Fact` instance witnessing walk-preconnectedness of `G.boundedCore`. -/
instance instFactIsPreconnectedBoundedCore [Fact G.IsPreconnected] :
    Fact G.boundedCore.IsPreconnected := ⟨G.isPreconnected_boundedCore_iff.mpr Fact.out⟩

/-- Canonical inclusion of `G.boundedCore.Point` into `G.Point`. -/
def boundedCoreIncl : G.boundedCore.Point → G.Point
  | .vertex v => .vertex v | .edge e t => .edge e t | .ray r _ => r.elim

lemma boundedCoreIncl_def (x : G.boundedCore.Point) : G.boundedCoreIncl x = match x with
    | .vertex v => .vertex v | .edge e t => .edge e t | .ray r _ => r.elim := by cases x <;> rfl

@[simp, grind =] lemma boundedCoreIncl_vertex (v) : G.boundedCoreIncl (.vertex v) = .vertex v := rfl

@[simp, grind =] lemma boundedCoreIncl_edge (e) (t : Set.Ioo (0 : ℝ) (G.boundedCore.edgeLen e)) :
    G.boundedCoreIncl (.edge e t) = .edge e t := rfl

@[simp, grind =] lemma boundedCoreIncl_edgeMap (e) (t : ℝ) :
    G.boundedCoreIncl (G.boundedCore.edgeMap e t) = G.edgeMap e t :=
  map_edgeMap_eq G.boundedCoreIncl e e rfl rfl rfl (fun _ _ ↦ rfl) t

/-- `G.boundedCoreIncl` is injective. -/
theorem boundedCoreIncl_injective : Function.Injective G.boundedCoreIncl := by
  rintro (v | ⟨e₁, t₁⟩ | r) (v' | ⟨e₂, t₂⟩ | r') h
  · exact congrArg Point.vertex (Point.vertex.inj h)
  · cases h
  · exact r'.elim
  · cases h
  · injection h with he ht; subst he; exact congrArg (Point.edge e₁) (eq_of_heq ht)
  · exact r'.elim
  all_goals exact r.elim

variable (R : ℝ) (hR : 0 < R)

/-- Finite ray truncation $\Sigma_R$ of `G` at radius `R > 0`: each ray `r` becomes a bounded edge
`Sum.inr r` of length `R` from `Sum.inl (G.rayOrigin r)` to `Sum.inr r`. -/
def truncateRays : MetricGraph (V ⊕ Ray) (BEdge ⊕ Ray) Empty where
  src := Sum.elim (fun e ↦ .inl (G.src e)) (fun r ↦ .inl (G.rayOrigin r))
  tgt := Sum.elim (fun e ↦ .inl (G.tgt e)) (fun r ↦ .inr r)
  edgeLenPos := Sum.elim G.edgeLenPos (fun _ ↦ ⟨R, hR⟩)
  rayOrigin := Empty.elim

lemma truncateRays_def : G.truncateRays R hR =
    ⟨Sum.elim (fun e ↦ .inl (G.src e)) (fun r ↦ .inl (G.rayOrigin r)),
     Sum.elim (fun e ↦ .inl (G.tgt e)) (fun r ↦ .inr r),
     Sum.elim G.edgeLenPos (fun _ ↦ ⟨R, hR⟩), Empty.elim⟩ := rfl

@[simp, grind =] lemma truncateRays_src_inl (e : BEdge) :
    (G.truncateRays R hR).src (.inl e) = .inl (G.src e) := rfl

@[simp, grind =] lemma truncateRays_src_inr (r : Ray) :
    (G.truncateRays R hR).src (.inr r) = .inl (G.rayOrigin r) := rfl

@[simp, grind =] lemma truncateRays_tgt_inl (e : BEdge) :
    (G.truncateRays R hR).tgt (.inl e) = .inl (G.tgt e) := rfl

@[simp, grind =] lemma truncateRays_tgt_inr (r) : (G.truncateRays R hR).tgt (.inr r) = .inr r := rfl

@[simp, grind =] lemma truncateRays_edgeLen_inl (e : BEdge) :
    (G.truncateRays R hR).edgeLen (.inl e) = G.edgeLen e := rfl

@[simp, grind =] lemma truncateRays_edgeLen_inr (r) : (G.truncateRays R hR).edgeLen (.inr r) = R :=
  rfl

private def walkToTruncateRays {u v : V} : G.Walk u v → (G.truncateRays R hR).Walk (.inl u) (.inl v)
  | .nil w => .nil (Sum.inl w)
  | .consFwd e hs ht p =>
    .consFwd (.inl e) (congrArg Sum.inl hs) (congrArg Sum.inl ht) (walkToTruncateRays p)
  | .consBwd e ht hs p =>
    .consBwd (.inl e) (congrArg Sum.inl ht) (congrArg Sum.inl hs) (walkToTruncateRays p)

/-- Finite ray truncation preserves walk-preconnectedness. -/
theorem isPreconnected_truncateRays (hG : G.IsPreconnected) :
    (G.truncateRays R hR).IsPreconnected := by
  have toCore : ∀ x : V ⊕ Ray, ∃ v : V, Nonempty ((G.truncateRays R hR).Walk x (.inl v)) := by
    rintro (v | r)
    · exact ⟨v, ⟨.nil (Sum.inl v)⟩⟩
    · exact ⟨G.rayOrigin r, ⟨.consBwd (.inr r) rfl rfl (.nil _)⟩⟩
  rw [isPreconnected_iff] at hG ⊢; intro x y
  obtain ⟨vx, ⟨px⟩⟩ := toCore x; obtain ⟨vy, ⟨py⟩⟩ := toCore y; obtain ⟨p⟩ := hG vx vy
  exact ⟨px.append ((G.walkToTruncateRays R hR p).append py.reverse)⟩

/-- `Fact` instance witnessing walk-preconnectedness of `G.truncateRays R hR`. -/
instance instFactIsPreconnectedTruncateRays [Fact G.IsPreconnected] :
    Fact (G.truncateRays R hR).IsPreconnected := ⟨G.isPreconnected_truncateRays R hR Fact.out⟩

/-- When `BEdge` and `Ray` are finite, `G.truncateRays R hR` is a combinatorially compact graph. -/
theorem isCompactGraph_truncateRays [Finite BEdge] [Finite Ray] :
    (G.truncateRays R hR).IsCompactGraph := by
  rw [isCompactGraph_iff]; exact ⟨inferInstance, inferInstance⟩

/-- Boundary vertex $\xi_r(R) \in \partial \Sigma_R$ of the truncated ray `r`. -/
def truncateBoundary (r : Ray) : (G.truncateRays R hR).Point := .vertex (.inr r)

lemma truncateBoundary_def (r : Ray) : G.truncateBoundary R hR r = .vertex (.inr r) := rfl

/-- Distinct rays have distinct truncation boundary vertices. -/
theorem truncateBoundary_injective : Function.Injective (G.truncateBoundary R hR) :=
  fun _ _ h ↦ Sum.inr.inj (Point.vertex.inj h)

/-- Truncation boundary set $\partial \Sigma_R = \{\xi_r(R) : r \in \mathrm{Ray}\}$. -/
def truncateBoundarySet : Set (G.truncateRays R hR).Point := Set.range (G.truncateBoundary R hR)

lemma truncateBoundarySet_def :
    G.truncateBoundarySet R hR = Set.range (G.truncateBoundary R hR) := rfl

@[grind =] lemma mem_truncateBoundarySet_iff {x : (G.truncateRays R hR).Point} :
    x ∈ G.truncateBoundarySet R hR ↔ ∃ r : Ray, G.truncateBoundary R hR r = x := Iff.rfl

lemma truncateBoundary_mem_truncateBoundarySet (r : Ray) :
    G.truncateBoundary R hR r ∈ G.truncateBoundarySet R hR := ⟨r, rfl⟩

lemma truncateBoundarySet_nonempty [Nonempty Ray] : (G.truncateBoundarySet R hR).Nonempty := by
  obtain ⟨r⟩ := ‹Nonempty Ray›; exact ⟨G.truncateBoundary R hR r, r, rfl⟩

@[simp] lemma vertex_inl_notMem_truncateBoundarySet (v : V) :
    (Point.vertex (.inl v) : (G.truncateRays R hR).Point) ∉ G.truncateBoundarySet R hR := by
  rintro ⟨_, hr⟩; cases Point.vertex.inj hr

@[simp] lemma edge_notMem_truncateBoundarySet (e : BEdge ⊕ Ray)
    (t : Set.Ioo (0 : ℝ) ((G.truncateRays R hR).edgeLen e)) :
    (Point.edge e t : (G.truncateRays R hR).Point) ∉ G.truncateBoundarySet R hR := by
  rintro ⟨_, hr⟩; cases hr

/-- Canonical inclusion of `G.boundedCore.Point` into `(G.truncateRays R hR).Point`. -/
def coreToTruncate : G.boundedCore.Point → (G.truncateRays R hR).Point
  | .vertex v => .vertex (.inl v) | .edge e t => .edge (.inl e) t | .ray r _ => r.elim

lemma coreToTruncate_def (x : G.boundedCore.Point) : G.coreToTruncate R hR x = match x with
    | .vertex v => .vertex (.inl v) | .edge e t => .edge (.inl e) t | .ray r _ => r.elim := by
  cases x <;> rfl

@[simp, grind =] lemma coreToTruncate_vertex (v : V) :
    G.coreToTruncate R hR (.vertex v) = .vertex (.inl v) := rfl

@[simp, grind =] lemma coreToTruncate_edge (e : BEdge)
    (t : Set.Ioo (0 : ℝ) (G.boundedCore.edgeLen e)) :
    G.coreToTruncate R hR (.edge e t) = .edge (.inl e) t := rfl

@[simp, grind =] lemma coreToTruncate_edgeMap (e : BEdge) (t : ℝ) :
    G.coreToTruncate R hR (G.boundedCore.edgeMap e t) = (G.truncateRays R hR).edgeMap (.inl e) t :=
  map_edgeMap_eq (G.coreToTruncate R hR) e (.inl e) rfl rfl rfl (fun _ _ ↦ rfl) t

@[simp] lemma coreToTruncate_notMem_truncateBoundarySet (x : G.boundedCore.Point) :
    G.coreToTruncate R hR x ∉ G.truncateBoundarySet R hR := by
  cases x with
  | vertex v => exact G.vertex_inl_notMem_truncateBoundarySet R hR v
  | edge e t => exact G.edge_notMem_truncateBoundarySet R hR (.inl e) t | ray r _ => exact r.elim

/-- Restricting a piecewise-affine function on `G.truncateRays R hR` to `G.boundedCore` preserves
piecewise affinity. -/
theorem isPiecewiseAffine_comp_coreToTruncate {g : (G.truncateRays R hR).Point → ℝ}
    (hg : (G.truncateRays R hR).IsPiecewiseAffine g) :
    G.boundedCore.IsPiecewiseAffine (g ∘ G.coreToTruncate R hR) := by
  rw [isPiecewiseAffine_iff] at hg ⊢
  exact ⟨fun e ↦ (hg.1 (.inl e)).congr fun t _ ↦ congrArg g (G.coreToTruncate_edgeMap R hR e t),
    fun r ↦ r.elim⟩

/-- Canonical embedding of `(G.truncateRays R hR).Point` into `G.Point`. -/
def truncateRaysIncl : (G.truncateRays R hR).Point → G.Point
  | .vertex (.inl v) => .vertex v | .vertex (.inr r) => .ray r ⟨R, hR⟩
  | .edge (.inl e) t => .edge e t | .edge (.inr r) t => .ray r ⟨t.val, t.property.1⟩
  | .ray r _ => r.elim

lemma truncateRaysIncl_def (x : (G.truncateRays R hR).Point) :
    G.truncateRaysIncl R hR x = match x with
      | .vertex (.inl v) => .vertex v | .vertex (.inr r) => .ray r ⟨R, hR⟩
      | .edge (.inl e) t => .edge e t | .edge (.inr r) t => .ray r ⟨t.val, t.property.1⟩
      | .ray r _ => r.elim := by
  cases x with | vertex w => cases w <;> rfl | edge e _ => cases e <;> rfl | ray r _ => exact r.elim

@[simp, grind =] lemma truncateRaysIncl_vertex_inl (v : V) :
    G.truncateRaysIncl R hR (.vertex (.inl v)) = .vertex v := rfl

@[simp, grind =] lemma truncateRaysIncl_boundary (r : Ray) :
    G.truncateRaysIncl R hR (G.truncateBoundary R hR r) = G.rayMap r R := by
  rw [G.rayMap_of_pos r hR]; rfl

@[simp, grind =] lemma truncateRaysIncl_edge_inl (e : BEdge)
    (t : Set.Ioo (0 : ℝ) ((G.truncateRays R hR).edgeLen (.inl e))) :
    G.truncateRaysIncl R hR (.edge (.inl e) t) = .edge e t := rfl

@[simp, grind =] lemma truncateRaysIncl_edge_inr (r : Ray)
    (t : Set.Ioo (0 : ℝ) ((G.truncateRays R hR).edgeLen (.inr r))) :
    G.truncateRaysIncl R hR (.edge (.inr r) t) = G.rayMap r t.val := by
  rw [G.rayMap_of_pos r t.property.1]; rfl

@[simp, grind =] lemma truncateRaysIncl_comp_coreToTruncate (x : G.boundedCore.Point) :
    G.truncateRaysIncl R hR (G.coreToTruncate R hR x) = G.boundedCoreIncl x := by
  cases x with | vertex _ | edge _ _ => rfl | ray r _ => exact r.elim

/-- `G.coreToTruncate R hR` is injective. -/
theorem coreToTruncate_injective : Function.Injective (G.coreToTruncate R hR) :=
  Function.Injective.of_comp (f := G.truncateRaysIncl R hR) <| by
    simpa [Function.comp_def] using G.boundedCoreIncl_injective

@[simp, grind =] lemma truncateRaysIncl_edgeMap_inl (e : BEdge) (t : ℝ) :
    G.truncateRaysIncl R hR ((G.truncateRays R hR).edgeMap (.inl e) t) = G.edgeMap e t :=
  map_edgeMap_eq (G.truncateRaysIncl R hR) (.inl e) e rfl rfl rfl (fun _ _ ↦ rfl) t

@[simp, grind =] lemma truncateRaysIncl_edgeMap_inr (r : Ray) (t : ℝ) :
    G.truncateRaysIncl R hR ((G.truncateRays R hR).edgeMap (.inr r) t) = G.rayMap r (min t R) := by
  by_cases ht0 : t ≤ 0
  · rw [(G.truncateRays R hR).edgeMap_of_le_zero (.inr r) ht0, min_eq_left (ht0.trans hR.le),
      G.rayMap_of_le_zero r ht0]; rfl
  · by_cases htR : R ≤ t
    · rw [(G.truncateRays R hR).edgeMap_of_ge_edgeLen (.inr r) htR, min_eq_right htR]
      exact G.truncateRaysIncl_boundary R hR r
    · have ht : t ∈ Set.Ioo 0 R := ⟨not_le.mp ht0, not_le.mp htR⟩
      rw [(G.truncateRays R hR).edgeMap_of_mem_Ioo (.inr r) ht, min_eq_left ht.2.le]
      exact G.truncateRaysIncl_edge_inr R hR r ⟨t, ht⟩

lemma truncateRaysIncl_edgeMap_inr_of_le (r : Ray) {t : ℝ} (ht : t ≤ R) :
    G.truncateRaysIncl R hR ((G.truncateRays R hR).edgeMap (.inr r) t) = G.rayMap r t := by
  rw [G.truncateRaysIncl_edgeMap_inr R hR r t, min_eq_left ht]

private lemma dist_map_le_of_edge_ray {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    {G₁ : MetricGraph V₁ B₁ R₁} {G₂ : MetricGraph V₂ B₂ R₂}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] (f : G₁.Point → G₂.Point)
    (he : ∀ e s, s ∈ Set.Icc 0 (G₁.edgeLen e) → ∀ t ∈ Set.Icc 0 (G₁.edgeLen e),
      dist (f (G₁.edgeMap e s)) (f (G₁.edgeMap e t)) ≤ |t - s|)
    (hr : ∀ r s, 0 ≤ s → ∀ t, 0 ≤ t → dist (f (G₁.rayMap r s)) (f (G₁.rayMap r t)) ≤ |t - s|)
    (x y : G₁.Point) : dist (f x) (f y) ≤ dist x y := by
  have hb := G₁.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ dist (f x) (f z))
    (fun e s hs t ht ↦ by
      rw [dist_comm (f x) (f (G₁.edgeMap e t)), dist_comm (f x) (f (G₁.edgeMap e s))]
      exact (abs_dist_sub_le _ _ _).trans (by rw [dist_comm]; exact he e s hs t ht))
    (fun r s hs t ht ↦ by
      rw [dist_comm (f x) (f (G₁.rayMap r t)), dist_comm (f x) (f (G₁.rayMap r s))]
      exact (abs_dist_sub_le _ _ _).trans (by rw [dist_comm]; exact hr r s hs t ht)) x y
  simpa [dist_self, abs_of_nonneg dist_nonneg] using hb

/-- `G.truncateRaysIncl R hR` is distance-nonincreasing (`1`-Lipschitz). -/
theorem dist_truncateRaysIncl_le [Fact G.IsPreconnected] (x y : (G.truncateRays R hR).Point) :
    dist (G.truncateRaysIncl R hR x) (G.truncateRaysIncl R hR y) ≤ dist x y :=
  dist_map_le_of_edge_ray (G.truncateRaysIncl R hR)
    (fun e s hs t ht ↦ by
      cases e with
      | inl e' => simpa using G.dist_edgeMap_le e' s t
      | inr r =>
        rw [G.truncateRaysIncl_edgeMap_inr_of_le R hR r hs.2,
          G.truncateRaysIncl_edgeMap_inr_of_le R hR r ht.2]
        exact G.dist_rayMap_le r s t) (fun r ↦ r.elim) x y

/-- `G.truncateRaysIncl R hR` is `1`-Lipschitz. -/
theorem lipschitzWith_one_truncateRaysIncl [Fact G.IsPreconnected] :
    LipschitzWith 1 (G.truncateRaysIncl R hR) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using G.dist_truncateRaysIncl_le R hR x y

/-- `G.truncateRaysIncl R hR` is continuous. -/
theorem continuous_truncateRaysIncl [Fact G.IsPreconnected] :
    Continuous (G.truncateRaysIncl R hR) := (G.lipschitzWith_one_truncateRaysIncl R hR).continuous

/-- Pulling back a piecewise-affine function along `G.truncateRaysIncl R hR` preserves
`IsPiecewiseAffine`. -/
theorem isPiecewiseAffine_comp_truncateRaysIncl {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) :
    (G.truncateRays R hR).IsPiecewiseAffine (F ∘ G.truncateRaysIncl R hR) := by
  rw [isPiecewiseAffine_iff] at hF ⊢
  refine ⟨fun e ↦ ?_, fun r ↦ r.elim⟩
  cases e with
  | inl e' => exact (hF.1 e').congr fun t _ ↦ congrArg F (G.truncateRaysIncl_edgeMap_inl R hR e' t)
  | inr r =>
    exact ((hF.2 r).toIcc R).congr fun t ht ↦
      congrArg F (G.truncateRaysIncl_edgeMap_inr_of_le R hR r ht.2)

/-- Canonical clamping retraction $q_R : G.\mathrm{Point} \to \Sigma_R$ fixing the bounded core and
clamping ray coordinates `t` to `min t R`. -/
noncomputable def truncateRaysRetract : G.Point → (G.truncateRays R hR).Point
  | .vertex v => .vertex (.inl v) | .edge e t => .edge (.inl e) t
  | .ray r t => (G.truncateRays R hR).edgeMap (.inr r) t.val

lemma truncateRaysRetract_def (x : G.Point) : G.truncateRaysRetract R hR x = match x with
    | .vertex v => .vertex (.inl v) | .edge e t => .edge (.inl e) t
    | .ray r t => (G.truncateRays R hR).edgeMap (.inr r) t.val := by cases x <;> rfl

@[simp, grind =] lemma truncateRaysRetract_vertex (v : V) :
    G.truncateRaysRetract R hR (.vertex v) = .vertex (.inl v) := rfl

@[simp, grind =] lemma truncateRaysRetract_edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    G.truncateRaysRetract R hR (.edge e t) = .edge (.inl e) t := rfl

@[simp, grind =] lemma truncateRaysRetract_edgeMap (e : BEdge) (t : ℝ) :
    G.truncateRaysRetract R hR (G.edgeMap e t) = (G.truncateRays R hR).edgeMap (.inl e) t :=
  map_edgeMap_eq (G.truncateRaysRetract R hR) e (.inl e) rfl rfl rfl (fun _ _ ↦ rfl) t

@[simp, grind =] lemma truncateRaysRetract_rayMap (r : Ray) (t : ℝ) :
    G.truncateRaysRetract R hR (G.rayMap r t) = (G.truncateRays R hR).edgeMap (.inr r) t := by
  by_cases ht0 : t ≤ 0
  · rw [G.rayMap_of_le_zero r ht0, (G.truncateRays R hR).edgeMap_of_le_zero (.inr r) ht0]; rfl
  · rw [G.rayMap_of_pos r (not_le.mp ht0)]; rfl

@[simp, grind =] lemma truncateRaysRetract_comp_boundedCoreIncl (x : G.boundedCore.Point) :
    G.truncateRaysRetract R hR (G.boundedCoreIncl x) = G.coreToTruncate R hR x := by
  cases x with | vertex _ | edge _ _ => rfl | ray r _ => exact r.elim

/-- Left-inverse retraction law `q_R (incl x) = x`. -/
@[simp, grind =] theorem truncateRaysRetract_comp_incl (x : (G.truncateRays R hR).Point) :
    G.truncateRaysRetract R hR (G.truncateRaysIncl R hR x) = x := by
  rcases x with (v | r) | ⟨e | r, t⟩ | ⟨r, _⟩
  · rfl
  · change G.truncateRaysRetract R hR (G.truncateRaysIncl R hR (G.truncateBoundary R hR r)) = _
    rw [G.truncateRaysIncl_boundary R hR r, G.truncateRaysRetract_rayMap R hR r R]
    exact (G.truncateRays R hR).edgeMap_edgeLen (.inr r)
  · rfl
  · rw [G.truncateRaysIncl_edge_inr R hR r t, G.truncateRaysRetract_rayMap R hR r t.val]
    exact (G.truncateRays R hR).edgeMap_coe_Ioo (.inr r) t
  · exact r.elim

/-- The canonical embedding `G.truncateRaysIncl R hR` is injective. -/
theorem truncateRaysIncl_injective : Function.Injective (G.truncateRaysIncl R hR) :=
  Function.LeftInverse.injective (G.truncateRaysRetract_comp_incl R hR)

/-- On ray `r`, `incl (q_R (rayMap r t)) = rayMap r (min t R)`. -/
@[grind =] theorem truncateRaysIncl_comp_retract_rayMap (r : Ray) (t : ℝ) :
    G.truncateRaysIncl R hR (G.truncateRaysRetract R hR (G.rayMap r t)) = G.rayMap r (min t R) := by
  rw [G.truncateRaysRetract_rayMap, G.truncateRaysIncl_edgeMap_inr]

/-- For `t ≤ R`, `incl (q_R (rayMap r t)) = rayMap r t`. -/
theorem truncateRaysIncl_comp_retract_of_le (r : Ray) {t : ℝ} (ht : t ≤ R) :
    G.truncateRaysIncl R hR (G.truncateRaysRetract R hR (G.rayMap r t)) = G.rayMap r t := by
  rw [G.truncateRaysIncl_comp_retract_rayMap R hR r t, min_eq_left ht]

/-- `G.truncateRaysRetract R hR` is distance-nonincreasing (`1`-Lipschitz). -/
theorem dist_truncateRaysRetract_le [Fact G.IsPreconnected] (x y : G.Point) :
    dist (G.truncateRaysRetract R hR x) (G.truncateRaysRetract R hR y) ≤ dist x y :=
  dist_map_le_of_edge_ray (G.truncateRaysRetract R hR)
    (fun e s _ t _ ↦ by simpa using (G.truncateRays R hR).dist_edgeMap_le (.inl e) s t)
    (fun r s _ t _ ↦ by simpa using (G.truncateRays R hR).dist_edgeMap_le (.inr r) s t) x y

/-- `G.truncateRaysRetract R hR` is `1`-Lipschitz. -/
theorem lipschitzWith_one_truncateRaysRetract [Fact G.IsPreconnected] :
    LipschitzWith 1 (G.truncateRaysRetract R hR) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using G.dist_truncateRaysRetract_le R hR x y

/-- `G.truncateRaysRetract R hR` is continuous. -/
theorem continuous_truncateRaysRetract [Fact G.IsPreconnected] :
    Continuous (G.truncateRaysRetract R hR) :=
  (G.lipschitzWith_one_truncateRaysRetract R hR).continuous
end BoundedCoreAndTruncation

/-! ### 2. Exact Truncated Graph Laplacian Formula -/

section TruncatedLaplacian
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) (R : ℝ) (hR : 0 < R)

private def incidHalfEdgeTruncateInlEquiv (v : V) :
    (G.truncateRays R hR).IncidHalfEdge (.inl v) ≃ G.IncidHalfEdge v where
  toFun
    | .outEdge (.inl e) h => .outEdge e (Sum.inl.inj h)
    | .outEdge (.inr r) h => .ray r (Sum.inl.inj h)
    | .inEdge (.inl e) h => .inEdge e (Sum.inl.inj h)
    | .inEdge (.inr _) h => absurd h (by simp) | .ray r _ => r.elim
  invFun
    | .outEdge e h => .outEdge (.inl e) (congrArg Sum.inl h)
    | .inEdge e h => .inEdge (.inl e) (congrArg Sum.inl h)
    | .ray r h => .outEdge (.inr r) (congrArg Sum.inl h)
  left_inv
    | .outEdge (.inl _) _ | .outEdge (.inr _) _ | .inEdge (.inl _) _ => rfl
    | .inEdge (.inr _) h => absurd h (by simp) | .ray r _ => r.elim
  right_inv | .outEdge _ _ | .inEdge _ _ | .ray _ _ => rfl

private def incidHalfEdgeTruncateInrEquiv (r : Ray) :
    (G.truncateRays R hR).IncidHalfEdge (.inr r) ≃ Unit where
  toFun _ := (); invFun _ := .inEdge (.inr r) rfl
  left_inv
    | .outEdge (.inl _) h | .outEdge (.inr _) h | .inEdge (.inl _) h => by cases h
    | .inEdge (.inr _) h => by obtain rfl := Sum.inr.inj h; rfl | .ray r' _ => r'.elim
  right_inv _ := rfl

/-- Exact pointwise `paLaplacianCoeff` formula at a non-boundary point of `G.truncateRays R hR`. -/
theorem paLaplacianCoeff_comp_truncateRaysIncl_of_notMem {F : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) {x : (G.truncateRays R hR).Point}
    (hx : x ∉ G.truncateBoundarySet R hR) :
    (G.truncateRays R hR).paLaplacianCoeff (F ∘ G.truncateRaysIncl R hR) x =
      G.paLaplacianCoeff F (G.truncateRaysIncl R hR x) := by
  rw [isPiecewiseAffine_iff] at hF
  rcases x with (v | r) | ⟨e' | r, t⟩ | ⟨r, _⟩
  · rw [paLaplacianCoeff_vertex, G.truncateRaysIncl_vertex_inl, paLaplacianCoeff_vertex,
      ← (G.incidHalfEdgeTruncateInlEquiv R hR v).symm.tsum_eq]
    refine tsum_congr fun h ↦ ?_
    cases h with
    | outEdge e _ =>
      exact rightSlopeOnIcc_congr (hF.1 e)
        (fun s _ ↦ congrArg F (G.truncateRaysIncl_edgeMap_inl R hR e s)) le_rfl (G.edgeLen_pos e)
    | inEdge e _ =>
      exact congrArg Neg.neg (leftSlopeOnIcc_congr (hF.1 e)
        (fun s _ ↦ congrArg F (G.truncateRaysIncl_edgeMap_inl R hR e s)) (G.edgeLen_pos e) le_rfl)
    | ray r _ =>
      change rightSlopeOnIcc 0 R
          (fun t ↦ F (G.truncateRaysIncl R hR ((G.truncateRays R hR).edgeMap (.inr r) t))) 0 =
        rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) 0
      rw [rightSlopeOnIci_eq_Icc (hF.2 r) le_rfl hR]
      exact rightSlopeOnIcc_congr ((hF.2 r).toIcc R)
        (fun s hs ↦ congrArg F (G.truncateRaysIncl_edgeMap_inr_of_le R hR r hs.2)) le_rfl hR
  · exact absurd (G.truncateBoundary_mem_truncateBoundarySet R hR r) hx
  · change rightSlopeOnIcc 0 (G.edgeLen e') _ t.val - leftSlopeOnIcc 0 (G.edgeLen e') _ t.val = _
    dsimp only [Function.comp_apply]
    rw [rightSlopeOnIcc_congr (hF.1 e')
        (fun s _ ↦ congrArg F (G.truncateRaysIncl_edgeMap_inl R hR e' s))
        t.property.1.le t.property.2,
      leftSlopeOnIcc_congr (hF.1 e')
        (fun s _ ↦ congrArg F (G.truncateRaysIncl_edgeMap_inl R hR e' s))
        t.property.1 t.property.2.le]; rfl
  · have ht : t.val ∈ Set.Ioo 0 R := t.property
    rw [G.truncateRaysIncl_edge_inr, G.rayMap_of_pos r ht.1]
    change rightSlopeOnIcc 0 R _ t.val - leftSlopeOnIcc 0 R _ t.val =
      rightSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val -
        leftSlopeOnIci (fun s ↦ F (G.rayMap r s)) t.val
    dsimp only [Function.comp_apply]
    rw [rightSlopeOnIci_eq_Icc (hF.2 r) ht.1.le ht.2, leftSlopeOnIci_eq_Icc (hF.2 r) ht.1 ht.2.le,
      rightSlopeOnIcc_congr ((hF.2 r).toIcc R)
        (fun s hs ↦ congrArg F (G.truncateRaysIncl_edgeMap_inr_of_le R hR r hs.2)) ht.1.le ht.2,
      leftSlopeOnIcc_congr ((hF.2 r).toIcc R)
        (fun s hs ↦ congrArg F (G.truncateRaysIncl_edgeMap_inr_of_le R hR r hs.2)) ht.1 ht.2.le]
  · exact r.elim

/-- Exact pointwise `paLaplacianCoeff` formula at a boundary vertex `G.truncateBoundary R hR r`:
truncating the ray removes the outward ray derivative `rightSlopeOnIci`. -/
theorem paLaplacianCoeff_comp_truncateRaysIncl_boundary {F : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) (r : Ray) :
    (G.truncateRays R hR).paLaplacianCoeff (F ∘ G.truncateRaysIncl R hR)
        (G.truncateBoundary R hR r) =
      G.paLaplacianCoeff F (G.rayMap r R) - rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) R := by
  rw [isPiecewiseAffine_iff] at hF
  rw [truncateBoundary_def, paLaplacianCoeff_vertex,
    ← (G.incidHalfEdgeTruncateInrEquiv R hR r).symm.tsum_eq, tsum_fintype, Fintype.sum_unique]
  change -leftSlopeOnIcc 0 R
      (fun t ↦ F (G.truncateRaysIncl R hR ((G.truncateRays R hR).edgeMap (.inr r) t))) R = _
  rw [leftSlopeOnIcc_congr ((hF.2 r).toIcc R)
      (fun s hs ↦ congrArg F (G.truncateRaysIncl_edgeMap_inr_of_le R hR r hs.2)) hR le_rfl,
    ← leftSlopeOnIci_eq_Icc (hF.2 r) hR le_rfl, G.rayMap_of_pos r hR, paLaplacianCoeff_ray]; ring

/-- Exact `paLaplacian` value at any non-boundary point of `G.truncateRays R hR`. -/
theorem paLaplacian_comp_truncateRaysIncl_of_notMem [Finite V] [Finite BEdge] [Finite Ray]
    {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) {x : (G.truncateRays R hR).Point}
    (hx : x ∉ G.truncateBoundarySet R hR) :
    (G.truncateRays R hR).paLaplacian (F ∘ G.truncateRaysIncl R hR) x =
      G.paLaplacian F (G.truncateRaysIncl R hR x) := by
  rw [paLaplacian_apply (G.isPiecewiseAffine_comp_truncateRaysIncl R hR hF),
    paLaplacian_apply hF, G.paLaplacianCoeff_comp_truncateRaysIncl_of_notMem R hR hF hx]

/-- Exact `paLaplacian` value at a boundary vertex `G.truncateBoundary R hR r`. -/
theorem paLaplacian_comp_truncateRaysIncl_boundary [Finite V] [Finite BEdge] [Finite Ray]
    {F : G.Point → ℝ} (hF : G.IsPiecewiseAffine F) (r : Ray) :
    (G.truncateRays R hR).paLaplacian (F ∘ G.truncateRaysIncl R hR) (G.truncateBoundary R hR r) =
      G.paLaplacian F (G.rayMap r R) - rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) R := by
  rw [paLaplacian_apply (G.isPiecewiseAffine_comp_truncateRaysIncl R hR hF),
    paLaplacian_apply hF, G.paLaplacianCoeff_comp_truncateRaysIncl_boundary R hR hF r]

private lemma sum_boundary_single_boundary [Fintype Ray] (w : Ray → ℝ) (r : Ray) :
    (∑ r' : Ray, (w r' • Finsupp.single (G.truncateBoundary R hR r') (1 : ℝ))
      (G.truncateBoundary R hR r)) = w r := by
  classical
  rw [Finset.sum_eq_single r (fun r' _ hne ↦ by simp [(G.truncateBoundary_injective R hR).ne hne])
    (fun h ↦ absurd (Finset.mem_univ r) h)]; simp

private lemma sum_boundary_single_of_notMem [Fintype Ray] (w : Ray → ℝ)
    {x : (G.truncateRays R hR).Point} (hx : x ∉ G.truncateBoundarySet R hR) :
    (∑ r : Ray, (w r • Finsupp.single (G.truncateBoundary R hR r) (1 : ℝ)) x) = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by
    simp [show G.truncateBoundary R hR r ≠ x from fun h ↦ hx ⟨r, h⟩]

/-- Global `Finsupp` formula for the truncated graph Laplacian (`thm:truncated-potential-full`):
pulling back `Δ_G F` along `truncateRaysIncl` and subtracting outward ray-slope boundary terms. -/
theorem paLaplacian_comp_truncateRaysIncl [Finite V] [Finite BEdge] [Fintype Ray] {F : G.Point → ℝ}
    (hF : G.IsPiecewiseAffine F) :
    (G.truncateRays R hR).paLaplacian (F ∘ G.truncateRaysIncl R hR) =
      (G.paLaplacian F).comapDomain (G.truncateRaysIncl R hR)
        (G.truncateRaysIncl_injective R hR).injOn -
      ∑ r : Ray, rightSlopeOnIci (fun t ↦ F (G.rayMap r t)) R •
        Finsupp.single (G.truncateBoundary R hR r) 1 := by
  classical
  ext x; rw [sub_apply, Finsupp.comapDomain_apply, sum_apply]
  by_cases hx : x ∈ G.truncateBoundarySet R hR
  · obtain ⟨r, rfl⟩ := hx
    rw [G.sum_boundary_single_boundary, G.paLaplacian_comp_truncateRaysIncl_boundary R hR hF r,
      G.truncateRaysIncl_boundary]
  · rw [G.sum_boundary_single_of_notMem R hR _ hx, sub_zero,
      G.paLaplacian_comp_truncateRaysIncl_of_notMem R hR hF hx]
end TruncatedLaplacian

/-! ### 3. Multi-Tail Dirichlet Green Function and Boundary Measure -/

section DirichletGreen
variable {V BEdge Ray : Type*}

/-- Predicate characterizing the multi-tail Dirichlet Green function $G_R$ on `G.truncateRays R hR`
with base point `b : G.boundedCore.Point` (`def:green`): piecewise affine, vanishing on
`G.truncateBoundarySet R hR`, harmonic away from the boundary and `b`, with Laplacian mass
`-(Fintype.card Ray : ℝ)` at `G.coreToTruncate R hR b`. -/
def IsDirichletGreen [Finite V] [Finite BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray)
    (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) (g : (G.truncateRays R hR).Point → ℝ) : Prop :=
  (G.truncateRays R hR).IsPiecewiseAffine g ∧ (∀ r : Ray, g (G.truncateBoundary R hR r) = 0) ∧
    (∀ x, x ∉ G.truncateBoundarySet R hR → x ≠ G.coreToTruncate R hR b →
      (G.truncateRays R hR).paLaplacian g x = 0) ∧
    (G.truncateRays R hR).paLaplacian g (G.coreToTruncate R hR b) = -(Fintype.card Ray : ℝ)

lemma isDirichletGreen_def [Finite V] [Finite BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray)
    (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) (g : (G.truncateRays R hR).Point → ℝ) :
    G.IsDirichletGreen b R hR g =
      ((G.truncateRays R hR).IsPiecewiseAffine g ∧ (∀ r : Ray, g (G.truncateBoundary R hR r) = 0) ∧
        (∀ x, x ∉ G.truncateBoundarySet R hR → x ≠ G.coreToTruncate R hR b →
          (G.truncateRays R hR).paLaplacian g x = 0) ∧
        (G.truncateRays R hR).paLaplacian g (G.coreToTruncate R hR b) =
          -(Fintype.card Ray : ℝ)) := rfl

@[grind =] lemma isDirichletGreen_iff [Finite V] [Finite BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R)
    (g : (G.truncateRays R hR).Point → ℝ) :
    G.IsDirichletGreen b R hR g ↔
      (G.truncateRays R hR).IsPiecewiseAffine g ∧ (∀ r : Ray, g (G.truncateBoundary R hR r) = 0) ∧
        (∀ x, x ∉ G.truncateBoundarySet R hR → x ≠ G.coreToTruncate R hR b →
          (G.truncateRays R hR).paLaplacian g x = 0) ∧
        (G.truncateRays R hR).paLaplacian g (G.coreToTruncate R hR b) =
          -(Fintype.card Ray : ℝ) := Iff.rfl

private lemma pa_eq_zero_of_bdry_zero {V' BEdge' : Type*} [Finite BEdge']
    {H : MetricGraph V' BEdge' Empty} [Fact H.IsPreconnected] {S : Set H.Point} (hS : S.Nonempty)
    {g : H.Point → ℝ} (hg : H.IsPiecewiseAffine g) (hbd : ∀ y ∈ S, g y = 0)
    (hlap : ∀ y, y ∉ S → H.paLaplacianCoeff g y = 0) (x : H.Point) : g x = 0 :=
  le_antisymm
    (pa_le_of_paLaplacianCoeff_nonneg hg hS (M := 0) (fun y hy ↦ (hbd y hy).le)
      (fun y hy ↦ (hlap y hy).ge) x)
    (pa_nonneg_of_paLaplacianCoeff_nonpos hg hS (fun y hy ↦ (hbd y hy).ge)
      (fun y hy ↦ (hlap y hy).le) x)

private lemma isDirichletGreen_nonneg_aux [Finite V] [Finite BEdge] [Fintype Ray] [Nonempty Ray]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {b : G.boundedCore.Point} {R : ℝ}
    {hR : 0 < R} {g : (G.truncateRays R hR).Point → ℝ} (hg : G.IsDirichletGreen b R hR g)
    (x : (G.truncateRays R hR).Point) : 0 ≤ g x := by
  refine pa_nonneg_of_paLaplacianCoeff_nonpos hg.1 (G.truncateBoundarySet_nonempty R hR)
    (fun y hy ↦ by obtain ⟨r, rfl⟩ := hy; rw [hg.2.1 r]) (fun y hy ↦ ?_) x
  rw [← paLaplacian_apply hg.1]
  by_cases hby : y = G.coreToTruncate R hR b
  · rw [hby, hg.2.2.2]; exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · rw [hg.2.2.1 y hy hby]

private lemma isDirichletGreen_unique_aux [Finite V] [Finite BEdge] [Fintype Ray] [Nonempty Ray]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {b : G.boundedCore.Point} {R : ℝ}
    {hR : 0 < R} {g₁ g₂ : (G.truncateRays R hR).Point → ℝ}
    (hg₁ : G.IsDirichletGreen b R hR g₁) (hg₂ : G.IsDirichletGreen b R hR g₂) : g₁ = g₂ :=
  funext fun x ↦ sub_eq_zero.mp <|
    pa_eq_zero_of_bdry_zero (G.truncateBoundarySet_nonempty R hR) (hg₁.1.sub hg₂.1)
      (fun y hy ↦ by obtain ⟨r, rfl⟩ := hy; simp [hg₁.2.1 r, hg₂.2.1 r])
      (fun y hy ↦ by
        rw [← paLaplacian_apply (hg₁.1.sub hg₂.1), paLaplacian_sub hg₁.1 hg₂.1, sub_apply]
        by_cases hby : y = G.coreToTruncate R hR b
        · rw [hby, hg₁.2.2.2, hg₂.2.2.2, sub_self]
        · rw [hg₁.2.2.1 y hy hby, hg₂.2.2.1 y hy hby, sub_self]) x

private noncomputable def affineExtRayless {V' BEdge' : Type*} (H : MetricGraph V' BEdge' Empty)
    (u : V' → ℝ) : H.Point → ℝ :=
  H.mkFun u (fun e t ↦ u (H.src e) + (u (H.tgt e) - u (H.src e)) / H.edgeLen e * t) Empty.elim

private lemma affineExtRayless_edgeMap {V' BEdge' : Type*} (H : MetricGraph V' BEdge' Empty)
    (u : V' → ℝ) (e : BEdge') {t : ℝ} (ht : t ∈ Set.Icc 0 (H.edgeLen e)) :
    affineExtRayless H u (H.edgeMap e t) =
      u (H.src e) + (u (H.tgt e) - u (H.src e)) / H.edgeLen e * t :=
  H.mkFun_edgeMap u _ _ e (by ring) (by rw [div_mul_cancel₀ _ (H.edgeLen_pos e).ne']; ring) ht

private lemma isPiecewiseAffine_affineExtRayless {V' BEdge' : Type*}
    (H : MetricGraph V' BEdge' Empty) (u : V' → ℝ) :
    H.IsPiecewiseAffine (affineExtRayless H u) := by
  rw [isPiecewiseAffine_iff]
  exact ⟨fun e ↦ (isPiecewiseAffineOnIcc_affine 0 (H.edgeLen e)
      ((u (H.tgt e) - u (H.src e)) / H.edgeLen e) (u (H.src e))).congr fun t ht ↦ by
    rw [affineExtRayless_edgeMap H u e ht]; ring, fun r ↦ r.elim⟩

private lemma paLaplacian_affineExtRayless_edge {V' BEdge' : Type*} [Finite V'] [Finite BEdge']
    (H : MetricGraph V' BEdge' Empty) (u : V' → ℝ) (e : BEdge')
    (t : Set.Ioo (0 : ℝ) (H.edgeLen e)) :
    H.paLaplacian (affineExtRayless H u) (.edge e t) = 0 := by
  have haff : ∀ s ∈ Set.Icc 0 (H.edgeLen e), affineExtRayless H u (H.edgeMap e s) =
      ((u (H.tgt e) - u (H.src e)) / H.edgeLen e) * s + u (H.src e) := fun s hs ↦ by
    rw [affineExtRayless_edgeMap H u e hs]; ring
  rw [paLaplacian_apply (isPiecewiseAffine_affineExtRayless H u), paLaplacianCoeff_edge,
    rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl t.property.1.le t.property.2 haff,
    leftSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl t.property.1 t.property.2.le haff, sub_self]

private lemma exists_dirichlet_vertex_solution {V' BEdge' : Type*} [Finite V'] [Finite BEdge']
    (H : MetricGraph V' BEdge' Empty) [Fact H.IsPreconnected] (B : Set V') (hB : B.Nonempty)
    (rhs : {v : V' // v ∉ B} → ℝ) :
    ∃ g : H.Point → ℝ, H.IsPiecewiseAffine g ∧ (∀ v ∈ B, g (.vertex v) = 0) ∧
      (∀ v : {v : V' // v ∉ B}, H.paLaplacian g (.vertex v.val) = rhs v) ∧
      (∀ (e : BEdge') (t : Set.Ioo (0 : ℝ) (H.edgeLen e)), H.paLaplacian g (.edge e t) = 0) := by
  classical
  let extZ : ({v : V' // v ∉ B} → ℝ) → (V' → ℝ) := fun w v ↦ if hv : v ∉ B then w ⟨v, hv⟩ else 0
  have hext_add : ∀ w₁ w₂, affineExtRayless H (extZ (w₁ + w₂)) =
      fun x ↦ affineExtRayless H (extZ w₁) x + affineExtRayless H (extZ w₂) x := fun w₁ w₂ ↦
    funext fun | .vertex _ => by simp only [affineExtRayless, mkFun_vertex, extZ, Pi.add_apply]
                                 split_ifs <;> simp
               | .edge _ _ => by simp only [affineExtRayless, mkFun_edge, extZ, Pi.add_apply]
                                 split_ifs <;> ring
               | .ray r _ => r.elim
  have hext_smul : ∀ (c : ℝ) w, affineExtRayless H (extZ (c • w)) =
      fun x ↦ c * affineExtRayless H (extZ w) x := fun c w ↦
    funext fun | .vertex _ => by simp only [affineExtRayless, mkFun_vertex, extZ, Pi.smul_apply,
                                   smul_eq_mul]; split_ifs <;> simp
               | .edge _ _ => by simp only [affineExtRayless, mkFun_edge, extZ, Pi.smul_apply,
                                   smul_eq_mul]; split_ifs <;> ring
               | .ray r _ => r.elim
  let L : ({v : V' // v ∉ B} → ℝ) →ₗ[ℝ] ({v : V' // v ∉ B} → ℝ) :=
    { toFun := fun w v ↦ H.paLaplacian (affineExtRayless H (extZ w)) (.vertex v.val)
      map_add' := fun w₁ w₂ ↦ funext fun v ↦ by
        rw [hext_add, paLaplacian_add (isPiecewiseAffine_affineExtRayless H _)
          (isPiecewiseAffine_affineExtRayless H _), add_apply, Pi.add_apply]
      map_smul' := fun c w ↦ funext fun v ↦ by
        rw [hext_smul, paLaplacian_smul c (isPiecewiseAffine_affineExtRayless H _),
          smul_apply, RingHom.id_apply, Pi.smul_apply] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro w hw; funext ⟨v, hv⟩
    have h0 := pa_eq_zero_of_bdry_zero (hB.image Point.vertex)
      (isPiecewiseAffine_affineExtRayless H (extZ w))
      (by rintro _ ⟨u, huB, rfl⟩; simp [affineExtRayless, extZ, huB])
      (fun x hx ↦ by
        rw [← paLaplacian_apply (isPiecewiseAffine_affineExtRayless H (extZ w))]
        rcases x with u | ⟨e, t⟩ | ⟨r, _⟩
        · exact congrFun hw ⟨u, fun huB ↦ hx ⟨u, huB, rfl⟩⟩
        · exact paLaplacian_affineExtRayless_edge H (extZ w) e t
        · exact r.elim) (.vertex v)
    simpa [affineExtRayless, extZ, hv] using h0
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hLinj) rhs
  exact ⟨affineExtRayless H (extZ w), isPiecewiseAffine_affineExtRayless H (extZ w),
    fun v hvB ↦ by simp [affineExtRayless, extZ, hvB],
    fun v ↦ congrFun hw v, fun e t ↦ paLaplacian_affineExtRayless_edge H (extZ w) e t⟩

/-- Existence and uniqueness of the multi-tail Dirichlet Green function $G_R$ on
`G.truncateRays R hR` (`lem:green-asymptotics`). -/
theorem exists_unique_isDirichletGreen [Finite V] [Finite BEdge] [Fintype Ray] [Nonempty Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (b : G.boundedCore.Point) (R : ℝ)
    (hR : 0 < R) : ∃! g : (G.truncateRays R hR).Point → ℝ, G.IsDirichletGreen b R hR g := by
  classical
  have hex : ∃ g : (G.truncateRays R hR).Point → ℝ, G.IsDirichletGreen b R hR g := by
    let H := G.truncateRays R hR
    cases b with
    | vertex v₀ =>
      let B : Set (V ⊕ Ray) := Set.range Sum.inr
      have hB : B.Nonempty := by obtain ⟨r⟩ := ‹Nonempty Ray›; exact ⟨.inr r, r, rfl⟩
      let rhs : {w : V ⊕ Ray // w ∉ B} → ℝ :=
        fun w ↦ if w.val = .inl v₀ then -(Fintype.card Ray : ℝ) else 0
      obtain ⟨g, hgPA, hgB, hgI, hgE⟩ := exists_dirichlet_vertex_solution H B hB rhs
      refine ⟨g, hgPA, fun r ↦ hgB (.inr r) ⟨r, rfl⟩, fun x hx hxb ↦ ?_,
        by simpa [rhs] using hgI ⟨.inl v₀, by rintro ⟨_, hr⟩; cases hr⟩⟩
      rcases x with w | ⟨e, t⟩ | ⟨r, _⟩
      · have hw : w ∉ B := fun ⟨r, hr⟩ ↦
          hx (hr ▸ G.truncateBoundary_mem_truncateBoundarySet R hR r)
        simpa [rhs, show w ≠ .inl v₀ from fun h ↦ hxb (congrArg Point.vertex h)] using hgI ⟨w, hw⟩
      · exact hgE e t
      · exact r.elim
    | edge e₀ t₀ =>
      have ht₀ : t₀.val ∈ Set.Ioo 0 (H.edgeLen (.inl e₀)) := t₀.property
      let H' := H.subdivideEdge (.inl e₀) t₀.val ht₀
      have : Fact H'.IsPreconnected :=
        ⟨H.isPreconnected_subdivideEdge (.inl e₀) t₀.val ht₀ Fact.out⟩
      let B' : Set (Option (V ⊕ Ray)) := Set.range (fun r : Ray ↦ some (.inr r))
      have hB' : B'.Nonempty := by obtain ⟨r⟩ := ‹Nonempty Ray›; exact ⟨some (.inr r), r, rfl⟩
      let rhs : {w : Option (V ⊕ Ray) // w ∉ B'} → ℝ :=
        fun w ↦ if w.val = none then -(Fintype.card Ray : ℝ) else 0
      obtain ⟨g', hg'PA, hg'B, hg'I, hg'E⟩ := exists_dirichlet_vertex_solution H' B' hB' rhs
      let g : H.Point → ℝ := g' ∘ H.subdivideEdgeInv (.inl e₀) t₀.val ht₀
      have hg_comp : g ∘ H.subdivideEdgeFun (.inl e₀) t₀.val ht₀ = g' :=
        funext fun y ↦ congrArg g' (H.subdivideEdgeInv_left_inv (.inl e₀) t₀.val ht₀ y)
      have hgPA : H.IsPiecewiseAffine g := by
        rwa [← isPiecewiseAffine_comp_subdivideEdgeFun H (.inl e₀) t₀.val ht₀ g, hg_comp]
      have hlap_eq : ∀ x : H.Point, H.paLaplacian g x =
          H'.paLaplacian g' (H.subdivideEdgeInv (.inl e₀) t₀.val ht₀ x) := fun x ↦ by
        have h := paLaplacian_comp_subdivideEdgeFun H (.inl e₀) t₀.val ht₀ g
          (H.subdivideEdgeInv (.inl e₀) t₀.val ht₀ x)
        rw [hg_comp, H.subdivideEdgeInv_right_inv (.inl e₀) t₀.val ht₀ x] at h; exact h.symm
      refine ⟨g, hgPA, fun r ↦ ?_, fun x hx hxb ↦ ?_, ?_⟩
      · change g' (H.subdivideEdgeInv (.inl e₀) t₀.val ht₀ (.vertex (.inr r))) = 0
        rw [H.subdivideEdgeInv_vertex]; exact hg'B (some (.inr r)) ⟨r, rfl⟩
      · rw [hlap_eq x]
        have hrinv := H.subdivideEdgeInv_right_inv (.inl e₀) t₀.val ht₀ x
        cases hψ : H.subdivideEdgeInv (.inl e₀) t₀.val ht₀ x with
        | vertex o =>
          rw [hψ] at hrinv
          have hoB : o ∉ B' := by rintro ⟨r, rfl⟩; exact hx ⟨r, hrinv⟩
          have ho_none : o ≠ none := by rintro rfl; exact hxb hrinv.symm
          simpa [rhs, ho_none] using hg'I ⟨o, hoB⟩
        | edge e t => exact hg'E e t | ray r _ => exact r.elim
      · rw [hlap_eq, show H.subdivideEdgeInv (.inl e₀) t₀.val ht₀
            (G.coreToTruncate R hR (.edge e₀ t₀)) = .vertex none from
            H.subdivideEdgeInv_left_inv (.inl e₀) t₀.val ht₀ (.vertex none)]
        simpa [rhs] using hg'I ⟨none, by rintro ⟨_, hr⟩; cases hr⟩
    | ray r _ => exact r.elim
  obtain ⟨g, hg⟩ := hex; exact ⟨g, hg, fun g' hg' ↦ isDirichletGreen_unique_aux hg' hg⟩

/-- The canonical multi-tail Dirichlet Green function $G_R$ with base point
`b : G.boundedCore.Point` (`def:green`; defaults to `0` if `Ray` is empty or `G` disconnected). -/
noncomputable def dirichletGreen [Finite V] [Finite BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) :
    (G.truncateRays R hR).Point → ℝ := by
  classical
  exact if h : Nonempty Ray ∧ G.IsPreconnected then
    have : Nonempty Ray := h.1; have : Fact G.IsPreconnected := ⟨h.2⟩
    Classical.choose (G.exists_unique_isDirichletGreen b R hR).exists
  else 0

lemma dirichletGreen_def [Finite V] [Finite BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray)
    (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) :
    G.dirichletGreen b R hR = (by
      classical
      exact if h : Nonempty Ray ∧ G.IsPreconnected then
        have : Nonempty Ray := h.1; have : Fact G.IsPreconnected := ⟨h.2⟩
        Classical.choose (G.exists_unique_isDirichletGreen b R hR).exists
      else 0) := rfl

/-- Boundary normal-derivative weight $\lambda_r(R) = (\Delta_{\Sigma_R} G_R)(\xi_r(R))$. -/
noncomputable def harmonicTailWeight [Finite V] [Finite BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) (r : Ray) : ℝ :=
  (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) (G.truncateBoundary R hR r)

lemma harmonicTailWeight_def [Finite V] [Finite BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray)
    (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) (r : Ray) :
    G.harmonicTailWeight b R hR r =
      (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) (G.truncateBoundary R hR r) := rfl

/-- Boundary measure $\nu_R = \sum_{r \in \mathrm{Ray}} \lambda_r(R) \delta_{\xi_r(R)}$
(`\eqref{eq:green-lap}`). -/
noncomputable def dirichletBoundaryMeasure [Finite V] [Finite BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) :
    (G.truncateRays R hR).Point →₀ ℝ :=
  ∑ r : Ray, G.harmonicTailWeight b R hR r • Finsupp.single (G.truncateBoundary R hR r) 1

lemma dirichletBoundaryMeasure_def [Finite V] [Finite BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R) :
    G.dirichletBoundaryMeasure b R hR =
      ∑ r : Ray, G.harmonicTailWeight b R hR r • Finsupp.single (G.truncateBoundary R hR r) 1 := rfl

section ConnectedDirichletGreen
variable [Finite V] [Finite BEdge] [Fintype Ray] [Nonempty Ray]
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
variable (b : G.boundedCore.Point) (R : ℝ) (hR : 0 < R)

/-- `G.dirichletGreen b R hR` satisfies `IsDirichletGreen`. -/
theorem isDirichletGreen_dirichletGreen : G.IsDirichletGreen b R hR (G.dirichletGreen b R hR) := by
  classical
  have hcond : Nonempty Ray ∧ G.IsPreconnected := ⟨inferInstance, Fact.out⟩
  simp only [dirichletGreen_def, hcond]
  exact Classical.choose_spec (G.exists_unique_isDirichletGreen b R hR).exists

/-- Uniqueness of `G.dirichletGreen b R hR`. -/
theorem dirichletGreen_unique {g : (G.truncateRays R hR).Point → ℝ}
    (hg : G.IsDirichletGreen b R hR g) : g = G.dirichletGreen b R hR :=
  isDirichletGreen_unique_aux hg (G.isDirichletGreen_dirichletGreen b R hR)

/-- `G.dirichletGreen b R hR` is piecewise affine on `G.truncateRays R hR`. -/
theorem isPiecewiseAffine_dirichletGreen :
    (G.truncateRays R hR).IsPiecewiseAffine (G.dirichletGreen b R hR) :=
  (G.isDirichletGreen_dirichletGreen b R hR).1

/-- Boundary vanishing $G_R(\xi_r(R)) = 0$ for every ray `r`. -/
@[simp, grind =] theorem dirichletGreen_boundary (r : Ray) :
    G.dirichletGreen b R hR (G.truncateBoundary R hR r) = 0 :=
  (G.isDirichletGreen_dirichletGreen b R hR).2.1 r

/-- Interior harmonicity $\Delta_{\Sigma_R} G_R(x) = 0$ away from the boundary and `b`. -/
theorem paLaplacian_dirichletGreen_of_notMem {x : (G.truncateRays R hR).Point}
    (hx : x ∉ G.truncateBoundarySet R hR) (hxb : x ≠ G.coreToTruncate R hR b) :
    (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) x = 0 :=
  (G.isDirichletGreen_dirichletGreen b R hR).2.2.1 x hx hxb

/-- Basepoint Laplacian mass $\Delta_{\Sigma_R} G_R(b) = -n_H$. -/
@[simp, grind =] theorem paLaplacian_dirichletGreen_base :
    (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) (G.coreToTruncate R hR b) =
      -(Fintype.card Ray : ℝ) := (G.isDirichletGreen_dirichletGreen b R hR).2.2.2

/-- Global nonnegativity $G_R(x) \ge 0$ on `G.truncateRays R hR` (`lem:green-asymptotics`). -/
theorem dirichletGreen_nonneg (x : (G.truncateRays R hR).Point) :
    0 ≤ G.dirichletGreen b R hR x :=
  isDirichletGreen_nonneg_aux (G.isDirichletGreen_dirichletGreen b R hR) x

/-- Exact Laplacian equation $\Delta_{\Sigma_R} G_R = \nu_R - n_H \delta_b$
(`\eqref{eq:green-lap}`). -/
theorem paLaplacian_dirichletGreen :
    (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) =
      G.dirichletBoundaryMeasure b R hR -
        (Fintype.card Ray : ℝ) • Finsupp.single (G.coreToTruncate R hR b) 1 := by
  classical
  ext x
  rw [dirichletBoundaryMeasure_def, sub_apply, sum_apply,
    smul_apply, smul_eq_mul]
  by_cases hx : x ∈ G.truncateBoundarySet R hR
  · obtain ⟨r, rfl⟩ := hx
    have hne : G.coreToTruncate R hR b ≠ G.truncateBoundary R hR r := fun h ↦
      G.coreToTruncate_notMem_truncateBoundarySet R hR b ⟨r, h.symm⟩
    rw [G.sum_boundary_single_boundary, Finsupp.single_eq_of_ne hne.symm, mul_zero, sub_zero,
      harmonicTailWeight_def]
  · rw [G.sum_boundary_single_of_notMem R hR _ hx, zero_sub]
    by_cases hbx : G.coreToTruncate R hR b = x
    · rw [← hbx, G.paLaplacian_dirichletGreen_base b R hR, Finsupp.single_eq_same, mul_one]
    · rw [G.paLaplacian_dirichletGreen_of_notMem b R hR hx (Ne.symm hbx),
        Finsupp.single_eq_of_ne (Ne.symm hbx), mul_zero, neg_zero]

private lemma finsupp_sum_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℝ) :
    (∑ i ∈ s, f i).sum (fun _ c ↦ c) = ∑ i ∈ s, (f i).sum (fun _ c ↦ c) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
      Finset.sum_insert ha]

/-- Total boundary mass $\sum_{r \in \mathrm{Ray}} \lambda_r(R) = n_H$
(`\eqref{eq:green-boundary-total-mass}`). -/
theorem sum_harmonicTailWeight :
    ∑ r : Ray, G.harmonicTailWeight b R hR r = (Fintype.card Ray : ℝ) := by
  have htot := (G.truncateRays R hR).sum_paLaplacian_eq_zero (G.dirichletGreen b R hR)
  rw [G.paLaplacian_dirichletGreen b R hR, dirichletBoundaryMeasure_def,
    Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), finsupp_sum_finset_sum] at htot
  have hsmul : ∀ (a : ℝ) (p : (G.truncateRays R hR).Point),
      (a • Finsupp.single p (1 : ℝ)).sum (fun _ c ↦ c) = a := fun a p ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index rfl]
  simp_rw [hsmul] at htot; linarith

private lemma affine_of_rightSlope_eq_leftSlope {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : IsPiecewiseAffineOnIcc a b f)
    (hslope : ∀ t ∈ Set.Ioo a b, rightSlopeOnIcc a b f t = leftSlopeOnIcc a b f t) :
    ∀ t ∈ Set.Icc a b, f t = f a + (f b - f a) / (b - a) * (t - a) := by
  let m : ℝ := (f b - f a) / (b - a); let h : ℝ → ℝ := fun t ↦ f t - (m * t + (f a - m * a))
  have hlin := isPiecewiseAffineOnIcc_affine a b m (f a - m * a)
  have hh : IsPiecewiseAffineOnIcc a b h := hf.sub hlin
  have hha : h a = 0 := by simp [h]
  have hhb : h b = 0 := by
    dsimp only [h, m]
    rw [show (f b - f a) / (b - a) * b + (f a - (f b - f a) / (b - a) * a) =
        (f b - f a) / (b - a) * (b - a) + f a by ring, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have hhslope : ∀ t ∈ Set.Ioo a b, rightSlopeOnIcc a b h t = leftSlopeOnIcc a b h t := by
    intro t ht
    have hsub : h = fun s ↦ f s + (-1) * (m * s + (f a - m * a)) :=
      funext fun s ↦ by dsimp [h]; ring
    rw [hsub, rightSlopeOnIcc_add hf (hlin.smul (-1)) ht.1.le ht.2,
      leftSlopeOnIcc_add hf (hlin.smul (-1)) ht.1 ht.2.le,
      rightSlopeOnIcc_smul (-1) hlin ht.1.le ht.2, leftSlopeOnIcc_smul (-1) hlin ht.1 ht.2.le,
      rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1.le ht.2 (fun _ _ ↦ rfl),
      leftSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2.le (fun _ _ ↦ rfl), hslope t ht]
  obtain ⟨S, hSsub, _, hibp⟩ := oneDim_pa_ibp hab hh hh
  have hsum0 : ∑ t ∈ S, (rightSlopeOnIcc a b h t - leftSlopeOnIcc a b h t) * h t = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [hhslope t (hSsub (Finset.mem_coe.mpr ht)), sub_self, zero_mul]
  rw [hha, hhb, mul_zero, mul_zero, sub_self, zero_add, hsum0] at hibp
  have hconst := hh.eq_const_of_integral_sq_eq_zero hab (by linarith)
  intro t ht; have h0 : h t = 0 := (hconst t ht).trans hha; dsimp only [h, m] at h0; linarith

/-- Exact affine tail formula (`\eqref{eq:green-exact-tail}`): along every truncated ray
`Sum.inr r`, $G_R(\xi_r(t)) = G_R(v_r)(1 - t / R)$ for `t ∈ Set.Icc 0 R`. -/
theorem dirichletGreen_edgeMap_inr (r : Ray) {t : ℝ} (ht : t ∈ Set.Icc 0 R) :
    G.dirichletGreen b R hR ((G.truncateRays R hR).edgeMap (.inr r) t) =
      G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) * (1 - t / R) := by
  have hPA := (isPiecewiseAffine_iff _ _).mp (G.isPiecewiseAffine_dirichletGreen b R hR)
  have haff := affine_of_rightSlope_eq_leftSlope hR (hPA.1 (.inr r)) (fun s hs ↦ by
    have hnb : (Point.edge (.inr r) ⟨s, hs⟩ : (G.truncateRays R hR).Point) ≠
        G.coreToTruncate R hR b := by
      rcases b with _ | ⟨_, _⟩ | ⟨r', _⟩
      · intro h; cases h
      · intro h; injection h with he _; cases he
      · exact r'.elim
    have h0 := G.paLaplacian_dirichletGreen_of_notMem b R hR
      (G.edge_notMem_truncateBoundarySet R hR (.inr r) ⟨s, hs⟩) hnb
    rw [paLaplacian_apply (G.isPiecewiseAffine_dirichletGreen b R hR), paLaplacianCoeff_edge] at h0
    exact sub_eq_zero.mp h0) t ht
  rw [(G.truncateRays R hR).edgeMap_zero (.inr r), G.truncateRays_src_inr,
    show (G.truncateRays R hR).edgeMap (.inr r) R = G.truncateBoundary R hR r from
      (G.truncateRays R hR).edgeMap_edgeLen (.inr r), G.dirichletGreen_boundary b R hR r] at haff
  rw [haff]; ring

/-- Exact boundary weight formula (`\eqref{eq:green-exact-boundary-weight}`):
$\lambda_r(R) = G_R(v_r) / R$. -/
theorem harmonicTailWeight_eq_div (r : Ray) :
    G.harmonicTailWeight b R hR r =
      G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) / R := by
  rw [harmonicTailWeight_def, paLaplacian_apply (G.isPiecewiseAffine_dirichletGreen b R hR),
    truncateBoundary_def, paLaplacianCoeff_vertex,
    ← (G.incidHalfEdgeTruncateInrEquiv R hR r).symm.tsum_eq, tsum_fintype, Fintype.sum_unique]
  change -leftSlopeOnIcc 0 R
      (fun s ↦ G.dirichletGreen b R hR ((G.truncateRays R hR).edgeMap (.inr r) s)) R = _
  rw [leftSlopeOnIcc_eq_of_eq_mul_add
    (m := -G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) / R)
    (c := G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r)))) le_rfl le_rfl hR le_rfl
    (fun s hs ↦ by rw [G.dirichletGreen_edgeMap_inr b R hR r hs]; ring)]; ring

/-- Nonnegativity $\lambda_r(R) \ge 0$ of every boundary tail weight (`lem:green-asymptotics`). -/
theorem harmonicTailWeight_nonneg (r : Ray) : 0 ≤ G.harmonicTailWeight b R hR r := by
  rw [G.harmonicTailWeight_eq_div b R hR r]
  exact div_nonneg (G.dirichletGreen_nonneg b R hR _) hR.le

/-- Sum of Green values at the ray attachment vertices equals `n_H * R`. -/
theorem sum_dirichletGreen_rayOrigin :
    ∑ r : Ray, G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) =
      (Fintype.card Ray : ℝ) * R := by
  have h := G.sum_harmonicTailWeight b R hR
  simp_rw [G.harmonicTailWeight_eq_div b R hR, ← Finset.sum_div] at h
  exact (div_eq_iff hR.ne').mp h

private def incidHalfEdgeTruncateInlSplitEquiv (v : V) :
    (G.truncateRays R hR).IncidHalfEdge (.inl v) ≃
      G.boundedCore.IncidHalfEdge v ⊕ {r : Ray // G.rayOrigin r = v} where
  toFun
    | .outEdge (.inl e) h => .inl (.outEdge e (Sum.inl.inj h))
    | .inEdge (.inl e) h => .inl (.inEdge e (Sum.inl.inj h))
    | .outEdge (.inr r) h => .inr ⟨r, Sum.inl.inj h⟩
    | .inEdge (.inr _) h => absurd h (by simp) | .ray r _ => r.elim
  invFun
    | .inl (.outEdge e h) => .outEdge (.inl e) (congrArg Sum.inl h)
    | .inl (.inEdge e h) => .inEdge (.inl e) (congrArg Sum.inl h)
    | .inl (.ray r _) => r.elim | .inr ⟨r, h⟩ => .outEdge (.inr r) (congrArg Sum.inl h)
  left_inv
    | .outEdge (.inl _) _ | .outEdge (.inr _) _ | .inEdge (.inl _) _ => rfl
    | .inEdge (.inr _) h => absurd h (by simp) | .ray r _ => r.elim
  right_inv
    | .inl (.outEdge _ _) | .inl (.inEdge _ _) | .inr ⟨_, _⟩ => rfl | .inl (.ray r _) => r.elim

/-- Exact bounded-core Laplacian equation (`\eqref{eq:green-core-equation}`):
$\Delta_{\Gamma_0}(G_R|_{\Gamma_0}) = \sum_r \lambda_r(R) \delta_{v_r} - n_H \delta_b$. -/
theorem paLaplacian_dirichletGreen_comp_coreToTruncate :
    G.boundedCore.paLaplacian (G.dirichletGreen b R hR ∘ G.coreToTruncate R hR) =
      (∑ r : Ray, G.harmonicTailWeight b R hR r • Finsupp.single (.vertex (G.rayOrigin r)) 1) -
        (Fintype.card Ray : ℝ) • Finsupp.single b 1 := by
  classical
  have hgPA := G.isPiecewiseAffine_dirichletGreen b R hR
  have huPA := G.isPiecewiseAffine_comp_coreToTruncate R hR hgPA
  have hg_edge : ∀ e : BEdge, IsPiecewiseAffineOnIcc 0 (G.edgeLen e)
      (fun s ↦ G.dirichletGreen b R hR ((G.truncateRays R hR).edgeMap (.inl e) s)) :=
    fun e ↦ ((isPiecewiseAffine_iff _ _).mp hgPA).1 (.inl e)
  have hbase_eq : ∀ x : G.boundedCore.Point,
      (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) (G.coreToTruncate R hR x) =
        -((Fintype.card Ray : ℝ) * Finsupp.single b (1 : ℝ) x) := fun x ↦ by
    by_cases hbx : b = x
    · rw [← hbx, Finsupp.single_eq_same, mul_one]; exact G.paLaplacian_dirichletGreen_base b R hR
    · rw [Finsupp.single_eq_of_ne (Ne.symm hbx), mul_zero, neg_zero]
      exact G.paLaplacian_dirichletGreen_of_notMem b R hR
        (G.coreToTruncate_notMem_truncateBoundarySet R hR x)
        (fun h ↦ hbx ((G.coreToTruncate_injective R hR) h.symm))
  ext x
  rw [paLaplacian_apply huPA, sub_apply, sum_apply, smul_apply,
    smul_eq_mul]
  rcases x with v | ⟨e, t⟩ | ⟨r, _⟩
  · let _ : Fintype ((G.truncateRays R hR).IncidHalfEdge (.inl v)) := Fintype.ofFinite _
    let _ : Fintype (G.boundedCore.IncidHalfEdge v) := Fintype.ofFinite _
    have hsplit : (G.truncateRays R hR).paLaplacian (G.dirichletGreen b R hR) (.vertex (.inl v)) =
        G.boundedCore.paLaplacianCoeff (G.dirichletGreen b R hR ∘ G.coreToTruncate R hR)
          (.vertex v) -
        ∑ r : Ray, if G.rayOrigin r = v then G.harmonicTailWeight b R hR r else 0 := by
      rw [paLaplacian_apply hgPA, paLaplacianCoeff_vertex_fintype,
        ← (incidHalfEdgeTruncateInlSplitEquiv G R hR v).symm.sum_comp, Fintype.sum_sum_type,
        paLaplacianCoeff_vertex_fintype]
      have hcore : ∑ h : G.boundedCore.IncidHalfEdge v,
          (G.truncateRays R hR).paOutgoingSlope (G.dirichletGreen b R hR)
            ((incidHalfEdgeTruncateInlSplitEquiv G R hR v).symm (.inl h)) =
          ∑ h : G.boundedCore.IncidHalfEdge v,
            G.boundedCore.paOutgoingSlope (G.dirichletGreen b R hR ∘ G.coreToTruncate R hR) h :=
        Finset.sum_congr rfl fun h _ ↦ by
          cases h with
          | outEdge e _ =>
            exact (rightSlopeOnIcc_congr (hg_edge e)
              (fun s _ ↦ congrArg (G.dirichletGreen b R hR) (G.coreToTruncate_edgeMap R hR e s))
              le_rfl (G.edgeLen_pos e)).symm
          | inEdge e _ =>
            exact congrArg Neg.neg (leftSlopeOnIcc_congr (hg_edge e)
              (fun s _ ↦ congrArg (G.dirichletGreen b R hR) (G.coreToTruncate_edgeMap R hR e s))
              (G.edgeLen_pos e) le_rfl).symm
          | ray r _ => exact r.elim
      have hterm : ∀ r : {r : Ray // G.rayOrigin r = v},
          (G.truncateRays R hR).paOutgoingSlope (G.dirichletGreen b R hR)
            ((incidHalfEdgeTruncateInlSplitEquiv G R hR v).symm (.inr r)) =
          -G.harmonicTailWeight b R hR r.val := fun r ↦ by
        change rightSlopeOnIcc 0 R
            (fun s ↦ G.dirichletGreen b R hR ((G.truncateRays R hR).edgeMap (.inr r.val) s)) 0 = _
        rw [rightSlopeOnIcc_eq_of_eq_mul_add
          (m := -G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r.val))) / R)
          (c := G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r.val))))
          le_rfl le_rfl le_rfl hR
          (fun s hs ↦ by rw [G.dirichletGreen_edgeMap_inr b R hR r.val hs]; ring),
          G.harmonicTailWeight_eq_div b R hR r.val]; ring
      rw [hcore]; simp_rw [hterm, Finset.sum_neg_distrib]
      rw [← (Finset.sum_subtype (Finset.univ.filter fun r : Ray ↦ G.rayOrigin r = v)
        (fun _ ↦ by simp) (G.harmonicTailWeight b R hR)), Finset.sum_filter]; ring
    have hsum_eq : ∑ r : Ray, (G.harmonicTailWeight b R hR r •
        Finsupp.single (Point.vertex (G.rayOrigin r) : G.boundedCore.Point) (1 : ℝ)) (.vertex v) =
        ∑ r : Ray, if G.rayOrigin r = v then G.harmonicTailWeight b R hR r else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by by_cases hr : G.rayOrigin r = v <;> simp [hr]
    have hbv := hbase_eq (.vertex v); rw [hsum_eq]; rw [coreToTruncate_vertex] at hbv; linarith
  · have hsum0 : ∑ r : Ray, (G.harmonicTailWeight b R hR r •
        Finsupp.single (Point.vertex (G.rayOrigin r) : G.boundedCore.Point) (1 : ℝ))
          (.edge e t) = 0 := Finset.sum_eq_zero fun r _ ↦ by simp
    rw [hsum0, zero_sub, ← hbase_eq (.edge e t)]
    have hcongr : ∀ s ∈ Set.Icc 0 (G.edgeLen e),
        (G.dirichletGreen b R hR ∘ G.coreToTruncate R hR) (G.boundedCore.edgeMap e s) =
          G.dirichletGreen b R hR ((G.truncateRays R hR).edgeMap (.inl e) s) := fun s _ ↦
      congrArg (G.dirichletGreen b R hR) (G.coreToTruncate_edgeMap R hR e s)
    change rightSlopeOnIcc 0 (G.edgeLen e) _ t.val - leftSlopeOnIcc 0 (G.edgeLen e) _ t.val = _
    rw [rightSlopeOnIcc_congr (hg_edge e) hcongr t.property.1.le t.property.2,
      leftSlopeOnIcc_congr (hg_edge e) hcongr t.property.1 t.property.2.le,
      paLaplacian_apply hgPA, coreToTruncate_edge]; rfl
  · exact r.elim

private lemma isPiecewiseAffine_finset_sum {V' BEdge' Ray' ι : Type*}
    {H : MetricGraph V' BEdge' Ray'} (s : Finset ι) (f : ι → H.Point → ℝ)
    (hf : ∀ i ∈ s, H.IsPiecewiseAffine (f i)) :
    H.IsPiecewiseAffine (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPiecewiseAffine_const H 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma paLaplacian_finset_sum {V' BEdge' Ray' ι : Type*} [Finite V'] [Finite BEdge']
    [Finite Ray'] {H : MetricGraph V' BEdge' Ray'} (s : Finset ι) (f : ι → H.Point → ℝ)
    (hf : ∀ i ∈ s, H.IsPiecewiseAffine (f i)) :
    H.paLaplacian (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, H.paLaplacian (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum, paLaplacian_add (hf a (Finset.mem_insert_self a s))
        (isPiecewiseAffine_finset_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Core representation of $G_R$ via the bounded-core two-point Green kernel
(`\eqref{eq:green-core-representation}`):
$G_R(x) = G_R(b) - \sum_{r \in \mathrm{Ray}} \lambda_r(R)\, g_{v_r, b}(x)$. -/
theorem dirichletGreen_core_eq (x : G.boundedCore.Point) :
    G.dirichletGreen b R hR (G.coreToTruncate R hR x) =
      G.dirichletGreen b R hR (G.coreToTruncate R hR b) -
        ∑ r : Ray, G.harmonicTailWeight b R hR r *
          G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r)) b x := by
  let u : G.boundedCore.Point → ℝ := G.dirichletGreen b R hR ∘ G.coreToTruncate R hR
  let w : G.boundedCore.Point → ℝ := fun y ↦
    ∑ r : Ray, G.harmonicTailWeight b R hR r *
      G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r)) b y
  have huPA :=
    G.isPiecewiseAffine_comp_coreToTruncate R hR (G.isPiecewiseAffine_dirichletGreen b R hR)
  have hwPA : G.boundedCore.IsPiecewiseAffine w :=
    isPiecewiseAffine_finset_sum Finset.univ _ fun r _ ↦
      (isPiecewiseAffine_twoPointGreen (G := G.boundedCore) (.vertex (G.rayOrigin r)) b).smul _
  have hwLap : G.boundedCore.paLaplacian w =
      (Fintype.card Ray : ℝ) • Finsupp.single b 1 -
        ∑ r : Ray, G.harmonicTailWeight b R hR r • Finsupp.single (.vertex (G.rayOrigin r)) 1 := by
    rw [paLaplacian_finset_sum Finset.univ _ fun r _ ↦
      (isPiecewiseAffine_twoPointGreen (G := G.boundedCore) (.vertex (G.rayOrigin r)) b).smul _]
    have hterm : ∀ r : Ray, G.boundedCore.paLaplacian (fun y ↦ G.harmonicTailWeight b R hR r *
          G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r)) b y) =
        G.harmonicTailWeight b R hR r • Finsupp.single b 1 -
          G.harmonicTailWeight b R hR r • Finsupp.single (.vertex (G.rayOrigin r)) 1 := fun r ↦ by
      rw [paLaplacian_smul _ (isPiecewiseAffine_twoPointGreen (G := G.boundedCore) _ b),
        paLaplacian_twoPointGreen, smul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, G.sum_harmonicTailWeight b R hR]
  have hsumLap : G.boundedCore.paLaplacian (fun y ↦ u y + w y) = 0 := by
    rw [paLaplacian_add huPA hwPA, G.paLaplacian_dirichletGreen_comp_coreToTruncate b R hR, hwLap]
    abel
  obtain ⟨c, hc⟩ := pa_eq_const_of_paLaplacian_eq_zero (huPA.add hwPA) hsumLap
  have hwb : w b = 0 := Finset.sum_eq_zero fun r _ ↦ by
    rw [twoPointGreen_self_right (G := G.boundedCore), mul_zero]
  have hxb := (hc x).trans (hc b).symm; dsimp only [u, w, Function.comp_apply] at hxb hwb; linarith
end ConnectedDirichletGreen

/-! ### 4. Uniform Asymptotics as `R → ∞` -/

section Asymptotics
variable [Finite V] [Finite BEdge] [Fintype Ray]
variable (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] (b : G.boundedCore.Point)

private noncomputable def coreGreenBound : ℝ :=
  ∑ r : Ray, G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r)) b (.vertex (G.rayOrigin r))

private lemma coreGreenBound_nonneg : 0 ≤ G.coreGreenBound b :=
  Finset.sum_nonneg fun _ _ ↦ twoPointGreen_nonneg (G := G.boundedCore) _ _ _

private lemma twoPointGreen_le_coreGreenBound (r : Ray) (x : G.boundedCore.Point) :
    G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r)) b x ≤ G.coreGreenBound b :=
  (twoPointGreen_le_diag (G := G.boundedCore) (.vertex (G.rayOrigin r)) b x).trans
    (Finset.single_le_sum (f := fun r' : Ray ↦
        G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r')) b (.vertex (G.rayOrigin r')))
      (fun _ _ ↦ twoPointGreen_nonneg (G := G.boundedCore) _ _ _) (Finset.mem_univ r))

variable [Nonempty Ray]

private lemma abs_dirichletGreen_core_sub_base_le (R : ℝ) (hR : 0 < R) (x : G.boundedCore.Point) :
    |G.dirichletGreen b R hR (G.coreToTruncate R hR x) -
      G.dirichletGreen b R hR (G.coreToTruncate R hR b)| ≤
      (Fintype.card Ray : ℝ) * G.coreGreenBound b := by
  rw [show G.dirichletGreen b R hR (G.coreToTruncate R hR x) -
      G.dirichletGreen b R hR (G.coreToTruncate R hR b) =
      -(∑ r : Ray, G.harmonicTailWeight b R hR r *
        G.boundedCore.twoPointGreen (.vertex (G.rayOrigin r)) b x) by
      linarith [G.dirichletGreen_core_eq b R hR x], abs_neg,
    abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (G.harmonicTailWeight_nonneg b R hR r)
      (twoPointGreen_nonneg (G := G.boundedCore) _ _ _)),
    ← G.sum_harmonicTailWeight b R hR, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
    (G.twoPointGreen_le_coreGreenBound b r x) (G.harmonicTailWeight_nonneg b R hR r)

private lemma abs_dirichletGreen_core_sub_R_le (R : ℝ) (hR : 0 < R) (x : G.boundedCore.Point) :
    |G.dirichletGreen b R hR (G.coreToTruncate R hR x) - R| ≤
      2 * (Fintype.card Ray : ℝ) * G.coreGreenBound b := by
  have hnpos : (0 : ℝ) < (Fintype.card Ray : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbase : |G.dirichletGreen b R hR (G.coreToTruncate R hR b) - R| ≤
      (Fintype.card Ray : ℝ) * G.coreGreenBound b := by
    have hsum_id : (Fintype.card Ray : ℝ) *
        (G.dirichletGreen b R hR (G.coreToTruncate R hR b) - R) =
        ∑ r : Ray, (G.dirichletGreen b R hR (G.coreToTruncate R hR b) -
          G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r)))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        G.sum_dirichletGreen_rayOrigin b R hR]; ring
    refine le_of_mul_le_mul_left ?_ hnpos
    conv_lhs => rw [← abs_of_pos hnpos, ← abs_mul, hsum_id]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Ray ↦ (Fintype.card Ray : ℝ) * G.coreGreenBound b) fun r _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    rw [abs_sub_comm]; exact G.abs_dirichletGreen_core_sub_base_le b R hR (.vertex (G.rayOrigin r))
  linarith [abs_sub_le (G.dirichletGreen b R hR (G.coreToTruncate R hR x))
    (G.dirichletGreen b R hR (G.coreToTruncate R hR b)) R,
    G.abs_dirichletGreen_core_sub_base_le b R hR x]

/-- Asymptotic convergence $\lambda_r(R) = 1 + O(R^{-1})$ uniformly in `r : Ray` and `R > 0`
(`lem:green-asymptotics`). -/
theorem exists_harmonicTailWeight_sub_one_bound :
    ∃ C ≥ 0, ∀ R (hR : 0 < R) (r : Ray), |G.harmonicTailWeight b R hR r - 1| ≤ C / R := by
  refine ⟨2 * (Fintype.card Ray : ℝ) * G.coreGreenBound b,
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (G.coreGreenBound_nonneg b),
    fun R hR r ↦ ?_⟩
  rw [G.harmonicTailWeight_eq_div b R hR r,
    show G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) / R - 1 =
      (G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) - R) / R by
      rw [sub_div, div_self hR.ne'], abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right
    (G.abs_dirichletGreen_core_sub_R_le b R hR (.vertex (G.rayOrigin r))) hR.le

/-- Uniform $O(1)$ bound $|G_R(x) - R| \le A$ on the bounded core for all `R > 0`
(`lem:green-asymptotics`). -/
theorem exists_dirichletGreen_core_sub_R_bound :
    ∃ A ≥ 0, ∀ R (hR : 0 < R) (x : G.boundedCore.Point),
      |G.dirichletGreen b R hR (G.coreToTruncate R hR x) - R| ≤ A :=
  ⟨2 * (Fintype.card Ray : ℝ) * G.coreGreenBound b,
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (G.coreGreenBound_nonneg b),
    fun R hR x ↦ G.abs_dirichletGreen_core_sub_R_le b R hR x⟩

/-- Uniform $O(1)$ bound $|G_R(q_R(x)) - R| \le A$ for all `R > M` on all points of `G` whose ray
coordinates are bounded by `M ≥ 0` (`lem:green-asymptotics`). -/
theorem exists_dirichletGreen_sub_R_bound_of_rayCoord_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ A ≥ 0, ∀ R (hR : 0 < R), M < R → ∀ x : G.Point,
      (∀ r t, x = G.rayMap r t → t ≤ M) →
      |G.dirichletGreen b R hR (G.truncateRaysRetract R hR x) - R| ≤ A := by
  let A₀ := 2 * (Fintype.card Ray : ℝ) * G.coreGreenBound b
  have hA₀ : 0 ≤ A₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (G.coreGreenBound_nonneg b)
  refine ⟨A₀ + M, add_nonneg hA₀ hM, fun R hR hMR x hxM ↦ ?_⟩
  rcases x with v | ⟨e, t⟩ | ⟨r, t⟩
  · exact (G.abs_dirichletGreen_core_sub_R_le b R hR (.vertex v)).trans (le_add_of_nonneg_right hM)
  · exact (G.abs_dirichletGreen_core_sub_R_le b R hR (.edge e t)).trans (le_add_of_nonneg_right hM)
  · have htM : t.val ≤ M := hxM r t.val (G.rayMap_coe_Ioi r t).symm
    have htR : t.val ≤ R := htM.trans hMR.le
    have hfac0 : 0 ≤ 1 - t.val / R := sub_nonneg.mpr ((div_le_one hR).mpr htR)
    have hfac1 : 1 - t.val / R ≤ 1 := sub_le_self 1 (div_nonneg t.property.le hR.le)
    rw [G.truncateRaysRetract_def, G.dirichletGreen_edgeMap_inr b R hR r ⟨t.property.le, htR⟩,
      show G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) * (1 - t.val / R) - R =
        (G.dirichletGreen b R hR (.vertex (.inl (G.rayOrigin r))) - R) * (1 - t.val / R) - t.val by
        have := hR.ne'; field_simp; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hfac0, abs_of_pos t.property]
    exact (add_le_add (mul_le_mul
      (G.abs_dirichletGreen_core_sub_R_le b R hR (.vertex (G.rayOrigin r)))
      hfac1 hfac0 hA₀) htM).trans_eq (by rw [mul_one])

/-- Uniform $O(1)$ bound $|G_R(q_R(x)) - R| \le A$ on any compact subset `C : Set G.Point` for all
sufficiently large `R` (`lem:green-asymptotics`). -/
theorem exists_dirichletGreen_sub_R_bound_of_isCompact {C : Set G.Point} (hC : IsCompact C) :
    ∃ M ≥ 0, ∃ A ≥ 0, ∀ R (hR : 0 < R), M < R → ∀ x ∈ C,
      |G.dirichletGreen b R hR (G.truncateRaysRetract R hR x) - R| ≤ A := by
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, _⟩ := hne
    obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hC.isBounded
    let D₀ : ℝ := ∑ r : Ray, dist x₀ (.vertex (G.rayOrigin r))
    have hM : 0 ≤ max D 0 + D₀ :=
      add_nonneg (le_max_right D 0) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    obtain ⟨A, hA, hbound⟩ := G.exists_dirichletGreen_sub_R_bound_of_rayCoord_le b hM
    refine ⟨max D 0 + D₀, hM, A, hA, fun R hR hMR x hxC ↦ hbound R hR hMR x fun r t hxt ↦ ?_⟩
    rcases le_or_gt t 0 with ht0 | ht0
    · exact ht0.trans hM
    · have hrD₀ : dist x₀ (.vertex (G.rayOrigin r)) ≤ D₀ :=
        Finset.single_le_sum (f := fun r' : Ray ↦ dist x₀ (.vertex (G.rayOrigin r')))
          (fun _ _ ↦ dist_nonneg) (Finset.mem_univ r)
      have hdist : t = dist (.vertex (G.rayOrigin r)) x := by
        have h := G.dist_rayMap_eq_abs_sub r le_rfl ht0.le
        rw [G.rayMap_zero, ← hxt, sub_zero, abs_of_pos ht0] at h; exact h.symm
      have htri := dist_triangle (.vertex (G.rayOrigin r)) x₀ x
      rw [dist_comm (.vertex (G.rayOrigin r)) x₀, dist_comm x₀ x] at htri
      linarith [hdist, htri, (Metric.mem_closedBall.mp (hD hxC)).trans (le_max_left D 0)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, 0, le_rfl, fun _ _ _ x hx ↦ absurd (hne ▸ hx) (Set.notMem_empty x)⟩

/-- Uniform $O(1)$ bound $|G_R(q_R(x)) - R| \le A$ on any finite subset `s : Finset G.Point` for
all sufficiently large `R`. -/
theorem exists_dirichletGreen_sub_R_bound_of_finset (s : Finset G.Point) :
    ∃ M ≥ 0, ∃ A ≥ 0, ∀ R (hR : 0 < R), M < R → ∀ x ∈ s,
      |G.dirichletGreen b R hR (G.truncateRaysRetract R hR x) - R| ≤ A :=
  G.exists_dirichletGreen_sub_R_bound_of_isCompact b s.finite_toSet.isCompact
end Asymptotics
end DirichletGreen

/-! ### 5. Concrete `n`-Ray Star Evaluation and Non-Vacuity Witnesses -/

section StarRayWitness

/-- The one-vertex `Ray`-star metric graph with no bounded edges and all rays attached at `()`. -/
def starRayGraph (Ray : Type*) : MetricGraph Unit Empty Ray :=
  ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ ↦ ())

lemma starRayGraph_def (Ray : Type*) :
    starRayGraph Ray = ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ ↦ ()) :=
  rfl

/-- `starRayGraph Ray` is walk-preconnected. -/
theorem isPreconnected_starRayGraph (Ray : Type*) : (starRayGraph Ray).IsPreconnected := by
  rw [isPreconnected_iff]; intro u v; cases u; cases v; exact ⟨.nil ()⟩

/-- `Fact` instance witnessing walk-preconnectedness of `starRayGraph Ray`. -/
instance instFactIsPreconnectedStarRayGraph (Ray : Type*) :
    Fact (starRayGraph Ray).IsPreconnected := ⟨isPreconnected_starRayGraph Ray⟩

private def starGreenCandidate (Ray : Type*) (R : ℝ) (hR : 0 < R) :
    ((starRayGraph Ray).truncateRays R hR).Point → ℝ
  | .vertex (.inl ()) => R | .vertex (.inr _) => 0
  | .edge (.inl e) _ => e.elim | .edge (.inr _) t => R - t.val | .ray r _ => r.elim

private lemma starGreenCandidate_edgeMap_inr (Ray : Type*) (R : ℝ) (hR : 0 < R) (r : Ray) {t : ℝ}
    (ht : t ∈ Set.Icc 0 R) :
    starGreenCandidate Ray R hR (((starRayGraph Ray).truncateRays R hR).edgeMap (.inr r) t) =
      R - t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [((starRayGraph Ray).truncateRays R hR).edgeMap_zero (.inr r), sub_zero]; rfl
  · rcases eq_or_lt_of_le ht.2 with htR | htR
    · rw [htR, show ((starRayGraph Ray).truncateRays R hR).edgeMap (.inr r) R =
          .vertex (.inr r) from ((starRayGraph Ray).truncateRays R hR).edgeMap_edgeLen (.inr r),
        sub_self]; rfl
    · rw [((starRayGraph Ray).truncateRays R hR).edgeMap_of_mem_Ioo (.inr r) ⟨ht0, htR⟩]; rfl

private def starIncidHalfEdgeCenterEquiv (Ray : Type*) (R : ℝ) (hR : 0 < R) :
    ((starRayGraph Ray).truncateRays R hR).IncidHalfEdge (.inl ()) ≃ Ray where
  toFun
    | .outEdge (.inl e) _ | .inEdge (.inl e) _ => e.elim | .outEdge (.inr r) _ => r
    | .inEdge (.inr _) h => absurd h (by simp) | .ray r _ => r.elim
  invFun r := .outEdge (.inr r) rfl
  left_inv
    | .outEdge (.inl e) _ | .inEdge (.inl e) _ => e.elim | .outEdge (.inr _) _ => rfl
    | .inEdge (.inr _) h => absurd h (by simp) | .ray r _ => r.elim
  right_inv _ := rfl

private lemma isDirichletGreen_starGreenCandidate (Ray : Type*) [Fintype Ray] (R : ℝ) (hR : 0 < R) :
    (starRayGraph Ray).IsDirichletGreen (.vertex ()) R hR (starGreenCandidate Ray R hR) := by
  have haff : ∀ (r : Ray), ∀ s ∈ Set.Icc 0 R,
      starGreenCandidate Ray R hR (((starRayGraph Ray).truncateRays R hR).edgeMap (.inr r) s) =
        (-1 : ℝ) * s + R := fun r s hs ↦ by rw [starGreenCandidate_edgeMap_inr Ray R hR r hs]; ring
  have hPA : ((starRayGraph Ray).truncateRays R hR).IsPiecewiseAffine
      (starGreenCandidate Ray R hR) := by
    rw [isPiecewiseAffine_iff]
    exact ⟨fun | .inl e => e.elim
               | .inr r => (isPiecewiseAffineOnIcc_affine 0 R (-1) R).congr (haff r),
      fun r ↦ r.elim⟩
  rw [isDirichletGreen_iff]
  refine ⟨hPA, fun _ ↦ rfl, fun x hx hxb ↦ ?_, ?_⟩
  · rw [paLaplacian_apply hPA]
    rcases x with (u | r) | ⟨e' | r, t⟩ | ⟨r, _⟩
    · cases u; exact absurd rfl hxb
    · exact absurd ((starRayGraph Ray).truncateBoundary_mem_truncateBoundarySet R hR r) hx
    · exact e'.elim
    · have ht : t.val ∈ Set.Ioo 0 R := t.property
      change rightSlopeOnIcc 0 R _ t.val - leftSlopeOnIcc 0 R _ t.val = 0
      rw [rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1.le ht.2 (haff r),
        leftSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2.le (haff r), sub_self]
    · exact r.elim
  · rw [coreToTruncate_vertex, paLaplacian_apply hPA, paLaplacianCoeff_vertex,
      ← (starIncidHalfEdgeCenterEquiv Ray R hR).symm.tsum_eq, tsum_fintype]
    have hterm : ∀ r : Ray,
        ((starRayGraph Ray).truncateRays R hR).paOutgoingSlope (starGreenCandidate Ray R hR)
          ((starIncidHalfEdgeCenterEquiv Ray R hR).symm r) = -1 := fun r ↦
      rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl le_rfl hR (haff r)
    simp [hterm]

/-- Explicit evaluation of `dirichletGreen` along every truncated ray `r` of `starRayGraph Ray`:
$G_R(\xi_r(t)) = R - t$ for `0 ≤ t ≤ R`. -/
theorem dirichletGreen_starRayGraph_edgeMap (Ray : Type*) [Fintype Ray] [Nonempty Ray] (R : ℝ)
    (hR : 0 < R) (r : Ray) {t : ℝ} (ht : t ∈ Set.Icc 0 R) :
    (starRayGraph Ray).dirichletGreen (.vertex ()) R hR
        (((starRayGraph Ray).truncateRays R hR).edgeMap (.inr r) t) = R - t := by
  rw [← (starRayGraph Ray).dirichletGreen_unique (.vertex ()) R hR
    (isDirichletGreen_starGreenCandidate Ray R hR)]
  exact starGreenCandidate_edgeMap_inr Ray R hR r ht

/-- Explicit evaluation of `dirichletGreen` at the center vertex of `starRayGraph Ray`:
$G_R(()) = R$. -/
@[simp] theorem dirichletGreen_starRayGraph_center (Ray : Type*) [Fintype Ray] [Nonempty Ray]
    (R : ℝ) (hR : 0 < R) :
    (starRayGraph Ray).dirichletGreen (.vertex ()) R hR (.vertex (.inl ())) = R := by
  rw [← (starRayGraph Ray).dirichletGreen_unique (.vertex ()) R hR
    (isDirichletGreen_starGreenCandidate Ray R hR)]; rfl

/-- On `starRayGraph Ray`, every boundary tail weight is identically `1`. -/
@[simp] theorem harmonicTailWeight_starRayGraph (Ray : Type*) [Fintype Ray] [Nonempty Ray]
    (R : ℝ) (hR : 0 < R) (r : Ray) :
    (starRayGraph Ray).harmonicTailWeight (.vertex ()) R hR r = 1 := by
  rw [(starRayGraph Ray).harmonicTailWeight_eq_div (.vertex ()) R hR r,
    show (starRayGraph Ray).rayOrigin r = () from rfl,
    dirichletGreen_starRayGraph_center Ray R hR, div_self hR.ne']

/-- Nontrivial positive witness for `IsDirichletGreen` on `starRayGraph Bool`. -/
theorem exists_isDirichletGreen_nontrivial :
    ∃ (g : ((starRayGraph Bool).truncateRays 1 zero_lt_one).Point → ℝ),
      Nontrivial ((starRayGraph Bool).truncateRays 1 zero_lt_one).Point ∧
        (starRayGraph Bool).IsDirichletGreen (.vertex ()) 1 zero_lt_one g ∧
        g (.vertex (.inl ())) = 1 :=
  ⟨(starRayGraph Bool).dirichletGreen (.vertex ()) 1 zero_lt_one,
    ⟨⟨.vertex (.inl ()), .vertex (.inr false), fun h ↦ by cases Point.vertex.inj h⟩⟩,
    (starRayGraph Bool).isDirichletGreen_dirichletGreen (.vertex ()) 1 zero_lt_one,
    dirichletGreen_starRayGraph_center Bool 1 zero_lt_one⟩

/-- Nontrivial negative witness for `IsDirichletGreen` on `starRayGraph Bool`. -/
theorem exists_not_isDirichletGreen_nontrivial :
    ∃ (g : ((starRayGraph Bool).truncateRays 1 zero_lt_one).Point → ℝ),
      Nontrivial ((starRayGraph Bool).truncateRays 1 zero_lt_one).Point ∧
        ¬ (starRayGraph Bool).IsDirichletGreen (.vertex ()) 1 zero_lt_one g := by
  refine ⟨fun _ ↦ 0,
    ⟨⟨.vertex (.inl ()), .vertex (.inr false), fun h ↦ by cases Point.vertex.inj h⟩⟩,
    fun h ↦ ?_⟩
  have hbase := h.2.2.2; rw [paLaplacian_const, zero_apply] at hbase; norm_num at hbase
end StarRayWitness

end MetricGraph
