module

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import PaperLib.Combinatorics.Grid.InfinitePath
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Tactic.Abel

/-!
# Monophonic Convexity, Simplicial Extreme Points, and the Farber–Jamison Theorem

This module develops monophonic (induced-path) convexity on canonical `SimpleGraph V` carriers
following Jamison (1982), Farber–Jamison (1986), Duchet (1988), and Pelayo (2013), connecting
induced-path intervals in `PaperLib.Combinatorics.GraphConvexity.ChordalPaths` and abstract
convexity spaces in `PaperLib.Combinatorics.GraphConvexity.Basic` to chordal graph structure:

1. **Monophonic intervals, one-step closure, convexity space, hulls, and extreme points
   (`def:gc_monophonic_convexity`, `prop:gc_monophonic_basic`)**:
   - Monophonic interval `SimpleGraph.monophonicInterval G u v` of vertices lying on induced paths
     between `u` and `v`, with diagonal, symmetry, edge, reachability, and non-reachability laws.
   - One-step monophonic interval operator `SimpleGraph.monophonicStep G W`, monophonically convex
     sets `SimpleGraph.IsMonophonicConvex G S`, and the convexity family
     `SimpleGraph.monophonicConvexity G`, forming an abstract convexity space on arbitrary
     (possibly infinite) vertex types (`SimpleGraph.isConvexityFamily_monophonicConvexity`).
   - Monophonic convex hull `SimpleGraph.monophonicHull G W`, extreme-point operator
     `SimpleGraph.monophonicExt G S`, simplicial characterization of extreme points on
     monophonically convex sets
     (`SimpleGraph.IsMonophonicConvex.mem_monophonicExt_iff_isSimplicial`), specialization to
     `Set.univ` (`SimpleGraph.mem_monophonicExt_univ_iff_isSimplicial`), induced simpliciality of
     hull extreme points (`SimpleGraph.mem_monophonicExt_monophonicHull_isSimplicial`), and
     monophonic convex geometries (`SimpleGraph.IsMonophonicConvexGeometry`).
2. **Farber–Jamison monophonic convexity theorem (`thm:gc_farber_jamison_monophonic`)**:
   - Unconditional chordality of monophonic convex geometries on arbitrary vertex types
     (`SimpleGraph.IsMonophonicConvexGeometry.isChordal`), via unconditional hull–extreme inclusion
     applied to induced cycle embeddings.
   - Single-step extreme-point generation `G.monophonicStep (G.monophonicExt S) = S` on finite
     chordal graphs (`SimpleGraph.IsChordal.monophonicStep_monophonicExt_eq`), full equivalence
     between finite monophonic convex geometries and chordal graphs
     (`SimpleGraph.isMonophonicConvexGeometry_iff_isChordal`), and the anti-exchange equivalence
     (`SimpleGraph.hasAntiExchange_monophonicConvexity_iff_isChordal`).
3. **Benchmark graph witnesses (`prop:gc_monophonic_witnesses`)**:
   - Four-cycle `cycleGraph 4` (reusing `SimpleGraph.not_isChordal_cycleGraph_four` from
     `PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`): empty extreme-point set on
     `Set.univ`, failure of `IsMonophonicConvexGeometry`, and explicit violation of anti-exchange on
     the convex edge `{0, 1}` with vertices `2` and `3`.
   - Diamond graph `SimpleGraph.diamondGraph` (reusing `SimpleGraph.diamondGraph` and
     `SimpleGraph.isChordal_diamondGraph` from
     `PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`): monophonic convex geometry with
     `monophonicExt Set.univ = {0, 3}` and `monophonicStep {0, 3} = Set.univ`.
   - Five-vertex gem graph `SimpleGraph.fiveVertexGem` (`P₄` with universal apex `4`): chordal and
     monophonic convex geometry with `monophonicExt Set.univ = {0, 3}`,
     `monophonicStep {0, 3} = Set.univ`, `dist 0 3 = 2`, and geodesic closure of `{0, 3, 4}`
     strictly inside `Set.univ` (`SimpleGraph.geodesic_closed_fiveVertexGem_zero_three_four`).

## Main declarations

- `SimpleGraph.monophonicInterval`, `SimpleGraph.monophonicStep`,
  `SimpleGraph.IsMonophonicConvex`, `SimpleGraph.monophonicConvexity`,
  `SimpleGraph.isConvexityFamily_monophonicConvexity`
- `SimpleGraph.monophonicHull`, `SimpleGraph.monophonicExt`,
  `SimpleGraph.IsMonophonicConvex.mem_monophonicExt_iff_isSimplicial`,
  `SimpleGraph.mem_monophonicExt_univ_iff_isSimplicial`,
  `SimpleGraph.mem_monophonicExt_monophonicHull_isSimplicial`,
  `SimpleGraph.IsMonophonicConvexGeometry`
- `SimpleGraph.IsMonophonicConvexGeometry.isChordal`,
  `SimpleGraph.IsChordal.monophonicStep_monophonicExt_eq`,
  `SimpleGraph.IsChordal.isMonophonicConvexGeometry`,
  `SimpleGraph.isMonophonicConvexGeometry_iff_isChordal`,
  `SimpleGraph.hasAntiExchange_monophonicConvexity_iff_isChordal`
- `SimpleGraph.monophonicExt_cycleGraph_four_univ`,
  `SimpleGraph.not_isMonophonicConvexGeometry_cycleGraph_four`,
  `SimpleGraph.not_hasAntiExchange_monophonicConvexity_cycleGraph_four`,
  `SimpleGraph.isMonophonicConvexGeometry_diamondGraph`,
  `SimpleGraph.monophonicExt_diamondGraph_univ`,
  `SimpleGraph.monophonicStep_diamondGraph_zero_three`,
  `SimpleGraph.fiveVertexGem`, `SimpleGraph.isChordal_fiveVertexGem`,
  `SimpleGraph.isMonophonicConvexGeometry_fiveVertexGem`,
  `SimpleGraph.monophonicExt_fiveVertexGem_univ`,
  `SimpleGraph.monophonicStep_fiveVertexGem_zero_three`,
  `SimpleGraph.dist_fiveVertexGem_zero_three`,
  `SimpleGraph.geodesic_closed_fiveVertexGem_zero_three_four`

## References

* Marisa Gutierrez, Fábio Protti, Silvia B. Tondato, *Convex geometries over induced paths with
  bounded length*, arXiv:2203.05588 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Monophonic Intervals, One-Step Closure, Hulls, and Simplicial Extreme Points -/

section MonophonicConvexity

variable {V : Type*} {G : SimpleGraph V}

/-- The *monophonic interval* `G.monophonicInterval u v` between vertices `u` and `v` in a simple
graph `G`, consisting of all vertices `z : V` lying on the support of at least one induced path
from `u` to `v` in `G`. -/
def monophonicInterval (G : SimpleGraph V) (u v : V) : Set V :=
  {z : V | ∃ p : G.Walk u v, p.IsInducedPath ∧ z ∈ p.support}

/-- Definitional equality for `SimpleGraph.monophonicInterval`. -/
theorem monophonicInterval_def (G : SimpleGraph V) (u v : V) :
    G.monophonicInterval u v = {z : V | ∃ p : G.Walk u v, p.IsInducedPath ∧ z ∈ p.support} :=
  rfl

@[simp, grind =]
theorem mem_monophonicInterval_iff {u v z : V} :
    z ∈ G.monophonicInterval u v ↔ ∃ p : G.Walk u v, p.IsInducedPath ∧ z ∈ p.support :=
  Iff.rfl

/-- The monophonic interval between a vertex `u` and itself is the singleton `{u}`. -/
@[simp]
theorem monophonicInterval_self (G : SimpleGraph V) (u : V) :
    G.monophonicInterval u u = {u} := by
  ext z
  simp only [mem_monophonicInterval_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨p, hp, hz⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨.nil, Walk.isInducedPath_nil z, by simp⟩⟩
  cases p with
  | nil => simpa using hz
  | cons hadj q =>
    exact False.elim (((Walk.cons_isPath_iff hadj q).mp hp.isPath).2 q.end_mem_support)

/-- Symmetry of the monophonic interval in its endpoints. -/
theorem monophonicInterval_comm (G : SimpleGraph V) (u v : V) :
    G.monophonicInterval u v = G.monophonicInterval v u := by
  have sub {a b : V} : G.monophonicInterval a b ⊆ G.monophonicInterval b a :=
    fun _ ⟨p, hp, hz⟩ ↦ ⟨p.reverse, hp.reverse, by simpa using hz⟩
  exact Set.Subset.antisymm sub sub

/-- For any edge `G.Adj u v`, the monophonic interval `G.monophonicInterval u v` equals `{u, v}`. -/
theorem Adj.monophonicInterval_eq {u v : V} (h : G.Adj u v) :
    G.monophonicInterval u v = {u, v} := by
  ext z
  simp only [mem_monophonicInterval_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨p, hp, hz⟩ ↦ ?_, fun hzv ↦ ?_⟩
  · rw [hp.support_eq_of_adj h] at hz
    simpa using hz
  · rcases hzv with rfl | rfl
    · exact ⟨h.toWalk, h.isInducedPath_toWalk, by simp⟩
    · exact ⟨h.toWalk, h.isInducedPath_toWalk, by simp⟩

/-- If `u` and `v` are reachable in `G`, then `u ∈ G.monophonicInterval u v`. -/
theorem Reachable.left_mem_monophonicInterval {u v : V} (hr : G.Reachable u v) :
    u ∈ G.monophonicInterval u v := by
  obtain ⟨p, hp, -⟩ := hr.exists_isInducedPath_length_eq_dist
  exact ⟨p, hp, p.start_mem_support⟩

/-- If `u` and `v` are reachable in `G`, then `v ∈ G.monophonicInterval u v`. -/
theorem Reachable.right_mem_monophonicInterval {u v : V} (hr : G.Reachable u v) :
    v ∈ G.monophonicInterval u v := by
  obtain ⟨p, hp, -⟩ := hr.exists_isInducedPath_length_eq_dist
  exact ⟨p, hp, p.end_mem_support⟩

/-- If `u` and `v` are not reachable in `G`, then `G.monophonicInterval u v = ∅`. -/
theorem monophonicInterval_eq_empty_of_not_reachable {u v : V} (hnr : ¬ G.Reachable u v) :
    G.monophonicInterval u v = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨p, _, _⟩ ↦ hnr ⟨p⟩

/-- The *one-step monophonic interval closure* `G.monophonicStep W` of `W : Set V`, defined as the
union of `G.monophonicInterval u v` over all pairs of endpoints `u, v ∈ W`. -/
def monophonicStep (G : SimpleGraph V) (W : Set V) : Set V :=
  ⋃ u ∈ W, ⋃ v ∈ W, G.monophonicInterval u v

/-- Definitional equality for `SimpleGraph.monophonicStep`. -/
theorem monophonicStep_def (G : SimpleGraph V) (W : Set V) :
    G.monophonicStep W = ⋃ u ∈ W, ⋃ v ∈ W, G.monophonicInterval u v :=
  rfl

@[simp, grind =]
theorem mem_monophonicStep_iff {W : Set V} {z : V} :
    z ∈ G.monophonicStep W ↔ ∃ u ∈ W, ∃ v ∈ W, z ∈ G.monophonicInterval u v := by
  simp [monophonicStep]

/-- Extensivity of the one-step monophonic interval operator: `W ⊆ G.monophonicStep W`. -/
theorem subset_monophonicStep (G : SimpleGraph V) (W : Set V) :
    W ⊆ G.monophonicStep W :=
  fun w hw ↦ mem_monophonicStep_iff.mpr ⟨w, hw, w, hw, by simp⟩

/-- Absorptive union identity `W ∪ G.monophonicStep W = G.monophonicStep W`. -/
theorem union_monophonicStep_eq (G : SimpleGraph V) (W : Set V) :
    W ∪ G.monophonicStep W = G.monophonicStep W :=
  Set.union_eq_right.mpr (G.subset_monophonicStep W)

/-- Monotonicity of `SimpleGraph.monophonicStep` with respect to set inclusion. -/
@[gcongr]
theorem monophonicStep_mono {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) :
    G.monophonicStep W₁ ⊆ G.monophonicStep W₂ :=
  fun _ hz ↦
    let ⟨u, hu, v, hv, hzv⟩ := mem_monophonicStep_iff.mp hz
    mem_monophonicStep_iff.mpr ⟨u, h hu, v, h hv, hzv⟩

@[simp]
theorem monophonicStep_empty (G : SimpleGraph V) : G.monophonicStep ∅ = ∅ := by
  ext
  simp

@[simp]
theorem monophonicStep_univ (G : SimpleGraph V) : G.monophonicStep Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_monophonicStep Set.univ)

/-- A subset `S : Set V` is *monophonically convex* in `G` if `G.monophonicInterval u v ⊆ S` for all
`u, v ∈ S`. -/
def IsMonophonicConvex (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.monophonicInterval u v ⊆ S

/-- Definitional equality for `SimpleGraph.IsMonophonicConvex`. -/
theorem isMonophonicConvex_def (G : SimpleGraph V) (S : Set V) :
    G.IsMonophonicConvex S = (∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.monophonicInterval u v ⊆ S) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsMonophonicConvex`. -/
@[grind =]
theorem isMonophonicConvex_iff {S : Set V} :
    G.IsMonophonicConvex S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.monophonicInterval u v ⊆ S :=
  Iff.rfl

/-- A subset `S : Set V` is monophonically convex in `G` if and only if `G.monophonicStep S = S`. -/
theorem isMonophonicConvex_iff_monophonicStep_eq {S : Set V} :
    G.IsMonophonicConvex S ↔ G.monophonicStep S = S :=
  ⟨fun hS ↦ Set.Subset.antisymm
      (fun _ hz ↦ let ⟨_, hu, _, hv, hzv⟩ := mem_monophonicStep_iff.mp hz; hS hu hv hzv)
      (G.subset_monophonicStep S),
    fun hEq _ _ hu hv _ hz ↦ hEq ▸ mem_monophonicStep_iff.mpr ⟨_, hu, _, hv, hz⟩⟩

/-- Pathwise characterization of `SimpleGraph.IsMonophonicConvex`: `S` is monophonically convex iff
every induced path in `G` with endpoints in `S` has its entire support contained in `S`. -/
theorem isMonophonicConvex_iff_forall_isInducedPath {S : Set V} :
    G.IsMonophonicConvex S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ ⦃p : G.Walk u v⦄, p.IsInducedPath →
        ∀ ⦃z : V⦄, z ∈ p.support → z ∈ S :=
  ⟨fun hS _ _ hu hv p hp _ hz ↦ hS hu hv (mem_monophonicInterval_iff.mpr ⟨p, hp, hz⟩),
    fun h _ _ hu hv _ hz ↦
      let ⟨_, hp, hzp⟩ := mem_monophonicInterval_iff.mp hz
      h hu hv hp hzp⟩

@[simp]
theorem isMonophonicConvex_empty (G : SimpleGraph V) : G.IsMonophonicConvex ∅ :=
  fun _ _ hu ↦ False.elim hu

@[simp]
theorem isMonophonicConvex_univ (G : SimpleGraph V) : G.IsMonophonicConvex Set.univ :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Every clique `S` in `G` is monophonically convex. -/
theorem IsClique.isMonophonicConvex {S : Set V} (hS : G.IsClique S) :
    G.IsMonophonicConvex S := by
  intro u v hu hv z hz
  by_cases huv : u = v
  · subst huv
    rw [monophonicInterval_self, Set.mem_singleton_iff] at hz
    exact hz ▸ hu
  · rw [(hS hu hv huv).monophonicInterval_eq] at hz
    rcases hz with rfl | rfl <;> assumption

@[simp]
theorem isMonophonicConvex_singleton (G : SimpleGraph V) (u : V) :
    G.IsMonophonicConvex {u} :=
  (isClique_singleton u).isMonophonicConvex

/-- Binary intersection of monophonically convex sets is monophonically convex. -/
theorem IsMonophonicConvex.inter {S T : Set V} (hS : G.IsMonophonicConvex S)
    (hT : G.IsMonophonicConvex T) : G.IsMonophonicConvex (S ∩ T) :=
  fun _ _ ⟨huS, huT⟩ ⟨hvS, hvT⟩ _ hz ↦ ⟨hS huS hvS hz, hT huT hvT hz⟩

/-- The *monophonic convexity family* `G.monophonicConvexity : Set (Set V)` of all monophonically
convex subsets of `G`. -/
def monophonicConvexity (G : SimpleGraph V) : Set (Set V) :=
  {S : Set V | G.IsMonophonicConvex S}

/-- Definitional equality for `SimpleGraph.monophonicConvexity`. -/
theorem monophonicConvexity_def (G : SimpleGraph V) :
    G.monophonicConvexity = {S : Set V | G.IsMonophonicConvex S} :=
  rfl

@[simp, grind =]
theorem mem_monophonicConvexity_iff {S : Set V} :
    S ∈ G.monophonicConvexity ↔ G.IsMonophonicConvex S :=
  Iff.rfl

/-- For every simple graph `G` (on an arbitrary, not necessarily finite vertex type `V`), the
monophonic convexity family `G.monophonicConvexity` forms an abstract convexity space. -/
theorem isConvexityFamily_monophonicConvexity (G : SimpleGraph V) :
    Set.IsConvexityFamily G.monophonicConvexity := by
  rw [Set.isConvexityFamily_iff]
  refine ⟨by simp, by simp, fun D _ hDC ↦ ?_, fun D _ hDC hch ↦ ?_⟩
  · rw [mem_monophonicConvexity_iff]
    intro u v hu hv z hz
    rw [Set.mem_sInter] at hu hv ⊢
    intro S hSD
    exact (mem_monophonicConvexity_iff.mp (hDC hSD)) (hu S hSD) (hv S hSD) hz
  · rw [mem_monophonicConvexity_iff]
    intro u v hu hv z hz
    obtain ⟨S₁, hS₁D, huS₁⟩ := Set.mem_sUnion.mp hu
    obtain ⟨S₂, hS₂D, hvS₂⟩ := Set.mem_sUnion.mp hv
    rcases hch.total hS₁D hS₂D with h12 | h21
    · exact Set.mem_sUnion_of_mem
        ((mem_monophonicConvexity_iff.mp (hDC hS₂D)) (h12 huS₁) hvS₂ hz) hS₂D
    · exact Set.mem_sUnion_of_mem
        ((mem_monophonicConvexity_iff.mp (hDC hS₁D)) huS₁ (h21 hvS₂) hz) hS₁D

/-- The *monophonic convex hull* `G.monophonicHull W` of `W : Set V`, defined as the abstract convex
hull `Set.convexityHull G.monophonicConvexity W`. -/
def monophonicHull (G : SimpleGraph V) (W : Set V) : Set V :=
  Set.convexityHull G.monophonicConvexity W

/-- Definitional equality for `SimpleGraph.monophonicHull`. -/
theorem monophonicHull_def (G : SimpleGraph V) (W : Set V) :
    G.monophonicHull W = Set.convexityHull G.monophonicConvexity W :=
  rfl

/-- Membership characterization for `SimpleGraph.monophonicHull`: `x ∈ G.monophonicHull W` iff `x`
belongs to every monophonically convex superset of `W`. -/
@[grind =]
theorem mem_monophonicHull_iff {W : Set V} {x : V} :
    x ∈ G.monophonicHull W ↔ ∀ ⦃T : Set V⦄, G.IsMonophonicConvex T → W ⊆ T → x ∈ T := by
  rw [monophonicHull_def, Set.mem_convexityHull_iff]
  simp only [mem_monophonicConvexity_iff]

/-- Extensivity of `SimpleGraph.monophonicHull`: `W ⊆ G.monophonicHull W`. -/
theorem subset_monophonicHull (G : SimpleGraph V) (W : Set V) :
    W ⊆ G.monophonicHull W :=
  Set.subset_convexityHull G.monophonicConvexity W

/-- The one-step monophonic interval closure `G.monophonicStep W` is contained in the monophonic
convex hull `G.monophonicHull W`. -/
theorem monophonicStep_subset_monophonicHull (G : SimpleGraph V) (W : Set V) :
    G.monophonicStep W ⊆ G.monophonicHull W := by
  intro z hz
  obtain ⟨u, hu, v, hv, hzv⟩ := mem_monophonicStep_iff.mp hz
  rw [mem_monophonicHull_iff]
  exact fun _ hT hWT ↦ hT (hWT hu) (hWT hv) hzv

/-- Minimality of `SimpleGraph.monophonicHull`: if `W ⊆ S` and `G.IsMonophonicConvex S`, then
`G.monophonicHull W ⊆ S`. -/
theorem monophonicHull_min {W S : Set V} (hWS : W ⊆ S) (hS : G.IsMonophonicConvex S) :
    G.monophonicHull W ⊆ S :=
  Set.convexityHull_min hWS hS

/-- Monotonicity of `SimpleGraph.monophonicHull` with respect to set inclusion. -/
@[gcongr]
theorem monophonicHull_mono {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) :
    G.monophonicHull W₁ ⊆ G.monophonicHull W₂ :=
  Set.convexityHull_mono h

/-- Every monophonic convex hull `G.monophonicHull W` is monophonically convex in `G`. -/
@[simp]
theorem isMonophonicConvex_monophonicHull (G : SimpleGraph V) (W : Set V) :
    G.IsMonophonicConvex (G.monophonicHull W) :=
  Set.convexityHull_mem G.isConvexityFamily_monophonicConvexity W

/-- Every monophonically convex set equals its own monophonic convex hull. -/
theorem monophonicHull_eq_self {S : Set V} (hS : G.IsMonophonicConvex S) :
    G.monophonicHull S = S :=
  Set.convexityHull_eq_self hS

/-- A subset `S : Set V` satisfies `G.monophonicHull S = S` if and only if `S` is monophonically
convex in `G`. -/
theorem monophonicHull_eq_self_iff {S : Set V} :
    G.monophonicHull S = S ↔ G.IsMonophonicConvex S :=
  Set.convexityHull_eq_self_iff G.isConvexityFamily_monophonicConvexity

@[simp]
theorem monophonicHull_empty (G : SimpleGraph V) : G.monophonicHull ∅ = ∅ :=
  Set.convexityHull_empty G.isMonophonicConvex_empty

@[simp]
theorem monophonicHull_univ (G : SimpleGraph V) : G.monophonicHull Set.univ = Set.univ :=
  Set.convexityHull_univ G.monophonicConvexity

@[simp]
theorem monophonicHull_idem (G : SimpleGraph V) (W : Set V) :
    G.monophonicHull (G.monophonicHull W) = G.monophonicHull W :=
  Set.convexityHull_idem G.isConvexityFamily_monophonicConvexity W

/-- The *monophonic extreme-point set* `G.monophonicExt S` of `S : Set V`, defined as
`Set.convexityExt G.monophonicConvexity S = {x ∈ S | G.IsMonophonicConvex (S \ {x})}`. -/
def monophonicExt (G : SimpleGraph V) (S : Set V) : Set V :=
  Set.convexityExt G.monophonicConvexity S

/-- Definitional equality for `SimpleGraph.monophonicExt`. -/
theorem monophonicExt_def (G : SimpleGraph V) (S : Set V) :
    G.monophonicExt S = Set.convexityExt G.monophonicConvexity S :=
  rfl

@[simp, grind =]
theorem mem_monophonicExt_iff {S : Set V} {x : V} :
    x ∈ G.monophonicExt S ↔ x ∈ S ∧ G.IsMonophonicConvex (S \ {x}) := by
  rw [monophonicExt_def, Set.mem_convexityExt_iff, mem_monophonicConvexity_iff]

/-- Every monophonic extreme point of `S` belongs to `S`. -/
theorem monophonicExt_subset (G : SimpleGraph V) (S : Set V) :
    G.monophonicExt S ⊆ S :=
  Set.convexityExt_subset G.monophonicConvexity S

@[simp]
theorem monophonicExt_empty (G : SimpleGraph V) : G.monophonicExt ∅ = ∅ :=
  Set.convexityExt_empty G.monophonicConvexity

/-- Unconditional hull–extreme inclusion for monophonic convexity: every extreme point of
`G.monophonicHull W` belongs to `W`. -/
theorem monophonicExt_monophonicHull_subset (G : SimpleGraph V) (W : Set V) :
    G.monophonicExt (G.monophonicHull W) ⊆ W :=
  Set.convexityExt_convexityHull_subset G.monophonicConvexity W

/-- **Simplicial characterization of monophonic extreme points**: for any monophonically convex set
`S` in `G` and any vertex `x : V`, `x` is an extreme point of `S` in the monophonic convexity of `G`
if and only if `x ∈ S` and `⟨x, hx⟩` is simplicial in the induced subgraph `G.induce S`. -/
theorem IsMonophonicConvex.mem_monophonicExt_iff_isSimplicial {S : Set V}
    (hS : G.IsMonophonicConvex S) {x : V} :
    x ∈ G.monophonicExt S ↔ ∃ hx : x ∈ S, (G.induce S).IsSimplicial ⟨x, hx⟩ := by
  rw [mem_monophonicExt_iff]
  refine ⟨fun ⟨hx, hSdiff⟩ ↦ ⟨hx, isSimplicial_iff.mpr fun a ha b hb hab ↦ ?_⟩,
    fun ⟨hx, hsimp⟩ ↦ ⟨hx, isMonophonicConvex_iff_forall_isInducedPath.mpr
      fun u v hu hv p hp z hz ↦ ?_⟩⟩
  · change G.Adj a.val b.val
    have hxa : G.Adj x a.val := ha
    have hxb : G.Adj x b.val := hb
    by_contra hnab
    let q : G.Walk a.val b.val := Walk.cons hxa.symm (Walk.cons hxb .nil)
    have hq : q.IsInducedPath :=
      (Walk.isInducedPath_cons_cons_nil_iff hxa.symm hxb).mpr
        ⟨Subtype.coe_ne_coe.mpr hab, hnab⟩
    have hxmem : x ∈ S \ {x} :=
      hSdiff ⟨a.property, hxa.ne'⟩ ⟨b.property, hxb.ne'⟩
        (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
    exact hxmem.2 rfl
  · have hpS : ∀ w ∈ p.support, w ∈ S := fun w hw ↦
      hS hu.1 hv.1 (mem_monophonicInterval_iff.mpr ⟨p, hp, hw⟩)
    refine ⟨hpS z hz, fun hzx ↦ ?_⟩
    subst hzx
    have hmap : (p.induce S hpS).map (Embedding.induce S).toHom = p := Walk.map_induce p hpS
    have hmem_map : z ∈ ((p.induce S hpS).map (Embedding.induce S).toHom).support := by
      rwa [hmap]
    rw [Walk.support_map, List.mem_map] at hmem_map
    obtain ⟨y, hy_supp, hy_eq⟩ := hmem_map
    have hyx : y = ⟨z, hx⟩ := Subtype.ext hy_eq
    exact (hp.induce hpS).not_isSimplicial_of_mem_support (hyx ▸ hy_supp)
      (fun h ↦ hu.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h).symm))
      (fun h ↦ hv.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h).symm)) hsimp

/-- A vertex `x : V` is an extreme point of `Set.univ` in the monophonic convexity of `G` if and
only if `x` is simplicial in `G`.

Tagged `@[simp high]` so `x ∈ G.monophonicExt Set.univ` simplifies directly to `G.IsSimplicial x`
before `mem_monophonicExt_iff` expands the set-difference convexity condition. -/
@[simp high, grind =]
theorem mem_monophonicExt_univ_iff_isSimplicial {x : V} :
    x ∈ G.monophonicExt Set.univ ↔ G.IsSimplicial x := by
  rw [G.isMonophonicConvex_univ.mem_monophonicExt_iff_isSimplicial]
  simp only [Set.mem_univ, exists_true_left]
  exact ((induceUnivIso G).isSimplicial_iff ⟨x, trivial⟩).symm

/-- Every monophonic extreme point `u` of `G.monophonicHull W` belongs to `W` and is simplicial in
the induced subgraph `G.induce W`. -/
theorem mem_monophonicExt_monophonicHull_isSimplicial {W : Set V} {u : V}
    (hu : u ∈ G.monophonicExt (G.monophonicHull W)) :
    ∃ huW : u ∈ W, (G.induce W).IsSimplicial ⟨u, huW⟩ := by
  have huW : u ∈ W := G.monophonicExt_monophonicHull_subset W hu
  obtain ⟨huH, hsimpH⟩ :=
    (G.isMonophonicConvex_monophonicHull W).mem_monophonicExt_iff_isSimplicial.mp hu
  have hsub : W ⊆ G.monophonicHull W := G.subset_monophonicHull W
  refine ⟨huW, isSimplicial_iff.mpr fun a ha b hb hab ↦ ?_⟩
  exact isSimplicial_iff.mp hsimpH (x := ⟨a.val, hsub a.property⟩) ha (y :=
      ⟨b.val, hsub b.property⟩) hb
    (fun h ↦ hab (Subtype.ext (Subtype.mk.inj h)))

/-- A simple graph `G` is a *monophonic convex geometry* if its monophonic convexity family
`G.monophonicConvexity` is a convex geometry (`Set.IsConvexGeometryFamily`). -/
def IsMonophonicConvexGeometry (G : SimpleGraph V) : Prop :=
  Set.IsConvexGeometryFamily G.monophonicConvexity

/-- Definitional equality for `SimpleGraph.IsMonophonicConvexGeometry`. -/
theorem isMonophonicConvexGeometry_def (G : SimpleGraph V) :
    G.IsMonophonicConvexGeometry = Set.IsConvexGeometryFamily G.monophonicConvexity :=
  rfl

/-- Logical characterization of `SimpleGraph.IsMonophonicConvexGeometry`: `G` is a monophonic convex
geometry if and only if every monophonically convex set `S` in `G` equals the monophonic convex hull
of its extreme points. -/
@[grind =]
theorem isMonophonicConvexGeometry_iff :
    G.IsMonophonicConvexGeometry ↔
      ∀ ⦃S : Set V⦄, G.IsMonophonicConvex S → G.monophonicHull (G.monophonicExt S) = S := by
  rw [isMonophonicConvexGeometry_def, Set.isConvexGeometryFamily_iff]
  exact ⟨fun h _ hS ↦ h.2 hS, fun h ↦ ⟨G.isConvexityFamily_monophonicConvexity, fun _ hS ↦ h hS⟩⟩

end MonophonicConvexity

/-! ### 2. Farber–Jamison Monophonic Convexity Theorem -/

section FarberJamison

variable {V : Type*} {G : SimpleGraph V}

private lemma not_isSimplicial_cycleGraph {m : ℕ} (hm : 4 ≤ m) (v : Fin m) :
    ¬ (cycleGraph m).IsSimplicial v := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  intro hv
  have hmem_prev : v - 1 ∈ (cycleGraph ((n + 2) + 2)).neighborSet v := by
    rw [cycleGraph_neighborSet]
    exact Set.mem_insert _ _
  have hmem_next : v + 1 ∈ (cycleGraph ((n + 2) + 2)).neighborSet v := by
    rw [cycleGraph_neighborSet]
    exact Set.mem_insert_of_mem _ rfl
  have h1val : (1 : Fin (n + 4)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have h2val : ((1 : Fin (n + 4)) + 1).val = 2 := by
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
  have h3val : ((1 : Fin (n + 4)) + 1 + 1).val = 3 := by
    rw [Fin.val_add, h2val, h1val, Nat.mod_eq_of_lt (by omega)]
  have htwo : (v + 1) - (v - 1) = 1 + 1 := by abel
  have hne : v - 1 ≠ v + 1 := fun heq ↦ by
    have hdiff : (v + 1) - (v - 1) = 0 := sub_eq_zero.mpr heq.symm
    rw [htwo] at hdiff
    have := congrArg Fin.val hdiff
    rw [h2val, Fin.val_zero] at this; omega
  have hadj := isSimplicial_iff.mp hv hmem_prev hmem_next hne
  rw [cycleGraph_adj] at hadj
  rcases hadj with hsub1 | hsub2
  · have hzero : ((v + 1) - (v - 1)) + ((v - 1) - (v + 1)) = 0 := by abel
    rw [htwo, hsub1] at hzero
    have := congrArg Fin.val hzero
    rw [h3val, Fin.val_zero] at this; omega
  · rw [htwo] at hsub2
    have := congrArg Fin.val hsub2
    rw [h2val, h1val] at this; omega

/-- **Farber–Jamison Theorem (unconditional forward direction)**: every monophonic convex geometry
`G : SimpleGraph V` (on a finite or infinite vertex type `V`) is chordal. -/
theorem IsMonophonicConvexGeometry.isChordal (hG : G.IsMonophonicConvexGeometry) :
    G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  let W : Set V := Set.range f
  have hne : (G.monophonicHull W).Nonempty :=
    ⟨f ⟨0, by omega⟩, G.subset_monophonicHull W ⟨⟨0, by omega⟩, rfl⟩⟩
  have hCG : Set.IsConvexGeometryFamily G.monophonicConvexity := hG
  obtain ⟨u, hu⟩ := hCG.convexityExt_nonempty (G.isMonophonicConvex_monophonicHull W) hne
  obtain ⟨huW, hsimpW⟩ := mem_monophonicExt_monophonicHull_isSimplicial hu
  obtain ⟨i, hi⟩ := id huW
  have hiso : f.isoInduceRange i = ⟨u, huW⟩ := Subtype.ext hi
  rw [← hiso, f.isoInduceRange.isSimplicial_iff i] at hsimpW
  exact not_isSimplicial_cycleGraph hm i hsimpW

/-- **Farber–Jamison One-Step Extreme Generation**: in any chordal simple graph `G` on a finite
vertex type `V`, every monophonically convex subset `S : Set V` is generated from its extreme points
in a single application of `SimpleGraph.monophonicStep`:
`G.monophonicStep (G.monophonicExt S) = S`. -/
theorem IsChordal.monophonicStep_monophonicExt_eq [Finite V] (hG : G.IsChordal) {S : Set V}
    (hS : G.IsMonophonicConvex S) :
    G.monophonicStep (G.monophonicExt S) = S := by
  apply Set.Subset.antisymm
  · exact (G.monophonicStep_subset_monophonicHull (G.monophonicExt S)).trans
      (G.monophonicHull_min (G.monophonicExt_subset S) hS)
  · intro x hx
    obtain ⟨s₁, s₂, hs₁, hs₂, p, hp, hxmem⟩ :=
      (hG.induce S).exists_isInducedPath_between_isSimplicial ⟨x, hx⟩
    have hs₁_ext : s₁.val ∈ G.monophonicExt S :=
      hS.mem_monophonicExt_iff_isSimplicial.mpr ⟨s₁.property, hs₁⟩
    have hs₂_ext : s₂.val ∈ G.monophonicExt S :=
      hS.mem_monophonicExt_iff_isSimplicial.mpr ⟨s₂.property, hs₂⟩
    let q := p.map (Embedding.induce S).toHom
    have hxq : x ∈ q.support := by
      rw [Walk.support_map, List.mem_map]
      exact ⟨⟨x, hx⟩, hxmem, rfl⟩
    exact mem_monophonicStep_iff.mpr ⟨s₁.val, hs₁_ext, s₂.val, hs₂_ext,
      mem_monophonicInterval_iff.mpr ⟨q, hp.map_embedding (Embedding.induce S), hxq⟩⟩

/-- **Farber–Jamison Theorem (backward direction)**: every chordal simple graph `G` on a finite
vertex type `V` is a monophonic convex geometry. -/
theorem IsChordal.isMonophonicConvexGeometry [Finite V] (hG : G.IsChordal) :
    G.IsMonophonicConvexGeometry := by
  rw [isMonophonicConvexGeometry_iff]
  intro S hS
  apply Set.Subset.antisymm (G.monophonicHull_min (G.monophonicExt_subset S) hS)
  calc
    S = G.monophonicStep (G.monophonicExt S) := (hG.monophonicStep_monophonicExt_eq hS).symm
    _ ⊆ G.monophonicHull (G.monophonicExt S) := G.monophonicStep_subset_monophonicHull _

/-- **Farber–Jamison Monophonic Convexity Theorem** (Farber–Jamison, 1986): a simple graph `G` on a
finite vertex type `V` is a monophonic convex geometry if and only if `G` is chordal. -/
theorem isMonophonicConvexGeometry_iff_isChordal [Finite V] :
    G.IsMonophonicConvexGeometry ↔ G.IsChordal :=
  ⟨IsMonophonicConvexGeometry.isChordal, IsChordal.isMonophonicConvexGeometry⟩

/-- Every monophonic convex geometry satisfies the anti-exchange property on its monophonic
convexity family. -/
theorem IsMonophonicConvexGeometry.hasAntiExchange (hG : G.IsMonophonicConvexGeometry) :
    Set.HasAntiExchange G.monophonicConvexity :=
  Set.IsConvexGeometryFamily.hasAntiExchange hG

/-- **Farber–Jamison Anti-Exchange Characterization**: on a finite vertex type `V`, the monophonic
convexity `G.monophonicConvexity` satisfies `Set.HasAntiExchange` if and only if `G` is chordal. -/
theorem hasAntiExchange_monophonicConvexity_iff_isChordal [Finite V] :
    Set.HasAntiExchange G.monophonicConvexity ↔ G.IsChordal := by
  rw [← Set.isConvexGeometryFamily_iff_hasAntiExchange G.isConvexityFamily_monophonicConvexity,
    ← isMonophonicConvexGeometry_def, isMonophonicConvexGeometry_iff_isChordal]

end FarberJamison

/-! ### 3. Benchmark Graph Witnesses: Four-Cycle, Diamond, and Five-Vertex Gem -/

section BenchmarkWitnesses

/-! #### 3a. Four-cycle `cycleGraph 4` -/

/-- The four-cycle `cycleGraph 4` has no monophonic extreme points on `Set.univ`. -/
theorem monophonicExt_cycleGraph_four_univ :
    (cycleGraph 4).monophonicExt Set.univ = ∅ := by
  ext v
  simp [not_isSimplicial_cycleGraph_four v]

/-- In `cycleGraph 4`, the monophonic convex hull of the extreme points of `Set.univ` is `∅`. -/
theorem monophonicHull_monophonicExt_cycleGraph_four_univ :
    (cycleGraph 4).monophonicHull ((cycleGraph 4).monophonicExt Set.univ) = ∅ := by
  rw [monophonicExt_cycleGraph_four_univ, monophonicHull_empty]

/-- The four-cycle `cycleGraph 4` is not a monophonic convex geometry. -/
theorem not_isMonophonicConvexGeometry_cycleGraph_four :
    ¬ (cycleGraph 4).IsMonophonicConvexGeometry :=
  fun h ↦ not_isChordal_cycleGraph_four h.isChordal

/-- The edge `{0, 1}` is monophonically convex in `cycleGraph 4`. -/
theorem isMonophonicConvex_cycleGraph_four_zero_one :
    (cycleGraph 4).IsMonophonicConvex ({0, 1} : Set (Fin 4)) :=
  IsClique.isMonophonicConvex fun x hx y hy hne ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (hne rfl).elim | decide

/-- In `cycleGraph 4`, adjoining `3` to `{0, 1}` yields monophonic convex hull `Set.univ` via the
induced path `1 - 2 - 3`. -/
theorem monophonicHull_cycleGraph_four_zero_one_three :
    (cycleGraph 4).monophonicHull ({0, 1, 3} : Set (Fin 4)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hsub := (cycleGraph 4).subset_monophonicHull ({0, 1, 3} : Set (Fin 4))
  fin_cases x
  · exact hsub (by simp)
  · exact hsub (by simp)
  · let p : (cycleGraph 4).Walk 1 3 :=
      Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
        (Walk.cons (by decide : (cycleGraph 4).Adj 2 3) .nil)
    have hp : p.IsInducedPath :=
      (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by decide, by decide⟩
    exact (cycleGraph 4).monophonicStep_subset_monophonicHull _
      (mem_monophonicStep_iff.mpr ⟨1, by simp, 3, by simp,
        mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩⟩)
  · exact hsub (by simp)

/-- In `cycleGraph 4`, adjoining `2` to `{0, 1}` yields monophonic convex hull `Set.univ` via the
induced path `0 - 3 - 2`. -/
theorem monophonicHull_cycleGraph_four_zero_one_two :
    (cycleGraph 4).monophonicHull ({0, 1, 2} : Set (Fin 4)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hsub := (cycleGraph 4).subset_monophonicHull ({0, 1, 2} : Set (Fin 4))
  fin_cases x
  · exact hsub (by simp)
  · exact hsub (by simp)
  · exact hsub (by simp)
  · let p : (cycleGraph 4).Walk 0 2 :=
      Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
        (Walk.cons (by decide : (cycleGraph 4).Adj 3 2) .nil)
    have hp : p.IsInducedPath :=
      (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by decide, by decide⟩
    exact (cycleGraph 4).monophonicStep_subset_monophonicHull _
      (mem_monophonicStep_iff.mpr ⟨0, by simp, 2, by simp,
        mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩⟩)

/-- The monophonic convexity of `cycleGraph 4` violates `Set.HasAntiExchange`, explicitly witnessed
on the monophonically convex edge `S = {0, 1}` with distinct outside vertices `x = 2` and `y = 3`.
-/
theorem not_hasAntiExchange_monophonicConvexity_cycleGraph_four :
    ¬ Set.HasAntiExchange (cycleGraph 4).monophonicConvexity := by
  intro hAE
  have hS : ({0, 1} : Set (Fin 4)) ∈ (cycleGraph 4).monophonicConvexity :=
    isMonophonicConvex_cycleGraph_four_zero_one
  have hins3 : insert (3 : Fin 4) ({0, 1} : Set (Fin 4)) = {0, 1, 3} := by
    ext z; fin_cases z <;> simp
  have hins2 : insert (2 : Fin 4) ({0, 1} : Set (Fin 4)) = {0, 1, 2} := by
    ext z; fin_cases z <;> simp
  have h2 : (2 : Fin 4) ∈
      Set.convexityHull (cycleGraph 4).monophonicConvexity (insert 3 {0, 1}) := by
    rw [← monophonicHull_def, hins3, monophonicHull_cycleGraph_four_zero_one_three]
    exact Set.mem_univ 2
  have h3 : (3 : Fin 4) ∈
      Set.convexityHull (cycleGraph 4).monophonicConvexity (insert 2 {0, 1}) := by
    rw [← monophonicHull_def, hins2, monophonicHull_cycleGraph_four_zero_one_two]
    exact Set.mem_univ 3
  exact Set.hasAntiExchange_iff.mp hAE hS (by decide) (by decide) (by decide) h2 h3

/-! #### 3b. Diamond graph `diamondGraph` -/

/-- The diamond graph `diamondGraph` (`K₄` minus edge `{0, 3}`) is a monophonic convex geometry. -/
theorem isMonophonicConvexGeometry_diamondGraph :
    diamondGraph.IsMonophonicConvexGeometry :=
  isChordal_diamondGraph.isMonophonicConvexGeometry

/-- The monophonic extreme points of `Set.univ` in `diamondGraph` are `{0, 3}`. -/
theorem monophonicExt_diamondGraph_univ :
    diamondGraph.monophonicExt Set.univ = {0, 3} := by
  ext x
  rw [mem_monophonicExt_univ_iff_isSimplicial]
  fin_cases x
  · simp [isSimplicial_diamondGraph_zero]
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
    exact not_adj_diamondGraph_zero_three
      (isSimplicial_iff.mp h (by decide : diamondGraph.Adj 1 0)
        (by decide : diamondGraph.Adj 1 3) (by decide))
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
    exact not_adj_diamondGraph_zero_three
      (isSimplicial_iff.mp h (by decide : diamondGraph.Adj 2 0)
        (by decide : diamondGraph.Adj 2 3) (by decide))
  · simp [isSimplicial_diamondGraph_three]

/-- In `diamondGraph`, the monophonic interval between `0` and `3` is `Set.univ` via `(0, 1, 3)` and
`(0, 2, 3)`. -/
theorem monophonicInterval_diamondGraph_zero_three :
    diamondGraph.monophonicInterval 0 3 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let p₁ : diamondGraph.Walk 0 3 :=
    Walk.cons (by decide : diamondGraph.Adj 0 1) (Walk.cons (by decide : diamondGraph.Adj 1 3) .nil)
  have hp₁ : p₁.IsInducedPath :=
    (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by decide, not_adj_diamondGraph_zero_three⟩
  let p₂ : diamondGraph.Walk 0 3 :=
    Walk.cons (by decide : diamondGraph.Adj 0 2) (Walk.cons (by decide : diamondGraph.Adj 2 3) .nil)
  have hp₂ : p₂.IsInducedPath :=
    (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by decide, not_adj_diamondGraph_zero_three⟩
  fin_cases x
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₁, hp₁, by simp [p₁]⟩

/-- In `diamondGraph`, one monophonic step on `{0, 3}` generates `Set.univ`. -/
theorem monophonicStep_diamondGraph_zero_three :
    diamondGraph.monophonicStep {0, 3} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine mem_monophonicStep_iff.mpr ⟨0, by simp, 3, by simp, ?_⟩
  rw [monophonicInterval_diamondGraph_zero_three]
  exact Set.mem_univ x

/-! #### 3c. Five-vertex gem graph `fiveVertexGem` -/

/-- The five-vertex *gem graph* `fiveVertexGem : SimpleGraph (Fin 5)` formed by the induced path
`0 - 1 - 2 - 3` together with a universal apex vertex `4` adjacent to `0, 1, 2, 3`. -/
def fiveVertexGem : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 4 ∨ v = 4 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.fiveVertexGem`. -/
instance instDecidableRelFiveVertexGem : DecidableRel fiveVertexGem.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 4 ∨ v = 4 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)))

/-- Definitional equality for `SimpleGraph.fiveVertexGem`. -/
theorem fiveVertexGem_def :
    fiveVertexGem =
      { Adj := fun (u v : Fin 5) ↦
          u ≠ v ∧ (u = 4 ∨ v = 4 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.fiveVertexGem`. -/
@[simp, grind =]
theorem fiveVertexGem_adj {u v : Fin 5} :
    fiveVertexGem.Adj u v ↔
      u ≠ v ∧ (u = 4 ∨ v = 4 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val) :=
  Iff.rfl

/-- The identity ordering `Equiv.refl (Fin 5)` is a perfect elimination ordering of
`fiveVertexGem`. -/
theorem isPerfectElimination_fiveVertexGem :
    fiveVertexGem.IsPerfectElimination (Equiv.refl (Fin 5)) := by
  intro i j k hij hik hjk hadj1 hadj2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- The five-vertex gem graph `fiveVertexGem` is chordal. -/
theorem isChordal_fiveVertexGem : fiveVertexGem.IsChordal :=
  isChordal_iff_exists_isPerfectElimination.mpr
    ⟨Equiv.refl (Fin 5), isPerfectElimination_fiveVertexGem⟩

/-- The five-vertex gem graph `fiveVertexGem` is a monophonic convex geometry. -/
theorem isMonophonicConvexGeometry_fiveVertexGem :
    fiveVertexGem.IsMonophonicConvexGeometry :=
  isChordal_fiveVertexGem.isMonophonicConvexGeometry

/-- The monophonic extreme points of `Set.univ` in `fiveVertexGem` are `{0, 3}`. -/
theorem monophonicExt_fiveVertexGem_univ :
    fiveVertexGem.monophonicExt Set.univ = {0, 3} := by
  ext x
  rw [mem_monophonicExt_univ_iff_isSimplicial]
  fin_cases x
  · refine ⟨fun _ ↦ by decide, fun _ ↦ isSimplicial_iff.mpr fun a ha b hb hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [mem_neighborSet]
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
    exact absurd (isSimplicial_iff.mp h (by decide : fiveVertexGem.Adj 1 0)
      (by decide : fiveVertexGem.Adj 1 2) (by decide)) (by decide)
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
    exact absurd (isSimplicial_iff.mp h (by decide : fiveVertexGem.Adj 2 1)
      (by decide : fiveVertexGem.Adj 2 3) (by decide)) (by decide)
  · refine ⟨fun _ ↦ by decide, fun _ ↦ isSimplicial_iff.mpr fun a ha b hb hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [mem_neighborSet]
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
    exact absurd (isSimplicial_iff.mp h (by decide : fiveVertexGem.Adj 4 0)
      (by decide : fiveVertexGem.Adj 4 2) (by decide)) (by decide)

/-- In `fiveVertexGem`, the monophonic interval between `0` and `3` is `Set.univ`, witnessed by the
length-`2` induced path `0 - 4 - 3` and the length-`3` induced path `0 - 1 - 2 - 3`. -/
theorem monophonicInterval_fiveVertexGem_zero_three :
    fiveVertexGem.monophonicInterval 0 3 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let p₂ : fiveVertexGem.Walk 0 3 :=
    Walk.cons (by decide : fiveVertexGem.Adj 0 4)
      (Walk.cons (by decide : fiveVertexGem.Adj 4 3) .nil)
  have hp₂ : p₂.IsInducedPath :=
    (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr ⟨by decide, by decide⟩
  let p₃ : fiveVertexGem.Walk 0 3 :=
    Walk.cons (by decide : fiveVertexGem.Adj 0 1)
      (Walk.cons (by decide : fiveVertexGem.Adj 1 2)
        (Walk.cons (by decide : fiveVertexGem.Adj 2 3) .nil))
  have hp₃ : p₃.IsInducedPath := by
    rw [Walk.isInducedPath_iff]
    refine ⟨Walk.IsPath.mk' (by decide), fun a ha b hb hadj ↦ ?_⟩
    simp only [p₃, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ha hb
    simp only [p₃, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact absurd hadj (by decide) | decide
  fin_cases x
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₃, hp₃, by simp [p₃]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₃, hp₃, by simp [p₃]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩
  · exact mem_monophonicInterval_iff.mpr ⟨p₂, hp₂, by simp [p₂]⟩

/-- In `fiveVertexGem`, one monophonic step on `{0, 3}` generates `Set.univ`. -/
theorem monophonicStep_fiveVertexGem_zero_three :
    fiveVertexGem.monophonicStep {0, 3} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine mem_monophonicStep_iff.mpr ⟨0, by simp, 3, by simp, ?_⟩
  rw [monophonicInterval_fiveVertexGem_zero_three]
  exact Set.mem_univ x

/-- The graph distance between `0` and `3` in `fiveVertexGem` is `2` (attained by `0 - 4 - 3`, so
the length-`3` induced path `0 - 1 - 2 - 3` is not a shortest path). -/
theorem dist_fiveVertexGem_zero_three :
    fiveVertexGem.dist 0 3 = 2 := by
  let p₂ : fiveVertexGem.Walk 0 3 :=
    Walk.cons (by decide : fiveVertexGem.Adj 0 4)
      (Walk.cons (by decide : fiveVertexGem.Adj 4 3) .nil)
  apply le_antisymm (dist_le p₂)
  obtain ⟨q, hq⟩ := p₂.reachable.exists_walk_length_eq_dist
  rw [← hq]
  cases q with
  | cons hadj r =>
    cases r with
    | nil => exact absurd hadj (by decide)
    | cons _ _ => simp [p₂]

/-- **Separation of monophonic and geodesic convexity on `fiveVertexGem`**: the proper subset
`{0, 3, 4}` containing `monophonicExt Set.univ = {0, 3}` is geodesically closed in `fiveVertexGem`
(every shortest walk with endpoints in `{0, 3, 4}` has its entire support in `{0, 3, 4}`), whereas
`fiveVertexGem.monophonicStep {0, 3} = Set.univ`. -/
theorem geodesic_closed_fiveVertexGem_zero_three_four :
    ∀ u ∈ ({0, 3, 4} : Set (Fin 5)), ∀ v ∈ ({0, 3, 4} : Set (Fin 5)),
      ∀ p : fiveVertexGem.Walk u v, p.length = fiveVertexGem.dist u v →
        ∀ w ∈ p.support, w ∈ ({0, 3, 4} : Set (Fin 5)) := by
  intro u hu v hv p hp w hw
  by_cases huv : u = v
  · subst huv
    rw [dist_self] at hp
    cases p with
    | nil => rw [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu
    | cons _ _ => exact absurd hp (by simp)
  · by_cases hadj : fiveVertexGem.Adj u v
    · have hle : p.length ≤ 1 := hp.trans_le (dist_le hadj.toWalk)
      cases p with
      | nil => exact (huv rfl).elim
      | cons _ q =>
        cases q with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          exact hw.elim (· ▸ hu) (· ▸ hv)
        | cons _ _ => simp at hle
    · have hpair : u = 0 ∧ v = 3 ∨ u = 3 ∧ v = 0 := by
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact (huv rfl).elim
          | exact (hadj (by decide)).elim
          | exact .inl ⟨rfl, rfl⟩
          | exact .inr ⟨rfl, rfl⟩
      have hdist_le : p.length ≤ 2 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hp, dist_fiveVertexGem_zero_three]
        · rw [hp, dist_comm, dist_fiveVertexGem_zero_three]
      cases p with
      | nil => exact (huv rfl).elim
      | cons h1 q =>
        cases q with
        | nil => exact (hadj h1).elim
        | cons h2 r =>
          cases r with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact hu
            · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases w <;>
                first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | simp
            · exact hv
          | cons _ _ => simp at hdist_le

end BenchmarkWitnesses

end SimpleGraph
