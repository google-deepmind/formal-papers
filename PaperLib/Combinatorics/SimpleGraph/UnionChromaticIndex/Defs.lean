module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Union Vertex-Distinguishing Edge Colorings: Definitions

This module develops the foundational definitions and basic structural API for union
vertex-distinguishing edge colorings of simple graphs, their empty-allowed variants, and the
associated open conjecture for forests.

Given an edge labeling `C : G.EdgeLabeling (Set α)` assigning a set of colors to each edge of a
simple graph `G`, the induced union vertex coloring `C.unionVertexColoring v` assigns to each
vertex `v` the union of the color sets on all edges incident to `v`. The labeling `C` is union
vertex-distinguishing (`EdgeLabeling.IsUnionVertexDistinguishing`) when every edge label is
nonempty, every vertex union color is nonempty, and `C.unionVertexColoring` is injective. The
union vertex-distinguishing chromatic index `G.unionChromaticIndex : ℕ∞` is the least `k : ℕ`
for which `G` admits such a labeling with colors in `Fin k`, or `⊤` if none exists. This notion
was introduced independently as the union vertex-distinguishing chromatic index by Bousquet,
Dailly, Duchêne, Kheddouci, and Parreau (2017) and as the majestic index by Chartrand, Hallas,
and Zhang (2017).

We also formalize the empty-allowed variant (`EdgeLabeling.IsEmptyAllowedUnionDistinguishing`,
`SimpleGraph.EmptyAllowedUnionColorable`, `SimpleGraph.emptyAllowedUnionChromaticIndex`) and the
open forest conjecture (`SimpleGraph.SatisfiesForestUnionChromatic`,
`SimpleGraph.ForestUnionChromaticConjecture`). All proofs rely only on standard Lean axioms.

## Main declarations

- `SimpleGraph.EdgeLabeling.unionVertexColoring`: union of incident edge color sets at each vertex,
  with `SimpleGraph.EdgeLabeling.unionVertexColoring_def`,
  `SimpleGraph.EdgeLabeling.mem_unionVertexColoring_iff`,
  `SimpleGraph.EdgeLabeling.subset_unionVertexColoring_left`,
  `SimpleGraph.EdgeLabeling.subset_unionVertexColoring_right`,
  `SimpleGraph.EdgeLabeling.unionVertexColoring_eq_empty_of_forall_not_adj`,
  `SimpleGraph.EdgeLabeling.unionVertexColoring_pullback_iso`, and
  `SimpleGraph.EdgeLabeling.unionVertexColoring_compRight_image`.
- `SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing`: predicate for union
  vertex-distinguishing edge labelings, with
  `SimpleGraph.EdgeLabeling.isUnionVertexDistinguishing_iff`,
  `SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing.edge_nonempty`,
  `SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing.unionVertexColoring_nonempty`,
  `SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing.injective`,
  `SimpleGraph.EdgeLabeling.isUnionVertexDistinguishing_iff_of_forall_exists_adj`,
  `SimpleGraph.EdgeLabeling.isUnionVertexDistinguishing_pullback_iso_iff`, and
  `SimpleGraph.EdgeLabeling.IsUnionVertexDistinguishing.compRight_image`.
- `SimpleGraph.UnionEdgeColorable` and `SimpleGraph.unionChromaticIndex`: `Fin k` union
  edge-colorability and the `ℕ∞`-valued union vertex-distinguishing chromatic index, with
  `SimpleGraph.unionEdgeColorable_iff`, `SimpleGraph.UnionEdgeColorable.mono`,
  `SimpleGraph.Iso.unionEdgeColorable_iff`, `SimpleGraph.unionChromaticIndex_def`,
  `SimpleGraph.UnionEdgeColorable.unionChromaticIndex_le`,
  `SimpleGraph.unionChromaticIndex_le_iff`, `SimpleGraph.unionChromaticIndex_eq_coe_iff`,
  `SimpleGraph.unionChromaticIndex_eq_top_iff`, and `SimpleGraph.Iso.unionChromaticIndex_eq`.
- `SimpleGraph.EdgeLabeling.IsEmptyAllowedUnionDistinguishing`,
  `SimpleGraph.EmptyAllowedUnionColorable`, and `SimpleGraph.emptyAllowedUnionChromaticIndex`:
  empty-allowed union vertex-distinguishing edge labelings and chromatic index, with
  `SimpleGraph.emptyAllowedUnionChromaticIndex_le_unionChromaticIndex`.
- `SimpleGraph.SatisfiesForestUnionChromatic` and `SimpleGraph.ForestUnionChromaticConjecture`:
  open conjecture that every finite forest without connected components of order at most two
  achieves `unionChromaticIndex = ⌈Real.logb 2 (Nat.card V + 1)⌉₊`, with
  `SimpleGraph.Iso.satisfiesForestUnionChromatic_iff` and
  `SimpleGraph.forestUnionChromaticConjecture_iff_forall_finite`.
-/

public section

universe u v

namespace SimpleGraph

/-! ### 1. Union vertex coloring and distinguishing predicate -/

/-- Given an edge labeling `C` of `G` by sets of colors in `α`, the induced union vertex coloring
assigns to each vertex `v` the union of the color sets on all edges incident to `v`. -/
def EdgeLabeling.unionVertexColoring {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) (v : V) : Set α :=
  ⋃ (u : V) (h : G.Adj v u), C.get v u h

/-- Definitional unfolding of `EdgeLabeling.unionVertexColoring`. -/
theorem EdgeLabeling.unionVertexColoring_def {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) (v : V) :
    C.unionVertexColoring v = ⋃ (u : V) (h : G.Adj v u), C.get v u h := by
  rfl

/-- Membership characterization for `EdgeLabeling.unionVertexColoring`. -/
@[simp, grind =]
theorem EdgeLabeling.mem_unionVertexColoring_iff {V α : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Set α)} {v : V} {a : α} :
    a ∈ C.unionVertexColoring v ↔ ∃ (u : V) (h : G.Adj v u), a ∈ C.get v u h := by
  simp [EdgeLabeling.unionVertexColoring]

/-- The color set of an edge `v ~ u` is contained in the union vertex color at `v`. -/
theorem EdgeLabeling.subset_unionVertexColoring_left {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) {v u : V} (h : G.Adj v u) :
    C.get v u h ⊆ C.unionVertexColoring v :=
  fun _ ha ↦ EdgeLabeling.mem_unionVertexColoring_iff.mpr ⟨u, h, ha⟩

/-- The color set of an edge `v ~ u` is contained in the union vertex color at `u`. -/
theorem EdgeLabeling.subset_unionVertexColoring_right {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) {v u : V} (h : G.Adj v u) :
    C.get v u h ⊆ C.unionVertexColoring u := by
  rw [C.get_comm u v h]
  exact C.subset_unionVertexColoring_left h.symm

/-- An isolated vertex receives the empty set under `EdgeLabeling.unionVertexColoring`. -/
theorem EdgeLabeling.unionVertexColoring_eq_empty_of_forall_not_adj {V α : Type*}
    {G : SimpleGraph V} (C : G.EdgeLabeling (Set α)) {v : V} (hv : ∀ u, ¬ G.Adj v u) :
    C.unionVertexColoring v = ∅ := by
  ext a
  simp [hv]

/-- Pulling back an edge labeling along a graph isomorphism pulls back the induced union vertex
coloring. -/
@[simp, grind =]
theorem EdgeLabeling.unionVertexColoring_pullback_iso {V V' α : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (C : G.EdgeLabeling (Set α)) (v : V') :
    (C.pullback f.toHom).unionVertexColoring v = C.unionVertexColoring (f v) := by
  ext a
  simp only [EdgeLabeling.mem_unionVertexColoring_iff]
  constructor
  · rintro ⟨u', h', ha⟩
    exact ⟨f u', f.map_adj_iff.mpr h', ha⟩
  · rintro ⟨u, h, ha⟩
    have h' : G'.Adj v (f.symm u) := by
      rw [← f.map_adj_iff, f.apply_symm_apply]
      exact h
    refine ⟨f.symm u, h', ?_⟩
    change a ∈ C ⟨s(f v, f (f.symm u)), _⟩
    simpa [EdgeLabeling.get_eq, f.apply_symm_apply] using ha

/-- Post-composing an edge labeling with `Set.image g` maps each union vertex color by
`Set.image g`. -/
@[simp, grind =]
theorem EdgeLabeling.unionVertexColoring_compRight_image {V α β : Type*} {G : SimpleGraph V}
    (g : α → β) (C : G.EdgeLabeling (Set α)) (v : V) :
    (C.compRight (Set.image g)).unionVertexColoring v = g '' C.unionVertexColoring v := by
  simp only [EdgeLabeling.unionVertexColoring, Set.image_iUnion, EdgeLabeling.compRight_get]

/-- An edge labeling by sets of colors is *union vertex-distinguishing* if every edge receives a
nonempty color set, every vertex receives a nonempty union color set, and the induced union vertex
coloring is injective. -/
def EdgeLabeling.IsUnionVertexDistinguishing {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) : Prop :=
  (∀ e, (C e).Nonempty) ∧ (∀ v, (C.unionVertexColoring v).Nonempty) ∧
    Function.Injective C.unionVertexColoring

/-- Unfolding characterization of `EdgeLabeling.IsUnionVertexDistinguishing`. -/
@[grind =]
theorem EdgeLabeling.isUnionVertexDistinguishing_iff {V α : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Set α)} :
    C.IsUnionVertexDistinguishing ↔
      (∀ e, (C e).Nonempty) ∧ (∀ v, (C.unionVertexColoring v).Nonempty) ∧
        Function.Injective C.unionVertexColoring :=
  Iff.rfl

/-- Every edge label of a union vertex-distinguishing edge labeling is nonempty. -/
theorem EdgeLabeling.IsUnionVertexDistinguishing.edge_nonempty {V α : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Set α)} (hC : C.IsUnionVertexDistinguishing) (e : G.edgeSet) :
    (C e).Nonempty :=
  hC.1 e

/-- Every vertex union color of a union vertex-distinguishing edge labeling is nonempty. -/
theorem EdgeLabeling.IsUnionVertexDistinguishing.unionVertexColoring_nonempty {V α : Type*}
    {G : SimpleGraph V} {C : G.EdgeLabeling (Set α)} (hC : C.IsUnionVertexDistinguishing)
    (v : V) :
    (C.unionVertexColoring v).Nonempty :=
  hC.2.1 v

/-- The union vertex coloring of a union vertex-distinguishing edge labeling is injective. -/
theorem EdgeLabeling.IsUnionVertexDistinguishing.injective {V α : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Set α)} (hC : C.IsUnionVertexDistinguishing) :
    Function.Injective C.unionVertexColoring :=
  hC.2.2

/-- When every vertex of `G` has at least one neighbor, vertex nonemptiness follows automatically
from edge nonemptiness. -/
theorem EdgeLabeling.isUnionVertexDistinguishing_iff_of_forall_exists_adj {V α : Type*}
    {G : SimpleGraph V} {C : G.EdgeLabeling (Set α)} (hG : ∀ v, ∃ u, G.Adj v u) :
    C.IsUnionVertexDistinguishing ↔
      (∀ e, (C e).Nonempty) ∧ Function.Injective C.unionVertexColoring := by
  refine ⟨fun h ↦ ⟨h.edge_nonempty, h.injective⟩, fun ⟨he, hinj⟩ ↦ ⟨he, fun v ↦ ?_, hinj⟩⟩
  obtain ⟨u, hvu⟩ := hG v
  exact (he ⟨s(v, u), hvu⟩).mono (C.subset_unionVertexColoring_left hvu)

/-- Pulling back an edge labeling along a graph isomorphism preserves
`EdgeLabeling.IsUnionVertexDistinguishing`. -/
@[simp]
theorem EdgeLabeling.isUnionVertexDistinguishing_pullback_iso_iff {V V' α : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' ≃g G) {C : G.EdgeLabeling (Set α)} :
    (C.pullback f.toHom).IsUnionVertexDistinguishing ↔ C.IsUnionVertexDistinguishing := by
  constructor
  · rintro ⟨he, hv, hinj⟩
    refine ⟨fun ⟨e, heG⟩ ↦ ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · induction e using Sym2.inductionOn with
      | mk x y =>
        have hxy : G'.Adj (f.symm x) (f.symm y) := by
          rw [← f.map_adj_iff, f.apply_symm_apply, f.apply_symm_apply]
          exact heG
        have hedge : f.toHom.mapEdgeSet ⟨s(f.symm x, f.symm y), hxy⟩ = ⟨s(x, y), heG⟩ := by
          ext
          simp [f.apply_symm_apply]
        simpa [EdgeLabeling.pullback_apply, hedge] using he ⟨s(f.symm x, f.symm y), hxy⟩
    · simpa [f.apply_symm_apply] using hv (f.symm v)
    · refine f.symm.injective (hinj ?_)
      simpa [f.apply_symm_apply] using huv
  · rintro ⟨he, hv, hinj⟩
    refine ⟨fun e' ↦ he (f.toHom.mapEdgeSet e'), fun v' ↦ ?_, fun u' v' huv ↦ ?_⟩
    · simpa using hv (f v')
    · simp only [EdgeLabeling.unionVertexColoring_pullback_iso] at huv
      exact f.injective (hinj huv)

/-- Post-composing a union vertex-distinguishing edge labeling with `Set.image g` for injective `g`
preserves `EdgeLabeling.IsUnionVertexDistinguishing`. -/
theorem EdgeLabeling.IsUnionVertexDistinguishing.compRight_image {V α β : Type*}
    {G : SimpleGraph V} {C : G.EdgeLabeling (Set α)} (hC : C.IsUnionVertexDistinguishing)
    {g : α → β} (hg : Function.Injective g) :
    (C.compRight (Set.image g)).IsUnionVertexDistinguishing := by
  refine ⟨fun e ↦ (hC.edge_nonempty e).image g, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [EdgeLabeling.unionVertexColoring_compRight_image]
    exact (hC.unionVertexColoring_nonempty v).image g
  · simp only [EdgeLabeling.unionVertexColoring_compRight_image] at huv
    exact hC.injective (Set.image_injective.mpr hg huv)

/-! ### 2. Union edge-colorability and chromatic index -/

private lemma biInf_natCast_le_iff_of_monotone {P : ℕ → Prop} (hP : Monotone P) {k : ℕ} :
    (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) ≤ k ↔ P k := by
  classical
  refine ⟨fun h ↦ ?_, fun hk ↦ biInf_le (fun m : ℕ ↦ (m : ℕ∞)) hk⟩
  have hex : ∃ m, P m := by
    by_contra hne
    have htop : (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) = ⊤ := by
      simp [not_exists.mp hne]
    exact ENat.natCast_ne_top k (top_le_iff.mp (htop ▸ h))
  have hm₀ : (Nat.find hex : ℕ∞) ≤ ⨅ m ∈ Set.ofPred P, (m : ℕ∞) :=
    le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (Nat.find_min' hex hm)
  exact hP (Nat.cast_le.mp (hm₀.trans h)) (Nat.find_spec hex)

private lemma biInf_natCast_eq_coe_iff_of_monotone {P : ℕ → Prop} (hP : Monotone P) {k : ℕ} :
    (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) = k ↔ P k ∧ ∀ l < k, ¬ P l := by
  constructor
  · rintro hk
    refine ⟨(biInf_natCast_le_iff_of_monotone hP).mp hk.le, fun l hlk hl ↦ ?_⟩
    have hle : (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) ≤ l := biInf_le (fun m : ℕ ↦ (m : ℕ∞)) hl
    rw [hk, Nat.cast_le] at hle
    exact hlk.not_ge hle
  · rintro ⟨hk, hmin⟩
    refine le_antisymm (biInf_le (fun m : ℕ ↦ (m : ℕ∞)) hk) (le_iInf₂ fun l hl ↦ ?_)
    rw [Nat.cast_le]
    by_contra! hlk
    exact hmin l hlk hl

private lemma biInf_natCast_eq_top_iff {P : ℕ → Prop} :
    (⨅ m ∈ Set.ofPred P, (m : ℕ∞)) = ⊤ ↔ ∀ k, ¬ P k := by
  simp [iInf_eq_top]

/-- A graph `G` is union vertex-distinguishing `k`-edge-colorable if it admits a union
vertex-distinguishing edge labeling with color sets in `Fin k`. -/
def UnionEdgeColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C : G.EdgeLabeling (Set (Fin k)), C.IsUnionVertexDistinguishing

/-- Unfolding characterization of `SimpleGraph.UnionEdgeColorable`. -/
@[simp, grind =]
theorem unionEdgeColorable_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.UnionEdgeColorable k ↔
      ∃ C : G.EdgeLabeling (Set (Fin k)), C.IsUnionVertexDistinguishing :=
  Iff.rfl

/-- Monotonicity of `UnionEdgeColorable` in the number of available colors. -/
theorem UnionEdgeColorable.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l) :
    G.UnionEdgeColorable k → G.UnionEdgeColorable l := by
  rintro ⟨C, hC⟩
  exact ⟨C.compRight (Set.image (Fin.castLE hkl)),
    hC.compRight_image (Fin.castLE_injective hkl)⟩

/-- Isomorphic graphs are union vertex-distinguishing `k`-edge-colorable for the same `k`. -/
theorem Iso.unionEdgeColorable_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') (k : ℕ) : G.UnionEdgeColorable k ↔ G'.UnionEdgeColorable k :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback f.symm.toHom,
      (EdgeLabeling.isUnionVertexDistinguishing_pullback_iso_iff f.symm).mpr hC⟩,
   fun ⟨C, hC⟩ ↦ ⟨C.pullback f.toHom,
      (EdgeLabeling.isUnionVertexDistinguishing_pullback_iso_iff f).mpr hC⟩⟩

/-- The *union vertex-distinguishing chromatic index* `G.unionChromaticIndex` is the least `k : ℕ`
such that `G` admits a union vertex-distinguishing edge labeling using subsets of `Fin k`, or `⊤`
if no such finite `k` exists. -/
noncomputable def unionChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred G.UnionEdgeColorable, (k : ℕ∞)

/-- Definitional unfolding of `SimpleGraph.unionChromaticIndex`. -/
theorem unionChromaticIndex_def {V : Type*} (G : SimpleGraph V) :
    G.unionChromaticIndex = ⨅ k ∈ Set.ofPred G.UnionEdgeColorable, (k : ℕ∞) := by
  rfl

/-- Any valid `k`-color union vertex-distinguishing edge labeling upper-bounds
`G.unionChromaticIndex`. -/
theorem UnionEdgeColorable.unionChromaticIndex_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.UnionEdgeColorable k) : G.unionChromaticIndex ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- `G.unionChromaticIndex` is at most `k : ℕ` if and only if `G.UnionEdgeColorable k`. -/
theorem unionChromaticIndex_le_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.unionChromaticIndex ≤ k ↔ G.UnionEdgeColorable k :=
  biInf_natCast_le_iff_of_monotone fun _ _ hkl ↦ UnionEdgeColorable.mono hkl

/-- `G.unionChromaticIndex` equals `(k : ℕ∞)` if and only if `G` is `k`-colorable and not
`l`-colorable for any `l < k`. -/
theorem unionChromaticIndex_eq_coe_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.unionChromaticIndex = k ↔ G.UnionEdgeColorable k ∧ ∀ l < k, ¬ G.UnionEdgeColorable l :=
  biInf_natCast_eq_coe_iff_of_monotone fun _ _ hkl ↦ UnionEdgeColorable.mono hkl

/-- `G.unionChromaticIndex` is `⊤` if and only if `G` admits no finite union vertex-distinguishing
edge labeling. -/
theorem unionChromaticIndex_eq_top_iff {V : Type*} {G : SimpleGraph V} :
    G.unionChromaticIndex = ⊤ ↔ ∀ k, ¬ G.UnionEdgeColorable k :=
  biInf_natCast_eq_top_iff

/-- Graph isomorphisms preserve `SimpleGraph.unionChromaticIndex`. -/
theorem Iso.unionChromaticIndex_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') : G.unionChromaticIndex = G'.unionChromaticIndex := by
  simp_rw [unionChromaticIndex_def, Set.mem_ofPred_eq, f.unionEdgeColorable_iff]

/-! ### 3. Empty-allowed union vertex-distinguishing variants -/

/-- An edge labeling by (possibly empty) sets of colors is *empty-allowed union
vertex-distinguishing* if the induced union vertex coloring is injective. -/
def EdgeLabeling.IsEmptyAllowedUnionDistinguishing {V α : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Set α)) : Prop :=
  Function.Injective C.unionVertexColoring

/-- Unfolding characterization of `EdgeLabeling.IsEmptyAllowedUnionDistinguishing`. -/
@[grind =]
theorem EdgeLabeling.isEmptyAllowedUnionDistinguishing_iff {V α : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Set α)} :
    C.IsEmptyAllowedUnionDistinguishing ↔ Function.Injective C.unionVertexColoring :=
  Iff.rfl

/-- Every union vertex-distinguishing edge labeling is also empty-allowed union
vertex-distinguishing. -/
theorem EdgeLabeling.IsUnionVertexDistinguishing.isEmptyAllowedUnionDistinguishing
    {V α : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling (Set α)}
    (hC : C.IsUnionVertexDistinguishing) : C.IsEmptyAllowedUnionDistinguishing :=
  hC.injective

/-- Pulling back an edge labeling along a graph isomorphism preserves
`EdgeLabeling.IsEmptyAllowedUnionDistinguishing`. -/
@[simp]
theorem EdgeLabeling.isEmptyAllowedUnionDistinguishing_pullback_iso_iff {V V' α : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G' ≃g G) {C : G.EdgeLabeling (Set α)} :
    (C.pullback f.toHom).IsEmptyAllowedUnionDistinguishing ↔
      C.IsEmptyAllowedUnionDistinguishing := by
  constructor
  · intro hinj u v huv
    refine f.symm.injective (hinj ?_)
    simpa [f.apply_symm_apply] using huv
  · intro hinj u' v' huv
    simp only [EdgeLabeling.unionVertexColoring_pullback_iso] at huv
    exact f.injective (hinj huv)

/-- Post-composing an empty-allowed union vertex-distinguishing edge labeling with `Set.image g`
for injective `g` preserves `EdgeLabeling.IsEmptyAllowedUnionDistinguishing`. -/
theorem EdgeLabeling.IsEmptyAllowedUnionDistinguishing.compRight_image {V α β : Type*}
    {G : SimpleGraph V} {C : G.EdgeLabeling (Set α)} (hC : C.IsEmptyAllowedUnionDistinguishing)
    {g : α → β} (hg : Function.Injective g) :
    (C.compRight (Set.image g)).IsEmptyAllowedUnionDistinguishing := by
  intro u v huv
  simp only [EdgeLabeling.unionVertexColoring_compRight_image] at huv
  exact hC (Set.image_injective.mpr hg huv)

/-- A graph `G` is empty-allowed union `k`-edge-colorable if it admits an edge labeling by
(possibly empty) subsets of `Fin k` whose induced union vertex coloring is injective. -/
def EmptyAllowedUnionColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C : G.EdgeLabeling (Set (Fin k)), C.IsEmptyAllowedUnionDistinguishing

/-- Unfolding characterization of `SimpleGraph.EmptyAllowedUnionColorable`. -/
@[simp, grind =]
theorem emptyAllowedUnionColorable_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.EmptyAllowedUnionColorable k ↔
      ∃ C : G.EdgeLabeling (Set (Fin k)), C.IsEmptyAllowedUnionDistinguishing :=
  Iff.rfl

/-- Monotonicity of `EmptyAllowedUnionColorable` in the number of available colors. -/
theorem EmptyAllowedUnionColorable.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) : G.EmptyAllowedUnionColorable k → G.EmptyAllowedUnionColorable l := by
  rintro ⟨C, hC⟩
  exact ⟨C.compRight (Set.image (Fin.castLE hkl)),
    hC.compRight_image (Fin.castLE_injective hkl)⟩

/-- Union `k`-edge-colorability implies empty-allowed union `k`-edge-colorability. -/
theorem UnionEdgeColorable.emptyAllowedUnionColorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.UnionEdgeColorable k) : G.EmptyAllowedUnionColorable k := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.isEmptyAllowedUnionDistinguishing⟩

/-- Isomorphic graphs are empty-allowed union `k`-edge-colorable for the same `k`. -/
theorem Iso.emptyAllowedUnionColorable_iff {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G ≃g G') (k : ℕ) :
    G.EmptyAllowedUnionColorable k ↔ G'.EmptyAllowedUnionColorable k :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback f.symm.toHom,
      (EdgeLabeling.isEmptyAllowedUnionDistinguishing_pullback_iso_iff f.symm).mpr hC⟩,
   fun ⟨C, hC⟩ ↦ ⟨C.pullback f.toHom,
      (EdgeLabeling.isEmptyAllowedUnionDistinguishing_pullback_iso_iff f).mpr hC⟩⟩

/-- The *empty-allowed union vertex-distinguishing chromatic index*
`G.emptyAllowedUnionChromaticIndex` is the least `k : ℕ` for which `G` admits an empty-allowed
union vertex-distinguishing edge labeling with subsets of `Fin k`, or `⊤` if none exists. -/
noncomputable def emptyAllowedUnionChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ Set.ofPred G.EmptyAllowedUnionColorable, (k : ℕ∞)

/-- Definitional unfolding of `SimpleGraph.emptyAllowedUnionChromaticIndex`. -/
theorem emptyAllowedUnionChromaticIndex_def {V : Type*} (G : SimpleGraph V) :
    G.emptyAllowedUnionChromaticIndex =
      ⨅ k ∈ Set.ofPred G.EmptyAllowedUnionColorable, (k : ℕ∞) := by
  rfl

/-- Any valid `k`-color empty-allowed union vertex-distinguishing edge labeling upper-bounds
`G.emptyAllowedUnionChromaticIndex`. -/
theorem EmptyAllowedUnionColorable.emptyAllowedUnionChromaticIndex_le {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (h : G.EmptyAllowedUnionColorable k) :
    G.emptyAllowedUnionChromaticIndex ≤ k :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- `G.emptyAllowedUnionChromaticIndex` is at most `k : ℕ` if and only if
`G.EmptyAllowedUnionColorable k`. -/
theorem emptyAllowedUnionChromaticIndex_le_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.emptyAllowedUnionChromaticIndex ≤ k ↔ G.EmptyAllowedUnionColorable k :=
  biInf_natCast_le_iff_of_monotone fun _ _ hkl ↦ EmptyAllowedUnionColorable.mono hkl

/-- `G.emptyAllowedUnionChromaticIndex` equals `(k : ℕ∞)` if and only if `G` is empty-allowed
`k`-colorable and not empty-allowed `l`-colorable for any `l < k`. -/
theorem emptyAllowedUnionChromaticIndex_eq_coe_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.emptyAllowedUnionChromaticIndex = k ↔
      G.EmptyAllowedUnionColorable k ∧ ∀ l < k, ¬ G.EmptyAllowedUnionColorable l :=
  biInf_natCast_eq_coe_iff_of_monotone fun _ _ hkl ↦ EmptyAllowedUnionColorable.mono hkl

/-- `G.emptyAllowedUnionChromaticIndex` is `⊤` if and only if `G` admits no finite empty-allowed
union vertex-distinguishing edge labeling. -/
theorem emptyAllowedUnionChromaticIndex_eq_top_iff {V : Type*} {G : SimpleGraph V} :
    G.emptyAllowedUnionChromaticIndex = ⊤ ↔ ∀ k, ¬ G.EmptyAllowedUnionColorable k :=
  biInf_natCast_eq_top_iff

/-- Graph isomorphisms preserve `SimpleGraph.emptyAllowedUnionChromaticIndex`. -/
theorem Iso.emptyAllowedUnionChromaticIndex_eq {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G ≃g G') :
    G.emptyAllowedUnionChromaticIndex = G'.emptyAllowedUnionChromaticIndex := by
  simp_rw [emptyAllowedUnionChromaticIndex_def, Set.mem_ofPred_eq,
    f.emptyAllowedUnionColorable_iff]

/-- Allowing the empty color set never increases the union vertex-distinguishing chromatic
index. -/
theorem emptyAllowedUnionChromaticIndex_le_unionChromaticIndex {V : Type*}
    (G : SimpleGraph V) :
    G.emptyAllowedUnionChromaticIndex ≤ G.unionChromaticIndex :=
  le_iInf₂ fun _ hk ↦ hk.emptyAllowedUnionColorable.emptyAllowedUnionChromaticIndex_le

/-! ### 4. Open conjecture for general forests -/

/-- Object-wise predicate for the forest union vertex-distinguishing chromatic index conjecture:
if `V` is finite and `F` is an acyclic graph whose connected components each have at least `3`
vertices, then `F.unionChromaticIndex = ⌈Real.logb 2 (Nat.card V + 1)⌉₊`. -/
def SatisfiesForestUnionChromatic {V : Type*} (F : SimpleGraph V) : Prop :=
  Finite V → F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
    F.unionChromaticIndex = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊

/-- Definitional unfolding of `SimpleGraph.SatisfiesForestUnionChromatic`. -/
theorem satisfiesForestUnionChromatic_def {V : Type*} (F : SimpleGraph V) :
    F.SatisfiesForestUnionChromatic ↔
      (Finite V → F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
        F.unionChromaticIndex = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊) := by
  rfl

/-- Unfolding characterization of `SimpleGraph.SatisfiesForestUnionChromatic`. -/
@[simp, grind =]
theorem satisfiesForestUnionChromatic_iff {V : Type*} {F : SimpleGraph V} :
    F.SatisfiesForestUnionChromatic ↔
      (Finite V → F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
        F.unionChromaticIndex = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊) := by
  rfl

private lemma iso_satisfiesForestUnionChromatic_imp {V : Type u} {V' : Type v}
    {F : SimpleGraph V} {F' : SimpleGraph V'} (f : F ≃g F')
    (hF : F.SatisfiesForestUnionChromatic) : F'.SatisfiesForestUnionChromatic := by
  rw [satisfiesForestUnionChromatic_iff] at hF ⊢
  intro hfin' hacyc hcomp
  have : Finite V' := hfin'
  have hfin : Finite V := Finite.of_equiv V' f.toEquiv.symm
  rw [← f.unionChromaticIndex_eq, ← Nat.card_congr f.toEquiv]
  refine hF hfin (f.isAcyclic_iff.mpr hacyc) fun C ↦ ?_
  change 3 ≤ Nat.card C.supp
  rw [Nat.card_congr (C.isoEquivSupp f)]
  exact hcomp (f.connectedComponentEquiv C)

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesForestUnionChromatic` across arbitrary
universes. -/
theorem Iso.satisfiesForestUnionChromatic_iff {V : Type u} {V' : Type v}
    {F : SimpleGraph V} {F' : SimpleGraph V'} (f : F ≃g F') :
    F.SatisfiesForestUnionChromatic ↔ F'.SatisfiesForestUnionChromatic :=
  ⟨iso_satisfiesForestUnionChromatic_imp f, iso_satisfiesForestUnionChromatic_imp f.symm⟩

/-- Open conjecture asserting that every finite forest without connected components of order at
most two achieves `unionChromaticIndex = ⌈Real.logb 2 (Nat.card V + 1)⌉₊`. -/
def ForestUnionChromaticConjecture : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)), F.SatisfiesForestUnionChromatic

/-- Definitional unfolding of `SimpleGraph.ForestUnionChromaticConjecture`. -/
theorem forestUnionChromaticConjecture_def :
    ForestUnionChromaticConjecture ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), F.SatisfiesForestUnionChromatic :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.ForestUnionChromaticConjecture` over all
finite vertex types `V : Type u`. -/
theorem forestUnionChromaticConjecture_iff_forall_finite :
    ForestUnionChromaticConjecture ↔
      ∀ {V : Type u} [Finite V] (F : SimpleGraph V),
        F.IsAcyclic → (∀ C : F.ConnectedComponent, 3 ≤ Nat.card C) →
          F.unionChromaticIndex = ⌈Real.logb 2 ((Nat.card V : ℝ) + 1)⌉₊ := by
  constructor
  · intro h V hfin F
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    exact satisfiesForestUnionChromatic_iff.mp
      ((Iso.map e F).satisfiesForestUnionChromatic_iff.mpr (h (Fintype.card V) _)) hfin
  · intro h n F
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    exact (Iso.map e F).satisfiesForestUnionChromatic_iff.mpr
      (satisfiesForestUnionChromatic_iff.mpr fun hfin ↦
        @h (ULift.{u} (Fin n)) hfin (F.map e.toEmbedding))

end SimpleGraph
