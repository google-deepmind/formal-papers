module

public import PaperLib.Combinatorics.Graphing.BalancedOrientation
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Proper Edge Colorings and Bipartite Matching Circulations

Measurable bipartiteness, Borel perfect matchings, proper measurable $d$-edge-colorings,
bipartite matching circulations, $L^2$-span matching uniqueness, and finite-graph witnesses on
bounded-degree Borel graphings, following Lovász (*Flows on measurable spaces*, GAFA 2021)
and Kun–Tóth.

## Main declarations

* `SimpleGraph.Graphing.IsBipartite`, `SimpleGraph.Graphing.IsBipartite.ae_mem_union`:
  measurable vertex bipartitions of Borel graphings and conullity of `B ∪ W` under positive
  regularity.
* `SimpleGraph.Graphing.IsPerfectMatching`, `SimpleGraph.Graphing.IsPerfectMatching.edgeMeasure_eq`,
  `SimpleGraph.Graphing.IsPerfectMatching.of_subgraph`:
  Borel perfect matchings, edge measure `d⁻¹` on `d`-regular graphings, and Mathlib subgraph
  bridges.
* `SimpleGraph.Graphing.matchingOfColor`, `SimpleGraph.Graphing.IsProperEdgeColoring`,
  `SimpleGraph.Graphing.isPerfectMatching_matchingOfColor`,
  `SimpleGraph.Graphing.not_ae_eq_matchingOfColor`:
  proper measurable `d`-edge-colorings on `SimpleGraph.EdgeLabeling` and their pairwise disjoint
  color-class perfect matchings.
* `SimpleGraph.Graphing.bipartiteMatchingCirc`,
  `SimpleGraph.Graphing.isCirculation_bipartiteMatchingCirc`,
  `SimpleGraph.Graphing.inner_bipartiteMatchingCirc_color_self`,
  `SimpleGraph.Graphing.inner_bipartiteMatchingCirc_color_of_ne`,
  `SimpleGraph.Graphing.existsUnique_colorClass_symmDiff_eq_zero_of_isPerfectMatching`:
  bipartite matching circulations and uniqueness of perfect matchings when color-class
  circulations span `G.circulationSubspace`.
* `SimpleGraph.Graphing.isBipartite_completeTwoGraphing`,
  `SimpleGraph.Graphing.isProperEdgeColoring_completeTwoEdgeColoring`,
  `SimpleGraph.Graphing.not_isBipartite_cycleThreeGraphing`,
  `SimpleGraph.Graphing.cycleFourGraphing`,
  `SimpleGraph.Graphing.isProperEdgeColoring_cycleFourEdgeColoring`:
  finite-graph witnesses on `K₂`, `K₃`, and `K₂,₂`.

## References

* Gábor Kun, László Márton Tóth, *Graphings with few circulations*, arXiv:2512.17071 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace symmDiff

namespace SimpleGraph

namespace Graphing

section BipartiteAndMatchings

variable {J : Type*} [MeasurableSpace J]

/-- A graphing `G` is **measurably bipartite** with parts `B` and `W` if both `B` and `W` are
measurable and `G.graph.IsBipartiteWith B W`. -/
@[expose] def IsBipartite (G : Graphing J) (B W : Set J) : Prop :=
  MeasurableSet B ∧ MeasurableSet W ∧ G.graph.IsBipartiteWith B W

/-- Unfolding lemma for `SimpleGraph.Graphing.IsBipartite`. -/
lemma isBipartite_def (G : Graphing J) (B W : Set J) :
    G.IsBipartite B W = (MeasurableSet B ∧ MeasurableSet W ∧ G.graph.IsBipartiteWith B W) := rfl

/-- Characterization of `SimpleGraph.Graphing.IsBipartite`. -/
@[simp, grind =] lemma isBipartite_iff {G : Graphing J} {B W : Set J} :
    G.IsBipartite B W ↔ MeasurableSet B ∧ MeasurableSet W ∧ G.graph.IsBipartiteWith B W := Iff.rfl

/-- Measurability of the left vertex part in a bipartite graphing. -/
theorem IsBipartite.measurableSet_left {G : Graphing J} {B W : Set J}
    (h : G.IsBipartite B W) : MeasurableSet B := h.1

/-- Measurability of the right vertex part in a bipartite graphing. -/
theorem IsBipartite.measurableSet_right {G : Graphing J} {B W : Set J}
    (h : G.IsBipartite B W) : MeasurableSet W := h.2.1

/-- Underlying `SimpleGraph.IsBipartiteWith` witness of a bipartite graphing. -/
theorem IsBipartite.isBipartiteWith {G : Graphing J} {B W : Set J}
    (h : G.IsBipartite B W) : G.graph.IsBipartiteWith B W := h.2.2

/-- Symmetry of `SimpleGraph.Graphing.IsBipartite` in its two vertex parts. -/
theorem IsBipartite.symm {G : Graphing J} {B W : Set J}
    (h : G.IsBipartite B W) : G.IsBipartite W B :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- On an a.e. `d`-regular bipartite graphing with `1 ≤ d`, `G.measure`-almost every vertex
lies in `B ∪ W`. -/
theorem IsBipartite.ae_mem_union {G : Graphing J} {B W : Set J}
    (h : G.IsBipartite B W) {d : ℕ} (hreg : G.IsRegular d) (hd : 1 ≤ d) :
    ∀ᵐ x ∂G.measure, x ∈ B ∨ x ∈ W := by
  refine hreg.mono fun x hx ↦ ?_
  have hpos : 0 < (G.graph.neighborSet x).ncard := by
    rw [← G.deg_def, hx]; omega
  obtain ⟨y, hy⟩ := (Set.ncard_pos (G.finite_neighborSet x)).mp hpos
  exact SimpleGraph.isBipartiteWith_support_subset h.isBipartiteWith ⟨y, hy⟩

/-- A Borel edge set `M : Set (J × J)` is a **measurable perfect matching** on `G` if it is a
symmetric Borel edge subset of `G` and `G.measure`-almost every vertex has a unique `M`-neighbor.
-/
@[expose] def IsPerfectMatching (G : Graphing J) (M : Set (J × J)) : Prop :=
  G.IsBorelEdgeSet M ∧ ∀ᵐ x ∂G.measure, ∃! y : J, (x, y) ∈ M

/-- Unfolding lemma for `SimpleGraph.Graphing.IsPerfectMatching`. -/
lemma isPerfectMatching_def (G : Graphing J) (M : Set (J × J)) :
    G.IsPerfectMatching M = (G.IsBorelEdgeSet M ∧ ∀ᵐ x ∂G.measure, ∃! y : J, (x, y) ∈ M) := rfl

/-- Characterization of `SimpleGraph.Graphing.IsPerfectMatching`. -/
@[simp, grind =] lemma isPerfectMatching_iff {G : Graphing J} {M : Set (J × J)} :
    G.IsPerfectMatching M ↔ G.IsBorelEdgeSet M ∧ ∀ᵐ x ∂G.measure, ∃! y : J, (x, y) ∈ M :=
  Iff.rfl

/-- Every measurable perfect matching is a Borel edge set of `G`. -/
theorem IsPerfectMatching.isBorelEdgeSet {G : Graphing J} {M : Set (J × J)}
    (hM : G.IsPerfectMatching M) : G.IsBorelEdgeSet M := hM.1

/-- At `G.measure`-a.e. vertex, a perfect matching has a unique incident neighbor. -/
theorem IsPerfectMatching.ae_unique_neighbor {G : Graphing J} {M : Set (J × J)}
    (hM : G.IsPerfectMatching M) : ∀ᵐ x ∂G.measure, ∃! y : J, (x, y) ∈ M := hM.2

/-- A perfect matching `M : G.graph.Subgraph` with measurable directed edge relation induces a
measurable perfect matching on `G`. -/
theorem IsPerfectMatching.of_subgraph {G : Graphing J} {M : G.graph.Subgraph}
    (hM : M.IsPerfectMatching) (hmeas : MeasurableSet {p : J × J | M.Adj p.1 p.2}) :
    G.IsPerfectMatching {p : J × J | M.Adj p.1 p.2} := by
  refine ⟨⟨hmeas, fun _ hp ↦ M.adj_sub hp, ?_⟩,
    ae_of_all _ (Subgraph.isPerfectMatching_iff.mp hM)⟩
  ext ⟨x, y⟩
  exact M.adj_comm y x

section StandardBorelMatchings

variable [StandardBorelSpace J]

/-- Measurable perfect matchings are preserved under `G.edgeMeasure`-null symmetric differences. -/
theorem IsPerfectMatching.congr_ae {G : Graphing J} {M N : Set (J × J)}
    (hM : G.IsPerfectMatching M) (hN : G.IsBorelEdgeSet N)
    (hae : G.edgeMeasure (M ∆ N) = 0) : G.IsPerfectMatching N := by
  refine ⟨hN, ?_⟩
  have hae_edge : ∀ᵐ p ∂G.edgeMeasure, p ∈ M ↔ p ∈ N := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hae
    by_cases hpM : p ∈ M
    · exact Or.inl ⟨hpM, fun hpN ↦ hp (iff_of_true hpM hpN)⟩
    · have hpN : p ∈ N := by
        by_contra hnot
        exact hp (iff_of_false hpM hnot)
      exact Or.inr ⟨hpN, hpM⟩
  filter_upwards [hM.2, ae_forall_neighbor_of_ae_edgeMeasure G hae_edge] with x hxM hxadj
  have hiff : ∀ y : J, (x, y) ∈ M ↔ (x, y) ∈ N := fun y ↦
    ⟨fun hy ↦ (hxadj y (hM.1.subset_adjSet hy)).mp hy,
     fun hy ↦ (hxadj y (hN.subset_adjSet hy)).mpr hy⟩
  obtain ⟨y₀, hy₀, hu⟩ := hxM
  exact ⟨y₀, (hiff y₀).mp hy₀, fun y hy ↦ hu y ((hiff y).mpr hy)⟩

/-- On an a.e. `d`-regular graphing with `1 ≤ d`, every measurable perfect matching has normalized
edge measure `(d : ℝ≥0∞)⁻¹`. -/
theorem IsPerfectMatching.edgeMeasure_eq {G : Graphing J} {M : Set (J × J)}
    (hM : G.IsPerfectMatching M) {d : ℕ} (hreg : G.IsRegular d) (hd : 1 ≤ d) :
    G.edgeMeasure M = (d : ℝ≥0∞)⁻¹ := by
  have hunnorm : G.unnormEdgeMeasure M = 1 := by
    rw [G.unnormEdgeMeasure_apply hM.1.measurableSet,
      Set.inter_eq_left.mpr hM.1.subset_adjSet]
    have hae : (fun x : J ↦ (Descriptive.verticalSection M x).encard.toENNReal) =ᵐ[G.measure]
        fun _ ↦ (1 : ℝ≥0∞) := by
      refine hM.2.mono fun x hx ↦ ?_
      obtain ⟨y₀, hy₀, hu⟩ := hx
      have hsec : Descriptive.verticalSection M x = {y₀} := by
        ext y
        simp only [Descriptive.mem_verticalSection, Set.mem_singleton_iff]
        exact ⟨hu y, fun h ↦ h ▸ hy₀⟩
      dsimp only
      rw [hsec, Set.encard_singleton, ENat.toENNReal_one]
    rw [lintegral_congr_ae hae, lintegral_one, measure_univ]
  rw [hreg.edgeMeasure_eq (by omega : 0 < d), smul_apply, smul_eq_mul, hunnorm, mul_one,
    ENNReal.ofReal_natCast]

end StandardBorelMatchings

end BipartiteAndMatchings

section ProperEdgeColorings

variable {J : Type*} [MeasurableSpace J]

/-- Directed edge set `{p : J × J | ∃ h : G.graph.Adj p.1 p.2, c.get p.1 p.2 h = j}` of color `j`
under an edge labeling `c : G.graph.EdgeLabeling (Fin d)`. -/
@[expose] def matchingOfColor (G : Graphing J) {d : ℕ} (c : G.graph.EdgeLabeling (Fin d))
    (j : Fin d) : Set (J × J) :=
  {p : J × J | ∃ h : G.graph.Adj p.1 p.2, c.get p.1 p.2 h = j}

/-- Unfolding lemma for `SimpleGraph.Graphing.matchingOfColor`. -/
lemma matchingOfColor_def (G : Graphing J) {d : ℕ} (c : G.graph.EdgeLabeling (Fin d))
    (j : Fin d) :
    G.matchingOfColor c j = {p : J × J | ∃ h : G.graph.Adj p.1 p.2, c.get p.1 p.2 h = j} := rfl

/-- Membership characterization for `SimpleGraph.Graphing.matchingOfColor`. -/
@[simp, grind =] lemma mem_matchingOfColor_iff {G : Graphing J} {d : ℕ}
    {c : G.graph.EdgeLabeling (Fin d)} {j : Fin d} {p : J × J} :
    p ∈ G.matchingOfColor c j ↔ ∃ h : G.graph.Adj p.1 p.2, c.get p.1 p.2 h = j := Iff.rfl

/-- Symmetry of `matchingOfColor` under `Prod.swap`. -/
@[grind =] lemma swap_mem_matchingOfColor_iff {G : Graphing J} {d : ℕ}
    {c : G.graph.EdgeLabeling (Fin d)} {j : Fin d} {p : J × J} :
    p.swap ∈ G.matchingOfColor c j ↔ p ∈ G.matchingOfColor c j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hcol⟩
    refine ⟨h.symm, ?_⟩
    rwa [EdgeLabeling.get_comm]
  · rintro ⟨h, hcol⟩
    refine ⟨h.symm, ?_⟩
    rwa [EdgeLabeling.get_comm]

/-- Distinct color classes of any edge labeling are pairwise disjoint. -/
theorem pairwise_disjoint_matchingOfColor (G : Graphing J) {d : ℕ}
    (c : G.graph.EdgeLabeling (Fin d)) : Pairwise (Disjoint on G.matchingOfColor c) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro p ⟨_, rfl⟩ ⟨_, h2⟩
  exact hij h2

/-- An edge labeling `c : G.graph.EdgeLabeling (Fin d)` is a **proper measurable
`d`-edge-coloring** of `G` if each color class `G.matchingOfColor c j` is Borel measurable and at
`G.measure`-a.e. vertex `x`, distinct incident edges receive distinct colors. -/
@[expose] def IsProperEdgeColoring (G : Graphing J) {d : ℕ}
    (c : G.graph.EdgeLabeling (Fin d)) : Prop :=
  (∀ j : Fin d, MeasurableSet (G.matchingOfColor c j)) ∧
  ∀ᵐ x ∂G.measure, ∀ y z : J, (hy : G.graph.Adj x y) → (hz : G.graph.Adj x z) →
    c.get x y hy = c.get x z hz → y = z

/-- Unfolding lemma for `SimpleGraph.Graphing.IsProperEdgeColoring`. -/
lemma isProperEdgeColoring_def (G : Graphing J) {d : ℕ}
    (c : G.graph.EdgeLabeling (Fin d)) :
    G.IsProperEdgeColoring c =
      ((∀ j : Fin d, MeasurableSet (G.matchingOfColor c j)) ∧
        ∀ᵐ x ∂G.measure, ∀ y z : J, (hy : G.graph.Adj x y) → (hz : G.graph.Adj x z) →
          c.get x y hy = c.get x z hz → y = z) := rfl

/-- Characterization of `SimpleGraph.Graphing.IsProperEdgeColoring`. -/
@[simp, grind =] lemma isProperEdgeColoring_iff {G : Graphing J} {d : ℕ}
    {c : G.graph.EdgeLabeling (Fin d)} :
    G.IsProperEdgeColoring c ↔
      (∀ j : Fin d, MeasurableSet (G.matchingOfColor c j)) ∧
      ∀ᵐ x ∂G.measure, ∀ y z : J, (hy : G.graph.Adj x y) → (hz : G.graph.Adj x z) →
        c.get x y hy = c.get x z hz → y = z := Iff.rfl

/-- Any globally proper edge coloring of `G.graph` with measurable color classes is a proper
measurable edge coloring of `G`. -/
theorem IsProperEdgeColoring.of_simpleGraph {G : Graphing J} {d : ℕ}
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.graph.IsProperEdgeColoring c)
    (hmeas : ∀ j : Fin d, MeasurableSet (G.matchingOfColor c j)) :
    G.IsProperEdgeColoring c :=
  ⟨hmeas, ae_of_all _ (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc)⟩

/-- Each color class of a proper measurable edge coloring is a Borel edge set of `G`. -/
theorem isBorelEdgeSet_matchingOfColor {G : Graphing J} {d : ℕ}
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) (j : Fin d) :
    G.IsBorelEdgeSet (G.matchingOfColor c j) :=
  ⟨hc.1 j, fun _ ⟨h, _⟩ ↦ h, by ext p; exact swap_mem_matchingOfColor_iff⟩

/-- On an a.e. `d`-regular graphing, every color class of a proper measurable `d`-edge-coloring is
a measurable perfect matching. -/
theorem isPerfectMatching_matchingOfColor {G : Graphing J} {d : ℕ} (hreg : G.IsRegular d)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) (j : Fin d) :
    G.IsPerfectMatching (G.matchingOfColor c j) := by
  classical
  refine ⟨isBorelEdgeSet_matchingOfColor hc j, ?_⟩
  filter_upwards [hreg, hc.2] with x hxdeg hxprop
  let S := (G.finite_neighborSet x).toFinset
  have hScard : S.card = d := by
    rw [← Set.ncard_coe_finset, (G.finite_neighborSet x).coe_toFinset, ← G.deg_def, hxdeg]
  let f : S → Fin d := fun y ↦ c.get x y.val ((G.finite_neighborSet x).mem_toFinset.mp y.property)
  have hf_inj : Function.Injective f := fun y₁ y₂ h ↦ Subtype.ext (hxprop y₁.val y₂.val _ _ h)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_coe, hScard, Fintype.card_fin]⟩
  obtain ⟨y₀, hy₀⟩ := hbij.2 j
  refine ⟨y₀.val, ⟨(G.finite_neighborSet x).mem_toFinset.mp y₀.property, hy₀⟩,
    fun y ⟨hy, hycol⟩ ↦ ?_⟩
  have hyS : y ∈ S := (G.finite_neighborSet x).mem_toFinset.mpr hy
  exact congrArg Subtype.val (hf_inj (hycol.trans hy₀.symm) : (⟨y, hyS⟩ : S) = y₀)

section StandardBorelColorings

variable [StandardBorelSpace J]

/-- On an a.e. `d`-regular graphing with `1 ≤ d`, every color class of a proper measurable
`d`-edge-coloring has normalized edge measure `(d : ℝ≥0∞)⁻¹`. -/
theorem edgeMeasure_matchingOfColor {G : Graphing J} {d : ℕ} (hreg : G.IsRegular d)
    (hd : 1 ≤ d) {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) (j : Fin d) :
    G.edgeMeasure (G.matchingOfColor c j) = (d : ℝ≥0∞)⁻¹ :=
  (isPerfectMatching_matchingOfColor hreg hc j).edgeMeasure_eq hreg hd

/-- Distinct color classes of a proper measurable `d`-edge-coloring (`0 < d`) on a `d`-regular
graphing differ on a set of positive edge measure. -/
theorem not_ae_eq_matchingOfColor {G : Graphing J} {d : ℕ} (hreg : G.IsRegular d) (hd : 0 < d)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) {i j : Fin d}
    (hij : i ≠ j) :
    G.edgeMeasure (G.matchingOfColor c i ∆ G.matchingOfColor c j) ≠ 0 := by
  intro h0
  have hsub : G.matchingOfColor c i ⊆ G.matchingOfColor c i ∆ G.matchingOfColor c j :=
    fun p hp ↦ Or.inl ⟨hp, Set.disjoint_left.mp (pairwise_disjoint_matchingOfColor G c hij) hp⟩
  have hnull := measure_mono_null hsub h0
  rw [edgeMeasure_matchingOfColor hreg hd hc i] at hnull
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)) hnull

end StandardBorelColorings

end ProperEdgeColorings

section BipartiteMatchingCirculations

section CirculationAPI

variable {J : Type*} [MeasurableSpace J]

/-- Bipartite matching circulation associated to a measurable perfect matching `M` on a `d`-regular
bipartite graphing `(G, B, W)`: assigns `1` on `M ∩ (B × J)`, `-1` on `M ∩ (W × J)`,
`-1 / (d - 1)` on `(E_dir(G) \ M) ∩ (B × J)`, `1 / (d - 1)` on `(E_dir(G) \ M) ∩ (W × J)`, and `0`
elsewhere. -/
@[expose] noncomputable def bipartiteMatchingCirc (G : Graphing J) (d : ℕ) (B W : Set J)
    (M : Set (J × J)) (p : J × J) : ℝ := by
  classical
  exact if p ∈ G.graph.adjSet then
    if p ∈ M then
      if p.1 ∈ B then 1 else if p.1 ∈ W then -1 else 0
    else
      if p.1 ∈ B then -1 / (d - 1 : ℝ) else if p.1 ∈ W then 1 / (d - 1 : ℝ) else 0
  else 0

/-- Unfolding lemma for `SimpleGraph.Graphing.bipartiteMatchingCirc`. -/
lemma bipartiteMatchingCirc_def (G : Graphing J) (d : ℕ) (B W : Set J) (M : Set (J × J))
    (p : J × J) :
    G.bipartiteMatchingCirc d B W M p = by
      classical
      exact if p ∈ G.graph.adjSet then
        if p ∈ M then
          if p.1 ∈ B then 1 else if p.1 ∈ W then -1 else 0
        else
          if p.1 ∈ B then -1 / (d - 1 : ℝ) else if p.1 ∈ W then 1 / (d - 1 : ℝ) else 0
      else 0 := rfl

private lemma bipartiteMatchingCirc_swap {G : Graphing J} {d : ℕ} {B W : Set J}
    {M : Set (J × J)} (hBW : G.IsBipartite B W) (hM : G.IsPerfectMatching M) (p : J × J) :
    G.bipartiteMatchingCirc d B W M p.swap = -G.bipartiteMatchingCirc d B W M p := by
  classical
  rcases p with ⟨x, y⟩
  simp only [bipartiteMatchingCirc_def, Prod.swap_prod_mk, SimpleGraph.mem_adjSet]
  by_cases hadj : G.graph.Adj x y
  · have hswapM : (y, x) ∈ M ↔ (x, y) ∈ M := by
      have hpre := hM.isBorelEdgeSet.preimage_swap
      exact Set.ext_iff.mp hpre (x, y)
    have hBWxy : x ∈ B ∧ y ∈ W ∨ x ∈ W ∧ y ∈ B := hBW.isBipartiteWith.mem_of_adj hadj
    simp only [hadj, hadj.symm, ↓reduceIte, hswapM]
    rcases hBWxy with ⟨hxB, hyW⟩ | ⟨hxW, hyB⟩
    · have hxW : x ∉ W := Set.disjoint_left.mp hBW.isBipartiteWith.disjoint hxB
      have hyB : y ∉ B := Set.disjoint_right.mp hBW.isBipartiteWith.disjoint hyW
      by_cases hpM : (x, y) ∈ M <;> simp [hxB, hyB, hyW, hpM, neg_div]
    · have hxB : x ∉ B := Set.disjoint_right.mp hBW.isBipartiteWith.disjoint hxW
      have hyW : y ∉ W := Set.disjoint_left.mp hBW.isBipartiteWith.disjoint hyB
      by_cases hpM : (x, y) ∈ M <;> simp [hxB, hxW, hyB, hpM, neg_div]
  · have hadj' : ¬ G.graph.Adj y x := fun h ↦ hadj h.symm
    simp [hadj, hadj']

private lemma abs_bipartiteMatchingCirc_le_one {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    (B W : Set J) (M : Set (J × J)) (p : J × J) : |G.bipartiteMatchingCirc d B W M p| ≤ 1 := by
  classical
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hinv : |(d - 1 : ℝ)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ hd1
  dsimp [bipartiteMatchingCirc]
  split_ifs <;> simp only [abs_zero, zero_le_one, abs_one, le_refl, neg_div, abs_neg,
    one_div, hinv]

/-- When `G.IsBipartite B W` and `G.IsPerfectMatching M`, `G.bipartiteMatchingCirc d B W M` is
Borel measurable (via `G.isBorelGraph`). -/
theorem measurable_bipartiteMatchingCirc {G : Graphing J} {d : ℕ}
    {B W : Set J} {M : Set (J × J)} (hBW : G.IsBipartite B W) (hM : G.IsPerfectMatching M) :
    Measurable (G.bipartiteMatchingCirc d B W M) := by
  classical
  have h1 : MeasurableSet (Prod.fst ⁻¹' B : Set (J × J)) := measurable_fst hBW.measurableSet_left
  have h2 : MeasurableSet (Prod.fst ⁻¹' W : Set (J × J)) := measurable_fst hBW.measurableSet_right
  have heq : G.bipartiteMatchingCirc d B W M = fun p ↦
      if p ∈ G.graph.adjSet then
        if p ∈ M then
          if p.1 ∈ B then 1 else if p.1 ∈ W then -1 else 0
        else
          if p.1 ∈ B then -1 / (d - 1 : ℝ) else if p.1 ∈ W then 1 / (d - 1 : ℝ) else 0
      else 0 := by
    ext p; exact bipartiteMatchingCirc_def G d B W M p
  rw [heq]
  exact Measurable.ite G.isBorelGraph.measurableSet_adjSet
    (Measurable.ite hM.isBorelEdgeSet.measurableSet
      (Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const))
      (Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)))
    measurable_const

variable [StandardBorelSpace J]

/-- When `G.IsBipartite B W` and `G.IsPerfectMatching M`, `G.bipartiteMatchingCirc d B W M` is
`G.edgeMeasure`-a.e. antisymmetric. -/
theorem bipartiteMatchingCirc_swap_ae {G : Graphing J} {d : ℕ} {B W : Set J} {M : Set (J × J)}
    (hBW : G.IsBipartite B W) (hM : G.IsPerfectMatching M) :
    ∀ᵐ p ∂G.edgeMeasure,
      G.bipartiteMatchingCirc d B W M p.swap = -G.bipartiteMatchingCirc d B W M p :=
  ae_of_all _ (bipartiteMatchingCirc_swap hBW hM)

/-- For `2 ≤ d`, `G.IsRegular d`, `G.IsBipartite B W`, and `G.IsPerfectMatching M`,
`G.bipartiteMatchingCirc d B W M` belongs to `L²(G.edgeMeasure)`. -/
theorem memLp_bipartiteMatchingCirc {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    {B W : Set J} (hBW : G.IsBipartite B W) {M : Set (J × J)} (hM : G.IsPerfectMatching M) :
    MemLp (G.bipartiteMatchingCirc d B W M) 2 G.edgeMeasure :=
  MemLp.of_bound (measurable_bipartiteMatchingCirc hBW hM).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact abs_bipartiteMatchingCirc_le_one hd B W M p)

/-- For `2 ≤ d`, `G.IsRegular d`, `G.IsBipartite B W`, and `G.IsPerfectMatching M`,
`G.bipartiteMatchingCirc d B W M` is a circulation on `G`. -/
theorem isCirculation_bipartiteMatchingCirc {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegular d) {B W : Set J} (hBW : G.IsBipartite B W) {M : Set (J × J)}
    (hM : G.IsPerfectMatching M) :
    G.IsCirculation (G.bipartiteMatchingCirc d B W M) := by
  classical
  refine ⟨(measurable_bipartiteMatchingCirc hBW hM).aestronglyMeasurable,
    (memLp_bipartiteMatchingCirc hd hBW hM).integrable one_le_two,
    bipartiteMatchingCirc_swap_ae hBW hM, ?_⟩
  filter_upwards [hreg, hM.ae_unique_neighbor] with x hxdeg hxM
  obtain ⟨y₀, hy₀, hu⟩ := hxM
  have hadj₀ : G.graph.Adj x y₀ := hM.isBorelEdgeSet.subset_adjSet hy₀
  let S := (G.finite_neighborSet x).toFinset
  have hy₀S : y₀ ∈ S := (G.finite_neighborSet x).mem_toFinset.mpr hadj₀
  have hScard : S.card = d := by
    rw [← Set.ncard_coe_finset, (G.finite_neighborSet x).coe_toFinset, ← G.deg_def, hxdeg]
  have hS_erase : (S.erase y₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem hy₀S, hScard]
  have hBWxy : x ∈ B ∧ y₀ ∈ W ∨ x ∈ W ∧ y₀ ∈ B := hBW.isBipartiteWith.mem_of_adj hadj₀
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [vertexSum_def, ← Finset.add_sum_erase S _ hy₀S]
  rcases hBWxy with ⟨hxB, _⟩ | ⟨hxW, _⟩
  · have hy₀val : G.bipartiteMatchingCirc d B W M (x, y₀) = 1 := by
      simp [bipartiteMatchingCirc_def, hadj₀, hy₀, hxB]
    have herase_val : ∀ y ∈ S.erase y₀,
        G.bipartiteMatchingCirc d B W M (x, y) = -1 / (d - 1 : ℝ) := fun y hy ↦ by
      have hne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
      have hadj : G.graph.Adj x y :=
        (G.finite_neighborSet x).mem_toFinset.mp (Finset.mem_erase.mp hy).2
      have hnM : (x, y) ∉ M := fun h ↦ hne (hu y h)
      simp [bipartiteMatchingCirc_def, hadj, hnM, hxB]
    rw [hy₀val, Finset.sum_congr rfl herase_val, Finset.sum_const, hS_erase, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp
    ring
  · have hxB : x ∉ B := Set.disjoint_right.mp hBW.isBipartiteWith.disjoint hxW
    have hy₀val : G.bipartiteMatchingCirc d B W M (x, y₀) = -1 := by
      simp [bipartiteMatchingCirc_def, hadj₀, hy₀, hxB, hxW]
    have herase_val : ∀ y ∈ S.erase y₀,
        G.bipartiteMatchingCirc d B W M (x, y) = 1 / (d - 1 : ℝ) := fun y hy ↦ by
      have hne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
      have hadj : G.graph.Adj x y :=
        (G.finite_neighborSet x).mem_toFinset.mp (Finset.mem_erase.mp hy).2
      have hnM : (x, y) ∉ M := fun h ↦ hne (hu y h)
      simp [bipartiteMatchingCirc_def, hadj, hnM, hxB, hxW]
    rw [hy₀val, Finset.sum_congr rfl herase_val, Finset.sum_const, hS_erase, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp
    ring

/-- The $L^2$ class of `G.bipartiteMatchingCirc d B W M` belongs to `G.circulationSubspace`. -/
theorem toLp_bipartiteMatchingCirc_mem_circulationSubspace {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegular d) {B W : Set J} (hBW : G.IsBipartite B W) {M : Set (J × J)}
    (hM : G.IsPerfectMatching M) :
    (memLp_bipartiteMatchingCirc hd hBW hM).toLp (G.bipartiteMatchingCirc d B W M) ∈
      G.circulationSubspace := by
  rw [mem_circulationSubspace_iff]
  have hcirc := isCirculation_bipartiteMatchingCirc hd hreg hBW hM
  have hae := (memLp_bipartiteMatchingCirc hd hBW hM).coeFn_toLp.symm
  have hmp : MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure :=
    ⟨measurable_swap, G.edgeMeasure_map_swap⟩
  refine ⟨Lp.aestronglyMeasurable _, (Lp.memLp _).integrable one_le_two, ?_, ?_⟩
  · filter_upwards [hae, hmp.quasiMeasurePreserving.ae_eq_comp hae, hcirc.2.2.1]
      with p h1 h2 h3
    simp only [Function.comp_apply] at h2
    rw [← h2, ← h1, h3]
  · filter_upwards [vertexSum_congr_ae_edgeMeasure G hae, hcirc.2.2.2] with x hx1 hx2
    rw [← hx1, hx2]

end CirculationAPI

section ColorCirculationsAndUniqueness

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private lemma lp_coeFn_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] ∑ i ∈ s, (⇑(f i) : α → E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E 2 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add (f a) (∑ i ∈ s, f i)).trans (EventuallyEq.rfl.add ih)

omit [StandardBorelSpace J] in
private lemma bipartiteMatchingCirc_color_eval_left {G : Graphing J} {d : ℕ}
    {B W : Set J} {c : G.graph.EdgeLabeling (Fin d)}
    {p : J × J} (hadj : G.graph.Adj p.1 p.2) (hpB : p.1 ∈ B) (j : Fin d) :
    G.bipartiteMatchingCirc d B W (G.matchingOfColor c j) p =
      if c.get p.1 p.2 hadj = j then 1 else -((d - 1 : ℝ)⁻¹) := by
  classical
  have hmem : p ∈ G.matchingOfColor c j ↔ c.get p.1 p.2 hadj = j :=
    ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hadj, hc⟩⟩
  simp only [bipartiteMatchingCirc_def, SimpleGraph.mem_adjSet, hadj, ↓reduceIte, hmem, hpB,
    one_div, neg_div]

omit [StandardBorelSpace J] in
private lemma bipartiteMatchingCirc_color_eval_right {G : Graphing J} {d : ℕ}
    {B W : Set J} (hBW : G.IsBipartite B W) {c : G.graph.EdgeLabeling (Fin d)}
    {p : J × J} (hadj : G.graph.Adj p.1 p.2) (hpW : p.1 ∈ W) (j : Fin d) :
    G.bipartiteMatchingCirc d B W (G.matchingOfColor c j) p =
      if c.get p.1 p.2 hadj = j then -1 else (d - 1 : ℝ)⁻¹ := by
  classical
  have hpB : p.1 ∉ B := Set.disjoint_right.mp hBW.isBipartiteWith.disjoint hpW
  have hmem : p ∈ G.matchingOfColor c j ↔ c.get p.1 p.2 hadj = j :=
    ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hadj, hc⟩⟩
  simp only [bipartiteMatchingCirc_def, SimpleGraph.mem_adjSet, hadj, ↓reduceIte, hmem, hpB, hpW,
    one_div]

/-- For a proper `d`-edge-coloring (`2 ≤ d`) of a bipartite graphing `(G, B, W)`, the sum of the
`d` color-class matching circulations vanishes `G.edgeMeasure`-a.e. -/
theorem sum_bipartiteMatchingCirc_color_ae_zero {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    {B W : Set J} (hBW : G.IsBipartite B W) {c : G.graph.EdgeLabeling (Fin d)} :
    (∑ j : Fin d, fun p : J × J ↦
        G.bipartiteMatchingCirc d B W (G.matchingOfColor c j) p) =ᵐ[G.edgeMeasure] 0 := by
  classical
  refine ae_of_all _ fun p ↦ ?_
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hadj : G.graph.Adj p.1 p.2
  · let j₀ := c.get p.1 p.2 hadj
    have hd_ne : (d : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have herase : (Finset.univ.erase j₀).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    rcases hBW.isBipartiteWith.mem_of_adj hadj with ⟨hpB, _⟩ | ⟨hpW, _⟩
    · have hpt : ∀ j : Fin d, G.bipartiteMatchingCirc d B W (G.matchingOfColor c j) p =
          if j = j₀ then 1 else -((d - 1 : ℝ)⁻¹) := fun j ↦ by
        rw [bipartiteMatchingCirc_color_eval_left hadj hpB j]
        simp only [j₀, eq_comm]
      simp_rw [hpt]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hconst : ∀ j ∈ Finset.univ.erase j₀,
          (if j = j₀ then (1 : ℝ) else -((d - 1 : ℝ)⁻¹)) = -((d - 1 : ℝ)⁻¹) := fun j hj ↦ by
        simp [(Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, herase, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      simp only [↓reduceIte]
      field_simp
      ring
    · have hpt : ∀ j : Fin d, G.bipartiteMatchingCirc d B W (G.matchingOfColor c j) p =
          if j = j₀ then -1 else (d - 1 : ℝ)⁻¹ := fun j ↦ by
        rw [bipartiteMatchingCirc_color_eval_right hBW hadj hpW j]
        simp only [j₀, eq_comm]
      simp_rw [hpt]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hconst : ∀ j ∈ Finset.univ.erase j₀,
          (if j = j₀ then (-1 : ℝ) else (d - 1 : ℝ)⁻¹) = (d - 1 : ℝ)⁻¹ := fun j hj ↦ by
        simp [(Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, herase, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      simp only [↓reduceIte]
      field_simp
      ring
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [bipartiteMatchingCirc_def, hadj]

/-- Self $L^2$ inner product of a color-class matching circulation equals `(d - 1)⁻¹`. -/
theorem inner_bipartiteMatchingCirc_color_self {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegular d) {B W : Set J} (hBW : G.IsBipartite B W)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) (j : Fin d) :
    let hMj := isPerfectMatching_matchingOfColor hreg hc j
    let vj := (memLp_bipartiteMatchingCirc hd hBW hMj).toLp
      (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j))
    inner ℝ vj vj = (d - 1 : ℝ)⁻¹ := by
  intro hMj vj
  have _ : IsProbabilityMeasure G.edgeMeasure := hreg.isProbabilityMeasure_edgeMeasure (by omega)
  have hm_meas : MeasurableSet (G.matchingOfColor c j) := hc.1 j
  have hmeas_val : G.edgeMeasure (G.matchingOfColor c j) = (d : ℝ≥0∞)⁻¹ :=
    edgeMeasure_matchingOfColor hreg (by omega) hc j
  have hm_real : (G.edgeMeasure (G.matchingOfColor c j)).toReal = (d : ℝ)⁻¹ := by
    rw [hmeas_val, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hint_ind : Integrable
      ((G.matchingOfColor c j).indicator fun _ ↦ (1 - ((d - 1 : ℝ) ^ 2)⁻¹)) G.edgeMeasure :=
    (integrable_const _).indicator hm_meas
  have hae : (fun p ↦ @inner ℝ ℝ _ (vj p) (vj p)) =ᵐ[G.edgeMeasure] fun p ↦
      ((d - 1 : ℝ) ^ 2)⁻¹ +
        (G.matchingOfColor c j).indicator (fun _ ↦ 1 - ((d - 1 : ℝ) ^ 2)⁻¹) p := by
    filter_upwards [(memLp_bipartiteMatchingCirc hd hBW hMj).coeFn_toLp,
      ae_iff.mpr G.edgeMeasure_compl_adjSet] with p hp hadj
    change G.graph.Adj p.1 p.2 at hadj
    rw [RCLike.inner_apply, conj_trivial, hp]
    rcases hBW.isBipartiteWith.mem_of_adj hadj with ⟨hpB, _⟩ | ⟨hpW, _⟩
    · rw [bipartiteMatchingCirc_color_eval_left hadj hpB j]
      by_cases hpM : p ∈ G.matchingOfColor c j
      · have hc_eq : c.get p.1 p.2 hadj = j := hpM.2
        rw [Set.indicator_of_mem hpM]; simp [hc_eq]
      · have hne : c.get p.1 p.2 hadj ≠ j := fun h ↦ hpM ⟨hadj, h⟩
        rw [Set.indicator_of_notMem hpM]; simp [hne, sq]
    · rw [bipartiteMatchingCirc_color_eval_right hBW hadj hpW j]
      by_cases hpM : p ∈ G.matchingOfColor c j
      · have hc_eq : c.get p.1 p.2 hadj = j := hpM.2
        rw [Set.indicator_of_mem hpM]; simp [hc_eq]
      · have hne : c.get p.1 p.2 hadj ≠ j := fun h ↦ hpM ⟨hadj, h⟩
        rw [Set.indicator_of_notMem hpM]; simp [hne, sq]
  rw [L2.inner_def, integral_congr_ae hae, integral_add (integrable_const _) hint_ind,
    integral_const, integral_indicator hm_meas, setIntegral_const, smul_eq_mul, smul_eq_mul,
    probReal_univ, one_mul, Measure.real_def, hm_real]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp
  ring

/-- Cross $L^2$ inner product of distinct color-class matching circulations (`i ≠ j`) equals
`-((d - 1) ^ 2)⁻¹`. -/
theorem inner_bipartiteMatchingCirc_color_of_ne {G : Graphing J} {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegular d) {B W : Set J} (hBW : G.IsBipartite B W)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) {i j : Fin d}
    (hij : i ≠ j) :
    let hMi := isPerfectMatching_matchingOfColor hreg hc i
    let hMj := isPerfectMatching_matchingOfColor hreg hc j
    let vi := (memLp_bipartiteMatchingCirc hd hBW hMi).toLp
      (G.bipartiteMatchingCirc d B W (G.matchingOfColor c i))
    let vj := (memLp_bipartiteMatchingCirc hd hBW hMj).toLp
      (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j))
    inner ℝ vi vj = -((d - 1 : ℝ) ^ 2)⁻¹ := by
  intro hMi hMj vi vj
  have _ : IsProbabilityMeasure G.edgeMeasure := hreg.isProbabilityMeasure_edgeMeasure (by omega)
  have hi_meas : MeasurableSet (G.matchingOfColor c i) := hc.1 i
  have hj_meas : MeasurableSet (G.matchingOfColor c j) := hc.1 j
  have hi_real : (G.edgeMeasure (G.matchingOfColor c i)).toReal = (d : ℝ)⁻¹ := by
    rw [edgeMeasure_matchingOfColor hreg (by omega) hc i, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hj_real : (G.edgeMeasure (G.matchingOfColor c j)).toReal = (d : ℝ)⁻¹ := by
    rw [edgeMeasure_matchingOfColor hreg (by omega) hc j, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  let a : ℝ := -((d - 1 : ℝ)⁻¹) - ((d - 1 : ℝ) ^ 2)⁻¹
  have hint_i : Integrable ((G.matchingOfColor c i).indicator fun _ ↦ a) G.edgeMeasure :=
    (integrable_const _).indicator hi_meas
  have hint_j : Integrable ((G.matchingOfColor c j).indicator fun _ ↦ a) G.edgeMeasure :=
    (integrable_const _).indicator hj_meas
  have hint_ci : Integrable (fun p ↦ ((d - 1 : ℝ) ^ 2)⁻¹ +
      (G.matchingOfColor c i).indicator (fun _ ↦ a) p) G.edgeMeasure :=
    (integrable_const _).add hint_i
  have hae : (fun p ↦ @inner ℝ ℝ _ (vi p) (vj p)) =ᵐ[G.edgeMeasure] fun p ↦
      ((d - 1 : ℝ) ^ 2)⁻¹ +
        (G.matchingOfColor c i).indicator (fun _ ↦ a) p +
        (G.matchingOfColor c j).indicator (fun _ ↦ a) p := by
    filter_upwards [(memLp_bipartiteMatchingCirc hd hBW hMi).coeFn_toLp,
      (memLp_bipartiteMatchingCirc hd hBW hMj).coeFn_toLp,
      ae_iff.mpr G.edgeMeasure_compl_adjSet] with p hpi hpj hadj
    change G.graph.Adj p.1 p.2 at hadj
    rw [RCLike.inner_apply, conj_trivial, hpi, hpj]
    rcases hBW.isBipartiteWith.mem_of_adj hadj with ⟨hpB, _⟩ | ⟨hpW, _⟩
    · rw [bipartiteMatchingCirc_color_eval_left hadj hpB i,
        bipartiteMatchingCirc_color_eval_left hadj hpB j]
      by_cases hpMi : p ∈ G.matchingOfColor c i
      · have hci : c.get p.1 p.2 hadj = i := hpMi.2
        have hpMj : p ∉ G.matchingOfColor c j :=
          Set.disjoint_left.mp (pairwise_disjoint_matchingOfColor G c hij) hpMi
        rw [Set.indicator_of_mem hpMi, Set.indicator_of_notMem hpMj]
        simp [hci, hij, a]
      · have hnei : c.get p.1 p.2 hadj ≠ i := fun h ↦ hpMi ⟨hadj, h⟩
        rw [Set.indicator_of_notMem hpMi]
        by_cases hpMj : p ∈ G.matchingOfColor c j
        · have hcj : c.get p.1 p.2 hadj = j := hpMj.2
          rw [Set.indicator_of_mem hpMj]; simp [hcj, hij.symm, a]
        · have hnej : c.get p.1 p.2 hadj ≠ j := fun h ↦ hpMj ⟨hadj, h⟩
          rw [Set.indicator_of_notMem hpMj]; simp [hnei, hnej, sq]
    · rw [bipartiteMatchingCirc_color_eval_right hBW hadj hpW i,
        bipartiteMatchingCirc_color_eval_right hBW hadj hpW j]
      by_cases hpMi : p ∈ G.matchingOfColor c i
      · have hci : c.get p.1 p.2 hadj = i := hpMi.2
        have hpMj : p ∉ G.matchingOfColor c j :=
          Set.disjoint_left.mp (pairwise_disjoint_matchingOfColor G c hij) hpMi
        rw [Set.indicator_of_mem hpMi, Set.indicator_of_notMem hpMj]
        simp [hci, hij, a]
      · have hnei : c.get p.1 p.2 hadj ≠ i := fun h ↦ hpMi ⟨hadj, h⟩
        rw [Set.indicator_of_notMem hpMi]
        by_cases hpMj : p ∈ G.matchingOfColor c j
        · have hcj : c.get p.1 p.2 hadj = j := hpMj.2
          rw [Set.indicator_of_mem hpMj]; simp [hcj, hij.symm, a]
        · have hnej : c.get p.1 p.2 hadj ≠ j := fun h ↦ hpMj ⟨hadj, h⟩
          rw [Set.indicator_of_notMem hpMj]; simp [hnei, hnej, sq]
  rw [L2.inner_def, integral_congr_ae hae, integral_add hint_ci hint_j,
    integral_add (integrable_const _) hint_i, integral_const, integral_indicator hi_meas,
    integral_indicator hj_meas, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, probReal_univ, one_mul, Measure.real_def, Measure.real_def, hi_real, hj_real]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  dsimp [a]
  field_simp
  ring

/-- Two edge subsets `M, N ⊆ J × J` agree `G.edgeMeasure`-a.e. if and only if
`G.edgeMeasure (M ∆ N) = 0`. -/
theorem ae_eq_edgeMeasure_iff_measure_symmDiff_eq_zero (G : Graphing J) (M N : Set (J × J)) :
    (∀ᵐ p ∂G.edgeMeasure, p ∈ M ↔ p ∈ N) ↔ G.edgeMeasure (M ∆ N) = 0 := by
  rw [ae_iff]
  have heq : {p : J × J | ¬ (p ∈ M ↔ p ∈ N)} = M ∆ N := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]
    tauto
  rw [heq]

/-- `G.edgeMeasure (M ∆ N) = 0` holds if and only if for `G.measure`-a.e. vertex `x`, every
neighbor `y` of `x` satisfies `(x, y) ∈ M ↔ (x, y) ∈ N`. -/
theorem ae_eq_edgeMeasure_iff_ae_forall (G : Graphing J) (M N : Set (J × J)) :
    G.edgeMeasure (M ∆ N) = 0 ↔
      ∀ᵐ x ∂G.measure, ∀ y : J, G.graph.Adj x y → ((x, y) ∈ M ↔ (x, y) ∈ N) := by
  rw [← ae_eq_edgeMeasure_iff_measure_symmDiff_eq_zero, ae_edgeMeasure_iff_ae_forall_adj]

/-- **Matching uniqueness under color-circulation span**: if `3 ≤ d`, `G` is a.e. `d`-regular and
bipartite on `(B, W)` with a proper measurable `d`-edge-coloring `c` whose bipartite matching
circulations span `G.circulationSubspace`, then every measurable perfect matching `M` of `G`
agrees `G.edgeMeasure`-a.e. with a unique color class `G.matchingOfColor c j`. -/
theorem existsUnique_colorClass_symmDiff_eq_zero_of_isPerfectMatching (G : Graphing J) {d : ℕ}
    (hd : 3 ≤ d) (hreg : G.IsRegular d) {B W : Set J} (hBW : G.IsBipartite B W)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c)
    (hspan : G.circulationSubspace ≤ Submodule.span ℝ (Set.range fun j : Fin d ↦
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (isPerfectMatching_matchingOfColor hreg hc j)).toLp
        (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j))))
    {M : Set (J × J)} (hM : G.IsPerfectMatching M) :
    ∃! j : Fin d, G.edgeMeasure (M ∆ G.matchingOfColor c j) = 0 := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  let hMc : ∀ j : Fin d, G.IsPerfectMatching (G.matchingOfColor c j) :=
    fun j ↦ isPerfectMatching_matchingOfColor hreg hc j
  let α : Fin d → J × J → ℝ := fun j ↦ G.bipartiteMatchingCirc d B W (G.matchingOfColor c j)
  let v : Fin d → Lp ℝ 2 G.edgeMeasure :=
    fun j ↦ (memLp_bipartiteMatchingCirc hd2 hBW (hMc j)).toLp (α j)
  let β : J × J → ℝ := G.bipartiteMatchingCirc d B W M
  let w : Lp ℝ 2 G.edgeMeasure := (memLp_bipartiteMatchingCirc hd2 hBW hM).toLp β
  have hw_mem : w ∈ Submodule.span ℝ (Set.range v) :=
    hspan (toLp_bipartiteMatchingCirc_mem_circulationSubspace hd2 hreg hBW hM)
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
  have hv_sum : ∑ j : Fin d, v j = 0 := by
    refine Lp.ext ?_
    have hae1 : (⇑(∑ j : Fin d, v j) : J × J → ℝ) =ᵐ[G.edgeMeasure]
        ∑ j : Fin d, α j := by
      have h1 : (⇑(∑ j : Fin d, v j) : J × J → ℝ) =ᵐ[G.edgeMeasure]
          ∑ j : Fin d, (v j : J × J → ℝ) := lp_coeFn_sum Finset.univ v
      refine h1.trans ?_
      rw [Filter.EventuallyEq]
      filter_upwards [ae_all_iff.mpr fun j ↦
        (memLp_bipartiteMatchingCirc hd2 hBW (hMc j)).coeFn_toLp] with p hp
      simp only [Finset.sum_apply] at hp ⊢
      exact Finset.sum_congr rfl fun j _ ↦ hp j
    exact (hae1.trans (sum_bipartiteMatchingCirc_color_ae_zero hd2 hBW)).trans
      (Lp.coeFn_zero ℝ 2 G.edgeMeasure).symm
  let c₀ : ℝ := (∑ j : Fin d, lam j) / (d : ℝ)
  let lam' : Fin d → ℝ := fun j ↦ lam j - c₀
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hlam'_sum : ∑ j : Fin d, lam' j = 0 := by
    simp only [lam', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c₀]
    field_simp
    ring
  have hlam'_eq : ∑ j : Fin d, lam' j • v j = w := by
    calc ∑ j : Fin d, lam' j • v j
        = ∑ j : Fin d, (lam j • v j - c₀ • v j) := Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
      _ = (∑ j : Fin d, lam j • v j) - c₀ • ∑ j : Fin d, v j := by
          rw [Finset.sum_sub_distrib, Finset.smul_sum]
      _ = w - 0 := by rw [hlam, hv_sum, smul_zero]
      _ = w := sub_zero w
  have hae_comb : (fun p : J × J ↦ ∑ j : Fin d, lam' j * α j p) =ᵐ[G.edgeMeasure] β := by
    have h1 := lp_coeFn_sum Finset.univ (fun j : Fin d ↦ lam' j • v j)
    rw [hlam'_eq] at h1
    have h2 : ∀ j : Fin d, (⇑(lam' j • v j) : J × J → ℝ) =ᵐ[G.edgeMeasure]
        fun p ↦ lam' j * α j p := fun j ↦ by
      filter_upwards [Lp.coeFn_smul (lam' j) (v j),
        (memLp_bipartiteMatchingCirc hd2 hBW (hMc j)).coeFn_toLp] with p hp1 hp2
      rw [hp1, Pi.smul_apply, smul_eq_mul, hp2]
    filter_upwards [h1, ae_all_iff.mpr h2,
      (memLp_bipartiteMatchingCirc hd2 hBW hM).coeFn_toLp] with p hp1 hp2 hpw
    change (w : J × J → ℝ) p = β p at hpw
    rw [← hpw, hp1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (hp2 j).symm
  let mu : Fin d → ℝ := fun k ↦ ((d : ℝ) / ((d : ℝ) - 1)) * lam' k
  have hae_mem : ∀ᵐ p ∂G.edgeMeasure, ∀ k : Fin d,
      p ∈ G.matchingOfColor c k → (p ∈ M ↔ mu k = 1) := by
    filter_upwards [hae_comb, ae_iff.mpr G.edgeMeasure_compl_adjSet] with p hp hadj k hk
    change G.graph.Adj p.1 p.2 at hadj
    have hBWp := hBW.isBipartiteWith.mem_of_adj hadj
    have hck : c.get p.1 p.2 hadj = k := hk.2
    have hsum_er : ∑ j ∈ Finset.univ.erase k, lam' j = -lam' k := by
      have hs := hlam'_sum
      rw [← Finset.add_sum_erase Finset.univ lam' (Finset.mem_univ k)] at hs
      linarith
    have hneq_val : (1 : ℝ) ≠ -1 / ((d : ℝ) - 1) := fun h ↦ by
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have h' : (d : ℝ) - 1 = -1 := by
        calc (d : ℝ) - 1 = 1 * ((d : ℝ) - 1) := (one_mul _).symm
          _ = (-1 / ((d : ℝ) - 1)) * ((d : ℝ) - 1) := congrArg (· * ((d : ℝ) - 1)) h
          _ = -1 := div_mul_cancel₀ _ hd1_ne
      linarith
    rcases hBWp with ⟨hpB, _⟩ | ⟨hpW, _⟩
    · have hval_j : ∀ j : Fin d, α j p = if j = k then 1 else -((d - 1 : ℝ)⁻¹) := fun j ↦ by
        dsimp [α]
        rw [bipartiteMatchingCirc_color_eval_left hadj hpB j, hck]
        simp only [eq_comm (a := k) (b := j)]
      have hval_lhs : ∑ j : Fin d, lam' j * α j p = mu k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hk_term : lam' k * α k p = lam' k := by rw [hval_j k]; simp
        have h_er : ∑ j ∈ Finset.univ.erase k, lam' j * α j p =
            (∑ j ∈ Finset.univ.erase k, lam' j) * (-((d - 1 : ℝ)⁻¹)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [hval_j j]; simp [(Finset.mem_erase.mp hj).1]
        rw [hk_term, h_er, hsum_er]
        dsimp [mu]; field_simp; ring
      have hβ : β p = mu k := hp.symm.trans hval_lhs
      dsimp [β, bipartiteMatchingCirc] at hβ
      simp only [SimpleGraph.mem_adjSet, hadj, ↓reduceIte, hpB] at hβ
      by_cases hpM : p ∈ M
      · simp only [hpM, ↓reduceIte] at hβ
        exact iff_of_true hpM hβ.symm
      · simp only [hpM, ↓reduceIte] at hβ
        exact iff_of_false hpM fun hmu ↦ hneq_val (hmu.symm.trans hβ.symm)
    · have hpB : p.1 ∉ B := Set.disjoint_right.mp hBW.isBipartiteWith.disjoint hpW
      have hval_j : ∀ j : Fin d, α j p = if j = k then -1 else (d - 1 : ℝ)⁻¹ := fun j ↦ by
        dsimp [α]
        rw [bipartiteMatchingCirc_color_eval_right hBW hadj hpW j, hck]
        simp only [eq_comm (a := k) (b := j)]
      have hval_lhs : ∑ j : Fin d, lam' j * α j p = -mu k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hk_term : lam' k * α k p = -lam' k := by rw [hval_j k]; simp
        have h_er : ∑ j ∈ Finset.univ.erase k, lam' j * α j p =
            (∑ j ∈ Finset.univ.erase k, lam' j) * ((d - 1 : ℝ)⁻¹) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [hval_j j]; simp [(Finset.mem_erase.mp hj).1]
        rw [hk_term, h_er, hsum_er]
        dsimp [mu]; field_simp; ring
      have hβ : β p = -mu k := hp.symm.trans hval_lhs
      dsimp [β, bipartiteMatchingCirc] at hβ
      simp only [SimpleGraph.mem_adjSet, hadj, ↓reduceIte, hpB, hpW] at hβ
      by_cases hpM : p ∈ M
      · simp only [hpM, ↓reduceIte, neg_inj] at hβ
        exact iff_of_true hpM hβ.symm
      · simp only [hpM, ↓reduceIte] at hβ
        refine iff_of_false hpM fun hmu ↦ ?_
        rw [hmu] at hβ
        have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        have hpos : (0 : ℝ) < 1 / ((d : ℝ) - 1) := one_div_pos.mpr (by linarith)
        linarith
  have hdiff_zero : ∀ k : Fin d, mu k = 1 →
      G.edgeMeasure (G.matchingOfColor c k \ M) = 0 := fun k hk ↦ by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae_mem)
    intro hmem
    exact hp.2 ((hmem k hp.1).mpr hk)
  have hinter_zero : ∀ k : Fin d, mu k ≠ 1 →
      G.edgeMeasure (M ∩ G.matchingOfColor c k) = 0 := fun k hk ↦ by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae_mem)
    intro hmem
    exact hk ((hmem k hp.2).mp hp.1)
  have hM_part : M = ⋃ k : Fin d, (M ∩ G.matchingOfColor c k) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hpM ↦ ?_, fun ⟨_, hpM, _⟩ ↦ hpM⟩
    have hadj := hM.isBorelEdgeSet.subset_adjSet hpM
    exact ⟨c.get p.1 p.2 hadj, hpM, hadj, rfl⟩
  have hM_disj : Pairwise (Disjoint on fun k : Fin d ↦ M ∩ G.matchingOfColor c k) := fun i j hij ↦
    (pairwise_disjoint_matchingOfColor G c hij).mono Set.inter_subset_right Set.inter_subset_right
  have hM_meas : ∀ k : Fin d, MeasurableSet (M ∩ G.matchingOfColor c k) :=
    fun k ↦ hM.isBorelEdgeSet.measurableSet.inter (hc.1 k)
  have hsum_inter : ∑ k : Fin d, G.edgeMeasure (M ∩ G.matchingOfColor c k) = (d : ℝ≥0∞)⁻¹ := by
    have hu := measure_iUnion (μ := G.edgeMeasure) hM_disj hM_meas
    rw [tsum_fintype, ← hM_part] at hu
    exact hu.symm.trans (hM.edgeMeasure_eq hreg hd1)
  have hex : ∃ j : Fin d, mu j = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ∑ k : Fin d, G.edgeMeasure (M ∩ G.matchingOfColor c k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hinter_zero k (hno k)
    rw [hsum_inter] at h0
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)) h0
  obtain ⟨j, hj⟩ := hex
  have hMk_eq : G.edgeMeasure (G.matchingOfColor c j) =
      G.edgeMeasure (M ∩ G.matchingOfColor c j) := by
    have h1 := measure_inter_add_sdiff (G.matchingOfColor c j) hM.isBorelEdgeSet.measurableSet
      (μ := G.edgeMeasure)
    rw [Set.inter_comm (G.matchingOfColor c j) M, hdiff_zero j hj, add_zero] at h1
    exact h1.symm
  have hMj_val : G.edgeMeasure (M ∩ G.matchingOfColor c j) = (d : ℝ≥0∞)⁻¹ := by
    rw [← hMk_eq, edgeMeasure_matchingOfColor hreg hd1 hc j]
  have hM_split : G.edgeMeasure (M \ G.matchingOfColor c j) +
      G.edgeMeasure (M ∩ G.matchingOfColor c j) = G.edgeMeasure M := by
    rw [add_comm]
    exact measure_inter_add_sdiff M (hc.1 j)
  rw [hMj_val, hM.edgeMeasure_eq hreg hd1] at hM_split
  have hM_diff_zero : G.edgeMeasure (M \ G.matchingOfColor c j) = 0 := by
    have hfin : (d : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [hd0.ne'])
    exact (ENNReal.add_left_inj hfin).mp (hM_split.trans (zero_add _).symm)
  refine ⟨j, ?_, fun i hi ↦ ?_⟩
  · dsimp only
    rw [Set.symmDiff_def]
    exact measure_union_null hM_diff_zero (hdiff_zero j hj)
  · by_contra hij
    have hsub : G.matchingOfColor c i ∆ G.matchingOfColor c j ⊆
        (M ∆ G.matchingOfColor c i) ∪ (M ∆ G.matchingOfColor c j) := by
      intro p hp
      by_cases hpM : p ∈ M <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨hpM, h2⟩)
      · exact Or.inl (Or.inl ⟨hpM, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, hpM⟩)
      · exact Or.inr (Or.inr ⟨h1, hpM⟩)
    have hsymm_zero : G.edgeMeasure (G.matchingOfColor c i ∆ G.matchingOfColor c j) = 0 :=
      measure_mono_null hsub (measure_union_null hi (by
        rw [Set.symmDiff_def]
        exact measure_union_null hM_diff_zero (hdiff_zero j hj)))
    exact not_ae_eq_matchingOfColor hreg hd0 hc hij hsymm_zero

/-- Vertex-measure a.e. version of matching uniqueness under color-circulation span. -/
theorem existsUnique_colorClass_ae_forall_of_isPerfectMatching (G : Graphing J) {d : ℕ}
    (hd : 3 ≤ d) (hreg : G.IsRegular d) {B W : Set J} (hBW : G.IsBipartite B W)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c)
    (hspan : G.circulationSubspace ≤ Submodule.span ℝ (Set.range fun j : Fin d ↦
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (isPerfectMatching_matchingOfColor hreg hc j)).toLp
        (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j))))
    {M : Set (J × J)} (hM : G.IsPerfectMatching M) :
    ∃! j : Fin d,
      ∀ᵐ x ∂G.measure, ∀ y : J, G.graph.Adj x y →
        ((x, y) ∈ M ↔ (x, y) ∈ G.matchingOfColor c j) := by
  simpa only [← ae_eq_edgeMeasure_iff_ae_forall] using
    existsUnique_colorClass_symmDiff_eq_zero_of_isPerfectMatching G hd hreg hBW hc hspan hM

end ColorCirculationsAndUniqueness

end BipartiteMatchingCirculations

section FiniteWitnesses

local instance instEdgeColoringDiscreteFinTwoSum :
    DiscreteMeasurableSpace (Fin 2 ⊕ Fin 2) where
  forall_measurableSet _ :=
    measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩

/-- Positive witness: `completeTwoGraphing` (`K₂`) is measurably bipartite with parts `{0}` and
`{1}`. -/
theorem isBipartite_completeTwoGraphing :
    completeTwoGraphing.IsBipartite ({(0 : Fin 2)} : Set (Fin 2)) {1} := by
  refine ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete, ?_⟩
  refine ⟨Set.disjoint_singleton.mpr (by decide), fun v w hvw ↦ ?_⟩
  fin_cases v <;> fin_cases w <;> simp_all [completeTwoGraphing_def]

/-- Canonical `1`-edge-coloring of `completeTwoGraphing` (`K₂`). -/
@[expose] def completeTwoEdgeColoring : completeTwoGraphing.graph.EdgeLabeling (Fin 1) :=
  fun _ ↦ 0

/-- Unfolding lemma for `SimpleGraph.Graphing.completeTwoEdgeColoring`. -/
lemma completeTwoEdgeColoring_def :
    completeTwoEdgeColoring = (fun _ ↦ 0 : completeTwoGraphing.graph.EdgeLabeling (Fin 1)) := rfl

/-- Positive witness: `completeTwoEdgeColoring` is a proper measurable `1`-edge-coloring of
`completeTwoGraphing` (`K₂`). -/
theorem isProperEdgeColoring_completeTwoEdgeColoring :
    completeTwoGraphing.IsProperEdgeColoring completeTwoEdgeColoring := by
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, ae_of_all _ fun x y z hy hz _ ↦ ?_⟩
  rw [completeTwoGraphing_def, ofFiniteGraph_graph] at hy hz
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- Negative witness: `cycleThreeGraphing` (`K₃`) is not bipartite for any measurable vertex
partition `(B, W)`. -/
theorem not_isBipartite_cycleThreeGraphing :
    ¬ ∃ B W : Set (Fin 3), cycleThreeGraphing.IsBipartite B W := by
  rintro ⟨B, W, hBW⟩
  have h01 : cycleThreeGraphing.graph.Adj (0 : Fin 3) 1 := by
    rw [cycleThreeGraphing_def, ofFiniteGraph_graph]; decide
  have h12 : cycleThreeGraphing.graph.Adj (1 : Fin 3) 2 := by
    rw [cycleThreeGraphing_def, ofFiniteGraph_graph]; decide
  have h20 : cycleThreeGraphing.graph.Adj (2 : Fin 3) 0 := by
    rw [cycleThreeGraphing_def, ofFiniteGraph_graph]; decide
  rcases hBW.isBipartiteWith.mem_of_adj h01 with ⟨h0B, h1W⟩ | ⟨h0W, h1B⟩
  · have h2B := hBW.isBipartiteWith.mem_of_mem_adj' h1W h12.symm
    have h0W := hBW.isBipartiteWith.mem_of_mem_adj h2B h20
    exact Set.disjoint_left.mp hBW.isBipartiteWith.disjoint h0B h0W
  · have h2W := hBW.isBipartiteWith.mem_of_mem_adj h1B h12
    have h0B := hBW.isBipartiteWith.mem_of_mem_adj' h2W h20.symm
    exact Set.disjoint_left.mp hBW.isBipartiteWith.disjoint h0B h0W

/-- The `4`-cycle / complete bipartite graph `K₂,₂` on `Fin 2 ⊕ Fin 2`. -/
abbrev cycleFourGraph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  completeBipartiteGraph (Fin 2) (Fin 2)

/-- Unfolding lemma for `SimpleGraph.Graphing.cycleFourGraph`. -/
lemma cycleFourGraph_def :
    cycleFourGraph = completeBipartiteGraph (Fin 2) (Fin 2) := rfl

/-- Uniform graphing `K₂,₂` on `Fin 2 ⊕ Fin 2`. -/
@[expose] noncomputable def cycleFourGraphing : Graphing (Fin 2 ⊕ Fin 2) :=
  Graphing.ofFiniteGraph cycleFourGraph

/-- Unfolding lemma for `SimpleGraph.Graphing.cycleFourGraphing`. -/
lemma cycleFourGraphing_def :
    cycleFourGraphing = Graphing.ofFiniteGraph cycleFourGraph := rfl

/-- `cycleFourGraphing` (`K₂,₂`) is a.e. `2`-regular. -/
theorem isRegular_cycleFourGraphing : cycleFourGraphing.IsRegular 2 := by
  rw [isRegular_iff]
  refine ae_of_all _ fun x ↦ ?_
  rw [deg_def, cycleFourGraphing_def, ofFiniteGraph_graph]
  rcases x with a | b
  · have heq : cycleFourGraph.neighborSet (Sum.inl a) = Set.range Sum.inr := by
      ext y; rcases y with a' | b' <;> simp [cycleFourGraph]
    rw [heq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · have heq : cycleFourGraph.neighborSet (Sum.inr b) = Set.range Sum.inl := by
      ext y; rcases y with a' | b' <;> simp [cycleFourGraph]
    rw [heq, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- Positive witness: `cycleFourGraphing` (`K₂,₂`) is measurably bipartite. -/
theorem isBipartite_cycleFourGraphing :
    cycleFourGraphing.IsBipartite (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2))
      (Set.range (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)) := by
  refine ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete, ?_⟩
  rw [cycleFourGraphing_def, ofFiniteGraph_graph]
  exact SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2)

/-- Explicit proper `2`-edge-coloring of `cycleFourGraphing` (`K₂,₂`). -/
@[expose] def cycleFourEdgeColoring : cycleFourGraphing.graph.EdgeLabeling (Fin 2) :=
  fun e ↦ Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inr b => a + b
    | Sum.inr b, Sum.inl a => a + b
    | _, _ => 0, fun x y ↦ by cases x <;> cases y <;> rfl⟩ e.val

/-- Unfolding lemma for `SimpleGraph.Graphing.cycleFourEdgeColoring`. -/
lemma cycleFourEdgeColoring_def :
    cycleFourEdgeColoring = (fun e : cycleFourGraphing.graph.edgeSet ↦
      Sym2.lift ⟨fun x y ↦ match x, y with
        | Sum.inl a, Sum.inr b => a + b
        | Sum.inr b, Sum.inl a => a + b
        | _, _ => 0, fun x y ↦ by cases x <;> cases y <;> rfl⟩ e.val) := rfl

/-- Positive witness: `cycleFourEdgeColoring` is a proper measurable `2`-edge-coloring of
`cycleFourGraphing` (`K₂,₂`). -/
theorem isProperEdgeColoring_cycleFourEdgeColoring :
    cycleFourGraphing.IsProperEdgeColoring cycleFourEdgeColoring := by
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, ae_of_all _ fun x y z hy hz hcol ↦ ?_⟩
  rw [cycleFourGraphing_def, ofFiniteGraph_graph] at hy hz
  simp only [cycleFourEdgeColoring_def, EdgeLabeling.get, Sym2.lift_mk] at hcol
  rcases x with a | b <;> rcases y with a₁ | b₁ <;> rcases z with a₂ | b₂ <;>
    simp_all [cycleFourGraph_def]

/-- Positive witness: the bipartite matching circulation of color `0` on `cycleFourGraphing`
(`K₂,₂`) is a genuine `IsCirculation`. -/
theorem isCirculation_bipartiteMatchingCirc_cycleFour :
    cycleFourGraphing.IsCirculation
      (cycleFourGraphing.bipartiteMatchingCirc 2
        (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2))
        (Set.range (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2))
        (cycleFourGraphing.matchingOfColor cycleFourEdgeColoring 0)) :=
  isCirculation_bipartiteMatchingCirc (le_refl 2) isRegular_cycleFourGraphing
    isBipartite_cycleFourGraphing
    (isPerfectMatching_matchingOfColor isRegular_cycleFourGraphing
      isProperEdgeColoring_cycleFourEdgeColoring 0)

end FiniteWitnesses

end Graphing

end SimpleGraph
