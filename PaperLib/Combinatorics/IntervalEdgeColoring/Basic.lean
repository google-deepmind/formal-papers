module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing

import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Interval Edge Colorings, Incident Extrema, and the Asratian--Kamalian Theorem

Foundational definitions and structural properties for interval edge colorings (consecutive edge
colorings) of simple graphs (`SimpleGraph V`), built on `SimpleGraph.EdgeLabeling`,
`SimpleGraph.EdgeLabeling.incidentColorSet`, `SimpleGraph.IsProperEdgeColoring`, and
`SimpleGraph.lineGraph`.

An edge labeling `C : G.EdgeLabeling ℕ` is an interval `t`-coloring (`G.IsIntervalEdgeColoring t C`)
if it is a proper edge coloring whose global palette `Set.range C` is a half-open integer interval
`Set.Ico c₁ (c₁ + t)` of `t` consecutive colors and whose incident color spectrum
`C.incidentColorSet v` at every vertex `v` is order-connected (`Set.OrdConnected`).

## Main declarations

- `SimpleGraph.EdgeLabeling.minIncidentColor`, `SimpleGraph.EdgeLabeling.maxIncidentColor`:
  incident spectrum extrema `sInf (C.incidentColorSet v)` and `sSup (C.incidentColorSet v)`, with
  vanishing lemmas at isolated vertices, membership and order bounds on incident edges, additive
  shift equivariance (`minIncidentColor_compRight_add`, `maxIncidentColor_compRight_add`), and
  graph-isomorphism pullback invariance (`minIncidentColor_pullback_iso`,
  `maxIncidentColor_pullback_iso`).
- `SimpleGraph.IsIntervalEdgeColoring`, `SimpleGraph.IsNormalizedIntervalEdgeColoring`:
  general and `1`-based (`Set.Ico 1 (1 + t)`) interval `t`-colorings, with the degree-spectrum
  identities `IsIntervalEdgeColoring.ncard_incidentColorSet_eq_degree`,
  `IsIntervalEdgeColoring.incidentColorSet_eq_Icc`, and
  `IsIntervalEdgeColoring.maxIncidentColor_add_one_eq`, shift normalization
  (`IsIntervalEdgeColoring.compRight_add`,
  `IsIntervalEdgeColoring.exists_isNormalizedIntervalEdgeColoring`,
  `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_iff`), and isomorphism pullback transport.
- `SimpleGraph.intervalColorableSet`, `SimpleGraph.IsIntervalColorable`,
  `SimpleGraph.minIntervalColors`, `SimpleGraph.maxIntervalColors`: interval colorability and the
  minimum and maximum palette-span invariants `w(G)` and `W(G)`, edge-count upper bound
  `IsIntervalEdgeColoring.le_ncard_edgeSet`, attainment of `w(G)` and `W(G)` by normalized interval
  colorings, and graph-isomorphism invariance (`Iso.isIntervalColorable_iff`,
  `Iso.minIntervalColors_eq`, `Iso.maxIntervalColors_eq`).
- `SimpleGraph.IsIntervalColorable.chromaticNumber_lineGraph_eq_maxDegree`,
  `IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree`:
  the Asratian--Kamalian theorem that every finite interval-colorable simple graph is Class 1
  (`χ'(G) = Δ(G)`), and that a nonempty `r`-regular graph with `0 < r` is interval colorable if and
  only if `χ'(G) = Δ(G)`.
- Benchmark and sharpness witnesses on `K₂`, `K₃`, and `⊥ : SimpleGraph (Fin 2)`:
  `SimpleGraph.isIntervalColorable_top_fin_two`, `SimpleGraph.minIntervalColors_top_fin_two`,
  `SimpleGraph.maxIntervalColors_top_fin_two`, `SimpleGraph.not_isIntervalColorable_top_fin_three`,
  `SimpleGraph.not_isIntervalColorable_bot_fin_two`.

## References

* Petros A. Petrosyan, Hayk H. Tepanyan, *Interval edge-colorings of composition of graphs*,
  arXiv:1508.00158 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

namespace EdgeLabeling

/-! ### Incident color spectrum extrema -/

section IncidentExtrema

variable {V V' K : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The incident color set at `v` is empty if and only if `v` is isolated in `G`. -/
lemma incidentColorSet_eq_empty_iff (C : G.EdgeLabeling K) (v : V) :
    C.incidentColorSet v = ∅ ↔ G.IsIsolated v := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h u hadj
    exact h (C.get v u hadj) (C.mem_incidentColorSet_of_adj hadj)
  · intro hv c hc
    obtain ⟨u, hadj, _⟩ := mem_incidentColorSet_iff.mp hc
    exact hv u hadj

/-- The incident color set at `v` is nonempty if and only if `v` is not isolated in `G`. -/
lemma incidentColorSet_nonempty_iff (C : G.EdgeLabeling K) (v : V) :
    (C.incidentColorSet v).Nonempty ↔ ¬ G.IsIsolated v := by
  rw [← Set.ne_empty_iff_nonempty, Ne, C.incidentColorSet_eq_empty_iff v]

/-- Pulling back an edge labeling along a graph isomorphism identifies the incident color set at `v`
with the incident color set at `e v`. -/
@[simp]
lemma incidentColorSet_pullback_iso (C : G.EdgeLabeling K) (e : G' ≃g G) (v : V') :
    (C.pullback e.toHom).incidentColorSet v = C.incidentColorSet (e v) := by
  refine Set.Subset.antisymm (C.incidentColorSet_pullback_hom_subset e.toHom v) ?_
  intro c hc
  obtain ⟨u, hu, rfl⟩ := mem_incidentColorSet_iff.mp hc
  have hu' : G'.Adj v (e.symm u) := by
    rw [← e.map_adj_iff]
    simpa using hu
  refine mem_incidentColorSet_iff.mpr ⟨e.symm u, hu', ?_⟩
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
  congr 1
  ext1
  change Sym2.map e.toHom s(v, e.symm u) = s(e v, u)
  simp

/-- Minimum color appearing on edges of `G` incident to `v` under `ℕ`-valued edge labeling `C`,
defined as `sInf (C.incidentColorSet v)` (totalized to `0` when `v` is isolated in `G`). -/
noncomputable def minIncidentColor {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (v : V) : ℕ :=
  sInf (C.incidentColorSet v)

/-- Maximum color appearing on edges of `G` incident to `v` under `ℕ`-valued edge labeling `C`,
defined as `sSup (C.incidentColorSet v)` (totalized to `0` when `v` is isolated or
`C.incidentColorSet v` is unbounded above). -/
noncomputable def maxIncidentColor {V : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling ℕ)
    (v : V) : ℕ :=
  sSup (C.incidentColorSet v)

/-- Definitional expansion of `EdgeLabeling.minIncidentColor`. -/
lemma minIncidentColor_def (C : G.EdgeLabeling ℕ) (v : V) :
    C.minIncidentColor v = sInf (C.incidentColorSet v) := rfl

/-- Definitional expansion of `EdgeLabeling.maxIncidentColor`. -/
lemma maxIncidentColor_def (C : G.EdgeLabeling ℕ) (v : V) :
    C.maxIncidentColor v = sSup (C.incidentColorSet v) := rfl

@[simp]
lemma minIncidentColor_bot (C : (⊥ : SimpleGraph V).EdgeLabeling ℕ) (v : V) :
    C.minIncidentColor v = 0 := by
  simp [minIncidentColor_def]

@[simp]
lemma maxIncidentColor_bot (C : (⊥ : SimpleGraph V).EdgeLabeling ℕ) (v : V) :
    C.maxIncidentColor v = 0 := by
  simp [maxIncidentColor_def]

/-- At an isolated vertex `v`, `C.minIncidentColor v = 0`. -/
lemma minIncidentColor_eq_zero_of_isIsolated (C : G.EdgeLabeling ℕ) {v : V}
    (hv : G.IsIsolated v) : C.minIncidentColor v = 0 := by
  rw [minIncidentColor_def, (C.incidentColorSet_eq_empty_iff v).mpr hv, Nat.sInf_empty]

/-- At an isolated vertex `v`, `C.maxIncidentColor v = 0`. -/
lemma maxIncidentColor_eq_zero_of_isIsolated (C : G.EdgeLabeling ℕ) {v : V}
    (hv : G.IsIsolated v) : C.maxIncidentColor v = 0 := by
  simp [maxIncidentColor_def, (C.incidentColorSet_eq_empty_iff v).mpr hv]

/-- At any non-isolated vertex `v`, `C.minIncidentColor v` belongs to `C.incidentColorSet v`. -/
lemma minIncidentColor_mem_of_not_isIsolated (C : G.EdgeLabeling ℕ) {v : V}
    (hv : ¬ G.IsIsolated v) : C.minIncidentColor v ∈ C.incidentColorSet v :=
  Nat.sInf_mem ((C.incidentColorSet_nonempty_iff v).mpr hv)

/-- At any non-isolated vertex `v` with finite incident color set, `C.maxIncidentColor v` belongs
to `C.incidentColorSet v`. -/
lemma maxIncidentColor_mem_of_not_isIsolated (C : G.EdgeLabeling ℕ) {v : V}
    (hv : ¬ G.IsIsolated v) (hfin : (C.incidentColorSet v).Finite) :
    C.maxIncidentColor v ∈ C.incidentColorSet v :=
  Nat.sSup_mem ((C.incidentColorSet_nonempty_iff v).mpr hv) hfin.bddAbove

/-- For every edge `{v, u}` of `G`, `C.minIncidentColor v ≤ C.get v u h`. -/
lemma minIncidentColor_le_of_adj {C : G.EdgeLabeling ℕ} {v u : V} (h : G.Adj v u) :
    C.minIncidentColor v ≤ C.get v u h :=
  Nat.sInf_le (C.mem_incidentColorSet_of_adj h)

/-- For every edge `{v, u}` of `G` at a vertex with finite incident color set,
`C.get v u h ≤ C.maxIncidentColor v`. -/
lemma le_maxIncidentColor_of_adj {C : G.EdgeLabeling ℕ} {v u : V} (h : G.Adj v u)
    (hfin : (C.incidentColorSet v).Finite) : C.get v u h ≤ C.maxIncidentColor v :=
  le_csSup hfin.bddAbove (C.mem_incidentColorSet_of_adj h)

/-- Whenever `C.incidentColorSet v` is finite, `C.minIncidentColor v ≤ C.maxIncidentColor v`. -/
lemma minIncidentColor_le_maxIncidentColor (C : G.EdgeLabeling ℕ) {v : V}
    (hfin : (C.incidentColorSet v).Finite) : C.minIncidentColor v ≤ C.maxIncidentColor v := by
  by_cases hv : G.IsIsolated v
  · rw [C.minIncidentColor_eq_zero_of_isIsolated hv]
    exact Nat.zero_le _
  · exact le_csSup hfin.bddAbove (C.minIncidentColor_mem_of_not_isIsolated hv)

/-- Shifting all edge colors by `+ p` shifts `minIncidentColor` by `+ p` at every non-isolated
vertex. -/
lemma minIncidentColor_compRight_add (C : G.EdgeLabeling ℕ) (p : ℕ) {v : V}
    (hv : ¬ G.IsIsolated v) :
    (C.compRight (· + p)).minIncidentColor v = C.minIncidentColor v + p := by
  have hmem : C.minIncidentColor v ∈ C.incidentColorSet v :=
    C.minIncidentColor_mem_of_not_isIsolated hv
  rw [minIncidentColor_def, incidentColorSet_compRight]
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨C.minIncidentColor v, hmem, rfl⟩
  · refine le_csInf ⟨C.minIncidentColor v + p, C.minIncidentColor v, hmem, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Nat.add_le_add_right (Nat.sInf_le hc) p

/-- Shifting all edge colors by `+ p` shifts `maxIncidentColor` by `+ p` at every non-isolated
vertex with finite incident color set. -/
lemma maxIncidentColor_compRight_add (C : G.EdgeLabeling ℕ) (p : ℕ) {v : V}
    (hv : ¬ G.IsIsolated v) (hfin : (C.incidentColorSet v).Finite) :
    (C.compRight (· + p)).maxIncidentColor v = C.maxIncidentColor v + p := by
  have hmem : C.maxIncidentColor v ∈ C.incidentColorSet v :=
    C.maxIncidentColor_mem_of_not_isIsolated hv hfin
  have hfin' : ((· + p) '' C.incidentColorSet v).Finite := hfin.image (· + p)
  rw [maxIncidentColor_def, incidentColorSet_compRight]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨C.maxIncidentColor v + p, C.maxIncidentColor v, hmem, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Nat.add_le_add_right (le_csSup hfin.bddAbove hc) p
  · exact le_csSup hfin'.bddAbove ⟨C.maxIncidentColor v, hmem, rfl⟩

/-- Pulling back an edge labeling along a graph isomorphism preserves `minIncidentColor`. -/
lemma minIncidentColor_pullback_iso (C : G.EdgeLabeling ℕ) (e : G' ≃g G) (v : V') :
    (C.pullback e.toHom).minIncidentColor v = C.minIncidentColor (e v) := by
  rw [minIncidentColor_def, minIncidentColor_def, C.incidentColorSet_pullback_iso e v]

/-- Pulling back an edge labeling along a graph isomorphism preserves `maxIncidentColor`. -/
lemma maxIncidentColor_pullback_iso (C : G.EdgeLabeling ℕ) (e : G' ≃g G) (v : V') :
    (C.pullback e.toHom).maxIncidentColor v = C.maxIncidentColor (e v) := by
  rw [maxIncidentColor_def, maxIncidentColor_def, C.incidentColorSet_pullback_iso e v]

end IncidentExtrema

end EdgeLabeling

/-! ### Interval edge colorings and normalized `1`-based interval colorings -/

section IntervalEdgeColoring

variable {V V' : Type*}

/-- Under a proper edge coloring of a locally finite graph, the cardinality of the incident color
set at every vertex equals its graph degree. -/
theorem IsProperEdgeColoring.ncard_incidentColorSet_eq_degree {K : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {C : G.EdgeLabeling K} (hC : G.IsProperEdgeColoring C) (v : V) :
    (C.incidentColorSet v).ncard = G.degree v := by
  classical
  let f : {u : V // u ∈ G.neighborFinset v} → K :=
    fun u ↦ C.get v u.val ((G.mem_neighborFinset v u.val).mp u.property)
  have hset : C.incidentColorSet v = ((G.neighborFinset v).attach.image f : Finset K) := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, mem_neighborFinset, f]
  have hinj : Function.Injective f := by
    intro u₁ u₂ heq
    ext1
    exact isProperEdgeColoring_iff_forall_adj.mp hC v u₁.val u₂.val
      ((G.mem_neighborFinset v u₁.val).mp u₁.property)
          ((G.mem_neighborFinset v u₂.val).mp u₂.property) heq
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_attach,
    G.card_neighborFinset_eq_degree]

/-- Under a proper edge coloring of a locally finite graph, the color degree at every vertex equals
its graph degree. -/
theorem IsProperEdgeColoring.colorDegree_eq_degree {K : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {C : G.EdgeLabeling K} (hC : G.IsProperEdgeColoring C) (v : V) :
    C.colorDegree v = G.degree v := by
  rw [EdgeLabeling.colorDegree_def]
  exact hC.ncard_incidentColorSet_eq_degree v

/-- An edge labeling `C : G.EdgeLabeling ℕ` is an **interval `t`-coloring** of `G` if `C` is a
proper edge coloring, its global palette `Set.range C` is a half-open interval
`Set.Ico c₁ (c₁ + t)` of `t` consecutive natural numbers, and the incident color set
`C.incidentColorSet v` is order-connected at every vertex `v`. -/
def IsIntervalEdgeColoring {V : Type*} (G : SimpleGraph V) (t : ℕ) (C : G.EdgeLabeling ℕ) : Prop :=
  G.IsProperEdgeColoring C ∧
    (∃ c₁ : ℕ, Set.range C = Set.Ico c₁ (c₁ + t)) ∧
    ∀ v : V, Set.OrdConnected (C.incidentColorSet v)

/-- An edge labeling `C : G.EdgeLabeling ℕ` is a **normalized (`1`-based) interval `t`-coloring**
of `G` if `C` is a proper edge coloring with `Set.range C = Set.Ico 1 (1 + t)` and order-connected
incident color sets at every vertex `v`. -/
def IsNormalizedIntervalEdgeColoring {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (C : G.EdgeLabeling ℕ) : Prop :=
  G.IsProperEdgeColoring C ∧
    Set.range C = Set.Ico 1 (1 + t) ∧
    ∀ v : V, Set.OrdConnected (C.incidentColorSet v)

/-- Definitional expansion of `SimpleGraph.IsIntervalEdgeColoring`. -/
lemma isIntervalEdgeColoring_def (G : SimpleGraph V) (t : ℕ) (C : G.EdgeLabeling ℕ) :
    G.IsIntervalEdgeColoring t C =
      (G.IsProperEdgeColoring C ∧
        (∃ c₁ : ℕ, Set.range C = Set.Ico c₁ (c₁ + t)) ∧
        ∀ v : V, Set.OrdConnected (C.incidentColorSet v)) :=
  rfl

@[simp, grind =]
theorem isIntervalEdgeColoring_iff {G : SimpleGraph V} {t : ℕ} {C : G.EdgeLabeling ℕ} :
    G.IsIntervalEdgeColoring t C ↔
      G.IsProperEdgeColoring C ∧
        (∃ c₁ : ℕ, Set.range C = Set.Ico c₁ (c₁ + t)) ∧
        ∀ v : V, Set.OrdConnected (C.incidentColorSet v) :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsNormalizedIntervalEdgeColoring`. -/
lemma isNormalizedIntervalEdgeColoring_def (G : SimpleGraph V) (t : ℕ) (C : G.EdgeLabeling ℕ) :
    G.IsNormalizedIntervalEdgeColoring t C =
      (G.IsProperEdgeColoring C ∧
        Set.range C = Set.Ico 1 (1 + t) ∧
        ∀ v : V, Set.OrdConnected (C.incidentColorSet v)) :=
  rfl

@[simp, grind =]
theorem isNormalizedIntervalEdgeColoring_iff {G : SimpleGraph V} {t : ℕ} {C : G.EdgeLabeling ℕ} :
    G.IsNormalizedIntervalEdgeColoring t C ↔
      G.IsProperEdgeColoring C ∧
        Set.range C = Set.Ico 1 (1 + t) ∧
        ∀ v : V, Set.OrdConnected (C.incidentColorSet v) :=
  Iff.rfl

/-- Every interval `t`-coloring is a proper edge coloring. -/
theorem IsIntervalEdgeColoring.isProperEdgeColoring {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) : G.IsProperEdgeColoring C :=
  hC.1

/-- An interval `t`-coloring has range equal to `Set.Ico c₁ (c₁ + t)` for some `c₁ : ℕ`. -/
theorem IsIntervalEdgeColoring.exists_range_eq_Ico {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    ∃ c₁ : ℕ, Set.range C = Set.Ico c₁ (c₁ + t) :=
  hC.2.1

/-- Under an interval `t`-coloring, every vertex has an order-connected incident color set. -/
theorem IsIntervalEdgeColoring.ordConnected_incidentColorSet {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) (v : V) :
    Set.OrdConnected (C.incidentColorSet v) :=
  hC.2.2 v

/-- Under an interval `t`-coloring, every incident color set is finite because it is contained in
the finite global palette `Set.range C = Set.Ico c₁ (c₁ + t)`. -/
theorem IsIntervalEdgeColoring.finite_incidentColorSet {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) (v : V) :
    (C.incidentColorSet v).Finite := by
  obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
  have hsub : C.incidentColorSet v ⊆ Set.Ico c₁ (c₁ + t) := by
    rw [← hc₁]
    intro c hc
    obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    exact ⟨⟨s(v, u), hu⟩, rfl⟩
  exact (Set.finite_Ico c₁ (c₁ + t)).subset hsub

/-- Every normalized interval `t`-coloring is an interval `t`-coloring. -/
theorem IsNormalizedIntervalEdgeColoring.isIntervalEdgeColoring {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    G.IsIntervalEdgeColoring t C :=
  ⟨hC.1, ⟨1, hC.2.1⟩, hC.2.2⟩

/-- Every normalized interval `t`-coloring has global palette `Set.Icc 1 t`. -/
theorem IsNormalizedIntervalEdgeColoring.range_eq_Icc {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) :
    Set.range C = Set.Icc 1 t := by
  rw [hC.2.1]
  ext c
  simp only [Set.mem_Ico, Set.mem_Icc]
  omega

/-- Every edge receives a color `≥ 1` under a normalized interval `t`-coloring. -/
theorem IsNormalizedIntervalEdgeColoring.one_le_apply {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) (e : G.edgeSet) :
    1 ≤ C e := by
  have hmem : C e ∈ Set.Icc 1 t := hC.range_eq_Icc ▸ Set.mem_range_self e
  exact hmem.1

/-- Every edge receives a color `≤ t` under a normalized interval `t`-coloring. -/
theorem IsNormalizedIntervalEdgeColoring.apply_le {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) (e : G.edgeSet) :
    C e ≤ t := by
  have hmem : C e ∈ Set.Icc 1 t := hC.range_eq_Icc ▸ Set.mem_range_self e
  exact hmem.2

/-- Under a normalized interval `t`-coloring, every non-isolated vertex `v` has
`1 ≤ C.minIncidentColor v`. -/
theorem IsNormalizedIntervalEdgeColoring.one_le_minIncidentColor {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) {v : V}
    (hv : ¬ G.IsIsolated v) : 1 ≤ C.minIncidentColor v := by
  obtain ⟨u, hu, heq⟩ :=
    EdgeLabeling.mem_incidentColorSet_iff.mp (C.minIncidentColor_mem_of_not_isIsolated hv)
  rw [← heq, EdgeLabeling.get_eq]
  exact hC.one_le_apply ⟨s(v, u), hu⟩

/-- Under a normalized interval `t`-coloring, every vertex `v` has `C.maxIncidentColor v ≤ t`. -/
theorem IsNormalizedIntervalEdgeColoring.maxIncidentColor_le {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) (v : V) :
    C.maxIncidentColor v ≤ t := by
  by_cases hv : G.IsIsolated v
  · rw [C.maxIncidentColor_eq_zero_of_isIsolated hv]
    exact Nat.zero_le t
  · obtain ⟨u, hu, heq⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
      (C.maxIncidentColor_mem_of_not_isIsolated hv
        (hC.isIntervalEdgeColoring.finite_incidentColorSet v))
    rw [← heq, EdgeLabeling.get_eq]
    exact hC.apply_le ⟨s(v, u), hu⟩

/-- Under an interval `t`-coloring of a locally finite graph, the cardinality of
`C.incidentColorSet v` equals `G.degree v`. -/
theorem IsIntervalEdgeColoring.ncard_incidentColorSet_eq_degree {G : SimpleGraph V}
    [G.LocallyFinite] {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C)
    (v : V) : (C.incidentColorSet v).ncard = G.degree v :=
  hC.isProperEdgeColoring.ncard_incidentColorSet_eq_degree v

/-- **Incident interval representation.** Under an interval `t`-coloring, the incident color set at
any non-isolated vertex `v` is the closed interval `[C.minIncidentColor v, C.maxIncidentColor v]`.
-/
theorem IsIntervalEdgeColoring.incidentColorSet_eq_Icc {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) {v : V}
    (hv : ¬ G.IsIsolated v) :
    C.incidentColorSet v = Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v) := by
  have hne : (C.incidentColorSet v).Nonempty := (C.incidentColorSet_nonempty_iff v).mpr hv
  have hfin : (C.incidentColorSet v).Finite := hC.finite_incidentColorSet v
  rw [EdgeLabeling.minIncidentColor_def, EdgeLabeling.maxIncidentColor_def]
  exact (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow _) hfin.bddAbove).mp
    (hC.ordConnected_incidentColorSet v)

/-- **Degree-spectrum identity.** Under an interval `t`-coloring of a locally finite graph, every
non-isolated vertex `v` satisfies `C.maxIncidentColor v + 1 = C.minIncidentColor v + G.degree v`. -/
theorem IsIntervalEdgeColoring.maxIncidentColor_add_one_eq {G : SimpleGraph V} [G.LocallyFinite]
    {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) {v : V}
    (hv : ¬ G.IsIsolated v) :
    C.maxIncidentColor v + 1 = C.minIncidentColor v + G.degree v := by
  have hle : C.minIncidentColor v ≤ C.maxIncidentColor v :=
    C.minIncidentColor_le_maxIncidentColor (hC.finite_incidentColorSet v)
  have hcard : (Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v)).ncard = G.degree v := by
    rw [← hC.incidentColorSet_eq_Icc hv, hC.ncard_incidentColorSet_eq_degree v]
  have hIcc : (Set.Icc (C.minIncidentColor v) (C.maxIncidentColor v)).ncard =
      C.maxIncidentColor v + 1 - C.minIncidentColor v := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Subtracted form of the degree-spectrum identity at any non-isolated vertex `v`:
`C.maxIncidentColor v - C.minIncidentColor v = G.degree v - 1`. -/
theorem IsIntervalEdgeColoring.maxIncidentColor_sub_minIncidentColor_eq {G : SimpleGraph V}
    [G.LocallyFinite] {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) {v : V}
    (hv : ¬ G.IsIsolated v) :
    C.maxIncidentColor v - C.minIncidentColor v = G.degree v - 1 := by
  have h := hC.maxIncidentColor_add_one_eq hv
  omega

/-- Shifting all edge colors of an interval `t`-coloring by `+ p` produces an interval
`t`-coloring. -/
theorem IsIntervalEdgeColoring.compRight_add {G : SimpleGraph V} {t : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsIntervalEdgeColoring t C) (p : ℕ) :
    G.IsIntervalEdgeColoring t (C.compRight (· + p)) := by
  refine ⟨hC.isProperEdgeColoring.compRight_of_injective (add_left_injective p), ?_, ?_⟩
  · obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
    refine ⟨c₁ + p, ?_⟩
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      rw [EdgeLabeling.compRight_apply]
      have he : C e ∈ Set.Ico c₁ (c₁ + t) := hc₁ ▸ Set.mem_range_self e
      rw [Set.mem_Ico] at he ⊢
      omega
    · rintro ⟨hy1, hy2⟩
      have hmem : y - p ∈ Set.range C := by
        rw [hc₁]
        exact ⟨by omega, by omega⟩
      obtain ⟨e, he⟩ := hmem
      refine ⟨e, ?_⟩
      rw [EdgeLabeling.compRight_apply, he]
      omega
  · intro v
    rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    change a + p ≤ z at hza
    change z ≤ b + p at hzb
    exact ⟨z - p, (hC.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩,
      show (z - p) + p = z by omega⟩

/-- Any interval `t`-coloring with `0 < t` can be canonically shifted to a normalized (`1`-based)
interval `t`-coloring via `c ↦ c - sInf (Set.range C) + 1`. -/
theorem IsIntervalEdgeColoring.exists_isNormalizedIntervalEdgeColoring {G : SimpleGraph V}
    {t : ℕ} (ht : 0 < t) {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    ∃ C' : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t C' := by
  let c₀ : ℕ := sInf (Set.range C)
  obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
  have hc₀_eq : c₀ = c₁ := by
    dsimp only [c₀]
    rw [hc₁]
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le ⟨le_rfl, Nat.lt_add_of_pos_right ht⟩
    · exact le_csInf ⟨c₁, le_rfl, Nat.lt_add_of_pos_right ht⟩ fun x hx ↦ hx.1
  have hrange : Set.range C = Set.Ico c₀ (c₀ + t) := hc₀_eq ▸ hc₁
  let f : ℕ → ℕ := fun c ↦ c - c₀ + 1
  refine ⟨C.compRight f, ?_, ?_, ?_⟩
  · intro e₁ e₂ hadj heq
    have he₁ : c₀ ≤ C e₁ := (hrange ▸ Set.mem_range_self e₁).1
    have he₂ : c₀ ≤ C e₂ := (hrange ▸ Set.mem_range_self e₂).1
    have hce : C e₁ = C e₂ := by
      simp only [EdgeLabeling.compRight_apply, f] at heq
      omega
    exact hC.isProperEdgeColoring hadj hce
  · ext y
    constructor
    · rintro ⟨e, rfl⟩
      rw [EdgeLabeling.compRight_apply]
      have he : C e ∈ Set.Ico c₀ (c₀ + t) := hrange ▸ Set.mem_range_self e
      rw [Set.mem_Ico] at he ⊢
      dsimp only [f]
      omega
    · rintro ⟨hy1, hy2⟩
      have hmem : c₀ + y - 1 ∈ Set.range C := by
        rw [hrange]
        exact ⟨by omega, by omega⟩
      obtain ⟨e, he⟩ := hmem
      refine ⟨e, ?_⟩
      rw [EdgeLabeling.compRight_apply, he]
      dsimp only [f]
      omega
  · intro v
    rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    have ha₀ : c₀ ≤ a := by
      obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
      exact (hrange ▸ Set.mem_range_self (⟨s(v, u), hu⟩ : G.edgeSet)).1
    have hb₀ : c₀ ≤ b := by
      obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hb
      exact (hrange ▸ Set.mem_range_self (⟨s(v, u), hu⟩ : G.edgeSet)).1
    change a - c₀ + 1 ≤ z at hza
    change z ≤ b - c₀ + 1 at hzb
    exact ⟨z + c₀ - 1, (hC.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩,
      show (z + c₀ - 1) - c₀ + 1 = z by omega⟩

/-- For `0 < t`, `G` admits a normalized interval `t`-coloring if and only if `G` admits an
interval `t`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_iff {G : SimpleGraph V} {t : ℕ} (ht : 0 < t) :
    (∃ C : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t C) ↔
      ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC.isIntervalEdgeColoring⟩,
    fun ⟨_, hC⟩ ↦ hC.exists_isNormalizedIntervalEdgeColoring ht⟩

private lemma range_pullback_iso {K : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (C : G.EdgeLabeling K) (e : G' ≃g G) :
    Set.range (C.pullback e.toHom) = Set.range C := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.toHom.mapEdgeSet x, rfl⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    induction s using Sym2.ind with | _ u w =>
    have hadj' : G'.Adj (e.symm u) (e.symm w) := by
      rw [← e.map_adj_iff]
      simpa using hs
    refine ⟨⟨s(e.symm u, e.symm w), hadj'⟩, ?_⟩
    rw [EdgeLabeling.pullback_apply]
    congr 1
    ext1
    change Sym2.map e.toHom s(e.symm u, e.symm w) = s(u, w)
    simp

/-- Pulling back an interval `t`-coloring along a graph isomorphism yields an interval
`t`-coloring. -/
theorem IsIntervalEdgeColoring.pullback_iso {G : SimpleGraph V} {G' : SimpleGraph V'} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) (e : G' ≃g G) :
    G'.IsIntervalEdgeColoring t (C.pullback e.toHom) := by
  refine ⟨hC.isProperEdgeColoring.pullback_of_injective e.toHom e.injective, ?_, ?_⟩
  · rw [range_pullback_iso C e]
    exact hC.exists_range_eq_Ico
  · intro v
    rw [C.incidentColorSet_pullback_iso e v]
    exact hC.ordConnected_incidentColorSet (e v)

/-- Pulling back a normalized interval `t`-coloring along a graph isomorphism yields a normalized
interval `t`-coloring. -/
theorem IsNormalizedIntervalEdgeColoring.pullback_iso {G : SimpleGraph V} {G' : SimpleGraph V'}
    {t : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsNormalizedIntervalEdgeColoring t C) (e : G' ≃g G) :
    G'.IsNormalizedIntervalEdgeColoring t (C.pullback e.toHom) := by
  refine ⟨hC.1.pullback_of_injective e.toHom e.injective, ?_, ?_⟩
  · rw [range_pullback_iso C e]
    exact hC.2.1
  · intro v
    rw [C.incidentColorSet_pullback_iso e v]
    exact hC.2.2 (e v)

end IntervalEdgeColoring

/-! ### Interval colorability and palette-span invariants `w(G)` and `W(G)` -/

section SpanInvariants

variable {V V' : Type*}

/-- The set of positive palette spans `t > 0` for which `G` admits an interval `t`-coloring. -/
def intervalColorableSet {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {t : ℕ | 0 < t ∧ ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C}

/-- A simple graph `G` is **interval colorable** if it admits an interval `t`-coloring for some
positive palette span `t > 0`. -/
def IsIntervalColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ t : ℕ, 0 < t ∧ ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C

/-- The minimum number `w(G)` of colors in an interval edge coloring of `G`, defined as
`sInf G.intervalColorableSet` (totalized to `0` when `G` is not interval colorable). -/
noncomputable def minIntervalColors {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf G.intervalColorableSet

/-- The maximum number `W(G)` of colors in an interval edge coloring of `G`, defined as
`sSup G.intervalColorableSet` (totalized to `0` when `G` is not interval colorable or when
`G.intervalColorableSet` is unbounded above). -/
noncomputable def maxIntervalColors {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup G.intervalColorableSet

/-- Definitional expansion of `SimpleGraph.intervalColorableSet`. -/
lemma intervalColorableSet_def (G : SimpleGraph V) :
    G.intervalColorableSet =
      {t : ℕ | 0 < t ∧ ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C} :=
  rfl

/-- Definitional expansion of `SimpleGraph.IsIntervalColorable`. -/
lemma isIntervalColorable_def (G : SimpleGraph V) :
    G.IsIntervalColorable =
      (∃ t : ℕ, 0 < t ∧ ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C) :=
  rfl

/-- Definitional expansion of `SimpleGraph.minIntervalColors`. -/
lemma minIntervalColors_def (G : SimpleGraph V) :
    G.minIntervalColors = sInf G.intervalColorableSet :=
  rfl

/-- Definitional expansion of `SimpleGraph.maxIntervalColors`. -/
lemma maxIntervalColors_def (G : SimpleGraph V) :
    G.maxIntervalColors = sSup G.intervalColorableSet :=
  rfl

@[simp, grind =]
theorem mem_intervalColorableSet_iff {G : SimpleGraph V} {t : ℕ} :
    t ∈ G.intervalColorableSet ↔
      0 < t ∧ ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C :=
  Iff.rfl

@[simp, grind =]
theorem isIntervalColorable_iff {G : SimpleGraph V} :
    G.IsIntervalColorable ↔
      ∃ t : ℕ, 0 < t ∧ ∃ C : G.EdgeLabeling ℕ, G.IsIntervalEdgeColoring t C :=
  Iff.rfl

/-- `G` is interval colorable if and only if `G.intervalColorableSet` is nonempty. -/
theorem isIntervalColorable_iff_nonempty_intervalColorableSet {G : SimpleGraph V} :
    G.IsIntervalColorable ↔ G.intervalColorableSet.Nonempty :=
  Iff.rfl

/-- The edgeless graph `⊥` is never interval colorable because no coloring on an empty edge set can
have a nonempty palette `Set.Ico c₁ (c₁ + t)` with `0 < t`. -/
theorem not_isIntervalColorable_bot : ¬ (⊥ : SimpleGraph V).IsIntervalColorable := by
  rintro ⟨t, ht, C, _, ⟨c₁, hc₁⟩, _⟩
  have hmem : c₁ ∈ Set.range C := by
    rw [hc₁]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right ht⟩
  obtain ⟨e, _⟩ := hmem
  exact False.elim (by simpa using e.property)

/-- Every interval-colorable graph is distinct from `⊥`. -/
theorem IsIntervalColorable.ne_bot {G : SimpleGraph V} (hG : G.IsIntervalColorable) : G ≠ ⊥ :=
  fun h ↦ not_isIntervalColorable_bot (h ▸ hG)

/-- Every interval-colorable graph has at least one edge. -/
theorem IsIntervalColorable.edgeSet_nonempty {G : SimpleGraph V} (hG : G.IsIntervalColorable) :
    G.edgeSet.Nonempty := by
  obtain ⟨t, ht, C, _, ⟨c₁, hc₁⟩, _⟩ := hG
  have hmem : c₁ ∈ Set.range C := by
    rw [hc₁]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right ht⟩
  obtain ⟨e, _⟩ := hmem
  exact ⟨e.val, e.property⟩

/-- The vertex type of any interval-colorable graph is nontrivial. -/
theorem IsIntervalColorable.nontrivial {G : SimpleGraph V} (hG : G.IsIntervalColorable) :
    Nontrivial V := by
  obtain ⟨e, he⟩ := hG.edgeSet_nonempty
  induction e using Sym2.ind with | _ u v =>
  exact ⟨⟨u, v, G.ne_of_adj he⟩⟩

/-- On a graph with a finite vertex type, the number of colors `t` in any interval `t`-coloring is
at most the number of edges `G.edgeSet.ncard`. -/
theorem IsIntervalEdgeColoring.le_ncard_edgeSet [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) : t ≤ G.edgeSet.ncard := by
  obtain ⟨c₁, hc₁⟩ := hC.exists_range_eq_Ico
  have hcard_range : (Set.range C).ncard = t := by
    rw [hc₁, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
    omega
  let g : G.edgeSet → ℕ := fun e ↦ C e
  have hle : (Set.range g).ncard ≤ (Set.univ : Set G.edgeSet).ncard := by
    rw [← Set.image_univ]
    exact Set.ncard_image_le Set.finite_univ
  change (Set.range C).ncard ≤ (Set.univ : Set G.edgeSet).ncard at hle
  rw [hcard_range, Set.ncard_univ, Nat.card_coe_set_eq] at hle
  exact hle

/-- On a graph with a finite vertex type, `G.intervalColorableSet` is bounded above by
`G.edgeSet.ncard`. -/
theorem bddAbove_intervalColorableSet [Finite V] (G : SimpleGraph V) :
    BddAbove G.intervalColorableSet :=
  ⟨G.edgeSet.ncard, fun _ ⟨_, _, hC⟩ ↦ hC.le_ncard_edgeSet⟩

/-- For any interval-colorable graph `G`, `G.minIntervalColors` belongs to
`G.intervalColorableSet`. -/
theorem IsIntervalColorable.minIntervalColors_mem {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : G.minIntervalColors ∈ G.intervalColorableSet :=
  Nat.sInf_mem (isIntervalColorable_iff_nonempty_intervalColorableSet.mp hG)

/-- For any interval-colorable graph `G`, `0 < G.minIntervalColors`. -/
theorem IsIntervalColorable.minIntervalColors_pos {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : 0 < G.minIntervalColors :=
  hG.minIntervalColors_mem.1

/-- Every interval-colorable graph admits a normalized interval coloring with
`G.minIntervalColors` colors. -/
theorem IsIntervalColorable.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
    {G : SimpleGraph V} (hG : G.IsIntervalColorable) :
    ∃ C : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring G.minIntervalColors C := by
  obtain ⟨ht, C, hC⟩ := hG.minIntervalColors_mem
  exact hC.exists_isNormalizedIntervalEdgeColoring ht

/-- `G.minIntervalColors` is a lower bound on the palette span `t` of any interval `t`-coloring
with `0 < t`. -/
theorem IsIntervalColorable.minIntervalColors_le {G : SimpleGraph V} {t : ℕ} (ht : 0 < t)
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) : G.minIntervalColors ≤ t :=
  Nat.sInf_le ⟨ht, C, hC⟩

/-- On a finite vertex type, `G.maxIntervalColors` belongs to `G.intervalColorableSet` whenever `G`
is interval colorable. -/
theorem IsIntervalColorable.maxIntervalColors_mem [Finite V] {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : G.maxIntervalColors ∈ G.intervalColorableSet :=
  Nat.sSup_mem (isIntervalColorable_iff_nonempty_intervalColorableSet.mp hG)
    G.bddAbove_intervalColorableSet

/-- On a finite vertex type, `0 < G.maxIntervalColors` whenever `G` is interval colorable. -/
theorem IsIntervalColorable.maxIntervalColors_pos [Finite V] {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : 0 < G.maxIntervalColors :=
  hG.maxIntervalColors_mem.1

/-- On a finite vertex type, every interval-colorable graph admits a normalized interval coloring
with `G.maxIntervalColors` colors. -/
theorem IsIntervalColorable.exists_isNormalizedIntervalEdgeColoring_maxIntervalColors [Finite V]
    {G : SimpleGraph V} (hG : G.IsIntervalColorable) :
    ∃ C : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring G.maxIntervalColors C := by
  obtain ⟨ht, C, hC⟩ := hG.maxIntervalColors_mem
  exact hC.exists_isNormalizedIntervalEdgeColoring ht

/-- On a finite vertex type, `G.maxIntervalColors` is an upper bound on the palette span `t` of any
interval `t`-coloring with `0 < t`. -/
theorem IsIntervalColorable.le_maxIntervalColors [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 0 < t) {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    t ≤ G.maxIntervalColors :=
  le_csSup G.bddAbove_intervalColorableSet ⟨ht, C, hC⟩

/-- On a finite vertex type, `G.minIntervalColors ≤ G.maxIntervalColors` whenever `G` is interval
colorable. -/
theorem IsIntervalColorable.minIntervalColors_le_maxIntervalColors [Finite V] {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : G.minIntervalColors ≤ G.maxIntervalColors :=
  Nat.sInf_le hG.maxIntervalColors_mem

/-- Graph isomorphisms preserve `intervalColorableSet`. -/
theorem Iso.intervalColorableSet_eq {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.intervalColorableSet = G'.intervalColorableSet := by
  ext t
  simp only [mem_intervalColorableSet_iff]
  exact ⟨fun ⟨ht, C, hC⟩ ↦ ⟨ht, C.pullback e.symm.toHom, hC.pullback_iso e.symm⟩,
    fun ⟨ht, C', hC'⟩ ↦ ⟨ht, C'.pullback e.toHom, hC'.pullback_iso e⟩⟩

/-- Graph isomorphisms preserve interval colorability. -/
theorem Iso.isIntervalColorable_iff {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.IsIntervalColorable ↔ G'.IsIntervalColorable := by
  rw [isIntervalColorable_iff_nonempty_intervalColorableSet,
    isIntervalColorable_iff_nonempty_intervalColorableSet, e.intervalColorableSet_eq]

/-- Graph isomorphisms preserve `minIntervalColors`. -/
theorem Iso.minIntervalColors_eq {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.minIntervalColors = G'.minIntervalColors := by
  rw [minIntervalColors_def, minIntervalColors_def, e.intervalColorableSet_eq]

/-- Graph isomorphisms preserve `maxIntervalColors`. -/
theorem Iso.maxIntervalColors_eq {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.maxIntervalColors = G'.maxIntervalColors := by
  rw [maxIntervalColors_def, maxIntervalColors_def, e.intervalColorableSet_eq]

end SpanInvariants

/-! ### Asratian--Kamalian theorem and benchmark witnesses -/

section AsratianKamalian

private lemma eq_of_mod_eq_of_sub_lt {a b Δ : ℕ} (hmod : a % Δ = b % Δ) (hab : a ≤ b)
    (hlt : b < a + Δ) : a = b := by
  by_contra hne
  have hpos : 0 < b - a := Nat.sub_pos_of_lt (lt_of_le_of_ne hab hne)
  have hdvd : Δ ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod
  have hle : Δ ≤ b - a := Nat.le_of_dvd hpos hdvd
  omega

/-- **Asratian--Kamalian theorem (necessary Class-1 condition).** Every finite interval-colorable
simple graph `G` has chromatic index `G.lineGraph.chromaticNumber` equal to its maximum degree
`G.maxDegree` (obtained by reducing any interval edge coloring modulo `G.maxDegree`). -/
theorem IsIntervalColorable.chromaticNumber_lineGraph_eq_maxDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsIntervalColorable) :
    G.lineGraph.chromaticNumber = G.maxDegree := by
  have hne : G ≠ ⊥ := hG.ne_bot
  obtain ⟨t, _, C, hC⟩ := hG
  have hΔ_pos : 0 < G.maxDegree :=
    Nat.pos_of_ne_zero (mt maxDegree_eq_zero_iff.mp hne)
  let Cmod : G.EdgeLabeling (Fin G.maxDegree) :=
    C.compRight fun c ↦ ⟨c % G.maxDegree, Nat.mod_lt c hΔ_pos⟩
  have hproper : G.IsProperEdgeColoring Cmod := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    have hv : ¬ G.IsIsolated v := fun hv ↦ hv w₁ h₁
    have hfin : (C.incidentColorSet v).Finite := hC.finite_incidentColorSet v
    have hc₁_min : C.minIncidentColor v ≤ C.get v w₁ h₁ := C.minIncidentColor_le_of_adj h₁
    have hc₁_max : C.get v w₁ h₁ ≤ C.maxIncidentColor v := C.le_maxIncidentColor_of_adj h₁ hfin
    have hc₂_min : C.minIncidentColor v ≤ C.get v w₂ h₂ := C.minIncidentColor_le_of_adj h₂
    have hc₂_max : C.get v w₂ h₂ ≤ C.maxIncidentColor v := C.le_maxIncidentColor_of_adj h₂ hfin
    have hspan : C.maxIncidentColor v + 1 = C.minIncidentColor v + G.degree v :=
      hC.maxIncidentColor_add_one_eq hv
    have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hmod : C.get v w₁ h₁ % G.maxDegree = C.get v w₂ h₂ % G.maxDegree :=
      congrArg Fin.val hcol
    have hceq : C.get v w₁ h₁ = C.get v w₂ h₂ := by
      rcases le_total (C.get v w₁ h₁) (C.get v w₂ h₂) with hle | hle
      · exact eq_of_mod_eq_of_sub_lt hmod hle (by omega)
      · exact (eq_of_mod_eq_of_sub_lt hmod.symm hle (by omega)).symm
    exact isProperEdgeColoring_iff_forall_adj.mp hC.isProperEdgeColoring v w₁ w₂ h₁ h₂ hceq
  have hcol_lg : G.lineGraph.Colorable G.maxDegree :=
    colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨Cmod, hproper⟩
  exact le_antisymm hcol_lg.chromaticNumber_le G.maxDegree_le_chromaticNumber_lineGraph

/-- **Asratian--Kamalian characterization for regular graphs.** A nonempty finite `r`-regular
simple graph `G` with `0 < r` is interval colorable if and only if its chromatic index
`G.lineGraph.chromaticNumber` equals `G.maxDegree`. -/
theorem IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    G.IsIntervalColorable ↔ G.lineGraph.chromaticNumber = G.maxDegree := by
  refine ⟨fun hG ↦ hG.chromaticNumber_lineGraph_eq_maxDegree, fun hχ ↦ ?_⟩
  have hmax : G.maxDegree = r := hreg.maxDegree_eq
  have hle : G.lineGraph.chromaticNumber ≤ (r : ℕ) := by
    rw [hχ, hmax]
  have hcol : G.lineGraph.Colorable r := (chromaticNumber_le_iff_colorable (n := r)).mp hle
  obtain ⟨C₀, hC₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let f : Fin r → ℕ := fun a ↦ a.val + 1
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext (Nat.add_right_cancel hab)
  let C : G.EdgeLabeling ℕ := C₀.compRight f
  have hproper : G.IsProperEdgeColoring C := hC₀.compRight_of_injective hf
  have hinc : ∀ v : V, C.incidentColorSet v = Set.Ico 1 (1 + r) := by
    intro v
    have hsub : C.incidentColorSet v ⊆ (Finset.Ico 1 (1 + r) : Set ℕ) := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
      simp only [Finset.coe_Ico, Set.mem_Ico, C, EdgeLabeling.compRight_get, f]
      exact ⟨by omega, by omega⟩
    have hcard_Ico : ((Finset.Ico 1 (1 + r) : Finset ℕ) : Set ℕ).ncard ≤
        (C.incidentColorSet v).ncard := by
      rw [Set.ncard_coe_finset, Nat.card_Ico, hproper.ncard_incidentColorSet_eq_degree v, hreg v]
      omega
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard_Ico (Finset.finite_toSet _)
    simpa only [Finset.coe_Ico] using heq
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hrange : Set.range C = Set.Ico 1 (1 + r) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨e, rfl⟩
      simp only [Set.mem_Ico, C, EdgeLabeling.compRight_apply, f]
      exact ⟨by omega, by omega⟩
    · rw [← hinc v₀]
      intro c hc
      obtain ⟨u, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
      exact ⟨⟨s(v₀, u), hu⟩, rfl⟩
  refine ⟨r, hr, C, hproper, ⟨1, hrange⟩, fun v ↦ ?_⟩
  rw [hinc v]
  exact Set.ordConnected_Ico

/-- The complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) is interval colorable. -/
theorem isIntervalColorable_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsIntervalColorable := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := IsRegularOfDegree.top
  rw [hreg.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree Nat.one_pos]
  rw [chromaticNumber_lineGraph_top_fin_two, maxDegree_top]
  rfl

private lemma ncard_edgeSet_top_fin_two_le_one :
    (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard ≤ 1 := by
  have hsub : (⊤ : SimpleGraph (Fin 2)).edgeSet ⊆ {s(0, 1)} := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, top_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The minimum interval-coloring span `w(K₂)` on `⊤ : SimpleGraph (Fin 2)` equals `1`. -/
theorem minIntervalColors_top_fin_two : (⊤ : SimpleGraph (Fin 2)).minIntervalColors = 1 := by
  refine le_antisymm ?_ isIntervalColorable_top_fin_two.minIntervalColors_pos
  obtain ⟨_, _, hC⟩ := isIntervalColorable_top_fin_two.minIntervalColors_mem
  exact hC.le_ncard_edgeSet.trans ncard_edgeSet_top_fin_two_le_one

/-- The maximum interval-coloring span `W(K₂)` on `⊤ : SimpleGraph (Fin 2)` equals `1`. -/
theorem maxIntervalColors_top_fin_two : (⊤ : SimpleGraph (Fin 2)).maxIntervalColors = 1 := by
  refine le_antisymm ?_ isIntervalColorable_top_fin_two.maxIntervalColors_pos
  obtain ⟨_, _, hC⟩ := isIntervalColorable_top_fin_two.maxIntervalColors_mem
  exact hC.le_ncard_edgeSet.trans ncard_edgeSet_top_fin_two_le_one

/-- The complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not interval colorable because
`χ'(K₃) = 3 ≠ 2 = Δ(K₃)`. -/
theorem not_isIntervalColorable_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsIntervalColorable := by
  intro h
  have hχ := h.chromaticNumber_lineGraph_eq_maxDegree
  rw [chromaticNumber_lineGraph_top_fin_three, maxDegree_top] at hχ
  exact absurd hχ (by decide)

/-- The `0`-regular edgeless graph `⊥ : SimpleGraph (Fin 2)` is not interval colorable,
demonstrating the sharpness of the positive-degree hypothesis `0 < r` in
`IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree`. -/
theorem not_isIntervalColorable_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).IsIntervalColorable :=
  not_isIntervalColorable_bot

/-- Complete sharpness certificate for `0 < r` on `⊥ : SimpleGraph (Fin 2)`: the graph is nonempty
and `0`-regular with `chromaticNumber = maxDegree = 0`, yet it is not interval colorable. -/
theorem chromaticNumber_lineGraph_eq_maxDegree_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree 0 ∧
      (⊥ : SimpleGraph (Fin 2)).lineGraph.chromaticNumber = (⊥ : SimpleGraph (Fin 2)).maxDegree ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsIntervalColorable := by
  refine ⟨IsRegularOfDegree.bot, ?_, not_isIntervalColorable_bot_fin_two⟩
  have hempty : IsEmpty (⊥ : SimpleGraph (Fin 2)).edgeSet := ⟨fun e ↦ by simpa using e.property⟩
  simp [chromaticNumber_eq_zero_of_isEmpty]

end AsratianKamalian

end SimpleGraph
