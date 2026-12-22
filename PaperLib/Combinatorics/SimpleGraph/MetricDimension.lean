module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Metric Dimension and Mixed Metric Dimension of Simple Graphs

This module develops vertex--edge distances, element distances on `V ⊕ G.edgeSet`, metric
generators, mixed metric generators, metric dimension, and mixed metric dimension on canonical
`Mathlib` `SimpleGraph` carriers:

1. **Vertex--edge and element distances**: `SimpleGraph.edgeEDist`, `SimpleGraph.edgeDist`,
   `SimpleGraph.elemEDist`, and `SimpleGraph.elemDist`, with `@[simp]` evaluation rules on
   `s(u, w)`, `Sum.inl`, and `Sum.inr`, zero-distance incidence characterizations, connectedness
   cast bridges, and graph-isomorphism invariance.
2. **Metric and mixed metric generators and dimensions**: `SimpleGraph.IsMetricGenerator`,
   `SimpleGraph.metricDim`, `SimpleGraph.IsMixedMetricGenerator`, and `SimpleGraph.mixedMetricDim`,
   with connected `dist` characterizations, subset monotonicity, `Set.univ` generators, existence of
   optimal finite resolving sets on `[Finite V]`, `1 ≤ metricDim` on `[Nontrivial V]`,
   `2 ≤ mixedMetricDim` whenever an edge exists, and isomorphism invariance.
3. **Standard graph families**: exact formula `SimpleGraph.mixedMetricDim_starGraph`
   (`(starGraph r).mixedMetricDim = Fintype.card V - 1` for `3 ≤ Fintype.card V`),
   `SimpleGraph.mixedMetricDim_starGraph_fin`, the weight-1 hypercube basis
   `SimpleGraph.hypercubeBasis`, and the upper bounds
   `SimpleGraph.mixedMetricDim_hypercubeGraph_le` and `SimpleGraph.metricDim_hypercubeGraph_le`
   for `3 ≤ n`.
4. **Non-vacuity and separation witnesses**: positive and negative witnesses for
   `IsMetricGenerator` and `IsMixedMetricGenerator` on `starGraph (0 : Fin 3)` and
   `hypercubeGraph 3`.

## Main declarations

* `SimpleGraph.edgeEDist`, `SimpleGraph.edgeDist`, `SimpleGraph.elemEDist`, `SimpleGraph.elemDist`.
* `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`,
  `SimpleGraph.IsMixedMetricGenerator`, `SimpleGraph.mixedMetricDim`.
* `SimpleGraph.Connected.isMetricGenerator_iff_dist`,
  `SimpleGraph.Connected.isMixedMetricGenerator_iff_dist`,
  `SimpleGraph.metricDim_le_mixedMetricDim`, `SimpleGraph.one_le_metricDim_of_nontrivial`,
  `SimpleGraph.two_le_mixedMetricDim_of_exists_adj`, `SimpleGraph.Iso.metricDim_eq`,
  `SimpleGraph.Iso.mixedMetricDim_eq`.
* `SimpleGraph.mem_of_isMixedMetricGenerator_starGraph`,
  `SimpleGraph.isMixedMetricGenerator_starGraph_compl_singleton`,
  `SimpleGraph.mixedMetricDim_starGraph`, `SimpleGraph.mixedMetricDim_starGraph_fin`.
* `SimpleGraph.hypercubeBasis`, `SimpleGraph.isMixedMetricGenerator_hypercubeBasis`,
  `SimpleGraph.mixedMetricDim_hypercubeGraph_le`, `SimpleGraph.metricDim_hypercubeGraph_le`.

## References

* Min Feng, Xuanlong Ma, Huiling Xu, *Completeness-resolvable graphs*, arXiv:2101.02838 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Vertex--edge and element distances -/

section Distances

variable {V W : Type*}

/-- The extended shortest-path distance in `G` from a vertex `v` to an unordered vertex pair
`e = s(u, w)`, defined as `min (G.edist v u) (G.edist v w)`. -/
noncomputable def edgeEDist (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ∞ :=
  e.lift ⟨fun u w ↦ min (G.edist v u) (G.edist v w), fun _ _ ↦ min_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.edgeEDist`. -/
theorem edgeEDist_def (G : SimpleGraph V) (v : V) (e : Sym2 V) :
    G.edgeEDist v e =
      e.lift ⟨fun u w ↦ min (G.edist v u) (G.edist v w), fun _ _ ↦ min_comm _ _⟩ := rfl

/-- Evaluation of `SimpleGraph.edgeEDist` on a pair `s(u, w)`. -/
@[simp, grind =] theorem edgeEDist_mk (G : SimpleGraph V) (v u w : V) :
    G.edgeEDist v s(u, w) = min (G.edist v u) (G.edist v w) := rfl

/-- The natural-number shortest-path distance in `G` from a vertex `v` to an unordered vertex
pair `e = s(u, w)`, defined as `min (G.dist v u) (G.dist v w)`. -/
noncomputable def edgeDist (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u w ↦ min (G.dist v u) (G.dist v w), fun _ _ ↦ min_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.edgeDist`. -/
theorem edgeDist_def (G : SimpleGraph V) (v : V) (e : Sym2 V) :
    G.edgeDist v e =
      e.lift ⟨fun u w ↦ min (G.dist v u) (G.dist v w), fun _ _ ↦ min_comm _ _⟩ := rfl

/-- Evaluation of `SimpleGraph.edgeDist` on a pair `s(u, w)`. -/
@[simp, grind =] theorem edgeDist_mk (G : SimpleGraph V) (v u w : V) :
    G.edgeDist v s(u, w) = min (G.dist v u) (G.dist v w) := rfl

/-- The extended distance from a vertex `v` to a graph element in `V ⊕ G.edgeSet`. -/
noncomputable def elemEDist (G : SimpleGraph V) (v : V) : V ⊕ G.edgeSet → ℕ∞ :=
  Sum.elim (G.edist v) fun e ↦ G.edgeEDist v e.val

/-- Definitional expansion of `SimpleGraph.elemEDist`. -/
theorem elemEDist_def (G : SimpleGraph V) (v : V) (x : V ⊕ G.edgeSet) :
    G.elemEDist v x = Sum.elim (G.edist v) (fun e ↦ G.edgeEDist v e.val) x := rfl

/-- Evaluation of `SimpleGraph.elemEDist` on a vertex `Sum.inl x`. -/
@[simp, grind =] theorem elemEDist_inl (G : SimpleGraph V) (v x : V) :
    G.elemEDist v (.inl x) = G.edist v x := rfl

/-- Evaluation of `SimpleGraph.elemEDist` on an edge `Sum.inr e`. -/
@[simp, grind =] theorem elemEDist_inr (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    G.elemEDist v (.inr e) = G.edgeEDist v e.val := rfl

/-- The natural-number distance from a vertex `v` to a graph element in `V ⊕ G.edgeSet`. -/
noncomputable def elemDist (G : SimpleGraph V) (v : V) : V ⊕ G.edgeSet → ℕ :=
  Sum.elim (G.dist v) fun e ↦ G.edgeDist v e.val

/-- Definitional expansion of `SimpleGraph.elemDist`. -/
theorem elemDist_def (G : SimpleGraph V) (v : V) (x : V ⊕ G.edgeSet) :
    G.elemDist v x = Sum.elim (G.dist v) (fun e ↦ G.edgeDist v e.val) x := rfl

/-- Evaluation of `SimpleGraph.elemDist` on a vertex `Sum.inl x`. -/
@[simp, grind =] theorem elemDist_inl (G : SimpleGraph V) (v x : V) :
    G.elemDist v (.inl x) = G.dist v x := rfl

/-- Evaluation of `SimpleGraph.elemDist` on an edge `Sum.inr e`. -/
@[simp, grind =] theorem elemDist_inr (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    G.elemDist v (.inr e) = G.edgeDist v e.val := rfl

/-- Extended vertex--edge distance is `0` if and only if the vertex is an endpoint of `e`. -/
theorem edgeEDist_eq_zero_iff (G : SimpleGraph V) {v : V} {e : Sym2 V} :
    G.edgeEDist v e = 0 ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [edgeEDist_mk, Sym2.mem_iff]
    refine ⟨fun h ↦ ?_, fun huv ↦ huv.elim (fun hvu ↦ by simp [hvu]) (fun hvw ↦ by simp [hvw])⟩
    rcases le_total (G.edist v u) (G.edist v w) with hle | hle
    · exact Or.inl (edist_eq_zero_iff.mp ((min_eq_left hle).symm.trans h))
    · exact Or.inr (edist_eq_zero_iff.mp ((min_eq_right hle).symm.trans h))

/-- If `v ∈ e`, then the natural-number vertex--edge distance `G.edgeDist v e` equals `0`. -/
theorem edgeDist_eq_zero_of_mem {G : SimpleGraph V} {v : V} {e : Sym2 V} (hv : v ∈ e) :
    G.edgeDist v e = 0 := by
  induction e using Sym2.ind with | _ u w => rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp

/-- On a connected graph, casting `G.edgeDist v e` to `ℕ∞` agrees with `G.edgeEDist v e`. -/
theorem Connected.coe_edgeDist_eq_edgeEDist {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (e : Sym2 V) : (G.edgeDist v e : ℕ∞) = G.edgeEDist v e := by
  induction e using Sym2.ind with
  | _ u w =>
    simp only [edgeDist_mk, edgeEDist_mk, ← (hconn v u).coe_dist_eq_edist,
      ← (hconn v w).coe_dist_eq_edist]
    rcases le_total (G.dist v u) (G.dist v w) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- On a connected graph, casting `G.elemDist v x` to `ℕ∞` agrees with `G.elemEDist v x`. -/
theorem Connected.coe_elemDist_eq_elemEDist {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (x : V ⊕ G.edgeSet) : (G.elemDist v x : ℕ∞) = G.elemEDist v x := by
  rcases x with u | e
  · exact (hconn v u).coe_dist_eq_edist
  · exact hconn.coe_edgeDist_eq_edgeEDist v e.val

/-- On a connected graph, `G.edgeDist v e = 0` if and only if `v ∈ e`. -/
theorem Connected.edgeDist_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected)
    {v : V} {e : Sym2 V} : G.edgeDist v e = 0 ↔ v ∈ e := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_zero, hconn.coe_edgeDist_eq_edgeEDist,
    edgeEDist_eq_zero_iff]

/-- Graph isomorphisms preserve extended vertex--edge distance. -/
@[simp] theorem Iso.edgeEDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) (e : Sym2 V) : H.edgeEDist (f v) (e.map f) = G.edgeEDist v e := by
  induction e using Sym2.ind with | _ u w => simp

/-- Graph isomorphisms preserve natural-number vertex--edge distance. -/
@[simp] theorem Iso.edgeDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) (e : Sym2 V) : H.edgeDist (f v) (e.map f) = G.edgeDist v e := by
  induction e using Sym2.ind with | _ u w => simp

/-- Graph isomorphisms preserve extended element distance on `V ⊕ G.edgeSet`. -/
@[simp] theorem Iso.elemEDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) (x : V ⊕ G.edgeSet) :
    H.elemEDist (f v) (Sum.map f f.mapEdgeSet x) = G.elemEDist v x := by
  rcases x with u | e <;> simp [Iso.mapEdgeSet]

/-- Graph isomorphisms preserve natural-number element distance on `V ⊕ G.edgeSet`. -/
@[simp] theorem Iso.elemDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) (x : V ⊕ G.edgeSet) :
    H.elemDist (f v) (Sum.map f f.mapEdgeSet x) = G.elemDist v x := by
  rcases x with u | e <;> simp [Iso.mapEdgeSet]

end Distances

/-! ### Metric generators, mixed metric generators, and graph dimensions -/

section MetricDimensions

variable {V W : Type*}

/-- A vertex subset `S : Set V` is a *metric generator* (or *resolving set*) of `G` if every
pair of distinct vertices `x ≠ y` is distinguished by its extended distance to some `v ∈ S`. -/
def IsMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.edist v x ≠ G.edist v y

/-- Definitional expansion of `SimpleGraph.IsMetricGenerator`. -/
theorem isMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsMetricGenerator S ↔ ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.edist v x ≠ G.edist v y := Iff.rfl

/-- Contrapositive characterization of `SimpleGraph.IsMetricGenerator`: vertices with identical
distances to all `v ∈ S` must coincide. -/
theorem isMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMetricGenerator S ↔ ∀ ⦃x y : V⦄, (∀ v ∈ S, G.edist v x = G.edist v y) → x = y := by
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨v, hv, hd⟩ := h hne; hd (hxy v hv),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

/-- The *metric dimension* `G.metricDim` of a simple graph `G`, defined as the infimum of
cardinalities of finite metric generators of `G` (taking the `ℕ` infimum `0` when none exists). -/
noncomputable def metricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMetricGenerator (S : Set V)}

/-- Definitional expansion of `SimpleGraph.metricDim`. -/
theorem metricDim_def (G : SimpleGraph V) :
    G.metricDim = sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMetricGenerator (S : Set V)} :=
  rfl

/-- A vertex subset `S : Set V` is a *mixed metric generator* of `G` if every pair of distinct
graph elements `x ≠ y` in `V ⊕ G.edgeSet` is distinguished by `G.elemEDist v` for some `v ∈ S`. -/
def IsMixedMetricGenerator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V ⊕ G.edgeSet⦄, x ≠ y → ∃ v ∈ S, G.elemEDist v x ≠ G.elemEDist v y

/-- Definitional expansion of `SimpleGraph.IsMixedMetricGenerator`. -/
theorem isMixedMetricGenerator_def (G : SimpleGraph V) (S : Set V) :
    G.IsMixedMetricGenerator S ↔
      ∀ ⦃x y : V ⊕ G.edgeSet⦄, x ≠ y → ∃ v ∈ S, G.elemEDist v x ≠ G.elemEDist v y := Iff.rfl

/-- Contrapositive characterization of `SimpleGraph.IsMixedMetricGenerator`: graph elements with
identical extended element distances to all `v ∈ S` must coincide. -/
theorem isMixedMetricGenerator_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMixedMetricGenerator S ↔
      ∀ ⦃x y : V ⊕ G.edgeSet⦄, (∀ v ∈ S, G.elemEDist v x = G.elemEDist v y) → x = y := by
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨v, hv, hd⟩ := h hne; hd (hxy v hv),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

/-- The *mixed metric dimension* `G.mixedMetricDim` of a simple graph `G`, defined as the infimum
of cardinalities of finite mixed metric generators of `G`. -/
noncomputable def mixedMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMixedMetricGenerator (S : Set V)}

/-- Definitional expansion of `SimpleGraph.mixedMetricDim`. -/
theorem mixedMetricDim_def (G : SimpleGraph V) :
    G.mixedMetricDim =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMixedMetricGenerator (S : Set V)} := rfl

/-- On a connected graph, `IsMetricGenerator` can be checked with natural-number `G.dist`. -/
theorem Connected.isMetricGenerator_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) :
    G.IsMetricGenerator S ↔ ∀ ⦃x y : V⦄, x ≠ y → ∃ v ∈ S, G.dist v x ≠ G.dist v y := by
  refine forall₃_congr fun x y _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← (hconn v x).coe_dist_eq_edist, ← (hconn v y).coe_dist_eq_edist, Nat.cast_injective.ne_iff]

/-- On a connected graph, `IsMixedMetricGenerator` can be checked with `G.elemDist`. -/
theorem Connected.isMixedMetricGenerator_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) :
    G.IsMixedMetricGenerator S ↔
      ∀ ⦃x y : V ⊕ G.edgeSet⦄, x ≠ y → ∃ v ∈ S, G.elemDist v x ≠ G.elemDist v y := by
  refine forall₃_congr fun x y _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [← hconn.coe_elemDist_eq_elemEDist v x, ← hconn.coe_elemDist_eq_elemEDist v y,
    Nat.cast_injective.ne_iff]

/-- Any superset of a metric generator is a metric generator. -/
theorem IsMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsMetricGenerator S) : G.IsMetricGenerator T := fun _ _ hxy ↦
  let ⟨v, hv, hne⟩ := hS hxy
  ⟨v, hST hv, hne⟩

/-- Any superset of a mixed metric generator is a mixed metric generator. -/
theorem IsMixedMetricGenerator.mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    (hS : G.IsMixedMetricGenerator S) : G.IsMixedMetricGenerator T := fun _ _ hxy ↦
  let ⟨v, hv, hne⟩ := hS hxy
  ⟨v, hST hv, hne⟩

/-- The full vertex set `Set.univ` is always a metric generator of `G`. -/
theorem isMetricGenerator_univ (G : SimpleGraph V) : G.IsMetricGenerator (Set.univ : Set V) :=
  fun x y hxy ↦ ⟨x, Set.mem_univ x, by simp [(edist_pos_of_ne hxy).ne]⟩

private lemma exists_mem_not_mem_of_ne_edgeSet {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) : ∃ v : V, v ∈ e₁.val ∧ v ∉ e₂.val := by
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := hs₁.ne
      by_contra hnot
      push Not at hnot
      have ha : a = c ∨ a = d := Sym2.mem_iff.mp (hnot a (by simp))
      have hb : b = c ∨ b = d := Sym2.mem_iff.mp (hnot b (by simp))
      apply hne
      apply Subtype.ext
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim

private lemma exists_ne_mem_of_mem_edgeSet {G : SimpleGraph V} {u : V} {e : G.edgeSet}
    (hu : u ∈ e.val) : ∃ v : V, v ∈ e.val ∧ v ≠ u := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := hs.ne
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, by simp, hab.symm⟩
    · exact ⟨a, by simp, hab⟩

/-- The full vertex set `Set.univ` is always a mixed metric generator of `G`. -/
theorem isMixedMetricGenerator_univ (G : SimpleGraph V) :
    G.IsMixedMetricGenerator (Set.univ : Set V) := by
  rintro (u | e₁) (w | e₂) hxy
  · have hne : u ≠ w := fun h ↦ hxy (h ▸ rfl)
    exact ⟨u, Set.mem_univ u, by simp [(edist_pos_of_ne hne).ne]⟩
  · by_cases hu : u ∈ e₂.val
    · obtain ⟨v, hv, hvu⟩ := exists_ne_mem_of_mem_edgeSet hu
      exact ⟨v, Set.mem_univ v, by simp [(G.edgeEDist_eq_zero_iff).mpr hv, hvu]⟩
    · exact ⟨u, Set.mem_univ u, by
        simp only [elemEDist_inl, edist_self, elemEDist_inr, ne_eq]
        exact fun h ↦ hu ((G.edgeEDist_eq_zero_iff).mp h.symm)⟩
  · by_cases hw : w ∈ e₁.val
    · obtain ⟨v, hv, hvw⟩ := exists_ne_mem_of_mem_edgeSet hw
      exact ⟨v, Set.mem_univ v, by
        simp [(G.edgeEDist_eq_zero_iff).mpr hv, (edist_pos_of_ne hvw).ne]⟩
    · exact ⟨w, Set.mem_univ w, by
        simp only [elemEDist_inr, elemEDist_inl, edist_self, ne_eq]
        exact fun h ↦ hw ((G.edgeEDist_eq_zero_iff).mp h)⟩
  · have hne : e₁ ≠ e₂ := fun h ↦ hxy (h ▸ rfl)
    obtain ⟨v, hv₁, hv₂⟩ := exists_mem_not_mem_of_ne_edgeSet hne
    exact ⟨v, Set.mem_univ v, by
      simp only [elemEDist_inr, (G.edgeEDist_eq_zero_iff).mpr hv₁, ne_eq]
      exact fun h ↦ hv₂ ((G.edgeEDist_eq_zero_iff).mp h.symm)⟩

/-- Every mixed metric generator of `G` is in particular a metric generator of `G`. -/
theorem IsMixedMetricGenerator.isMetricGenerator {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMixedMetricGenerator S) : G.IsMetricGenerator S := fun _ _ hxy ↦
  hS (fun h ↦ hxy (Sum.inl.inj h))

/-- Every finite graph admits a finite metric generator of cardinality `G.metricDim`. -/
theorem exists_finset_card_eq_metricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.metricDim ∧ G.IsMetricGenerator (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show G.metricDim ∈
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMetricGenerator (S : Set V)} from
    Nat.sInf_mem
      ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isMetricGenerator_univ⟩

/-- Every finite graph admits a finite mixed metric generator of cardinality `G.mixedMetricDim`. -/
theorem exists_finset_card_eq_mixedMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = G.mixedMetricDim ∧ G.IsMixedMetricGenerator (S : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show G.mixedMetricDim ∈
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsMixedMetricGenerator (S : Set V)} from
    Nat.sInf_mem
      ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isMixedMetricGenerator_univ⟩

/-- Any finite metric generator `S` yields the upper bound `G.metricDim ≤ S.card`. -/
theorem metricDim_le_of_isMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsMetricGenerator (S : Set V)) : G.metricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Any finite mixed metric generator `S` yields the upper bound `G.mixedMetricDim ≤ S.card`. -/
theorem mixedMetricDim_le_of_isMixedMetricGenerator {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsMixedMetricGenerator (S : Set V)) : G.mixedMetricDim ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- On any finite graph, the metric dimension is at most the mixed metric dimension. -/
theorem metricDim_le_mixedMetricDim [Finite V] (G : SimpleGraph V) :
    G.metricDim ≤ G.mixedMetricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
  exact (metricDim_le_of_isMetricGenerator hS.isMetricGenerator).trans_eq hcard

/-- The metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem metricDim_le_card [Fintype V] (G : SimpleGraph V) : G.metricDim ≤ Fintype.card V :=
  (metricDim_le_of_isMetricGenerator (S := Finset.univ)
    (by simpa using G.isMetricGenerator_univ)).trans_eq Finset.card_univ

/-- The mixed metric dimension of a finite graph is at most `Fintype.card V`. -/
theorem mixedMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.mixedMetricDim ≤ Fintype.card V :=
  (mixedMetricDim_le_of_isMixedMetricGenerator (S := Finset.univ)
    (by simpa using G.isMixedMetricGenerator_univ)).trans_eq Finset.card_univ

/-- Every nontrivial finite graph has metric dimension at least `1`. -/
theorem one_le_metricDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨v, hv, -⟩ := hS hxy
  exact hcard ▸ Finset.card_pos.mpr ⟨v, hv⟩

/-- Every nontrivial finite graph has mixed metric dimension at least `1`. -/
theorem one_le_mixedMetricDim_of_nontrivial [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    1 ≤ G.mixedMetricDim :=
  (one_le_metricDim_of_nontrivial G).trans G.metricDim_le_mixedMetricDim

/-- Any finite simple graph possessing at least one edge has mixed metric dimension at least `2`. -/
theorem two_le_mixedMetricDim_of_exists_adj [Finite V] {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) : 2 ≤ G.mixedMetricDim := by
  obtain ⟨u, v, huv⟩ := hadj
  have : Nonempty V := ⟨u⟩
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
  rw [← hcard]
  by_contra hlt
  have hle : S.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨w, hw⟩
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  rcases le_total (G.edist w u) (G.edist w v) with hle_uv | hle_vu
  · obtain ⟨z, hz, hdiff⟩ := hS (Sum.inl_ne_inr (a := u) (b := e))
    have hzw : z = w := Finset.mem_singleton.mp (hw hz)
    subst hzw
    exact hdiff (by simp [e, min_eq_left hle_uv])
  · obtain ⟨z, hz, hdiff⟩ := hS (Sum.inl_ne_inr (a := v) (b := e))
    have hzw : z = w := Finset.mem_singleton.mp (hw hz)
    subst hzw
    exact hdiff (by simp [e, min_eq_right hle_vu])

/-- Graph isomorphisms preserve metric generators. -/
theorem Iso.isMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsMetricGenerator (f '' S) ↔ G.IsMetricGenerator S := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h (f.injective.ne hxy)
    exact ⟨v, hv, by simpa using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := h (f.symm.injective.ne hxy)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, f.edist_eq, f.edist_eq]
    exact hdiff

/-- Graph isomorphisms preserve mixed metric generators. -/
theorem Iso.isMixedMetricGenerator_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} : H.IsMixedMetricGenerator (f '' S) ↔ G.IsMixedMetricGenerator S := by
  let eSum : V ⊕ G.edgeSet ≃ W ⊕ H.edgeSet := Equiv.sumCongr f.toEquiv f.mapEdgeSet
  have heSum : ∀ z, eSum z = Sum.map f f.mapEdgeSet z := fun _ ↦ rfl
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨w, ⟨v, hv, rfl⟩, hdiff⟩ := h (eSum.injective.ne hxy)
    exact ⟨v, hv, by simpa [heSum] using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := h (eSum.symm.injective.ne hxy)
    refine ⟨f v, Set.mem_image_of_mem f hv, ?_⟩
    have hEq := eSum.apply_symm_apply x
    have hEq' := eSum.apply_symm_apply y
    rw [heSum] at hEq hEq'
    rw [← hEq, ← hEq', f.elemEDist_map, f.elemEDist_map]
    exact hdiff

/-- Graph isomorphisms preserve metric dimension. -/
theorem Iso.metricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.metricDim = H.metricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isMetricGenerator_iff.mpr hT⟩

/-- Graph isomorphisms preserve mixed metric dimension. -/
theorem Iso.mixedMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.mixedMetricDim = H.mixedMetricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isMixedMetricGenerator_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isMixedMetricGenerator_iff.mpr hT⟩

end MetricDimensions

/-! ### Star graphs -/

section StarGraph

variable {V : Type*}

private lemma edist_starGraph_ne_center {r w : V} (hw : w ≠ r) :
    (starGraph r).edist w r = 1 :=
  edist_eq_one_iff_adj.mpr (starGraph_center_adj' hw.symm)

private lemma dist_starGraph_ne_center {r w : V} (hw : w ≠ r) :
    (starGraph r).dist w r = 1 :=
  dist_eq_one_iff_adj.mpr (starGraph_center_adj' hw.symm)

private lemma dist_starGraph_of_ne_of_ne {r w u : V} (hw : w ≠ r) (hu : u ≠ r) (hwu : w ≠ u) :
    (starGraph r).dist w u = 2 := by
  have hle : (starGraph r).dist w u ≤ 2 :=
    dist_le (Walk.cons (starGraph_center_adj' hw.symm)
      (Walk.cons (starGraph_center_adj hu.symm) .nil))
  have hlt : 1 < (starGraph r).dist w u :=
    (connected_starGraph r).one_lt_dist_of_ne_of_not_adj hwu (by simp [starGraph_adj, hw, hu])
  omega

private lemma exists_ne_eq_mk_of_mem_starGraph_edgeSet {r : V} (e : (starGraph r).edgeSet) :
    ∃ a : V, a ≠ r ∧ e.val = s(r, a) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, starGraph_adj] at hs
    rcases hs.2 with rfl | rfl
    · exact ⟨v, hs.1.symm, rfl⟩
    · exact ⟨u, hs.1, Sym2.eq_swap⟩

private lemma edgeDist_starGraph_leaf_mk [DecidableEq V] {r w a : V} (hw : w ≠ r) (ha : a ≠ r) :
    (starGraph r).edgeDist w s(r, a) = if w = a then 0 else 1 := by
  rw [edgeDist_mk, dist_starGraph_ne_center hw]
  by_cases hwa : w = a
  · subst hwa; simp
  · simp [hwa, dist_starGraph_of_ne_of_ne hw ha hwa]

private lemma starGraph_compl_sep_vertex_edge [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V)
    (u : V) (e : (starGraph r).edgeSet) :
    ∃ w ∈ ({r}ᶜ : Set V), (starGraph r).dist w u ≠ (starGraph r).edgeDist w e.val := by
  classical
  obtain ⟨a, ha, he⟩ := exists_ne_eq_mk_of_mem_starGraph_edgeSet e
  by_cases hur : u = r
  · subst hur
    exact ⟨a, ha, by simp [he, dist_starGraph_ne_center ha, edgeDist_starGraph_leaf_mk ha ha]⟩
  · by_cases hua : u = a
    · subst hua
      have hcard : ({r, u} : Finset V).card < (Finset.univ : Finset V).card :=
        (Finset.card_le_two).trans_lt (by rw [Finset.card_univ]; omega)
      obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hwr : w ≠ r := fun h ↦ hw.2 (by simp [h])
      have hwu : w ≠ u := fun h ↦ hw.2 (by simp [h])
      exact ⟨w, hwr, by
        simp [he, dist_starGraph_of_ne_of_ne hwr hur hwu, edgeDist_starGraph_leaf_mk hwr hur, hwu]⟩
    · exact ⟨u, hur, by simp [he, edgeDist_starGraph_leaf_mk hur ha, hua]⟩

/-- Every non-center vertex `v ≠ r` belongs to every mixed metric generator of `starGraph r`. -/
theorem mem_of_isMixedMetricGenerator_starGraph {r v : V} (hv : v ≠ r) {S : Set V}
    (hS : (starGraph r).IsMixedMetricGenerator S) : v ∈ S := by
  let e : (starGraph r).edgeSet := ⟨s(r, v), starGraph_center_adj hv.symm⟩
  obtain ⟨w, hwS, hdiff⟩ := hS (Sum.inl_ne_inr (a := r) (b := e))
  have hw_eq : w = v := by
    by_contra hwv
    by_cases hwr : w = r
    · subst hwr; exact hdiff (by simp [e])
    · have h1 : (starGraph r).edist w r = 1 := edist_starGraph_ne_center hwr
      have h2 : 1 ≤ (starGraph r).edist w v := Order.one_le_iff_pos.mpr (edist_pos_of_ne hwv)
      exact hdiff (by simp [e, h1, min_eq_left h2])
  exact hw_eq ▸ hwS

/-- When `3 ≤ Fintype.card V`, the leaf set `{r}ᶜ` is a mixed metric generator of `starGraph r`. -/
theorem isMixedMetricGenerator_starGraph_compl_singleton [Fintype V] {r : V}
    (hV : 3 ≤ Fintype.card V) : (starGraph r).IsMixedMetricGenerator ({r}ᶜ : Set V) := by
  classical
  rw [(connected_starGraph r).isMixedMetricGenerator_iff_dist]
  rintro (u | e₁) (v | e₂) hxy
  · have huv : u ≠ v := fun h ↦ hxy (h ▸ rfl)
    by_cases hur : u = r
    · subst hur; exact ⟨v, huv.symm, by simp [dist_starGraph_ne_center huv.symm]⟩
    · exact ⟨u, hur, by simp [((connected_starGraph r).pos_dist_of_ne huv).ne]⟩
  · exact starGraph_compl_sep_vertex_edge hV u e₂
  · obtain ⟨w, hw, hdiff⟩ := starGraph_compl_sep_vertex_edge hV v e₁
    exact ⟨w, hw, hdiff.symm⟩
  · obtain ⟨a, ha, he₁⟩ := exists_ne_eq_mk_of_mem_starGraph_edgeSet e₁
    obtain ⟨b, hb, he₂⟩ := exists_ne_eq_mk_of_mem_starGraph_edgeSet e₂
    have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inr (Subtype.ext (by simp [he₁, he₂, h])))
    exact ⟨a, ha, by
      simp [he₁, he₂, edgeDist_starGraph_leaf_mk ha ha, edgeDist_starGraph_leaf_mk ha hb, hab]⟩

/-- For `3 ≤ Fintype.card V`, the mixed metric dimension of `starGraph r` equals
`Fintype.card V - 1`. -/
theorem mixedMetricDim_starGraph [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V) :
    (starGraph r).mixedMetricDim = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · have hcoe : ((Finset.univ.erase r : Finset V) : Set V) = ({r}ᶜ : Set V) := by ext v; simp
    have hgen : (starGraph r).IsMixedMetricGenerator ((Finset.univ.erase r : Finset V) : Set V) :=
      hcoe ▸ isMixedMetricGenerator_starGraph_compl_singleton hV
    simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using
      mixedMetricDim_le_of_isMixedMetricGenerator hgen
  · obtain ⟨S, hcard, hS⟩ := (starGraph r).exists_finset_card_eq_mixedMetricDim
    have hsub : Finset.univ.erase r ⊆ S := fun v hv ↦
      mem_of_isMixedMetricGenerator_starGraph (Finset.ne_of_mem_erase hv) hS
    simpa [hcard, Finset.card_erase_of_mem (Finset.mem_univ r)] using Finset.card_le_card hsub

/-- For `2 ≤ n`, the mixed metric dimension of `starGraph (0 : Fin (n + 1))` equals `n`. -/
theorem mixedMetricDim_starGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (0 : Fin (n + 1))).mixedMetricDim = n := by
  rw [mixedMetricDim_starGraph (by simp; omega), Fintype.card_fin, Nat.add_sub_cancel]

end StarGraph

/-! ### Hypercubes -/

section Hypercube

/-- The standard unit-weight basis `B_n` of `Fin n → Bool`, consisting of the `n` bitstrings with
a single `true` entry. -/
def hypercubeBasis (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.image fun i : Fin n ↦ Function.update (fun _ ↦ false) i true

/-- Definitional expansion of `SimpleGraph.hypercubeBasis`. -/
theorem hypercubeBasis_def (n : ℕ) :
    hypercubeBasis n = Finset.univ.image fun i : Fin n ↦ Function.update (fun _ ↦ false) i true :=
  rfl

/-- Membership characterization for `SimpleGraph.hypercubeBasis`. -/
theorem mem_hypercubeBasis {n : ℕ} {x : Fin n → Bool} :
    x ∈ hypercubeBasis n ↔ ∃ i : Fin n, x = Function.update (fun _ ↦ false) i true := by
  simp [hypercubeBasis, eq_comm]

/-- The standard basis `hypercubeBasis n` has cardinality `n`. -/
@[simp] theorem card_hypercubeBasis (n : ℕ) : (hypercubeBasis n).card = n := by
  rw [hypercubeBasis, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have hval := congrFun hij i
  by_cases h : i = j
  · exact h
  · simp [Function.update_of_ne h] at hval

private def boolWeight {n : ℕ} (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ u j = true).card

private lemma hammingDist_basis_of_true {n : ℕ} {u : Fin n → Bool} {i : Fin n} (hi : u i = true) :
    hammingDist (Function.update (fun _ ↦ false) i true) u + 1 = boolWeight u := by
  have hfilt : (Finset.univ.filter fun j ↦ Function.update (fun _ ↦ false) i true j ≠ u j) =
      (Finset.univ.filter fun j ↦ u j = true).erase i := by
    ext j; by_cases hji : j = i <;> simp [hji, hi]
  rw [hammingDist, hfilt, boolWeight]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma hammingDist_basis_of_false {n : ℕ} {u : Fin n → Bool} {i : Fin n} (hi : u i = false) :
    hammingDist (Function.update (fun _ ↦ false) i true) u = boolWeight u + 1 := by
  have hfilt : (Finset.univ.filter fun j ↦ Function.update (fun _ ↦ false) i true j ≠ u j) =
      insert i (Finset.univ.filter fun j ↦ u j = true) := by
    ext j; by_cases hji : j = i <;> simp [hji, hi]
  have hnot : i ∉ Finset.univ.filter fun j ↦ u j = true := by simp [hi]
  rw [hammingDist, hfilt, boolWeight, Finset.card_insert_of_notMem hnot, add_comm]

private lemma hypercube_basis_dist_vertex_mod_two {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    (hypercubeGraph n).dist (Function.update (fun _ ↦ false) i true) u % 2 =
      (boolWeight u + 1) % 2 := by
  rw [dist_hypercubeGraph]
  cases hui : u i
  · rw [hammingDist_basis_of_false hui]
  · have h := hammingDist_basis_of_true hui; omega

private lemma boolWeight_update_true {n : ℕ} {a : Fin n → Bool} {k : Fin n} (ha : a k = false) :
    boolWeight (Function.update a k true) = boolWeight a + 1 := by
  have hfilt : (Finset.univ.filter fun j ↦ Function.update a k true j = true) =
      insert k (Finset.univ.filter fun j ↦ a j = true) := by
    ext j; by_cases hjk : j = k <;> simp [hjk]
  have hnot : k ∉ Finset.univ.filter fun j ↦ a j = true := by simp [ha]
  rw [boolWeight, hfilt, boolWeight, Finset.card_insert_of_notMem hnot, add_comm]

private lemma exists_edge_repr_hypercube {n : ℕ} (e : (hypercubeGraph n).edgeSet) :
    ∃ (a : Fin n → Bool) (k : Fin n),
      a k = false ∧ e.val = s(a, Function.update a k true) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, hypercubeGraph_adj_iff_exists_update_not] at hs
    obtain ⟨k, rfl⟩ := hs
    by_cases hxk : x k = false
    · exact ⟨x, k, hxk, by simp [hxk]⟩
    · have hxkt : x k = true := Bool.eq_true_of_not_eq_false hxk
      refine ⟨Function.update x k false, k, by simp, ?_⟩
      dsimp only
      rw [Sym2.eq_swap]
      have hupd : Function.update (Function.update x k false) k true = x := by
        ext j; by_cases hjk : j = k <;> simp [hjk, hxkt]
      simp [hxkt, hupd]

private lemma hypercube_basis_edgeDist_self {n : ℕ} {a : Fin n → Bool} {k : Fin n}
    (ha : a k = false) :
    (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) k true)
        s(a, Function.update a k true) = boolWeight a := by
  rw [edgeDist_mk, dist_hypercubeGraph, dist_hypercubeGraph, hammingDist_basis_of_false ha]
  have h1 := hammingDist_basis_of_true (u := Function.update a k true) (i := k) (by simp)
  rw [boolWeight_update_true ha] at h1
  omega

private lemma hypercube_basis_edgeDist_ne_of_false {n : ℕ} {a : Fin n → Bool} {k i : Fin n}
    (ha : a k = false) (hik : i ≠ k) (hai : a i = false) :
    (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) i true)
        s(a, Function.update a k true) = boolWeight a + 1 := by
  rw [edgeDist_mk, dist_hypercubeGraph, dist_hypercubeGraph, hammingDist_basis_of_false hai,
    hammingDist_basis_of_false (by simp [Function.update_of_ne hik, hai]),
    boolWeight_update_true ha]
  omega

private lemma hypercube_basis_edgeDist_ne_of_true {n : ℕ} {a : Fin n → Bool} {k i : Fin n}
    (ha : a k = false) (hik : i ≠ k) (hai : a i = true) :
    (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) i true)
        s(a, Function.update a k true) + 1 = boolWeight a := by
  rw [edgeDist_mk, dist_hypercubeGraph, dist_hypercubeGraph]
  have h1 := hammingDist_basis_of_true hai
  have h2 := hammingDist_basis_of_true (u := Function.update a k true) (i := i)
    (by simp [Function.update_of_ne hik, hai])
  rw [boolWeight_update_true ha] at h2
  omega

private lemma hypercube_basis_edgeDist_ne_mod_two {n : ℕ} {a : Fin n → Bool} {k i : Fin n}
    (ha : a k = false) (hik : i ≠ k) :
    (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) i true)
        s(a, Function.update a k true) % 2 = (boolWeight a + 1) % 2 := by
  cases hai : a i
  · rw [hypercube_basis_edgeDist_ne_of_false ha hik hai]
  · have h := hypercube_basis_edgeDist_ne_of_true ha hik hai; omega

private lemma hypercube_basis_resolve_vertices {n : ℕ} (hn : 3 ≤ n) {u v : Fin n → Bool}
    (h : ∀ i : Fin n,
      (hypercubeGraph n).dist (Function.update (fun _ ↦ false) i true) u =
        (hypercubeGraph n).dist (Function.update (fun _ ↦ false) i true) v) : u = v := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  wlog hui : u i = true ∧ v i = false generalizing u v
  · apply this (fun j ↦ (h j).symm) (Ne.symm hne) (Ne.symm hi)
    cases hu : u i <;> cases hv : v i <;> simp_all
  have hEq : (hypercubeGraph n).dist (Function.update (fun _ ↦ false) i true) u =
      (hypercubeGraph n).dist (Function.update (fun _ ↦ false) i true) v := h i
  rw [dist_hypercubeGraph, dist_hypercubeGraph] at hEq
  have hwu := hammingDist_basis_of_true hui.1
  have hwv := hammingDist_basis_of_false hui.2
  have hw_eq : boolWeight u = boolWeight v + 2 := by omega
  have hu_all : ∀ j : Fin n, u j = true := by
    intro j
    by_contra huj
    have hujf : u j = false := Bool.eq_false_iff.mpr huj
    have hj := h j
    rw [dist_hypercubeGraph, dist_hypercubeGraph, hammingDist_basis_of_false hujf] at hj
    cases hvj : v j
    · rw [hammingDist_basis_of_false hvj] at hj; omega
    · have h1 := hammingDist_basis_of_true hvj; omega
  have hv_all : ∀ j : Fin n, v j = false := by
    intro j
    by_contra hvj
    have hvjt : v j = true := Bool.eq_true_of_not_eq_false hvj
    have hj := h j
    rw [dist_hypercubeGraph, dist_hypercubeGraph] at hj
    have h1 := hammingDist_basis_of_true (hu_all j)
    have h2 := hammingDist_basis_of_true hvjt
    omega
  have hwu_n : boolWeight u = n := by
    rw [boolWeight, Finset.filter_eq_self.mpr fun j _ ↦ hu_all j, Finset.card_univ,
      Fintype.card_fin]
  have hwv_0 : boolWeight v = 0 := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ v j = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by simp [hv_all j]
    rw [boolWeight, hfilt, Finset.card_empty]
  omega

private lemma hypercube_basis_not_eq_vertex_edge {n : ℕ} (hn : 3 ≤ n) (u : Fin n → Bool)
    (e : (hypercubeGraph n).edgeSet)
    (h : ∀ i : Fin n,
      (hypercubeGraph n).dist (Function.update (fun _ ↦ false) i true) u =
        (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) i true) e.val) : False := by
  obtain ⟨a, k, ha, he⟩ := exists_edge_repr_hypercube e
  have hcard : ({k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simpa using (by omega : 1 < n)
  obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hjk : j ≠ k := by simpa using hj.2
  have hk := congrArg (· % 2) (h k)
  have hj_eq := congrArg (· % 2) (h j)
  rw [he] at hk hj_eq
  rw [hypercube_basis_dist_vertex_mod_two, hypercube_basis_edgeDist_self ha] at hk
  rw [hypercube_basis_dist_vertex_mod_two, hypercube_basis_edgeDist_ne_mod_two ha hjk] at hj_eq
  omega

private lemma hypercube_basis_resolve_edges {n : ℕ} (hn : 3 ≤ n)
    {e₁ e₂ : (hypercubeGraph n).edgeSet}
    (h : ∀ i : Fin n,
      (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) i true) e₁.val =
        (hypercubeGraph n).edgeDist (Function.update (fun _ ↦ false) i true) e₂.val) : e₁ = e₂ := by
  obtain ⟨a₁, k₁, ha₁, he₁⟩ := exists_edge_repr_hypercube e₁
  obtain ⟨a₂, k₂, ha₂, he₂⟩ := exists_edge_repr_hypercube e₂
  have hk_eq : k₁ = k₂ := by
    by_contra hk_ne
    have hcard : ({k₁, k₂} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hj₁ : j ≠ k₁ := fun hjk ↦ hj.2 (by simp [hjk])
    have hj₂ : j ≠ k₂ := fun hjk ↦ hj.2 (by simp [hjk])
    have h1 := congrArg (· % 2) (h k₁)
    have h2 := congrArg (· % 2) (h j)
    rw [he₁, he₂] at h1 h2
    rw [hypercube_basis_edgeDist_self ha₁, hypercube_basis_edgeDist_ne_mod_two ha₂ hk_ne] at h1
    rw [hypercube_basis_edgeDist_ne_mod_two ha₁ hj₁,
      hypercube_basis_edgeDist_ne_mod_two ha₂ hj₂] at h2
    omega
  subst hk_eq
  have hw_eq : boolWeight a₁ = boolWeight a₂ := by
    have hk := h k₁
    rw [he₁, he₂, hypercube_basis_edgeDist_self ha₁, hypercube_basis_edgeDist_self ha₂] at hk
    exact hk
  have ha_eq : a₁ = a₂ := by
    ext i
    by_cases hik : i = k₁
    · subst hik; simp [ha₁, ha₂]
    · have hi := h i
      rw [he₁, he₂] at hi
      cases ha₁i : a₁ i <;> cases ha₂i : a₂ i
      · rfl
      · have h1 := hypercube_basis_edgeDist_ne_of_false ha₁ hik ha₁i
        have h2 := hypercube_basis_edgeDist_ne_of_true ha₂ hik ha₂i
        omega
      · have h1 := hypercube_basis_edgeDist_ne_of_true ha₁ hik ha₁i
        have h2 := hypercube_basis_edgeDist_ne_of_false ha₂ hik ha₂i
        omega
      · rfl
  exact Subtype.ext (by simp [he₁, he₂, ha_eq])

/-- For `3 ≤ n`, the weight-1 standard basis `hypercubeBasis n` is a mixed metric generator of
`hypercubeGraph n`. -/
theorem isMixedMetricGenerator_hypercubeBasis {n : ℕ} (hn : 3 ≤ n) :
    (hypercubeGraph n).IsMixedMetricGenerator (hypercubeBasis n : Set (Fin n → Bool)) := by
  rw [(connected_hypercubeGraph n).isMixedMetricGenerator_iff_dist]
  intro x y hne
  by_contra hnot
  push Not at hnot
  have hall : ∀ i : Fin n,
      (hypercubeGraph n).elemDist (Function.update (fun _ ↦ false) i true) x =
        (hypercubeGraph n).elemDist (Function.update (fun _ ↦ false) i true) y :=
    fun i ↦ hnot _ (Finset.mem_coe.mpr (mem_hypercubeBasis.mpr ⟨i, rfl⟩))
  rcases x with u | e₁ <;> rcases y with v | e₂
  · exact hne (congrArg Sum.inl (hypercube_basis_resolve_vertices hn hall))
  · exact hypercube_basis_not_eq_vertex_edge hn u e₂ hall
  · exact hypercube_basis_not_eq_vertex_edge hn v e₁ fun i ↦ (hall i).symm
  · exact hne (congrArg Sum.inr (hypercube_basis_resolve_edges hn hall))

/-- For `3 ≤ n`, the mixed metric dimension of `hypercubeGraph n` is at most `n`. -/
theorem mixedMetricDim_hypercubeGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (hypercubeGraph n).mixedMetricDim ≤ n :=
  (mixedMetricDim_le_of_isMixedMetricGenerator (isMixedMetricGenerator_hypercubeBasis hn)).trans_eq
    (card_hypercubeBasis n)

/-- For `3 ≤ n`, the metric dimension of `hypercubeGraph n` is at most `n`. -/
theorem metricDim_hypercubeGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (hypercubeGraph n).metricDim ≤ n :=
  ((hypercubeGraph n).metricDim_le_mixedMetricDim).trans (mixedMetricDim_hypercubeGraph_le hn)

end Hypercube

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` mixed-metric-generator witness on `starGraph (0 : Fin 3)`. -/
theorem isMixedMetricGenerator_starGraph_fin_three_compl :
    Nontrivial (Fin 3) ∧
      (starGraph (0 : Fin 3)).IsMixedMetricGenerator ({1, 2} : Set (Fin 3)) := by
  have hcoe : ({1, 2} : Set (Fin 3)) = ({0}ᶜ : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp
  exact ⟨inferInstance, hcoe ▸ isMixedMetricGenerator_starGraph_compl_singleton (by decide)⟩

/-- Positive `[Nontrivial]` metric-generator witness on `starGraph (0 : Fin 3)`. -/
theorem isMetricGenerator_starGraph_fin_three_compl :
    Nontrivial (Fin 3) ∧ (starGraph (0 : Fin 3)).IsMetricGenerator ({1, 2} : Set (Fin 3)) :=
  ⟨inferInstance, isMixedMetricGenerator_starGraph_fin_three_compl.2.isMetricGenerator⟩

/-- Positive `[Nontrivial]` metric-generator witness `{0, 1}` on `starGraph (0 : Fin 3)`. -/
theorem isMetricGenerator_starGraph_fin_three_zero_one :
    Nontrivial (Fin 3) ∧ (starGraph (0 : Fin 3)).IsMetricGenerator ({0, 1} : Set (Fin 3)) := by
  refine ⟨inferInstance, fun x y hxy ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> try exact (hxy rfl).elim
  · exact ⟨0, by simp, by simp [(edist_pos_of_ne (by decide : (0 : Fin 3) ≠ 1)).ne]⟩
  · exact ⟨0, by simp, by simp [(edist_pos_of_ne (by decide : (0 : Fin 3) ≠ 2)).ne]⟩
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨1, by simp, by simp [(edist_pos_of_ne (by decide : (1 : Fin 3) ≠ 2)).ne]⟩
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨1, by simp, by simp [edist_eq_zero_iff]⟩

/-- Negative `[Nontrivial]` separation witness: `{0, 1}` is a metric generator of
`starGraph (0 : Fin 3)` that is not a mixed metric generator (since `2 ∉ {0, 1}`). -/
theorem not_isMixedMetricGenerator_starGraph_fin_three_zero_one :
    Nontrivial (Fin 3) ∧
      ¬ (starGraph (0 : Fin 3)).IsMixedMetricGenerator ({0, 1} : Set (Fin 3)) :=
  ⟨inferInstance, fun h ↦ by
    have hmem := mem_of_isMixedMetricGenerator_starGraph (r := (0 : Fin 3)) (v := 2) (by decide) h
    simp at hmem⟩

/-- Negative `[Nontrivial]` metric-generator witness: `{0}` is not a metric generator of
`starGraph (0 : Fin 3)` because leaves `1` and `2` both lie at distance `1` from `0`. -/
theorem not_isMetricGenerator_starGraph_fin_three_zero :
    Nontrivial (Fin 3) ∧ ¬ (starGraph (0 : Fin 3)).IsMetricGenerator ({0} : Set (Fin 3)) :=
  ⟨inferInstance, fun h ↦ by
    obtain ⟨v, hv, hdiff⟩ := h (x := (1 : Fin 3)) (y := 2) (by decide)
    rw [Set.mem_singleton_iff.mp hv] at hdiff
    have h1 : (starGraph (0 : Fin 3)).edist 0 1 = 1 :=
      edist_eq_one_iff_adj.mpr (starGraph_center_adj (by decide))
    have h2 : (starGraph (0 : Fin 3)).edist 0 2 = 1 :=
      edist_eq_one_iff_adj.mpr (starGraph_center_adj (by decide))
    exact hdiff (h1.trans h2.symm)⟩

/-- Exact mixed metric dimension of `starGraph (0 : Fin 3)`. -/
theorem mixedMetricDim_starGraph_fin_three :
    (starGraph (0 : Fin 3)).mixedMetricDim = 2 :=
  mixedMetricDim_starGraph_fin (n := 2) le_rfl

/-- Positive `[Nontrivial]` mixed-metric-generator witness on `hypercubeGraph 3`. -/
theorem isMixedMetricGenerator_hypercubeBasis_three :
    Nontrivial (Fin 3 → Bool) ∧
      (hypercubeGraph 3).IsMixedMetricGenerator (hypercubeBasis 3 : Set (Fin 3 → Bool)) :=
  ⟨inferInstance, isMixedMetricGenerator_hypercubeBasis le_rfl⟩

/-- Positive `[Nontrivial]` metric-generator witness on `hypercubeGraph 3`. -/
theorem isMetricGenerator_hypercubeBasis_three :
    Nontrivial (Fin 3 → Bool) ∧
      (hypercubeGraph 3).IsMetricGenerator (hypercubeBasis 3 : Set (Fin 3 → Bool)) :=
  ⟨inferInstance, (isMixedMetricGenerator_hypercubeBasis le_rfl).isMetricGenerator⟩

/-- Negative `[Nontrivial]` metric-generator witness on `hypercubeGraph 3`: the singleton
`{fun _ ↦ false}` is not a metric generator. -/
theorem not_isMetricGenerator_hypercubeGraph_three_singleton_false :
    Nontrivial (Fin 3 → Bool) ∧
      ¬ (hypercubeGraph 3).IsMetricGenerator ({fun _ ↦ false} : Set (Fin 3 → Bool)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let x : Fin 3 → Bool := Function.update (fun _ ↦ false) 0 true
  let y : Fin 3 → Bool := Function.update (fun _ ↦ false) 1 true
  have hxy : x ≠ y := fun heq ↦ by simpa [x, y] using congrFun heq 0
  obtain ⟨v, hv, hdiff⟩ := h hxy
  rw [Set.mem_singleton_iff.mp hv] at hdiff
  have hx : (hypercubeGraph 3).edist (fun _ ↦ false) x = 1 :=
    edist_eq_one_iff_adj.mpr (adj_hypercubeGraph_update (fun _ ↦ false) 0 (by decide))
  have hy : (hypercubeGraph 3).edist (fun _ ↦ false) y = 1 :=
    edist_eq_one_iff_adj.mpr (adj_hypercubeGraph_update (fun _ ↦ false) 1 (by decide))
  exact hdiff (hx.trans hy.symm)

/-- Negative `[Nontrivial]` mixed-metric-generator witness on `hypercubeGraph 3`. -/
theorem not_isMixedMetricGenerator_hypercubeGraph_three_singleton_false :
    Nontrivial (Fin 3 → Bool) ∧
      ¬ (hypercubeGraph 3).IsMixedMetricGenerator ({fun _ ↦ false} : Set (Fin 3 → Bool)) :=
  ⟨inferInstance, fun h ↦
    not_isMetricGenerator_hypercubeGraph_three_singleton_false.2 h.isMetricGenerator⟩

/-- Lower bound `2 ≤ (hypercubeGraph 3).mixedMetricDim` from edge existence. -/
theorem two_le_mixedMetricDim_hypercubeGraph_three :
    2 ≤ (hypercubeGraph 3).mixedMetricDim :=
  two_le_mixedMetricDim_of_exists_adj
    ⟨fun _ ↦ false, Function.update (fun _ ↦ false) 0 true,
      adj_hypercubeGraph_update (fun _ ↦ false) 0 (by decide)⟩

/-- Upper bound `(hypercubeGraph 3).mixedMetricDim ≤ 3`. -/
theorem mixedMetricDim_hypercubeGraph_three_le :
    (hypercubeGraph 3).mixedMetricDim ≤ 3 :=
  mixedMetricDim_hypercubeGraph_le le_rfl

end Witnesses

end SimpleGraph
