module

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.IntervalEdgeColoring.Forests

/-!
# Interval Coloring Impropriety and Structural Reductions

Foundational definitions and structural properties for improper interval edge colorings and the
interval coloring impropriety invariant `μ_int(G)` of simple graphs (`SimpleGraph V`), extending
`PaperLib.Combinatorics.IntervalEdgeColoring.Basic`.

An edge labeling `C : G.EdgeLabeling ℕ` is a **`k`-improper interval coloring**
(`G.IsImproperIntervalColoring k C`) if every vertex's incident color spectrum
`C.incidentColorSet v` is order-connected (`Set.OrdConnected`) and every color `c` appears on at
most `k` edges incident to each vertex `v`. The **interval coloring impropriety**
`G.intervalColoringImpropriety` (`μ_int(G)`) is the least `k : ℕ` for which `G` admits a
`k`-improper interval coloring.

## Main declarations

- `SimpleGraph.EdgeLabeling.incidentColorNeighbors`: set of neighbors `u` of `v` whose incident
  edge `{v, u}` carries color `c`, with membership, finiteness, shift, and isomorphism transfer
  lemmas.
- `SimpleGraph.IsImproperIntervalColoring`, `SimpleGraph.improperIntervalColorableSet`,
  `SimpleGraph.intervalColoringImpropriety`: predicate, admissible impropriety set, minimum
  impropriety `μ_int(G)`, attainment, characterization, `ℕ`-shift, `ℤ`-to-`ℕ` shift, isomorphism
  invariance, `⊥` characterization, and the degree upper bound `μ_int(G) ≤ Δ(G)`.
- `SimpleGraph.IsImproperIntervalColoring.isIntervalColorable_of_le_one`,
  `SimpleGraph.intervalColoringImpropriety_eq_one_iff`: equivalence between `μ_int(G) = 1` and
  `G.IsIntervalColorable` on finite graphs via component-wise interval shifts.
- `SimpleGraph.intervalColoringImpropriety_sum`,
  `SimpleGraph.intervalColoringImpropriety_le_max_of_separation`: exact formula on disjoint sums and
  the cut-vertex gluing bound across `1`-vertex separations.
- `SimpleGraph.IsAcyclic.intervalColoringImpropriety_le_one`,
  `SimpleGraph.IsAcyclic.intervalColoringImpropriety_eq_one_of_ne_bot`: Kamalian's theorem that
  every finite forest has impropriety at most `1` (`1` when nonempty).
- `SimpleGraph.IsRegularOfDegree.intervalColoringImpropriety_eq_one`,
  `SimpleGraph.IsRegularOfDegree.intervalColoringImpropriety_eq_two`,
  `SimpleGraph.IsRegularOfDegree.intervalColoringImpropriety_le_two`,
  `SimpleGraph.intervalColoringImpropriety_le_two_of_maxDegree_le_three`: Casselgren--Petrosyan
  classification `μ_int(G) = i` for regular graphs of Class `i ∈ {1, 2}`, plus `Δ(G) ≤ 3` bound.
- Benchmark witnesses on `K₂`, `K₃`, and `⊥ : SimpleGraph (Fin 2)`.

## References

* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

namespace EdgeLabeling

/-! ### Incident color neighbors -/

section IncidentNeighbors

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The set of neighbors `u` of `v` whose incident edge `{v, u}` receives color `c` under `C`. -/
@[expose] def incidentColorNeighbors (C : G.EdgeLabeling K) (v : V) (c : K) : Set V :=
  (C.labelGraph c).neighborSet v

/-- Definitional expansion of `EdgeLabeling.incidentColorNeighbors`. -/
lemma incidentColorNeighbors_def (C : G.EdgeLabeling K) (v : V) (c : K) :
    C.incidentColorNeighbors v c = (C.labelGraph c).neighborSet v :=
  rfl

/-- Membership characterization of `EdgeLabeling.incidentColorNeighbors`. -/
@[simp, grind =]
lemma mem_incidentColorNeighbors_iff {C : G.EdgeLabeling K} {v u : V} {c : K} :
    u ∈ C.incidentColorNeighbors v c ↔ ∃ h : G.Adj v u, C.get v u h = c := by
  rw [incidentColorNeighbors_def, mem_neighborSet, EdgeLabeling.labelGraph_adj]
  simp_rw [EdgeLabeling.get_eq]

/-- Every `c`-colored neighbor at `v` is adjacent to `v` in `G`. -/
lemma incidentColorNeighbors_subset_neighborSet (C : G.EdgeLabeling K) (v : V) (c : K) :
    C.incidentColorNeighbors v c ⊆ G.neighborSet v := by
  intro u hu
  obtain ⟨h, _⟩ := mem_incidentColorNeighbors_iff.mp hu
  exact h

/-- If `c ∉ C.incidentColorSet v`, then `C.incidentColorNeighbors v c` is empty. -/
lemma incidentColorNeighbors_eq_empty_of_notMem {C : G.EdgeLabeling K} {v : V} {c : K}
    (hc : c ∉ C.incidentColorSet v) : C.incidentColorNeighbors v c = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨h, heq⟩ := mem_incidentColorNeighbors_iff.mp hu
  exact hc ⟨u, h, heq⟩

/-- In a locally finite graph, `C.incidentColorNeighbors v c` is finite. -/
lemma finite_incidentColorNeighbors (C : G.EdgeLabeling K) [G.LocallyFinite] (v : V) (c : K) :
    (C.incidentColorNeighbors v c).Finite := by
  have hfin : (G.neighborSet v).Finite := by
    rw [← G.coe_neighborFinset v]
    exact (G.neighborFinset v).finite_toSet
  exact hfin.subset (C.incidentColorNeighbors_subset_neighborSet v c)

/-- On a graph with a finite vertex type, `C.incidentColorNeighbors v c` is finite. -/
lemma finite_incidentColorNeighbors_of_finite (C : G.EdgeLabeling K) [Finite V] (v : V) (c : K) :
    (C.incidentColorNeighbors v c).Finite :=
  (Set.toFinite _).subset (C.incidentColorNeighbors_subset_neighborSet v c)

/-- At every vertex of `⊥`, `incidentColorNeighbors` is empty. -/
@[simp]
lemma incidentColorNeighbors_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) (v : V) (c : K) :
    C.incidentColorNeighbors v c = ∅ := by
  ext u; simp

/-- Pulling back an edge labeling along an isomorphism maps `incidentColorNeighbors` by `e.symm`.
-/
lemma incidentColorNeighbors_pullback_iso (C : G.EdgeLabeling K) (e : G' ≃g G) (v : V')
    (c : K) :
    (C.pullback e.toHom).incidentColorNeighbors v c =
      e.symm '' C.incidentColorNeighbors (e v) c := by
  ext u
  simp only [mem_incidentColorNeighbors_iff, Set.mem_image]
  constructor
  · rintro ⟨h, heq⟩
    have he : G.Adj (e v) (e u) := e.map_adj_iff.mpr h
    refine ⟨e u, ⟨he, ?_⟩, e.symm_apply_apply u⟩
    rw [EdgeLabeling.get_eq, ← heq, EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
    rfl
  · rintro ⟨w, ⟨h, heq⟩, rfl⟩
    have h' : G'.Adj v (e.symm w) := by rw [← e.map_adj_iff]; simpa using h
    refine ⟨h', ?_⟩
    rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply, ← heq, EdgeLabeling.get_eq]
    congr 1; ext1
    change Sym2.map e.toHom s(v, e.symm w) = s(e v, w)
    simp

/-- Post-composing `C` with an injective function preserves `incidentColorNeighbors` at mapped
colors and leaves unmapped colors empty. -/
lemma incidentColorNeighbors_compRight_of_injective (C : G.EdgeLabeling K) {g : K → K'}
    (hg : Function.Injective g) (v : V) (c : K) :
    (C.compRight g).incidentColorNeighbors v (g c) = C.incidentColorNeighbors v c := by
  ext u
  simp only [mem_incidentColorNeighbors_iff, EdgeLabeling.compRight_get]
  exact ⟨fun ⟨h, heq⟩ ↦ ⟨h, hg heq⟩, fun ⟨h, heq⟩ ↦ ⟨h, congrArg g heq⟩⟩

/-- If `c' ∉ Set.range g`, then `(C.compRight g).incidentColorNeighbors v c' = ∅`. -/
lemma incidentColorNeighbors_compRight_eq_empty (C : G.EdgeLabeling K) (g : K → K') (v : V)
    {c' : K'} (hc' : c' ∉ Set.range g) :
    (C.compRight g).incidentColorNeighbors v c' = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro u hu
  obtain ⟨h, heq⟩ := mem_incidentColorNeighbors_iff.mp hu
  rw [EdgeLabeling.compRight_get] at heq
  exact hc' ⟨C.get v u h, heq⟩

end IncidentNeighbors

end EdgeLabeling

/-! ### Improper interval edge colorings and impropriety invariant -/

section ImproprietyDef

variable {V V' : Type*}

/-- An edge labeling `C : G.EdgeLabeling ℕ` is a **`k`-improper interval coloring** of `G` if
every vertex `v` has an order-connected incident color set `C.incidentColorSet v` and for every
vertex `v` and color `c : ℕ`, at most `k` incident edges at `v` receive color `c`. -/
@[expose] def IsImproperIntervalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (C : G.EdgeLabeling ℕ) : Prop :=
  (∀ v : V, Set.OrdConnected (C.incidentColorSet v)) ∧
    ∀ (v : V) (c : ℕ),
      (C.incidentColorNeighbors v c).Finite ∧ (C.incidentColorNeighbors v c).ncard ≤ k

/-- Definitional expansion of `SimpleGraph.IsImproperIntervalColoring`. -/
lemma isImproperIntervalColoring_def (G : SimpleGraph V) (k : ℕ) (C : G.EdgeLabeling ℕ) :
    G.IsImproperIntervalColoring k C =
      ((∀ v : V, Set.OrdConnected (C.incidentColorSet v)) ∧
        ∀ (v : V) (c : ℕ),
          (C.incidentColorNeighbors v c).Finite ∧ (C.incidentColorNeighbors v c).ncard ≤ k) :=
  rfl

/-- Characterization of `SimpleGraph.IsImproperIntervalColoring`. -/
@[simp, grind =]
theorem isImproperIntervalColoring_iff {G : SimpleGraph V} {k : ℕ} {C : G.EdgeLabeling ℕ} :
    G.IsImproperIntervalColoring k C ↔
      (∀ v : V, Set.OrdConnected (C.incidentColorSet v)) ∧
        ∀ (v : V) (c : ℕ),
          (C.incidentColorNeighbors v c).Finite ∧ (C.incidentColorNeighbors v c).ncard ≤ k :=
  Iff.rfl

/-- Under a `k`-improper interval coloring, every vertex's incident color set is order-connected.
-/
theorem IsImproperIntervalColoring.ordConnected_incidentColorSet {G : SimpleGraph V} {k : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) (v : V) :
    Set.OrdConnected (C.incidentColorSet v) :=
  hC.1 v

/-- Under a `k`-improper interval coloring, each monochromatic neighbor set at a vertex is finite.
-/
theorem IsImproperIntervalColoring.finite_incidentColorNeighbors {G : SimpleGraph V} {k : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) (v : V) (c : ℕ) :
    (C.incidentColorNeighbors v c).Finite :=
  (hC.2 v c).1

/-- Under a `k`-improper interval coloring, at most `k` incident edges at `v` have color `c`. -/
theorem IsImproperIntervalColoring.ncard_incidentColorNeighbors_le {G : SimpleGraph V} {k : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) (v : V) (c : ℕ) :
    (C.incidentColorNeighbors v c).ncard ≤ k :=
  (hC.2 v c).2

/-- Monotonicity of `IsImproperIntervalColoring` in the impropriety bound `k`. -/
theorem IsImproperIntervalColoring.mono {G : SimpleGraph V} {k k' : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsImproperIntervalColoring k C) (hk : k ≤ k') : G.IsImproperIntervalColoring k' C :=
  ⟨hC.1, fun v c ↦ ⟨(hC.2 v c).1, (hC.2 v c).2.trans hk⟩⟩

/-- Translating all colors of a `k`-improper interval coloring by `+ p` yields a `k`-improper
interval coloring. -/
theorem IsImproperIntervalColoring.compRight_add {G : SimpleGraph V} {k : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) (p : ℕ) :
    G.IsImproperIntervalColoring k (C.compRight (· + p)) := by
  refine ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    change a + p ≤ z at hza
    change z ≤ b + p at hzb
    exact ⟨z - p, (hC.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩,
      show (z - p) + p = z by omega⟩
  · by_cases hcp : p ≤ c
    · obtain ⟨c₀, rfl⟩ := Nat.exists_eq_add_of_le' hcp
      rw [C.incidentColorNeighbors_compRight_of_injective (add_left_injective p) v c₀]
      exact hC.2 v c₀
    · rw [C.incidentColorNeighbors_compRight_eq_empty (· + p) v
        (fun ⟨x, hx⟩ ↦ by dsimp only at hx; omega)]
      simp

/-- Shifting a bounded-below `ℤ`-valued coloring with order-connected local spectra and
multiplicities at most `k` produces an `ℕ`-valued `k`-improper interval coloring. -/
theorem IsImproperIntervalColoring.of_int {G : SimpleGraph V} {k : ℕ} (C : G.EdgeLabeling ℤ)
    (m : ℤ) (hm : ∀ e : G.edgeSet, m ≤ C e)
    (hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v))
    (hmult : ∀ (v : V) (c : ℤ),
      (C.incidentColorNeighbors v c).Finite ∧ (C.incidentColorNeighbors v c).ncard ≤ k) :
    G.IsImproperIntervalColoring k (C.compRight fun z ↦ (z - m).toNat) := by
  refine ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    obtain ⟨ua, hua, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp ha
    obtain ⟨ub, hub, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hb
    have hma : m ≤ C.get v ua hua := hm ⟨s(v, ua), hua⟩
    have hmb : m ≤ C.get v ub hub := hm ⟨s(v, ub), hub⟩
    change (C.get v ua hua - m).toNat ≤ z at hza
    change z ≤ (C.get v ub hub - m).toNat at hzb
    exact ⟨(z : ℤ) + m, (hord v).out (C.mem_incidentColorSet_of_adj hua)
      (C.mem_incidentColorSet_of_adj hub) ⟨by omega, by omega⟩, by dsimp only; omega⟩
  · have hsub :
        (C.compRight fun z ↦ (z - m).toNat).incidentColorNeighbors v c =
          C.incidentColorNeighbors v ((c : ℤ) + m) := by
      ext u
      simp only [EdgeLabeling.mem_incidentColorNeighbors_iff, EdgeLabeling.compRight_get]
      refine ⟨fun ⟨h, heq⟩ ↦ ⟨h, ?_⟩, fun ⟨h, heq⟩ ↦ ⟨h, ?_⟩⟩
      · have hmu : m ≤ C.get v u h := hm ⟨s(v, u), h⟩; omega
      · rw [heq]; omega
    rw [hsub]
    exact hmult v ((c : ℤ) + m)

/-- Pulling back a `k`-improper interval coloring along a graph isomorphism preserves the bound
`k`. -/
theorem IsImproperIntervalColoring.pullback_iso {G : SimpleGraph V} {G' : SimpleGraph V'} {k : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) (e : G' ≃g G) :
    G'.IsImproperIntervalColoring k (C.pullback e.toHom) := by
  refine ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · rw [C.incidentColorSet_pullback_iso e v]; exact hC.ordConnected_incidentColorSet (e v)
  · rw [C.incidentColorNeighbors_pullback_iso e v c]
    exact ⟨(hC.finite_incidentColorNeighbors (e v) c).image _,
      (Set.ncard_image_le (hC.finite_incidentColorNeighbors (e v) c)).trans
        (hC.ncard_incidentColorNeighbors_le (e v) c)⟩

/-- On the edgeless graph `⊥`, every `ℕ`-edge labeling is `0`-improper. -/
theorem isImproperIntervalColoring_bot (C : (⊥ : SimpleGraph V).EdgeLabeling ℕ) :
    (⊥ : SimpleGraph V).IsImproperIntervalColoring 0 C := by
  refine ⟨fun v ↦ ?_, fun v c ↦ ?_⟩
  · rw [EdgeLabeling.incidentColorSet_bot]; exact Set.ordConnected_empty
  · rw [EdgeLabeling.incidentColorNeighbors_bot]; simp

/-- On a finite graph, the constant coloring `1` is a `G.maxDegree`-improper interval coloring. -/
theorem isImproperIntervalColoring_const_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsImproperIntervalColoring G.maxDegree
      (EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)) := by
  classical
  let C : G.EdgeLabeling ℕ := EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  refine ⟨fun v ↦ ?_, fun v c ↦ ⟨C.finite_incidentColorNeighbors_of_finite v c, ?_⟩⟩
  · have hsub : C.incidentColorSet v ⊆ ({1} : Set ℕ) := by rintro c ⟨u, hu, rfl⟩; rfl
    rcases Set.subset_singleton_iff_eq.mp hsub with h0 | h1
    · rw [h0]; exact Set.ordConnected_empty
    · rw [h1]; exact Set.ordConnected_singleton
  · have hsub : C.incidentColorNeighbors v c ⊆ (G.neighborFinset v : Set V) := by
      intro u hu
      rw [Finset.mem_coe, G.mem_neighborFinset]
      exact C.incidentColorNeighbors_subset_neighborSet v c hu
    calc
      (C.incidentColorNeighbors v c).ncard
          ≤ (G.neighborFinset v : Set V).ncard :=
            Set.ncard_le_ncard hsub (G.neighborFinset v).finite_toSet
      _ = (G.neighborFinset v).card := Set.ncard_coe_finset _
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- On a graph with `[Finite V]`, the constant coloring `1` is `(Nat.card V)`-improper. -/
theorem isImproperIntervalColoring_const_natCard [Finite V] (G : SimpleGraph V) :
    G.IsImproperIntervalColoring (Nat.card V)
      (EdgeLabeling.mk (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)) := by
  classical
  have := Fintype.ofFinite V
  refine (isImproperIntervalColoring_const_maxDegree G).mono ?_
  rw [Nat.card_eq_fintype_card]
  exact G.maxDegree_le_of_forall_degree_le _ fun v ↦ (G.degree_lt_card_verts v).le

/-- The set of `k : ℕ` for which `G` admits a `k`-improper interval edge coloring. -/
@[expose] def improperIntervalColorableSet {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring k C}

/-- Definitional expansion of `SimpleGraph.improperIntervalColorableSet`. -/
lemma improperIntervalColorableSet_def (G : SimpleGraph V) :
    G.improperIntervalColorableSet =
      {k : ℕ | ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring k C} :=
  rfl

@[simp, grind =]
theorem mem_improperIntervalColorableSet_iff {G : SimpleGraph V} {k : ℕ} :
    k ∈ G.improperIntervalColorableSet ↔
      ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring k C :=
  Iff.rfl

/-- The **interval coloring impropriety** `μ_int(G)` of a simple graph `G`, defined as the
smallest `k : ℕ` for which `G` admits a `k`-improper interval coloring (totalized to `0` if none
exists). -/
@[expose] noncomputable def intervalColoringImpropriety {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf G.improperIntervalColorableSet

/-- Definitional expansion of `SimpleGraph.intervalColoringImpropriety`. -/
lemma intervalColoringImpropriety_def (G : SimpleGraph V) :
    G.intervalColoringImpropriety = sInf G.improperIntervalColorableSet :=
  rfl

/-- On any finite graph, `G.improperIntervalColorableSet` is nonempty. -/
theorem improperIntervalColorableSet_nonempty [Finite V] (G : SimpleGraph V) :
    G.improperIntervalColorableSet.Nonempty :=
  ⟨Nat.card V, _, isImproperIntervalColoring_const_natCard G⟩

/-- On any finite graph, `G.intervalColoringImpropriety` is attained by an improper interval
coloring. -/
theorem intervalColoringImpropriety_mem [Finite V] (G : SimpleGraph V) :
    G.intervalColoringImpropriety ∈ G.improperIntervalColorableSet :=
  Nat.sInf_mem (improperIntervalColorableSet_nonempty G)

/-- Every finite graph admits a `G.intervalColoringImpropriety`-improper interval coloring. -/
theorem exists_isImproperIntervalColoring_impropriety [Finite V] (G : SimpleGraph V) :
    ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring G.intervalColoringImpropriety C :=
  intervalColoringImpropriety_mem G

/-- If `G` admits a `k`-improper interval coloring, then `G.intervalColoringImpropriety ≤ k`. -/
theorem intervalColoringImpropriety_le {G : SimpleGraph V} {k : ℕ} {C : G.EdgeLabeling ℕ}
    (hC : G.IsImproperIntervalColoring k C) : G.intervalColoringImpropriety ≤ k :=
  Nat.sInf_le ⟨C, hC⟩

/-- On a finite graph, `G.intervalColoringImpropriety ≤ k` iff `G` admits a `k`-improper interval
coloring. -/
theorem intervalColoringImpropriety_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.intervalColoringImpropriety ≤ k ↔
      ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring k C :=
  ⟨fun hk ↦ let ⟨C, hC⟩ := G.exists_isImproperIntervalColoring_impropriety; ⟨C, hC.mono hk⟩,
    fun ⟨_, hC⟩ ↦ intervalColoringImpropriety_le hC⟩

/-- On a finite graph, `k ≤ G.intervalColoringImpropriety` iff no `m < k` admits an improper
interval coloring. -/
theorem le_intervalColoringImpropriety_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    k ≤ G.intervalColoringImpropriety ↔
      ∀ m < k, ¬ ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring m C := by
  refine ⟨fun hk m hm ⟨C, hC⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := intervalColoringImpropriety_le hC; omega
  · by_contra hlt
    exact h G.intervalColoringImpropriety (by omega) G.intervalColoringImpropriety_mem

/-- Every finite graph satisfies `G.intervalColoringImpropriety ≤ G.maxDegree`. -/
theorem intervalColoringImpropriety_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.intervalColoringImpropriety ≤ G.maxDegree :=
  intervalColoringImpropriety_le (isImproperIntervalColoring_const_maxDegree G)

/-- Every finite graph satisfies `G.intervalColoringImpropriety ≤ Nat.card V`. -/
theorem intervalColoringImpropriety_le_natCard [Finite V] (G : SimpleGraph V) :
    G.intervalColoringImpropriety ≤ Nat.card V :=
  intervalColoringImpropriety_le (isImproperIntervalColoring_const_natCard G)

/-- The edgeless graph has interval coloring impropriety `0`. -/
@[simp]
theorem intervalColoringImpropriety_bot :
    (⊥ : SimpleGraph V).intervalColoringImpropriety = 0 :=
  le_antisymm
    (intervalColoringImpropriety_le (isImproperIntervalColoring_bot
      (EdgeLabeling.mk (fun _ _ h ↦ False.elim h) (fun _ _ h ↦ False.elim h))))
    (Nat.zero_le _)

/-- If `G` has an edge, then every `k`-improper interval coloring satisfies `1 ≤ k`. -/
theorem IsImproperIntervalColoring.one_le_of_ne_bot {G : SimpleGraph V} (hne : G ≠ ⊥)
    {k : ℕ} {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) : 1 ≤ k := by
  have he : ∃ u v : V, G.Adj u v := by
    by_contra hall; push Not at hall
    exact hne (by ext u v; simpa using hall u v)
  obtain ⟨u, v, huv⟩ := he
  have hmem : v ∈ C.incidentColorNeighbors u (C.get u v huv) :=
    EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨huv, rfl⟩
  exact ((Set.ncard_pos (hC.finite_incidentColorNeighbors u _)).mpr ⟨v, hmem⟩).trans_le
    (hC.ncard_incidentColorNeighbors_le u _)

/-- On a finite graph, `1 ≤ G.intervalColoringImpropriety` if and only if `G ≠ ⊥`. -/
theorem one_le_intervalColoringImpropriety_iff [Finite V] {G : SimpleGraph V} :
    1 ≤ G.intervalColoringImpropriety ↔ G ≠ ⊥ := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; simp at h
  · obtain ⟨C, hC⟩ := G.exists_isImproperIntervalColoring_impropriety
    exact hC.one_le_of_ne_bot hne

/-- On a finite graph, `G.intervalColoringImpropriety = 0` if and only if `G = ⊥`. -/
theorem intervalColoringImpropriety_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    G.intervalColoringImpropriety = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · by_contra hne
    have h1 := one_le_intervalColoringImpropriety_iff.mpr hne
    omega
  · subst hbot; simp

/-- Graph isomorphisms preserve `improperIntervalColorableSet`. -/
theorem Iso.improperIntervalColorableSet_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.improperIntervalColorableSet = G'.improperIntervalColorableSet := by
  ext k
  simp only [mem_improperIntervalColorableSet_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback e.symm.toHom, hC.pullback_iso e.symm⟩,
    fun ⟨C', hC'⟩ ↦ ⟨C'.pullback e.toHom, hC'.pullback_iso e⟩⟩

/-- Graph isomorphisms preserve `intervalColoringImpropriety`. -/
theorem Iso.intervalColoringImpropriety_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.intervalColoringImpropriety = G'.intervalColoringImpropriety := by
  rw [intervalColoringImpropriety_def, intervalColoringImpropriety_def,
    e.improperIntervalColorableSet_eq]

end ImproprietyDef

/-! ### Equivalence of `μ_int(G) = 1` and interval colorability -/

section ProperEquivalence

variable {V : Type*}

/-- Every interval `t`-coloring is a `1`-improper interval coloring. -/
theorem IsIntervalEdgeColoring.isImproperIntervalColoring_one {G : SimpleGraph V} {t : ℕ}
    {C : G.EdgeLabeling ℕ} (hC : G.IsIntervalEdgeColoring t C) :
    G.IsImproperIntervalColoring 1 C := by
  refine ⟨hC.ordConnected_incidentColorSet, fun v c ↦ ?_⟩
  have hsubsing : (C.incidentColorNeighbors v c).Subsingleton := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨h₁, he₁⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu₁
    obtain ⟨h₂, he₂⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu₂
    exact isProperEdgeColoring_iff_forall_adj.mp hC.isProperEdgeColoring v u₁ u₂ h₁ h₂
      (he₁.trans he₂.symm)
  exact ⟨hsubsing.finite, (Set.ncard_le_one hsubsing.finite).mpr hsubsing⟩

/-- Every interval-colorable graph has interval coloring impropriety `1`. -/
theorem IsIntervalColorable.intervalColoringImpropriety_eq_one {G : SimpleGraph V}
    (hG : G.IsIntervalColorable) : G.intervalColoringImpropriety = 1 := by
  have hne : G ≠ ⊥ := hG.ne_bot
  obtain ⟨t, _, C, hC⟩ := hG
  have hle : G.intervalColoringImpropriety ≤ 1 :=
    intervalColoringImpropriety_le hC.isImproperIntervalColoring_one
  by_contra hne1
  have h0 : G.intervalColoringImpropriety = 0 := by omega
  have hex : ∃ C', G.IsImproperIntervalColoring 0 C' := by
    change 0 ∈ G.improperIntervalColorableSet
    rw [← h0, intervalColoringImpropriety_def]
    exact Nat.sInf_mem ⟨1, C, hC.isImproperIntervalColoring_one⟩
  obtain ⟨C', hC'⟩ := hex
  have := hC'.one_le_of_ne_bot hne
  omega

/-- Every `k`-improper interval coloring with `k ≤ 1` is a proper edge coloring. -/
theorem IsImproperIntervalColoring.isProperEdgeColoring_of_le_one {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ 1) {C : G.EdgeLabeling ℕ} (hC : G.IsImproperIntervalColoring k C) :
    G.IsProperEdgeColoring C := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v u₁ u₂ h₁ h₂ heq
  have hu₁ : u₁ ∈ C.incidentColorNeighbors v (C.get v u₁ h₁) :=
    EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨h₁, rfl⟩
  have hu₂ : u₂ ∈ C.incidentColorNeighbors v (C.get v u₁ h₁) :=
    EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨h₂, heq.symm⟩
  exact (Set.ncard_le_one (hC.finite_incidentColorNeighbors v _)).mp
    ((hC.ncard_incidentColorNeighbors_le v _).trans hk) u₁ hu₁ u₂ hu₂

private lemma ordConnected_union_of_nonempty_inter {S₁ S₂ : Set ℕ}
    (h₁ : Set.OrdConnected S₁) (h₂ : Set.OrdConnected S₂) (hne : (S₁ ∩ S₂).Nonempty) :
    Set.OrdConnected (S₁ ∪ S₂) := by
  obtain ⟨m, hm₁, hm₂⟩ := hne
  rw [Set.ordConnected_def]
  intro a ha b hb z hz
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (h₁.out ha hb hz)
  · rcases le_total z m with hzm | hmz
    · exact Or.inl (h₁.out ha hm₁ ⟨hz.1, hzm⟩)
    · exact Or.inr (h₂.out hm₂ hb ⟨hmz, hz.2⟩)
  · rcases le_total z m with hzm | hmz
    · exact Or.inr (h₂.out ha hm₂ ⟨hz.1, hzm⟩)
    · exact Or.inl (h₁.out hm₁ hb ⟨hmz, hz.2⟩)
  · exact Or.inr (h₂.out ha hb hz)

private lemma ordConnected_iUnion_walk {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    (hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v))
    {u w : V} (p : G.Walk u w) :
    Set.OrdConnected (⋃ v ∈ {v : V | v ∈ p.support}, C.incidentColorSet v) := by
  induction p with
  | nil => simpa using hord _
  | @cons u x w hadj q ih =>
    have hset :
        (⋃ v ∈ {v : V | v ∈ (Walk.cons hadj q).support}, C.incidentColorSet v) =
          C.incidentColorSet u ∪ ⋃ v ∈ {v : V | v ∈ q.support}, C.incidentColorSet v := by
      have hsupp : {v : V | v ∈ (Walk.cons hadj q).support} =
          insert u {v : V | v ∈ q.support} := by ext v; simp
      rw [hsupp, Set.biUnion_insert]
    rw [hset]
    refine ordConnected_union_of_nonempty_inter (hord u) ih ⟨C.get u x hadj,
      C.mem_incidentColorSet_of_adj hadj, Set.mem_iUnion₂.mpr ⟨x, q.start_mem_support,
        by rw [EdgeLabeling.get_comm]; exact C.mem_incidentColorSet_of_adj hadj.symm⟩⟩

private lemma ordConnected_connectedComponent_supp {G : SimpleGraph V} {C : G.EdgeLabeling ℕ}
    (hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v)) (K : G.ConnectedComponent) :
    Set.OrdConnected (⋃ v ∈ K.supp, C.incidentColorSet v) := by
  classical
  rw [Set.ordConnected_def]
  intro a ha b hb z hz
  obtain ⟨u, hu, hau⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨w, hw, hbw⟩ := Set.mem_iUnion₂.mp hb
  obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hw.symm)
  obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp ((ordConnected_iUnion_walk hord p).out
    (Set.mem_iUnion₂.mpr ⟨u, p.start_mem_support, hau⟩)
    (Set.mem_iUnion₂.mpr ⟨w, p.end_mem_support, hbw⟩) hz)
  have hvk : v ∈ K.supp := by
    rw [ConnectedComponent.mem_supp_iff, ← hu]
    exact ConnectedComponent.sound (p.takeUntil v hv).reachable.symm
  exact Set.mem_iUnion₂.mpr ⟨v, hvk, hzv⟩

/-- A finite nontrivial graph admitting a `k`-improper interval coloring with `k ≤ 1` is interval
colorable (by shifting each nontrivial connected component so its global color union starts at
`1`). -/
theorem IsImproperIntervalColoring.isIntervalColorable_of_le_one [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊥) {k : ℕ} (hk : k ≤ 1) {C : G.EdgeLabeling ℕ}
    (hC : G.IsImproperIntervalColoring k C) : G.IsIntervalColorable := by
  classical
  have hproper : G.IsProperEdgeColoring C := hC.isProperEdgeColoring_of_le_one hk
  let compSet (K : G.ConnectedComponent) : Set ℕ := ⋃ v ∈ K.supp, C.incidentColorSet v
  let minK (K : G.ConnectedComponent) : ℕ := sInf (compSet K)
  have hordK : ∀ K, Set.OrdConnected (compSet K) :=
    ordConnected_connectedComponent_supp hC.ordConnected_incidentColorSet
  let C' : G.EdgeLabeling ℕ := EdgeLabeling.mk
    (fun u v h ↦ C.get u v h - minK (G.connectedComponentMk u) + 1)
    (fun u v h ↦ by
      have hK : G.connectedComponentMk v = G.connectedComponentMk u :=
        ConnectedComponent.sound h.symm.reachable
      rw [hK, C.get_comm])
  have hget' : ∀ (u v : V) (h : G.Adj u v),
      C'.get u v h = C.get u v h - minK (G.connectedComponentMk u) + 1 := fun _ _ _ ↦ rfl
  have hproper' : G.IsProperEdgeColoring C' := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v u₁ u₂ h₁ h₂ heq
    rw [← EdgeLabeling.get_eq C' v u₁ h₁, ← EdgeLabeling.get_eq C' v u₂ h₂, hget', hget'] at heq
    have hm₁ : minK (G.connectedComponentMk v) ≤ C.get v u₁ h₁ :=
      Nat.sInf_le (Set.mem_iUnion₂.mpr ⟨v, rfl, C.mem_incidentColorSet_of_adj h₁⟩)
    have hm₂ : minK (G.connectedComponentMk v) ≤ C.get v u₂ h₂ :=
      Nat.sInf_le (Set.mem_iUnion₂.mpr ⟨v, rfl, C.mem_incidentColorSet_of_adj h₂⟩)
    exact isProperEdgeColoring_iff_forall_adj.mp hproper v u₁ u₂ h₁ h₂
      (by rw [← EdgeLabeling.get_eq C v u₁ h₁, ← EdgeLabeling.get_eq C v u₂ h₂]; omega)
  have hord' : ∀ v : V, Set.OrdConnected (C'.incidentColorSet v) := by
    intro v
    let K := G.connectedComponentMk v
    have hshift : C'.incidentColorSet v = (fun c ↦ c - minK K + 1) '' C.incidentColorSet v := by
      ext y
      simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
      refine ⟨fun ⟨u, hu, hc⟩ ↦ ⟨C.get v u hu, ⟨u, hu, rfl⟩, ?_⟩,
        fun ⟨c, ⟨u, hu, hc1⟩, hc2⟩ ↦ ⟨u, hu, ?_⟩⟩
      · rw [← hc, hget']
      · rw [← hc2, ← hc1, hget']
    rw [hshift, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    change a - minK K + 1 ≤ z at hza
    change z ≤ b - minK K + 1 at hzb
    have hma : minK K ≤ a := Nat.sInf_le (Set.mem_iUnion₂.mpr ⟨v, rfl, ha⟩)
    have hmb : minK K ≤ b := Nat.sInf_le (Set.mem_iUnion₂.mpr ⟨v, rfl, hb⟩)
    exact ⟨z + minK K - 1, (hC.ordConnected_incidentColorSet v).out ha hb ⟨by omega, by omega⟩,
      by dsimp only; omega⟩
  have hne_edge : ∃ e : G.edgeSet, True := by
    by_contra hall; push Not at hall
    apply hne; ext u v
    exact ⟨fun h ↦ False.elim (hall ⟨s(u, v), h⟩), False.elim⟩
  have hrange_ne : (Set.range C').Nonempty := let ⟨e, _⟩ := hne_edge; ⟨C' e, e, rfl⟩
  have hrange_fin : (Set.range C').Finite := by
    have := Fintype.ofFinite G.edgeSet
    exact Set.finite_range C'
  let t := sSup (Set.range C')
  have hC'_ge : ∀ e : G.edgeSet, 1 ≤ C' e := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := hs
    change 1 ≤ C'.get u v hadj
    rw [hget']
    omega
  have ht_pos : 0 < t := by
    obtain ⟨e, _⟩ := hne_edge
    exact Nat.lt_of_lt_of_le (hC'_ge e) (le_csSup hrange_fin.bddAbove ⟨e, rfl⟩)
  refine ⟨t, ht_pos, C', hproper', ⟨1, ?_⟩, hord'⟩
  ext c
  simp only [Set.mem_Ico]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨hc1, hct⟩ ↦ ?_⟩
  · subst he
    refine ⟨hC'_ge e, ?_⟩
    rw [add_comm 1 t]
    exact Nat.lt_succ_of_le (le_csSup hrange_fin.bddAbove ⟨e, rfl⟩)
  obtain ⟨⟨s₀, hs₀⟩, he₀⟩ := Nat.sSup_mem hrange_ne hrange_fin.bddAbove
  induction s₀ using Sym2.ind with | _ u₀ v₀ =>
  have hadj0 : G.Adj u₀ v₀ := hs₀
  let K := G.connectedComponentMk u₀
  have he0_val : C.get u₀ v₀ hadj0 - minK K + 1 = t := by
    rw [← hget' u₀ v₀ hadj0, EdgeLabeling.get_eq C' u₀ v₀ hadj0]
    exact he₀
  have h1_mem : minK K ∈ compSet K :=
    Nat.sInf_mem ⟨C.get u₀ v₀ hadj0,
      Set.mem_iUnion₂.mpr ⟨u₀, rfl, C.mem_incidentColorSet_of_adj hadj0⟩⟩
  have hm0 : minK K ≤ C.get u₀ v₀ hadj0 :=
    Nat.sInf_le (Set.mem_iUnion₂.mpr ⟨u₀, rfl, C.mem_incidentColorSet_of_adj hadj0⟩)
  have ht_mem : minK K + c - 1 ∈ compSet K := (hordK K).out h1_mem
    (Set.mem_iUnion₂.mpr ⟨u₀, rfl, C.mem_incidentColorSet_of_adj hadj0⟩)
    ⟨by omega, by rw [← he0_val] at hct; omega⟩
  obtain ⟨x, hxK, y, hxy, hy⟩ := Set.mem_iUnion₂.mp ht_mem
  have hmx : minK K ≤ C.get x y hxy :=
    Nat.sInf_le (Set.mem_iUnion₂.mpr ⟨x, hxK, C.mem_incidentColorSet_of_adj hxy⟩)
  refine ⟨⟨s(x, y), hxy⟩, ?_⟩
  rw [← EdgeLabeling.get_eq C' x y hxy, hget']
  have hKx : G.connectedComponentMk x = K := by simpa [ConnectedComponent.mem_supp_iff] using hxK
  rw [hKx, hy]; omega

/-- On a finite graph, `G.intervalColoringImpropriety = 1` if and only if `G` is interval
colorable. -/
theorem intervalColoringImpropriety_eq_one_iff [Finite V] {G : SimpleGraph V} :
    G.intervalColoringImpropriety = 1 ↔ G.IsIntervalColorable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.intervalColoringImpropriety_eq_one⟩
  have hne : G ≠ ⊥ := one_le_intervalColoringImpropriety_iff.mp (by omega)
  obtain ⟨C, hC⟩ := G.exists_isImproperIntervalColoring_impropriety
  rw [h] at hC
  exact hC.isIntervalColorable_of_le_one hne le_rfl

/-- On a finite graph, `G.intervalColoringImpropriety ≤ 1` if and only if `G = ⊥` or `G` is
interval colorable. -/
theorem intervalColoringImpropriety_le_one_iff [Finite V] {G : SimpleGraph V} :
    G.intervalColoringImpropriety ≤ 1 ↔ G = ⊥ ∨ G.IsIntervalColorable := by
  by_cases hbot : G = ⊥
  · simp [hbot]
  · simp only [hbot, false_or, ← intervalColoringImpropriety_eq_one_iff]
    have h1 := one_le_intervalColoringImpropriety_iff.mpr hbot
    omega

/-- If a finite nonempty graph `G ≠ ⊥` is Class 2 (`χ'(G) ≠ Δ(G)`), then
`2 ≤ G.intervalColoringImpropriety`. -/
theorem two_le_intervalColoringImpropriety_of_chromaticNumber_lineGraph_ne [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G ≠ ⊥)
    (hχ : G.lineGraph.chromaticNumber ≠ G.maxDegree) :
    2 ≤ G.intervalColoringImpropriety := by
  have h1 : 1 ≤ G.intervalColoringImpropriety := one_le_intervalColoringImpropriety_iff.mpr hne
  by_contra hlt
  exact hχ
    (intervalColoringImpropriety_eq_one_iff.mp (by omega)).chromaticNumber_lineGraph_eq_maxDegree

end ProperEquivalence

/-! ### Sum and cut-vertex decomposition bounds -/

section Decompositions

variable {V V₁ V₂ : Type*}

private lemma ncard_le_of_subset_image_incidentColorNeighbors {W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ} {C : G.EdgeLabeling ℕ}
    {C' : G'.EdgeLabeling ℕ} (hC' : G'.IsImproperIntervalColoring k C') (g : W → V)
    {x : V} {w : W} {c : ℕ}
    (hsub : C.incidentColorNeighbors x c ⊆ g '' C'.incidentColorNeighbors w c) :
    (C.incidentColorNeighbors x c).ncard ≤ k :=
  (Set.ncard_le_ncard hsub ((hC'.finite_incidentColorNeighbors w c).image g)).trans
    ((Set.ncard_image_le (hC'.finite_incidentColorNeighbors w c)).trans
      (hC'.ncard_incidentColorNeighbors_le w c))

/-- Disjoint sum of improper interval colorings on `G₁` and `G₂`. -/
theorem IsImproperIntervalColoring.sum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    {C₁ : G₁.EdgeLabeling ℕ} {C₂ : G₂.EdgeLabeling ℕ}
    (h₁ : G₁.IsImproperIntervalColoring k C₁) (h₂ : G₂.IsImproperIntervalColoring k C₂) :
    (G₁ ⊕g G₂).IsImproperIntervalColoring k
      (EdgeLabeling.mk
        (fun x y h ↦ match x, y with
          | .inl u, .inl v => C₁.get u v (by simpa using h)
          | .inr u, .inr v => C₂.get u v (by simpa using h)
          | .inl _, .inr _ => False.elim (by simp at h)
          | .inr _, .inl _ => False.elim (by simp at h))
        (fun x y h ↦ by
          rcases x with u | u <;> rcases y with v | v
          · exact C₁.get_comm u v (by simpa using h.symm)
          · simp at h
          · simp at h
          · exact C₂.get_comm u v (by simpa using h.symm))) := by
  let C : (G₁ ⊕g G₂).EdgeLabeling ℕ := EdgeLabeling.mk
    (fun x y h ↦ match x, y with
      | .inl u, .inl v => C₁.get u v (by simpa using h)
      | .inr u, .inr v => C₂.get u v (by simpa using h)
      | .inl _, .inr _ => False.elim (by simp at h)
      | .inr _, .inl _ => False.elim (by simp at h))
    (fun x y h ↦ by
      rcases x with u | u <;> rcases y with v | v
      · exact C₁.get_comm u v (by simpa using h.symm)
      · simp at h
      · simp at h
      · exact C₂.get_comm u v (by simpa using h.symm))
  change (G₁ ⊕g G₂).IsImproperIntervalColoring k C
  have hget_inl : ∀ (u v : V₁) (h : (G₁ ⊕g G₂).Adj (.inl u) (.inl v)),
      C.get (.inl u) (.inl v) h = C₁.get u v (by simpa using h) := fun _ _ _ ↦ rfl
  have hget_inr : ∀ (u v : V₂) (h : (G₁ ⊕g G₂).Adj (.inr u) (.inr v)),
      C.get (.inr u) (.inr v) h = C₂.get u v (by simpa using h) := fun _ _ _ ↦ rfl
  refine ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · rcases x with u | u
    · have hinc : C.incidentColorSet (.inl u) = C₁.incidentColorSet u := by
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff]
        constructor
        · rintro ⟨v | v, hv, rfl⟩
          · exact ⟨v, by simpa using hv, (hget_inl u v hv).symm⟩
          · simp at hv
        · rintro ⟨v, hv, rfl⟩
          exact ⟨.inl v, by simpa using hv, hget_inl u v (by simpa using hv)⟩
      rw [hinc]; exact h₁.ordConnected_incidentColorSet u
    · have hinc : C.incidentColorSet (.inr u) = C₂.incidentColorSet u := by
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff]
        constructor
        · rintro ⟨v | v, hv, rfl⟩
          · simp at hv
          · exact ⟨v, by simpa using hv, (hget_inr u v hv).symm⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨.inr v, by simpa using hv, hget_inr u v (by simpa using hv)⟩
      rw [hinc]; exact h₂.ordConnected_incidentColorSet u
  · rcases x with u | u
    · have himg : C.incidentColorNeighbors (.inl u) c =
          Sum.inl '' C₁.incidentColorNeighbors u c := by
        ext (v | v) <;>
          simp [EdgeLabeling.mem_incidentColorNeighbors_iff, hget_inl]
      rw [himg]
      exact ⟨(h₁.finite_incidentColorNeighbors u c).image _,
        (Set.ncard_image_le (h₁.finite_incidentColorNeighbors u c)).trans
          (h₁.ncard_incidentColorNeighbors_le u c)⟩
    · have himg : C.incidentColorNeighbors (.inr u) c =
          Sum.inr '' C₂.incidentColorNeighbors u c := by
        ext (v | v) <;>
          simp [EdgeLabeling.mem_incidentColorNeighbors_iff, hget_inr]
      rw [himg]
      exact ⟨(h₂.finite_incidentColorNeighbors u c).image _,
        (Set.ncard_image_le (h₂.finite_incidentColorNeighbors u c)).trans
          (h₂.ncard_incidentColorNeighbors_le u c)⟩

/-- Upper bound for the interval coloring impropriety of a disjoint union `G₁ ⊕g G₂`. -/
theorem intervalColoringImpropriety_sum_le [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).intervalColoringImpropriety ≤
      max G₁.intervalColoringImpropriety G₂.intervalColoringImpropriety := by
  obtain ⟨C₁, hC₁⟩ := G₁.exists_isImproperIntervalColoring_impropriety
  obtain ⟨C₂, hC₂⟩ := G₂.exists_isImproperIntervalColoring_impropriety
  exact intervalColoringImpropriety_le
    ((hC₁.mono (le_max_left _ _)).sum (hC₂.mono (le_max_right _ _)))

private lemma isImproper_pullback_closed_emb {V₀ V' : Type*} [Finite V₀]
    {G₀ : SimpleGraph V₀} {G' : SimpleGraph V'} (f : G₀ ↪g G')
    (hf : ∀ u y, G'.Adj (f u) y → ∃ v, f v = y) {k : ℕ} {C : G'.EdgeLabeling ℕ}
    (hC : G'.IsImproperIntervalColoring k C) :
    G₀.IsImproperIntervalColoring k (C.pullback f.toHom) := by
  have hget : ∀ {x y : V₀} (h : G₀.Adj x y),
      (C.pullback f.toHom).get x y h = C.get (f x) (f y) (f.map_adj_iff.mpr h) := by
    intro x y h
    rw [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply, EdgeLabeling.get_eq]
    congr 1
  refine ⟨fun u ↦ ?_, fun u c ↦ ?_⟩
  · have heq : (C.pullback f.toHom).incidentColorSet u = C.incidentColorSet (f u) := by
      ext a
      simp only [EdgeLabeling.mem_incidentColorSet_iff]
      refine ⟨fun ⟨v, hv, ha⟩ ↦ ⟨f v, f.map_adj_iff.mpr hv, ?_⟩, fun ⟨y, hy, ha⟩ ↦ ?_⟩
      · rw [← ha, hget hv]
      · obtain ⟨v, rfl⟩ := hf u y hy
        refine ⟨v, f.map_adj_iff.mp hy, ?_⟩
        rw [hget, ha]
    rw [heq]; exact hC.ordConnected_incidentColorSet (f u)
  · have hsub : (f : V₀ → V') '' (C.pullback f.toHom).incidentColorNeighbors u c ⊆
        C.incidentColorNeighbors (f u) c := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨h, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hv
      refine EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨f.map_adj_iff.mpr h, ?_⟩
      rw [← hget h, heq]
    have hnc := (Set.ncard_le_ncard hsub (hC.finite_incidentColorNeighbors (f u) c)).trans
      (hC.ncard_incidentColorNeighbors_le (f u) c)
    rw [Set.ncard_image_of_injective _ f.injective] at hnc
    exact ⟨(C.pullback f.toHom).finite_incidentColorNeighbors_of_finite u c, hnc⟩

/-- Exact formula for the interval coloring impropriety of a finite disjoint union `G₁ ⊕g G₂`. -/
theorem intervalColoringImpropriety_sum [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).intervalColoringImpropriety =
      max G₁.intervalColoringImpropriety G₂.intervalColoringImpropriety := by
  refine le_antisymm (intervalColoringImpropriety_sum_le G₁ G₂) (max_le ?_ ?_)
  · obtain ⟨C, hC⟩ := (G₁ ⊕g G₂).exists_isImproperIntervalColoring_impropriety
    exact intervalColoringImpropriety_le (isImproper_pullback_closed_emb
      (Embedding.sumInl (G := G₁) (H := G₂))
      (fun _ y hy ↦ by
        rcases y with v | v
        · exact ⟨v, rfl⟩
        · simp at hy) hC)
  · obtain ⟨C, hC⟩ := (G₁ ⊕g G₂).exists_isImproperIntervalColoring_impropriety
    exact intervalColoringImpropriety_le (isImproper_pullback_closed_emb
      (Embedding.sumInr (G := G₁) (H := G₂))
      (fun _ y hy ↦ by
        rcases y with v | v
        · simp at hy
        · exact ⟨v, rfl⟩) hC)

/-- **Cut-vertex gluing bound.** If a finite graph `G` splits into two vertex sets `U₁, U₂`
covering `V` with `U₁ ∩ U₂ ⊆ {v}` and no edges between `U₁ \ U₂` and `U₂ \ U₁`, then
`G.intervalColoringImpropriety ≤ max (G.induce U₁).intervalColoringImpropriety
(G.induce U₂).intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_le_max_of_separation [Finite V] {G : SimpleGraph V}
    {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    G.intervalColoringImpropriety ≤
      max (G.induce U₁).intervalColoringImpropriety (G.induce U₂).intervalColoringImpropriety := by
  classical
  let k := max (G.induce U₁).intervalColoringImpropriety (G.induce U₂).intervalColoringImpropriety
  obtain ⟨C₁₀, hC₁₀⟩ := (G.induce U₁).exists_isImproperIntervalColoring_impropriety
  obtain ⟨C₂₀, hC₂₀⟩ := (G.induce U₂).exists_isImproperIntervalColoring_impropriety
  have hC₁ : (G.induce U₁).IsImproperIntervalColoring k C₁₀ := hC₁₀.mono (le_max_left _ _)
  have hC₂ : (G.induce U₂).IsImproperIntervalColoring k C₂₀ := hC₂₀.mono (le_max_right _ _)
  have hedge_side : ∀ {x y : V}, G.Adj x y → (x ∈ U₁ ∧ y ∈ U₁) ∨ (x ∈ U₂ ∧ y ∈ U₂) := by
    intro x y hadj
    by_contra hnot
    rw [not_or] at hnot
    rcases (Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ x) with hx1 | hx2 <;>
      rcases (Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ y) with hy1 | hy2
    · exact hnot.1 ⟨hx1, hy1⟩
    · exact hno x ⟨hx1, fun hx2 ↦ hnot.2 ⟨hx2, hy2⟩⟩ y ⟨hy2, fun hy1 ↦ hnot.1 ⟨hx1, hy1⟩⟩ hadj
    · exact hno y ⟨hy1, fun hy2 ↦ hnot.2 ⟨hx2, hy2⟩⟩ x ⟨hx2, fun hx1 ↦ hnot.1 ⟨hx1, hy1⟩⟩
        hadj.symm
    · exact hnot.2 ⟨hx2, hy2⟩
  have hnot_both : ∀ {x y : V}, G.Adj x y → ¬ (x ∈ U₁ ∧ y ∈ U₁ ∧ x ∈ U₂ ∧ y ∈ U₂) := by
    rintro x y hadj ⟨hx1, hy1, hx2, hy2⟩
    exact hadj.ne ((hinter ⟨hx1, hx2⟩).trans (hinter ⟨hy1, hy2⟩).symm)
  let s₁ : ℕ := if hv₂ : v ∈ U₂ then C₂₀.minIncidentColor ⟨v, hv₂⟩ else 0
  let s₂ : ℕ := if hv₁ : v ∈ U₁ then
    if ¬ (G.induce U₁).IsIsolated ⟨v, hv₁⟩ then C₁₀.maxIncidentColor ⟨v, hv₁⟩ + 1 else 0 else 0
  let C₁ := C₁₀.compRight (· + s₁)
  let C₂ := C₂₀.compRight (· + s₂)
  have hC₁s : (G.induce U₁).IsImproperIntervalColoring k C₁ := hC₁.compRight_add s₁
  have hC₂s : (G.induce U₂).IsImproperIntervalColoring k C₂ := hC₂.compRight_add s₂
  let f : ∀ x y : V, G.Adj x y → ℕ := fun x y hadj ↦
    if h1 : x ∈ U₁ ∧ y ∈ U₁ then C₁.get ⟨x, h1.1⟩ ⟨y, h1.2⟩ hadj
    else if h2 : x ∈ U₂ ∧ y ∈ U₂ then C₂.get ⟨x, h2.1⟩ ⟨y, h2.2⟩ hadj
    else 0
  have hf_symm : ∀ (x y : V) (h : G.Adj x y), f y x h.symm = f x y h := by
    intro x y h
    dsimp only [f]
    by_cases h1 : x ∈ U₁ ∧ y ∈ U₁
    · simp only [h1.1, h1.2, and_self, ↓reduceDIte]
      exact C₁.get_comm ⟨x, h1.1⟩ ⟨y, h1.2⟩
        (show (G.induce U₁).Adj ⟨y, h1.2⟩ ⟨x, h1.1⟩ from h.symm)
    · have h1' : ¬ (y ∈ U₁ ∧ x ∈ U₁) := fun ⟨hy, hx⟩ ↦ h1 ⟨hx, hy⟩
      rcases hedge_side h with h1a | h2
      · exact False.elim (h1 h1a)
      · simp only [h1, h1', h2.1, h2.2, and_self, ↓reduceDIte]
        exact C₂.get_comm ⟨x, h2.1⟩ ⟨y, h2.2⟩
          (show (G.induce U₂).Adj ⟨y, h2.2⟩ ⟨x, h2.1⟩ from h.symm)
  let C : G.EdgeLabeling ℕ := EdgeLabeling.mk f hf_symm
  have hget_inl : ∀ {x y : V} (h : G.Adj x y) (hx : x ∈ U₁) (hy : y ∈ U₁),
      C.get x y h = C₁.get ⟨x, hx⟩ ⟨y, hy⟩ h := fun {x y} h hx hy ↦ by
    change f x y h = _; simp [f, hx, hy]
  have hget_inr : ∀ {x y : V} (h : G.Adj x y) (hx : x ∈ U₂) (hy : y ∈ U₂),
      C.get x y h = C₂.get ⟨x, hx⟩ ⟨y, hy⟩ h := fun {x y} h hx hy ↦ by
    change f x y h = _
    have hnot : ¬ (x ∈ U₁ ∧ y ∈ U₁) := fun ⟨hx1, hy1⟩ ↦ hnot_both h ⟨hx1, hy1, hx, hy⟩
    simp [f, hnot, hx, hy]
  have h_only₁ : ∀ {x : V} (hx1 : x ∈ U₁), (∀ y, G.Adj x y → y ∈ U₁) →
      Set.OrdConnected (C.incidentColorSet x) ∧
        ∀ c, (C.incidentColorNeighbors x c).ncard ≤ k := fun {x} hx1 hsub_y ↦ by
    have hset : C.incidentColorSet x = C₁.incidentColorSet ⟨x, hx1⟩ := by
      ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff]
      refine ⟨fun ⟨y, hy, hc⟩ ↦ ⟨⟨y, hsub_y y hy⟩, hy, by rw [← hc, hget_inl hy hx1 (hsub_y y hy)]⟩,
        fun ⟨⟨y, hy1⟩, hy, hc⟩ ↦ ?_⟩
      have hy' : G.Adj x y := hy
      exact ⟨y, hy', by rw [← hc, hget_inl hy' hx1 hy1]⟩
    constructor
    · rw [hset]; exact hC₁s.ordConnected_incidentColorSet ⟨x, hx1⟩
    · intro c
      refine ncard_le_of_subset_image_incidentColorNeighbors hC₁s Subtype.val (w := ⟨x, hx1⟩)
        fun y hy ↦ ?_
      obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
      refine ⟨⟨y, hsub_y y hadj⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
        ⟨(show (G.induce U₁).Adj ⟨x, hx1⟩ ⟨y, hsub_y y hadj⟩ from hadj), ?_⟩, rfl⟩
      rw [← heq, hget_inl hadj hx1 (hsub_y y hadj)]
  have h_only₂ : ∀ {x : V} (hx2 : x ∈ U₂), (∀ y, G.Adj x y → y ∈ U₂) →
      Set.OrdConnected (C.incidentColorSet x) ∧
        ∀ c, (C.incidentColorNeighbors x c).ncard ≤ k := fun {x} hx2 hsub_y ↦ by
    have hset : C.incidentColorSet x = C₂.incidentColorSet ⟨x, hx2⟩ := by
      ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff]
      refine ⟨fun ⟨y, hy, hc⟩ ↦ ⟨⟨y, hsub_y y hy⟩, hy, by rw [← hc, hget_inr hy hx2 (hsub_y y hy)]⟩,
        fun ⟨⟨y, hy2⟩, hy, hc⟩ ↦ ?_⟩
      have hy' : G.Adj x y := hy
      exact ⟨y, hy', by rw [← hc, hget_inr hy' hx2 hy2]⟩
    constructor
    · rw [hset]; exact hC₂s.ordConnected_incidentColorSet ⟨x, hx2⟩
    · intro c
      refine ncard_le_of_subset_image_incidentColorNeighbors hC₂s Subtype.val (w := ⟨x, hx2⟩)
        fun y hy ↦ ?_
      obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
      refine ⟨⟨y, hsub_y y hadj⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
        ⟨(show (G.induce U₂).Adj ⟨x, hx2⟩ ⟨y, hsub_y y hadj⟩ from hadj), ?_⟩, rfl⟩
      rw [← heq, hget_inr hadj hx2 (hsub_y y hadj)]
  have hpoint : ∀ x : V, Set.OrdConnected (C.incidentColorSet x) ∧
      ∀ c, (C.incidentColorNeighbors x c).ncard ≤ k := by
    intro x
    by_cases hx1 : x ∈ U₁ <;> by_cases hx2 : x ∈ U₂
    · obtain rfl : x = v := hinter ⟨hx1, hx2⟩
      by_cases hiso1 : (G.induce U₁).IsIsolated ⟨x, hx1⟩
      · exact h_only₂ hx2 fun y hy ↦ (hedge_side hy).elim
          (fun ⟨_, hy1⟩ ↦ False.elim (hiso1 ⟨y, hy1⟩ hy)) And.right
      · by_cases hiso2 : (G.induce U₂).IsIsolated ⟨x, hx2⟩
        · exact h_only₁ hx1 fun y hy ↦ (hedge_side hy).elim
            And.right (fun ⟨_, hy2⟩ ↦ False.elim (hiso2 ⟨y, hy2⟩ hy))
        · have := Fintype.ofFinite U₁
          have hfin1 : (C₁.incidentColorSet ⟨x, hx1⟩).Finite :=
            C₁.finite_incidentColorSet ⟨x, hx1⟩
          have hmax1 : C₁.maxIncidentColor ⟨x, hx1⟩ = C₁₀.maxIncidentColor ⟨x, hx1⟩ + s₁ :=
            C₁₀.maxIncidentColor_compRight_add s₁ hiso1 (C₁₀.finite_incidentColorSet ⟨x, hx1⟩)
          have hmin2 : C₂.minIncidentColor ⟨x, hx2⟩ = C₂₀.minIncidentColor ⟨x, hx2⟩ + s₂ :=
            C₂₀.minIncidentColor_compRight_add s₂ hiso2
          have hs1_eq : s₁ = C₂₀.minIncidentColor ⟨x, hx2⟩ := by simp [s₁, hx2]
          have hs2_eq : s₂ = C₁₀.maxIncidentColor ⟨x, hx1⟩ + 1 := by simp [s₂, hx1, hiso1]
          have hnext : C₁.maxIncidentColor ⟨x, hx1⟩ + 1 = C₂.minIncidentColor ⟨x, hx2⟩ := by omega
          have hdisj : (∀ y (hy : y ∈ U₁) (h : G.Adj x y),
                C₁.get ⟨x, hx1⟩ ⟨y, hy⟩ h ≤ C₁.maxIncidentColor ⟨x, hx1⟩) ∧
              (∀ y (hy : y ∈ U₂) (h : G.Adj x y),
                C₂.minIncidentColor ⟨x, hx2⟩ ≤ C₂.get ⟨x, hx2⟩ ⟨y, hy⟩ h) :=
            ⟨fun y hy h ↦ C₁.le_maxIncidentColor_of_adj
                (show (G.induce U₁).Adj ⟨x, hx1⟩ ⟨y, hy⟩ from h) hfin1,
              fun y hy h ↦ C₂.minIncidentColor_le_of_adj
                (show (G.induce U₂).Adj ⟨x, hx2⟩ ⟨y, hy⟩ from h)⟩
          refine ⟨?_, fun c ↦ ?_⟩
          · have hset : C.incidentColorSet x =
                C₁.incidentColorSet ⟨x, hx1⟩ ∪ C₂.incidentColorSet ⟨x, hx2⟩ := by
              ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union]
              refine ⟨fun ⟨y, hy, hc⟩ ↦ (hedge_side hy).imp
                  (fun ⟨_, hy1⟩ ↦ ⟨⟨y, hy1⟩, hy, by rw [← hc, hget_inl hy hx1 hy1]⟩)
                  (fun ⟨_, hy2⟩ ↦ ⟨⟨y, hy2⟩, hy, by rw [← hc, hget_inr hy hx2 hy2]⟩), ?_⟩
              rintro (⟨⟨y, hy1⟩, hy, hc⟩ | ⟨⟨y, hy2⟩, hy, hc⟩)
              · have hy' : G.Adj x y := hy
                exact ⟨y, hy', by rw [← hc, hget_inl hy' hx1 hy1]⟩
              · have hy' : G.Adj x y := hy
                exact ⟨y, hy', by rw [← hc, hget_inr hy' hx2 hy2]⟩
            rw [hset, Set.ordConnected_def]
            intro a ha b hb z ⟨hz1, hz2⟩
            have hmem1 := C₁.maxIncidentColor_mem_of_not_isIsolated hiso1 hfin1
            have hmem2 := C₂.minIncidentColor_mem_of_not_isIsolated hiso2
            have hle1 : ∀ y ∈ C₁.incidentColorSet ⟨x, hx1⟩, y ≤ C₁.maxIncidentColor ⟨x, hx1⟩ :=
              fun y hy ↦ by
                obtain ⟨⟨u, huU⟩, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hy
                exact hdisj.1 u huU hu
            have hge2 : ∀ y ∈ C₂.incidentColorSet ⟨x, hx2⟩, C₂.minIncidentColor ⟨x, hx2⟩ ≤ y :=
              fun y hy ↦ by
                obtain ⟨⟨u, huU⟩, hu, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hy
                exact hdisj.2 u huU hu
            rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
            · left; exact (hC₁s.ordConnected_incidentColorSet ⟨x, hx1⟩).out ha1 hb1 ⟨hz1, hz2⟩
            · by_cases hztop : z ≤ C₁.maxIncidentColor ⟨x, hx1⟩
              · left; exact (hC₁s.ordConnected_incidentColorSet ⟨x, hx1⟩).out ha1 hmem1 ⟨hz1, hztop⟩
              · right; exact (hC₂s.ordConnected_incidentColorSet ⟨x, hx2⟩).out hmem2 hb2
                  ⟨by omega, hz2⟩
            · have ha_ge := hge2 a ha2; have hb_le := hle1 b hb1; omega
            · right; exact (hC₂s.ordConnected_incidentColorSet ⟨x, hx2⟩).out ha2 hb2 ⟨hz1, hz2⟩
          · by_cases hc : c ≤ C₁.maxIncidentColor ⟨x, hx1⟩
            · refine ncard_le_of_subset_image_incidentColorNeighbors hC₁s Subtype.val
                (w := ⟨x, hx1⟩) fun y hy ↦ ?_
              obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
              rcases hedge_side hadj with ⟨_, hy1⟩ | ⟨_, hy2⟩
              · refine ⟨⟨y, hy1⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
                  ⟨(show (G.induce U₁).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ from hadj), ?_⟩, rfl⟩
                rw [← heq, hget_inl hadj hx1 hy1]
              · have := hdisj.2 y hy2 hadj; rw [← hget_inr hadj hx2 hy2, heq] at this; omega
            · refine ncard_le_of_subset_image_incidentColorNeighbors hC₂s Subtype.val
                (w := ⟨x, hx2⟩) fun y hy ↦ ?_
              obtain ⟨hadj, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hy
              rcases hedge_side hadj with ⟨_, hy1⟩ | ⟨_, hy2⟩
              · have := hdisj.1 y hy1 hadj; rw [← hget_inl hadj hx1 hy1, heq] at this; omega
              · refine ⟨⟨y, hy2⟩, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
                  ⟨(show (G.induce U₂).Adj ⟨x, hx2⟩ ⟨y, hy2⟩ from hadj), ?_⟩, rfl⟩
                rw [← heq, hget_inr hadj hx2 hy2]
    · exact h_only₁ hx1 fun y hy ↦ (hedge_side hy).elim And.right (fun ⟨hx2', _⟩ ↦ (hx2 hx2').elim)
    · exact h_only₂ hx2 fun y hy ↦ (hedge_side hy).elim (fun ⟨hx1', _⟩ ↦ (hx1 hx1').elim) And.right
    · exact False.elim (((Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ x)).elim hx1 hx2)
  exact intervalColoringImpropriety_le (C := C)
    ⟨fun x ↦ (hpoint x).1,
      fun x c ↦ ⟨C.finite_incidentColorNeighbors_of_finite x c, (hpoint x).2 c⟩⟩

end Decompositions

/-! ### Forests (Kamalian 1989) and Regular Graphs (Casselgren--Petrosyan 2021) -/

section ForestsAndRegular

variable {V : Type*}

/-- Every finite acyclic simple graph (forest) has interval coloring impropriety at most `1`. -/
theorem IsAcyclic.intervalColoringImpropriety_le_one [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) : F.intervalColoringImpropriety ≤ 1 := by
  by_cases hne : F = ⊥
  · subst hne; simp
  · exact (hF.isIntervalColorable_of_ne_bot hne).intervalColoringImpropriety_eq_one.le

/-- Every nonempty finite acyclic simple graph has interval coloring impropriety `1`. -/
theorem IsAcyclic.intervalColoringImpropriety_eq_one_of_ne_bot [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (hne : F ≠ ⊥) : F.intervalColoringImpropriety = 1 :=
  (hF.isIntervalColorable_of_ne_bot hne).intervalColoringImpropriety_eq_one

private lemma isImproperIntervalColoring_two_of_proper_comp_div_two [Finite V]
    {G : SimpleGraph V} {n : ℕ} {C₀ : G.EdgeLabeling (Fin n)} (hC₀ : G.IsProperEdgeColoring C₀)
    (hord : ∀ v : V, Set.OrdConnected ((C₀.compRight (fun a ↦ a.val / 2)).incidentColorSet v)) :
    G.IsImproperIntervalColoring 2 (C₀.compRight (fun a ↦ a.val / 2)) := by
  let C := C₀.compRight (fun a ↦ a.val / 2)
  refine ⟨hord, fun v c ↦ ⟨C.finite_incidentColorNeighbors_of_finite v c, ?_⟩⟩
  let S₀ : Set V := {u : V | ∃ h : G.Adj v u, (C₀.get v u h).val = 2 * c}
  let S₁ : Set V := {u : V | ∃ h : G.Adj v u, (C₀.get v u h).val = 2 * c + 1}
  have hS₀_sub : S₀.Subsingleton := fun u₁ ⟨h₁, he₁⟩ u₂ ⟨h₂, he₂⟩ ↦
    isProperEdgeColoring_iff_forall_adj.mp hC₀ v u₁ u₂ h₁ h₂ (Fin.ext (he₁.trans he₂.symm))
  have hS₁_sub : S₁.Subsingleton := fun u₁ ⟨h₁, he₁⟩ u₂ ⟨h₂, he₂⟩ ↦
    isProperEdgeColoring_iff_forall_adj.mp hC₀ v u₁ u₂ h₁ h₂ (Fin.ext (he₁.trans he₂.symm))
  have hcover : C.incidentColorNeighbors v c ⊆ S₀ ∪ S₁ := by
    intro u hu
    obtain ⟨h, heq⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
    change (C₀.get v u h).val / 2 = c at heq
    rcases (by omega : (C₀.get v u h).val = 2 * c ∨ (C₀.get v u h).val = 2 * c + 1) with h0 | h1
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h1⟩
  calc
    (C.incidentColorNeighbors v c).ncard
        ≤ (S₀ ∪ S₁).ncard := Set.ncard_le_ncard hcover (hS₀_sub.finite.union hS₁_sub.finite)
    _ ≤ S₀.ncard + S₁.ncard := Set.ncard_union_le S₀ S₁
    _ ≤ 1 + 1 :=
      Nat.add_le_add ((Set.ncard_le_one hS₀_sub.finite).mpr hS₀_sub)
        ((Set.ncard_le_one hS₁_sub.finite).mpr hS₁_sub)
    _ = 2 := by decide

/-- **Casselgren--Petrosyan Class 1 regular theorem.** A nonempty finite `r`-regular Class-1 graph
with `0 < r` has interval coloring impropriety `1`. -/
theorem IsRegularOfDegree.intervalColoringImpropriety_eq_one [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 0 < r) (hχ : G.lineGraph.chromaticNumber = G.maxDegree) :
    G.intervalColoringImpropriety = 1 :=
  ((hreg.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree hr).mpr
    hχ).intervalColoringImpropriety_eq_one

/-- Every finite `r`-regular graph admits a `2`-improper interval coloring, hence has
`G.intervalColoringImpropriety ≤ 2`. -/
theorem IsRegularOfDegree.intervalColoringImpropriety_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.intervalColoringImpropriety ≤ 2 := by
  classical
  have hmax : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r fun v ↦ (hreg v).le
  have hcol : G.lineGraph.Colorable (r + 1) :=
    (colorable_lineGraph_maxDegree_add_one G).mono (by omega)
  obtain ⟨C₀, hC₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  refine intervalColoringImpropriety_le (isImproperIntervalColoring_two_of_proper_comp_div_two hC₀
    fun v ↦ ?_)
  let S : Finset (Fin (r + 1)) := (C₀.finite_incidentColorSet v).toFinset
  have hScard : S.card = r := by
    have hnc : (C₀.incidentColorSet v).ncard = r := by
      rw [hC₀.ncard_incidentColorSet_eq_degree v, hreg v]
    simpa [S, Set.ncard_eq_toFinset_card _ (C₀.finite_incidentColorSet v)] using hnc
  have hdiff : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard]
    omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hdiff
  have hall : ∀ a : Fin (r + 1), a ≠ d → a ∈ C₀.incidentColorSet v := by
    intro a ha; by_contra hnot
    have hmem : a ∈ Finset.univ \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simpa [S] using hnot⟩
    rw [hd, Finset.mem_singleton] at hmem; exact ha hmem
  rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  change a.val / 2 ≤ z at hza; change z ≤ b.val / 2 at hzb
  by_cases htop : 2 * z + 1 ≤ r
  · let x₀ : Fin (r + 1) := ⟨2 * z, by omega⟩
    let x₁ : Fin (r + 1) := ⟨2 * z + 1, by omega⟩
    have hxne : x₀ ≠ x₁ := fun h ↦ by have := congrArg Fin.val h; simp [x₀, x₁] at this
    by_cases hxd : x₀ = d
    · exact ⟨x₁, hall x₁ fun h ↦ hxne (hxd.trans h.symm),
        by change x₁.val / 2 = z; dsimp [x₁]; omega⟩
    · exact ⟨x₀, hall x₀ hxd, by change x₀.val / 2 = z; dsimp [x₀]; omega⟩
  · have hb_lt : b.val < r + 1 := b.isLt
    exact ⟨b, hb, by change b.val / 2 = z; omega⟩

/-- **Casselgren--Petrosyan Class 2 regular theorem.** A nonempty finite `r`-regular Class-2 graph
with `0 < r` has interval coloring impropriety `2`. -/
theorem IsRegularOfDegree.intervalColoringImpropriety_eq_two [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 0 < r) (hχ : G.lineGraph.chromaticNumber = G.maxDegree + 1) :
    G.intervalColoringImpropriety = 2 := by
  refine le_antisymm hreg.intervalColoringImpropriety_le_two ?_
  have hne : G ≠ ⊥ := by
    intro hbot; subst hbot
    obtain ⟨v⟩ := ‹Nonempty V›
    have := hreg v; simp at this; omega
  refine two_le_intervalColoringImpropriety_of_chromaticNumber_lineGraph_ne hne ?_
  rw [hχ]
  intro h
  have hle : G.maxDegree + 1 ≤ G.maxDegree := by exact_mod_cast h.le
  omega

/-- Every finite graph with `G.maxDegree ≤ 3` has interval coloring impropriety at most `2` (proved
via Vizing's `4`-edge-coloring projected by `a ↦ a.val / 2`). -/
theorem intervalColoringImpropriety_le_two_of_maxDegree_le_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) : G.intervalColoringImpropriety ≤ 2 := by
  classical
  have hcol : G.lineGraph.Colorable 4 := (colorable_lineGraph_maxDegree_add_one G).mono (by omega)
  obtain ⟨C₀, hC₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  refine intervalColoringImpropriety_le (isImproperIntervalColoring_two_of_proper_comp_div_two hC₀
    fun v ↦ ?_)
  rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  change a.val / 2 ≤ z at hza; change z ≤ b.val / 2 at hzb
  have ha1 : a.val / 2 ≤ 1 := by have := a.isLt; omega
  have hb1 : b.val / 2 ≤ 1 := by have := b.isLt; omega
  by_cases hza_eq : z = a.val / 2
  · exact ⟨a, ha, hza_eq.symm⟩
  · exact ⟨b, hb, by change b.val / 2 = z; omega⟩

/-- Benchmark witness: `K₂` (`⊤ : SimpleGraph (Fin 2)`) has interval coloring impropriety `1`. -/
theorem intervalColoringImpropriety_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).intervalColoringImpropriety = 1 :=
  isIntervalColorable_top_fin_two.intervalColoringImpropriety_eq_one

/-- Benchmark witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) is `2`-regular and Class 2, so it has
interval coloring impropriety `2`. -/
theorem intervalColoringImpropriety_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).intervalColoringImpropriety = 2 := by
  refine (IsRegularOfDegree.top (V := Fin 3)).intervalColoringImpropriety_eq_two (by decide) ?_
  rw [chromaticNumber_lineGraph_top_fin_three, maxDegree_top]; decide

/-- Benchmark witness: the edgeless graph `⊥ : SimpleGraph (Fin 2)` has interval coloring
impropriety `0`. -/
theorem intervalColoringImpropriety_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).intervalColoringImpropriety = 0 :=
  intervalColoringImpropriety_bot

end ForestsAndRegular

end SimpleGraph
