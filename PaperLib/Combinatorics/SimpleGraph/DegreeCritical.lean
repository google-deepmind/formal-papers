module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cycle-Length Sets, Degree `k`-Critical Graphs, and Cycle-Spectrum Conjectures

This module develops the finite cycle-length set `SimpleGraph.cycleLengths`, degree `k`-critical
graphs `SimpleGraph.IsDegreeCritical` (Erdős–Faudree–Gyárfás–Schelp 1988; Bollobás–Brightwell
1989), their minimum-degree and isomorphism-invariance properties, and the canonical open
cycle-spectrum conjectures of Narins, Pokrovskiy, and Szabó (2017) under standard Lean axioms:

1. **Cycle-length sets (`SimpleGraph.cycleLengths`)**:
   - Finset of lengths of simple cycles in a finite graph `G`, with lower bound `3`, supergraph
     monotonicity, and graph-isomorphism invariance.
2. **Degree `k`-critical graphs (`SimpleGraph.IsDegreeCritical`)**:
   - Finite graphs satisfying `G.edgeFinset.card + k.choose 2 = (k - 1) * Fintype.card V + 1`
     whose nonempty proper induced subgraphs all have minimum degree strictly less than `k`.
   - Exact edge counts, induced-subgraph minimum-degree characterization, isomorphism invariance,
     positivity of vertex count (`IsDegreeCritical.card_pos`), and the peeling proof that every
     degree `k`-critical graph with `1 ≤ k` and `k + 1 ≤ |V|` has minimum degree at least `k`
     (`IsDegreeCritical.le_degree`).
   - Positive witness on `⊤ : SimpleGraph (Fin (k + 1))` (`isDegreeCritical_completeGraph`) and
     negative sharpness witness on `⊥ : SimpleGraph (Fin 4)` (`not_isDegreeCritical_bot_fin_four`).
3. **Narins–Pokrovskiy–Szabó cycle-spectrum conjectures** (*Combinatorica* 37 (2017), 495–519):
   - `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture` (Conjecture 6.2): every degree
     `3`-critical graph on `n` vertices contains at least `3 * log₂ n - O(1)` distinct cycle
     lengths, together with universe-polymorphic transfer to arbitrary finite vertex types.
   - `SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture` (Problem 6.1): existence of a
     function `C : ℕ → ℕ` tending to infinity such that every `n`-vertex degree `3`-critical graph
     (`4 ≤ n`) contains cycles of all even lengths `4, 6, ..., 2 * C(n)`, together with
     universe-polymorphic transfer and unconditional cardinality growth.

## Main declarations

- `SimpleGraph.cycleLengths`, `SimpleGraph.cycleLengths_def`, `SimpleGraph.mem_cycleLengths_iff`,
  `SimpleGraph.three_le_of_mem_cycleLengths`, `SimpleGraph.cycleLengths_mono`,
  `SimpleGraph.iso_cycleLengths_eq`
- `SimpleGraph.IsDegreeCritical`, `SimpleGraph.isDegreeCritical_def`,
  `SimpleGraph.isDegreeCritical_iff`, `SimpleGraph.IsDegreeCritical.card_edgeFinset_eq`,
  `SimpleGraph.IsDegreeCritical.card_edgeFinset_three`,
  `SimpleGraph.isDegreeCritical_iff_induce_minDegree_lt`, `SimpleGraph.iso_isDegreeCritical_iff`,
  `SimpleGraph.IsDegreeCritical.card_pos`, `SimpleGraph.IsDegreeCritical.le_degree`
- `SimpleGraph.isDegreeCritical_completeGraph`, `SimpleGraph.not_isDegreeCritical_bot_fin_four`
- `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture`,
  `SimpleGraph.narinsPokrovskiySzaboManyCyclesConjecture_def`,
  `SimpleGraph.narinsPokrovskiySzaboManyCyclesConjecture_iff`,
  `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture.exists_const_forall`
- `SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture`,
  `SimpleGraph.narinsPokrovskiySzaboEvenCyclesConjecture_def`,
  `SimpleGraph.narinsPokrovskiySzaboEvenCyclesConjecture_iff`,
  `SimpleGraph.NarinsPokrovskiySzaboEvenCyclesConjecture.exists_tendsto_forall`

## References

* Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
  *Leaf-to-leaf paths and cycles in degree-critical graphs*, arXiv:2504.11656 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cycle-Length Sets -/

section CycleLengths

variable {V : Type*}

/-- The finset of lengths of simple cycles in a finite simple graph `G`. -/
noncomputable def cycleLengths (G : SimpleGraph V) [Fintype V] : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).filter fun l ↦
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l

theorem cycleLengths_def (G : SimpleGraph V) [Fintype V]
    [DecidablePred fun l ↦ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l] :
    cycleLengths G =
      (Finset.range (Fintype.card V + 1)).filter fun l ↦
        ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l := by
  ext l
  classical
  simp [cycleLengths]

/-- A natural number `l` belongs to `G.cycleLengths` iff `G` contains a simple cycle of length
`l`. -/
@[simp, grind =]
theorem mem_cycleLengths_iff {G : SimpleGraph V} [Fintype V] {l : ℕ} :
    l ∈ cycleLengths G ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l := by
  classical
  simp only [cycleLengths, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, c, hc, rfl⟩
  have hle : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  omega

/-- Every cycle length in a simple graph is at least `3`. -/
theorem three_le_of_mem_cycleLengths {G : SimpleGraph V} [Fintype V] {l : ℕ}
    (hl : l ∈ cycleLengths G) : 3 ≤ l := by
  obtain ⟨_, _, hc, rfl⟩ := mem_cycleLengths_iff.mp hl
  exact hc.three_le_length

/-- Passing to a supergraph preserves all cycle lengths. -/
theorem cycleLengths_mono {G₁ G₂ : SimpleGraph V} [Fintype V] (h : G₁ ≤ G₂) :
    cycleLengths G₁ ⊆ cycleLengths G₂ := fun _ hl ↦ by
  obtain ⟨v, c, hc, rfl⟩ := mem_cycleLengths_iff.mp hl
  exact mem_cycleLengths_iff.mpr ⟨v, c.mapLe h, hc.mapLe h, Walk.length_map _ _⟩

private lemma iso_cycleLengths_subset {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) : cycleLengths G ⊆ cycleLengths H := fun _ hl ↦ by
  obtain ⟨v, c, hc, rfl⟩ := mem_cycleLengths_iff.mp hl
  exact mem_cycleLengths_iff.mpr ⟨e v, c.map e.toHom, hc.map e.injective, Walk.length_map _ _⟩

/-- Graph isomorphisms preserve the finset of cycle lengths. -/
theorem iso_cycleLengths_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) : cycleLengths G = cycleLengths H :=
  Finset.Subset.antisymm (iso_cycleLengths_subset e) (iso_cycleLengths_subset e.symm)

end CycleLengths

/-! ### 2. Degree `k`-Critical Graphs -/

section DegreeCritical

variable {V : Type*}

/-- A finite simple graph `G` is *degree `k`-critical* (Bollobás–Brightwell 1989; Erdős et al.
1988 for `k = 3`) if `G.edgeFinset.card + k.choose 2 = (k - 1) * Fintype.card V + 1` and every
nonempty proper vertex subset `U` contains a vertex with strictly fewer than `k` neighbors inside
`U`. -/
def IsDegreeCritical (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  G.edgeFinset.card + k.choose 2 = (k - 1) * Fintype.card V + 1 ∧
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ v ∈ U, (U.filter (G.Adj v)).card < k

theorem isDegreeCritical_def (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    IsDegreeCritical k G ↔
      G.edgeFinset.card + k.choose 2 = (k - 1) * Fintype.card V + 1 ∧
      ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ v ∈ U, (U.filter (G.Adj v)).card < k :=
  Iff.rfl

private lemma filter_adj_eq_neighborFinset_inter {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (U : Finset V) (v : V) :
    U.filter (G.Adj v) = G.neighborFinset v ∩ U := by
  ext w; simp [and_comm]

/-- Neighborhood-intersection characterization of `IsDegreeCritical`. -/
theorem isDegreeCritical_iff (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    IsDegreeCritical k G ↔
      G.edgeFinset.card + k.choose 2 = (k - 1) * Fintype.card V + 1 ∧
      ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
        ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k := by
  simp only [isDegreeCritical_def, filter_adj_eq_neighborFinset_inter]

/-- Exact edge count of a degree `k`-critical graph. -/
theorem IsDegreeCritical.card_edgeFinset_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (h : IsDegreeCritical k G) :
    G.edgeFinset.card = (k - 1) * Fintype.card V + 1 - k.choose 2 := by
  have hcard := h.1; omega

/-- Every degree `3`-critical graph on `n` vertices has `2n - 2` edges. -/
theorem IsDegreeCritical.card_edgeFinset_three {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (h : IsDegreeCritical 3 G) : G.edgeFinset.card = 2 * Fintype.card V - 2 := by
  have hcard := h.1
  have hchoose : (3 : ℕ).choose 2 = 3 := by decide
  rw [hchoose] at hcard; omega

/-- Every degree `k`-critical graph (`k ≥ 3`) has at least one vertex. -/
theorem IsDegreeCritical.card_pos {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (h : IsDegreeCritical k G) : 0 < Fintype.card V := by
  by_contra h0
  have hcard0 : Fintype.card V = 0 := by omega
  have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
  have hedge0 : G.edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e
    exact Sym2.ind (fun u _ ↦ hEmpty.elim u) e
  have hch3 : 3 ≤ k.choose 2 := by
    simpa using Nat.choose_le_choose 2 hk
  have h1 := h.1
  rw [hcard0, hedge0, mul_zero, zero_add, zero_add] at h1
  omega

private lemma degree_induce_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Set V) [Fintype U] (v : U) :
    (G.induce U).degree v = (U.toFinset.filter (G.Adj v.val)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨Set.mem_toFinset.mpr w.property, (mem_neighborFinset (G.induce U) v w).mp hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  intro w hw
  obtain ⟨hwU, hadj⟩ := Finset.mem_filter.mp hw
  exact ⟨⟨w, Set.mem_toFinset.mp hwU⟩, (mem_neighborFinset (G.induce U) v _).mpr hadj, rfl⟩

/-- A finite graph is degree `k`-critical iff it satisfies the edge-count identity and every
nonempty proper induced subgraph has minimum degree strictly less than `k`. -/
theorem isDegreeCritical_iff_induce_minDegree_lt (k : ℕ) (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] :
    IsDegreeCritical k G ↔
      G.edgeFinset.card + k.choose 2 = (k - 1) * Fintype.card V + 1 ∧
      ∀ (U : Set V) [Fintype U], U.Nonempty → U ≠ Set.univ → (G.induce U).minDegree < k := by
  rw [isDegreeCritical_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h U _ hne hproper
    have hfin_ne : U.toFinset.Nonempty := let ⟨x, hx⟩ := hne; ⟨x, Set.mem_toFinset.mpr hx⟩
    have hfin_proper : U.toFinset ≠ Finset.univ := fun heq ↦ hproper <| Set.ext fun x ↦
      ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_toFinset.mp (heq ▸ Finset.mem_univ x)⟩
    obtain ⟨v, hv, hlt⟩ := h U.toFinset hfin_ne hfin_proper
    have hvU : v ∈ U := Set.mem_toFinset.mp hv
    calc (G.induce U).minDegree ≤ (G.induce U).degree ⟨v, hvU⟩ :=
          (G.induce U).minDegree_le_degree ⟨v, hvU⟩
      _ = (U.toFinset.filter (G.Adj v)).card := degree_induce_eq_card_filter G U ⟨v, hvU⟩
      _ < k := hlt
  · intro h U hne hproper
    have hset_ne : (U : Set V).Nonempty := hne
    have hset_proper : (U : Set V) ≠ Set.univ := fun heq ↦ hproper <| Finset.ext fun x ↦
      ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ Finset.mem_coe.mp (heq ▸ Set.mem_univ x)⟩
    have hlt := h (U : Set V) hset_ne hset_proper
    have : Nonempty ↥(U : Set V) := hset_ne.to_subtype
    obtain ⟨v, hv⟩ := (G.induce (U : Set V)).exists_minimal_degree_vertex
    refine ⟨v.val, v.property, ?_⟩
    have hdeg := degree_induce_eq_card_filter G (U : Set V) v
    have htofin : (U : Set V).toFinset = U := by ext x; simp
    rw [htofin] at hdeg; omega

private lemma iso_isDegreeCritical_mp {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {k : ℕ} (h : IsDegreeCritical k G) : IsDegreeCritical k H := by
  refine ⟨by rw [← e.card_edgeFinset_eq, ← Fintype.card_congr e.toEquiv]; exact h.1, ?_⟩
  intro U hne hproper
  let U' : Finset V := U.map e.symm.toEquiv.toEmbedding
  have hne' : U'.Nonempty := let ⟨w, hw⟩ := hne; ⟨e.symm w, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
  have hproper' : U' ≠ Finset.univ := fun heq ↦ hproper <| Finset.ext fun w ↦ by
    obtain ⟨w', hw'U, hww'⟩ := Finset.mem_map.mp (heq ▸ Finset.mem_univ (e.symm w))
    exact ⟨fun _ ↦ Finset.mem_univ w, fun _ ↦ e.symm.injective hww' ▸ hw'U⟩
  obtain ⟨v, hv, hlt⟩ := h.2 U' hne' hproper'
  obtain ⟨w, hwU, hvw⟩ := Finset.mem_map.mp hv
  have hv_eq : e v = w := by rw [← hvw]; exact e.apply_symm_apply w
  refine ⟨w, hwU, ?_⟩
  have hcard_eq : (U'.filter (G.Adj v)).card = (U.filter (H.Adj w)).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ hx ↦ e.injective hx) ?_
    · intro x hx
      obtain ⟨hxU', hadj⟩ := Finset.mem_filter.mp hx
      obtain ⟨y, hyU, hxy⟩ := Finset.mem_map.mp hxU'
      have hex : e x = y := by rw [← hxy]; exact e.apply_symm_apply y
      exact Finset.mem_filter.mpr ⟨hex ▸ hyU, hv_eq ▸ e.map_rel_iff.mpr hadj⟩
    · intro y hy
      obtain ⟨hyU, hadj⟩ := Finset.mem_filter.mp hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨y, hyU, rfl⟩, ?_⟩,
        e.apply_symm_apply y⟩
      rw [← e.map_rel_iff, hv_eq, e.apply_symm_apply]; exact hadj
  omega

/-- Graph isomorphisms preserve degree `k`-criticality. -/
theorem iso_isDegreeCritical_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) :
    IsDegreeCritical k G ↔ IsDegreeCritical k H :=
  ⟨iso_isDegreeCritical_mp e, iso_isDegreeCritical_mp e.symm⟩

private lemma sum_filter_adj_erase {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (U : Finset V) {w : V} (hw : w ∈ U) :
    (∑ u ∈ U, (U.filter (G.Adj u)).card) =
      (∑ u ∈ U.erase w, ((U.erase w).filter (G.Adj u)).card) +
        2 * (U.filter (G.Adj w)).card := by
  rw [← Finset.add_sum_erase _ _ hw]
  have hterm : ∀ u ∈ U.erase w,
      (U.filter (G.Adj u)).card =
        ((U.erase w).filter (G.Adj u)).card + if G.Adj w u then 1 else 0 := fun u _ ↦ by
    by_cases hadj : G.Adj w u
    · have hEq : U.filter (G.Adj u) = insert w ((U.erase w).filter (G.Adj u)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun ⟨hxU, hux⟩ ↦ if hxw : x = w then Or.inl hxw else Or.inr ⟨⟨hxw, hxU⟩, hux⟩, ?_⟩
        rintro (rfl | ⟨⟨_, hxU⟩, hux⟩)
        · exact ⟨hw, hadj.symm⟩
        · exact ⟨hxU, hux⟩
      rw [hEq, Finset.card_insert_of_notMem (by simp)]; simp [hadj]
    · have hEq : U.filter (G.Adj u) = (U.erase w).filter (G.Adj u) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hxU, hux⟩ ↦ ⟨⟨fun hxw ↦ hadj (hxw ▸ hux.symm), hxU⟩, hux⟩,
          fun ⟨⟨_, hxU⟩, hux⟩ ↦ ⟨hxU, hux⟩⟩
      rw [hEq]; simp [hadj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum_ite :
      (∑ u ∈ U.erase w, if G.Adj w u then 1 else 0) = (U.filter (G.Adj w)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, huU⟩, hadj⟩ ↦ ⟨huU, hadj⟩, fun ⟨huU, hadj⟩ ↦ ⟨⟨hadj.ne.symm, huU⟩, hadj⟩⟩
  rw [hsum_ite]; omega

private lemma sum_filter_adj_le {G : SimpleGraph V} [DecidableRel G.Adj] (U : Finset V) :
    (∑ u ∈ U, (U.filter (G.Adj u)).card) ≤ U.card * (U.card - 1) := by
  classical
  calc (∑ u ∈ U, (U.filter (G.Adj u)).card)
      ≤ ∑ _u ∈ U, (U.card - 1) := Finset.sum_le_sum fun u hu ↦ by
        have hsub : U.filter (G.Adj u) ⊆ U.erase u := fun x hx ↦ by
          obtain ⟨hxU, hux⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨hux.ne.symm, hxU⟩
        simpa [Finset.card_erase_of_mem hu] using Finset.card_le_card hsub
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd

private lemma sum_filter_adj_univ {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    (∑ u : V, (Finset.univ.filter (G.Adj u)).card) = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp

/-- Every vertex of a degree `k`-critical graph with `1 ≤ k` and `k + 1 ≤ |V|` has degree at
least `k`. -/
theorem IsDegreeCritical.le_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hcard : k + 1 ≤ Fintype.card V)
    (h : IsDegreeCritical k G) (v : V) : k ≤ G.degree v := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨hedge, hsub⟩ := (isDegreeCritical_def k G).mp h
  have hpeel : ∀ d : ℕ, ∀ U : Finset V,
      U.card = k + d → U ≠ Finset.univ →
      2 * (k - 1) * U.card + 2 ≤
        (∑ u ∈ U, (U.filter (G.Adj u)).card) + k * (k - 1) → False := by
    intro d; induction d with
    | zero =>
      intro U hU _ hinv
      have hle := sum_filter_adj_le (G := G) U; rw [hU, add_zero] at hle hinv
      have hmul : 2 * (k - 1) * k = 2 * (k * (k - 1)) := by ring
      omega
    | succ d ih =>
      intro U hU hUprop hinv
      obtain ⟨w, hwU, hdw⟩ := hsub U (Finset.card_pos.mp (by omega)) hUprop
      have herase := sum_filter_adj_erase (G := G) U hwU
      have hcard' : (U.erase w).card = k + d := by rw [Finset.card_erase_of_mem hwU]; omega
      have hmul : 2 * (k - 1) * U.card = 2 * (k - 1) * (U.erase w).card + 2 * (k - 1) := by
        rw [hU, hcard']; ring
      exact ih (U.erase w) hcard' (fun heq ↦ (Finset.mem_erase.mp (heq ▸ Finset.mem_univ w)).1 rfl)
        (by omega)
  set U₀ : Finset V := Finset.univ.erase v
  have hU₀_card : U₀.card = k + (Fintype.card V - 1 - k) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
  have hdeg_v : (Finset.univ.filter (G.Adj v)).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  have herase_v : 2 * G.edgeFinset.card =
      (∑ u ∈ U₀, (U₀.filter (G.Adj u)).card) + 2 * G.degree v := by
    simpa [U₀, sum_filter_adj_univ, hdeg_v] using
      sum_filter_adj_erase (G := G) Finset.univ (Finset.mem_univ v)
  have hchoose := two_mul_choose_two k
  have hmul : 2 * ((k - 1) * Fintype.card V) = 2 * (k - 1) * U₀.card + 2 * (k - 1) := by
    rw [show Fintype.card V = U₀.card + 1 by omega]; ring
  exact hpeel (Fintype.card V - 1 - k) U₀ hU₀_card
    (fun heq ↦ (Finset.mem_erase.mp (heq ▸ Finset.mem_univ v)).1 rfl) (by omega)

end DegreeCritical

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- For every `k ≥ 3`, the complete graph on `k + 1` vertices is degree `k`-critical. -/
theorem isDegreeCritical_completeGraph {k : ℕ} (hk : 3 ≤ k) :
    IsDegreeCritical k (⊤ : SimpleGraph (Fin (k + 1))) := by
  refine ⟨?_, ?_⟩
  · rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hsucc : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have htwo : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have hmul : (m + 1) * (m + 1 - 1) = m * (m + 1) := by simp [mul_comm]
    rw [hmul] at htwo
    have hrhs : (m + 1 - 1) * (m + 1 + 1) + 1 = m * (m + 1) + (m + 1) := by
      simp only [Nat.add_sub_cancel, Nat.mul_add, mul_one]; omega
    omega
  · intro U hne hproper
    have hcard_lt : U.card < k + 1 := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper); simpa using this
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, hv, ?_⟩
    have hsub : U.filter ((⊤ : SimpleGraph (Fin (k + 1))).Adj v) ⊆ U.erase v := fun w hw ↦ by
      obtain ⟨hwU, hadj⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hwU⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at hle
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega

/-- Negative sharpness witness: the edgeless graph on `4` vertices is not degree `3`-critical. -/
theorem not_isDegreeCritical_bot_fin_four :
    ¬ IsDegreeCritical 3 (⊥ : SimpleGraph (Fin 4)) := by
  intro h
  have hedge := h.card_edgeFinset_three
  rw [Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun e ↦ Sym2.ind (fun _ _ ↦ by simp) e)] at hedge
  simp at hedge

end Witnesses

/-! ### 4. Narins–Pokrovskiy–Szabó Cycle-Spectrum Conjectures -/

section Conjectures

/-- **Narins–Pokrovskiy–Szabó cycle-count conjecture** (Narins, Pokrovskiy, and Szabó,
*Combinatorica* 37 (2017), 495–519, Conjecture 6.2): there exists an absolute constant `C : ℝ`
such that every `n`-vertex degree `3`-critical graph contains cycles of at least
`3 * log₂ n - C` distinct lengths. -/
def NarinsPokrovskiySzaboManyCyclesConjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegreeCritical 3 G → 3 * Real.logb 2 (n : ℝ) - C ≤ ((cycleLengths G).card : ℝ)

theorem narinsPokrovskiySzaboManyCyclesConjecture_def :
    NarinsPokrovskiySzaboManyCyclesConjecture =
      (∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsDegreeCritical 3 G → 3 * Real.logb 2 (n : ℝ) - C ≤ ((cycleLengths G).card : ℝ)) := by
  rfl

@[simp, grind =]
theorem narinsPokrovskiySzaboManyCyclesConjecture_iff :
    NarinsPokrovskiySzaboManyCyclesConjecture ↔
      ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsDegreeCritical 3 G → 3 * Real.logb 2 (n : ℝ) - C ≤ ((cycleLengths G).card : ℝ) := by
  rfl

/-- Universe-polymorphic specialization of `NarinsPokrovskiySzaboManyCyclesConjecture` to
arbitrary finite vertex types `V`. -/
theorem NarinsPokrovskiySzaboManyCyclesConjecture.exists_const_forall
    (h : NarinsPokrovskiySzaboManyCyclesConjecture) :
    ∃ C : ℝ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsDegreeCritical 3 G →
      3 * Real.logb 2 (Fintype.card V : ℝ) - C ≤ ((cycleLengths G).card : ℝ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun {V} _ G _ hG ↦ ?_⟩
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
  have he : G ≃g H := Iso.map eV G
  have hH : IsDegreeCritical 3 H := (iso_isDegreeCritical_iff he 3).mp hG
  have hlen : cycleLengths G = cycleLengths H := iso_cycleLengths_eq he
  rw [hlen]
  exact hC (Fintype.card V) H hH

/-- **Narins–Pokrovskiy–Szabó consecutive even-cycles problem** (Narins, Pokrovskiy, and Szabó,
*Combinatorica* 37 (2017), 495–519, Problem 6.1): existence of a function `C : ℕ → ℕ` tending to
infinity such that every `n`-vertex degree `3`-critical graph (`4 ≤ n`) contains cycles of all
even lengths `4, 6, 8, ..., 2 * C(n)`. -/
def NarinsPokrovskiySzaboEvenCyclesConjecture : Prop :=
  ∃ C : ℕ → ℕ, Filter.Tendsto C Filter.atTop Filter.atTop ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      4 ≤ n → IsDegreeCritical 3 G →
      ∀ m : ℕ, 2 ≤ m → m ≤ C n → 2 * m ∈ cycleLengths G

theorem narinsPokrovskiySzaboEvenCyclesConjecture_def :
    NarinsPokrovskiySzaboEvenCyclesConjecture =
      (∃ C : ℕ → ℕ, Filter.Tendsto C Filter.atTop Filter.atTop ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          4 ≤ n → IsDegreeCritical 3 G →
          ∀ m : ℕ, 2 ≤ m → m ≤ C n → 2 * m ∈ cycleLengths G) := by
  rfl

@[simp, grind =]
theorem narinsPokrovskiySzaboEvenCyclesConjecture_iff :
    NarinsPokrovskiySzaboEvenCyclesConjecture ↔
      ∃ C : ℕ → ℕ, Filter.Tendsto C Filter.atTop Filter.atTop ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          4 ≤ n → IsDegreeCritical 3 G →
          ∀ m : ℕ, 2 ≤ m → m ≤ C n → 2 * m ∈ cycleLengths G := by
  rfl

/-- Universe-polymorphic specialization of `NarinsPokrovskiySzaboEvenCyclesConjecture` to
arbitrary finite vertex types `V` (removing the `4 ≤ |V|` guard by setting the threshold to `0`
on graphs of order less than `4`). -/
theorem NarinsPokrovskiySzaboEvenCyclesConjecture.exists_tendsto_forall
    (h : NarinsPokrovskiySzaboEvenCyclesConjecture) :
    ∃ C : ℕ → ℕ, Filter.Tendsto C Filter.atTop Filter.atTop ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsDegreeCritical 3 G →
        ∀ m : ℕ, 2 ≤ m → m ≤ C (Fintype.card V) → 2 * m ∈ cycleLengths G := by
  obtain ⟨C, hClim, hC⟩ := h
  let C' : ℕ → ℕ := fun n ↦ if n < 4 then 0 else C n
  have hC'lim : Filter.Tendsto C' Filter.atTop Filter.atTop := by
    refine hClim.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨4, fun n hn ↦ by simp [C', Nat.not_lt.mpr hn]⟩
  refine ⟨C', hC'lim, fun {V} _ G _ hG m hm2 hmle ↦ ?_⟩
  by_cases hlt : Fintype.card V < 4
  · simp [C', hlt] at hmle; omega
  · classical
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let H : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
    have he : G ≃g H := Iso.map eV G
    rw [iso_cycleLengths_eq he]
    simp only [C', hlt, ↓reduceIte] at hmle
    exact hC (Fintype.card V) H (Nat.le_of_not_lt hlt)
      ((iso_isDegreeCritical_iff he 3).mp hG) m hm2 hmle

end Conjectures

end SimpleGraph
