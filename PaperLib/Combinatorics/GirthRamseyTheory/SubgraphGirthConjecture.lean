module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth

/-!
# The Erdős–Hajnal High-Chromatic High-Girth Subgraph Conjecture

This module formulates the single-girth subgraph chromatic threshold property and the canonical
open **Erdős–Hajnal high-chromatic high-girth subgraph conjecture** (Erdős, 1969), and proves in
standard Lean axioms its foundational equivalences, universe-polymorphic transfer theorems,
pointwise-least threshold existence and lower bounds, downward monotonicity in target girth, and
unconditional low-girth (`g ≤ 3`) and low-chromatic (`k ≤ 2`) base cases:

1. **Subgraph girth–chromatic property and Erdős–Hajnal conjecture**:
   `SimpleGraph.HasSubgraphGirthChromaticProperty` states at a fixed target girth `g : ℕ` (over
   `Type 0` finite vertex types so the predicate stays universe-monomorphic) that every chromatic
   demand `k : ℕ` admits a threshold `N : ℕ` forcing a subgraph `H : G.Subgraph` with
   `(k : ℕ∞) ≤ H.coe.chromaticNumber` and `(g : ℕ∞) ≤ H.coe.egirth` in every finite simple graph
   `G` with `(N : ℕ∞) ≤ G.chromaticNumber`. `SimpleGraph.ErdosHajnalSubgraphGirthConjecture` asserts
   `HasSubgraphGirthChromaticProperty g` for all `4 ≤ g`.
2. **Spanning-subgraph, finite-girth, and universe-polymorphic equivalences**:
   `SimpleGraph.Subgraph.egirth_spanningCoe` proves `H.spanningCoe.egirth = H.coe.egirth`, yielding
   the exact single-graph and threshold equivalences with spanning subgraphs `H ≤ G`
   (`SimpleGraph.exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le`,
   `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_spanning`), non-acyclic `ℕ`-girth subgraphs
   (`SimpleGraph.hasSubgraphGirthChromaticProperty_iff_not_isAcyclic_girth`), canonical `Fin n`
   hosts (`SimpleGraph.hasSubgraphGirthChromaticProperty_iff_fin`), and arbitrary universes `Type u`
   (`SimpleGraph.HasSubgraphGirthChromaticProperty.forall_fintype`,
   `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_forall_fintype`).
3. **Pointwise-least threshold function, lower bounds, and non-vacuity**:
   `SimpleGraph.HasSubgraphGirthChromaticProperty.exists_least_threshold` and
   `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_exists_least_threshold` characterize the
   property via a pointwise-smallest threshold `f : ℕ → ℕ` satisfying `k ≤ f k` for all `k` (and
   `k + 1 ≤ N` whenever `4 ≤ g` and `3 ≤ k` via
   `SimpleGraph.add_one_le_threshold_of_four_le_of_three_le`), while
   `SimpleGraph.exists_chromaticNumber_ge_and_subgraph_chromaticNumber_ge_egirth_ge` uses Erdős's
   1959 high-girth high-chromatic theorem to witness joint non-vacuity at all `(g, k, N)`.
4. **Antitonicity, unconditional base cases, and conditional corollaries**:
   `SimpleGraph.HasSubgraphGirthChromaticProperty.anti` proves downward monotonicity in `g`,
   `SimpleGraph.hasSubgraphGirthChromaticProperty_of_le_three` proves `g ≤ 3` unconditionally (so
   `SimpleGraph.erdosHajnalSubgraphGirthConjecture_iff_forall` equates `4 ≤ g` with all `g : ℕ`),
   and `SimpleGraph.exists_subgraph_chromaticNumber_ge_and_egirth_ge_of_le_two` handles `k ≤ 2`
   unconditionally at arbitrary target girth `g`.

## Main declarations

- `SimpleGraph.HasSubgraphGirthChromaticProperty`: single-girth subgraph girth–chromatic threshold
  predicate `ℕ → Prop`.
- `SimpleGraph.ErdosHajnalSubgraphGirthConjecture`: canonical open conjecture `Prop` asserting
  `HasSubgraphGirthChromaticProperty g` for every `g ≥ 4` (Erdős–Hajnal, 1969).
- `SimpleGraph.Subgraph.egirth_spanningCoe`: extended-girth invariance between `H.spanningCoe` and
  `H.coe`.
- `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_spanning`: spanning-subgraph (`H ≤ G`)
  reformulation of `HasSubgraphGirthChromaticProperty`.
- `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_not_isAcyclic_girth`: non-acyclic `ℕ`-girth
  reformulation of `HasSubgraphGirthChromaticProperty`.
- `SimpleGraph.HasSubgraphGirthChromaticProperty.forall_fintype`,
  `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_forall_fintype`: universe-polymorphic transfer
  to `Fintype` vertex types in `Type u`.
- `SimpleGraph.HasSubgraphGirthChromaticProperty.exists_least_threshold`,
  `SimpleGraph.hasSubgraphGirthChromaticProperty_iff_exists_least_threshold`: existence and
  equivalence of the pointwise-least chromatic threshold function `f : ℕ → ℕ` with `k ≤ f k`.
- `SimpleGraph.add_one_le_threshold_of_four_le_of_three_le`: strict lower bound `k + 1 ≤ N` on any
  valid threshold when `4 ≤ g` and `3 ≤ k`.
- `SimpleGraph.HasSubgraphGirthChromaticProperty.anti`: downward monotonicity in target girth `g`.
- `SimpleGraph.hasSubgraphGirthChromaticProperty_of_le_three`,
  `SimpleGraph.least_threshold_eq_self_of_le_three`: unconditional validity for `g ≤ 3` and exact
  identity `f k = k` for any pointwise-least threshold function.
- `SimpleGraph.exists_subgraph_chromaticNumber_ge_and_egirth_ge_of_le_two`: unconditional acyclic
  subgraph witnesses for `k ≤ 2` and arbitrary `g`.
- `SimpleGraph.erdosHajnalSubgraphGirthConjecture_iff_forall`,
  `SimpleGraph.ErdosHajnalSubgraphGirthConjecture.forall_fintype`: full-`ℕ` equivalence and
  universe-polymorphic elimination interface for `ErdosHajnalSubgraphGirthConjecture`.

## References

* Raphael Steiner, *Locally bipartite subgraphs via multicolor Ramsey numbers*, arXiv:2608.02522
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Subgraph Girth–Chromatic Property and Erdős–Hajnal Subgraph Girth Conjecture -/

/-- A target girth `g : ℕ` satisfies the **subgraph girth–chromatic property** if for every
`k : ℕ` there exists `N : ℕ` such that every finite simple graph of chromatic number at least `N`
contains a subgraph of chromatic number at least `k` and extended girth at least `g`. -/
def HasSubgraphGirthChromaticProperty (g : ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (N : ℕ∞) ≤ G.chromaticNumber →
      ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth

/-- Definitional unfolding of `SimpleGraph.HasSubgraphGirthChromaticProperty`. -/
lemma hasSubgraphGirthChromaticProperty_def (g : ℕ) :
    HasSubgraphGirthChromaticProperty g ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        (N : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth :=
  Iff.rfl

/-- **Erdős–Hajnal high-chromatic high-girth subgraph conjecture** (Erdős, *Problems and results
in chromatic graph theory*, Proof Techniques in Graph Theory, Academic Press, 1969, pp. 27–35):
for every integer `g ≥ 4`, for every `k : ℕ` there exists `N : ℕ` such that every finite simple
graph of chromatic number at least `N` contains a subgraph of chromatic number at least `k` and
extended girth at least `g`. -/
def ErdosHajnalSubgraphGirthConjecture : Prop :=
  ∀ g : ℕ, 4 ≤ g → HasSubgraphGirthChromaticProperty g

/-- Definitional unfolding of `SimpleGraph.ErdosHajnalSubgraphGirthConjecture`. -/
lemma erdosHajnalSubgraphGirthConjecture_def :
    ErdosHajnalSubgraphGirthConjecture ↔
      ∀ g : ℕ, 4 ≤ g → HasSubgraphGirthChromaticProperty g :=
  Iff.rfl

/-- Expanded quantifier characterization of `SimpleGraph.ErdosHajnalSubgraphGirthConjecture`. -/
lemma erdosHajnalSubgraphGirthConjecture_iff :
    ErdosHajnalSubgraphGirthConjecture ↔
      ∀ g : ℕ, 4 ≤ g → ∀ k : ℕ, ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        (N : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth :=
  Iff.rfl

/-! ### 2. Spanning-Subgraph, Finite-Girth, and Universe-Polymorphic Equivalences -/

/-- Adding `V \ H.verts` as isolated vertices does not alter extended girth: the spanning coercion
`H.spanningCoe` of any subgraph `H : G.Subgraph` has the same extended girth as `H.coe`. -/
@[simp, grind =]
theorem Subgraph.egirth_spanningCoe {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.spanningCoe.egirth = H.coe.egirth := by
  refine le_antisymm ?_ ?_
  · exact IsContained.egirth_le
      ⟨H.coeEmbeddingSpanningCoe.toHom, H.coeEmbeddingSpanningCoe.injective⟩
  · refine le_egirth.mpr fun a w hw ↦ ?_
    have hs : ∀ x ∈ w.support, x ∈ H.verts := fun x hx ↦ by
      rw [w.mem_support_iff_exists_mem_edges_of_not_nil hw.not_nil] at hx
      obtain ⟨e, he, hxe⟩ := hx
      exact H.mem_verts_of_mem_edge (H.edgeSet_spanningCoe ▸ w.edges_subset_edgeSet he) hxe
    have hcoe : H.spanningCoe.induce H.verts = H.coe := rfl
    let w' : H.coe.Walk ⟨a, hs a w.start_mem_support⟩ ⟨a, hs a w.end_mem_support⟩ :=
      hcoe ▸ w.induce H.verts hs
    have hmap : w'.map H.coeEmbeddingSpanningCoe.toHom = w := w.map_induce hs
    have hcyc : w'.IsCycle :=
      (Walk.isCycle_map_iff_of_injective (f := H.coeEmbeddingSpanningCoe.toHom)
        Subtype.val_injective).mp (hmap.symm ▸ hw)
    have hlen : w'.length = w.length :=
      (w'.length_map H.coeEmbeddingSpanningCoe.toHom).symm.trans
        (congrArg (fun p : H.spanningCoe.Walk a a ↦ p.length) hmap)
    exact hlen ▸ hcyc.egirth_le_length

/-- A simple graph `G` contains a subgraph `H : G.Subgraph` of chromatic number at least `k` and
extended girth at least `g` if and only if it contains a spanning subgraph `H' ≤ G` on the same
vertex type with chromatic number at least `k` and extended girth at least `g`. -/
theorem exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le {V : Type*} (G : SimpleGraph V)
    (k g : ℕ∞) :
    (∃ H : G.Subgraph, k ≤ H.coe.chromaticNumber ∧ g ≤ H.coe.egirth) ↔
      ∃ H' ≤ G, k ≤ H'.chromaticNumber ∧ g ≤ H'.egirth := by
  refine ⟨?_, ?_⟩
  · rintro ⟨H, hχ, hg⟩
    refine ⟨H.spanningCoe, H.spanningCoe_le, ?_, hg.trans_eq H.egirth_spanningCoe.symm⟩
    exact hχ.trans (chromaticNumber_mono_of_hom H.coeEmbeddingSpanningCoe.toHom)
  · rintro ⟨H', hle, hχ, hg⟩
    let φ : H' ≃g (toSubgraph H' hle).coe :=
      { toFun := fun v ↦ ⟨v, Set.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨toSubgraph H' hle, hχ.trans_eq (chromaticNumber_congr φ), hg.trans_eq φ.egirth_eq⟩

/-- Equivalence of `SimpleGraph.HasSubgraphGirthChromaticProperty` with existence of a spanning
subgraph `H ≤ G` satisfying `(k : ℕ∞) ≤ H.chromaticNumber` and `(g : ℕ∞) ≤ H.egirth`. -/
theorem hasSubgraphGirthChromaticProperty_iff_spanning (g : ℕ) :
    HasSubgraphGirthChromaticProperty g ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        (N : ℕ∞) ≤ G.chromaticNumber →
          ∃ H ≤ G, (k : ℕ∞) ≤ H.chromaticNumber ∧ (g : ℕ∞) ≤ H.egirth := by
  simp_rw [hasSubgraphGirthChromaticProperty_def,
    exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le]

/-- Equivalence of `SimpleGraph.HasSubgraphGirthChromaticProperty` with existence of a non-acyclic
subgraph `H : G.Subgraph` whose `ℕ`-valued girth is at least `g`. -/
theorem hasSubgraphGirthChromaticProperty_iff_not_isAcyclic_girth (g : ℕ) :
    HasSubgraphGirthChromaticProperty g ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        (N : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph,
            ¬ H.coe.IsAcyclic ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ g ≤ H.coe.girth := by
  refine ⟨fun hg k ↦ ?_, fun hg k ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hg (max k 3)
    refine ⟨N, fun G hχ ↦ ?_⟩
    obtain ⟨H, hHχ, hHg⟩ := hN G hχ
    have h3 : 3 ≤ H.coe.chromaticNumber :=
      (by exact_mod_cast le_max_right k 3 : (3 : ℕ∞) ≤ (max k 3 : ℕ)).trans hHχ
    exact ⟨H, not_isAcyclic_of_three_le_chromaticNumber h3,
      (Nat.cast_le.mpr (le_max_left k 3)).trans hHχ,
      le_girth_of_le_egirth_of_three_le_chromaticNumber hHg h3⟩
  · obtain ⟨N, hN⟩ := hg k
    refine ⟨N, fun G hχ ↦ ?_⟩
    obtain ⟨H, hacyc, hHχ, hHg⟩ := hN G hχ
    exact ⟨H, hHχ,
      (Nat.cast_le.mpr hHg).trans_eq (egirth_eq_coe_girth_of_not_isAcyclic hacyc).symm⟩

private lemma exists_le_chromaticNumber_ge_and_egirth_ge_of_equiv {V W : Type*} (e : V ≃ W)
    {G : SimpleGraph V} {k g : ℕ∞}
    (h : ∃ H₀ ≤ G.comap e.symm, k ≤ H₀.chromaticNumber ∧ g ≤ H₀.egirth) :
    ∃ H ≤ G, k ≤ H.chromaticNumber ∧ g ≤ H.egirth := by
  obtain ⟨H₀, hle, hχ, hg⟩ := h
  let ψ : H₀.comap e ≃g H₀ := Iso.comap e H₀
  refine ⟨H₀.comap e, fun u v hadj ↦ ?_, hχ.trans_eq (chromaticNumber_congr ψ).symm,
    hg.trans_eq ψ.egirth_eq.symm⟩
  simpa using hle hadj

/-- Equivalence of `SimpleGraph.HasSubgraphGirthChromaticProperty` with quantifying solely over
canonical finite vertex sets `Fin n`. -/
theorem hasSubgraphGirthChromaticProperty_iff_fin (g : ℕ) :
    HasSubgraphGirthChromaticProperty g ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (N : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth := by
  simp_rw [hasSubgraphGirthChromaticProperty_iff_spanning,
    exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le]
  refine forall_congr' fun k ↦ exists_congr fun N ↦ ⟨fun h n G hχ ↦ h G hχ, fun h V _ G hχ ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G.comap e.symm ≃g G := Iso.comap e.symm G
  exact exists_le_chromaticNumber_ge_and_egirth_ge_of_equiv e
    (h (Fintype.card V) (G.comap e.symm) (hχ.trans_eq (chromaticNumber_congr φ).symm))

/-- Universe-polymorphic elimination of `SimpleGraph.HasSubgraphGirthChromaticProperty`: for any
universe `u` and chromatic target `k : ℕ`, the threshold `N : ℕ` applies to every finite simple
graph `G : SimpleGraph V` with `V : Type u`. -/
theorem HasSubgraphGirthChromaticProperty.forall_fintype.{u} {g : ℕ}
    (hg : HasSubgraphGirthChromaticProperty g) (k : ℕ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth := by
  obtain ⟨N, hN⟩ := (hasSubgraphGirthChromaticProperty_iff_fin g).mp hg k
  refine ⟨N, fun {V} _ G hχ ↦ ?_⟩
  rw [exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hfin := hN (Fintype.card V) (G.comap e.symm) (hχ.trans_eq (chromaticNumber_congr φ).symm)
  rw [exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le] at hfin
  exact exists_le_chromaticNumber_ge_and_egirth_ge_of_equiv e hfin

/-- Universe-polymorphic characterization of `SimpleGraph.HasSubgraphGirthChromaticProperty` over
finite vertex types in an arbitrary universe `Type u`. -/
theorem hasSubgraphGirthChromaticProperty_iff_forall_fintype.{u} (g : ℕ) :
    HasSubgraphGirthChromaticProperty g ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (N : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth := by
  refine ⟨fun hg k ↦ hg.forall_fintype k, fun h ↦ ?_⟩
  rw [hasSubgraphGirthChromaticProperty_iff_fin]
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n G hχ ↦ ?_⟩
  rw [exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le]
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  let φ : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hulift := hN (G.comap e.symm) (hχ.trans_eq (chromaticNumber_congr φ).symm)
  rw [exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le] at hulift
  exact exists_le_chromaticNumber_ge_and_egirth_ge_of_equiv e hulift

/-! ### 3. Pointwise-Least Threshold Function, Lower Bounds, and Non-Vacuity -/

/-- Joint non-vacuity of the premise and conclusion in `HasSubgraphGirthChromaticProperty`: for all
`g k N : ℕ`, Erdős's high-girth high-chromatic theorem supplies a finite simple graph
`G : SimpleGraph (Fin n)` satisfying `(N : ℕ∞) ≤ G.chromaticNumber` and containing a subgraph of
chromatic number at least `k` and extended girth at least `g`. -/
theorem exists_chromaticNumber_ge_and_subgraph_chromaticNumber_ge_egirth_ge (g k N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (N : ℕ∞) ≤ G.chromaticNumber ∧
      ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth := by
  obtain ⟨n, G, hg, hχ⟩ := exists_egirth_ge_and_chromaticNumber_ge g (max N k)
  refine ⟨n, G, (Nat.cast_le.mpr (le_max_left N k)).trans hχ, ⊤, ?_, ?_⟩
  · exact ((Nat.cast_le.mpr (le_max_right N k)).trans hχ).trans_eq
      (chromaticNumber_congr Subgraph.topIso).symm
  · exact hg.trans_eq Subgraph.topIso.egirth_eq.symm

/-- Every valid threshold `N : ℕ` forcing a subgraph of chromatic number at least `k` and extended
girth at least `g` satisfies `k ≤ N`, witnessed on the complete graph `⊤ : SimpleGraph (Fin N)`. -/
theorem le_threshold_of_forall_subgraph_chromaticNumber_ge_and_egirth_ge {g k N : ℕ}
    (hN : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) :
    k ≤ N := by
  have htop : (N : ℕ∞) ≤ (⊤ : SimpleGraph (Fin N)).chromaticNumber := by
    simp
  obtain ⟨H, hχ, -⟩ := hN (⊤ : SimpleGraph (Fin N)) htop
  have hle : (k : ℕ∞) ≤ (N : ℕ∞) := calc
    (k : ℕ∞) ≤ H.coe.chromaticNumber := hχ
    _ ≤ H.spanningCoe.chromaticNumber := chromaticNumber_mono_of_hom H.coeEmbeddingSpanningCoe.toHom
    _ ≤ (⊤ : SimpleGraph (Fin N)).chromaticNumber := chromaticNumber_mono _ H.spanningCoe_le
    _ = (N : ℕ∞) := by simp
  exact Nat.cast_le.mp hle

/-- When `4 ≤ g` and `3 ≤ k`, every valid threshold `N : ℕ` must satisfy `k + 1 ≤ N`: on
`⊤ : SimpleGraph (Fin k)`, the only subgraph of chromatic number at least `k` is the full clique
`⊤`, whose extended girth is `3 < 4 ≤ g`. -/
theorem add_one_le_threshold_of_four_le_of_three_le {g k N : ℕ} (hg : 4 ≤ g) (hk : 3 ≤ k)
    (hN : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) :
    k + 1 ≤ N := by
  by_contra hlt
  have hNk : N ≤ k := by omega
  have htop : (N : ℕ∞) ≤ (⊤ : SimpleGraph (Fin k)).chromaticNumber := by
    simpa using (Nat.cast_le.mpr hNk : (N : ℕ∞) ≤ (k : ℕ∞))
  obtain ⟨H', -, hH'χ, hH'g⟩ :=
    (exists_subgraph_chromaticNumber_ge_and_egirth_ge_iff_le _ _ _).mp
      (hN (⊤ : SimpleGraph (Fin k)) htop)
  have hχeq : H'.chromaticNumber = Fintype.card (Fin k) := by
    refine le_antisymm H'.chromaticNumber_le_card ?_
    simpa using hH'χ
  have hH'top : H' = (⊤ : SimpleGraph (Fin k)) := eq_top_of_chromaticNumber_eq_card hχeq
  have heg3 : H'.egirth = 3 := by
    rw [hH'top]
    exact egirth_top (by simpa using (Nat.cast_le.mpr hk : (3 : ℕ∞) ≤ (k : ℕ∞)))
  have h4le3 : (4 : ℕ∞) ≤ 3 :=
    (Nat.cast_le.mpr hg).trans (hH'g.trans_eq heg3)
  exact absurd (Nat.cast_le.mp h4le3) (by decide)

/-- If `g` satisfies `SimpleGraph.HasSubgraphGirthChromaticProperty`, there exists a
pointwise-least threshold function `f : ℕ → ℕ` witnessing the property and satisfying `k ≤ f k` for
every `k : ℕ`. -/
theorem HasSubgraphGirthChromaticProperty.exists_least_threshold {g : ℕ}
    (hg : HasSubgraphGirthChromaticProperty g) :
    ∃ f : ℕ → ℕ,
      (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
        (f k : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) ∧
      (∀ h : ℕ → ℕ,
        (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
          (h k : ℕ∞) ≤ G.chromaticNumber →
            ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) →
        ∀ k : ℕ, f k ≤ h k) ∧
      ∀ k : ℕ, k ≤ f k := by
  let S : ℕ → Set ℕ := fun k ↦
    {N : ℕ | ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth}
  have hmem : ∀ k : ℕ, sInf (S k) ∈ S k := fun k ↦ by
    obtain ⟨N, hN⟩ := hg k
    exact Nat.sInf_mem (s := S k) ⟨N, hN⟩
  refine ⟨fun k ↦ sInf (S k), fun k {V} _ G hχ ↦ hmem k G hχ, fun h hh k ↦ Nat.sInf_le (hh k),
    fun k ↦ le_threshold_of_forall_subgraph_chromaticNumber_ge_and_egirth_ge (hmem k)⟩

/-- Equivalence of `SimpleGraph.HasSubgraphGirthChromaticProperty` with existence of a
pointwise-least threshold function `f : ℕ → ℕ` satisfying `k ≤ f k` for every `k : ℕ`. -/
theorem hasSubgraphGirthChromaticProperty_iff_exists_least_threshold (g : ℕ) :
    HasSubgraphGirthChromaticProperty g ↔
      ∃ f : ℕ → ℕ,
        (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
          (f k : ℕ∞) ≤ G.chromaticNumber →
            ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) ∧
        (∀ h : ℕ → ℕ,
          (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
            (h k : ℕ∞) ≤ G.chromaticNumber →
              ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) →
          ∀ k : ℕ, f k ≤ h k) ∧
        ∀ k : ℕ, k ≤ f k :=
  ⟨HasSubgraphGirthChromaticProperty.exists_least_threshold,
    fun ⟨f, hf, _, _⟩ k ↦ ⟨f k, hf k⟩⟩

/-! ### 4. Antitonicity, Unconditional Base Cases, and Conditional Corollaries -/

/-- Downward monotonicity of `SimpleGraph.HasSubgraphGirthChromaticProperty` in the target girth:
if `g₁ ≤ g₂`, the property at `g₂` implies the property at `g₁`. -/
theorem HasSubgraphGirthChromaticProperty.anti {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂)
    (hg₂ : HasSubgraphGirthChromaticProperty g₂) :
    HasSubgraphGirthChromaticProperty g₁ := by
  intro k
  obtain ⟨N, hN⟩ := hg₂ k
  refine ⟨N, fun G hχ ↦ ?_⟩
  obtain ⟨H, hHχ, hHg⟩ := hN G hχ
  exact ⟨H, hHχ, (Nat.cast_le.mpr hle).trans hHg⟩

/-- Unconditional validity of `SimpleGraph.HasSubgraphGirthChromaticProperty` for every `g ≤ 3`:
taking `N = k` and `H = ⊤` works for every graph since `3 ≤ G.egirth` holds universally. -/
theorem hasSubgraphGirthChromaticProperty_of_le_three {g : ℕ} (hg : g ≤ 3) :
    HasSubgraphGirthChromaticProperty g := fun k ↦
  ⟨k, fun G hχ ↦ ⟨⊤, hχ.trans_eq (chromaticNumber_congr Subgraph.topIso).symm,
    (by exact_mod_cast hg : (g : ℕ∞) ≤ 3).trans three_le_egirth⟩⟩

@[simp]
theorem hasSubgraphGirthChromaticProperty_zero : HasSubgraphGirthChromaticProperty 0 :=
  hasSubgraphGirthChromaticProperty_of_le_three (by decide)

@[simp]
theorem hasSubgraphGirthChromaticProperty_one : HasSubgraphGirthChromaticProperty 1 :=
  hasSubgraphGirthChromaticProperty_of_le_three (by decide)

@[simp]
theorem hasSubgraphGirthChromaticProperty_two : HasSubgraphGirthChromaticProperty 2 :=
  hasSubgraphGirthChromaticProperty_of_le_three (by decide)

@[simp]
theorem hasSubgraphGirthChromaticProperty_three : HasSubgraphGirthChromaticProperty 3 :=
  hasSubgraphGirthChromaticProperty_of_le_three le_rfl

/-- When `g ≤ 3`, every pointwise-least threshold function `f : ℕ → ℕ` witnessing
`SimpleGraph.HasSubgraphGirthChromaticProperty g` satisfies `f k = k` for all `k : ℕ`. -/
theorem least_threshold_eq_self_of_le_three {g : ℕ} (hg : g ≤ 3) {f : ℕ → ℕ}
    (hf : ∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
      (f k : ℕ∞) ≤ G.chromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth)
    (hf_min : ∀ h : ℕ → ℕ,
      (∀ (k : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
        (h k : ℕ∞) ≤ G.chromaticNumber →
          ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth) →
      ∀ k : ℕ, f k ≤ h k)
    (k : ℕ) :
    f k = k := by
  refine le_antisymm ?_
    (le_threshold_of_forall_subgraph_chromaticNumber_ge_and_egirth_ge (hf k))
  refine hf_min (fun m ↦ m) ?_ k
  intro _ _ _ _ hχ
  exact ⟨⊤, hχ.trans_eq (chromaticNumber_congr Subgraph.topIso).symm,
    (by exact_mod_cast hg : (g : ℕ∞) ≤ 3).trans three_le_egirth⟩

/-- For every target girth `g : ℕ`, every `k ≤ 2`, and every simple graph `G` with
`(k : ℕ∞) ≤ G.chromaticNumber`, `G` contains an acyclic subgraph `H : G.Subgraph` (hence of
infinite extended girth `(g : ℕ∞) ≤ H.coe.egirth`) satisfying `(k : ℕ∞) ≤ H.coe.chromaticNumber`. -/
theorem exists_subgraph_chromaticNumber_ge_and_egirth_ge_of_le_two {V : Type*} (G : SimpleGraph V)
    (g : ℕ) {k : ℕ} (hk : k ≤ 2) (hχ : (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ H : G.Subgraph, H.coe.IsAcyclic ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber ∧
      (g : ℕ∞) ≤ H.coe.egirth := by
  rcases k with _ | _ | _
  · exact ⟨⊥, isAcyclic_bot, zero_le, isAcyclic_bot.egirth_eq_top ▸ le_top⟩
  · have hne : Nonempty V := by
      rw [← not_isEmpty_iff]
      intro hempty
      rw [chromaticNumber_eq_zero_of_isEmpty] at hχ
      exact absurd hχ (by decide)
    obtain ⟨v⟩ := hne
    have hbot : (G.singletonSubgraph v).coe = ⊥ := Subsingleton.elim _ _
    have hacyc : (G.singletonSubgraph v).coe.IsAcyclic := hbot ▸ isAcyclic_bot
    refine ⟨G.singletonSubgraph v, hacyc, ?_, hacyc.egirth_eq_top ▸ le_top⟩
    rw [hbot, chromaticNumber_bot]
    simp
  · obtain (_ | _) := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)
    have hne_bot : G ≠ ⊥ := two_le_chromaticNumber_iff_ne_bot.mp hχ
    obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hne_bot
    let H : G.Subgraph := G.subgraphOfAdj hadj
    have hacyc : H.coe.IsAcyclic := by
      classical
      intro a w hw
      let f : H.verts → Fin 2 := fun x ↦ if x.val = u then 0 else 1
      have hf : Function.Injective f := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        simp only [H, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        apply Subtype.ext
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exact hxu.trans hyu.symm
        · simp [f, hxu, hyu] at hxy
        · simp [f, hxu, hyu] at hxy
        · exact (hx.resolve_left hxu).trans (hy.resolve_left hyu).symm
      have hnodup : (w.support.tail.map f).Nodup := hw.support_nodup.map hf
      have hcard : (w.support.tail.map f).length ≤ Fintype.card (Fin 2) := hnodup.length_le_card
      have hlen : 3 ≤ w.length := hw.three_le_length
      have htail : w.support.tail.length = w.length := by simp
      rw [List.length_map, htail, Fintype.card_fin] at hcard
      omega
    refine ⟨H, hacyc, two_le_chromaticNumber_of_adj (subgraphOfAdj_adj_self hadj).coe,
      hacyc.egirth_eq_top ▸ le_top⟩

/-- Combining `g ≤ 3` with `g ≥ 4` shows that `ErdosHajnalSubgraphGirthConjecture` holds if and
only if `HasSubgraphGirthChromaticProperty g` holds for every `g : ℕ`. -/
theorem erdosHajnalSubgraphGirthConjecture_iff_forall :
    ErdosHajnalSubgraphGirthConjecture ↔ ∀ g : ℕ, HasSubgraphGirthChromaticProperty g := by
  refine ⟨fun h g ↦ ?_, fun h g _ ↦ h g⟩
  by_cases hg : 4 ≤ g
  · exact h g hg
  · exact hasSubgraphGirthChromaticProperty_of_le_three (by omega)

/-- Under `ErdosHajnalSubgraphGirthConjecture`, every target girth `g : ℕ` satisfies
`HasSubgraphGirthChromaticProperty g`. -/
theorem ErdosHajnalSubgraphGirthConjecture.hasSubgraphGirthChromaticProperty
    (h : ErdosHajnalSubgraphGirthConjecture) (g : ℕ) :
    HasSubgraphGirthChromaticProperty g :=
  erdosHajnalSubgraphGirthConjecture_iff_forall.mp h g

/-- Universe-polymorphic elimination interface for `ErdosHajnalSubgraphGirthConjecture` at any
`g k : ℕ` over finite simple graphs in `Type u`. -/
theorem ErdosHajnalSubgraphGirthConjecture.forall_fintype.{u}
    (h : ErdosHajnalSubgraphGirthConjecture) (g k : ℕ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (N : ℕ∞) ≤ G.chromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ H.coe.chromaticNumber ∧ (g : ℕ∞) ≤ H.coe.egirth :=
  (h.hasSubgraphGirthChromaticProperty g).forall_fintype k

end SimpleGraph

end
