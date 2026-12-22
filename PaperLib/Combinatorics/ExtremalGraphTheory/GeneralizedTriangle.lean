module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Positivity

/-!
# Generalized Triangles, Cancellative 3-Graphs, and the Keevash–Mubayi Degree Bound

This module develops foundational extremal 3-uniform hypergraph theory around the generalized
triangle `F_5 = {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}`, cancellative 3-graphs, the balanced complete
tripartite 3-graph, the Keevash–Mubayi structural degree lemma for `F_5`-free 3-graphs, and the
resulting asymptotic `2 / 9` Turán density upper bound:

1. **Canonical 3-graphs and cancellativity**: `generalizedTriangle` (`F_5`), `tetrahedron3`
   (`K_4^3`), `tetrahedronMinus3` (`K_4^{3-}`), `IsCancellative`, `balancedTripartiteCount`
   (`s(n)`), and `balancedTripartite3 n`.
2. **Keevash–Mubayi structural degree lemma**: every nonempty `F_5`-free 3-graph `H` on `n`
   vertices contains a pair-covered subset `S` of size `3`, `5`, or `7` with bounded degree sum.
3. **Asymptotic upper bound**: every `F_5`-free 3-graph on `n` vertices has at most
   `(2 / 9) * n.choose 3 + 25 * n ^ 2` edges.

## Main declarations

- `TauCeti.UniformHypergraph.generalizedTriangle`, `generalizedTriangle_edges_def`,
  `card_generalizedTriangle_edges`, `generalizedTriangle_edges_nonempty`,
  `embeds_generalizedTriangle_iff`, `not_embeds_generalizedTriangle_elim`
- `TauCeti.UniformHypergraph.tetrahedron3`, `tetrahedron3_def`, `card_tetrahedron3_edges`,
  `tetrahedron3_edges_nonempty`, `embeds_tetrahedron3_iff`, `tetrahedronMinus3`,
  `tetrahedronMinus3_edges_def`, `card_tetrahedronMinus3_edges`,
  `tetrahedronMinus3_edges_nonempty`, `embeds_tetrahedronMinus3_iff`
- `TauCeti.UniformHypergraph.IsCancellative`, `isCancellative_def`, `isCancellative_iff`,
  `isCancellative_iff_not_embeds`
- `TauCeti.UniformHypergraph.balancedTripartiteCount`, `balancedTripartiteCount_def`,
  `balancedTripartite3`, `balancedTripartite3_edges_def`, `mem_balancedTripartite3_edges_iff`,
  `card_edges_balancedTripartite3`, `isCancellative_balancedTripartite3`,
  `not_embeds_generalizedTriangle_balancedTripartite3`,
  `twentyseven_mul_balancedTripartiteCount_le`, `balancedTripartiteCount_real_bounds`,
  `tendsto_balancedTripartiteCount_div_choose`
- `exists_dense_subset_sum_degree_le_of_not_embeds_generalizedTriangle`,
  `card_edges_le_two_ninths_choose_three_add_of_not_embeds_generalizedTriangle`

## References

- P. Keevash and D. Mubayi, *Stability theorems for cancellative hypergraphs*, J. Combin.
  Theory Ser. B **92** (2004), 163–175.
- B. Bollobás, *Three-graphs without two triples whose symmetric difference is contained in a
  third*, Discrete Math. **8** (1974), 21–24.
-/

public section

open Finset Filter
open scoped symmDiff Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Canonical 3-Graphs and Cancellativity -/

private lemma triple_swap12 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {b, a, c} := by ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap23 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {a, c, b} := by ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, a, b} := by ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma pair_union_singleton {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b} : Finset V) ∪ {c} = {a, b, c} := by
  ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto

private lemma vec4_inj {V : Type*} {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> dsimp at h <;>
    first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

private lemma eq_triple_of_mem {V : Type*} [DecidableEq V] {A : Finset V} (hcard : #A = 3)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) : A = {a, b, c} := by
  refine (eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hcard, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

private lemma third_of_triple {V : Type*} [DecidableEq V] {A : Finset V} (hcard : #A = 3)
    {a b : V} (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ c ∈ A, a ≠ c ∧ b ≠ c ∧ A = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ A := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hsub, hcard, card_pair hab] : #(A \ {a, b}) = 1)
  rcases mem_sdiff.mp (hc_eq.symm ▸ mem_singleton_self c) with ⟨hcA, hc_not⟩
  exact ⟨c, hcA, fun h ↦ hc_not (h ▸ by simp), fun h ↦ hc_not (h ▸ by simp),
    eq_triple_of_mem hcard hab (fun h ↦ hc_not (h ▸ by simp)) (fun h ↦ hc_not (h ▸ by simp))
      ha hb hcA⟩

private lemma light_edge_decomp {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {S f : Finset V} (hfH : f ∈ H.edges) (h1 : #(f ∩ S) = 1) :
    ∃ p q r : V, p ≠ q ∧ p ∉ S ∧ q ∉ S ∧ r ∈ S ∧ f \ S = {p, q} ∧ f ∩ S = {r} ∧
      f = {p, q, r} := by
  obtain ⟨p, q, hpq, hpq_eq⟩ := card_eq_two.mp (by
    have := card_sdiff_add_card_inter f S; have := H.edge_card f hfH; omega : #(f \ S) = 2)
  obtain ⟨r, hr_eq⟩ := card_eq_one.mp h1
  refine ⟨p, q, r, hpq, (mem_sdiff.mp (hpq_eq.symm ▸ by simp : p ∈ f \ S)).2,
    (mem_sdiff.mp (hpq_eq.symm ▸ by simp : q ∈ f \ S)).2,
    (mem_inter.mp (hr_eq.symm ▸ mem_singleton_self r)).2, hpq_eq, hr_eq, ?_⟩
  rw [← sdiff_union_inter f S, hpq_eq, hr_eq, pair_union_singleton]

private lemma two_triples_of_symmDiff_le_three {V : Type*} [DecidableEq V] {A B : Finset V}
    (hA : #A = 3) (hB : #B = 3) (hne : A ≠ B) (hsub : #(A ∆ B) ≤ 3) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      A = {a, b, c} ∧ B = {a, b, d} ∧ c ∈ A ∆ B ∧ d ∈ A ∆ B := by
  have hcard_inter : #(A ∩ B) = 2 := by
    have h1 : #(A ∆ B) = #(A \ B) + #(B \ A) := by
      rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have h2 := card_sdiff_add_card_inter A B
    have h3 := card_sdiff_add_card_inter B A; rw [inter_comm] at h3
    have hlt : #(A ∩ B) < 3 := by
      by_contra hge
      exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    omega
  obtain ⟨a, b, hab, hAB_eq⟩ := card_eq_two.mp hcard_inter
  have haAB : a ∈ A ∩ B := hAB_eq.symm ▸ by simp
  have hbAB : b ∈ A ∩ B := hAB_eq.symm ▸ by simp
  obtain ⟨c, hcA, hac, hbc, hA_eq⟩ :=
    third_of_triple hA hab (mem_inter.mp haAB).1 (mem_inter.mp hbAB).1
  obtain ⟨d, hdB, had, hbd, hB_eq⟩ :=
    third_of_triple hB hab (mem_inter.mp haAB).2 (mem_inter.mp hbAB).2
  have hcd : c ≠ d := fun h ↦ hne (hA_eq.trans (h ▸ hB_eq.symm))
  have hc_notB : c ∉ B := fun hcB ↦ by rw [hB_eq] at hcB; simp [hac.symm, hbc.symm, hcd] at hcB
  have hd_notA : d ∉ A := fun hdA ↦ by
    rw [hA_eq] at hdA; simp [had.symm, hbd.symm, hcd.symm] at hdA
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hA_eq, hB_eq,
    mem_symmDiff.mpr (Or.inl ⟨hcA, hc_notB⟩), mem_symmDiff.mpr (Or.inr ⟨hdB, hd_notA⟩)⟩

/-- The **generalized triangle** `F_5` on `Fin 5`, with hyperedges
`{{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}`. -/
def generalizedTriangle : UniformHypergraph 3 (Fin 5) where
  edges := {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> decide

/-- Definitional unfolding of the hyperedge set of `generalizedTriangle`. -/
lemma generalizedTriangle_edges_def :
    generalizedTriangle.edges = {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}} := by rfl

/-- The generalized triangle `F_5` has exactly `3` hyperedges. -/
@[simp] lemma card_generalizedTriangle_edges : #generalizedTriangle.edges = 3 := by
  rw [generalizedTriangle_edges_def]; decide

/-- The generalized triangle `F_5` has nonempty edge set. -/
lemma generalizedTriangle_edges_nonempty : generalizedTriangle.edges.Nonempty := by
  rw [generalizedTriangle_edges_def]; exact ⟨{0, 1, 2}, by simp⟩

/-- Explicit vertex-tuple characterization of embeddings of `F_5` into a 3-uniform hypergraph `H`.
-/
theorem embeds_generalizedTriangle_iff {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    generalizedTriangle.Embeds H ↔
      ∃ a b c d e : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
        {a, b, c} ∈ H.edges ∧ {a, b, d} ∈ H.edges ∧ {c, d, e} ∈ H.edges := by
  rw [embeds_iff]; refine ⟨fun ⟨f, hf⟩ ↦ ?_, ?_⟩
  · rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have hm {x y z : Fin 5} (h : ({x, y, z} : Finset (Fin 5)) ∈ generalizedTriangle.edges) :
        ({f x, f y, f z} : Finset V) ∈ H.edges := by
      simpa [image_insert, image_singleton] using hhom.image_mem h
    exact ⟨f 0, f 1, f 2, f 3, f 4, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hm (by rw [generalizedTriangle_edges_def]; simp),
      hm (by rw [generalizedTriangle_edges_def]; simp),
      hm (by rw [generalizedTriangle_edges_def]; simp)⟩
  · rintro ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, h1, h2, h3⟩
    let f : Fin 5 → V := ![a, b, c, d, e]
    refine ⟨f, isEmbed_iff.mpr ⟨fun i j hij ↦ ?_, isHom_iff.mpr fun s hs ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
    · rw [generalizedTriangle_edges_def] at hs; simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> simpa [f, image_insert, image_singleton]

/-- Elimination principle for `F_5`-freeness: five pairwise distinct vertices cannot form the three
hyperedges `{a, b, c}`, `{a, b, d}`, `{c, d, e}` in an `F_5`-free 3-graph. -/
lemma not_embeds_generalizedTriangle_elim {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hfree : ¬ generalizedTriangle.Embeds H) {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : ({a, b, c} : Finset V) ∈ H.edges) (h2 : ({a, b, d} : Finset V) ∈ H.edges)
    (h3 : ({c, d, e} : Finset V) ∈ H.edges) : False :=
  hfree ((embeds_generalizedTriangle_iff H).mpr
    ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, h1, h2, h3⟩)

/-- The **complete 3-uniform tetrahedron** `K_4^3` on `Fin 4`. -/
def tetrahedron3 : UniformHypergraph 3 (Fin 4) := complete 3 (Fin 4)

/-- Definitional unfolding of `tetrahedron3`. -/
lemma tetrahedron3_def : tetrahedron3 = complete 3 (Fin 4) := by rfl

/-- The tetrahedron `K_4^3` has `4` hyperedges. -/
@[simp] lemma card_tetrahedron3_edges : #tetrahedron3.edges = 4 := by
  rw [tetrahedron3_def, card_edges_complete]; decide

/-- The tetrahedron `K_4^3` has nonempty edge set. -/
lemma tetrahedron3_edges_nonempty : tetrahedron3.edges.Nonempty := by
  rw [← card_pos, card_tetrahedron3_edges]; decide

/-- Explicit vertex-tuple characterization of embeddings of `K_4^3` into a 3-uniform hypergraph `H`.
-/
theorem embeds_tetrahedron3_iff {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    tetrahedron3.Embeds H ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        {a, b, c} ∈ H.edges ∧ {a, b, d} ∈ H.edges ∧ {a, c, d} ∈ H.edges ∧ {b, c, d} ∈ H.edges := by
  have hcomp : tetrahedron3.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    ext s; rw [tetrahedron3_def, mem_edges_complete]; revert s; decide
  rw [embeds_iff]; refine ⟨fun ⟨f, hf⟩ ↦ ?_, ?_⟩
  · rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have hm {x y z : Fin 4} (h : ({x, y, z} : Finset (Fin 4)) ∈ tetrahedron3.edges) :
        ({f x, f y, f z} : Finset V) ∈ H.edges := by
      simpa [image_insert, image_singleton] using hhom.image_mem h
    exact ⟨f 0, f 1, f 2, f 3, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hm (by rw [hcomp]; simp), hm (by rw [hcomp]; simp),
      hm (by rw [hcomp]; simp), hm (by rw [hcomp]; simp)⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    refine ⟨![a, b, c, d], isEmbed_iff.mpr ⟨vec4_inj hab hac had hbc hbd hcd,
      isHom_iff.mpr fun s hs ↦ ?_⟩⟩
    rw [hcomp] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simpa [image_insert, image_singleton]

/-- The **3-edge tetrahedron minus one edge** `K_4^{3-}` on `Fin 4`, with hyperedges
`{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}`. -/
def tetrahedronMinus3 : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> decide

/-- Definitional unfolding of the hyperedge set of `tetrahedronMinus3`. -/
lemma tetrahedronMinus3_edges_def :
    tetrahedronMinus3.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by rfl

/-- The 3-graph `K_4^{3-}` has exactly `3` hyperedges. -/
@[simp] lemma card_tetrahedronMinus3_edges : #tetrahedronMinus3.edges = 3 := by
  rw [tetrahedronMinus3_edges_def]; decide

/-- The 3-graph `K_4^{3-}` has nonempty edge set. -/
lemma tetrahedronMinus3_edges_nonempty : tetrahedronMinus3.edges.Nonempty := by
  rw [tetrahedronMinus3_edges_def]; exact ⟨{0, 1, 2}, by simp⟩

/-- Explicit vertex-tuple characterization of embeddings of `K_4^{3-}` into a 3-uniform hypergraph
`H`. -/
theorem embeds_tetrahedronMinus3_iff {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    tetrahedronMinus3.Embeds H ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        {a, b, c} ∈ H.edges ∧ {a, b, d} ∈ H.edges ∧ {a, c, d} ∈ H.edges := by
  rw [embeds_iff]; refine ⟨fun ⟨f, hf⟩ ↦ ?_, ?_⟩
  · rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have hm {x y z : Fin 4} (h : ({x, y, z} : Finset (Fin 4)) ∈ tetrahedronMinus3.edges) :
        ({f x, f y, f z} : Finset V) ∈ H.edges := by
      simpa [image_insert, image_singleton] using hhom.image_mem h
    exact ⟨f 0, f 1, f 2, f 3, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
      hm (by rw [tetrahedronMinus3_edges_def]; simp),
      hm (by rw [tetrahedronMinus3_edges_def]; simp),
      hm (by rw [tetrahedronMinus3_edges_def]; simp)⟩
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3⟩
    refine ⟨![a, b, c, d], isEmbed_iff.mpr ⟨vec4_inj hab hac had hbc hbd hcd,
      isHom_iff.mpr fun s hs ↦ ?_⟩⟩
    rw [tetrahedronMinus3_edges_def] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simpa [image_insert, image_singleton]

/-- A 3-uniform hypergraph `H` is **cancellative** if no two distinct edges `A, B ∈ H.edges` have
symmetric difference `A ∆ B` contained in a third edge `C ∈ H.edges`. -/
def IsCancellative {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) : Prop :=
  ∀ A ∈ H.edges, ∀ B ∈ H.edges, ∀ C ∈ H.edges, A ≠ B → ¬ (A ∆ B ⊆ C)

/-- Definitional unfolding of `H.IsCancellative`. -/
lemma isCancellative_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    H.IsCancellative =
      (∀ A ∈ H.edges, ∀ B ∈ H.edges, ∀ C ∈ H.edges, A ≠ B → ¬ (A ∆ B ⊆ C)) := by rfl

/-- Normal-form equivalence for `H.IsCancellative`. -/
@[simp, grind =]
lemma isCancellative_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    H.IsCancellative ↔
      ∀ A ∈ H.edges, ∀ B ∈ H.edges, ∀ C ∈ H.edges, A ≠ B → ¬ (A ∆ B ⊆ C) := Iff.rfl

/-- A 3-uniform hypergraph is cancellative if and only if it forbids both the generalized triangle
`F_5` and `K_4^{3-}`. -/
theorem isCancellative_iff_not_embeds {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    H.IsCancellative ↔ ¬ generalizedTriangle.Embeds H ∧ ¬ tetrahedronMinus3.Embeds H := by
  rw [isCancellative_iff, embeds_generalizedTriangle_iff, embeds_tetrahedronMinus3_iff]
  have hsd {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
      (hcd : c ≠ d) {C : Finset V} (hcC : c ∈ C) (hdC : d ∈ C) :
      ({a, b, c} : Finset V) ≠ {a, b, d} ∧ ({a, b, c} : Finset V) ∆ {a, b, d} ⊆ C := by
    refine ⟨fun heq ↦ ?_, fun x hx ↦ ?_⟩
    · have hc : c ∈ ({a, b, d} : Finset V) := heq ▸ by simp
      simp [hac.symm, hbc.symm, hcd] at hc
    · rw [mem_symmDiff] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with ⟨rfl | rfl | rfl, hnot⟩ | ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all
  refine ⟨fun hcan ↦ ⟨?_, ?_⟩, fun ⟨hnF5, hnK4m⟩ A hA B hB C hC hne hsub ↦ ?_⟩
  · rintro ⟨a, b, c, d, e, hab, hac, had, _, hbc, hbd, _, hcd, _, _, h1, h2, h3⟩
    rcases hsd hab hac had hbc hbd hcd (C := {c, d, e}) (by simp) (by simp) with ⟨hne, hsub⟩
    exact hcan _ h1 _ h2 _ h3 hne hsub
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3⟩
    rcases hsd hab hac had hbc hbd hcd (C := {a, c, d}) (by simp) (by simp) with ⟨hne, hsub⟩
    exact hcan _ h1 _ h2 _ h3 hne hsub
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, hcSD, hdSD⟩ :=
      two_triples_of_symmDiff_le_three (H.edge_card A hA) (H.edge_card B hB) hne
        ((card_le_card hsub).trans (H.edge_card C hC).le)
    obtain ⟨e, heC, hce, hde, rfl⟩ :=
      third_of_triple (H.edge_card C hC) hcd (hsub hcSD) (hsub hdSD)
    by_cases hae : a = e
    · subst hae; rw [triple_rot] at hC
      exact hnK4m ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hA, hB, hC⟩
    · by_cases hbe : b = e
      · subst hbe; rw [triple_swap12] at hA hB; rw [triple_rot] at hC
        exact hnK4m ⟨b, a, c, d, hab.symm, hbc, hbd, hac, had, hcd, hA, hB, hC⟩
      · exact hnF5 ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hA, hB, hC⟩

/-! ### 2. Balanced Complete Tripartite 3-Graph -/

/-- The balanced tripartite 3-graph edge count `s(n) = ⌊n / 3⌋ ⌊(n + 1) / 3⌋ ⌊(n + 2) / 3⌋`. -/
def balancedTripartiteCount (n : ℕ) : ℕ := (n / 3) * ((n + 1) / 3) * ((n + 2) / 3)

/-- Definitional unfolding of `balancedTripartiteCount n`. -/
lemma balancedTripartiteCount_def (n : ℕ) :
    balancedTripartiteCount n = (n / 3) * ((n + 1) / 3) * ((n + 2) / 3) := by rfl

/-- The **balanced complete tripartite 3-uniform hypergraph** on `Fin n`, whose hyperedges are all
triples whose vertices have pairwise distinct residues modulo `3`. -/
def balancedTripartite3 (n : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (univ.powersetCard 3).filter fun e ↦
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % 3 ≠ y.val % 3
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of the hyperedge set of `balancedTripartite3 n`. -/
lemma balancedTripartite3_edges_def (n : ℕ) :
    (balancedTripartite3 n).edges =
      (univ.powersetCard 3).filter fun e ↦
        ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % 3 ≠ y.val % 3 := by rfl

/-- Membership characterization for hyperedges of `balancedTripartite3 n`. -/
@[simp, grind =]
lemma mem_balancedTripartite3_edges_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (balancedTripartite3 n).edges ↔
      #e = 3 ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % 3 ≠ y.val % 3 := by
  rw [balancedTripartite3_edges_def, mem_filter, mem_powersetCard]; simp

private lemma card_fin_mod_three_eq (n r : ℕ) (hr : r < 3) :
    #{x : Fin n | x.val % 3 = r} = (n + (2 - r)) / 3 := by
  rw [← card_range ((n + (2 - r)) / 3)]
  refine card_bij (fun x _ ↦ x.val / 3) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) fun k hk ↦ ?_
  · rw [mem_filter] at hx; rw [mem_range]; have := x.isLt; omega
  · rw [mem_filter] at hx₁ hx₂; apply Fin.ext; omega
  · rw [mem_range] at hk
    exact ⟨⟨3 * k + r, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩

/-- The balanced complete tripartite 3-graph on `Fin n` has `balancedTripartiteCount n` hyperedges.
-/
theorem card_edges_balancedTripartite3 (n : ℕ) :
    #(balancedTripartite3 n).edges = balancedTripartiteCount n := by
  let P (r : ℕ) : Finset (Fin n) := univ.filter fun x ↦ x.val % 3 = r
  have hP0 : #(P 0) = (n + 2) / 3 := card_fin_mod_three_eq n 0 (by decide)
  have hP1 : #(P 1) = (n + 1) / 3 := card_fin_mod_three_eq n 1 (by decide)
  have hP2 : #(P 2) = n / 3 := card_fin_mod_three_eq n 2 (by decide)
  have hbij : #((P 0 ×ˢ P 1) ×ˢ P 2) = #(balancedTripartite3 n).edges := by
    refine card_bij (fun t _ ↦ ({t.1.1, t.1.2, t.2} : Finset (Fin n))) ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c⟩ ht
      simp only [mem_product, mem_filter, mem_univ, true_and, P] at ht
      rcases ht with ⟨⟨ha, hb⟩, hc⟩
      rw [mem_balancedTripartite3_edges_iff]
      refine ⟨by rw [card_insert_of_notMem (by simp [show a ≠ b by grind, show a ≠ c by grind]),
          card_pair (show b ≠ c by grind)], fun x hx y hy hxy ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hx hy; grind
    · rintro ⟨⟨a₁, b₁⟩, c₁⟩ ht₁ ⟨⟨a₂, b₂⟩, c₂⟩ ht₂ hEq
      simp only [mem_product, mem_filter, mem_univ, true_and, P] at ht₁ ht₂
      rcases ht₁ with ⟨⟨ha₁, hb₁⟩, hc₁⟩; rcases ht₂ with ⟨⟨ha₂, hb₂⟩, hc₂⟩
      have hcoord : ∀ u v : Fin n, u ∈ ({a₂, b₂, c₂} : Finset (Fin n)) →
          v ∈ ({a₂, b₂, c₂} : Finset (Fin n)) → u.val % 3 = v.val % 3 → u = v := by
        intro u v hu hv hmod; simp only [mem_insert, mem_singleton] at hu hv; grind
      rw [hcoord a₁ a₂ (hEq ▸ by simp) (by simp) (ha₁.trans ha₂.symm),
        hcoord b₁ b₂ (hEq ▸ by simp) (by simp) (hb₁.trans hb₂.symm),
        hcoord c₁ c₂ (hEq ▸ by simp) (by simp) (hc₁.trans hc₂.symm)]
    · intro e he; rcases mem_balancedTripartite3_edges_iff.mp he with ⟨hcard, hmod⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard
      have := hmod x (by simp) y (by simp) hxy; have := hmod x (by simp) z (by simp) hxz
      have := hmod y (by simp) z (by simp) hyz
      have hpick : ∀ r < 3, ∃ v ∈ ({x, y, z} : Finset (Fin n)), v.val % 3 = r := fun r hr ↦ by
        by_cases hx : x.val % 3 = r
        · exact ⟨x, by simp, hx⟩
        · by_cases hy : y.val % 3 = r
          · exact ⟨y, by simp, hy⟩
          · exact ⟨z, by simp, by omega⟩
      obtain ⟨a, ha_m, ha0⟩ := hpick 0 (by decide); obtain ⟨b, hb_m, hb1⟩ := hpick 1 (by decide)
      obtain ⟨c, hc_m, hc2⟩ := hpick 2 (by decide)
      exact ⟨((a, b), c), by simp [P, ha0, hb1, hc2],
        (eq_triple_of_mem hcard (by grind) (by grind) (by grind) ha_m hb_m hc_m).symm⟩
  rw [← hbij, card_product, card_product, hP0, hP1, hP2, balancedTripartiteCount_def]; ring

/-- The balanced complete tripartite 3-graph is cancellative. -/
theorem isCancellative_balancedTripartite3 (n : ℕ) : (balancedTripartite3 n).IsCancellative := by
  rw [isCancellative_iff]; intro A hA B hB C hC hne hsub
  rw [mem_balancedTripartite3_edges_iff] at hA hB hC
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, hcSD, hdSD⟩ :=
    two_triples_of_symmDiff_le_three hA.1 hB.1 hne ((card_le_card hsub).trans hC.1.le)
  have := hA.2 a (by simp) b (by simp) hab; have := hA.2 c (by simp) a (by simp) hac.symm
  have := hA.2 c (by simp) b (by simp) hbc.symm; have := hB.2 d (by simp) a (by simp) had.symm
  have := hB.2 d (by simp) b (by simp) hbd.symm
  exact hC.2 c (hsub hcSD) d (hsub hdSD) hcd (by omega)

/-- The balanced complete tripartite 3-graph does not contain an embedded generalized triangle
`F_5`. -/
theorem not_embeds_generalizedTriangle_balancedTripartite3 (n : ℕ) :
    ¬ generalizedTriangle.Embeds (balancedTripartite3 n) :=
  ((isCancellative_iff_not_embeds (balancedTripartite3 n)).mp
    (isCancellative_balancedTripartite3 n)).1

private lemma two_add_twentyseven_mul_balancedTripartiteCount (n : ℕ) :
    n ^ 3 ≤ 27 * balancedTripartiteCount n + 3 * n + 2 ∧
      27 * balancedTripartiteCount n ≤ n ^ 3 := by
  rw [balancedTripartiteCount_def]; set q := n / 3
  have hq : n = 3 * q + n % 3 := (Nat.div_add_mod n 3).symm
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · rw [(by omega : (n + 1) / 3 = q), (by omega : (n + 2) / 3 = q), (by omega : n = 3 * q)]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [(by omega : (n + 1) / 3 = q), (by omega : (n + 2) / 3 = q + 1), (by omega : n = 3 * q + 1)]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [(by omega : (n + 1) / 3 = q + 1), (by omega : (n + 2) / 3 = q + 1),
      (by omega : n = 3 * q + 2)]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Integer upper bound `27 * s(n) ≤ n ^ 3` for the balanced tripartite count. -/
theorem twentyseven_mul_balancedTripartiteCount_le (n : ℕ) :
    27 * balancedTripartiteCount n ≤ n ^ 3 :=
  (two_add_twentyseven_mul_balancedTripartiteCount n).2

/-- Sharp two-sided real cubic bounds `(n ^ 3 - 3 * n - 2) / 27 ≤ s(n) ≤ n ^ 3 / 27` (with equality
on the left whenever `n ≡ 2 [MOD 3]` and on the right whenever `3 ∣ n`). -/
theorem balancedTripartiteCount_real_bounds (n : ℕ) :
    ((n : ℝ) ^ 3 - 3 * (n : ℝ) - 2) / 27 ≤ (balancedTripartiteCount n : ℝ) ∧
      (balancedTripartiteCount n : ℝ) ≤ (n : ℝ) ^ 3 / 27 := by
  have ⟨h1, h2⟩ := two_add_twentyseven_mul_balancedTripartiteCount n
  have hr1 : ((n ^ 3 : ℕ) : ℝ) ≤ ((27 * balancedTripartiteCount n + 3 * n + 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h1
  have hr2 : ((27 * balancedTripartiteCount n : ℕ) : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h2
  push_cast at hr1 hr2; exact ⟨by linarith, by linarith⟩

private lemma cast_choose_three_all (n : ℕ) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp
  · simp [show Nat.choose 1 3 = 0 by decide]
  · have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h1
      simp only [Nat.factorial] at h1; nlinarith
    have hreal : (6 * (n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [hn, (by omega : 1 ≤ n)] at hreal; linarith

private lemma cast_choose_two_all (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hreal : (2 * (n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)
  rcases n.eq_zero_or_pos with rfl | hn1
  · simp
  · push_cast [hn1] at hreal; linarith

/-- The edge density `s(n) / n.choose 3` of the balanced complete tripartite 3-graph tends to
`2 / 9` as `n → ∞`. -/
theorem tendsto_balancedTripartiteCount_div_choose :
    Tendsto (fun n : ℕ ↦ (balancedTripartiteCount n : ℝ) / (n.choose 3 : ℝ))
      atTop (nhds (2 / 9 : ℝ)) := by
  have hden : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ)) * ((1 : ℝ) - 2 / (n : ℝ)))
      atTop (nhds 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1).mul
      ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_sub 1)
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 5 / ((n : ℝ) ^ 2)) atTop (nhds 1) := by
    have hmul := (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).mul
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa using (hmul.congr fun n ↦ by ring :
      Tendsto (fun n : ℕ ↦ (5 : ℝ) / ((n : ℝ) ^ 2)) atTop (nhds (0 * 0))).const_sub 1
  have hlo : Tendsto (fun n : ℕ ↦ (2 / 9 : ℝ) * ((1 : ℝ) - 5 / ((n : ℝ) ^ 2)) /
      (((1 : ℝ) - 1 / (n : ℝ)) * ((1 : ℝ) - 2 / (n : ℝ)))) atTop (nhds (2 / 9 : ℝ)) := by
    have hraw := (h3.const_mul (2 / 9 : ℝ)).div hden one_ne_zero
    rw [show (2 / 9 : ℝ) * 1 / 1 = 2 / 9 by norm_num] at hraw; exact hraw.congr fun _ ↦ rfl
  have hhi : Tendsto (fun n : ℕ ↦ (2 / 9 : ℝ) /
      (((1 : ℝ) - 1 / (n : ℝ)) * ((1 : ℝ) - 2 / (n : ℝ)))) atTop (nhds (2 / 9 : ℝ)) := by
    have hraw := (tendsto_const_nhds (x := (2 / 9 : ℝ))).div hden one_ne_zero
    rw [show (2 / 9 : ℝ) / 1 = 2 / 9 by norm_num] at hraw; exact hraw.congr fun _ ↦ rfl
  have hident : ∀ n : ℕ, 3 ≤ n → ∀ c : ℝ,
      (2 / 9 : ℝ) * ((1 : ℝ) - c / (n : ℝ) ^ 2) /
          (((1 : ℝ) - 1 / (n : ℝ)) * ((1 : ℝ) - 2 / (n : ℝ))) =
        (((n : ℝ) ^ 3 - c * (n : ℝ)) / 27) / ((n.choose 3 : ℕ) : ℝ) := fun n hn c ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [cast_choose_three_all n, show ((1 : ℝ) - 1 / (n : ℝ)) * ((1 : ℝ) - 2 / (n : ℝ)) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2 by field_simp]
    field_simp [hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0), (by linarith : (n : ℝ) - 2 ≠ 0)]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 3] with n hn
  · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hident n hn 5]
    exact div_le_div_of_nonneg_right (by linarith [(balancedTripartiteCount_real_bounds n).1])
      (Nat.cast_nonneg _)
  · have h0 := hident n hn 0; simp only [zero_div, sub_zero, mul_one, zero_mul] at h0; rw [h0]
    exact div_le_div_of_nonneg_right (balancedTripartiteCount_real_bounds n).2 (Nat.cast_nonneg _)

/-! ### 3. Keevash–Mubayi Structural Degree Lemma for `F_5`-Free 3-Graphs -/

private lemma sum_degree_eq_sum_card_inter {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) :
    ∑ v ∈ S, H.degree v = ∑ f ∈ H.edges, #(f ∩ S) := by
  have h1 : ∀ v ∈ S, H.degree v = ∑ f ∈ H.edges, if v ∈ f then 1 else 0 := fun v _ ↦ by
    rw [degree_def, incEdges_def, card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun f _ ↦ ?_
  rw [← sum_filter, inter_comm, filter_mem_eq_inter, card_eq_sum_ones]

private lemma sum_degree_decomp_on_subset {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) :
    ∑ v ∈ S, H.degree v =
      #(H.edges.filter fun f ↦ #(f ∩ S) = 1) +
        ∑ f ∈ H.edges.filter (fun f ↦ 2 ≤ #(f ∩ S)), #(f ∩ S) := by
  rw [sum_degree_eq_sum_card_inter, ← sum_filter_add_sum_filter_not H.edges (fun f ↦ #(f ∩ S) ≤ 1)]
  congr 1
  · rw [card_eq_sum_ones, sum_filter, sum_filter]; refine sum_congr rfl fun f _ ↦ ?_
    rcases (by omega : #(f ∩ S) = 0 ∨ #(f ∩ S) = 1 ∨ 2 ≤ #(f ∩ S)) with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [show ¬ #(f ∩ S) ≤ 1 by omega, show #(f ∩ S) ≠ 1 by omega]
  · refine sum_congr
      (by ext f; simp only [mem_filter, not_le]; exact and_congr_right' Nat.lt_iff_add_one_le)
      fun _ _ ↦ rfl

private lemma sum_heavy_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) :
    ∑ f ∈ H.edges.filter (fun f ↦ 2 ≤ #(f ∩ S)), #(f ∩ S) ≤
      2 * (#S).choose 2 * Fintype.card V + 3 * (#S).choose 3 := by
  have hpart : ∑ f ∈ H.edges.filter (fun f ↦ 2 ≤ #(f ∩ S)), #(f ∩ S) =
      ∑ f ∈ H.edges.filter (fun f ↦ #(f ∩ S) = 2), 2 +
        ∑ f ∈ H.edges.filter (fun f ↦ #(f ∩ S) = 3), 3 := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun f hf ↦ ?_
    have hle3 : #(f ∩ S) ≤ 3 := (card_le_card inter_subset_left).trans (H.edge_card f hf).le
    rcases (by omega : #(f ∩ S) < 2 ∨ #(f ∩ S) = 2 ∨ #(f ∩ S) = 3) with hlt | h2 | h3
    · simp [show ¬ 2 ≤ #(f ∩ S) by omega, show #(f ∩ S) ≠ 2 by omega, show #(f ∩ S) ≠ 3 by omega]
    · simp [h2]
    · simp [h3]
  rw [hpart, sum_const, smul_eq_mul, mul_comm _ 2, sum_const, smul_eq_mul, mul_comm _ 3]
  apply Nat.add_le_add
  · rw [mul_assoc]; apply Nat.mul_le_mul_left 2
    have hsub : H.edges.filter (fun f ↦ #(f ∩ S) = 2) ⊆
        (S.powersetCard 2 ×ˢ (univ : Finset V)).image fun p ↦ insert p.2 p.1 := fun f hf ↦ by
      rcases mem_filter.mp hf with ⟨hfH, h2⟩
      obtain ⟨z, hz_eq⟩ := card_eq_one.mp (by
        have := card_sdiff_add_card_inter f S; have := H.edge_card f hfH; omega : #(f \ S) = 1)
      refine mem_image.mpr ⟨(f ∩ S, z),
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, h2⟩, mem_univ z⟩, ?_⟩
      dsimp only; rw [← singleton_union, ← hz_eq, sdiff_union_inter]
    exact (card_le_card hsub).trans (card_image_le.trans_eq
      (by rw [card_product, card_powersetCard, card_univ]))
  · apply Nat.mul_le_mul_left 3
    have hsub : H.edges.filter (fun f ↦ #(f ∩ S) = 3) ⊆ S.powersetCard 3 := fun f hf ↦ by
      rcases mem_filter.mp hf with ⟨hfH, h3⟩
      have hEq : f ∩ S = f := eq_of_subset_of_card_le inter_subset_left
        (by rw [h3, H.edge_card f hfH])
      exact mem_powersetCard.mpr ⟨hEq ▸ inter_subset_right, H.edge_card f hfH⟩
    exact (card_le_card hsub).trans_eq (card_powersetCard 3 S)

private lemma sum_degree_le_of_dense_subset_five_or_seven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    (hn7 : 7 ≤ Fintype.card V) {S : Finset V} (hS : #S = 5 ∨ #S = 7)
    (hdense : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, ({x, y, z} : Finset V) ∈ H.edges) :
    (∑ v ∈ S, (H.degree v : ℝ)) ≤
      (if #S = 3 then (2 / 3 : ℝ) else 1) * (((Fintype.card V - #S).choose 2 : ℕ) : ℝ) +
        60 * (Fintype.card V : ℝ) := by
  have hmap : #(H.edges.filter fun f ↦ #(f ∩ S) = 1) ≤ #((univ \ S).powersetCard 2) := by
    refine card_le_card_of_injOn (· \ S) (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_)
    · rw [mem_coe, mem_filter] at hf; rw [mem_coe, mem_powersetCard]
      obtain ⟨p, q, _, hpq, _, _, _, hpq_eq, _, _⟩ := light_edge_decomp hf.1 hf.2
      exact ⟨sdiff_subset_sdiff (subset_univ f) Subset.rfl,
        by change #(f \ S) = 2; rw [hpq_eq, card_pair hpq]⟩
    · rw [mem_coe, mem_filter] at hf₁ hf₂; change f₁ \ S = f₂ \ S at hEq; by_contra hne
      obtain ⟨p, q, s₁, hpq, hp_notS, hq_notS, hs₁S, hpq_eq, hs₁_eq, hf₁_eq⟩ :=
        light_edge_decomp hf₁.1 hf₁.2
      obtain ⟨s₂, hs₂_eq⟩ := card_eq_one.mp hf₂.2
      have hs₁_ne_s₂ : s₁ ≠ s₂ := fun hss ↦ hne (by
        rw [← sdiff_union_inter f₁ S, ← sdiff_union_inter f₂ S, hEq, hs₁_eq, hs₂_eq, hss])
      have hs₂S : s₂ ∈ S := (mem_inter.mp (hs₂_eq.symm ▸ mem_singleton_self s₂)).2
      obtain ⟨s₃, hs₃S, hs_edge⟩ := hdense s₁ hs₁S s₂ hs₂S hs₁_ne_s₂
      have hf₂_eq : f₂ = {p, q, s₂} := by
        rw [← sdiff_union_inter f₂ S, ← hEq, hpq_eq, hs₂_eq, pair_union_singleton]
      have hs_card : #({s₁, s₂, s₃} : Finset V) = 3 := H.edge_card _ hs_edge
      have hs₁_ne_s₃ : s₁ ≠ s₃ := fun h ↦ by
        subst h; rw [triple_rot, insert_eq_of_mem (by simp), card_pair hs₁_ne_s₂] at hs_card; omega
      have hs₂_ne_s₃ : s₂ ≠ s₃ := fun h ↦ by
        subst h; rw [triple_swap12, triple_rot, insert_eq_of_mem (by simp),
          card_pair hs₁_ne_s₂.symm] at hs_card; omega
      exact not_embeds_generalizedTriangle_elim hfree
        hpq (fun h ↦ hp_notS (h ▸ hs₁S)) (fun h ↦ hp_notS (h ▸ hs₂S)) (fun h ↦ hp_notS (h ▸ hs₃S))
        (fun h ↦ hq_notS (h ▸ hs₁S)) (fun h ↦ hq_notS (h ▸ hs₂S)) (fun h ↦ hq_notS (h ▸ hs₃S))
        hs₁_ne_s₂ hs₁_ne_s₃ hs₂_ne_s₃ (hf₁_eq ▸ hf₁.1) (hf₂_eq ▸ hf₂.1) hs_edge
  have hlight : #(H.edges.filter fun f ↦ #(f ∩ S) = 1) ≤ (Fintype.card V - #S).choose 2 :=
    hmap.trans_eq (by rw [card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ])
  have hheavy := sum_heavy_edges_le H S
  have hheavy60 : ∑ f ∈ H.edges.filter (fun f ↦ 2 ≤ #(f ∩ S)), #(f ∩ S) ≤ 60 * Fintype.card V := by
    rcases hS with h5 | h7
    · rw [h5, show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide] at hheavy
      omega
    · rw [h7, show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide] at hheavy
      omega
  have hsum_nat : ∑ v ∈ S, H.degree v ≤ (Fintype.card V - #S).choose 2 + 60 * Fintype.card V := by
    rw [sum_degree_decomp_on_subset H S]; exact Nat.add_le_add hlight hheavy60
  have hS_ne3 : #S ≠ 3 := by rcases hS with h5 | h7 <;> omega
  have hcast : ((∑ v ∈ S, H.degree v : ℕ) : ℝ) ≤
      (((Fintype.card V - #S).choose 2 + 60 * Fintype.card V : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
  simpa [hS_ne3, Nat.cast_sum] using hcast

private lemma fin4_fourth (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ w : Fin 4, w ≠ i ∧ w ≠ j ∧ w ≠ k ∧ ∀ x : Fin 4, x = i ∨ x = j ∨ x = k ∨ x = w := by
  revert i j k hij hik hjk; decide

private lemma fin4_others (i : Fin 4) :
    ∃ j₁ j₂ j₃ : Fin 4, i ≠ j₁ ∧ i ≠ j₂ ∧ i ≠ j₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ := by
  revert i; decide

private lemma k4_coloring_dichotomy (col : Fin 4 → Fin 4 → Fin 3) (hsym : ∀ i j, col i j = col j i)
    (htri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (col i j = col i k ∧ col i k = col j k) ∨
      (col i j ≠ col i k ∧ col i j ≠ col j k ∧ col i k ≠ col j k)) :
    (∃ c : Fin 3, ∀ i j, i ≠ j → col i j = c) ∨
      (∀ i : Fin 4, ∀ c : Fin 3, ∃ j : Fin 4, i ≠ j ∧ col i j = c) := by
  by_cases hmono : ∃ c : Fin 3, ∀ i j, i ≠ j → col i j = c
  · exact Or.inl hmono
  · right
    have hno_mono_tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        col i j ≠ col i k ∧ col i j ≠ col j k ∧ col i k ≠ col j k := fun i j k hij hik hjk ↦ by
      rcases htri i j k hij hik hjk with ⟨h1, h2⟩ | hrb
      · exfalso; apply hmono
        obtain ⟨w, hwi, hwj, hwk, hall⟩ := fin4_fourth i j k hij hik hjk
        have hcijk : col i k = col i j ∧ col j k = col i j := ⟨h1.symm, (h1.trans h2).symm⟩
        rcases htri i j w hij hwi.symm hwj.symm with ⟨ha1, ha2⟩ | ⟨hb1, hb2, _⟩
        · rcases htri i k w hik hwi.symm hwk.symm with ⟨hc1, hc2⟩ | ⟨hd1, _, _⟩
          · refine ⟨col i j, fun u v huv ↦ ?_⟩
            rcases hall u with rfl | rfl | rfl | rfl <;>
              rcases hall v with rfl | rfl | rfl | rfl <;> grind
          · exact absurd (hcijk.1.trans ha1) hd1
        · rcases htri i k w hik hwi.symm hwk.symm with ⟨hc1, _⟩ | ⟨_, hd2, _⟩
          · exact absurd (hcijk.1.symm.trans hc1) hb1
          · rcases htri j k w hjk hwj.symm hwk.symm with ⟨he1, _⟩ | ⟨_, _, _⟩
            · exact absurd (hcijk.2.symm.trans he1) hb2
            · have : col k w ≠ col i j := by rw [← hcijk.1]; exact Ne.symm hd2
              omega
      · exact hrb
    intro i c; obtain ⟨j₁, j₂, j₃, hj1, hj2, hj3, hj12, hj13, hj23⟩ := fin4_others i
    have := (hno_mono_tri i j₁ j₂ hj1 hj2 hj12).1; have := (hno_mono_tri i j₁ j₃ hj1 hj3 hj13).1
    have := (hno_mono_tri i j₂ j₃ hj2 hj3 hj23).1
    rcases (by omega : c = col i j₁ ∨ c = col i j₂ ∨ c = col i j₃) with rfl | rfl | rfl
    exacts [⟨j₁, hj1, rfl⟩, ⟨j₂, hj2, rfl⟩, ⟨j₃, hj3, rfl⟩]

private lemma sum_degree_triple_le_of_cliqueFree_four {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {e : Finset V} (he_card : #e = 3)
    (G : SimpleGraph {v : V // v ∈ univ \ e})
    (hG_adj : ∀ u v : {v : V // v ∈ univ \ e},
      G.Adj u v ↔ u ≠ v ∧ ∃ r ∈ e, ({u.val, v.val, r} : Finset V) ∈ H.edges)
    (hlink_unique : ∀ u v : {v : V // v ∈ univ \ e}, u ≠ v → ∀ r₁ ∈ e, ∀ r₂ ∈ e,
      ({u.val, v.val, r₁} : Finset V) ∈ H.edges → ({u.val, v.val, r₂} : Finset V) ∈ H.edges →
          r₁ = r₂)
    (hcf : G.CliqueFree 4) :
    (∑ v ∈ e, (H.degree v : ℝ)) ≤
      (if #e = 3 then (2 / 3 : ℝ) else 1) * (((Fintype.card V - #e).choose 2 : ℕ) : ℝ) +
        60 * (Fintype.card V : ℝ) := by
  classical
  have hn_ge_3 : 3 ≤ Fintype.card V := by
    rw [← he_card]; exact (card_le_card (subset_univ e)).trans_eq card_univ
  have hcard_V' : #(univ \ e) = Fintype.card V - 3 := by
    rw [card_sdiff_of_subset (subset_univ e), card_univ, he_card]
  have hlight_le_G : #(H.edges.filter fun f ↦ #(f ∩ e) = 1) ≤ #G.edgeFinset := by
    let liftEdge : Sym2 {v : V // v ∈ univ \ e} → Finset V :=
      fun z ↦ z.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
    have hinj : #(H.edges.filter fun f ↦ #(f ∩ e) = 1) =
        #((H.edges.filter fun f ↦ #(f ∩ e) = 1).image (· \ e)) := by
      refine (card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_).symm
      rw [mem_coe, mem_filter] at hf₁ hf₂; change f₁ \ e = f₂ \ e at hEq
      obtain ⟨p, q, r₁, hpq, hp_not, hq_not, hr₁e, hpq_eq, _, hf₁_eq⟩ :=
        light_edge_decomp hf₁.1 hf₁.2
      obtain ⟨r₂, hr₂_eq⟩ := card_eq_one.mp hf₂.2
      have hr₂e : r₂ ∈ e := (mem_inter.mp (hr₂_eq.symm ▸ mem_singleton_self r₂)).2
      have hf₂_eq : f₂ = {p, q, r₂} := by
        rw [← sdiff_union_inter f₂ e, ← hEq, hpq_eq, hr₂_eq, pair_union_singleton]
      rw [hf₁_eq, hf₂_eq, hlink_unique ⟨p, mem_sdiff.mpr ⟨mem_univ p, hp_not⟩⟩
        ⟨q, mem_sdiff.mpr ⟨mem_univ q, hq_not⟩⟩ (fun h ↦ hpq (congrArg Subtype.val h))
        r₁ hr₁e r₂ hr₂e (hf₁_eq ▸ hf₁.1) (hf₂_eq ▸ hf₂.1)]
    have hsub' : (H.edges.filter fun f ↦ #(f ∩ e) = 1).image (· \ e) ⊆
        G.edgeFinset.image liftEdge := fun g hg ↦ by
      rcases mem_image.mp hg with ⟨f, hf, rfl⟩; rcases mem_filter.mp hf with ⟨hfH, h1⟩
      obtain ⟨p, q, r, hpq, hp_not, hq_not, hre, hpq_eq, _, hf_eq⟩ := light_edge_decomp hfH h1
      refine mem_image.mpr ⟨s(⟨p, mem_sdiff.mpr ⟨mem_univ p, hp_not⟩⟩,
        ⟨q, mem_sdiff.mpr ⟨mem_univ q, hq_not⟩⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hG_adj]
        exact ⟨fun h ↦ hpq (congrArg Subtype.val h), r, hre, hf_eq ▸ hfH⟩
      · dsimp only [liftEdge]; rw [Sym2.toFinset_mk_eq, hpq_eq]; ext w; simp
    exact hinj.trans_le ((card_le_card hsub').trans card_image_le)
  have hturan : #G.edgeFinset ≤ (Fintype.card V - 3) ^ 2 / 3 := by
    have h1 := hcf.card_edgeFinset_le
    rwa [SimpleGraph.turanNumber_three, Fintype.card_coe, hcard_V'] at h1
  set m := Fintype.card V - 3
  have hsum_nat : ∑ v ∈ e, H.degree v ≤ m ^ 2 / 3 + (6 * Fintype.card V + 3) := by
    rw [sum_degree_decomp_on_subset H e]; refine Nat.add_le_add (hlight_le_G.trans hturan) ?_
    have hheavy := sum_heavy_edges_le H e; rw [he_card] at hheavy; simpa using hheavy
  have hdiv : (3 : ℝ) * (((m ^ 2 / 3 : ℕ)) : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast Nat.mul_div_le (m ^ 2) 3
  have hsum_real : (∑ v ∈ e, (H.degree v : ℝ)) ≤
      (((m ^ 2 / 3 : ℕ)) : ℝ) + (6 * (Fintype.card V : ℝ) + 3) := by
    simpa [Nat.cast_sum] using (Nat.cast_le.mpr hsum_nat :
      ((∑ v ∈ e, H.degree v : ℕ) : ℝ) ≤ (((m ^ 2 / 3 + (6 * Fintype.card V + 3) : ℕ)) : ℝ))
  have hn3_real : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ge_3
  have hm_real : (m : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 3
  have hch2 := cast_choose_two_all m
  simpa [he_card, m] using (by linarith : (∑ v ∈ e, (H.degree v : ℝ)) ≤
    (2 / 3 : ℝ) * ((m.choose 2 : ℕ) : ℝ) + 60 * (Fintype.card V : ℝ))

/-- **Keevash–Mubayi structural degree lemma**: every nonempty `F_5`-free 3-uniform hypergraph `H`
on a finite vertex type `V` contains a vertex subset `S` of cardinality `3`, `5`, or `7` such that
every pair of distinct vertices in `S` lies in a hyperedge of `H[S]`, and the degree sum over `S`
satisfies `∑ v ∈ S, d_H(v) ≤ α(|S|) * (|V| - |S|).choose 2 + 60 * |V|` with `α(3) = 2 / 3` and
`α(5) = α(7) = 1`. -/
theorem exists_dense_subset_sum_degree_le_of_not_embeds_generalizedTriangle
    {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    (hfree : ¬ generalizedTriangle.Embeds H) (hne : H.edges.Nonempty) :
    ∃ S : Finset V, (#S = 3 ∨ #S = 5 ∨ #S = 7) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, ({x, y, z} : Finset V) ∈ H.edges) ∧
      (∑ v ∈ S, (H.degree v : ℝ)) ≤
        (if #S = 3 then (2 / 3 : ℝ) else 1) * (((Fintype.card V - #S).choose 2 : ℕ) : ℝ) +
          60 * (Fintype.card V : ℝ) := by
  obtain ⟨e₀, heH⟩ := hne; have he_card : #e₀ = 3 := H.edge_card e₀ heH
  obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, rfl⟩ := card_eq_three.mp he_card
  set e : Finset V := {x₀, x₁, x₂}; set V' : Finset V := univ \ e
  let G : SimpleGraph {v : V // v ∈ V'} :=
    SimpleGraph.fromRel fun u v ↦ ∃ r ∈ e, ({u.val, v.val, r} : Finset V) ∈ H.edges
  classical
  have hG_adj : ∀ u v : {v : V // v ∈ V'},
      G.Adj u v ↔ u ≠ v ∧ ∃ r ∈ e, ({u.val, v.val, r} : Finset V) ∈ H.edges := fun u v ↦ by
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨hne_uv, h⟩ ↦ ⟨hne_uv, ?_⟩,
      fun ⟨hne_uv, r, hr, hmem⟩ ↦ ⟨hne_uv, Or.inl ⟨r, hr, hmem⟩⟩⟩
    rcases h with ⟨r, hr, hmem⟩ | ⟨r, hr, hmem⟩
    · exact ⟨r, hr, hmem⟩
    · exact ⟨r, hr, (triple_swap12 u.val v.val r).symm ▸ hmem⟩
  have hlink_unique : ∀ u v : {v : V // v ∈ V'}, u ≠ v → ∀ r₁ ∈ e, ∀ r₂ ∈ e,
      ({u.val, v.val, r₁} : Finset V) ∈ H.edges → ({u.val, v.val, r₂} : Finset V) ∈ H.edges →
          r₁ = r₂ := by
    intro u v huv r₁ hr₁ r₂ hr₂ hm₁ hm₂; by_contra hne_r
    have hu_not : u.val ∉ e := (mem_sdiff.mp u.property).2; have hv_not : v.val ∉ e :=
        (mem_sdiff.mp v.property).2
    obtain ⟨r₃, hr₃e, hr13, hr23, he_eq⟩ := third_of_triple he_card hne_r hr₁ hr₂
    exact not_embeds_generalizedTriangle_elim hfree (fun h ↦ huv (Subtype.ext h))
      (fun h ↦ hu_not (h ▸ hr₁)) (fun h ↦ hu_not (h ▸ hr₂)) (fun h ↦ hu_not (h ▸ hr₃e))
      (fun h ↦ hv_not (h ▸ hr₁)) (fun h ↦ hv_not (h ▸ hr₂)) (fun h ↦ hv_not (h ▸ hr₃e))
      hne_r hr13 hr23 hm₁ hm₂ (he_eq ▸ heH)
  by_cases hcf : G.CliqueFree 4
  · refine ⟨e, Or.inl he_card, fun a ha b hb hab ↦ ?_,
      sum_degree_triple_le_of_cliqueFree_four H he_card G hG_adj hlink_unique hcf⟩
    obtain ⟨c, hce, _, _, he_eq⟩ := third_of_triple he_card hab ha hb; exact ⟨c, hce, he_eq ▸ heH⟩
  · obtain ⟨K, hK⟩ : ∃ K : Finset {v : V // v ∈ V'}, G.IsNClique 4 K := by
      by_contra hno; exact hcf fun K hK ↦ hno ⟨K, hK⟩
    obtain ⟨u₀, u₁, u₂, u₃, hu01, hu02, hu03, hu12, hu13, hu23, hK_eq⟩ :=
      Finset.card_eq_four.mp hK.card_eq
    let u : Fin 4 → {v : V // v ∈ V'} := ![u₀, u₁, u₂, u₃]
    have hu_inj : Function.Injective u := vec4_inj hu01 hu02 hu03 hu12 hu13 hu23
    have hu_mem : ∀ i, u i ∈ K := fun i ↦ by rw [hK_eq]; fin_cases i <;> simp [u]
    let rVec : Fin 3 → V := ![x₀, x₁, x₂]
    have hrVec_inj : Function.Injective rVec := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [rVec] at hij <;>
        first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
    have hrVec_mem : ∀ c : Fin 3, rVec c ∈ e := fun c ↦ by fin_cases c <;> simp [rVec, e]
    have hmem_e : ∀ w : V, w ∈ e ↔ ∃ c : Fin 3, w = rVec c := fun w ↦ by
      simp only [e, mem_insert, mem_singleton]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
        fun ⟨c, h⟩ ↦ by subst h; fin_cases c <;> simp [rVec]⟩
    have hex_col : ∀ i j : Fin 4, i ≠ j →
        ∃ c : Fin 3, ({(u i).val, (u j).val, rVec c} : Finset V) ∈ H.edges := fun i j hij ↦ by
      obtain ⟨r, hre, hm⟩ :=
        ((hG_adj (u i) (u j)).mp (hK.isClique (hu_mem i) (hu_mem j) (hu_inj.ne hij))).2
      obtain ⟨c, rfl⟩ := (hmem_e r).mp hre; exact ⟨c, hm⟩
    let col : Fin 4 → Fin 4 → Fin 3 := fun i j ↦
      if hij : i = j then 0 else (hex_col i j hij).choose
    have hcol_edge : ∀ i j : Fin 4, i ≠ j →
        ({(u i).val, (u j).val, rVec (col i j)} : Finset V) ∈ H.edges := fun i j hij ↦ by
      simp only [col, dite_eq_right (fun h ↦ absurd h hij)]; exact (hex_col i j hij).choose_spec
    have hcol_sym : ∀ i j : Fin 4, col i j = col j i := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · exact hrVec_inj (hlink_unique (u i) (u j) (hu_inj.ne hij) _ (hrVec_mem _) _ (hrVec_mem _)
          (hcol_edge i j hij) ((triple_swap12 (u j).val (u i).val _) ▸ hcol_edge j i (Ne.symm hij)))
    have no_wedge : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d →
        col a b = col a d → col a b = col b d := fun a b d hab had hbd heq_ab_ad ↦ by
      by_contra hne_col; set c₁ := col a b; set c₂ := col b d
      have hnot : ∀ k : Fin 4, ∀ c : Fin 3, (u k).val ≠ rVec c :=
        fun k c h ↦ (mem_sdiff.mp (u k).property).2 (h ▸ hrVec_mem c)
      exact not_embeds_generalizedTriangle_elim hfree
        (hnot a c₁) (fun h ↦ hu_inj.ne hab (Subtype.ext h)) (fun h ↦ hu_inj.ne had (Subtype.ext h))
        (hnot a c₂) (hnot b c₁).symm (hnot d c₁).symm (hrVec_inj.ne hne_col)
        (fun h ↦ hu_inj.ne hbd (Subtype.ext h)) (hnot b c₂) (hnot d c₂)
        ((triple_swap23 (u a).val (u b).val (rVec c₁)) ▸ hcol_edge a b hab)
        ((triple_swap23 (u a).val (u d).val (rVec c₁)) ▸ (heq_ab_ad ▸ hcol_edge a d had))
        (hcol_edge b d hbd)
    have hcol_tri : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        (col i j = col i k ∧ col i k = col j k) ∨
          (col i j ≠ col i k ∧ col i j ≠ col j k ∧ col i k ≠ col j k) := fun i j k hij hik hjk ↦ by
      by_cases h12 : col i j = col i k
      · exact Or.inl ⟨h12, h12.symm.trans (no_wedge i j k hij hik hjk h12)⟩
      · by_cases h13 : col i j = col j k
        · exact absurd ((hcol_sym i j).trans (no_wedge j i k hij.symm hjk hik
            ((hcol_sym j i).trans h13))) h12
        · by_cases h23 : col i k = col j k
          · exact absurd ((hcol_sym i k).trans (no_wedge k i j hik.symm hjk.symm hij
              ((hcol_sym k i).trans (h23.trans (hcol_sym j k))))).symm h12
          · exact Or.inr ⟨h12, h13, h23⟩
    let Kval : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
    have hKval_card : #Kval = 4 := (card_map _).trans hK.card_eq
    have hdisj_Ke : Disjoint Kval e := disjoint_left.mpr fun w hwK hwe ↦ by
      rcases Finset.mem_map.mp hwK with ⟨⟨w', hw'⟩, _, rfl⟩; exact (mem_sdiff.mp hw').2 hwe
    have hn_ge_7 : 7 ≤ Fintype.card V := by
      have h7 : #(Kval ∪ e) = 7 := by rw [card_union_of_disjoint hdisj_Ke, hKval_card, he_card]
      rw [← h7]; exact (card_le_card (subset_univ _)).trans_eq card_univ
    have hmem_Kval : ∀ w : V, w ∈ Kval ↔ ∃ i : Fin 4, w = (u i).val := fun w ↦ by
      rw [Finset.mem_map]
      refine ⟨fun ⟨w', hwK, hw⟩ ↦ ?_, fun ⟨i, hw⟩ ↦ ⟨u i, hu_mem i, hw.symm⟩⟩
      rw [hK_eq] at hwK; simp only [mem_insert, mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl
      exacts [⟨0, hw.symm⟩, ⟨1, hw.symm⟩, ⟨2, hw.symm⟩, ⟨3, hw.symm⟩]
    rcases k4_coloring_dichotomy col hcol_sym hcol_tri with ⟨c, hmono⟩ | hproper
    · let S : Finset V := insert (rVec c) Kval
      have hS_card : #S = 5 := by
        rw [card_insert_of_notMem (Finset.disjoint_left.mp hdisj_Ke.symm (hrVec_mem c)), hKval_card]
      have hdense : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ z ∈ S, ({a, b, z} : Finset V) ∈ H.edges := by
        intro a ha b hb hab; rw [mem_insert, hmem_Kval] at ha hb
        rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
        · exact absurd rfl hab
        · obtain ⟨i, _, _, hji, _⟩ := fin4_others j
          exact ⟨(u i).val, mem_insert.mpr (Or.inr ((hmem_Kval _).mpr ⟨i, rfl⟩)),
            (triple_rot (u j).val (u i).val (rVec c)) ▸ (hmono j i hji ▸ hcol_edge j i hji)⟩
        · obtain ⟨j, _, _, hij, _⟩ := fin4_others i
          exact ⟨(u j).val, mem_insert.mpr (Or.inr ((hmem_Kval _).mpr ⟨j, rfl⟩)),
            (triple_swap23 (u i).val (u j).val (rVec c)) ▸ (hmono i j hij ▸ hcol_edge i j hij)⟩
        · have hij : i ≠ j := fun h ↦ hab (congrArg (fun k ↦ (u k).val) h)
          exact ⟨rVec c, mem_insert_self _ _, hmono i j hij ▸ hcol_edge i j hij⟩
      exact ⟨S, Or.inr (Or.inl hS_card), hdense,
        sum_degree_le_of_dense_subset_five_or_seven hfree hn_ge_7 (Or.inl hS_card) hdense⟩
    · let S : Finset V := Kval ∪ e
      have hS_card : #S = 7 := by rw [card_union_of_disjoint hdisj_Ke, hKval_card, he_card]
      have hdense : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ z ∈ S, ({a, b, z} : Finset V) ∈ H.edges := by
        intro a ha b hb hab; rw [mem_union, hmem_Kval, hmem_e] at ha hb
        rcases ha with ⟨i, rfl⟩ | ⟨c₁, rfl⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨c₂, rfl⟩
        · exact ⟨rVec (col i j), mem_union_right _ (hrVec_mem _),
            hcol_edge i j fun h ↦ hab (congrArg (fun k ↦ (u k).val) h)⟩
        · obtain ⟨j, hij, hcol_ij⟩ := hproper i c₂
          exact ⟨(u j).val, mem_union_left _ ((hmem_Kval _).mpr ⟨j, rfl⟩),
            (triple_swap23 (u i).val (u j).val (rVec c₂)) ▸ (hcol_ij ▸ hcol_edge i j hij)⟩
        · obtain ⟨i, hji, hcol_ji⟩ := hproper j c₁
          exact ⟨(u i).val, mem_union_left _ ((hmem_Kval _).mpr ⟨i, rfl⟩),
            (triple_rot (u j).val (u i).val (rVec c₁)) ▸ (hcol_ji ▸ hcol_edge j i hji)⟩
        · obtain ⟨c₃, hc3e, _, _, he_eq⟩ := third_of_triple he_card
            (hrVec_inj.ne fun h ↦ hab (congrArg rVec h)) (hrVec_mem c₁) (hrVec_mem c₂)
          exact ⟨c₃, mem_union_right _ hc3e, he_eq ▸ heH⟩
      exact ⟨S, Or.inr (Or.inr hS_card), hdense,
        sum_degree_le_of_dense_subset_five_or_seven hfree hn_ge_7 (Or.inr hS_card) hdense⟩

/-! ### 4. Asymptotic Turán Upper Bound for `F_5`-Free 3-Graphs -/

private lemma step_bound_of_size_three_five_seven (n s : ℕ) (hsn : s ≤ n)
    (hs : s = 3 ∨ s = 5 ∨ s = 7) :
    (if s = 3 then (2 / 3 : ℝ) else 1) * (((n - s).choose 2 : ℕ) : ℝ) + 60 * (n : ℝ) ≤
      (2 / 9 : ℝ) * (((n.choose 3 : ℕ) : ℝ) - (((n - s).choose 3 : ℕ) : ℝ)) +
        25 * ((n : ℝ) ^ 2 - ((n - s : ℕ) : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsn
  rw [Nat.add_sub_cancel_left, cast_choose_two_all m, cast_choose_three_all (s + m),
    cast_choose_three_all m]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases hs with rfl | rfl | rfl
  · simp only [↓reduceIte]; push_cast; nlinarith [sq_nonneg (m : ℝ)]
  · simp only [show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]; push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 585)]
  · simp only [show (7 : ℕ) ≠ 3 by decide, ↓reduceIte]; push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 135 / 2)]

universe u in
/-- **Asymptotic Turán upper bound for `F_5`-free 3-graphs**: every `F_5`-free 3-uniform hypergraph
`H` on a finite vertex type `V` satisfies
`#H.edges ≤ (2 / 9) * (Fintype.card V).choose 3 + 25 * (Fintype.card V) ^ 2`. -/
theorem card_edges_le_two_ninths_choose_three_add_of_not_embeds_generalizedTriangle
    {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    (hfree : ¬ generalizedTriangle.Embeds H) :
    (#H.edges : ℝ) ≤
      (2 / 9 : ℝ) * ((Fintype.card V).choose 3 : ℝ) + 25 * (Fintype.card V : ℝ) ^ 2 := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ (K : UniformHypergraph 3 W), ¬ generalizedTriangle.Embeds K →
        (#K.edges : ℝ) ≤ (2 / 9 : ℝ) * (n.choose 3 : ℝ) + 25 * (n : ℝ) ^ 2 from
    hmain (Fintype.card V) rfl H hfree
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ hcardW K hKfree
    rcases K.edges.eq_empty_or_nonempty with hempty | hne
    · rw [hempty, card_empty, Nat.cast_zero]; positivity
    · obtain ⟨S, hS_sizes, _, hS_deg⟩ :=
        exists_dense_subset_sum_degree_le_of_not_embeds_generalizedTriangle K hKfree hne
      have hS_le_n : #S ≤ n := by
        rw [← hcardW]; exact (card_le_card (subset_univ S)).trans_eq card_univ
      have hS_pos : 0 < #S := by rcases hS_sizes with h | h | h <;> omega
      let W' := {w : W // w ∉ S}
      have hcardW' : Fintype.card W' = n - #S := by
        rw [Fintype.card_of_subtype (univ \ S) (fun x ↦ by simp),
          card_sdiff_of_subset (subset_univ S), card_univ, hcardW]
      let K' : UniformHypergraph 3 W' :=
        { edges := (univ.powersetCard 3).filter fun e' ↦
            e'.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.edges
          edge_card := fun _ he' ↦ (mem_powersetCard.mp (mem_filter.mp he').1).2 }
      have hK'_free : ¬ generalizedTriangle.Embeds K' := by
        rw [embeds_iff]; rintro ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
        refine hKfree (embeds_iff.mpr ⟨Subtype.val ∘ f,
          isEmbed_iff.mpr ⟨Subtype.val_injective.comp hinj, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩)
        have heq_map : (e₀.image f).map ⟨Subtype.val, Subtype.val_injective⟩ =
            e₀.image (Subtype.val ∘ f) := by ext w; simp [Function.comp]
        rw [← heq_map]; exact (mem_filter.mp (hhom.image_mem he₀)).2
      have ih_K' := ih (n - #S) (Nat.sub_lt (by omega) hS_pos) hcardW' K' hK'_free
      have hedges_split : #K.edges ≤ #K'.edges + ∑ v ∈ S, K.degree v := by
        rw [← card_filter_add_card_filter_not (fun f ↦ Disjoint f S)]
        apply Nat.add_le_add
        · have hsub : K.edges.filter (fun f ↦ Disjoint f S) ⊆
              K'.edges.image (fun e' ↦ e'.map ⟨Subtype.val, Subtype.val_injective⟩) := fun f hf ↦ by
            rw [mem_filter] at hf
            have hmap_eq : (univ.filter fun w : W' ↦ w.val ∈ f).map
                ⟨Subtype.val, Subtype.val_injective⟩ = f := by
              ext x; simp only [Finset.mem_map, mem_filter, mem_univ, true_and,
                Function.Embedding.coeFn_mk, Subtype.exists]
              exact ⟨by rintro ⟨_, _, hxf, rfl⟩; exact hxf,
                fun hxf ↦ ⟨x, Finset.disjoint_left.mp hf.2 hxf, hxf, rfl⟩⟩
            exact mem_image.mpr ⟨univ.filter fun w : W' ↦ w.val ∈ f, mem_filter.mpr
              ⟨mem_powersetCard.mpr ⟨subset_univ _, by
                rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap_eq]
                exact K.edge_card f hf.1⟩, hmap_eq.symm ▸ hf.1⟩, hmap_eq⟩
          exact (card_le_card hsub).trans card_image_le
        · rw [sum_degree_eq_sum_card_inter, card_eq_sum_ones, sum_filter]
          refine sum_le_sum fun f _ ↦ ?_
          by_cases hdisj : Disjoint f S
          · simp [hdisj]
          · obtain ⟨x, hxf, hxS⟩ := not_disjoint_iff.mp hdisj
            simp only [hdisj, not_false_eq_true, ↓reduceIte]
            exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxf, hxS⟩⟩
      have hedges_real : (#K.edges : ℝ) ≤ (#K'.edges : ℝ) + ∑ v ∈ S, (K.degree v : ℝ) := by
        simpa [Nat.cast_sum] using (Nat.cast_le.mpr hedges_split :
          (#K.edges : ℝ) ≤ ((#K'.edges + ∑ v ∈ S, K.degree v : ℕ) : ℝ))
      rw [hcardW] at hS_deg
      have hstep := step_bound_of_size_three_five_seven n #S hS_le_n hS_sizes
      linarith

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- Positive witness: `generalizedTriangle` embeds into itself. -/
theorem embeds_generalizedTriangle_self : generalizedTriangle.Embeds generalizedTriangle :=
  embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, generalizedTriangle.isHom_id⟩⟩

/-- Negative witness: `generalizedTriangle` does not embed into `balancedTripartite3 6`. -/
theorem not_embeds_generalizedTriangle_balancedTripartite3_six :
    ¬ generalizedTriangle.Embeds (balancedTripartite3 6) :=
  not_embeds_generalizedTriangle_balancedTripartite3 6

/-- Negative witness: the complete 3-uniform hypergraph `complete 3 (Fin 5)` is not cancellative. -/
theorem not_isCancellative_complete_fin5 : ¬ (complete 3 (Fin 5)).IsCancellative :=
  fun h ↦ ((isCancellative_iff_not_embeds _).mp h).1 (embeds_iff.mpr ⟨id, isEmbed_iff.mpr
    ⟨Function.injective_id, isHom_complete_right_of_injective Function.injective_id⟩⟩)

/-- Positive witness: `balancedTripartite3 6` on `Fin 6` is cancellative and has `8` hyperedges. -/
theorem isCancellative_balancedTripartite3_six :
    (balancedTripartite3 6).IsCancellative ∧ #(balancedTripartite3 6).edges = 8 :=
  ⟨isCancellative_balancedTripartite3 6, by
    rw [card_edges_balancedTripartite3, balancedTripartiteCount_def]⟩
end Witnesses

end TauCeti.UniformHypergraph
