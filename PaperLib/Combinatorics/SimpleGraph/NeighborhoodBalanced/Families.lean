/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

/-!
# Generalized Petersen and Bistar Graph Families

This module defines and develops basic structural, adjacency, neighborhood, and degree properties
for two infinite families of finite simple graphs, proved using only standard Lean axioms:

1. **Generalized Petersen graphs `PaperLib.SimpleGraph.generalizedPetersen n d`** ($GP(n, d)$) on
   `Fin n × Bool`, consisting of an outer cycle `SimpleGraph.cycleGraph n` on `(i, false)`, inner
   chords joining `(i, true)` to `(i ± d, true)` when distinct, and spokes `(i, false) - (i, true)`.
   We prove decidable adjacency, `@[simp, grind =]` adjacency characterizations, the isomorphism
   `GP(5, 2) ≃g SimpleGraph.petersenGraph`, exact neighbor finsets, and `3`-regularity whenever
   `1 ≤ d` and `2 * d + 1 ≤ n`, together with the sharp boundary witness `GP(4, 2)` of inner
   degree `2` and the prism witness `GP(5, 1)`.
2. **Bistar graphs `PaperLib.SimpleGraph.bistar m n`** ($B(m, n)$) on `Bool ⊕ (Fin m ⊕ Fin n)`,
   obtained from a central edge `Sum.inl false - Sum.inl true` by attaching `m` pendant leaves to
   `Sum.inl false` and `n` pendant leaves to `Sum.inl true`. We prove decidable adjacency,
   `@[simp, grind =]` adjacency characterizations, exact neighbor finsets and vertex degrees for
   all `m, n : ℕ`, the swap isomorphism `B(m, n) ≃g B(n, m)`, and concrete degree witnesses on
   `B(5, 6)`.

## Main definitions

* `PaperLib.SimpleGraph.generalizedPetersen`: the generalized Petersen graph $GP(n, d)$ on
  `Fin n × Bool`.
* `PaperLib.SimpleGraph.instDecidableRelGeneralizedPetersenAdj`: decidable adjacency for
  `PaperLib.SimpleGraph.generalizedPetersen`.
* `PaperLib.SimpleGraph.generalizedPetersenFiveTwoIsoPetersenGraph`: graph isomorphism
  `generalizedPetersen 5 2 ≃g petersenGraph`.
* `PaperLib.SimpleGraph.bistar`: the bistar graph $B(m, n)$ on `Bool ⊕ (Fin m ⊕ Fin n)`.
* `PaperLib.SimpleGraph.instDecidableRelBistarAdj`: decidable adjacency for
  `PaperLib.SimpleGraph.bistar`.
* `PaperLib.SimpleGraph.bistarCommIso`: swap isomorphism `bistar m n ≃g bistar n m`.

## Main results

* `PaperLib.SimpleGraph.generalizedPetersen_def`,
  `PaperLib.SimpleGraph.generalizedPetersen_adj`,
  `PaperLib.SimpleGraph.generalizedPetersen_adj_outer`,
  `PaperLib.SimpleGraph.generalizedPetersen_adj_inner`,
  `PaperLib.SimpleGraph.generalizedPetersen_adj_spoke`,
  `PaperLib.SimpleGraph.generalizedPetersen_adj_spoke_symm`: adjacency API for
  `PaperLib.SimpleGraph.generalizedPetersen`.
* `PaperLib.SimpleGraph.generalizedPetersenFiveTwoIsoPetersenGraph_apply`,
  `PaperLib.SimpleGraph.generalizedPetersenFiveTwoIsoPetersenGraph_symm_apply`: evaluation lemmas
  for `PaperLib.SimpleGraph.generalizedPetersenFiveTwoIsoPetersenGraph`.
* `PaperLib.SimpleGraph.neighborFinset_generalizedPetersen_outer`,
  `PaperLib.SimpleGraph.degree_generalizedPetersen_outer`,
  `PaperLib.SimpleGraph.neighborFinset_generalizedPetersen_inner`,
  `PaperLib.SimpleGraph.degree_generalizedPetersen_inner`,
  `PaperLib.SimpleGraph.isRegularOfDegree_generalizedPetersen`: exact neighborhoods, degrees, and
  `3`-regularity for `1 ≤ d` and `2 * d + 1 ≤ n`.
* `PaperLib.SimpleGraph.isRegularOfDegree_generalizedPetersen_five_one`,
  `PaperLib.SimpleGraph.degree_generalizedPetersen_four_two_inner`: concrete regular and
  non-regular boundary witnesses.
* `PaperLib.SimpleGraph.bistar_def`, `PaperLib.SimpleGraph.bistar_adj`,
  `PaperLib.SimpleGraph.bistar_adj_inl`, `PaperLib.SimpleGraph.bistar_adj_inl_leafLeft`,
  `PaperLib.SimpleGraph.bistar_adj_leafLeft_inl`, `PaperLib.SimpleGraph.bistar_adj_inl_leafRight`,
  `PaperLib.SimpleGraph.bistar_adj_leafRight_inl`, `PaperLib.SimpleGraph.bistar_adj_inr`,
  `PaperLib.SimpleGraph.bistar_adj_inl_false_leafLeft`,
  `PaperLib.SimpleGraph.bistar_adj_inl_true_leafRight`: adjacency API for
  `PaperLib.SimpleGraph.bistar`.
* `PaperLib.SimpleGraph.neighborFinset_bistar_center_false`,
  `PaperLib.SimpleGraph.neighborFinset_bistar_center_true`,
  `PaperLib.SimpleGraph.neighborFinset_bistar_leaf_left`,
  `PaperLib.SimpleGraph.neighborFinset_bistar_leaf_right`,
  `PaperLib.SimpleGraph.degree_bistar_center_false`,
  `PaperLib.SimpleGraph.degree_bistar_center_true`,
  `PaperLib.SimpleGraph.degree_bistar_leaf_left`,
  `PaperLib.SimpleGraph.degree_bistar_leaf_right`: exact neighbor finsets and vertex degrees of
  `PaperLib.SimpleGraph.bistar`.
* `PaperLib.SimpleGraph.bistarCommIso_apply_inl`,
  `PaperLib.SimpleGraph.bistarCommIso_apply_leafLeft`,
  `PaperLib.SimpleGraph.bistarCommIso_apply_leafRight`, `PaperLib.SimpleGraph.bistarCommIso_symm`:
  evaluation and inverse lemmas for `PaperLib.SimpleGraph.bistarCommIso`.
* `PaperLib.SimpleGraph.degree_bistar_five_six_center_false`,
  `PaperLib.SimpleGraph.degree_bistar_five_six_center_true`,
  `PaperLib.SimpleGraph.degree_bistar_five_six_leaf_left`,
  `PaperLib.SimpleGraph.degree_bistar_five_six_leaf_right`: concrete degree witnesses on
  `bistar 5 6`.

## References

* Mark E. Watkins, *A theorem on Tait colorings with an application to the generalized Petersen
  graphs*, J. Combinatorial Theory 6 (1969), no. 2, 152–164.
  DOI: `10.1016/s0021-9800(69)80116-x`.
* Roberto Frucht, Jack E. Graver, and Mark E. Watkins, *The groups of the generalized Petersen
  graphs*, Math. Proc. Cambridge Philos. Soc. 70 (1971), no. 2, 211–218.
  DOI: `10.1017/s0305004100049811`.
* Reinhard Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer,
  Berlin, 2017. DOI: `10.1007/978-3-662-53622-3`.
* Gary Chartrand, Linda Lesniak, and Ping Zhang, *Graphs & Digraphs*, 6th ed., Chapman and
  Hall/CRC, Boca Raton, FL, 2015. DOI: `10.1201/b19731`.
* Maurice Genevieva Almeida, *Quasi Neighborhood Balanced Coloring of Graphs*, arXiv:2512.24293
  (2025) (source licensed under CC BY 4.0).

## Tags

generalized Petersen graph, Petersen graph, cubic graph, bistar, double star, graph family
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Generalized Petersen Graphs -/

section GeneralizedPetersen

open scoped Fin.NatCast

/-- The **generalized Petersen graph** $GP(n, d)$ on `Fin n × Bool`, consisting of an outer cycle
`cycleGraph n` on vertices `(i, false)`, inner edges joining `(i, true)` to `(i ± d, true)` when
distinct, and spoke edges joining `(i, false)` to `(i, true)`. -/
@[expose]
def generalizedPetersen (n d : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj x y :=
    match x.2, y.2 with
    | false, false => (cycleGraph n).Adj x.1 y.1
    | true, true =>
      have : NeZero n := x.1.neZero
      x.1 ≠ y.1 ∧ (y.1 = x.1 + (d : Fin n) ∨ x.1 = y.1 + (d : Fin n))
    | false, true => x.1 = y.1
    | true, false => x.1 = y.1
  symm.symm x y := by
    rcases x with ⟨i, b₁⟩
    rcases y with ⟨j, b₂⟩
    cases b₁ <;> cases b₂
    · exact (cycleGraph n).symm.symm i j
    · exact Eq.symm
    · exact Eq.symm
    · exact fun ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩
  loopless.irrefl x := by
    rcases x with ⟨i, b⟩
    cases b
    · exact (cycleGraph n).loopless.irrefl i
    · exact fun ⟨hne, _⟩ ↦ hne rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.generalizedPetersen`. -/
instance instDecidableRelGeneralizedPetersenAdj (n d : ℕ) :
    DecidableRel (generalizedPetersen n d).Adj := by
  intro x y
  rcases x with ⟨i, b₁⟩
  rcases y with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> dsimp [generalizedPetersen] <;> infer_instance

/-- Definitional characterization of adjacency in `PaperLib.SimpleGraph.generalizedPetersen`. -/
lemma generalizedPetersen_def (n d : ℕ) (x y : Fin n × Bool) :
    (generalizedPetersen n d).Adj x y =
      match x.2, y.2 with
      | false, false => (cycleGraph n).Adj x.1 y.1
      | true, true =>
        have : NeZero n := x.1.neZero
        x.1 ≠ y.1 ∧ (y.1 = x.1 + (d : Fin n) ∨ x.1 = y.1 + (d : Fin n))
      | false, true => x.1 = y.1
      | true, false => x.1 = y.1 := rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.generalizedPetersen`. -/
lemma generalizedPetersen_adj (n d : ℕ) (x y : Fin n × Bool) :
    (generalizedPetersen n d).Adj x y ↔
      match x.2, y.2 with
      | false, false => (cycleGraph n).Adj x.1 y.1
      | true, true =>
        have : NeZero n := x.1.neZero
        x.1 ≠ y.1 ∧ (y.1 = x.1 + (d : Fin n) ∨ x.1 = y.1 + (d : Fin n))
      | false, true => x.1 = y.1
      | true, false => x.1 = y.1 := Iff.rfl

/-- Outer-cycle adjacency in `PaperLib.SimpleGraph.generalizedPetersen`. -/
@[simp, grind =]
lemma generalizedPetersen_adj_outer (n d : ℕ) (i j : Fin n) :
    (generalizedPetersen n d).Adj (i, false) (j, false) ↔ (cycleGraph n).Adj i j := Iff.rfl

/-- Inner-chord adjacency in `PaperLib.SimpleGraph.generalizedPetersen`. -/
@[simp, grind =]
lemma generalizedPetersen_adj_inner (n d : ℕ) [NeZero n] (i j : Fin n) :
    (generalizedPetersen n d).Adj (i, true) (j, true) ↔
      i ≠ j ∧ (j = i + (d : Fin n) ∨ i = j + (d : Fin n)) := Iff.rfl

/-- Spoke adjacency from an outer vertex to an inner vertex in
`PaperLib.SimpleGraph.generalizedPetersen`. -/
@[simp, grind =]
lemma generalizedPetersen_adj_spoke (n d : ℕ) (i j : Fin n) :
    (generalizedPetersen n d).Adj (i, false) (j, true) ↔ i = j := Iff.rfl

/-- Spoke adjacency from an inner vertex to an outer vertex in
`PaperLib.SimpleGraph.generalizedPetersen`. -/
@[simp, grind =]
lemma generalizedPetersen_adj_spoke_symm (n d : ℕ) (i j : Fin n) :
    (generalizedPetersen n d).Adj (i, true) (j, false) ↔ i = j := Iff.rfl

/-- The generalized Petersen graph $GP(5, 2)$ is isomorphic to `SimpleGraph.petersenGraph`. -/
@[expose]
def generalizedPetersenFiveTwoIsoPetersenGraph : generalizedPetersen 5 2 ≃g petersenGraph where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro ⟨i, b₁⟩ ⟨j, b₂⟩
    cases b₁ <;> cases b₂
    · simp only [Equiv.refl_apply, petersenGraph_adj, generalizedPetersen_adj_outer,
        cycleGraph_adj, sub_eq_iff_eq_add, add_comm (1 : Fin 5)]
      exact or_comm
    · simp only [Equiv.refl_apply, petersenGraph_adj, generalizedPetersen_adj_spoke]
    · simp only [Equiv.refl_apply, petersenGraph_adj, generalizedPetersen_adj_spoke_symm]
    · simp only [Equiv.refl_apply, petersenGraph_adj, generalizedPetersen_adj_inner]
      fin_cases i <;> fin_cases j <;> decide

/-- Forward evaluation of `generalizedPetersenFiveTwoIsoPetersenGraph`. -/
@[simp, grind =]
lemma generalizedPetersenFiveTwoIsoPetersenGraph_apply (x : Fin 5 × Bool) :
    generalizedPetersenFiveTwoIsoPetersenGraph x = x := rfl

/-- Inverse evaluation of `generalizedPetersenFiveTwoIsoPetersenGraph`. -/
@[simp, grind =]
lemma generalizedPetersenFiveTwoIsoPetersenGraph_symm_apply (x : Fin 5 × Bool) :
    generalizedPetersenFiveTwoIsoPetersenGraph.symm x = x := rfl

/-- Exact neighbor finset of an outer vertex `(i, false)` in
`PaperLib.SimpleGraph.generalizedPetersen n d` whenever `2 ≤ n`. -/
theorem neighborFinset_generalizedPetersen_outer (n d : ℕ) [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (generalizedPetersen n d).neighborFinset (i, false) =
      {(i + 1, false), (i - 1, false), (i, true)} := by
  ext ⟨j, b⟩
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hnb : j ∈ (cycleGraph (m + 2)).neighborSet i ↔ j = i - 1 ∨ j = i + 1 := by
      rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    simpa [mem_neighborSet, or_comm] using hnb
  · simp [eq_comm]

/-- Every outer vertex `(i, false)` of `PaperLib.SimpleGraph.generalizedPetersen n d` has degree
`3` whenever `3 ≤ n`. -/
theorem degree_generalizedPetersen_outer (n d : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (generalizedPetersen n d).degree (i, false) = 3 := by
  have : NeZero n := ⟨by omega⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedPetersen_outer n d (by omega) i]
  have h12 : (i + 1, false) ≠ (i - 1, false) := by
    intro h
    have heq : i + 1 = i - 1 := congrArg Prod.fst h
    rw [eq_sub_iff_add_eq, add_assoc] at heq
    have h2 : (1 + 1 : Fin n) = 0 := add_left_cancel (a := i) (by simpa using heq)
    have hval : ((1 + 1 : Fin n).val) = 0 := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
    omega
  rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

private lemma fin_natCast_ne_zero {n d : ℕ} [NeZero n] (hd : 1 ≤ d) (hdn : d < n) :
    (d : Fin n) ≠ 0 := by
  intro h
  have hval : ((d : Fin n) : ℕ) = 0 := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hdn] at hval
  omega

/-- Exact neighbor finset of an inner vertex `(i, true)` in
`PaperLib.SimpleGraph.generalizedPetersen n d` whenever `1 ≤ d` and `d < n`. -/
theorem neighborFinset_generalizedPetersen_inner (n d : ℕ) [NeZero n] (hd : 1 ≤ d) (hdn : d < n)
    (i : Fin n) :
    (generalizedPetersen n d).neighborFinset (i, true) =
      {(i + (d : Fin n), true), (i - (d : Fin n), true), (i, false)} := by
  have hd0 : (d : Fin n) ≠ 0 := fin_natCast_ne_zero hd hdn
  ext ⟨j, b⟩
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b
  · simp [eq_comm]
  · simp only [generalizedPetersen_adj_inner, Bool.true_eq_false, and_true, and_false, or_false]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right _ _).symm
    · rintro (rfl | rfl)
      · refine ⟨fun h ↦ hd0 ?_, Or.inl rfl⟩
        exact add_left_cancel (a := i) (by simpa using h.symm)
      · refine ⟨fun h ↦ hd0 ?_, Or.inr (sub_add_cancel i _).symm⟩
        have heq : i - (d : Fin n) + (d : Fin n) = i + (d : Fin n) :=
          congrArg (· + (d : Fin n)) h.symm
        rw [sub_add_cancel] at heq
        exact add_left_cancel (a := i) (by simpa using heq)

/-- Every inner vertex `(i, true)` of `PaperLib.SimpleGraph.generalizedPetersen n d` has degree `3`
whenever `1 ≤ d` and `2 * d + 1 ≤ n`. -/
theorem degree_generalizedPetersen_inner (n d : ℕ) (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ n) (i : Fin n) :
    (generalizedPetersen n d).degree (i, true) = 3 := by
  have : NeZero n := ⟨by omega⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedPetersen_inner n d hd (by omega) i]
  have h12 : (i + (d : Fin n), true) ≠ (i - (d : Fin n), true) := by
    intro h
    have heq : i + (d : Fin n) = i - (d : Fin n) := congrArg Prod.fst h
    rw [eq_sub_iff_add_eq, add_assoc] at heq
    have h2 : (d : Fin n) + (d : Fin n) = 0 := add_left_cancel (a := i) (by simpa using heq)
    have hval : (((d : Fin n) + (d : Fin n) : Fin n).val) = 0 := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : d < n),
      Nat.mod_eq_of_lt (by omega : d + d < n)] at hval
    omega
  rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-- The generalized Petersen graph $GP(n, d)$ is $3$-regular whenever `1 ≤ d` and
`2 * d + 1 ≤ n`. -/
theorem isRegularOfDegree_generalizedPetersen (n d : ℕ) (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ n) :
    (generalizedPetersen n d).IsRegularOfDegree 3 := by
  rintro ⟨i, b⟩
  cases b
  · exact degree_generalizedPetersen_outer n d (by omega) i
  · exact degree_generalizedPetersen_inner n d hd (by omega) i

/-- Concrete regularity witness: the prism graph $GP(5, 1)$ is $3$-regular. -/
theorem isRegularOfDegree_generalizedPetersen_five_one :
    (generalizedPetersen 5 1).IsRegularOfDegree 3 :=
  isRegularOfDegree_generalizedPetersen 5 1 (by omega) (by omega)

/-- Sharpness witness for the `2 * d + 1 ≤ n` regularity bound: in $GP(4, 2)$, inner vertices
have degree `2` rather than `3`. -/
theorem degree_generalizedPetersen_four_two_inner :
    (generalizedPetersen 4 2).degree (0, true) = 2 := by
  decide

end GeneralizedPetersen

/-! ### 2. Bistar Graphs -/

section Bistar

/-- The **bistar graph** $B(m, n)$ on `Bool ⊕ (Fin m ⊕ Fin n)`, consisting of the central edge
joining `Sum.inl false` and `Sum.inl true`, together with `m` pendant leaves `Sum.inr (Sum.inl i)`
adjacent to `Sum.inl false` and `n` pendant leaves `Sum.inr (Sum.inr j)` adjacent to
`Sum.inl true`. -/
@[expose]
def bistar (m n : ℕ) : SimpleGraph (Bool ⊕ (Fin m ⊕ Fin n)) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inl a, Sum.inr (Sum.inl _) => a = false
    | Sum.inr (Sum.inl _), Sum.inl a => a = false
    | Sum.inl a, Sum.inr (Sum.inr _) => a = true
    | Sum.inr (Sum.inr _), Sum.inl a => a = true
    | Sum.inr _, Sum.inr _ => False
  symm.symm x y := by
    rcases x with a | (i | j) <;> rcases y with b | (k | l)
    · exact ne_comm.mp
    · exact id
    · exact id
    · exact id
    · exact id
    · exact id
    · exact id
    · exact id
    · exact id
  loopless.irrefl x := by
    rcases x with a | (i | j)
    · exact fun h ↦ h rfl
    · exact id
    · exact id

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.bistar`. -/
instance instDecidableRelBistarAdj (m n : ℕ) : DecidableRel (bistar m n).Adj := by
  intro x y
  rcases x with a | (i | j) <;> rcases y with b | (k | l) <;> dsimp [bistar] <;> infer_instance

/-- Definitional characterization of adjacency in `PaperLib.SimpleGraph.bistar`. -/
lemma bistar_def (m n : ℕ) (x y : Bool ⊕ (Fin m ⊕ Fin n)) :
    (bistar m n).Adj x y =
      match x, y with
      | Sum.inl a, Sum.inl b => a ≠ b
      | Sum.inl a, Sum.inr (Sum.inl _) => a = false
      | Sum.inr (Sum.inl _), Sum.inl a => a = false
      | Sum.inl a, Sum.inr (Sum.inr _) => a = true
      | Sum.inr (Sum.inr _), Sum.inl a => a = true
      | Sum.inr _, Sum.inr _ => False := rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.bistar`. -/
lemma bistar_adj (m n : ℕ) (x y : Bool ⊕ (Fin m ⊕ Fin n)) :
    (bistar m n).Adj x y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => a ≠ b
      | Sum.inl a, Sum.inr (Sum.inl _) => a = false
      | Sum.inr (Sum.inl _), Sum.inl a => a = false
      | Sum.inl a, Sum.inr (Sum.inr _) => a = true
      | Sum.inr (Sum.inr _), Sum.inl a => a = true
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

/-- Adjacency between the two center vertices of `PaperLib.SimpleGraph.bistar`. -/
@[simp, grind =]
lemma bistar_adj_inl (m n : ℕ) (a b : Bool) :
    (bistar m n).Adj (Sum.inl a) (Sum.inl b) ↔ a ≠ b := Iff.rfl

/-- Adjacency between a center vertex and a left leaf of `PaperLib.SimpleGraph.bistar`. -/
@[simp, grind =]
lemma bistar_adj_inl_leafLeft (m n : ℕ) (a : Bool) (i : Fin m) :
    (bistar m n).Adj (Sum.inl a) (Sum.inr (Sum.inl i)) ↔ a = false := Iff.rfl

/-- Adjacency between a left leaf and a center vertex of `PaperLib.SimpleGraph.bistar`. -/
@[simp, grind =]
lemma bistar_adj_leafLeft_inl (m n : ℕ) (i : Fin m) (a : Bool) :
    (bistar m n).Adj (Sum.inr (Sum.inl i)) (Sum.inl a) ↔ a = false := Iff.rfl

/-- Adjacency between a center vertex and a right leaf of `PaperLib.SimpleGraph.bistar`. -/
@[simp, grind =]
lemma bistar_adj_inl_leafRight (m n : ℕ) (a : Bool) (j : Fin n) :
    (bistar m n).Adj (Sum.inl a) (Sum.inr (Sum.inr j)) ↔ a = true := Iff.rfl

/-- Adjacency between a right leaf and a center vertex of `PaperLib.SimpleGraph.bistar`. -/
@[simp, grind =]
lemma bistar_adj_leafRight_inl (m n : ℕ) (j : Fin n) (a : Bool) :
    (bistar m n).Adj (Sum.inr (Sum.inr j)) (Sum.inl a) ↔ a = true := Iff.rfl

/-- Leaves of `PaperLib.SimpleGraph.bistar` are pairwise non-adjacent. -/
@[simp, grind =]
lemma bistar_adj_inr (m n : ℕ) (x y : Fin m ⊕ Fin n) :
    (bistar m n).Adj (Sum.inr x) (Sum.inr y) ↔ False := by
  rcases x with i | j <;> rcases y with k | l <;> exact Iff.rfl

/-- The false center `Sum.inl false` is adjacent to every left leaf in
`PaperLib.SimpleGraph.bistar`. -/
lemma bistar_adj_inl_false_leafLeft (m n : ℕ) (i : Fin m) :
    (bistar m n).Adj (Sum.inl false) (Sum.inr (Sum.inl i)) := rfl

/-- The true center `Sum.inl true` is adjacent to every right leaf in
`PaperLib.SimpleGraph.bistar`. -/
lemma bistar_adj_inl_true_leafRight (m n : ℕ) (j : Fin n) :
    (bistar m n).Adj (Sum.inl true) (Sum.inr (Sum.inr j)) := rfl

/-- Exact neighbor finset of the center `Sum.inl false` in `PaperLib.SimpleGraph.bistar m n`. -/
theorem neighborFinset_bistar_center_false (m n : ℕ) :
    (bistar m n).neighborFinset (Sum.inl false) =
      insert (Sum.inl true) (Finset.univ.image fun i : Fin m ↦ Sum.inr (Sum.inl i)) := by
  ext x
  rcases x with b | (i | j)
  · cases b <;> simp
  · simp
  · simp

/-- Exact neighbor finset of the center `Sum.inl true` in `PaperLib.SimpleGraph.bistar m n`. -/
theorem neighborFinset_bistar_center_true (m n : ℕ) :
    (bistar m n).neighborFinset (Sum.inl true) =
      insert (Sum.inl false) (Finset.univ.image fun j : Fin n ↦ Sum.inr (Sum.inr j)) := by
  ext x
  rcases x with b | (i | j)
  · cases b <;> simp
  · simp
  · simp

/-- Exact neighbor finset of a left leaf `Sum.inr (Sum.inl i)` in
`PaperLib.SimpleGraph.bistar m n`. -/
theorem neighborFinset_bistar_leaf_left (m n : ℕ) (i : Fin m) :
    (bistar m n).neighborFinset (Sum.inr (Sum.inl i)) = {Sum.inl false} := by
  ext x
  rcases x with b | (k | l)
  · cases b <;> simp
  · simp
  · simp

/-- Exact neighbor finset of a right leaf `Sum.inr (Sum.inr j)` in
`PaperLib.SimpleGraph.bistar m n`. -/
theorem neighborFinset_bistar_leaf_right (m n : ℕ) (j : Fin n) :
    (bistar m n).neighborFinset (Sum.inr (Sum.inr j)) = {Sum.inl true} := by
  ext x
  rcases x with b | (k | l)
  · cases b <;> simp
  · simp
  · simp

/-- Exact degree of the center `Sum.inl false` in `PaperLib.SimpleGraph.bistar m n`. -/
theorem degree_bistar_center_false (m n : ℕ) :
    (bistar m n).degree (Sum.inl false) = m + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bistar_center_false,
    Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inl_injective (Sum.inr_injective h)]
  simp

/-- Exact degree of the center `Sum.inl true` in `PaperLib.SimpleGraph.bistar m n`. -/
theorem degree_bistar_center_true (m n : ℕ) :
    (bistar m n).degree (Sum.inl true) = n + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bistar_center_true,
    Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)]
  simp

/-- Every left leaf of `PaperLib.SimpleGraph.bistar m n` has degree `1`. -/
theorem degree_bistar_leaf_left (m n : ℕ) (i : Fin m) :
    (bistar m n).degree (Sum.inr (Sum.inl i)) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bistar_leaf_left, Finset.card_singleton]

/-- Every right leaf of `PaperLib.SimpleGraph.bistar m n` has degree `1`. -/
theorem degree_bistar_leaf_right (m n : ℕ) (j : Fin n) :
    (bistar m n).degree (Sum.inr (Sum.inr j)) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bistar_leaf_right, Finset.card_singleton]

/-- Swapping the two stars induces a graph isomorphism `bistar m n ≃g bistar n m`. -/
@[expose]
def bistarCommIso (m n : ℕ) : bistar m n ≃g bistar n m where
  toEquiv :=
    Equiv.sumCongr ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ (Equiv.sumComm (Fin m) (Fin n))
  map_rel_iff' := by
    intro x y
    rcases x with a | (i | j) <;> rcases y with b | (k | l)
    · cases a <;> cases b <;> simp
    · cases a <;> simp
    · cases a <;> simp
    · cases b <;> simp
    · simp
    · simp
    · cases b <;> simp
    · simp
    · simp

/-- Center evaluation of `bistarCommIso`. -/
@[simp, grind =]
lemma bistarCommIso_apply_inl (m n : ℕ) (a : Bool) :
    bistarCommIso m n (Sum.inl a) = Sum.inl (!a) := rfl

/-- Left-leaf evaluation of `bistarCommIso`. -/
@[simp, grind =]
lemma bistarCommIso_apply_leafLeft (m n : ℕ) (i : Fin m) :
    bistarCommIso m n (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr i) := rfl

/-- Right-leaf evaluation of `bistarCommIso`. -/
@[simp, grind =]
lemma bistarCommIso_apply_leafRight (m n : ℕ) (j : Fin n) :
    bistarCommIso m n (Sum.inr (Sum.inr j)) = Sum.inr (Sum.inl j) := rfl

/-- The inverse of `bistarCommIso m n` is `bistarCommIso n m`. -/
@[simp, grind =]
lemma bistarCommIso_symm (m n : ℕ) : (bistarCommIso m n).symm = bistarCommIso n m := rfl

/-- Concrete degree witness on `bistar 5 6` at center `Sum.inl false`. -/
theorem degree_bistar_five_six_center_false :
    (bistar 5 6).degree (Sum.inl false) = 6 :=
  degree_bistar_center_false 5 6

/-- Concrete degree witness on `bistar 5 6` at center `Sum.inl true`. -/
theorem degree_bistar_five_six_center_true :
    (bistar 5 6).degree (Sum.inl true) = 7 :=
  degree_bistar_center_true 5 6

/-- Concrete degree witness on `bistar 5 6` at every left leaf. -/
theorem degree_bistar_five_six_leaf_left (i : Fin 5) :
    (bistar 5 6).degree (Sum.inr (Sum.inl i)) = 1 :=
  degree_bistar_leaf_left 5 6 i

/-- Concrete degree witness on `bistar 5 6` at every right leaf. -/
theorem degree_bistar_five_six_leaf_right (j : Fin 6) :
    (bistar 5 6).degree (Sum.inr (Sum.inr j)) = 1 :=
  degree_bistar_leaf_right 5 6 j

end Bistar

end PaperLib.SimpleGraph
