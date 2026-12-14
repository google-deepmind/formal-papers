/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Basic graphs

A graph is basic if it or its complement is bipartite, or is the line graph of a bipartite graph, or
is a double split graph. Basic graphs are perfect, and the decomposition theorem for Berge graphs
says that every Berge graph is basic or has one of a few kinds of decomposition. This file defines
line graphs of bipartite graphs, double split graphs and basic graphs.

## Main definitions

* `IsLineGraphOfBipartite`: the graph is the line graph of a bipartite graph
* `IsDoubleSplitGraph`: double split graphs
* `IsBasic`: basic graphs

## Main results

* `exists_eq_of_bijective_sumElim`: every vertex of a double split graph is in one of the four
  families
* `ne_of_adj_of_doubleSplit`: a criterion for a map on a double split graph to separate the ends of
  every edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The graph `G` is isomorphic to the line graph of some bipartite graph on a finite vertex type.
-/
@[expose] def IsLineGraphOfBipartite (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph)

/-- The graph `G` is a double split graph. For some `m, n ≥ 2`, its vertices are exactly `a i, b i`
for `i < m` and `c j, d j` for `j < n`, all distinct. Each `a i` is adjacent to `b i`, and each `c
j` is nonadjacent to `d j`. There are no edges between different pairs `{a i, b i}`, and all four
edges are present between different pairs `{c j, d j}`. Between `{a i, b i}` and `{c j, d j}` there
are exactly two edges, and they have no common end. -/
@[expose] def IsDoubleSplitGraph (G : SimpleGraph V) : Prop :=
  ∃ (m n : ℕ) (a b : Fin m → V) (c d : Fin n → V),
    2 ≤ m ∧ 2 ≤ n ∧
    Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)) ∧
    (∀ i : Fin m, G.Adj (a i) (b i)) ∧
    (∀ j : Fin n, ¬ G.Adj (c j) (d j)) ∧
    (∀ i i' : Fin m, i ≠ i' →
      ¬ G.Adj (a i) (a i') ∧ ¬ G.Adj (a i) (b i') ∧
      ¬ G.Adj (b i) (a i') ∧ ¬ G.Adj (b i) (b i')) ∧
    (∀ j j' : Fin n, j ≠ j' →
      G.Adj (c j) (c j') ∧ G.Adj (c j) (d j') ∧
      G.Adj (d j) (c j') ∧ G.Adj (d j) (d j')) ∧
    (∀ (i : Fin m) (j : Fin n),
      (G.Adj (a i) (c j) ∧ G.Adj (b i) (d j) ∧ ¬ G.Adj (a i) (d j) ∧ ¬ G.Adj (b i) (c j)) ∨
      (¬ G.Adj (a i) (c j) ∧ ¬ G.Adj (b i) (d j) ∧ G.Adj (a i) (d j) ∧ G.Adj (b i) (c j)))

/-- If `Sum.elim (Sum.elim a b) (Sum.elim c d)` is a bijection, then every vertex is one of the
`a i`, `b i`, `c j` or `d j`. -/
theorem exists_eq_of_bijective_sumElim {m n : ℕ} {a b : Fin m → V} {c d : Fin n → V}
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d))) (w : V) :
    (∃ i, w = a i) ∨ (∃ i, w = b i) ∨ (∃ j, w = c j) ∨ (∃ j, w = d j) := by
  obtain ⟨(i | i) | (j | j), rfl⟩ := hbij.2 w
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

/-- If `Sum.elim (Sum.elim a b) (Sum.elim c d)` is a bijection, then a map on the vertices can be
given separately on the four families `a`, `b`, `c` and `d`. -/
theorem exists_fun_of_bijective_sumElim {β : Type*} {m n : ℕ} {a b : Fin m → V}
    {c d : Fin n → V} (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (fa fb : Fin m → β) (fc fd : Fin n → β) :
    ∃ g : V → β, (∀ i, g (a i) = fa i) ∧ (∀ i, g (b i) = fb i) ∧ (∀ j, g (c j) = fc j) ∧
      (∀ j, g (d j) = fd j) := by
  let e := Equiv.ofBijective _ hbij
  have h t : e.symm (Sum.elim (Sum.elim a b) (Sum.elim c d) t) = t := e.symm_apply_apply t
  refine ⟨Sum.elim (Sum.elim fa fb) (Sum.elim fc fd) ∘ e.symm, fun i => ?_, fun i => ?_,
    fun j => ?_, fun j => ?_⟩
  · exact congrArg (Sum.elim (Sum.elim fa fb) (Sum.elim fc fd)) (h (Sum.inl (Sum.inl i)))
  · exact congrArg (Sum.elim (Sum.elim fa fb) (Sum.elim fc fd)) (h (Sum.inl (Sum.inr i)))
  · exact congrArg (Sum.elim (Sum.elim fa fb) (Sum.elim fc fd)) (h (Sum.inr (Sum.inl j)))
  · exact congrArg (Sum.elim (Sum.elim fa fb) (Sum.elim fc fd)) (h (Sum.inr (Sum.inr j)))

/-- Let the vertices of `G` be the distinct `a i, b i, c j, d j`, with no edges between different
pairs `{a i, b i}` and no edge `c j d j`. A map `col` gives different values to the two ends of
every edge inside `X` as soon as it does so for the edges `a i b i`, for the edges from some `a i`
or `b i` to some `c j` or `d j`, and for any two vertices of `{c j, d j}` and `{c j', d j'}` with
`j ≠ j'`. -/
theorem ne_of_adj_of_doubleSplit {β : Type*} {G : SimpleGraph V} {m n : ℕ} {a b : Fin m → V}
    {c d : Fin n → V} (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (hcd : ∀ j : Fin n, ¬ G.Adj (c j) (d j))
    (hleft : ∀ i i' : Fin m, i ≠ i' →
      ¬ G.Adj (a i) (a i') ∧ ¬ G.Adj (a i) (b i') ∧
      ¬ G.Adj (b i) (a i') ∧ ¬ G.Adj (b i) (b i'))
    {X : Set V} {col : V → β}
    (hpair : ∀ i, a i ∈ X → b i ∈ X → col (a i) ≠ col (b i))
    (hLR : ∀ x y, x ∈ X → y ∈ X → G.Adj x y → (∃ i, x = a i ∨ x = b i) →
      (∃ j, y = c j ∨ y = d j) → col x ≠ col y)
    (hRR : ∀ j j' : Fin n, j ≠ j' → ∀ x y, (x = c j ∨ x = d j) → (y = c j' ∨ y = d j') →
      col x ≠ col y)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : G.Adj x y) :
    col x ≠ col y := by
  have hRL : (∃ i, y = a i ∨ y = b i) → (∃ j, x = c j ∨ x = d j) → col x ≠ col y :=
    fun hyL hxR hEq => hLR y x hy hx hxy.symm hyL hxR hEq.symm
  have hRR' : ∀ j j', (x = c j ∨ x = d j) → (y = c j' ∨ y = d j') → col x ≠ col y := by
    intro j j' hxj hyj'
    by_cases h : j = j'
    · subst h
      rcases hxj with rfl | rfl <;> rcases hyj' with rfl | rfl
      · exact (hxy.ne rfl).elim
      · exact (hcd j hxy).elim
      · exact (hcd j hxy.symm).elim
      · exact (hxy.ne rfl).elim
    · exact hRR j j' h x y hxj hyj'
  rcases exists_eq_of_bijective_sumElim hbij x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases exists_eq_of_bijective_sumElim hbij y with ⟨i', rfl⟩ | ⟨i', rfl⟩ | ⟨j', rfl⟩ | ⟨j', rfl⟩
  all_goals try first
    | exact hLR _ _ hx hy hxy ⟨_, Or.inl rfl⟩ ⟨_, Or.inl rfl⟩
    | exact hLR _ _ hx hy hxy ⟨_, Or.inl rfl⟩ ⟨_, Or.inr rfl⟩
    | exact hLR _ _ hx hy hxy ⟨_, Or.inr rfl⟩ ⟨_, Or.inl rfl⟩
    | exact hLR _ _ hx hy hxy ⟨_, Or.inr rfl⟩ ⟨_, Or.inr rfl⟩
    | exact hRL ⟨_, Or.inl rfl⟩ ⟨_, Or.inl rfl⟩
    | exact hRL ⟨_, Or.inl rfl⟩ ⟨_, Or.inr rfl⟩
    | exact hRL ⟨_, Or.inr rfl⟩ ⟨_, Or.inl rfl⟩
    | exact hRL ⟨_, Or.inr rfl⟩ ⟨_, Or.inr rfl⟩
    | exact hRR' _ _ (Or.inl rfl) (Or.inl rfl)
    | exact hRR' _ _ (Or.inl rfl) (Or.inr rfl)
    | exact hRR' _ _ (Or.inr rfl) (Or.inl rfl)
    | exact hRR' _ _ (Or.inr rfl) (Or.inr rfl)
  -- the remaining cases have both ends among the `a i, b i`
  all_goals
    by_cases h : i = i'
    · subst h
      first
        | exact (hxy.ne rfl).elim
        | exact hpair i hx hy
        | exact fun hEq => hpair i hy hx hEq.symm
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hleft i i' h
      first
        | exact (h₁ hxy).elim
        | exact (h₂ hxy).elim
        | exact (h₃ hxy).elim
        | exact (h₄ hxy).elim

/-- The graph `G` is basic: `G` or its complement is bipartite, or is the line graph of a bipartite
graph, or is a double split graph. -/
@[expose] def IsBasic (G : SimpleGraph V) : Prop :=
  (G.IsBipartite ∨ IsLineGraphOfBipartite G ∨ IsDoubleSplitGraph G) ∨
  (Gᶜ.IsBipartite ∨ IsLineGraphOfBipartite Gᶜ ∨ IsDoubleSplitGraph Gᶜ)

/-! ### Examples -/

/-- The line graph of the path `0-1-2` is a line graph of a bipartite graph. -/
example : IsLineGraphOfBipartite (SimpleGraph.pathGraph 3).lineGraph :=
  ⟨3, SimpleGraph.pathGraph 3, SimpleGraph.IsBipartite.pathGraph 3, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The edges of the double split graph below, with `a = (0, 1)`, `b = (2, 3)`, `c = (4, 5)` and
`d = (6, 7)`. -/
private def doubleSplitEdges : List (Fin 8 × Fin 8) :=
  [(0, 2), (1, 3), (4, 5), (4, 7), (6, 5), (6, 7),
    (0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7)]

/-- A double split graph on eight vertices, with `m = n = 2`. Each `a i` is adjacent to every
`c j`, and each `b i` to every `d j`. -/
private def doubleSplitWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ doubleSplitEdges

private instance : DecidableRel doubleSplitWitness.Adj := fun x y => by
  unfold doubleSplitWitness; infer_instance

private theorem isDoubleSplitGraph_doubleSplitWitness : IsDoubleSplitGraph doubleSplitWitness :=
  ⟨2, 2, ![0, 1], ![2, 3], ![4, 5], ![6, 7], le_rfl, le_rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- The double split graph `doubleSplitWitness` is basic. -/
example : IsBasic doubleSplitWitness :=
  Or.inl (Or.inr (Or.inr isDoubleSplitGraph_doubleSplitWitness))

end PaperLib.PerfectGraph
