/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Skew partitions from separators

Let `X` be a set of vertices, let `N` be the set of `X`-complete vertices, and put `B = X ∪ N` and
`A` the rest. If `X` and `N` are both nonempty, then `B` is not anticonnected, since in the
complement there are no edges between `X` and `N`. So if `A` is not connected, `(A, B)` is a skew
partition. This file turns this into the form that proofs use: in a graph with no skew partition,
two vertices attached to `A` are joined by a path disjoint from `X` with no `X`-complete interior
vertex.

## Main results

* `not_anticonnectedSet_separator_of_nonempty`: the set `B` is not anticonnected
* `exists_path_interior_avoiding_of_no_skew_partition`: the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Walks cannot leave a closed set -/

/-- If no edge of `H` leaves `E` inside `D`, a walk of `H|D` starting in `E` stays in `E`. -/
private theorem walk_stays {H : SimpleGraph V} {D E : Set V}
    (hclosed : ∀ a ∈ E, ∀ b ∈ D, H.Adj a b → b ∈ E)
    {x y : ↥D} (p : (H.induce D).Walk x y) (hx : (x : V) ∈ E) : (y : V) ∈ E := by
  revert hx
  induction p with
  | nil => exact id
  | @cons a b _ hab _ ih => exact fun ha => ih (hclosed _ ha _ b.2 hab)

/-- If `D ⊆ S ∪ T`, the sets `S` and `T` are complete to each other, and `D` meets both `S` and `T`,
then `D` is not anticonnected. In the complement there is no edge from `S` to `T`, so a walk of the
complement inside `D` that starts in `S` never reaches `T`. -/
theorem not_anticonnectedSet_of_meets {S T D : Set V}
    (hsub : D ⊆ S ∪ T) (hc : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t)
    {a b : V} (haD : a ∈ D) (haS : a ∈ S) (hbD : b ∈ D) (hbT : b ∈ T) :
    ¬ AnticonnectedSet G D := by
  intro hconn
  obtain ⟨p⟩ := hconn ⟨a, haD⟩ ⟨b, hbD⟩
  have hstay : ∀ u ∈ S, ∀ v ∈ D, Gᶜ.Adj u v → v ∈ S := by
    intro u hu v hv hadj
    rcases hsub hv with h | h
    · exact h
    · exact absurd (hc u hu v h) hadj.2
  exact G.irrefl (hc b (walk_stays hstay p haS) b hbT)

/-! ### `X`-complete vertices and the separator `X ∪ {X-complete vertices}` -/

/-- Every `X`-complete vertex is adjacent to every vertex of `X`. -/
private theorem adj_of_vertexComplete {X : Set V} {s t : V} (hs : s ∈ X)
    (ht : VertexComplete G t X) : G.Adj s t := (ht s hs).symm

/-- An `X`-complete vertex does not belong to `X`. -/
private theorem notMem_of_vertexComplete {X : Set V} {u : V} (hu : VertexComplete G u X) : u ∉ X :=
  fun h => G.irrefl (hu u h)

/-- A vertex lies outside the union of `X` and the set of `X`-complete vertices exactly when it is
not in `X` and not `X`-complete. -/
theorem mem_compl_separator_iff {X : Set V} {w : V} :
    w ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ ↔ (w ∉ X ∧ ¬ VertexComplete G w X) := by
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]

/-! ### The `B`-side -/

/-- If `X` is nonempty and some vertex is `X`-complete, then the union of `X` and the set of
`X`-complete vertices is not anticonnected. No condition on `X` itself is needed. -/
theorem not_anticonnectedSet_separator_of_nonempty {X : Set V}
    (hX : X.Nonempty) (hN : {z : V | VertexComplete G z X}.Nonempty) :
    ¬ AnticonnectedSet G (X ∪ {z : V | VertexComplete G z X}) := by
  obtain ⟨a, haX⟩ := hX
  obtain ⟨b, hbN⟩ := hN
  exact not_anticonnectedSet_of_meets (S := X) (T := {z : V | VertexComplete G z X})
    (Set.Subset.refl _) (fun s hs t ht => adj_of_vertexComplete hs ht)
    (Or.inl haX) haX (Or.inr hbN) hbN

/-! ### The constructive half -/

/-- If the separator `X ∪ {X-complete vertices}` is not anticonnected and its complement is not
connected, that pair is a skew partition of `G`. -/
private theorem isSkewPartition_of_separator {X : Set V}
    (hB : ¬ AnticonnectedSet G (X ∪ {z : V | VertexComplete G z X}))
    (hA : ¬ ConnectedSet G (X ∪ {z : V | VertexComplete G z X})ᶜ) :
    IsSkewPartition G (X ∪ {z : V | VertexComplete G z X})ᶜ
      (X ∪ {z : V | VertexComplete G z X}) :=
  ⟨Set.compl_union_self _, disjoint_compl_left, hA, hB⟩

/-- The existential form of `isSkewPartition_of_separator`. -/
private theorem admitsSkewPartition_of_separator {X : Set V}
    (hB : ¬ AnticonnectedSet G (X ∪ {z : V | VertexComplete G z X}))
    (hA : ¬ ConnectedSet G (X ∪ {z : V | VertexComplete G z X})ᶜ) :
    AdmitsSkewPartition G :=
  ⟨_, _, isSkewPartition_of_separator hB hA⟩

/-- **The constructive half, isolated-vertex case.**  If an `X`-complete vertex `u` has no
neighbour in `A := (X ∪ {X-complete vertices})ᶜ`, then `u` is an isolated vertex of
`A ∪ {u}`. So, provided `A` is nonempty, `X` is nonempty and some *other* vertex is
`X`-complete, the pair `(A ∪ {u}, (X ∪ {X-complete vertices}) \ {u})` is a skew partition. -/
private theorem admitsSkewPartition_of_isolated {X : Set V} {u : V}
    (hX : X.Nonempty) (hu : VertexComplete G u X)
    (hw : ∃ w, VertexComplete G w X ∧ w ≠ u)
    (hA : ((X ∪ {z : V | VertexComplete G z X})ᶜ).Nonempty)
    (hiso : ∀ a ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ, ¬ G.Adj u a) :
    AdmitsSkewPartition G := by
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨w, hwc, hwu⟩ := hw
  have huB : u ∈ X ∪ {z : V | VertexComplete G z X} := Or.inr hu
  refine ⟨(X ∪ {z : V | VertexComplete G z X})ᶜ ∪ {u},
    (X ∪ {z : V | VertexComplete G z X}) \ {u}, ?_, ?_, ?_, ?_⟩
  -- the two sides cover `V(G)`
  · ext y
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_univ, iff_true]
    by_cases hyB : y ∈ X ∪ {z : V | VertexComplete G z X}
    · by_cases hyu : y = u
      · exact Or.inl (Or.inr hyu)
      · exact Or.inr ⟨hyB, hyu⟩
    · exact Or.inl (Or.inl hyB)
  -- and are disjoint
  · rw [Set.disjoint_left]
    rintro y (hy | hy) ⟨hyB, hyu⟩
    · exact hy hyB
    · exact hyu hy
  -- `A ∪ {u}` is not connected: `u` is isolated in it and `A` is nonempty
  · intro hc
    obtain ⟨a, haA⟩ := hA
    obtain ⟨p⟩ := hc ⟨u, Or.inr rfl⟩ ⟨a, Or.inl haA⟩
    have hstay : ∀ s ∈ ({u} : Set V),
        ∀ t ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ ∪ {u}, G.Adj s t → t ∈ ({u} : Set V) := by
      intro s hs t ht hadj
      have hsu : s = u := hs
      subst hsu
      rcases ht with ht | ht
      · exact absurd hadj (hiso t ht)
      · exact ht
    have hau : a = u := walk_stays hstay p rfl
    rw [hau] at haA
    exact haA huB
  -- `B \ {u}` is not anticonnected: `X` is complete to the remaining `X`-complete vertices
  · refine not_anticonnectedSet_of_meets (S := X) (T := {z : V | VertexComplete G z X} \ {u})
      (fun y hy => ?_) (fun s hs t ht => adj_of_vertexComplete hs ht.1)
      ⟨Or.inl hx0, fun h => notMem_of_vertexComplete hu (by rw [← (h : x0 = u)]; exact hx0)⟩
      hx0 ⟨Or.inr hwc, hwu⟩ ⟨hwc, hwu⟩
    rcases hy.1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hy.2⟩

/-! ### The extraction half -/

/-- **`A`-side.**  In a graph admitting no skew partition, the complement of the separator is
connected. -/
private theorem connectedSet_compl_separator {X : Set V}
    (hno : ¬ AdmitsSkewPartition G)
    (hB : ¬ AnticonnectedSet G (X ∪ {z : V | VertexComplete G z X})) :
    ConnectedSet G (X ∪ {z : V | VertexComplete G z X})ᶜ := by
  by_contra h
  exact hno (admitsSkewPartition_of_separator hB h)

/-- Let `G` have no skew partition, let `X` be nonempty, and let `u` and some other vertex be
`X`-complete. If some vertex is neither in `X` nor `X`-complete, then `u` has a neighbour among such
vertices. Otherwise `u` would be isolated in that set together with `u`, which gives a skew
partition. -/
theorem exists_adj_compl_separator_of_no_skew_partition {X : Set V} {u : V}
    (hno : ¬ AdmitsSkewPartition G) (hX : X.Nonempty) (hu : VertexComplete G u X)
    (hw : ∃ w, VertexComplete G w X ∧ w ≠ u)
    (hA : ((X ∪ {z : V | VertexComplete G z X})ᶜ).Nonempty) :
    ∃ a ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ, G.Adj u a := by
  by_contra h
  push Not at h
  exact hno (admitsSkewPartition_of_isolated hX hu hw hA h)

/-- If `A` is connected and each of `u` and `v` lies in `A` or has a neighbour in `A`, then there is
a path from `u` to `v` whose vertices lie in `A ∪ {u, v}` and whose interior lies in `A`. -/
theorem exists_path_of_connected_attach {A : Set V} {u v : V}
    (hconn : ConnectedSet G A)
    (hua : u ∈ A ∨ ∃ a ∈ A, G.Adj u a)
    (hvb : v ∈ A ∨ ∃ b ∈ A, G.Adj v b) :
    ∃ p : List V, IsPathFrom G p u v ∧ (∀ w ∈ p, w ∈ A ∨ w = u ∨ w = v) ∧
      (∀ w ∈ interior p, w ∈ A) := by
  have h1 : ConnectedSet G (A ∪ {u}) := by
    rcases hua with h | h
    · rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
      exact hconn
    · exact connectedSet_union_singleton hconn h
  have h2 : ConnectedSet G ((A ∪ {u}) ∪ {v}) := by
    rcases hvb with h | h
    · have hvmem : v ∈ A ∪ ({u} : Set V) := Or.inl h
      have hsub : (A ∪ ({u} : Set V)) ∪ ({v} : Set V) = A ∪ ({u} : Set V) :=
        Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hvmem)
      rw [hsub]
      exact h1
    · obtain ⟨b, hb, hadj⟩ := h
      exact connectedSet_union_singleton h1 ⟨b, Or.inl hb, hadj⟩
  obtain ⟨p, hp, hmem⟩ :=
    exists_isPathFrom_of_connected h2 (Or.inl (Or.inr rfl)) (Or.inr rfl)
  refine ⟨p, hp, ?_, ?_⟩
  · intro w hw
    rcases hmem w hw with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro w hw
    rw [mem_interior_iff_of_pathFrom hp] at hw
    obtain ⟨hwp, hwu, hwv⟩ := hw
    rcases hmem w hwp with (h | h) | h
    · exact h
    · exact absurd h hwu
    · exact absurd h hwv

/-- If the complement of `X ∪ {X-complete vertices}` is connected, any two vertices outside `X`
attached to it are joined by a path avoiding `X` with no `X`-complete interior vertex. -/
private theorem exists_path_interior_avoiding_of_connected {X : Set V} {u v : V}
    (hconn : ConnectedSet G (X ∪ {z : V | VertexComplete G z X})ᶜ)
    (hu : u ∉ X) (hv : v ∉ X)
    (hua : u ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ ∨
      ∃ a ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ, G.Adj u a)
    (hvb : v ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ ∨
      ∃ b ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ, G.Adj v b) :
    ∃ p : List V, IsPathFrom G p u v ∧ (∀ w ∈ p, w ∉ X) ∧
      (∀ w ∈ interior p, ¬ VertexComplete G w X) := by
  obtain ⟨p, hp, hmem, hint⟩ := exists_path_of_connected_attach hconn hua hvb
  refine ⟨p, hp, ?_, fun w hw => (mem_compl_separator_iff.mp (hint w hw)).2⟩
  intro w hw
  rcases hmem w hw with h | h | h
  · exact (mem_compl_separator_iff.mp h).1
  · rw [h]; exact hu
  · rw [h]; exact hv

/-! ### The headline lemma -/

/-- Let `G` have no skew partition and let `B` be the union of `X` and the set of `X`-complete
vertices. If `B` is not anticonnected, then any two vertices `u, v ∉ X` that each lie in the
complement of `B` or have a neighbour there are joined by a path disjoint from `X` with no
`X`-complete interior vertex. -/
theorem exists_path_interior_avoiding_of_no_skew_partition {X : Set V} {u v : V}
    (hno : ¬ AdmitsSkewPartition G)
    (hB : ¬ AnticonnectedSet G (X ∪ {z : V | VertexComplete G z X}))
    (hu : u ∉ X) (hv : v ∉ X)
    (hua : u ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ ∨
      ∃ a ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ, G.Adj u a)
    (hvb : v ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ ∨
      ∃ b ∈ (X ∪ {z : V | VertexComplete G z X})ᶜ, G.Adj v b) :
    ∃ p : List V, IsPathFrom G p u v ∧ (∀ w ∈ p, w ∉ X) ∧
      (∀ w ∈ interior p, ¬ VertexComplete G w X) :=
  exists_path_interior_avoiding_of_connected (connectedSet_compl_separator hno hB) hu hv hua hvb

end PaperLib.PerfectGraph
