/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# Knots

A knot consists of two paths `P₁, P₂` and two antipaths `Q₁, Q₂` that are pairwise disjoint and have
length at least one. There are no edges between `P₁` and `P₂`, and `Q₁` is complete to `Q₂`. Each
end of a path sees exactly one end of each antipath, and no other vertex of the path sees an end of
the antipath. In the same way, each end of an antipath misses exactly one end of each path, and no
other vertex of the antipath misses an end of the path. A degenerate appearance of `K₄` is a knot
whose antipaths have length one.

The ends `aᵢ, bᵢ` of `Pᵢ` and `xⱼ, yⱼ` of `Qⱼ` can be named such that `aᵢ` sees `xⱼ` and `bᵢ` sees
`yⱼ` for three of the four pairs `(i, j)`, while `a₂` sees `y₂` and `b₂` sees `x₂`. Here the ends
are written with an index in `Fin 2`, and a function `sign` tells for each pair `(i, j)` whether the
names match. In the naming above, `sign i j` is `0` for the first three pairs and `1` for the last.
Exchanging the names of the two ends of a path or of an antipath changes `sign` in two places. So
the number of pairs with sign `1` is always odd, and every sign function with this property comes
from the one above by renaming ends. With this freedom all statements that hold "up to symmetry"
become statements about arbitrary indices, and the complement of a knot is a knot.

A set `X` is local for a knot if it misses one of the two paths, contains neither of the two
antipaths, and is complete between the paths and the antipaths. It resolves the knot if it contains
one of the two antipaths, meets both paths, and contains an end of every edge between the paths and
the antipaths. The second notion for `X` is the first one for the complement of `X` and the knot of
the complement graph.

## Main definitions

* `Knot`: knots
* `Knot.verts`: the vertex set of a knot
* `Knot.offP`, `Knot.offQ`: the vertices off one of the paths or antipaths
* `Knot.IsLocal`: local sets
* `Knot.Resolves`: sets that resolve a knot
* `Knot.compl`: the knot of the complement graph

## Main results

* `Knot.resolves_iff_isLocal_compl`, `Knot.isLocal_iff_resolves_compl`: resolving and local sets
  under complementation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A knot in `G`. The paths are `P₁, P₂` and the antipaths are `Q₁, Q₂`. The ends of `Pᵢ` are
`aᵢ, bᵢ` and the ends of `Qⱼ` are `xⱼ, yⱼ`. The indices `1` and `2` are the elements `0` and `1` of
`Fin 2`.

The ends can be named such that the only edges between `Pᵢ` and `{xⱼ, yⱼ}` are `aᵢxⱼ` and `bᵢyⱼ`,
except that for `i = j = 2` they are `a₂y₂` and `b₂x₂`, and dually for the nonedges between `Qⱼ` and
`{aᵢ, bᵢ}`. The field `sign` is `0` for a pair of the first kind and `1` for a pair of the second
kind. Any function `sign` with an odd number of ones is allowed, since it becomes this one when the
two ends of some of the paths and antipaths exchange their names. -/
@[ext] structure Knot (G : SimpleGraph V) where
  /-- The paths `P₁ = P 0` and `P₂ = P 1`. -/
  P : Fin 2 → List V
  /-- The antipaths `Q₁ = Q 0` and `Q₂ = Q 1`. -/
  Q : Fin 2 → List V
  /-- The ends of the paths: `p i 0` is the end `aᵢ` of `P i`, and `p i 1` is the end `bᵢ`. -/
  p : Fin 2 → Fin 2 → V
  /-- The ends of the antipaths: `q j 0` is the end `xⱼ` of `Q j`, and `q j 1` is the end `yⱼ`. -/
  q : Fin 2 → Fin 2 → V
  /-- The sign is `0` if `aᵢ` sees `xⱼ` and `bᵢ` sees `yⱼ`. It is `1` if `aᵢ` sees `yⱼ` and `bᵢ`
  sees `xⱼ`. -/
  sign : Fin 2 → Fin 2 → Fin 2
  /-- Each `P i` is a path between its ends. -/
  isPathFrom : ∀ i, IsPathFrom G (P i) (p i 0) (p i 1)
  /-- Each `Q j` is an antipath between its ends. -/
  isAntipathFrom : ∀ j, IsAntipathFrom G (Q j) (q j 0) (q j 1)
  /-- The paths have length at least one. -/
  one_le_P : ∀ i, 1 ≤ pathLength (P i)
  /-- The antipaths have length at least one. -/
  one_le_Q : ∀ j, 1 ≤ pathLength (Q j)
  /-- The two paths are disjoint. The two antipaths are disjoint by the field `complete`. -/
  disjoint_P : ∀ i, ∀ v ∈ P i, v ∉ P (i + 1)
  /-- The paths are disjoint from the antipaths. -/
  disjoint : ∀ i j, ∀ v ∈ P i, v ∉ Q j
  /-- There are no edges between the two paths. -/
  anticomplete : ∀ i, ∀ u ∈ P i, ∀ w ∈ P (i + 1), ¬ G.Adj u w
  /-- The two antipaths are complete to each other. -/
  complete : ∀ j, ∀ u ∈ Q j, ∀ w ∈ Q (j + 1), G.Adj u w
  /-- The only neighbour on `P i` of an end of `Q j` is an end of `P i`. If the sign is `0`, then
  `xⱼ = q j 0` sees `aᵢ = p i 0` and `yⱼ = q j 1` sees `bᵢ = p i 1`. -/
  adj_iff : ∀ i j t, ∀ u ∈ P i, (G.Adj u (q j t) ↔ u = p i (t + sign i j))
  /-- The only nonneighbour on `Q j` of an end of `P i` is an end of `Q j`. If the sign is `0`, then
  `aᵢ = p i 0` misses `yⱼ = q j 1` and `bᵢ = p i 1` misses `xⱼ = q j 0`. -/
  not_adj_iff : ∀ i j s, ∀ w ∈ Q j, (¬ G.Adj (p i s) w ↔ w = q j (s + sign i j + 1))
  /-- An odd number of the four signs are `1`. -/
  sign_sum : sign 0 0 + sign 0 1 + sign 1 0 + sign 1 1 = 1

namespace Knot

variable {G : SimpleGraph V} (k : Knot G)

/-- The vertex set of the knot. -/
@[expose] def verts : Set V := {v | (∃ i, v ∈ k.P i) ∨ ∃ j, v ∈ k.Q j}

/-- The vertices of the knot off the path `P i`: those of the other path and of both antipaths. -/
@[expose] def offP (i : Fin 2) : Set V := {v | v ∈ k.P (i + 1) ∨ ∃ j, v ∈ k.Q j}

/-- The vertices of the knot off the antipath `Q j`: those of the other antipath and of both paths.
-/
@[expose] def offQ (j : Fin 2) : Set V := {v | v ∈ k.Q (j + 1) ∨ ∃ i, v ∈ k.P i}

/-- The set `X` is local for the knot: it misses one of the two paths, it contains neither of the
two antipaths, and its vertices on the paths are complete to its vertices on the antipaths. -/
structure IsLocal (X : Set V) : Prop where
  /-- The set misses one of the two paths. -/
  exists_forall_notMem : ∃ i, ∀ v ∈ k.P i, v ∉ X
  /-- The set contains neither of the two antipaths. -/
  exists_notMem (j : Fin 2) : ∃ v ∈ k.Q j, v ∉ X
  /-- The vertices of the set on the paths are complete to its vertices on the antipaths. -/
  adj {i j : Fin 2} {u w : V} : u ∈ k.P i → w ∈ k.Q j → u ∈ X → w ∈ X → G.Adj u w

/-- The set `X` resolves the knot: it contains one of the two antipaths, it meets both paths, and it
contains an end of every edge between the paths and the antipaths. -/
structure Resolves (X : Set V) : Prop where
  /-- The set contains one of the two antipaths. -/
  exists_forall_mem : ∃ j, ∀ v ∈ k.Q j, v ∈ X
  /-- The set meets both paths. -/
  exists_mem (i : Fin 2) : ∃ v ∈ k.P i, v ∈ X
  /-- The set contains an end of every edge between the paths and the antipaths. -/
  mem_or_mem {i j : Fin 2} {u w : V} : u ∈ k.P i → w ∈ k.Q j → G.Adj u w → u ∈ X ∨ w ∈ X

/-! ### The vertex set -/

/-- The vertices of the knot are those of `P i` and those off `P i`. -/
theorem mem_verts_iff (i : Fin 2) {v : V} : v ∈ k.verts ↔ v ∈ k.P i ∨ v ∈ k.offP i := by
  have hi : ∀ i i' : Fin 2, i' = i ∨ i' = i + 1 := by decide
  constructor
  · rintro (⟨i', hv⟩ | hv)
    · rcases hi i i' with rfl | rfl
      exacts [Or.inl hv, Or.inr (Or.inl hv)]
    · exact Or.inr (Or.inr hv)
  · rintro (hv | hv | hv)
    exacts [Or.inl ⟨i, hv⟩, Or.inl ⟨_, hv⟩, Or.inr hv]

/-- A vertex off the path `P i` is not on `P i`. -/
theorem notMem_P_of_mem_offP {i : Fin 2} {v : V} (hv : v ∈ k.offP i) : v ∉ k.P i := by
  rintro hvP
  rcases hv with hv | ⟨j, hv⟩
  exacts [k.disjoint_P i v hvP hv, k.disjoint i j v hvP hv]

/-! ### Ends -/

/-- The end `p i s` lies on `P i`. -/
theorem p_mem (i s : Fin 2) : k.p i s ∈ k.P i := by
  obtain ⟨h₀, h₁⟩ := (k.isPathFrom i).ends_mem
  fin_cases s
  exacts [h₀, h₁]

/-- The end `q j t` lies on `Q j`. -/
theorem q_mem (j t : Fin 2) : k.q j t ∈ k.Q j := by
  obtain ⟨h₀, h₁⟩ := (k.isAntipathFrom j).ends_mem
  fin_cases t
  exacts [h₀, h₁]

/-- The path `P i` runs from the end `p i s` to the other end, or the other way round. -/
theorem isPathFrom_or (i s : Fin 2) : IsPathFrom G (k.P i) (k.p i s) (k.p i (s + 1)) ∨
    IsPathFrom G (k.P i) (k.p i (s + 1)) (k.p i s) := by
  fin_cases s
  exacts [Or.inl (k.isPathFrom i), Or.inr (k.isPathFrom i)]

/-- Different names give different ends of a path. -/
theorem p_injective (i : Fin 2) : Function.Injective (k.p i) := by
  have hne : k.p i 0 ≠ k.p i 1 := (k.isPathFrom i).ends_ne (k.one_le_P i)
  intro s t h
  fin_cases s <;> fin_cases t
  exacts [rfl, absurd h hne, absurd h.symm hne, rfl]

/-! ### The complement -/

/-- The knot of the complement graph. The paths and the antipaths exchange their roles, and all
signs change. -/
@[expose] def compl : Knot Gᶜ where
  P := k.Q
  Q := k.P
  p := k.q
  q := k.p
  sign j i := k.sign i j + 1
  isPathFrom := k.isAntipathFrom
  isAntipathFrom i := by simpa only [IsAntipathFrom, compl_compl] using k.isPathFrom i
  one_le_P := k.one_le_Q
  one_le_Q := k.one_le_P
  disjoint_P j v hv hv' := G.irrefl (k.complete j v hv v hv')
  disjoint j i v hv hv' := k.disjoint i j v hv' hv
  anticomplete j u hu w hw h := h.2 (k.complete j u hu w hw)
  complete i u hu w hw := ⟨fun h => k.disjoint_P i u hu (h ▸ hw), k.anticomplete i u hu w hw⟩
  adj_iff j i s u hu := by
    have hne : u ≠ k.p i s := fun h => k.disjoint i j _ (k.p_mem i s) (h ▸ hu)
    rw [SimpleGraph.compl_adj, G.adj_comm, and_iff_right hne, k.not_adj_iff i j s u hu, add_assoc]
  not_adj_iff j i t w hw := by
    have hne : k.q j t ≠ w := fun h => k.disjoint i j _ hw (h ▸ k.q_mem j t)
    have hs : ∀ a b : Fin 2, a + (b + 1) + 1 = a + b := by decide
    rw [SimpleGraph.compl_adj, not_and, not_not, imp_iff_right hne, G.adj_comm,
      k.adj_iff i j t w hw, hs]
  sign_sum := by
    have h : ∀ a b c d : Fin 2, a + b + c + d = 1 → a + 1 + (c + 1) + (b + 1) + (d + 1) = 1 := by
      decide
    exact h _ _ _ _ k.sign_sum

/-! ### Edges and distinct vertices -/

/-- Different names give different ends of an antipath. -/
theorem q_injective (j : Fin 2) : Function.Injective (k.q j) := k.compl.p_injective j

/-- An end of `P i` sees an end of `Q j` exactly when their names match, up to the sign. -/
theorem adj_p_q_iff {i j s t : Fin 2} : G.Adj (k.p i s) (k.q j t) ↔ s = t + k.sign i j :=
  (k.adj_iff i j t _ (k.p_mem i s)).trans (k.p_injective i).eq_iff

/-- Two elements of `Fin 2` that differ are `i` and `i + 1`. -/
private theorem eq_add_one_of_ne : ∀ {i i' : Fin 2}, i ≠ i' → i' = i + 1 := by decide

/-- There are no edges between two different paths of the knot. -/
theorem anticomplete_of_ne {i i' : Fin 2} (h : i ≠ i') {u w : V} (hu : u ∈ k.P i)
    (hw : w ∈ k.P i') : ¬ G.Adj u w := by
  obtain rfl := eq_add_one_of_ne h
  exact k.anticomplete i u hu w hw

/-- Two different antipaths of the knot are complete to each other. -/
theorem complete_of_ne {j j' : Fin 2} (h : j ≠ j') {u w : V} (hu : u ∈ k.Q j) (hw : w ∈ k.Q j') :
    G.Adj u w := by
  obtain rfl := eq_add_one_of_ne h
  exact k.complete j u hu w hw

/-- A vertex lies on at most one path of the knot. -/
theorem eq_of_mem_P {i i' : Fin 2} {v : V} (hv : v ∈ k.P i) (hv' : v ∈ k.P i') : i = i' := by
  by_contra h
  obtain rfl := eq_add_one_of_ne h
  exact k.disjoint_P i v hv hv'

/-- A vertex lies on at most one antipath of the knot. -/
theorem eq_of_mem_Q {j j' : Fin 2} {v : V} (hv : v ∈ k.Q j) (hv' : v ∈ k.Q j') : j = j' :=
  k.compl.eq_of_mem_P hv hv'

/-- An internal vertex of a path of the knot sees no end of an antipath. -/
theorem not_adj_of_mem_interior {i : Fin 2} {u : V} (hu : u ∈ interior (k.P i)) (j t : Fin 2) :
    ¬ G.Adj u (k.q j t) := by
  obtain ⟨huP, hu₀, hu₁⟩ := (k.isPathFrom i).mem_interior_iff.mp hu
  intro h
  have hu := (k.adj_iff i j t u huP).mp h
  generalize t + k.sign i j = s at hu
  fin_cases s
  exacts [hu₀ hu, hu₁ hu]

/-- An end of a path of the knot sees every internal vertex of an antipath. -/
theorem adj_of_mem_interior {j : Fin 2} {w : V} (hw : w ∈ interior (k.Q j)) (i s : Fin 2) :
    G.Adj (k.p i s) w := by
  by_contra h
  exact k.compl.not_adj_of_mem_interior hw i s
    ⟨fun e : w = k.p i s => k.disjoint i j _ (k.p_mem i s) (e ▸ interior_subset hw),
      fun e => h e.symm⟩

/-! ### Local sets and sets that resolve the knot -/

variable {k} {X Y : Set V}

/-- If a set is local for a knot, then so is every set with the same vertices in the knot. -/
theorem IsLocal.congr (h : k.IsLocal X) (hXY : ∀ v ∈ k.verts, (v ∈ X ↔ v ∈ Y)) : k.IsLocal Y where
  exists_forall_notMem := h.exists_forall_notMem.imp fun i hi v hv hvY =>
    hi v hv ((hXY v (Or.inl ⟨i, hv⟩)).mpr hvY)
  exists_notMem j := (h.exists_notMem j).imp fun v hv =>
    ⟨hv.1, fun hvY => hv.2 ((hXY v (Or.inr ⟨j, hv.1⟩)).mpr hvY)⟩
  adj hu hw huY hwY := h.adj hu hw ((hXY _ (Or.inl ⟨_, hu⟩)).mpr huY)
    ((hXY _ (Or.inr ⟨_, hw⟩)).mpr hwY)

/-- If a set resolves a knot, then so does every set with the same vertices in the knot. -/
theorem Resolves.congr (h : k.Resolves X) (hXY : ∀ v ∈ k.verts, (v ∈ X ↔ v ∈ Y)) :
    k.Resolves Y where
  exists_forall_mem := h.exists_forall_mem.imp fun j hj v hv =>
    (hXY v (Or.inr ⟨j, hv⟩)).mp (hj v hv)
  exists_mem i := (h.exists_mem i).imp fun v hv => ⟨hv.1, (hXY v (Or.inl ⟨i, hv.1⟩)).mp hv.2⟩
  mem_or_mem hu hw huw := (h.mem_or_mem hu hw huw).imp (hXY _ (Or.inl ⟨_, hu⟩)).mp
    (hXY _ (Or.inr ⟨_, hw⟩)).mp

variable (k)

/-- A set resolves a knot exactly when its complement is local for the knot of the complement graph.
-/
theorem resolves_iff_isLocal_compl : k.Resolves X ↔ k.compl.IsLocal Xᶜ := by
  refine ⟨fun h => ⟨?_, fun i => ?_, fun {j i w u} hw hu hwX huX => ⟨?_, fun hwu => ?_⟩⟩,
    fun h => ⟨?_, fun i => ?_, fun {i j u w} hu hw huw => ?_⟩⟩
  · exact h.exists_forall_mem.imp fun j hj v hv hvX => hvX (hj v hv)
  · exact (h.exists_mem i).imp fun v hv => ⟨hv.1, not_not.mpr hv.2⟩
  · rintro rfl
    exact k.disjoint i j _ hu hw
  · exact (h.mem_or_mem hu hw hwu.symm).elim huX hwX
  · exact h.exists_forall_notMem.imp fun j hj v hv => not_not.mp (hj v hv)
  · exact (h.exists_notMem i).imp fun v hv => ⟨hv.1, not_not.mp hv.2⟩
  · by_contra! hno
    exact (h.adj hw hu hno.2 hno.1).2 huw.symm

/-- A set is local for a knot exactly when its complement resolves the knot of the complement graph.
-/
theorem isLocal_iff_resolves_compl : k.IsLocal X ↔ k.compl.Resolves Xᶜ := by
  refine ⟨fun h => ⟨h.exists_forall_notMem, h.exists_notMem, fun {j i w u} hw hu hwu => ?_⟩,
    fun h => ⟨h.exists_forall_mem, h.exists_mem, fun {i j u w} hu hw huX hwX => ?_⟩⟩
  · by_contra! hno
    exact hwu.2 (h.adj hu hw (not_not.mp hno.2) (not_not.mp hno.1)).symm
  · by_contra huw
    have hne : w ≠ u := by
      rintro rfl
      exact k.disjoint i j _ hu hw
    exact (h.mem_or_mem hw hu ⟨hne, fun hwu => huw hwu.symm⟩).elim (· hwX) (· huX)

/-! ### Examples -/

section Examples

/-- The graph on `Fin 8` with a knot. Its two paths are the edges `01` and `23`, and its two
antipaths are the nonedges `45` and `67`. All edges between `{4, 5}` and `{6, 7}` are present. The
other edges are `04, 15, 06, 17, 24, 35, 27, 36`. -/
private def knotWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(0, 1), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7),
    (0, 4), (1, 5), (0, 6), (1, 7), (2, 4), (3, 5), (2, 7), (3, 6)] : List (Fin 8 × Fin 8))

private instance : DecidableRel knotWitness.Adj := fun x y => by
  unfold knotWitness; infer_instance

/-- The graph `knotWitness` has a knot. The path `23` and the antipath `67` have sign `1`, since `2`
sees `7` and `3` sees `6`. -/
example : Nonempty (Knot knotWitness) :=
  ⟨{ P := ![[0, 1], [2, 3]]
     Q := ![[4, 5], [6, 7]]
     p := ![![0, 1], ![2, 3]]
     q := ![![4, 5], ![6, 7]]
     sign := fun i j => i * j
     isPathFrom := Fin.forall_fin_two.mpr ⟨isPathFrom_pair (by decide), isPathFrom_pair (by decide)⟩
     isAntipathFrom := Fin.forall_fin_two.mpr
      ⟨isPathFrom_pair (by decide), isPathFrom_pair (by decide)⟩
     one_le_P := by decide
     one_le_Q := by decide
     disjoint_P := by decide
     disjoint := by decide
     anticomplete := by decide
     complete := by decide
     adj_iff := by decide
     not_adj_iff := by decide
     sign_sum := by decide }⟩

/-- The empty set is local for every knot. -/
example : k.IsLocal ∅ :=
  ⟨⟨0, fun _ _ => Set.notMem_empty _⟩, fun j => ⟨_, k.q_mem j 0, Set.notMem_empty _⟩,
    fun _ _ h => h.elim⟩

/-- The vertex set of a knot resolves the knot. -/
example : k.Resolves k.verts :=
  ⟨⟨0, fun _ hv => Or.inr ⟨0, hv⟩⟩, fun i => ⟨_, k.p_mem i 0, Or.inl ⟨i, k.p_mem i 0⟩⟩,
    fun hu _ _ => Or.inl (Or.inl ⟨_, hu⟩)⟩

end Examples

end Knot

end PaperLib.PerfectGraph
