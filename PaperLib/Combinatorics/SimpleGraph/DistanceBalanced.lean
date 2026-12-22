/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.VertexSpan.Metric
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Closer Vertex Sets and $\ell$-Distance-Balanced Graphs

This module develops closer vertex sets $W_{xy}^G$, equidistant vertex sets ${}_{x}W_{y}^G$,
closer-vertex cardinalities `SimpleGraph.closerVertexCard`, pairwise distance-balanced vertex pairs,
and $\ell$-distance-balanced (including classical $1$-distance-balanced) simple graphs on
`SimpleGraph V`:

1. **Closer and equidistant vertex sets (`SimpleGraph.closerSet`, `SimpleGraph.equidistantSet`,
   `SimpleGraph.closerVertexCard`)**:
   defined in full generality for an arbitrary vertex type `V` via `SimpleGraph.edist` without
   finiteness or decidability assumptions, with `Reachable` and `Connected` reductions to
   `SimpleGraph.dist`, diagonal/endpoint memberships, pairwise disjointness, the full-vertex-set
   trichotomy partition `G.closerSet x y ∪ G.closerSet y x ∪ G.equidistantSet x y = Set.univ`,
   extended and finite (`[Finite V]`) cardinality identities, isomorphism transport
   (`Iso.closerSetEquiv`, `Iso.equidistantSetEquiv`, `Iso.ncard_*`), bipartite equidistant-set
   emptiness (`Connected.equidistantSet_eq_empty_of_isBipartite_of_adj`), and
   `SimpleGraph.closerVertexCard` properties.
2. **Pairwise distance-balanced vertices (`SimpleGraph.AreDistanceBalanced`)**:
   bijection-based pairwise balance `Nonempty (G.closerSet x y ≃ G.closerSet y x)`, reflexivity and
   symmetry, `[Finite V]` characterizations via `(G.closerSet x y).ncard = (G.closerSet y x).ncard`,
   `G.closerVertexCard x y = G.closerVertexCard y x`, and
   `2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard = Nat.card V`, strict-majority
   and unequal-cardinality refutations, isomorphism transport (`Iso.areDistanceBalanced_iff`),
   and the automorphism swap criterion `SimpleGraph.areDistanceBalanced_of_iso_swap`.
3. **$\ell$-distance-balanced and distance-balanced graphs (`SimpleGraph.IsLDistanceBalanced`,
   `SimpleGraph.IsDistanceBalanced`)**:
   connectedness and diameter-guarded ($1 \le \ell \le \mathrm{ediam}(G)$) $\ell$-distance balance,
   isomorphism invariance, `[Finite V]` characterizations in terms of `G.diam`, `G.dist`, `G.Adj`,
   and `G.closerVertexCard`, strict majority imbalance obstructions
   (`not_isLDistanceBalanced_of_card_lt`, `not_isDistanceBalanced_of_adj_of_card_lt`), and
   bipartite parity (`IsDistanceBalanced.even_card_of_isBipartite`).
4. **Canonical positive families and path separation witnesses**:
   complete graphs (`closerSet_top_of_ne`, `isDistanceBalanced_top`, `isLDistanceBalanced_top_iff`),
   dihedral swap automorphisms `cycleSwapIso`, exact diameters `ediam_cycleGraph` /
   `diam_cycleGraph`, and $\ell$-distance balance across all admissible scales on cycle graphs
   (`isLDistanceBalanced_cycleGraph`, `isDistanceBalanced_cycleGraph`), and the complete
   characterization of $\ell$-distance-balanced path graphs
   (`isLDistanceBalanced_pathGraph_iff`, `isDistanceBalanced_pathGraph_iff`) together with concrete
   separation witnesses on `pathGraph 3`, `pathGraph 4`, and `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.closerSet`, `SimpleGraph.equidistantSet`, `SimpleGraph.closerSet_def`,
  `SimpleGraph.equidistantSet_def`, `SimpleGraph.mem_closerSet`, `SimpleGraph.mem_equidistantSet`,
  `SimpleGraph.Reachable.mem_closerSet_iff`, `SimpleGraph.Reachable.mem_equidistantSet_iff`,
  `SimpleGraph.Connected.mem_closerSet_iff`, `SimpleGraph.Connected.mem_equidistantSet_iff`,
  `SimpleGraph.Connected.closerSet_eq_setOf_dist_lt`,
  `SimpleGraph.Connected.equidistantSet_eq_setOf_dist_eq`,
  `SimpleGraph.closerSet_union_closerSet_union_equidistantSet`,
  `SimpleGraph.encard_closerSet_add_encard_closerSet_add_encard_equidistantSet`,
  `SimpleGraph.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet`,
  `SimpleGraph.closerSet_top_of_ne`, `SimpleGraph.equidistantSet_top_of_ne`,
  `SimpleGraph.Iso.closerSetEquiv`, `SimpleGraph.Iso.equidistantSetEquiv`,
  `SimpleGraph.Iso.ncard_closerSet`, `SimpleGraph.Iso.ncard_equidistantSet`,
  `SimpleGraph.Connected.equidistantSet_eq_empty_of_isBipartite_of_adj`,
  `SimpleGraph.closerVertexCard`, `SimpleGraph.closerVertexCard_eq_ncard_closerSet`,
  `SimpleGraph.closerVertexCard_def`, `SimpleGraph.closerVertexCard_self`,
  `SimpleGraph.Connected.closerVertexCard_eq_ncard_dist_lt`,
  `SimpleGraph.one_le_closerVertexCard_of_ne`,
  `SimpleGraph.IsBipartite.closerVertexCard_add_eq_card`,
  `SimpleGraph.Iso.closerVertexCard_eq`
- `SimpleGraph.AreDistanceBalanced`, `SimpleGraph.areDistanceBalanced_iff_ncard_eq`,
  `SimpleGraph.areDistanceBalanced_iff_closerVertexCard_eq`,
  `SimpleGraph.areDistanceBalanced_iff_two_mul_ncard_add_ncard_eq`,
  `SimpleGraph.not_areDistanceBalanced_of_card_lt`,
  `SimpleGraph.Iso.areDistanceBalanced_iff`, `SimpleGraph.areDistanceBalanced_of_iso_swap`
- `SimpleGraph.IsLDistanceBalanced`, `SimpleGraph.IsDistanceBalanced`,
  `SimpleGraph.Iso.isLDistanceBalanced_iff`, `SimpleGraph.Iso.isDistanceBalanced_iff`,
  `SimpleGraph.isLDistanceBalanced_iff`, `SimpleGraph.isDistanceBalanced_iff`,
  `SimpleGraph.isDistanceBalanced_iff_closerVertexCard`,
  `SimpleGraph.not_isLDistanceBalanced_of_edist_eq_of_card_lt`,
  `SimpleGraph.not_isLDistanceBalanced_of_card_lt`,
  `SimpleGraph.not_isDistanceBalanced_of_adj_of_card_lt`,
  `SimpleGraph.not_isDistanceBalanced_of_adj_of_ncard_ne`,
  `SimpleGraph.IsDistanceBalanced.even_card_of_isBipartite`
- `SimpleGraph.areDistanceBalanced_top`, `SimpleGraph.isDistanceBalanced_top`,
  `SimpleGraph.isLDistanceBalanced_top_iff`, `SimpleGraph.cycleSwapIso`,
  `SimpleGraph.ediam_cycleGraph`, `SimpleGraph.diam_cycleGraph`,
  `SimpleGraph.isLDistanceBalanced_cycleGraph`, `SimpleGraph.isDistanceBalanced_cycleGraph`,
  `SimpleGraph.isLDistanceBalanced_pathGraph_iff`, `SimpleGraph.isDistanceBalanced_pathGraph_iff`,
  `SimpleGraph.not_isDistanceBalanced_pathGraph_three`,
  `SimpleGraph.isLDistanceBalanced_two_pathGraph_three`,
  `SimpleGraph.not_isLDistanceBalanced_two_pathGraph_four`

## References

* Gang Ma, Jianfeng Wang, Sandi Klavžar, *On $\{1,2\}$-distance-balancedness of generalized
  Petersen graphs*, arXiv:2407.02635 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Closer and Equidistant Vertex Sets, Isomorphism Transport, and Cardinality -/

section CloserAndEquidistant

variable {V : Type*}

/-- The *closer vertex set* $W_{xy}^G = \{w \in V \mid \mathrm{edist}_G(w, x) <
\mathrm{edist}_G(w, y)\}$ of vertices strictly closer to `x` than to `y` in `G`. -/
@[expose]
def closerSet (G : SimpleGraph V) (x y : V) : Set V :=
  {w : V | G.edist w x < G.edist w y}

/-- The *equidistant vertex set* ${}_{x}W_{y}^G = \{w \in V \mid \mathrm{edist}_G(w, x) =
\mathrm{edist}_G(w, y)\}$ of vertices at equal extended distance from `x` and `y` in `G`. -/
@[expose]
def equidistantSet (G : SimpleGraph V) (x y : V) : Set V :=
  {w : V | G.edist w x = G.edist w y}

/-- Explicit set-builder characterization of `SimpleGraph.closerSet`. -/
theorem closerSet_def (G : SimpleGraph V) (x y : V) :
    G.closerSet x y = {w : V | G.edist w x < G.edist w y} := rfl

/-- Explicit set-builder characterization of `SimpleGraph.equidistantSet`. -/
theorem equidistantSet_def (G : SimpleGraph V) (x y : V) :
    G.equidistantSet x y = {w : V | G.edist w x = G.edist w y} := rfl

/-- A vertex `w` belongs to `G.closerSet x y` iff `G.edist w x < G.edist w y`. -/
@[simp, grind =]
theorem mem_closerSet {G : SimpleGraph V} {x y w : V} :
    w ∈ G.closerSet x y ↔ G.edist w x < G.edist w y := .rfl

/-- A vertex `w` belongs to `G.equidistantSet x y` iff `G.edist w x = G.edist w y`. -/
@[simp, grind =]
theorem mem_equidistantSet {G : SimpleGraph V} {x y w : V} :
    w ∈ G.equidistantSet x y ↔ G.edist w x = G.edist w y := .rfl

/-- When `w` is reachable from both `x` and `y` in `G`, membership in `G.closerSet x y` is
equivalent to `G.dist w x < G.dist w y`. -/
theorem Reachable.mem_closerSet_iff {G : SimpleGraph V} {x y w : V}
    (hx : G.Reachable w x) (hy : G.Reachable w y) :
    w ∈ G.closerSet x y ↔ G.dist w x < G.dist w y := by
  rw [mem_closerSet, ← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist, Nat.cast_lt]

/-- When `w` is reachable from both `x` and `y` in `G`, membership in `G.equidistantSet x y` is
equivalent to `G.dist w x = G.dist w y`. -/
theorem Reachable.mem_equidistantSet_iff {G : SimpleGraph V} {x y w : V}
    (hx : G.Reachable w x) (hy : G.Reachable w y) :
    w ∈ G.equidistantSet x y ↔ G.dist w x = G.dist w y := by
  rw [mem_equidistantSet, ← hx.coe_dist_eq_edist, ← hy.coe_dist_eq_edist, Nat.cast_inj]

/-- On a connected simple graph `G`, membership in `G.closerSet x y` is equivalent to
`G.dist w x < G.dist w y`. -/
theorem Connected.mem_closerSet_iff {G : SimpleGraph V} (hG : G.Connected) {x y w : V} :
    w ∈ G.closerSet x y ↔ G.dist w x < G.dist w y :=
  Reachable.mem_closerSet_iff (hG w x) (hG w y)

/-- On a connected simple graph `G`, membership in `G.equidistantSet x y` is equivalent to
`G.dist w x = G.dist w y`. -/
theorem Connected.mem_equidistantSet_iff {G : SimpleGraph V} (hG : G.Connected) {x y w : V} :
    w ∈ G.equidistantSet x y ↔ G.dist w x = G.dist w y :=
  Reachable.mem_equidistantSet_iff (hG w x) (hG w y)

/-- On a connected simple graph `G`, `G.closerSet x y` equals
`{w : V | G.dist w x < G.dist w y}`. -/
theorem Connected.closerSet_eq_setOf_dist_lt {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    G.closerSet x y = {w : V | G.dist w x < G.dist w y} := by
  ext w; exact hG.mem_closerSet_iff

/-- On a connected simple graph `G`, `G.equidistantSet x y` equals
`{w : V | G.dist w x = G.dist w y}`. -/
theorem Connected.equidistantSet_eq_setOf_dist_eq {G : SimpleGraph V} (hG : G.Connected)
    (x y : V) : G.equidistantSet x y = {w : V | G.dist w x = G.dist w y} := by
  ext w; exact hG.mem_equidistantSet_iff

/-- No vertex is strictly closer to `x` than to `x` itself. -/
@[simp]
theorem closerSet_self (G : SimpleGraph V) (x : V) : G.closerSet x x = ∅ := by ext w; simp

/-- Every vertex is equidistant from `x` and `x`. -/
@[simp]
theorem equidistantSet_self (G : SimpleGraph V) (x : V) : G.equidistantSet x x = Set.univ := by
  ext w; simp

/-- The equidistant vertex set is symmetric in `x` and `y`. -/
theorem equidistantSet_comm (G : SimpleGraph V) (x y : V) :
    G.equidistantSet x y = G.equidistantSet y x := by ext w; simp [eq_comm]

/-- Membership in `G.equidistantSet x y` is symmetric in `x` and `y`. -/
theorem mem_equidistantSet_comm {G : SimpleGraph V} {x y w : V} :
    w ∈ G.equidistantSet x y ↔ w ∈ G.equidistantSet y x := by rw [equidistantSet_comm]

-- `@[simp]` omitted: `mem_closerSet` already simplifies the LHS `x ∈ G.closerSet x y` (`simpNF`).
/-- Vertex `x` belongs to `G.closerSet x y` if and only if `x ≠ y`. -/
theorem self_mem_closerSet_iff {G : SimpleGraph V} {x y : V} :
    x ∈ G.closerSet x y ↔ x ≠ y := by
  rw [mem_closerSet, edist_self, pos_iff_ne_zero, ne_eq, edist_eq_zero_iff]

/-- Whenever `x ≠ y`, `x` belongs to `G.closerSet x y`. -/
theorem self_mem_closerSet_of_ne {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    x ∈ G.closerSet x y :=
  self_mem_closerSet_iff.mpr hxy

-- `@[simp]` omitted: `simp` discharges `y ∉ G.closerSet x y` via `mem_closerSet` (`simpNF`).
/-- Vertex `y` never belongs to `G.closerSet x y`. -/
theorem right_notMem_closerSet {G : SimpleGraph V} {x y : V} : y ∉ G.closerSet x y := by simp

/-- `G.closerSet x y` is nonempty if and only if `x ≠ y`. -/
@[simp]
theorem closerSet_nonempty_iff {G : SimpleGraph V} {x y : V} :
    (G.closerSet x y).Nonempty ↔ x ≠ y := by
  refine ⟨?_, fun hxy ↦ ⟨x, self_mem_closerSet_of_ne hxy⟩⟩
  rintro ⟨w, hw⟩ rfl
  simp at hw

/-- The two opposite closer sets `G.closerSet x y` and `G.closerSet y x` are disjoint. -/
theorem disjoint_closerSet_symm (G : SimpleGraph V) (x y : V) :
    Disjoint (G.closerSet x y) (G.closerSet y x) :=
  Set.disjoint_left.mpr fun _ hxy hyx ↦ ((mem_closerSet.mp hxy).trans (mem_closerSet.mp hyx)).false

/-- `G.closerSet x y` and `G.equidistantSet x y` are disjoint. -/
theorem disjoint_closerSet_equidistantSet (G : SimpleGraph V) (x y : V) :
    Disjoint (G.closerSet x y) (G.equidistantSet x y) :=
  Set.disjoint_left.mpr fun _ hlt heq ↦ (mem_closerSet.mp hlt).ne (mem_equidistantSet.mp heq)

/-- `G.closerSet y x` and `G.equidistantSet x y` are disjoint. -/
theorem disjoint_closerSet_symm_equidistantSet (G : SimpleGraph V) (x y : V) :
    Disjoint (G.closerSet y x) (G.equidistantSet x y) :=
  Set.disjoint_left.mpr fun _ hlt heq ↦
    (mem_closerSet.mp hlt).ne (mem_equidistantSet.mp heq).symm

/-- Metric trichotomy partition: for any `x, y : V`, the sets `G.closerSet x y`, `G.closerSet y x`,
and `G.equidistantSet x y` cover `Set.univ`. -/
theorem closerSet_union_closerSet_union_equidistantSet (G : SimpleGraph V) (x y : V) :
    G.closerSet x y ∪ G.closerSet y x ∪ G.equidistantSet x y = Set.univ := by
  ext w
  simp only [Set.mem_union, mem_closerSet, mem_equidistantSet, Set.mem_univ, iff_true]
  rcases lt_trichotomy (G.edist w x) (G.edist w y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact Or.inr heq
  · exact Or.inl (Or.inr hgt)

/-- Extended-cardinality partition identity: for any `G : SimpleGraph V` and `x, y : V`, the sum of
`encard` over `G.closerSet x y`, `G.closerSet y x`, and `G.equidistantSet x y` equals
`ENat.card V`. -/
theorem encard_closerSet_add_encard_closerSet_add_encard_equidistantSet
    (G : SimpleGraph V) (x y : V) :
    (G.closerSet x y).encard + (G.closerSet y x).encard + (G.equidistantSet x y).encard =
      ENat.card V := by
  have hdisj : Disjoint (G.closerSet x y ∪ G.closerSet y x) (G.equidistantSet x y) :=
    Disjoint.union_left (G.disjoint_closerSet_equidistantSet x y)
      (G.disjoint_closerSet_symm_equidistantSet x y)
  rw [← Set.encard_union_eq (G.disjoint_closerSet_symm x y), ← Set.encard_union_eq hdisj,
    G.closerSet_union_closerSet_union_equidistantSet x y, Set.encard_univ]

/-- Finite-cardinality partition identity: on a finite vertex type `V`,
`(G.closerSet x y).ncard + (G.closerSet y x).ncard + (G.equidistantSet x y).ncard = Nat.card V`. -/
theorem ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet [Finite V]
    (G : SimpleGraph V) (x y : V) :
    (G.closerSet x y).ncard + (G.closerSet y x).ncard + (G.equidistantSet x y).ncard =
      Nat.card V := by
  have hdisj : Disjoint (G.closerSet x y ∪ G.closerSet y x) (G.equidistantSet x y) :=
    Disjoint.union_left (G.disjoint_closerSet_equidistantSet x y)
      (G.disjoint_closerSet_symm_equidistantSet x y)
  have hu := Set.ncard_union_eq hdisj
  rw [Set.ncard_union_eq (G.disjoint_closerSet_symm x y),
    G.closerSet_union_closerSet_union_equidistantSet x y, Set.ncard_univ] at hu
  exact hu.symm

/-- In the complete graph `⊤ : SimpleGraph V`, for any distinct vertices `x ≠ y`, the closer set of
`x` relative to `y` is `{x}`. -/
theorem closerSet_top_of_ne {x y : V} (hxy : x ≠ y) :
    (⊤ : SimpleGraph V).closerSet x y = {x} := by
  ext w
  simp only [mem_closerSet, Set.mem_singleton_iff]
  rcases eq_or_ne w x with rfl | hwx
  · simp [edist_top_of_ne hxy]
  · simp only [edist_top_of_ne hwx, hwx, iff_false, not_lt]
    rcases eq_or_ne w y with rfl | hwy <;> simp [edist_top_of_ne, *]

/-- In the complete graph `⊤ : SimpleGraph V`, for any distinct vertices `x ≠ y`, the equidistant
set of `x` and `y` is `{x, y}ᶜ`. -/
theorem equidistantSet_top_of_ne {x y : V} (hxy : x ≠ y) :
    (⊤ : SimpleGraph V).equidistantSet x y = ({x, y} : Set V)ᶜ := by
  ext w
  simp only [mem_equidistantSet, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or]
  rcases eq_or_ne w x with rfl | hwx
  · simp [edist_top_of_ne hxy]
  · rcases eq_or_ne w y with rfl | hwy <;> simp [edist_top_of_ne, *]

end CloserAndEquidistant

section IsoAndBipartite

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Pulling `H.closerSet (φ x) (φ y)` back along `φ : G ≃g H` yields `G.closerSet x y`. -/
theorem Iso.preimage_closerSet (φ : G ≃g H) (x y : V) :
    φ ⁻¹' H.closerSet (φ x) (φ y) = G.closerSet x y := by ext w; simp

/-- Pushing `G.closerSet x y` forward along `φ : G ≃g H` yields `H.closerSet (φ x) (φ y)`. -/
theorem Iso.image_closerSet (φ : G ≃g H) (x y : V) :
    φ '' G.closerSet x y = H.closerSet (φ x) (φ y) := by
  rw [← φ.preimage_closerSet x y]; exact φ.toEquiv.image_preimage _

/-- Pulling `H.equidistantSet (φ x) (φ y)` back along `φ : G ≃g H` yields `G.equidistantSet x y`. -/
theorem Iso.preimage_equidistantSet (φ : G ≃g H) (x y : V) :
    φ ⁻¹' H.equidistantSet (φ x) (φ y) = G.equidistantSet x y := by ext w; simp

/-- Pushing `G.equidistantSet x y` forward along `φ : G ≃g H` yields
`H.equidistantSet (φ x) (φ y)`. -/
theorem Iso.image_equidistantSet (φ : G ≃g H) (x y : V) :
    φ '' G.equidistantSet x y = H.equidistantSet (φ x) (φ y) := by
  rw [← φ.preimage_equidistantSet x y]; exact φ.toEquiv.image_preimage _

/-- Canonical bijection `G.closerSet x y ≃ H.closerSet (φ x) (φ y)` induced by `φ : G ≃g H`. -/
@[expose]
def Iso.closerSetEquiv (φ : G ≃g H) (x y : V) :
    G.closerSet x y ≃ H.closerSet (φ x) (φ y) where
  toFun w := ⟨φ w.val, mem_closerSet.mpr (by simpa using mem_closerSet.mp w.property)⟩
  invFun w := ⟨φ.symm w.val, mem_closerSet.mpr
      (by simpa [← φ.edist_eq] using mem_closerSet.mp w.property)⟩
  left_inv w := Subtype.ext (φ.symm_apply_apply w.val)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.val)

@[simp, grind =]
theorem Iso.coe_closerSetEquiv_apply (φ : G ≃g H) (x y : V) (w : G.closerSet x y) :
    (φ.closerSetEquiv x y w : W) = φ w := rfl

@[simp, grind =]
theorem Iso.coe_closerSetEquiv_symm_apply (φ : G ≃g H) (x y : V)
    (w : H.closerSet (φ x) (φ y)) :
    ((φ.closerSetEquiv x y).symm w : V) = φ.symm w := rfl

/-- Canonical bijection `G.equidistantSet x y ≃ H.equidistantSet (φ x) (φ y)` induced by
`φ : G ≃g H`. -/
@[expose]
def Iso.equidistantSetEquiv (φ : G ≃g H) (x y : V) :
    G.equidistantSet x y ≃ H.equidistantSet (φ x) (φ y) where
  toFun w := ⟨φ w.val, mem_equidistantSet.mpr (by simpa using mem_equidistantSet.mp w.property)⟩
  invFun w := ⟨φ.symm w.val,
    mem_equidistantSet.mpr (by simpa [← φ.edist_eq] using mem_equidistantSet.mp w.property)⟩
  left_inv w := Subtype.ext (φ.symm_apply_apply w.val)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.val)

@[simp, grind =]
theorem Iso.coe_equidistantSetEquiv_apply (φ : G ≃g H) (x y : V) (w : G.equidistantSet x y) :
    (φ.equidistantSetEquiv x y w : W) = φ w := rfl

@[simp, grind =]
theorem Iso.coe_equidistantSetEquiv_symm_apply (φ : G ≃g H) (x y : V)
    (w : H.equidistantSet (φ x) (φ y)) :
    ((φ.equidistantSetEquiv x y).symm w : V) = φ.symm w := rfl

/-- Graph isomorphisms preserve `Set.ncard` of closer vertex sets. -/
@[simp]
theorem Iso.ncard_closerSet (φ : G ≃g H) (x y : V) :
    (H.closerSet (φ x) (φ y)).ncard = (G.closerSet x y).ncard := by
  rw [← φ.image_closerSet x y, Set.ncard_image_of_injective _ φ.injective]

/-- Graph isomorphisms preserve `Set.ncard` of equidistant vertex sets. -/
@[simp]
theorem Iso.ncard_equidistantSet (φ : G ≃g H) (x y : V) :
    (H.equidistantSet (φ x) (φ y)).ncard = (G.equidistantSet x y).ncard := by
  rw [← φ.image_equidistantSet x y, Set.ncard_image_of_injective _ φ.injective]

private lemma coloring_fin_two_even_length_iff {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), Even p.length ↔ c u = c v
  | _, _, .nil => by simp
  | u, v, .cons (v := z) hadj q => by
    have hne : c u ≠ c z := c.valid hadj
    have hstep : c z = c v ↔ c u ≠ c v := by
      revert hne
      generalize c u = a, c z = b, c v = d
      fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
    rw [Walk.length_cons, Nat.even_add_one, coloring_fin_two_even_length_iff c q, hstep, ne_eq,
      not_not]

/-- In a connected bipartite simple graph `G`, no vertex is equidistant from the two endpoints of
an edge `x ~ y`. -/
theorem Connected.equidistantSet_eq_empty_of_isBipartite_of_adj {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {x y : V} (hadj : G.Adj x y) :
    G.equidistantSet x y = ∅ := by
  obtain ⟨c⟩ := hbip
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have hdist : G.dist w x = G.dist w y := hconn.mem_equidistantSet_iff.mp hw
  obtain ⟨px, hpx⟩ := hconn.exists_walk_length_eq_dist w x
  obtain ⟨py, hpy⟩ := hconn.exists_walk_length_eq_dist w y
  let closed : G.Walk x x := px.reverse.append (py.append hadj.symm.toWalk)
  have hlen : closed.length = 2 * G.dist w x + 1 := by
    simp only [closed, Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil]
    omega
  have heven : Even closed.length := (coloring_fin_two_even_length_iff c closed).mpr rfl
  rw [hlen, Nat.even_add_one, Nat.not_even_iff_odd] at heven
  exact Nat.not_odd_iff_even.mpr (even_two_mul _) heven

end IsoAndBipartite

section CloserVertexCard

variable {V W : Type*}

/-- The number of vertices strictly closer to `a` than to `b` in `G` under extended shortest-path
distance (`(G.closerSet a b).ncard`, taking `0` when infinite). -/
@[expose]
noncomputable def closerVertexCard (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.closerSet a b).ncard

/-- Characterization of `SimpleGraph.closerVertexCard` as `(G.closerSet a b).ncard`. -/
theorem closerVertexCard_eq_ncard_closerSet (G : SimpleGraph V) (a b : V) :
    G.closerVertexCard a b = (G.closerSet a b).ncard := rfl

/-- Definitional expansion of `SimpleGraph.closerVertexCard`. -/
theorem closerVertexCard_def (G : SimpleGraph V) (a b : V) :
    G.closerVertexCard a b = {w : V | G.edist w a < G.edist w b}.ncard := by rfl

@[simp]
theorem closerVertexCard_self (G : SimpleGraph V) (a : V) :
    G.closerVertexCard a a = 0 := by
  simp [closerVertexCard_eq_ncard_closerSet]

/-- On a connected graph, `closerVertexCard` reduces to natural-number `G.dist`. -/
theorem Connected.closerVertexCard_eq_ncard_dist_lt {G : SimpleGraph V} (hconn : G.Connected)
    (a b : V) : G.closerVertexCard a b = {w : V | G.dist w a < G.dist w b}.ncard := by
  rw [closerVertexCard_eq_ncard_closerSet, hconn.closerSet_eq_setOf_dist_lt]

/-- For distinct vertices `a ≠ b` in a finite graph, `1 ≤ G.closerVertexCard a b`. -/
theorem one_le_closerVertexCard_of_ne [Finite V] {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    1 ≤ G.closerVertexCard a b := by
  rw [closerVertexCard_eq_ncard_closerSet]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, self_mem_closerSet_of_ne hab⟩

/-- On a finite connected bipartite graph, for every edge `a ~ b`, the closer vertex sets
partition all vertices of `G`. -/
theorem IsBipartite.closerVertexCard_add_eq_card [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {a b : V} (hadj : G.Adj a b) :
    G.closerVertexCard a b + G.closerVertexCard b a = Nat.card V := by
  have hpart := G.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet a b
  rw [hconn.equidistantSet_eq_empty_of_isBipartite_of_adj hbip hadj, Set.ncard_empty,
    add_zero] at hpart
  simpa [closerVertexCard_eq_ncard_closerSet] using hpart

/-- Graph isomorphisms preserve `closerVertexCard`. -/
@[simp]
theorem Iso.closerVertexCard_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (a b : V) : H.closerVertexCard (f a) (f b) = G.closerVertexCard a b :=
  f.ncard_closerSet a b

end CloserVertexCard

/-! ### 2. Pairwise Distance-Balanced Vertices and Isomorphism Transport -/

section PairwiseDistanceBalanced

variable {V W : Type*}

/-- Two vertices `x, y : V` are *distance-balanced* in `G : SimpleGraph V` if there exists a
bijection (`Equiv`) between `G.closerSet x y` and `G.closerSet y x`. -/
@[expose]
def AreDistanceBalanced (G : SimpleGraph V) (x y : V) : Prop :=
  Nonempty (G.closerSet x y ≃ G.closerSet y x)

/-- Definitional unfolding of `SimpleGraph.AreDistanceBalanced`. -/
theorem areDistanceBalanced_def (G : SimpleGraph V) (x y : V) :
    G.AreDistanceBalanced x y ↔ Nonempty (G.closerSet x y ≃ G.closerSet y x) := .rfl

/-- Every vertex is distance-balanced with itself. -/
@[refl]
theorem AreDistanceBalanced.refl {G : SimpleGraph V} (x : V) : G.AreDistanceBalanced x x :=
  ⟨Equiv.refl _⟩

/-- Pairwise distance balance is symmetric. -/
@[symm]
theorem AreDistanceBalanced.symm {G : SimpleGraph V} {x y : V}
    (h : G.AreDistanceBalanced x y) : G.AreDistanceBalanced y x :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Symmetry equivalence for `SimpleGraph.AreDistanceBalanced`. -/
theorem areDistanceBalanced_comm {G : SimpleGraph V} {x y : V} :
    G.AreDistanceBalanced x y ↔ G.AreDistanceBalanced y x :=
  ⟨AreDistanceBalanced.symm, AreDistanceBalanced.symm⟩

/-- On a finite vertex type `V`, `x` and `y` are distance-balanced in `G` if and only if
`(G.closerSet x y).ncard = (G.closerSet y x).ncard`. -/
theorem areDistanceBalanced_iff_ncard_eq [Finite V] {G : SimpleGraph V} {x y : V} :
    G.AreDistanceBalanced x y ↔ (G.closerSet x y).ncard = (G.closerSet y x).ncard := by
  rw [areDistanceBalanced_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine ⟨fun ⟨e⟩ ↦ Nat.card_congr e, fun h ↦ ?_⟩
  let _ := Fintype.ofFinite (G.closerSet x y)
  let _ := Fintype.ofFinite (G.closerSet y x)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ⟨Fintype.equivOfCardEq h⟩

/-- On a finite vertex type `V`, `x` and `y` are distance-balanced in `G` if and only if
`G.closerVertexCard x y = G.closerVertexCard y x`. -/
theorem areDistanceBalanced_iff_closerVertexCard_eq [Finite V] {G : SimpleGraph V} {x y : V} :
    G.AreDistanceBalanced x y ↔ G.closerVertexCard x y = G.closerVertexCard y x :=
  areDistanceBalanced_iff_ncard_eq

/-- On a finite vertex type `V`, `x` and `y` are distance-balanced in `G` if and only if
`2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard = Nat.card V`. -/
theorem areDistanceBalanced_iff_two_mul_ncard_add_ncard_eq [Finite V] {G : SimpleGraph V}
    {x y : V} :
    G.AreDistanceBalanced x y ↔
      2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard = Nat.card V := by
  have hpart := G.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet x y
  rw [areDistanceBalanced_iff_ncard_eq]
  omega

/-- Strict majority obstruction: on `[Finite V]`, if
`Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard`, then `x` and `y` are not
distance-balanced in `G`. -/
theorem not_areDistanceBalanced_of_card_lt [Finite V] {G : SimpleGraph V} {x y : V}
    (h : Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard) :
    ¬ G.AreDistanceBalanced x y := by
  rw [areDistanceBalanced_iff_two_mul_ncard_add_ncard_eq]; omega

/-- On `[Finite V]`, if `(G.closerSet x y).ncard ≠ (G.closerSet y x).ncard`, then `x` and `y` are
not distance-balanced in `G`. -/
theorem not_areDistanceBalanced_of_ncard_ne [Finite V] {G : SimpleGraph V} {x y : V}
    (h : (G.closerSet x y).ncard ≠ (G.closerSet y x).ncard) :
    ¬ G.AreDistanceBalanced x y :=
  mt areDistanceBalanced_iff_ncard_eq.mp h

section Iso

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve and reflect pairwise distance balance. -/
@[simp]
theorem Iso.areDistanceBalanced_iff (φ : G ≃g H) {x y : V} :
    H.AreDistanceBalanced (φ x) (φ y) ↔ G.AreDistanceBalanced x y :=
  ⟨fun ⟨e⟩ ↦ ⟨(φ.closerSetEquiv x y).trans (e.trans (φ.closerSetEquiv y x).symm)⟩,
   fun ⟨e⟩ ↦ ⟨(φ.closerSetEquiv x y).symm.trans (e.trans (φ.closerSetEquiv y x))⟩⟩

end Iso

/-- Automorphism swap criterion: if a graph automorphism `φ : G ≃g G` maps `x ↦ y` and `y ↦ x`,
then `x` and `y` are distance-balanced in `G`. -/
theorem areDistanceBalanced_of_iso_swap {G : SimpleGraph V} (φ : G ≃g G) {x y : V}
    (hx : φ x = y) (hy : φ y = x) : G.AreDistanceBalanced x y := by
  have he : G.closerSet x y ≃ G.closerSet (φ x) (φ y) := φ.closerSetEquiv x y
  rw [hx, hy] at he
  exact ⟨he⟩

end PairwiseDistanceBalanced

/-! ### 3. $\ell$-Distance-Balanced Graphs, Obstructions, and Bipartite Parity -/

section LDistanceBalanced

variable {V W : Type*}

/-- A simple graph `G : SimpleGraph V` is *$\ell$-distance-balanced* (`ℓ : ℕ`) if `G` is connected,
`1 ≤ ℓ`, `(ℓ : ℕ∞) ≤ G.ediam`, and every pair of vertices `x, y : V` at extended distance
`G.edist x y = ℓ` is distance-balanced in `G`. -/
@[expose]
def IsLDistanceBalanced (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  G.Connected ∧ 1 ≤ ℓ ∧ (ℓ : ℕ∞) ≤ G.ediam ∧
    ∀ x y : V, G.edist x y = ℓ → G.AreDistanceBalanced x y

/-- A simple graph `G : SimpleGraph V` is *distance-balanced* if it is $1$-distance-balanced. -/
@[expose]
def IsDistanceBalanced (G : SimpleGraph V) : Prop :=
  G.IsLDistanceBalanced 1

/-- Definitional unfolding of `SimpleGraph.IsLDistanceBalanced`. -/
theorem isLDistanceBalanced_def (G : SimpleGraph V) (ℓ : ℕ) :
    G.IsLDistanceBalanced ℓ ↔
      G.Connected ∧ 1 ≤ ℓ ∧ (ℓ : ℕ∞) ≤ G.ediam ∧
        ∀ x y : V, G.edist x y = ℓ → G.AreDistanceBalanced x y := .rfl

/-- Definitional unfolding of `SimpleGraph.IsDistanceBalanced` as `G.IsLDistanceBalanced 1`. -/
theorem isDistanceBalanced_def (G : SimpleGraph V) :
    G.IsDistanceBalanced ↔ G.IsLDistanceBalanced 1 := .rfl

/-- Every $\ell$-distance-balanced graph is connected. -/
theorem IsLDistanceBalanced.connected {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.IsLDistanceBalanced ℓ) : G.Connected := h.1

/-- The scale parameter `ℓ` of an $\ell$-distance-balanced graph satisfies `1 ≤ ℓ`. -/
theorem IsLDistanceBalanced.one_le {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.IsLDistanceBalanced ℓ) : 1 ≤ ℓ := h.2.1

/-- The scale parameter `ℓ` of an $\ell$-distance-balanced graph satisfies `(ℓ : ℕ∞) ≤ G.ediam`. -/
theorem IsLDistanceBalanced.le_ediam {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.IsLDistanceBalanced ℓ) : (ℓ : ℕ∞) ≤ G.ediam := h.2.2.1

/-- In an $\ell$-distance-balanced graph, any two vertices at extended distance `ℓ` are
distance-balanced. -/
theorem IsLDistanceBalanced.areDistanceBalanced {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.IsLDistanceBalanced ℓ) {x y : V} (hd : G.edist x y = ℓ) :
    G.AreDistanceBalanced x y := h.2.2.2 x y hd

/-- Every $\ell$-distance-balanced graph has at least two distinct vertices (`Nontrivial V`). -/
theorem IsLDistanceBalanced.nontrivial {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.IsLDistanceBalanced ℓ) : Nontrivial V := by
  have h1 : (1 : ℕ∞) ≤ (ℓ : ℕ∞) := Nat.cast_le.mpr h.one_le
  exact nontrivial_of_ediam_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one (h1.trans h.le_ediam)))

/-- No simple graph is $0$-distance-balanced. -/
@[simp]
theorem not_isLDistanceBalanced_zero (G : SimpleGraph V) : ¬ G.IsLDistanceBalanced 0 :=
  fun h ↦ by have := h.one_le; omega

/-- No simple graph is $\ell$-distance-balanced when `G.ediam < ℓ`. -/
theorem not_isLDistanceBalanced_of_ediam_lt {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.ediam < ℓ) : ¬ G.IsLDistanceBalanced ℓ :=
  fun hdb ↦ (hdb.le_ediam.trans_lt h).false

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsLDistanceBalanced`. -/
theorem Iso.isLDistanceBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {ℓ : ℕ} : H.IsLDistanceBalanced ℓ ↔ G.IsLDistanceBalanced ℓ := by
  rw [isLDistanceBalanced_def, isLDistanceBalanced_def, φ.connected_iff.symm, φ.ediam_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x y hd ↦ φ.areDistanceBalanced_iff.mp (h (φ x) (φ y) (by simpa using hd)),
    fun h x y hd ↦ ?_⟩
  have hxy := h (φ.symm x) (φ.symm y) (by simpa [← φ.edist_eq] using hd)
  simpa using φ.areDistanceBalanced_iff.mpr hxy

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsDistanceBalanced`. -/
theorem Iso.isDistanceBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.IsDistanceBalanced ↔ G.IsDistanceBalanced :=
  φ.isLDistanceBalanced_iff

section Finite

variable [Finite V]

/-- On a finite vertex type `V`, any $\ell$-distance-balanced graph satisfies `ℓ ≤ G.diam`. -/
theorem IsLDistanceBalanced.le_diam {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.IsLDistanceBalanced ℓ) : ℓ ≤ G.diam := by
  have : Nonempty V := h.connected.nonempty
  have hed : (G.diam : ℕ∞) = G.ediam :=
    natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp h.connected)
  exact Nat.cast_le.mp (h.le_ediam.trans_eq hed.symm)

/-- On a finite vertex type `V`, no graph is $\ell$-distance-balanced when `G.diam < ℓ`. -/
theorem not_isLDistanceBalanced_of_diam_lt {G : SimpleGraph V} {ℓ : ℕ}
    (h : G.diam < ℓ) : ¬ G.IsLDistanceBalanced ℓ :=
  fun hdb ↦ (hdb.le_diam.trans_lt h).false

/-- Finite characterization of `SimpleGraph.IsLDistanceBalanced` in terms of `G.diam`, `G.dist`,
and `Set.ncard` of closer sets. -/
theorem isLDistanceBalanced_iff {G : SimpleGraph V} {ℓ : ℕ} :
    G.IsLDistanceBalanced ℓ ↔
      G.Connected ∧ 1 ≤ ℓ ∧ ℓ ≤ G.diam ∧
        ∀ x y : V, G.dist x y = ℓ → (G.closerSet x y).ncard = (G.closerSet y x).ncard := by
  refine ⟨fun h ↦ ⟨h.connected, h.one_le, h.le_diam, fun x y hd ↦ ?_⟩, ?_⟩
  · have hed : G.edist x y = ℓ := by rw [← (h.connected x y).coe_dist_eq_edist, hd]
    exact areDistanceBalanced_iff_ncard_eq.mp (h.areDistanceBalanced hed)
  · rintro ⟨hconn, hℓ, hdiam, hbal⟩
    have : Nonempty V := hconn.nonempty
    have hediam : (ℓ : ℕ∞) ≤ G.ediam :=
      (Nat.cast_le.mpr hdiam).trans_eq
        (natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn))
    refine ⟨hconn, hℓ, hediam, fun x y hed ↦ areDistanceBalanced_iff_ncard_eq.mpr (hbal x y ?_)⟩
    exact Nat.cast_injective (((hconn x y).coe_dist_eq_edist).trans hed)

/-- Finite characterization of `SimpleGraph.IsDistanceBalanced` via `G.diam` and pairwise distance
balance across adjacent vertices. -/
theorem isDistanceBalanced_iff_adj_areDistanceBalanced {G : SimpleGraph V} :
    G.IsDistanceBalanced ↔
      G.Connected ∧ 1 ≤ G.diam ∧ ∀ x y : V, G.Adj x y → G.AreDistanceBalanced x y := by
  rw [isDistanceBalanced_def, isLDistanceBalanced_iff]
  simp_rw [dist_eq_one_iff_adj, ← areDistanceBalanced_iff_ncard_eq]
  simp

/-- Finite characterization of `SimpleGraph.IsDistanceBalanced` via `G.diam`, adjacency, and
`Set.ncard` equality of closer sets. -/
theorem isDistanceBalanced_iff {G : SimpleGraph V} :
    G.IsDistanceBalanced ↔
      G.Connected ∧ 1 ≤ G.diam ∧
        ∀ x y : V, G.Adj x y → (G.closerSet x y).ncard = (G.closerSet y x).ncard := by
  simp_rw [isDistanceBalanced_iff_adj_areDistanceBalanced, areDistanceBalanced_iff_ncard_eq]

/-- Finite characterization of `SimpleGraph.IsDistanceBalanced` via `G.diam`, adjacency, and
`SimpleGraph.closerVertexCard`. -/
theorem isDistanceBalanced_iff_closerVertexCard {G : SimpleGraph V} :
    G.IsDistanceBalanced ↔
      G.Connected ∧ 1 ≤ G.diam ∧
        ∀ x y : V, G.Adj x y → G.closerVertexCard x y = G.closerVertexCard y x :=
  isDistanceBalanced_iff

/-- Strict majority obstruction (extended distance): on `[Finite V]`, if `G.edist x y = ℓ` and
`Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard`, then `G` is not
$\ell$-distance-balanced. -/
theorem not_isLDistanceBalanced_of_edist_eq_of_card_lt {G : SimpleGraph V} {x y : V} {ℓ : ℕ}
    (hd : G.edist x y = ℓ)
    (hgt : Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard) :
    ¬ G.IsLDistanceBalanced ℓ :=
  fun hG ↦ not_areDistanceBalanced_of_card_lt hgt (hG.areDistanceBalanced hd)

/-- Strict majority obstruction (`ℕ`-valued distance): on `[Finite V]`, if `G.dist x y = ℓ` and
`Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard`, then `G` is not
$\ell$-distance-balanced. -/
theorem not_isLDistanceBalanced_of_card_lt {G : SimpleGraph V} {x y : V} {ℓ : ℕ}
    (hd : G.dist x y = ℓ)
    (hgt : Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard) :
    ¬ G.IsLDistanceBalanced ℓ := by
  intro hG
  have hed : G.edist x y = ℓ := by rw [← (hG.connected x y).coe_dist_eq_edist, hd]
  exact not_isLDistanceBalanced_of_edist_eq_of_card_lt hed hgt hG

/-- Unequal closer-set cardinality obstruction (extended distance): on `[Finite V]`, if
`G.edist x y = ℓ` and `(G.closerSet x y).ncard ≠ (G.closerSet y x).ncard`, then `G` is not
$\ell$-distance-balanced. -/
theorem not_isLDistanceBalanced_of_edist_eq_of_ncard_ne {G : SimpleGraph V} {x y : V} {ℓ : ℕ}
    (hd : G.edist x y = ℓ) (hne : (G.closerSet x y).ncard ≠ (G.closerSet y x).ncard) :
    ¬ G.IsLDistanceBalanced ℓ :=
  fun hG ↦ not_areDistanceBalanced_of_ncard_ne hne (hG.areDistanceBalanced hd)

/-- Unequal closer-set cardinality obstruction (`ℕ`-valued distance): on `[Finite V]`, if
`G.dist x y = ℓ` and `(G.closerSet x y).ncard ≠ (G.closerSet y x).ncard`, then `G` is not
$\ell$-distance-balanced. -/
theorem not_isLDistanceBalanced_of_ncard_ne {G : SimpleGraph V} {x y : V} {ℓ : ℕ}
    (hd : G.dist x y = ℓ) (hne : (G.closerSet x y).ncard ≠ (G.closerSet y x).ncard) :
    ¬ G.IsLDistanceBalanced ℓ := by
  intro hG
  have hed : G.edist x y = ℓ := by rw [← (hG.connected x y).coe_dist_eq_edist, hd]
  exact not_isLDistanceBalanced_of_edist_eq_of_ncard_ne hed hne hG

/-- Strict majority obstruction along an edge: on `[Finite V]`, if `G.Adj x y` and
`Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard`, then `G` is not
distance-balanced. -/
theorem not_isDistanceBalanced_of_adj_of_card_lt {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y)
    (hgt : Nat.card V < 2 * (G.closerSet x y).ncard + (G.equidistantSet x y).ncard) :
    ¬ G.IsDistanceBalanced :=
  not_isLDistanceBalanced_of_edist_eq_of_card_lt (by simpa using edist_eq_one_iff_adj.mpr hadj) hgt

/-- Unequal closer-set cardinality obstruction along an edge: on `[Finite V]`, if `G.Adj x y` and
`(G.closerSet x y).ncard ≠ (G.closerSet y x).ncard`, then `G` is not distance-balanced. -/
theorem not_isDistanceBalanced_of_adj_of_ncard_ne {G : SimpleGraph V} {x y : V}
    (hadj : G.Adj x y) (hne : (G.closerSet x y).ncard ≠ (G.closerSet y x).ncard) :
    ¬ G.IsDistanceBalanced :=
  not_isLDistanceBalanced_of_edist_eq_of_ncard_ne (by simpa using edist_eq_one_iff_adj.mpr hadj) hne

end Finite

/-- Every finite bipartite distance-balanced graph has an even number of vertices. -/
theorem IsDistanceBalanced.even_card_of_isBipartite [Finite V] {G : SimpleGraph V}
    (hdb : G.IsDistanceBalanced) (hbip : G.IsBipartite) : Even (Nat.card V) := by
  have : Nontrivial V := hdb.nontrivial
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hdb.connected u v
  have hadj : G.Adj u p.snd := p.adj_snd (Walk.not_nil_of_ne huv)
  have hemp : G.equidistantSet u p.snd = ∅ :=
    hdb.connected.equidistantSet_eq_empty_of_isBipartite_of_adj hbip hadj
  have hbal : G.AreDistanceBalanced u p.snd :=
    hdb.areDistanceBalanced (by simpa using edist_eq_one_iff_adj.mpr hadj)
  have hcard := areDistanceBalanced_iff_two_mul_ncard_add_ncard_eq.mp hbal
  rw [hemp, Set.ncard_empty, add_zero] at hcard
  exact ⟨(G.closerSet u p.snd).ncard, by omega⟩

end LDistanceBalanced

/-! ### 4. Complete Graphs, Cycle Graphs, and Path Graph Separation -/

section CompleteAndCycleGraphs

section CompleteGraph

variable {V : Type*}

/-- Every pair of vertices in `(⊤ : SimpleGraph V)` is distance-balanced. -/
theorem areDistanceBalanced_top (x y : V) : (⊤ : SimpleGraph V).AreDistanceBalanced x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact AreDistanceBalanced.refl x
  · rw [areDistanceBalanced_def, closerSet_top_of_ne hxy, closerSet_top_of_ne hxy.symm]
    exact ⟨{ toFun := fun _ ↦ ⟨y, rfl⟩
             invFun := fun _ ↦ ⟨x, rfl⟩
             left_inv := fun ⟨_, hw⟩ ↦ Subtype.ext hw.symm
             right_inv := fun ⟨_, hw⟩ ↦ Subtype.ext hw.symm }⟩

/-- Every complete graph `(⊤ : SimpleGraph V)` on a `[Nontrivial V]` vertex type is
distance-balanced. -/
theorem isDistanceBalanced_top [Nontrivial V] : (⊤ : SimpleGraph V).IsDistanceBalanced :=
  ⟨connected_top, le_rfl, by simp [ediam_top], fun x y _ ↦ areDistanceBalanced_top x y⟩

/-- The complete graph `(⊤ : SimpleGraph V)` is $\ell$-distance-balanced if and only if
`Nontrivial V` and `ℓ = 1`. -/
theorem isLDistanceBalanced_top_iff {ℓ : ℕ} :
    (⊤ : SimpleGraph V).IsLDistanceBalanced ℓ ↔ Nontrivial V ∧ ℓ = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hℓ⟩ ↦ hℓ ▸ isDistanceBalanced_top⟩
  have hnt : Nontrivial V := h.nontrivial
  have h1 : ℓ ≤ 1 := Nat.cast_le.mp (ediam_top (α := V) ▸ h.le_ediam)
  have hge : 1 ≤ ℓ := h.one_le
  exact ⟨hnt, by omega⟩

end CompleteGraph

section CycleGraph

/-- Dihedral reflection automorphism $z \mapsto x + y - z$ of `SimpleGraph.cycleGraph n` exchanging
any two given vertices `x, y : Fin n`. -/
@[expose]
def cycleSwapIso {n : ℕ} (x y : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun z := x + y - z
  invFun z := x + y - z
  left_inv z := by have : NeZero n := x.neZero; exact sub_sub_cancel (x + y) z
  right_inv z := by have : NeZero n := x.neZero; exact sub_sub_cancel (x + y) z
  map_rel_iff' {a b} := by
    match n with
    | 0 => exact x.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 =>
      simp only [Equiv.coe_fn_mk, cycleGraph_adj]
      have h1 : (x + y - a) - (x + y - b) = b - a := by abel
      have h2 : (x + y - b) - (x + y - a) = a - b := by abel
      rw [h1, h2, or_comm]

/-- Explicit evaluation of `SimpleGraph.cycleSwapIso`. -/
@[simp, grind =]
theorem cycleSwapIso_apply {n : ℕ} (x y z : Fin n) : cycleSwapIso x y z = x + y - z := rfl

@[simp]
theorem cycleSwapIso_symm {n : ℕ} (x y : Fin n) :
    (cycleSwapIso x y).symm = cycleSwapIso x y := by
  ext z; rfl

/-- `SimpleGraph.cycleSwapIso x y` maps `x` to `y`. -/
theorem cycleSwapIso_self_left {n : ℕ} (x y : Fin n) : cycleSwapIso x y x = y := by
  have : NeZero n := x.neZero; rw [cycleSwapIso_apply, add_sub_cancel_left]

/-- `SimpleGraph.cycleSwapIso x y` maps `y` to `x`. -/
theorem cycleSwapIso_self_right {n : ℕ} (x y : Fin n) : cycleSwapIso x y y = x := by
  have : NeZero n := x.neZero; rw [cycleSwapIso_apply, add_sub_cancel_right]

/-- Every pair of vertices in `SimpleGraph.cycleGraph n` is distance-balanced. -/
theorem areDistanceBalanced_cycleGraph {n : ℕ} (x y : Fin n) :
    (cycleGraph n).AreDistanceBalanced x y :=
  areDistanceBalanced_of_iso_swap (cycleSwapIso x y)
    (cycleSwapIso_self_left x y) (cycleSwapIso_self_right x y)

/-- Exact extended diameter of `SimpleGraph.cycleGraph n`: equals `⌊n / 2⌋` for every `n : ℕ`. -/
theorem ediam_cycleGraph (n : ℕ) : (cycleGraph n).ediam = ((n / 2 : ℕ) : ℕ∞) := by
  rcases n with _ | m
  · exact ediam_eq_zero_of_subsingleton
  · simp [ediam, eccent_cycleGraph]

/-- Exact finite diameter of `SimpleGraph.cycleGraph n`: equals `n / 2` for every `n : ℕ`. -/
theorem diam_cycleGraph (n : ℕ) : (cycleGraph n).diam = n / 2 := by
  rw [diam, ediam_cycleGraph, ENat.toNat_natCast]

/-- For `3 ≤ n`, `1 ≤ ℓ`, and `ℓ ≤ (cycleGraph n).diam`, the cycle graph `SimpleGraph.cycleGraph n`
is $\ell$-distance-balanced. -/
theorem isLDistanceBalanced_cycleGraph {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ : 1 ≤ ℓ)
    (hdiam : ℓ ≤ (cycleGraph n).diam) : (cycleGraph n).IsLDistanceBalanced ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hconn : (cycleGraph (m + 1)).Connected := connected_cycleGraph_add_one
  have hed : (ℓ : ℕ∞) ≤ (cycleGraph (m + 1)).ediam :=
    (Nat.cast_le.mpr hdiam).trans_eq
      (natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hconn))
  exact ⟨hconn, hℓ, hed, fun x y _ ↦ areDistanceBalanced_cycleGraph x y⟩

/-- For `3 ≤ n`, `1 ≤ ℓ`, and `ℓ ≤ n / 2`, the cycle graph `SimpleGraph.cycleGraph n` is
$\ell$-distance-balanced. -/
theorem isLDistanceBalanced_cycleGraph_of_le_div_two {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ : 1 ≤ ℓ)
    (hle : ℓ ≤ n / 2) : (cycleGraph n).IsLDistanceBalanced ℓ :=
  isLDistanceBalanced_cycleGraph hn hℓ ((diam_cycleGraph n).symm ▸ hle)

/-- For every `n ≥ 3`, the cycle graph `SimpleGraph.cycleGraph n` is distance-balanced. -/
theorem isDistanceBalanced_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsDistanceBalanced :=
  isLDistanceBalanced_cycleGraph_of_le_div_two hn le_rfl (by omega)

end CycleGraph

end CompleteAndCycleGraphs

/-! ### 5. Path Graph Characterization and Separation Witnesses -/

section PathGraphs

private lemma edist_pathGraph {n : ℕ} (i j : Fin n) :
    (pathGraph n).edist i j = ((j : ℕ) - i + (i - j) : ℕ) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by have := i.isLt; omega)
  rw [← (hconn i j).coe_dist_eq_edist, dist_pathGraph_eq_natDist, Nat.dist]
  congr 1; omega

private lemma ediam_pathGraph_eq (n : ℕ) : (pathGraph n).ediam = ((n - 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ediam_eq_zero_of_subsingleton
  · refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_pathGraph, Nat.cast_le]; omega
    · calc ((n - 1 : ℕ) : ℕ∞)
          = (pathGraph n).edist ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by rw [edist_pathGraph]; simp
        _ ≤ (pathGraph n).ediam := edist_le_ediam

private lemma diam_pathGraph_eq (n : ℕ) : (pathGraph n).diam = n - 1 := by
  rw [diam, ediam_pathGraph_eq, ENat.toNat_natCast]

/-- For every `n ≥ 2`, the path graph `SimpleGraph.pathGraph n` is `(n - 1)`-distance-balanced. -/
theorem isLDistanceBalanced_pred_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsLDistanceBalanced (n - 1) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine ⟨hconn, by omega, (ediam_pathGraph_eq n).ge, fun x y hd ↦ ?_⟩
  rw [edist_pathGraph, Nat.cast_inj] at hd
  have hrev0 : TauCeti.pathGraphRevIso n ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    ext; simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev]
  have hrev1 : TauCeti.pathGraphRevIso n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
  have hbal01 : (pathGraph n).AreDistanceBalanced ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    areDistanceBalanced_of_iso_swap (TauCeti.pathGraphRevIso n) hrev0 hrev1
  have hx := x.isLt
  have hy := y.isLt
  rcases le_total x.val y.val with hxy | hyx
  · have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hy1 : y = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx0, hy1]; exact hbal01
  · have hx1 : x = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hy0 : y = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx1, hy0]; exact hbal01.symm

/-- Complete characterization of $\ell$-distance-balanced path graphs: `pathGraph n` is
$\ell$-distance-balanced if and only if `2 ≤ n` and `ℓ = n - 1`. -/
theorem isLDistanceBalanced_pathGraph_iff {n ℓ : ℕ} :
    (pathGraph n).IsLDistanceBalanced ℓ ↔ 2 ≤ n ∧ ℓ = n - 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hℓ⟩ ↦ hℓ ▸ isLDistanceBalanced_pred_pathGraph hn⟩
  have hn : 2 ≤ n := Fin.nontrivial_iff_two_le.mp h.nontrivial
  have hle : ℓ ≤ n - 1 := diam_pathGraph_eq n ▸ h.le_diam
  have h1 : 1 ≤ ℓ := h.one_le
  refine ⟨hn, ?_⟩
  by_contra hne
  have hlt : ℓ + 1 < n := by omega
  let x : Fin n := ⟨ℓ, by omega⟩
  let y : Fin n := ⟨0, by omega⟩
  let z : Fin n := ⟨ℓ + 1, hlt⟩
  have hdist : (pathGraph n).edist x y = ℓ := by rw [edist_pathGraph]; simp [x, y]
  have hbal : ((pathGraph n).closerSet x y).ncard = ((pathGraph n).closerSet y x).ncard :=
    areDistanceBalanced_iff_ncard_eq.mp (h.areDistanceBalanced hdist)
  let f : Fin n → Fin n := fun w ↦ if hw : w.val ≤ ℓ then ⟨ℓ - w.val, by omega⟩ else w
  have hf_injOn : Set.InjOn f ((pathGraph n).closerSet y x) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [mem_closerSet, edist_pathGraph, edist_pathGraph, Nat.cast_lt] at hw₁ hw₂
    have h1le : w₁.val ≤ ℓ := by simp only [x, y] at hw₁; omega
    have h2le : w₂.val ≤ ℓ := by simp only [x, y] at hw₂; omega
    have hval := congrArg Fin.val heq
    simp only [f, h1le, h2le, ↓reduceDIte] at hval
    exact Fin.ext (by omega)
  have hf_sub : f '' (pathGraph n).closerSet y x ⊆ (pathGraph n).closerSet x y := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closerSet, edist_pathGraph, edist_pathGraph, Nat.cast_lt] at hw ⊢
    simp only [x, y] at hw ⊢
    have hwle : w.val ≤ ℓ := by omega
    simp only [f, hwle, ↓reduceDIte]; omega
  have hz_mem : z ∈ (pathGraph n).closerSet x y := by
    rw [mem_closerSet, edist_pathGraph, edist_pathGraph, Nat.cast_lt]
    simp only [x, y, z]; omega
  have hz_notMem : z ∉ f '' (pathGraph n).closerSet y x := by
    rintro ⟨w, hw, hwz⟩
    rw [mem_closerSet, edist_pathGraph, edist_pathGraph, Nat.cast_lt] at hw
    simp only [x, y] at hw
    have hwle : w.val ≤ ℓ := by omega
    have hval := congrArg Fin.val hwz
    simp only [f, hwle, ↓reduceDIte, z] at hval; omega
  have hssub : f '' (pathGraph n).closerSet y x ⊂ (pathGraph n).closerSet x y :=
    Set.ssubset_iff_of_subset hf_sub |>.mpr ⟨z, hz_mem, hz_notMem⟩
  have hlt_card : ((pathGraph n).closerSet y x).ncard < ((pathGraph n).closerSet x y).ncard := by
    rw [← hf_injOn.ncard_image]; exact Set.ncard_lt_ncard hssub
  omega

/-- Complete characterization of distance-balanced path graphs: `pathGraph n` is distance-balanced
if and only if `n = 2`. -/
theorem isDistanceBalanced_pathGraph_iff {n : ℕ} :
    (pathGraph n).IsDistanceBalanced ↔ n = 2 := by
  rw [isDistanceBalanced_def, isLDistanceBalanced_pathGraph_iff]; omega

/-- The 3-vertex path graph `SimpleGraph.pathGraph 3` is not distance-balanced (explicitly
witnessed along edge `{1, 0}` via strict majority imbalance). -/
theorem not_isDistanceBalanced_pathGraph_three : ¬ (pathGraph 3).IsDistanceBalanced := by
  have hadj : (pathGraph 3).Adj 1 0 := pathGraph_adj.mpr (.inr rfl)
  have hcloser : (pathGraph 3).closerSet 1 0 = ({1, 2} : Set (Fin 3)) := by
    ext w; rw [mem_closerSet, edist_pathGraph, edist_pathGraph, Nat.cast_lt]
    fin_cases w <;> decide
  have hcard : ((pathGraph 3).closerSet 1 0).ncard = 2 := by
    rw [hcloser]; exact Set.ncard_pair (by decide)
  exact not_isDistanceBalanced_of_adj_of_card_lt hadj (by rw [Nat.card_fin, hcard]; omega)

/-- The 3-vertex path graph `SimpleGraph.pathGraph 3` is $2$-distance-balanced, witnessing that
`IsLDistanceBalanced 2` does not imply `IsDistanceBalanced`. -/
theorem isLDistanceBalanced_two_pathGraph_three : (pathGraph 3).IsLDistanceBalanced 2 :=
  isLDistanceBalanced_pred_pathGraph (by decide)

/-- The 4-vertex path graph `SimpleGraph.pathGraph 4` is not $2$-distance-balanced (explicitly
witnessed at `(2, 0)` via strict majority imbalance). -/
theorem not_isLDistanceBalanced_two_pathGraph_four : ¬ (pathGraph 4).IsLDistanceBalanced 2 := by
  have hed : (pathGraph 4).edist 2 0 = 2 := by rw [edist_pathGraph]; decide
  have hcloser : (pathGraph 4).closerSet 2 0 = ({2, 3} : Set (Fin 4)) := by
    ext w; rw [mem_closerSet, edist_pathGraph, edist_pathGraph, Nat.cast_lt]
    fin_cases w <;> decide
  have heq : (pathGraph 4).equidistantSet 2 0 = ({1} : Set (Fin 4)) := by
    ext w; rw [mem_equidistantSet, edist_pathGraph, edist_pathGraph, Nat.cast_inj]
    fin_cases w <;> decide
  have hc1 : ((pathGraph 4).closerSet 2 0).ncard = 2 := by
    rw [hcloser]; exact Set.ncard_pair (by decide)
  have hc2 : ((pathGraph 4).equidistantSet 2 0).ncard = 1 := by rw [heq, Set.ncard_singleton]
  exact not_isLDistanceBalanced_of_edist_eq_of_card_lt hed
    (by rw [Nat.card_fin, hc1, hc2]; omega)

/-- The 4-vertex path graph `SimpleGraph.pathGraph 4` is $3$-distance-balanced. -/
theorem isLDistanceBalanced_three_pathGraph_four : (pathGraph 4).IsLDistanceBalanced 3 :=
  isLDistanceBalanced_pred_pathGraph (by decide)

/-- Finite witness (`pathGraph 3`) that $2$-distance balance does not imply $1$-distance balance. -/
theorem exists_isLDistanceBalanced_two_not_isDistanceBalanced :
    ∃ G : SimpleGraph (Fin 3), G.IsLDistanceBalanced 2 ∧ ¬ G.IsDistanceBalanced :=
  ⟨pathGraph 3, isLDistanceBalanced_two_pathGraph_three, not_isDistanceBalanced_pathGraph_three⟩

/-- Finite witness (`⊤ : SimpleGraph (Fin 3)`) that $1$-distance balance does not imply
$2$-distance balance. -/
theorem exists_isDistanceBalanced_not_isLDistanceBalanced_two :
    ∃ G : SimpleGraph (Fin 3), G.IsDistanceBalanced ∧ ¬ G.IsLDistanceBalanced 2 :=
  ⟨⊤, isDistanceBalanced_top, by rw [isLDistanceBalanced_top_iff]; simp⟩

end PathGraphs

end SimpleGraph
