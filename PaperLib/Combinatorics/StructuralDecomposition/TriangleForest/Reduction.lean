/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision

import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.PlanarProductBridge

/-!
# Reduction to Maximal Planar Graphs

Every finite Wagner-planar graph on at least four vertices is a spanning subgraph of a maximal
planar graph (in the sense of `SimpleGraph.IsMaximalPlanarGraph`: Kuratowski-planar with
`|E| + 6 = 3|V|`) on the same vertex set, which contains a triangle. This reduces Thomassen's planar
triangle-forest partition theorem (C. Thomassen, *Decomposing a planar graph into degenerate
graphs*, J. Combin. Theory Ser. B 65 (1995), 305--314, Theorem 4.1) to maximal planar graphs.

The triangulation comes from
`PaperLib.ProductStructure.exists_triangulated_planarMap_of_isWagnerPlanar`; its edge count from
`SimpleGraph.PlanarRotation.IsTriangularRotation.ncard_edgeSet_add_six`.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- Iterating the face permutation of `M.toPlanarRotation` is conjugate, by dart reversal, to
iterating the face permutation of the planar map `M`. -/
theorem PlanarMap.iterate_facePerm_toPlanarRotation {G : SimpleGraph V} (M : PlanarMap G)
    (n : ℕ) (d : G.Dart) :
    (M.toPlanarRotation.facePerm)^[n] d = ((M.facePerm)^[n] d.symm).symm := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      PlanarRotation.facePerm_apply, PlanarMap.toPlanarRotation_rot, PlanarMap.facePerm_apply]

/-- A planar map all of whose faces are triangles gives a triangular planar rotation system. -/
theorem PlanarMap.isTriangularRotation_toPlanarRotation {G : SimpleGraph V} (M : PlanarMap G)
    (htri : ∀ d : G.Dart, (M.facePerm ^ 3) d = d) : M.toPlanarRotation.IsTriangularRotation := by
  intro d
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine Function.minimalPeriod_eq_prime ?_ ?_
  · change (M.toPlanarRotation.facePerm)^[3] d = d
    rw [PlanarMap.iterate_facePerm_toPlanarRotation, Equiv.Perm.iterate_eq_pow, htri,
      Dart.symm_symm]
  · intro hfix
    have h1 : M.toPlanarRotation.facePerm d = d := hfix
    rw [PlanarRotation.facePerm_apply, PlanarMap.toPlanarRotation_rot] at h1
    have h2 : (M.rot d).fst = d.fst := M.rot_fst d
    have h3 : (M.rot d).fst = d.snd := by
      rw [← Dart.symm_symm (M.rot d), h1]
      rfl
    exact d.adj.ne (h2.symm.trans h3)

end SimpleGraph

namespace PaperLib.PlanarTriangleForest

open SimpleGraph

variable {V : Type*}

/-- **Reduction to maximal planar graphs.** Every finite Wagner-planar graph on at least four
vertices is a spanning subgraph of a maximal planar graph on the same vertices that contains a
triangle. -/
theorem exists_isMaximalPlanarGraph_le_of_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (h4 : 4 ≤ Nat.card V) :
    ∃ T : SimpleGraph V, G ≤ T ∧ T.IsMaximalPlanarGraph ∧
      ∃ a b c : V, T.Adj a b ∧ T.Adj b c ∧ T.Adj a c := by
  obtain ⟨T, MT, hGT, h2, htri⟩ :=
    PaperLib.ProductStructure.exists_triangulated_planarMap_of_isWagnerPlanar hG h4
  have hconn : T.Connected := h2.connected (by decide)
  have hE : T.edgeSet.ncard + 6 = 3 * Nat.card V :=
    (MT.isTriangularRotation_toPlanarRotation htri).ncard_edgeSet_add_six hconn (by omega)
  have hTW : T.IsWagnerPlanar := MT.isWagnerPlanar hconn.preconnected
  refine ⟨T, hGT, IsMaximalPlanarGraph.of_isWagnerPlanar (by omega) hTW hE, ?_⟩
  -- a dart of `T`, then the triangle around its face
  obtain ⟨u, w, huw⟩ : ∃ u w : V, u ≠ w := by
    by_contra hne
    push Not at hne
    have : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ hne a b⟩
    omega
  obtain ⟨p⟩ := hconn.preconnected u w
  obtain ⟨d⟩ : Nonempty T.Dart := by
    cases p with
    | nil => exact absurd rfl huw
    | cons h _ => exact ⟨⟨(u, _), h⟩⟩
  have hd3 : (MT.facePerm ^ 3) d = d := htri d
  refine ⟨d.fst, d.snd, (MT.facePerm d).snd, d.adj, ?_, ?_⟩
  · have := (MT.facePerm d).adj
    rwa [PlanarMap.facePerm_fst] at this
  · have h2d := ((MT.facePerm ^ 2) d).adj
    have hfst : ((MT.facePerm ^ 2) d).fst = (MT.facePerm d).snd := by
      rw [pow_two, Equiv.Perm.mul_apply, PlanarMap.facePerm_fst]
    have hsnd : ((MT.facePerm ^ 2) d).snd = d.fst := by
      rw [← PlanarMap.facePerm_fst, ← Equiv.Perm.mul_apply, ← pow_succ', hd3]
    rw [hfst, hsnd] at h2d
    exact h2d.symm

end PaperLib.PlanarTriangleForest
