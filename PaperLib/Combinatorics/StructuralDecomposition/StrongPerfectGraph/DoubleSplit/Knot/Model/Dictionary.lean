/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Host
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.Subdivision

/-!
# The corners and chains of the model knot

In the host graph, the four cycle edges `c₁c₂`, `c₂c₃`, `c₃c₄` and `c₄c₁` carry the antipath
vertices `x₁`, `y₂`, `y₁` and `x₂`. The two chains, from `c₁` to `c₃` and from `c₂` to `c₄`, carry
the two paths. This file reads the edges at each corner, and the edges of each chain, as sets of
vertices of `knotGraph m n`. So the clique at `c₁` is `{x₁, x₂, a₁}`, and similarly at the other
corners.

## Main results

* `knotC₁_mem_knotEdgeOf`: the edges at the first corner
* `knotEdgeOf_mem_trackEdges_knotChainA`: the edges of the first chain

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {m n : ℕ}

/-- For `m, n ≥ 2`, the edge of a vertex `u` lies at the vertex `c` of the host graph exactly when
`c` is an end of that edge. -/
theorem knotEdgeOf_mem_incidentEdges_iff (c : KnotHost m n) (u :
    KnotVertex m n) :
    knotEdgeOf m n u ∈ incidentEdges (knotHost m n) c ↔ c ∈ knotEdgeOf m n u :=
  ⟨fun h => h.2, fun h => ⟨knotEdgeOf_mem_edgeSet u, h⟩⟩

/-- The corner `c₁` is an end of the edge of `u` exactly when `u` is `x₁`, `x₂` or the first vertex
of the first path. -/
theorem knotC₁_mem_knotEdgeOf (hm : 2 ≤ m) (u : KnotVertex m n) :
    knotC₁ m n ∈ knotEdgeOf m n u ↔
      u = knotCross 0 ∨ u = knotCross 1 ∨ u = Sum.inl (⟨0, by omega⟩ : Fin m) := by
  rcases u with i | j | k
  · have hi := i.isLt
    simp only [knotEdgeOf, knotC₁, Sym2.mem_iff, Sum.inl.injEq, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Fin.val_castSucc, Fin.val_succ, Nat.right_eq_add, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, or_false, knotCross, Fin.isValue, reduceCtorEq, false_or]
    omega
  · simp [knotEdgeOf, knotC₁, knotCross, Sym2.mem_iff]
  · have hne : (0 : ℕ) ≠ m := by omega
    fin_cases k <;>
      simp [knotEdgeOf, knotC₁, knotC₂, knotC₃, knotC₄, knotCross, Sym2.mem_iff, Fin.ext_iff, hne]

/-- The corner `c₂` is an end of the edge of `u` exactly when `u` is `x₁`, `y₂` or the first vertex
of the second path. -/
theorem knotC₂_mem_knotEdgeOf (hn : 2 ≤ n) (u : KnotVertex m n) :
    knotC₂ m n ∈ knotEdgeOf m n u ↔
      u = knotCross 0 ∨ u = knotCross 3 ∨ u = Sum.inr (Sum.inl (⟨0, by omega⟩ : Fin n)) := by
  rcases u with i | j | k
  · simp [knotEdgeOf, knotC₂, knotCross, Sym2.mem_iff]
  · have hj := j.isLt
    simp only [knotEdgeOf, knotC₂, Sym2.mem_iff, Sum.inr.injEq, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Fin.val_castSucc, Fin.val_succ, Nat.right_eq_add, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, or_false, knotCross, Fin.isValue, reduceCtorEq, Sum.inl.injEq,
        false_or]
    omega
  · have hne : (0 : ℕ) ≠ n := by omega
    fin_cases k <;>
      simp [knotEdgeOf, knotC₁, knotC₂, knotC₃, knotC₄, knotCross, Sym2.mem_iff, Fin.ext_iff, hne]

/-- The corner `c₃` is an end of the edge of `u` exactly when `u` is `y₁`, `y₂` or the last vertex
of the first path. -/
theorem knotC₃_mem_knotEdgeOf (hm : 2 ≤ m) (u : KnotVertex m n) :
    knotC₃ m n ∈ knotEdgeOf m n u ↔
      u = knotCross 2 ∨ u = knotCross 3 ∨ u = Sum.inl (⟨m - 1, by omega⟩ : Fin m) := by
  rcases u with i | j | k
  · have hi := i.isLt
    simp only [knotEdgeOf, knotC₃, Sym2.mem_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_last,
        Fin.val_castSucc, Fin.val_succ, knotCross, Fin.isValue, reduceCtorEq, false_or]
    omega
  · simp [knotEdgeOf, knotC₃, knotCross, Sym2.mem_iff]
  · have hne : m ≠ 0 := by omega
    fin_cases k <;>
      simp [knotEdgeOf, knotC₁, knotC₂, knotC₃, knotC₄, knotCross, Sym2.mem_iff, Fin.ext_iff,
        Fin.val_last, hne]

/-- The corner `c₄` is an end of the edge of `u` exactly when `u` is `y₁`, `x₂` or the last vertex
of the second path. -/
theorem knotC₄_mem_knotEdgeOf (hn : 2 ≤ n) (u : KnotVertex m n) :
    knotC₄ m n ∈ knotEdgeOf m n u ↔
      u = knotCross 2 ∨ u = knotCross 1 ∨ u = Sum.inr (Sum.inl (⟨n - 1, by omega⟩ : Fin n)) := by
  rcases u with i | j | k
  · simp [knotEdgeOf, knotC₄, knotCross, Sym2.mem_iff]
  · have hj := j.isLt
    simp only [knotEdgeOf, knotC₄, Sym2.mem_iff, Sum.inr.injEq, Fin.ext_iff, Fin.val_last,
        Fin.val_castSucc, Fin.val_succ, knotCross, Fin.isValue, reduceCtorEq, Sum.inl.injEq,
        false_or]
    omega
  · have hne : n ≠ 0 := by omega
    fin_cases k <;>
      simp [knotEdgeOf, knotC₁, knotC₂, knotC₃, knotC₄, knotCross, Sym2.mem_iff, Fin.ext_iff,
        Fin.val_last, hne]

/-- For `m, n ≥ 2`, the edge of `u` lies on the first chain exactly when `u` is a vertex of the
first path. -/
theorem knotEdgeOf_mem_trackEdges_knotChainA (hm : 2 ≤ m) (hn : 2 ≤ n) (u : KnotVertex m n) :
    knotEdgeOf m n u ∈ trackEdges (knotChainA m n) ↔ ∃ i : Fin m, u = Sum.inl i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_trackEdges_knotChainA.mp h
    exact ⟨i, knotEdgeOf_injective hm hn hi⟩
  · rintro ⟨i, rfl⟩
    exact mem_trackEdges_knotChainA.mpr ⟨i, rfl⟩

/-- For `m, n ≥ 2`, the edge of `u` lies on the second chain exactly when `u` is a vertex of the
second path. -/
theorem knotEdgeOf_mem_trackEdges_knotChainB (hm : 2 ≤ m) (hn : 2 ≤ n) (u : KnotVertex m n) :
    knotEdgeOf m n u ∈ trackEdges (knotChainB m n) ↔ ∃ j : Fin n, u = Sum.inr (Sum.inl j) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_trackEdges_knotChainB.mp h
    exact ⟨j, knotEdgeOf_injective hm hn hj⟩
  · rintro ⟨j, rfl⟩
    exact mem_trackEdges_knotChainB.mpr ⟨j, rfl⟩

end PaperLib.PerfectGraph
