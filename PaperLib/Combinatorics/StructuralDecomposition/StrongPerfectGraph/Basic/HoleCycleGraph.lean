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
import Mathlib.Tactic.TypeStar

/-!
# A hole is a cycle graph

A hole is stored as a list of vertices in cyclic order. This file shows that the subgraph induced on
the vertices of a hole is isomorphic to Mathlib's cycle graph of the same length, with the `i`-th
vertex of the cycle sent to the `i`-th entry of the list. This links holes to Mathlib's notions.

## Main results

* `exists_iso_cycleGraph_of_isHoleList`: the isomorphism with a cycle graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `c` is a hole of `K`, then there is an isomorphism from the cycle graph on `c.length`
vertices to the subgraph of `K` induced on the vertices of `c`, sending `i` to `c[i]`. -/
theorem exists_iso_cycleGraph_of_isHoleList
    {V : Type*} [DecidableEq V] (K : SimpleGraph V) (c : List V)
    (hc : IsHoleList K c) :
    ∃ e : SimpleGraph.cycleGraph c.length ≃g K.induce (c.toFinset : Set V),
      ∀ i : Fin c.length, (e i : V) = c.get i := by
  rcases hc with ⟨hlen, hnodup, hadj⟩
  let f : Fin c.length ≃ {x : V // x ∈ (c.toFinset : Set V)} :=
    { toFun := fun i => ⟨c.get i, by simp⟩
      invFun := fun x =>
        ⟨c.idxOf x.val, List.idxOf_lt_length_iff.mpr (by simpa using x.property)⟩
      left_inv := fun i => by
        apply Fin.ext
        simp [hnodup]
      right_inv := fun x => by
        apply Subtype.ext
        simp }
  have hn0 : c.length ≠ 0 := by omega
  let : NeZero c.length := ⟨hn0⟩
  have hone : 1 % c.length = 1 := Nat.mod_eq_of_lt (by omega)
  have hsucc (i j : Fin c.length) :
      j.val = (i.val + 1) % c.length ↔ j = i + 1 := by
    constructor
    · intro h
      apply Fin.ext
      simpa [Fin.val_add, Fin.val_one', hone] using h
    · intro h
      have hv := congrArg Fin.val h
      simpa [Fin.val_add, Fin.val_one', hone] using hv
  let e : SimpleGraph.cycleGraph c.length ≃g K.induce (c.toFinset : Set V) :=
    { toEquiv := f
      map_rel_iff' := by
        intro i j
        simp only [SimpleGraph.induce_adj, f, Equiv.coe_fn_mk]
        calc
          K.Adj (c.get i) (c.get j) ↔
              (j.val = (i.val + 1) % c.length ∨
                i.val = (j.val + 1) % c.length) :=
            hadj i j i.isLt j.isLt
          _ ↔ (j = i + 1 ∨ i = j + 1) := by
            rw [hsucc i j, hsucc j i]
          _ ↔ (SimpleGraph.cycleGraph c.length).Adj i j := by
            rw [SimpleGraph.cycleGraph_adj']
            constructor
            · rintro (hji | hij)
              · right
                have hs : j - i = (1 : Fin c.length) :=
                  sub_eq_iff_eq_add'.2 (by simpa [add_comm] using hji)
                simpa [Fin.ext_iff, Fin.val_one', hone] using hs
              · left
                have hs : i - j = (1 : Fin c.length) :=
                  sub_eq_iff_eq_add'.2 (by simpa [add_comm] using hij)
                simpa [Fin.ext_iff, Fin.val_one', hone] using hs
            · rintro (hij | hji)
              · right
                have hs : i - j = (1 : Fin c.length) := by
                  apply Fin.ext
                  simpa [Fin.val_one', hone] using hij
                have heq := sub_eq_iff_eq_add'.1 hs
                simpa [add_comm] using heq
              · left
                have hs : j - i = (1 : Fin c.length) := by
                  apply Fin.ext
                  simpa [Fin.val_one', hone] using hji
                have heq := sub_eq_iff_eq_add'.1 hs
                simpa [add_comm] using heq }
  refine ⟨e, ?_⟩
  intro i
  rfl

end PaperLib.PerfectGraph
