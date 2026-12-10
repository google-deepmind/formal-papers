/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Two triples with a shared end

When the two triples of `Y`-complete rim vertices share an end `x`, the four `Y`-complete edges form
a path `u-p-x-q-v`. This file proves that these five vertices are distinct, and describes the paths
of length two made from the four edges.

## Main results

* `nodup_of_shared_end_triples`: the five vertices are distinct
* `triple_shape`: the paths of length two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V}

/-- Let `C` be a hole of length at least six, and let `p`, `q` be distinct rim vertices with rim
neighbours `x, u` and `v, x`. Then `u, p, x, q, v` are distinct, since a repeated vertex would give
a triangle or a four-cycle inside the hole. -/
theorem nodup_of_shared_end_triples [Finite V] (hC : IsHoleList G C) (hlen : 6 ≤ C.length)
    {x p q u v : V} (hpC : p ∈ C) (hqC : q ∈ C) (hpq : p ≠ q)
    (hp : IsRimNeighbours G C p x u) (hq : IsRimNeighbours G C q v x) :
    [u, p, x, q, v].Nodup := by
  classical
  have := Fintype.ofFinite V
  have ⟨hpne, hxC, huC, hpx, hpu, _⟩ := hp
  have ⟨hqne, _, _, hqv, hqx, _⟩ := hq
  have hpv : p ≠ v := by
    intro he
    exact rimNeighbours_not_adj hC hqC hq (he ▸ hpx)
  have huq : u ≠ q := by
    intro he
    exact rimNeighbours_not_adj hC hpC hp (by rw [he]; exact hqx.symm)
  have huv : u ≠ v := by
    intro he
    have hqu : G.Adj q u := he ▸ hqv
    exact hole_no_four_cycle hC (by omega) hpC huC hqC hxC
      hpu.ne hpq hpx.ne huq hpne.symm hqx.ne hpu hqu.symm hqx hpx.symm
  simp [hpu.ne', hpne.symm, huq, huv, hpx.ne, hpq, hpv, hqx.ne', hqne.symm, hqv.ne]

/-- Let `u, p, x, q, v` be distinct. If `a-b-c` uses two of the edges `xp`, `pu`, `vq`, `qx` with `a
≠ c`, then `a = x` or `c = x`, or `b = x` and the ends are `p` and `q`. -/
theorem triple_shape {x p q u v a b c : V} (hnd : [u, p, x, q, v].Nodup)
    (hac : a ≠ c)
    (hab : ({a,b} : Set V) = {x,p} ∨ ({a,b} : Set V) = {p,u} ∨
      ({a,b} : Set V) = {v,q} ∨ ({a,b} : Set V) = {q,x})
    (hbc : ({b,c} : Set V) = {x,p} ∨ ({b,c} : Set V) = {p,u} ∨
      ({b,c} : Set V) = {v,q} ∨ ({b,c} : Set V) = {q,x}) :
    a = x ∨ c = x ∨ (b = x ∧ ((a = p ∧ c = q) ∨ (a = q ∧ c = p))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_or, and_true] at hnd
  simp only [Set.pair_eq_pair_iff] at hab hbc
  grind

end PaperLib.PerfectGraph
