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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import Mathlib.Order.Minimal
import Mathlib.Tactic.TypeStar

/-!
# Sets with nonlocal attachments

A set `F` is nonlocal for three strips if it sees two nonadjacent vertices in different strips. The
strips can be the three strips of a hyperprism. Then this means that the attachments of `F` are not
contained in one strip, in `A` or in `B`. They can also be the vertex sets of the three paths of a
prism. Then it means that the attachments of `F` are not local.

## Main definitions

* `IsNonlocal`: the set sees two nonadjacent vertices of different strips
* `IsMinimalNonlocal`: minimal connected sets that are nonlocal

## Main results

* `IsNonlocal.exists_isMinimalNonlocal`: a connected nonlocal set contains a minimal one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {F : Set V}

/-- The set `F` sees two nonadjacent vertices in different strips. -/
@[expose] def IsNonlocal (G : SimpleGraph V) (S : Fin 3 → Set V) (F : Set V) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ u ∈ S i, ∃ v ∈ S j, ¬ G.Adj u v ∧ (∃ z ∈ F, G.Adj z u) ∧ ∃ z ∈ F, G.Adj z v

/-- The set `F` is minimal among the connected nonlocal sets, and it avoids the strips. -/
structure IsMinimalNonlocal (G : SimpleGraph V) (S : Fin 3 → Set V) (F : Set V) : Prop where
  /-- The set is connected. -/
  connectedSet : ConnectedSet G F
  /-- The set avoids the strips. -/
  notMem {z : V} (hz : z ∈ F) (i : Fin 3) : z ∉ S i
  /-- The set is nonlocal. -/
  isNonlocal : IsNonlocal G S F
  /-- No smaller connected set is nonlocal. -/
  subset {F' : Set V} (h : F' ⊆ F) (hF' : ConnectedSet G F') (hn : IsNonlocal G S F') : F ⊆ F'

/-- A connected nonlocal set that avoids the strips contains a minimal one. -/
theorem IsNonlocal.exists_isMinimalNonlocal [Finite V] (h : IsNonlocal G S F)
    (hF : ConnectedSet G F) (hFS : ∀ z ∈ F, ∀ i, z ∉ S i) : ∃ F', IsMinimalNonlocal G S F' := by
  obtain ⟨F', hF', hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun F' => F' ⊆ F ∧ ConnectedSet G F' ∧ IsNonlocal G S F') F ⟨subset_rfl, hF, h⟩
  exact ⟨F', hmin.prop.2.1, fun hz => hFS _ (hF' hz), hmin.prop.2.2, fun hsub hc hn =>
    hmin.le_of_le ⟨hsub.trans hF', hc, hn⟩ hsub⟩

/-! ### Examples -/

/-- The graph used in the witness below: the vertex `3` is adjacent to `0` and `1`. -/
private def nonlocalWitness : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => x = 3 ∧ y.val < 2

private instance : DecidableRel nonlocalWitness.Adj := fun x y => by
  unfold nonlocalWitness; infer_instance

/-- For the strips `{0}`, `{1}` and `{2}` the set `{3}` is a minimal nonlocal set, since it sees `0`
and `1`. -/
example : IsMinimalNonlocal nonlocalWitness (fun i => {i.castSucc}) {3} where
  connectedSet := connectedSet_singleton _ 3
  notMem {z} hz i := by
    obtain rfl := hz
    fin_cases i <;> decide
  isNonlocal := ⟨0, 1, by decide, 0, rfl, 1, rfl, by decide, ⟨3, rfl, by decide⟩, 3, rfl, by decide⟩
  subset {F'} h _ hn := by
    obtain ⟨-, -, -, -, -, -, -, -, ⟨z, hz, -⟩, -⟩ := hn
    exact Set.singleton_subset_iff.mpr (h hz ▸ hz)

end PaperLib.PerfectGraph
