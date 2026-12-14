/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication
import Cslib.Tactic.Membership

/-!
# Blowing up a vertex into a clique

Replace a vertex `v` of `K` by a clique `Z` of `n` new vertices, each with the neighbourhood that
`v` had. The new graph is perfect when `K` is: it is the clique replication
`K.cliqueReplication w` with weight `n` at `v` and weight `1` elsewhere, which is perfect by
Lovász's replication lemma (`SimpleGraph.IsPerfect.cliqueReplication`). The result is given
through an injection of the old vertices and the set `Z`, with the adjacencies spelled out, which
is easier to use than an isomorphism of induced subgraphs.

## Main results

* `exists_blowup`: the blown-up graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

universe u

namespace PaperLib.PerfectGraph

/-- Replacing the vertex `v` of `K` by a clique `Z` of `n` vertices, each with the neighbourhood
that `v` had, gives a graph that is perfect whenever `K` is. The map `ζ` from the other vertices is
injective, its range and `Z` partition the new vertex set, `ζ` keeps adjacency, and every vertex of
`Z` has the neighbours that `v` had. -/
theorem exists_blowup {W : Type u} [Finite W] (K : SimpleGraph W) (v : W) (n : ℕ) :
    ∃ (W' : Type u) (_ : Fintype W') (_ : DecidableEq W') (K' : SimpleGraph W')
      (Z : Set W') (ζ : {u : W // u ≠ v} → W'),
      Function.Injective ζ ∧
      Disjoint (Set.range ζ) Z ∧
      Set.range ζ ∪ Z = Set.univ ∧
      Z.ncard = n ∧
      K'.IsClique Z ∧
      (∀ a b : {u : W // u ≠ v}, K'.Adj (ζ a) (ζ b) ↔ K.Adj (a : W) (b : W)) ∧
      (∀ w ∈ Z, ∀ a : {u : W // u ≠ v}, K'.Adj w (ζ a) ↔ K.Adj v (a : W)) ∧
      (K.IsPerfect → K'.IsPerfect) := by
  classical
  have := Fintype.ofFinite W
  -- `v` gets `n` copies and every other vertex gets one copy
  obtain ⟨w, hwv, hw⟩ : ∃ w : W → ℕ, w v = n ∧ ∀ a : {u : W // u ≠ v}, w a = 1 :=
    ⟨Function.update (fun _ ↦ 1) v n, Function.update_self .., fun a ↦
      Function.update_of_ne a.2 _ _⟩
  have hZ : {p : (u : W) × Fin (w u) | p.1 = v} = Set.range (Sigma.mk v) := by
    ext ⟨u, i⟩
    constructor
    · rintro rfl
      exact ⟨i, rfl⟩
    · rintro ⟨j, h⟩
      exact (congrArg Sigma.fst h).symm
  refine ⟨(u : W) × Fin (w u), inferInstance, inferInstance, K.cliqueReplication w,
    {p | p.1 = v}, fun a ↦ ⟨a, ⟨0, by rw [hw a]; exact one_pos⟩⟩,
    fun a b h ↦ Subtype.ext (congrArg Sigma.fst h), ?_, ?_, ?_, ?_, fun a b ↦ by simp, ?_,
    fun hK ↦ hK.cliqueReplication w⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ h
    exact a.2 h
  · ext ⟨u, i⟩
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hu : u = v
    · exact Or.inr hu
    · -- `u` has a single copy, so `i = 0`
      have hi : i.val = 0 := by
        have h1 : w u = 1 := hw ⟨u, hu⟩
        have := i.2
        omega
      exact Or.inl ⟨⟨u, hu⟩, Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))⟩
  · rw [hZ, Set.ncard_range_of_injective sigma_mk_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin, hwv]
  · rintro ⟨a, i⟩ ha ⟨b, j⟩ hb hij
    have hab : a = b := ha.trans hb.symm
    refine SimpleGraph.cliqueReplication_adj.mpr (Or.inl ⟨hab, fun h ↦ hij ?_⟩)
    exact Sigma.ext hab ((Fin.heq_ext_iff (congrArg w hab)).mpr h)
  · rintro ⟨a, i⟩ (rfl : a = v) c
    simp [Ne.symm c.2]

end PaperLib.PerfectGraph
