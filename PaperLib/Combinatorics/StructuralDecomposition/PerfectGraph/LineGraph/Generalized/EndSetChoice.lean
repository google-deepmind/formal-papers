/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Choosing an edge and end sets of a strip system

This file makes two finite choices used in the proof that there are no major vertices. First, pick
an edge of `J` whose strip is not inside a set `X`, if one exists. Second, at a vertex `u` of `J`,
the saturation of `X` allows at most one incident set `N_{ue}` that is not inside `X`. Removing it
from `N u` leaves a nonempty set inside `X`.

## Main results

* `exists_selected_edge`: the edge
* `exists_exceptional_end`: the exceptional end set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}

omit [Fintype U] [Fintype V] [DecidableEq V] in
/-- Choose an edge whose strip is not contained in `X`, if such an edge exists. -/
theorem exists_selected_edge [Finite U] (hJ : IsKConnected J 3) (X : Set V) :
    ∃ b₁ b₂ : U, J.Adj b₁ b₂ ∧
      (S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X) := by
  have := Fintype.ofFinite U
  classical
  have hcard : 3 < Fintype.card U := hJ.1.trans_eq Nat.card_eq_fintype_card
  obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card U)
  obtain ⟨v, huv⟩ :=
    exists_adj_of_three_connected J hJ u
  by_cases hbad : ∃ a b : U, J.Adj a b ∧ ¬ S a b ⊆ X
  · obtain ⟨a, b, hab, hnsub⟩ := hbad
    exact ⟨a, b, hab, fun hsub => (hnsub hsub).elim⟩
  · refine ⟨u, v, huv, fun _ x hx => ?_⟩
    rw [mem_stripSystemVertices_iff] at hx
    obtain ⟨a, b, hab, hxS⟩ := hx
    by_contra hxX
    exact (not_exists.mp (not_exists.mp hbad a) b) ⟨hab, fun h => hxX (h hxS)⟩

omit [Fintype U] [Fintype V] [DecidableEq V] in
/-- At a fixed vertex `u`, remove the unique bad `N_{ue}` if it exists.  What remains is
contained in the saturating set.  If no incident `N_{uw}` is bad, the prescribed fallback
neighbour is removed. -/
theorem exists_exceptional_end [Finite U]
    (hSN : IsJStripSystem G J S N) (X : Set V)
    (hsat : SaturatesStripSystem J S N X) {u fallback : U}
    (huf : J.Adj u fallback) :
    ∃ e : U, J.Adj u e ∧
      N u \ stripSystemNuv S N u e ⊆ X ∧
      ((∀ w : U, J.Adj u w → stripSystemNuv S N u w ⊆ X) → e = fallback) := by
  have := Fintype.ofFinite U
  classical
  by_cases hbad : ∃ e : U, J.Adj u e ∧ ¬ stripSystemNuv S N u e ⊆ X
  · obtain ⟨e, hue, heBad⟩ := hbad
    refine ⟨e, hue, ?_, fun hall => (heBad (hall e hue)).elim⟩
    rintro z ⟨hzN, hzNot⟩
    obtain ⟨w, huw, hzNuw⟩ :=
      mem_Nuv_of_mem_N hSN hzN
    have hwe : w ≠ e := by
      intro h
      exact hzNot (h ▸ hzNuw)
    by_contra hzX
    have hwBad : ¬ stripSystemNuv S N u w ⊆ X := fun hsub => hzX (hsub hzNuw)
    exact hwe (hsat u ⟨huw, hwBad⟩ ⟨hue, heBad⟩)
  · refine ⟨fallback, huf, ?_, fun _ => rfl⟩
    rintro z ⟨hzN, -⟩
    obtain ⟨w, huw, hzNuw⟩ :=
      mem_Nuv_of_mem_N hSN hzN
    by_contra hzX
    exact (not_exists.mp hbad w) ⟨huw, fun h => hzX (h hzNuw)⟩

omit [Fintype U] [Fintype V] [DecidableEq V] in
/-- The retained end set is nonempty because a 3-connected vertex has another incident edge. -/
theorem end_set_nonempty [Finite U]
    (hJ : IsKConnected J 3) (hSN : IsJStripSystem G J S N)
    {u e : U} (hue : J.Adj u e) :
    (N u \ stripSystemNuv S N u e).Nonempty := by
  have := Fintype.ofFinite U
  have hdeg : 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ u
  obtain ⟨w, huw, hwe⟩ := Set.exists_ne_of_one_lt_ncard (s := J.neighborSet u) (by omega) e
  obtain ⟨z, hz⟩ := stripSystemNuv_nonempty hSN huw
  refine ⟨z, hz.1, ?_⟩
  intro hze
  exact hwe (eq_of_mem_stripSystemNuv hSN huw hue hz hze)

omit [Fintype U] in
/-- Deleting the two ends of an edge from a 3-connected graph leaves an edge. -/
theorem exists_edge_avoiding_edge [Finite U]
    (hJ : IsKConnected J 3) {b₁ b₂ : U} :
    ∃ c d : U, J.Adj c d ∧ c ≠ b₁ ∧ c ≠ b₂ ∧ d ≠ b₁ ∧ d ≠ b₂ := by
  have := Fintype.ofFinite U
  have hcard2 : ({b₁, b₂} : Set U).ncard ≤ 2 := by
    have h := Set.ncard_insert_le b₁ ({b₂} : Set U)
    rw [Set.ncard_singleton] at h
    omega
  have hconn := hJ.2 ({b₁, b₂} : Set U) (by omega)
  have hcompl : 1 < (({b₁, b₂} : Set U)ᶜ).ncard := by
    have hsum := Set.ncard_add_ncard_compl ({b₁, b₂} : Set U)
    rw [Nat.card_eq_fintype_card] at hsum
    have hcard : 3 < Fintype.card U := hJ.1.trans_eq Nat.card_eq_fintype_card
    omega
  obtain ⟨a, ha⟩ : (({b₁, b₂} : Set U)ᶜ).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    omega
  obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard hcompl a
  have hne : (⟨a, ha⟩ : ↑(({b₁, b₂} : Set U)ᶜ)) ≠ ⟨b, hb⟩ := fun h =>
    hba (congrArg (fun z : ↑(({b₁, b₂} : Set U)ᶜ) => (z : U)) h).symm
  obtain ⟨z, haz⟩ := exists_adj_of_reachable
    (hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩) hne
  refine ⟨a, (z : U), haz, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ha (by simp [h])
  · intro h
    exact ha (by simp [h])
  · intro h
    exact z.2 (by simp [h])
  · intro h
    exact z.2 (by simp [h])

end PaperLib.PerfectGraph
