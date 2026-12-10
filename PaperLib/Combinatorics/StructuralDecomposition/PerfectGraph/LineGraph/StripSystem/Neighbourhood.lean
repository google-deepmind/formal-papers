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

/-!
# The structure of `N_v` in a strip system

A `J`-strip system `(S, N)` in `G` gives a strip `S_{uv}` for each edge `uv` of `J` and a set `N_u`
for each vertex `u` of `J`. A `uv`-rung is a path in `S_{uv}` whose first vertex is its only vertex
in `N_u` and whose last vertex is its only vertex in `N_v`. The set `N_v` is the union of the sets
`N_{vw} = N_v ∩ S_{vw}` over the neighbours `w` of `v`, and different sets `N_{vw}` are complete to
each other. So every anticomponent of `N_v` lies inside one `N_{vw}`, and `N_v` is not
anticonnected. This file proves the facts behind these statements: a connected set inside the union
of two anticomplete sets lies in one of them, and some vertex of the strip system lies outside
`N_v`.

## Main results

* `connectedSet_subset_of_anticomplete`: connected sets in anticomplete unions
* `exists_mem_not_mem_N`: a vertex outside `N_v`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V}

/-! ## A connected set inside a union of two anticomplete sets -/

/-- Walking inside `C ⊆ P ∪ Q` from a vertex of `P` can never leave `P`, when `P` is
anticomplete to `Q`. -/
private theorem mem_of_walk {P Q C : Set V} (hPQ : G.IsAntiCompleteBetween P Q) (hsub : C ⊆ P ∪ Q) :
    ∀ {a b : ↥C}, (G.induce C).Walk a b → (a : V) ∈ P → (b : V) ∈ P := by
  intro a b w
  induction w with
  | nil => exact id
  | @cons x y _ hadj _ ih =>
      intro hx
      refine ih ?_
      have hadj' : G.Adj (x : V) (y : V) := hadj
      rcases hsub y.2 with hy | hy
      · exact hy
      · exact absurd hadj' (hPQ hx hy)

/-- **A connected set contained in the union of two anticomplete sets lies inside one of
them.** -/
theorem connectedSet_subset_of_anticomplete {P Q C : Set V} (hPQ : G.IsAntiCompleteBetween P Q)
    (hC : ConnectedSet G C) (hsub : C ⊆ P ∪ Q) {x : V} (hx : x ∈ C) (hxP : x ∈ P) :
    C ⊆ P :=
  fun _ hy => mem_of_walk hPQ hsub (hC ⟨x, hx⟩ ⟨_, hy⟩).some hxP

/-! ## `N_v` is the union of the `N_{vw}` -/

private theorem N_eq_iUnion_Nuv (h : IsJStripSystem G J S N) (v : U) :
    N v = ⋃ (w : U) (_ : J.Adj v w), stripSystemNuv S N v w := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨w, hvw, hxw⟩ := mem_Nuv_of_mem_N h hx
    exact ⟨w, hvw, hxw⟩
  · rintro ⟨w, -, hxw⟩
    exact hxw.1

/-- Distinct `N_{vw}`'s are complete to each other, so in `Ḡ` they are anticomplete. -/
private theorem anticomplete_compl_Nuv (h : IsJStripSystem G J S N) {v w w' : U}
    (hvw : J.Adj v w) (hvw' : J.Adj v w') (hne : w ≠ w') :
    Gᶜ.IsAntiCompleteBetween (stripSystemNuv S N v w) (stripSystemNuv S N v w') := by
  intro x hx y hy hadj
  exact (SimpleGraph.compl_adj .. |>.mp hadj).2
    (stripSystemNuv_complete h hvw hvw' hne hx hy)

/-- `N_{vw}` is anticomplete, in `Ḡ`, to the rest of `N_v`. -/
private theorem anticomplete_compl_Nuv_diff (h : IsJStripSystem G J S N) {v w : U}
    (hvw : J.Adj v w) :
    Gᶜ.IsAntiCompleteBetween (stripSystemNuv S N v w) (N v \ stripSystemNuv S N v w) := by
  intro x hx y hy
  obtain ⟨w', hvw', hyw'⟩ := mem_Nuv_of_mem_N h hy.1
  have hne : w ≠ w' := by
    rintro rfl
    exact hy.2 hyw'
  exact anticomplete_compl_Nuv h hvw hvw' hne hx hyw'

/-! ## The set outside the component and the anticomponents of `N v` -/

/-- Stated for an arbitrary anticonnected subset of `N_v`, which is what the argument needs. -/
private theorem subset_Nuv_of_anticonnected (h : IsJStripSystem G J S N) {v : U} {D : Set V}
    (hD : AnticonnectedSet G D) (hDsub : D ⊆ N v) {d : V} (hd : d ∈ D) :
    ∃ w : U, J.Adj v w ∧ D ⊆ stripSystemNuv S N v w := by
  obtain ⟨w, hvw, hdw⟩ := mem_Nuv_of_mem_N h (hDsub hd)
  refine ⟨w, hvw, connectedSet_subset_of_anticomplete (anticomplete_compl_Nuv_diff h hvw) hD
    (fun y hy => ?_) hd hdw⟩
  by_cases hyw : y ∈ stripSystemNuv S N v w
  · exact Or.inl hyw
  · exact Or.inr ⟨hDsub hy, hyw⟩

/-- `v` has at least three neighbours in the 3-connected graph `J`; pick two of them, `w ≠ w'`.
Both `N_{vw}` and `N_{vw'}` are nonempty, and they are anticomplete in `Ḡ`, so `Ḡ|N_v` is
disconnected. -/
private theorem not_anticonnectedSet_N [Finite U] (hJ : IsKConnected J 3)
    (h : IsJStripSystem G J S N) (v : U) : ¬ AnticonnectedSet G (N v) := by
  have := Fintype.ofFinite U
  -- two distinct neighbours of `v`
  have h3 : 3 ≤ (J.neighborSet v).ncard :=
    three_le_degree_of_three_connected J hJ v
  obtain ⟨w, hw, -⟩ := Set.exists_ne_of_one_lt_ncard (s := J.neighborSet v) (by omega) v
  obtain ⟨w', hw', hw'w⟩ := Set.exists_ne_of_one_lt_ncard (s := J.neighborSet v) (by omega) w
  have hvw : J.Adj v w := hw
  have hvw' : J.Adj v w' := hw'
  obtain ⟨a, ha⟩ := stripSystemNuv_nonempty h hvw
  obtain ⟨b, hb⟩ := stripSystemNuv_nonempty h hvw'
  intro hcon
  -- `b` would have to lie in `N_{vw}`, but it lies in `N_{vw'}`
  have hbw : b ∈ stripSystemNuv S N v w := by
    refine connectedSet_subset_of_anticomplete (anticomplete_compl_Nuv_diff h hvw) hcon
      (fun y hy => ?_) ha.1 ha hb.1
    by_cases hyw : y ∈ stripSystemNuv S N v w
    · exact Or.inl hyw
    · exact Or.inr ⟨hy, hyw⟩
  exact hw'w (eq_of_mem_stripSystemNuv h hvw hvw' hbw hb).symm

/-! ## An edge of `J` avoiding a prescribed vertex -/

/-- A 3-connected graph has an edge both of whose ends differ from any prescribed vertex. -/
private theorem exists_adj_avoiding [Finite U] (hJ : IsKConnected J 3) (v : U) :
    ∃ c d : U, J.Adj c d ∧ c ≠ v ∧ d ≠ v := by
  have := Fintype.ofFinite U
  obtain ⟨hcard, hconn⟩ := hJ
  have hcard1 : ({v} : Set U).ncard < 3 := by
    rw [Set.ncard_singleton]; omega
  have hc := hconn {v} hcard1
  -- `{v}ᶜ` has at least three elements, so it has two distinct ones
  have hcompl : 1 < (({v} : Set U)ᶜ : Set U).ncard := by
    have h1 := Set.ncard_add_ncard_compl ({v} : Set U)
    rw [Set.ncard_singleton] at h1
    omega
  obtain ⟨a, ha⟩ : (({v} : Set U)ᶜ : Set U).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard hcompl a
  have hne : (⟨a, ha⟩ : ↥(({v} : Set U)ᶜ)) ≠ ⟨b, hb⟩ := by
    intro hcon
    exact hba (congrArg Subtype.val hcon).symm
  obtain ⟨c, hcadj⟩ :=
    exists_adj_of_reachable (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩) hne
  exact ⟨a, (c : U), hcadj, ha, c.2⟩

/-- If `J` is 3-connected, then for every vertex `v` of `J` some vertex of the strip system lies
outside `N_v`. A strip on an edge of `J` that avoids `v` gives one. -/
theorem exists_mem_not_mem_N [Finite U] (hJ : IsKConnected J 3) (h : IsJStripSystem G J S N)
    (v : U) : ∃ x : V, x ∈ stripSystemVertices J S ∧ x ∉ N v := by
  have := Fintype.ofFinite U
  obtain ⟨c, d, hcd, hcv, hdv⟩ := exists_adj_avoiding hJ v
  obtain ⟨x, hx⟩ := strip_nonempty h hcd
  refine ⟨x, strip_subset_vertices hcd hx, fun hxN => ?_⟩
  have := strip_inter_N_eq_empty h hcd (Ne.symm hcv) (Ne.symm hdv)
  rw [Set.eq_empty_iff_forall_notMem] at this
  exact this x ⟨hx, hxN⟩

end PaperLib.PerfectGraph
