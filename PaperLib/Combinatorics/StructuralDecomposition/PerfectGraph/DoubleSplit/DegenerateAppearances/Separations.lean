/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.StripParts
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.SingleVertexBlock
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two separations for local vertices

Let `L` be a striation, and let `M` be the set of vertices off it, none of which has a neighbour on
an antistrip. This file gives two short separation arguments. If a nonempty component of `M` has no
attachments in `V(L)`, then it is a component of the whole graph, so `G` is not connected. If a
nonempty component of `M` has its attachments in the strip `Sᵢ`, and `z` is a vertex of the middle
set of an antistrip, then `V(Sᵢ) ∪ {z}` is the anticonnected side of a skew partition. Its
anticomponent `{z}` has one vertex, so the result on skew partitions with a one-vertex part makes it
balanced.

## Main results

* `not_connected_of_unattached_component`: an unattached component disconnects `G`
* `balancedSkewPartition_of_middle_vertex`: a middle vertex gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Any vertex of `X` adjacent to a member of a component `F` of `X` lies in `F`. -/
private theorem component_add_adjacent {G : SimpleGraph V} {X F : Set V}
    (hF : IsComponent G X F) {x y : V} (hx : x ∈ F) (hy : y ∈ X)
    (hxy : G.Adj x y) : y ∈ F := by
  have hcon : ConnectedSet G (F ∪ {y}) :=
    connectedSet_union_singleton hF.2.1 ⟨x, hx, hxy.symm⟩
  have heq := hF.2.2 (F ∪ {y}) Set.subset_union_left
    (Set.union_subset hF.1 (Set.singleton_subset_iff.mpr hy)) hcon
  have hy' : y ∈ F ∪ {y} := Or.inr rfl
  rwa [heq] at hy'

/-- An isolated vertex is reachable only from itself. -/
private theorem eq_of_reachable_isolated {W : Type*} {H : SimpleGraph W} {a b : W}
    (hiso : ∀ z, ¬ H.Adj a z) (h : H.Reachable a b) : a = b := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hiso _)

omit [Fintype V] [DecidableEq V] in
/-- A vertex of `X` with no neighbours in `X` forms a singleton component of `X`. -/
private theorem singleton_component_of_isolated {H : SimpleGraph V} {X : Set V} {z : V}
    (hzX : z ∈ X) (hiso : ∀ x ∈ X, ¬ H.Adj z x) :
    IsComponent H X ({z} : Set V) := by
  refine ⟨Set.singleton_subset_iff.mpr hzX, ?_, ?_⟩
  · intro a b
    have hab : a = b := Subtype.ext (by simpa using a.2.trans b.2.symm)
    rw [hab]
  · intro D hzD hDX hDcon
    apply Set.Subset.antisymm
    · intro y hyD
      have hr := hDcon ⟨z, hzD rfl⟩ ⟨y, hyD⟩
      have heq : (⟨z, hzD rfl⟩ : ↥D) = ⟨y, hyD⟩ :=
        eq_of_reachable_isolated
          (H := H.induce D)
          (fun q h => hiso q.1 (hDX q.2) h) hr
      simpa using (congrArg Subtype.val heq).symm
    · exact hzD

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a striation, and let `M` be the set of vertices off it. If some nonempty
component of `M` has no attachments in the striation, then `G` is not connected. -/
theorem not_connected_of_unattached_component [Finite V]
    (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (M F : Set V) (hL : IsStriation G S T)
    (hpart : M = (striationVertices S T)ᶜ)
    (hF : IsComponent G M F) (hFne : F.Nonempty)
    (hatt : attachments G F (striationVertices S T) = ∅) :
    ¬ ConnectedSet G (Set.univ : Set V) := by
  classical
  have := Fintype.ofFinite V
  have hFanti : G.IsAntiCompleteBetween F Fᶜ := by
    intro x hx y hy hadj
    by_cases hyM : y ∈ M
    · exact hy (component_add_adjacent hF hx hyM hadj)
    · have hyL : y ∈ striationVertices S T := by
        by_contra hyL
        exact hyM (by rw [hpart]; exact hyL)
      have hyatt : y ∈ attachments G F (striationVertices S T) :=
        ⟨hyL, x, hx, hadj.symm⟩
      rw [hatt] at hyatt
      exact hyatt
  have hFcne : Fᶜ.Nonempty := by
    obtain ⟨hSstrip, -, -, -, -, -, -, hm2, -⟩ := hL
    let i : Fin m := ⟨0, by omega⟩
    obtain ⟨x, hx⟩ := leftPart_nonempty (hSstrip i)
    refine ⟨x, ?_⟩
    intro hxF
    exact (hpart ▸ hF.1 hxF)
      (Or.inl (Set.mem_iUnion.mpr ⟨i, leftPart_subset_stripVertices _ hx⟩))
  exact not_connectedSet_of_anticomplete_split
    (by rw [Set.union_compl_self]) hFne hFcne disjoint_compl_right hFanti

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a striation `(S, T)`, and let `M` be the set of vertices off it, where no
vertex of `M` has a neighbour on an antistrip. Let `F` be a nonempty component of `M` whose
attachments lie in `Sᵢ`. If the middle set of some antistrip is nonempty, then `G` admits a balanced
skew partition. -/
theorem balancedSkewPartition_of_middle_vertex [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (M : Set V) (hL : IsStriation G S T)
    (hpart : M = (striationVertices S T)ᶜ)
    (hManti : ∀ f ∈ M, ∀ u ∈ (⋃ j : Fin n, stripVertices (T j)), ¬ G.Adj f u)
    (F : Set V) (hF : IsComponent G M F) (hFne : F.Nonempty)
    (i : Fin m)
    (hatt : attachments G F (striationVertices S T) ⊆ stripVertices (S i))
    (j : Fin n) (z : V) (hz : z ∈ middlePart (T j)) :
    AdmitsBalancedSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hSstrip, -, hSS, -, hST, -, -, hm, -⟩ := id hL
  let B : Set V := stripVertices (S i) ∪ {z}
  let A : Set V := Bᶜ
  have hzT : z ∈ stripVertices (T j) := middlePart_subset_stripVertices _ hz
  have hzL : z ∈ striationVertices S T :=
    Or.inr (Set.mem_iUnion.mpr ⟨j, hzT⟩)
  have hcomplete : ∀ v ∈ stripVertices (S i), G.Adj z v :=
    middle_vertex_complete_strip hG hL i j hz
  have hFsubA : F ⊆ A := by
    rintro x hxF (hxS | hxz)
    · exact (hpart ▸ hF.1 hxF) (Or.inl (Set.mem_iUnion.mpr ⟨i, hxS⟩))
    · exact (hpart ▸ hF.1 hxF) ((Set.mem_singleton_iff.mp hxz).symm ▸ hzL)
  have hrestne : (A \ F).Nonempty := by
    obtain ⟨k, hki⟩ : ∃ k : Fin m, k ≠ i := by
      by_cases hi : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hi]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi⟩
    obtain ⟨w, hw⟩ := leftPart_nonempty (hSstrip k)
    have hwSk : w ∈ stripVertices (S k) := leftPart_subset_stripVertices _ hw
    refine ⟨w, ?_, fun hwF => (hpart ▸ hF.1 hwF) (Or.inl (Set.mem_iUnion.mpr ⟨k, hwSk⟩))⟩
    rintro (hwSi | hwz)
    · exact Set.disjoint_left.mp (hSS k i hki) hwSk hwSi
    · exact Set.disjoint_left.mp (hST k j) hwSk ((Set.mem_singleton_iff.mp hwz).symm ▸ hzT)
  have hFanti : G.IsAntiCompleteBetween F (A \ F) := by
    intro x hxF y hy hadj
    by_cases hyL : y ∈ striationVertices S T
    · rcases hyL with hyS | hyT
      · exact hy.1 (Or.inl (hatt ⟨Or.inl hyS, x, hxF, hadj.symm⟩))
      · exact hManti x (hF.1 hxF) y hyT hadj
    · have hyM : y ∈ M := by rw [hpart]; exact hyL
      exact hy.2 (component_add_adjacent hF hxF hyM hadj)
  have hAncon : ¬ ConnectedSet G A :=
    not_connectedSet_of_anticomplete_split (Set.union_sdiff_cancel hFsubA).symm
      hFne hrestne Set.disjoint_sdiff_right hFanti
  have hSine : (stripVertices (S i)).Nonempty :=
    ⟨(leftPart_nonempty (hSstrip i)).choose,
      leftPart_subset_stripVertices _ (leftPart_nonempty (hSstrip i)).choose_spec⟩
  have hznotS : z ∉ stripVertices (S i) :=
    fun hzS => Set.disjoint_left.mp (hST i j) hzS hzT
  have hantiC : Gᶜ.IsAntiCompleteBetween (stripVertices (S i)) ({z} : Set V) := by
    intro x hx y hy hadj
    have hyz : y = z := hy
    subst y
    exact ((SimpleGraph.compl_adj G x z).mp hadj).2 (hcomplete x hx).symm
  have hBnacon : ¬ AnticonnectedSet G B :=
    not_connectedSet_of_anticomplete_split
      rfl hSine ⟨z, rfl⟩ (Set.disjoint_singleton_right.mpr hznotS) hantiC
  have hskew : IsSkewPartition G A B :=
    ⟨Set.compl_union_self B, disjoint_compl_left, hAncon, hBnacon⟩
  have hzcomp : IsAnticomponent G B ({z} : Set V) :=
    singleton_component_of_isolated (H := Gᶜ) (X := B) (Or.inr rfl) (by
      intro x hx hadj
      rcases hx with hxS | hxz
      · exact ((SimpleGraph.compl_adj G z x).mp hadj).2 (hcomplete x hxS)
      · subst x
        exact hadj.ne rfl)
  exact balancedSkewPartition_of_singleton_part G hG A B hskew
    (Or.inr ⟨{z}, hzcomp, z, rfl⟩)

end PaperLib.PerfectGraph
