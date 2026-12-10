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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The skew partition from a 2-breaker

Let `X` be the set of `Q`-complete vertices, let `M` be the component of the rest containing `a₀`,
and let `N` be the other components. Every path from `a₀` to `b₀` meets `Q ∪ X`, so `N` is nonempty
and `(M ∪ N, Q ∪ X)` is a skew partition. A vertex of `B` lies in `X` and has no neighbour in `M`,
so the skew partition is loose, and it gives a balanced skew partition.

## Main results

* `balancedSkewPartition_of_paths_meet_complete`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `G` be Berge and `Q` nonempty and anticonnected. Suppose `a₀` and `b₀` are outside `Q` and
not complete to `Q`, `a₀` is complete to `A`, `b₀` has a neighbour in `B ∪ C`, and some `b ∈ B` is
complete to `Q`. If every path from an `A`-complete vertex to a vertex with a neighbour in `B ∪ C`
contains a vertex of `Q` or a `Q`-complete vertex, then `G` admits a balanced skew partition. -/
theorem balancedSkewPartition_of_paths_meet_complete [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B C Q : Set V) (a₀ b₀ : V)
    (hQne : Q.Nonempty)
    (ha₀Q : a₀ ∉ Q) (ha₀X : ¬ VertexComplete G a₀ Q)
    (hb₀Q : b₀ ∉ Q) (hb₀X : ¬ VertexComplete G b₀ Q)
    (ha₀A : VertexComplete G a₀ A)
    (hb₀att : ∃ z ∈ B ∪ C, G.Adj b₀ z)
    (b : V) (hbB : b ∈ B) (hbQ : VertexComplete G b Q)
    (h5 : ∀ (p : List V) (u v : V), IsPathFrom G p u v → VertexComplete G u A →
      (∃ z ∈ B ∪ C, G.Adj v z) → ∃ w ∈ p, w ∈ Q ∨ VertexComplete G w Q) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  set X : Set V := {v : V | VertexComplete G v Q} with hXdef
  set Y : Set V := (Q ∪ X)ᶜ with hYdef
  have hbX : b ∈ X := hbQ
  -- `X` and `Q` are disjoint, and complete to one another in `G`.
  have hQXdisj : Disjoint Q X := by
    rw [Set.disjoint_left]
    intro v hvQ hvX
    exact G.irrefl (hvX v hvQ)
  have hQXanti : Gᶜ.IsAntiCompleteBetween Q X := by
    intro q hq x hx hadj
    exact ((SimpleGraph.compl_adj G q x).mp hadj).2 ((hx : VertexComplete G x Q) q hq).symm
  -- `a₀` and `b₀` lie outside `Q ∪ X`.
  have ha₀Y : a₀ ∈ Y := by
    simp only [hYdef, Set.mem_compl_iff, Set.mem_union, hXdef, Set.mem_ofPred_eq]
    exact fun h => h.elim ha₀Q ha₀X
  have hb₀Y : b₀ ∈ Y := by
    simp only [hYdef, Set.mem_compl_iff, Set.mem_union, hXdef, Set.mem_ofPred_eq]
    exact fun h => h.elim hb₀Q hb₀X
  obtain ⟨M, hM, ha₀M⟩ :=
    exists_isComponent_mem G Y ha₀Y
  set N : Set V := Y \ M with hNdef
  have hMN : M ∪ N = Y := Set.union_sdiff_cancel hM.1
  -- the key consequence: no vertex of `M` has a neighbour in `B ∪ C`
  have hMatt : ∀ m ∈ M, ¬ ∃ z ∈ B ∪ C, G.Adj m z := by
    intro m hmM hm
    obtain ⟨p, hp, hpM⟩ :=
      exists_isPathFrom_of_connected
        (G := G) hM.2.1 ha₀M hmM
    obtain ⟨w, hwp, hw⟩ := h5 p a₀ m hp ha₀A hm
    have hwY : w ∈ Y := hM.1 (hpM w hwp)
    simp only [hYdef, Set.mem_compl_iff, Set.mem_union, hXdef, Set.mem_ofPred_eq] at hwY
    exact hwY (hw.elim Or.inl Or.inr)
  have hb₀M : b₀ ∉ M := fun h => hMatt b₀ h hb₀att
  have hNne : N.Nonempty := ⟨b₀, hb₀Y, hb₀M⟩
  have hMne : M.Nonempty := ⟨a₀, ha₀M⟩
  have hskew : IsSkewPartition G Y (Q ∪ X) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hYdef] using (Set.compl_union_self (Q ∪ X))
    · simpa [hYdef] using (disjoint_compl_left : Disjoint ((Q ∪ X)ᶜ) (Q ∪ X))
    · refine not_connectedSet_of_anticomplete_split
        (G := G) (A := Y) (S := M) (T := N) hMN.symm hMne hNne ?_ ?_
      · exact Set.disjoint_sdiff_right
      · exact anticomplete_diff hM
    · exact not_connectedSet_of_anticomplete_split
        (G := Gᶜ) (A := Q ∪ X) (S := Q) (T := X) rfl hQne ⟨b, hbX⟩ hQXdisj hQXanti
  have hbantiM : VertexAnticomplete G b M := by
    intro m hmM hadj
    exact hMatt m hmM ⟨b, Or.inl hbB, hadj.symm⟩
  have hMcomp : IsComponent G Y M := hM
  have hloose : IsLooseSkewPartition G Y (Q ∪ X) :=
    ⟨hskew, Or.inl ⟨b, Or.inr hbX, M, hMcomp, hbantiM⟩⟩
  exact balancedSkewPartition_of_loose G hG ⟨Y, Q ∪ X, hloose⟩

end PaperLib.PerfectGraph
