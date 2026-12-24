/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/- Proof of statement 4.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/

/-!
# Paths of both parities

If two vertices of `B` are joined by both an odd and an even path with interior in `A`, or two
vertices of `A` are joined by both an odd and an even antipath with interior in `B`, then the skew
partition is loose and the graph admits a balanced skew partition.

## Main results

* `isLoose_and_balanced_of_mixed_parity`: loose and balanced

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper facts for statement 4.3 of Chudnovsky, Robertson, Seymour and Thomas (2006)

Two paths with the same ends, whose interiors are disjoint and anticomplete, form a hole. So in a
Berge graph, if the lengths of the two paths have odd sum, their interiors meet or are joined by an
edge. -/

variable {V : Type*}

/-- In a Berge graph, if two nonadjacent vertices `u, v` are joined by an odd path `p` and an even
path `p'` with interiors in a component `A₁`, then any other component `A₂` disjoint and
anticomplete to `A₁` misses at least one of `u, v`. -/
private theorem exists_anticomplete_end_of_other_component {G : SimpleGraph V} (hG : IsBerge G)
    {A₁ A₂ : Set V} {u v : V} {p p' : List V}
    (hA₂conn : ConnectedSet G A₂) (hdisj12 : Disjoint A₁ A₂)
    (hanti12 : G.IsAntiCompleteBetween A₁ A₂)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hp : IsPathFrom G p u v) (h3p : 3 ≤ p.length) (hpodd : Odd (pathLength p))
    (hpsub : ∀ z ∈ interior p, z ∈ A₁)
    (hp' : IsPathFrom G p' u v) (h3p' : 3 ≤ p'.length) (hp'even : Even (pathLength p'))
    (hp'sub : ∀ z ∈ interior p', z ∈ A₁) :
    (¬ ∃ x ∈ A₂, G.Adj u x) ∨ (¬ ∃ x ∈ A₂, G.Adj v x) := by
  by_contra hc
  push Not at hc
  obtain ⟨q, hq, hqint⟩ := exists_path_interior_in hA₂conn hc.1 hc.2
  have h3q : 3 ≤ q.length := three_le_length_of_not_adj hq hne hnadj
  rcases Nat.even_or_odd (pathLength q) with hqe | hqo
  · have hpar' : ¬ Even (pathLength q + pathLength p) := by
      rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hpodd; obtain ⟨t, ht⟩ := hqe; omega
    rcases interiors_linked hG hq hp h3q h3p hpar' with
      ⟨x, hx1, hx2⟩ | ⟨x, hx1, y, hy1, hadj⟩
    · exact Set.disjoint_left.mp hdisj12 (hpsub x hx2) (hqint x hx1)
    · exact hanti12 (hpsub y hy1) (hqint x hx1) hadj.symm
  · have hpar' : ¬ Even (pathLength q + pathLength p') := by
      rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hqo; obtain ⟨t, ht⟩ := hp'even; omega
    rcases interiors_linked hG hq hp' h3q h3p' hpar' with
      ⟨x, hx1, hx2⟩ | ⟨x, hx1, y, hy1, hadj⟩
    · exact Set.disjoint_left.mp hdisj12 (hp'sub x hx2) (hqint x hx1)
    · exact hanti12 (hp'sub y hy1) (hqint x hx1) hadj.symm

/-- If two vertices of `B` are joined by both an odd and an even path with interior in `A`, then
`(A, B)` is a loose skew partition. -/
private theorem case_one [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {A B : Set V}
    (hAB : IsSkewPartition G A B) {u v : V} {p p' : List V} (hu : u ∈ B) (hv : v ∈ B)
    (hp : IsPathFrom G p u v) (hpint : ∀ x ∈ interior p, x ∈ A)
    (hpodd : Odd (pathLength p))
    (hp' : IsPathFrom G p' u v) (hp'int : ∀ x ∈ interior p', x ∈ A)
    (hp'even : Even (pathLength p')) :
    IsLooseSkewPartition G A B := by
  classical
  have hAB' := hAB
  obtain ⟨_, _, hAnconn, _⟩ := hAB'
  have h2p : 2 ≤ p.length := by
    have hpos := path_length_pos hp.isPathList
    obtain ⟨t, ht⟩ := hpodd; simp only [pathLength] at ht; omega
  have hne : u ≠ v := IsPathFrom.ends_ne hp h2p
  have h2p' : 2 ≤ p'.length := two_le_length_of_ends_ne hp' hne
  have h3p' : 3 ≤ p'.length := by
    obtain ⟨t, ht⟩ := hp'even; simp only [pathLength] at ht; omega
  have hu0' : p'[0]'(by omega) = u := getElem_zero_of_head? hp'.head?_eq (by omega)
  have hvn' : p'[p'.length - 1]'(by omega) = v :=
    getElem_last_of_getLast? hp'.getLast?_eq (by omega)
  have hnadj : ¬ G.Adj u v := by
    have hends := path_ends_not_adj hp'.isPathList h3p'; rwa [hu0', hvn'] at hends
  have h3p : 3 ≤ p.length := three_le_length_of_not_adj hp hne hnadj
  have hpar : ¬ Even (pathLength p + pathLength p') := by
    rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := hpodd; obtain ⟨t, ht⟩ := hp'even; omega
  have hconp : ConnectedSet G {z : V | z ∈ interior p} :=
    connectedSet_setOf_mem_of_isPathList (isPathFrom_interior hp.isPathList h3p).isPathList
  have hconp' : ConnectedSet G {z : V | z ∈ interior p'} :=
    connectedSet_setOf_mem_of_isPathList (isPathFrom_interior hp'.isPathList h3p').isPathList
  have hx₀ : (p'[1]'(by omega)) ∈ interior p' :=
    getElem_mem_interior hp'.isPathList (by omega) le_rfl (by omega)
  obtain ⟨A₁, hA₁, hx₀A₁⟩ := exists_isComponent_mem G A (hp'int _ hx₀)
  have hlink := interiors_linked hG hp hp' h3p h3p' hpar
  have hconU : ConnectedSet G ({z : V | z ∈ interior p} ∪ {z : V | z ∈ interior p'}) :=
    connectedSet_union hconp hconp' (hlink.imp id id)
  have hUA : ({z : V | z ∈ interior p} ∪ {z : V | z ∈ interior p'}) ⊆ A := fun z hz =>
    hz.elim (hpint z) (hp'int z)
  have hUsub : ({z : V | z ∈ interior p} ∪ {z : V | z ∈ interior p'}) ⊆ A₁ :=
    subset_component hconU hUA hA₁ (Or.inr hx₀) hx₀A₁
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQne⟩ := exists_two_isComponent G hAnconn
  obtain ⟨A₂, hA₂, hA₂ne⟩ : ∃ A₂ : Set V, IsComponent G A A₂ ∧ A₂ ≠ A₁ := by
    by_cases hq : Q₁ = A₁
    · exact ⟨Q₂, hQ₂, fun he => hQne (hq.trans he.symm)⟩
    · exact ⟨Q₁, hQ₁, hq⟩
  have hkey := exists_anticomplete_end_of_other_component hG hA₂.2.1
    (disjoint_of_isComponent G hA₁ hA₂ hA₂ne.symm)
    (anticomplete_of_isComponent G hA₁ hA₂ hA₂ne.symm)
    hne hnadj hp h3p hpodd (fun _ hz => hUsub (Or.inl hz))
    hp' h3p' hp'even (fun _ hz => hUsub (Or.inr hz))
  rcases hkey with hk | hk
  · push Not at hk; exact ⟨hAB, Or.inl ⟨u, hu, A₂, hA₂, hk⟩⟩
  · push Not at hk; exact ⟨hAB, Or.inl ⟨v, hv, A₂, hA₂, hk⟩⟩

variable {V : Type*}
/-- Let `G` be Berge with a skew partition `(A, B)`. Suppose two vertices of `B` are joined by an
odd path and by an even path, both with interior in `A`, or two vertices of `A` are joined by an odd
antipath and by an even antipath, both with interior in `B`. Then `(A, B)` is loose and `G` admits a
balanced skew partition. This is statement 4.3 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem isLoose_and_balanced_of_mixed_parity [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V)
    (hAB : IsSkewPartition G A B)
    (h : (∃ (u v : V) (p p' : List V), u ∈ B ∧ v ∈ B ∧
            IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧ Odd (pathLength p) ∧
            IsPathFrom G p' u v ∧ (∀ x ∈ interior p', x ∈ A) ∧ Even (pathLength p')) ∨
         (∃ (u v : V) (p p' : List V), u ∈ A ∧ v ∈ A ∧
            IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B) ∧ Odd (pathLength p) ∧
            IsAntipathFrom G p' u v ∧ (∀ x ∈ interior p', x ∈ B) ∧
              Even (pathLength p'))) :
    IsLooseSkewPartition G A B ∧ AdmitsBalancedSkewPartition G := by
  classical
  -- after taking complements if needed, the first case applies
  have hloose : IsLooseSkewPartition G A B := by
    rcases h with ⟨u, v, p, p', hu, hv, hp, hpint, hpodd, hp', hp'int, hp'even⟩ |
      ⟨u, v, p, p', hu, hv, hp, hpint, hpodd, hp', hp'int, hp'even⟩
    · exact case_one hG hAB hu hv hp hpint hpodd hp' hp'int hp'even
    · refine isLooseSkewPartition_of_compl ?_
      exact case_one
        hG.compl
        (isSkewPartition_compl.mpr hAB)
        hu hv hp hpint hpodd hp' hp'int hp'even
  exact ⟨hloose, balancedSkewPartition_of_loose G hG ⟨A, B, hloose⟩⟩

end PaperLib.PerfectGraph
