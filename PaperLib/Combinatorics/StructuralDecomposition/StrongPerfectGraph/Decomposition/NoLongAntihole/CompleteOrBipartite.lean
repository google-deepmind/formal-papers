/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NoDegreeTwo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.ThreeSets.NeighbourCover
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.TypeStar

/-!
# Graphs in `F₁₁` are complete, bipartite or decomposable

This file shows that every graph in `F₁₁` is complete or bipartite, or admits a balanced skew
partition. This is the last step of the proof of the decomposition theorem for Berge graphs. Suppose
`G` is none of these. Since `G` is Berge and not bipartite, it has a triangle. So there are disjoint
nonempty anticonnected sets `X₁, …, X_k` with `k ≥ 3` that are pairwise complete, and we choose them
with largest union. If the union is all of `V(G)`, the complement of `G` has at least three
components, which the result on complete pairs forbids. Otherwise the vertices outside the union
form a connected set by the same result. The result on connected sets seen by two of three complete
sets gives a vertex `v` outside that is complete to at least two of the sets, say to `X₁, …, X_i`
and to no other. Then `X₁, …, X_i` together with the union of the other sets and `v` is a better
family.

## Main results

* `complete_or_isBipartite_or_admitsBalancedSkewPartition`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A good family: at least three pairwise disjoint nonempty anticonnected sets that are pairwise
complete to each other. The proof of statement 24.1 picks a good family with largest union. -/
private def GoodFam {V : Type*} (G : SimpleGraph V) (𝒳 : Set (Set V)) : Prop :=
  (∃ A B C : Set V, A ∈ 𝒳 ∧ B ∈ 𝒳 ∧ C ∈ 𝒳 ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C) ∧
  (∀ A ∈ 𝒳, A.Nonempty) ∧
  (∀ A ∈ 𝒳, AnticonnectedSet G A) ∧
  (∀ A ∈ 𝒳, ∀ B ∈ 𝒳, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ 𝒳, ∀ B ∈ 𝒳, A ≠ B → G.IsCompleteBetween A B)

variable {V : Type*}
/-- The three vertices of a triangle, as singletons, form a good family. -/
private theorem goodFam_of_triangle {G : SimpleGraph V} {a b d : V} (hab : G.Adj a b)
    (hbd : G.Adj b d) (hda : G.Adj d a) :
    GoodFam G ({({a} : Set V), {b}, {d}} : Set (Set V)) := by
  have hsingle : ∀ x : V, AnticonnectedSet G ({x} : Set V) := by
    intro x p q
    have h : p = q := Subtype.ext (p.property.trans q.property.symm)
    exact h ▸ SimpleGraph.Reachable.refl p
  have hab' : a ≠ b := hab.ne
  have hbd' : b ≠ d := hbd.ne
  have had' : a ≠ d := (hda.ne).symm
  have hmem3 : ∀ E ∈ ({({a} : Set V), {b}, {d}} : Set (Set V)),
      E = {a} ∨ E = {b} ∨ E = {d} := by
    intro E hE
    simpa using hE
  refine ⟨⟨{a}, {b}, {d}, by simp, by simp, by simp, by simpa using hab',
    by simpa using had', by simpa using hbd'⟩, ?_, ?_, ?_, ?_⟩
  · intro E hE
    rcases hmem3 E hE with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · intro E hE
    rcases hmem3 E hE with rfl | rfl | rfl <;> exact hsingle _
  · intro E hE E' hE' hEE'
    rcases hmem3 E hE with rfl | rfl | rfl <;> rcases hmem3 E' hE' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hEE'
        | rwa [Set.disjoint_singleton]
        | (rw [Set.disjoint_singleton]; exact Ne.symm (by assumption))
  · intro E hE E' hE' hEE'
    rcases hmem3 E hE with rfl | rfl | rfl <;> rcases hmem3 E' hE' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hEE'
        | (intro x hx y hy
           simp only [Set.mem_singleton_iff] at hx hy
           subst hx; subst hy
           first
             | exact hab | exact hbd | exact hda
             | exact hab.symm | exact hbd.symm | exact hda.symm)

/-- Let `v` be a vertex outside the union of a good family `𝒳` that is complete to two members
`P` and `Q` of `𝒳`. Merge `v` with the members of `𝒳` to which `v` is not complete into one set
`W`. Then `W` with the other members of `𝒳` is a good family, whose union is the union of `𝒳`
together with `v`. -/
private theorem exists_goodFam_insert {G : SimpleGraph V} {𝒳 : Set (Set V)} (hgood : GoodFam G 𝒳)
    {v : V} (hvU : v ∉ ⋃₀ 𝒳) {P Q : Set V} (hP𝒳 : P ∈ 𝒳) (hQ𝒳 : Q ∈ 𝒳) (hPQ : P ≠ Q)
    (hvP : VertexComplete G v P) (hvQ : VertexComplete G v Q) :
    ∃ 𝒳' : Set (Set V), GoodFam G 𝒳' ∧ ⋃₀ 𝒳' = insert v (⋃₀ 𝒳) := by
  obtain ⟨-, hne, hanti, hdisj, hcompl⟩ := hgood
  have hvnotE : ∀ E ∈ 𝒳, v ∉ E := fun E hE hvE => hvU ⟨E, hE, hvE⟩
  -- after reordering, `v` is complete to the first `i` sets and to none of the others
  obtain ⟨𝒴, hmemY⟩ : ∃ 𝒴 : Set (Set V),
      ∀ E : Set V, E ∈ 𝒴 ↔ (E ∈ 𝒳 ∧ ¬ VertexComplete G v E) :=
    ⟨{E ∈ 𝒳 | ¬ VertexComplete G v E}, fun _ => Iff.rfl⟩
  obtain ⟨𝒵, hmemZ⟩ : ∃ 𝒵 : Set (Set V),
      ∀ E : Set V, E ∈ 𝒵 ↔ (E ∈ 𝒳 ∧ VertexComplete G v E) :=
    ⟨{E ∈ 𝒳 | VertexComplete G v E}, fun _ => Iff.rfl⟩
  -- merge the later sets together with `v` into one set `W`
  obtain ⟨W, hmemW⟩ : ∃ W : Set V, ∀ z : V, z ∈ W ↔ ((∃ E ∈ 𝒴, z ∈ E) ∨ z = v) :=
    ⟨(⋃₀ 𝒴) ∪ {v}, fun z => ⟨fun h => h, fun h => h⟩⟩
  have hvW : v ∈ W := (hmemW v).mpr (Or.inr rfl)
  have hYsub : ∀ E ∈ 𝒴, E ∈ 𝒳 := fun E hE => ((hmemY E).mp hE).1
  have hZsub : ∀ E ∈ 𝒵, E ∈ 𝒳 := fun E hE => ((hmemZ E).mp hE).1
  have hWnotmem : W ∉ 𝒵 := fun h => hvU ⟨W, hZsub W h, hvW⟩
  have hWanti : AnticonnectedSet G W := by
    have hkey : ∀ (z : V) (hz : z ∈ W), (Gᶜ.induce W).Reachable ⟨z, hz⟩ ⟨v, hvW⟩ := by
      intro z hz
      rcases (hmemW z).mp hz with ⟨E, hEY, hzE⟩ | hzv
      · obtain ⟨hEX, hEnc⟩ := (hmemY E).mp hEY
        have hex : ∃ x ∈ E, ¬ G.Adj v x := by
          by_contra hcon
          push Not at hcon
          exact hEnc hcon
        obtain ⟨e, heE, hnadj⟩ := hex
        have hve : Gᶜ.Adj v e := by
          rw [SimpleGraph.compl_adj]
          exact ⟨fun h => hvnotE E hEX (by rw [h]; exact heE), hnadj⟩
        have hEsubW : E ⊆ W := fun y hy => (hmemW y).mpr (Or.inl ⟨E, hEY, hy⟩)
        have h1 : (Gᶜ.induce W).Reachable ⟨z, hEsubW hzE⟩ ⟨e, hEsubW heE⟩ :=
          reachable_induce_mono hEsubW hzE heE (hanti E hEX ⟨z, hzE⟩ ⟨e, heE⟩)
        have h2 : (Gᶜ.induce W).Adj ⟨e, hEsubW heE⟩ ⟨v, hvW⟩ := hve.symm
        exact h1.trans h2.reachable
      · subst hzv
        exact SimpleGraph.Reachable.refl _
    intro p q
    exact (hkey p.val p.property).trans (hkey q.val q.property).symm
  have hWdisjZ : ∀ E ∈ 𝒵, Disjoint W E := by
    intro E hE
    rw [Set.disjoint_left]
    intro z hz hzE
    rcases (hmemW z).mp hz with ⟨E', hEY, hzE'⟩ | hzv
    · have hEE' : E' ≠ E := by
        intro h
        subst h
        exact ((hmemY E').mp hEY).2 ((hmemZ E').mp hE).2
      exact (Set.disjoint_left.mp (hdisj E' (hYsub E' hEY) E (hZsub E hE) hEE') hzE') hzE
    · subst hzv
      exact hvnotE E (hZsub E hE) hzE
  have hWcomplZ : ∀ E ∈ 𝒵, G.IsCompleteBetween W E := by
    intro E hE z hz y hy
    rcases (hmemW z).mp hz with ⟨E', hEY, hzE'⟩ | hzv
    · have hEE' : E' ≠ E := by
        intro h
        subst h
        exact ((hmemY E').mp hEY).2 ((hmemZ E').mp hE).2
      exact hcompl E' (hYsub E' hEY) E (hZsub E hE) hEE' hzE' hy
    · subst hzv
      exact ((hmemZ E).mp hE).2 y hy
  have hP : P ∈ 𝒵 := (hmemZ P).mpr ⟨hP𝒳, hvP⟩
  have hQ : Q ∈ 𝒵 := (hmemZ Q).mpr ⟨hQ𝒳, hvQ⟩
  have hgood' : GoodFam G (insert W 𝒵) := by
    refine ⟨⟨W, P, Q, Set.mem_insert _ _, Set.mem_insert_of_mem _ hP,
      Set.mem_insert_of_mem _ hQ, ?_, ?_, hPQ⟩, ?_, ?_, ?_, ?_⟩
    · intro h; exact hWnotmem (by rw [h]; exact hP)
    · intro h; exact hWnotmem (by rw [h]; exact hQ)
    · rintro E (rfl | hE)
      · exact ⟨v, hvW⟩
      · exact hne E (hZsub E hE)
    · rintro E (rfl | hE)
      · exact hWanti
      · exact hanti E (hZsub E hE)
    · rintro E (rfl | hE) E' (rfl | hE') hEE'
      · exact absurd rfl hEE'
      · exact hWdisjZ E' hE'
      · exact (hWdisjZ E hE).symm
      · exact hdisj E (hZsub E hE) E' (hZsub E' hE') hEE'
    · rintro E (rfl | hE) E' (rfl | hE') hEE'
      · exact absurd rfl hEE'
      · exact hWcomplZ E' hE'
      · exact (hWcomplZ E hE).symm
      · exact hcompl E (hZsub E hE) E' (hZsub E' hE') hEE'
  have hUnion : ⋃₀ (insert W 𝒵) = insert v (⋃₀ 𝒳) := by
    apply Set.Subset.antisymm
    · rintro z ⟨E, hE, hzE⟩
      rcases hE with rfl | hE
      · rcases (hmemW z).mp hzE with ⟨E', hEY, hzE'⟩ | hzv
        · exact Or.inr ⟨E', hYsub E' hEY, hzE'⟩
        · exact Or.inl hzv
      · exact Or.inr ⟨E, hZsub E hE, hzE⟩
    · rintro z (hzv | ⟨E, hE, hzE⟩)
      · exact ⟨W, Set.mem_insert _ _, (hmemW z).mpr (Or.inr hzv)⟩
      · by_cases hv : VertexComplete G v E
        · exact ⟨E, Set.mem_insert_of_mem _ ((hmemZ E).mpr ⟨hE, hv⟩), hzE⟩
        · exact ⟨W, Set.mem_insert _ _,
            (hmemW z).mpr (Or.inl ⟨E, (hmemY E).mpr ⟨hE, hv⟩, hzE⟩)⟩
  exact ⟨insert W 𝒵, hgood', hUnion⟩

/-- If the union of a good family `𝒳` contains every vertex, each member of `𝒳` is an
anticomponent of the vertex set. A nonedge of `G` leaving a member ends in the same member, since
different members are complete to each other. -/
private theorem isAnticomponent_of_sUnion_eq_univ {G : SimpleGraph V} {𝒳 : Set (Set V)}
    (hgood : GoodFam G 𝒳) (hUuniv : ⋃₀ 𝒳 = Set.univ) {E : Set V} (hE : E ∈ 𝒳) :
    IsAnticomponent G Set.univ E := by
  obtain ⟨-, hne, hanti, -, hcompl⟩ := hgood
  refine ⟨Set.subset_univ E, hanti E hE, ?_⟩
  intro D hED _ hDconn
  refine Set.Subset.antisymm ?_ hED
  intro z hz
  obtain ⟨e, he⟩ := hne E hE
  have hclosed : ∀ x ∈ E, ∀ y ∈ D, Gᶜ.Adj x y → y ∈ E := by
    intro x hx y _ hadj
    have hyU : y ∈ (⋃₀ 𝒳) := by rw [hUuniv]; trivial
    obtain ⟨E', hE', hyE'⟩ := hyU
    by_cases hEE' : E' = E
    · exact hEE' ▸ hyE'
    · exact absurd (hcompl E hE E' hE' (Ne.symm hEE') hx hyE') hadj.2
  obtain ⟨p⟩ := hDconn ⟨e, hED he⟩ ⟨z, hz⟩
  exact mem_of_walk_of_closed hclosed p he

/-- Among the good families there is one whose union has the most vertices, as these sizes are
bounded by the number of vertices. -/
private theorem exists_goodFam_max [Finite V] {G : SimpleGraph V} {𝒳₀ : Set (Set V)}
    (hgood0 : GoodFam G 𝒳₀) : ∃ 𝒳 : Set (Set V), GoodFam G 𝒳 ∧
      ∀ 𝒴 : Set (Set V), GoodFam G 𝒴 → (⋃₀ 𝒴).ncard ≤ (⋃₀ 𝒳).ncard := by
  have hSne : {m : ℕ | ∃ 𝒴 : Set (Set V), GoodFam G 𝒴 ∧ (⋃₀ 𝒴).ncard = m}.Nonempty :=
    ⟨_, _, hgood0, rfl⟩
  have hSbdd : BddAbove {m : ℕ | ∃ 𝒴 : Set (Set V), GoodFam G 𝒴 ∧ (⋃₀ 𝒴).ncard = m} := by
    refine ⟨Nat.card V, ?_⟩
    rintro m ⟨𝒴, -, rfl⟩
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  obtain ⟨𝒳, hgood, hcard⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨𝒳, hgood, fun 𝒴 h𝒴 => ?_⟩
  rw [hcard]
  exact le_csSup hSbdd ⟨𝒴, h𝒴, rfl⟩

/-- Every graph in `F₁₁` is complete or bipartite, or admits a balanced skew partition. This is
statement 24.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem complete_or_isBipartite_or_admitsBalancedSkewPartition [Finite V] (G : SimpleGraph V) (hG :
    InF11 G) :
    (∀ u v : V, u ≠ v → G.Adj u v) ∨ G.IsBipartite ∨ AdmitsBalancedSkewPartition G := by
  classical
  by_cases hbip : G.IsBipartite
  · exact Or.inr (Or.inl hbip)
  by_cases hbsp : AdmitsBalancedSkewPartition G
  · exact Or.inr (Or.inr hbsp)
  refine Or.inl ?_
  have hF6 : InF6 G := hG.inF10.inF9.inF8.inF7.inF6
  have hBerge : IsBerge G := hG.isBerge
  -- if `G` is not bipartite, it has a triangle
  obtain ⟨a, b, d, hab, hbd, hda⟩ := exists_triangle_of_not_isBipartite G hBerge hbip
  have hgood0 := goodFam_of_triangle hab hbd hda
  obtain ⟨𝒳, hgood, hmax⟩ := exists_goodFam_max hgood0
  obtain ⟨A, B, C, hA, hB, hC, hABne, hACne, hBCne⟩ := hgood.1
  -- the four other parts of `GoodFam`: nonempty, anticonnected, disjoint, pairwise complete
  have ⟨_, hne, hanti, hdisj, hcompl⟩ := hgood
  obtain ⟨X, hmemX⟩ : ∃ X : Set V, ∀ z : V, z ∈ X ↔ ∃ E ∈ 𝒳, E ≠ C ∧ z ∈ E := by
    refine ⟨⋃₀ (𝒳 \ {C}), fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨E, ⟨hE, hEC⟩, hz⟩
      exact ⟨E, hE, hEC, hz⟩
    · rintro ⟨E, hE, hEC, hz⟩
      exact ⟨E, ⟨hE, hEC⟩, hz⟩
  obtain ⟨a₀, ha₀⟩ := hne A hA
  obtain ⟨b₀, hb₀⟩ := hne B hB
  have haX : a₀ ∈ X := (hmemX a₀).mpr ⟨A, hA, hACne, ha₀⟩
  have hbX : b₀ ∈ X := (hmemX b₀).mpr ⟨B, hB, hBCne, hb₀⟩
  have hXne : X.Nonempty := ⟨a₀, haX⟩
  have hXnt : X.Nontrivial := by
    refine ⟨a₀, haX, b₀, hbX, ?_⟩
    intro h
    subst h
    exact (Set.disjoint_left.mp (hdisj A hA B hB hABne) ha₀) hb₀
  have hCne : C.Nonempty := hne C hC
  have hXCdisj : Disjoint X C := by
    rw [Set.disjoint_left]
    intro z hz hzC
    obtain ⟨E, hE, hEC, hzE⟩ := (hmemX z).mp hz
    exact (Set.disjoint_left.mp (hdisj E hE C hC hEC) hzE) hzC
  have hXCcompl : G.IsCompleteBetween X C := by
    intro z hz y hy
    obtain ⟨E, hE, hEC, hzE⟩ := (hmemX z).mp hz
    exact hcompl E hE C hC hEC hzE hy
  have hXCunion : X ∪ C = ⋃₀ 𝒳 := by
    apply Set.Subset.antisymm
    · rintro z (hz | hz)
      · obtain ⟨E, hE, -, hzE⟩ := (hmemX z).mp hz
        exact ⟨E, hE, hzE⟩
      · exact ⟨C, hC, hz⟩
    · rintro z ⟨E, hE, hzE⟩
      by_cases h : E = C
      · exact Or.inr (h ▸ hzE)
      · exact Or.inl ((hmemX z).mpr ⟨E, hE, h, hzE⟩)
  have h152 := connectedSet_outside_complete_pair G hF6 hbsp X C hXne hCne
    hXCdisj hXCcompl
  by_cases hUuniv : (⋃₀ 𝒳) = Set.univ
  · -- the sets cover `V(G)`, so `Gᶜ` has at least three components
    rcases h152.1 (by rw [hXCunion]; exact hUuniv) with hcomp | ⟨⟨B₁, B₂, -, -, -, hall⟩, -⟩
    · exact hcomp
    · exfalso
      have hAnti : ∀ E ∈ 𝒳, IsAnticomponent G Set.univ E :=
        fun E hE => isAnticomponent_of_sUnion_eq_univ hgood hUuniv hE
      exact false_of_three_ne_of_mem_pair hABne hACne hBCne (hall A (hAnti A hA))
        (hall B (hAnti B hB)) (hall C (hAnti C hC))
  · -- first case: the sets do not cover `V(G)`; let `F` be the set of uncovered vertices
    exfalso
    obtain ⟨hFconn, hFnbr⟩ := h152.2 (by rw [hXCunion]; exact hUuniv)
    have hFmem : ∀ z : V, z ∈ (X ∪ C)ᶜ ↔ z ∉ (⋃₀ 𝒳) := by
      intro z; rw [hXCunion]; exact Iff.rfl
    have hFsub : (X ∪ C)ᶜ ⊆ (A ∪ B ∪ C)ᶜ := by
      intro z hz hcon
      refine (hFmem z).mp hz ?_
      rcases hcon with (h | h) | h
      · exact ⟨A, hA, h⟩
      · exact ⟨B, hB, h⟩
      · exact ⟨C, hC, h⟩
    obtain ⟨v, hvF, hv2⟩ := exists_vertex_complete_to_two_of_neighbours G hG hbsp A B
        C
      (hdisj A hA B hB hABne) (hdisj A hA C hC hACne) (hdisj B hB C hC hBCne)
      (hne A hA) (hne B hB) (hne C hC)
      (hanti A hA) (hanti B hB) (hanti C hC)
      (hcompl A hA B hB hABne) (hcompl A hA C hC hACne) (hcompl B hB C hC hBCne)
      ((X ∪ C)ᶜ) hFsub hFconn
      (Or.inl ⟨fun x hx => hFnbr hXnt x ((hmemX x).mpr ⟨A, hA, hACne, hx⟩),
        fun x hx => hFnbr hXnt x ((hmemX x).mpr ⟨B, hB, hBCne, hx⟩)⟩)
    have hvU : v ∉ (⋃₀ 𝒳) := (hFmem v).mp hvF
    obtain ⟨P, Q, hP, hQ, hPQ, hvP, hvQ⟩ : ∃ P Q : Set V, P ∈ 𝒳 ∧ Q ∈ 𝒳 ∧ P ≠ Q ∧
        VertexComplete G v P ∧ VertexComplete G v Q := by
      rcases hv2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨A, B, hA, hB, hABne, h1, h2⟩
      · exact ⟨A, C, hA, hC, hACne, h1, h2⟩
      · exact ⟨B, C, hB, hC, hBCne, h1, h2⟩
    -- the larger family contradicts the choice of `𝒳`
    obtain ⟨𝒳', hgood', hUnion⟩ := exists_goodFam_insert hgood hvU hP hQ hPQ hvP hvQ
    have hle := hmax 𝒳' hgood'
    rw [hUnion, Set.ncard_insert_of_notMem hvU (Set.toFinite _)] at hle
    omega

end PaperLib.PerfectGraph
