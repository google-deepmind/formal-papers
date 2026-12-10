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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.NineVertices
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Hyperprisms with local attachments

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file treats a hyperprism in a Berge graph where every component outside it attaches inside a
single strip. For each strip, take the strip with the components that attach to it. Either one of
these sets gives a proper 2-join, or each is a path between single vertices, so that `G` is an even
prism on nine vertices or has a proper 2-join. A component attached to no strip would give a
balanced skew partition.

## Main results

* `evenPrismOutcome_of_local_attachments`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B C : Fin 3 → Set V}

omit [Fintype V] [DecidableEq V] in
private theorem dl {X Y : Set V} (h : Disjoint X Y) {x : V} (hx : x ∈ X) : x ∉ Y :=
  Set.disjoint_left.mp h hx

/-- Three pairwise distinct indices exhaust `Fin 3`. -/
private theorem fin3_triple : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (l = i ∨ l = j ∨ l = k) := by decide

/-- Every index has two distinct companions. -/
private theorem fin3_other : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

/-! ### Side sets -/

/-- The strip `Sᵢ` together with every component outside the hyperprism whose attachments lie in
`Sᵢ`. -/
private def sideSet (G : SimpleGraph V) (A B C : Fin 3 → Set V) (i : Fin 3) : Set V :=
  (A i ∪ B i ∪ C i) ∪
    {v : V | ∃ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F ∧ v ∈ F ∧
      attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i}

omit [Fintype V] [DecidableEq V] in
private theorem mem_sideSet_iff {i : Fin 3} {v : V} :
    v ∈ sideSet G A B C i ↔ v ∈ A i ∪ B i ∪ C i ∨
      ∃ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F ∧ v ∈ F ∧
        attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i := Iff.rfl

omit [Fintype V] [DecidableEq V] in
private theorem S_subset_sideSet (i : Fin 3) : A i ∪ B i ∪ C i ⊆ sideSet G A B C i :=
  fun _ hx => Or.inl hx

omit [Fintype V] [DecidableEq V] in
private theorem comp_subset_sideSet {i : Fin 3} {F : Set V}
    (hF : IsComponent G (hyperVerts A B C)ᶜ F)
    (hsub : attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i) :
    F ⊆ sideSet G A B C i :=
  fun _ hv => Or.inr ⟨F, hF, hv, hsub⟩

omit [DecidableEq V] [Fintype V] in
private theorem sideSet_nonempty (hH : IsHyperprism G A B C) (i : Fin 3) :
    (sideSet G A B C i).Nonempty := by
  obtain ⟨hNe, -⟩ := hH
  obtain ⟨x, hx⟩ := (hNe i).1
  exact ⟨x, S_subset_sideSet i (Or.inl (Or.inl hx))⟩

omit [Fintype V] [DecidableEq V] in
/-- Every vertex lies in some side set when every outside component attaches to a single strip. -/
private theorem exists_mem_sideSet [Finite V]
    (hloc : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F →
      ∃ i : Fin 3, attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i)
    (v : V) : ∃ i : Fin 3, v ∈ sideSet G A B C i := by
  by_cases hv : v ∈ hyperVerts A B C
  · obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hv
    exact ⟨i, Or.inl hi⟩
  · obtain ⟨F, hF, hvF⟩ :=
      exists_isComponent_mem G (hyperVerts A B C)ᶜ hv
    obtain ⟨i, hi⟩ := hloc F hF
    exact ⟨i, Or.inr ⟨F, hF, hvF, hi⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- The three side sets cover the vertex set. -/
private theorem sideSet_cover [Finite V]
    (hloc : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F →
      ∃ i : Fin 3, attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i) :
    sideSet G A B C 0 ∪ sideSet G A B C 1 ∪ sideSet G A B C 2 = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := exists_mem_sideSet hloc v
  rcases fin3_cases i with rfl | rfl | rfl
  exacts [Or.inl (Or.inl hi), Or.inl (Or.inr hi), Or.inr hi]

omit [DecidableEq V] [Fintype V] in
/-- Distinct side sets are disjoint when every nonempty outside component has an attachment. -/
private theorem notMem_sideSet (hH : IsHyperprism G A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    {i j : Fin 3} (hij : i ≠ j) {v : V} (hv : v ∈ sideSet G A B C i) :
    v ∉ sideSet G A B C j := by
  intro hvj
  rcases mem_sideSet_iff.mp hv with hvi | ⟨F, hF, hvF, hsub⟩
  · rcases mem_sideSet_iff.mp hvj with hvj' | ⟨F', hF', hvF', -⟩
    · exact notMem_strip_of_isHyperprism hH hij hvi hvj'
    · exact hF'.1 hvF' (subset_hyperVerts i hvi)
  · rcases mem_sideSet_iff.mp hvj with hvj' | ⟨F', hF', hvF', hsub'⟩
    · exact hF.1 hvF (subset_hyperVerts j hvj')
    · have hFF : F = F' := by
        by_contra hFF
        exact (Set.disjoint_left.mp
          (disjoint_of_isComponent G hF hF' hFF)) hvF hvF'
      subst hFF
      obtain ⟨w, hw⟩ := hne F hF ⟨v, hvF⟩
      exact notMem_strip_of_isHyperprism hH hij (hsub hw) (hsub' hw)

omit [DecidableEq V] [Fintype V] in
/-- Any edge between distinct side sets joins `A i` to `A j` or `B i` to `B j`. -/
private theorem sideSet_cross (hH : IsHyperprism G A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    {i j : Fin 3} (hij : i ≠ j) {u v : V}
    (hu : u ∈ sideSet G A B C i) (hv : v ∈ sideSet G A B C j) (hadj : G.Adj u v) :
    (u ∈ A i ∧ v ∈ A j) ∨ (u ∈ B i ∧ v ∈ B j) := by
  rcases mem_sideSet_iff.mp hu with hui | ⟨F, hF, huF, hsub⟩
  · rcases mem_sideSet_iff.mp hv with hvj | ⟨F', hF', hvF', hsub'⟩
    · exact adj_cross_of_isHyperprism hH hij hui hvj hadj
    · exfalso
      have hatt : u ∈ attachments G F' (hyperVerts A B C) :=
        ⟨subset_hyperVerts i hui, v, hvF', hadj⟩
      exact notMem_strip_of_isHyperprism hH hij hui (hsub' hatt)
  · rcases mem_sideSet_iff.mp hv with hvj | ⟨F', hF', hvF', hsub'⟩
    · exfalso
      have hatt : v ∈ attachments G F (hyperVerts A B C) :=
        ⟨subset_hyperVerts j hvj, u, huF, hadj.symm⟩
      exact notMem_strip_of_isHyperprism hH hij (hsub hatt) hvj
    · exfalso
      by_cases hFF : F = F'
      · subst hFF
        obtain ⟨w, hw⟩ := hne F hF ⟨u, huF⟩
        exact notMem_strip_of_isHyperprism hH hij (hsub hw) (hsub' hw)
      · exact anticomplete_of_isComponent G hF hF' hFF huF hvF' hadj

omit [DecidableEq V] [Fintype V] in
/-- Every component of a set containing `sideSet G A B C l` that meets it also meets both `A l`
and `B l`. -/
private theorem component_meets (hH : IsHyperprism G A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    {W D : Set V} (hD : IsComponent G W D) {l : Fin 3}
    (hWl : sideSet G A B C l ⊆ W) {v : V} (hvD : v ∈ D) (hvl : v ∈ sideSet G A B C l) :
    (D ∩ A l).Nonempty ∧ (D ∩ B l).Nonempty := by
  have key : ∀ {Z : Set V}, ConnectedSet G Z → Z ⊆ W → (D ∩ Z).Nonempty → Z ⊆ D := by
    intro Z hZ hZW hmeet
    obtain ⟨x, hxD, hxZ⟩ := hmeet
    have hcon : ConnectedSet G (D ∪ Z) :=
      connectedSet_union hD.2.1 hZ (Or.inl ⟨x, hxD, hxZ⟩)
    have heq : D ∪ Z = D :=
      hD.2.2 (D ∪ Z) Set.subset_union_left (Set.union_subset hD.1 hZW) hcon
    intro z hz
    rw [← heq]
    exact Or.inr hz
  have hstep1 : ∃ w, w ∈ D ∧ w ∈ A l ∪ B l ∪ C l := by
    rcases mem_sideSet_iff.mp hvl with hvS | ⟨F, hF, hvF, hsub⟩
    · exact ⟨v, hvD, hvS⟩
    · obtain ⟨w, hw⟩ := hne F hF ⟨v, hvF⟩
      obtain ⟨hwH, f, hfF, hadj⟩ := hw
      have hwS : w ∈ A l ∪ B l ∪ C l := hsub ⟨hwH, f, hfF, hadj⟩
      have hZ : ConnectedSet G (F ∪ {w}) :=
        connectedSet_union_singleton hF.2.1 ⟨f, hfF, hadj⟩
      have hZW : F ∪ {w} ⊆ W := by
        rintro z (hz | rfl)
        · exact hWl (comp_subset_sideSet hF hsub hz)
        · exact hWl (S_subset_sideSet l hwS)
      exact ⟨w, key hZ hZW ⟨v, hvD, Or.inl hvF⟩ (Or.inr rfl), hwS⟩
  obtain ⟨w, hwD, hwS⟩ := hstep1
  obtain ⟨p, x, y, hp, hwp⟩ := exists_isRungFrom_mem hH l hwS
  have ⟨hxA, hyB, ⟨hpPath, hpHead, hpLast⟩, _⟩ := hp
  have hpD : {z : V | z ∈ p} ⊆ D := by
    refine key (connectedSet_setOf_mem_of_isPathList hpPath) ?_ ⟨w, hwD, hwp⟩
    intro z hz
    exact hWl (S_subset_sideSet l (rung_mem_S hp z hz))
  exact ⟨⟨x, hpD (mem_of_head?_eq_some hpHead), hxA⟩,
    ⟨y, hpD (mem_of_getLast?_eq_some hpLast), hyB⟩⟩

/-! ### Proper 2-join from a non-degenerate side set -/

omit [DecidableEq V] [Fintype V] in
/-- For any ordering of the three indices, one side set and the union of the other two cover `V`. -/
private theorem sideSet_cover_split [Finite V]
    (hloc : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F →
      ∃ i : Fin 3, attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sideSet G A B C i ∪ (sideSet G A B C j ∪ sideSet G A B C k) = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨l, hl⟩ := exists_mem_sideSet hloc v
  rcases fin3_triple i j k l hij hik hjk with rfl | rfl | rfl
  exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl)]

omit [DecidableEq V] [Fintype V] in
/-- Edges between one side set and the union of the other two are exactly the `A`-edges and
`B`-edges. -/
private theorem adj_sideSet_union_iff (hH : IsHyperprism G A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    {u v : V} (hu : u ∈ sideSet G A B C i)
    (hv : v ∈ sideSet G A B C j ∪ sideSet G A B C k) :
    G.Adj u v ↔ ((u ∈ A i ∧ v ∈ A j ∪ A k) ∨ (u ∈ B i ∧ v ∈ B j ∪ B k)) := by
  constructor
  · intro hadj
    rcases hv with hvj | hvk
    · rcases sideSet_cross hH hne hij hu hvj hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
    · rcases sideSet_cross hH hne hik hu hvk hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (⟨h1, (h2 | h2)⟩ | ⟨h1, (h2 | h2)⟩)
    · exact complete_A hH hij h1 h2
    · exact complete_A hH hik h1 h2
    · exact complete_B hH hij h1 h2
    · exact complete_B hH hik h1 h2

omit [DecidableEq V] [Fintype V] in
/-- Every component of the union of two side sets meets the corresponding unions of `A` and `B`. -/
private theorem component_meets_union (hH : IsHyperprism G A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    {j k : Fin 3} {D : Set V}
    (hD : IsComponent G (sideSet G A B C j ∪ sideSet G A B C k) D) :
    (D ∩ (A j ∪ A k)).Nonempty ∧ (D ∩ (B j ∪ B k)).Nonempty := by
  obtain ⟨v, hvD⟩ := nonempty_of_isComponent G
    ⟨(sideSet_nonempty hH j).choose, Or.inl (sideSet_nonempty hH j).choose_spec⟩ hD
  rcases hD.1 hvD with hvj | hvk
  · obtain ⟨⟨x, hxD, hxA⟩, ⟨y, hyD, hyB⟩⟩ :=
      component_meets hH hne hD Set.subset_union_left hvD hvj
    exact ⟨⟨x, hxD, Or.inl hxA⟩, ⟨y, hyD, Or.inl hyB⟩⟩
  · obtain ⟨⟨x, hxD, hxA⟩, ⟨y, hyD, hyB⟩⟩ :=
      component_meets hH hne hD Set.subset_union_right hvD hvk
    exact ⟨⟨x, hxD, Or.inr hxA⟩, ⟨y, hyD, Or.inr hyB⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- If a side set is not a single path between singleton sets `A i` and `B i`, then `G` admits a
proper 2-join. -/
private theorem admitsProper2Join_of_not_degenerate [Finite V] (hH : IsHyperprism G A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    (hloc : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F →
      ∃ i : Fin 3, attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hnd : ¬ ∃ (x y : V) (p : List V), A i = {x} ∧ B i = {y} ∧
      IsPathFrom G p x y ∧ {z : V | z ∈ p} = sideSet G A B C i) :
    AdmitsProper2Join G := by
  have ⟨hNe, hDisjAB, _, _, hDisjA, _⟩ := hH
  have hcover := sideSet_cover_split hloc hij hik hjk
  have hdisj : Disjoint (sideSet G A B C i) (sideSet G A B C j ∪ sideSet G A B C k) := by
    refine Set.disjoint_left.mpr ?_
    rintro v hv (h | h)
    · exact notMem_sideSet hH hne hij hv h
    · exact notMem_sideSet hH hne hik hv h
  obtain ⟨aj, hajA⟩ := (hNe j).1
  obtain ⟨ak, hakA⟩ := (hNe k).1
  obtain ⟨bj, hbjB⟩ := (hNe j).2.1
  refine ⟨sideSet G A B C i, sideSet G A B C j ∪ sideSet G A B C k, hcover, hdisj,
    A i, B i, A j ∪ A k, B j ∪ B k,
    fun z hz => S_subset_sideSet i (Or.inl (Or.inl hz)),
    fun z hz => S_subset_sideSet i (Or.inl (Or.inr hz)), ?_, ?_,
    (hNe i).1, (hNe i).2.1, ⟨aj, Or.inl hajA⟩, ⟨bj, Or.inl hbjB⟩, hDisjAB i i, ?_,
    fun u hu v hv => adj_sideSet_union_iff hH hne hij hik hu hv, ?_,
    fun _ hD => component_meets_union hH hne hD, ?_, ?_⟩
  · rintro z (hz | hz)
    · exact Or.inl (S_subset_sideSet j (Or.inl (Or.inl hz)))
    · exact Or.inr (S_subset_sideSet k (Or.inl (Or.inl hz)))
  · rintro z (hz | hz)
    · exact Or.inl (S_subset_sideSet j (Or.inl (Or.inr hz)))
    · exact Or.inr (S_subset_sideSet k (Or.inl (Or.inr hz)))
  · refine Set.disjoint_left.mpr ?_
    rintro z (hz | hz) (hz' | hz') <;> exact dl (hDisjAB _ _) hz hz'
  · intro D hD
    obtain ⟨v, hvD⟩ := nonempty_of_isComponent G (sideSet_nonempty hH i) hD
    exact component_meets hH hne hD (subset_refl _) hvD (hD.1 hvD)
  · intro x y hx hy p hp hpset
    exact absurd ⟨x, y, p, hx, hy, hp, hpset⟩ hnd
  · intro x y hx _ p _ _
    exfalso
    have h1 : aj = x := by
      have hm : aj ∈ A j ∪ A k := Or.inl hajA
      rw [hx] at hm; exact hm
    have h2 : ak = x := by
      have hm : ak ∈ A j ∪ A k := Or.inr hakA
      rw [hx] at hm; exact hm
    exact dl (hDisjA j k hjk) hajA (by rw [h1, ← h2]; exact hakA)

/-! ### Local attachments outcome -/

omit [Fintype V] [DecidableEq V] in
/-- Let `G` be Berge with a hyperprism such that every nonempty component outside it has an
attachment, and all its attachments lie in one strip. Then either `G` is an even prism with nine
vertices, or `G` admits a proper 2-join, or `G` admits a balanced skew partition. -/
theorem evenPrismOutcome_of_local_attachments [Finite V] (hG : IsBerge G) (hH : IsHyperprism G
    A B C)
    (hne : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      (attachments G F (hyperVerts A B C)).Nonempty)
    (hloc : ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F →
      ∃ i : Fin 3, attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i) :
    ((∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃ ∧
        {v : V | v ∈ R₁} ∪ {v : V | v ∈ R₂} ∪ {v : V | v ∈ R₃} = Set.univ) ∧
      Nat.card V = 9) ∨
    AdmitsProper2Join G ∨ AdmitsBalancedSkewPartition G := by
  by_cases hall : ∀ l : Fin 3, ∃ (x y : V) (p : List V), A l = {x} ∧ B l = {y} ∧
      IsPathFrom G p x y ∧ {z : V | z ∈ p} = sideSet G A B C l
  · -- Each side set is a path between singleton sets, so `G` is an even prism.
    choose a b P hA hB hP hX using hall
    have hSP : ∀ l : Fin 3, A l ∪ B l ∪ C l ⊆ {v : V | v ∈ P l} := by
      intro l
      rw [hX l]
      exact S_subset_sideSet l
    have hout : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, ∀ v ∈ P m, G.Adj u v →
        u ∈ A l ∪ B l ∪ C l ∧ v ∈ A m ∪ B m ∪ C m := by
      intro l m hlm u hu v hv hadj
      have hu' : u ∈ sideSet G A B C l := by rw [← hX l]; exact hu
      have hv' : v ∈ sideSet G A B C m := by rw [← hX m]; exact hv
      rcases sideSet_cross hH hne hlm hu' hv' hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl h2)⟩
      · exact ⟨Or.inl (Or.inr h1), Or.inl (Or.inr h2)⟩
    have hcov : {v : V | v ∈ P 0} ∪ {v : V | v ∈ P 1} ∪ {v : V | v ∈ P 2} = Set.univ := by
      rw [hX 0, hX 1, hX 2]
      exact sideSet_cover hloc
    rcases nine_vertices_or_proper2Join_of_paths hG hH a b hA hB P hP hSP hout hcov with
      h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · -- Otherwise some side set is non-degenerate and yields a proper 2-join.
    obtain ⟨i, hi⟩ := not_forall.mp hall
    obtain ⟨j, k, hij, hik, hjk⟩ := fin3_other i
    exact Or.inr (Or.inl
      (admitsProper2Join_of_not_degenerate hH hne hloc hij hik hjk hi))

end PaperLib.PerfectGraph
