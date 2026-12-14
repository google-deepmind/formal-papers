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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SidePairAB
import Mathlib.Tactic.TypeStar

/-!
# A proper 2-join from a cube with no major vertex

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`. Vertices outside the cube are minor or
major for it. This file shows that if there are no major vertices, and no component of the minor
vertices has all its attachments in `A ∪ C` or all in `B ∪ D`, then `G` admits a proper 2-join.

## Main results

* `cube_admitsProper2Join_of_no_major`: the proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Bookkeeping -/

/-- A singleton is connected. -/
private theorem connectedSet_singleton (G : SimpleGraph V) (v : V) :
    ConnectedSet G ({v} : Set V) := by
  intro a b
  exact (Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a)

/-- A nontrivial set `A` vacuously satisfies the singleton-path condition of a proper 2-join. -/
private theorem pathCond_of_nontrivial (G : SimpleGraph V) (X A Bb : Set V) (h : A.Nontrivial) :
    ∀ a b : V, A = {a} → Bb = {b} → ∀ p : List V, IsPathFrom G p a b →
      {v : V | v ∈ p} = X → Odd (pathLength p) ∧ 3 ≤ pathLength p := by
  intro a b hA hB p hp hpX
  exfalso
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rw [hA] at hx hy
  exact hxy ((hx : x = a).trans (hy : y = a).symm)

/-- **A component swallows any connected subset of the ambient set that meets it.**  So if every
vertex of `X` lies in a connected subset of `X` meeting `A`, then every component of `X` meets
`A`.  (`IsComponent` allows the empty set in general; here `A.Nonempty` rules it out.) -/
private theorem meet_of_link {G : SimpleGraph V} {X A : Set V}
    (hAX : A ⊆ X) (hAne : A.Nonempty)
    (hlink : ∀ v ∈ X, ∃ S : Set V, S ⊆ X ∧ ConnectedSet G S ∧ v ∈ S ∧ (S ∩ A).Nonempty)
    {Cc : Set V} (hC : IsComponent G X Cc) : (Cc ∩ A).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hCne : Cc.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsing := hC.2.2 ({a₀} : Set V) (Set.empty_subset _)
      (Set.singleton_subset_iff.mpr (hAX ha₀)) (connectedSet_singleton G a₀)
    exact absurd (hsing ▸ (rfl : a₀ ∈ ({a₀} : Set V))) (Set.notMem_empty a₀)
  obtain ⟨v, hv⟩ := hCne
  obtain ⟨S, hSX, hScon, hvS, hSA⟩ := hlink v (hC.1 hv)
  have hun : ConnectedSet G (Cc ∪ S) :=
    connectedSet_union hC.2.1 hScon (Or.inl ⟨v, hv, hvS⟩)
  have heq : Cc ∪ S = Cc :=
    hC.2.2 (Cc ∪ S) Set.subset_union_left (Set.union_subset hC.1 hSX) hun
  obtain ⟨x, hxS, hxA⟩ := hSA
  have hxC : x ∈ Cc := by rw [← heq]; exact Or.inr hxS
  exact ⟨x, hxC, hxA⟩

/-! ### The general construction -/

/-- Build a proper 2-join when every vertex of each side lies in a connected subset meeting both
attachment sets of that side. -/
private theorem admitsProper2Join_of_links {G : SimpleGraph V} {X₁ X₂ A₁ B₁ A₂ B₂ : Set V}
    (hcover : X₁ ∪ X₂ = Set.univ) (hdisj : Disjoint X₁ X₂)
    (hA₁X : A₁ ⊆ X₁) (hB₁X : B₁ ⊆ X₁) (hA₂X : A₂ ⊆ X₂) (hB₂X : B₂ ⊆ X₂)
    (hA₁ne : A₁.Nonempty) (hB₁ne : B₁.Nonempty) (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (hdA₁B₁ : Disjoint A₁ B₁) (hdA₂B₂ : Disjoint A₂ B₂)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂, G.Adj u v ↔ ((u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂)))
    (hlink₁ : ∀ v ∈ X₁, ∃ S : Set V, S ⊆ X₁ ∧ ConnectedSet G S ∧ v ∈ S ∧
      (S ∩ A₁).Nonempty ∧ (S ∩ B₁).Nonempty)
    (hlink₂ : ∀ v ∈ X₂, ∃ S : Set V, S ⊆ X₂ ∧ ConnectedSet G S ∧ v ∈ S ∧
      (S ∩ A₂).Nonempty ∧ (S ∩ B₂).Nonempty)
    (hpath₁ : ∀ a b : V, A₁ = {a} → B₁ = {b} → ∀ p : List V, IsPathFrom G p a b →
      {v : V | v ∈ p} = X₁ → Odd (pathLength p) ∧ 3 ≤ pathLength p)
    (hpath₂ : ∀ a b : V, A₂ = {a} → B₂ = {b} → ∀ p : List V, IsPathFrom G p a b →
      {v : V | v ∈ p} = X₂ → Odd (pathLength p) ∧ 3 ≤ pathLength p) :
    AdmitsProper2Join G := by
  have h3₁ : ∀ Cc : Set V, IsComponent G X₁ Cc → (Cc ∩ A₁).Nonempty ∧ (Cc ∩ B₁).Nonempty := by
    intro Cc hC
    constructor
    · refine meet_of_link hA₁X hA₁ne (fun v hv => ?_) hC
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := hlink₁ v hv
      exact ⟨S, h1, h2, h3, h4⟩
    · refine meet_of_link hB₁X hB₁ne (fun v hv => ?_) hC
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := hlink₁ v hv
      exact ⟨S, h1, h2, h3, h5⟩
  have h3₂ : ∀ Cc : Set V, IsComponent G X₂ Cc → (Cc ∩ A₂).Nonempty ∧ (Cc ∩ B₂).Nonempty := by
    intro Cc hC
    constructor
    · refine meet_of_link hA₂X hA₂ne (fun v hv => ?_) hC
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := hlink₂ v hv
      exact ⟨S, h1, h2, h3, h4⟩
    · refine meet_of_link hB₂X hB₂ne (fun v hv => ?_) hC
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := hlink₂ v hv
      exact ⟨S, h1, h2, h3, h5⟩
  exact ⟨X₁, X₂, hcover, hdisj, A₁, B₁, A₂, B₂, hA₁X, hB₁X, hA₂X, hB₂X,
    hA₁ne, hB₁ne, hA₂ne, hB₂ne, hdA₁B₁, hdA₂B₂, hcross, h3₁, h3₂, hpath₁, hpath₂⟩

/-! ### Squares as a source of cross edges -/

/-- The `(1,3)` diagonal of a square is a non-edge (`not_adj_of_isSquare` is the `(0,2)` one). -/
private theorem square_diag {G : SimpleGraph V} {A B : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G A B a₁ b₁ b₂ a₂) : ¬ G.Adj b₁ a₂ := by
  obtain ⟨hhole, -, -, -, -⟩ := h
  simpa using hhole.adj_iff (i := 1) (j := 3) (by simp) (by simp)

/-- Every vertex of `A` has a neighbour in `B` when `(A, B)` is square-connected. -/
private theorem exists_adj_right' {G : SimpleGraph V} {A B : Set V} (h : SquareConnected G A B)
    {a : V} (ha : a ∈ A) : ∃ b ∈ B, G.Adj a b := by
  obtain ⟨⟨hAnt, -⟩, h1, -⟩ := h
  obtain ⟨a', ha', hne⟩ := hAnt.exists_ne a
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hm1, -⟩ :=
    h1 {a} (A \ {a}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr ha))
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) ⟨a, rfl⟩ ⟨a', ha', hne⟩
  obtain ⟨-, -, -, hb₁, -⟩ := id hsq
  have hm : a₁ = a := hm1
  exact ⟨b₁, hb₁, hm ▸ adj_of_isSquare hsq⟩

/-- Every vertex of `B` has a neighbour in `A` when `(A, B)` is square-connected. -/
private theorem exists_adj_left' {G : SimpleGraph V} {A B : Set V} (h : SquareConnected G A B)
    {b : V} (hb : b ∈ B) : ∃ a ∈ A, G.Adj b a := by
  obtain ⟨⟨-, hBnt⟩, -, h2⟩ := h
  obtain ⟨b', hb', hne⟩ := hBnt.exists_ne b
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hm1, -⟩ :=
    h2 {b} (B \ {b}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hb))
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) ⟨b, rfl⟩ ⟨b', hb', hne⟩
  obtain ⟨-, ha₁, -, -, -⟩ := id hsq
  have hm : b₁ = b := hm1
  exact ⟨a₁, ha₁, hm ▸ (adj_of_isSquare hsq).symm⟩

/-- Every vertex of `C` has a `G`-neighbour in `D` when `(C, D)` is antisquare-connected. -/
private theorem exists_adj_right_of_antisquare {G : SimpleGraph V} {C D : Set V}
    (hdisj : Disjoint C D) (h : AntisquareConnected G C D)
    {c : V} (hc : c ∈ C) : ∃ d ∈ D, G.Adj c d := by
  obtain ⟨⟨hCnt, -⟩, h1, -⟩ := h
  obtain ⟨c', hc', hne⟩ := hCnt.exists_ne c
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hm1, -⟩ :=
    h1 {c} (C \ {c}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hc))
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) ⟨c, rfl⟩ ⟨c', hc', hne⟩
  obtain ⟨-, -, -, -, hb₂⟩ := id hsq
  have hm : a₁ = c := hm1
  have hnc : ¬ Gᶜ.Adj a₁ b₂ := not_adj_of_isSquare hsq
  have hane : a₁ ≠ b₂ := fun he => Set.disjoint_left.mp hdisj hc ((hm ▸ he) ▸ hb₂)
  refine ⟨b₂, hb₂, ?_⟩
  rw [← hm]
  by_contra hg
  exact hnc ⟨hane, hg⟩

/-- Every vertex of `D` has a `G`-neighbour in `C` when `(C, D)` is antisquare-connected. -/
private theorem exists_adj_left_of_antisquare {G : SimpleGraph V} {C D : Set V}
    (hdisj : Disjoint C D) (h : AntisquareConnected G C D)
    {d : V} (hd : d ∈ D) : ∃ c ∈ C, G.Adj d c := by
  obtain ⟨⟨-, hDnt⟩, -, h2⟩ := h
  obtain ⟨d', hd', hne⟩ := hDnt.exists_ne d
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hm1, -⟩ :=
    h2 {d} (D \ {d}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hd))
      (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx) ⟨d, rfl⟩ ⟨d', hd', hne⟩
  obtain ⟨-, -, ha₂, -, -⟩ := id hsq
  have hm : b₁ = d := hm1
  have hnc : ¬ Gᶜ.Adj b₁ a₂ := square_diag hsq
  have hane : b₁ ≠ a₂ := fun he => Set.disjoint_left.mp hdisj ((hm ▸ he) ▸ ha₂) hd
  refine ⟨a₂, ha₂, ?_⟩
  rw [← hm]
  by_contra hg
  exact hnc ⟨hane, hg⟩

/-! ### A proper 2-join when no major vertices exist -/

/-- Every vertex of a side `(S ∪ T)` plus its attached components lies in a connected subset meeting
both `S` and `T`. -/
private theorem link_of_pair_and_components {G : SimpleGraph V} {S T X F : Set V}
    (hSX : S ⊆ X) (hTX : T ⊆ X)
    (hXeq : ∀ v ∈ X, v ∈ S ∪ T ∨ ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧ P ⊆ X ∧
      (∃ s ∈ attachments G P (S ∪ T), s ∈ S) ∧ (∃ t ∈ attachments G P (S ∪ T), t ∈ T))
    (hSadj : ∀ s ∈ S, ∃ t ∈ T, G.Adj s t) (hTadj : ∀ t ∈ T, ∃ s ∈ S, G.Adj t s) :
    ∀ v ∈ X, ∃ W : Set V, W ⊆ X ∧ ConnectedSet G W ∧ v ∈ W ∧
      (W ∩ S).Nonempty ∧ (W ∩ T).Nonempty := by
  intro v hv
  rcases hXeq v hv with (hvS | hvT) | ⟨P, hP, hvP, hPX, ⟨s, ⟨-, fs, hfsP, hadjs⟩, hsS⟩,
      ⟨t, ⟨-, ft, hftP, hadjt⟩, htT⟩⟩
  · obtain ⟨t, htT, hadj⟩ := hSadj v hvS
    exact ⟨{v} ∪ {t}, Set.union_subset (Set.singleton_subset_iff.mpr (hSX hvS))
      (Set.singleton_subset_iff.mpr (hTX htT)),
      connectedSet_union_singleton (connectedSet_singleton G v) ⟨v, rfl, hadj.symm⟩,
      Or.inl rfl, ⟨v, Or.inl rfl, hvS⟩, ⟨t, Or.inr rfl, htT⟩⟩
  · obtain ⟨s, hsS, hadj⟩ := hTadj v hvT
    exact ⟨{v} ∪ {s}, Set.union_subset (Set.singleton_subset_iff.mpr (hTX hvT))
      (Set.singleton_subset_iff.mpr (hSX hsS)),
      connectedSet_union_singleton (connectedSet_singleton G v) ⟨v, rfl, hadj.symm⟩,
      Or.inl rfl, ⟨s, Or.inr rfl, hsS⟩, ⟨v, Or.inl rfl, hvT⟩⟩
  · exact ⟨(P ∪ {s}) ∪ {t},
      Set.union_subset (Set.union_subset hPX (Set.singleton_subset_iff.mpr (hSX hsS)))
        (Set.singleton_subset_iff.mpr (hTX htT)),
      connectedSet_union_singleton (connectedSet_union_singleton hP.2.1 ⟨fs, hfsP, hadjs⟩)
        ⟨ft, Or.inl hftP, hadjt⟩,
      Or.inl (Or.inl hvP), ⟨s, Or.inl (Or.inr rfl), hsS⟩, ⟨t, Or.inr rfl, htT⟩⟩

/-- Crossing edges between the `A ∪ B` side and the `C ∪ D` side of the cube partition are exactly
the pairs in `A × C` and `B × D`. -/
private theorem cross_adj_cube_sides {G : SimpleGraph V} {A B C D F : Set V}
    (hcube : IsCube G A B C D)
    (h142 : ∀ P, IsComponent G F P → P.Nonempty →
      attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨ attachments G P (A ∪ B ∪ C ∪ D) ⊆ C ∪ D) :
    let X₁ : Set V := (A ∪ B) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
      attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B}
    let X₂ : Set V := (C ∪ D) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
      ¬ (attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B)}
    ∀ u ∈ X₁, ∀ v ∈ X₂, G.Adj u v ↔ ((u ∈ A ∧ v ∈ C) ∨ (u ∈ B ∧ v ∈ D)) := by
  obtain ⟨⟨⟨-, dAC, dAD, dBC, dBD, -⟩, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -⟩ := hcube
  intro X₁ X₂ u hu v hv
  constructor
  · intro hadj
    rcases hu with hu | ⟨P, hP, huP, hsubP⟩
    · rcases hv with hv | ⟨Q, hQ, hvQ, hnsubQ⟩
      · rcases hu with hu | hu <;> rcases hv with hv | hv
        exacts [Or.inl ⟨hu, hv⟩, absurd hadj (aAD hu hv),
          absurd hadj (aBC hu hv), Or.inr ⟨hu, hv⟩]
      · exfalso
        have hatt : u ∈ attachments G Q (A ∪ B ∪ C ∪ D) := ⟨Or.inl (Or.inl hu), v, hvQ, hadj⟩
        rcases h142 Q hQ ⟨v, hvQ⟩ with h | h
        · exact hnsubQ h
        · rcases h hatt with h' | h' <;> rcases hu with hu | hu
          exacts [Set.disjoint_left.mp dAC hu h', Set.disjoint_left.mp dBC hu h',
            Set.disjoint_left.mp dAD hu h', Set.disjoint_left.mp dBD hu h']
    · rcases hv with hv | ⟨Q, hQ, hvQ, hnsubQ⟩
      · exfalso
        have hvK : v ∈ A ∪ B ∪ C ∪ D := hv.elim (fun h => Or.inl (Or.inr h)) Or.inr
        rcases hsubP ⟨hvK, u, huP, hadj.symm⟩ with h' | h' <;> rcases hv with hv | hv
        exacts [Set.disjoint_left.mp dAC h' hv, Set.disjoint_left.mp dAD h' hv,
          Set.disjoint_left.mp dBC h' hv, Set.disjoint_left.mp dBD h' hv]
      · exact (anticomplete_of_isComponent G hP hQ (fun he => hnsubQ (he ▸ hsubP))
          huP hvQ hadj).elim
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    exacts [cAC hu hv, cBD hu hv]

/-- Let `G` be in `F₅` and `(A, B, C, D)` a maximal cube. Suppose no vertex is major for the cube,
and no nonempty component of the minor vertices has all its attachments in `A ∪ C` or all in `B ∪
D`. Then `G` admits a proper 2-join. -/
theorem cube_admitsProper2Join_of_no_major [Finite V] {G : SimpleGraph V}
    {A B C D F Y : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v})
    (hYdef : Y = {v : V | MajorForCube G A B C D v})
    (hYempty : Y = ∅)
    (hnot_one_side : ∀ F₁ : Set V, IsComponent G F F₁ → F₁.Nonempty →
        ¬ (attachments G F₁ (A ∪ B ∪ C ∪ D) ⊆ A ∪ C) ∧
        ¬ (attachments G F₁ (A ∪ B ∪ C ∪ D) ⊆ B ∪ D)) :
    AdmitsProper2Join G := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, hAne, hBne, hCne, hDne⟩,
    -, hsqAB, hsqCD⟩ := hcube.1
  let X₁ : Set V := (A ∪ B) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
    attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B}
  let X₂ : Set V := (C ∪ D) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
    ¬ (attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B)}
  have hFmin : ∀ v ∈ F, MinorForCube G A B C D v := by
    intro v hv; rw [hFdef] at hv; exact hv
  have hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hFmin v hv).1
  have hAX₁ : A ⊆ X₁ := fun _ hx => Or.inl (Or.inl hx)
  have hBX₁ : B ⊆ X₁ := fun _ hx => Or.inl (Or.inr hx)
  have hCX₂ : C ⊆ X₂ := fun _ hx => Or.inl (Or.inl hx)
  have hDX₂ : D ⊆ X₂ := fun _ hx => Or.inl (Or.inr hx)
  have hPX₁ : ∀ P, IsComponent G F P → attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B → P ⊆ X₁ :=
    fun P hP hsub _ hx => Or.inr ⟨P, hP, hx, hsub⟩
  have hPX₂ : ∀ P, IsComponent G F P → ¬ (attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B) → P ⊆ X₂ :=
    fun P hP hsub _ hx => Or.inr ⟨P, hP, hx, hsub⟩
  have h142 : ∀ P, IsComponent G F P → P.Nonempty →
      (attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨ attachments G P (A ∪ B ∪ C ∪ D) ⊆ C ∪ D) := by
    intro P hP hPne
    have h := attachments_two_sides_and_complete_of_minor G hG A B C D hcube P
      (fun v hv => hFK v (hP.1 hv)) hP.2.1 (fun v hv => hFmin v (hP.1 hv))
      (attachments G P (A ∪ B ∪ C ∪ D)) rfl
    rcases h.1 with h1 | h1 | h1 | h1
    exacts [Or.inl h1, Or.inr h1, absurd h1 (hnot_one_side P hP hPne).1,
      absurd h1 (hnot_one_side P hP hPne).2]
  have hcover : X₁ ∪ X₂ = Set.univ := Set.eq_univ_of_forall fun v => by
    by_cases hvK : v ∈ A ∪ B ∪ C ∪ D
    · rcases hvK with ((hv | hv) | hv) | hv
      exacts [Or.inl (hAX₁ hv), Or.inl (hBX₁ hv), Or.inr (hCX₂ hv), Or.inr (hDX₂ hv)]
    · have hvF : v ∈ F := by
        rcases minor_or_major G hG hcube hvK with h | h
        · exact hFdef.symm ▸ h
        · exact (Set.notMem_empty v (hYempty ▸ (hYdef.symm ▸ h))).elim
      obtain ⟨P, hP, hvP⟩ := exists_isComponent_mem G F hvF
      by_cases hsub : attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B
      · exact Or.inl (hPX₁ P hP hsub hvP)
      · exact Or.inr (hPX₂ P hP hsub hvP)
  have hdisjX : Disjoint X₁ X₂ := Set.disjoint_left.mpr <| by
    rintro x ((h1 | h1) | ⟨P, hP, hxP, hsub⟩) ((h2 | h2) | ⟨Q, hQ, hxQ, hnsub⟩)
    · exact Set.disjoint_left.mp dAC h1 h2
    · exact Set.disjoint_left.mp dAD h1 h2
    · exact hFK x (hQ.1 hxQ) (Or.inl (Or.inl (Or.inl h1)))
    · exact Set.disjoint_left.mp dBC h1 h2
    · exact Set.disjoint_left.mp dBD h1 h2
    · exact hFK x (hQ.1 hxQ) (Or.inl (Or.inl (Or.inr h1)))
    · exact hFK x (hP.1 hxP) (Or.inl (Or.inr h2))
    · exact hFK x (hP.1 hxP) (Or.inr h2)
    · have hPQ : P = Q := by_contra fun hne =>
        Set.disjoint_left.mp (disjoint_of_isComponent G hP hQ hne) hxP hxQ
      exact hnsub (hPQ ▸ hsub)
  have hlink₁ := link_of_pair_and_components hAX₁ hBX₁ (fun v hv => by
    rcases hv with h | ⟨P, hP, hvP, hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨P, hP, hvP, hPX₁ P hP hsub, ?_, ?_⟩
      · by_contra hcon; push Not at hcon
        exact (hnot_one_side P hP ⟨v, hvP⟩).2 fun w hw =>
          (hsub hw).elim (fun hA => absurd hA (hcon w ⟨Or.inl hA, hw.2⟩)) Or.inl
      · by_contra hcon; push Not at hcon
        exact (hnot_one_side P hP ⟨v, hvP⟩).1 fun w hw =>
          (hsub hw).elim Or.inl (fun hB => absurd hB (hcon w ⟨Or.inr hB, hw.2⟩)))
    (fun _ ha => exists_adj_right' hsqAB ha) (fun _ hb => exists_adj_left' hsqAB hb)
  have hlink₂ := link_of_pair_and_components hCX₂ hDX₂ (fun v hv => by
    rcases hv with h | ⟨P, hP, hvP, hnsub⟩
    · exact Or.inl h
    · have hsub : attachments G P (A ∪ B ∪ C ∪ D) ⊆ C ∪ D :=
        (h142 P hP ⟨v, hvP⟩).resolve_left hnsub
      refine Or.inr ⟨P, hP, hvP, hPX₂ P hP hnsub, ?_, ?_⟩
      · by_contra hcon; push Not at hcon
        exact (hnot_one_side P hP ⟨v, hvP⟩).2 fun w hw =>
          (hsub hw).elim (fun hC => absurd hC (hcon w ⟨Or.inl hC, hw.2⟩)) Or.inr
      · by_contra hcon; push Not at hcon
        exact (hnot_one_side P hP ⟨v, hvP⟩).1 fun w hw =>
          (hsub hw).elim Or.inr (fun hD => absurd hD (hcon w ⟨Or.inr hD, hw.2⟩)))
    (fun _ hc => exists_adj_right_of_antisquare dCD hsqCD hc)
    (fun _ hd => exists_adj_left_of_antisquare dCD hsqCD hd)
  exact admitsProper2Join_of_links hcover hdisjX hAX₁ hBX₁ hCX₂ hDX₂ hAne hBne hCne hDne
    dAB dCD (cross_adj_cube_sides hcube.1 h142) hlink₁ hlink₂
    (pathCond_of_nontrivial G X₁ A B hsqAB.1.1) (pathCond_of_nontrivial G X₂ C D hsqCD.1.1)

end PaperLib.PerfectGraph
