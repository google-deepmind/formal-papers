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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AnticompleteComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.NoAnticomponentAD
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.NoComponentAC
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SidePairAB
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# Major vertices complete to `C ∪ D`

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
This file treats the state where `Y` is nonempty and complete to `C ∪ D`, and every component of `F`
has its attachments in `A ∪ B`. It builds a skew partition from an anticomponent of `Y` and shows
that it is loose, which gives a balanced skew partition and a contradiction.

## Main results

* `false_of_majors_complete_cd`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-! ### The closing step: a balanced skew partition -/

private theorem loose_of_no_neighbour_in_L [Finite V]
    (hG : IsBerge G) (X Y L R : Set V)
    (hcover : X ∪ Y ∪ L ∪ R = Set.univ)
    (hXY : Disjoint X Y) (hXL : Disjoint X L) (hXR : Disjoint X R)
    (hYL : Disjoint Y L) (hYR : Disjoint Y R) (hLR : Disjoint L R)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hLne : L.Nonempty) (hRne : R.Nonempty)
    (hnoedge : G.IsAntiCompleteBetween L R) (hcomplete : G.IsCompleteBetween X Y)
    (v : V) (hv : v ∈ X ∪ Y) (hvL : VertexAnticomplete G v L) :
    AdmitsBalancedSkewPartition G := by
  classical
  have hantiCompl : Gᶜ.IsAntiCompleteBetween X Y := by
    intro x hx y hy hxy
    exact hxy.2 (hcomplete hx hy)
  obtain ⟨hAnconn, A_L, A_R, hALcomp, hALsub, hARcomp, hARsub⟩ :=
    not_connectedSet_union_and_components_of_anticomplete
      G L R hLR hLne hRne hnoedge
  obtain ⟨hBnconn, B_X, B_Y, hBXcomp, hBXsub, hBYcomp, hBYsub⟩ :=
    not_connectedSet_union_and_components_of_anticomplete
      Gᶜ X Y hXY hXne hYne hantiCompl
  have hcoverAB : (L ∪ R) ∪ (X ∪ Y) = Set.univ := by
    simpa only [Set.union_assoc, Set.union_left_comm, Set.union_comm] using hcover
  have hdisjAB : Disjoint (L ∪ R) (X ∪ Y) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    rcases hzA with hzL | hzR <;> rcases hzB with hzX | hzY
    · exact Set.disjoint_left.1 hXL hzX hzL
    · exact Set.disjoint_left.1 hYL hzY hzL
    · exact Set.disjoint_left.1 hXR hzX hzR
    · exact Set.disjoint_left.1 hYR hzY hzR
  have hAB : IsSkewPartition G (L ∪ R) (X ∪ Y) := by
    refine ⟨hcoverAB, hdisjAB, hAnconn, ?_⟩
    simpa only [AnticonnectedSet] using hBnconn
  exact balancedSkewPartition_of_loose G hG
    ⟨L ∪ R, X ∪ Y, hAB, Or.inl ⟨v, hv, A_L, hALcomp, fun a ha => hvL a (hALsub ha)⟩⟩

/-! ### The parts of the skew partition -/

/-- Let `Y₁` be an anticomponent of a set `Y` of major vertices of a maximal cube `(A, B, C, D)`. If
`a ∈ A` and `b ∈ B` both have a nonneighbour in `Y₁`, then `a` and `b` are not adjacent. In `Gᶜ`
the vertices of `Y₁` are minor for the cube `(D, C, A, B)`, so their attachments lie in two sides
and are complete across. -/
private theorem not_adj_of_not_vertexComplete [Finite V] {A B C D Y Y₁ : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hYmaj : ∀ v ∈ Y, MajorForCube G A B C D v) (hY₁ : IsAnticomponent G Y Y₁)
    {a b : V} (haA : a ∈ A) (ha : ¬ VertexComplete G a Y₁) (hbB : b ∈ B)
    (hb : ¬ VertexComplete G b Y₁) : ¬ G.Adj a b := by
  intro hadj
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hYmaj v hv).1
  have hG' : InF5 Gᶜ := inF5_compl.mpr hG
  have hcube' : MaximalCube Gᶜ D C A B := maximalCube_compl hcube
  have hKeq : D ∪ C ∪ A ∪ B = A ∪ B ∪ C ∪ D := by
    ext u; simp only [Set.mem_union]; tauto
  have hY₁sub : Y₁ ⊆ (D ∪ C ∪ A ∪ B)ᶜ := by
    intro y hy hmem
    rw [hKeq] at hmem
    exact hYK y (hY₁.1 hy) hmem
  have hY₁minor : ∀ y ∈ Y₁, MinorForCube Gᶜ D C A B y :=
    fun y hy => minorForCube_compl hcube.1 (hYmaj y (hY₁.1 hy))
  have h142 := attachments_two_sides_and_complete_of_minor Gᶜ hG' D C A B hcube' Y₁
    hY₁sub hY₁.2.1 hY₁minor (attachments Gᶜ Y₁ (D ∪ C ∪ A ∪ B)) rfl
  -- a vertex of the cube with a nonneighbour in `Y₁` is an attachment of `Y₁` in `Gᶜ`
  have hattw : ∀ w : V, w ∈ A ∪ B ∪ C ∪ D → ¬ VertexComplete G w Y₁ →
      w ∈ attachments Gᶜ Y₁ (D ∪ C ∪ A ∪ B) := by
    intro w hwK hw
    obtain ⟨y, hy, hny⟩ : ∃ y ∈ Y₁, ¬ G.Adj w y := by
      by_contra hcon
      push Not at hcon
      exact hw hcon
    refine ⟨by rw [hKeq]; exact hwK, y, hy, ?_⟩
    exact ⟨fun he => hYK y (hY₁.1 hy) (he ▸ hwK), hny⟩
  have haA' := hattw a (Or.inl (Or.inl (Or.inl haA))) ha
  have hbB' := hattw b (Or.inl (Or.inl (Or.inr hbB))) hb
  exact (h142.2 ⟨haA', Or.inr haA⟩ ⟨hbB', Or.inr hbB⟩).2 hadj

/-- The four sets `L`, `M`, `X ∪ (Y \ Y₁)` and `Y₁` built in `false_of_majors_complete_cd` are
pairwise disjoint. Here `L` is `A \ X` together with the components of `F` that satisfy `Q`, and `M`
is `B \ X` together with the other components of `F`. -/
private theorem disjoint_parts {A B C D F Y Y₁ Xs L M XY : Set V}
    (Q : Set V → Prop) (hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D)
    (hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D) (hFY : ∀ v : V, v ∈ F → v ∈ Y → False)
    (hY₁Y : Y₁ ⊆ Y) (hXK : ∀ v ∈ Xs, v ∈ A ∪ B ∪ C ∪ D) (dAB : Disjoint A B)
    (hL : L = (A \ Xs) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧ Q P})
    (hM : M = (B \ Xs) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧ ¬ Q P})
    (hXY : XY = Xs ∪ (Y \ Y₁)) :
    Disjoint XY Y₁ ∧ Disjoint XY L ∧ Disjoint XY M ∧ Disjoint Y₁ L ∧ Disjoint Y₁ M ∧
      Disjoint L M := by
  subst hL hM hXY
  refine ⟨Set.disjoint_left.mpr fun x hx hx₁ => ?_, Set.disjoint_left.mpr fun x hx hxL => ?_,
    Set.disjoint_left.mpr fun x hx hxM => ?_, Set.disjoint_left.mpr fun x hx₁ hxL => ?_,
    Set.disjoint_left.mpr fun x hx₁ hxM => ?_, Set.disjoint_left.mpr fun x hxL hxM => ?_⟩
  · rcases hx with hxX | hxY
    · exact hYK x (hY₁Y hx₁) (hXK x hxX)
    · exact hxY.2 hx₁
  · rcases hx with hxX | hxY <;> rcases hxL with hxA | ⟨P, hP, hxP, -⟩
    · exact hxA.2 hxX
    · exact hFK x (hP.1 hxP) (hXK x hxX)
    · exact hYK x hxY.1 (Or.inl (Or.inl (Or.inl hxA.1)))
    · exact hFY x (hP.1 hxP) hxY.1
  · rcases hx with hxX | hxY <;> rcases hxM with hxB | ⟨P, hP, hxP, -⟩
    · exact hxB.2 hxX
    · exact hFK x (hP.1 hxP) (hXK x hxX)
    · exact hYK x hxY.1 (Or.inl (Or.inl (Or.inr hxB.1)))
    · exact hFY x (hP.1 hxP) hxY.1
  · rcases hxL with hxA | ⟨P, hP, hxP, -⟩
    · exact hYK x (hY₁Y hx₁) (Or.inl (Or.inl (Or.inl hxA.1)))
    · exact hFY x (hP.1 hxP) (hY₁Y hx₁)
  · rcases hxM with hxB | ⟨P, hP, hxP, -⟩
    · exact hYK x (hY₁Y hx₁) (Or.inl (Or.inl (Or.inr hxB.1)))
    · exact hFY x (hP.1 hxP) (hY₁Y hx₁)
  · rcases hxL with hxA | ⟨P, hP, hxP, hPQ⟩ <;> rcases hxM with hxB | ⟨P', hP', hxP', hP'Q⟩
    · exact Set.disjoint_left.mp dAB hxA.1 hxB.1
    · exact hFK x (hP'.1 hxP') (Or.inl (Or.inl (Or.inl hxA.1)))
    · exact hFK x (hP.1 hxP) (Or.inl (Or.inl (Or.inr hxB.1)))
    · have hPP' : P = P' := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_of_isComponent G hP hP' hne) hxP hxP'
      exact hP'Q (hPP' ▸ hPQ)

/-- The four sets `L`, `M`, `X ∪ (Y \ Y₁)` and `Y₁` built in `false_of_majors_complete_cd` cover
all vertices: a vertex outside the cube is minor, so in a component of `F`, or major. -/
private theorem cover_parts [Finite V] {A B C D F Y Y₁ Xs L M XY : Set V}
    (Q : Set V → Prop) (hG : InF5 G) (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v})
    (hYdef : Y = {v : V | MajorForCube G A B C D v}) (hCDX : ∀ v ∈ C ∪ D, v ∈ Xs)
    (hL : L = (A \ Xs) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧ Q P})
    (hM : M = (B \ Xs) ∪ {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧ ¬ Q P})
    (hXY : XY = Xs ∪ (Y \ Y₁)) : XY ∪ Y₁ ∪ L ∪ M = Set.univ := by
  subst hL hM hXY
  refine Set.eq_univ_of_forall fun v => ?_
  by_cases hvK : v ∈ A ∪ B ∪ C ∪ D
  · by_cases hvX : v ∈ Xs
    · exact Or.inl (Or.inl (Or.inl (Or.inl hvX)))
    · rcases hvK with ((hv | hv) | hv) | hv
      · exact Or.inl (Or.inr (Or.inl ⟨hv, hvX⟩))
      · exact Or.inr (Or.inl ⟨hv, hvX⟩)
      · exact absurd (hCDX v (Or.inl hv)) hvX
      · exact absurd (hCDX v (Or.inr hv)) hvX
  · rcases minor_or_major G hG hcube hvK with h | h
    · have hvF : v ∈ F := by rw [hFdef]; exact h
      obtain ⟨P, hP, hvP⟩ := exists_isComponent_mem G F hvF
      by_cases hatt : Q P
      · exact Or.inl (Or.inr (Or.inr ⟨P, hP, hvP, hatt⟩))
      · exact Or.inr (Or.inr ⟨P, hP, hvP, hatt⟩)
    · have hvY : v ∈ Y := by rw [hYdef]; exact h
      by_cases hvY₁ : v ∈ Y₁
      · exact Or.inl (Or.inl (Or.inr hvY₁))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hvY, hvY₁⟩)))

/-- An anticomponent `Y₁` of the set `Y` of major vertices, where `Y` is complete to `C ∪ D`, is
neither complete to `A` nor complete to `B`. Otherwise `false_of_anticomponent_complete_ad` applies
to the cube, or to the cube with its pairs of sides swapped. -/
private theorem not_isCompleteBetween_A_and_B [Finite V] {A B C D Y Y₁ : Set V} (hG : InF5 G)
    (hno : ¬ AdmitsBalancedSkewPartition G) (hcube : MaximalCube G A B C D)
    (hYdef : Y = {v : V | MajorForCube G A B C D v}) (hYne : Y.Nonempty)
    (hYCD : G.IsCompleteBetween Y (C ∪ D)) (hY₁ : IsAnticomponent G Y Y₁) :
    ¬ G.IsCompleteBetween Y₁ A ∧ ¬ G.IsCompleteBetween Y₁ B := by
  have hY₁Y : Y₁ ⊆ Y := hY₁.1
  constructor
  · intro hcomp
    refine false_of_anticomponent_complete_ad hG hno hcube hYdef hYne Y₁ hY₁ ?_
    intro y hy z hz
    rcases hz with hz | hz
    · exact hcomp hy hz
    · exact hYCD (hY₁Y hy) (Or.inr hz)
  · intro hcomp
    have hYdef' : Y = {v : V | MajorForCube G B A D C v} := by
      rw [hYdef]
      ext v
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => majorForCube_swap h, fun h => majorForCube_swap h⟩
    refine false_of_anticomponent_complete_ad hG hno (maximalCube_swap_pairs hcube) hYdef' hYne Y₁
        hY₁ ?_
    intro y hy z hz
    rcases hz with hz | hz
    · exact hcomp hy hz
    · exact hYCD (hY₁Y hy) (Or.inl hz)

/-- Let `L` be `A \ Xs` together with the components of `F` that attach to `A \ Xs`, and let `M` be
`B \ Xs` together with the other components of `F`. If there is no edge between `A \ Xs` and
`B \ Xs`, and no component of `F` attaches to both, then there is no edge between `L` and `M`. -/
private theorem isAntiCompleteBetween_parts {A B C D F Xs L M : Set V}
    (hnoedgeAB : ∀ a ∈ A, a ∉ Xs → ∀ b ∈ B, b ∉ Xs → ¬ G.Adj a b)
    (hnoboth : ∀ P : Set V, IsComponent G F P → ∀ a ∈ A, a ∉ Xs → ∀ b ∈ B, b ∉ Xs →
      a ∈ attachments G P (A ∪ B ∪ C ∪ D) → b ∈ attachments G P (A ∪ B ∪ C ∪ D) → False)
    (hL : L = (A \ Xs) ∪
      {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
        ∃ a ∈ A, a ∉ Xs ∧ a ∈ attachments G P (A ∪ B ∪ C ∪ D)})
    (hM : M = (B \ Xs) ∪
      {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
        ¬ ∃ a ∈ A, a ∉ Xs ∧ a ∈ attachments G P (A ∪ B ∪ C ∪ D)}) :
    G.IsAntiCompleteBetween L M := by
  intro x hx y hy hadj
  rw [hL] at hx
  rw [hM] at hy
  rcases hx with hxA | ⟨P, hP, hxP, hPatt⟩
  · rcases hy with hyB | ⟨Q, hQ, hyQ, hQatt⟩
    · exact hnoedgeAB x hxA.1 hxA.2 y hyB.1 hyB.2 hadj
    · exact hQatt ⟨x, hxA.1, hxA.2, ⟨Or.inl (Or.inl (Or.inl hxA.1)), y, hyQ, hadj⟩⟩
  · rcases hy with hyB | ⟨Q, hQ, hyQ, hQatt⟩
    · obtain ⟨a, haA, haX, hatta⟩ := hPatt
      exact hnoboth P hP a haA haX y hyB.1 hyB.2 hatta
        ⟨Or.inl (Or.inl (Or.inr hyB.1)), x, hxP, hadj.symm⟩
    · have hPQ : P ≠ Q := fun he => hQatt (he ▸ hPatt)
      exact anticomplete_of_isComponent G hP hQ hPQ hxP hyQ hadj

/-- Let `Xs` be the set of vertices of `K` that are complete to `Y₁`. If `Y₁` is not complete to
`A`, then some vertex of `A` is not in `Xs`. -/
private theorem exists_notMem_of_not_isCompleteBetween {A K Xs Y₁ : Set V}
    (hX : Xs = {v : V | v ∈ K ∧ VertexComplete G v Y₁}) (hnot : ¬ G.IsCompleteBetween Y₁ A) :
    ∃ a ∈ A, a ∉ Xs := by
  by_contra hcon
  push Not at hcon
  refine hnot (fun y hy z hz => ?_)
  have hzX : z ∈ Xs := hcon z hz
  rw [hX] at hzX
  exact (hzX.2 y hy).symm

/-! ### The closing construction -/

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
Suppose `Y` is nonempty and complete to `C ∪ D`, and every attachment of every component of `F` lies
in `A ∪ B`. Then we have a contradiction. -/
theorem false_of_majors_complete_cd [Finite V] {A B C D F Y : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v})
    (hYdef : Y = {v : V | MajorForCube G A B C D v}) (hYne : Y.Nonempty)
    (hYCD : G.IsCompleteBetween Y (C ∪ D))
    (hFatt : ∀ F₁ : Set V, IsComponent G F F₁ →
      ∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ A ∪ B) :
    False := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, hAne, hBne, hCne, hDne⟩,
    ⟨cAC, cBD, aAD, aBC⟩, hsqAB, hsqCD⟩ := hcube.1
  have hFmin : ∀ v ∈ F, MinorForCube G A B C D v := by intro v hv; rw [hFdef] at hv; exact hv
  have hYmaj : ∀ v ∈ Y, MajorForCube G A B C D v := by intro v hv; rw [hYdef] at hv; exact hv
  have hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hFmin v hv).1
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hYmaj v hv).1
  have hFYd : ∀ v : V, v ∈ F → v ∈ Y → False :=
    fun v hvF hvY => not_minor_major hcube.1 (hFmin v hvF) (hYmaj v hvY)
  -- take an anticomponent `Y₁` of `Y`
  obtain ⟨y₀, hy₀⟩ := hYne
  obtain ⟨Y₁, hY₁, hy₀Y₁⟩ := exists_isComponent_mem Gᶜ Y hy₀
  have hY₁a : IsAnticomponent G Y Y₁ := hY₁
  have hY₁Y : Y₁ ⊆ Y := hY₁.1
  have hY₁ne : Y₁.Nonempty := ⟨y₀, hy₀Y₁⟩
  obtain ⟨hnotA, hnotB⟩ := not_isCompleteBetween_A_and_B hG hno hcube hYdef ⟨y₀, hy₀⟩ hYCD hY₁a
  -- `X` is the set of `Y₁`-complete vertices in `A ∪ B ∪ C ∪ D`
  obtain ⟨Xs, hX⟩ : ∃ S : Set V, S = {v : V | v ∈ A ∪ B ∪ C ∪ D ∧ VertexComplete G v Y₁} :=
    ⟨_, rfl⟩
  have hXK : ∀ v ∈ Xs, v ∈ A ∪ B ∪ C ∪ D := by
    intro v hv; rw [hX] at hv; exact hv.1
  have hCDX : ∀ v ∈ C ∪ D, v ∈ Xs := by
    intro v hv
    rw [hX]
    refine ⟨?_, fun y hy => (hYCD (hY₁Y hy) hv).symm⟩
    rcases hv with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  -- `A \ X` and `B \ X` are nonempty
  obtain ⟨a₁, ha₁A, ha₁X⟩ := exists_notMem_of_not_isCompleteBetween hX hnotA
  obtain ⟨b₁, hb₁B, hb₁X⟩ := exists_notMem_of_not_isCompleteBetween hX hnotB
  -- there are no edges between `A \ X` and `B \ X`
  have hnotcomplete : ∀ w ∈ A ∪ B ∪ C ∪ D, w ∉ Xs → ¬ VertexComplete G w Y₁ :=
    fun w hwK hwX hc => hwX (by rw [hX]; exact ⟨hwK, hc⟩)
  have hnoedgeAB : ∀ a ∈ A, a ∉ Xs → ∀ b ∈ B, b ∉ Xs → ¬ G.Adj a b :=
    fun a haA haX b hbB hbX => not_adj_of_not_vertexComplete hG hcube hYmaj hY₁a haA
      (hnotcomplete a (Or.inl (Or.inl (Or.inl haA))) haX) hbB
      (hnotcomplete b (Or.inl (Or.inl (Or.inr hbB))) hbX)
  have hnoboth : ∀ P : Set V, IsComponent G F P → ∀ a ∈ A, a ∉ Xs → ∀ b ∈ B, b ∉ Xs →
      a ∈ attachments G P (A ∪ B ∪ C ∪ D) → b ∈ attachments G P (A ∪ B ∪ C ∪ D) → False := by
    intro P hP a haA haX b hbB hbX hatta hattb
    have h := attachments_two_sides_and_complete_of_minor G hG A B C D hcube P
      (fun v hv => hFK v (hP.1 hv)) hP.2.1 (fun v hv => hFmin v (hP.1 hv))
      (attachments G P (A ∪ B ∪ C ∪ D)) rfl
    exact hnoedgeAB a haA haX b hbB hbX
      (h.2 ⟨hatta, Or.inl haA⟩ ⟨hattb, Or.inl hbB⟩)
  -- `L` is `A \ X` together with the components of `F` that attach to `A \ X`, and `M` is
  -- `B \ X` together with the other components of `F`
  obtain ⟨L, hL⟩ : ∃ S : Set V, S = (A \ Xs) ∪
      {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
        ∃ a ∈ A, a ∉ Xs ∧ a ∈ attachments G P (A ∪ B ∪ C ∪ D)} := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ S : Set V, S = (B \ Xs) ∪
      {v : V | ∃ P : Set V, IsComponent G F P ∧ v ∈ P ∧
        ¬ ∃ a ∈ A, a ∉ Xs ∧ a ∈ attachments G P (A ∪ B ∪ C ∪ D)} := ⟨_, rfl⟩
  obtain ⟨XY, hXY⟩ : ∃ S : Set V, S = Xs ∪ (Y \ Y₁) := ⟨_, rfl⟩
  -- there is no edge between `L` and `M`
  have hLM : G.IsAntiCompleteBetween L M := isAntiCompleteBetween_parts hnoedgeAB hnoboth hL hM
  -- the sets `L`, `M`, `X ∪ (Y \ Y₁)` and `Y₁` cover `V(G)` and are pairwise disjoint
  have hcover : XY ∪ Y₁ ∪ L ∪ M = Set.univ :=
    cover_parts (fun P => ∃ a ∈ A, a ∉ Xs ∧ a ∈ attachments G P (A ∪ B ∪ C ∪ D)) hG hcube
      hFdef hYdef hCDX hL hM hXY
  obtain ⟨hd₁, hd₂, hd₃, hd₄, hd₅, hd₆⟩ :=
    disjoint_parts (fun P => ∃ a ∈ A, a ∉ Xs ∧ a ∈ attachments G P (A ∪ B ∪ C ∪ D)) hFK hYK
      hFYd hY₁Y hXK dAB hL hM hXY
  -- `Y₁` is complete to `X ∪ (Y \ Y₁)`
  have hcompXY : G.IsCompleteBetween XY Y₁ := by
    intro x hx y hy
    rw [hXY] at hx
    rcases hx with hxX | hxY
    · rw [hX] at hxX
      exact hxX.2 y hy
    · exact vertexComplete_of_notMem_anticomponent hY₁a hxY.1 hxY.2 y hy
  -- no vertex of `D` has a neighbour in `L`
  obtain ⟨d₀, hd₀⟩ := hDne
  have hd₀L : VertexAnticomplete G d₀ L := by
    intro x hx hadj
    rw [hL] at hx
    rcases hx with hxA | ⟨P, hP, hxP, hPatt⟩
    · exact aAD hxA.1 hd₀ hadj.symm
    · have hatt : d₀ ∈ attachments G P (A ∪ B ∪ C ∪ D) := ⟨Or.inr hd₀, x, hxP, hadj⟩
      rcases hFatt P hP d₀ hatt with h | h
      · exact Set.disjoint_left.mp dAD h hd₀
      · exact Set.disjoint_left.mp dBD h hd₀
  refine hno (loose_of_no_neighbour_in_L hG.isBerge XY Y₁ L M
    hcover hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ ?_ hY₁ne ?_ ?_ hLM hcompXY
    d₀ (Or.inl (by rw [hXY]; exact Or.inl (hCDX d₀ (Or.inr hd₀)))) hd₀L)
  · -- `XY` is nonempty
    obtain ⟨c₀, hc₀⟩ := hCne
    exact ⟨c₀, by rw [hXY]; exact Or.inl (hCDX c₀ (Or.inl hc₀))⟩
  · -- `L` is nonempty
    exact ⟨a₁, by rw [hL]; exact Or.inl ⟨ha₁A, ha₁X⟩⟩
  · -- `M` is nonempty
    exact ⟨b₁, by rw [hM]; exact Or.inl ⟨hb₁B, hb₁X⟩⟩

end PaperLib.PerfectGraph
