/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm172CorePart1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.TriangleCatching
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleYEdgeParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SegmentBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ExtremalChoice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S17.Thm_17_1

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm172Core`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm172CorePart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm172Core
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
open PaperLib.PerfectGraph.Types.TriangleCatching PaperLib.PerfectGraph.Types.TriangleCatching.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Once claim (1) has supplied the two nonadjacent vertices, the last paragraph
of 17.2 shows that the first has no neighbour in `F \ {a}`. -/
private theorem firstNoExtra [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (_hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (_haY : ¬ VertexComplete G a Y) (_hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b}))
    (y₁ y₂ : V) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hy₁y₂ : ¬ G.Adj y₁ y₂)
    (hy₁a : G.Adj y₁ a) (hy₁b : ¬ G.Adj y₁ b)
    (hy₂b : G.Adj y₂ b) (hy₂a : ¬ G.Adj y₂ a) :
    VertexAnticomplete G y₁ (F \ {a}) := by
  have := Fintype.ofFinite V
  classical
  have haa₀ : G.Adj a a₀ := (hpath.2.2 0 1 (by simp) (by simp)).2 (by simp)
  have ha₀b₀ : G.Adj a₀ b₀ := (hpath.2.2 1 2 (by simp) (by simp)).2 (by simp)
  have hb₀b : G.Adj b₀ b := (hpath.2.2 2 3 (by simp) (by simp)).2 (by simp)
  have hnab : ¬ G.Adj a b := by
    intro hadj
    have := (hpath.2.2 0 3 (by simp) (by simp)).1 hadj
    simp at this
  have hna₀b : ¬ G.Adj a₀ b := by
    intro hadj
    have := (hpath.2.2 1 3 (by simp) (by simp)).1 hadj
    simp at this
  have hnb₀a : ¬ G.Adj b₀ a := by
    intro hadj
    have := (hpath.2.2 0 2 (by simp) (by simp)).1 hadj.symm
    simp at this
  have hfour : IsPathFrom G [a, a₀, b₀, b] a b := ⟨hpath, by simp, by simp⟩
  have hab : a ≠ b := PathBasics.isPathFrom_ends_ne hfour (by simp [pathLength])
  by_contra hnone
  have hExtra : ∃ f ∈ F \ {a}, G.Adj y₁ f := by
    by_contra hnoExtra
    apply hnone
    intro f hf hadj
    exact hnoExtra ⟨f, hf, hadj⟩
  have hNoPath : ∀ (P : List V), IsPathFrom G P a b → (∀ w ∈ P, w ∈ F) →
      ¬ ∃ w ∈ SPGT.interior P, G.Adj y₁ w ∨ G.Adj y₂ w := by
    intro P hP hPF
    exact no_pair_neighbor_in_F_path G hG F Y hFY hY a₀ b₀ a b ha₀ hb₀ hpath
      ha₀Y hb₀Y ha₀F hb₀F y₁ y₂ hy₁Y hy₂Y hy₁y₂ hy₁a hy₁b
      hy₂b hy₂a P hP hPF
  obtain ⟨x, hxFa, hy₁x⟩ := hExtra
  have hxa : a ≠ x := by
    have hxa' : x ≠ a := by simpa using hxFa.2
    exact hxa'.symm
  have hxb : x ≠ b := by
    intro he
    exact hy₁b (he ▸ hy₁x)
  obtain ⟨S, hSsub, hSconn, hxS, haS, hbS⟩ :=
    exists_connector_through G F a b x ha hb hxFa.1 hab hxa hxb hFa hFb
  have hSGood : GoodConnector G F a b y₁ y₂ S :=
    ⟨hSsub, hSconn, haS, hbS, Or.inl ⟨x, hxS, hy₁x⟩⟩
  obtain ⟨F₀, hF₀, hmin⟩ :=
    ExtremalChoice.exists_min_nat (GoodConnector G F a b y₁ y₂) Set.ncard
      ⟨S, hSGood⟩
  obtain ⟨x₀, hx₀F₀, hx₀y⟩ :
      ∃ x₀ ∈ F₀, G.Adj y₁ x₀ ∨ G.Adj y₂ x₀ := by
    rcases hF₀.2.2.2.2 with h | h
    · obtain ⟨x₀, hx₀, hyx₀⟩ := h
      exact ⟨x₀, hx₀, Or.inl hyx₀⟩
    · obtain ⟨x₀, hx₀, hyx₀⟩ := h
      exact ⟨x₀, hx₀, Or.inr hyx₀⟩
  obtain ⟨hDconn, hx₀D, haD, hbD, hy₁D, hy₂D⟩ :=
    minimal_connector_delete G F a b y₁ y₂ ha hb hab hnab F₀ hF₀ hmin
      x₀ hx₀F₀ hx₀y hNoPath
  let D : Set V := F₀ \ {x₀}
  have hF₀sub : F₀ ⊆ F \ {a, b} := hF₀.1
  have hx₀pair := hF₀sub hx₀F₀
  have hx₀F : x₀ ∈ F := hx₀pair.1
  have hx₀a : x₀ ≠ a := by
    intro he
    exact hx₀pair.2 (by simp [he])
  have hx₀b : x₀ ≠ b := by
    intro he
    exact hx₀pair.2 (by simp [he])
  have hDsubF : D ⊆ F := by
    intro w hw
    exact (hF₀sub hw.1).1
  have haDout : a ∉ D := by
    intro hw
    exact (hF₀sub hw.1).2 (by simp)
  have hbDout : b ∉ D := by
    intro hw
    exact (hF₀sub hw.1).2 (by simp)
  have hx₀Dout : x₀ ∉ D := by simp [D]
  have hy₁Fout : y₁ ∉ F := fun hyF => Set.disjoint_left.mp hFY hyF hy₁Y
  have hy₂Fout : y₂ ∉ F := fun hyF => Set.disjoint_left.mp hFY hyF hy₂Y
  have hy₁Dout : y₁ ∉ D := fun hyD => hy₁Fout (hDsubF hyD)
  have hy₂Dout : y₂ ∉ D := fun hyD => hy₂Fout (hDsubF hyD)
  have ha₀Fout : a₀ ∉ F := fun h => ha₀ (Or.inl h)
  have hb₀Fout : b₀ ∉ F := fun h => hb₀ (Or.inl h)
  have ha₀Dout : a₀ ∉ D := fun h => ha₀Fout (hDsubF h)
  have hb₀Dout : b₀ ∉ D := fun h => hb₀Fout (hDsubF h)
  have hy₁x₀ne : y₁ ≠ x₀ := fun he => hy₁Fout (he ▸ hx₀F)
  have hy₂x₀ne : y₂ ≠ x₀ := fun he => hy₂Fout (he ▸ hx₀F)
  have ha₀x₀ne : a₀ ≠ x₀ := fun he => ha₀Fout (he ▸ hx₀F)
  have hb₀x₀ne : b₀ ≠ x₀ := fun he => hb₀Fout (he ▸ hx₀F)
  have ha₀bne : a₀ ≠ b := fun he => ha₀Fout (he ▸ hb)
  have hb₀ane : b₀ ≠ a := fun he => hb₀Fout (he ▸ ha)
  have hy₁bne : y₁ ≠ b := by
    intro he
    exact hnab (by simpa [he] using hy₁a.symm)
  have hy₂ane : y₂ ≠ a := by
    intro he
    exact hnab (by simpa [he] using hy₂b)
  have ha₀_no (w : V) (hwF : w ∈ F) (hwa : w ≠ a) : ¬ G.Adj a₀ w := by
    intro hadj
    have hm : w ∈ {f ∈ F | G.Adj a₀ f} := ⟨hwF, hadj⟩
    rw [ha₀F] at hm
    exact hwa (by simpa using hm)
  have hb₀_no (w : V) (hwF : w ∈ F) (hwb : w ≠ b) : ¬ G.Adj b₀ w := by
    intro hadj
    have hm : w ∈ {f ∈ F | G.Adj b₀ f} := ⟨hwF, hadj⟩
    rw [hb₀F] at hm
    exact hwb (by simpa using hm)
  have ha₀x₀ : ¬ G.Adj a₀ x₀ := ha₀_no x₀ hx₀F hx₀a
  have hb₀x₀ : ¬ G.Adj b₀ x₀ := hb₀_no x₀ hx₀F hx₀b
  have ha₀D : VertexAnticomplete G a₀ D := by
    intro w hw
    exact ha₀_no w (hDsubF hw) (fun he => haDout (he.symm ▸ hw))
  have hb₀D : VertexAnticomplete G b₀ D := by
    intro w hw
    exact hb₀_no w (hDsubF hw) (fun he => hbDout (he.symm ▸ hw))
  change ConnectedSet G D at hDconn
  change (∃ w ∈ D, G.Adj x₀ w) at hx₀D
  change (∃ w ∈ D, G.Adj a w) at haD
  change (∃ w ∈ D, G.Adj b w) at hbD
  change VertexAnticomplete G y₁ D at hy₁D
  change VertexAnticomplete G y₂ D at hy₂D
  have forceB (hy₁x : G.Adj y₁ x₀) : G.Adj y₂ x₀ ∧ G.Adj x₀ b := by
    exact force_end_edge G hG.1.1.1.1 D x₀ b y₁ y₂ b₀ a₀ hx₀b hDconn
      hx₀D hbD hx₀Dout hbDout hy₁Dout hy₂Dout hb₀Dout ha₀Dout
      hy₁bne hy₂x₀ne hb₀x₀ne ha₀x₀ne ha₀bne hy₁x hy₁b hy₂b
      hy₁y₂ hy₁D hy₂D (hb₀Y y₁ hy₁Y) hb₀b hb₀x₀ hb₀D
      (ha₀Y y₁ hy₁Y) (ha₀Y y₂ hy₂Y) ha₀x₀ hna₀b ha₀D
  have forceA (hy₂x : G.Adj y₂ x₀) : G.Adj y₁ x₀ ∧ G.Adj x₀ a := by
    exact force_end_edge G hG.1.1.1.1 D x₀ a y₂ y₁ a₀ b₀ hx₀a hDconn
      hx₀D haD hx₀Dout haDout hy₂Dout hy₁Dout ha₀Dout hb₀Dout
      hy₂ane hy₁x₀ne ha₀x₀ne hb₀x₀ne hb₀ane hy₂x hy₂a hy₁a
      (fun hadj => hy₁y₂ hadj.symm) hy₂D hy₁D (ha₀Y y₂ hy₂Y) haa₀.symm
      ha₀x₀ ha₀D (hb₀Y y₂ hy₂Y) (hb₀Y y₁ hy₁Y) hb₀x₀ hnb₀a hb₀D
  have hx₀ends : G.Adj x₀ a ∧ G.Adj x₀ b := by
    rcases hx₀y with hy₁x | hy₂x
    · obtain ⟨hy₂x, hx₀b'⟩ := forceB hy₁x
      exact ⟨(forceA hy₂x).2, hx₀b'⟩
    · obtain ⟨hy₁x, hx₀a'⟩ := forceA hy₂x
      exact ⟨hx₀a', (forceB hy₁x).2⟩
  have hx₀a₀ : x₀ ≠ a₀ := ha₀x₀ne.symm
  have hx₀b₀ : x₀ ≠ b₀ := hb₀x₀ne.symm
  have hx₀P : x₀ ∉ [a, a₀, b₀, b] := by
    simp [hx₀a, hx₀a₀, hx₀b₀, hx₀b]
  have hx₀int : ∀ w ∈ SPGT.interior [a, a₀, b₀, b], ¬ G.Adj x₀ w := by
    intro w hw
    have hw' : w = a₀ ∨ w = b₀ := by simpa [SPGT.interior] using hw
    rcases hw' with rfl | rfl
    · exact fun hadj => ha₀x₀ hadj.symm
    · exact fun hadj => hb₀x₀ hadj.symm
  have hfive : IsHoleList G (x₀ :: [a, a₀, b₀, b]) :=
    PrismBasics.isHoleList_of_path_add_vertex hfour (by simp [pathLength])
      hx₀ends.1 hx₀ends.2 hx₀P hx₀int
  have hev : Even (holeLength (x₀ :: [a, a₀, b₀, b])) :=
    hG.1.1.1.1.1 _ hfive
  norm_num [holeLength] at hev

omit [DecidableEq V] [Fintype V] in
/-- The conclusion of 17.2.  Claim (1) gives the two nonadjacent vertices.
Applying the last paragraph in both orientations shows that their only
neighbours in `F` are the corresponding ends. -/
theorem main [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b})) :
    (∃ y ∈ Y, VertexAnticomplete G y F) ∨
    (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
      {f ∈ F | G.Adj y₁ f} = {a} ∧ {f ∈ F | G.Adj y₂ f} = {b}) := by
  have := Fintype.ofFinite V
  classical
  by_cases hfirst : ∃ y ∈ Y, VertexAnticomplete G y F
  · exact Or.inl hfirst
  · right
    have hEvery : ∀ y ∈ Y, ∃ f ∈ F, G.Adj y f := by
      intro y hy
      by_contra hnone
      apply hfirst
      refine ⟨y, hy, ?_⟩
      intro f hf hadj
      exact hnone ⟨f, hf, hadj⟩
    obtain ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁a, hy₁b, hy₂b, hy₂a⟩ :=
      exists_opposite_end_pair G hG F Y hFY hF hY a₀ b₀ a b ha₀ hb₀ ha hb
        hpath ha₀Y hb₀Y haY hbY ha₀F hb₀F hEvery
    have hy₁anti : VertexAnticomplete G y₁ (F \ {a}) :=
      firstNoExtra G hG F Y hFY hF hY a₀ b₀ a b ha₀ hb₀ ha hb hpath
        ha₀Y hb₀Y haY hbY ha₀F hb₀F hFa hFb y₁ y₂ hy₁Y hy₂Y hy₁y₂
        hy₁a hy₁b hy₂b hy₂a
    have hpathRev : IsPathList G [b, b₀, a₀, a] := by
      simpa using PathBasics.isPathList_reverse hpath
    have hy₂anti : VertexAnticomplete G y₂ (F \ {b}) :=
      firstNoExtra G hG F Y hFY hF hY b₀ a₀ b a hb₀ ha₀ hb ha hpathRev
        hb₀Y ha₀Y hbY haY hb₀F ha₀F hFb hFa y₂ y₁ hy₂Y hy₁Y
        (fun hadj => hy₁y₂ hadj.symm) hy₂b hy₂a hy₁a hy₁b
    have hy₁set : {f ∈ F | G.Adj y₁ f} = ({a} : Set V) := by
      ext f
      constructor
      · intro hf
        have hfa : f = a := by
          by_contra hne
          exact hy₁anti f ⟨hf.1, by simpa using hne⟩ hf.2
        simp [hfa]
      · intro hf
        have hfa : f = a := by simpa using hf
        subst f
        exact ⟨ha, hy₁a⟩
    have hy₂set : {f ∈ F | G.Adj y₂ f} = ({b} : Set V) := by
      ext f
      constructor
      · intro hf
        have hfb : f = b := by
          by_contra hne
          exact hy₂anti f ⟨hf.1, by simpa using hne⟩ hf.2
        simp [hfb]
      · intro hf
        have hfb : f = b := by simpa using hf
        subst f
        exact ⟨hb, hy₂b⟩
    exact ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁set, hy₂set⟩

end PaperLib.PerfectGraph.ProofLemmas.Thm172Core
