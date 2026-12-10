/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.K4Datum
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Dirac.DegreeFacts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar
import Aesop.Frontend.Tactic
import Aesop.Main
import Cslib.Tactic.Membership

/-!
# The induction in Dirac's theorem

This file proves Dirac's theorem by induction on the graph. The induction hypothesis allows one edge
at the distinguished vertex to count twice: when the optional neighbour `b` is given, `b` needs only
degree two, while every vertex other than the distinguished one and `b` has degree at least three.
This encodes a parallel edge in a simple graph.

## Main definitions

* `DegreeCondition`: the degree hypothesis of the induction

## Main results

* `hasK4Datum_of_degreeCondition`: the degree condition gives a subdivision of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The inductive degree hypothesis for Dirac's `K₄`-subdivision theorem: every vertex other than
`root` has degree at least `3`, except that when an optional neighbour `boosted` of `root` is
given (representing a doubled edge), `boosted` is only required to have degree at least `2`. -/
@[expose] def DegreeCondition (G : SimpleGraph U) (root : U) : Option U → Prop
  | none => ∀ x : U, x ≠ root → 3 ≤ (G.neighborSet x).ncard
  | some boosted =>
      G.Adj root boosted ∧
      2 ≤ (G.neighborSet boosted).ncard ∧
      ∀ x : U, x ≠ root → x ≠ boosted → 3 ≤ (G.neighborSet x).ncard

private def boostWeight {X : Type*} : Option X → ℕ
  | none => 0
  | some _ => 1

private noncomputable def inductionRank {X : Type*} [Fintype X]
    (G : SimpleGraph X) (boost : Option X) : ℕ × ℕ :=
  (Fintype.card X, 2 * G.edgeSet.ncard + boostWeight boost)

private abbrev RankRel : (ℕ × ℕ) → (ℕ × ℕ) → Prop :=
  Prod.Lex (fun a b : ℕ ↦ a < b) (fun a b : ℕ ↦ a < b)

private theorem inductionRank_lt_of_card_lt
    {X Y : Type*} [Fintype X] [Fintype Y]
    (G : SimpleGraph X) (boost : Option X) (H : SimpleGraph Y) (boost' : Option Y)
    (hcard : Fintype.card Y < Fintype.card X) :
    RankRel (inductionRank H boost') (inductionRank G boost) :=
  Prod.Lex.left _ _ hcard

omit [DecidableEq U] in
private theorem inductionRank_none_lt_some (G : SimpleGraph U) (boosted : U) :
    RankRel (inductionRank G none) (inductionRank G (some boosted)) := by
  apply Prod.Lex.right
  simp [boostWeight]

omit [DecidableEq U] in
private theorem inductionRank_deleteEdge_lt (G : SimpleGraph U) {a b : U}
    (hab : G.Adj a b) :
    RankRel (inductionRank (deleteEdge G a b) none) (inductionRank G none) := by
  apply Prod.Lex.right
  simp only [boostWeight, add_zero, deleteEdge,
    SimpleGraph.edgeSet_deleteEdges]
  have hlt : (G.edgeSet \ {s(a, b)}).ncard < G.edgeSet.ncard :=
    Set.ncard_sdiff_singleton_lt_of_mem hab
  omega

private theorem fintype_card_without (u : U) :
    Fintype.card (Without u) = Fintype.card U - 1 := by
  rw [← Nat.card_eq_fintype_card, card_without, Nat.card_eq_fintype_card]

private theorem fintype_two_le_card_without (u : U) (h : 3 ≤ Fintype.card U) :
    2 ≤ Fintype.card (Without u) := by
  rw [fintype_card_without]
  omega

omit [DecidableEq U] in
private theorem four_le_card_of_none {G : SimpleGraph U} {root : U}
    (hcard : 2 ≤ Fintype.card U) (h : DegreeCondition G root none) :
    4 ≤ Fintype.card U := by
  classical
  obtain ⟨x, hxr⟩ := Fintype.exists_ne_of_one_lt_card hcard root
  have hdeg := h x hxr
  have hlt := (ncard_neighborSet_lt_card G x).trans_eq Nat.card_eq_fintype_card
  omega

omit [DecidableEq U] in
private theorem three_le_card_of_some {G : SimpleGraph U} {root boosted : U}
    (h : DegreeCondition G root (some boosted)) : 3 ≤ Fintype.card U := by
  classical
  have hdeg := h.2.1
  have hlt := (ncard_neighborSet_lt_card G boosted).trans_eq Nat.card_eq_fintype_card
  omega

omit [Fintype U] [DecidableEq U] in
private theorem neighbor_eq_of_ncard_le_one [Finite U] {G : SimpleGraph U} {root x y : U}
    (hcard : (G.neighborSet root).ncard ≤ 1) (hx : G.Adj root x) (hy : G.Adj root y) : x = y := by
  have := Fintype.ofFinite U
  exact (Set.ncard_le_one (Set.toFinite _)).mp hcard x hx y hy

omit [Fintype U] [DecidableEq U] in
private theorem val_ne_of_subtype_ne {root : U} {x y : Without root} (h : x ≠ y) :
    (x : U) ≠ (y : U) := fun hxy ↦ h (Subtype.ext hxy)

omit [Fintype U] [DecidableEq U] in
private theorem not_adj_root_of_neighbor_pair {G : SimpleGraph U} {root a b x : U}
    (hneigh : G.neighborSet root = {a, b}) (hxa : x ≠ a) (hxb : x ≠ b) :
    ¬ G.Adj x root := by
  intro hxr
  have hxmem : x ∈ G.neighborSet root := hxr.symm
  rw [hneigh] at hxmem
  rcases hxmem with rfl | h
  · exact hxa rfl
  · exact hxb (by simpa using h)

omit [Fintype U] [DecidableEq U] in
private theorem not_adj_root_of_neighbor_triple {G : SimpleGraph U} {root a b c x : U}
    (hneigh : G.neighborSet root = {a, b, c})
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : ¬ G.Adj x root := by
  intro hxr
  have hxmem : x ∈ G.neighborSet root := hxr.symm
  rw [hneigh] at hxmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem
  rcases hxmem with rfl | rfl | rfl
  · exact hxa rfl
  · exact hxb rfl
  · exact hxc rfl

omit [DecidableEq U] [Fintype U] in
private theorem degreeCondition_suppress_three [Finite U] {H : SimpleGraph U} {root a b c : U}
    (hregular : ∀ x : U, x ≠ root → 3 ≤ (H.neighborSet x).ncard)
    (hneigh : H.neighborSet root = {a, b, c})
    (hra : H.Adj root a) (hrb : H.Adj root b) (hrc : H.Adj root c)
    (hab : ¬ H.Adj a b) (habne : a ≠ b) :
    DegreeCondition
      (suppressVertexGraph H root a b hra.ne.symm hrb.ne.symm)
      (⟨c, hrc.ne.symm⟩ : Without root) none := by
  have := Fintype.ofFinite U
  classical
  let a' : Without root := ⟨a, hra.ne.symm⟩
  let b' : Without root := ⟨b, hrb.ne.symm⟩
  let c' : Without root := ⟨c, hrc.ne.symm⟩
  let G0 : SimpleGraph (Without root) := H.induce ({root} : Set U)ᶜ
  have hInot : ¬ G0.Adj a' b' := hab
  have habne' : a' ≠ b' := fun h => habne (congrArg Subtype.val h)
  unfold suppressVertexGraph DegreeCondition
  intro x hxc
  have hxroot : (x : U) ≠ root := x.property
  by_cases hxa : x = a'
  · subst x
    have hsup := ncard_neighborSet_sup_edge_left G0 hInot habne'
    have hind : (G0.neighborSet a').ncard = (H.neighborSet a).ncard - 1 :=
      ncard_neighborSet_induce_compl_singleton_of_adj H root a' hra.symm
    have hdeg := hregular a hra.ne.symm
    dsimp only [G0, a', b'] at hsup hind
    rw [hsup, hind]; omega
  · by_cases hxb : x = b'
    · subst x
      have hsup := ncard_neighborSet_sup_edge_right G0 hInot habne'
      have hind : (G0.neighborSet b').ncard = (H.neighborSet b).ncard - 1 :=
        ncard_neighborSet_induce_compl_singleton_of_adj H root b' hrb.symm
      have hdeg := hregular b hrb.ne.symm
      dsimp only [G0, a', b'] at hsup hind
      rw [hsup, hind]; omega
    · have hxaU : (x : U) ≠ a := by intro h; exact hxa (Subtype.ext h)
      have hxbU : (x : U) ≠ b := by intro h; exact hxb (Subtype.ext h)
      by_cases hxcEq : x = c'
      · exact (hxc hxcEq).elim
      · have hxcU : (x : U) ≠ c := by intro h; exact hxcEq (Subtype.ext h)
        have hxnot := not_adj_root_of_neighbor_triple hneigh hxaU hxbU hxcU
        have hsup := ncard_neighborSet_sup_edge_other G0 hxa hxb
        have hind : (G0.neighborSet x).ncard = (H.neighborSet (x : U)).ncard :=
          ncard_neighborSet_induce_compl_singleton_of_not_adj H root x hxnot
        have hdeg := hregular (x : U) hxroot
        dsimp only [G0, a', b'] at hsup hind
        rw [hsup, hind]; omega

omit [DecidableEq U] [Fintype U] in
private theorem hasK4Datum_of_root_triangle {G : SimpleGraph U} {root a b c : U}
    (habne : a ≠ b) (hacne : a ≠ c) (hbcne : b ≠ c)
    (hra : G.Adj root a) (hrb : G.Adj root b) (hrc : G.Adj root c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : HasK4Datum G := by
  classical
  let kappa : Fin 4 → U := ![root, a, b, c]
  apply hasK4Datum_of_four_clique kappa
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [kappa]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [kappa, SimpleGraph.adj_comm]

universe u

private def InductionStatement (p : ℕ × ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (root : X) (boost : Option X),
    inductionRank G boost = p →
    2 ≤ Fintype.card X → DegreeCondition G root boost → HasK4Datum G

/-- The claim holds for every graph with fewer vertices than `U`. This is the part of the induction
hypothesis that the cases below use. -/
private def HoldsForFewerVertices (U : Type u) [Fintype U] : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (H : SimpleGraph X) (r : X) (b : Option X),
    Fintype.card X < Fintype.card U → 2 ≤ Fintype.card X → DegreeCondition H r b →
      HasK4Datum H

/-- Deleting the root. Suppose every vertex other than `root` and `b` has degree at least three and
is not adjacent to `root`. Then the graph without `root`, with root `b`, satisfies the degree
condition, so the claim for smaller graphs gives a `K₄`-subdivision. -/
private theorem hasK4Datum_of_delete_root {U : Type u} [Fintype U]
    {G : SimpleGraph U} (hfew : HoldsForFewerVertices U) {root b : U} (hbr : b ≠ root)
    (hcard3 : 3 ≤ Fintype.card U)
    (hdeg : ∀ x : U, x ≠ root → x ≠ b → ¬ G.Adj x root ∧ 3 ≤ (G.neighborSet x).ncard) :
    HasK4Datum G := by
  classical
  let b' : Without root := ⟨b, hbr⟩
  let I : SimpleGraph (Without root) := G.induce ({root} : Set U)ᶜ
  have hIcond : DegreeCondition I b' none := by
    intro x hxb
    obtain ⟨hxnot, h3⟩ := hdeg x x.property fun h => hxb (Subtype.ext h)
    dsimp only [I]
    exact three_le_neighborSet_induce_compl_singleton_of_not_adj G root x hxnot h3
  exact hasK4Datum_of_induce_compl_singleton
    (hfew I b' none (by rw [fintype_card_without]; omega)
      (fintype_two_le_card_without root hcard3) hIcond)

/-- Suppressing a root of degree two with neighbours `x` and `y`, where `y` and every vertex outside
`{root, x, y}` have degree at least three. Delete `root` and add the edge `xy`. The new graph
satisfies the degree condition with root `x`, where `y` is boosted if `xy` was already an edge. So
the claim for smaller graphs gives a `K₄`-subdivision. -/
private theorem hasK4Datum_of_neighborSet_eq_pair {U : Type u} [Fintype U]
    {G : SimpleGraph U} (hfew : HoldsForFewerVertices U) {root x y : U}
    (hcard3 : 3 ≤ Fintype.card U) (hneigh : G.neighborSet root = {x, y}) (hxy : x ≠ y)
    (hrx : G.Adj root x) (hry : G.Adj root y) (hy : 3 ≤ (G.neighborSet y).ncard)
    (hdeg : ∀ z : U, z ≠ root → z ≠ x → z ≠ y → 3 ≤ (G.neighborSet z).ncard) :
    HasK4Datum G := by
  classical
  let x' : Without root := ⟨x, hrx.ne.symm⟩
  let y' : Without root := ⟨y, hry.ne.symm⟩
  let K := suppressVertexGraph G root x y hrx.ne.symm hry.ne.symm
  have hKcard : 2 ≤ Fintype.card (Without root) := fintype_two_le_card_without root hcard3
  have hKlt : Fintype.card (Without root) < Fintype.card U := by
    rw [fintype_card_without]
    omega
  by_cases hxyadj : G.Adj x y
  · -- The edge `xy` is already there, so it is counted twice: `y` is boosted.
    have hIxy : (G.induce ({root} : Set U)ᶜ).Adj x' y' := hxyadj
    have hKeq : K = G.induce ({root} : Set U)ᶜ := by
      dsimp only [K, suppressVertexGraph]
      exact SimpleGraph.sup_edge_of_adj _ hIxy
    have hKcond : DegreeCondition K x' (some y') := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hKeq]
        exact hxyadj
      · rw [hKeq]
        exact two_le_neighborSet_induce_compl_singleton_of_adj G root y' hry.symm hy
      · intro z hzx hzy
        have hzxU : (z : U) ≠ x := fun h => hzx (Subtype.ext h)
        have hzyU : (z : U) ≠ y := fun h => hzy (Subtype.ext h)
        rw [hKeq]
        exact three_le_neighborSet_induce_compl_singleton_of_not_adj G root z
          (not_adj_root_of_neighbor_pair hneigh hzxU hzyU) (hdeg z z.property hzxU hzyU)
    exact hasK4Datum_of_suppress_vertex_of_adj hrx.symm hry hxyadj
      (hfew K x' (some y') hKlt hKcard hKcond)
  · -- The edge `xy` is new, so it restores the degree of `y`.
    have hInot : ¬ (G.induce ({root} : Set U)ᶜ).Adj x' y' := hxyadj
    have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
    have hKcond : DegreeCondition K x' none := by
      dsimp only [K, suppressVertexGraph]
      intro z hzx
      by_cases hzy : z = y'
      · subst z
        exact three_le_neighborSet_sup_edge_right_after_induce G root hInot hxy' hry.symm hy
      · have hzxU : (z : U) ≠ x := fun h => hzx (Subtype.ext h)
        have hzyU : (z : U) ≠ y := fun h => hzy (Subtype.ext h)
        exact three_le_neighborSet_sup_edge_other_after_induce G root hzx hzy
          (not_adj_root_of_neighbor_pair hneigh hzxU hzyU) (hdeg z z.property hzxU hzyU)
    exact hasK4Datum_of_suppress_vertex hrx.symm hry (hfew K x' none hKlt hKcard hKcond)

/-- A root of degree three. If its three neighbours are pairwise adjacent, the root and its
neighbours form a `K₄`. Otherwise suppressing the root at two nonadjacent neighbours gives a smaller
graph that satisfies the degree condition, with the third neighbour as its root. -/
private theorem hasK4Datum_of_neighborSet_eq_triple {U : Type u} [Fintype U]
    {G : SimpleGraph U} (hfew : HoldsForFewerVertices U) {root a b c : U}
    (hcard4 : 4 ≤ Fintype.card U) (hregular : DegreeCondition G root none)
    (hneigh : G.neighborSet root = {a, b, c}) (habne : a ≠ b) (hacne : a ≠ c) (hbcne : b ≠ c) :
    HasK4Datum G := by
  classical
  have hra : G.Adj root a := by rw [← G.mem_neighborSet, hneigh]; simp
  have hrb : G.Adj root b := by rw [← G.mem_neighborSet, hneigh]; simp
  have hrc : G.Adj root c := by rw [← G.mem_neighborSet, hneigh]; simp
  have hsuppress : ∀ a b c : U, G.neighborSet root = {a, b, c} →
      G.Adj root a → G.Adj root b → G.Adj root c → ¬ G.Adj a b → a ≠ b → HasK4Datum G := by
    intro a b c hneigh hra hrb hrc hab habne
    let c' : Without root := ⟨c, hrc.ne.symm⟩
    let K := suppressVertexGraph G root a b hra.ne.symm hrb.ne.symm
    apply hasK4Datum_of_suppress_vertex hra.symm hrb
    exact hfew K c' none (by rw [fintype_card_without]; omega)
      (fintype_two_le_card_without root (by omega))
      (degreeCondition_suppress_three hregular hneigh hra hrb hrc hab habne)
  by_cases hab : G.Adj a b
  · by_cases hac : G.Adj a c
    · by_cases hbc : G.Adj b c
      · exact hasK4Datum_of_root_triangle habne hacne hbcne hra hrb hrc hab hac hbc
      · exact hsuppress b c a (by
          rw [hneigh]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          aesop) hrb hrc hra hbc hbcne
    · exact hsuppress a c b (by
        rw [hneigh]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop) hra hrc hrb hac hacne
  · exact hsuppress a b c hneigh hra hrb hrc hab habne

private theorem hasK4Datum_induction (p : ℕ × ℕ) : InductionStatement p := by
  apply (wellFounded_lt.prod_lex wellFounded_lt).induction p
  intro p ih U instF instD G root boost hrank hcard hcond
  subst p
  classical
  have hfew : HoldsForFewerVertices U := fun H r b hlt hc hcondH =>
    ih _ (inductionRank_lt_of_card_lt G boost H b hlt) H r b rfl hc hcondH
  cases boost with
  | some boosted =>
      have hrootBoost : G.Adj root boosted := hcond.1
      have hregular := hcond.2.2
      have hcard3 : 3 ≤ Fintype.card U := three_le_card_of_some hcond
      by_cases hrootSmall : (G.neighborSet root).ncard ≤ 1
      · -- Delete a leaf root; its unique neighbour becomes the new root.
        refine hasK4Datum_of_delete_root hfew hrootBoost.ne.symm hcard3
          fun x hxr hxb => ⟨fun hxroot => ?_, hregular x hxr hxb⟩
        exact hxb (neighbor_eq_of_ncard_le_one hrootSmall hxroot.symm hrootBoost)
      by_cases hrootTwo : (G.neighborSet root).ncard = 2
      · -- Suppress a degree-two root. Its other neighbour is `a`.
        obtain ⟨a, haMem, habne⟩ :=
          Set.exists_ne_of_one_lt_ncard (by omega : 1 < (G.neighborSet root).ncard) boosted
        have hneigh : G.neighborSet root = {boosted, a} :=
          (Set.eq_of_subset_of_ncard_le
            (Set.insert_subset_iff.mpr ⟨hrootBoost, Set.singleton_subset_iff.mpr haMem⟩)
            (by rw [hrootTwo, Set.ncard_pair habne.symm])).symm
        exact hasK4Datum_of_neighborSet_eq_pair hfew hcard3 hneigh habne.symm hrootBoost haMem
          (hregular a haMem.ne.symm habne) fun z hzr hzb _ => hregular z hzr hzb
      -- With degree at least three, discard the boost and make `boosted` the root.
      have hroot3 : 3 ≤ (G.neighborSet root).ncard := by omega
      have hnone : DegreeCondition G boosted none := by
        intro x hxb
        by_cases hxr : x = root
        · simpa [hxr] using hroot3
        · exact hregular x hxr hxb
      exact ih (inductionRank G none) (inductionRank_none_lt_some G boosted)
        G boosted none rfl hcard hnone
  | none =>
      have hregular := hcond
      have hcard4 : 4 ≤ Fintype.card U := four_le_card_of_none hcard hcond
      by_cases hrootSmall : (G.neighborSet root).ncard ≤ 1
      · -- Delete a root of degree at most one.
        by_cases hhas : ∃ b : U, G.Adj root b
        · obtain ⟨b, hrb⟩ := hhas
          refine hasK4Datum_of_delete_root hfew hrb.ne.symm (by omega)
            fun x hxr hxb => ⟨fun hxroot => ?_, hregular x hxr⟩
          exact hxb (neighbor_eq_of_ncard_le_one hrootSmall hxroot.symm hrb)
        · obtain ⟨b, hbr⟩ := Fintype.exists_ne_of_one_lt_card (by omega) root
          exact hasK4Datum_of_delete_root hfew hbr (by omega)
            fun x hxr _ => ⟨fun hxroot => hhas ⟨x, hxroot.symm⟩, hregular x hxr⟩
      by_cases hrootTwo : (G.neighborSet root).ncard = 2
      · obtain ⟨a, b, habne, hneigh⟩ := Set.ncard_eq_two.mp hrootTwo
        have hra : G.Adj root a := by rw [← G.mem_neighborSet, hneigh]; simp
        have hrb : G.Adj root b := by rw [← G.mem_neighborSet, hneigh]; simp
        exact hasK4Datum_of_neighborSet_eq_pair hfew (by omega) hneigh habne hra hrb
          (hregular b hrb.ne.symm) fun z hzr _ _ => hregular z hzr
      by_cases hrootThree : (G.neighborSet root).ncard = 3
      · obtain ⟨a, b, c, habne, hacne, hbcne, hneigh⟩ := Set.ncard_eq_three.mp hrootThree
        exact hasK4Datum_of_neighborSet_eq_triple hfew hcard4 hregular hneigh habne hacne hbcne
      -- Delete one edge at a root of degree at least four.
      have hroot4 : 4 ≤ (G.neighborSet root).ncard := by omega
      obtain ⟨b, hrb⟩ : ∃ b, G.Adj root b := by
        have hpos : 0 < (G.neighborSet root).ncard := by omega
        obtain ⟨b, hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        exact ⟨b, hb⟩
      let D := deleteEdge G root b
      have hDcond : DegreeCondition D b none := by
        intro x hxb
        by_cases hxr : x = root
        · subst x
          have hind := ncard_neighborSet_deleteEdge_left G hrb
          dsimp only [D]
          omega
        · have hind := ncard_neighborSet_deleteEdge_other G hxr hxb
          have hdeg := hregular x hxr
          dsimp only [D]
          omega
      exact hasK4Datum_mono (SimpleGraph.deleteEdges_le _)
        (ih (inductionRank D none) (inductionRank_deleteEdge_lt G hrb)
          D b none rfl hcard hDcond)

omit [Fintype U] [DecidableEq U] in
/-- The strengthened induction: all vertices except `root` have degree at least three, with an
optional doubled edge allowing its other endpoint to have ordinary degree two. -/
theorem hasK4Datum_of_degreeCondition [Finite U] (G : SimpleGraph U) (root : U)
    (boost : Option U) (hcard : 2 ≤ Nat.card U) (hcond : DegreeCondition G root boost) :
    HasK4Datum G := by
  have := Fintype.ofFinite U
  classical
  exact hasK4Datum_induction (inductionRank G boost) G root boost rfl
    (hcard.trans_eq Nat.card_eq_fintype_card) hcond

end PaperLib.PerfectGraph
