/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two caught triangles

When `x₂` sees `x₀` but not `y`, the set `A ∪ {x₁}` catches the triangle `{z, x₀, x₂}`, and `A ∪
{x₂}` catches the triangle `{z, x₁, y}`. In both cases there is no reflection of the triangle. So
the result on catching a triangle gives a vertex of `A` with two neighbours in the triangle.

## Main results

* `exists_common_neighbour_first_third`: a common neighbour of `x₀` and `x₂`
* `exists_common_neighbour_second_hub_vertex`: a common neighbour of `x₁` and `y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem triple_distinct {a b c : V} (h : ({a, b, c} : Set V).ncard = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have pair_le : ∀ p q : V, ({p, q} : Set V).ncard ≤ 2 := by
    intro p q
    have hh := Set.ncard_insert_le p ({q} : Set V)
    simpa using hh
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have he : ({a, a, c} : Set V) = {a, c} := by ext; simp
    rw [he] at h
    exact (by have := pair_le a c; omega)
  · have he : ({a, b, a} : Set V) = {a, b} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he] at h
    exact (by have := pair_le a b; omega)
  · have he : ({a, b, b} : Set V) = {a, b} := by ext; simp
    rw [he] at h
    exact (by have := pair_le a b; omega)

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of the first triangle of a reflection has a matched partner in the second,
and no other vertex of the first triangle is adjacent to that partner. -/
private theorem reflection_partner [Finite V] {G : SimpleGraph V} {a₀ a₁ a₂ b₀ b₁ b₂ u : V}
    (h : IsReflectionOfTriangle G a₀ a₁ a₂ b₀ b₁ b₂)
    (hu : u ∈ ({a₀, a₁, a₂} : Set V)) :
    ∃ v ∈ ({b₀, b₁, b₂} : Set V), G.Adj u v ∧
      ∀ w ∈ ({a₀, a₁, a₂} : Set V), w ≠ u → ¬ G.Adj w v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, hB, _, hcross⟩ := h
  obtain ⟨hb₀₁, hb₀₂, hb₁₂⟩ := triple_distinct hB.1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · refine ⟨b₀, by simp, (hcross _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    intro w hw hne hadj
    rcases (hcross w hw b₀ (by simp)).mp hadj with hw | hw | hw
    · exact hne hw.1
    · exact hb₀₁ hw.2
    · exact hb₀₂ hw.2
  · refine ⟨b₁, by simp,
      (hcross _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro w hw hne hadj
    rcases (hcross w hw b₁ (by simp)).mp hadj with hw | hw | hw
    · exact hb₀₁ hw.2.symm
    · exact hne hw.1
    · exact hb₁₂ hw.2
  · refine ⟨b₂, by simp,
      (hcross _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
    intro w hw hne hadj
    rcases (hcross w hw b₂ (by simp)).mp hadj with hw | hw | hw
    · exact hb₀₂ hw.2.symm
    · exact hb₁₂ hw.2.symm
    · exact hne hw.1

omit [DecidableEq V] [Fintype V] in
/-- A connected set `A` with an attached vertex `s` adjacent to `z` catches the triangle
`{z, p, q}` when `p` and `q` each have a neighbour in `A`. -/
private theorem catches_triangle_of_attached [Finite V] (G : SimpleGraph V) (z p q s : V)
    (A : Set V) (hzp : G.Adj z p) (hzq : G.Adj z q) (hpq : G.Adj p q) (hzs : G.Adj z s)
    (hznep : z ≠ p) (hzneq : z ≠ q) (hpneq : p ≠ q) (hAconn : ConnectedSet G A)
    (hzAmem : z ∉ A) (hpA : p ∉ A) (hqA : q ∉ A) (hsnep : s ≠ p) (hsneq : s ≠ q)
    (hsnb : ∃ g ∈ A, G.Adj s g) (hpnb : ∃ g ∈ A, G.Adj p g) (hqnb : ∃ g ∈ A, G.Adj q g) :
    IsTriangle G ({z, p, q} : Set V) ∧ Catches G (A ∪ {s}) ({z, p, q} : Set V) := by
  have := Fintype.ofFinite V
  classical
  let T : Set V := {z, p, q}
  let F : Set V := A ∪ {s}
  have htri : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, p, q, hznep, hzneq, hpneq, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hzp
    · exact hzq
    · exact hzp.symm
    · exact (huv rfl).elim
    · exact hpq
    · exact hzq.symm
    · exact hpq.symm
    · exact (huv rfl).elim
  have hFT : F ⊆ Tᶜ := by
    rintro g (hg | hg) hgT <;>
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hgT
    · rcases hgT with h | h | h
      · exact hzAmem (h ▸ hg)
      · exact hpA (h ▸ hg)
      · exact hqA (h ▸ hg)
    · have hgs : g = s := by simpa using hg
      subst g
      rcases hgT with h | h | h
      · exact hzs.ne h.symm
      · exact hsnep h
      · exact hsneq h
  have hFconn : ConnectedSet G F := connectedSet_union_singleton hAconn hsnb
  refine ⟨htri, htri, hFconn, Set.disjoint_left.mpr hFT, ?_⟩
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨s, Or.inr rfl, hzs⟩
  · obtain ⟨g, hgA, hg⟩ := hpnb
    exact ⟨g, Or.inl hgA, hg⟩
  · obtain ⟨g, hgA, hg⟩ := hqnb
    exact ⟨g, Or.inl hgA, hg⟩

omit [DecidableEq V] [Fintype V] in
/-- The two partners of a reflection: `z`'s partner is the attached vertex `s`, and the
partner of a second triangle vertex `p` lies in `A` and is adjacent to `s`. -/
private theorem two_partners [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z p q s : V) (A : Set V)
    (hzp : G.Adj z p) (hzq : G.Adj z q) (hpq : G.Adj p q)
    (hzs : G.Adj z s)
    (hznep : z ≠ p) (hzneq : z ≠ q) (hpneq : p ≠ q)
    (hAconn : ConnectedSet G A) (hzA : ∀ g ∈ A, ¬ G.Adj z g)
    (hzAmem : z ∉ A) (hpA : p ∉ A) (hqA : q ∉ A)
    (hsnep : s ≠ p) (hsneq : s ≠ q)
    (hsp : ¬ G.Adj s p) (hsq : ¬ G.Adj s q)
    (hsnb : ∃ g ∈ A, G.Adj s g)
    (hpnb : ∃ g ∈ A, G.Adj p g) (hqnb : ∃ g ∈ A, G.Adj q g)
    (hnorefl : ∀ g ∈ A, ¬ (G.Adj p g ∧ G.Adj s g ∧ ¬ G.Adj q g)) :
    ∃ g ∈ A, G.Adj p g ∧ G.Adj q g := by
  have := Fintype.ofFinite V
  classical
  let T : Set V := {z, p, q}
  let F : Set V := A ∪ {s}
  obtain ⟨htri, hcatch⟩ := catches_triangle_of_attached G z p q s A hzp hzq hpq hzs hznep hzneq
    hpneq hAconn hzAmem hpA hqA hsnep hsneq hsnb hpnb hqnb
  rcases reflection_or_two_neighbours_of_catches G hG T htri F hcatch with
    href | ⟨g, hgF, hcard⟩
  · exfalso
    obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, hTeq, hBsub, hreff⟩ := href
    have hzmem : z ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp [T]
    have hpmem : p ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp [T]
    obtain ⟨v, hvB, hzv, -⟩ := reflection_partner hreff hzmem
    obtain ⟨v', hv'B, hpv', hother'⟩ := reflection_partner hreff hpmem
    have hvs : v = s := by
      rcases hBsub hvB with h | h
      · exact absurd hzv (hzA v h)
      · simpa using h
    subst hvs
    have hv'ne : v' ≠ v := by
      intro he
      exact hother' z hzmem (fun hc => hznep hc) (he ▸ hzv)
    have hv'A : v' ∈ A := by
      rcases hBsub hv'B with h | h
      · exact h
      · exact absurd (by simpa using h : v' = v) hv'ne
    have hadj : G.Adj v' v := by
      obtain ⟨-, htriB, -, -⟩ := hreff
      exact htriB.2 v' hv'B v hvB hv'ne
    have hqmem : q ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp [T]
    exact hnorefl v' hv'A ⟨hpv', hadj.symm, hother' q hqmem (fun hc => hpneq hc.symm)⟩
  · -- some vertex of `F` has two neighbours in the triangle
    have hgA : g ∈ A := by
      rcases hgF with h | h
      · exact h
      · exfalso
        have hgs : g = s := by simpa using h
        rw [hgs] at hcard
        have hsub : (G.neighborSet s ∩ T).Subsingleton := by
          have hkey : ∀ w : V, w ∈ G.neighborSet s ∩ T → w = z := by
            intro w hw
            have hw1 : G.Adj s w := hw.1
            have hw2 := hw.2
            simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hw2
            rcases hw2 with h | h | h
            · exact h
            · exact absurd (h ▸ hw1) hsp
            · exact absurd (h ▸ hw1) hsq
          intro a ha b hb
          exact (hkey a ha).trans (hkey b hb).symm
        have := (Set.ncard_le_one (Set.toFinite _)).mpr hsub
        omega
    have hnz : ¬ (z ∈ G.neighborSet g ∩ T) := by
      rintro ⟨h, -⟩
      exact hzA g hgA h.symm
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hcard
    have hmem : ∀ w : V, w ∈ G.neighborSet g ∩ T → w = p ∨ w = q := by
      intro w hw
      have hw2 := hw.2
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hw2
      rcases hw2 with h | h | h
      · exact absurd (h ▸ hw) hnz
      · exact Or.inl h
      · exact Or.inr h
    have hga : G.Adj g a := ha.1
    have hgb : G.Adj g b := hb.1
    rcases hmem a ha with h | h <;> rcases hmem b hb with h' | h'
    · exact absurd (h.trans h'.symm) hab
    · exact ⟨g, hgA, (h ▸ hga).symm, (h' ▸ hgb).symm⟩
    · exact ⟨g, hgA, (h' ▸ hgb).symm, (h ▸ hga).symm⟩
    · exact absurd (h.trans h'.symm) hab

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`. Let `z` be adjacent to `x₀`, `x₁` and `x₂`, where `x₂` is adjacent to `x₀`
but not to `x₁`, and `x₀`, `x₁` are distinct and nonadjacent. Let `A` be a connected set that misses
`z`, `x₀`, `x₂` and all neighbours of `z`. Suppose no vertex of `A` is adjacent to both `x₀` and
`x₁`, and each of `x₀`, `x₁`, `x₂` has a neighbour in `A`. Then some vertex of `A` is adjacent to
both `x₀` and `x₂`. -/
theorem exists_common_neighbour_first_third [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z x₀ x₁
    x₂ : V) (A : Set V)
    (hzx0 : G.Adj z x₀) (hzx1 : G.Adj z x₁) (hzx2 : G.Adj z x₂)
    (hx20 : G.Adj x₂ x₀) (hx21 : ¬ G.Adj x₂ x₁) (hx01 : ¬ G.Adj x₀ x₁)
    (hx01ne : x₀ ≠ x₁) (hx12ne : x₁ ≠ x₂)
    (hAconn : ConnectedSet G A) (hzA : ∀ g ∈ A, ¬ G.Adj z g)
    (hzAmem : z ∉ A) (hx0A : x₀ ∉ A) (hx2A : x₂ ∉ A)
    (hnoc : ∀ g ∈ A, ¬ (G.Adj x₀ g ∧ G.Adj x₁ g))
    (h0nb : ∃ g ∈ A, G.Adj x₀ g) (h1nb : ∃ g ∈ A, G.Adj x₁ g)
    (h2nb : ∃ g ∈ A, G.Adj x₂ g) :
    ∃ g ∈ A, G.Adj x₀ g ∧ G.Adj x₂ g :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  two_partners G hG z x₀ x₂ x₁ A hzx0 hzx2 hx20.symm hzx1 hzx0.ne hzx2.ne hx20.ne'
    hAconn hzA hzAmem hx0A hx2A (Ne.symm hx01ne) hx12ne
    (fun h => hx01 h.symm) (fun h => hx21 h.symm) h1nb h0nb h2nb
    (fun g hg h => hnoc g hg ⟨h.1, h.2.1⟩)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`. Let `z` be adjacent to `x₀`, `x₁`, `x₂` and `y`, where `y` is adjacent to
`x₀` and `x₁`, `x₂` is adjacent to `x₀` but to neither `x₁` nor `y`, and `x₀`, `x₁` are distinct and
nonadjacent. Let `A` be a connected set that misses these vertices and all neighbours of `z`.
Suppose no vertex of `A` is adjacent to both `x₀` and `x₁`, and each of `x₁`, `x₂` and `y` has a
neighbour in `A`. Then some vertex of `A` is adjacent to both `x₁` and `y`. -/
theorem exists_common_neighbour_second_hub_vertex [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z
    x₀ x₁ x₂ y : V) (A : Set V)
    (hzx1 : G.Adj z x₁) (hzx2 : G.Adj z x₂) (hzy : G.Adj z y)
    (hy0 : G.Adj y x₀) (hy1 : G.Adj y x₁)
    (hx20 : G.Adj x₂ x₀) (hx21 : ¬ G.Adj x₂ x₁) (hx01 : ¬ G.Adj x₀ x₁)
    (h2y : ¬ G.Adj x₂ y) (hx2yne : x₂ ≠ y) (hx12ne : x₁ ≠ x₂) (hx01ne : x₀ ≠ x₁)
    (hAconn : ConnectedSet G A) (hzA : ∀ g ∈ A, ¬ G.Adj z g)
    (hzAmem : z ∉ A) (hx0A : x₀ ∉ A) (hx1A : x₁ ∉ A) (hx2A : x₂ ∉ A) (hyA : y ∉ A)
    (hnoc : ∀ g ∈ A, ¬ (G.Adj x₀ g ∧ G.Adj x₁ g))
    (h1nb : ∃ g ∈ A, G.Adj x₁ g) (hynb : ∃ g ∈ A, G.Adj y g)
    (h2nb : ∃ g ∈ A, G.Adj x₂ g) :
    ∃ g ∈ A, G.Adj x₁ g ∧ G.Adj y g := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  refine two_partners G hG z x₁ y x₂ A hzx1 hzy hy1.symm hzx2 hzx1.ne hzy.ne hy1.ne'
    hAconn hzA hzAmem hx1A hyA (Ne.symm hx12ne) hx2yne hx21 h2y h2nb h1nb hynb ?_
  rintro f hf ⟨hf1, hf2, hfy⟩
  have hf0 : ¬ G.Adj x₀ f := fun h => hnoc f hf ⟨h, hf1⟩
  have hfne0 : f ≠ x₀ := fun h => hx0A (h ▸ hf)
  have hfne1 : f ≠ x₁ := fun h => hx1A (h ▸ hf)
  have hfne2 : f ≠ x₂ := fun h => hx2A (h ▸ hf)
  have hfney : f ≠ y := fun h => hyA (h ▸ hf)
  refine five_hole_absurd (G := G) hBerge
    (x := f) (y := x₂) (z := x₀) (w := y) (t := x₁) ?_
    hf2.symm hx20 hy0.symm hy1 hf1
    (fun h => hf0 h.symm) (fun h => hfy h.symm) h2y hx21 hx01
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, and_true, not_or, not_false_eq_true, List.not_mem_nil, or_false]
  exact ⟨⟨hfne2, hfne0, hfney, hfne1⟩, ⟨hx20.ne, hx2yne, hx12ne.symm⟩,
    ⟨hy0.ne', hx01ne⟩, hy1.ne⟩

end PaperLib.PerfectGraph
