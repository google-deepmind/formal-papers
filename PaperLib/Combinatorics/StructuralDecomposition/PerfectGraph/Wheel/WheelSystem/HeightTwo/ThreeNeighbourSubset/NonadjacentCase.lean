/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OneSidedStrip.AnticompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.FourNeighbourSubset
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.MissesFirstTwo
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NoSharedNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.ParityTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.RemovableVertexNonadjacent
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The case where `x₂` misses `y`

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem fails for `Y`.
This file shows that the only connected subset of `A` that contains neighbours of `x₀`, `x₁` and
`x₂` is `A` itself, in the case where `x₂` is not adjacent to `y`.

## Main results

* `eq_of_connected_subset_of_not_adj_third_term`: the subset is `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A five-element list with exactly its four consecutive edges is an induced path. -/
private theorem isPathList_five {G : SimpleGraph V} {a b c d e : V}
    (hnd : [a, b, c, d, e].Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e)
    (n1 : ¬ G.Adj a c) (n2 : ¬ G.Adj a d) (n3 : ¬ G.Adj a e)
    (n4 : ¬ G.Adj b d) (n5 : ¬ G.Adj b e) (n6 : ¬ G.Adj c e) :
    IsPathList G [a, b, c, d, e] := by
  have key : ∀ i j : ℕ, i < 5 → j < 5 →
      ∀ (hi : i < [a, b, c, d, e].length) (hj : j < [a, b, c, d, e].length),
        (G.Adj ([a, b, c, d, e][i]'hi) ([a, b, c, d, e][j]'hj) ↔
          (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi5 hj5
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true h1 (by decide)
      | exact iff_of_true h2 (by decide)
      | exact iff_of_true h3 (by decide)
      | exact iff_of_true h4 (by decide)
      | exact iff_of_true h1.symm (by decide)
      | exact iff_of_true h2.symm (by decide)
      | exact iff_of_true h3.symm (by decide)
      | exact iff_of_true h4.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false n2 (by decide)
      | exact iff_of_false n3 (by decide)
      | exact iff_of_false n4 (by decide)
      | exact iff_of_false n5 (by decide)
      | exact iff_of_false n6 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
      | exact iff_of_false (fun h => n2 h.symm) (by decide)
      | exact iff_of_false (fun h => n3 h.symm) (by decide)
      | exact iff_of_false (fun h => n4 h.symm) (by decide)
      | exact iff_of_false (fun h => n5 h.symm) (by decide)
      | exact iff_of_false (fun h => n6 h.symm) (by decide)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

omit [Fintype V] [DecidableEq V] in
/-- Three elements forming a set of cardinality three are pairwise distinct. -/
private theorem triple_distinct {a b c : V} (h : ({a, b, c} : Set V).ncard = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have pair_le : ∀ p q : V, ({p, q} : Set V).ncard ≤ 2 := by
    intro p q
    have hh := Set.ncard_insert_le p ({q} : Set V)
    simpa only [Set.ncard_singleton] using hh
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have he : ({a, a, c} : Set V) = {a, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he] at h; have := pair_le a c; omega
  · have he : ({a, b, a} : Set V) = {a, b} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he] at h; have := pair_le a b; omega
  · have he : ({a, b, b} : Set V) = {a, b} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he] at h; have := pair_le a b; omega

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of the first triangle has its matched vertex in a reflection, and it has
no other neighbour in the reflected triangle. -/
private theorem reflection_partner [Finite V] {G : SimpleGraph V} {a₀ a₁ a₂ b₀ b₁ b₂ u : V}
    (h : IsReflectionOfTriangle G a₀ a₁ a₂ b₀ b₁ b₂)
    (hu : u ∈ ({a₀, a₁, a₂} : Set V)) :
    ∃ v ∈ ({b₀, b₁, b₂} : Set V), G.Adj u v ∧
      ∀ w ∈ ({a₀, a₁, a₂} : Set V), w ≠ u → ¬ G.Adj w v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, ⟨hBcard, _⟩, _, hbij⟩ := h
  obtain ⟨hb₀₁, hb₀₂, hb₁₂⟩ := triple_distinct hBcard
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · refine ⟨b₀, by simp, (hbij _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    intro w hw hne hadj
    rcases (hbij w hw b₀ (by simp)).mp hadj with hw | hw | hw
    · exact hne hw.1
    · exact hb₀₁ hw.2
    · exact hb₀₂ hw.2
  · refine ⟨b₁, by simp,
      (hbij _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro w hw hne hadj
    rcases (hbij w hw b₁ (by simp)).mp hadj with hw | hw | hw
    · exact hb₀₁ hw.2.symm
    · exact hne hw.1
    · exact hb₁₂ hw.2
  · refine ⟨b₂, by simp,
      (hbij _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
    intro w hw hne hadj
    rcases (hbij w hw b₂ (by simp)).mp hadj with hw | hw | hw
    · exact hb₀₂ hw.2.symm
    · exact hb₁₂ hw.2.symm
    · exact hne hw.1

omit [DecidableEq V] [Fintype V] in
/-- The set `A ∪ {x₂}` catches the triangle `{z, y, a}` under the reflection hypotheses. -/
private theorem catches_z_y_a_of_endpoint [Finite V] {G : SimpleGraph V}
    {z y x₂ a b f : V} {A : Set V}
    (hzx₂ : G.Adj z x₂) (hzy : G.Adj z y) (hza : G.Adj z a)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hfA : f ∈ A) (hyf : G.Adj y f) (hx₂f : G.Adj x₂ f)
    (hAconn : ConnectedSet G A) (haA : ∃ g ∈ A, G.Adj a g)
    (hzA : ∀ g ∈ A, ¬ G.Adj z g) (hznotA : z ∉ A)
    (hnoc : ∀ g ∈ A, ¬ (G.Adj g a ∧ G.Adj g b))
    (hzne_y : z ≠ y) (hzne_a : z ≠ a) (hyne_a : y ≠ a)
    (hx₂ne_z : x₂ ≠ z) (hx₂ne_y : x₂ ≠ y) (hx₂ne_a : x₂ ≠ a) :
    IsTriangle G ({z, y, a} : Set V) ∧ Catches G (A ∪ {x₂}) ({z, y, a} : Set V) := by
  have := Fintype.ofFinite V
  classical
  let T : Set V := {z, y, a}
  let F : Set V := A ∪ {x₂}
  have htri : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, y, a, hzne_y, hzne_a, hyne_a, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | exact hzy | exact hzy.symm | exact hza | exact hza.symm
            | exact hya | exact hya.symm
  have hyA : y ∉ A := fun hyA => hnoc y hyA ⟨hya, hyb⟩
  have ha_notA : a ∉ A := fun ha => hzA a ha hza
  have hFsub : F ⊆ Tᶜ := by
    intro g hgF hgT
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hgT
    rcases hgF with hgA | hg2
    · rcases hgT with h | h | h
      · exact hznotA (h ▸ hgA)
      · exact hyA (h ▸ hgA)
      · exact ha_notA (h ▸ hgA)
    · have hg : g = x₂ := by simpa using hg2
      subst g
      rcases hgT with h | h | h
      · exact hx₂ne_z h
      · exact hx₂ne_y h
      · exact hx₂ne_a h
  refine ⟨htri, htri, connectedSet_union_singleton hAconn ⟨f, hfA, hx₂f⟩,
    Set.disjoint_left.mpr hFsub, ?_⟩
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨x₂, Or.inr rfl, hzx₂⟩
  · exact ⟨f, Or.inl hfA, hyf⟩
  · obtain ⟨g, hgA, hag⟩ := haA
    exact ⟨g, Or.inl hgA, hag⟩

omit [DecidableEq V] [Fintype V] in
/-- Reflects the triangle `{z, y, a}` into `A ∪ {x₂}` to find a neighbour `g ∈ A \ {f}` of `a`,
`x₂`, and `f` that misses `y` and `b`. -/
private theorem endpoint_reflection [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z y x₂ a b f : V) (A : Set V)
    (hzx₂ : G.Adj z x₂) (hzy : G.Adj z y) (hza : G.Adj z a)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hyx₂ : ¬ G.Adj y x₂)
    (hx₂a : ¬ G.Adj x₂ a) (hfa : ¬ G.Adj f a)
    (hfA : f ∈ A) (hyf : G.Adj y f) (hx₂f : G.Adj x₂ f)
    (hyuniq : ∀ g ∈ A, G.Adj y g → g = f)
    (hAconn : ConnectedSet G A) (haA : ∃ g ∈ A, G.Adj a g)
    (hzA : ∀ g ∈ A, ¬ G.Adj z g) (hznotA : z ∉ A)
    (hnoc : ∀ g ∈ A, ¬ (G.Adj g a ∧ G.Adj g b))
    (hzne_y : z ≠ y) (hzne_a : z ≠ a) (hyne_a : y ≠ a)
    (hx₂ne_z : x₂ ≠ z) (hx₂ne_y : x₂ ≠ y) (hx₂ne_a : x₂ ≠ a) :
    ∃ g ∈ A \ {f}, G.Adj a g ∧ G.Adj x₂ g ∧ G.Adj f g ∧
      ¬ G.Adj y g ∧ ¬ G.Adj b g := by
  have := Fintype.ofFinite V
  classical
  let T : Set V := {z, y, a}
  let F : Set V := A ∪ {x₂}
  obtain ⟨htri, hcatch⟩ := catches_z_y_a_of_endpoint hzx₂ hzy hza hya hyb hfA hyf hx₂f
    hAconn haA hzA hznotA hnoc hzne_y hzne_a hyne_a hx₂ne_z hx₂ne_y hx₂ne_a
  have hnoTwo : ¬ ∃ g ∈ F, 2 ≤ (G.neighborSet g ∩ T).ncard := by
    rintro ⟨g, hgF, hcard⟩
    have hsubsingle : (G.neighborSet g ∩ T).Subsingleton := by
      intro u hu v hv
      rcases hgF with hgA | hg2
      · have hzu : u ≠ z := fun h => hzA g hgA (h ▸ hu.1).symm
        have hzv : v ≠ z := fun h => hzA g hgA (h ▸ hv.1).symm
        have hu' : u = y ∨ u = a :=
          (by simpa [T] using hu.2 : u = z ∨ u = y ∨ u = a).resolve_left hzu
        have hv' : v = y ∨ v = a :=
          (by simpa [T] using hv.2 : v = z ∨ v = y ∨ v = a).resolve_left hzv
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · rfl
        · exact absurd ((hyuniq g hgA hu.1.symm) ▸ hv.1) hfa
        · exact absurd ((hyuniq g hgA hv.1.symm) ▸ hu.1) hfa
        · rfl
      · have hg : g = x₂ := by simpa using hg2
        subst g
        have hu' : u = z := by
          simp only [T] at hu
          rcases hu.2 with rfl | rfl | rfl
          · rfl
          · exact absurd hu.1.symm hyx₂
          · exact absurd hu.1 hx₂a
        have hv' : v = z := by
          simp only [T] at hv
          rcases hv.2 with rfl | rfl | rfl
          · rfl
          · exact absurd hv.1.symm hyx₂
          · exact absurd hv.1 hx₂a
        exact hu'.trans hv'.symm
    have hle : (G.neighborSet g ∩ T).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr hsubsingle
    omega
  rcases reflection_or_two_neighbours_of_catches G hG T htri F hcatch with
    href | htwo
  · obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, hTeq, hBsub, hreff⟩ := href
    have hzT : z ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp [T]
    have hyT : y ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp [T]
    have haT : a ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp [T]
    obtain ⟨bz, hbzB, hzbz, _⟩ := reflection_partner hreff hzT
    obtain ⟨byv, hbyB, hyby, _⟩ := reflection_partner hreff hyT
    obtain ⟨g, hgB, hag, hgonly⟩ := reflection_partner hreff haT
    have hbz : bz = x₂ :=
      (hBsub hbzB).elim (fun h => absurd hzbz (hzA bz h)) Set.mem_singleton_iff.mp
    have hby : byv = f := (hBsub hbyB).elim (fun h => hyuniq byv h hyby)
      (fun h => absurd ((by simpa using h : byv = x₂) ▸ hyby) hyx₂)
    have hzg : ¬ G.Adj z g := hgonly z (by rw [← hTeq]; simp [T]) hzne_a
    have hyg : ¬ G.Adj y g := hgonly y (by rw [← hTeq]; simp [T]) hyne_a
    have hg2 : g ≠ x₂ := fun he => hzg (he ▸ hzx₂)
    have hgA : g ∈ A := (hBsub hgB).elim id (fun h => absurd (by simpa using h) hg2)
    have hgf : g ≠ f := fun he => hyg (he ▸ hyf)
    have hbzg : bz ≠ g := fun he => hg2 (he.symm.trans hbz)
    have hbyg : byv ≠ g := fun he => hgf (he.symm.trans hby)
    have ⟨_, ⟨_, hBadj⟩, _, _⟩ := hreff
    have h2g : G.Adj x₂ g := by rw [← hbz]; exact hBadj bz hbzB g hgB hbzg
    have hfg : G.Adj f g := by rw [← hby]; exact hBadj byv hbyB g hgB hbyg
    exact ⟨g, ⟨hgA, by simpa using hgf⟩, hag, h2g, hfg, hyg,
      fun hbg => hnoc g hgA ⟨hag.symm, hbg.symm⟩⟩
  · exact (hnoTwo htwo).elim

omit [DecidableEq V] [Fintype V] in
/-- Shows that `x 2` is adjacent to the unique neighbour `f` of `y` in `A`, ruling out the
nonadjacent case via the one-sided strip `A ∪ {x 2}` against `{x 0, x 1}`. -/
private theorem adj_third_term_of_unique_hub_neighbour [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A) {f : V} (hfA : f ∈ A)
    (hy2 : ¬ G.Adj y (x 2)) (hyf : G.Adj y f) (hyuniq : ∀ a ∈ A, G.Adj y a → a = f)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hzA : ∀ a ∈ A, ¬ G.Adj z a) (hznotA : z ∉ A)
    (hxiA : ∀ i ≤ 2, x i ∉ A) (hnoc : ∀ a ∈ A, ¬ (G.Adj a (x 0) ∧ G.Adj a (x 1))) :
    G.Adj (x 2) f := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz_ne, hy0_ne, hy1_ne, hy2_ne⟩ := hYsub y hyY
  have ⟨_, hAconn, hA0, hA1, hA2, _, _⟩ := hA
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hxne : ∀ i ≤ 2, x i ≠ z := fun i hi => (hws.notMem_and_ne i hi).2
  have hxij : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := fun i hi j hj hij he =>
    hij (hws.inj i hi j hj he)
  by_contra hx2f
  let B : Set V := A ∪ {x 2}
  let W : Set V := {x 0, x 1}
  have hBconn : ConnectedSet G B := connectedSet_union_singleton hAconn hA2
  have hBW : Disjoint B W := by
    rw [Set.disjoint_left]
    intro v hvB hvW
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hvW
    rcases hvB with hvA | hv2
    · rcases hvW with rfl | rfl
      · exact hxiA 0 (by omega) hvA
      · exact hxiA 1 (by omega) hvA
    · rw [Set.mem_singleton_iff] at hv2; subst v
      rcases hvW with h | h
      · exact hxij 2 (by omega) 0 (by omega) (by omega) h
      · exact hxij 2 (by omega) 1 (by omega) (by omega) h
  have hpath : IsPathList G [x 2, z, y, f] :=
    isPathList_four (nodup_four (hxne 2 (by omega)) hy2_ne.symm
      (fun h => hxiA 2 (by omega) (h ▸ hfA)) hyz_ne.symm
      (fun h => hznotA (h ▸ hfA)) hyf.ne)
      (hzx 2 (by omega)).symm hyz.symm hyf (fun h => hy2 h.symm) hx2f (hzA f hfA)
  have hzW : VertexComplete G z W := by
    rintro v (rfl | rfl)
    · exact hzx 0 (by omega)
    · exact hzx 1 (by omega)
  have hyW : VertexComplete G y W := by
    rintro v (rfl | rfl)
    · exact (hYx0 y hyY).symm
    · exact (hYx1 y hyY).symm
  have hx2nW : ¬ VertexComplete G (x 2) W := fun hc => hx20 (hc (x 0) (Or.inl rfl))
  have hfnW : ¬ VertexComplete G f W := fun hc =>
    hnoc f hfA ⟨hc (x 0) (Or.inl rfl), hc (x 1) (Or.inr rfl)⟩
  have hzB : {g ∈ B | G.Adj z g} = ({x 2} : Set V) := by
    refine setOf_adj_eq_singleton_iff.mpr ⟨Or.inr rfl, hzx 2 (by omega), ?_⟩
    rintro g (hgA | hg2) hzg
    · exact absurd hzg (hzA g hgA)
    · exact Set.mem_singleton_iff.mp hg2
  have hyB : {g ∈ B | G.Adj y g} = ({f} : Set V) := by
    refine setOf_adj_eq_singleton_iff.mpr ⟨Or.inl hfA, hyf, ?_⟩
    rintro g (hgA | hg2) hyg
    · exact hyuniq g hgA hyg
    · exact absurd ((Set.mem_singleton_iff.mp hg2) ▸ hyg) hy2
  have hBdiff : B \ {x 2} = A := by
    ext v
    simp only [B, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ => h.resolve_right hne,
      fun hvA => ⟨Or.inl hvA, fun h => hxiA 2 (by omega) (h.symm ▸ hvA)⟩⟩
  have hWanti : AnticonnectedSet G W :=
    anticonnectedSet_pair (hxij 0 (by omega) 1 (by omega) (by omega)) (x0_not_adj_x1 hws)
  have hzNotBW : z ∉ B ∪ W := by
    rintro ((h | h) | h)
    · exact hznotA h
    · exact hxne 2 (by omega) (Set.mem_singleton_iff.mp h).symm
    · rcases h with h | h
      · exact (hxne 0 (by omega)) h.symm
      · exact (hxne 1 (by omega)) h.symm
  have hyNotBW : y ∉ B ∪ W := by
    rintro ((h | h) | h)
    · exact hnoc y h ⟨(hYx0 y hyY).symm, (hYx1 y hyY).symm⟩
    · exact hy2_ne (Set.mem_singleton_iff.mp h)
    · rcases h with h | h
      · exact hy0_ne h
      · exact hy1_ne h
  obtain ⟨w, hwW, hwanti⟩ := exists_anticomplete_of_strip G hG B W hBW hBconn hWanti
    z y (x 2) f hzNotBW hyNotBW (Or.inr rfl) (Or.inl hfA) hpath hzW hyW hx2nW hfnW hzB hyB
    (by rw [hBdiff]; exact hAconn)
  rw [hBdiff] at hwanti
  rcases hwW with rfl | rfl
  · obtain ⟨a, haA, h0a⟩ := hA0; exact hwanti a haA h0a
  · obtain ⟨a, haA, h1a⟩ := hA1; exact hwanti a haA h1a

omit [DecidableEq V] [Fintype V] in
/-- Finds neighbours `f₀, f₁ ∈ A \ {f}` of `x 0` and `x 1` respectively such that
`[x 0, f₀, f, f₁, x 1]` is an induced path from `x 0` to `x 1`. -/
private theorem exists_five_path_through_unique_neighbour [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A) {f : V} (hfA : f ∈ A)
    (hy2 : ¬ G.Adj y (x 2)) (hyf : G.Adj y f) (hx2f : G.Adj (x 2) f)
    (hyuniq : ∀ a ∈ A, G.Adj y a → a = f)
    (hx20 : ¬ G.Adj (x 2) (x 0)) (hx21 : ¬ G.Adj (x 2) (x 1))
    (hzA : ∀ a ∈ A, ¬ G.Adj z a) (hznotA : z ∉ A)
    (hxiA : ∀ i ≤ 2, x i ∉ A) (hnoc : ∀ a ∈ A, ¬ (G.Adj a (x 0) ∧ G.Adj a (x 1))) :
    ∃ f₀ ∈ A, ∃ f₁ ∈ A, G.Adj (x 0) f₀ ∧ G.Adj (x 1) f₁ ∧
      IsPathFrom G [x 0, f₀, f, f₁, x 1] (x 0) (x 1) := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz_ne, hy0_ne, hy1_ne, hy2_ne⟩ := hYsub y hyY
  have ⟨_, hAconn, hA0, hA1, _, _, _⟩ := hA
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hxne : ∀ i ≤ 2, x i ≠ z := fun i hi => (hws.notMem_and_ne i hi).2
  have hxij : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := fun i hi j hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxAne : ∀ i ≤ 2, ∀ a ∈ A, x i ≠ a := fun i hi a ha hia => hxiA i hi (hia ▸ ha)
  have hzAne : ∀ a ∈ A, z ≠ a := fun a ha hza => hznotA (hza ▸ ha)
  have hy0 : G.Adj y (x 0) := (hYx0 y hyY).symm
  have hy1 : G.Adj y (x 1) := (hYx1 y hyY).symm
  have hfx1 : ¬ G.Adj f (x 1) := by
    intro hfx1
    have hfx0 : ¬ G.Adj f (x 0) := fun h => hnoc f hfA ⟨h, hfx1⟩
    obtain ⟨f₀, hf₀A, hx0f₀, _, hff₀, _, hx1f₀⟩ :=
      endpoint_reflection G hG z y (x 2) (x 0) (x 1) f A
        (hzx 2 (by omega)) hyz.symm (hzx 0 (by omega)) hy0 hy1 hy2 hx20 hfx0 hfA hyf hx2f
        hyuniq hAconn hA0 hzA hznotA hnoc hyz_ne.symm (hxne 0 (by omega)).symm hy0_ne
        (hxne 2 (by omega)) hy2_ne.symm (hxij 2 (by omega) 0 (by omega) (by omega))
    have hnd : ([z, x 1, f, f₀, x 0] : List V).Nodup :=
      nodup_five (hzx 1 (by omega)).ne (hzAne f hfA) (hzAne f₀ hf₀A.1) (hzx 0 (by omega)).ne
        (hxAne 1 (by omega) f hfA) (hxAne 1 (by omega) f₀ hf₀A.1)
        (hxij 1 (by omega) 0 (by omega) (by omega)) (fun h => hf₀A.2 h.symm)
        (hxAne 0 (by omega) f hfA).symm (hxAne 0 (by omega) f₀ hf₀A.1).symm
    exact five_hole_absurd hBerge hnd (hzx 1 (by omega)) hfx1.symm hff₀ hx0f₀.symm
      (hzx 0 (by omega)).symm (hzA f hfA) (hzA f₀ hf₀A.1) hx1f₀
      (fun h => x0_not_adj_x1 hws h.symm) hfx0
  obtain ⟨f₁, hf₁A, hx1f₁, _, hff₁, _, hx0f₁⟩ :=
    endpoint_reflection G hG z y (x 2) (x 1) (x 0) f A
      (hzx 2 (by omega)) hyz.symm (hzx 1 (by omega)) hy1 hy0 hy2 hx21 hfx1 hfA hyf hx2f
      hyuniq hAconn hA1 hzA hznotA (fun g hg h => hnoc g hg ⟨h.2, h.1⟩)
      hyz_ne.symm (hxne 1 (by omega)).symm hy1_ne
      (hxne 2 (by omega)) hy2_ne.symm (hxij 2 (by omega) 1 (by omega) (by omega))
  have hfx0 : ¬ G.Adj f (x 0) := by
    intro hfx0
    have hnd : ([z, x 0, f, f₁, x 1] : List V).Nodup :=
      nodup_five (hzx 0 (by omega)).ne (hzAne f hfA) (hzAne f₁ hf₁A.1) (hzx 1 (by omega)).ne
        (hxAne 0 (by omega) f hfA) (hxAne 0 (by omega) f₁ hf₁A.1)
        (hxij 0 (by omega) 1 (by omega) (by omega)) (fun h => hf₁A.2 h.symm)
        (hxAne 1 (by omega) f hfA).symm (hxAne 1 (by omega) f₁ hf₁A.1).symm
    exact five_hole_absurd hBerge hnd (hzx 0 (by omega)) hfx0.symm hff₁ hx1f₁.symm
      (hzx 1 (by omega)).symm (hzA f hfA) (hzA f₁ hf₁A.1) hx0f₁ (x0_not_adj_x1 hws) hfx1
  obtain ⟨f₀, hf₀A, hx0f₀, _, hff₀, _, hx1f₀⟩ :=
    endpoint_reflection G hG z y (x 2) (x 0) (x 1) f A
      (hzx 2 (by omega)) hyz.symm (hzx 0 (by omega)) hy0 hy1 hy2 hx20 hfx0 hfA hyf hx2f
      hyuniq hAconn hA0 hzA hznotA hnoc hyz_ne.symm (hxne 0 (by omega)).symm hy0_ne
      (hxne 2 (by omega)) hy2_ne.symm (hxij 2 (by omega) 0 (by omega) (by omega))
  have hf₀f₁ : ¬ G.Adj f₀ f₁ := by
    intro hf₀f₁
    have hnd : ([z, x 0, f₀, f₁, x 1] : List V).Nodup :=
      nodup_five (hzx 0 (by omega)).ne (hzAne f₀ hf₀A.1) (hzAne f₁ hf₁A.1) (hzx 1 (by omega)).ne
        (hxAne 0 (by omega) f₀ hf₀A.1) (hxAne 0 (by omega) f₁ hf₁A.1)
        (hxij 0 (by omega) 1 (by omega) (by omega)) hf₀f₁.ne
        (hxAne 1 (by omega) f₀ hf₀A.1).symm (hxAne 1 (by omega) f₁ hf₁A.1).symm
    exact five_hole_absurd hBerge hnd (hzx 0 (by omega)) hx0f₀ hf₀f₁ hx1f₁.symm
      (hzx 1 (by omega)).symm (hzA f₀ hf₀A.1) (hzA f₁ hf₁A.1) hx0f₁
      (x0_not_adj_x1 hws) (fun h => hx1f₀ h.symm)
  have hf₀ne₁ : f₀ ≠ f₁ := fun heq => hnoc f₀ hf₀A.1 ⟨hx0f₀.symm, (heq ▸ hx1f₁).symm⟩
  refine ⟨f₀, hf₀A.1, f₁, hf₁A.1, hx0f₀, hx1f₁, ?_, rfl, rfl⟩
  exact isPathList_five
    (nodup_five (hxAne 0 (by omega) f₀ hf₀A.1) (hxAne 0 (by omega) f hfA)
      (hxAne 0 (by omega) f₁ hf₁A.1) (hxij 0 (by omega) 1 (by omega) (by omega))
      (Set.mem_singleton_iff.not.mp hf₀A.2) hf₀ne₁ (hxAne 1 (by omega) f₀ hf₀A.1).symm
      (fun h => hf₁A.2 h.symm) (hxAne 1 (by omega) f hfA).symm
      (hxAne 1 (by omega) f₁ hf₁A.1).symm)
    hx0f₀ hff₀.symm hff₁ hx1f₁.symm (fun h => hfx0 h.symm) hx0f₁ (x0_not_adj_x1 hws)
    hf₀f₁ (fun h => hx1f₀ h.symm) hfx1

omit [DecidableEq V] [Fintype V] in
/-- Transfers the alternative from `third_term_complete_or_rim_path` onto the five-vertex path
`Q = [x 0, f₀, f, f₁, x 1]` whose interior equals `A`. -/
private theorem wheel_alternative_of_five_path [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' →
        HeightTwoConclusion G z A₀ x Y') ∧ HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    {f₀ f f₁ : V} (hf₀A : f₀ ∈ A) (hfA : f ∈ A) (hf₁A : f₁ ∈ A)
    (hQ : IsPathFrom G [x 0, f₀, f, f₁, x 1] (x 0) (x 1))
    (hBQeq : {w : V | w ∈ interior [x 0, f₀, f, f₁, x 1]} = A)
    (hzA : ∀ a ∈ A, ¬ G.Adj z a) (hznotA : z ∉ A)
    (hnoc : ∀ a ∈ A, ¬ (G.Adj a (x 0) ∧ G.Adj a (x 1))) :
    VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: [x 0, f₀, f, f₁, x 1]) (Y \ {y}) ∧
        ∃ c ∈ interior [x 0, f₀, f, f₁, x 1], ∃ d ∈ interior [x 0, f₀, f, f₁, x 1], c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hxne : ∀ i ≤ 2, x i ≠ z := fun i hi => (hws.notMem_and_ne i hi).2
  have hxij : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := fun i hi j hj hij he =>
    hij (hws.inj i hi j hj he)
  let Q : List V := [x 0, f₀, f, f₁, x 1]
  have hQint : ∀ w ∈ interior Q, w ∈ A := fun w hw => hBQeq ▸ hw
  have hYA : ∀ w ∈ Y, w ∉ A := fun w hwY hwA =>
    hnoc w hwA ⟨(hYx0 w hwY).symm, (hYx1 w hwY).symm⟩
  have hzQ : z ∉ Q := by
    intro hzmem
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hzmem
    rcases hzmem with h | h | h | h | h
    · exact hxne 0 (by omega) h.symm
    · exact hznotA (h ▸ hf₀A)
    · exact hznotA (h ▸ hfA)
    · exact hznotA (h ▸ hf₁A)
    · exact hxne 1 (by omega) h.symm
  by_cases hYempty : Y \ {y} = ∅
  · left; rw [hYempty]; intro w hw; exact (Set.notMem_empty w hw).elim
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      with hleft | ⟨hzY, P, hP, hPint, hcard⟩
  · exact Or.inl hleft.1
  · right
    have hanti : AnticonnectedSet G (Y \ {y}) := hY0.resolve_left hYempty
    have hQhole : IsHoleList G (z :: Q) :=
      isHoleList_of_path_add_vertex hQ (by simp [pathLength, Q])
        (hzx 0 (by omega)) (hzx 1 (by omega)) hzQ (fun w hw => hzA w (hQint w hw))
    have hdisj : ∀ v ∈ z :: Q, v ∉ Y \ {y} := by
      intro v hv hvY0
      have ⟨hvz, hv0, hv1, _⟩ := hYsub v hvY0.1
      rcases List.mem_cons.mp hv with h | hvQ
      · exact hvz h
      · simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hvQ
        rcases hvQ with h | h | h | h | h
        · exact hv0 h
        · exact hYA v hvY0.1 (h ▸ hf₀A)
        · exact hYA v hvY0.1 (h ▸ hfA)
        · exact hYA v hvY0.1 (h ▸ hf₁A)
        · exact hv1 h
    have hedge0 : EdgeComplete G (Y \ {y}) z (x 0) :=
      ⟨hzx 0 (by omega), fun w hw => hzY w hw.1, fun w hw => hYx0 w hw.1⟩
    have hedge1 : EdgeComplete G (Y \ {y}) z (x 1) :=
      ⟨hzx 1 (by omega), fun w hw => hzY w hw.1, fun w hw => hYx1 w hw.1⟩
    obtain ⟨_, u, huP, v, hvP, -, huv⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
      {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧ EdgeComplete G (Y \ {y}) u v}.ncard ≠ 0)
    have hmap : ∀ w ∈ P, w ∈ Q := by
      intro w hwP
      by_cases hw0 : w = x 0
      · subst w; simp [Q]
      by_cases hw1 : w = x 1
      · subst w; simp [Q]
      have hwI : w ∈ interior P := (mem_interior_iff_of_pathFrom hP).mpr ⟨hwP, hw0, hw1⟩
      exact interior_subset (Set.mem_ofPred.mp (hBQeq.symm ▸ hPint w hwI))
    have huQ := hmap u huP
    have hvQ := hmap v hvP
    have huz : u ≠ z := fun h => hzQ (h ▸ huQ)
    have hvz : v ≠ z := fun h => hzQ (h ▸ hvQ)
    have hwheelEdges : ∃ a b c d : V,
        a ∈ z :: Q ∧ b ∈ z :: Q ∧ c ∈ z :: Q ∧ d ∈ z :: Q ∧
        EdgeComplete G (Y \ {y}) a b ∧ EdgeComplete G (Y \ {y}) c d ∧
        a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
      by_cases hu0 : u = x 0
      · have hv1 : v ≠ x 1 := fun hv1 => x0_not_adj_x1 hws (hu0 ▸ hv1 ▸ huv.1)
        have hu1 : u ≠ x 1 := fun h =>
          hxij 0 (by omega) 1 (by omega) (by omega) (hu0.symm.trans h)
        exact ⟨u, v, z, x 1, List.mem_cons_of_mem z huQ, List.mem_cons_of_mem z hvQ,
          by simp, by simp [Q], huv, hedge1, huz, hu1, hvz, hv1⟩
      · by_cases hv0 : v = x 0
        · have hu1 : u ≠ x 1 := fun hu1 => x0_not_adj_x1 hws (hu1 ▸ hv0 ▸ huv.1.symm)
          have hv1 : v ≠ x 1 := fun h =>
            hxij 0 (by omega) 1 (by omega) (by omega) (hv0.symm.trans h)
          exact ⟨v, u, z, x 1, List.mem_cons_of_mem z hvQ, List.mem_cons_of_mem z huQ,
            by simp, by simp [Q], ⟨huv.1.symm, huv.2.2, huv.2.1⟩, hedge1, hvz, hv1, huz, hu1⟩
        · exact ⟨u, v, z, x 0, List.mem_cons_of_mem z huQ, List.mem_cons_of_mem z hvQ,
            by simp, by simp [Q], huv, hedge0, huz, hu0, hvz, hv0⟩
    refine ⟨⟨hQhole, by simp [holeLength], Set.nonempty_iff_ne_empty.mpr hYempty, hanti,
      hdisj, hwheelEdges⟩, ?_⟩
    obtain ⟨c, hcP, d, hdP, hcd, hc, hd⟩ := exists_two_complete_interior hws hA.1 hP hPint hcard
    exact ⟨c, Set.mem_ofPred.mp (hBQeq.symm ▸ hPint c hcP),
      d, Set.mem_ofPred.mp (hBQeq.symm ▸ hPint d hdP), hcd, hc, hd⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Suppose `x₂` is not adjacent to `y`. If `F ⊆ A` is connected and contains neighbours
of `x₀`, `x₁` and `x₂`, then `F = A`. -/
theorem eq_of_connected_subset_of_not_adj_third_term [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (h2y : ¬ G.Adj (x 2) y) :
    ∀ F : Set V, F ⊆ A → ConnectedSet G F →
      (∃ a ∈ F, G.Adj (x 0) a) → (∃ a ∈ F, G.Adj (x 1) a) → (∃ a ∈ F, G.Adj (x 2) a) →
      F = A := by
  have := Fintype.ofFinite V
  classical
  intro F hFA hFconn hF0 hF1 hF2
  by_contra hFne
  have ⟨hAA1, _, _, _, _, hAynbr, _⟩ := hA
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hzA : ∀ a ∈ A, ¬ G.Adj z a := fun a ha => wheelSystemA_no_z a (hAA1 ha)
  have hxiA : ∀ i ≤ 2, x i ∉ A := fun i hi hmem => hzA (x i) hmem (hzx i hi)
  have hznotA : z ∉ A := by
    intro hzmem
    refine not_vertexComplete_of_mem_wheelSystemA z (hAA1 hzmem) ?_
    rw [wheelSystemX_one_eq_pair]
    rintro v (rfl | rfl)
    · exact hzx 0 (by omega)
    · exact hzx 1 (by omega)
  have hnoc : ∀ a ∈ A, ¬ (G.Adj a (x 0) ∧ G.Adj a (x 1)) := by
    intro a ha hc
    refine not_vertexComplete_of_mem_wheelSystemA a (hAA1 ha) ?_
    rw [wheelSystemX_one_eq_pair]
    rintro v (rfl | rfl)
    · exact hc.1
    · exact hc.2
  obtain ⟨f, ⟨hfA, _⟩, _, y₀, hy₀Y, hy₀2, hy₀anti⟩ :=
    exists_removable_vertex_of_not_adj G z A₀ x Y y hyY
      (fun h : G.Adj y (x 2) => h2y h.symm) A hA hAmin F hFA hFconn hFne hF0 hF1 hF2
  obtain ⟨a₀, ha₀A, hy₀a₀⟩ := hAynbr y₀ hy₀Y hy₀2
  have hy₀uniq : ∀ a ∈ A, G.Adj y₀ a → a = f := fun a haA hadj =>
    by_contra fun hne => hy₀anti a ⟨haA, hne⟩ hadj
  have hy₀f : G.Adj y₀ f := (hy₀uniq a₀ ha₀A hy₀a₀) ▸ hy₀a₀
  have hy₀eq : y₀ = y := by
    by_contra hne
    have hy₀Y0 : y₀ ∈ Y \ {y} := ⟨hy₀Y, hne⟩
    rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
        with hleft | ⟨-, P, hP, hPint, hcard⟩
    · exact hy₀2 (hleft.1 y₀ hy₀Y0).symm
    · obtain ⟨c, hcI, d, hdI, hcd, hcY, hdY⟩ :=
        exists_two_complete_interior hws hAA1 hP hPint hcard
      exact hcd ((hy₀uniq c (hPint c hcI) (hcY y₀ hy₀Y0).symm).trans
        (hy₀uniq d (hPint d hdI) (hdY y₀ hy₀Y0).symm).symm)
  subst y₀
  obtain ⟨hx20, hx21⟩ := not_adj_first_two_of_not_adj_hub_vertex G hG z A₀ hframe x hws Y hHyp
    ih y hyY hyz hY0 A hA hAmin hcex (fun h => hy₀2 h.symm)
  have hx2f : G.Adj (x 2) f := adj_third_term_of_unique_hub_neighbour hG hws hHyp hyY hyz hA hfA
    hy₀2 hy₀f hy₀uniq hx20 hzA hznotA hxiA hnoc
  obtain ⟨f₀, hf₀A, f₁, hf₁A, hx0f₀, hx1f₁, hQ⟩ :=
    exists_five_path_through_unique_neighbour hG hws hHyp hyY hyz hA hfA hy₀2 hy₀f hx2f hy₀uniq
      hx20 hx21 hzA hznotA hxiA hnoc
  let Q : List V := [x 0, f₀, f, f₁, x 1]
  have hQint : {w : V | w ∈ interior Q} ⊆ A := by
    intro w hw
    have hw' : w = f₀ ∨ w = f ∨ w = f₁ := by simpa [Q, interior] using hw
    rcases hw' with rfl | rfl | rfl
    · exact hf₀A
    · exact hfA
    · exact hf₁A
  have hBQeq : {w : V | w ∈ interior Q} = A :=
    eq_of_connected_subset_with_four_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0
      A hA hAmin {w : V | w ∈ interior Q} hQint (connectedSet_interior hQ)
      ⟨f₀, by simp [Q, interior], hx0f₀⟩ ⟨f₁, by simp [Q, interior], hx1f₁⟩
      ⟨f, by simp [Q, interior], hx2f⟩ ⟨f, by simp [Q, interior], hy₀f⟩
  have hchoice := wheel_alternative_of_five_path hG hframe hws hHyp ih hyY hyz hY0 hA
    hf₀A hfA hf₁A hQ hBQeq hzA hznotA hnoc
  exact not_both_adj_path_interior G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
    hAmin hcex Q hQ hQint (by simp [Q]) hchoice
      ⟨⟨f, by simp [Q, interior], hx2f⟩, ⟨f, by simp [Q, interior], hy₀f⟩⟩

end PaperLib.PerfectGraph
