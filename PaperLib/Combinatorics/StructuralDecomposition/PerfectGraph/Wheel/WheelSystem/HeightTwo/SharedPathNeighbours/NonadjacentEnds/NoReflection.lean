/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleCatching
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.ReflectionAntihole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No reflection of the triangle

Both cases of shared path neighbours use the result on catching a triangle. A reflection of the
triangle would give an antihole of length six with three vertices on a long hole, so there is none.
Then unique neighbours force an adjacency. In particular `y` is adjacent to `x₂` or to `pₙ`.

## Main results

* `not_exists_reflection_of_hole`: no reflection
* `adj_unique_neighbour_of_catches`: an adjacency from catching
* `adj_third_term_or_last`: `y` sees `x₂` or `pₙ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆` and let `C` be a hole of length more than four. Let `a`, `b` and `q` be
distinct vertices of `C`, where `q` is the only neighbour of `b` in `F`. Then `F` contains no
reflection of the triangle `{a, b, y}`. -/
theorem not_exists_reflection_of_hole [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} (hC : IsHoleList G C) (hClen : 4 < holeLength C)
    {a b y q : V} {F : Set V} (haC : a ∈ C) (hbC : b ∈ C) (hqC : q ∈ C)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (huniq : ∀ v ∈ F, G.Adj b v → v = q) :
    ¬ ∃ a₁ a₂ a₃ b₁ b₂ b₃ : V, ({a,b,y} : Set V) = {a₁,a₂,a₃} ∧
      ({b₁,b₂,b₃} : Set V) ⊆ F ∧ IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃ := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨a₁, a₂, a₃, b₁, b₂, b₃, hT, hBF, hR⟩
  have hD := isAntiholeList_of_reflection hR
  have hmemT : ∀ v ∈ ({a₁,a₂,a₃} : Set V), v ∈ [a₁,b₂,a₃,b₁,a₂,b₃] := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv | hv <;> simp [hv]
  have hmemB : ∀ v ∈ ({b₁,b₂,b₃} : Set V), v ∈ [a₁,b₂,a₃,b₁,a₂,b₃] := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv | hv <;> simp [hv]
  have hbT : b ∈ ({a₁,a₂,a₃} : Set V) := by rw [← hT]; simp
  obtain ⟨_, _, _, hRmatch⟩ := hR
  have hbmate : ∃ v ∈ ({b₁,b₂,b₃} : Set V), G.Adj b v := by
    rcases hbT with hb | hb | hb
    · exact ⟨b₁, by simp, (hRmatch b (by simp [hb]) b₁ (by simp)).mpr (Or.inl ⟨hb, rfl⟩)⟩
    · exact ⟨b₂, by simp, (hRmatch b (by simp [hb]) b₂ (by simp)).mpr (Or.inr (Or.inl ⟨hb, rfl⟩))⟩
    · exact ⟨b₃, by simp, (hRmatch b (by simp [hb]) b₃ (by simp)).mpr (Or.inr (Or.inr ⟨hb, rfl⟩))⟩
  obtain ⟨v, hv, hbv⟩ := hbmate
  have hqB : q ∈ ({b₁,b₂,b₃} : Set V) := huniq v (hBF hv) hbv ▸ hv
  have hsub : ({a,b,q} : Set V) ⊆
      {v : V | v ∈ C} ∩ {v : V | v ∈ [a₁,b₂,a₃,b₁,a₂,b₃]} := by
    intro v hv
    rcases hv with hv | hv | hv
    · rw [hv]
      exact ⟨haC, hmemT a (by rw [← hT]; simp)⟩
    · rw [hv]
      exact ⟨hbC, hmemT b (by rw [← hT]; simp)⟩
    · rw [hv]
      exact ⟨hqC, hmemB q hqB⟩
  have h3 : ({a,b,q} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, haq]), Set.ncard_pair hbq]
  have hcard := ncard_hole_inter_antihole_le_two G hG C _ hC hClen hD
      (by simp [holeLength])
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇` and let `F` catch the triangle `{a, b, y}` with no reflection of it. If `u ≠
q` are the unique neighbours in `F` of `a` and of `b`, then `y` is adjacent to `u` or to `q`. -/
theorem adj_unique_neighbour_of_catches [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {a b y u q : V} {F : Set V} (hcatch : Catches G F ({a,b,y} : Set V))
    (huniqA : ∀ v ∈ F, G.Adj a v → v = u)
    (huniqB : ∀ v ∈ F, G.Adj b v → v = q) (huq : u ≠ q)
    (hnoR : ¬ ∃ a₁ a₂ a₃ b₁ b₂ b₃ : V, ({a,b,y} : Set V) = {a₁,a₂,a₃} ∧
      ({b₁,b₂,b₃} : Set V) ⊆ F ∧ IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    G.Adj y u ∨ G.Adj y q := by
  classical
  have := Fintype.ofFinite V
  rcases reflection_or_two_neighbours_of_catches G hG _ hcatch.1 F
    hcatch with hR | ⟨v, hv, htwo⟩
  · exact (hnoR hR).elim
  · by_contra hn
    push Not at hn
    obtain ⟨r, hr, s, hs, hrs⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp htwo
    have hrT : r = a ∨ r = b ∨ r = y := hr.2
    have hsT : s = a ∨ s = b ∨ s = y := hs.2
    have hrv : G.Adj r v := hr.1.symm
    have hsv : G.Adj s v := hs.1.symm
    rcases hrT with hr | hr | hr <;> rcases hsT with hs | hs | hs
    all_goals rw [hr] at hrv
    all_goals rw [hs] at hsv
    all_goals first
      | exact hrs (hr.trans hs.symm)
      | exact huq ((huniqA v hv hrv).symm.trans (huniqB v hv hsv))
      | exact huq ((huniqA v hv hsv).symm.trans (huniqB v hv hrv))
      | exact hn.1 (huniqA v hv hrv ▸ hsv)
      | exact hn.1 (huniqA v hv hsv ▸ hrv)
      | exact hn.2 (huniqB v hv hrv ▸ hsv)
      | exact hn.2 (huniqB v hv hsv ▸ hrv)

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `y` is adjacent to `z`, `x₂` is not
adjacent to `x₁`, and `x₂` and `y` both have neighbours in the interior of `P`. Then `y` is adjacent
to `x₂` or to `pₙ`. The set `{x₂, p₁, …, pₙ}` is connected and catches the triangle `{z, x₁, y}`. -/
theorem adj_third_term_or_last [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1)) (hP5 : 5 ≤ P.length)
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hx21 : ¬ G.Adj (x 2) (x 1))
    (hboth : (∃ w ∈ interior P, G.Adj (x 2) w) ∧
      (∃ w ∈ interior P, G.Adj y w)) :
    G.Adj y (x 2) ∨ G.Adj y (P[P.length - 2]'(by omega)) := by
  classical
  have := Fintype.ofFinite V
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨hYsub, _, _, hYx1, _, _⟩ := hHyp
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  obtain ⟨_, _, _, hyx2⟩ := hYsub y hyY
  let q := P[P.length - 2]'(by omega)
  have hqI : q ∈ interior P :=
    getElem_mem_interior hPl (by omega) (by omega) (by omega)
  have hqP := interior_subset hqI
  obtain ⟨hzP, hx2P, hC, _⟩ := rim_path_facts hBerge hws Set.Subset.rfl hP hPI (by omega)
  have hYout := not_mem_hub_of_mem_path hHyp Set.Subset.rfl hP hPI
  have hzb := hws.adj 1 (by omega)
  have hby := hYx1 y hyY
  have hbq : G.Adj (x 1) q := by
    dsimp only [q]
    rw [← getElem_last_of_getLast? hPlast (by omega)]
    exact (path_adj_iff hPl (by omega) (by omega)).mpr (by omega)
  let F : Set V := {v | v ∈ interior P} ∪ {x 2}
  have hIconn : ConnectedSet G {v | v ∈ interior P} := by
    rw [interior_eq_drop_take]
    exact connectedSet_setOf_mem_of_isChain
      (((isChain_of_isPathList hPl).drop 1).take (P.length - 2))
  have hFconn : ConnectedSet G F := connectedSet_union_singleton hIconn hboth.1
  have hT : IsTriangle G ({z, x 1, y} : Set V) := by
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem (by simp [hzb.ne, hyz.ne.symm]), Set.ncard_pair hby.ne]
    · intro a ha b hb hab
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first
        | exact (hab rfl).elim | assumption | exact hzb.symm | exact hyz.symm
        | exact hby.symm
  have hdisj : Disjoint F ({z,x 1,y} : Set V) := by
    apply Set.disjoint_left.mpr
    intro v hv hvT
    rcases hv with hv | hv
    · have hvP := interior_subset hv
      rcases hvT with hvz | hvb | hvy
      · exact hzP (hvz ▸ hvP)
      · exact ((mem_interior_iff_of_pathFrom hP).mp hv).2.2 hvb
      · exact hYout v hvP (hvy ▸ hyY)
    · have hv2 : v = x 2 := hv
      rw [hv2] at hvT
      rcases hvT with hvz | hvb | hvy
      · exact (hws.notMem_and_ne 2 le_rfl).2 hvz
      · have := hws.inj 2 le_rfl 1 (by omega) hvb
        omega
      · exact hyx2 hvy.symm
  have hcatch : Catches G F ({z,x 1,y} : Set V) := by
    refine ⟨hT, hFconn, hdisj, ?_⟩
    intro v hv
    rcases hv with hv | hv | hv
    · rw [hv]
      exact ⟨x 2, Or.inr rfl, hws.adj 2 le_rfl⟩
    · rw [hv]
      exact ⟨q, Or.inl hqI, hbq⟩
    · rw [hv]
      obtain ⟨w, hw, hyw⟩ := hboth.2
      exact ⟨w, Or.inl hw, hyw⟩
  have huniqA : ∀ v ∈ F, G.Adj z v → v = x 2 := by
    intro v hv hzv
    rcases hv with hv | hv
    · exact (wheelSystemA_no_z v (hPI v hv) hzv).elim
    · exact hv
  have huniqB : ∀ v ∈ F, G.Adj (x 1) v → v = q := by
    intro v hv hbv
    rcases hv with hv | hv
    · obtain ⟨k, hk, hk1, hkn, hkv⟩ := exists_getElem_of_mem_interior hPl hv
      have hlast := getElem_last_of_getLast? hPlast (by omega)
      have hadj : G.Adj (P[P.length-1]'(by omega)) (P[k]'hk) := by rwa [hlast, hkv]
      have hkq : k = P.length - 2 := by
        have := (path_adj_iff hPl (by omega) hk).mp hadj
        omega
      exact hkv.symm.trans (hPnd.getElem_inj_iff.mpr hkq)
    · exact (hx21 (hv ▸ hbv.symm)).elim
  apply adj_unique_neighbour_of_catches hG hcatch huniqA huniqB
    (fun he => hx2P (he ▸ hqP))
  apply not_exists_reflection_of_hole hF6 hC (by simp only [holeLength, List.length_cons]; omega)
    (by simp) (by simp [mem_of_getLast?_eq_some hPlast]) (by simp [hqP])
    hzb.ne (fun he => hzP (he ▸ hqP)) hbq.ne huniqB

end PaperLib.PerfectGraph
