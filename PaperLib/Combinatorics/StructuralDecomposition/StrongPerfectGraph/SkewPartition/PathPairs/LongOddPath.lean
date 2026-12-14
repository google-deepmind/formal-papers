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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.OddPathInComponent
import Mathlib.Tactic.TypeStar

/-!
# A long odd path gives path pairs

If some component of `A` and some anticomponent of `B` carry an odd path of length at least five
with ends in the anticomponent and interior in the component, then every component and anticomponent
form a path pair. The Roussel–Rubio lemma gives leaps in the other anticomponents, and odd paths
move between components.

## Main results

* `isPathPair_of_long_odd_path`: every pair is a path pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- From a long odd path `P` with ends in `B₁` and interior in `A₁`, every anticomponent `B'` of
`B` contains two nonadjacent vertices joined by an odd path with interior in `A`. -/
private theorem exists_odd_path_in_anticomponent [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B A₁ B₁ B' : Set V} (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁) (hB' : IsAnticomponent G B B')
    {P : List V} {u v : V} (hu : u ∈ B₁) (hv : v ∈ B₁)
    (hP : IsPathFrom G P u v) (hPint : ∀ x ∈ interior P, x ∈ A₁)
    (hPodd : Odd (pathLength P)) (hPlen : 5 ≤ pathLength P) :
    ∃ (u' v' : V) (Q : List V), u' ∈ B' ∧ v' ∈ B' ∧ ¬ G.Adj u' v' ∧
      IsPathFrom G Q u' v' ∧ (∀ x ∈ interior Q, x ∈ A) ∧ Odd (pathLength Q) := by
  classical
  have hPlist : IsPathList G P := hP.isPathList
  have hlen6 : 6 ≤ P.length := by have := length_eq_pathLength_add_one hPlist; omega
  have h0 : P[0]'(by omega) = u := getElem_zero_of_head? hP.head?_eq (by omega)
  have hlast : P[P.length - 1]'(by omega) = v := getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have hnadjuv : ¬ G.Adj u v := by rw [← h0, ← hlast]; exact path_ends_not_adj hPlist (by omega)
  by_cases hBB : B' = B₁
  · subst hBB
    exact ⟨u, v, P, hu, hv, hnadjuv, hP, fun x hx => hA₁.1 (hPint x hx), hPodd⟩
  have hdisj : Disjoint B₁ B' := disjoint_of_isComponent Gᶜ hB₁ hB' (fun he => hBB he.symm)
  have huB' : u ∉ B' := Set.disjoint_left.mp hdisj hu
  have hvB' : v ∉ B' := Set.disjoint_left.mp hdisj hv
  have hPB' : ∀ w ∈ P, w ∉ B' := fun w hw => by
    by_cases hwu : w = u
    · exact hwu ▸ huB'
    by_cases hwv : w = v
    · exact hwv ▸ hvB'
    have hwi : w ∈ interior P := (mem_interior_iff_of_pathFrom hP).mpr ⟨hw, hwu, hwv⟩
    exact fun h => Set.disjoint_left.mp hAB.2.1 (hA₁.1 (hPint w hwi)) (hB'.1 h)
  have hucomp : VertexComplete G u B' := vertexComplete_of_notMem_anticomponent hB' (hB₁.1 hu) huB'
  have hvcomp : VertexComplete G v B' := vertexComplete_of_notMem_anticomponent hB' (hB₁.1 hv) hvB'
  rcases completeEdge_or_leap_or_short_antipath G hG B' hB'.2.1 P u v hP hPB' hPodd
      hucomp hvcomp with hc1 | ⟨-, a, haB', b, hbB', hleap⟩ | ⟨h3, -⟩
  · exfalso
    obtain ⟨x, hx, y, hy, hadj, hxc, hyc⟩ := hc1
    have hend : ∀ z ∈ P, VertexComplete G z B' → z = u ∨ z = v := fun z hz hzc => by
      by_contra hcon; push Not at hcon
      exact hnl ⟨hAB, Or.inr ⟨z, hA₁.1 (hPint z ((mem_interior_iff_of_pathFrom hP).mpr
        ⟨hz, hcon.1, hcon.2⟩)), B', hB', hzc⟩⟩
    rcases hend x hx hxc with rfl | rfl <;> rcases hend y hy hyc with rfl | rfl
    · exact G.irrefl hadj
    · exact hnadjuv hadj
    · exact hnadjuv hadj.symm
    · exact G.irrefl hadj
  · obtain ⟨-, -, hab, hnab, hAd, hBd⟩ := hleap
    have hIP : IsPathFrom G (interior P) (P[1]'(by omega)) (P[P.length - 2]'(by omega)) :=
      isPathFrom_interior hPlist (by omega)
    have hsu : G.Adj a (P[1]'(by omega)) := (hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    have htv : G.Adj b (P[P.length - 2]'(by omega)) :=
      (hBd (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))
    have hsother : ∀ x ∈ interior P, x ≠ (P[1]'(by omega)) → ¬ G.Adj a x := by
      intro x hx hxne hadj
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hPlist hx
      have hc := (hAd k hk).mp hadj
      have hkne : k ≠ 1 := fun h => hxne (by subst h; rfl)
      omega
    have htother : ∀ x ∈ interior P, x ≠ (P[P.length - 2]'(by omega)) → ¬ G.Adj b x := by
      intro x hx hxne hadj
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hPlist hx
      have hc := (hBd k hk).mp hadj
      have hkne : k ≠ P.length - 2 := fun h => hxne (by subst h; rfl)
      omega
    have hW : IsPathFrom G (a :: (interior P ++ [b])) a b :=
      isPathFrom_cons_concat hIP hsu htv hnab hab (fun h => hPB' a (interior_subset h) haB')
        (fun h => hPB' b (interior_subset h) hbB') hsother htother
    have hWlen : pathLength (a :: (interior P ++ [b])) = pathLength P := by
      rw [pathLength_cons_append_singleton, length_interior]; simp only [pathLength]; omega
    have hWint : interior (a :: (interior P ++ [b])) = interior P := by simp [interior]
    exact ⟨a, b, _, haB', hbB', hnab, hW, fun x hx => hA₁.1 (hPint x (hWint ▸ hx)),
      by rw [hWlen]; exact hPodd⟩
  · omega

/-- Let `G` be Berge and `(A, B)` a skew partition that is not loose. Let `A₁` be a component of `A`
and `B₁` an anticomponent of `B`. If there is an odd path of length at least five with ends in `B₁`
and interior in `A₁`, then every component of `A` and every anticomponent of `B` form a path pair.
-/
theorem isPathPair_of_long_odd_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {A B : Set V}
    (hAB : IsSkewPartition G A B) (hnl : ¬ IsLooseSkewPartition G A B)
    {A₁ B₁ : Set V} (hA₁ : IsComponent G A A₁) (hB₁ : IsAnticomponent G B B₁)
    {P : List V} {u v : V} (hu : u ∈ B₁) (hv : v ∈ B₁)
    (hP : IsPathFrom G P u v) (hPint : ∀ x ∈ interior P, x ∈ A₁)
    (hPodd : Odd (pathLength P)) (hPlen : 5 ≤ pathLength P) :
    ∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      IsPathPair G A B A' B' := by
  intro A' B' hA' hB'
  obtain ⟨u', v', Q, hu', hv', hnadj', hQ, hQint, hQodd⟩ :=
    exists_odd_path_in_anticomponent hG hAB hnl hA₁ hB₁ hB' hu hv hP hPint hPodd hPlen
  obtain ⟨R, hR, hRint, hRodd⟩ :=
    exists_odd_path_in_component hG hAB hnl (hB'.1 hu') (hB'.1 hv') hQ hQint hQodd hA'
  exact ⟨hAB, hA', hB', R, u', v', hu', hv', hnadj', hR, hRint, hRodd⟩

end PaperLib.PerfectGraph
