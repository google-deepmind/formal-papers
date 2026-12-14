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
import Mathlib.Tactic.TypeStar

/-!
# The path pair case

In the proof of the kernel theorem, a component of `A` cannot form a path pair with an anticomponent
of `B` other than the one containing `W`. The odd path from the pair and the Roussel–Rubio lemma
would break the balance of `(A₁, W)`.

## Main results

* `false_of_pathPair_balanced`: this case is impossible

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

/-- A leap in `W` for an odd path `P` with interior in `A₁` contradicts the balance of `(A₁, W)`. -/
private theorem false_of_leap_on_path_pair {G : SimpleGraph V} {W A₁ : Set V}
    {P : List V} {a b : V}
    (hPW : ∀ z ∈ P, z ∉ W) (hPint : ∀ x ∈ interior P, x ∈ A₁) (hPodd : Odd (pathLength P))
    (h5 : 5 ≤ pathLength P) (haW : a ∈ W) (hbW : b ∈ W) (hleap : IsLeapForPath G P a b)
    (hbal1 : Balanced G A₁ W) : False := by
  obtain ⟨hPlist, -, hab, hnab, hAd, hBd⟩ := hleap
  have hlenEq : P.length = pathLength P + 1 := length_eq_pathLength_add_one hPlist
  have hIP : IsPathFrom G (interior P) (P[1]'(by omega)) (P[P.length - 2]'(by omega)) :=
    isPathFrom_interior hPlist (by omega)
  have hsu : G.Adj a (P[1]'(by omega)) := (hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have htv : G.Adj b (P[P.length - 2]'(by omega)) :=
    (hBd (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))
  have haP : a ∉ interior P := fun ha => hPW a (interior_subset ha) haW
  have hbP : b ∉ interior P := fun hb => hPW b (interior_subset hb) hbW
  have hsother : ∀ x ∈ interior P, x ≠ (P[1]'(by omega)) → ¬ G.Adj a x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hPlist hx
    have hc := (hAd k hk).mp hadj
    have hkne : k ≠ 1 := fun he => hxne (by subst he; rfl)
    omega
  have htother : ∀ x ∈ interior P, x ≠ (P[P.length - 2]'(by omega)) → ¬ G.Adj b x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hPlist hx
    have hc := (hBd k hk).mp hadj
    have hkne : k ≠ P.length - 2 := fun he => hxne (by subst he; rfl)
    omega
  have hnew : IsPathFrom G (a :: (interior P ++ [b])) a b :=
    isPathFrom_cons_concat hIP hsu htv hnab hab haP hbP hsother htother
  have hnewlen : pathLength (a :: (interior P ++ [b])) = pathLength P := by
    rw [pathLength_cons_append_singleton, length_interior]; simp only [pathLength]; omega
  have hnewint : interior (a :: (interior P ++ [b])) = interior P := by simp [interior]
  exact hbal1.1 a b _ haW hbW hnab hnew
    (fun x hx => hPint x (hnewint ▸ hx)) (by rw [hnewlen]; exact hPodd)

/-- Let `G` be Berge, let `(A, B)` be a skew partition, and let `W` be an anticonnected subset of an
anticomponent `B₁` of `B`. Let `A₁` be a component of `A` with no `W`-complete vertex such that
`(A₁, W)` is balanced. Then `A₁` and an anticomponent `B₂ ≠ B₁` do not form a path pair. -/
theorem false_of_pathPair_balanced [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B W A₁ B₁ B₂ : Set V}
    (hAB : IsSkewPartition G A B) (hWanti : AnticonnectedSet G W) (hWB₁ : W ⊆ B₁)
    (hB₁ : IsAnticomponent G B B₁) (hB₂ : IsAnticomponent G B B₂) (hne : B₂ ≠ B₁)
    (hA₁ : IsComponent G A A₁)
    (hnoWcomp : ∀ v ∈ A₁, ¬ VertexComplete G v W)
    (hbal1 : Balanced G A₁ W)
    (hpair : IsPathPair G A B A₁ B₂) :
    False := by
  classical
  obtain ⟨-, -, -, P, u, v, hu, hv, huv, hP, hPint, hPodd⟩ := hpair
  have hB₂B₁ : Disjoint B₂ B₁ := disjoint_of_isComponent Gᶜ hB₂ hB₁ hne
  have huB₁ : u ∉ B₁ := fun hu' => hB₂B₁.le_bot ⟨hu, hu'⟩
  have hvB₁ : v ∉ B₁ := fun hv' => hB₂B₁.le_bot ⟨hv, hv'⟩
  have hucomp : VertexComplete G u W := fun w hw =>
    vertexComplete_of_notMem_anticomponent hB₁ (hB₂.1 hu) huB₁ w (hWB₁ hw)
  have hvcomp : VertexComplete G v W := fun w hw =>
    vertexComplete_of_notMem_anticomponent hB₁ (hB₂.1 hv) hvB₁ w (hWB₁ hw)
  have hAW : ∀ a ∈ A, a ∉ W := fun _ ha haw => Set.disjoint_left.mp hAB.2.1 ha (hB₁.1 (hWB₁ haw))
  have hPW : ∀ z ∈ P, z ∉ W := fun z hz hzW => by
    by_cases hzint : z ∈ interior P
    · exact hAW z (hA₁.1 (hPint z hzint)) hzW
    · have hends := (mem_interior_iff_of_pathFrom hP).not.mp hzint
      push Not at hends
      by_cases hzu : z = u
      · exact huB₁ (hzu ▸ hWB₁ hzW)
      · exact hvB₁ ((hends hz hzu) ▸ hWB₁ hzW)
  rcases completeEdge_or_leap_or_short_antipath G hG W hWanti P u v hP hPW hPodd
      hucomp hvcomp with hedge | ⟨h5, a, haW, b, hbW, hleap⟩ | hanti
  · obtain ⟨x, hx, y, hy, hxy, hxcomp, hycomp⟩ := hedge
    have only_ends : ∀ z ∈ P, VertexComplete G z W → z = u ∨ z = v := fun z hz hzcomp => by
      by_contra hn; push Not at hn
      exact hnoWcomp z (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hz, hn.1, hn.2⟩)) hzcomp
    rcases only_ends x hx hxcomp with rfl | rfl <;> rcases only_ends y hy hycomp with rfl | rfl
    · exact G.irrefl hxy
    · exact huv hxy
    · exact huv hxy.symm
    · exact G.irrefl hxy
  · exact false_of_leap_on_path_pair hPW hPint hPodd h5 haW hbW hleap hbal1
  · obtain ⟨h3, c, d, hInt, q, hq, hqodd, hqint⟩ := hanti
    have hc : c ∈ A₁ := hPint c (by rw [hInt]; simp)
    have hd : d ∈ A₁ := hPint d (by rw [hInt]; simp)
    have hlen : P.length = 4 := by
      rw [pathLength.eq_1] at h3; have := path_length_pos hP.isPathList; omega
    have hIpath : IsPathList G [c, d] := by
      have h := isPathFrom_interior hP.isPathList (by omega); rw [hInt] at h; exact h.isPathList
    have hcd : G.Adj c d := by
      simpa using (hIpath.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
    exact hbal1.2 c d q hc hd hcd hq hqint hqodd

end PaperLib.PerfectGraph
