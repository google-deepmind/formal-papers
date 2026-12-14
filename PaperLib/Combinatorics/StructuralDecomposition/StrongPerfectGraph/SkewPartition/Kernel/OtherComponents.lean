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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.Reorder
import Mathlib.Tactic.TypeStar

/-!
# Balance in the other components

Once `(A₁, W)` is balanced, every other component `A'` of `A` also gives a balanced pair `(A', W)`,
when the skew partition is not loose and there is no balanced skew partition.

## Main results

* `balanced_other_component`: the other pairs are balanced

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- A leap in `A₁` for an odd antipath `q` with interior in `W` contradicts the balance of
`(A₁, W)`. -/
private theorem false_of_leap_on_antipath {G : SimpleGraph V} {W A₁ : Set V}
    {q : List V} {a b : V}
    (hqA₁ : ∀ z ∈ q, z ∉ A₁) (hqint : ∀ x ∈ interior q, x ∈ W) (hqodd : Odd (pathLength q))
    (h5 : 5 ≤ pathLength q) (ha : a ∈ A₁) (hb : b ∈ A₁) (hleap : IsLeapForPath Gᶜ q a b)
    (hbal1 : Balanced G A₁ W) : False := by
  obtain ⟨hqlist, -, hab, hnab, hAd, hBd⟩ := hleap
  have hlenEq : q.length = pathLength q + 1 := length_eq_pathLength_add_one hqlist
  have hIP : IsPathFrom Gᶜ (interior q) (q[1]'(by omega)) (q[q.length - 2]'(by omega)) :=
    isPathFrom_interior hqlist (by omega)
  have hsu : Gᶜ.Adj a (q[1]'(by omega)) := (hAd 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have htv : Gᶜ.Adj b (q[q.length - 2]'(by omega)) :=
    (hBd (q.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl))
  have haQ : a ∉ interior q := fun ha' => hqA₁ a (interior_subset ha') ha
  have hbQ : b ∉ interior q := fun hb' => hqA₁ b (interior_subset hb') hb
  have hsother : ∀ x ∈ interior q, x ≠ (q[1]'(by omega)) → ¬ Gᶜ.Adj a x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hqlist hx
    have hc := (hAd k hk).mp hadj
    have hkne : k ≠ 1 := fun he => hxne (by subst he; rfl)
    omega
  have htother : ∀ x ∈ interior q, x ≠ (q[q.length - 2]'(by omega)) → ¬ Gᶜ.Adj b x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hqlist hx
    have hc := (hBd k hk).mp hadj
    have hkne : k ≠ q.length - 2 := fun he => hxne (by subst he; rfl)
    omega
  have hnew : IsAntipathFrom G (a :: (interior q ++ [b])) a b :=
    isPathFrom_cons_concat hIP hsu htv hnab hab haQ hbQ hsother htother
  have hnewlen : pathLength (a :: (interior q ++ [b])) = pathLength q := by
    rw [pathLength_cons_append_singleton, length_interior]; simp only [pathLength]; omega
  have hnewint : interior (a :: (interior q ++ [b])) = interior q := by simp [interior]
  have habG : G.Adj a b := by
    by_contra hn; exact hnab ((SimpleGraph.compl_adj G a b).mpr ⟨hab, hn⟩)
  exact hbal1.2 a b _ ha hb habG hnew
    (fun x hx => hqint x (hnewint ▸ hx)) (by rw [hnewlen]; exact hqodd)

/-- Let `G` be Berge with no balanced skew partition, let `(A, B)` be a skew partition that is not
loose, and let `W ⊆ B` be anticonnected. Let `A₁` and `A'` be components of `A` with `(A₁, W)`
balanced, and suppose nonadjacent vertices of `W` with neighbours in `A₁` are joined by an even path
with interior in `A`. Then `(A', W)` is balanced. -/
theorem balanced_other_component [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B W A₁ A' : Set V}
    (hAB : IsSkewPartition G A B) (hWB : W ⊆ B)
    (hnl : ¬ IsLooseSkewPartition G A B)
    (hA₁ : IsComponent G A A₁) (hA' : IsComponent G A A')
    (hbal1 : Balanced G A₁ W)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧
        Even (pathLength p))
    (hcon : ¬ AdmitsBalancedSkewPartition G) :
    Balanced G A' W := by
  classical
  by_cases heq : A' = A₁
  · simpa [heq] using hbal1
  have hdisj : Disjoint A' A₁ := disjoint_of_isComponent G hA' hA₁ heq
  have hanti : G.IsAntiCompleteBetween A' A₁ := anticomplete_of_isComponent G hA' hA₁ heq
  have hnbr : ∀ w ∈ W, ∃ a ∈ A₁, G.Adj w a := fun w hw => by
    by_contra hn; push Not at hn; exact hnl ⟨hAB, Or.inl ⟨w, hWB hw, A₁, hA₁, hn⟩⟩
  have first_clause : ∀ (u v : V) (p : List V), u ∈ W → v ∈ W → ¬ G.Adj u v →
      IsPathFrom G p u v → (∀ x ∈ interior p, x ∈ A') → ¬ Odd (pathLength p) := by
    intro u v p hu hv huv hp hpint hpodd
    obtain ⟨p', hp', hp'int, hp'even⟩ := hpath u hu v hv huv (hnbr u hu) (hnbr v hv)
    exact hcon (isLoose_and_balanced_of_mixed_parity G hG A B hAB
      (Or.inl ⟨u, v, p, p', hWB hu, hWB hv, hp,
        (fun x hx => hA'.1 (hpint x hx)), hpodd, hp', hp'int, hp'even⟩)).2
  refine ⟨first_clause, ?_⟩
  intro u v q hu hv huv hq hqint hqodd
  have huA₁ : u ∉ A₁ := fun h => hdisj.le_bot ⟨hu, h⟩
  have hvA₁ : v ∉ A₁ := fun h => hdisj.le_bot ⟨hv, h⟩
  have hne1 : pathLength q ≠ 1 := fun h1 =>
    ((SimpleGraph.compl_adj G u v).mp (isPathFrom_ends_adj_of_length_one hq h1)).2 huv
  have hne3 : pathLength q ≠ 3 := fun h3 => by
    obtain ⟨x, y, hxyc, hx, hy, hnew⟩ := antipath_of_path_three (G := Gᶜ) hq h3
    exact first_clause x y [x, v, u, y] (hqint x hx) (hqint y hy)
      ((SimpleGraph.compl_adj G x y).mp hxyc).2 (isAntipathFrom_compl.mp hnew)
      (fun z hz => by rcases (by simpa [interior] using hz : z = v ∨ z = u) with rfl | rfl
                      · exact hv
                      · exact hu) ⟨1, rfl⟩
  have h5 : 5 ≤ pathLength q := by obtain ⟨k, hk⟩ := hqodd; omega
  have hqA₁ : ∀ z ∈ q, z ∉ A₁ := fun z hz hzA₁ => by
    by_cases hzint : z ∈ interior q
    · exact Set.disjoint_left.mp hAB.2.1 (hA₁.1 hzA₁) (hWB (hqint z hzint))
    · have hends := (mem_interior_iff_of_pathFrom hq).not.mp hzint
      push Not at hends
      by_cases hzu : z = u
      · exact huA₁ (hzu ▸ hzA₁)
      · exact hvA₁ ((hends hz hzu) ▸ hzA₁)
  have hucomp : VertexComplete Gᶜ u A₁ := fun a ha =>
    (SimpleGraph.compl_adj G u a).mpr ⟨fun e => huA₁ (e ▸ ha), hanti hu ha⟩
  have hvcomp : VertexComplete Gᶜ v A₁ := fun a ha =>
    (SimpleGraph.compl_adj G v a).mpr ⟨fun e => hvA₁ (e ▸ ha), hanti hv ha⟩
  have hnotcomp : ∀ z ∈ interior q, ¬ VertexComplete Gᶜ z A₁ := fun z hz hzcomp => by
    obtain ⟨a, ha, hza⟩ := hnbr z (hqint z hz)
    exact ((SimpleGraph.compl_adj G z a).mp (hzcomp a ha)).2 hza
  have hA₁anti : AnticonnectedSet Gᶜ A₁ := by
    simpa only [AnticonnectedSet, compl_compl] using hA₁.2.1
  have hnuv : ¬ Gᶜ.Adj u v := fun h => ((SimpleGraph.compl_adj G u v).mp h).2 huv
  rcases completeEdge_or_leap_or_short_antipath Gᶜ hG.compl A₁ hA₁anti q u v hq
      hqA₁ hqodd hucomp hvcomp with hedge | ⟨-, a, ha, b, hb, hleap⟩ | hshort
  · obtain ⟨x, hx, y, hy, hxy, hxcomp, hycomp⟩ := hedge
    have only_ends : ∀ z ∈ q, VertexComplete Gᶜ z A₁ → z = u ∨ z = v := fun z hz hzcomp => by
      by_contra hn; push Not at hn
      exact hnotcomp z ((mem_interior_iff_of_pathFrom hq).mpr ⟨hz, hn.1, hn.2⟩) hzcomp
    rcases only_ends x hx hxcomp with rfl | rfl <;> rcases only_ends y hy hycomp with rfl | rfl
    · exact Gᶜ.irrefl hxy
    · exact hnuv hxy
    · exact hnuv hxy.symm
    · exact Gᶜ.irrefl hxy
  · exact false_of_leap_on_antipath hqA₁ hqint hqodd h5 ha hb hleap hbal1
  · exact absurd hshort.1 (by omega)

end PaperLib.PerfectGraph
