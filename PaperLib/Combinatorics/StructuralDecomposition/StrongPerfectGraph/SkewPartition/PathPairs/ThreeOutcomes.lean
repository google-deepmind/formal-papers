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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.LongOddPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.OddPathInComponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.PathPairs.Reorder
import Mathlib.Tactic.TypeStar

/-!
# Path pairs and antipath pairs

For a skew partition `(A, B)` of a Berge graph, either it is loose or balanced, or every component
of `A` and anticomponent of `B` form a path pair, or they all form an antipath pair.

## Main results

* `loose_or_balanced_or_pairs`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.4)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- A path pair of `(Ḡ; B, A)` is an antipath pair of `(G; A, B)`.  (The two ends of the odd
path are distinct, so `¬ Ḡ`-adjacent is the same as `G`-adjacent for them.) -/
private theorem antipathPair_of_pathPair_compl {G : SimpleGraph V} {A B A' B' : Set V}
    (h : IsPathPair Gᶜ B A B' A') : IsAntipathPair G A B A' B' := by
  obtain ⟨hskew, hB', hA', p, u, v, hu, hv, hnadj, hp, hint, hodd⟩ := h
  refine ⟨isSkewPartition_compl.mp hskew, ?_, hB', p, u, v, hu, hv, ?_, hp,
    hint, hodd⟩
  · rwa [IsAnticomponent, compl_compl] at hA'
  · have hne : u ≠ v :=
      isPathFrom_ends_ne hp (by obtain ⟨k, hk⟩ := hodd; omega)
    by_contra hg
    exact hnadj ((SimpleGraph.compl_adj G u v).mpr ⟨hne, hg⟩)

section Main44

variable {V : Type*}
/-- When a non-loose skew partition `(A, B)` is not balanced and admits no odd antipath of length
at least five, there is an anticomponent `B₀` of `B` with two nonadjacent vertices joined by an odd
path with interior in `A`. -/
private theorem exists_seed_odd_path_of_not_balanced [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B : Set V} (hAB : IsSkewPartition G A B) (hloose : ¬ IsLooseSkewPartition G A B)
    (hbal : ¬ Balanced G A B)
    (hshortc : ∀ (X Y : Set V) (u v : V) (P : List V),
      IsComponent Gᶜ B X → IsAnticomponent Gᶜ A Y → u ∈ Y → v ∈ Y →
      IsPathFrom Gᶜ P u v → (∀ x ∈ interior P, x ∈ X) → Odd (pathLength P) →
      pathLength P ≤ 4) :
    ∃ (B₀ : Set V) (s t : V) (Q : List V), IsAnticomponent G B B₀ ∧
      s ∈ B₀ ∧ t ∈ B₀ ∧ ¬ G.Adj s t ∧ IsPathFrom G Q s t ∧
      (∀ x ∈ interior Q, x ∈ A) ∧ Odd (pathLength Q) := by
  classical
  have hAB' := hAB
  obtain ⟨_, _, _, hBnanti⟩ := hAB'
  have hGc : IsBerge Gᶜ := hG.compl
  have hABc : IsSkewPartition Gᶜ B A := isSkewPartition_compl.mpr hAB
  have hloosec : ¬ IsLooseSkewPartition Gᶜ B A := fun h =>
    hloose (isLooseSkewPartition_of_compl h)
  rcases not_and_or.mp hbal with hb | hb
  · push Not at hb
    obtain ⟨u, v, Q, hu, hv, hnadj, hQ, hQint, hQodd⟩ := hb
    have hne : u ≠ v := isPathFrom_ends_ne hQ (by obtain ⟨k, hk⟩ := hQodd; omega)
    obtain ⟨B₀, hB₀, huB₀⟩ := exists_isComponent_mem Gᶜ B hu
    obtain ⟨B₀', hB₀', hvB₀'⟩ := exists_isComponent_mem Gᶜ B hv
    have heq : B₀ = B₀' := same_anticomponent hB₀ hB₀' huB₀ hvB₀' hne hnadj
    exact ⟨B₀, u, v, Q, hB₀, huB₀, heq ▸ hvB₀', hnadj, hQ, hQint, hQodd⟩
  · push Not at hb
    obtain ⟨u, v, q, hu, hv, hadj, hq, hqint, hqodd⟩ := hb
    obtain ⟨A₀, hA₀, huA₀⟩ := exists_isComponent_mem G A hu
    obtain ⟨A₀', hA₀', hvA₀'⟩ := exists_isComponent_mem G A hv
    have heq : A₀ = A₀' := by
      by_contra hc; exact anticomplete_of_isComponent G hA₀ hA₀' hc huA₀ hvA₀' hadj
    have hvA₀ : v ∈ A₀ := heq ▸ hvA₀'
    have hA₀c : IsAnticomponent Gᶜ A A₀ := by rw [IsAnticomponent, compl_compl]; exact hA₀
    obtain ⟨w, hw⟩ : B.Nonempty := nonempty_of_not_anticonnected hBnanti
    obtain ⟨B₀, hB₀, -⟩ := exists_isComponent_mem Gᶜ B hw
    obtain ⟨R, hR, hRint, hRodd⟩ :=
      exists_odd_path_in_component (G := Gᶜ) hGc hABc hloosec hu hv hq hqint hqodd hB₀
    have hR3 : pathLength R = 3 := by
      have h4 := hshortc B₀ A₀ u v R hB₀ hA₀c huA₀ hvA₀ hR hRint hRodd
      have h1 : pathLength R ≠ 1 := fun h =>
        ((SimpleGraph.compl_adj G u v).mp (isPathFrom_ends_adj_of_length_one hR h)).2 hadj
      obtain ⟨k, hk⟩ := hRodd; omega
    obtain ⟨x, y, hxy, hx, hy, hant⟩ := antipath_of_path_three (G := Gᶜ) hR hR3
    refine ⟨B₀, x, y, [x, v, u, y], hB₀, hRint x hx, hRint y hy,
      ((SimpleGraph.compl_adj G x y).mp hxy).2, isAntipathFrom_compl.mp hant, ?_, ⟨1, rfl⟩⟩
    intro z hz
    rcases (by simpa [interior] using hz : z = v ∨ z = u) with rfl | rfl
    · exact hA₀.1 hvA₀
    · exact hA₀.1 huA₀

/-- When all odd paths and odd antipaths have length at most four, one seed odd path between
nonadjacent vertices of an anticomponent `B₀` propagates to a path pair for every `(A', B')`. -/
private theorem isPathPair_of_seed_odd_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B B₀ A' B' : Set V} {s t : V} {Q₀ : List V}
    (hAB : IsSkewPartition G A B) (hloose : ¬ IsLooseSkewPartition G A B)
    (hB₀ : IsAnticomponent G B B₀) (hs : s ∈ B₀) (ht : t ∈ B₀) (hst : ¬ G.Adj s t)
    (hQ₀ : IsPathFrom G Q₀ s t) (hQ₀int : ∀ x ∈ interior Q₀, x ∈ A) (hQ₀odd : Odd (pathLength Q₀))
    (hshort : ∀ (A'' B'' : Set V) (u v : V) (P : List V),
      IsComponent G A A'' → IsAnticomponent G B B'' → u ∈ B'' → v ∈ B'' →
      IsPathFrom G P u v → (∀ x ∈ interior P, x ∈ A'') → Odd (pathLength P) →
      pathLength P ≤ 4)
    (hshortc : ∀ (X Y : Set V) (u v : V) (P : List V),
      IsComponent Gᶜ B X → IsAnticomponent Gᶜ A Y → u ∈ Y → v ∈ Y →
      IsPathFrom Gᶜ P u v → (∀ x ∈ interior P, x ∈ X) → Odd (pathLength P) →
      pathLength P ≤ 4)
    (hA' : IsComponent G A A') (hB' : IsAnticomponent G B B') :
    IsPathPair G A B A' B' := by
  have hGc : IsBerge Gᶜ := hG.compl
  have hABc : IsSkewPartition Gᶜ B A := isSkewPartition_compl.mpr hAB
  have hloosec : ¬ IsLooseSkewPartition Gᶜ B A := fun h =>
    hloose (isLooseSkewPartition_of_compl h)
  obtain ⟨R, hR, hRint, hRodd⟩ :=
    exists_odd_path_in_component hG hAB hloose (hB₀.1 hs) (hB₀.1 ht) hQ₀ hQ₀int hQ₀odd hA'
  have hR3 : pathLength R = 3 := by
    have h4 := hshort A' B₀ s t R hA' hB₀ hs ht hR hRint hRodd
    have h1 : pathLength R ≠ 1 := fun h => hst (isPathFrom_ends_adj_of_length_one hR h)
    obtain ⟨k, hk⟩ := hRodd; omega
  obtain ⟨a, a', haa', ha, ha', hant⟩ := antipath_of_path_three hR hR3
  have haA' : a ∈ A' := hRint a ha
  have ha'A' : a' ∈ A' := hRint a' ha'
  have hA'c : IsAnticomponent Gᶜ A A' := by rw [IsAnticomponent, compl_compl]; exact hA'
  obtain ⟨S, hS, hSint, hSodd⟩ :=
    exists_odd_path_in_component (G := Gᶜ) hGc hABc hloosec (hA'.1 haA') (hA'.1 ha'A') hant
      (fun z hz => by
        rcases (by simpa [interior] using hz : z = t ∨ z = s) with rfl | rfl
        · exact hB₀.1 ht
        · exact hB₀.1 hs)
      ⟨1, rfl⟩ hB'
  have hS3 : pathLength S = 3 := by
    have h4 := hshortc B' A' a a' S hB' hA'c haA' ha'A' hS hSint hSodd
    have h1 : pathLength S ≠ 1 := fun h =>
      ((SimpleGraph.compl_adj G a a').mp (isPathFrom_ends_adj_of_length_one hS h)).2 haa'
    obtain ⟨k, hk⟩ := hSodd; omega
  obtain ⟨x, y, hxy, hx, hy, hant2⟩ := antipath_of_path_three (G := Gᶜ) hS hS3
  refine ⟨hAB, hA', hB', [x, a', a, y], x, y, hSint x hx, hSint y hy,
    ((SimpleGraph.compl_adj G x y).mp hxy).2, isAntipathFrom_compl.mp hant2, ?_, ⟨1, rfl⟩⟩
  intro z hz
  rcases (by simpa [interior] using hz : z = a' ∨ z = a) with rfl | rfl
  · exact ha'A'
  · exact haA'

/-- Let `G` be Berge with a skew partition `(A, B)`. Then `(A, B)` is loose or balanced, or every
component of `A` and every anticomponent of `B` form a path pair, or every component of `A` and
every anticomponent of `B` form an antipath pair. This is statement 4.4 of Chudnovsky, Robertson,
Seymour and Thomas (2006). -/
theorem loose_or_balanced_or_pairs [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V)
    (hAB : IsSkewPartition G A B) :
    (IsLooseSkewPartition G A B ∨ IsBalancedSkewPartition G A B) ∨
    (∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      IsPathPair G A B A' B') ∨
    (∀ A' B' : Set V, IsComponent G A A' → IsAnticomponent G B B' →
      IsAntipathPair G A B A' B') := by
  classical
  by_cases hloose : IsLooseSkewPartition G A B
  · exact Or.inl (Or.inl hloose)
  by_cases hbal : Balanced G A B
  · exact Or.inl (Or.inr ⟨hAB, hbal⟩)
  have hGc : IsBerge Gᶜ := hG.compl
  have hABc : IsSkewPartition Gᶜ B A := isSkewPartition_compl.mpr hAB
  have hloosec : ¬ IsLooseSkewPartition Gᶜ B A := fun h =>
    hloose (isLooseSkewPartition_of_compl h)
  by_cases hlong : ∃ (A' B' : Set V) (u v : V) (P : List V),
      IsComponent G A A' ∧ IsAnticomponent G B B' ∧ u ∈ B' ∧ v ∈ B' ∧
      IsPathFrom G P u v ∧ (∀ x ∈ interior P, x ∈ A') ∧
      Odd (pathLength P) ∧ 5 ≤ pathLength P
  · obtain ⟨A₁, B₁, u, v, P, hA₁, hB₁, hu, hv, hP, hPint, hPodd, hPlen⟩ := hlong
    exact Or.inr (Or.inl
      (isPathPair_of_long_odd_path hG hAB hloose hA₁ hB₁ hu hv hP hPint hPodd hPlen))
  by_cases hlongc : ∃ (X Y : Set V) (u v : V) (P : List V),
      IsComponent Gᶜ B X ∧ IsAnticomponent Gᶜ A Y ∧ u ∈ Y ∧ v ∈ Y ∧
      IsPathFrom Gᶜ P u v ∧ (∀ x ∈ interior P, x ∈ X) ∧
      Odd (pathLength P) ∧ 5 ≤ pathLength P
  · obtain ⟨X, Y, u, v, P, hX, hY, hu, hv, hP, hPint, hPodd, hPlen⟩ := hlongc
    refine Or.inr (Or.inr (fun A' B' hA' hB' => antipathPair_of_pathPair_compl ?_))
    exact isPathPair_of_long_odd_path hGc hABc hloosec hX hY hu hv hP hPint hPodd hPlen B' A'
      hB' (by rw [IsAnticomponent, compl_compl]; exact hA')
  have hshort : ∀ (A' B' : Set V) (u v : V) (P : List V),
      IsComponent G A A' → IsAnticomponent G B B' → u ∈ B' → v ∈ B' →
      IsPathFrom G P u v → (∀ x ∈ interior P, x ∈ A') → Odd (pathLength P) →
      pathLength P ≤ 4 := fun A' B' u v P h1 h2 h3 h4 h5 h6 h7 => by
    by_contra hc; exact hlong ⟨A', B', u, v, P, h1, h2, h3, h4, h5, h6, h7, by omega⟩
  have hshortc : ∀ (X Y : Set V) (u v : V) (P : List V),
      IsComponent Gᶜ B X → IsAnticomponent Gᶜ A Y → u ∈ Y → v ∈ Y →
      IsPathFrom Gᶜ P u v → (∀ x ∈ interior P, x ∈ X) → Odd (pathLength P) →
      pathLength P ≤ 4 := fun X Y u v P h1 h2 h3 h4 h5 h6 h7 => by
    by_contra hc; exact hlongc ⟨X, Y, u, v, P, h1, h2, h3, h4, h5, h6, h7, by omega⟩
  obtain ⟨B₀, s, t, Q₀, hB₀, hs, ht, hst, hQ₀, hQ₀int, hQ₀odd⟩ :=
    exists_seed_odd_path_of_not_balanced hG hAB hloose hbal hshortc
  exact Or.inr (Or.inl fun A' B' hA' hB' =>
    isPathPair_of_seed_odd_path hG hAB hloose hB₀ hs ht hst hQ₀ hQ₀int hQ₀odd
      hshort hshortc hA' hB')

end Main44

end PaperLib.PerfectGraph
