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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.Trichotomy
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CatchPath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A minimal set catching a triangle

Let `{a₁, a₂, a₃}` be a triangle in a graph in `F₇`, and let `F` be a minimal set that catches it,
where each vertex of `F` sees at most one triangle vertex. This file shows that `F` has exactly one
neighbour `bᵢ` of each `aᵢ`. Moreover a subset of `F` catches the triangle exactly when it is
connected and contains `b₁, b₂, b₃`, and no path in `F` contains all three.

## Main results

* `exists_unique_neighbours_of_minimal_catch`: the three neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Extract the unique neighbour `v i ∈ F` of each triangle vertex `a i` from the minimal connector
trichotomy, ruling out the through-path case using `hforbid`. -/
private theorem exists_unique_catch_neighbours {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (a : Fin 3 → V)
    (hFconn : ConnectedSet G F)
    (hmeet : ∀ i : Fin 3, ∃ f ∈ F, G.Adj (a i) f)
    (hsep : ∀ w ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (a i) w ∧ G.Adj (a j) w))
    (hminN : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ f ∈ S, G.Adj (a i) f) → F.ncard ≤ S.ncard)
    (hforbid : ¬ ∃ P : List V, IsPathList G P ∧ (∀ x ∈ P, x ∈ F) ∧
      (∃ w ∈ P, w ∈ F ∧ G.Adj (a 0) w) ∧ (∃ w ∈ P, w ∈ F ∧ G.Adj (a 1) w) ∧
      (∃ w ∈ P, w ∈ F ∧ G.Adj (a 2) w)) :
    ∃ v : Fin 3 → V,
      (∀ i : Fin 3, v i ∈ F ∧ G.Adj (a i) (v i)) ∧
      (∀ i j : Fin 3, i ≠ j → v i ≠ v j) ∧
      (∀ i : Fin 3, ∀ w ∈ F, G.Adj (a i) w → w = v i) := by
  let N : Fin 3 → Set V := fun i => {w | G.Adj (a i) w}
  rcases spider_or_triangleLegs_or_throughPath
      G F N hFconn hmeet hsep hminN with hspider | hlegs | hthrough
  · obtain ⟨v, _, _, hshape⟩ := hspider
    obtain ⟨hvN, huniq, -, hP, hPF, -⟩ := hshape
    have hv : ∀ i : Fin 3, v i ∈ F ∧ G.Adj (a i) (v i) := fun i =>
      ⟨hPF i (v i) (isPathFrom_ends_mem (hP i)).1, hvN i⟩
    refine ⟨v, hv, ?_, huniq⟩
    intro i j hij hvij
    exact hsep (v i) (hv i).1 i j hij ⟨(hv i).2, hvij ▸ (hv j).2⟩
  · obtain ⟨v, _, _, hshape⟩ := hlegs
    obtain ⟨hvN, huniq, hP, hPF, -⟩ := hshape
    have hv : ∀ i : Fin 3, v i ∈ F ∧ G.Adj (a i) (v i) := fun i =>
      ⟨hPF i (v i) (isPathFrom_ends_mem (hP i)).1, hvN i⟩
    refine ⟨v, hv, ?_, huniq⟩
    intro i j hij hvij
    exact hsep (v i) (hv i).1 i j hij ⟨(hv i).2, hvij ▸ (hv j).2⟩
  · obtain ⟨i, j, k, P, x, y, hij, hik, hjk, hP, hPF, hxN, hyN, -, -, z, hzP, hzN⟩ := hthrough
    exfalso
    apply hforbid
    have hends := isPathFrom_ends_mem hP
    have hPmeet : ∀ r : Fin 3, ∃ w ∈ P, w ∈ F ∧ G.Adj (a r) w := by
      intro r
      have hr : r = i ∨ r = j ∨ r = k := by
        have hall : ({i, j, k} : Set (Fin 3)) = Set.univ := by
          apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
          simp [hij, hik, hjk]
        have hrmem : r ∈ ({i, j, k} : Set (Fin 3)) := by rw [hall]; trivial
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hrmem
      rcases hr with rfl | rfl | rfl
      · exact ⟨x, hends.1, hPF x hends.1, hxN⟩
      · exact ⟨y, hends.2, hPF y hends.2, hyN⟩
      · exact ⟨z, hzP, hPF z hzP, hzN⟩
    exact ⟨P, hP.isPathList, hPF, hPmeet 0, hPmeet 1, hPmeet 2⟩

/-- Produces the three distinct unique neighbours in `F` of the vertices of the triangle `A`. -/
private theorem exists_unique_catch_tuple
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (A F : Set V) (a₁ a₂ a₃ : V)
    (hA : IsTriangle G A) (hAeq : A = {a₁, a₂, a₃})
    (hadist : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hcatch : Catches G F A)
    (hatMostOne : ∀ f ∈ F, ¬ 2 ≤ (G.neighborSet f ∩ A).ncard)
    (hmin : ∀ S : Set V, S ⊆ F → Catches G S A → F.ncard ≤ S.ncard) :
    ∃ v : Fin 3 → V,
      (∀ i, v i ∈ F ∧ G.Adj (![a₁, a₂, a₃] i) (v i)) ∧
      (∀ i j, i ≠ j → v i ≠ v j) ∧
      (∀ i, ∀ w ∈ F, G.Adj (![a₁, a₂, a₃] i) w → w = v i) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, hFconn, hFAdisj, hFsees⟩ := id hcatch
  let a : Fin 3 → V := ![a₁, a₂, a₃]
  have haA : ∀ i : Fin 3, a i ∈ A := fun i => by fin_cases i <;> simp [a, hAeq]
  have hainj : Function.Injective a := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp_all [a, hadist.1, hadist.2.1, hadist.2.2,
        Ne.symm hadist.1, Ne.symm hadist.2.1, Ne.symm hadist.2.2]
  have hsep : ∀ w ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (a i) w ∧ G.Adj (a j) w) := by
    intro w hwF i j hij hwij
    apply hatMostOne w hwF
    have haij : a i ≠ a j := fun h => hij (hainj h)
    have hsub : ({a i, a j} : Set V) ⊆ G.neighborSet w ∩ A := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨hwij.1.symm, haA i⟩
      · exact ⟨hwij.2.symm, haA j⟩
    calc
      2 = ({a i, a j} : Set V).ncard := by simp [haij]
      _ ≤ (G.neighborSet w ∩ A).ncard := Set.ncard_le_ncard hsub
  have hminN : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ f ∈ S, G.Adj (a i) f) → F.ncard ≤ S.ncard := by
    intro S hSF hSconn hSmeet
    apply hmin S hSF
    refine ⟨hA, hSconn, hFAdisj.mono hSF Set.Subset.rfl, fun x hxA => ?_⟩
    rw [hAeq] at hxA
    rcases hxA with rfl | rfl | rfl
    · simpa [a] using hSmeet (0 : Fin 3)
    · simpa [a] using hSmeet (1 : Fin 3)
    · simpa [a] using hSmeet (2 : Fin 3)
  have hforbid :=
    not_exists_path_through_catch_neighbours G hG A F a₁ a₂ a₃ hA hAeq hadist hcatch hatMostOne
  exact exists_unique_catch_neighbours G F a hFconn (fun i => hFsees (a i) (haA i))
    hsep hminN (by simpa [a] using hforbid)

/-- Let `G` be in `F₇`, let `{a₁, a₂, a₃}` be a triangle, and let `F` be a smallest set that catches
it, where each vertex of `F` has at most one neighbour in the triangle. Then there are distinct `b₁,
b₂, b₃ ∈ F` such that `bᵢ` is the only neighbour of `aᵢ` in `F`, the subsets of `F` that catch the
triangle are the connected ones containing all three, `F` is the only such subset, and no path in
`F` contains all three. -/
theorem exists_unique_neighbours_of_minimal_catch
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (A F : Set V)
    (a₁ a₂ a₃ : V)
    (hA : IsTriangle G A) (hAeq : A = {a₁, a₂, a₃})
    (hadist : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃)
    (hcatch : Catches G F A)
    (hatMostOne : ∀ f ∈ F, ¬ 2 ≤ (G.neighborSet f ∩ A).ncard)
    (hmin : ∀ S : Set V, S ⊆ F → Catches G S A → F.ncard ≤ S.ncard) :
    ∃ b₁ b₂ b₃ : V,
      b₁ ∈ F ∧ b₂ ∈ F ∧ b₃ ∈ F ∧
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      (∀ f ∈ F,
        (G.Adj a₁ f ↔ f = b₁) ∧
        (G.Adj a₂ f ↔ f = b₂) ∧
        (G.Adj a₃ f ↔ f = b₃)) ∧
      (∀ S : Set V, S ⊆ F →
        (Catches G S A ↔ ConnectedSet G S ∧ b₁ ∈ S ∧ b₂ ∈ S ∧ b₃ ∈ S)) ∧
      (∀ S : Set V, S ⊆ F → ConnectedSet G S →
        b₁ ∈ S → b₂ ∈ S → b₃ ∈ S → S = F) ∧
      ¬ ∃ P : List V,
        IsPathList G P ∧
        (∀ x ∈ P, x ∈ F) ∧
        b₁ ∈ P ∧ b₂ ∈ P ∧ b₃ ∈ P := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hFAdisj, -⟩ := id hcatch
  let a : Fin 3 → V := ![a₁, a₂, a₃]
  have haA : ∀ i : Fin 3, a i ∈ A := fun i => by fin_cases i <;> simp [a, hAeq]
  have hforbid :=
    not_exists_path_through_catch_neighbours G hG A F a₁ a₂ a₃ hA hAeq hadist hcatch hatMostOne
  obtain ⟨v, hv, hpair, hunique⟩ :=
    exists_unique_catch_tuple G hG A F a₁ a₂ a₃ hA hAeq hadist hcatch hatMostOne hmin
  have hadj : ∀ i : Fin 3, ∀ w ∈ F, (G.Adj (a i) w ↔ w = v i) := fun i w hwF =>
    ⟨hunique i w hwF, fun h => h ▸ (hv i).2⟩
  have hcatchIff : ∀ S : Set V, S ⊆ F →
      (Catches G S A ↔ ConnectedSet G S ∧ ∀ i : Fin 3, v i ∈ S) := by
    intro S hSF
    constructor
    · intro hS
      obtain ⟨-, hSconn, -, hSsees⟩ := hS
      refine ⟨hSconn, fun i => ?_⟩
      obtain ⟨w, hwS, hwadj⟩ := hSsees (a i) (haA i)
      exact (hadj i w (hSF hwS)).mp hwadj ▸ hwS
    · rintro ⟨hSconn, hvS⟩
      refine ⟨hA, hSconn, hFAdisj.mono hSF Set.Subset.rfl, fun x hxA => ?_⟩
      rw [hAeq] at hxA
      rcases hxA with rfl | rfl | rfl
      · exact ⟨v 0, hvS 0, by simpa [a] using (hv 0).2⟩
      · exact ⟨v 1, hvS 1, by simpa [a] using (hv 1).2⟩
      · exact ⟨v 2, hvS 2, by simpa [a] using (hv 2).2⟩
  refine ⟨v 0, v 1, v 2, (hv 0).1, (hv 1).1, (hv 2).1,
    hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide), ?_, ?_, ?_, ?_⟩
  · intro w hwF
    exact ⟨by simpa [a] using hadj 0 w hwF, by simpa [a] using hadj 1 w hwF,
      by simpa [a] using hadj 2 w hwF⟩
  · intro S hSF
    rw [hcatchIff S hSF]
    exact ⟨fun ⟨hconn, hvS⟩ => ⟨hconn, hvS 0, hvS 1, hvS 2⟩,
      fun ⟨hconn, hv0, hv1, hv2⟩ => ⟨hconn, fun i => by fin_cases i <;> assumption⟩⟩
  · intro S hSF hSconn hv0 hv1 hv2
    exact Set.eq_of_subset_of_ncard_le hSF
      (hmin S hSF ((hcatchIff S hSF).mpr ⟨hSconn, fun i => by fin_cases i <;> assumption⟩))
  · rintro ⟨P, hP, hPF, hv0P, hv1P, hv2P⟩
    exact hforbid ⟨P, hP, hPF,
      ⟨v 0, hv0P, (hv 0).1, by simpa [a] using (hv 0).2⟩,
      ⟨v 1, hv1P, (hv 1).1, by simpa [a] using (hv 1).2⟩,
      ⟨v 2, hv2P, (hv 2).1, by simpa [a] using (hv 2).2⟩⟩

end PaperLib.PerfectGraph
