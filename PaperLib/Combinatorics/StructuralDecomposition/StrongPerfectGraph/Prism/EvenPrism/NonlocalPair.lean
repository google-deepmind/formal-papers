/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Paths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Symmetry
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A nonlocal pair of attachments

If a set of vertices of a prism is not local, then it contains two nonadjacent vertices that already
form a set that is not local.

## Main results

* `exists_nonlocal_nonadjacent_pair_of_prism`: a nonlocal set contains a nonlocal nonadjacent pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Two vertices on distinct paths of a prism that are neither both in the `a`-triangle nor both in
the `b`-triangle are distinct, nonadjacent, and form a nonlocal pair. -/
private lemma nonlocal_nonadjacent_pair_of_diff_rungs (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    {i j : Fin 3} (hij : i ≠ j) {x y : V} (hxi : x ∈ R i) (hyj : y ∈ R j)
    (hna : ¬ (x = a i ∧ y = a j)) (hnb : ¬ (x = b i ∧ y = b j)) :
    x ≠ y ∧ ¬ G.Adj x y ∧ ¬ LocalForPrism a b (R 0) (R 1) (R 2) ({x, y} : Set V) := by
  obtain ⟨_, _, _, hp, hedge⟩ := formPrism_family.mp hprism
  have hdisj : ∀ k m : Fin 3, k ≠ m → ∀ v ∈ R k, v ∉ R m := fun _ _ h => formPrism_disjoint hprism h
  have haR : ∀ k m : Fin 3, a m ∈ R k → m = k := fun k m hm ↦ by
    by_contra hne
    exact hdisj m k hne (a m) (List.mem_of_mem_head? (hp m).2.1) hm
  have hbR : ∀ k m : Fin 3, b m ∈ R k → m = k := fun k m hm ↦ by
    by_contra hne
    exact hdisj m k hne (b m) (List.mem_of_mem_getLast? (hp m).2.2) hm
  have keyA : ∀ (z : V) (k : Fin 3), z ∈ R k → z ∈ ({a 0, a 1, a 2} : Set V) → z = a k := by
    intro z k hz hz3
    rcases hz3 with rfl | rfl | rfl
    · rw [haR k 0 hz]
    · rw [haR k 1 hz]
    · rw [haR k 2 hz]
  have keyB : ∀ (z : V) (k : Fin 3), z ∈ R k → z ∈ ({b 0, b 1, b 2} : Set V) → z = b k := by
    intro z k hz hz3
    rcases hz3 with rfl | rfl | rfl
    · rw [hbR k 0 hz]
    · rw [hbR k 1 hz]
    · rw [hbR k 2 hz]
  have hxmem : x ∈ ({x, y} : Set V) := Or.inl rfl
  have hymem : y ∈ ({x, y} : Set V) := Or.inr rfl
  have hne : x ≠ y := by
    rintro rfl
    exact hdisj i j hij x hxi hyj
  have hnadj : ¬ G.Adj x y := fun hadj ↦ by
    rcases (hedge i j hij x hxi y hyj).mp hadj with h | h
    exacts [hna h, hnb h]
  refine ⟨hne, hnadj, ?_⟩
  intro hloc
  have hpathcase : ∀ k : Fin 3, ¬ (({x, y} : Set V) ⊆ {v : V | v ∈ R k}) := by
    intro k hk
    rcases eq_or_ne i k with hik | hik
    · exact hdisj j k (fun h ↦ hij (hik.trans h.symm)) y hyj (hk hymem)
    · exact hdisj i k hik x hxi (hk hxmem)
  rcases hloc with h | h | h | h | h
  · exact hpathcase 0 h
  · exact hpathcase 1 h
  · exact hpathcase 2 h
  · exact hna ⟨keyA x i hxi (h hxmem), keyA y j hyj (h hymem)⟩
  · exact hnb ⟨keyB x i hxi (h hxmem), keyB y j hyj (h hymem)⟩

/-- If a set `X` of vertices of a prism is not local, then there are distinct nonadjacent `x₁, x₂`
in `X` such that `{x₁, x₂}` is not local. -/
theorem exists_nonlocal_nonadjacent_pair_of_prism (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V)
    (K X : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hXK : X ⊆ K)
    (hX : ¬ LocalForPrism a b (R 0) (R 1) (R 2) X) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ ∧
      ¬ LocalForPrism a b (R 0) (R 1) (R 2) ({x₁, x₂} : Set V) := by
  classical
  obtain ⟨_, _, hAB, _, _⟩ := formPrism_family.mp hprism
  have hfin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hmem_triple : ∀ (c : Fin 3 → V) (k : Fin 3), c k ∈ ({c 0, c 1, c 2} : Set V) := by
    intro c k
    rcases hfin k with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hmemK : ∀ z : V, z ∈ X → ∃ k : Fin 3, z ∈ R k := by
    intro z hz
    have hzK := hXK hz
    rw [hK] at hzK
    rcases hzK with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hXR : ∀ k : Fin 3, ¬ (X ⊆ {v : V | v ∈ R k}) := by
    intro k hk
    apply hX
    rcases hfin k with rfl | rfl | rfl
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr (Or.inl hk))]
  have hXA : ¬ (X ⊆ ({a 0, a 1, a 2} : Set V)) := fun h ↦
    hX (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hXB : ¬ (X ⊆ ({b 0, b 1, b 2} : Set V)) := fun h ↦
    hX (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨x, hxX, hxB⟩ := Set.not_subset.mp hXB
  obtain ⟨i, hxi⟩ := hmemK x hxX
  have hxbi : x ≠ b i := by
    rintro rfl
    exact hxB (hmem_triple b i)
  by_cases hcase : ∃ k : Fin 3, k ≠ i ∧ ∃ z ∈ X, z ∈ R k ∧ z ≠ a k
  · obtain ⟨k, hki, z, hzX, hzk, hza⟩ := hcase
    obtain ⟨h1, h2, h3⟩ := nonlocal_nonadjacent_pair_of_diff_rungs G a b R hprism
      (Ne.symm hki) hxi hzk (by rintro ⟨-, h⟩; exact hza h) (by rintro ⟨h, -⟩; exact hxbi h)
    exact ⟨x, hxX, z, hzX, h1, h2, h3⟩
  · have hall : ∀ k : Fin 3, k ≠ i → ∀ z ∈ X, z ∈ R k → z = a k := by
      intro k hki z hzX hzk
      by_contra hza
      exact hcase ⟨k, hki, z, hzX, hzk, hza⟩
    obtain ⟨y, hyX, hyi⟩ := Set.not_subset.mp (hXR i)
    obtain ⟨j, hyj⟩ := hmemK y hyX
    have hji : j ≠ i := by
      rintro rfl
      exact hyi hyj
    have hya : y = a j := hall j hji y hyX hyj
    obtain ⟨w, hwX, hwA⟩ := Set.not_subset.mp hXA
    obtain ⟨k, hwk⟩ := hmemK w hwX
    have hki : k = i := by
      by_contra hne
      exact hwA (hall k hne w hwX hwk ▸ hmem_triple a k)
    have hwi : w ∈ R i := hki ▸ hwk
    have hwa : w ≠ a i := by
      rintro rfl
      exact hwA (hmem_triple a i)
    obtain ⟨h1, h2, h3⟩ := nonlocal_nonadjacent_pair_of_diff_rungs G a b R hprism
      (Ne.symm hji) hwi hyj (by rintro ⟨h, -⟩; exact hwa h)
      (by rintro ⟨-, h⟩; exact hAB j j (hya.symm.trans h))
    exact ⟨w, hwX, y, hyX, h1, h2, h3⟩

end PaperLib.PerfectGraph
