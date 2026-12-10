/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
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

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The three paths of a prism are pairwise disjoint. -/
private lemma prism_rungs_pairwise_disjoint (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (hprism : FormPrism G a b (R 0) (R 1) (R 2)) :
    ∀ i j : Fin 3, i ≠ j → ∀ x : V, x ∈ R i → x ∈ R j → False := by
  obtain ⟨hA, hB, hAB, hp, hedge⟩ := formPrism_family.mp hprism
  have hthird : ∀ i k : Fin 3, i ≠ k → ∃ m : Fin 3, m ≠ i ∧ m ≠ k := by decide
  have hmemA : ∀ i : Fin 3, a i ∈ R i := fun i ↦ mem_of_head?_eq_some (hp i).2.1
  have hmemB : ∀ i : Fin 3, b i ∈ R i := fun i ↦ mem_of_getLast?_eq_some (hp i).2.2
  have haR : ∀ i k : Fin 3, a k ∈ R i → k = i := by
    intro i k hk
    by_contra hne
    obtain ⟨m, hmi, hmk⟩ := hthird i k (fun h ↦ hne h.symm)
    rcases (hedge i m (Ne.symm hmi) (a k) hk (a m) (hmemA m)).mp (hA k m (Ne.symm hmk)) with
        ⟨h1, -⟩ | ⟨h1, -⟩
    · exact G.irrefl (h1 ▸ hA k i hne)
    · exact hAB k i h1
  have hbR : ∀ i k : Fin 3, b k ∈ R i → k = i := by
    intro i k hk
    by_contra hne
    obtain ⟨m, hmi, hmk⟩ := hthird i k (fun h ↦ hne h.symm)
    rcases (hedge i m (Ne.symm hmi) (b k) hk (b m) (hmemB m)).mp (hB k m (Ne.symm hmk)) with
        ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hAB i k h1.symm
    · exact G.irrefl (h1 ▸ hB k i hne)
  have hlen : ∀ k : Fin 3, 2 ≤ (R k).length := by
    intro k
    by_contra hcon
    have h2 : 0 < (R k).length := List.length_pos_of_ne_nil (hp k).1.1
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (by omega : (R k).length = 1)
    have e1 : (R k).head? = some (a k) := (hp k).2.1
    have e2 : (R k).getLast? = some (b k) := (hp k).2.2
    rw [hc] at e1 e2
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at e1 e2
    exact hAB k k (e1.symm.trans e2)
  intro i j hij x hxi hxj
  obtain ⟨z, hzj, hxz⟩ : ∃ z : V, z ∈ R j ∧ G.Adj x z := by
    obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hxj
    have hL := hlen j
    by_cases hc : t + 1 < (R j).length
    · refine ⟨(R j)[t + 1], List.getElem_mem _, ?_⟩
      have h := (path_adj_iff (hp j).1 ht hc).mpr (Or.inl rfl)
      rwa [hxt] at h
    · have hlt : t - 1 < (R j).length := by omega
      refine ⟨(R j)[t - 1], List.getElem_mem _, ?_⟩
      have h := (path_adj_iff (hp j).1 ht hlt).mpr (Or.inr (by omega))
      rwa [hxt] at h
  rcases (hedge i j hij x hxi z hzj).mp hxz with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hij (haR j i (h1 ▸ hxj))
  · exact hij (hbR j i (h1 ▸ hxj))

omit [DecidableEq V] [Fintype V] in
/-- Two vertices on distinct paths of a prism that are neither both in the `a`-triangle nor both in
the `b`-triangle are distinct, nonadjacent, and form a nonlocal pair. -/
private lemma nonlocal_nonadjacent_pair_of_diff_rungs (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V) (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    {i j : Fin 3} (hij : i ≠ j) {x y : V} (hxi : x ∈ R i) (hyj : y ∈ R j)
    (hna : ¬ (x = a i ∧ y = a j)) (hnb : ¬ (x = b i ∧ y = b j)) :
    x ≠ y ∧ ¬ G.Adj x y ∧ ¬ LocalForPrism a b (R 0) (R 1) (R 2) ({x, y} : Set V) := by
  obtain ⟨_, _, _, hp, hedge⟩ := formPrism_family.mp hprism
  have hdisj := prism_rungs_pairwise_disjoint G a b R hprism
  have haR : ∀ k m : Fin 3, a m ∈ R k → m = k := fun k m hm ↦ by
    by_contra hne
    exact hdisj m k hne (a m) (mem_of_head?_eq_some (hp m).2.1) hm
  have hbR : ∀ k m : Fin 3, b m ∈ R k → m = k := fun k m hm ↦ by
    by_contra hne
    exact hdisj m k hne (b m) (mem_of_getLast?_eq_some (hp m).2.2) hm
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

omit [DecidableEq V] [Fintype V] in
/-- If a set `X` of vertices of a prism is not local, then there are distinct nonadjacent `x₁, x₂`
in `X` such that `{x₁, x₂}` is not local. -/
theorem exists_nonlocal_nonadjacent_pair_of_prism [Finite V] (G : SimpleGraph V) (a b : Fin 3 → V)
    (R : Fin 3 → List V)
    (K X : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hXK : X ⊆ K)
    (hX : ¬ LocalForPrism a b (R 0) (R 1) (R 2) X) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ ∧
      ¬ LocalForPrism a b (R 0) (R 1) (R 2) ({x₁, x₂} : Set V) := by
  classical
  have := Fintype.ofFinite V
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
