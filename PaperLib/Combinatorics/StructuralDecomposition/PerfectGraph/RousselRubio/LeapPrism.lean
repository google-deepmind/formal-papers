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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# A leap gives a long prism

A leap for a path `P` is a pair of nonadjacent vertices `a, b` where `a` sees exactly the first,
second and last vertices of `P`, and `b` sees exactly the first, second to last and last. This file
shows that a path of length at least four with a leap induces a long prism together with the leap.
Many proofs use this right after the Roussel-Rubio lemma.

## Main results

* `longPrism_of_leap`: the long prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A single edge `u ~ v` gives a length-one induced path `[u, v]` from `u` to `v`. -/
private theorem isPathFrom_pair {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    IsPathFrom G [u, v] u v := by
  refine ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [G.ne_of_adj huv],
    List.nodup_singleton _⟩, ?_⟩, rfl, rfl⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp_all [huv.symm]

/-- Both vertices of a leap for a path `p` of length at least four are disjoint from `p`. -/
private theorem leap_ends_ne_path {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathList G p) (hn : 5 ≤ p.length)
    (hA : ∀ i (hi : i < p.length), G.Adj a (p[i]'hi) ↔ i = 0 ∨ i = 1 ∨ i = p.length - 1)
    (hB : ∀ i (hi : i < p.length), G.Adj b (p[i]'hi) ↔
      i = 0 ∨ i = p.length - 2 ∨ i = p.length - 1) :
    (∀ i (hi : i < p.length), a ≠ p[i]'hi) ∧ (∀ i (hi : i < p.length), b ≠ p[i]'hi) := by
  refine ⟨fun i hi he => ?_, fun i hi he => ?_⟩
  · have h0 : G.Adj (p[i]'hi) (p[0]'(by omega)) := he ▸ (hA 0 (by omega)).mpr (Or.inl rfl)
    have hi1 : i = 1 := by
      rcases (path_adj_iff hp hi (by omega)).mp h0 with h | h <;> omega
    subst hi1
    exact G.irrefl (he ▸ (hA 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
  · have h0 : G.Adj (p[i]'hi) (p[0]'(by omega)) := he ▸ (hB 0 (by omega)).mpr (Or.inl rfl)
    have hi1 : i = 1 := by
      rcases (path_adj_iff hp hi (by omega)).mp h0 with h | h <;> omega
    subst hi1
    have hlast : G.Adj (p[1]'(by omega)) (p[p.length - 1]'(by omega)) :=
      he ▸ (hB (p.length - 1) (by omega)).mpr (Or.inr (Or.inr rfl))
    rcases (path_adj_iff hp (by omega) (by omega)).mp hlast with h | h <;> omega

/-- Cross-edges between the two length-one rungs `[a, p_{k}]`, `[p₀, b]` and the interior path
`p₁-⋯-p_{k-1}` of a leap match the prism requirements. -/
private theorem leap_prism_cross_edges {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathList G p) (hn : 5 ≤ p.length) (hab_nadj : ¬ G.Adj a b)
    (hA : ∀ i (hi : i < p.length), G.Adj a (p[i]'hi) ↔ i = 0 ∨ i = 1 ∨ i = p.length - 1)
    (hB : ∀ i (hi : i < p.length), G.Adj b (p[i]'hi) ↔
      i = 0 ∨ i = p.length - 2 ∨ i = p.length - 1)
    (hanot : ∀ i (hi : i < p.length), a ≠ p[i]'hi)
    (hbnot : ∀ i (hi : i < p.length), b ≠ p[i]'hi) :
    let mid := (p.drop 1).take (p.length - 2 - 1 + 1)
    (∀ u ∈ [a, p[p.length - 1]'(by omega)], ∀ v ∈ [p[0]'(by omega), b],
      G.Adj u v ↔ (u = a ∧ v = p[0]'(by omega)) ∨ (u = p[p.length - 1]'(by omega) ∧ v = b)) ∧
    (∀ u ∈ [a, p[p.length - 1]'(by omega)], ∀ v ∈ mid,
      G.Adj u v ↔ (u = a ∧ v = p[1]'(by omega)) ∨
        (u = p[p.length - 1]'(by omega) ∧ v = p[p.length - 2]'(by omega))) ∧
    (∀ u ∈ [p[0]'(by omega), b], ∀ v ∈ mid,
      G.Adj u v ↔ (u = p[0]'(by omega) ∧ v = p[1]'(by omega)) ∨
        (u = b ∧ v = p[p.length - 2]'(by omega))) := by
  intro mid
  have h1le : 1 ≤ p.length - 2 := by omega
  have haa0 : G.Adj a (p[0]'(by omega)) := (hA 0 (by omega)).mpr (Or.inl rfl)
  have hbbn1 : G.Adj b (p[p.length - 1]'(by omega)) := (hB _ (by omega)).mpr (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact iff_of_true haa0 (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false hab_nadj ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hbnot 0 (by omega) h
      · exact hanot _ (by omega) h
    · refine iff_of_false (fun h => by
        rcases (path_adj_iff hp (by omega) (by omega)).mp h with h' | h' <;> omega) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hanot _ (by omega) h.symm
      · exact hbnot 0 (by omega) h.symm
    · exact iff_of_true hbbn1.symm (Or.inr ⟨rfl, rfl⟩)
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨c, hc, hc1, hc2, rfl⟩ := (mem_slice_iff p h1le (by omega)).mp hv
    rcases hu with rfl | rfl
    · rw [hA c hc]
      refine ⟨fun h => Or.inl ⟨rfl, hp.nodup.getElem_inj_iff.mpr (by omega)⟩, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact Or.inr (Or.inl (hp.nodup.getElem_inj_iff.mp h))
      · exact absurd h (hanot _ (by omega))
    · rw [path_adj_iff hp (by omega) hc]
      refine ⟨fun h => Or.inr ⟨rfl, hp.nodup.getElem_inj_iff.mpr (by omega)⟩, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h.symm (hanot _ (by omega))
      · have := hp.nodup.getElem_inj_iff.mp h; omega
  · intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨c, hc, hc1, hc2, rfl⟩ := (mem_slice_iff p h1le (by omega)).mp hv
    rcases hu with rfl | rfl
    · rw [path_adj_iff hp (by omega) hc]
      refine ⟨fun h => Or.inl ⟨rfl, hp.nodup.getElem_inj_iff.mpr (by omega)⟩, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · have := hp.nodup.getElem_inj_iff.mp h; omega
      · exact absurd h.symm (hbnot 0 (by omega))
    · rw [hB c hc]
      refine ⟨fun h => Or.inr ⟨rfl, hp.nodup.getElem_inj_iff.mpr (by omega)⟩, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (hbnot 0 (by omega))
      · exact Or.inr (Or.inl (hp.nodup.getElem_inj_iff.mp h))

/-- If `a, b` is a leap for a path `p` of length at least four, then `G` contains a long prism. -/
theorem longPrism_of_leap {G : SimpleGraph V} {p : List V} {a b : V}
    (hleap : IsLeapForPath G p a b) (hlen : 4 ≤ pathLength p) :
    ∃ (α β : Fin 3 → V) (Q₁ Q₂ Q₃ : List V), IsLongPrism G α β Q₁ Q₂ Q₃ := by
  obtain ⟨hp, -, hab_ne, hab_nadj, hA, hB⟩ := hleap
  have hn : 5 ≤ p.length := by
    have : pathLength p = p.length - 1 := rfl
    omega
  obtain ⟨hanot, hbnot⟩ := leap_ends_ne_path hp hn hA hB
  obtain ⟨hc12, hc13, hc23⟩ := leap_prism_cross_edges hp hn hab_nadj hA hB hanot hbnot
  have haa0 : G.Adj a (p[0]'(by omega)) := (hA 0 (by omega)).mpr (Or.inl rfl)
  have haa1 : G.Adj a (p[1]'(by omega)) := (hA 1 (by omega)).mpr (Or.inr (Or.inl rfl))
  have haan : G.Adj a (p[p.length - 1]'(by omega)) := (hA _ (by omega)).mpr (Or.inr (Or.inr rfl))
  have hbb0 : G.Adj b (p[0]'(by omega)) := (hB 0 (by omega)).mpr (Or.inl rfl)
  have hbbn2 : G.Adj b (p[p.length - 2]'(by omega)) := (hB _ (by omega)).mpr (Or.inr (Or.inl rfl))
  have hbbn1 : G.Adj b (p[p.length - 1]'(by omega)) := (hB _ (by omega)).mpr (Or.inr (Or.inr rfl))
  have hslicefrom : IsPathFrom G ((p.drop 1).take (p.length - 2 - 1 + 1))
      (p[1]'(by omega)) (p[p.length - 2]'(by omega)) :=
    ⟨isPathList_slice hp (by omega) (by omega), head?_slice p (by omega) (by omega),
      getLast?_slice p (by omega) (by omega)⟩
  refine exists_isLongPrism_of_data (P₁ := [a, p[p.length - 1]'(by omega)])
    (P₂ := [p[0]'(by omega), b]) (P₃ := (p.drop 1).take (p.length - 2 - 1 + 1))
    haa0 haa1 ((path_adj_iff hp (by omega) (by omega)).mpr (Or.inl rfl))
    hbbn1.symm ((path_adj_iff hp (by omega) (by omega)).mpr (Or.inr (by omega))) hbbn2
    (hanot _ (by omega)) hab_ne (hanot _ (by omega))
    (fun h => absurd (hp.nodup.getElem_inj_iff.mp h) (by omega))
    (fun h => hbnot 0 (by omega) h.symm)
    (fun h => absurd (hp.nodup.getElem_inj_iff.mp h) (by omega))
    (fun h => absurd (hp.nodup.getElem_inj_iff.mp h) (by omega))
    (fun h => hbnot 1 (by omega) h.symm)
    (fun h => absurd (hp.nodup.getElem_inj_iff.mp h) (by omega))
    (isPathFrom_pair haan) (isPathFrom_pair hbb0.symm) hslicefrom hc12 hc13 hc23 ?_
  right; right
  have hslicelen : ((p.drop 1).take (p.length - 2 - 1 + 1)).length = p.length - 2 :=
    (length_slice p (by omega) (by omega)).trans (by omega)
  have : pathLength ((p.drop 1).take (p.length - 2 - 1 + 1)) = p.length - 3 := by
    simp only [pathLength, hslicelen]; omega
  have hpl : pathLength p = p.length - 1 := rfl
  omega

end PaperLib.PerfectGraph
