/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A shortest antipath through an anticonnected set

If `Q` is anticonnected, some vertex of `Q` misses `b₀`, and some vertex of `Q` misses a vertex of
`B`, then a shortest antipath in `Q` from a nonneighbour of `b₀` to a vertex missing part of `B`
exists. Its minimality gives two useful facts about the other vertices.

## Main results

* `exists_minimal_antipath`: the shortest antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `Q` be anticonnected, with some vertex of `Q` not adjacent to `b₀` and some vertex of `Q`
not adjacent to some vertex of `B`. Then there is an antipath `q₁-⋯-qₙ` inside `Q` such that `q₁`
misses `b₀`, `qₙ` misses some vertex of `B`, every `qᵢ` with `i ≥ 2` sees `b₀`, and every `qᵢ` with
`i ≤ n - 1` is complete to `B`. -/
theorem exists_minimal_antipath {G : SimpleGraph V} (Q B : Set V) (b₀ : V)
    (hQanti : AnticonnectedSet G Q)
    (hstart : ∃ q ∈ Q, ¬ G.Adj b₀ q)
    (hfin : ∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q) :
    ∃ (qs : List V) (q₁ qn : V),
      IsAntipathFrom G qs q₁ qn ∧ (∀ x ∈ qs, x ∈ Q) ∧
        ¬ G.Adj b₀ q₁ ∧ (∃ b ∈ B, ¬ G.Adj b qn) ∧
        (∀ x ∈ qs.tail, G.Adj b₀ x) ∧
        (∀ x ∈ qs.dropLast, ∀ b ∈ B, G.Adj x b) := by
  classical
  let Good : ℕ → Prop := fun n =>
    ∃ (qs : List V) (q₁ qn : V),
      IsAntipathFrom G qs q₁ qn ∧ (∀ x ∈ qs, x ∈ Q) ∧
        ¬ G.Adj b₀ q₁ ∧ (∃ b ∈ B, ¬ G.Adj b qn) ∧ qs.length = n
  have hex : ∃ n, Good n := by
    obtain ⟨q₁, hq₁Q, hb₀q₁⟩ := hstart
    obtain ⟨b, hbB, qn, hqnQ, hbqn⟩ := hfin
    obtain ⟨qs, hqs, hqsQ⟩ :=
      exists_isAntipathFrom_of_anticonnected hQanti hq₁Q hqnQ
    exact ⟨qs.length, qs, q₁, qn, hqs, hqsQ, hb₀q₁, ⟨b, hbB, hbqn⟩, rfl⟩
  obtain ⟨qs, q₁, qn, hqs, hqsQ, hb₀q₁, hBqn, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ (p : List V) (a c : V),
      IsAntipathFrom G p a c → (∀ x ∈ p, x ∈ Q) →
      ¬ G.Adj b₀ a → (∃ b ∈ B, ¬ G.Adj b c) → qs.length ≤ p.length := by
    intro p a c hp hpQ hba hBc
    rw [hlen]
    exact Nat.find_min' hex ⟨p, a, c, hp, hpQ, hba, hBc, rfl⟩
  have hpos : 0 < qs.length := path_length_pos hqs.1
  have hsuffix : ∀ (i : ℕ) (hi : i < qs.length),
      IsAntipathFrom G (qs.drop i) (qs[i]'hi) qn := by
    intro i hi
    refine ⟨isPathList_drop hqs.1 hi, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hi]
    · rw [List.getLast?_drop, ite_eq_right (by omega)]
      exact hqs.2.2
  have hprefix : ∀ (i : ℕ) (hi : i < qs.length),
      IsAntipathFrom G (qs.take (i + 1)) q₁ (qs[i]'hi) := by
    intro i hi
    refine ⟨isPathList_take hqs.1 (Nat.succ_pos i), ?_, ?_⟩
    · rw [List.head?_take, ite_eq_right (Nat.succ_ne_zero i)]
      exact hqs.2.1
    · have hlast := getLast?_slice qs (i := 0) (j := i) (by omega) hi
      simpa only [List.drop_zero, Nat.sub_zero] using hlast
  have hb₀tail : ∀ x ∈ qs.tail, G.Adj b₀ x := by
    intro x hx
    by_contra hbadj
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    have hi : j + 1 < qs.length := by
      rw [List.length_tail] at hj
      omega
    have hix : qs[j + 1]'hi = x := by
      rw [← hjx]
      simp only [List.getElem_tail]
    have hp := hsuffix (j + 1) hi
    rw [hix] at hp
    have hpQ : ∀ z ∈ qs.drop (j + 1), z ∈ Q := by
      intro z hz
      exact hqsQ z (List.mem_of_mem_drop hz)
    have hle := hmin (qs.drop (j + 1)) x qn hp hpQ hbadj hBqn
    rw [List.length_drop] at hle
    omega
  have hBdrop : ∀ x ∈ qs.dropLast, ∀ b ∈ B, G.Adj x b := by
    intro x hx b hbB
    by_contra hbadj
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    have hipre : i + 1 < qs.length := by
      have hdropLen : qs.dropLast.length = qs.length - 1 := List.length_dropLast
      omega
    have hiqs : i < qs.length := by
      omega
    have hix' : qs[i]'hiqs = x := by
      rw [← hix]
      simp only [List.getElem_dropLast]
    have hp := hprefix i hiqs
    rw [hix'] at hp
    have hpQ : ∀ z ∈ qs.take (i + 1), z ∈ Q := by
      intro z hz
      exact hqsQ z (List.mem_of_mem_take hz)
    have hle := hmin (qs.take (i + 1)) q₁ x hp hpQ hb₀q₁
      ⟨b, hbB, fun h => hbadj h.symm⟩
    have htakeLen : (qs.take (i + 1)).length = i + 1 := by
      rw [List.length_take]
      omega
    rw [htakeLen] at hle
    omega
  exact ⟨qs, q₁, qn, hqs, hqsQ, hb₀q₁, hBqn, hb₀tail, hBdrop⟩

end PaperLib.PerfectGraph
