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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.CycleArc
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# A path across a cycle with two complete edges

Let `G` be in `F₆`, and let `C` be a cycle `p₁-⋯-pₙ` with `n ≥ 6`. Let `1 < h < i` and `i + 1 < j <
n`, and suppose the only possible chord of `C` is `p_h p_j`. Let `Y` be an anticonnected set off `C`
whose complete vertices on `C` are exactly `pₙ, p₁, p_i, p_{i+1}`. This file shows that a path `F`
from `p_h` to `p_j` that avoids `Y`, and whose internal vertices have no neighbours on `C` other
than `p_h` and `p_j`, contains a `Y`-complete vertex. Suppose not. Closing `F` with arcs of `C`
gives holes and odd paths between `Y`-complete vertices, and the result on odd paths with complete
ends shows that `C` has length six. Then an antipath through `Y` gives a long prism in the
complement of `G`, which cannot happen in `F₆`.

## Main results

* `crossing_path_hits_yComplete`: the path contains a complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Builds an antipath `Q` with interior in `Y` between the chord endpoints `cycAt C x₀ (h - 1)`
and `cycAt C x₀ (j - 1)`, and shows that `Q.reverse` has length strictly greater than one. -/
private theorem exists_long_antipath_between_chord_ends (G : SimpleGraph V)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n)
    (hh2 : h = 2) (hi_h : i = h + 1) (hj_i : j = i + 2) (hn_j : n = j + 1)
    (Y : Set V) (hYC : ∀ y ∈ Y, y ∉ C) (hYanti : AnticonnectedSet G Y)
    (hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)))
    (hneidx : ∀ (s t : ℕ), s < C.length → t < C.length → s ≠ t →
      cycAt C x₀ s ≠ cycAt C x₀ t)
    (hFadj : G.Adj (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1))) :
    ∃ Q : List V,
      IsAntipathFrom G Q (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)) ∧
      (∀ v ∈ Q, v = cycAt C x₀ (h - 1) ∨ v = cycAt C x₀ (j - 1) ∨ v ∈ Y) ∧
      1 < pathLength Q.reverse := by
  classical
  have hpos : 0 < C.length := by omega
  have hnoncomp (k : ℕ) (hk : k < C.length) (hnot : ¬ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)) :
      ∃ y ∈ Y, ¬ G.Adj (cycAt C x₀ k) y := by
    have hnc : ¬ VertexComplete G (cycAt C x₀ k) Y := fun hvc => hnot ((hYidx k hk).mp hvc)
    rw [VertexComplete] at hnc
    push Not at hnc
    exact hnc
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in (G := G) hYanti
    (u := cycAt C x₀ (h - 1)) (v := cycAt C x₀ (j - 1))
    (fun hm => hYC _ hm (cycAt_mem hpos _)) (fun hm => hYC _ hm (cycAt_mem hpos _))
    (hnoncomp (h - 1) (by omega) (by omega))
    (hnoncomp (j - 1) (by omega) (by omega))
  have hQmem3 : ∀ v ∈ Q, v = cycAt C x₀ (h - 1) ∨ v = cycAt C x₀ (j - 1) ∨ v ∈ Y := by
    intro v hv
    by_cases e1 : v = cycAt C x₀ (h - 1)
    · exact Or.inl e1
    by_cases e2 : v = cycAt C x₀ (j - 1)
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr (hQint v ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hv, e1, e2⟩)))
  have hQpos : 1 ≤ pathLength Q := by
    by_contra hc
    have hQl1 : Q.length = 1 := by
      have := path_length_pos hQ.1
      rw [pathLength.eq_1] at hc
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hQl1
    have a1 := hQ.2.1
    have a2 := hQ.2.2
    rw [hx] at a1 a2
    exact hneidx (h - 1) (j - 1) (by omega) (by omega) (by omega)
      ((Option.some_injective _ a1).symm.trans (Option.some_injective _ a2))
  have hQlong : 1 < pathLength Q.reverse := by
    rw [pathLength_reverse]
    rcases Nat.lt_or_ge 1 (pathLength Q) with hl | hl
    · exact hl
    · exact absurd hFadj ((isPathFrom_ends_adj_of_length_one hQ (by omega)).2)
  exact ⟨Q, hQ, hQmem3, hQlong⟩

omit [Fintype V] [DecidableEq V] in
/-- Characterises complement edges between a pair `[cycAt C x₀ a, cycAt C x₀ b]` of `Y`-complete
cycle vertices and the reversed antipath `Q.reverse`. -/
private theorem compl_adj_pair_to_antipath {G : SimpleGraph V} {C : List V} {x₀ : V}
    {n h i j : ℕ} (hlen : C.length = n) (hh2 : h = 2) (hi_h : i = h + 1) (hj_i : j = i + 2)
    (hn_j : n = j + 1) {Y : Set V} (hYC : ∀ y ∈ Y, y ∉ C)
    (hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    {Q : List V} (hQmem3 : ∀ v ∈ Q, v = cycAt C x₀ (h - 1) ∨ v = cycAt C x₀ (j - 1) ∨ v ∈ Y)
    {a b : ℕ} (ha : a < C.length) (hb : b < C.length)
    (hac : a = n - 1 ∨ a = 0 ∨ a = i - 1 ∨ a = i)
    (hbc : b = n - 1 ∨ b = 0 ∨ b = i - 1 ∨ b = i) (hab : a ≠ b)
    (ha_j : Gᶜ.Adj (cycAt C x₀ a) (cycAt C x₀ (j - 1)))
    (ha_h : G.Adj (cycAt C x₀ a) (cycAt C x₀ (h - 1)))
    (hb_h : Gᶜ.Adj (cycAt C x₀ b) (cycAt C x₀ (h - 1)))
    (hb_j : G.Adj (cycAt C x₀ b) (cycAt C x₀ (j - 1))) :
    ∀ u ∈ [cycAt C x₀ a, cycAt C x₀ b], ∀ v ∈ Q.reverse,
      (Gᶜ.Adj u v ↔ (u = cycAt C x₀ a ∧ v = cycAt C x₀ (j - 1)) ∨
                    (u = cycAt C x₀ b ∧ v = cycAt C x₀ (h - 1))) := by
  have hpos : 0 < C.length := by omega
  have hYnotC : ∀ v ∈ Y, ∀ (k : ℕ), v ≠ cycAt C x₀ k :=
    fun v hv k he => hYC v hv (he ▸ cycAt_mem hpos k)
  have hYcnotadj : ∀ (k : ℕ), k < C.length → (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i) →
      ∀ v ∈ Y, ¬ Gᶜ.Adj (cycAt C x₀ k) v :=
    fun k hk hkc v hv hadj => hadj.2 ((hYidx k hk).mpr hkc v hv)
  intro u hu v hv
  rw [List.mem_reverse] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · rcases hQmem3 v hv with rfl | rfl | hvY
    · refine iff_of_false (fun hadj => hadj.2 ha_h) ?_
      rintro (⟨-, ec⟩ | ⟨ec, -⟩)
      · exact absurd ((heqidx (h - 1) (j - 1) (by omega) (by omega)).mp ec) (by omega)
      · exact hab ((heqidx a b ha hb).mp ec)
    · exact iff_of_true ha_j (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false (hYcnotadj a ha hac v hvY) ?_
      rintro (⟨-, ec⟩ | ⟨-, ec⟩) <;> exact hYnotC v hvY _ ec
  · rcases hQmem3 v hv with rfl | rfl | hvY
    · exact iff_of_true hb_h (Or.inr ⟨rfl, rfl⟩)
    · refine iff_of_false (fun hadj => hadj.2 hb_j) ?_
      rintro (⟨ec, -⟩ | ⟨-, ec⟩)
      · exact hab ((heqidx b a hb ha).mp ec).symm
      · exact absurd ((heqidx (j - 1) (h - 1) (by omega) (by omega)).mp ec) (by omega)
    · refine iff_of_false (hYcnotadj b hb hbc v hvY) ?_
      rintro (⟨-, ec⟩ | ⟨-, ec⟩) <;> exact hYnotC v hvY _ ec

omit [Fintype V] [DecidableEq V] in
/-- Final contradiction in `crossing_path_hits_yComplete` once `n = 6`: an antipath between the
chord ends and two non-edges of the cycle form a long prism in `Gᶜ`. -/
private theorem false_of_six_cycle_chord_prism (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n)
    (hh2 : h = 2) (hi_h : i = h + 1) (hj_i : j = i + 2) (hn_j : n = j + 1)
    (Y : Set V) (hYC : ∀ y ∈ Y, y ∉ C) (hYanti : AnticonnectedSet G Y)
    (hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    (hneidx : ∀ (s t : ℕ), s < C.length → t < C.length → s ≠ t →
      cycAt C x₀ s ≠ cycAt C x₀ t)
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hadjU : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t))
    (hFadj : G.Adj (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1))) :
    False := by
  classical
  have ⟨⟨_, _, hnoLongPrismC⟩, _⟩ := hG
  have hcadj : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t ≠ s + 1) → (s ≠ t + 1) → ¬(s = 0 ∧ t = C.length - 1) → ¬(t = 0 ∧ s = C.length - 1) →
      ¬(s = h - 1 ∧ t = j - 1) → ¬(s = j - 1 ∧ t = h - 1) → s ≠ t →
      Gᶜ.Adj (cycAt C x₀ s) (cycAt C x₀ t) := by
    intro s t hs ht k1 k2 k3 k4 k5 k6 k7
    refine ⟨hneidx s t hs ht k7, fun hadj => ?_⟩
    rcases hadjD s t hs ht hadj with e | e | e | e | e | e
    · exact k1 e
    · exact k2 e
    · exact k3 e
    · exact k4 e
    · exact k5 e
    · exact k6 e
  obtain ⟨Q, hQ, hQmem3, hQlong⟩ := exists_long_antipath_between_chord_ends G C x₀ n h i j
    hlen hh2 hi_h hj_i hn_j Y hYC hYanti hYidx hneidx hFadj
  have hc0i := hcadj 0 i (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hci1n1 := hcadj (i - 1) (n - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc0i1 := hcadj 0 (i - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc0j1 := hcadj 0 (j - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hci1j1 := hcadj (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcin1 := hcadj i (n - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcih1 := hcadj i (h - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcn1h1 := hcadj (n - 1) (h - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq1 : IsPathFrom Gᶜ [cycAt C x₀ 0, cycAt C x₀ i] (cycAt C x₀ 0) (cycAt C x₀ i) :=
    ⟨isPathList_pair hc0i, by simp, by simp⟩
  have hq2 : IsPathFrom Gᶜ [cycAt C x₀ (i - 1), cycAt C x₀ (n - 1)]
      (cycAt C x₀ (i - 1)) (cycAt C x₀ (n - 1)) :=
    ⟨isPathList_pair hci1n1, by simp, by simp⟩
  have hq3 : IsPathFrom Gᶜ Q.reverse (cycAt C x₀ (j - 1)) (cycAt C x₀ (h - 1)) :=
    isPathFrom_reverse hQ
  have e12 : ∀ u ∈ [cycAt C x₀ 0, cycAt C x₀ i], ∀ v ∈ [cycAt C x₀ (i - 1), cycAt C x₀ (n - 1)],
      (Gᶜ.Adj u v ↔ (u = cycAt C x₀ 0 ∧ v = cycAt C x₀ (i - 1)) ∨
                    (u = cycAt C x₀ i ∧ v = cycAt C x₀ (n - 1))) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact iff_of_true hc0i1 (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false (fun hadj => hadj.2
        (hadjU 0 (n - 1) (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) ?_
      rintro (⟨-, ec⟩ | ⟨ec, -⟩)
      · exact absurd ((heqidx (n - 1) (i - 1) (by omega) (by omega)).mp ec) (by omega)
      · exact absurd ((heqidx 0 i (by omega) (by omega)).mp ec) (by omega)
    · refine iff_of_false (fun hadj => hadj.2
        (hadjU i (i - 1) (by omega) (by omega) (Or.inr (Or.inl (by omega))))) ?_
      rintro (⟨ec, -⟩ | ⟨-, ec⟩)
      · exact absurd ((heqidx i 0 (by omega) (by omega)).mp ec) (by omega)
      · exact absurd ((heqidx (i - 1) (n - 1) (by omega) (by omega)).mp ec) (by omega)
    · exact iff_of_true hcin1 (Or.inr ⟨rfl, rfl⟩)
  have e13 := compl_adj_pair_to_antipath hlen hh2 hi_h hj_i hn_j hYC hYidx heqidx hQmem3
    (a := 0) (b := i) (by omega) (by omega) (by omega) (by omega) (by omega)
    hc0j1 (hadjU 0 (h - 1) (by omega) (by omega) (Or.inl (by omega)))
    hcih1 (hadjU i (j - 1) (by omega) (by omega) (Or.inl (by omega)))
  have e23 := compl_adj_pair_to_antipath hlen hh2 hi_h hj_i hn_j hYC hYidx heqidx hQmem3
    (a := i - 1) (b := n - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    hci1j1 (hadjU (i - 1) (h - 1) (by omega) (by omega) (Or.inr (Or.inl (by omega))))
    hcn1h1 (hadjU (n - 1) (j - 1) (by omega) (by omega) (Or.inr (Or.inl (by omega))))
  exact hnoLongPrismC (exists_isLongPrism_of_data hc0i1 hc0j1 hci1j1 hcin1 hcih1 hcn1h1
    (hneidx 0 i (by omega) (by omega) (by omega))
    (hneidx 0 (n - 1) (by omega) (by omega) (by omega))
    (hneidx 0 (h - 1) (by omega) (by omega) (by omega))
    (hneidx (i - 1) i (by omega) (by omega) (by omega))
    (hneidx (i - 1) (n - 1) (by omega) (by omega) (by omega))
    (hneidx (i - 1) (h - 1) (by omega) (by omega) (by omega))
    (hneidx (j - 1) i (by omega) (by omega) (by omega))
    (hneidx (j - 1) (n - 1) (by omega) (by omega) (by omega))
    (hneidx (j - 1) (h - 1) (by omega) (by omega) (by omega))
    hq1 hq2 hq3 e12 e13 e23 (Or.inr (Or.inr hQlong)))

omit [DecidableEq V] [Fintype V] in
/-- Glues the mirror path `p_{i+1}-⋯-p_{j-1}-F.reverse-p_{h-1}-⋯-p_1` from `cycAt C x₀ i` to
`cycAt C x₀ 0`. -/
private theorem mirror_odd_path_isPathFrom (G : SimpleGraph V)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (F : List V) (hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)))
    (hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k))
    (hFmemC : ∀ x ∈ F, x ∈ C → (x = cycAt C x₀ (h - 1) ∨ x = cycAt C x₀ (j - 1)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hadjU : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t))
    (hcross : ∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j + h - 1),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j) ∨
                   (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2))))
    (hdisjFW : ∀ x ∈ F, x ∉ arc C x₀ j (n - j + h - 1))
    (hArcIdx : ∀ (a L : ℕ), a + L ≤ n → ∀ x ∈ arc C x₀ a L,
      ∃ b, a ≤ b ∧ b < a + L ∧ x = cycAt C x₀ b) :
    IsPathFrom G (arc C x₀ i (j - 1 - i) ++ (F.reverse ++ (arc C x₀ 0 (h - 1)).reverse))
      (cycAt C x₀ i) (cycAt C x₀ 0) := by
  have hpos : 0 < C.length := by omega
  have hn4 : 4 ≤ C.length := by omega
  have hsubW2 : ∀ x ∈ arc C x₀ 0 (h - 1), x ∈ arc C x₀ j (n - j + h - 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff C x₀ 0 (h - 1) x).mp hx
    refine (mem_arc_iff C x₀ j (n - j + h - 1) _).mpr ⟨n - j + t, by omega, cycAt_congr ?_⟩
    have heq : j + (n - j + t) = (0 + t) + C.length := by omega
    rw [heq, Nat.add_mod_right]
  have hE1exc : ∀ t, t < j - 1 - i → ∀ u, u < j - 1 - i →
      ¬ ((i + t) % C.length = h - 1 ∧ (i + u) % C.length = j - 1) := by
    intro t ht u hu hcase
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcase
    omega
  have hE1 := arc_isPathFrom (G := G) hnodup hn4 hcycle hinduced x₀ i (j - 1 - i)
    (by omega) (by omega) hE1exc
  have hE1end : i + (j - 1 - i) - 1 = j - 2 := by omega
  rw [hE1end] at hE1
  have hE3exc : ∀ t, t < h - 1 → ∀ u, u < h - 1 →
      ¬ ((0 + t) % C.length = h - 1 ∧ (0 + u) % C.length = j - 1) := by
    intro t ht u hu hcase
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcase
    omega
  have hE3 := arc_isPathFrom (G := G) hnodup hn4 hcycle hinduced x₀ 0 (h - 1)
    (by omega) (by omega) hE3exc
  have hE3end : (0 : ℕ) + (h - 1) - 1 = h - 2 := by omega
  rw [hE3end] at hE3
  have hM'cross : ∀ x ∈ F.reverse, ∀ y ∈ (arc C x₀ 0 (h - 1)).reverse,
      (G.Adj x y ↔ (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2))) := by
    intro x hx y hy
    rw [List.mem_reverse] at hx hy
    obtain ⟨c, hc1, hc2, rfl⟩ := hArcIdx 0 (h - 1) (by omega) y hy
    rw [hcross x hx _ (hsubW2 _ hy)]
    constructor
    · rintro (⟨-, hr⟩ | hl)
      · exact absurd ((heqidx c j (by omega) (by omega)).mp hr) (by omega)
      · exact hl
    · exact Or.inr
  have hM' := glue_path (isPathFrom_reverse hF') (isPathFrom_reverse hE3)
    (fun x hx hy => hdisjFW x (List.mem_reverse.mp hx) (hsubW2 x (List.mem_reverse.mp hy)))
    hM'cross
  have hEcross : ∀ x ∈ arc C x₀ i (j - 1 - i), ∀ y ∈ (F.reverse ++ (arc C x₀ 0 (h - 1)).reverse),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 2) ∧ y = cycAt C x₀ (j - 1))) := by
    intro x hx y hy
    obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx i (j - 1 - i) (by omega) x hx
    rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hy
    rcases hy with hyF | hyA
    · by_cases e2 : y = cycAt C x₀ (j - 1)
      · subst e2
        constructor
        · intro hadj
          refine ⟨?_, rfl⟩
          rcases hadjD b (j - 1) (by omega) (by omega) hadj with
            e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
          · exact (heqidx b (j - 2) (by omega) (by omega)).mpr (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
        · rintro ⟨ec, -⟩
          rw [heqidx b (j - 2) (by omega) (by omega)] at ec
          rw [ec]
          exact hadjU (j - 2) (j - 1) (by omega) (by omega) (Or.inl (by omega))
      by_cases e1 : y = cycAt C x₀ (h - 1)
      · subst e1
        refine iff_of_false ?_ ?_
        · intro hadj
          rcases hadjD b (h - 1) (by omega) (by omega) hadj with
            e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
        · rintro ⟨-, ec⟩
          exact absurd ((heqidx (h - 1) (j - 1) (by omega) (by omega)).mp ec) (by omega)
      · have hyint : y ∈ interior F := (mem_interior_iff_of_pathFrom hF').mpr ⟨hyF, e1, e2⟩
        refine iff_of_false (fun hadj => hFCn y hyint b (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hadj.symm)
          (fun ⟨_, ec⟩ => e2 ec)
    · obtain ⟨c, hc1, hc2, rfl⟩ := hArcIdx 0 (h - 1) (by omega) y hyA
      refine iff_of_false ?_ ?_
      · intro hadj
        rcases hadjD b c (by omega) (by omega) hadj with
          e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      · rintro ⟨-, ec⟩
        exact absurd ((heqidx c (j - 1) (by omega) (by omega)).mp ec) (by omega)
  have hEdisj : ∀ x ∈ arc C x₀ i (j - 1 - i), x ∉ (F.reverse ++ (arc C x₀ 0 (h - 1)).reverse) := by
    intro x hx hy
    obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx i (j - 1 - i) (by omega) x hx
    rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hy
    rcases hy with hyF | hyA
    · rcases hFmemC _ hyF (cycAt_mem hpos b) with e | e
      · exact absurd ((heqidx b (h - 1) (by omega) (by omega)).mp e) (by omega)
      · exact absurd ((heqidx b (j - 1) (by omega) (by omega)).mp e) (by omega)
    · obtain ⟨c, hc1, hc2, ec⟩ := hArcIdx 0 (h - 1) (by omega) _ hyA
      exact absurd ((heqidx b c (by omega) (by omega)).mp ec) (by omega)
  exact glue_path hE1 hM' hEdisj hEcross

omit [DecidableEq V] [Fintype V] in
/-- Applies the odd-path theorem to the mirror path from `cycAt C x₀ i` to `cycAt C x₀ 0`, forcing
`h = 2`, `F.length = 2`, and `j = i + 2`. -/
private theorem bounds_of_mirror_odd_path [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (Y : Set V) (hYC : ∀ y ∈ Y, y ∉ C) (hYanti : AnticonnectedSet G Y)
    (F : List V) (hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)))
    (hFY : ∀ w ∈ F, w ∉ Y) (hcon : ∀ w ∈ F, ¬ VertexComplete G w Y)
    (hFlen2 : 2 ≤ F.length)
    (hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k))
    (hFmemC : ∀ x ∈ F, x ∈ C → (x = cycAt C x₀ (h - 1) ∨ x = cycAt C x₀ (j - 1)))
    (hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hadjU : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t))
    (hcross : ∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j + h - 1),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j) ∨
                   (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2))))
    (hdisjFW : ∀ x ∈ F, x ∉ arc C x₀ j (n - j + h - 1))
    (hHeven : Even (F.length + (n - j + h - 1)))
    (hBeven : Even (n - i - 1))
    (hArcIdx : ∀ (a L : ℕ), a + L ≤ n → ∀ x ∈ arc C x₀ a L,
      ∃ b, a ≤ b ∧ b < a + L ∧ x = cycAt C x₀ b) :
    h = 2 ∧ F.length = 2 ∧ j = i + 2 := by
  classical
  have := Fintype.ofFinite V
  have hpos : 0 < C.length := by omega
  let E := arc C x₀ i (j - 1 - i) ++ (F.reverse ++ (arc C x₀ 0 (h - 1)).reverse)
  have hEpath : IsPathFrom G E (cycAt C x₀ i) (cycAt C x₀ 0) :=
    mirror_odd_path_isPathFrom G C x₀ n h i j hlen hn hh hhi hij hjn hnodup hcycle hinduced
      F hF' hFCn hFmemC heqidx hadjD hadjU hcross hdisjFW hArcIdx
  have hEmem : ∀ x ∈ E, (∃ b, ((i ≤ b ∧ b < j - 1) ∨ b < h - 1) ∧ x = cycAt C x₀ b) ∨ x ∈ F := by
    intro x hx
    simp only [E, List.mem_append, List.mem_reverse] at hx
    rcases hx with h1 | h1 | h1
    · obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx i (j - 1 - i) (by omega) x h1
      exact Or.inl ⟨b, Or.inl ⟨by omega, by omega⟩, rfl⟩
    · exact Or.inr h1
    · obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx 0 (h - 1) (by omega) x h1
      exact Or.inl ⟨b, Or.inr (by omega), rfl⟩
  have hEY : Y ⊆ {v : V | v ∈ E}ᶜ := fun y hyY hyE => by
    rcases hEmem y hyE with ⟨b, -, rfl⟩ | hyF
    · exact hYC _ hyY (cycAt_mem hpos b)
    · exact hFY y hyF hyY
  have hEcompl : ∀ x ∈ E, VertexComplete G x Y → (x = cycAt C x₀ i ∨ x = cycAt C x₀ 0) := by
    intro x hx hxc
    rcases hEmem x hx with ⟨b, hbr, rfl⟩ | hxF
    · have hk := (hYidx b (by omega)).mp hxc
      have hbi0 : b = i ∨ b = 0 := by omega
      rcases hbi0 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact absurd hxc (hcon x hxF)
  have hEnoedge : ¬ ∃ u ∈ E, ∃ v ∈ E, EdgeComplete G Y u v := by
    rintro ⟨u, hu, v, hv, hadj, hcu, hcv⟩
    rcases hEcompl u hu hcu with rfl | rfl <;> rcases hEcompl v hv hcv with rfl | rfl
    · exact G.irrefl hadj
    · rcases hadjD i 0 (by omega) (by omega) hadj with
        e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    · rcases hadjD 0 i (by omega) (by omega) hadj with
        e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    · exact G.irrefl hadj
  have hElen : E.length = (j - 1 - i) + (F.length + (h - 1)) := by
    simp only [E, List.length_append, List.length_reverse, arc_length]
  have hEodd : Odd (pathLength E) := by
    rw [pathLength.eq_1, hElen, Nat.odd_iff]
    rw [Nat.even_iff] at hHeven hBeven
    omega
  have hEconc := complete_edge_or_short_of_odd_path G hG.1 E (cycAt C x₀ i) (cycAt C x₀ 0)
    hEpath hEodd Y hEY hYanti
    ((hYidx i (by omega)).mpr (by omega)) ((hYidx 0 (by omega)).mpr (by omega))
  rcases hEconc with hedge | ⟨hl3, -⟩
  · exact absurd hedge hEnoedge
  · rw [pathLength.eq_1, hElen] at hl3
    exact ⟨by omega, by omega, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Glues the forward path `p_i-⋯-p_{h+1}-F-p_{j+1}-⋯-p_n` from `cycAt C x₀ (i - 1)` to
`cycAt C x₀ (n - 1)`. -/
private theorem forward_odd_path_isPathFrom (G : SimpleGraph V)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (F : List V) (hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)))
    (hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k))
    (hFmemC : ∀ x ∈ F, x ∈ C → (x = cycAt C x₀ (h - 1) ∨ x = cycAt C x₀ (j - 1)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hadjU : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t))
    (hcross : ∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j + h - 1),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j) ∨
                   (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2))))
    (hdisjFW : ∀ x ∈ F, x ∉ arc C x₀ j (n - j + h - 1))
    (hWexc : ∀ t, t < n - j + h - 1 → ∀ u, u < n - j + h - 1 →
      ¬ ((j + t) % C.length = h - 1 ∧ (j + u) % C.length = j - 1))
    (hArcIdx : ∀ (a L : ℕ), a + L ≤ n → ∀ x ∈ arc C x₀ a L,
      ∃ b, a ≤ b ∧ b < a + L ∧ x = cycAt C x₀ b) :
    IsPathFrom G ((arc C x₀ h (i - h)).reverse ++ (F ++ arc C x₀ j (n - j)))
      (cycAt C x₀ (i - 1)) (cycAt C x₀ (n - 1)) := by
  have hpos : 0 < C.length := by omega
  have hn4 : 4 ≤ C.length := by omega
  have hsubW : ∀ x ∈ arc C x₀ j (n - j), x ∈ arc C x₀ j (n - j + h - 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff C x₀ j (n - j) x).mp hx
    exact (mem_arc_iff C x₀ j (n - j + h - 1) _).mpr ⟨t, by omega, rfl⟩
  have hD3 := arc_isPathFrom (G := G) hnodup hn4 hcycle hinduced x₀ j (n - j)
    (by omega) (by omega) (fun t ht u hu => hWexc t (by omega) u (by omega))
  have hD3end : j + (n - j) - 1 = n - 1 := by omega
  rw [hD3end] at hD3
  have hMcross : ∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j)) := by
    intro x hxF y hy
    obtain ⟨c, hc1, hc2, rfl⟩ := hArcIdx j (n - j) (by omega) y hy
    rw [hcross x hxF _ (hsubW _ hy)]
    constructor
    · rintro (hl | ⟨-, hr⟩)
      · exact hl
      · exact absurd ((heqidx c (h - 2) (by omega) (by omega)).mp hr) (by omega)
    · exact Or.inl
  have hM := glue_path hF' hD3 (fun x hxF hx => hdisjFW x hxF (hsubW x hx)) hMcross
  have hRexc : ∀ t, t < i - h → ∀ u, u < i - h →
      ¬ ((h + t) % C.length = h - 1 ∧ (h + u) % C.length = j - 1) := by
    intro t ht u hu hcase
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcase
    omega
  have hR := arc_isPathFrom (G := G) hnodup hn4 hcycle hinduced x₀ h (i - h)
    (by omega) (by omega) hRexc
  have hRend : h + (i - h) - 1 = i - 1 := by omega
  rw [hRend] at hR
  have hDcross : ∀ x ∈ (arc C x₀ h (i - h)).reverse, ∀ y ∈ F ++ arc C x₀ j (n - j),
      (G.Adj x y ↔ (x = cycAt C x₀ h ∧ y = cycAt C x₀ (h - 1))) := by
    intro x hx y hy
    rw [List.mem_reverse] at hx
    obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx h (i - h) (by omega) x hx
    rw [List.mem_append] at hy
    rcases hy with hyF | hyA
    · by_cases e1 : y = cycAt C x₀ (h - 1)
      · subst e1
        constructor
        · intro hadj
          refine ⟨?_, rfl⟩
          rcases hadjD b (h - 1) (by omega) (by omega) hadj with
            e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
          · exact absurd e (by omega)
          · exact (heqidx b h (by omega) (by omega)).mpr (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
          · exact absurd e (by omega)
        · rintro ⟨ec, -⟩
          rw [heqidx b h (by omega) (by omega)] at ec
          rw [ec]
          exact hadjU h (h - 1) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
      by_cases e2 : y = cycAt C x₀ (j - 1)
      · subst e2
        refine iff_of_false ?_ ?_
        · intro hadj
          rcases hadjD b (j - 1) (by omega) (by omega) hadj with
            e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
        · rintro ⟨-, ec⟩
          exact absurd ((heqidx (j - 1) (h - 1) (by omega) (by omega)).mp ec) (by omega)
      · have hyint : y ∈ interior F := (mem_interior_iff_of_pathFrom hF').mpr ⟨hyF, e1, e2⟩
        refine iff_of_false (fun hadj => hFCn y hyint b (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hadj.symm)
          (fun ⟨_, ec⟩ => e1 ec)
    · obtain ⟨c, hc1, hc2, rfl⟩ := hArcIdx j (n - j) (by omega) y hyA
      refine iff_of_false ?_ ?_
      · intro hadj
        rcases hadjD b c (by omega) (by omega) hadj with
          e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      · rintro ⟨-, ec⟩
        exact absurd ((heqidx c (h - 1) (by omega) (by omega)).mp ec) (by omega)
  have hDdisj : ∀ x ∈ (arc C x₀ h (i - h)).reverse, x ∉ F ++ arc C x₀ j (n - j) := by
    intro x hx hy
    rw [List.mem_reverse] at hx
    obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx h (i - h) (by omega) x hx
    rw [List.mem_append] at hy
    rcases hy with hyF | hyA
    · rcases hFmemC _ hyF (cycAt_mem hpos b) with e | e
      · exact absurd ((heqidx b (h - 1) (by omega) (by omega)).mp e) (by omega)
      · exact absurd ((heqidx b (j - 1) (by omega) (by omega)).mp e) (by omega)
    · obtain ⟨c, hc1, hc2, ec⟩ := hArcIdx j (n - j) (by omega) _ hyA
      exact absurd ((heqidx b c (by omega) (by omega)).mp ec) (by omega)
  exact glue_path (isPathFrom_reverse hR) hM hDdisj hDcross

omit [DecidableEq V] [Fintype V] in
/-- Applies the odd-path theorem to the forward path from `cycAt C x₀ (i - 1)` to
`cycAt C x₀ (n - 1)`, forcing `i = h + 1`, `F.length = 2`, and `n = j + 1`. -/
private theorem bounds_of_forward_odd_path [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (Y : Set V) (hYC : ∀ y ∈ Y, y ∉ C) (hYanti : AnticonnectedSet G Y)
    (F : List V) (hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)))
    (hFY : ∀ w ∈ F, w ∉ Y) (hcon : ∀ w ∈ F, ¬ VertexComplete G w Y)
    (hFlen2 : 2 ≤ F.length)
    (hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k))
    (hFmemC : ∀ x ∈ F, x ∈ C → (x = cycAt C x₀ (h - 1) ∨ x = cycAt C x₀ (j - 1)))
    (hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hadjU : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t))
    (hcross : ∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j + h - 1),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j) ∨
                   (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2))))
    (hdisjFW : ∀ x ∈ F, x ∉ arc C x₀ j (n - j + h - 1))
    (hWexc : ∀ t, t < n - j + h - 1 → ∀ u, u < n - j + h - 1 →
      ¬ ((j + t) % C.length = h - 1 ∧ (j + u) % C.length = j - 1))
    (hHeven : Even (F.length + (n - j + h - 1)))
    (hAeven : Even (i - 1))
    (hArcIdx : ∀ (a L : ℕ), a + L ≤ n → ∀ x ∈ arc C x₀ a L,
      ∃ b, a ≤ b ∧ b < a + L ∧ x = cycAt C x₀ b) :
    i = h + 1 ∧ F.length = 2 ∧ n = j + 1 := by
  classical
  have := Fintype.ofFinite V
  have hpos : 0 < C.length := by omega
  let D := (arc C x₀ h (i - h)).reverse ++ (F ++ arc C x₀ j (n - j))
  have hDpath : IsPathFrom G D (cycAt C x₀ (i - 1)) (cycAt C x₀ (n - 1)) :=
    forward_odd_path_isPathFrom G C x₀ n h i j hlen hn hh hhi hij hjn hnodup hcycle hinduced
      F hF' hFCn hFmemC heqidx hadjD hadjU hcross hdisjFW hWexc hArcIdx
  have hDmem : ∀ x ∈ D,
      (∃ b, ((h ≤ b ∧ b < i) ∨ (j ≤ b ∧ b < n)) ∧ x = cycAt C x₀ b) ∨ x ∈ F := by
    intro x hx
    simp only [D, List.mem_append, List.mem_reverse] at hx
    rcases hx with h1 | h1 | h1
    · obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx h (i - h) (by omega) x h1
      exact Or.inl ⟨b, Or.inl ⟨by omega, by omega⟩, rfl⟩
    · exact Or.inr h1
    · obtain ⟨b, hb1, hb2, rfl⟩ := hArcIdx j (n - j) (by omega) x h1
      exact Or.inl ⟨b, Or.inr ⟨by omega, by omega⟩, rfl⟩
  have hDY : Y ⊆ {v : V | v ∈ D}ᶜ := fun y hyY hyD => by
    rcases hDmem y hyD with ⟨b, -, rfl⟩ | hyF
    · exact hYC _ hyY (cycAt_mem hpos b)
    · exact hFY y hyF hyY
  have hDcompl : ∀ x ∈ D, VertexComplete G x Y →
      (x = cycAt C x₀ (i - 1) ∨ x = cycAt C x₀ (n - 1)) := by
    intro x hx hxc
    rcases hDmem x hx with ⟨b, hbr, rfl⟩ | hxF
    · have hk := (hYidx b (by omega)).mp hxc
      have hbin : b = i - 1 ∨ b = n - 1 := by omega
      rcases hbin with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact absurd hxc (hcon x hxF)
  have hDnoedge : ¬ ∃ u ∈ D, ∃ v ∈ D, EdgeComplete G Y u v := by
    rintro ⟨u, hu, v, hv, hadj, hcu, hcv⟩
    rcases hDcompl u hu hcu with rfl | rfl <;> rcases hDcompl v hv hcv with rfl | rfl
    · exact G.irrefl hadj
    · rcases hadjD (i - 1) (n - 1) (by omega) (by omega) hadj with
        e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    · rcases hadjD (n - 1) (i - 1) (by omega) (by omega) hadj with
        e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    · exact G.irrefl hadj
  have hDlen : D.length = (i - h) + (F.length + (n - j)) := by
    simp only [D, List.length_append, List.length_reverse, arc_length]
  have hDodd : Odd (pathLength D) := by
    rw [pathLength.eq_1, hDlen, Nat.odd_iff]
    rw [Nat.even_iff] at hHeven hAeven
    omega
  have hDconc := complete_edge_or_short_of_odd_path G hG.1 D
    (cycAt C x₀ (i - 1)) (cycAt C x₀ (n - 1)) hDpath hDodd Y hDY hYanti
    ((hYidx (i - 1) (by omega)).mpr (by omega)) ((hYidx (n - 1) (by omega)).mpr (by omega))
  rcases hDconc with hedge | ⟨hl3, -⟩
  · exact absurd hedge hDnoedge
  · rw [pathLength.eq_1, hDlen] at hl3
    exact ⟨by omega, by omega, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Gluing `F` with the wrap-around arc `arc C x₀ j (n - j + h - 1)` produces a hole in `G`, so
`F.length + (n - j + h - 1)` is even; also returns the cross-adjacency and disjointness facts. -/
private theorem even_crossing_hole_length (G : SimpleGraph V) (hBerge : IsBerge G)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (F : List V) (hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)))
    (hFlen2 : 2 ≤ F.length)
    (hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k))
    (hFmemC : ∀ x ∈ F, x ∈ C → (x = cycAt C x₀ (h - 1) ∨ x = cycAt C x₀ (j - 1)))
    (heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t))
    (hneidx : ∀ (s t : ℕ), s < C.length → t < C.length → s ≠ t →
      cycAt C x₀ s ≠ cycAt C x₀ t)
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hadjU : ∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t)) :
    (∀ t, t < n - j + h - 1 → ∀ u, u < n - j + h - 1 →
        ¬ ((j + t) % C.length = h - 1 ∧ (j + u) % C.length = j - 1)) ∧
      (∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j + h - 1),
        (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j) ∨
                     (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2)))) ∧
      (∀ x ∈ F, x ∉ arc C x₀ j (n - j + h - 1)) ∧
      Even (F.length + (n - j + h - 1)) := by
  have hpos : 0 < C.length := by omega
  have hn4 : 4 ≤ C.length := by omega
  have hWexc : ∀ t, t < n - j + h - 1 → ∀ u, u < n - j + h - 1 →
      ¬ ((j + t) % C.length = h - 1 ∧ (j + u) % C.length = j - 1) := by
    intro t ht u hu hcase
    rw [mod_two_cases (by omega : j + t < 2 * C.length)] at hcase
    rcases Nat.lt_or_ge (j + t) C.length with c | c
    · rw [ite_eq_left c] at hcase; omega
    · rw [ite_eq_right (by omega)] at hcase; omega
  have hW := arc_isPathFrom (G := G) hnodup hn4 hcycle hinduced x₀ j (n - j + h - 1)
    (by omega) (by omega) hWexc
  have hWend : cycAt C x₀ (j + (n - j + h - 1) - 1) = cycAt C x₀ (h - 2) := by
    refine cycAt_congr ?_
    have heq : j + (n - j + h - 1) - 1 = (h - 2) + C.length := by omega
    rw [heq, Nat.add_mod_right]
  rw [hWend] at hW
  have hWmem : ∀ x ∈ arc C x₀ j (n - j + h - 1), ∃ b : ℕ, b < C.length ∧
      x = cycAt C x₀ b ∧ ((j ≤ b ∧ b ≤ n - 1) ∨ b ≤ h - 2) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff C x₀ j (n - j + h - 1) x).mp hx
    refine ⟨(j + t) % C.length, Nat.mod_lt _ hpos,
      (cycAt_mod_lt hpos (j + t)).trans (cycAt_of_lt (Nat.mod_lt _ hpos)).symm, ?_⟩
    rw [mod_two_cases (by omega : j + t < 2 * C.length)]
    rcases Nat.lt_or_ge (j + t) C.length with c | c
    · rw [ite_eq_left c]; left; omega
    · rw [ite_eq_right (by omega)]; right; omega
  have hcross : ∀ x ∈ F, ∀ y ∈ arc C x₀ j (n - j + h - 1),
      (G.Adj x y ↔ (x = cycAt C x₀ (j - 1) ∧ y = cycAt C x₀ j) ∨
                   (x = cycAt C x₀ (h - 1) ∧ y = cycAt C x₀ (h - 2))) := by
    intro x hxF y hyW
    obtain ⟨b, hb, rfl, hbr⟩ := hWmem y hyW
    have hjlt : j - 1 < C.length := by omega
    have hhlt : h - 1 < C.length := by omega
    have hh2lt : h - 2 < C.length := by omega
    have hjjlt : j < C.length := by omega
    by_cases e1 : x = cycAt C x₀ (h - 1)
    · subst e1
      constructor
      · intro hadj
        rcases hadjD (h - 1) b hhlt hb hadj with e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
        · exfalso; omega
        · exact Or.inr ⟨rfl, (heqidx b (h - 2) hb hh2lt).mpr (by omega)⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      · rintro (⟨ec, -⟩ | ⟨-, ec⟩)
        · exact absurd ec (hneidx (h - 1) (j - 1) hhlt hjlt (by omega))
        · rw [heqidx b (h - 2) hb hh2lt] at ec
          subst ec
          exact hadjU (h - 1) (h - 2) hhlt hh2lt (Or.inr (Or.inl (by omega)))
    by_cases e2 : x = cycAt C x₀ (j - 1)
    · subst e2
      constructor
      · intro hadj
        rcases hadjD (j - 1) b hjlt hb hadj with e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
        · exact Or.inl ⟨rfl, (heqidx b j hb hjjlt).mpr (by omega)⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      · rintro (⟨-, ec⟩ | ⟨ec, -⟩)
        · rw [heqidx b j hb hjjlt] at ec
          rw [ec]
          exact hadjU (j - 1) j hjlt hjjlt (Or.inl (by omega))
        · exact absurd ec (hneidx (j - 1) (h - 1) hjlt hhlt (by omega))
    · have hxint : x ∈ interior F := (mem_interior_iff_of_pathFrom hF').mpr ⟨hxF, e1, e2⟩
      refine iff_of_false
        (hFCn x hxint b (by rw [Nat.mod_eq_of_lt hb]; omega) (by rw [Nat.mod_eq_of_lt hb]; omega))
        ?_
      rintro (⟨ec, -⟩ | ⟨ec, -⟩)
      · exact e2 ec
      · exact e1 ec
  have hdisjFW : ∀ x ∈ F, x ∉ arc C x₀ j (n - j + h - 1) := by
    intro x hxF hxW
    obtain ⟨b, hb, hxb, hbr⟩ := hWmem x hxW
    rcases hFmemC x hxF (by rw [hxb]; exact cycAt_mem hpos b) with e | e
    · rw [hxb, heqidx b (h - 1) hb (by omega)] at e; omega
    · rw [hxb, heqidx b (j - 1) hb (by omega)] at e; omega
  have hhole : IsHoleList G (F ++ arc C x₀ j (n - j + h - 1)) :=
    glue_hole hF' hW hdisjFW hcross (by rw [arc_length]; omega)
  have hHeven : Even (F.length + (n - j + h - 1)) := by
    simpa only [holeLength, List.length_append, arc_length] using hBerge.even_of_isHoleList hhole
  exact ⟨hWexc, hcross, hdisjFW, hHeven⟩

omit [DecidableEq V] [Fintype V] in
/-- Both arcs `p₁-⋯-p_i` and `p_{i+1}-⋯-p_n` between the `Y`-complete edges have even length. -/
private theorem even_arcs_between_complete_edges [Finite V] (G : SimpleGraph V) (hBerge : IsBerge G)
    (C : List V) (x₀ : V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (Y : Set V) (hYC : ∀ y ∈ Y, y ∉ C) (hYanti : AnticonnectedSet G Y)
    (hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)))
    (hadjD : ∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1)))
    (hArcIdx : ∀ (a L : ℕ), a + L ≤ n → ∀ x ∈ arc C x₀ a L,
      ∃ b, a ≤ b ∧ b < a + L ∧ x = cycAt C x₀ b) :
    Even (i - 1) ∧ Even (n - i - 1) := by
  classical
  have := Fintype.ofFinite V
  have hpos : 0 < C.length := by omega
  have hn4 : 4 ≤ C.length := by omega
  have hArcY : ∀ (a L : ℕ), ∀ w ∈ arc C x₀ a L, w ∉ Y := fun a L w hw hwY => by
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff C x₀ a L w).mp hw
    exact hYC _ hwY (cycAt_mem hpos _)
  have even_arc (a L wit : ℕ) (haL : a + L ≤ n) (hL2 : 2 ≤ L) (hLn : L < C.length)
      (hwit : wit < C.length)
      (hexc : ∀ t, t < L → ∀ u, u < L →
        ¬ ((a + t) % C.length = h - 1 ∧ (a + u) % C.length = j - 1))
      (hcompA : a = n - 1 ∨ a = 0 ∨ a = i - 1 ∨ a = i)
      (hcompB : a + L - 1 = n - 1 ∨ a + L - 1 = 0 ∨ a + L - 1 = i - 1 ∨ a + L - 1 = i)
      (hcompW : wit = n - 1 ∨ wit = 0 ∨ wit = i - 1 ∨ wit = i)
      (hnoedge : ∀ b1 b2, a ≤ b1 → b1 < a + L → a ≤ b2 → b2 < a + L →
        (b1 = n - 1 ∨ b1 = 0 ∨ b1 = i - 1 ∨ b1 = i) →
        (b2 = n - 1 ∨ b2 = 0 ∨ b2 = i - 1 ∨ b2 = i) →
        ¬ (b2 = b1 + 1 ∨ b1 = b2 + 1 ∨ (b1 = 0 ∧ b2 = C.length - 1) ∨
           (b2 = 0 ∧ b1 = C.length - 1) ∨ (b1 = h - 1 ∧ b2 = j - 1) ∨
           (b1 = j - 1 ∧ b2 = h - 1)))
      (hwitNadj : ∀ b, a < b → b < a + L - 1 →
        ¬ (b = wit + 1 ∨ wit = b + 1 ∨ (wit = 0 ∧ b = C.length - 1) ∨
           (b = 0 ∧ wit = C.length - 1) ∨ (wit = h - 1 ∧ b = j - 1) ∨
           (wit = j - 1 ∧ b = h - 1))) :
      Even (L - 1) := by
    rcases Nat.even_or_odd (L - 1) with he | ho
    · exact he
    exfalso
    have hP := arc_isPathFrom (G := G) hnodup hn4 hcycle hinduced x₀ a L (by omega) (by omega) hexc
    have hPnoedge : ¬ ∃ u ∈ arc C x₀ a L, ∃ v ∈ arc C x₀ a L, EdgeComplete G Y u v := by
      rintro ⟨u, hu, v, hv, hadj, hcu, hcv⟩
      obtain ⟨b1, hb10, hb1i, rfl⟩ := hArcIdx a L haL u hu
      obtain ⟨b2, hb20, hb2i, rfl⟩ := hArcIdx a L haL v hv
      exact hnoedge b1 b2 hb10 hb1i hb20 hb2i
        ((hYidx b1 (by omega)).mp hcu) ((hYidx b2 (by omega)).mp hcv)
        (hadjD b1 b2 (by omega) (by omega) hadj)
    have hconc := exists_interior_adj_of_vertexComplete G hBerge Y hYanti
      (arc C x₀ a L) (cycAt C x₀ a) (cycAt C x₀ (a + L - 1)) hP (hArcY a L)
      (by rw [pathLength.eq_1, arc_length]; exact ho)
      ((hYidx a (by omega)).mpr hcompA) ((hYidx (a + L - 1) (by omega)).mpr hcompB) hPnoedge
    obtain ⟨w, hwint, hwadj⟩ := hconc (cycAt C x₀ wit) ((hYidx wit hwit).mpr hcompW)
    obtain ⟨hwmem, hw1, hw2⟩ := (mem_interior_iff_of_pathFrom hP).mp hwint
    obtain ⟨b, hb0, hbi, rfl⟩ := hArcIdx a L haL w hwmem
    have hbne1 : b ≠ a := fun h => hw1 (h ▸ rfl)
    have hbne2 : b ≠ a + L - 1 := fun h => hw2 (h ▸ rfl)
    exact hwitNadj b (by omega) (by omega) (hadjD wit b hwit (by omega) hwadj)
  constructor
  · exact even_arc 0 i i (by omega) (by omega) (by omega) (by omega)
      (fun t ht u hu hcase => by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcase; omega)
      (by omega) (by omega) (by omega) (fun b1 b2 _ _ _ _ _ _ => by omega) (fun b _ _ => by omega)
  · exact even_arc i (n - i) (i - 1) (by omega) (by omega) (by omega) (by omega)
      (fun t ht u hu hcase => by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcase; omega)
      (by omega) (by omega) (by omega) (fun b1 b2 _ _ _ _ _ _ => by omega) (fun b _ _ => by omega)

omit [Fintype V] [DecidableEq V] in
/-- Translates cycle adjacency and non-adjacency hypotheses into index relations on `cycAt C x₀`. -/
private theorem cycAt_adj_index_relations {G : SimpleGraph V} {C : List V} {x₀ : V}
    {n h i j : ℕ} (hlen : C.length = n) (hn : 6 ≤ n) (hh : 1 < h) (hhi : h < i)
    (hij : i + 1 < j) (hjn : j < n)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1)))) :
    (∀ s t : ℕ,
      (t % C.length = (s + 1) % C.length ∨ s % C.length = (t + 1) % C.length) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t)) ∧
    (∀ (s t : ℕ), s < C.length → t < C.length →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1) ∨
       (s = h - 1 ∧ t = j - 1) ∨ (s = j - 1 ∧ t = h - 1))) ∧
    (∀ (s t : ℕ), s < C.length → t < C.length →
      (t = s + 1 ∨ s = t + 1 ∨ (s = 0 ∧ t = C.length - 1) ∨ (t = 0 ∧ s = C.length - 1)) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t)) := by
  have hpos : 0 < C.length := by omega
  have hadjm : ∀ s t : ℕ,
      (t % C.length = (s + 1) % C.length ∨ s % C.length = (t + 1) % C.length) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t) := by
    intro s t hst
    rw [cycAt_mod_lt hpos, cycAt_mod_lt hpos]
    refine hcycle _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) ?_
    rcases hst with hc | hc
    · left; rw [Nat.mod_add_mod]; exact hc
    · right; rw [Nat.mod_add_mod]; exact hc
  have hnadjm : ∀ s t : ℕ,
      t % C.length ≠ (s + 1) % C.length → s % C.length ≠ (t + 1) % C.length →
      ¬(s % C.length = h - 1 ∧ t % C.length = j - 1) →
      ¬(s % C.length = j - 1 ∧ t % C.length = h - 1) →
      ¬ G.Adj (cycAt C x₀ s) (cycAt C x₀ t) := by
    intro s t h1 h2 h3 h4 hadj
    rw [cycAt_mod_lt hpos, cycAt_mod_lt hpos] at hadj
    rcases hinduced _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hadj with (hc | hc) | (he | he)
    · exact h1 (by rw [hc, Nat.mod_add_mod])
    · exact h2 (by rw [hc, Nat.mod_add_mod])
    · exact h3 he
    · exact h4 he
  refine ⟨hadjm, ?_, ?_⟩
  · intro s t hs ht hadj
    by_contra hc
    push Not at hc
    refine hnadjm s t ?_ ?_ ?_ ?_ hadj
    · rw [Nat.mod_eq_of_lt ht, mod_two_cases (by omega : s + 1 < 2 * C.length)]
      rcases Nat.lt_or_ge (s + 1) C.length with c | c
      · rw [ite_eq_left c]; omega
      · rw [ite_eq_right (by omega)]; omega
    · rw [Nat.mod_eq_of_lt hs, mod_two_cases (by omega : t + 1 < 2 * C.length)]
      rcases Nat.lt_or_ge (t + 1) C.length with c | c
      · rw [ite_eq_left c]; omega
      · rw [ite_eq_right (by omega)]; omega
    · rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]; omega
    · rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]; omega
  · intro s t hs ht hcase
    refine hadjm s t ?_
    have hwrap : C.length - 1 + 1 = C.length := by omega
    rcases hcase with e | e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; rw [e]
    · right; rw [e]
    · right; rw [e1, e2, hwrap, Nat.mod_self, Nat.zero_mod]
    · left; rw [e1, e2, hwrap, Nat.mod_self, Nat.zero_mod]

omit [Fintype V] [DecidableEq V] in
/-- Any vertex shared by the crossing path `F` and the cycle `C` must be one of the two endpoints
`cycAt C x₀ (h - 1)` or `cycAt C x₀ (j - 1)`. -/
private theorem mem_ends_of_mem_crossing_path_and_cycle {G : SimpleGraph V} {C : List V} {x₀ : V}
    {n h i j : ℕ} (hlen : C.length = n) (hn : 6 ≤ n) (hh : 1 < h) (hhi : h < i)
    (hij : i + 1 < j) (hjn : j < n) {F : List V}
    (hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)))
    (hadjm : ∀ s t : ℕ,
      (t % C.length = (s + 1) % C.length ∨ s % C.length = (t + 1) % C.length) →
      G.Adj (cycAt C x₀ s) (cycAt C x₀ t))
    (hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k)) :
    ∀ x ∈ F, x ∈ C → (x = cycAt C x₀ (h - 1) ∨ x = cycAt C x₀ (j - 1)) := by
  intro x hxF hxC
  by_contra hc
  push Not at hc
  have hx := (mem_interior_iff_of_pathFrom hF').mpr ⟨hxF, hc.1, hc.2⟩
  obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp hxC
  have hxc : x = cycAt C x₀ t := (cycAt_of_lt ht).symm ▸ hxt.symm
  have h1 : (t + 1) % C.length = h - 1 ∨ (t + 1) % C.length = j - 1 := by
    by_contra h1c; push Not at h1c
    exact hFCn x hx (t + 1) h1c.1 h1c.2 (hxc ▸ hadjm t (t + 1) (Or.inl rfl))
  have h2 : (t + (C.length - 1)) % C.length = h - 1 ∨
      (t + (C.length - 1)) % C.length = j - 1 := by
    by_contra h2c; push Not at h2c
    refine hFCn x hx (t + (C.length - 1)) h2c.1 h2c.2 (hxc ▸ (hadjm _ t (Or.inl ?_)).symm)
    have e : t + (C.length - 1) + 1 = t + C.length := by omega
    rw [e, Nat.add_mod_right]
  rw [mod_two_cases (by omega : t + 1 < 2 * C.length)] at h1
  rw [mod_two_cases (by omega : t + (C.length - 1) < 2 * C.length)] at h2
  rcases Nat.lt_or_ge (t + 1) C.length with c1 | c1
  · rw [ite_eq_left c1] at h1
    rcases Nat.eq_zero_or_pos t with rfl | c2
    · rw [ite_eq_left (by omega)] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · rw [ite_eq_right (by omega)] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  · rw [ite_eq_right (by omega)] at h1
    rcases h1 with h1 | h1 <;> omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆`, and let `C` be a cycle `p₁-⋯-pₙ` with `n ≥ 6` whose only possible chord is
`p_h p_j`, where `1 < h < i` and `i + 1 < j < n`. Let `Y` be anticonnected and disjoint from `C`,
such that the `Y`-complete vertices of `C` are exactly `pₙ, p₁, p_i, p_{i+1}`. If `F` is a path from
`p_h` to `p_j` that avoids `Y` and whose internal vertices have no neighbours in `C` other than
`p_h` and `p_j`, then some vertex of `F` is `Y`-complete. This is statement 15.3 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem crossing_path_hits_yComplete [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (C : List V) (n h i j : ℕ) (hlen : C.length = n) (hn : 6 ≤ n)
    (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < n)
    (hnodup : C.Nodup)
    (hcycle : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      (b = (a + 1) % C.length ∨ a = (b + 1) % C.length) → G.Adj C[a] C[b])
    (hinduced : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
      G.Adj C[a] C[b] →
        ((b = (a + 1) % C.length ∨ a = (b + 1) % C.length) ∨
          ((a = h - 1 ∧ b = j - 1) ∨ (a = j - 1 ∧ b = h - 1))))
    (Y : Set V) (hYC : ∀ y ∈ Y, y ∉ C) (hYanti : AnticonnectedSet G Y)
    (hYcomplete : ∀ w ∈ C,
      (VertexComplete G w Y ↔ (w = C[n - 1] ∨ w = C[0] ∨ w = C[i - 1] ∨ w = C[i])))
    (F : List V) (hF : IsPathFrom G F C[h - 1] C[j - 1]) (hFY : ∀ w ∈ F, w ∉ Y)
    (hFC : ∀ x ∈ interior F, ∀ w ∈ C, w ≠ C[h - 1] → w ≠ C[j - 1] → ¬ G.Adj x w) :
    ∃ w ∈ F, VertexComplete G w Y := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  by_contra hcon
  push Not at hcon
  have hpos : 0 < C.length := by omega
  let x₀ : V := C[0]'hpos
  have hCk : ∀ (k : ℕ) (hk : k < C.length), cycAt C x₀ k = C[k]'hk := fun _ hk => cycAt_of_lt hk
  have hceq : ∀ s t : ℕ, (cycAt C x₀ s = cycAt C x₀ t) ↔ s % C.length = t % C.length :=
    fun s t => ⟨fun he => cycAt_inj hnodup hpos he, fun he => cycAt_congr he⟩
  obtain ⟨hadjm, hadjD, hadjU⟩ :=
    cycAt_adj_index_relations (x₀ := x₀) hlen hn hh hhi hij hjn hcycle hinduced
  have hYidx : ∀ (k : ℕ), k < C.length →
      (VertexComplete G (cycAt C x₀ k) Y ↔ (k = n - 1 ∨ k = 0 ∨ k = i - 1 ∨ k = i)) := by
    intro k hk
    rw [hCk k hk, hYcomplete _ (List.getElem_mem hk),
      List.Nodup.getElem_inj_iff hnodup, List.Nodup.getElem_inj_iff hnodup,
      List.Nodup.getElem_inj_iff hnodup, List.Nodup.getElem_inj_iff hnodup]
  have hF' : IsPathFrom G F (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)) := by
    rw [hCk (h - 1) (by omega), hCk (j - 1) (by omega)]; exact hF
  have hFCn : ∀ x ∈ interior F, ∀ (k : ℕ),
      k % C.length ≠ h - 1 → k % C.length ≠ j - 1 → ¬ G.Adj x (cycAt C x₀ k) := by
    intro x hx k hk1 hk2
    rw [cycAt_mod_lt hpos]
    exact hFC x hx _ (List.getElem_mem _)
      (fun he => hk1 ((List.Nodup.getElem_inj_iff hnodup).mp he))
      (fun he => hk2 ((List.Nodup.getElem_inj_iff hnodup).mp he))
  have hFmemC := mem_ends_of_mem_crossing_path_and_cycle hlen hn hh hhi hij hjn hF' hadjm hFCn
  have heqidx : ∀ (s t : ℕ), s < C.length → t < C.length →
      ((cycAt C x₀ s = cycAt C x₀ t) ↔ s = t) := fun s t hs ht => by
    rw [hceq, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]
  have hneidx : ∀ (s t : ℕ), s < C.length → t < C.length → s ≠ t →
      cycAt C x₀ s ≠ cycAt C x₀ t := fun s t hs ht hst he => hst ((heqidx s t hs ht).mp he)
  have hFlen2 : 2 ≤ F.length := by
    by_contra hc2
    have hp1 := path_length_pos hF'.1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : F.length = 1)
    rw [hx] at hF'
    have ea : x = cycAt C x₀ (h - 1) := by simpa using hF'.2.1
    have eb : x = cycAt C x₀ (j - 1) := by simpa using hF'.2.2
    exact hneidx (h - 1) (j - 1) (by omega) (by omega) (by omega) (ea.symm.trans eb)
  have hArcIdx : ∀ (a L : ℕ), a + L ≤ n → ∀ x ∈ arc C x₀ a L,
      ∃ b, a ≤ b ∧ b < a + L ∧ x = cycAt C x₀ b := fun a L haL x hx => by
    obtain ⟨t, ht, rfl⟩ := (mem_arc_iff C x₀ a L x).mp hx
    exact ⟨a + t, by omega, by omega, rfl⟩
  obtain ⟨hWexc, hcross, hdisjFW, hHeven⟩ := even_crossing_hole_length G hBerge C x₀ n h i j
    hlen hn hh hhi hij hjn hnodup hcycle hinduced F hF' hFlen2 hFCn hFmemC
    heqidx hneidx hadjD hadjU
  obtain ⟨hAeven, hBeven⟩ := even_arcs_between_complete_edges G hBerge C x₀ n h i j
    hlen hn hh hhi hij hjn hnodup hcycle hinduced Y hYC hYanti hYidx hadjD hArcIdx
  obtain ⟨hi_h, hF2, hn_j⟩ := bounds_of_forward_odd_path G hG C x₀ n h i j
    hlen hn hh hhi hij hjn hnodup hcycle hinduced Y hYC hYanti F hF' hFY hcon hFlen2
    hFCn hFmemC hYidx heqidx hadjD hadjU hcross hdisjFW hWexc hHeven hAeven hArcIdx
  obtain ⟨hh2, -, hj_i⟩ := bounds_of_mirror_odd_path G hG C x₀ n h i j
    hlen hn hh hhi hij hjn hnodup hcycle hinduced Y hYC hYanti F hF' hFY hcon hFlen2
    hFCn hFmemC hYidx heqidx hadjD hadjU hcross hdisjFW hHeven hBeven hArcIdx
  have hFadj : G.Adj (cycAt C x₀ (h - 1)) (cycAt C x₀ (j - 1)) :=
    isPathFrom_ends_adj_of_length_one hF' (by rw [pathLength.eq_1]; omega)
  exact false_of_six_cycle_chord_prism G hG C x₀ n h i j hlen hh2 hi_h hj_i hn_j
    Y hYC hYanti hYidx heqidx hneidx hadjD hadjU hFadj

end PaperLib.PerfectGraph
