/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.FirstOtherComplete
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two adjacent complete vertices

Choose the last `W`-complete vertex before the first vertex complete to `X \ {x_s}`. If the two were
not adjacent, the path between them would give a smaller counterexample. So they are adjacent.

## Main results

* `adjacent_completions`: the two adjacent vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- Wrapper around `first_other_complete` for the first `X \ {x_s}`-complete vertex after `p₁`. -/
private theorem gap_first_other_complete [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (ht0 : s.t₀ = 0) (h1 : 1 < c.core.p.length)
    (hp₂W : VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s)) :
    ∃ k, ∃ hk : k < c.core.p.length, 2 ≤ k ∧ Even k ∧
      VertexComplete G (c.core.p[k]'hk)
        (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}) ∧
      ∀ i (hi : i < c.core.p.length), 0 < i → i < k →
        ¬ VertexComplete G (c.core.p[i]'hi)
          (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}) := by
  classical
  exact first_other_complete hG s hfirst ht0 h1 hp₂W

/-- Deleting the last vertex `xs` of the `X`-antipath leaves an anticonnected set `U` whose union
with `missSet s` is all of `c.X`. -/
private theorem anticonnectedSet_diff_last_and_union (s : FirstMissBlocks c) (ht0 : s.t₀ = 0) :
    let xs := s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)
    AnticonnectedSet G (c.X \ {xs}) ∧ FirstMissBlocks.missSet s ∪ (c.X \ {xs}) = c.X := by
  intro xs
  have hs := s.one_lt_length_qX
  have hW : FirstMissBlocks.missSet s = c.X \ {s.x₁} := by
    simp [FirstMissBlocks.missSet, ht0]
  have hqpath : IsPathList Gᶜ s.qX := by
    have ht := isPathList_take s.isAntipathFrom.isAntipathList (k := s.qX.length) (by omega)
    simpa only [List.take_left] using ht
  have hq : IsAntipathFrom G s.qX s.x₁ xs := by
    refine ⟨hqpath, s.head?_qX_eq, ?_⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hxne : s.x₁ ≠ xs := isPathFrom_ends_ne hq (by dsimp only [pathLength]; omega)
  have hUlist : c.X \ {xs} = {v | v ∈ s.qX.dropLast} := by
    ext v
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [mem_dropLast_iff hqpath.nodup hqpath.ne_nil, s.mem_qX_iff]
    have he : s.qX.getLast hqpath.ne_nil = xs := by simp only [xs, List.getLast_eq_getElem]
    rw [he]
  have hUa : AnticonnectedSet G (c.X \ {xs}) := by
    rw [hUlist, List.dropLast_eq_take]
    exact connectedSet_setOf_mem_of_isPathList (isPathList_take hqpath (by omega))
  have hWU : FirstMissBlocks.missSet s ∪ (c.X \ {xs}) = c.X := by
    rw [hW]
    ext v
    constructor
    · rintro (hv | hv)
      · exact hv.1
      · exact hv.1
    · intro hv
      by_cases he : v = s.x₁
      · exact Or.inr ⟨hv, fun hx => hxne (he.symm.trans hx)⟩
      · exact Or.inl ⟨hv, he⟩
  exact ⟨hUa, hWU⟩

/-- If the distance between `b` and `k` is more than one, the subpath from `p[b]` to `p[k]` gives a
strictly shorter counterexample, contradicting optimality of `c`. -/
private theorem eq_one_sub_of_optimal (s : FirstMissBlocks c)
    (hopt : IsOptimalCounterexample c)
    (ht0 : s.t₀ = 0) {b k : ℕ} (hb : b < c.core.p.length) (hk : k < c.core.p.length)
    (hbpos : 0 < b) (hbk : b < k) (hbodd : Odd b) (hkeven : Even k)
    (hbW : VertexComplete G (c.core.p[b]'hb) (FirstMissBlocks.missSet s))
    (hkU : VertexComplete G (c.core.p[k]'hk)
      (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}))
    (hmaxW : ∀ i (hi : i < c.core.p.length), i ≤ k →
      VertexComplete G (c.core.p[i]'hi) (FirstMissBlocks.missSet s) → i ≤ b)
    (hkfirst : ∀ i (hi : i < c.core.p.length), 0 < i → i < k →
      ¬ VertexComplete G (c.core.p[i]'hi)
        (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)})) :
    k - b = 1 := by
  by_contra hne
  let xs := s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)
  let U := c.X \ {xs}
  obtain ⟨hUa, hWU⟩ := anticonnectedSet_diff_last_and_union s ht0
  let Q := (c.core.p.drop b).take (k - b + 1)
  have hQ := isPathFrom_slice c.core.isPathFrom.isPathList hbk hk
  have hQlen : Q.length = k - b + 1 := length_slice c.core.p (by omega) hk
  have hQsub : ∀ v ∈ Q, v ∈ c.core.p := fun v hv => List.drop_subset _ _ (List.take_subset _ _ hv)
  have hQW : ∀ v ∈ Q, VertexComplete G v (FirstMissBlocks.missSet s) ↔ v = c.core.p[b]'hb := by
    intro v hv
    refine ⟨fun hc => ?_, fun h => h ▸ hbW⟩
    obtain ⟨i, hi, hbi, hik, hiv⟩ := (mem_slice_iff c.core.p (by omega) hk).mp hv
    have him := hmaxW i hi hik (hiv ▸ hc)
    have he : i = b := by omega
    subst i; exact hiv.symm
  have hQU : ∀ v ∈ Q, VertexComplete G v U ↔ v = c.core.p[k]'hk := by
    intro v hv
    refine ⟨fun hc => ?_, fun h => h ▸ hkU⟩
    obtain ⟨i, hi, hbi, hik, hiv⟩ := (mem_slice_iff c.core.p (by omega) hk).mp hv
    have he : i = k := by_contra fun hikne => hkfirst i hi (by omega) (by omega) (hiv ▸ hc)
    subst i; exact hiv.symm
  have hE : listCompleteEdges G (FirstMissBlocks.missSet s) Q = ∅ := by
    ext e
    refine ⟨fun ⟨v, hv, w, hw, _, ha, hvC, hwC⟩ => ?_, fun h => h.elim⟩
    rw [(hQW v hv).mp hvC, (hQW w hw).mp hwC] at ha
    exact G.irrefl ha
  let cc : EvenEdgeCounterexample G z :=
    { X := FirstMissBlocks.missSet s
      Y := U
      core :=
        { p := Q
          p₁ := c.core.p[b]'hb
          pₙ := c.core.p[k]'hk
          isPathFrom := hQ
          odd_pathLength := by
            rw [pathLength, hQlen, Nat.odd_iff]
            rw [Nat.even_iff] at hkeven; rw [Nat.odd_iff] at hbodd; omega
          one_lt_pathLength := by rw [pathLength, hQlen]; omega
          notMem_X := fun v hv => FirstMissBlocks.notMem_missSet_of_mem_path s v (hQsub v hv)
          notMem_Y := fun v hv hu => c.core.notMem_X v (hQsub v hv) hu.1
          vertexComplete_p₁ := hbW
          vertexComplete_Y_iff := hQU
          z_notMem := fun hz => c.core.z_notMem (hQsub z hz)
          vertexAnticomplete_z := fun v hv => c.core.vertexAnticomplete_z v (hQsub v hv)
          even_ncard := by
            simp only [listCompleteEdges] at hE
            rw [hE, Set.ncard_empty]
            exact ⟨0, rfl⟩ }
      anticonnectedSet_X := FirstMissBlocks.anticonnectedSet_missSet s
      anticonnectedSet_Y := hUa
      anticonnectedSet_union := by rw [hWU]; exact c.anticonnectedSet_X
      z_notMem_union := by rw [hWU]; exact fun hz => c.z_notMem_union (Or.inl hz)
      vertexComplete_z := by rw [hWU]; exact fun v hv => c.vertexComplete_z v (Or.inl hv) }
  apply hopt.1 cc
  dsimp only [cc]
  rw [hQlen]
  omega

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, suppose the first missed vertex is
the first vertex of `Y`, `p₂` is `W`-complete, and every `W`-complete vertex has index 0, 1 or 3.
Then there are adjacent vertices `u, v` of `P`, both different from `p₁`, with `u` complete to `W`
and `v` complete to `X \ {x_s}`. -/
theorem adjacent_completions [Finite V] (hG : InF7 G) (s : FirstMissBlocks c) (hopt :
    IsOptimalCounterexample c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (ht0 : s.t₀ = 0) (h1 : 1 < c.core.p.length)
    (hp₂W : VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s))
    (hbound : ∀ i (hi : i < c.core.p.length),
      VertexComplete G (c.core.p[i]'hi) (FirstMissBlocks.missSet s) → i = 0 ∨ i = 1 ∨ i = 3) :
    ∃ u v, u ∈ c.core.p ∧ v ∈ c.core.p ∧ u ≠ c.core.p₁ ∧ v ≠ c.core.p₁ ∧
      G.Adj u v ∧ VertexComplete G u (FirstMissBlocks.missSet s) ∧
      VertexComplete G v
        (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)}) := by
  classical
  obtain ⟨k, hk, hk2, hkeven, hkV, hkfirst⟩ := gap_first_other_complete hG s hfirst ht0 h1 hp₂W
  have hknotW : ¬ VertexComplete G (c.core.p[k]'hk) (FirstMissBlocks.missSet s) := fun hc => by
    have := hbound k hk hc; rw [Nat.even_iff] at hkeven; omega
  let S : Finset (Fin c.core.p.length) := Finset.univ.filter
    (fun i => i.val ≤ k ∧ VertexComplete G (c.core.p[i.val]'i.isLt) (FirstMissBlocks.missSet s))
  have h1S : (⟨1, h1⟩ : Fin c.core.p.length) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, hp₂W⟩
  obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S (fun i => i.val) ⟨_, h1S⟩
  have hbdata : b.val ≤ k ∧ VertexComplete G (c.core.p[b.val]'b.isLt) (FirstMissBlocks.missSet s) :=
    (Finset.mem_filter.mp hbS).2
  have hbpos : 0 < b.val := by have hh : 1 ≤ b.val := hbmax _ h1S; omega
  have hbk : b.val < k := by
    have hne : b.val ≠ k := fun he => hknotW (by simpa only [he] using hbdata.2)
    omega
  have hbodd : Odd b.val := by
    have := hbound b.val b.isLt hbdata.2; rw [Nat.odd_iff]; omega
  have hmaxW : ∀ i (hi : i < c.core.p.length), i ≤ k →
      VertexComplete G (c.core.p[i]'hi) (FirstMissBlocks.missSet s) → i ≤ b.val :=
    fun i hi hik hc =>
    hbmax ⟨i, hi⟩ (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hik, hc⟩)
  have hdiff := eq_one_sub_of_optimal s hopt ht0 b.isLt hk hbpos hbk hbodd hkeven hbdata.2 hkV
    hmaxW hkfirst
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  refine ⟨_, _, List.getElem_mem b.isLt, List.getElem_mem hk, ?_, ?_, ?_, hbdata.2, hkV⟩
  · intro he
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hp0.symm); omega
  · intro he
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hp0.symm); omega
  · exact (c.core.isPathFrom.isPathList.adj_iff b.isLt hk).mpr (Or.inl (by omega))

end PaperLib.PerfectGraph
