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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Unique neighbours of a caught triangle

In a graph of the class `F₇`, suppose a connected set catches a triangle and each triangle vertex
has a unique neighbour in it. If the three neighbours are distinct, the result on catching a
triangle forces them to be pairwise adjacent.

## Main results

* `unique_neighbours_adjacent`: the neighbours are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `abc` be a triangle, and let `F` be a connected set disjoint from it.
Suppose `d`, `e` and `f` are distinct, and are the unique neighbours in `F` of `a`, `b` and `c`.
Then `d` is adjacent to `f`. -/
theorem unique_neighbours_adjacent [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {a b c d e f : V} {F : Set V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hF : ConnectedSet G F) (hdisj : Disjoint F ({a, b, c} : Set V))
    (hd : d ∈ F) (he : e ∈ F) (hf : f ∈ F)
    (had : G.Adj a d) (hbe : G.Adj b e) (hcf : G.Adj c f)
    (hda : ∀ v ∈ F, G.Adj a v → v = d)
    (heb : ∀ v ∈ F, G.Adj b v → v = e)
    (hfc : ∀ v ∈ F, G.Adj c v → v = f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) : G.Adj d f := by
  classical
  have := Fintype.ofFinite V
  have hT : IsTriangle G ({a, b, c} : Set V) := by
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem (by simp [hab.ne, hac.ne]), Set.ncard_pair hbc.ne]
    · intro u hu v hv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first
        | exact (huv rfl).elim | assumption | exact hab.symm | exact hac.symm | exact hbc.symm
  have hcatch : Catches G F ({a, b, c} : Set V) := by
    refine ⟨hT, hF, hdisj, ?_⟩
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨d, hd, had⟩
    · exact ⟨e, he, hbe⟩
    · exact ⟨f, hf, hcf⟩
  rcases reflection_or_two_neighbours_of_catches G hG _ hT F
    hcatch with
    ⟨a₁, a₂, a₃, b₁, b₂, b₃, hTeq, hBF, hR⟩ | ⟨v, hv, htwo⟩
  · obtain ⟨_, ⟨_, hBtri⟩, _, hRmatch⟩ := hR
    have hmate : ∀ t ∈ ({a, b, c} : Set V), ∃ s ∈ ({b₁, b₂, b₃} : Set V), G.Adj t s := by
      intro t ht
      rw [hTeq] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨b₁, by simp, (hRmatch _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨b₂, by simp, (hRmatch _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨b₃, by simp, (hRmatch _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    obtain ⟨d', hd', had'⟩ := hmate a (by simp)
    obtain ⟨f', hf', hcf'⟩ := hmate c (by simp)
    have hdd := hda d' (hBF hd') had'
    have hff := hfc f' (hBF hf') hcf'
    exact hBtri d (hdd ▸ hd') f (hff ▸ hf') hdf
  · obtain ⟨u, hu, w, hw, huw⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp htwo
    have huT : u = a ∨ u = b ∨ u = c := hu.2
    have hwT : w = a ∨ w = b ∨ w = c := hw.2
    have huv : G.Adj u v := hu.1.symm
    have hwv : G.Adj w v := hw.1.symm
    rcases huT with rfl | rfl | rfl <;> rcases hwT with rfl | rfl | rfl
    all_goals first
      | exact (huw rfl).elim
      | exact (hde ((hda v hv huv).symm.trans (heb v hv hwv))).elim
      | exact (hde ((hda v hv hwv).symm.trans (heb v hv huv))).elim
      | exact (hdf ((hda v hv huv).symm.trans (hfc v hv hwv))).elim
      | exact (hdf ((hda v hv hwv).symm.trans (hfc v hv huv))).elim
      | exact (hef ((heb v hv huv).symm.trans (hfc v hv hwv))).elim
      | exact (hef ((heb v hv hwv).symm.trans (hfc v hv huv))).elim

end PaperLib.PerfectGraph
