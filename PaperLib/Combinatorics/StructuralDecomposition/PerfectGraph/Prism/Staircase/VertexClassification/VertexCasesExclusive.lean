/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import Mathlib.Tactic.TypeStar

/-!
# At most one case holds for a vertex outside a staircase

No two of the three cases for a vertex outside a staircase hold at once. A minor vertex has its
neighbours in one local set, while a major vertex or a star with a neighbour on the banister does
not. This uses only the definitions.

## Main results

* `existsUnique_fin3`: exactly one of three propositions
* `staircase_vertex_cases_exclusive`: no two cases hold

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If at least one of three propositions holds and no two hold together, then exactly one of them
holds. -/
theorem existsUnique_fin3 {P₁ P₂ P₃ : Prop} (h : P₁ ∨ P₂ ∨ P₃)
    (h12 : ¬ (P₁ ∧ P₂)) (h13 : ¬ (P₁ ∧ P₃)) (h23 : ¬ (P₂ ∧ P₃)) :
    ∃! i : Fin 3, ![P₁, P₂, P₃] i := by
  rcases h with h | h | h
  · refine ⟨0, by simpa using h, ?_⟩
    intro j hj; fin_cases j <;> simp_all
  · refine ⟨1, by simpa using h, ?_⟩
    intro j hj; fin_cases j <;> simp_all
  · refine ⟨2, by simpa using h, ?_⟩
    intro j hj; fin_cases j <;> simp_all

/-- For a staircase and a vertex `v` outside it, no two of the following hold: `v` is minor, and it
is a left star or not `A`-complete, and a right star or not `B`-complete; or `v` is major and
left-diagonal, right-diagonal or central; or `v` is a left star with a neighbour in `R₀ \ a₀` or a
right star with a neighbour in `R₀ \ b₀`. -/
theorem staircase_vertex_cases_exclusive {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (v : V) :
    ¬ ((MinorForStaircase G A C B a₀ R₀ b₀ v ∧
          (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
          (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∧
        (MajorForStaircase G A C B R₀ v ∧
          (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
            CentralForStaircase G A C B a₀ R₀ b₀ v))) ∧
      ¬ ((MinorForStaircase G A C B a₀ R₀ b₀ v ∧
          (IsLeftStar G A C B v ∨ ¬ VertexComplete G v A) ∧
          (IsRightStar G A C B v ∨ ¬ VertexComplete G v B)) ∧
        ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
          (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x))) ∧
      ¬ ((MajorForStaircase G A C B R₀ v ∧
          (LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
            CentralForStaircase G A C B a₀ R₀ b₀ v)) ∧
        ((IsLeftStar G A C B v ∧ ∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∨
          (IsRightStar G A C B v ∧ ∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hSC, hban, -⟩ := hK
  obtain ⟨⟨hAB, -, -⟩, ⟨hAne, hBne⟩, -⟩ := hSC
  -- `R₀` is a banister, so none of its vertices lies in `V(S) = A ∪ B ∪ C`.
  have hR₀S : ∀ w ∈ R₀, w ∉ A ∪ B ∪ C := hban.notMem
  have ha₀R : a₀ ∈ R₀ := List.mem_of_mem_head? (by rw [hban.isPathFrom.2.1]; rfl)
  have hb₀R : b₀ ∈ R₀ := List.mem_of_mem_getLast? (by rw [hban.isPathFrom.2.2]; rfl)
  have hnbA : ∀ x, x ∈ A → G.Adj v x →
      x ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ := by
    intro x hx hadj; exact ⟨hadj, Or.inr (Or.inl (Or.inl hx))⟩
  have hnbB : ∀ x, x ∈ B → G.Adj v x →
      x ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ := by
    intro x hx hadj; exact ⟨hadj, Or.inr (Or.inl (Or.inr hx))⟩
  have hnbR : ∀ x, x ∈ R₀ → G.Adj v x →
      x ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ := by
    intro x hx hadj; exact ⟨hadj, Or.inl hx⟩
  refine ⟨?_, ?_, ?_⟩
  · -- minor and major are incompatible
    rintro ⟨⟨⟨-, hloc⟩, -, -⟩, ⟨-, ⟨x, hxA, hvx⟩, ⟨y, hyB, hvy⟩, z, hzR, hvz⟩, -⟩
    rcases hloc with h | h | h | h
    · exact hR₀S z hzR (h (hnbR z hzR hvz))
    · exact hR₀S x (h (hnbA x hxA hvx)) (Or.inl (Or.inl hxA))
    · rcases h (hnbB y hyB hvy) with hy' | hy'
      · exact (Set.disjoint_left.mp hAB hy') hyB
      · exact hR₀S a₀ ha₀R (Or.inl (Or.inr (hy' ▸ hyB)))
    · rcases h (hnbA x hxA hvx) with hx' | hx'
      · exact (Set.disjoint_left.mp hAB hxA) hx'
      · exact hR₀S b₀ hb₀R (Or.inl (Or.inl (hx' ▸ hxA)))
  · -- minor and alternative 3 are incompatible
    rintro ⟨⟨⟨-, hloc⟩, -, -⟩, hP3⟩
    obtain ⟨a, haA⟩ := hAne
    obtain ⟨b, hbB⟩ := hBne
    rcases hP3 with ⟨hls, x, hxR, hxa, hvx⟩ | ⟨hrs, x, hxR, hxb, hvx⟩
    · have hva : G.Adj v a := hls.complete a haA
      rcases hloc with h | h | h | h
      · exact hR₀S x hxR (h (hnbR x hxR hvx))
      · exact hR₀S a (h (hnbA a haA hva)) (Or.inl (Or.inl haA))
      · rcases h (hnbR x hxR hvx) with hx' | hx'
        · exact hR₀S x hxR (Or.inl (Or.inl hx'))
        · exact hxa hx'
      · rcases h (hnbA a haA hva) with ha' | ha'
        · exact (Set.disjoint_left.mp hAB haA) ha'
        · exact hR₀S b₀ hb₀R (Or.inl (Or.inl (ha' ▸ haA)))
    · have hvb : G.Adj v b := hrs.complete b hbB
      rcases hloc with h | h | h | h
      · exact hR₀S x hxR (h (hnbR x hxR hvx))
      · exact hR₀S b (h (hnbB b hbB hvb)) (Or.inl (Or.inr hbB))
      · rcases h (hnbB b hbB hvb) with hb' | hb'
        · exact (Set.disjoint_left.mp hAB hb') hbB
        · exact hR₀S a₀ ha₀R (Or.inl (Or.inr (hb' ▸ hbB)))
      · rcases h (hnbR x hxR hvx) with hx' | hx'
        · exact hR₀S x hxR (Or.inl (Or.inr hx'))
        · exact hxb hx'
  · -- major and alternative 3 are incompatible
    rintro ⟨⟨⟨-, ⟨x, hxA, hvx⟩, ⟨y, hyB, hvy⟩, -⟩, -⟩, hP3⟩
    rcases hP3 with ⟨hls, -⟩ | ⟨hrs, -⟩
    · exact hls.anticomplete y (Or.inl hyB) hvy
    · exact hrs.anticomplete x (Or.inl hxA) hvx

end PaperLib.PerfectGraph
