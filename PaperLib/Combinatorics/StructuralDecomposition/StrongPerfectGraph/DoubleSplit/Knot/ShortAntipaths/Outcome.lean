/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortAntipaths.Enlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AntipathNonneighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortAntipaths.BranchCases
import Mathlib.Tactic.TypeStar

/-!
# Attachments to a knot with short antipaths

Let a knot in a Berge graph have antipaths of length one. Assume that no `K₄`-enlargement appears in
`G` or its complement, and that `G` has no overshadowed appearance of `K₄`. Given the outcome of the
result on paths with nonlocal attachments to the line graph, this file derives one of the four
outcomes of the attachment theorem for knots. If the two ends of the path attach to branch-vertices
on no common branch, an enlargement appears, which is excluded. Otherwise the path attaches along a
branch, and the branch is long or short. A long branch gives the second or third outcome. A short
branch gives the fourth outcome, or an overshadowed appearance, which is excluded.

## Main results

* `knotAttachmentOutcome_of_short_antipaths`: the outcomes in the case of short antipaths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- Let a knot in a Berge graph have antipaths of length one and paths of odd length. Assume that no
`K₄`-enlargement appears in `G` or its complement, and that `G` has no overshadowed appearance of
`K₄`. If `NonlocalPathOutcome` holds for a set `F` and the appearance carried by the knot, then
`KnotAttachmentOutcome` holds for `F`. -/
theorem knotAttachmentOutcome_of_short_antipaths [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1)
    (hoddP₁ : Odd (pathLength P₁)) (hoddP₂ : Odd (pathLength P₂))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (F : Set V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary G H K phi P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      c₁ c₂ c₃ c₄ N)
    (h58 : NonlocalPathOutcome G H K phi N F) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have hdict' := hdict
  obtain ⟨hN, hnd, h12, h23, h34, h41, hbv, _⟩ := hdict'
  have hdeg : DegenerateK4Appearance H :=
    ⟨c₁, c₂, c₃, c₄, hnd, h12, h23, h34, h41, by rw [hbv]⟩
  obtain ⟨T, p₁, p₂, hT, hTF, hnonlocal | hbranch⟩ := h58
  · obtain ⟨d₁, d₂, hnb, h₁, h₂, hno⟩ := hnonlocal
    obtain ⟨m, J', henl, happ'⟩ := exists_enlargement_of_clique_attachment_path G hG H K phi happ
        N hN
      T p₁ p₂ hT d₁ d₂ hnb h₁ h₂ hno
    exact (hnoenl ⟨m, J', henl, Or.inl happ'⟩).elim
  · obtain ⟨d₁, d₂, q, R, r₁, r₂, hd₁, hd₂, hq, hqt, hR, hRset, hR₁, hR₂, halt⟩ := hbranch
    rcases longBranchCase_or_shortBranchCase G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hQ₁len hQ₂len hoddP₁ hoddP₂ K hK H phi happ
      c₁ c₂ c₃ c₄ N hdict d₁ d₂ q R r₁ r₂ hd₁ hd₂ hq hqt hR hRset hR₁ hR₂ with hlong | hshort
    · obtain ⟨a, b, P, P', hsym, hs, hset, he₁, he₂⟩ := hlong
      subst r₁
      subst r₂
      rcases copy_outcomes_of_knotLongBranch hs hR hset hT halt with htwo | hthree
      · have hsym₂ :
            (a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
            (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁) := by
          rcases hsym with h | h | h | h <;> cases h <;> simp
        exact Or.inr (Or.inl ⟨a, P, P', hsym₂, T, p₁, p₂, hT, hTF, htwo⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, b, P, P', hsym, T, p₁, p₂, hT, hTF, hthree⟩))
    · obtain ⟨x, y, Q', hsym, hs, hset, he₁, he₂⟩ := hshort
      subst r₁
      subst r₂
      by_cases heq : p₁ = p₂
      · subst p₂
        obtain ⟨hneigh, hnonadj⟩ := copy_and_not_adj_of_one_vertex_path hs hset hT halt
        exact Or.inr (Or.inr (Or.inr ⟨x, y, Q', hsym, p₁,
          hTF p₁ (isPathFrom_ends_mem hT).1, hneigh,
          exists_nonadj_on_antipath_of_not_adj_end hknot hP₁ hP₂ hQ₁ hQ₂ hsym hnonadj⟩))
      · exact (hnoover (exists_overshadowed_of_short_branch G H K phi happ N hN
          d₁ d₂ q R x hd₁ hd₂ hqt hR hRset hR₁ hR₂ hset T p₁ p₂ hT heq halt)).elim

end PaperLib.PerfectGraph
