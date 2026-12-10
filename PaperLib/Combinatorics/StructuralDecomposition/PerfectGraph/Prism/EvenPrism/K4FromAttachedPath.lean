/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.K4AppearanceWitness
import Mathlib.Tactic.TypeStar

/-!
# An appearance of `K₄` from an attached path

In the first alternative of the theorem on attached paths, the first two paths of the prism both
have length one, or `G` has a nondegenerate appearance of `K₄`.

## Main results

* `short_rungs_or_nondegenerate_k4_appearance`: short paths or a nondegenerate appearance of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a prism and a connected set `F` as in
`exists_prismPathOutcome_of_nonlocal`. If a path `f` in `F` has its first vertex seeing exactly two
adjacent vertices of the first path, its last vertex seeing exactly two adjacent vertices of the
second path, and no other edges to the prism, then both of these paths have length one or there is a
nondegenerate appearance of `K₄` in `G`. This is statement 10.2 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem short_rungs_or_nondegenerate_k4_appearance [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ)
    (hFmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (f : List V) (f₁ fn : V) (hf : IsPathFrom G f f₁ fn) (hfF : ∀ v ∈ f, v ∈ F)
    (u u' w w' : V)
    (hu : u ∈ R 0) (hu' : u' ∈ R 0) (huu' : G.Adj u u')
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hw : w ∈ R 1) (hw' : w' ∈ R 1) (hww' : G.Adj w w')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hother : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) :
    (pathLength (R 0) = 1 ∧ pathLength (R 1) = 1) ∨
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
          NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
  classical
  have := Fintype.ofFinite V
  have hfK : ∀ x ∈ f, x ∈ Kᶜ := by
    intro x hx
    exact hFK (hfF x hx)
  have hfNonmajor : ∀ x ∈ f, ¬ MajorForPrism G a b x := by
    intro x hx
    exact hFmaj x (hfF x hx)
  rcases exists_k4_appearance_witness
      G hG a b R K f f₁ fn u u' w w' hprism hK hf hfK hfNonmajor
      hu hu' huu' hf₁u hf₁u' hw hw' hww' hfnw hfnw' hother with
    ⟨m, H, K', hK', hAppearance, hCases⟩
  rcases hCases with hNondegenerate | hDegenerate
  · right
    exact ⟨m, H, K', hAppearance, hNondegenerate⟩
  · left
    exact ⟨hDegenerate.2.1, hDegenerate.2.2⟩

end PaperLib.PerfectGraph
