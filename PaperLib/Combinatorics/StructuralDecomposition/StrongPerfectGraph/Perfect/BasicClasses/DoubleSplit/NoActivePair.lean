/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import Mathlib.Tactic.TypeStar

/-!
# Double split graphs with no active pair

Let `K` be a double split graph with vertices `a i, b i` for `i < m` and `c j, d j` for `j < n`, and
let `X` be a set of vertices. Call `j` active if `c j` or `d j` lies in `X`. This file treats the
case with no active `j`. Then the graph induced on `X` has a colouring and a clique of the same
size. It is one of the three cases in the proof that double split graphs are perfect.

## Main results

* `exists_coloring_and_clique_of_no_active_pair`: a colouring and a clique of the same size

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

attribute [local instance] Classical.propDecidable

namespace PaperLib.PerfectGraph

/-- Let `K` be a double split graph with vertices `a i, b i` for `i < m` and `c j, d j` for `j < n`,
and let `X` be a set of vertices. Call `j` active if `c j` or `d j` lies in `X`. If no `j` is
active, then for some `k` the graph induced on `X` is `k`-colourable and has a clique with `k`
vertices. -/
theorem exists_coloring_and_clique_of_no_active_pair
    {W : Type*}
    (K : SimpleGraph W) (m n : ℕ)
    (a b : Fin m → W) (c d : Fin n → W)
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (hab : ∀ i : Fin m, K.Adj (a i) (b i))
    (hleft : ∀ i i' : Fin m, i ≠ i' →
      ¬ K.Adj (a i) (a i') ∧ ¬ K.Adj (a i) (b i') ∧
      ¬ K.Adj (b i) (a i') ∧ ¬ K.Adj (b i) (b i'))
    (X : Set W)
    (hJ : Finset.univ.filter (fun j : Fin n => c j ∈ X ∨ d j ∈ X) = ∅) :
    ∃ k : ℕ, (K.induce X).Colorable k ∧
      ∃ Q : Finset X, (K.induce X).IsClique (↑Q : Set X) ∧ Q.card = k := by
  have hab_ne : ∀ i j, a i ≠ b j := fun i j h => by
    simpa using hbij.1 (a₁ := Sum.inl (Sum.inl i)) (a₂ := Sum.inl (Sum.inr j)) h
  have hcd : ∀ j, c j ∉ X ∧ d j ∉ X := by
    intro j
    have hj : j ∉ Finset.univ.filter (fun j : Fin n => c j ∈ X ∨ d j ∈ X) := by
      rw [hJ]
      exact Finset.notMem_empty j
    simpa [not_or] using hj
  -- every vertex of `X` is some `a i` or `b i`
  have hcover : ∀ v : ↥X, (∃ i, v.val = a i) ∨ ∃ i, v.val = b i := by
    intro v
    rcases exists_eq_of_bijective_sumElim hbij v.val with h | h | ⟨j, h⟩ | ⟨j, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact ((hcd j).1 (h ▸ v.property)).elim
    · exact ((hcd j).2 (h ▸ v.property)).elim
  by_cases hX : X = ∅
  · subst X
    refine ⟨0, ?_, ?_⟩
    · let : IsEmpty (↥(∅ : Set W)) := ⟨by simp⟩
      exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩
    · refine ⟨∅, ?_, rfl⟩
      simp
  by_cases hpair : ∃ i : Fin m, a i ∈ X ∧ b i ∈ X
  · -- two colours: the `a i` against the `b i`
    rcases hpair with ⟨i₀, hai₀, hbi₀⟩
    let color : ↥X → Bool := fun v => if ∃ i, v.val = a i then false else true
    have hproper : ∀ {v w : ↥X}, (K.induce X).Adj v w → color v ≠ color w := by
      intro v w hvw
      rw [SimpleGraph.induce_adj] at hvw
      rcases hcover v with ⟨i, hvi⟩ | ⟨i, hvi⟩ <;>
        rcases hcover w with ⟨j, hwj⟩ | ⟨j, hwj⟩
      · rw [hvi, hwj] at hvw
        by_cases hij : i = j
        · subst j; exact (hvw.ne rfl).elim
        · exact ((hleft i j hij).1 hvw).elim
      · have hva : ∃ k, v.val = a k := ⟨i, hvi⟩
        have hwb : ¬ ∃ k, w.val = a k := fun ⟨k, hk⟩ => hab_ne k j (hk.symm.trans hwj)
        simp [color, hva, hwb]
      · have hvb : ¬ ∃ k, v.val = a k := fun ⟨k, hk⟩ => hab_ne k i (hk.symm.trans hvi)
        have hwa : ∃ k, w.val = a k := ⟨j, hwj⟩
        simp [color, hvb, hwa]
      · rw [hvi, hwj] at hvw
        by_cases hij : i = j
        · subst j; exact (hvw.ne rfl).elim
        · obtain ⟨-, -, -, h⟩ := hleft i j hij
          exact (h hvw).elim
    have hcolor : (K.induce X).Colorable 2 := by
      simpa using (SimpleGraph.Coloring.mk color hproper).colorable
    refine ⟨2, hcolor, {⟨a i₀, hai₀⟩, ⟨b i₀, hbi₀⟩}, ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      exact SimpleGraph.isClique_pair.mpr fun _ => hab i₀
    · have hvab : (⟨a i₀, hai₀⟩ : X) ≠ ⟨b i₀, hbi₀⟩ := fun hv =>
        hab_ne i₀ i₀ (congrArg Subtype.val hv)
      simp [hvab]
  · -- one colour: `X` has no edges
    have hnoedge : ∀ {v w : ↥X}, ¬ (K.induce X).Adj v w := by
      intro v w hvw
      rw [SimpleGraph.induce_adj] at hvw
      rcases hcover v with ⟨i, hvi⟩ | ⟨i, hvi⟩ <;>
        rcases hcover w with ⟨j, hwj⟩ | ⟨j, hwj⟩ <;> rw [hvi, hwj] at hvw <;>
        by_cases hij : i = j
      · subst j; exact hvw.ne rfl
      · exact (hleft i j hij).1 hvw
      · subst j; exact hpair ⟨i, hvi ▸ v.property, hwj ▸ w.property⟩
      · exact (hleft i j hij).2.1 hvw
      · subst j; exact hpair ⟨i, hwj ▸ w.property, hvi ▸ v.property⟩
      · obtain ⟨-, -, h, -⟩ := hleft i j hij
        exact h hvw
      · subst j; exact hvw.ne rfl
      · obtain ⟨-, -, -, h⟩ := hleft i j hij
        exact h hvw
    have hcolor : (K.induce X).Colorable 1 := by
      simpa using (SimpleGraph.Coloring.mk (fun _ => ()) fun hvw => (hnoedge hvw).elim).colorable
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hX
    exact ⟨1, hcolor, {⟨x, hx⟩}, by simp, by simp⟩

end PaperLib.PerfectGraph
