/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts

/-!
# The three paths of a prism

The three paths of a prism are disjoint, and the only edges between two of them join their first
vertices and their last vertices. This file states these facts for the paths indexed by `Fin 3`.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If the only edges between `P` and `Q` are `a₁a₂` and `b₁b₂`, then the same holds between `Q` and
`P`. -/
theorem cross_adj_swap {V : Type*} (G : SimpleGraph V) {P Q : List V} {a₁ a₂ b₁ b₂ : V}
    (hc : ∀ u ∈ P, ∀ w ∈ Q,
      (G.Adj u w ↔ (u = a₁ ∧ w = a₂) ∨ (u = b₁ ∧ w = b₂))) :
    ∀ u ∈ Q, ∀ w ∈ P,
      (G.Adj u w ↔ (u = a₂ ∧ w = a₁) ∨ (u = b₂ ∧ w = b₁)) := by
  intro u hu w hw
  rw [SimpleGraph.adj_comm, hc w hw u hu]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

/-- Each of the three paths of a prism runs from `a i` to `b i`. -/
theorem formPrism_path {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) : IsPathFrom G (R i) (a i) (b i) := by
  obtain ⟨-, -, -, hR0, hR1, hR2, -, -, -⟩ := h
  rcases fin3_cases i with rfl | rfl | rfl
  · exact hR0
  · exact hR1
  · exact hR2

/-- Each path of a prism has at least two vertices. -/
theorem FormPrism.two_le_length {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (h : FormPrism G a b (R 0) (R 1) (R 2)) (k : Fin 3) :
    2 ≤ (R k).length := by
  have hp := formPrism_path h k
  by_contra hcon
  have h2 : 0 < (R k).length := List.length_pos_of_ne_nil hp.1.1
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (by omega : (R k).length = 1)
  have e1 : (R k).head? = some (a k) := hp.2.1
  have e2 : (R k).getLast? = some (b k) := hp.2.2
  rw [hc] at e1 e2
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at e1 e2
  exact h.2.2.1 k k (e1.symm.trans e2)

/-- The cross-edge condition of a prism holds for every ordered pair of distinct indices. -/
theorem formPrism_cross {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    ∀ u ∈ R i, ∀ v ∈ R j, (G.Adj u v ↔ (u = a i ∧ v = a j) ∨ (u = b i ∧ v = b j)) := by
  obtain ⟨-, -, -, -, -, -, h01, h02, h12⟩ := h
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · exact cross_adj_swap _ h01
  · exact absurd rfl hij
  · exact h12
  · exact cross_adj_swap _ h02
  · exact cross_adj_swap _ h12
  · exact absurd rfl hij

/-- The three paths of a prism are pairwise vertex-disjoint. -/
theorem formPrism_disjoint {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    ∀ u ∈ R i, u ∉ R j := by
  have ⟨hA, hB, hAB, _, _, _, _, _, _⟩ := h
  intro u hu huj
  obtain ⟨v, hv, hadjv⟩ :=
    exists_adj_mem_of_isPathList (formPrism_path h j).1 (FormPrism.two_le_length h j) huj
  obtain ⟨v', hv', hadjv'⟩ :=
    exists_adj_mem_of_isPathList (formPrism_path h i).1 (FormPrism.two_le_length h i) hu
  have h1 := (formPrism_cross h hij u hu v hv).mp hadjv
  have h2 := (formPrism_cross h hij.symm u huj v' hv').mp hadjv'
  rcases h1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases h2 with ⟨e2, -⟩ | ⟨e2, -⟩
  · exact (hA i j hij).ne (e1.symm.trans e2)
  · exact hAB i j (e1.symm.trans e2)
  · exact hAB j i (e2.symm.trans e1)
  · exact (hB i j hij).ne (e1.symm.trans e2)

end PaperLib.PerfectGraph
