/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.NineVertexLineGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# A maximal hyperprism from an even prism

An even prism with triangles `{a₀, a₁, a₂}` and `{b₀, b₁, b₂}` and paths `Rᵢ` is a hyperprism, with
`Aᵢ = {aᵢ}`, `Bᵢ = {bᵢ}` and `Cᵢ` the interior of `Rᵢ`. This file proves that, and then picks a
hyperprism with the most vertices. It also records simple facts about prisms: their paths are
disjoint and the only edges between them are the triangle edges.

## Main results

* `exists_maximal_hyperprism_of_evenPrism`: a hyperprism with the most vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### `FormPrism`, read off a `Fin 3`-indexed family of paths -/

/-- Swap the two paths in a prism cross-edge condition. -/
private theorem flip_cross {P Q : List V} {a₁ a₂ b₁ b₂ : V}
    (hc : ∀ u ∈ P, ∀ v ∈ Q, (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂))) :
    ∀ u ∈ Q, ∀ v ∈ P, (G.Adj u v ↔ (u = a₂ ∧ v = a₁) ∨ (u = b₂ ∧ v = b₁)) := by
  intro u hu v hv
  rw [SimpleGraph.adj_comm, hc v hv u hu]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

/-- Each of the three paths of a prism runs from `a i` to `b i`. -/
theorem formPrism_path {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) : IsPathFrom G (R i) (a i) (b i) := by
  obtain ⟨-, -, -, hR0, hR1, hR2, -, -, -⟩ := h
  rcases fin3_cases i with rfl | rfl | rfl
  · exact hR0
  · exact hR1
  · exact hR2

/-- Each path of a prism has at least two vertices. -/
theorem formPrism_two_le_length {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) : 2 ≤ (R i).length := by
  have ⟨_, _, hAB, _, _, _, _, _, _⟩ := h
  exact two_le_length_of_ends_ne (formPrism_path h i) (hAB i i)

/-- The cross-edge condition of a prism holds for every ordered pair of distinct indices. -/
theorem formPrism_cross {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    ∀ u ∈ R i, ∀ v ∈ R j, (G.Adj u v ↔ (u = a i ∧ v = a j) ∨ (u = b i ∧ v = b j)) := by
  obtain ⟨-, -, -, -, -, -, h01, h02, h12⟩ := h
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · exact flip_cross h01
  · exact absurd rfl hij
  · exact h12
  · exact flip_cross h02
  · exact flip_cross h12
  · exact absurd rfl hij

/-- The three paths of a prism are pairwise vertex-disjoint. -/
theorem formPrism_disjoint {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    ∀ u ∈ R i, u ∉ R j := by
  have ⟨hA, hB, hAB, _, _, _, _, _, _⟩ := h
  intro u hu huj
  obtain ⟨v, hv, hadjv⟩ :=
    exists_adj_mem_of_isPathList (formPrism_path h j).1 (formPrism_two_le_length h j) huj
  obtain ⟨v', hv', hadjv'⟩ :=
    exists_adj_mem_of_isPathList (formPrism_path h i).1 (formPrism_two_le_length h i) hu
  have h1 := (formPrism_cross h hij u hu v hv).mp hadjv
  have h2 := (formPrism_cross h hij.symm u huj v' hv').mp hadjv'
  rcases h1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases h2 with ⟨e2, -⟩ | ⟨e2, -⟩
  · exact (hA i j hij).ne (e1.symm.trans e2)
  · exact hAB i j (e1.symm.trans e2)
  · exact hAB j i (e2.symm.trans e1)
  · exact (hB i j hij).ne (e1.symm.trans e2)

/-! ### An even prism is a hyperprism -/

/-- The `A`-sets attached to a prism: `Aᵢ = {aᵢ}`. -/
private def prismA (a : Fin 3 → V) (i : Fin 3) : Set V := {a i}

/-- The `B`-sets attached to a prism: `Bᵢ = {bᵢ}`. -/
private def prismB (b : Fin 3 → V) (i : Fin 3) : Set V := {b i}

/-- The `C`-sets attached to a prism: the interior of `Rᵢ`. -/
private def prismC (R : Fin 3 → List V) (i : Fin 3) : Set V := {v : V | v ∈ interior (R i)}

/-- Every vertex in `prismC R i` lies on the path `R i`. -/
private theorem prismC_subset {R : Fin 3 → List V} (i : Fin 3) {v : V} (hv : v ∈ prismC R i) :
    v ∈ R i := interior_subset hv

/-- A vertex of `Aᵢ ∪ Bᵢ ∪ Cᵢ` lies on `Rᵢ`. -/
private theorem mem_R_of_mem_S {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) {v : V}
    (hv : v ∈ prismA a i ∪ prismB b i ∪ prismC R i) : v ∈ R i := by
  rcases hv with (hv | hv) | hv
  · rw [Set.mem_singleton_iff.mp hv]
    exact mem_of_head?_eq_some (formPrism_path h i).2.1
  · rw [Set.mem_singleton_iff.mp hv]
    exact mem_of_getLast?_eq_some (formPrism_path h i).2.2
  · exact prismC_subset i hv

/-- An even prism path has at least three vertices. -/
private theorem three_le_length_of_even {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i : Fin 3} (hev : Even (pathLength (R i))) :
    3 ≤ (R i).length := by
  have h2 := formPrism_two_le_length h i
  rw [pathLength.eq_1, Nat.even_iff] at hev
  omega

/-- Every even prism induces a hyperprism with singleton end sets and path interiors. -/
private theorem isHyperprism_of_isEvenPrism {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : IsEvenPrism G a b (R 0) (R 1) (R 2)) :
    IsHyperprism G (prismA a) (prismB b) (prismC R) := by
  obtain ⟨hp, hev0, hev1, hev2⟩ := h
  have ⟨hA, hB, hAB, _, _, _, _, _, _⟩ := hp
  have hev : ∀ i : Fin 3, Even (pathLength (R i)) := by
    intro i; rcases fin3_cases i with rfl | rfl | rfl
    exacts [hev0, hev1, hev2]
  have hCne : ∀ i : Fin 3, (prismC R i).Nonempty := by
    intro i
    have hne := interior_ne_nil (formPrism_path hp i).1
      (three_le_length_of_even hp (hev i))
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨w, hw⟩
  have haC : ∀ i j : Fin 3, a i ∉ prismC R j := by
    intro i j hcon
    by_cases hij : i = j
    · rw [hij] at hcon
      exact ((mem_interior_iff_of_pathFrom (formPrism_path hp j)).mp hcon).2.1 rfl
    · exact formPrism_disjoint hp hij (a i)
        (mem_of_head?_eq_some (formPrism_path hp i).2.1) (prismC_subset j hcon)
  have hbC : ∀ i j : Fin 3, b i ∉ prismC R j := by
    intro i j hcon
    by_cases hij : i = j
    · rw [hij] at hcon
      exact ((mem_interior_iff_of_pathFrom (formPrism_path hp j)).mp hcon).2.2 rfl
    · exact formPrism_disjoint hp hij (b i)
        (mem_of_getLast?_eq_some (formPrism_path hp i).2.2) (prismC_subset j hcon)
  refine ⟨fun i => ⟨⟨a i, rfl⟩, ⟨b i, rfl⟩, hCne i⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact hAB i j ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx'))
  · intro i j
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    rw [Set.mem_singleton_iff.mp hx] at hx'
    exact haC i j hx'
  · intro i j
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    rw [Set.mem_singleton_iff.mp hx] at hx'
    exact hbC i j hx'
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact (hA i j hij).ne ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx'))
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact (hB i j hij).ne ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx'))
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hx' =>
      formPrism_disjoint hp hij x (prismC_subset i hx) (prismC_subset j hx')
  · intro i j hij
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      exact hA i j (ne_of_lt hij)
    · intro x hx y hy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      exact hB i j (ne_of_lt hij)
    · intro u hu v hv hadj
      rcases (formPrism_cross hp (ne_of_lt hij) u (mem_R_of_mem_S hp i hu) v
        (mem_R_of_mem_S hp j hv)).mp hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1, e2⟩
      · exact Or.inr ⟨e1, e2⟩
  · intro i v hv
    exact ⟨R i, ⟨a i, b i, rfl, rfl, formPrism_path hp i, fun _ hw => hw⟩,
      mem_R_of_mem_S hp i hv⟩
  · exact ⟨R 0, ⟨a 0, b 0, rfl, rfl, formPrism_path hp 0, fun _ hw => hw⟩, hev 0⟩

/-! ### Choosing the hyperprism with `V(H)` maximal -/

/-- Any finite graph with a hyperprism has one of maximum vertex count. -/
private theorem exists_maximal_hyperprism [Finite V]
    (h : ∃ A B C : Fin 3 → Set V, IsHyperprism G A B C) :
    ∃ A B C : Fin 3 → Set V, IsHyperprism G A B C ∧
      ∀ A' B' C' : Fin 3 → Set V, IsHyperprism G A' B' C' →
        (hyperVerts A' B' C').ncard ≤ (hyperVerts A B C).ncard := by
  obtain ⟨A, B, C, hABC⟩ := h
  obtain ⟨⟨A₀, B₀, C₀⟩, hp, hmax⟩ :=
    exists_max_nat
      (fun t : (Fin 3 → Set V) × (Fin 3 → Set V) × (Fin 3 → Set V) =>
        IsHyperprism G t.1 t.2.1 t.2.2)
      (fun t => (hyperVerts t.1 t.2.1 t.2.2).ncard) (Nat.card V)
      (fun t _ => Set.ncard_le_card _) ⟨(A, B, C), hABC⟩
  exact ⟨A₀, B₀, C₀, hp, fun A' B' C' h' => hmax (A', B', C') h'⟩

/-- If `G` contains an even prism, then `G` has a hyperprism whose vertex set is at least as large
as that of every hyperprism of `G`. -/
theorem exists_maximal_hyperprism_of_evenPrism [Finite V]
    (h : ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) :
    ∃ A B C : Fin 3 → Set V, IsHyperprism G A B C ∧
      ∀ A' B' C' : Fin 3 → Set V, IsHyperprism G A' B' C' →
        (hyperVerts A' B' C').ncard ≤ (hyperVerts A B C).ncard := by
  obtain ⟨a, b, R₁, R₂, R₃, hprism⟩ := h
  refine exists_maximal_hyperprism ⟨prismA a, prismB b, prismC ![R₁, R₂, R₃], ?_⟩
  refine isHyperprism_of_isEvenPrism (R := ![R₁, R₂, R₃]) ?_
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using hprism

end PaperLib.PerfectGraph
