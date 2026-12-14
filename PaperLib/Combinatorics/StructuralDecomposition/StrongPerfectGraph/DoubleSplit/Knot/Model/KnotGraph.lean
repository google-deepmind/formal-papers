/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A knot with short antipaths as an explicit graph

When the antipaths of a knot have length one, the knot is determined by the numbers of vertices of
its two paths. This file writes it down. The type `KnotVertex m n` lists the `m` positions on the
first path, the `n` positions on the second path, and the four antipath vertices `x₁, x₂, y₁, y₂`.
The graph `knotGraph m n` has the adjacency table from the definition of a knot. The map `knotLabel`
sends these vertices to an actual knot. It is injective, its image is the vertex set of the knot,
and it preserves and reflects adjacency.

## Main definitions

* `KnotVertex`: the vertices of the model knot
* `knotCross`: the antipath vertices
* `KnotAdj`: adjacency in the model knot
* `knotGraph`: the model knot
* `knotLeftPath`: the first path
* `knotRightPath`: the second path
* `knotLabel`: the labelling of an actual knot

## Main results

* `knotLabel_spec`: the labelling is an isomorphism onto the knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertices of the model knot: `m` positions on the first path, `n` positions on the second
path, and the four antipath vertices. -/
abbrev KnotVertex (m n : ℕ) := Fin m ⊕ (Fin n ⊕ Fin 4)

/-- The four antipath vertices of the model knot, in the order `x₁, x₂, y₁, y₂`. -/
@[expose] def knotCross {m n : ℕ} (k : Fin 4) : KnotVertex m n := Sum.inr (Sum.inr k)

/-- Adjacency in the model knot. Consecutive positions on each path are adjacent. The first vertex
of the first path is adjacent to `x₁, x₂`, and its last vertex to `y₁, y₂`. The first vertex of the
second path is adjacent to `x₁, y₂`, and its last vertex to `x₂, y₁`. Each of `x₁, y₁` is adjacent
to each of `x₂, y₂`. There are no other edges. -/
@[expose] def KnotAdj (m n : ℕ) : KnotVertex m n → KnotVertex m n → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl _, .inr (.inl _) => False
  | .inr (.inl _), .inl _ => False
  | .inl i, .inr (.inr k) => (i.val = 0 ∧ k.val < 2) ∨ (i.val + 1 = m ∧ 2 ≤ k.val)
  | .inr (.inr k), .inl i => (i.val = 0 ∧ k.val < 2) ∨ (i.val + 1 = m ∧ 2 ≤ k.val)
  | .inr (.inl i), .inr (.inr k) =>
      (i.val = 0 ∧ (k.val = 0 ∨ k.val = 3)) ∨ (i.val + 1 = n ∧ (k.val = 1 ∨ k.val = 2))
  | .inr (.inr k), .inr (.inl i) =>
      (i.val = 0 ∧ (k.val = 0 ∨ k.val = 3)) ∨ (i.val + 1 = n ∧ (k.val = 1 ∨ k.val = 2))
  | .inr (.inr k), .inr (.inr j) => k.val % 2 ≠ j.val % 2

/-- The model knot as a graph, with adjacency `KnotAdj`. -/
@[expose] def knotGraph (m n : ℕ) : SimpleGraph (KnotVertex m n) where
  Adj := KnotAdj m n
  symm := by
    refine ⟨?_⟩
    rintro (i | i | i) (j | j | j) h <;> dsimp [KnotAdj] at * <;> omega
  loopless := by
    refine ⟨?_⟩
    rintro (i | i | i) <;> dsimp [KnotAdj] <;> omega

/-- The positions on the first path, in order. -/
@[expose] def knotLeftPath (m n : ℕ) : List (KnotVertex m n) := List.ofFn Sum.inl
/-- The positions on the second path, in order. -/
@[expose] def knotRightPath (m n : ℕ) : List (KnotVertex m n) :=
    List.ofFn (fun i => Sum.inr (Sum.inl i))

/-- The map from the model knot to an actual knot, sending the positions to the vertices of `P₁` and
`P₂` and the antipath vertices to `x₁, x₂, y₁, y₂`. -/
@[expose] def knotLabel {V : Type*} (P₁ P₂ : List V) (x₁ x₂ y₁ y₂ : V) : KnotVertex P₁.length
    P₂.length → V
  | .inl i => P₁[i.val]
  | .inr (.inl j) => P₂[j.val]
  | .inr (.inr k) => ![x₁,x₂,y₁,y₂] k

/-- The labelling map sends the first path of the model to `P₁`. -/
@[simp] theorem knotLeftPath_map_knotLabel {V : Type*} (P₁ P₂ : List V) (x₁ x₂ y₁ y₂ : V) :
    (knotLeftPath P₁.length P₂.length).map (knotLabel P₁ P₂ x₁ x₂ y₁ y₂) = P₁ := by
  simp [knotLeftPath, List.map_ofFn, Function.comp_def, knotLabel]

/-- The labelling map sends the second path of the model to `P₂`. -/
@[simp] theorem knotRightPath_map_knotLabel {V : Type*} (P₁ P₂ : List V) (x₁ x₂ y₁ y₂ : V) :
    (knotRightPath P₁.length P₂.length).map (knotLabel P₁ P₂ x₁ x₂ y₁ y₂) = P₂ := by
  simp [knotRightPath, List.map_ofFn, Function.comp_def, knotLabel]

/-- The labelling map of a knot with length-one antipaths is injective. -/
private theorem knotLabel_injective {V : Type*} {G : SimpleGraph V}
    {P₁ P₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G [x₁, y₁] x₁ y₁) (hQ₂ : IsAntipathFrom G [x₂, y₂] x₂ y₂)
    (d12 : ∀ v ∈ P₁, v ∉ P₂) (d1q1 : ∀ v ∈ P₁, v ∉ [x₁, y₁])
    (d1q2 : ∀ v ∈ P₁, v ∉ [x₂, y₂]) (d2q1 : ∀ v ∈ P₂, v ∉ [x₁, y₁])
    (d2q2 : ∀ v ∈ P₂, v ∉ [x₂, y₂]) (dq12 : ∀ v ∈ [x₁, y₁], v ∉ [x₂, y₂]) :
    Function.Injective (knotLabel P₁ P₂ x₁ x₂ y₁ y₂) := by
  have hx1y1 : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ (by simp [pathLength])
  have hx2y2 : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ (by simp [pathLength])
  have hx1x2 : x₁ ≠ x₂ := fun h => dq12 x₁ (by simp) (by simp [h])
  have hx1y2 : x₁ ≠ y₂ := fun h => dq12 x₁ (by simp) (by simp [h])
  have hy1x2 : y₁ ≠ x₂ := fun h => dq12 y₁ (by simp) (by simp [h])
  have hy1y2 : y₁ ≠ y₂ := fun h => dq12 y₁ (by simp) (by simp [h])
  have hcInj : Function.Injective (![x₁, x₂, y₁, y₂] : Fin 4 → V) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [hx1x2, hx1x2.symm, hx1y1, hx1y1.symm, hx1y2, hx1y2.symm,
        hy1x2, hy1x2.symm, hx2y2, hx2y2.symm, hy1y2, hy1y2.symm] at h ⊢
  have hcNot₁ : ∀ i : Fin P₁.length, ∀ k : Fin 4, P₁[i.val] ≠ ![x₁, x₂, y₁, y₂] k := by
    intro i k h; have hmem : P₁[i.val] ∈ P₁ := List.getElem_mem i.isLt
    fin_cases k
    · exact d1q1 _ hmem (by simp [h])
    · exact d1q2 _ hmem (by simp [h])
    · exact d1q1 _ hmem (by simp [h])
    · exact d1q2 _ hmem (by simp [h])
  have hcNot₂ : ∀ i : Fin P₂.length, ∀ k : Fin 4, P₂[i.val] ≠ ![x₁, x₂, y₁, y₂] k := by
    intro i k h; have hmem : P₂[i.val] ∈ P₂ := List.getElem_mem i.isLt
    fin_cases k
    · exact d2q1 _ hmem (by simp [h])
    · exact d2q2 _ hmem (by simp [h])
    · exact d2q1 _ hmem (by simp [h])
    · exact d2q2 _ hmem (by simp [h])
  rintro (i | i | i) (j | j | j) h <;> dsimp only [knotLabel] at h
  · exact congrArg Sum.inl (Fin.ext (hP₁.nodup.getElem_inj_iff.mp h))
  · exact (d12 _ (List.getElem_mem i.isLt) (h.symm ▸ List.getElem_mem j.isLt)).elim
  · exact (hcNot₁ i j h).elim
  · exact (d12 _ (List.getElem_mem j.isLt) (h ▸ List.getElem_mem i.isLt)).elim
  · exact congrArg (fun j => Sum.inr (Sum.inl j)) (Fin.ext (hP₂.nodup.getElem_inj_iff.mp h))
  · exact (hcNot₂ i j h).elim
  · exact (hcNot₁ j i h.symm).elim
  · exact (hcNot₂ j i h.symm).elim
  · exact congrArg knotCross (hcInj h)

/-- The labelling map preserves and reflects adjacency between `knotGraph` and `G`. -/
private theorem knotLabel_adj_iff {V : Type*} {G : SimpleGraph V}
    {P₁ P₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G [x₁, y₁] x₁ y₁) (hQ₂ : IsAntipathFrom G [x₂, y₂] x₂ y₂)
    (l1 : 1 ≤ pathLength P₁) (l2 : 1 ≤ pathLength P₂)
    (hanti : G.IsAntiCompleteBetween {v : V | v ∈ P₁} {v : V | v ∈ P₂})
    (hcomp : G.IsCompleteBetween {v : V | v ∈ [x₁, y₁]} {v : V | v ∈ [x₂, y₂]})
    (e11 : ∀ u ∈ P₁, ∀ w ∈ ({x₁, y₁} : Set V), G.Adj u w ↔ (u = a₁ ∧ w = x₁) ∨ (u = b₁ ∧ w = y₁))
    (e12 : ∀ u ∈ P₁, ∀ w ∈ ({x₂, y₂} : Set V), G.Adj u w ↔ (u = a₁ ∧ w = x₂) ∨ (u = b₁ ∧ w = y₂))
    (e21 : ∀ u ∈ P₂, ∀ w ∈ ({x₁, y₁} : Set V), G.Adj u w ↔ (u = a₂ ∧ w = x₁) ∨ (u = b₂ ∧ w = y₁))
    (e22 : ∀ u ∈ P₂, ∀ w ∈ ({x₂, y₂} : Set V), G.Adj u w ↔ (u = a₂ ∧ w = y₂) ∨ (u = b₂ ∧ w = x₂)) :
    ∀ u v, G.Adj (knotLabel P₁ P₂ x₁ x₂ y₁ y₂ u) (knotLabel P₁ P₂ x₁ x₂ y₁ y₂ v) ↔
      (knotGraph P₁.length P₂.length).Adj u v := by
  have hx1y1 : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ (by simp [pathLength])
  have hx2y2 : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ (by simp [pathLength])
  have hlen1 : 0 < P₁.length := by unfold pathLength at l1; omega
  have hlen2 : 0 < P₂.length := by unfold pathLength at l2; omega
  have ends₁ (i : Fin P₁.length) :
      (P₁[i.val] = a₁ ↔ i.val = 0) ∧ (P₁[i.val] = b₁ ↔ i.val + 1 = P₁.length) := by
    rw [← getElem_zero_of_head? hP₁.head?_eq hlen1,
      ← getElem_last_of_getLast? hP₁.getLast?_eq hlen1,
      hP₁.nodup.getElem_inj_iff, hP₁.nodup.getElem_inj_iff]; omega
  have ends₂ (i : Fin P₂.length) :
      (P₂[i.val] = a₂ ↔ i.val = 0) ∧ (P₂[i.val] = b₂ ↔ i.val + 1 = P₂.length) := by
    rw [← getElem_zero_of_head? hP₂.head?_eq hlen2,
      ← getElem_last_of_getLast? hP₂.getLast?_eq hlen2,
      hP₂.nodup.getElem_inj_iff, hP₂.nodup.getElem_inj_iff]; omega
  have ec₁ (i : Fin P₁.length) (k : Fin 4) :
      G.Adj P₁[i.val] (![x₁, x₂, y₁, y₂] k) ↔
        (i.val = 0 ∧ k.val < 2) ∨ (i.val + 1 = P₁.length ∧ 2 ≤ k.val) := by
    have hm := List.getElem_mem i.isLt
    have h1 := e11 P₁[i.val] hm x₁ (by simp); have h2 := e12 P₁[i.val] hm x₂ (by simp)
    have h3 := e11 P₁[i.val] hm y₁ (by simp); have h4 := e12 P₁[i.val] hm y₂ (by simp)
    fin_cases k <;> simp [h1, h2, h3, h4, hx1y1, hx1y1.symm, hx2y2, hx2y2.symm,
      (ends₁ i).1, (ends₁ i).2]
  have ec₂ (i : Fin P₂.length) (k : Fin 4) :
      G.Adj P₂[i.val] (![x₁, x₂, y₁, y₂] k) ↔
        (i.val = 0 ∧ (k.val = 0 ∨ k.val = 3)) ∨
        (i.val + 1 = P₂.length ∧ (k.val = 1 ∨ k.val = 2)) := by
    have hm := List.getElem_mem i.isLt
    have h1 := e21 P₂[i.val] hm x₁ (by simp); have h2 := e22 P₂[i.val] hm x₂ (by simp)
    have h3 := e21 P₂[i.val] hm y₁ (by simp); have h4 := e22 P₂[i.val] hm y₂ (by simp)
    fin_cases k <;> simp [h1, h2, h3, h4, hx1y1, hx1y1.symm, hx2y2, hx2y2.symm,
      (ends₂ i).1, (ends₂ i).2]
  have n1 : ¬ G.Adj x₁ y₁ :=
    ((SimpleGraph.compl_adj G x₁ y₁).mp ((hQ₁.adj_iff (i := 0)
        (j := 1) (by simp) (by simp)).mpr (by simp))).2
  have n2 : ¬ G.Adj x₂ y₂ :=
    ((SimpleGraph.compl_adj G x₂ y₂).mp ((hQ₂.adj_iff (i := 0)
        (j := 1) (by simp) (by simp)).mpr (by simp))).2
  have cc₁ : G.Adj x₁ x₂ := hcomp (by simp) (by simp)
  have cc₂ : G.Adj x₁ y₂ := hcomp (by simp) (by simp)
  have cc₃ : G.Adj y₁ x₂ := hcomp (by simp) (by simp)
  have cc₄ : G.Adj y₁ y₂ := hcomp (by simp) (by simp)
  rintro (i | i | i) (j | j | j)
  · exact hP₁.adj_iff i.isLt j.isLt
  · exact iff_false_intro (hanti (List.getElem_mem i.isLt) (List.getElem_mem j.isLt))
  · exact ec₁ i j
  · exact iff_false_intro (fun h =>
      hanti (List.getElem_mem j.isLt) (List.getElem_mem i.isLt) h.symm)
  · exact hP₂.adj_iff i.isLt j.isLt
  · exact ec₂ i j
  · simpa only [knotLabel, knotGraph, KnotAdj, SimpleGraph.adj_comm] using ec₁ j i
  · simpa only [knotLabel, knotGraph, KnotAdj, SimpleGraph.adj_comm] using ec₂ j i
  · fin_cases i <;> fin_cases j <;>
      simp [knotLabel, knotGraph, KnotAdj, n1, n2, cc₁, cc₂, cc₃, cc₄, SimpleGraph.adj_comm]

/-- Let a knot have antipaths of length one, with vertex set `K`. Then the labelling map is
injective, its image is `K`, and two vertices of the model are adjacent exactly when their images
are adjacent in `G`. -/
theorem knotLabel_spec {V : Type*} (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hL₁ : pathLength Q₁ = 1) (hL₂ : pathLength Q₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) :
    Function.Injective (knotLabel P₁ P₂ x₁ x₂ y₁ y₂) ∧
    K = Set.range (knotLabel P₁ P₂ x₁ x₂ y₁ y₂) ∧
    ∀ u v, G.Adj (knotLabel P₁ P₂ x₁ x₂ y₁ y₂ u) (knotLabel P₁ P₂ x₁ x₂ y₁ y₂ v) ↔
      (knotGraph P₁.length P₂.length).Adj u v := by
  obtain rfl := anti_eq_pair_of_length_one hQ₁ hL₁
  obtain rfl := anti_eq_pair_of_length_one hQ₂ hL₂
  obtain ⟨d12, d1q1, d1q2, d2q1, d2q2, dq12, l1, l2, _, _, hanti, hcomp,
    e11, e12, e21, e22, _, _, _, _⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  refine ⟨knotLabel_injective hP₁ hP₂ hQ₁ hQ₂ d12 d1q1 d1q2 d2q1 d2q2 dq12, ?_,
    knotLabel_adj_iff hP₁ hP₂ hQ₁ hQ₂ l1 l2 hanti hcomp e11 e12 e21 e22⟩
  unfold KnotInduces at hK
  rw [hK]
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_range]
  constructor
  · rintro (((h | h) | h) | h)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h; exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h; exact ⟨Sum.inr (Sum.inl ⟨i, hi⟩), rfl⟩
    · rcases h with rfl | rfl; exacts [⟨knotCross 0, rfl⟩, ⟨knotCross 2, rfl⟩]
    · rcases h with rfl | rfl; exacts [⟨knotCross 1, rfl⟩, ⟨knotCross 3, rfl⟩]
  · rintro ⟨(i | i | i), rfl⟩
    · exact Or.inl (Or.inl (Or.inl (List.getElem_mem i.isLt)))
    · exact Or.inl (Or.inl (Or.inr (List.getElem_mem i.isLt)))
    · fin_cases i <;> simp [knotLabel]

end PaperLib.PerfectGraph
