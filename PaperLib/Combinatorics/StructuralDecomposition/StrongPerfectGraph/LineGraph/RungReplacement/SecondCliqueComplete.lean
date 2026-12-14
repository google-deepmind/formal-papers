/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominanceViaTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantOutsideLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EndCliquesNearlyComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.PrismThroughBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.SetOntoTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar

/-!
# The second end clique is complete

When the replaced branch is the distinguished one with matching ends, this file shows that every
vertex of the end clique at `c₂` other than `r₂` is `Y`-complete. The proof uses a prism through the
branch and the linking lemma for triangles.

## Main results

* `secondClique_diff_subset_of_firstClique_diff_subset`: completeness passes from the first end
  clique to the second

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every vertex of a path with at least two vertices has a neighbour on the path. -/
private theorem exists_adj_mem_of_mem {V : Type*} {G : SimpleGraph V} {p : List V}
    (h : IsPathList G p) (hlen : 2 ≤ p.length) {x : V} (hx : x ∈ p) :
    ∃ y ∈ p, G.Adj x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rcases lt_or_ge (i + 1) p.length with hlt | hge
  · exact ⟨p[i + 1]'hlt, List.getElem_mem _, path_adj_succ h hlt⟩
  · have hi1 : 0 < i := by omega
    refine ⟨p[i - 1]'(by omega), List.getElem_mem _, ?_⟩
    have hh := path_adj_succ h (by omega : (i - 1) + 1 < p.length)
    have heq : p[(i - 1) + 1]'(by omega : (i - 1) + 1 < p.length) = p[i]'hi := by congr 1; omega
    rw [heq] at hh
    exact hh.symm

/-- The case where the first vertex of `Pr₂` in `X` is its last vertex is impossible. -/
private theorem false_of_first_hit_at_end {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {K : Set V} {Y X : Set V} (hYanti : AnticonnectedSet G Y)
    (hX : X = {x : V | VertexComplete G x Y}) {r₁ r₂ n₂ α₁ α₂ : V}
    (hYK : ∀ y ∈ Y, y ∉ K) (hr₂X : r₂ ∈ X) {Pr₂ : List V} (hLen3 : 3 ≤ Pr₂.length)
    (hevB : Even (pathLength Pr₂)) (hp2 : IsPathFrom G Pr₂ n₂ α₂) {Pr₃ : List V}
    (E23 : ∀ u ∈ Pr₂, ∀ v ∈ Pr₃, G.Adj u v ↔ u = n₂ ∧ v = r₂ ∨ u = α₂ ∧ v = r₁)
    (hr₂r₁ : r₂ ≠ r₁) (hr₂mem : r₂ ∈ Pr₃) (hr₂nPr₂ : r₂ ∉ Pr₂)
    (hα₁adj : ∀ v ∈ Pr₂, G.Adj α₁ v ↔ v = α₂) (hα₁X : α₁ ∈ X) (hα₂X : α₂ ∈ X)
    (hlast : Pr₂[Pr₂.length - 1]'(by omega) = α₂) {k : ℕ}
    (hkmin : ∀ i < k, ¬∃ (h : i < Pr₂.length), Pr₂[i]'h ∈ X)
    (hQmem : ∀ w ∈ Pr₂.reverse ++ [r₂], w ∈ K) (hα₂r₂adj : ¬G.Adj α₂ r₂)
    (hkcase : k = Pr₂.length - 1) :
    False := by
  have honly : ∀ u ∈ Pr₂, u ∈ X → u = α₂ := by
    intro u hu huX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hik : ¬ i < k := fun h => hkmin i h ⟨hi, huX⟩
    have heq : Pr₂[i]'hi = Pr₂[Pr₂.length - 1]'(by omega) := by congr 1; omega
    rw [heq, hlast]
  have hQ : IsPathFrom G (Pr₂.reverse ++ [r₂]) α₂ r₂ := by
    refine glue_path (isPathFrom_reverse hp2) ⟨isPathList_singleton G r₂, rfl, rfl⟩
      (fun x hx hx2 => hr₂nPr₂ ((List.mem_singleton.mp hx2) ▸ (List.mem_reverse.mp hx))) ?_
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    rw [E23 x (List.mem_reverse.mp hx) y hr₂mem]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact ⟨h, rfl⟩
      · exact absurd h hr₂r₁
    · rintro ⟨h, -⟩; exact Or.inl ⟨h, rfl⟩
  have hQodd : Odd (pathLength (Pr₂.reverse ++ [r₂])) := by
    have hlenQ : pathLength (Pr₂.reverse ++ [r₂]) = Pr₂.length := by simp [pathLength]
    rw [hlenQ, Nat.odd_iff]
    have hev := hevB
    rw [Nat.even_iff] at hev
    simp only [pathLength] at hev
    omega
  have hnotY : ∀ w ∈ Pr₂.reverse ++ [r₂], w ∉ Y := fun w hw hwY => hYK w hwY (hQmem w hw)
  have hXQ : ∀ w ∈ Pr₂.reverse ++ [r₂], w ∈ X → (w = α₂ ∨ w = r₂) := by
    intro w hw hwX
    rcases List.mem_append.mp hw with h | h
    · exact Or.inl (honly w (List.mem_reverse.mp h) hwX)
    · rw [List.mem_singleton] at h; exact Or.inr h
  have hnoedge : ¬ ∃ u ∈ Pr₂.reverse ++ [r₂], ∃ v ∈ Pr₂.reverse ++ [r₂],
      EdgeComplete G Y u v := by
    rintro ⟨u, hu, v, hv, hadj, huc, hvc⟩
    rcases hXQ u hu (hX.symm ▸ huc) with rfl | rfl <;>
      rcases hXQ v hv (hX.symm ▸ hvc) with rfl | rfl
    · exact G.irrefl hadj
    · exact hα₂r₂adj hadj
    · exact hα₂r₂adj hadj.symm
    · exact G.irrefl hadj
  obtain ⟨u, huint, hadj⟩ :=
    exists_interior_adj_of_vertexComplete G hG Y hYanti (Pr₂.reverse ++ [r₂]) α₂ r₂ hQ
      hnotY hQodd (by rw [hX] at hα₂X; exact hα₂X) (by rw [hX] at hr₂X; exact hr₂X)
      hnoedge α₁ (by rw [hX] at hα₁X; exact hα₁X)
  rw [mem_interior_iff_of_pathFrom hQ] at huint
  obtain ⟨huQ, huα₂, hur₂⟩ := huint
  have huPr₂ : u ∈ Pr₂ := by
    rcases List.mem_append.mp huQ with h | h
    · exact List.mem_reverse.mp h
    · rw [List.mem_singleton] at h; exact absurd h hur₂
  exact huα₂ ((hα₁adj u huPr₂).mp hadj)

/-- Appending `α₁` to `P.reverse` gives an induced path from `p₂` to `α₁` whose only edge to `β₁`
is `p₂ β₁`. -/
private theorem linkage_path_P_reverse_append {V : Type*} {G : SimpleGraph V} {K F N₁ N₂ : Set V}
    {r₁ r₂ p₁ p₂ β₁ α₁ : V} {P Pr₁ : List V} (hFK : ∀ x ∈ F, x ∉ K) (hP : IsPathFrom G P p₁ p₂)
    (hPF : ∀ x ∈ P, x ∈ F) (h₁ : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) (h₂ : ∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y → x = p₁ ∧ y ∈ N₁ \ {r₁} ∨ x = p₂ ∧ y ∈ N₂ \ {r₂} ∨
      x = p₁ ∧ y = r₁ ∨ x = p₂ ∧ y = r₂)
    (hdisj12 : ∀ x ∈ N₁, x ∉ N₂) (hN₁K : N₁ ⊆ K) (hN₂K : N₂ ⊆ K)
    (hr₁N : r₁ ∈ N₁) (hr₂N : r₂ ∈ N₂) (hβ₁N : β₁ ∈ N₂) (hβ₁r : β₁ ≠ r₂)
    (hα₁N : α₁ ∈ N₁) (hα₁r₁ : α₁ ≠ r₁) (hPr₁len : 2 ≤ Pr₁.length) (hlA : 2 ≤ pathLength Pr₁)
    (hp1 : IsPathFrom G Pr₁ β₁ α₁) :
    IsPathFrom G (P.reverse ++ [α₁]) p₂ α₁ ∧
      (∀ x ∈ ([β₁] : List V), ∀ y ∈ P.reverse ++ [α₁], G.Adj x y ↔ (x = β₁ ∧ y = p₂)) := by
  have hα₁nP : α₁ ∉ P := fun h => hFK α₁ (hPF α₁ h) (hN₁K hα₁N)
  have hp₁α₁ : G.Adj p₁ α₁ := h₁ α₁ ⟨hα₁N, hα₁r₁⟩
  have hP₃path : IsPathFrom G (P.reverse ++ [α₁]) p₂ α₁ := by
    refine glue_path (isPathFrom_reverse hP) ⟨isPathList_singleton G α₁, rfl, rfl⟩
      (fun x hx hx2 => hα₁nP ((List.mem_singleton.mp hx2) ▸ (List.mem_reverse.mp hx))) ?_
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    rw [List.mem_reverse] at hx
    refine ⟨fun hadj => ⟨?_, rfl⟩, fun ⟨h, _⟩ => h ▸ hp₁α₁⟩
    rcases hno x hx y (hN₁K hα₁N) hadj with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h.1 (hdisj12 y hα₁N)
    · exact h
    · exact absurd (h ▸ hr₂N) (hdisj12 y hα₁N)
  have hP₃mem : ∀ y ∈ P.reverse ++ [α₁], y ∈ P ∨ y = α₁ := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl (List.mem_reverse.mp h)
    · exact Or.inr (List.mem_singleton.mp h)
  have hα₁p₂ : α₁ ≠ p₂ := fun h => hFK p₂ (hPF p₂ (isPathFrom_ends_mem hP).2) (h ▸ hN₁K hα₁N)
  refine ⟨hP₃path, ?_⟩
  intro x hx y hy
  rw [List.mem_singleton] at hx; subst hx
  rcases hP₃mem y hy with hyP | rfl
  · refine ⟨fun hadj => ⟨rfl, ?_⟩, fun ⟨_, h⟩ => h ▸ (h₂ x ⟨hβ₁N, hβ₁r⟩).symm⟩
    rcases hno y hyP x (hN₂K hβ₁N) hadj.symm with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h.1 (fun hh => hdisj12 x hh hβ₁N)
    · exact h
    · exact absurd (h ▸ hr₁N) (fun hh => hdisj12 x hh hβ₁N)
    · exact absurd h hβ₁r
  · refine ⟨fun hadj => False.elim ?_, fun ⟨_, h⟩ => absurd h hα₁p₂⟩
    have hends : ¬ G.Adj (Pr₁[0]'(by omega)) (Pr₁[Pr₁.length - 1]'(by omega)) :=
      path_ends_not_adj hp1.isPathList (by have := hlA; simp only [pathLength] at this; omega)
    apply hends
    rw [getElem_zero_of_head? hp1.head?_eq (by omega),
      getElem_last_of_getLast? hp1.getLast?_eq (by omega)]
    exact hadj

/-- The prefix of `Pr₂` up to index `k` is an induced path from `n₂` to `Pr₂[k]` meeting `[β₁]`
only at `n₂ β₁` and `P.reverse ++ [α₁]` only at `n₂ p₂`. -/
private theorem linkage_prefix_of_Pr₂ {V : Type*} {G : SimpleGraph V} {K F N₁ N₂ : Set V}
    {r₁ r₂ p₁ p₂ n₂ β₁ α₁ α₂ : V} {P Pr₁ Pr₂ : List V} (hFK : ∀ x ∈ F, x ∉ K)
    (hP : IsPathFrom G P p₁ p₂) (hPF : ∀ x ∈ P, x ∈ F) (h₂ : ∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y → x = p₁ ∧ y ∈ N₁ \ {r₁} ∨ x = p₂ ∧ y ∈ N₂ \ {r₂} ∨
      x = p₁ ∧ y = r₁ ∨ x = p₂ ∧ y = r₂)
    (hN₁K : N₁ ⊆ K) (hn₂N : n₂ ∈ N₂) (hn₂r : n₂ ∉ ({r₂} : Set _)) (hα₁N : α₁ ∈ N₁)
    (hLpos : 0 < Pr₂.length) (hKB : ∀ v ∈ Pr₂, v ∈ K) (hp2 : IsPathFrom G Pr₂ n₂ α₂)
    (E12 : ∀ u ∈ Pr₁, ∀ v ∈ Pr₂, G.Adj u v ↔ u = β₁ ∧ v = n₂ ∨ u = α₁ ∧ v = α₂)
    (hβ₁α₁ : β₁ ≠ α₁) (hβ₁mem : β₁ ∈ Pr₁)
    (hPr₂N₁ : ∀ u ∈ Pr₂, u ∈ N₁ → u = α₂) (hPr₂N₂ : ∀ u ∈ Pr₂, u ∈ N₂ → u = n₂)
    (hr₁nPr₂ : r₁ ∉ Pr₂) (hr₂nPr₂ : r₂ ∉ Pr₂) (hα₁adj : ∀ v ∈ Pr₂, G.Adj α₁ v ↔ v = α₂)
    (hzero : Pr₂[0]'hLpos = n₂) (hlast : Pr₂[Pr₂.length - 1]'(by omega) = α₂)
    {k : ℕ} (hkL : k < Pr₂.length) (hk0 : 0 < k) (hkcase : k < Pr₂.length - 1) :
    IsPathFrom G ((Pr₂.drop 0).take (k - 0 + 1)) n₂ (Pr₂[k]'hkL) ∧
    (∀ x ∈ (Pr₂.drop 0).take (k - 0 + 1), x ∈ Pr₂) ∧
    (Pr₂[k]'hkL) ∈ (Pr₂.drop 0).take (k - 0 + 1) ∧
    (∀ x ∈ (Pr₂.drop 0).take (k - 0 + 1), ∀ y ∈ ([β₁] : List V),
      G.Adj x y ↔ (x = n₂ ∧ y = β₁)) ∧
    (∀ x ∈ (Pr₂.drop 0).take (k - 0 + 1), ∀ y ∈ P.reverse ++ [α₁],
      G.Adj x y ↔ (x = n₂ ∧ y = p₂)) := by
  have hS1sub : ∀ x ∈ (Pr₂.drop 0).take (k - 0 + 1), x ∈ Pr₂ := by
    intro x hx
    rw [mem_slice_iff Pr₂ (Nat.zero_le k) hkL] at hx
    obtain ⟨i, hi, -, -, rfl⟩ := hx
    exact List.getElem_mem _
  have hS1neα₂ : ∀ x ∈ (Pr₂.drop 0).take (k - 0 + 1), x ≠ α₂ := by
    intro x hx
    rw [mem_slice_iff Pr₂ (Nat.zero_le k) hkL] at hx
    obtain ⟨i, hi, -, hik, rfl⟩ := hx
    rw [← hlast]
    exact path_ne_of_ne_index hp2.isPathList hi (by omega) (by omega)
  have hwS1 : (Pr₂[k]'hkL) ∈ (Pr₂.drop 0).take (k - 0 + 1) :=
    (mem_slice_iff Pr₂ (Nat.zero_le k) hkL).mpr ⟨k, hkL, Nat.zero_le k, Nat.le_refl k, rfl⟩
  have hS1path : IsPathFrom G ((Pr₂.drop 0).take (k - 0 + 1)) n₂ (Pr₂[k]'hkL) := by
    refine ⟨isPathList_slice hp2.isPathList hk0 hkL, ?_, getLast?_slice Pr₂ (le_of_lt hk0) hkL⟩
    rw [head?_slice Pr₂ (le_of_lt hk0) hkL]
    exact congrArg some hzero
  have hP₃mem : ∀ y ∈ P.reverse ++ [α₁], y ∈ P ∨ y = α₁ := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl (List.mem_reverse.mp h)
    · exact Or.inr (List.mem_singleton.mp h)
  have hα₁p₂ : α₁ ≠ p₂ := fun h => hFK p₂ (hPF p₂ (isPathFrom_ends_mem hP).2) (h ▸ hN₁K hα₁N)
  refine ⟨hS1path, hS1sub, hwS1, ?_, ?_⟩
  · intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    rw [SimpleGraph.adj_comm, E12 y hβ₁mem x (hS1sub x hx)]
    refine ⟨?_, fun ⟨h, _⟩ => Or.inl ⟨rfl, h⟩⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact ⟨h, rfl⟩
    · exact absurd h hβ₁α₁
  · intro x hx y hy
    have hxPr₂ := hS1sub x hx
    rcases hP₃mem y hy with hyP | rfl
    · refine ⟨fun hadj => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ (h₂ n₂ ⟨hn₂N, hn₂r⟩).symm⟩
      rcases hno y hyP x (hKB x hxPr₂) hadj.symm with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd (hPr₂N₁ x hxPr₂ h.1) (hS1neα₂ x hx)
      · exact ⟨hPr₂N₂ x hxPr₂ h'.1, h⟩
      · exact absurd (h ▸ hxPr₂) hr₁nPr₂
      · exact absurd (h ▸ hxPr₂) hr₂nPr₂
    · exact ⟨fun hadj => absurd ((hα₁adj x hxPr₂).mp hadj.symm) (hS1neα₂ x hx),
        fun ⟨_, h⟩ => absurd h hα₁p₂⟩

/-- The case where the first vertex of `Pr₂` in `X` comes before its last vertex is impossible: `Y`
cannot be linked onto the triangle `{p₂, β₁, n₂}`. -/
private theorem false_of_first_hit_before_end {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {K Y X F N₁ N₂ : Set V} (hYanti : AnticonnectedSet G Y)
    (hX : X = {x : V | VertexComplete G x Y}) (hFX : ∀ x ∈ F, x ∉ X) (hFK : ∀ x ∈ F, x ∉ K)
    {r₁ r₂ p₁ p₂ : V} {P : List V} (hP : IsPathFrom G P p₁ p₂) (hPF : ∀ x ∈ P, x ∈ F)
    (hp₁₂ : p₁ ≠ p₂) (h₁ : ∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) (h₂ : ∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y → x = p₁ ∧ y ∈ N₁ \ {r₁} ∨ x = p₂ ∧ y ∈ N₂ \ {r₂} ∨
      x = p₁ ∧ y = r₁ ∨ x = p₂ ∧ y = r₂)
    (hdisj12 : ∀ x ∈ N₁, x ∉ N₂) (hN₁K : N₁ ⊆ K) (hN₂K : N₂ ⊆ K)
    (hr₂N : r₂ ∈ N₂) (hr₁N : r₁ ∈ N₁) {n₂ β₁ α₁ α₂ : V}
    (hn₂N : n₂ ∈ N₂) (hn₂r : n₂ ∉ ({r₂} : Set _)) (hβ₁N : β₁ ∈ N₂) (hβ₁r : β₁ ≠ r₂)
    (hβ₁n : β₁ ≠ n₂) {Pr₁ Pr₂ : List V} (hPr₁len : 2 ≤ Pr₁.length) (hLpos : 0 < Pr₂.length)
    (hα₁N : α₁ ∈ N₁) (hlA : 2 ≤ pathLength Pr₁) (hKB : ∀ v ∈ Pr₂, v ∈ K)
    (hp1 : IsPathFrom G Pr₁ β₁ α₁) (hp2 : IsPathFrom G Pr₂ n₂ α₂)
    (E12 : ∀ u ∈ Pr₁, ∀ v ∈ Pr₂, G.Adj u v ↔ u = β₁ ∧ v = n₂ ∨ u = α₁ ∧ v = α₂)
    (hα₁α₂ : α₁ ≠ α₂) (hα₁r₁ : α₁ ≠ r₁) (hβ₁α₁ : β₁ ≠ α₁) (hβ₁mem : β₁ ∈ Pr₁)
    (hPr₂N₁ : ∀ u ∈ Pr₂, u ∈ N₁ → u = α₂) (hPr₂N₂ : ∀ u ∈ Pr₂, u ∈ N₂ → u = n₂)
    (hr₁nPr₂ : r₁ ∉ Pr₂) (hr₂nPr₂ : r₂ ∉ Pr₂) (hα₁adj : ∀ v ∈ Pr₂, G.Adj α₁ v ↔ v = α₂)
    (hα₁X : α₁ ∈ X) (hβ₁X : β₁ ∈ X) (hzero : Pr₂[0]'hLpos = n₂)
    (hlast : Pr₂[Pr₂.length - 1]'(by omega) = α₂) {k : ℕ}
    (hkmin : ∀ i < k, ¬∃ (h : i < Pr₂.length), Pr₂[i]'h ∈ X) (hkL : k < Pr₂.length)
    (hkX : Pr₂[k]'hkL ∈ X) (hk0 : 0 < k) (hkcase : k < Pr₂.length - 1) :
    False := by
  have hβ₁nPr₂ : β₁ ∉ Pr₂ := fun h => hβ₁n (hPr₂N₂ β₁ h hβ₁N)
  have hα₁nPr₂ : α₁ ∉ Pr₂ := fun h => hα₁α₂ (hPr₂N₁ α₁ h hα₁N)
  obtain ⟨hP₃path, c23⟩ :=
    linkage_path_P_reverse_append hFK hP hPF h₁ h₂ hno hdisj12 hN₁K hN₂K hr₁N hr₂N hβ₁N hβ₁r
      hα₁N hα₁r₁ hPr₁len hlA hp1
  obtain ⟨hS1path, hS1sub, hwS1, c12, c13⟩ :=
    linkage_prefix_of_Pr₂ hFK hP hPF h₂ hno hN₁K hn₂N hn₂r hα₁N hLpos hKB hp2 E12 hβ₁α₁ hβ₁mem
      hPr₂N₁ hPr₂N₂ hr₁nPr₂ hr₂nPr₂ hα₁adj hzero hlast hkL hk0 hkcase
  have hP₃mem : ∀ y ∈ P.reverse ++ [α₁], y ∈ P ∨ y = α₁ := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl (List.mem_reverse.mp h)
    · exact Or.inr (List.mem_singleton.mp h)
  have hβ₁c : VertexComplete G β₁ Y := by rw [hX] at hβ₁X; exact hβ₁X
  have hα₁c : VertexComplete G α₁ Y := by rw [hX] at hα₁X; exact hα₁X
  have hwc : VertexComplete G (Pr₂[k]'hkL) Y := by rw [hX] at hkX; exact hkX
  have hu₁ : ∀ v ∈ (Pr₂.drop 0).take (k - 0 + 1), (VertexComplete G v Y ↔ v = Pr₂[k]'hkL) := by
    intro v hv
    refine ⟨fun hvc => ?_, fun h => h ▸ hwc⟩
    rw [mem_slice_iff Pr₂ (Nat.zero_le k) hkL] at hv
    obtain ⟨i, hi, -, hik, rfl⟩ := hv
    have hnlt : ¬ i < k := fun h => hkmin i h ⟨hi, hX.symm ▸ hvc⟩
    congr 1; omega
  have hu₂ : ∀ v ∈ ([β₁] : List V), (VertexComplete G v Y ↔ v = β₁) := fun v hv => by
    rw [List.mem_singleton] at hv; subst hv; exact ⟨fun _ => rfl, fun _ => hβ₁c⟩
  have hu₃ : ∀ v ∈ P.reverse ++ [α₁], (VertexComplete G v Y ↔ v = α₁) := fun v hv => by
    rcases hP₃mem v hv with hvP | rfl
    · exact ⟨fun hvc => absurd (hX.symm ▸ hvc) (hFX v (hPF v hvP)),
        fun h => absurd (hPF v hvP) (fun hh => hFK v hh (h ▸ hN₁K hα₁N))⟩
    · exact ⟨fun _ => rfl, fun _ => hα₁c⟩
  have hlink : SetLinkedOntoTriangle G Y n₂ β₁ p₂ ((Pr₂.drop 0).take (k - 0 + 1)) [β₁]
      (P.reverse ++ [α₁]) := by
    refine ⟨⟨hS1path.isPathList, isPathList_singleton G β₁, hP₃path.isPathList⟩, ⟨?_, ?_, ?_⟩,
      ⟨Or.inl hS1path.head?_eq, Or.inl rfl, Or.inl hP₃path.head?_eq⟩, ⟨c12, c13, c23⟩,
      ⟨Pr₂[k]'hkL, hwS1, hwc⟩, ⟨β₁, List.mem_singleton_self β₁, hβ₁c⟩,
      ⟨α₁, (isPathFrom_ends_mem hP₃path).2, hα₁c⟩⟩
    · exact fun x hx hx2 => hβ₁nPr₂ ((List.mem_singleton.mp hx2) ▸ hS1sub x hx)
    · intro x hx hx2
      rcases hP₃mem x hx2 with hxP | rfl
      · exact hFK x (hPF x hxP) (hKB x (hS1sub x hx))
      · exact hα₁nPr₂ (hS1sub x hx)
    · intro x hx hx2
      rw [List.mem_singleton] at hx; subst hx
      rcases hP₃mem x hx2 with hxP | rfl
      · exact hFK x (hPF x hxP) (hN₂K hβ₁N)
      · exact hβ₁α₁ rfl
  have hconc := short_paths_of_set_linked_onto_triangle G hG Y hYanti n₂ β₁ p₂
    (Pr₂[k]'hkL) β₁ α₁ ((Pr₂.drop 0).take (k - 0 + 1)) [β₁] (P.reverse ++ [α₁])
    hlink hS1path ⟨isPathList_singleton G β₁, rfl, rfl⟩ hP₃path hu₁ hu₂ hu₃
  have hPlen : 2 ≤ P.length := by
    by_contra hc
    have h1 : P.length = 1 := by have := path_length_pos hP.isPathList; omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    rw [ha] at hP
    exact hp₁₂ ((by simpa using hP.head?_eq : a = p₁).symm.trans (by simpa using hP.getLast?_eq))
  have hA : pathLength ((Pr₂.drop 0).take (k - 0 + 1)) = k := by
    simp only [pathLength, length_slice Pr₂ (Nat.zero_le k) hkL]; omega
  have hC : 2 ≤ pathLength (P.reverse ++ [α₁]) := by
    simp only [pathLength, List.length_append, List.length_reverse, List.length_singleton]; omega
  have hB : pathLength ([β₁] : List V) = 0 := rfl
  rcases hconc with (⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩) |
    (⟨q1, q2, q3, -⟩ | ⟨q1, q2, q3, -⟩ | ⟨q1, q2, q3, -⟩) <;> omega

/-- Extract a prism through the reversed branch `B.reverse` with top triangle `![β₁, n₂, r₂]` and
record how its second path `Pr₂` meets the two end cliques and the other prism vertices. -/
private theorem reversed_branch_prism_facts {V U W : Type*} [Finite V] [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W}
    {K : Set V} {φ : H.lineGraph ≃g G.induce K} (happ : IsAppearance G J H K)
    {B : List W} {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B) (hc₂b : c₂ ∈ branchVertices H)
    {Rset : Set V} (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    {r₁ r₂ n₂ : V} (hr₁ : vertexStar G H K φ c₁ ∩ Rset = {r₁})
    (hr₂ : vertexStar G H K φ c₂ ∩ Rset = {r₂}) (hr₁N : r₁ ∈ vertexStar G H K φ c₁)
    (hr₂N : r₂ ∈ vertexStar G H K φ c₂) (hn₂N : n₂ ∈ vertexStar G H K φ c₂) (hn₂rne : n₂ ≠ r₂) :
    ∃ (β₁ α₁ α₂ : V) (Pr₁ Pr₂ Pr₃ : List V),
      β₁ ∈ vertexStar G H K φ c₂ ∧ β₁ ≠ r₂ ∧ β₁ ≠ n₂ ∧ α₁ ∈ vertexStar G H K φ c₁ ∧ α₂ ∈ vertexStar
          G H K φ c₁ ∧
      Even (pathLength Pr₂) ∧ 2 ≤ pathLength Pr₁ ∧ 2 ≤ pathLength Pr₂ ∧ (∀ v ∈ Pr₂, v ∈ K) ∧
      IsPathFrom G Pr₁ β₁ α₁ ∧ IsPathFrom G Pr₂ n₂ α₂ ∧ IsPathFrom G Pr₃ r₂ r₁ ∧
      (∀ u ∈ Pr₁, ∀ v ∈ Pr₂, G.Adj u v ↔ (u = β₁ ∧ v = n₂) ∨ (u = α₁ ∧ v = α₂)) ∧
      (∀ u ∈ Pr₂, ∀ v ∈ Pr₃, G.Adj u v ↔ (u = n₂ ∧ v = r₂) ∨ (u = α₂ ∧ v = r₁)) ∧
      α₁ ≠ α₂ ∧ α₁ ≠ r₁ ∧ α₂ ≠ r₁ ∧ β₁ ≠ α₁ ∧ r₂ ≠ r₁ ∧
      (∀ u ∈ Pr₂, u ∈ vertexStar G H K φ c₁ → u = α₂) ∧
      (∀ u ∈ Pr₂, u ∈ vertexStar G H K φ c₂ → u = n₂) ∧
      r₁ ∉ Pr₂ ∧ r₂ ∉ Pr₂ ∧ (∀ v ∈ Pr₂, G.Adj α₁ v ↔ v = α₂) ∧ ¬ G.Adj α₂ r₂ := by
  classical
  have hbranchR : IsBranch H B.reverse := isBranch_list_reverse hbranch
  have hfromR : IsTrackFrom H B.reverse c₂ c₁ := isTrackFrom_reverse hfrom
  have htlR : trackLength B.reverse = trackLength B := by simp [trackLength]
  obtain ⟨ρ₂, ρ₁, hρ₂N, hρ₁N, hρ₂R, hρ₁R, hmain⟩ :=
    exists_prism_through_branch G J hJ H K φ happ B.reverse c₂ c₁ hbranchR hfromR
      (htlR.symm ▸ hodd) (htlR.symm ▸ hlen)
  have hrungRset : ∀ x ∈ trackRung φ B.reverse hfromR.isTrackList, x ∈ Rset := by
    intro x hx
    obtain ⟨e, he, heB, rfl⟩ := (mem_trackRung_iff φ hfromR.isTrackList).mp hx
    exact hRset.symm ▸ ⟨e, he, by rwa [trackEdges_reverse] at heB, rfl⟩
  have hρ₂eq : ρ₂ = r₂ := by
    have hm : ρ₂ ∈ vertexStar G H K φ c₂ ∩ Rset := ⟨hρ₂N, hrungRset ρ₂ hρ₂R⟩
    rwa [hr₂] at hm
  have hρ₁eq : ρ₁ = r₁ := by
    have hm : ρ₁ ∈ vertexStar G H K φ c₁ ∩ Rset := ⟨hρ₁N, hrungRset ρ₁ hρ₁R⟩
    rwa [hr₁] at hm
  rw [hρ₂eq, hρ₁eq] at hmain
  have hN₂card : 3 ≤ (vertexStar G H K φ c₂).ncard := three_le_nset_ncard G H K φ c₂ hc₂b
  obtain ⟨β₁, hβ₁⟩ : (vertexStar G H K φ c₂ \ ({r₂, n₂} : Set V)).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro hsub
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair := Set.ncard_pair hn₂rne.symm
    omega
  have hβ₁N : β₁ ∈ vertexStar G H K φ c₂ := hβ₁.1
  have hβ₁r : β₁ ≠ r₂ := fun h => hβ₁.2 (Or.inl h)
  have hβ₁n : β₁ ≠ n₂ := fun h => hβ₁.2 (Or.inr h)
  obtain ⟨α₁, α₂, Pr₁, Pr₂, Pr₃, hα₁N, hα₂N, ⟨-, htriB, hAB, hpath1, hpath2, hpath3, e12, -, e23⟩,
    -, hevB, -, hlA, hlB, -, -, hKB, -⟩ := hmain β₁ n₂ hβ₁N hn₂N hβ₁r hn₂rne hβ₁n
  have hp1 : IsPathFrom G Pr₁ β₁ α₁ := by simpa using hpath1
  have hp2 : IsPathFrom G Pr₂ n₂ α₂ := by simpa using hpath2
  have hp3 : IsPathFrom G Pr₃ r₂ r₁ := by simpa using hpath3
  have E12 : ∀ u ∈ Pr₁, ∀ v ∈ Pr₂, G.Adj u v ↔ (u = β₁ ∧ v = n₂) ∨ (u = α₁ ∧ v = α₂) := by
    simpa using e12
  have E23 : ∀ u ∈ Pr₂, ∀ v ∈ Pr₃, G.Adj u v ↔ (u = n₂ ∧ v = r₂) ∨ (u = α₂ ∧ v = r₁) := by
    simpa using e23
  have hα₁α₂ : α₁ ≠ α₂ := (by simpa using htriB 0 1 (by decide) : G.Adj α₁ α₂).ne
  have hα₁r₁ : α₁ ≠ r₁ := (by simpa using htriB 0 2 (by decide) : G.Adj α₁ r₁).ne
  have hα₂r₁ : α₂ ≠ r₁ := (by simpa using htriB 1 2 (by decide) : G.Adj α₂ r₁).ne
  have hβ₁α₁ : β₁ ≠ α₁ := by simpa using hAB 0 0
  have hn₂α₁ : n₂ ≠ α₁ := by simpa using hAB 1 0
  have hn₂α₂ : n₂ ≠ α₂ := by simpa using hAB 1 1
  have hr₂r₁ : r₂ ≠ r₁ := by simpa using hAB 2 2
  have hβ₁α₂ : β₁ ≠ α₂ := by simpa using hAB 0 1
  have hβ₁mem : β₁ ∈ Pr₁ := (isPathFrom_ends_mem hp1).1
  have hα₁mem : α₁ ∈ Pr₁ := (isPathFrom_ends_mem hp1).2
  have hPr₁len : 2 ≤ Pr₁.length := by have := hlA; simp only [pathLength] at this; omega
  have hPr₂N₁ : ∀ u ∈ Pr₂, u ∈ vertexStar G H K φ c₁ → u = α₂ := by
    intro u hu huN
    by_cases hcase : u = α₁
    · subst hcase
      obtain ⟨y, hy, hadj⟩ := exists_adj_mem_of_mem hp1.isPathList hPr₁len hα₁mem
      rcases (E12 y hy u hu).mp hadj.symm with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h.symm hn₂α₁
      · exact absurd h hα₁α₂
    · rcases (E12 α₁ hα₁mem u hu).mp
          (nset_clique G H K φ c₁ α₁ hα₁N u huN (fun h => hcase h.symm)) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h.symm hβ₁α₁
      · exact h
  have hPr₂N₂ : ∀ u ∈ Pr₂, u ∈ vertexStar G H K φ c₂ → u = n₂ := by
    intro u hu huN
    by_cases hcase : u = β₁
    · subst hcase
      obtain ⟨y, hy, hadj⟩ := exists_adj_mem_of_mem hp1.isPathList hPr₁len hβ₁mem
      rcases (E12 y hy u hu).mp hadj.symm with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hβ₁n
      · exact absurd h hβ₁α₂
    · rcases (E12 β₁ hβ₁mem u hu).mp
          (nset_clique G H K φ c₂ β₁ hβ₁N u huN (fun h => hcase h.symm)) with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hβ₁α₁
  have hα₁adj : ∀ v ∈ Pr₂, G.Adj α₁ v ↔ v = α₂ := fun v hv => by
    rw [E12 α₁ hα₁mem v hv]
    exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => absurd h1 hβ₁α₁.symm) (fun ⟨_, h2⟩ => h2),
      fun h => Or.inr ⟨rfl, h⟩⟩
  have hα₂r₂adj : ¬ G.Adj α₂ r₂ := fun hadj => by
    rcases (E23 α₂ (isPathFrom_ends_mem hp2).2 r₂ (isPathFrom_ends_mem hp3).1).mp hadj with
      ⟨h, -⟩ | ⟨-, h⟩
    · exact hn₂α₂ h.symm
    · exact hr₂r₁ h
  exact ⟨β₁, α₁, α₂, Pr₁, Pr₂, Pr₃, hβ₁N, hβ₁r, hβ₁n, hα₁N, hα₂N, hevB, hlA, hlB, hKB, hp1, hp2,
    hp3, E12, E23, hα₁α₂, hα₁r₁, hα₂r₁, hβ₁α₁, hr₂r₁, hPr₂N₁, hPr₂N₂,
    fun h => hα₂r₁ (hPr₂N₁ r₁ h hr₁N).symm, fun h => hn₂rne (hPr₂N₂ r₂ h hr₂N).symm, hα₁adj,
    hα₂r₂adj⟩

/-- If every vertex of the end clique at `c₁` other than `r₁` is in `X`, then every vertex of the
end clique at `c₂` other than `r₂` is in `X`. -/
theorem secondClique_diff_subset_of_firstClique_diff_subset {V U W : Type*} [Finite V] [Finite U]
    [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    (X Rset F : Set V)
    (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hFX : ∀ x ∈ F, x ∉ X) (hFK : ∀ x ∈ F, x ∉ K)
    (r₁ r₂ p₁ p₂ : V) (P : List V)
    (hP : IsPathFrom G P p₁ p₂) (hPF : ∀ x ∈ P, x ∈ F) (hp₁₂ : p₁ ≠ p₂)
    (hr₁ : vertexStar G H K φ c₁ ∩ Rset = {r₁}) (hr₂ : vertexStar G H K φ c₂ ∩ Rset = {r₂})
    (h₁ : ∀ x ∈ vertexStar G H K φ c₁ \ {r₁}, G.Adj p₁ x)
    (h₂ : ∀ x ∈ vertexStar G H K φ c₂ \ {r₂}, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ vertexStar G H K φ c₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ vertexStar G H K φ c₂ \ {r₂}) ∨
      (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂))
    (hN₁X : vertexStar G H K φ c₁ \ {r₁} ⊆ X) :
    vertexStar G H K φ c₂ \ {r₂} ⊆ X := by
  classical
  set N₁ := vertexStar G H K φ c₁ with hN₁def
  set N₂ := vertexStar G H K φ c₂ with hN₂def
  obtain ⟨hcne, -, hc₂b, hcnadj⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂ hbranch hfrom (by omega)
  have hdisj12 : ∀ x, x ∈ N₁ → x ∉ N₂ := nset_disjoint G K φ hcne hcnadj
  have hN₁K : N₁ ⊆ K := nset_subset_K G H K φ c₁
  have hN₂K : N₂ ⊆ K := nset_subset_K G H K φ c₂
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy =>
    dominant_not_mem_appearance G J hJ H K φ happ B c₁ c₂ hbranch hfrom hlen y (hYdom y hy)
  have hsub2 : (N₂ \ X).Subsingleton := by
    rw [hX]
    exact (endCliques_not_complete_subsingleton G hG J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd
      hlen Y hYanti hYdom).2
  have hr₂N : r₂ ∈ N₂ := by
    have hm : r₂ ∈ N₂ ∩ Rset := by rw [hr₂]; rfl
    exact hm.1
  have hr₁N : r₁ ∈ N₁ := by
    have hm : r₁ ∈ N₁ ∩ Rset := by rw [hr₁]; rfl
    exact hm.1
  rintro n₂ ⟨hn₂N, hn₂r⟩
  by_contra hn₂X
  have hn₂rne : n₂ ≠ r₂ := hn₂r
  have hr₂X : r₂ ∈ X := by by_contra hc; exact hn₂rne (hsub2 ⟨hn₂N, hn₂X⟩ ⟨hr₂N, hc⟩)
  have huniq : ∀ z ∈ N₂, z ∉ X → z = n₂ := fun z hz hzX => hsub2 ⟨hz, hzX⟩ ⟨hn₂N, hn₂X⟩
  obtain ⟨β₁, α₁, α₂, Pr₁, Pr₂, Pr₃, hβ₁N, hβ₁r, hβ₁n, hα₁N, hα₂N, hevB, hlA, hlB, hKB, hp1, hp2,
    hp3, E12, E23, hα₁α₂, hα₁r₁, hα₂r₁, hβ₁α₁, hr₂r₁, hPr₂N₁, hPr₂N₂, hr₁nPr₂, hr₂nPr₂, hα₁adj,
    hα₂r₂adj⟩ :=
    reversed_branch_prism_facts hJ happ hbranch hfrom hodd hlen hc₂b hRset hr₁ hr₂ hr₁N hr₂N
      hn₂N hn₂rne
  have hPr₁len : 2 ≤ Pr₁.length := by have := hlA; simp only [pathLength] at this; omega
  have hα₁X : α₁ ∈ X := hN₁X ⟨hα₁N, hα₁r₁⟩
  have hα₂X : α₂ ∈ X := hN₁X ⟨hα₂N, hα₂r₁⟩
  have hβ₁X : β₁ ∈ X := by by_contra hc; exact hβ₁n (huniq β₁ hβ₁N hc)
  have hLpos : 0 < Pr₂.length := path_length_pos hp2.isPathList
  have hzero : Pr₂[0]'hLpos = n₂ := getElem_zero_of_head? hp2.head?_eq hLpos
  have hlast : Pr₂[Pr₂.length - 1]'(by omega) = α₂ := getElem_last_of_getLast? hp2.getLast?_eq hLpos
  have hLen3 : 3 ≤ Pr₂.length := by have := hlB; simp only [pathLength] at this; omega
  have hexdec : ∃ i, ∃ h : i < Pr₂.length, Pr₂[i]'h ∈ X :=
    ⟨Pr₂.length - 1, by omega, by rw [hlast]; exact hα₂X⟩
  obtain ⟨k, ⟨hkL, hkX⟩, hkmin⟩ :
      ∃ k, (∃ h : k < Pr₂.length, Pr₂[k]'h ∈ X) ∧
        ∀ i, i < k → ¬ ∃ h : i < Pr₂.length, Pr₂[i]'h ∈ X :=
    ⟨Nat.find hexdec, Nat.find_spec hexdec, fun i hi => Nat.find_min hexdec hi⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (hzero ▸ hkX) hn₂X
    · exact hk
  have hQmem : ∀ w ∈ Pr₂.reverse ++ [r₂], w ∈ K := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact hKB w (List.mem_reverse.mp h)
    · rw [List.mem_singleton] at h; exact h ▸ hN₂K hr₂N
  rcases eq_or_lt_of_le (by omega : k ≤ Pr₂.length - 1) with hkcase | hkcase
  · exact false_of_first_hit_at_end hG hYanti hX hYK hr₂X hLen3 hevB hp2 E23 hr₂r₁
      (isPathFrom_ends_mem hp3).1 hr₂nPr₂ hα₁adj hα₁X hα₂X hlast hkmin hQmem hα₂r₂adj hkcase
  · exact false_of_first_hit_before_end hG hYanti hX hFX hFK hP hPF hp₁₂ h₁ h₂ hno hdisj12 hN₁K
      hN₂K hr₂N hr₁N hn₂N hn₂r hβ₁N hβ₁r hβ₁n hPr₁len hLpos hα₁N hlA hKB hp1 hp2 E12 hα₁α₂ hα₁r₁
      hβ₁α₁ (isPathFrom_ends_mem hp1).1 hPr₂N₁ hPr₂N₂ hr₁nPr₂ hr₂nPr₂ hα₁adj hα₁X hβ₁X hzero hlast
      hkmin hkL hkX hk0 hkcase

end PaperLib.PerfectGraph
