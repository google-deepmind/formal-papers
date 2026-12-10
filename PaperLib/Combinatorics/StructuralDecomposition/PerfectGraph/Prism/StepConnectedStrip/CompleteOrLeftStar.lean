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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AttachedPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Complete to the right side or a left star

Let a vertex outside a step-connected strip have a neighbour in the strip and miss `b₀`. If it has
paths to both ends of a banister whose interiors miss the strip, then it is complete to `B` or it is
a left star.

## Main results

* `vertexComplete_B_or_isLeftStar_of_paths`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Helpers

variable {V : Type*}

/-- A nonempty bounded predicate on `ℕ` has a least witness. -/
private theorem exists_least {Q : ℕ → Prop} (n : ℕ) (h : ∃ k, k < n ∧ Q k) :
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < k → ¬ Q m := by
  classical
  obtain ⟨k, hk, hQk⟩ := h
  have hex : ∃ m, Q m := ⟨k, hQk⟩
  exact ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hQk) hk, Nat.find_spec hex,
    fun m hm => Nat.find_min hex hm⟩

/-- Membership in `p.take k` characterized by index. -/
private theorem mem_take_iff (p : List V) (k : ℕ) (x : V) :
    x ∈ p.take k ↔ ∃ (i : ℕ) (hi : i < p.length), i < k ∧ p[i]'hi = x := by
  constructor
  · intro hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take, lt_min_iff] at hj
    exact ⟨j, hj.2, hj.1, by rw [← hjx, List.getElem_take]⟩
  · rintro ⟨i, hi, hik, rfl⟩
    exact List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_take, lt_min_iff]; exact ⟨hik, hi⟩, List.getElem_take⟩

/-- Membership in `p.drop k` characterized by index. -/
private theorem mem_drop_iff (p : List V) (k : ℕ) (x : V) :
    x ∈ p.drop k ↔ ∃ (i : ℕ) (hi : i < p.length), k ≤ i ∧ p[i]'hi = x := by
  constructor
  · intro hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hj
    refine ⟨k + j, by omega, by omega, ?_⟩
    rw [← hjx, List.getElem_drop]
  · rintro ⟨i, hi, hki, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
    exact List.mem_iff_getElem.mpr
      ⟨j, by rw [List.length_drop]; omega, by rw [List.getElem_drop]⟩

/-- Every vertex of a rung of the strip `(A, C, B)` lies in `A ∪ B ∪ C`. -/
private theorem rung_mem_ABC {G : SimpleGraph V} {A C B : Set V} {a b : V} {p : List V}
    (h : IsRungOfStrip G A C B a p b) : ∀ w ∈ p, w ∈ A ∪ B ∪ C := by
  intro w hw
  by_cases hwa : w = a
  · exact Or.inl (Or.inl (hwa ▸ h.left_mem))
  by_cases hwb : w = b
  · exact Or.inl (Or.inr (hwb ▸ h.right_mem))
  · exact Or.inr (h.interior_mem w
      ((mem_interior_iff_of_pathFrom h.isPathFrom).mpr ⟨hw, hwa, hwb⟩))

/-- The only edges between a banister `a₀-R₀-b₀` and a rung `a-R-b` are `a₀a` and `b₀b`. -/
private theorem banister_rung_edges {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a b : V}
    {R₀ R : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr : IsRungOfStrip G A C B a R b) :
    ∀ u ∈ R₀, ∀ w ∈ R, (G.Adj u w ↔ (u = a₀ ∧ w = a) ∨ (u = b₀ ∧ w = b)) := by
  obtain ⟨hR₀path, -, hLS, hRS, hR₀int⟩ := hban
  intro u hu w hw
  constructor
  · intro hadj
    have hwS : w ∈ A ∪ B ∪ C := rung_mem_ABC hr w hw
    by_cases hua : u = a₀
    · subst hua
      refine Or.inl ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact hr.eq_left w hw hwA
      · exact absurd hadj (hLS.anticomplete w (Or.inl hwB))
      · exact absurd hadj (hLS.anticomplete w (Or.inr hwC))
    by_cases hub : u = b₀
    · subst hub
      refine Or.inr ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact absurd hadj (hRS.anticomplete w (Or.inl hwA))
      · exact hr.eq_right w hw hwB
      · exact absurd hadj (hRS.anticomplete w (Or.inr hwC))
    · exact absurd hadj (hR₀int
        ((mem_interior_iff_of_pathFrom hR₀path).mpr ⟨hu, hua, hub⟩) hwS)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hLS.complete w hr.left_mem
    · exact hRS.complete w hr.right_mem

/-- If every neighbour of `w` among `x, y, z` equals `c`, then `w` has at most one neighbour
in `{x, y, z}`, so it does not saturate a triangle. -/
private theorem not_two_le_ncard {G : SimpleGraph V} {x y z c w : V}
    (hx : G.Adj w x → x = c) (hy : G.Adj w y → y = c) (hz : G.Adj w z → z = c) :
    ¬ (2 ≤ (({x, y, z} : Set V) ∩ G.neighborSet w).ncard) := by
  have hsub : ({x, y, z} : Set V) ∩ G.neighborSet w ⊆ ({c} : Set V) := by
    rintro t ⟨ht1, ht2⟩
    have ht2' : G.Adj w t := ht2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ⊢
    rcases ht1 with rfl | rfl | rfl
    · exact hx ht2'
    · exact hy ht2'
    · exact hz ht2'
  intro hle
  have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at hcard
  omega

/-- A banister and a step of a strip with disjoint `A` and `B` form a prism. -/
private theorem formPrism_of_banister_step {G : SimpleGraph V} {A C B : Set V}
    (hdAB : Disjoint A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ := by
  obtain ⟨hR₀path, -, hLS, hRS, -⟩ := id hban
  obtain ⟨hr₁, hr₂, -, hcross12⟩ := hstep
  have ha₁A : a₁ ∈ A := hr₁.left_mem
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have ha₂A : a₂ ∈ A := hr₂.left_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have hAdj_a0a1 : G.Adj a₀ a₁ := hLS.complete a₁ ha₁A
  have hAdj_a0a2 : G.Adj a₀ a₂ := hLS.complete a₂ ha₂A
  have hAdj_a1a2 : G.Adj a₁ a₂ :=
    (hcross12 a₁ (isPathFrom_ends_mem hr₁.isPathFrom).1
      a₂ (isPathFrom_ends_mem hr₂.isPathFrom).1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hAdj_b0b1 : G.Adj b₀ b₁ := hRS.complete b₁ hb₁B
  have hAdj_b0b2 : G.Adj b₀ b₂ := hRS.complete b₂ hb₂B
  have hAdj_b1b2 : G.Adj b₁ b₂ :=
    (hcross12 b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2
      b₂ (isPathFrom_ends_mem hr₂.isPathFrom).2).mpr (Or.inr ⟨rfl, rfl⟩)
  have hne_AB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hc =>
    Set.disjoint_left.mp hdAB hx (hc ▸ hy)
  have hne_a0B : ∀ y ∈ B, a₀ ≠ y := fun y hy hc => hLS.notMem (hc ▸ Or.inl (Or.inr hy))
  have hne_Ab0 : ∀ x ∈ A, x ≠ b₀ := fun x hx hc => hRS.notMem (hc ▸ Or.inl (Or.inl hx))
  have hne_a0b0 : a₀ ≠ b₀ := fun hc => hRS.anticomplete a₁ (Or.inl ha₁A) (hc ▸ hAdj_a0a1)
  exact formPrism_of_data hAdj_a0a1 hAdj_a0a2 hAdj_a1a2 hAdj_b0b1 hAdj_b0b2 hAdj_b1b2
    hne_a0b0 (hne_a0B b₁ hb₁B) (hne_a0B b₂ hb₂B)
    (hne_Ab0 a₁ ha₁A) (hne_AB a₁ ha₁A b₁ hb₁B) (hne_AB a₁ ha₁A b₂ hb₂B)
    (hne_Ab0 a₂ ha₂A) (hne_AB a₂ ha₂A b₁ hb₁B) (hne_AB a₂ ha₂A b₂ hb₂B)
    hR₀path hr₁.isPathFrom hr₂.isPathFrom
    (banister_rung_edges hban hr₁) (banister_rung_edges hban hr₂) hcross12

/-- The prefix of `P` before its first intersection with `R₀` is a connected set disjoint from
`K = R₀ ∪ R₁ ∪ R₂`, with nonlocal attachments and no major vertex. -/
private theorem prefix_before_banister_nonlocal_nonmajor {G : SimpleGraph V} {A C B : Set V}
    (hdAB : Disjoint A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {v : V} (hvR₀ : v ∉ R₀) (hvb₀ : ¬ G.Adj v b₀) (hvb₁ : G.Adj v b₁) (hvb₂ : ¬ G.Adj v b₂)
    {P : List V} (hP : IsPathFrom G P v a₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V))
    (hPint : G.IsAntiCompleteBetween {w : V | w ∈ interior P} (A ∪ B ∪ C)) :
    let K : Set V := {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₂}
    ∃ F : Set V, F ⊆ Kᶜ ∧ ConnectedSet G F ∧
      (∀ x ∈ F, x ≠ v → VertexAnticomplete G x (A ∪ B ∪ C)) ∧
      ¬ LocalForPrism ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ (attachments G F K) ∧
      (∀ x ∈ F, ¬ MajorForPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] x) := by
  classical
  obtain ⟨hR₀path, hR₀avoid, hLS, -, -⟩ := id hban
  obtain ⟨hr₁, hr₂, -, -⟩ := id hstep
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hr₁.isPathFrom).2
  have hPlen : 0 < P.length := path_length_pos hP.1
  have hP0 : ∀ h : 0 < P.length, P[0]'h = v := fun h => getElem_zero_of_head? hP.2.1 h
  have hPlast : ∀ h : P.length - 1 < P.length, P[P.length - 1]'h = a₀ := fun _ =>
    getElem_last_of_getLast? hP.2.2 hPlen
  have ha₀R₀ : a₀ ∈ R₀ := (isPathFrom_ends_mem hR₀path).1
  obtain ⟨k, hk, ⟨hkP, hkmem⟩, hkmin⟩ :=
    exists_least (Q := fun m => ∃ h : m < P.length, P[m]'h ∈ R₀) P.length
      ⟨P.length - 1, by omega, by omega, by rw [hPlast]; exact ha₀R₀⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [hP0] at hkmem; exact absurd hkmem hvR₀
    · exact h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let F : Set V := {x : V | x ∈ P.take (j + 1)}
  let K : Set V := {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₂}
  have hFnotR₀ : ∀ x ∈ P.take (j + 1), x ∉ R₀ := by
    intro x hx hc
    obtain ⟨i, hi, hik, rfl⟩ := (mem_take_iff P (j + 1) x).mp hx
    exact hkmin i hik ⟨hi, hc⟩
  have hFnotS : ∀ x ∈ P.take (j + 1), x ∉ A ∪ B ∪ C := fun x hx hc =>
    hPavoid x (List.mem_of_mem_take hx) (Or.inl hc)
  have hvF : v ∈ F := (mem_take_iff P (j + 1) v).mpr ⟨0, hPlen, by omega, hP0 hPlen⟩
  have hFanti : ∀ x ∈ F, x ≠ v → VertexAnticomplete G x (A ∪ B ∪ C) := by
    intro x hx hxv
    obtain ⟨i, hi, hik, rfl⟩ := (mem_take_iff P (j + 1) x).mp hx
    have hi0 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd (hP0 hi) hxv
      · exact h
    exact hPint (getElem_mem_interior hP.1 hi hi0 (by omega))
  have hR₁S : ∀ w ∈ R₁, w ∈ A ∪ B ∪ C := rung_mem_ABC hr₁
  have hR₂S : ∀ w ∈ R₂, w ∈ A ∪ B ∪ C := rung_mem_ABC hr₂
  have hFK : F ⊆ Kᶜ := by
    intro x hx
    rintro ((h | h) | h)
    · exact hFnotR₀ x hx h
    · exact hFnotS x hx (hR₁S x h)
    · exact hFnotS x hx (hR₂S x h)
  have hFconn : ConnectedSet G F :=
    connectedSet_setOf_mem_of_isPathList (isPathList_take hP.1 (by omega))
  have hattR₀ : P[j + 1]'hkP ∈ attachments G F K :=
    ⟨Or.inl (Or.inl hkmem), P[j]'(by omega),
      (mem_take_iff P (j + 1) _).mpr ⟨j, by omega, by omega, rfl⟩,
      (path_adj_succ hP.1 (i := j) hkP).symm⟩
  have hb₁att : b₁ ∈ attachments G F K := ⟨Or.inl (Or.inr hb₁R₁), v, hvF, hvb₁.symm⟩
  have hPjS : P[j + 1]'hkP ∉ A ∪ B ∪ C := hR₀avoid _ hkmem
  have hPjneb₀ : P[j + 1]'hkP ≠ b₀ := fun hc =>
    hPavoid _ (List.getElem_mem hkP) (Or.inr (Set.mem_singleton_iff.mpr hc))
  have hFloc : ¬ LocalForPrism ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ (attachments G F K) := by
    rintro (h | h | h | h | h)
    · exact hR₀avoid b₁ (h hb₁att) (Or.inl (Or.inr hb₁B))
    · exact hPjS (hR₁S _ (h hattR₀))
    · exact hPjS (hR₂S _ (h hattR₀))
    · have hb := h hb₁att
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with h' | h' | h'
      · exact hLS.notMem (h' ▸ Or.inl (Or.inr hb₁B))
      · exact Set.disjoint_left.mp hdAB hr₁.left_mem (h' ▸ hb₁B)
      · exact Set.disjoint_left.mp hdAB hr₂.left_mem (h' ▸ hb₁B)
    · have hb := h hattR₀
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with h' | h' | h'
      · exact hPjneb₀ h'
      · exact hPjS (h' ▸ Or.inl (Or.inr hb₁B))
      · exact hPjS (h' ▸ Or.inl (Or.inr hb₂B))
  have hFmaj : ∀ x ∈ F, ¬ MajorForPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] x := by
    intro x hx hmaj
    have h2 := hmaj.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h2
    by_cases hxv : x = v
    · subst hxv
      exact not_two_le_ncard (x := b₀) (y := b₁) (z := b₂) (c := b₁)
        (fun h => absurd h hvb₀) (fun _ => rfl) (fun h => absurd h hvb₂) h2
    · exact not_two_le_ncard (x := b₀) (y := b₁) (z := b₂) (c := b₀)
        (fun _ => rfl)
        (fun h => absurd h (hFanti x hx hxv b₁ (Or.inl (Or.inr hb₁B))))
        (fun h => absurd h (hFanti x hx hxv b₂ (Or.inl (Or.inr hb₂B)))) h2
  exact ⟨F, hFK, hFconn, hFanti, hFloc, hFmaj⟩

/-- If `v` is adjacent to `b₁` and `a₂`, nonadjacent to `b₀` and `b₂`, and has a path `Q` to `b₀`
whose interior avoids the strip, then `v` links onto `{b₀, b₁, b₂}`, a contradiction. -/
private theorem false_of_adj_left_end_and_path_to_b₀ [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hdAB : Disjoint A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {v : V} (hvne_b₀ : v ≠ b₀) (hvb₀ : ¬ G.Adj v b₀) (hvb₁ : G.Adj v b₁)
    (hvb₂ : ¬ G.Adj v b₂) (hva₂ : G.Adj v a₂)
    {Q : List V} (hQ : IsPathFrom G Q v b₀)
    (hQavoid : ∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hQint : G.IsAntiCompleteBetween {w : V | w ∈ interior Q} (A ∪ B ∪ C)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, hRS, -⟩ := id hban
  obtain ⟨hr₁, hr₂, hdisj12, hcross12⟩ := id hstep
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hr₁.isPathFrom).2
  have ha₂R₂ : a₂ ∈ R₂ := (isPathFrom_ends_mem hr₂.isPathFrom).1
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hr₂.isPathFrom).2
  have hB1 : b₁ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₁B)
  have hR₂S : ∀ w ∈ R₂, w ∈ A ∪ B ∪ C := rung_mem_ABC hr₂
  have hne_a1b1 : a₁ ≠ b₁ := fun hc => Set.disjoint_left.mp hdAB hr₁.left_mem (hc ▸ hb₁B)
  have hAdj_b0b1 : G.Adj b₀ b₁ := hRS.complete b₁ hb₁B
  have hAdj_b0b2 : G.Adj b₀ b₂ := hRS.complete b₂ hb₂B
  have hAdj_b1b2 : G.Adj b₁ b₂ := (hcross12 b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩)
  have hQlen0 : 0 < Q.length := path_length_pos hQ.1
  have hQ0 : ∀ h : 0 < Q.length, Q[0]'h = v := fun h => getElem_zero_of_head? hQ.2.1 h
  have hQlast : ∀ h : Q.length - 1 < Q.length, Q[Q.length - 1]'h = b₀ := fun _ =>
    getElem_last_of_getLast? hQ.2.2 hQlen0
  have hQlen2 : 2 ≤ Q.length := by
    by_contra hcon
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (by omega : Q.length = 1)
    have hQ' := hQ
    rw [hc] at hQ'
    exact hvne_b₀ ((Option.some_injective _ hQ'.2.1).symm.trans (Option.some_injective _ hQ'.2.2))
  have hp₁path : IsPathList G (Q.drop 1) := isPathList_drop hQ.1 (by omega)
  have hp₁last : (Q.drop 1).getLast? = some b₀ := by
    rw [List.getLast?_drop, ite_eq_right (by omega)]
    exact hQ.2.2
  have hp₁anti : ∀ x ∈ Q.drop 1, ∀ y ∈ A ∪ B ∪ C, x ≠ b₀ → ¬ G.Adj x y := by
    intro x hx y hy hxb
    obtain ⟨i, hi, h1i, rfl⟩ := (mem_drop_iff Q 1 x).mp hx
    by_cases hlast : i + 2 ≤ Q.length
    · exact hQint (getElem_mem_interior hQ.1 hi h1i hlast) hy
    · have hie : i = Q.length - 1 := by omega
      subst hie
      exact absurd (hQlast hi) hxb
  have hlink : VertexLinkedOntoTriangle G v b₀ b₁ b₂ (Q.drop 1) [b₁] R₂ := by
    refine ⟨⟨hp₁path, isPathList_singleton G b₁, hr₂.isPathFrom.1⟩,
      ⟨?_, ?_, ?_⟩, ⟨Or.inr hp₁last, Or.inl rfl, Or.inr hr₂.isPathFrom.2.2⟩, ⟨?_, ?_, ?_⟩,
      ⟨?_, ⟨b₁, List.mem_singleton_self b₁, hvb₁⟩, ⟨a₂, ha₂R₂, hva₂⟩⟩⟩
    · intro x hx hc
      rw [List.mem_singleton] at hc
      subst hc
      exact hQavoid x (List.mem_of_mem_drop hx) (Or.inl hB1)
    · intro x hx hc
      exact hQavoid x (List.mem_of_mem_drop hx) (Or.inl (hR₂S x hc))
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hdisj12 x hb₁R₁
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      constructor
      · intro hadj
        refine ⟨?_, rfl⟩
        by_contra hxb
        exact hp₁anti x hx y hB1 hxb hadj
      · rintro ⟨rfl, -⟩
        exact hAdj_b0b1
    · intro x hx y hy
      constructor
      · intro hadj
        have hxb : x = b₀ := by
          by_contra hxb
          exact hp₁anti x hx y (hR₂S y hy) hxb hadj
        subst hxb
        refine ⟨rfl, ?_⟩
        rcases hR₂S y hy with (hyA | hyB) | hyC
        · exact absurd hadj (hRS.anticomplete y (Or.inl hyA))
        · exact hr₂.eq_right y hy hyB
        · exact absurd hadj (hRS.anticomplete y (Or.inr hyC))
      · rintro ⟨rfl, rfl⟩
        exact hAdj_b0b2
    · intro x hx y hy
      rw [List.mem_singleton] at hx
      subst hx
      constructor
      · intro hadj
        rcases (hcross12 x hb₁R₁ y hy).mp hadj with ⟨he, -⟩ | ⟨-, he⟩
        · exact absurd he.symm hne_a1b1
        · exact ⟨rfl, he⟩
      · rintro ⟨-, rfl⟩
        exact hAdj_b1b2
    · refine ⟨Q[1]'(by omega), (mem_drop_iff Q 1 _).mpr ⟨1, by omega, le_refl 1, rfl⟩, ?_⟩
      have hadj := path_adj_succ hQ.1 (i := 0) (by omega)
      rw [hQ0] at hadj
      exact hadj
  rcases adj_two_of_linked_onto_triangle G hG v b₀ b₁ b₂
    ⟨Q.drop 1, [b₁], R₂, hlink⟩ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact hvb₀ h
  · exact hvb₀ h
  · exact hvb₂ h

/-- In the fourth prism-path outcome when `a'` permutes `{a₀, a₁, a₂}`, `v` must be adjacent to
`a₂`. -/
private theorem adj_a₂_of_case4_same_side {G : SimpleGraph V} {A C B : Set V}
    (hdAB : Disjoint A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {v : V} (hvb₁ : G.Adj v b₁)
    {f : List V} {f₁ fn : V} (hf₁mem : f₁ ∈ f) (hf₁v : f₁ = v)
    {a' : Fin 3 → V} {R' : Fin 3 → List V} {σ : Equiv.Perm (Fin 3)}
    (hR'eq : R' = fun i => ![R₀, R₁, R₂] (σ i))
    (hA'eq : a' = fun i => ![a₀, a₁, a₂] (σ i))
    (hfa0 : G.Adj f₁ (a' 0)) (hfa1 : G.Adj f₁ (a' 1))
    (hno : ∀ x ∈ f, ∀ y ∈ ({x : V | x ∈ R₀} ∪ {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₂}),
      y ≠ a' 2 → G.Adj x y → (x = f₁ ∧ (y = a' 0 ∨ y = a' 1)) ∨ (x = fn ∧ y ∈ R' 2)) :
    G.Adj v a₂ := by
  obtain ⟨-, hR₀avoid, hLS, -, -⟩ := id hban
  obtain ⟨hr₁, hr₂, hdisj12, -⟩ := id hstep
  have ha₁A : a₁ ∈ A := hr₁.left_mem
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have ha₂A : a₂ ∈ A := hr₂.left_mem
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hr₁.isPathFrom).2
  have hB1 : b₁ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₁B)
  have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hσ01 : σ 0 ≠ σ 1 := fun hc => absurd (σ.injective hc) (by decide)
  have hcoord : ∀ i : Fin 3, (σ i = 0 → a' i = a₀) ∧ (σ i = 1 → a' i = a₁) ∧
      (σ i = 2 → a' i = a₂) := by
    intro i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hA'eq]; dsimp only; rw [h]; rfl
    · rw [hA'eq]; dsimp only; rw [h]; rfl
    · rw [hA'eq]; dsimp only; rw [h]; rfl
  have hb₁nea' : ∀ i : Fin 3, b₁ ≠ a' i := by
    intro i hc
    rcases h3 (σ i) with h | h | h
    · exact hLS.notMem ((hc.trans ((hcoord i).1 h)) ▸ hB1)
    · exact Set.disjoint_left.mp hdAB ha₁A ((hc.trans ((hcoord i).2.1 h)) ▸ hb₁B)
    · exact Set.disjoint_left.mp hdAB ha₂A ((hc.trans ((hcoord i).2.2 h)) ▸ hb₁B)
  have hb₁R'2 : b₁ ∈ R' 2 := by
    rcases hno f₁ hf₁mem b₁ (Or.inl (Or.inr hb₁R₁)) (hb₁nea' 2)
        (hf₁v.symm ▸ hvb₁) with ⟨-, hb⟩ | ⟨-, hb⟩
    · exact absurd hb (by rintro (h | h); exacts [hb₁nea' 0 h, hb₁nea' 1 h])
    · exact hb
  have hσ2 : σ 2 = 1 := by
    rcases h3 (σ 2) with h | h | h
    · rw [hR'eq] at hb₁R'2; dsimp only at hb₁R'2; rw [h] at hb₁R'2
      exact absurd hb₁R'2 (fun hc => hR₀avoid b₁ hc hB1)
    · exact h
    · rw [hR'eq] at hb₁R'2; dsimp only at hb₁R'2; rw [h] at hb₁R'2
      exact absurd hb₁R'2 (hdisj12 b₁ hb₁R₁)
  have hσ0 : σ 0 = 0 ∨ σ 0 = 2 := by
    rcases h3 (σ 0) with h | h | h
    · exact Or.inl h
    · exact absurd (σ.injective (h.trans hσ2.symm)) (by decide)
    · exact Or.inr h
  have hσ1 : σ 1 = 0 ∨ σ 1 = 2 := by
    rcases h3 (σ 1) with h | h | h
    · exact Or.inl h
    · exact absurd (σ.injective (h.trans hσ2.symm)) (by decide)
    · exact Or.inr h
  rcases hσ0 with h0 | h0
  · have h1' : σ 1 = 2 := hσ1.resolve_left (fun h => hσ01 (h0.trans h.symm))
    rw [← hf₁v, ← (hcoord 1).2.2 h1']
    exact hfa1
  · rw [← hf₁v, ← (hcoord 0).2.2 h0]
    exact hfa0

/-- No vertex outside the strip with paths to `a₀` and `b₀` can miss `b₀` while seeing one right
end `b₁` of a step and missing the other right end `b₂`. -/
private theorem false_of_mixed_B_step [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    {A C B : Set V} (hdAB : Disjoint A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {v : V} (hvne_b₀ : v ≠ b₀) (hvR₀ : v ∉ R₀)
    (hvb₀ : ¬ G.Adj v b₀) (hvb₁ : G.Adj v b₁) (hvb₂ : ¬ G.Adj v b₂)
    {P Q : List V} (hP : IsPathFrom G P v a₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V))
    (hQ : IsPathFrom G Q v b₀)
    (hQavoid : ∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPQint : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior P} ∪ {w : V | w ∈ interior Q}) (A ∪ B ∪ C)) : False := by
  have := Fintype.ofFinite V
  classical
  have hprism : FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ :=
    formPrism_of_banister_step hdAB hban hstep
  let K : Set V := {x : V | x ∈ R₀} ∪ {x : V | x ∈ R₁} ∪ {x : V | x ∈ R₂}
  obtain ⟨F, hFK, hFconn, hFanti, hFloc, hFmaj⟩ :=
    prefix_before_banister_nonlocal_nonmajor hdAB hban hstep hvR₀ hvb₀ hvb₁ hvb₂ hP hPavoid
      (fun w hw => hPQint (Or.inl hw))
  obtain ⟨f, f₁, fn, hfpath, hfF, -, a', b', R', σ, hR'eq, hab', hcase⟩ :=
    exists_prismPathOutcome_of_nonlocal G hG ![a₀, a₁, a₂] ![b₀, b₁, b₂]
      ![R₀, R₁, R₂] K F hprism rfl hFK hFconn hFloc hFmaj
  have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hcoord : ∀ (c : Fin 3 → V) (x₀ x₁ x₂ : V), (c = fun i => ![x₀, x₁, x₂] (σ i)) →
      ∀ i : Fin 3, (σ i = 0 → c i = x₀) ∧ (σ i = 1 → c i = x₁) ∧ (σ i = 2 → c i = x₂) := by
    intro c x₀ x₁ x₂ hc i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hc]; dsimp only; rw [h]; rfl
    · rw [hc]; dsimp only; rw [h]; rfl
    · rw [hc]; dsimp only; rw [h]; rfl
  have hσ01 : σ 0 ≠ σ 1 := fun hc => absurd (σ.injective hc) (by decide)
  have hσne : σ 0 ≠ 0 ∨ σ 1 ≠ 0 := by
    by_cases h : σ 0 = 0
    · exact Or.inr (fun hc => hσ01 (h.trans hc.symm))
    · exact Or.inl h
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hfpath.2.1
  have hfnmem : fn ∈ f := List.mem_of_mem_getLast? hfpath.2.2
  have hf₁F : f₁ ∈ F := hfF f₁ hf₁mem
  have hfnF : fn ∈ F := hfF fn hfnmem
  have honlyv : ∀ x ∈ F, ∀ y ∈ A ∪ B ∪ C, G.Adj x y → x = v := by
    intro x hx y hy hadj
    by_contra hxv
    exact hFanti x hx hxv y hy hadj
  have hne_f : 2 ≤ f.length → f₁ ≠ fn := fun h2 =>
    isPathFrom_ends_ne hfpath (by rw [pathLength.eq_1]; omega)
  have hkey : ∀ i : Fin 3, σ i ≠ 0 → (a' i ∈ A ∪ B ∪ C) ∧ (b' i ∈ A ∪ B ∪ C) := by
    intro i hi
    rcases h3 (σ i) with h | h | h
    · exact absurd h hi
    · rcases hab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [(hcoord a' a₀ a₁ a₂ e1 i).2.1 h]; exact Or.inl (Or.inl hstep.rung₁.left_mem),
          by rw [(hcoord b' b₀ b₁ b₂ e2 i).2.1 h]; exact Or.inl (Or.inr hstep.rung₁.right_mem)⟩
      · exact ⟨by rw [(hcoord a' b₀ b₁ b₂ e1 i).2.1 h]; exact Or.inl (Or.inr hstep.rung₁.right_mem),
          by rw [(hcoord b' a₀ a₁ a₂ e2 i).2.1 h]; exact Or.inl (Or.inl hstep.rung₁.left_mem)⟩
    · rcases hab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [(hcoord a' a₀ a₁ a₂ e1 i).2.2 h]; exact Or.inl (Or.inl hstep.rung₂.left_mem),
          by rw [(hcoord b' b₀ b₁ b₂ e2 i).2.2 h]; exact Or.inl (Or.inr hstep.rung₂.right_mem)⟩
      · exact ⟨by rw [(hcoord a' b₀ b₁ b₂ e1 i).2.2 h]; exact Or.inl (Or.inr hstep.rung₂.right_mem),
          by rw [(hcoord b' a₀ a₁ a₂ e2 i).2.2 h]; exact Or.inl (Or.inl hstep.rung₂.left_mem)⟩
  rcases hcase with hc1 | hc2 | hc3 | hc4
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, happ⟩ := hc1
    exact hK4 happ
  · obtain ⟨hlen2, hfa, hfb, -⟩ := hc2
    obtain ⟨hai, hbi⟩ := hkey (σ.symm 1) (by rw [Equiv.apply_symm_apply]; decide)
    exact hne_f hlen2 ((honlyv f₁ hf₁F _ hai (hfa _)).trans (honlyv fn hfnF _ hbi (hfb _)).symm)
  · obtain ⟨hlen2, hfa0, hfa1, hfb0, hfb1, -⟩ := hc3
    rcases hσne with hne | hne
    · obtain ⟨ha, hb⟩ := hkey 0 hne
      exact hne_f hlen2 ((honlyv f₁ hf₁F _ ha hfa0).trans (honlyv fn hfnF _ hb hfb0).symm)
    · obtain ⟨ha, hb⟩ := hkey 1 hne
      exact hne_f hlen2 ((honlyv f₁ hf₁F _ ha hfa1).trans (honlyv fn hfnF _ hb hfb1).symm)
  · obtain ⟨hfa0, hfa1, -, hno⟩ := hc4
    have hf₁v : f₁ = v := by
      rcases hσne with hne | hne
      · exact honlyv f₁ hf₁F _ (hkey 0 hne).1 hfa0
      · exact honlyv f₁ hf₁F _ (hkey 1 hne).1 hfa1
    rcases hab' with ⟨hA'eq, -⟩ | ⟨hA'eq, -⟩
    · have hva₂ := adj_a₂_of_case4_same_side hdAB hban hstep hvb₁ hf₁mem hf₁v
        hR'eq hA'eq hfa0 hfa1 hno
      exact false_of_adj_left_end_and_path_to_b₀ hG hdAB hban hstep hvne_b₀ hvb₀ hvb₁ hvb₂ hva₂
        hQ hQavoid (fun w hw => hPQint (Or.inr hw))
    · have heq_b₁ : ∀ i : Fin 3, G.Adj v (a' i) → a' i = b₁ := by
        intro i hadj
        rcases h3 (σ i) with h | h | h
        · exact absurd ((hcoord a' b₀ b₁ b₂ hA'eq i).1 h ▸ hadj) hvb₀
        · exact (hcoord a' b₀ b₁ b₂ hA'eq i).2.1 h
        · exact absurd ((hcoord a' b₀ b₁ b₂ hA'eq i).2.2 h ▸ hadj) hvb₂
      have hne01 : a' 0 ≠ a' 1 := by
        rw [hA'eq]
        exact (hprism.2.1 (σ 0) (σ 1) hσ01).ne
      exact hne01 ((heq_b₁ 0 (hf₁v ▸ hfa0)).trans (heq_b₁ 1 (hf₁v ▸ hfa1)).symm)

end Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of `K₄`, let `(A, C, B)` be a step-connected strip, and let
`a₀-R₀-b₀` be a banister. Let `v` be outside the strip, with a neighbour in the strip and not
adjacent to `b₀`. Suppose `P` is a path from `v` to `a₀` avoiding the strip and `b₀`, `Q` is a path
from `v` to `b₀` avoiding the strip and `a₀`, and the interiors of `P` and `Q` have no neighbour in
the strip. Then `v` is complete to `B` or `v` is a left star. This is statement 11.2 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem vertexComplete_B_or_isLeftStar_of_paths [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C)
    (hvS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x)
    (hvb₀ : ¬ G.Adj v b₀)
    (P Q : List V)
    (hP : IsPathFrom G P v a₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V))
    (hQ : IsPathFrom G Q v b₀)
    (hQavoid : ∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPQint : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior P} ∪ {w : V | w ∈ interior Q}) (A ∪ B ∪ C)) :
    VertexComplete G v B ∨ IsLeftStar G A C B v := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hR₀path, -, hLS, hRS, hR₀int⟩ := id hban
  obtain ⟨⟨hdAB, -, -⟩, -, -, -, hpart⟩ := id hS
  by_cases hvne_b₀ : v = b₀
  · exact Or.inl (hvne_b₀.symm ▸ hRS.complete)
  by_cases hvne_a₀ : v = a₀
  · exact Or.inr (hvne_a₀.symm ▸ hLS)
  have hvR₀ : v ∉ R₀ := by
    intro hc
    obtain ⟨x, hxS, hadjx⟩ := hvS
    exact hR₀int ((mem_interior_iff_of_pathFrom hR₀path).mpr ⟨hc, hvne_a₀, hvne_b₀⟩) hxS hadjx
  by_cases hvBanti : VertexAnticomplete G v B
  · refine Or.inr (isLeftStar_of_path_to_right_end G hG ?_ A C B hS a₀ b₀ R₀ hban v hv ?_ hvBanti Q
      hQ hQavoid (fun w hw => hPQint (Or.inr hw)))
    · rintro ⟨n, H, K', happ, -⟩
      exact hK4 ⟨n, H, K', happ⟩
    · obtain ⟨x, hxS, hadjx⟩ := hvS
      rcases hxS with (hxA | hxB) | hxC
      · exact ⟨x, Or.inl hxA, hadjx⟩
      · exact absurd hadjx (hvBanti x hxB)
      · exact ⟨x, Or.inr hxC, hadjx⟩
  by_cases hvBcomp : VertexComplete G v B
  · exact Or.inl hvBcomp
  exfalso
  have hy₁ : ∃ y ∈ B, G.Adj v y := by
    by_contra hc
    exact hvBanti (fun x hx hadj => hc ⟨x, hx, hadj⟩)
  have hy₂ : ∃ y ∈ B, ¬ G.Adj v y := by
    by_contra hc
    exact hvBcomp (fun x hx => not_not.mp (fun h => hc ⟨x, hx, h⟩))
  obtain ⟨y₁, hy₁B, hvy₁⟩ := hy₁
  obtain ⟨y₂, hy₂B, hvy₂⟩ := hy₂
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hXend, hYend⟩ :=
    hpart {x : V | x ∈ B ∧ G.Adj v x} {x : V | x ∈ B ∧ ¬ G.Adj v x}
      (Or.inr (by
        ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
        · intro hx
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩))
      (Set.disjoint_left.mpr (fun x hx hx' => hx'.2 hx.2))
      ⟨y₁, hy₁B, hvy₁⟩ ⟨y₂, hy₂B, hvy₂⟩
  have hvb₁ : G.Adj v b₁ := by
    rcases hXend with h | h
    · exact absurd h.1 (Set.disjoint_left.mp hdAB hstep.rung₁.left_mem)
    · exact h.2
  have hvb₂ : ¬ G.Adj v b₂ := by
    rcases hYend with h | h
    · exact absurd h.1 (Set.disjoint_left.mp hdAB hstep.rung₂.left_mem)
    · exact h.2
  exact false_of_mixed_B_step hG hK4 hdAB hban hstep hvne_b₀ hvR₀ hvb₀ hvb₁ hvb₂
    hP hPavoid hQ hQavoid hPQint

end PaperLib.PerfectGraph
