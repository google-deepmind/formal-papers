module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact Small Clique Ramsey Numbers and Color-Two Palette Reduction

This module extends `PaperLib.Combinatorics.Ramsey.DiagonalBounds` under standard Lean axioms
with color-`2` palette reduction for multicolor clique Ramsey numbers, exact evaluations
`R(3, 5) = 14` and `R(4, 4) = 18`, and the three-color upper bound `R(3, 3, 3) ≤ 17`.

1. **Color-`2` reduction**: eliminating any color `i₀` with target clique size `k i₀ = 2` leaves
   `SimpleGraph.multicolorCliqueRamsey k` unchanged, giving
   `SimpleGraph.multicolorCliqueRamsey_cons_two` and
   `SimpleGraph.multicolorCliqueRamsey_snoc_two`.
2. **Exact small two-color values and multicolor bound**: `R(3, 5) = 14` via the `13`-vertex
   cubic-residue circulant graph over `ZMod 13`, `R(4, 4) = 18` via the `17`-vertex Paley
   circulant graph over `ZMod 17`, and `R(3, 3, 3) ≤ 17` via the multicolor neighbor-pigeonhole
   recurrence and color-`2` reduction.

## Main declarations

- `SimpleGraph.multicolorCliqueRamsey_eq_of_eq_two`,
  `SimpleGraph.multicolorCliqueRamsey_cons_two`,
  `SimpleGraph.multicolorCliqueRamsey_snoc_two`: color-`2` elimination for
  `SimpleGraph.multicolorCliqueRamsey`.
- `SimpleGraph.cliqueRamsey_four_four_le`, `SimpleGraph.cliqueRamsey_four_four`,
  `SimpleGraph.cliqueRamsey_three_five_le`, `SimpleGraph.cliqueRamsey_three_five`,
  `SimpleGraph.multicolorCliqueRamsey_three_three_three_le`: upper bounds and exact evaluations
  for `R(4, 4)`, `R(3, 5)`, and `R(3, 3, 3)`.

## References

* Luis Boza, *New Upper Bounds for the Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and
  $R(3,3,6)$*, arXiv:2603.10851 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Color-Two Reduction and Exact Small Clique Ramsey Bounds -/

section ColorTwoAndSmall

private lemma lt_cliqueRamsey_of_cliqueFree' {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s t : ℕ} (hs : G.CliqueFree s) (ht : Gᶜ.CliqueFree t) :
    Fintype.card V < cliqueRamsey s t := by
  classical
  rw [lt_cliqueRamsey_iff]
  intro hR
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases isEdgeRamsey₂_iff.mp hR' Gᶜ.toTopEdgeLabeling with h0 | h1
  · rw [Gᶜ.toTopEdgeLabeling_labelGraph_compl, compl_compl,
      ← not_cliqueFree_iff_top_isContained] at h0
    exact h0 hs
  · rw [Gᶜ.toTopEdgeLabeling_labelGraph, ← not_cliqueFree_iff_top_isContained] at h1
    exact h1 ht

/-- Removing a color `i₀` with target clique order `k i₀ = 2` leaves
`SimpleGraph.multicolorCliqueRamsey` unchanged over any finite palette `κ`. -/
theorem multicolorCliqueRamsey_eq_of_eq_two {κ : Type*} [Finite κ]
    (k : κ → ℕ) {i₀ : κ} (hi₀ : k i₀ = 2) :
    multicolorCliqueRamsey k =
      multicolorCliqueRamsey (fun j : {j : κ // j ≠ i₀} ↦ k j.val) := by
  classical
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    intro C
    by_cases he : ∃ e : (⊤ : SimpleGraph (Fin _)).edgeSet, C e = i₀
    · obtain ⟨⟨e, he_edge⟩, he_eq⟩ := he
      induction e using Sym2.inductionOn with | mk x y =>
      have hxy : x ≠ y := he_edge
      refine ⟨i₀, ?_⟩
      rw [hi₀]
      have hadj : (C.labelGraph i₀).Adj x y :=
        (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, he_eq⟩
      refine ⟨⟨⟨fun t : Fin 2 ↦ if t = 0 then x else y, fun {a b} hab ↦ ?_⟩, fun {a b} hab ↦ ?_⟩⟩
      · fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      · fin_cases a <;> fin_cases b <;> simp_all
    · push Not at he
      let C' : TopEdgeLabeling (Fin _) {j : κ // j ≠ i₀} := fun e ↦ ⟨C e, he e⟩
      obtain ⟨j, hj⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey _) C'
      have hlg : C'.labelGraph j = C.labelGraph j.val := by
        ext x y
        simp only [TopEdgeLabeling.labelGraph_adj]
        exact exists_congr fun _ ↦ Subtype.ext_iff
      exact ⟨j.val, hlg ▸ hj⟩
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    intro C'
    let C : TopEdgeLabeling (Fin _) κ := C'.compRight Subtype.val
    obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey k) C
    by_cases hi0 : i = i₀
    · subst hi0
      have hbot : C.labelGraph i = ⊥ := by
        ext x y
        simp only [TopEdgeLabeling.labelGraph_adj, bot_adj, iff_false, not_exists, C]
        exact fun hxy heq ↦ (C' ⟨s(x, y), hxy⟩).property heq
      rw [hbot, hi₀] at hi
      exact absurd hi.not_cliqueFree (by simp)
    · have hj : C'.labelGraph ⟨i, hi0⟩ = C.labelGraph i :=
        (C'.labelGraph_compRight_of_injective Subtype.val_injective ⟨i, hi0⟩).symm
      exact ⟨⟨i, hi0⟩, hj ▸ hi⟩

/-- Dropping a leading color with target clique order `2` via `Fin.cons 2 k` preserves
`SimpleGraph.multicolorCliqueRamsey`. -/
theorem multicolorCliqueRamsey_cons_two {r : ℕ} (k : Fin r → ℕ) :
    multicolorCliqueRamsey (Fin.cons 2 k) = multicolorCliqueRamsey k := by
  rw [multicolorCliqueRamsey_eq_of_eq_two (Fin.cons 2 k) (i₀ := 0) rfl]
  let e : Fin r ≃ {j : Fin (r + 1) // j ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun j ↦ j.val.pred j.property
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.val j.property) }
  let k' : Fin (r + 1) → ℕ := Fin.cons 2 k
  have hcomp : (fun j : {j : Fin (r + 1) // j ≠ 0} ↦ k' j.val) ∘ e = k := by
    ext i
    simp [k', e]
  change multicolorCliqueRamsey (fun j : {j : Fin (r + 1) // j ≠ 0} ↦ k' j.val) = _
  rw [← hcomp, multicolorCliqueRamsey_comp_equiv e]

/-- Dropping a trailing color with target clique order `2` via `Fin.snoc k 2` preserves
`SimpleGraph.multicolorCliqueRamsey`. -/
theorem multicolorCliqueRamsey_snoc_two {r : ℕ} (k : Fin r → ℕ) :
    multicolorCliqueRamsey (Fin.snoc k 2) = multicolorCliqueRamsey k := by
  rw [multicolorCliqueRamsey_eq_of_eq_two (Fin.snoc k 2) (i₀ := Fin.last r)
    (Fin.snoc_last (α := fun _ ↦ ℕ) 2 k)]
  let e : Fin r ≃ {j : Fin (r + 1) // j ≠ Fin.last r} :=
    { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun j ↦ j.val.castPred j.property
      left_inv := fun i ↦ Fin.castPred_castSucc
      right_inv := fun j ↦ Subtype.ext (Fin.castSucc_castPred j.val j.property) }
  let k' : Fin (r + 1) → ℕ := Fin.snoc k 2
  have hcomp : (fun j : {j : Fin (r + 1) // j ≠ Fin.last r} ↦ k' j.val) ∘ e = k := by
    ext i
    simp [k', e]
  change multicolorCliqueRamsey (fun j : {j : Fin (r + 1) // j ≠ Fin.last r} ↦ k' j.val) = _
  rw [← hcomp, multicolorCliqueRamsey_comp_equiv e]

/-- Upper bound `R(4, 4) ≤ 18` via the Pascal recurrence and `R(3, 4) = R(4, 3) = 9`. -/
theorem cliqueRamsey_four_four_le : cliqueRamsey 4 4 ≤ 18 := by
  calc cliqueRamsey 4 4
      ≤ cliqueRamsey 3 4 + cliqueRamsey 4 3 := cliqueRamsey_le_add (by decide) (by decide)
    _ = 18 := by rw [cliqueRamsey_three_four, cliqueRamsey_four_three]

/-- Upper bound `R(3, 5) ≤ 14` via the Pascal recurrence, `R(2, 5) = 5`, and `R(3, 4) = 9`. -/
theorem cliqueRamsey_three_five_le : cliqueRamsey 3 5 ≤ 14 := by
  calc cliqueRamsey 3 5
      ≤ cliqueRamsey 2 5 + cliqueRamsey 3 4 := cliqueRamsey_le_add (by decide) (by decide)
    _ = 14 := by rw [cliqueRamsey_two_left (by decide), cliqueRamsey_three_four]

/-- Three-color upper bound `R(3, 3, 3) ≤ 17` via the multicolor neighbor-pigeonhole
recurrence and color-`2` reduction to `R(3, 3) = 6`. -/
theorem multicolorCliqueRamsey_three_three_three_le :
    multicolorCliqueRamsey (fun _ : Fin 3 ↦ 3) ≤ 17 := by
  let k : Fin 3 → ℕ := fun _ ↦ 3
  have hrec := multicolorCliqueRamsey_add_card_le (k := k) (fun _ ↦ by decide)
  have hterm : ∀ i : Fin 3, multicolorCliqueRamsey (Function.update k i (k i - 1)) = 6 := by
    intro i
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
    have hcomp : Function.update k i (k i - 1) ∘ e = Fin.cons 2 (fun _ : Fin 2 ↦ 3) := by
      ext j
      fin_cases i <;> fin_cases j <;> rfl
    rw [← multicolorCliqueRamsey_comp_equiv e, hcomp, multicolorCliqueRamsey_cons_two,
      multicolorCliqueRamsey_fin_two, cliqueRamsey_three_three]
  simp only [Fintype.card_fin, hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hrec
  change multicolorCliqueRamsey k + 3 ≤ 2 + 3 * 6 at hrec
  change multicolorCliqueRamsey k ≤ 17
  omega

private lemma paley17_cliqueFree_four :
    (circulantGraph (({1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) : Set (ZMod 17))).CliqueFree
      4 := by
  let sFin : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}
  let G := circulantGraph (sFin : Set (ZMod 17))
  have hadj0 : ∀ d : ZMod 17, G.Adj d 0 ↔ d ∈ sFin := by decide
  have hneg : ∀ d : ZMod 17, d ∈ sFin → -d ∈ sFin := by decide
  have hdiff : ∀ x y : ZMod 17, G.Adj x y → (x - y) ∈ sFin := by
    intro x y hadj
    simp only [G, circulantGraph_adj, Finset.mem_coe] at hadj
    rcases hadj.2 with h1 | h2
    · exact h1
    · simpa [neg_sub] using hneg (y - x) h2
  have hinv : ∀ x ∈ sFin, ∃ a ∈ sFin, a * x = 1 := by decide
  have hmul : ∀ a ∈ sFin, ∀ x ∈ sFin, a * x ∈ sFin := by decide
  have hno_tri : ∀ y ∈ sFin, ∀ z ∈ sFin,
      (y - 1) ∈ sFin → (z - 1) ∈ sFin → ¬ ((y - z) ∈ sFin) := by decide
  rw [cliqueFree_iff_free_top_fin]
  rintro ⟨f⟩
  let g : Fin 3 → ZMod 17 := fun i ↦ f i.succ - f 0
  have hg_mem : ∀ i : Fin 3, g i ∈ sFin := fun i ↦ by
    rw [← hadj0 (g i)]
    change G.Adj (f i.succ - f 0) 0
    rw [← sub_self (f 0), sub_eq_add_neg, sub_eq_add_neg, circulantGraph_adj_translate]
    exact f.toHom.map_adj (Fin.succ_ne_zero i)
  have hg_adj : ∀ {i j : Fin 3}, i ≠ j → G.Adj (g i) (g j) := fun {i j} hij ↦ by
    change G.Adj (f i.succ - f 0) (f j.succ - f 0)
    rw [sub_eq_add_neg, sub_eq_add_neg, circulantGraph_adj_translate]
    exact f.toHom.map_adj (Fin.succ_injective _ |>.ne hij)
  obtain ⟨a, ha_mem, ha_inv⟩ := hinv (g 0) (hg_mem 0)
  let y1 : ZMod 17 := a * g 1
  let y2 : ZMod 17 := a * g 2
  have hy1_mem : y1 ∈ sFin := hmul a ha_mem (g 1) (hg_mem 1)
  have hy2_mem : y2 ∈ sFin := hmul a ha_mem (g 2) (hg_mem 2)
  have hy1_sub : y1 - 1 ∈ sFin := by
    have heq : y1 - 1 = a * (g 1 - g 0) := by rw [mul_sub, ha_inv]
    rw [heq]; exact hmul a ha_mem _ (hdiff _ _ (hg_adj (by decide)))
  have hy2_sub : y2 - 1 ∈ sFin := by
    have heq : y2 - 1 = a * (g 2 - g 0) := by rw [mul_sub, ha_inv]
    rw [heq]; exact hmul a ha_mem _ (hdiff _ _ (hg_adj (by decide)))
  have hy12 : y1 - y2 ∈ sFin := by
    have heq : y1 - y2 = a * (g 1 - g 2) := by rw [mul_sub]
    rw [heq]; exact hmul a ha_mem _ (hdiff _ _ (hg_adj (by decide)))
  exact hno_tri y1 hy1_mem y2 hy2_mem hy1_sub hy2_sub hy12

/-- Exact diagonal clique Ramsey number `R(4, 4) = 18` (Greenwood–Gleason). -/
theorem cliqueRamsey_four_four : cliqueRamsey 4 4 = 18 := by
  apply le_antisymm cliqueRamsey_four_four_le
  let sFin : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}
  let s : Set (ZMod 17) := (sFin : Set (ZMod 17))
  let G := circulantGraph s
  have hG4 : G.CliqueFree 4 := paley17_cliqueFree_four
  have hGc4 : Gᶜ.CliqueFree 4 := by
    have hswap : ∀ d : ZMod 17,
        (d ≠ 0 ∧ ¬ (d ∈ sFin ∨ -d ∈ sFin)) ↔
          (3 * d ≠ 0 ∧ (3 * d ∈ sFin ∨ -(3 * d) ∈ sFin)) := by
      decide
    let hom : Gᶜ →g G :=
      { toFun := fun x ↦ 3 * x
        map_rel' := fun {x y} hxy ↦ by
          rw [compl_adj, circulantGraph_adj] at hxy
          have hne : x ≠ y := hxy.1
          have hnot : ¬ (x - y ∈ sFin ∨ y - x ∈ sFin) := fun h ↦ hxy.2 ⟨hne, h⟩
          have hd : x - y ≠ 0 ∧ ¬ (x - y ∈ sFin ∨ -(x - y) ∈ sFin) := by
            simpa [sub_ne_zero.mpr hne, neg_sub] using hnot
          have h3 := (hswap (x - y)).mp hd
          rw [circulantGraph_adj]
          refine ⟨fun h ↦ h3.1 (by rw [mul_sub]; exact sub_eq_zero.mpr h), ?_⟩
          simpa [s, Finset.mem_coe, mul_sub, neg_sub] using h3.2 }
    have hinj : Function.Injective (fun x : ZMod 17 ↦ 3 * x) := by
      intro x y h
      have hdiff : 3 * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
      have hzero : ∀ d : ZMod 17, 3 * d = 0 → d = 0 := by decide
      exact sub_eq_zero.mp (hzero (x - y) hdiff)
    exact hG4.comap ⟨hom, hinj⟩
  have hlt := lt_cliqueRamsey_of_cliqueFree' G hG4 hGc4
  rw [ZMod.card 17] at hlt
  omega

/-- Exact off-diagonal clique Ramsey number `R(3, 5) = 14` (Greenwood–Gleason). -/
theorem cliqueRamsey_three_five : cliqueRamsey 3 5 = 14 := by
  apply le_antisymm cliqueRamsey_three_five_le
  let sFin : Finset (ZMod 13) := {1, 5, 8, 12}
  let s : Set (ZMod 13) := (sFin : Set (ZMod 13))
  let G := circulantGraph s
  have hG3 : G.CliqueFree 3 := by
    rw [cliqueFree_iff_free_top_fin]
    rintro ⟨f⟩
    have hadj_sub : ∀ i j : Fin 3, i ≠ j → G.Adj (f i - f 0) (f j - f 0) := fun i j hij ↦ by
      rw [sub_eq_add_neg, sub_eq_add_neg, circulantGraph_adj_translate]
      exact f.toHom.map_adj hij
    have htri : ∀ x y : ZMod 13, G.Adj x 0 → G.Adj y 0 → ¬ G.Adj x y := by decide
    exact htri (f 1 - f 0) (f 2 - f 0) (by simpa using hadj_sub 1 0 (by decide))
      (by simpa using hadj_sub 2 0 (by decide)) (hadj_sub 1 2 (by decide))
  have hGc5 : Gᶜ.CliqueFree 5 := by
    let S₁ : Finset (ZMod 13) := {2, 3, 10, 11}
    let S₂ : Finset (ZMod 13) := {4, 9}
    let S₃ : Finset (ZMod 13) := {6, 7}
    have hmem : ∀ d : ZMod 13, d ≠ 0 → ¬ G.Adj d 0 → d ∈ S₁ ∪ S₂ ∪ S₃ := by decide
    have hS2 : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≠ y → G.Adj x y := by decide
    have hS3 : ∀ x ∈ S₃, ∀ y ∈ S₃, x ≠ y → G.Adj x y := by decide
    have hS1_edges :
        G.Adj 2 3 ∧ G.Adj 3 11 ∧ G.Adj 11 10 ∧ G.Adj 10 2 ∧
        G.Adj 2 7 ∧ G.Adj 11 6 ∧ G.Adj 3 4 ∧ G.Adj 10 9 := by decide
    rw [cliqueFree_iff_free_top_fin]
    rintro ⟨f⟩
    let g : Fin 4 → ZMod 13 := fun i ↦ f i.succ - f 0
    have hnot : ∀ {u v : Fin 5}, u ≠ v → ¬ G.Adj (f u - f 0) (f v - f 0) := fun {u v} huv h ↦ by
      have hadj : G.Adj (f u) (f v) := by
        rwa [sub_eq_add_neg, sub_eq_add_neg, circulantGraph_adj_translate] at h
      exact ((compl_adj G (f u) (f v)).mp (f.toHom.map_adj huv)).2 hadj
    have hne : ∀ {i j : Fin 4}, i ≠ j → g i ≠ g j := fun {i j} hij h ↦
      hij (Fin.succ_injective _ (f.injective (sub_left_inj.mp h)))
    have hnot_pair : ∀ {i j : Fin 4}, i ≠ j → ¬ G.Adj (g i) (g j) :=
      fun {i j} hij ↦ hnot (Fin.succ_injective _ |>.ne hij)
    have hg_mem : ∀ i : Fin 4, g i ∈ S₁ ∪ S₂ ∪ S₃ := fun i ↦ by
      have hn0 : ¬ G.Adj (g i) 0 := by simpa [g, sub_self] using hnot (Fin.succ_ne_zero i)
      exact hmem (g i) (sub_ne_zero.mpr (f.injective.ne (Fin.succ_ne_zero i))) hn0
    let I₁ := Finset.univ.filter (fun i : Fin 4 ↦ g i ∈ S₁)
    let I₂ := Finset.univ.filter (fun i : Fin 4 ↦ g i ∈ S₂)
    let I₃ := Finset.univ.filter (fun i : Fin 4 ↦ g i ∈ S₃)
    have hI2 : I₂.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij
      exact hnot_pair hij (hS2 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
        (hne hij))
    have hI3 : I₃.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij
      exact hnot_pair hij (hS3 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
        (hne hij))
    have hcov : Finset.univ = I₁ ∪ I₂ ∪ I₃ := by
      ext i
      simp only [I₁, I₂, I₃, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      simpa only [Finset.mem_union] using hg_mem i
    have hcard_sum : 4 ≤ I₁.card + I₂.card + I₃.card := by
      calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
        _ = (I₁ ∪ I₂ ∪ I₃).card := by rw [← hcov]
        _ ≤ (I₁ ∪ I₂).card + I₃.card := Finset.card_union_le _ _
        _ ≤ I₁.card + I₂.card + I₃.card := add_le_add (Finset.card_union_le _ _) le_rfl
    have hno_edge : ∀ a b : ZMod 13, (∃ i : Fin 4, g i = a) → (∃ j : Fin 4, g j = b) →
        G.Adj a b → False := by
      rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩ hab
      have hij : i ≠ j := by rintro rfl; exact hab.ne rfl
      exact hnot_pair hij hab
    have hI1_le : ∀ {a b : ZMod 13}, (∀ i ∈ I₁, g i = a ∨ g i = b) → I₁.card ≤ 2 := by
      intro a b hab
      have himg : I₁.image g ⊆ {a, b} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases hab i hi with h | h <;> simp [h]
      have hinj : Set.InjOn g (I₁ : Set (Fin 4)) := fun i _ j _ hij ↦ by
        by_contra hne'
        exact hne hne' hij
      calc I₁.card = (I₁.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({a, b} : Finset (ZMod 13)).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    have hI1_pair : ∀ {a b : ZMod 13}, (∀ i ∈ I₁, g i = a ∨ g i = b) →
        (∃ i, g i = a) ∧ (∃ j, g j = b) := by
      intro a b hab
      have h2 : I₁.card = 2 := by have := hI1_le hab; omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I₁.card)
      have hne_g := hne hij
      rcases hab i hi with rfl | rfl <;> rcases hab j hj with h | h
      · exact absurd h.symm hne_g
      · exact ⟨⟨i, rfl⟩, ⟨j, h⟩⟩
      · exact ⟨⟨j, h⟩, ⟨i, rfl⟩⟩
      · exact absurd h.symm hne_g
    by_cases h2_or_11 : (∃ i, g i = 2) ∨ (∃ i, g i = 11)
    · have hno310 : ∀ i ∈ I₁, g i = 2 ∨ g i = 11 := by
        intro i hi
        have hgi : g i ∈ S₁ := (Finset.mem_filter.mp hi).2
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hgi
        rcases hgi with h | h | h | h
        · exact Or.inl h
        · rcases h2_or_11 with h2 | h11
          · exact (hno_edge 2 3 h2 ⟨i, h⟩ hS1_edges.1).elim
          · exact (hno_edge 3 11 ⟨i, h⟩ h11 hS1_edges.2.1).elim
        · rcases h2_or_11 with h2 | h11
          · exact (hno_edge 10 2 ⟨i, h⟩ h2 hS1_edges.2.2.2.1).elim
          · exact (hno_edge 11 10 h11 ⟨i, h⟩ hS1_edges.2.2.1).elim
        · exact Or.inr h
      obtain ⟨h2, h11⟩ := hI1_pair hno310
      have hI3_0 : I₃.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hgi : g i ∈ S₃ := (Finset.mem_filter.mp hi).2
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hgi
        rcases hgi with h | h
        · exact hno_edge 11 6 h11 ⟨i, h⟩ hS1_edges.2.2.2.2.2.1
        · exact hno_edge 2 7 h2 ⟨i, h⟩ hS1_edges.2.2.2.2.1
      have hle2 := hI1_le hno310
      omega
    · have h310 : ∀ i ∈ I₁, g i = 3 ∨ g i = 10 := by
        intro i hi
        have hgi : g i ∈ S₁ := (Finset.mem_filter.mp hi).2
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hgi
        rcases hgi with h | h | h | h
        · exact absurd ⟨i, h⟩ (fun x ↦ h2_or_11 (Or.inl x))
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨i, h⟩ (fun x ↦ h2_or_11 (Or.inr x))
      obtain ⟨h3, h10⟩ := hI1_pair h310
      have hI2_0 : I₂.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hgi : g i ∈ S₂ := (Finset.mem_filter.mp hi).2
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hgi
        rcases hgi with h | h
        · exact hno_edge 3 4 h3 ⟨i, h⟩ hS1_edges.2.2.2.2.2.2.1
        · exact hno_edge 10 9 h10 ⟨i, h⟩ hS1_edges.2.2.2.2.2.2.2
      have hle2 := hI1_le h310
      omega
  have hlt := lt_cliqueRamsey_of_cliqueFree' G hG3 hGc5
  rw [ZMod.card 13] at hlt
  omega

end ColorTwoAndSmall

end SimpleGraph
