/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import PaperLib.Combinatorics.Young.EdelmanGreene.Insertion
public import PaperLib.GroupTheory.Perm.LehmerCode
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Inversion Diagrams and Vexillary (`2143`-Avoiding) Permutations

This module develops the inversion-diagram and pattern-avoidance machinery needed for Stanley's
reduced-word enumeration theorem (`[Stanley 1984, Cor. 4.2]`) and Lascoux--Schützenberger's
characterization of vexillary permutations:

1. **Left and right inversion codes and diagrams**: `EdelmanGreene.leftInvCode`,
   `Equiv.Perm.lehmerCode`, `EdelmanGreene.sortedDiagram`, `EdelmanGreene.leftInversionDiagram`,
   `EdelmanGreene.rightInversionDiagram`, and the finite Rothe diagram
   `EdelmanGreene.rotheDiagram`, `EdelmanGreene.rotheRow`, `EdelmanGreene.rotheCol`.
2. **Lascoux--Schützenberger Lemma 2.3**: for any `σ : Equiv.Perm (Fin n)`,
   `leftInversionDiagram σ = (rightInversionDiagram σ).transpose` holds iff
   `σ.AvoidsPattern PatternPerm.perm2143`
   (`EdelmanGreene.leftInversionDiagram_eq_transpose_rightInversionDiagram_iff`), proved via the
   general nested-rows finite-grid theorem
   (`EdelmanGreene.sortedDiagram_colCount_eq_transpose_iff_nested`) and the Rothe-diagram
   non-nesting correspondence (`EdelmanGreene.rotheRow_nested_iff_avoidsPattern_perm2143`).
3. **Dominant (`132`-avoiding) and `213`-avoiding bridges**:
   `Antitone σ.lehmerCode ↔ σ.AvoidsPattern PatternPerm.perm132`
   (`EdelmanGreene.antitone_lehmerCode_iff_avoidsPattern_perm132`) and implications to
   `2143`-avoidance.

## Main declarations

- `EdelmanGreene.leftInvCode`, `EdelmanGreene.sortedDiagram`,
  `EdelmanGreene.leftInversionDiagram`, `EdelmanGreene.rightInversionDiagram`: inversion codes and
  sorted Ferrers diagrams of a permutation on `Fin n`.
- `EdelmanGreene.rotheDiagram`, `EdelmanGreene.rotheRow`, `EdelmanGreene.rotheCol`: Rothe diagram
  of a permutation on `Fin n` and row/column cardinality identifications with
  `Equiv.Perm.lehmerCode`
  and `leftInvCode`.
- `EdelmanGreene.leftInversionDiagram_eq_transpose_rightInversionDiagram_iff`:
  Lascoux--Schützenberger's characterization of `2143`-avoiding (vexillary) permutations via
  `λ(σ) = μ(σ)ᵗ`.
- `EdelmanGreene.antitone_lehmerCode_iff_avoidsPattern_perm132`,
  `EdelmanGreene.avoidsPattern_perm2143_of_avoidsPattern_perm132`,
  `EdelmanGreene.avoidsPattern_perm2143_of_avoidsPattern_perm213`: dominant and `213`-avoiding
  bridges.

## References

* A. Lascoux and M.-P. Schützenberger, *Schubert polynomials and the Littlewood--Richardson rule*,
  Lett. Math. Phys. 10 (1985), 111--124.
* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99.
* R. P. Stanley, *On the number of reduced decompositions of elements of Coxeter groups*,
  European J. Combin. 5 (1984), 359--372.
* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EdelmanGreene

open Finset List TauCeti

/-! ### Left and Right Inversion Codes and Sorted Inversion Diagrams -/

section InversionCodes

variable {n : ℕ}

/-- The **left inversion code** `r_i(σ)` of `σ : Equiv.Perm (Fin n)` at `i : Fin n`: the number
of indices `j < i` with `σ i < σ j`. -/
def leftInvCode (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ i < σ j).card

/-- Defining equation for `EdelmanGreene.leftInvCode`. -/
theorem leftInvCode_def (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    leftInvCode σ i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ i < σ j).card := (rfl)

@[simp, grind =]
theorem leftInvCode_one (i : Fin n) : leftInvCode (1 : Equiv.Perm (Fin n)) i = 0 := by
  rw [leftInvCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

@[simp, grind =]
theorem lehmerCode_last (σ : Equiv.Perm (Fin (n + 1))) :
    σ.lehmerCode ⟨n, Nat.lt_succ_self n⟩ = 0 := by
  rw [Equiv.Perm.lehmerCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨hj, _⟩
  exact absurd hj (Fin.not_lt.mpr (Fin.le_last j))

@[simp, grind =]
theorem leftInvCode_zero (σ : Equiv.Perm (Fin (n + 1))) :
    leftInvCode σ 0 = 0 := by
  rw [leftInvCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨hj, _⟩
  exact Fin.not_lt_zero j hj

/-- Left inversion code of `σ⁻¹` at `v` equals the Lehmer code of `σ` at `σ⁻¹ v`. -/
@[simp, grind =]
theorem leftInvCode_inv (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    leftInvCode σ⁻¹ v = σ.lehmerCode (σ⁻¹ v) := by
  rw [leftInvCode_def, Equiv.Perm.lehmerCode_def]
  refine Finset.card_bij (fun j _ ↦ σ⁻¹ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, by simpa using hj.1⟩
  · intro a _ b _ hab
    exact σ⁻¹.injective hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, σ.symm_apply_apply k⟩
    · simpa using hk.2
    · simpa using hk.1

/-- Lehmer code of `σ⁻¹` at `v` equals the left inversion code of `σ` at `σ⁻¹ v`. -/
@[simp, grind =]
theorem lehmerCode_inv (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    σ⁻¹.lehmerCode v = leftInvCode σ (σ⁻¹ v) := by
  have h := leftInvCode_inv σ⁻¹ (σ⁻¹ v)
  simpa using h.symm

/-- Summing `σ.lehmerCode` over `Fin n` yields the Coxeter length of `σ`. -/
theorem sum_lehmerCode_eq_length (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, σ.lehmerCode i = (permCoxeterSystem n).length σ := by
  have hset : Finset.univ.inversions (⇑σ) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
    ext ⟨i, j⟩
    simp [Finset.mem_inversions]
  rw [Equiv.Perm.sum_lehmerCode_eq_card_inversions, hset,
    ← permCoxeterSystem_length_eq_card_inversion]

/-- Summing `leftInvCode σ` over `Fin n` yields the Coxeter length of `σ`. -/
theorem sum_leftInvCode_eq_length (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, leftInvCode σ i = (permCoxeterSystem n).length σ := by
  have h := sum_lehmerCode_eq_length σ⁻¹
  simp only [lehmerCode_inv, (permCoxeterSystem n).length_inv] at h
  rw [← h]
  exact (Equiv.sum_comp σ⁻¹ (leftInvCode σ)).symm

private theorem sortedList_sortedGE (f : Fin n → ℕ) :
    ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  exact (List.pairwise_mergeSort (l := List.ofFn f) (le := fun a b ↦ decide (b ≤ a))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a)).imp
    fun h ↦ by simp only [decide_eq_true_eq] at h; exact h

/-- The Young diagram obtained by sorting the values of `f : Fin n → ℕ` into weakly decreasing
order. -/
def sortedDiagram (f : Fin n → ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin n ↦ ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a)))[i.val]'(by
      have hlen : ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).length = n :=
        (List.mergeSort_perm _ _).length_eq.trans List.length_ofFn
      exact hlen.symm ▸ i.isLt))
    (show Antitone _ from fun (i j : Fin n) hij ↦ ((List.sortedGE_iff_pairwise.mpr <|
      (List.pairwise_mergeSort (l := List.ofFn f) (le := fun a b ↦ decide (b ≤ a))
        (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
        (fun a b ↦ by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a)).imp
        fun h ↦ by simp only [decide_eq_true_eq] at h; exact h).getElem_ge_getElem_of_le hij))

/-- Row lengths of `EdelmanGreene.sortedDiagram f` at indices `i : Fin n`. -/
theorem rowLen_sortedDiagram (f : Fin n → ℕ) (i : Fin n) :
    (sortedDiagram f).rowLen i.val =
      ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a)))[i.val]'(by
        have hlen : ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).length = n :=
          (List.mergeSort_perm _ _).length_eq.trans List.length_ofFn
        exact hlen.symm ▸ i.isLt) := by
  rw [sortedDiagram]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ i

/-- Rows of `EdelmanGreene.sortedDiagram f` past index `n` are empty. -/
@[simp, grind =]
theorem rowLen_sortedDiagram_eq_zero_of_le (f : Fin n → ℕ) {i : ℕ} (hi : n ≤ i) :
    (sortedDiagram f).rowLen i = 0 := by
  rw [sortedDiagram]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

@[simp, grind =]
theorem card_sortedDiagram (f : Fin n → ℕ) :
    (sortedDiagram f).card = ∑ i : Fin n, f i := by
  rw [sortedDiagram, YoungDiagram.card_ofRowLensFin]
  have hlen : ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).length = n :=
    (List.mergeSort_perm _ _).length_eq.trans List.length_ofFn
  have hsum : (∑ i : Fin n,
      ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a)))[i.val]'(hlen.symm ▸ i.isLt)) =
      ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp
  rw [hsum, (List.mergeSort_perm (List.ofFn f) _).sum_eq, List.sum_ofFn]

/-- For any `f : Fin n → ℕ` and `k : ℕ`, the `k`-th column length of `sortedDiagram f` equals the
number of indices `i : Fin n` with `k < f i`. -/
@[simp, grind =]
theorem colLen_sortedDiagram (f : Fin n → ℕ) (k : ℕ) :
    (sortedDiagram f).colLen k = (Finset.univ.filter fun i : Fin n ↦ k < f i).card := by
  let w := (List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))
  have hw : w.SortedGE := sortedList_sortedGE f
  have hperm : w.Perm (List.ofFn f) := List.mergeSort_perm _ _
  have hw_len : w.length = n := hperm.length_eq.trans List.length_ofFn
  have hmem : ∀ r : ℕ, (r, k) ∈ sortedDiagram f ↔ r < w.countP (fun x ↦ decide (k < x)) := by
    intro r
    constructor
    · intro hrk
      have hrl : r < n := by
        by_contra hle
        rw [YoungDiagram.mem_iff_lt_rowLen,
          rowLen_sortedDiagram_eq_zero_of_le f (Nat.le_of_not_gt hle)] at hrk
        omega
      have hk_lt : k < w[r]'(hw_len ▸ hrl) := by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_sortedDiagram f ⟨r, hrl⟩] at hrk
        exact hrk
      have htake : r + 1 ≤ (w.take (r + 1)).countP (fun x ↦ decide (k < x)) := by
        rw [countP_eq_length_filter, List.filter_eq_self.mpr ?_, length_take,
          min_eq_left (by omega)]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := getElem_of_mem hx
        rw [length_take, lt_min_iff] at hj
        rw [getElem_take] at hxj
        have hge := hw.getElem_ge_getElem_of_le (hi := by omega) (hj := by omega) (by omega : j ≤ r)
        simp only [decide_eq_true_eq]
        omega
      have hsub : (w.take (r + 1)).countP (fun x ↦ decide (k < x)) ≤
          w.countP (fun x ↦ decide (k < x)) :=
        (take_sublist _ _).countP_le
      omega
    · intro hr
      have hrl : r < n := hr.trans_le (countP_le_length.trans hw_len.le)
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_sortedDiagram f ⟨r, hrl⟩]
      by_contra hnot
      have hdrop : (w.drop r).countP (fun x ↦ decide (k < x)) = 0 := by
        rw [countP_eq_zero]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := getElem_of_mem hx
        rw [length_drop] at hj
        rw [getElem_drop] at hxj
        have hle := hw.getElem_ge_getElem_of_le (hi := by omega) (hj := by omega)
          (by omega : r ≤ r + j)
        intro hc
        rw [← hxj, decide_eq_true_eq] at hc
        exact hnot (by change k < w[r]'(hw_len ▸ hrl); omega)
      have hsplit := congrArg (countP (fun x ↦ decide (k < x))) (take_append_drop r w)
      rw [countP_append, hdrop, add_zero] at hsplit
      have hle_take : (w.take r).countP (fun x ↦ decide (k < x)) ≤ r :=
        countP_le_length.trans (by simp [length_take])
      omega
  have hlt_col : ∀ r : ℕ, r < (sortedDiagram f).colLen k ↔
      r < w.countP (fun x ↦ decide (k < x)) := fun r ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, hmem]
  have hcol_eq : (sortedDiagram f).colLen k = w.countP (fun x ↦ decide (k < x)) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd ((hlt_col _).mpr h) (lt_irrefl _)
    · exact absurd ((hlt_col _).mp h) (lt_irrefl _)
  rw [hcol_eq, hperm.countP_eq, countP_ofFn]
  congr 1

@[simp, grind =]
theorem sortedDiagram_comp_equiv (f : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    sortedDiagram (f ∘ e) = sortedDiagram f := by
  refine YoungDiagram.ext (Finset.ext fun ⟨r, k⟩ ↦ ?_)
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, colLen_sortedDiagram]
  have he : (Finset.univ.filter fun i : Fin n ↦ k < f (e i)).card =
      (Finset.univ.filter fun i : Fin n ↦ k < f i).card := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro a _ b _ hab; exact e.injective hab
    · intro i hi
      refine ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩
  rw [Function.comp_def, he]

/-- The **left inversion diagram** `λ(σ) : YoungDiagram`, obtained by sorting `leftInvCode σ` in
decreasing order. -/
def leftInversionDiagram (σ : Equiv.Perm (Fin n)) : YoungDiagram :=
  sortedDiagram (leftInvCode σ)

/-- Defining equation for `EdelmanGreene.leftInversionDiagram`. -/
theorem leftInversionDiagram_def (σ : Equiv.Perm (Fin n)) :
    leftInversionDiagram σ = sortedDiagram (leftInvCode σ) := (rfl)

/-- The **right inversion diagram** `μ(σ) : YoungDiagram`, obtained by sorting
`Equiv.Perm.lehmerCode σ` in
decreasing order. -/
def rightInversionDiagram (σ : Equiv.Perm (Fin n)) : YoungDiagram :=
  sortedDiagram (Equiv.Perm.lehmerCode σ)

/-- Defining equation for `EdelmanGreene.rightInversionDiagram`. -/
theorem rightInversionDiagram_def (σ : Equiv.Perm (Fin n)) :
    rightInversionDiagram σ = sortedDiagram (Equiv.Perm.lehmerCode σ) := (rfl)

@[simp, grind =]
theorem colLen_leftInversionDiagram (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (leftInversionDiagram σ).colLen k =
      (Finset.univ.filter fun i : Fin n ↦ k < leftInvCode σ i).card :=
  colLen_sortedDiagram (leftInvCode σ) k

@[simp, grind =]
theorem colLen_rightInversionDiagram (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (rightInversionDiagram σ).colLen k =
      (Finset.univ.filter fun i : Fin n ↦ k < Equiv.Perm.lehmerCode σ i).card :=
  colLen_sortedDiagram (Equiv.Perm.lehmerCode σ) k

@[simp, grind =]
theorem card_leftInversionDiagram (σ : Equiv.Perm (Fin n)) :
    (leftInversionDiagram σ).card = (permCoxeterSystem n).length σ := by
  rw [leftInversionDiagram_def, card_sortedDiagram, sum_leftInvCode_eq_length]

@[simp, grind =]
theorem card_rightInversionDiagram (σ : Equiv.Perm (Fin n)) :
    (rightInversionDiagram σ).card = (permCoxeterSystem n).length σ := by
  rw [rightInversionDiagram_def, card_sortedDiagram, sum_lehmerCode_eq_length]

@[simp, grind =]
theorem leftInversionDiagram_inv (σ : Equiv.Perm (Fin n)) :
    leftInversionDiagram σ⁻¹ = rightInversionDiagram σ := by
  rw [leftInversionDiagram_def, rightInversionDiagram_def]
  have hfn : leftInvCode σ⁻¹ = Equiv.Perm.lehmerCode σ ∘ σ.symm := funext (leftInvCode_inv σ)
  rw [hfn]
  exact sortedDiagram_comp_equiv (Equiv.Perm.lehmerCode σ) σ.symm

@[simp, grind =]
theorem rightInversionDiagram_inv (σ : Equiv.Perm (Fin n)) :
    rightInversionDiagram σ⁻¹ = leftInversionDiagram σ := by
  simpa using (leftInversionDiagram_inv σ⁻¹).symm

end InversionCodes

/-! ### Rothe Diagrams and Lascoux--Schützenberger Lemma 2.3 -/

section RotheAndLascouxSchutzenberger

variable {n : ℕ}

/-- The **Rothe diagram** `D(σ)` on `Fin n × Fin n`: cells `(i, v)` with `v < σ i` and
`i < σ.symm v`. -/
def rotheDiagram (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.2 < σ p.1 ∧ p.1 < σ.symm p.2

/-- The `i`-th row slice of `rotheDiagram σ`: `{v : Fin n | v < σ i ∧ i < σ.symm v}`. -/
def rotheRow (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ v < σ i ∧ i < σ.symm v

/-- The `v`-th column slice of `rotheDiagram σ`: `{i : Fin n | v < σ i ∧ i < σ.symm v}`. -/
def rotheCol (σ : Equiv.Perm (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v < σ i ∧ i < σ.symm v

@[simp, grind =]
theorem mem_rotheDiagram_iff {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ rotheDiagram σ ↔ p.2 < σ p.1 ∧ p.1 < σ.symm p.2 := by
  simp [rotheDiagram]

@[simp, grind =]
theorem mem_rotheRow_iff {σ : Equiv.Perm (Fin n)} {i v : Fin n} :
    v ∈ rotheRow σ i ↔ v < σ i ∧ i < σ.symm v := by
  simp [rotheRow]

@[simp, grind =]
theorem mem_rotheCol_iff {σ : Equiv.Perm (Fin n)} {i v : Fin n} :
    i ∈ rotheCol σ v ↔ v < σ i ∧ i < σ.symm v := by
  simp [rotheCol]

@[simp, grind =]
theorem card_rotheRow (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (rotheRow σ i).card = Equiv.Perm.lehmerCode σ i := by
  rw [rotheRow, Equiv.Perm.lehmerCode_def]
  refine Finset.card_bij (fun v _ ↦ σ.symm v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.2, by simpa using hv.1⟩
  · intro a _ b _ hab
    exact σ.symm.injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2, by simpa using hj.1⟩,
      by simp⟩

@[simp, grind =]
theorem card_rotheCol (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (rotheCol σ v).card = leftInvCode σ (σ.symm v) := by
  rw [rotheCol, leftInvCode_def]
  refine Finset.card_bij (fun i _ ↦ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.2, by simpa using hi.1⟩
  · intro a _ b _ h; exact h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj.2, hj.1⟩, rfl⟩

private theorem sum_colLen_sq_eq_sum_min (f : Fin n → ℕ) (hf : ∀ i, f i ≤ n) :
    ∑ k ∈ Finset.range n, ((sortedDiagram f).colLen k) ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, min (f i₁) (f i₂) := by
  have hind : ∀ k : ℕ, ((sortedDiagram f).colLen k) ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, if k < min (f i₁) (f i₂) then 1 else 0 := by
    intro k
    rw [sq, colLen_sortedDiagram, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases h₁ : k < f i₁ <;> by_cases h₂ : k < f i₂ <;> simp [h₁, h₂, lt_min_iff]
  simp_rw [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  have hmin : min (f i₁) (f i₂) ≤ n := (min_le_left _ _).trans (hf i₁)
  rw [← Finset.card_filter]
  have hcard : (Finset.filter (fun k ↦ k < min (f i₁) (f i₂)) (Finset.range n)).card =
      min (f i₁) (f i₂) := by
    have hfilt : Finset.filter (fun k ↦ k < min (f i₁) (f i₂)) (Finset.range n) =
        Finset.range (min (f i₁) (f i₂)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hmin, h⟩⟩
    rw [hfilt, Finset.card_range]
  exact hcard

private theorem sum_colCount_sq_eq_sum_card_inter (R : Fin n → Finset (Fin n)) :
    ∑ v : Fin n, ((Finset.univ.filter fun i : Fin n ↦ v ∈ R i).card) ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, (R i₁ ∩ R i₂).card := by
  have hind : ∀ v : Fin n, ((Finset.univ.filter fun i : Fin n ↦ v ∈ R i).card) ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, if v ∈ R i₁ ∩ R i₂ then 1 else 0 := by
    intro v
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases h₁ : v ∈ R i₁ <;> by_cases h₂ : v ∈ R i₂ <;> simp [h₁, h₂, Finset.mem_inter]
  simp_rw [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

private theorem sum_sq_sortedDiagram_rowLen_eq (f : Fin n → ℕ) :
    ∑ k ∈ Finset.range n, ((sortedDiagram f).rowLen k) ^ 2 = ∑ i : Fin n, (f i) ^ 2 := by
  have hlen : ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).length = n :=
    (List.mergeSort_perm _ _).length_eq.trans List.length_ofFn
  have hrow_eq : ∀ i : Fin n, (sortedDiagram f).rowLen i.val =
      ((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a)))[i.val]'(hlen.symm ▸ i.isLt) :=
    fun i ↦ rowLen_sortedDiagram f i
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hrow_eq]
  have hperm := List.mergeSort_perm (List.ofFn f) (fun a b ↦ decide (b ≤ a))
  have hsq : (∑ i : Fin n,
      (((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a)))[i.val]'(hlen.symm ▸ i.isLt)) ^ 2) =
      (((List.ofFn f).mergeSort (fun a b ↦ decide (b ≤ a))).map (· ^ 2)).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp
  rw [hsq, (hperm.map (· ^ 2)).sum_eq, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **Finite-grid nested-rows theorem**: for any family of subsets `R : Fin n → Finset (Fin n)`,
the sorted diagram of column cardinalities equals the transpose of the sorted diagram of row
cardinalities if and only if the rows `R i` are pairwise comparable under `⊆`. -/
theorem sortedDiagram_colCount_eq_transpose_iff_nested (R : Fin n → Finset (Fin n)) :
    sortedDiagram (fun v : Fin n ↦ (Finset.univ.filter fun i : Fin n ↦ v ∈ R i).card) =
        (sortedDiagram (fun i : Fin n ↦ (R i).card)).transpose ↔
      ∀ i₁ i₂ : Fin n, R i₁ ⊆ R i₂ ∨ R i₂ ⊆ R i₁ := by
  let rowCount : Fin n → ℕ := fun i ↦ (R i).card
  let colCount : Fin n → ℕ := fun v ↦ (Finset.univ.filter fun i : Fin n ↦ v ∈ R i).card
  have hrow_le : ∀ i, rowCount i ≤ n :=
    fun i ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcol_le : ∀ v, colCount v ≤ n :=
    fun v ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  constructor
  · intro heq i₁ i₂
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, (R i ∩ R j).card =
        ∑ i : Fin n, ∑ j : Fin n, min (rowCount i) (rowCount j) := by
      calc ∑ i : Fin n, ∑ j : Fin n, (R i ∩ R j).card
          = ∑ v : Fin n, (colCount v) ^ 2 := (sum_colCount_sq_eq_sum_card_inter R).symm
        _ = ∑ k ∈ Finset.range n, ((sortedDiagram colCount).rowLen k) ^ 2 :=
            (sum_sq_sortedDiagram_rowLen_eq colCount).symm
        _ = ∑ k ∈ Finset.range n, ((sortedDiagram rowCount).colLen k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [heq, YoungDiagram.rowLen_transpose]
        _ = ∑ i : Fin n, ∑ j : Fin n, min (rowCount i) (rowCount j) :=
            sum_colLen_sq_eq_sum_min rowCount hrow_le
    have hterm_le : ∀ i j : Fin n, (R i ∩ R j).card ≤ min (rowCount i) (rowCount j) :=
      fun i j ↦ le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right)
    have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (∑ j : Fin n, (R i ∩ R j).card) = ∑ j : Fin n, min (rowCount i) (rowCount j) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j).mp hsum_eq
    have heq12 : (R i₁ ∩ R i₂).card = min (rowCount i₁) (rowCount i₂) :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le i₁ j).mp
        (hall_eq i₁ (Finset.mem_univ _)) i₂ (Finset.mem_univ _)
    rcases le_total (rowCount i₁) (rowCount i₂) with hle | hle
    · rw [min_eq_left hle] at heq12
      exact Or.inl (Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left heq12.ge))
    · rw [min_eq_right hle] at heq12
      exact Or.inr (Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right heq12.ge))
  · intro hnest
    let ord : List (Fin n) :=
      (List.finRange n).mergeSort (fun i j ↦ decide (rowCount j ≤ rowCount i))
    have hord_perm : ord.Perm (List.finRange n) := List.mergeSort_perm _ _
    have hord_len : ord.length = n := hord_perm.length_eq.trans List.length_finRange
    have hord_pw : ord.Pairwise (fun i j ↦ rowCount j ≤ rowCount i) :=
      (List.pairwise_mergeSort (l := List.finRange n)
        (le := fun i j ↦ decide (rowCount j ≤ rowCount i))
        (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
        (fun a b ↦ by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact le_total (rowCount b) (rowCount a))).imp
        fun h ↦ by simp only [decide_eq_true_eq] at h; exact h
    let ordFun : Fin n → Fin n := fun q ↦ ord[q.val]'(hord_len.symm ▸ q.isLt)
    have hord_anti : Antitone (fun q : Fin n ↦ rowCount (ordFun q)) := fun p q hpq ↦
      hord_pw.rel_get_of_le (a := ⟨p.val, hord_len.symm ▸ p.isLt⟩)
        (b := ⟨q.val, hord_len.symm ▸ q.isLt⟩) hpq
    have hsubset_of_le : ∀ {a b : Fin n}, rowCount b ≤ rowCount a → R b ⊆ R a := by
      intro a b hba
      rcases hnest a b with hab | hba'
      · exact (Finset.eq_of_subset_of_card_le hab hba).symm.subset
      · exact hba'
    have hrow_map : (ord.map rowCount).Perm (List.ofFn rowCount) := by
      have hof : List.ofFn rowCount = (List.finRange n).map rowCount :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hof]
      exact hord_perm.map rowCount
    have hlist_eq : ord.map rowCount =
        (List.ofFn rowCount).mergeSort (fun a b ↦ decide (b ≤ a)) := by
      refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hba hab) ?_ ?_
        (hrow_map.trans (List.mergeSort_perm _ _).symm)
      · exact pairwise_map.mpr hord_pw
      · exact (sortedList_sortedGE rowCount).pairwise
    have hord_get : ∀ k : Fin n, (sortedDiagram rowCount).rowLen k.val = rowCount (ordFun k) := by
      intro k
      rw [rowLen_sortedDiagram rowCount k]
      have hget := congrArg (fun l : List ℕ ↦ l[k.val]?) hlist_eq
      have hlen_ms : ((List.ofFn rowCount).mergeSort (fun a b ↦ decide (b ≤ a))).length = n :=
        (List.mergeSort_perm _ _).length_eq.trans List.length_ofFn
      rw [getElem?_map, getElem?_eq_getElem (hord_len.symm ▸ k.isLt),
        getElem?_eq_getElem (hlen_ms.symm ▸ k.isLt), Option.map_some, Option.some.injEq] at hget
      simpa [ordFun] using hget.symm
    have hordFun_inj : Function.Injective ordFun := by
      intro p q hpq
      have hnd : ord.Nodup := hord_perm.nodup_iff.mpr (List.nodup_finRange n)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpq)
    have hordFun_bij : Function.Bijective ordFun :=
      (Fintype.bijective_iff_injective_and_card ordFun).mpr ⟨hordFun_inj, rfl⟩
    let ordEquiv : Fin n ≃ Fin n := Equiv.ofBijective ordFun hordFun_bij
    have hcol_eq : ∀ k : ℕ,
        (sortedDiagram colCount).colLen k = (sortedDiagram rowCount).rowLen k := by
      intro k
      rw [colLen_sortedDiagram]
      by_cases hk : k < n
      · rw [hord_get ⟨k, hk⟩]
        have hiff : ∀ v : Fin n, k < colCount v ↔ v ∈ R (ordFun ⟨k, hk⟩) := by
          intro v
          have hcard_ord : colCount v =
              (Finset.univ.filter fun q : Fin n ↦ v ∈ R (ordFun q)).card := by
            rw [show colCount v = (Finset.univ.filter fun i : Fin n ↦ v ∈ R i).card from rfl]
            refine (Finset.card_bij (fun q _ ↦ ordEquiv q) ?_ ?_ ?_).symm
            · intro q hq; simpa [ordEquiv] using hq
            · intro a _ b _ hab; exact ordEquiv.injective hab
            · intro i hi
              refine ⟨ordEquiv.symm i, ?_, ordEquiv.apply_symm_apply i⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have happ : ordFun (ordEquiv.symm i) = i := ordEquiv.apply_symm_apply i
              rwa [happ]
          constructor
          · intro hlt
            by_contra hv
            have hsub : (Finset.univ.filter fun q : Fin n ↦ v ∈ R (ordFun q)) ⊆
                Finset.univ.filter fun q : Fin n ↦ q.val < k := by
              intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              by_contra hkq
              exact hv (hsubset_of_le (hord_anti (Nat.le_of_not_gt hkq)) hq)
            have hle_card := hcard_ord ▸ Finset.card_le_card hsub
            rw [Fin.card_filter_val_lt] at hle_card
            have : min k n ≤ k := Nat.min_le_left k n
            omega
          · intro hv
            have hsub : (Finset.univ.filter fun q : Fin n ↦ q.val ≤ k) ⊆
                Finset.univ.filter fun q : Fin n ↦ v ∈ R (ordFun q) := by
              intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact hsubset_of_le (hord_anti hq) hv
            have hle_card : k + 1 ≤
                (Finset.univ.filter fun q : Fin n ↦ q.val ≤ k).card := by
              have hfilt : (Finset.univ.filter fun q : Fin n ↦ q.val ≤ k) =
                  Finset.univ.filter fun q : Fin n ↦ q.val < k + 1 := by
                ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
              rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
            have := hle_card.trans (Finset.card_le_card hsub)
            omega
        rw [Finset.filter_congr fun v _ ↦ hiff v]
        simp [rowCount]
      · have hle : n ≤ k := Nat.le_of_not_gt hk
        rw [rowLen_sortedDiagram_eq_zero_of_le rowCount hle, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro v _ hv
        exact absurd (hv.trans_le (hcol_le v)) hk
    refine YoungDiagram.ext (Finset.ext fun ⟨r, k⟩ ↦ ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hcol_eq]
    rfl

/-- Non-nesting of the rows of `rotheDiagram σ` is equivalent to `σ` avoiding `2143`. -/
theorem rotheRow_nested_iff_avoidsPattern_perm2143 (σ : Equiv.Perm (Fin n)) :
    (∀ i₁ i₂ : Fin n, rotheRow σ i₁ ⊆ rotheRow σ i₂ ∨ rotheRow σ i₂ ⊆ rotheRow σ i₁) ↔
      σ.AvoidsPattern PatternPerm.perm2143 := by
  rw [Equiv.Perm.avoidsPattern_perm2143_iff]
  constructor
  · intro hnest a b c d hab hbc hcd ⟨hba, had, hdc⟩
    rcases hnest a c with hac | hca
    · have hmem : σ b ∈ rotheRow σ a := mem_rotheRow_iff.mpr ⟨hba, by simpa using hab⟩
      have hbad := mem_rotheRow_iff.mp (hac hmem)
      exact lt_asymm hbc (by simpa using hbad.2)
    · have hmem : σ d ∈ rotheRow σ c := mem_rotheRow_iff.mpr ⟨hdc, by simpa using hcd⟩
      have hbad := mem_rotheRow_iff.mp (hca hmem)
      exact lt_asymm had hbad.1
  · intro hav i₁ i₂
    by_contra hcon
    simp only [not_or, Finset.not_subset] at hcon
    obtain ⟨⟨v₁, hv₁, hv₁'⟩, ⟨v₂, hv₂, hv₂'⟩⟩ := hcon
    rw [mem_rotheRow_iff] at hv₁ hv₁' hv₂ hv₂'
    let j₁ := σ.symm v₁
    let j₂ := σ.symm v₂
    have hj₁ : σ j₁ = v₁ := σ.apply_symm_apply v₁
    have hj₂ : σ j₂ = v₂ := σ.apply_symm_apply v₂
    have hi_ne : i₁ ≠ i₂ := by rintro rfl; exact hv₁' hv₁
    rcases lt_or_gt_of_ne hi_ne with h12 | h21
    · have hi1_j2 : i₁ < j₂ := h12.trans hv₂.2
      have hσ1_v2 : σ i₁ < v₂ := by
        have hnot : ¬ v₂ < σ i₁ := fun h ↦ hv₂' ⟨h, hi1_j2⟩
        have hne : σ i₁ ≠ v₂ := fun h ↦ (ne_of_lt hi1_j2) (σ.injective (h.trans hj₂.symm))
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      have hv1_σ2 : v₁ < σ i₂ := hv₁.1.trans (hσ1_v2.trans hv₂.1)
      have hj1_i2 : j₁ < i₂ := by
        have hnot : ¬ i₂ < j₁ := fun h ↦ hv₁' ⟨hv1_σ2, h⟩
        have hne : j₁ ≠ i₂ := fun h ↦ (ne_of_lt hv1_σ2) (by rw [← hj₁, h])
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      exact hav i₁ j₁ i₂ j₂ hv₁.2 hj1_i2 hv₂.2 ⟨hj₁.symm ▸ hv₁.1, hj₂ ▸ hσ1_v2, hj₂ ▸ hv₂.1⟩
    · have hi2_j1 : i₂ < j₁ := h21.trans hv₁.2
      have hσ2_v1 : σ i₂ < v₁ := by
        have hnot : ¬ v₁ < σ i₂ := fun h ↦ hv₁' ⟨h, hi2_j1⟩
        have hne : σ i₂ ≠ v₁ := fun h ↦ (ne_of_lt hi2_j1) (σ.injective (h.trans hj₁.symm))
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      have hv2_σ1 : v₂ < σ i₁ := hv₂.1.trans (hσ2_v1.trans hv₁.1)
      have hj2_i1 : j₂ < i₁ := by
        have hnot : ¬ i₁ < j₂ := fun h ↦ hv₂' ⟨hv2_σ1, h⟩
        have hne : j₂ ≠ i₁ := fun h ↦ (ne_of_lt hv2_σ1) (by rw [← hj₂, h])
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      exact hav i₂ j₂ i₁ j₁ hv₂.2 hj2_i1 hv₁.2 ⟨hj₂.symm ▸ hv₂.1, hj₁ ▸ hσ2_v1, hj₁ ▸ hv₁.1⟩

/-- **Lascoux--Schützenberger Lemma 2.3**: for any `σ : Equiv.Perm (Fin n)`, the left inversion
diagram equals the transpose of the right inversion diagram if and only if `σ` avoids `2143`. -/
theorem leftInversionDiagram_eq_transpose_rightInversionDiagram_iff (σ : Equiv.Perm (Fin n)) :
    leftInversionDiagram σ = (rightInversionDiagram σ).transpose ↔
      σ.AvoidsPattern PatternPerm.perm2143 := by
  have hcol :
      sortedDiagram (fun v : Fin n ↦ (Finset.univ.filter fun i : Fin n ↦ v ∈ rotheRow σ i).card) =
        leftInversionDiagram σ := by
    have hfun :
        (fun v : Fin n ↦ (Finset.univ.filter fun i : Fin n ↦ v ∈ rotheRow σ i).card) =
          leftInvCode σ ∘ σ.symm := by
      ext v
      have hset : (Finset.univ.filter fun i : Fin n ↦ v ∈ rotheRow σ i) = rotheCol σ v := by
        ext i; simp [mem_rotheRow_iff, mem_rotheCol_iff]
      rw [hset, card_rotheCol, Function.comp_apply]
    rw [hfun, leftInversionDiagram_def]
    exact sortedDiagram_comp_equiv (leftInvCode σ) σ.symm
  have hrow :
      sortedDiagram (fun i : Fin n ↦ (rotheRow σ i).card) = rightInversionDiagram σ := by
    have hfun : (fun i : Fin n ↦ (rotheRow σ i).card) = Equiv.Perm.lehmerCode σ :=
      funext (card_rotheRow σ)
    rw [hfun, rightInversionDiagram_def]
  rw [← hcol, ← hrow, sortedDiagram_colCount_eq_transpose_iff_nested,
    rotheRow_nested_iff_avoidsPattern_perm2143]

end RotheAndLascouxSchutzenberger

/-! ### Dominant (`132`-Avoiding) and `213`-Avoiding Bridges -/

section DominantAndPatternBridges

variable {n : ℕ}

private theorem antitone_lehmerCode_of_avoids_perm132 {σ : Equiv.Perm (Fin n)}
    (h : σ.AvoidsPattern PatternPerm.perm132) : Antitone (Equiv.Perm.lehmerCode σ) := by
  rw [Equiv.Perm.avoidsPattern_perm132_iff] at h
  intro i₁ i₂ hi
  rw [Equiv.Perm.lehmerCode_def, Equiv.Perm.lehmerCode_def]
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  refine ⟨hi.trans_lt hk.1, ?_⟩
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact hk.2
  · by_contra hle
    have hnot := not_lt.mp hle
    rcases eq_or_lt_of_le hnot with heq | hlt1
    · exact absurd (σ.injective heq) (ne_of_lt (hlt.trans hk.1))
    · exact h i₁ i₂ k hlt hk.1 ⟨hlt1, hk.2⟩

private theorem avoids_perm132_of_antitone_lehmerCode {σ : Equiv.Perm (Fin n)}
    (h : Antitone (Equiv.Perm.lehmerCode σ)) : σ.AvoidsPattern PatternPerm.perm132 := by
  rw [Equiv.Perm.avoidsPattern_perm132_iff]
  intro i j k hij hjk ⟨hik, hkj⟩
  -- Minimize `j - i` among all `132` triples `(i, j, k)` to obtain `j = i + 1` or `∃ m`!
  suffices H : ∀ d : ℕ, ∀ i j k : Fin n, j.val - i.val = d → i < j → j < k →
      σ i < σ k → σ k < σ j → False from H (j.val - i.val) i j k rfl hij hjk hik hkj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j k hd hij hjk hik hkj
    by_cases hgap : ∃ m : Fin n, i < m ∧ m < j
    · obtain ⟨m, him, hmj⟩ := hgap
      rcases lt_trichotomy (σ m) (σ i) with hmi | hmi | hmi
      · exact ih (j.val - m.val) (by omega) m j k rfl hmj hjk (hmi.trans hik) hkj
      · exact absurd (σ.injective hmi) (ne_of_lt him).symm
      · rcases lt_trichotomy (σ m) (σ k) with hmk | hmk | hmk
        · exact ih (j.val - m.val) (by omega) m j k rfl hmj hjk hmk hkj
        · exact absurd (σ.injective hmk) (ne_of_lt (hmj.trans hjk))
        · exact ih (m.val - i.val) (by omega) i m k rfl him (hmj.trans hjk) hik hmk
    · push Not at hgap
      have hsub : (Finset.univ.filter fun m : Fin n ↦ i < m ∧ σ m < σ i) ⊂
          Finset.univ.filter fun m : Fin n ↦ j < m ∧ σ m < σ j := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun m hm ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          have hm_ne_j : m ≠ j := fun hmj ↦ lt_asymm (hik.trans hkj) (hmj ▸ hm.2)
          have hjm : j < m := by
            by_contra hle
            exact absurd (lt_of_le_of_ne (not_lt.mp hle) hm_ne_j) (not_lt.mpr (hgap m hm.1))
          exact ⟨hjm, hm.2.trans (hik.trans hkj)⟩
        · have hk_mem : k ∈ Finset.univ.filter fun m : Fin n ↦ j < m ∧ σ m < σ j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hkj⟩
          rw [← heq] at hk_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
          exact lt_asymm hik hk_mem.2
      have hlt_card : Equiv.Perm.lehmerCode σ i < Equiv.Perm.lehmerCode σ j := by
        rw [Equiv.Perm.lehmerCode_def, Equiv.Perm.lehmerCode_def]
        exact Finset.card_lt_card hsub
      exact absurd (h hij.le) (not_le_of_gt hlt_card)

/-- A permutation on `Fin n` is **dominant** (`Antitone (Equiv.Perm.lehmerCode σ)`) if and only if
it
avoids the pattern `132`. -/
theorem antitone_lehmerCode_iff_avoidsPattern_perm132 (σ : Equiv.Perm (Fin n)) :
    Antitone (Equiv.Perm.lehmerCode σ) ↔ σ.AvoidsPattern PatternPerm.perm132 :=
  ⟨avoids_perm132_of_antitone_lehmerCode, antitone_lehmerCode_of_avoids_perm132⟩

/-- Every `132`-avoiding (dominant) permutation avoids `2143`. -/
theorem avoidsPattern_perm2143_of_avoidsPattern_perm132 {σ : Equiv.Perm (Fin n)}
    (h : σ.AvoidsPattern PatternPerm.perm132) : σ.AvoidsPattern PatternPerm.perm2143 :=
  h.mono_right (by decide : PatternPerm.perm132 ≤ PatternPerm.perm2143)

/-- Every `213`-avoiding permutation avoids `2143`. -/
theorem avoidsPattern_perm2143_of_avoidsPattern_perm213 {σ : Equiv.Perm (Fin n)}
    (h : σ.AvoidsPattern PatternPerm.perm213) : σ.AvoidsPattern PatternPerm.perm2143 :=
  h.mono_right (by decide : PatternPerm.perm213 ≤ PatternPerm.perm2143)

end DominantAndPatternBridges

end EdelmanGreene

