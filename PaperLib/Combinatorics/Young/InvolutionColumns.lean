module

public import PaperLib.Combinatorics.Young.InvolutionRSK
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Odd Columns of Involution Robinson--Schensted Shapes

This module defines the odd-column count `YoungDiagram.numOddCols` of a Young diagram and proves
**Schützenberger's Odd-Column Theorem for Involutions**: for every involution
`σ : Equiv.Perm (Fin n)` (`σ * σ = 1`, equivalently `Function.Involutive σ`), the number of
odd-length columns in the Young diagram of its Robinson--Schensted shape `(TauCeti.rsk n σ).1`
equals the number of fixed points of `σ` (equivalently `σ.partition.parts.count 1` or
`σ.fullCycleType.count 1`).

The proof uses Fomin's growth-diagram diagonal induction on `w = List.ofFn σ`. Letting `G(i, k)`
be the insertion tableau of the subword of `w.take i` of letters `< k`, `G(0, 0)` is empty and
passing from `G(m, m)` to `G(m + 1, m + 1)` splits into three cases: (1) if `m < σ m`,
`G(m + 1, m + 1) = G(m, m)`; (2) if `σ m = m`, `G(m + 1, m + 1)` adds an addable cell in even row
`0`, incrementing both `numOddCols` and the fixed-point count by `1`; (3) if `σ m < m`, Fomin's
local rule for `σ⁻¹ = σ` matches the row of `m` in `G(m, m + 1)` with
`r = TauCeti.rowInsertIndex w[m] G(m, m)`, so `TauCeti.rowInsert_appendToRow` adds one cell in row
`r` and one in row `r + 1`, whose opposite parities leave `numOddCols` unchanged.

## Main declarations

- `YoungDiagram.numOddCols`, `YoungDiagram.numOddCols_def`, `YoungDiagram.numOddCols_bot`,
  `YoungDiagram.numOddCols_le_rowLen_zero`, `YoungDiagram.numOddCols_eq_card_filter_range`:
  odd-column count of a Young diagram and range-extension invariance.
- `YoungDiagram.numOddCols_eq_card_filter_rowLens`,
  `YoungDiagram.numOddCols_eq_card_filter_transpose_rowLens`, `YoungDiagram.numOddCols_mod_two`,
  `YoungDiagram.even_numOddCols_iff`, `YoungDiagram.odd_numOddCols_iff`: row-length, transpose,
  and mod-`2` parity characterizations.
- `YoungDiagram.IsAddable.numOddCols_addCell_of_even`,
  `YoungDiagram.IsAddable.numOddCols_addCell_of_odd`: single-cell parity transitions.
- `Equiv.Perm.numOddCols_ofPartition_rsk_of_mul_self_eq_one`,
  `Equiv.Perm.numOddCols_ofPartition_rsk_eq_count_one_of_mul_self_eq_one`,
  `Equiv.Perm.numOddCols_rsk_eq_count_one_fullCycleType`,
  `Equiv.Perm.numOddCols_ofPartition_rsk_of_involutive`,
  `Equiv.Perm.numOddCols_ofPartition_rsk_eq_count_one_of_involutive`,
  `Equiv.Perm.card_fixed_rskInvolutionEquiv_symm`,
  `Equiv.Perm.card_fixed_rskInvolutionShapeEquiv_symm`: Schützenberger's theorem for involutions
  and standard Young tableau corollaries.
- `Equiv.Perm.numOddCols_rsk_swap_four`, `Equiv.Perm.numOddCols_rsk_doubleSwap_four`,
  `Equiv.Perm.numOddCols_rsk_revPerm_four`, `Equiv.Perm.exists_numOddCols_rsk_ne_card_fixed_four`:
  concrete `Fin 4` involution examples and a `4`-cycle counterexample without the involution
  hypothesis.

## References

* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117--128.
* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5--45.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.13.
* Martha Du Preez, William Q. Erickson, Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, et
  al., *Robinson-Schensted shapes arising from cycle decompositions*, arXiv:2412.18058 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

/-! ### Odd-column counts of Young diagrams -/

/-- The number of odd-length columns of a Young diagram `μ`, counted over the non-empty columns
`j < μ.rowLen 0` (every column `j ≥ μ.rowLen 0` has length `0`, which is even). -/
@[expose]
def numOddCols (μ : YoungDiagram) : ℕ :=
  ((Finset.range (μ.rowLen 0)).filter (fun j ↦ Odd (μ.colLen j))).card

/-- Unfolds `YoungDiagram.numOddCols` as the cardinality of
`{j < μ.rowLen 0 | Odd (μ.colLen j)}`. -/
theorem numOddCols_def (μ : YoungDiagram) :
    μ.numOddCols = ((Finset.range (μ.rowLen 0)).filter (fun j ↦ Odd (μ.colLen j))).card := rfl

/-- The empty Young diagram has zero odd-length columns. -/
@[simp, grind =]
theorem numOddCols_bot : (⊥ : YoungDiagram).numOddCols = 0 := by
  simp only [numOddCols_def, rowLen_bot, Finset.range_zero, Finset.filter_empty,
    Finset.card_empty]

/-- The number of odd-length columns of `μ` is at most the length `μ.rowLen 0` of its top row. -/
theorem numOddCols_le_rowLen_zero (μ : YoungDiagram) : μ.numOddCols ≤ μ.rowLen 0 := by
  rw [numOddCols_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private theorem colLen_eq_zero_of_rowLen_zero_le {μ : YoungDiagram} {j : ℕ}
    (hj : μ.rowLen 0 ≤ j) : μ.colLen j = 0 := by
  rw [← rowLen_transpose]
  exact rowLen_eq_zero_iff.mpr (by simpa only [colLen_transpose] using hj)

/-- Because `μ.colLen j = 0` is even for every `j ≥ μ.rowLen 0`, `μ.numOddCols` equals the count
of odd-length columns below any bound `N ≥ μ.rowLen 0`. -/
theorem numOddCols_eq_card_filter_range {μ : YoungDiagram} {N : ℕ} (hN : μ.rowLen 0 ≤ N) :
    μ.numOddCols = ((Finset.range N).filter (fun j ↦ Odd (μ.colLen j))).card := by
  rw [numOddCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hj, ho⟩ ↦ ⟨hj.trans_le hN, ho⟩, fun ⟨_, ho⟩ ↦ ⟨?_, ho⟩⟩
  by_contra hge
  exact Nat.not_odd_zero (colLen_eq_zero_of_rowLen_zero_le (Nat.le_of_not_lt hge) ▸ ho)

private theorem colLen_eq_length_filter_rowLens (μ : YoungDiagram) (j : ℕ) :
    μ.colLen j = (μ.rowLens.filter (fun r ↦ j < r)).length := by
  have hrange : (Finset.range (μ.colLen 0)).filter (fun i ↦ j < μ.rowLen i) =
      Finset.range (μ.colLen j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen]
    exact ⟨And.right, fun h ↦ ⟨μ.up_left_mem le_rfl j.zero_le h, h⟩⟩
  have hcard := μ.card_filter_coe_rowLens (fun r ↦ j < r)
  rw [hrange, Finset.card_range] at hcard
  simpa only [Multiset.filter_coe, Multiset.coe_card] using hcard.symm

/-- Expresses `μ.numOddCols` purely in terms of the row-length list `μ.rowLens`. -/
theorem numOddCols_eq_card_filter_rowLens (μ : YoungDiagram) :
    μ.numOddCols = ((Finset.range (μ.rowLens.headD 0)).filter
      (fun j ↦ Odd (μ.rowLens.filter (fun r ↦ j < r)).length)).card := by
  have hhead : μ.rowLens.headD 0 = μ.rowLen 0 := by
    rw [← μ.getD_rowLens 0]; cases μ.rowLens <;> rfl
  rw [hhead, numOddCols_def]; congr 1; ext j
  simp only [Finset.mem_filter, colLen_eq_length_filter_rowLens]

/-- `μ.numOddCols` equals the number of odd parts in the row-length multiset of `μ.transpose`. -/
theorem numOddCols_eq_card_filter_transpose_rowLens (μ : YoungDiagram) :
    μ.numOddCols = ((μ.transpose.rowLens : Multiset ℕ).filter Odd).card := by
  rw [card_filter_coe_rowLens, colLen_transpose, numOddCols_def]
  simp only [rowLen_transpose]

/-- The number of odd-length columns of `μ` has the same parity modulo `2` as the cell count
`μ.card`. -/
theorem numOddCols_mod_two (μ : YoungDiagram) : μ.numOddCols % 2 = μ.card % 2 := by
  have hcard : μ.card = ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j := by
    rw [← μ.card_transpose, μ.transpose.card_eq_sum_range_rowLen le_rfl, colLen_transpose]
    exact Finset.sum_congr rfl fun j _ ↦ rowLen_transpose μ j
  have hsum : ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j % 2 = μ.numOddCols := by
    rw [numOddCols_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases ho : Odd (μ.colLen j)
    · simp only [ho, ↓reduceIte, Nat.odd_iff.mp ho]
    · simp only [ho, ↓reduceIte, Nat.mod_two_ne_one.mp (mt Nat.odd_iff.mpr ho)]
  rw [hcard, Finset.sum_nat_mod, hsum]

/-- `μ.numOddCols` is even if and only if `μ.card` is even. -/
theorem even_numOddCols_iff (μ : YoungDiagram) : Even μ.numOddCols ↔ Even μ.card := by
  rw [Nat.even_iff, Nat.even_iff, numOddCols_mod_two]

/-- `μ.numOddCols` is odd if and only if `μ.card` is odd. -/
theorem odd_numOddCols_iff (μ : YoungDiagram) : Odd μ.numOddCols ↔ Odd μ.card := by
  rw [Nat.odd_iff, Nat.odd_iff, numOddCols_mod_two]

namespace IsAddable

private theorem addCell_bounds {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsAddable c) :
    (μ.addCell c).rowLen 0 ≤ μ.rowLen 0 + 1 ∧ c.2 < μ.rowLen 0 + 1 :=
  ⟨by rw [hc.rowLen_addCell]; split_ifs <;> omega,
    Nat.lt_succ_of_le (hc.snd_eq_rowLen ▸ μ.rowLen_anti 0 c.1 (Nat.zero_le _))⟩

/-- Adding an addable cell `c` in an even row `c.1` increases `numOddCols` by `1`, because column
`c.2` changes height from `c.1` (even) to `c.1 + 1` (odd) while all other columns keep their
heights. -/
theorem numOddCols_addCell_of_even {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsAddable c)
    (he : Even c.1) : (μ.addCell c).numOddCols = μ.numOddCols + 1 := by
  obtain ⟨hNν, hc2⟩ := hc.addCell_bounds
  rw [numOddCols_eq_card_filter_range hNν, numOddCols_eq_card_filter_range (Nat.le_succ _),
    ← Finset.card_insert_of_notMem (a := c.2) (by
      rw [Finset.mem_filter, ← hc.fst_eq_colLen]
      exact fun ⟨_, ho⟩ ↦ Nat.not_odd_iff_even.mpr he ho)]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hc.colLen_addCell]
  by_cases hj : c.2 = j
  · subst hj; simp only [← hc.fst_eq_colLen, ↓reduceIte, true_or, iff_true]
    exact ⟨hc2, he.add_one⟩
  · simp only [hj, ↓reduceIte, Ne.symm hj, false_or]

/-- Adding an addable cell `c` in an odd row `c.1` decreases `numOddCols` by `1` (stated
subtraction-freely as `(μ.addCell c).numOddCols + 1 = μ.numOddCols`), because column `c.2` changes
height from `c.1` (odd) to `c.1 + 1` (even). -/
theorem numOddCols_addCell_of_odd {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsAddable c)
    (ho : Odd c.1) : (μ.addCell c).numOddCols + 1 = μ.numOddCols := by
  obtain ⟨hNν, hc2⟩ := hc.addCell_bounds
  rw [numOddCols_eq_card_filter_range hNν, numOddCols_eq_card_filter_range (Nat.le_succ _),
    ← Finset.card_insert_of_notMem (a := c.2) (by
      rw [Finset.mem_filter, hc.colLen_addCell, ite_eq_left rfl, ← hc.fst_eq_colLen]
      exact fun ⟨_, ho'⟩ ↦ Nat.not_odd_iff_even.mpr (ho.add_odd odd_one) ho')]
  symm; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hc.colLen_addCell]
  by_cases hj : c.2 = j
  · subst hj; simp only [← hc.fst_eq_colLen, true_or, iff_true]; exact ⟨hc2, ho⟩
  · simp only [hj, ↓reduceIte, Ne.symm hj, false_or]

end IsAddable

private theorem isAddable_and_eq_addCell_of_rowLen_eq {μ ν : YoungDiagram} {r : ℕ}
    (h : ∀ i, ν.rowLen i = μ.rowLen i + if i = r then 1 else 0) :
    μ.IsAddable (r, μ.rowLen r) ∧ ν = μ.addCell (r, μ.rowLen r) := by
  have hc : μ.IsAddable (r, μ.rowLen r) := by
    rw [isAddable_iff_rowLen]; refine ⟨rfl, fun i' hi' ↦ ?_⟩
    have hle := ν.rowLen_anti i' (i' + 1) (Nat.le_succ i')
    rw [h (i' + 1), h i', hi'] at hle; rw [hi']; split_ifs at hle <;> omega
  refine ⟨hc, rowLen_injective (funext fun i ↦ ?_)⟩
  rw [h i, hc.rowLen_addCell]; dsimp only; split_ifs <;> omega

private theorem numOddCols_eq_succ_of_rowLen_eq {μ ν : YoungDiagram} {r : ℕ}
    (h : ∀ i, ν.rowLen i = μ.rowLen i + if i = r then 1 else 0) (hr : Even r) :
    ν.numOddCols = μ.numOddCols + 1 := by
  obtain ⟨hc, rfl⟩ := isAddable_and_eq_addCell_of_rowLen_eq h
  exact hc.numOddCols_addCell_of_even hr

private theorem numOddCols_eq_of_two_rowLen_steps {μ ξ ν : YoungDiagram} {r : ℕ}
    (h₁ : ∀ i, ξ.rowLen i = μ.rowLen i + if i = r then 1 else 0)
    (h₂ : ∀ i, ν.rowLen i = ξ.rowLen i + if i = r + 1 then 1 else 0) :
    ν.numOddCols = μ.numOddCols := by
  obtain ⟨hc₁, rfl⟩ := isAddable_and_eq_addCell_of_rowLen_eq h₁
  obtain ⟨hc₂, rfl⟩ := isAddable_and_eq_addCell_of_rowLen_eq h₂
  rcases Nat.even_or_odd r with hr | hr
  · have := hc₁.numOddCols_addCell_of_even hr; have := hc₂.numOddCols_addCell_of_odd hr.add_one
    omega
  · have := hc₁.numOddCols_addCell_of_odd hr
    have := hc₂.numOddCols_addCell_of_even (hr.add_odd odd_one); omega

end YoungDiagram

namespace Equiv.Perm

open List TauCeti

/-! ### Fomin's growth diagram for involutions -/

section GrowthDiagram

variable {n : ℕ}

private def invGrowth (w : List (Fin n)) (i k : ℕ) : List (List (Fin n)) :=
  (robinsonSchensted ((w.take i).filter fun x : Fin n ↦ (x : ℕ) < k)).1

private theorem isTableauRows_invGrowth (w : List (Fin n)) (i k : ℕ) :
    (invGrowth w i k).IsTableauRows := isTableauRows_robinsonSchensted_fst _

private def invGrowthShape (w : List (Fin n)) (i k : ℕ) : YoungDiagram :=
  (invGrowth w i k).tableauShape (isTableauRows_invGrowth w i k)

private def invHLabel (w : List (Fin n)) (i k : ℕ) : Option ℕ :=
  (w[i]?.filter fun x : Fin n ↦ (x : ℕ) < k).map fun x ↦ rowInsertIndex x (invGrowth w i k)

private def invVLabel (w : List (Fin n)) (i : ℕ) (k : Fin n) : Option ℕ :=
  (invGrowth w i (k + 1)).findIdx? fun row ↦ k ∈ row

private def invGrowthRule (b : Bool) (bot left : Option ℕ) : Option ℕ × Option ℕ :=
  if b then (some 0, some 0) else
    match bot, left with
    | some r, some s => if r = s then (some (r + 1), some (r + 1)) else (some r, some s)
    | bot, left => (bot, left)

private theorem invGrowthRule_swap (b : Bool) (bot left : Option ℕ) :
    invGrowthRule b left bot = (invGrowthRule b bot left).swap := by
  unfold invGrowthRule; cases b
  · rcases bot with _ | r <;> rcases left with _ | s <;> simp [eq_comm]
    split_ifs <;> simp_all
  · simp

private theorem rowLen_invGrowthShape (w : List (Fin n)) (i k t : ℕ) :
    (invGrowthShape w i k).rowLen t = ((invGrowth w i k).getD t []).length := by
  rw [← YoungDiagram.getD_rowLens, invGrowthShape, rowLens_tableauShape,
    ← getD_map (invGrowth w i k) [] length]; rfl

private theorem mem_flatten_invGrowth_iff {w : List (Fin n)} {i k : ℕ} {x : Fin n} :
    x ∈ (invGrowth w i k).flatten ↔ x ∈ w.take i ∧ (x : ℕ) < k := by
  rw [invGrowth, (flatten_robinsonSchensted_fst_perm _).mem_iff, mem_filter, decide_eq_true_iff]

private theorem invGrowth_zero_left (w : List (Fin n)) (k : ℕ) : invGrowth w 0 k = [] := by
  simp only [invGrowth, take_zero, filter_nil, robinsonSchensted_nil]

private theorem invGrowth_succ_left (w : List (Fin n)) {i : ℕ} (hi : i < w.length) (k : ℕ) :
    invGrowth w (i + 1) k =
      if (w[i] : ℕ) < k then rowInsert w[i] (invGrowth w i k) else invGrowth w i k := by
  rw [invGrowth, invGrowth, show w.take (i + 1) = w.take i ++ [w[i]] by simp, filter_append]
  split_ifs with h <;> simp [h]

private theorem invGrowth_succ_left_of_le (w : List (Fin n)) {i : ℕ} (hi : w.length ≤ i) (k : ℕ) :
    invGrowth w (i + 1) k = invGrowth w i k := by
  rw [invGrowth, invGrowth, take_of_length_le (by omega), take_of_length_le hi]

private theorem forall_mem_flatten_invGrowth_lt (w : List (Fin n)) (i : ℕ) (k : Fin n) :
    ∀ z ∈ (invGrowth w i k).flatten, z < k := fun _ hz ↦
  Fin.lt_def.mpr (mem_flatten_invGrowth_iff.mp hz).2

private theorem forall_mem_headD_invGrowth_le (w : List (Fin n)) (i : ℕ) (k : Fin n) :
    ∀ z ∈ (invGrowth w i k).headD [], z ≤ k := fun z hz ↦
  (forall_mem_flatten_invGrowth_lt w i k z (by cases h : invGrowth w i k <;> simp_all)).le

private theorem invGrowth_succ (w : List (Fin n)) (hw : w.Nodup) (i : ℕ) (k : Fin n) :
    (k ∉ w.take i → invGrowth w i (k + 1) = invGrowth w i k) ∧
      (k ∈ w.take i → ∃ s ≤ (invGrowth w i k).length,
        invGrowth w i (k + 1) = appendToRow k s (invGrowth w i k)) := by
  induction i with
  | zero => simp [invGrowth_zero_left]
  | succ i ih =>
    by_cases hi : i < w.length
    · have hnot : w[i] ∉ w.take i := fun h ↦
        disjoint_take_drop hw le_rfl h (mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩)
      have hA := forall_mem_flatten_invGrowth_lt w i k
      rw [invGrowth_succ_left w hi, invGrowth_succ_left w hi,
        show w.take (i + 1) = w.take i ++ [w[i]] by simp]
      simp only [mem_append, mem_singleton]
      rcases lt_trichotomy (w[i] : ℕ) k with hlt | heq | hgt
      · have hne : k ≠ w[i] := fun h ↦ by simp [h] at hlt
        simp only [hlt, show (w[i] : ℕ) < k + 1 by omega, ↓reduceIte, hne, or_false]
        refine ⟨fun hk ↦ by rw [ih.1 hk], fun hk ↦ ?_⟩
        obtain ⟨s, hs, heq⟩ := ih.2 hk
        exact ⟨if rowInsertIndex w[i] (invGrowth w i k) = s then s + 1 else s,
          le_length_rowInsert _ hs, heq ▸ rowInsert_appendToRow (Fin.lt_def.mpr hlt) hA⟩
      · have hk : w[i] = k := Fin.ext heq
        simp only [heq, lt_irrefl, show (k : ℕ) < k + 1 by omega, ↓reduceIte]
        rw [hk] at hnot ⊢
        simp only [or_true, not_true_eq_false, IsEmpty.forall_iff, forall_const, true_and]
        exact ⟨0, Nat.zero_le _,
          (ih.1 hnot).symm ▸ rowInsert_of_forall_le (forall_mem_headD_invGrowth_le w i k)⟩
      · have hne : k ≠ w[i] := fun h ↦ by simp [h] at hgt
        simp only [show ¬ (w[i] : ℕ) < k by omega, show ¬ (w[i] : ℕ) < k + 1 by omega,
          ↓reduceIte, hne, or_false]
        exact ih
    · have htake : w.take (i + 1) = w.take i := by
        rw [take_of_length_le (by omega), take_of_length_le (by omega)]
      rw [invGrowth_succ_left_of_le w (by omega), invGrowth_succ_left_of_le w (by omega), htake]
      exact ih

private theorem invHLabel_eq (w : List (Fin n)) {i : ℕ} (hi : i < w.length) (k : ℕ) :
    invHLabel w i k =
      if (w[i] : ℕ) < k then some (rowInsertIndex w[i] (invGrowth w i k)) else none := by
  unfold invHLabel; rw [getElem?_eq_getElem hi]
  by_cases h : (w[i] : ℕ) < k <;> simp [Option.filter, h]

private theorem invHLabel_zero (w : List (Fin n)) (i : ℕ) : invHLabel w i 0 = none := by
  unfold invHLabel; cases w[i]? <;> simp [Option.filter]

private theorem invVLabel_zero (w : List (Fin n)) (k : Fin n) : invVLabel w 0 k = none := by
  simp only [invVLabel, invGrowth_zero_left, findIdx?_nil]

private theorem invVLabel_eq_none {w : List (Fin n)} {i : ℕ} {k : Fin n} (hk : k ∉ w.take i) :
    invVLabel w i k = none := by
  rw [invVLabel, findIdx?_eq_none_iff]; intro row hrow
  simpa using fun hkrow ↦ hk (mem_flatten_invGrowth_iff.mp (mem_flatten_of_mem hrow hkrow)).1

private theorem invVLabel_eq_some {w : List (Fin n)} {i s : ℕ} {k : Fin n}
    (hs : s ≤ (invGrowth w i k).length)
    (h : invGrowth w i (k + 1) = appendToRow k s (invGrowth w i k)) :
    invVLabel w i k = some s := by
  rw [invVLabel, h]; refine findIdx?_mem_appendToRow_self (fun row hrow hk ↦ ?_) hs
  exact lt_irrefl k (forall_mem_flatten_invGrowth_lt w i k k (mem_flatten_of_mem hrow hk))

private theorem invGrowthRule_labels (w : List (Fin n)) (hw : w.Nodup) {i : ℕ}
    (hi : i < w.length) (k : Fin n) :
    (invHLabel w i (k + 1), invVLabel w (i + 1) k) =
      invGrowthRule (w[i] = k) (invHLabel w i k) (invVLabel w i k) := by
  have hnot : w[i] ∉ w.take i := fun h ↦
    disjoint_take_drop hw le_rfl h (mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩)
  have hA := forall_mem_flatten_invGrowth_lt w i k
  obtain ⟨G₁, G₂⟩ := invGrowth_succ w hw i k
  rw [invHLabel_eq w hi, invHLabel_eq w hi]
  rcases lt_trichotomy (w[i] : ℕ) k with hlt | heq | hgt
  · have hne : w[i] ≠ k := fun h ↦ by simp [h] at hlt
    have hk' : k ∈ w.take (i + 1) ↔ k ∈ w.take i := by
      rw [show w.take (i + 1) = w.take i ++ [w[i]] by simp, mem_append, mem_singleton]
      exact or_iff_left (Ne.symm hne)
    have hlt' : (w[i] : ℕ) < k + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte, decide_eq_false hne]
    by_cases hk : k ∈ w.take i
    · obtain ⟨s, hs, hB⟩ := G₂ hk
      have hB' : invGrowth w (i + 1) (k + 1) =
          appendToRow k (if rowInsertIndex w[i] (invGrowth w i k) = s then s + 1 else s)
            (invGrowth w (i + 1) k) := by
        simp only [invGrowth_succ_left w hi, hlt, hlt', ↓reduceIte, hB]
        exact rowInsert_appendToRow (Fin.lt_def.mpr hlt) hA
      rw [invVLabel_eq_some hs hB, invVLabel_eq_some (by
          simp only [invGrowth_succ_left w hi, hlt, ↓reduceIte]
          exact le_length_rowInsert _ hs) hB', hB,
        rowInsertIndex_appendToRow (Fin.lt_def.mpr hlt) hA hs]
      simp only [invGrowthRule, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp_all
    · rw [invVLabel_eq_none hk, invVLabel_eq_none (by rwa [hk']), G₁ hk]; simp [invGrowthRule]
  · have hk : w[i] = k := Fin.ext heq
    rw [hk] at hnot
    have hB' : invGrowth w (i + 1) (k + 1) = appendToRow k 0 (invGrowth w (i + 1) k) := by
      simp only [invGrowth_succ_left w hi, hk, lt_irrefl, show (k : ℕ) < k + 1 by omega,
        ↓reduceIte, G₁ hnot]
      exact rowInsert_of_forall_le (forall_mem_headD_invGrowth_le w i k)
    rw [invVLabel_eq_some (Nat.zero_le _) hB', invVLabel_eq_none hnot, G₁ hnot, hk,
      rowInsertIndex_of_forall_le (forall_mem_headD_invGrowth_le w i k)]
    simp [invGrowthRule]
  · have hne : w[i] ≠ k := fun h ↦ by simp [h] at hgt
    have hB' : invGrowth w (i + 1) (k + 1) = invGrowth w i (k + 1) := by
      simp only [invGrowth_succ_left w hi, show ¬ (w[i] : ℕ) < k + 1 by omega, ↓reduceIte]
    simp only [show ¬ (w[i] : ℕ) < k by omega, show ¬ (w[i] : ℕ) < k + 1 by omega, ↓reduceIte,
      hne, decide_false, invVLabel, hB']
    simp [invGrowthRule]

private theorem invVLabel_eq_invHLabel_of_symm {w : List (Fin n)} (hw : w.Nodup)
    (hl : w.length = n)
    (hsym : ∀ i k : Fin n, w[(i : ℕ)]'(by omega) = k ↔ w[(k : ℕ)]'(by omega) = i) (k : Fin n)
    (H : ∀ i : Fin n, invHLabel w i k = invVLabel w k i) (i : ℕ) (hi : i ≤ n) :
    invVLabel w i k = invHLabel w k i := by
  induction i with
  | zero => rw [invVLabel_zero, invHLabel_zero]
  | succ i ih =>
    have hi' : i < n := by omega
    calc invVLabel w (i + 1) k
        = (invGrowthRule (w[i]'(by omega) = k) (invHLabel w i k) (invVLabel w i k)).2 :=
          congrArg Prod.snd (invGrowthRule_labels w hw (by omega) k)
      _ = (invGrowthRule (w[i]'(by omega) = k) (invHLabel w k i)
            (invVLabel w k ⟨i, hi'⟩)).1 := by
          rw [H ⟨i, hi'⟩, ih (by omega), invGrowthRule_swap, Prod.snd_swap]
      _ = invHLabel w k (i + 1) := by
          rw [decide_eq_decide.mpr (hsym ⟨i, hi'⟩ k)]
          exact (congrArg Prod.fst (invGrowthRule_labels w hw (by omega) ⟨i, hi'⟩)).symm

private theorem invHLabel_eq_invVLabel_of_symm {w : List (Fin n)} (hw : w.Nodup)
    (hl : w.length = n)
    (hsym : ∀ i k : Fin n, w[(i : ℕ)]'(by omega) = k ↔ w[(k : ℕ)]'(by omega) = i) (k : ℕ)
    (hk : k ≤ n) (i : Fin n) : invHLabel w i k = invVLabel w k i := by
  induction k generalizing i with
  | zero => rw [invHLabel_zero, invVLabel_zero]
  | succ k ih =>
    have hk' : k < n := by omega
    have H := ih (by omega)
    calc invHLabel w i (k + 1)
        = (invGrowthRule (w[(i : ℕ)]'(by omega) = ⟨k, hk'⟩) (invHLabel w i k)
            (invVLabel w i ⟨k, hk'⟩)).1 :=
          congrArg Prod.fst (invGrowthRule_labels w hw (by omega) ⟨k, hk'⟩)
      _ = (invGrowthRule (w[(i : ℕ)]'(by omega) = ⟨k, hk'⟩) (invHLabel w k i)
            (invVLabel w k i)).2 := by
          rw [H i, invVLabel_eq_invHLabel_of_symm hw hl hsym ⟨k, hk'⟩ H i (by omega),
            invGrowthRule_swap, Prod.fst_swap]
      _ = invVLabel w (k + 1) i := by
          rw [decide_eq_decide.mpr (hsym i ⟨k, hk'⟩)]
          exact (congrArg Prod.snd (invGrowthRule_labels w hw (by omega) i)).symm

/-! ### Diagonal step for involutions -/

private def fixedBelow (σ : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ (x : ℕ) < m ∧ σ x = x).card

private theorem fixedBelow_zero (σ : Equiv.Perm (Fin n)) : fixedBelow σ 0 = 0 := by
  simp only [fixedBelow, not_lt_zero, false_and, Finset.filter_false, Finset.card_empty]

private theorem fixedBelow_self (σ : Equiv.Perm (Fin n)) :
    fixedBelow σ n = (Finset.univ.filter fun x : Fin n ↦ σ x = x).card := by
  unfold fixedBelow; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, x.isLt]

private theorem fixedBelow_succ_of_eq {σ : Equiv.Perm (Fin n)} {m : ℕ} (hm : m < n)
    (hfix : σ ⟨m, hm⟩ = ⟨m, hm⟩) : fixedBelow σ (m + 1) = fixedBelow σ m + 1 := by
  rw [fixedBelow, fixedBelow, ← Finset.card_insert_of_notMem (a := ⟨m, hm⟩) (by simp)]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun ⟨h, hx⟩ ↦ h.elim (fun h' ↦ .inr ⟨h', hx⟩) fun h' ↦ .inl (Fin.ext h'), fun h ↦
    h.elim (fun hx ↦ ⟨.inr (congrArg Fin.val hx), hx ▸ hfix⟩) fun ⟨h', hx⟩ ↦ ⟨.inl h', hx⟩⟩

private theorem fixedBelow_succ_of_ne {σ : Equiv.Perm (Fin n)} {m : ℕ} (hm : m < n)
    (hne : σ ⟨m, hm⟩ ≠ ⟨m, hm⟩) : fixedBelow σ (m + 1) = fixedBelow σ m := by
  unfold fixedBelow; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h.resolve_right fun hm' ↦ hne ((Fin.ext hm' : x = ⟨m, hm⟩) ▸ hx), hx⟩,
    fun ⟨hlt, hx⟩ ↦ ⟨.inl hlt, hx⟩⟩

private theorem mem_take_ofFn_iff_of_mul_self_eq_one {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1)
    {m : ℕ} (hm : m ≤ n) (k : Fin n) : k ∈ (ofFn σ).take m ↔ (σ k : ℕ) < m := by
  have hσk (x : Fin n) : σ (σ x) = x := by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.congr_fun hσ x
  constructor
  · intro hk
    obtain ⟨a, ha, hget⟩ := mem_iff_getElem.mp hk
    rw [length_take, length_ofFn, min_eq_left hm] at ha
    rw [getElem_take, List.getElem_ofFn] at hget
    have ha_eq : (⟨a, ha.trans_le hm⟩ : Fin n) = σ k := by rw [← hget, hσk]
    simpa only [← ha_eq] using ha
  · intro hlt
    have hlen : (σ k : ℕ) < ((ofFn σ).take m).length := by simp [hm, hlt]
    exact (show ((ofFn σ).take m)[(σ k : ℕ)] = k by simp [hσk]) ▸ getElem_mem hlen

private theorem invGrowthShape_zero (w : List (Fin n)) : invGrowthShape w 0 0 = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun t ↦ by
    simp only [rowLen_invGrowthShape, invGrowth_zero_left, YoungDiagram.rowLen_bot, getD_nil,
      length_nil])

private theorem invGrowthShape_self (σ : Equiv.Perm (Fin n)) :
    invGrowthShape (ofFn σ) n n = YoungDiagram.ofPartition (rsk n σ).1 :=
  YoungDiagram.equivListRowLens.injective <| Subtype.ext <| by
    change (invGrowthShape (ofFn σ) n n).rowLens = (YoungDiagram.ofPartition (rsk n σ).1).rowLens
    rw [invGrowthShape, rowLens_tableauShape, invGrowth, take_of_length_le (by simp),
      filter_eq_self.mpr fun x _ ↦ by simp [x.isLt], rowLens_ofPartition_rsk_apply]

private theorem numOddCols_invGrowthShape_diag {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1)
    (m : ℕ) (hm : m ≤ n) :
    (invGrowthShape (ofFn σ) m m).numOddCols = fixedBelow σ m := by
  have hw : (ofFn σ).Nodup := nodup_ofFn.mpr σ.injective
  have hσ_apply (x : Fin n) : σ (σ x) = x := by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.congr_fun hσ x
  have hsym (i k : Fin n) :
      (ofFn σ)[(i : ℕ)]'(by simp) = k ↔ (ofFn σ)[(k : ℕ)]'(by simp) = i := by
    simp only [List.getElem_ofFn, Fin.eta]
    exact ⟨fun h ↦ by rw [← h, hσ_apply], fun h ↦ by rw [← h, hσ_apply]⟩
  induction m with
  | zero => rw [invGrowthShape_zero, YoungDiagram.numOddCols_bot, fixedBelow_zero]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_le hm
    have hw_m : m < (ofFn σ).length := by simp [hm']
    let x₀ : Fin n := ⟨m, hm'⟩
    have hw_get : (ofFn σ)[m]'hw_m = σ x₀ := by simp only [List.getElem_ofFn, x₀]
    rcases lt_trichotomy m (σ x₀ : ℕ) with hgt | heq | hlt
    · have hne : σ x₀ ≠ x₀ := fun h ↦ by rw [h] at hgt; exact lt_irrefl m hgt
      have hnotMem : x₀ ∉ (ofFn σ).take m :=
        mt (mem_take_ofFn_iff_of_mul_self_eq_one hσ hm'.le x₀).mp (not_lt.mpr hgt.le)
      have hg₂ : invGrowth (ofFn σ) (m + 1) (m + 1) = invGrowth (ofFn σ) m (m + 1) := by
        rw [invGrowth_succ_left (ofFn σ) hw_m (m + 1), hw_get,
          ite_eq_right (show ¬ (σ x₀ : ℕ) < m + 1 by omega)]
      have hshape : invGrowthShape (ofFn σ) (m + 1) (m + 1) = invGrowthShape (ofFn σ) m m :=
        YoungDiagram.rowLen_injective (funext fun t ↦ by
          rw [rowLen_invGrowthShape, rowLen_invGrowthShape, hg₂,
            (invGrowth_succ (ofFn σ) hw m x₀).1 hnotMem])
      rw [hshape, ih hm'.le, fixedBelow_succ_of_ne hm' hne]
    · have hfix : σ x₀ = x₀ := Fin.ext heq.symm
      have hnotMem : x₀ ∉ (ofFn σ).take m :=
        mt (mem_take_ofFn_iff_of_mul_self_eq_one hσ hm'.le x₀).mp (by omega)
      have hg₂ : invGrowth (ofFn σ) (m + 1) (m + 1) = rowInsert x₀ (invGrowth (ofFn σ) m m) := by
        rw [invGrowth_succ_left (ofFn σ) hw_m (m + 1), hw_get, hfix,
          ite_eq_left (Nat.lt_succ_self m), (invGrowth_succ (ofFn σ) hw m x₀).1 hnotMem]
      have hrow (t : ℕ) : (invGrowthShape (ofFn σ) (m + 1) (m + 1)).rowLen t =
          (invGrowthShape (ofFn σ) m m).rowLen t + if t = 0 then 1 else 0 := by
        rw [rowLen_invGrowthShape, rowLen_invGrowthShape, hg₂, length_getD_rowInsert,
          rowInsertIndex_of_forall_le (forall_mem_headD_invGrowth_le (ofFn σ) m x₀)]
      rw [YoungDiagram.numOddCols_eq_succ_of_rowLen_eq hrow Even.zero, ih hm'.le,
        fixedBelow_succ_of_eq hm' hfix]
    · have hne : σ x₀ ≠ x₀ := fun h ↦ by rw [h] at hlt; exact lt_irrefl m hlt
      obtain ⟨s, hs, hs_eq⟩ := (invGrowth_succ (ofFn σ) hw m x₀).2
        ((mem_take_ofFn_iff_of_mul_self_eq_one hσ hm'.le x₀).mpr hlt)
      set r := rowInsertIndex ((ofFn σ)[m]'hw_m) (invGrowth (ofFn σ) m m)
      have hsr : s = r := by
        have hhv := invHLabel_eq_invVLabel_of_symm hw length_ofFn hsym m hm'.le x₀
        rw [invHLabel_eq (ofFn σ) hw_m m, ite_eq_left (hw_get ▸ hlt),
          invVLabel_eq_some hs hs_eq] at hhv
        exact (Option.some.inj hhv).symm
      subst hsr
      have hg_left : invGrowth (ofFn σ) (m + 1) m =
          rowInsert ((ofFn σ)[m]'hw_m) (invGrowth (ofFn σ) m m) := by
        rw [invGrowth_succ_left (ofFn σ) hw_m m, ite_eq_left (hw_get ▸ hlt)]
      have hg_both : invGrowth (ofFn σ) (m + 1) (m + 1) =
          appendToRow x₀ (r + 1) (invGrowth (ofFn σ) (m + 1) m) := by
        rw [invGrowth_succ_left (ofFn σ) hw_m (m + 1), ite_eq_left (by rw [hw_get]; omega), hs_eq,
          rowInsert_appendToRow (Fin.lt_def.mpr (hw_get ▸ hlt))
            (forall_mem_flatten_invGrowth_lt (ofFn σ) m x₀), ite_eq_left rfl, ← hg_left]
      have hrow₁ (t : ℕ) : (invGrowthShape (ofFn σ) (m + 1) m).rowLen t =
          (invGrowthShape (ofFn σ) m m).rowLen t + if t = r then 1 else 0 := by
        rw [rowLen_invGrowthShape, rowLen_invGrowthShape, hg_left, length_getD_rowInsert]
      have hrow₂ (t : ℕ) : (invGrowthShape (ofFn σ) (m + 1) (m + 1)).rowLen t =
          (invGrowthShape (ofFn σ) (m + 1) m).rowLen t + if t = r + 1 then 1 else 0 := by
        rw [rowLen_invGrowthShape, rowLen_invGrowthShape, hg_both, getD_appendToRow x₀
          (by rw [hg_left, length_rowInsert]; exact le_max_right _ _)]
        split_ifs with ht <;> simp [ht]
      rw [YoungDiagram.numOddCols_eq_of_two_rowLen_steps hrow₁ hrow₂, ih hm'.le,
        fixedBelow_succ_of_ne hm' hne]

end GrowthDiagram

/-! ### Schützenberger's odd-column theorem for involutions -/

/-- **Schützenberger's Odd-Column Theorem for Involutions**: for any involution
`σ : Equiv.Perm (Fin n)` (`σ * σ = 1`), the number of odd-length columns in the Young diagram of
its Robinson--Schensted shape `(TauCeti.rsk n σ).1` equals the number of fixed points of `σ`. -/
theorem numOddCols_ofPartition_rsk_of_mul_self_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) :
    (YoungDiagram.ofPartition (rsk n σ).1).numOddCols =
      (Finset.univ.filter (fun x : Fin n ↦ σ x = x)).card := by
  rw [← invGrowthShape_self, numOddCols_invGrowthShape_diag hσ n le_rfl, fixedBelow_self]

/-- For an involution `σ : Equiv.Perm (Fin n)` (`σ * σ = 1`), the number of odd-length columns in
`(TauCeti.rsk n σ).1` equals the multiplicity of `1` in `σ.partition.parts`. -/
theorem numOddCols_ofPartition_rsk_eq_count_one_of_mul_self_eq_one {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    (YoungDiagram.ofPartition (rsk n σ).1).numOddCols = σ.partition.parts.count 1 := by
  rw [numOddCols_ofPartition_rsk_of_mul_self_eq_one hσ, ← fullCycleType_def,
    count_one_fullCycleType_eq_card_filter]

/-- For an involution `σ : Equiv.Perm (Fin n)` (`σ * σ = 1`), the number of odd-length columns in
the Young diagram of `(TauCeti.rsk n σ).1` equals the multiplicity of `1` in `σ.fullCycleType`. -/
theorem numOddCols_rsk_eq_count_one_fullCycleType {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) :
    (YoungDiagram.ofPartition (rsk n σ).1).numOddCols = σ.fullCycleType.count 1 := by
  rw [fullCycleType_def, numOddCols_ofPartition_rsk_eq_count_one_of_mul_self_eq_one hσ]

/-- Functionally involutive version of Schützenberger's theorem: if `Function.Involutive σ`, the
number of odd-length columns in `(TauCeti.rsk n σ).1` equals the number of fixed points of `σ`. -/
theorem numOddCols_ofPartition_rsk_of_involutive {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : Function.Involutive σ) :
    (YoungDiagram.ofPartition (rsk n σ).1).numOddCols =
      (Finset.univ.filter (fun x : Fin n ↦ σ x = x)).card := by
  exact numOddCols_ofPartition_rsk_of_mul_self_eq_one
      ((involutionPermEquiv n).symm ⟨σ, hσ⟩).property

/-- Functionally involutive cycle-partition version of Schützenberger's theorem: if
`Function.Involutive σ`, the number of odd-length columns in `(TauCeti.rsk n σ).1` equals
`σ.partition.parts.count 1`. -/
theorem numOddCols_ofPartition_rsk_eq_count_one_of_involutive {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : Function.Involutive σ) :
    (YoungDiagram.ofPartition (rsk n σ).1).numOddCols = σ.partition.parts.count 1 := by
  exact numOddCols_ofPartition_rsk_eq_count_one_of_mul_self_eq_one
    ((involutionPermEquiv n).symm ⟨σ, hσ⟩).property

/-- Every standard Young tableau `T` of shape `μ : n.Partition` corresponds under
`(TauCeti.rskInvolutionEquiv n).symm` to an involution whose fixed-point count equals
`(YoungDiagram.ofPartition μ).numOddCols`, independent of `T`. -/
theorem card_fixed_rskInvolutionEquiv_symm {n : ℕ}
    (x : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (Finset.univ.filter (fun i : Fin n ↦ ((rskInvolutionEquiv n).symm x).val i = i)).card =
      (YoungDiagram.ofPartition x.1).numOddCols := by
  rw [← numOddCols_ofPartition_rsk_of_mul_self_eq_one ((rskInvolutionEquiv n).symm x).property,
    rsk_rskInvolutionEquiv_symm]

/-- Fixed-shape specialization: for any `μ : n.Partition` and any standard Young tableau `T` of
shape `YoungDiagram.ofPartition μ`, the involution
`((TauCeti.rskInvolutionShapeEquiv μ).symm T).1` has `(YoungDiagram.ofPartition μ).numOddCols`
fixed points. -/
theorem card_fixed_rskInvolutionShapeEquiv_symm {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (Finset.univ.filter (fun i : Fin n ↦ ((rskInvolutionShapeEquiv μ).symm T).val i = i)).card =
      (YoungDiagram.ofPartition μ).numOddCols := by
  have h := ((rskInvolutionShapeEquiv μ).symm T).property
  rw [← numOddCols_ofPartition_rsk_of_mul_self_eq_one h.1, h.2]

/-! ### Concrete examples and counterexample on `Fin 4` -/

private theorem robinsonSchensted_fst_four (a b c d : Fin 4) :
    (robinsonSchensted [a, b, c, d]).1 = rowInsert d (rowInsert c (rowInsert b [[a]])) := by
  have h : [a, b, c, d] = ((([] ++ [a]) ++ [b]) ++ [c]) ++ [d] := rfl
  rw [h, robinsonSchensted_append_singleton, robinsonSchensted_append_singleton,
    robinsonSchensted_append_singleton, robinsonSchensted_append_singleton,
    robinsonSchensted_nil, rowInsert_nil]

private theorem rowInsert_cons_head_lt {α : Type*} [LinearOrder α] {x y : α}
    (rest : List α) (rows : List (List α)) (h : x < y) :
    rowInsert x ((y :: rest) :: rows) = (x :: rest) :: rowInsert y rows := by
  rw [rowInsert_cons_of_eq_some rows (by rw [rowBump_cons_of_lt rest h]),
    rowBump_cons_of_lt rest h]

private theorem rowInsert_cons_of_forall_le {α : Type*} [LinearOrder α] {x : α}
    (row : List α) (rows : List (List α)) (h : ∀ z ∈ row, z ≤ x) :
    rowInsert x (row :: rows) = (row ++ [x]) :: rows := by
  rw [rowInsert_of_forall_le (by simpa using h), appendToRow_zero_cons]

private theorem rsk_four_spec {σ : Equiv.Perm (Fin 4)} {l : List ℕ} {k : ℕ} (hinv : σ * σ = 1)
    (hrows : (robinsonSchensted (ofFn σ)).1.map length = l)
    (hfix : (Finset.univ.filter (fun x : Fin 4 ↦ σ x = x)).card = k) :
    σ * σ = 1 ∧ (YoungDiagram.ofPartition (rsk 4 σ).1).rowLens = l ∧
      (YoungDiagram.ofPartition (rsk 4 σ).1).numOddCols = k ∧
      (Finset.univ.filter (fun x : Fin 4 ↦ σ x = x)).card = k :=
  ⟨hinv, (rowLens_ofPartition_rsk_apply σ).trans hrows,
    (numOddCols_ofPartition_rsk_of_mul_self_eq_one hinv).trans hfix, hfix⟩

/-- Example on `Fin 4`: the transposition `Equiv.swap 0 1` is an involution with `2` fixed points
whose Robinson--Schensted shape has row lengths `[3, 1]` and `2` odd-length columns. -/
theorem numOddCols_rsk_swap_four :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    σ * σ = 1 ∧ (YoungDiagram.ofPartition (rsk 4 σ).1).rowLens = [3, 1] ∧
      (YoungDiagram.ofPartition (rsk 4 σ).1).numOddCols = 2 ∧
      (Finset.univ.filter (fun x : Fin 4 ↦ σ x = x)).card = 2 := by
  refine rsk_four_spec (by decide) ?_ (by decide)
  rw [show ofFn (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = [(1 : Fin 4), 0, 2, 3] by decide,
    robinsonSchensted_fst_four, rowInsert_cons_head_lt [] [] (by decide), rowInsert_nil,
    rowInsert_cons_of_forall_le [0] [[1]] (by decide),
    rowInsert_cons_of_forall_le ([0] ++ [2]) [[1]] (by decide)]
  rfl

/-- Example on `Fin 4`: the fixed-point-free involution `Equiv.swap 0 1 * Equiv.swap 2 3` has
Robinson--Schensted row lengths `[2, 2]` and `0` odd-length columns. -/
theorem numOddCols_rsk_doubleSwap_four :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    σ * σ = 1 ∧ (YoungDiagram.ofPartition (rsk 4 σ).1).rowLens = [2, 2] ∧
      (YoungDiagram.ofPartition (rsk 4 σ).1).numOddCols = 0 ∧
      (Finset.univ.filter (fun x : Fin 4 ↦ σ x = x)).card = 0 := by
  have hbump : rowBump (2 : Fin 4) [0, 3] = ([0, 2], some 3) := by
    rw [rowBump_cons_of_le [3] (by decide), rowBump_cons_of_lt [] (by decide)]
  refine rsk_four_spec (by decide) ?_ (by decide)
  rw [show ofFn (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = [1, 0, 3, 2] by decide,
    robinsonSchensted_fst_four, rowInsert_cons_head_lt [] [] (by decide), rowInsert_nil,
    rowInsert_cons_of_forall_le [0] [[1]] (by decide)]
  change (rowInsert (2 : Fin 4) [[0, 3], [1]]).map length = [2, 2]
  rw [rowInsert_cons_of_eq_some [[1]] (by rw [hbump]), hbump,
    rowInsert_cons_of_forall_le [1] [] (by decide)]
  rfl

/-- Example on `Fin 4`: the reversal involution `Equiv.swap 0 3 * Equiv.swap 1 2` is also
fixed-point-free, with single-column Robinson--Schensted shape `[1, 1, 1, 1]` and `0` odd-length
columns. -/
theorem numOddCols_rsk_revPerm_four :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    σ * σ = 1 ∧ (YoungDiagram.ofPartition (rsk 4 σ).1).rowLens = [1, 1, 1, 1] ∧
      (YoungDiagram.ofPartition (rsk 4 σ).1).numOddCols = 0 ∧
      (Finset.univ.filter (fun x : Fin 4 ↦ σ x = x)).card = 0 := by
  refine rsk_four_spec (by decide) ?_ (by decide)
  rw [show ofFn (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) = [3, 2, 1, 0] by decide,
    robinsonSchensted_fst_four, rowInsert_cons_head_lt [] [] (by decide), rowInsert_nil,
    rowInsert_cons_head_lt [] [[3]] (by decide), rowInsert_cons_head_lt [] [] (by decide),
    rowInsert_nil, rowInsert_cons_head_lt [] [[2], [3]] (by decide),
    rowInsert_cons_head_lt [] [[3]] (by decide), rowInsert_cons_head_lt [] [] (by decide),
    rowInsert_nil]
  rfl

/-- Counterexample on `Fin 4` showing that the involution hypothesis cannot be omitted: the
`4`-cycle `τ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3` (`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`) satisfies
`τ * τ ≠ 1` and has `0` fixed points, yet its Robinson--Schensted shape has row lengths `[3, 1]`
and `2 ≠ 0` odd-length columns. -/
theorem exists_numOddCols_rsk_ne_card_fixed_four :
    ∃ τ : Equiv.Perm (Fin 4), τ * τ ≠ 1 ∧
      (YoungDiagram.ofPartition (rsk 4 τ).1).rowLens = [3, 1] ∧
      (YoungDiagram.ofPartition (rsk 4 τ).1).numOddCols = 2 ∧
      (Finset.univ.filter (fun x : Fin 4 ↦ τ x = x)).card = 0 ∧
      (YoungDiagram.ofPartition (rsk 4 τ).1).numOddCols ≠
        (Finset.univ.filter (fun x : Fin 4 ↦ τ x = x)).card := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hrows : (YoungDiagram.ofPartition (rsk 4 τ).1).rowLens = [3, 1] := by
    rw [rowLens_ofPartition_rsk_apply, show ofFn τ = [(1 : Fin 4), 2, 3, 0] by decide,
      robinsonSchensted_fst_four, rowInsert_cons_of_forall_le [1] [] (by decide),
      rowInsert_cons_of_forall_le ([1] ++ [2]) [] (by decide)]
    change (rowInsert (0 : Fin 4) [[1, 2, 3]]).map length = [3, 1]
    rw [rowInsert_cons_head_lt [2, 3] [] (by decide), rowInsert_nil]
    rfl
  have hodd : (YoungDiagram.ofPartition (rsk 4 τ).1).numOddCols = 2 := by
    rw [YoungDiagram.numOddCols_eq_card_filter_rowLens, hrows]
    decide
  have hfix : (Finset.univ.filter (fun x : Fin 4 ↦ τ x = x)).card = 0 := by decide
  exact ⟨τ, by decide, hrows, hodd, hfix, by omega⟩

end Equiv.Perm
