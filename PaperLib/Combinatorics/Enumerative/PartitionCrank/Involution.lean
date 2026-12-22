module

public import PaperLib.Combinatorics.Enumerative.PartitionCrank.Basic

import PaperLib.Combinatorics.Young.RowLens

/-!
# The Berkovich--Garvan Crank-Sign Reversing Involution

This module constructs the Berkovich--Garvan weight-preserving involution $\Lambda$ on Young
diagrams (`YoungDiagram.crankFlip`) and integer partitions (`Nat.Partition.crankFlip`,
`Nat.Partition.crankFlipEquiv`) of weight $n \ge 2$, proving `crank(Λ(λ)) = -crank(λ)`. As an
immediate corollary, we obtain Andrews--Garvan crank symmetry $C(m, n) = C(-m, n)$ for all
$m \in \mathbb{Z}$ and $n \in \mathbb{N}$ (`Nat.Partition.crankCount_neg`) and equality of counts
of partitions with $\mathrm{crank} \ge j$ and $\mathrm{crank} \le -j$ for $n \ge 2$
(`Nat.Partition.card_filter_le_crank_eq`).

## Main declarations

- `YoungDiagram.crankFlip`: Berkovich--Garvan's crank-sign reversing map on `YoungDiagram`
  (acting as the identity for `μ.card < 2`).
- `YoungDiagram.card_crankFlip`, `YoungDiagram.crank_crankFlip`, `YoungDiagram.crankFlip_crankFlip`:
  size preservation, exact crank negation (`μ.crankFlip.crank = -μ.crank` for `2 ≤ μ.card`), and
  involutivity (`μ.crankFlip.crankFlip = μ`).
- `Nat.Partition.crankFlip`, `Nat.Partition.crankFlipEquiv`: graded specialization on
  `n.Partition` for `2 ≤ n` (`n.Partition ≃ n.Partition`).
- `Nat.Partition.crank_crankFlip`, `Nat.Partition.card_filter_crank_eq_neg`,
  `Nat.Partition.crankCount_neg`, `Nat.Partition.card_filter_le_crank_eq`:
  crank-sign symmetry for `n ≥ 2` and `C(m, n) = C(-m, n)` for all `m : ℤ`, `n : ℕ`.
- `Nat.Partition.crankFlip_witnesses`: concrete orbit and `n = 1` sharpness witnesses.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace YoungDiagram

/-! ### Auxiliary Row/Column Helpers for Berkovich--Garvan's Construction -/

private theorem two_le_rowLen_of_onesCount_eq_zero {μ : YoungDiagram} (h0 : μ.onesCount = 0)
    {i : ℕ} (hi : i < μ.colLen 0) : 2 ≤ μ.rowLen i := by
  have hpos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
  by_contra! hlt
  have h1 : μ.rowLen i = 1 := by omega
  have hmem : i ∈ (Finset.range (μ.colLen 0)).filter (fun k ↦ μ.rowLen k = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h1⟩
  have hc : 0 < μ.onesCount := by
    rw [onesCount_def, rowMult_def]
    exact Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private theorem colLen_one_eq_colLen_zero_sub_onesCount (μ : YoungDiagram) :
    μ.colLen 1 = μ.colLen 0 - μ.onesCount := by
  have hdisj : Disjoint
      ((Finset.range (μ.colLen 0)).filter fun i ↦ 1 < μ.rowLen i)
      ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = 1) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion :
      ((Finset.range (μ.colLen 0)).filter fun i ↦ 1 < μ.rowLen i) ∪
        ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = 1) =
      Finset.range (μ.colLen 0) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      have hpos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
      by_cases h1 : μ.rowLen i = 1
      · exact Or.inr ⟨hi, h1⟩
      · exact Or.inl ⟨hi, by omega⟩
  have hgt1 : ((Finset.range (μ.colLen 0)).filter fun i ↦ 1 < μ.rowLen i) =
      Finset.range (μ.colLen 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen]
    exact ⟨And.right, fun h ↦ ⟨μ.up_left_mem le_rfl (Nat.zero_le _) h, h⟩⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hgt1, Finset.card_range, Finset.card_range,
    ← rowMult_def, ← onesCount_def] at hc
  omega

private theorem two_le_onesCount_of_gtOnesCount_eq_zero {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (hw : 0 < μ.onesCount) (he : μ.gtOnesCount = 0) : 2 ≤ μ.onesCount := by
  by_contra! hlt
  have hw1 : μ.onesCount = 1 := by omega
  rw [gtOnesCount_eq_colLen, hw1] at he
  have hcol0 : μ.colLen 0 = 1 := by
    have h1 := colLen_one_eq_colLen_zero_sub_onesCount μ
    have hle := μ.onesCount_le_colLen_zero
    omega
  have hr0 : μ.rowLen 0 ≤ 1 := by
    by_contra! hgt
    have : 0 < μ.colLen 1 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt)
    omega
  have hle : μ.card ≤ 1 := by
    rw [card_eq_sum_range_rowLen μ le_rfl, hcol0, Finset.sum_range_one]
    exact hr0
  omega

private theorem rowLen_lt_colLen_one_ge_two (μ : YoungDiagram) {i : ℕ} (hi : i < μ.colLen 1) :
    2 ≤ μ.rowLen i :=
  mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)

private theorem rowLen_eq_one_of_colLen_one_le {μ : YoungDiagram} {i : ℕ}
    (h1 : μ.colLen 1 ≤ i) (h0 : i < μ.colLen 0) : μ.rowLen i = 1 := by
  have hpos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h0)
  have hle : ¬ 1 < μ.rowLen i := fun hlt ↦
    not_lt_of_ge h1 (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt))
  omega

private theorem sum_range_colLen_eq_card (μ : YoungDiagram) :
    ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j = μ.card := by
  rw [← card_transpose, card_eq_sum_range_rowLen μ.transpose (by rw [colLen_transpose])]
  simp [rowLen_transpose]

private theorem gtOnesCount_eq_zero_iff_rowLen_zero_le {μ : YoungDiagram} :
    μ.gtOnesCount = 0 ↔ μ.rowLen 0 ≤ μ.onesCount := by
  rw [gtOnesCount_eq_colLen]
  constructor
  · intro h
    by_contra! hlt
    have : 0 < μ.colLen μ.onesCount := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt)
    omega
  · intro h
    by_contra! hpos
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hpos))
    omega

/-! ### Case-wise Construction of Berkovich--Garvan's Involution -/

/-- Row lengths in Case 1(a) (`ω(μ) = 0`) of the Berkovich--Garvan involution. -/
def crankFlipCase1aRow (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i < μ.colLen 0 - 1 then μ.rowLen (i + 1) else 1

/-- Definitional unfolding of `YoungDiagram.crankFlipCase1aRow`. -/
theorem crankFlipCase1aRow_def (μ : YoungDiagram) (i : ℕ) :
    crankFlipCase1aRow μ i = if i < μ.colLen 0 - 1 then μ.rowLen (i + 1) else 1 := rfl

/-- Antitonicity helper for `YoungDiagram.crankFlipCase1aRow`. -/
theorem crankFlipCase1a_anti (μ : YoungDiagram) (h0 : μ.onesCount = 0) :
    Antitone (fun i : Fin (μ.rowLen 0 + μ.colLen 0 - 1) ↦ crankFlipCase1aRow μ i) := by
  intro i j hij
  dsimp only [crankFlipCase1aRow]
  by_cases hi : (i : ℕ) < μ.colLen 0 - 1 <;> by_cases hj : (j : ℕ) < μ.colLen 0 - 1
  · rw [ite_eq_left hi, ite_eq_left hj]
    exact μ.rowLen_anti (i + 1) (j + 1) (Nat.add_le_add_right hij 1)
  · rw [ite_eq_left hi, ite_eq_right hj]
    have h2 := two_le_rowLen_of_onesCount_eq_zero h0 (by omega : (i : ℕ) + 1 < μ.colLen 0)
    omega
  · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
  · rw [ite_eq_right hi, ite_eq_right hj]

/-- Row lengths in Case 1(b) (`ω(μ) > 0, η(μ) = 0`) of the Berkovich--Garvan involution. -/
def crankFlipCase1bRow (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i = 0 then μ.onesCount else μ.rowLen (i - 1)

/-- Definitional unfolding of `YoungDiagram.crankFlipCase1bRow`. -/
theorem crankFlipCase1bRow_def (μ : YoungDiagram) (i : ℕ) :
    crankFlipCase1bRow μ i = if i = 0 then μ.onesCount else μ.rowLen (i - 1) := rfl

/-- Antitonicity helper for `YoungDiagram.crankFlipCase1bRow`. -/
theorem crankFlipCase1b_anti (μ : YoungDiagram) (he : μ.gtOnesCount = 0) :
    Antitone (fun i : Fin (μ.colLen 1 + 1) ↦ crankFlipCase1bRow μ i) := by
  intro i j hij
  dsimp only [crankFlipCase1bRow]
  rcases Nat.eq_zero_or_pos i with hi0 | hipos <;> rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · rw [ite_eq_left hi0, ite_eq_left hj0]
  · rw [ite_eq_left hi0, ite_eq_right hjpos.ne']
    exact (μ.rowLen_anti 0 (j - 1) (Nat.zero_le _)).trans
      (gtOnesCount_eq_zero_iff_rowLen_zero_le.mp he)
  · omega
  · rw [ite_eq_right hipos.ne', ite_eq_right hjpos.ne']
    exact μ.rowLen_anti (i - 1) (j - 1) (Nat.sub_le_sub_right hij 1)

/-- Auxiliary threshold `ρ(μ) = max(ω(μ), μ₀ - 1)` when `ω(μ), η(μ) > 0`
(with `μ₀ = μ.rowLen 1` in `0`-indexed notation). -/
def crankFlipRho (μ : YoungDiagram) : ℕ := max μ.onesCount (μ.rowLen 1 - 1)

/-- Definitional unfolding of `YoungDiagram.crankFlipRho`. -/
theorem crankFlipRho_def (μ : YoungDiagram) :
    crankFlipRho μ = max μ.onesCount (μ.rowLen 1 - 1) := rfl

private theorem crankFlipRho_lt_rowLen_zero {μ : YoungDiagram} (he : 0 < μ.gtOnesCount) :
    crankFlipRho μ < μ.rowLen 0 := by
  rw [gtOnesCount_eq_colLen] at he
  have hw_lt : μ.onesCount < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr he)
  have hr1_le : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
  rw [crankFlipRho_def, max_lt_iff]
  refine ⟨hw_lt, ?_⟩
  omega

/-- Row lengths in Case 2 (`ω(μ) > 0, η(μ) > 0`) of the Berkovich--Garvan involution. -/
def crankFlipCase2Row (μ : YoungDiagram) (i : ℕ) : ℕ :=
  if i = 0 then μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ)
  else if i < μ.onesCount then 1 + μ.colLen i
  else if i < crankFlipRho μ then μ.colLen (i + 1)
  else 1

/-- Definitional unfolding of `YoungDiagram.crankFlipCase2Row`. -/
theorem crankFlipCase2Row_def (μ : YoungDiagram) (i : ℕ) :
    crankFlipCase2Row μ i =
      if i = 0 then μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ)
      else if i < μ.onesCount then 1 + μ.colLen i
      else if i < crankFlipRho μ then μ.colLen (i + 1)
      else 1 := rfl

/-- Antitonicity helper for `YoungDiagram.crankFlipCase2Row`. -/
theorem crankFlipCase2_anti {μ : YoungDiagram} (hw : 0 < μ.onesCount) (he : 0 < μ.gtOnesCount) :
    Antitone (fun i : Fin (crankFlipRho μ + μ.gtOnesCount) ↦ crankFlipCase2Row μ i) := by
  have hrho_lt := crankFlipRho_lt_rowLen_zero he
  have hwr : μ.onesCount ≤ crankFlipRho μ := le_max_left _ _
  have hpos_val : ∀ k : ℕ, k < crankFlipRho μ →
      (if k = 0 then μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ)
       else if k < μ.onesCount then 1 + μ.colLen k
       else μ.colLen (k + 1)) ≥ 2 := by
    intro k hk
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
      have hc1 : 1 ≤ μ.colLen 1 := by
        rw [gtOnesCount_eq_colLen] at he
        exact he.trans_le (μ.colLen_anti 1 μ.onesCount hw)
      omega
    · rw [ite_eq_right hk0]
      by_cases hkw : k < μ.onesCount
      · rw [ite_eq_left hkw]
        have hck : 1 ≤ μ.colLen k := by
          rw [gtOnesCount_eq_colLen] at he
          exact he.trans_le (μ.colLen_anti k μ.onesCount hkw.le)
        omega
      · rw [ite_eq_right hkw]
        have hr_eq : crankFlipRho μ = μ.rowLen 1 - 1 := by
          rw [crankFlipRho_def] at hk ⊢
          rcases le_max_iff.mp hk.le with hle | _
          · omega
          · exact max_eq_right (by omega)
        have hk1 : k + 1 < μ.rowLen 1 := by omega
        exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hk1)
  have hstep : ∀ k : ℕ, k + 1 < crankFlipRho μ + μ.gtOnesCount →
      crankFlipCase2Row μ (k + 1) ≤ crankFlipCase2Row μ k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      dsimp only [crankFlipCase2Row]
      rw [ite_eq_left rfl, ite_eq_right Nat.one_ne_zero, zero_add]
      by_cases h1w : 1 < μ.onesCount
      · rw [ite_eq_left h1w]
        omega
      · rw [ite_eq_right h1w]
        by_cases h1r : 1 < crankFlipRho μ
        · rw [ite_eq_left h1r]
          have hc : μ.colLen 2 ≤ μ.colLen 1 := μ.colLen_anti 1 2 (by omega)
          rw [show (1 : ℕ) + 1 = 2 by rfl]
          omega
        · rw [ite_eq_right h1r]
          have hc1 : 1 ≤ μ.colLen 1 := by
            rw [gtOnesCount_eq_colLen] at he
            exact he.trans_le (μ.colLen_anti 1 μ.onesCount hw)
          omega
    · by_cases hk1r : k + 1 < crankFlipRho μ
      · have hkr : k < crankFlipRho μ := Nat.lt_of_succ_lt hk1r
        dsimp only [crankFlipCase2Row]
        rw [ite_eq_right hk0, ite_eq_right (Nat.succ_ne_zero k)]
        by_cases hkw : k < μ.onesCount
        · rw [ite_eq_left hkw]
          by_cases hk1w : k + 1 < μ.onesCount
          · rw [ite_eq_left hk1w]
            exact Nat.add_le_add_left (μ.colLen_anti k (k + 1) (Nat.le_succ k)) 1
          · rw [ite_eq_right hk1w, ite_eq_left hk1r]
            have hc := μ.colLen_anti k (k + 2) (by omega)
            rw [show k + 1 + 1 = k + 2 by omega]
            omega
        · rw [ite_eq_right hkw, ite_eq_left hkr,
            ite_eq_right (by omega : ¬ k + 1 < μ.onesCount), ite_eq_left hk1r]
          exact μ.colLen_anti (k + 1) (k + 2) (Nat.le_succ _)
      · have hk1_ge : crankFlipRho μ ≤ k + 1 := Nat.not_lt.mp hk1r
        dsimp only [crankFlipCase2Row]
        rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (by omega : ¬ k + 1 < μ.onesCount),
          ite_eq_right hk1r]
        by_cases hkr : k < crankFlipRho μ
        · have h2 := hpos_val k hkr
          by_cases hkw : k < μ.onesCount
          · rw [ite_eq_right hk0, ite_eq_left hkw] at h2 ⊢
            omega
          · rw [ite_eq_right hk0, ite_eq_right hkw] at h2
            rw [ite_eq_right hk0, ite_eq_right hkw, ite_eq_left hkr]
            omega
        · rw [ite_eq_right hk0, ite_eq_right (by omega : ¬ k < μ.onesCount), ite_eq_right hkr]
  intro i j hij
  suffices h : ∀ a b : ℕ, a ≤ b → b < crankFlipRho μ + μ.gtOnesCount →
      crankFlipCase2Row μ b ≤ crankFlipCase2Row μ a from h i.val j.val hij j.isLt
  intro a b hab hb
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hstep b hb).trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hb))

/-- **Berkovich--Garvan crank-sign reversing involution** on `YoungDiagram` (acting as the
identity when `μ.card < 2`). -/
def crankFlip (μ : YoungDiagram) : YoungDiagram :=
  if 2 ≤ μ.card then
    if h0 : μ.onesCount = 0 then
      ofRowLensFin (fun i : Fin (μ.rowLen 0 + μ.colLen 0 - 1) ↦ crankFlipCase1aRow μ i)
        (crankFlipCase1a_anti μ h0)
    else if he : μ.gtOnesCount = 0 then
      ofRowLensFin (fun i : Fin (μ.colLen 1 + 1) ↦ crankFlipCase1bRow μ i)
        (crankFlipCase1b_anti μ he)
    else
      ofRowLensFin (fun i : Fin (crankFlipRho μ + μ.gtOnesCount) ↦ crankFlipCase2Row μ i)
        (crankFlipCase2_anti (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero he))
  else μ

/-- Definitional unfolding of `YoungDiagram.crankFlip`. -/
theorem crankFlip_def (μ : YoungDiagram) : crankFlip μ =
    if 2 ≤ μ.card then
      if h0 : μ.onesCount = 0 then
        ofRowLensFin (fun i : Fin (μ.rowLen 0 + μ.colLen 0 - 1) ↦ crankFlipCase1aRow μ i)
          (crankFlipCase1a_anti μ h0)
      else if he : μ.gtOnesCount = 0 then
        ofRowLensFin (fun i : Fin (μ.colLen 1 + 1) ↦ crankFlipCase1bRow μ i)
          (crankFlipCase1b_anti μ he)
      else
        ofRowLensFin (fun i : Fin (crankFlipRho μ + μ.gtOnesCount) ↦ crankFlipCase2Row μ i)
          (crankFlipCase2_anti (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero he))
    else μ := rfl

@[simp, grind =]
theorem crankFlip_bot : (⊥ : YoungDiagram).crankFlip = ⊥ := by
  have hbot : (⊥ : YoungDiagram).card = 0 := rfl
  rw [crankFlip_def, ite_eq_right (by rw [hbot]; decide)]

/-- On diagrams with `μ.card < 2`, `crankFlip` acts as the identity. -/
theorem crankFlip_of_card_lt_two {μ : YoungDiagram} (h : μ.card < 2) :
    μ.crankFlip = μ := by
  rw [crankFlip_def, ite_eq_right (not_le.mpr h)]

/-! ### Invariants, Crank Negation, and Involutivity of `crankFlip` -/

private theorem card_crankFlip_case1a {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (h0 : μ.onesCount = 0) :
    (ofRowLensFin (fun i : Fin (μ.rowLen 0 + μ.colLen 0 - 1) ↦ crankFlipCase1aRow μ i)
      (crankFlipCase1a_anti μ h0)).card = μ.card := by
  have hl : 1 ≤ μ.colLen 0 := by
    by_contra! hlt
    have h0' : μ.colLen 0 = 0 := by omega
    rw [card_eq_sum_range_rowLen μ le_rfl, h0'] at hcard
    simp at hcard
  have hr0 : 2 ≤ μ.rowLen 0 := two_le_rowLen_of_onesCount_eq_zero h0 hl
  rw [card_ofRowLensFin, Fin.sum_univ_eq_sum_range (crankFlipCase1aRow μ),
    show μ.rowLen 0 + μ.colLen 0 - 1 = (μ.colLen 0 - 1) + μ.rowLen 0 by omega,
    Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range (μ.colLen 0 - 1), crankFlipCase1aRow μ x =
      ∑ x ∈ Finset.range (μ.colLen 0 - 1), μ.rowLen (x + 1) :=
    Finset.sum_congr rfl fun x hx ↦ by
      dsimp only [crankFlipCase1aRow]
      exact ite_eq_left (Finset.mem_range.mp hx)
  have h2 : ∑ x ∈ Finset.range (μ.rowLen 0), crankFlipCase1aRow μ (μ.colLen 0 - 1 + x) =
      μ.rowLen 0 := by
    have hcon : ∀ x ∈ Finset.range (μ.rowLen 0),
        crankFlipCase1aRow μ (μ.colLen 0 - 1 + x) = 1 := fun x _ ↦ by
      dsimp only [crankFlipCase1aRow]
      exact ite_eq_right (by omega)
    rw [Finset.sum_congr rfl hcon]
    simp
  have hshift : ∑ x ∈ Finset.range (μ.colLen 0 - 1), μ.rowLen (1 + x) =
      ∑ x ∈ Finset.range (μ.colLen 0 - 1), μ.rowLen (x + 1) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [add_comm]
  rw [h1, h2]
  conv_rhs =>
    rw [card_eq_sum_range_rowLen μ le_rfl,
      show μ.colLen 0 = 1 + (μ.colLen 0 - 1) by omega, Finset.sum_range_add,
      Finset.sum_range_one, hshift]
  omega

private theorem card_crankFlip_case1b {μ : YoungDiagram} (he : μ.gtOnesCount = 0) :
    (ofRowLensFin (fun i : Fin (μ.colLen 1 + 1) ↦ crankFlipCase1bRow μ i)
      (crankFlipCase1b_anti μ he)).card = μ.card := by
  have hc1 := colLen_one_eq_colLen_zero_sub_onesCount μ
  have hw_le : μ.onesCount ≤ μ.colLen 0 := μ.onesCount_le_colLen_zero
  rw [card_ofRowLensFin, Fin.sum_univ_eq_sum_range (crankFlipCase1bRow μ), add_comm (μ.colLen 1) 1,
    Finset.sum_range_add, Finset.sum_range_one]
  have h0 : crankFlipCase1bRow μ 0 = μ.onesCount := by
    dsimp only [crankFlipCase1bRow]; exact ite_eq_left rfl
  have h1 : ∑ x ∈ Finset.range (μ.colLen 1), crankFlipCase1bRow μ (1 + x) =
      ∑ x ∈ Finset.range (μ.colLen 1), μ.rowLen x :=
    Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [crankFlipCase1bRow]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have htail : ∑ x ∈ Finset.range μ.onesCount, μ.rowLen (μ.colLen 1 + x) = μ.onesCount := by
    have hcon : ∀ x ∈ Finset.range μ.onesCount, μ.rowLen (μ.colLen 1 + x) = 1 := fun x hx ↦
      rowLen_eq_one_of_colLen_one_le (by omega) (by rw [Finset.mem_range] at hx; omega)
    rw [Finset.sum_congr rfl hcon]
    simp
  rw [h0, h1, card_eq_sum_range_rowLen μ le_rfl,
    show μ.colLen 0 = μ.colLen 1 + μ.onesCount by omega, Finset.sum_range_add, htail, add_comm]

private theorem card_crankFlip_case2 {μ : YoungDiagram} (hw : 0 < μ.onesCount)
    (he : 0 < μ.gtOnesCount) :
    (ofRowLensFin (fun i : Fin (crankFlipRho μ + μ.gtOnesCount) ↦ crankFlipCase2Row μ i)
      (crankFlipCase2_anti hw he)).card = μ.card := by
  have hrho_lt := crankFlipRho_lt_rowLen_zero he
  have hwr : μ.onesCount ≤ crankFlipRho μ := le_max_left _ _
  rw [card_ofRowLensFin, Fin.sum_univ_eq_sum_range (crankFlipCase2Row μ), Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range μ.gtOnesCount, crankFlipCase2Row μ (crankFlipRho μ + x) =
      μ.gtOnesCount := by
    have hcon : ∀ x ∈ Finset.range μ.gtOnesCount, crankFlipCase2Row μ (crankFlipRho μ + x) = 1 :=
      fun x _ ↦ by
        dsimp only [crankFlipCase2Row]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hcon]
    simp
  have hhead : ∑ i ∈ Finset.range (crankFlipRho μ), crankFlipCase2Row μ i =
      μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ) + (μ.onesCount - 1) +
        (∑ i ∈ Finset.Ico 1 μ.onesCount, μ.colLen i) +
        ∑ i ∈ Finset.Ico μ.onesCount (crankFlipRho μ), μ.colLen (i + 1) := by
    conv_lhs =>
      rw [show crankFlipRho μ = μ.onesCount + (crankFlipRho μ - μ.onesCount) by omega,
        Finset.sum_range_add]
    have hpart1 : ∑ i ∈ Finset.range μ.onesCount, crankFlipCase2Row μ i =
        μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ) + (μ.onesCount - 1) +
          ∑ i ∈ Finset.Ico 1 μ.onesCount, μ.colLen i := by
      conv_lhs =>
        rw [show μ.onesCount = 1 + (μ.onesCount - 1) by omega, Finset.sum_range_add,
          Finset.sum_range_one]
      have h0 : crankFlipCase2Row μ 0 = μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ) := by
        dsimp only [crankFlipCase2Row]; exact ite_eq_left rfl
      have hmid : ∑ x ∈ Finset.range (μ.onesCount - 1), crankFlipCase2Row μ (1 + x) =
          (μ.onesCount - 1) + ∑ i ∈ Finset.Ico 1 μ.onesCount, μ.colLen i := by
        have hcon : ∑ x ∈ Finset.range (μ.onesCount - 1), crankFlipCase2Row μ (1 + x) =
            ∑ x ∈ Finset.range (μ.onesCount - 1), (1 + μ.colLen (1 + x)) :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [Finset.mem_range] at hx
            dsimp only [crankFlipCase2Row]
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, Finset.sum_Ico_eq_sum_range]
      rw [h0, hmid]; omega
    have hpart2 :
        ∑ x ∈ Finset.range (crankFlipRho μ - μ.onesCount),
            crankFlipCase2Row μ (μ.onesCount + x) =
          ∑ i ∈ Finset.Ico μ.onesCount (crankFlipRho μ), μ.colLen (i + 1) := by
      have hcon :
          ∑ x ∈ Finset.range (crankFlipRho μ - μ.onesCount),
              crankFlipCase2Row μ (μ.onesCount + x) =
            ∑ x ∈ Finset.range (crankFlipRho μ - μ.onesCount),
              μ.colLen (μ.onesCount + x + 1) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.mem_range] at hx
          dsimp only [crankFlipCase2Row]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hcon, Finset.sum_Ico_eq_sum_range]
    rw [hpart1, hpart2]
  rw [htail, hhead, ← sum_range_colLen_eq_card μ]
  have hrhs : ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j =
      μ.colLen 0 + (∑ i ∈ Finset.Ico 1 μ.onesCount, μ.colLen i) + μ.colLen μ.onesCount +
        (∑ i ∈ Finset.Ico μ.onesCount (crankFlipRho μ), μ.colLen (i + 1)) +
        (μ.rowLen 0 - crankFlipRho μ - 1) := by
    conv_lhs =>
      rw [show μ.rowLen 0 = (crankFlipRho μ + 1) + (μ.rowLen 0 - (crankFlipRho μ + 1)) by omega,
        Finset.sum_range_add]
    have htailR : ∑ x ∈ Finset.range (μ.rowLen 0 - (crankFlipRho μ + 1)),
        μ.colLen ((crankFlipRho μ + 1) + x) = μ.rowLen 0 - crankFlipRho μ - 1 := by
      have hcon : ∀ x ∈ Finset.range (μ.rowLen 0 - (crankFlipRho μ + 1)),
          μ.colLen ((crankFlipRho μ + 1) + x) = 1 := fun x hx ↦ by
        rw [Finset.mem_range] at hx
        have hc0 : (0, crankFlipRho μ + 1 + x) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
        have hpos : 0 < μ.colLen (crankFlipRho μ + 1 + x) := mem_iff_lt_colLen.mp hc0
        have hnot : ¬ 1 < μ.colLen (crankFlipRho μ + 1 + x) := fun hlt ↦ by
          have hr1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
          have hrho : μ.rowLen 1 - 1 ≤ crankFlipRho μ := le_max_right _ _
          omega
        omega
      rw [Finset.sum_congr rfl hcon]
      simp; omega
    have hheadR : ∑ j ∈ Finset.range (crankFlipRho μ + 1), μ.colLen j =
        μ.colLen 0 + (∑ i ∈ Finset.Ico 1 μ.onesCount, μ.colLen i) + μ.colLen μ.onesCount +
          ∑ i ∈ Finset.Ico μ.onesCount (crankFlipRho μ), μ.colLen (i + 1) := by
      conv_lhs =>
        rw [show crankFlipRho μ + 1 = (μ.onesCount + 1) + (crankFlipRho μ - μ.onesCount) by omega,
          Finset.sum_range_add]
      have ha : ∑ j ∈ Finset.range (μ.onesCount + 1), μ.colLen j =
          μ.colLen 0 + (∑ i ∈ Finset.Ico 1 μ.onesCount, μ.colLen i) + μ.colLen μ.onesCount := by
        rw [Finset.sum_range_succ]
        conv_lhs =>
          arg 1
          rw [show μ.onesCount = 1 + (μ.onesCount - 1) by omega, Finset.sum_range_add,
            Finset.sum_range_one]
        rw [Finset.sum_Ico_eq_sum_range]
      have hb : ∑ x ∈ Finset.range (crankFlipRho μ - μ.onesCount),
          μ.colLen (μ.onesCount + 1 + x) =
          ∑ i ∈ Finset.Ico μ.onesCount (crankFlipRho μ), μ.colLen (i + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring_nf
      rw [ha, hb]
    rw [htailR, hheadR]
  have hc0 := colLen_one_eq_colLen_zero_sub_onesCount μ
  have hcol0 : μ.colLen 0 = μ.colLen 1 + μ.onesCount := by
    have := μ.onesCount_le_colLen_zero; omega
  have he_eq : μ.gtOnesCount = μ.colLen μ.onesCount := gtOnesCount_eq_colLen μ
  rw [hrhs, hcol0, ← he_eq]
  omega

/-- `YoungDiagram.crankFlip` preserves cell count `card`. -/
@[simp]
theorem card_crankFlip (μ : YoungDiagram) : μ.crankFlip.card = μ.card := by
  rw [crankFlip_def]
  split_ifs with hcard h0 he
  · exact card_crankFlip_case1a hcard h0
  · exact card_crankFlip_case1b he
  · exact card_crankFlip_case2 (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero he)
  · rfl

private theorem onesCount_ofRowLensFin_eq_card_filter {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (hpos : ∀ i : Fin n, 0 < f i) :
    (ofRowLensFin f hf).onesCount = (Finset.univ.filter fun i : Fin n ↦ f i = 1).card := by
  have hcol0 : (ofRowLensFin f hf).colLen 0 = n := by
    refine le_antisymm (colLen_zero_ofRowLensFin_le f hf) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · have hmem : n - 1 < (ofRowLensFin f hf).colLen 0 :=
        mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by
          rw [rowLen_ofRowLensFin f hf ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
          exact hpos _))
      omega
  rw [onesCount_def, rowMult_def, hcol0]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    simpa [rowLen_ofRowLensFin f hf ⟨i, hi.1⟩] using hi.2
  · exact congrArg Fin.val h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, by
      simpa [rowLen_ofRowLensFin f hf j] using hj⟩, Fin.ext rfl⟩

private theorem colLen_of_bgCase1a {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (h0 : μ.onesCount = 0) :
    let ν := ofRowLensFin (fun i : Fin (μ.rowLen 0 + μ.colLen 0 - 1) ↦ crankFlipCase1aRow μ i)
      (crankFlipCase1a_anti μ h0)
    ν.colLen 0 = μ.rowLen 0 + μ.colLen 0 - 1 ∧ ν.colLen 1 = μ.colLen 0 - 1 ∧
      ν.onesCount = μ.rowLen 0 ∧ ν.gtOnesCount = 0 ∧ ν.crank = -μ.crank := by
  set n := μ.rowLen 0 + μ.colLen 0 - 1
  set f : Fin n → ℕ := fun i ↦ crankFlipCase1aRow μ i
  set ν := ofRowLensFin f (crankFlipCase1a_anti μ h0)
  have hl : 1 ≤ μ.colLen 0 := by
    by_contra! hlt
    rw [card_eq_sum_range_rowLen μ le_rfl, show μ.colLen 0 = 0 by omega] at hcard
    simp at hcard
  have hr0 : 2 ≤ μ.rowLen 0 := two_le_rowLen_of_onesCount_eq_zero h0 hl
  have hpos : ∀ i : Fin n, 0 < f i := fun i ↦ by
    dsimp [f, crankFlipCase1aRow]
    split_ifs with hi
    · exact (two_le_rowLen_of_onesCount_eq_zero h0 (by omega)).trans' (Nat.le_succ 1)
    · exact Nat.one_pos
  have hcol0 : ν.colLen 0 = n := by
    rw [colLen_ofRowLensFin]
    have hset : (Finset.univ.filter fun i : Fin n ↦ 0 < f i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ hpos i
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hones : ν.onesCount = μ.rowLen 0 := by
    rw [onesCount_ofRowLensFin_eq_card_filter f (crankFlipCase1a_anti μ h0) hpos]
    have hset : (Finset.univ.filter fun i : Fin n ↦ f i = 1) =
        Finset.univ.filter fun i : Fin n ↦ μ.colLen 0 - 1 ≤ (i : ℕ) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      dsimp only [f, crankFlipCase1aRow]
      by_cases hi : (i : ℕ) < μ.colLen 0 - 1
      · rw [ite_eq_left hi]
        have h2 := two_le_rowLen_of_onesCount_eq_zero h0 (by omega : (i : ℕ) + 1 < μ.colLen 0)
        omega
      · rw [ite_eq_right hi]
        exact ⟨fun _ ↦ Nat.not_lt.mp hi, fun _ ↦ rfl⟩
    rw [hset]
    conv_rhs => rw [← Finset.card_range (μ.rowLen 0)]
    refine Finset.card_bij (fun i _ ↦ (i : ℕ) - (μ.colLen 0 - 1))
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at hk
      refine ⟨⟨(μ.colLen 0 - 1) + k, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hcol1 : ν.colLen 1 = μ.colLen 0 - 1 := by
    have := colLen_one_eq_colLen_zero_sub_onesCount ν
    omega
  have hgt : ν.gtOnesCount = 0 := by
    rw [gtOnesCount_eq_zero_iff_rowLen_zero_le, hones]
    by_cases h0' : 0 < n
    · rw [rowLen_ofRowLensFin f (crankFlipCase1a_anti μ h0) ⟨0, h0'⟩]
      dsimp [f, crankFlipCase1aRow]
      split_ifs with hlt
      · exact μ.rowLen_anti 0 1 (Nat.zero_le 1)
      · exact (Nat.le_succ 1).trans hr0
    · omega
  have hcr : ν.crank = -μ.crank := by
    rw [crank_of_onesCount_pos (by omega), hgt, hones, crank_of_onesCount_eq_zero h0]
    simp
  exact ⟨hcol0, hcol1, hones, hgt, hcr⟩

private theorem colLen_of_bgCase1b {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (hw : 0 < μ.onesCount) (he : μ.gtOnesCount = 0) :
    let ν := ofRowLensFin (fun i : Fin (μ.colLen 1 + 1) ↦ crankFlipCase1bRow μ i)
      (crankFlipCase1b_anti μ he)
    ν.onesCount = 0 ∧ ν.rowLen 0 = μ.onesCount ∧ ν.colLen 0 = μ.colLen 1 + 1 ∧
      ν.crank = -μ.crank := by
  set n := μ.colLen 1 + 1
  set f : Fin n → ℕ := fun i ↦ crankFlipCase1bRow μ i
  set ν := ofRowLensFin f (crankFlipCase1b_anti μ he)
  have hw2 : 2 ≤ μ.onesCount := two_le_onesCount_of_gtOnesCount_eq_zero hcard hw he
  have h2le : ∀ i : Fin n, 2 ≤ f i := fun i ↦ by
    dsimp [f, crankFlipCase1bRow]
    split_ifs with hi
    · exact hw2
    · exact rowLen_lt_colLen_one_ge_two μ (by omega)
  have hcol0 : ν.colLen 0 = n := by
    rw [colLen_ofRowLensFin]
    have hset : (Finset.univ.filter fun i : Fin n ↦ 0 < f i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ (h2le i).trans' (by omega)
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hones : ν.onesCount = 0 := by
    rw [onesCount_ofRowLensFin_eq_card_filter f (crankFlipCase1b_anti μ he)
      fun i ↦ (h2le i).trans' (by omega), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := h2le i
    rw [Finset.mem_filter] at hi
    omega
  have hr0 : ν.rowLen 0 = μ.onesCount := by
    rw [rowLen_ofRowLensFin f (crankFlipCase1b_anti μ he) ⟨0, Nat.succ_pos _⟩]
    rfl
  have hcr : ν.crank = -μ.crank := by
    rw [crank_of_onesCount_eq_zero hones, hr0, crank_of_onesCount_pos hw, he]
    simp
  exact ⟨hones, hr0, hcol0, hcr⟩

private theorem colLen_of_bgCase2 {μ : YoungDiagram} (hw : 0 < μ.onesCount)
    (he : 0 < μ.gtOnesCount) :
    let ν := ofRowLensFin (fun i : Fin (crankFlipRho μ + μ.gtOnesCount) ↦ crankFlipCase2Row μ i)
      (crankFlipCase2_anti hw he)
    ν.colLen 0 = crankFlipRho μ + μ.gtOnesCount ∧ ν.colLen 1 = crankFlipRho μ ∧
      ν.onesCount = μ.gtOnesCount ∧ ν.gtOnesCount = μ.onesCount ∧
      crankFlipRho ν = μ.colLen 1 ∧ ν.crank = -μ.crank := by
  set r := crankFlipRho μ
  set e := μ.gtOnesCount
  set w := μ.onesCount
  set n := r + e
  set f : Fin n → ℕ := fun i ↦ crankFlipCase2Row μ i
  set ν := ofRowLensFin f (crankFlipCase2_anti hw he)
  have hrho_lt : r < μ.rowLen 0 := crankFlipRho_lt_rowLen_zero he
  have hwr : w ≤ r := le_max_left _ _
  have he_col : e = μ.colLen w := gtOnesCount_eq_colLen μ
  have hc1_pos : 1 ≤ μ.colLen 1 := by
    rw [he_col] at he
    exact he.trans_le (μ.colLen_anti 1 w hw)
  have h2le_of_lt : ∀ i : ℕ, i < r → 2 ≤ crankFlipCase2Row μ i := fun i hi ↦ by
    dsimp [crankFlipCase2Row]
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0]; omega
    · rw [ite_eq_right hi0]
      by_cases hiw : i < w
      · rw [ite_eq_left hiw]
        have := (he.trans_eq he_col).trans_le (μ.colLen_anti i w hiw.le)
        omega
      · rw [ite_eq_right hiw, ite_eq_left hi]
        have hr_eq : r = μ.rowLen 1 - 1 := by
          dsimp [r] at hi ⊢
          rw [crankFlipRho_def] at hi ⊢
          rcases le_max_iff.mp hi.le with hle | _
          · omega
          · exact max_eq_right (by omega)
        exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
  have h1_of_ge : ∀ i : ℕ, r ≤ i → crankFlipCase2Row μ i = 1 := fun i hi ↦ by
    dsimp [crankFlipCase2Row]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hpos : ∀ i : Fin n, 0 < f i := fun i ↦ by
    by_cases hi : (i : ℕ) < r
    · exact (h2le_of_lt i hi).trans' (by omega)
    · rw [show f i = 1 from h1_of_ge i (Nat.not_lt.mp hi)]; exact Nat.one_pos
  have hcol0 : ν.colLen 0 = n := by
    rw [colLen_ofRowLensFin]
    have hset : (Finset.univ.filter fun i : Fin n ↦ 0 < f i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ hpos i
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hones : ν.onesCount = e := by
    rw [onesCount_ofRowLensFin_eq_card_filter f (crankFlipCase2_anti hw he) hpos]
    have hset : (Finset.univ.filter fun i : Fin n ↦ f i = 1) =
        Finset.univ.filter fun i : Fin n ↦ r ≤ (i : ℕ) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      by_cases hi : (i : ℕ) < r
      · have := h2le_of_lt i hi; dsimp only [f]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · have hle := Nat.not_lt.mp hi
        dsimp only [f]
        exact ⟨fun _ ↦ hle, fun _ ↦ h1_of_ge i hle⟩
    rw [hset]
    conv_rhs => rw [← Finset.card_range e]
    refine Finset.card_bij (fun i _ ↦ (i : ℕ) - r)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      have := i.isLt
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at hk
      refine ⟨⟨r + k, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcol1 : ν.colLen 1 = r := by
    have := colLen_one_eq_colLen_zero_sub_onesCount ν
    omega
  have hgt : ν.gtOnesCount = w := by
    rw [gtOnesCount_eq_colLen, hones, colLen_ofRowLensFin]
    have hset : (Finset.univ.filter fun i : Fin n ↦ e < f i) =
        Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < w := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      by_cases hiw : (i : ℕ) < w
      · refine ⟨fun _ ↦ hiw, fun _ ↦ ?_⟩
        dsimp [f, crankFlipCase2Row]
        by_cases hi0 : (i : ℕ) = 0
        · rw [ite_eq_left hi0]; have := μ.colLen_anti 1 w hw; rw [← he_col] at this; omega
        · rw [ite_eq_right hi0, ite_eq_left hiw]
          have := μ.colLen_anti i w hiw.le; rw [← he_col] at this; omega
      · refine ⟨fun hlt ↦ False.elim ?_, fun h ↦ absurd h hiw⟩
        have hile : w ≤ (i : ℕ) := Nat.not_lt.mp hiw
        dsimp [f, crankFlipCase2Row] at hlt
        rw [ite_eq_right (by omega), ite_eq_right hiw] at hlt
        split_ifs at hlt with hir
        · have := μ.colLen_anti w (i + 1) (by omega); rw [← he_col] at this; omega
        · omega
    rw [hset]
    conv_rhs => rw [← Finset.card_range w]
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      exact hi
    · rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  have hrho_nu : crankFlipRho ν = μ.colLen 1 := by
    rw [crankFlipRho_def, hones]
    by_cases hw1 : w = 1
    · have he_c1 : e = μ.colLen 1 := by rw [he_col, hw1]
      rw [← he_c1]
      have hr1_le : ν.rowLen 1 ≤ e := by
        by_cases h1n : 1 < n
        · rw [rowLen_ofRowLensFin f (crankFlipCase2_anti hw he) ⟨1, h1n⟩]
          dsimp [f, crankFlipCase2Row]
          rw [ite_eq_right (by omega : ¬ 1 < w)]
          split_ifs with h1r
          · exact (μ.colLen_anti 1 2 (by omega)).trans he_c1.symm.le
          · exact he
        · rw [rowLen_ofRowLensFin_eq_zero_of_le f (crankFlipCase2_anti hw he) (Nat.not_lt.mp h1n)]
          exact Nat.zero_le _
      exact max_eq_left (by omega)
    · have hw2 : 2 ≤ w := by omega
      have h1n : 1 < n := by omega
      have hvr1 : ν.rowLen 1 = 1 + μ.colLen 1 := by
        rw [rowLen_ofRowLensFin f (crankFlipCase2_anti hw he) ⟨1, h1n⟩]
        dsimp [f, crankFlipCase2Row]
        rw [ite_eq_left (by omega : 1 < μ.onesCount)]
      rw [hvr1, Nat.add_sub_cancel_left]
      exact max_eq_right (by rw [he_col]; exact μ.colLen_anti 1 w hw)
  have hcr : ν.crank = -μ.crank := by
    rw [crank_of_onesCount_pos (by omega), hgt, hones, crank_of_onesCount_pos hw]
    dsimp only [w, e]
    ring
  exact ⟨hcol0, hcol1, hones, hgt, hrho_nu, hcr⟩

/-- On diagrams with `2 ≤ μ.card`, `YoungDiagram.crankFlip` negates the crank:
`μ.crankFlip.crank = -μ.crank`. -/
theorem crank_crankFlip {μ : YoungDiagram} (hcard : 2 ≤ μ.card) :
    μ.crankFlip.crank = -μ.crank := by
  rw [crankFlip_def, ite_eq_left hcard]
  split_ifs with h0 he
  · exact (colLen_of_bgCase1a hcard h0).2.2.2.2
  · exact (colLen_of_bgCase1b hcard (Nat.pos_of_ne_zero h0) he).2.2.2
  · exact (colLen_of_bgCase2 (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero he)).2.2.2.2.2

private theorem crankFlip_case1a_case1b {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (h0 : μ.onesCount = 0) : μ.crankFlip.crankFlip = μ := by
  set n := μ.rowLen 0 + μ.colLen 0 - 1
  set ν := ofRowLensFin (fun i : Fin n ↦ crankFlipCase1aRow μ i) (crankFlipCase1a_anti μ h0)
  have hl : 1 ≤ μ.colLen 0 := by
    by_contra! hlt
    rw [card_eq_sum_range_rowLen μ le_rfl, show μ.colLen 0 = 0 by omega] at hcard
    simp at hcard
  have hr0 : 2 ≤ μ.rowLen 0 := two_le_rowLen_of_onesCount_eq_zero h0 hl
  have hν_eq : μ.crankFlip = ν := by
    rw [crankFlip_def, ite_eq_left hcard, dite_eq_left h0]
  have hν_card : 2 ≤ ν.card := by rw [← hν_eq, card_crankFlip]; exact hcard
  obtain ⟨hν_col0, hν_col1, hν_ones, hν_gt, _⟩ := colLen_of_bgCase1a hcard h0
  have hν_ones_ne : ν.onesCount ≠ 0 := by rw [hν_ones]; omega
  have hν_flip : ν.crankFlip =
      ofRowLensFin (fun i : Fin (ν.colLen 1 + 1) ↦ crankFlipCase1bRow ν i)
        (crankFlipCase1b_anti ν hν_gt) := by
    rw [crankFlip_def, ite_eq_left hν_card, dite_eq_right hν_ones_ne, dite_eq_left hν_gt]
  rw [hν_eq, hν_flip]
  refine rowLen_injective (funext fun i ↦ ?_)
  have hn_pos : 0 < n := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [rowLen_ofRowLensFin _ _ ⟨0, Nat.succ_pos _⟩]
    dsimp [crankFlipCase1bRow]; rw [hν_ones]
  · by_cases hi : i < ν.colLen 1 + 1
    · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
      dsimp [crankFlipCase1bRow]; rw [ite_eq_right hipos.ne']
      rw [hν_col1] at hi
      have hlt_n : i - 1 < n := by omega
      rw [show ν.rowLen (i - 1) = crankFlipCase1aRow μ (i - 1) from
        rowLen_ofRowLensFin _ (crankFlipCase1a_anti μ h0) ⟨i - 1, hlt_n⟩]
      dsimp [crankFlipCase1aRow]
      rw [ite_eq_left (by omega), Nat.sub_add_cancel hipos]
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
      exact (rowLen_eq_zero_iff.mpr (by rw [hν_col1] at hi; omega)).symm

private theorem crankFlip_case1b_case1a {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (hw : 0 < μ.onesCount) (he : μ.gtOnesCount = 0) : μ.crankFlip.crankFlip = μ := by
  set n := μ.colLen 1 + 1
  set ν := ofRowLensFin (fun i : Fin n ↦ crankFlipCase1bRow μ i) (crankFlipCase1b_anti μ he)
  have hν_eq : μ.crankFlip = ν := by
    rw [crankFlip_def, ite_eq_left hcard, dite_eq_right hw.ne', dite_eq_left he]
  have hν_card : 2 ≤ ν.card := by rw [← hν_eq, card_crankFlip]; exact hcard
  obtain ⟨hν_ones, hν_r0, hν_col0, _⟩ := colLen_of_bgCase1b hcard hw he
  have hν_flip : ν.crankFlip =
      ofRowLensFin (fun i : Fin (ν.rowLen 0 + ν.colLen 0 - 1) ↦ crankFlipCase1aRow ν i)
        (crankFlipCase1a_anti ν hν_ones) := by
    rw [crankFlip_def, ite_eq_left hν_card, dite_eq_left hν_ones]
  rw [hν_eq, hν_flip]
  refine rowLen_injective (funext fun i ↦ ?_)
  have hc1 := colLen_one_eq_colLen_zero_sub_onesCount μ
  have hw_le : μ.onesCount ≤ μ.colLen 0 := μ.onesCount_le_colLen_zero
  have hlen : ν.rowLen 0 + ν.colLen 0 - 1 = μ.colLen 0 := by
    rw [hν_r0, hν_col0]; omega
  by_cases hi : i < ν.rowLen 0 + ν.colLen 0 - 1
  · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
    dsimp [crankFlipCase1aRow]
    by_cases hilt : i < ν.colLen 0 - 1
    · rw [ite_eq_left hilt]
      have hi1 : i + 1 < n := by rw [hν_col0] at hilt; omega
      rw [rowLen_ofRowLensFin _ (crankFlipCase1b_anti μ he) ⟨i + 1, hi1⟩]
      dsimp [crankFlipCase1bRow]
    · rw [ite_eq_right hilt]
      rw [hν_col0] at hilt
      exact (rowLen_eq_one_of_colLen_one_le (by omega) (by omega)).symm
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
    exact (rowLen_eq_zero_iff.mpr (by omega)).symm

private theorem crankFlip_case2_case2 {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (hw : 0 < μ.onesCount) (he : 0 < μ.gtOnesCount) : μ.crankFlip.crankFlip = μ := by
  set r := crankFlipRho μ
  set e := μ.gtOnesCount
  set w := μ.onesCount
  set ν := ofRowLensFin (fun i : Fin (r + e) ↦ crankFlipCase2Row μ i) (crankFlipCase2_anti hw he)
  have hν_eq : μ.crankFlip = ν := by
    rw [crankFlip_def, ite_eq_left hcard, dite_eq_right hw.ne', dite_eq_right he.ne']
  have hν_card : 2 ≤ ν.card := by rw [← hν_eq, card_crankFlip]; exact hcard
  obtain ⟨hν_col0, hν_col1, hν_ones, hν_gt, hν_rho, _⟩ := colLen_of_bgCase2 hw he
  have hν_flip : ν.crankFlip =
      ofRowLensFin (fun i : Fin (crankFlipRho ν + ν.gtOnesCount) ↦ crankFlipCase2Row ν i)
        (crankFlipCase2_anti (by rw [hν_ones]; exact he) (by rw [hν_gt]; exact hw)) := by
    rw [crankFlip_def, ite_eq_left hν_card, dite_eq_right (by rw [hν_ones]; exact he.ne'),
      dite_eq_right (by rw [hν_gt]; exact hw.ne')]
  rw [hν_eq, hν_flip]
  have hc0 := colLen_one_eq_colLen_zero_sub_onesCount μ
  have hw_le : w ≤ μ.colLen 0 := μ.onesCount_le_colLen_zero
  have hwr : w ≤ r := le_max_left _ _
  have he_col : e = μ.colLen w := gtOnesCount_eq_colLen μ
  have hlen : crankFlipRho ν + ν.gtOnesCount = μ.colLen 0 := by
    rw [hν_rho, hν_gt]; omega
  refine rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < crankFlipRho ν + ν.gtOnesCount
  · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
    dsimp [crankFlipCase2Row]
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl, hν_col1, hν_rho]
      have hr0_nu : ν.rowLen 0 = μ.colLen 1 + (μ.rowLen 0 - r) := by
        rw [rowLen_ofRowLensFin _ _ ⟨0, by omega⟩]
        dsimp [crankFlipCase2Row]
      have hrho_lt := crankFlipRho_lt_rowLen_zero he
      rw [hr0_nu]; omega
    · rw [ite_eq_right hi0]
      by_cases hie : i < ν.onesCount
      · rw [ite_eq_left hie]
        rw [hν_ones] at hie
        have hcol_nu : ν.colLen i = μ.rowLen i - 1 := by
          rw [colLen_ofRowLensFin]
          have hset : (Finset.univ.filter fun k : Fin (r + e) ↦ i < crankFlipCase2Row μ k) =
              Finset.univ.filter fun k : Fin (r + e) ↦ (k : ℕ) < μ.rowLen i - 1 := by
            ext k
            rw [Finset.mem_filter, Finset.mem_filter]
            refine and_congr_right fun _ ↦ ?_
            have hlt_r : w < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
            have hmi_le : μ.rowLen i - 1 ≤ r := by
              have := μ.rowLen_anti 1 i (by omega)
              dsimp [r]; rw [crankFlipRho_def]; omega
            by_cases hk0 : (k : ℕ) = 0
            · dsimp [crankFlipCase2Row]
              rw [ite_eq_left hk0]
              have h1 : 1 ≤ μ.colLen 1 :=
                (he.trans_eq he_col).trans_le (μ.colLen_anti 1 w hw)
              have hlt : 1 < μ.rowLen 0 - r + μ.colLen 1 := by
                have := crankFlipRho_lt_rowLen_zero he; omega
              have hir : i < μ.colLen 1 :=
                lt_of_lt_of_le (by rw [← he_col]; exact hie) (μ.colLen_anti 1 w hw)
              constructor <;> intro _ <;> omega
            · by_cases hkw : (k : ℕ) < w
              · dsimp [crankFlipCase2Row]
                rw [ite_eq_right hk0, ite_eq_left hkw]
                have hki := (he.trans_eq he_col).trans_le (μ.colLen_anti k w hkw.le)
                have hk_lt_row : (k : ℕ) < μ.rowLen i ↔ i < μ.colLen (k : ℕ) := by
                  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
                constructor <;> intro h <;> omega
              · have hwk : w ≤ (k : ℕ) := Nat.not_lt.mp hkw
                by_cases hkr : (k : ℕ) < r
                · dsimp [crankFlipCase2Row]
                  rw [ite_eq_right hk0, ite_eq_right hkw, ite_eq_left hkr]
                  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
                  omega
                · have hrk : r ≤ (k : ℕ) := Nat.not_lt.mp hkr
                  dsimp [crankFlipCase2Row]
                  rw [ite_eq_right hk0, ite_eq_right hkw, ite_eq_right hkr]
                  constructor <;> intro h <;> omega
          rw [hset]
          have hlt_r : w < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
          have hmi_le : μ.rowLen i - 1 ≤ r := by
            have := μ.rowLen_anti 1 i (by omega)
            dsimp [r]; rw [crankFlipRho_def]; omega
          conv_rhs => rw [← Finset.card_range (μ.rowLen i - 1)]
          refine Finset.card_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
            exact hk
          · rw [Finset.mem_range] at ha
            exact ⟨⟨a, by omega⟩, by simp [ha], rfl⟩
        have hpos_mi : 1 ≤ μ.rowLen i := by
          have := (he.trans_eq he_col).trans_le (μ.colLen_anti 0 w hw.le)
          have hmem : (i, 0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
          exact mem_iff_lt_rowLen.mp hmem
        rw [hcol_nu]; omega
      · rw [ite_eq_right hie]
        rw [hν_ones] at hie
        by_cases hirho : i < crankFlipRho ν
        · rw [ite_eq_left hirho]
          rw [hν_rho] at hirho
          rw [colLen_ofRowLensFin]
          have hset : (Finset.univ.filter fun k : Fin (r + e) ↦ i + 1 < crankFlipCase2Row μ k) =
              Finset.univ.filter fun k : Fin (r + e) ↦ (k : ℕ) < μ.rowLen i := by
            ext k
            rw [Finset.mem_filter, Finset.mem_filter]
            refine and_congr_right fun _ ↦ ?_
            have hle_w : μ.rowLen i ≤ w := by
              by_contra! hgt
              have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt)
              rw [← he_col] at this; omega
            have h1_lt : 1 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hirho)
            by_cases hk0 : (k : ℕ) = 0
            · dsimp [crankFlipCase2Row]
              rw [ite_eq_left hk0]
              have hlt : i + 1 < μ.colLen 1 + (μ.rowLen 0 - r) := by
                have := crankFlipRho_lt_rowLen_zero he; omega
              constructor <;> intro _ <;> omega
            · by_cases hkw : (k : ℕ) < w
              · dsimp [crankFlipCase2Row]
                rw [ite_eq_right hk0, ite_eq_left hkw]
                have hk_row : i + 1 < 1 + μ.colLen (k : ℕ) ↔ i < μ.colLen (k : ℕ) := by omega
                rw [hk_row, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
              · have hwk : w ≤ (k : ℕ) := Nat.not_lt.mp hkw
                dsimp [crankFlipCase2Row]
                rw [ite_eq_right hk0, ite_eq_right hkw]
                split_ifs with hkr
                · have hle : μ.colLen (k + 1) ≤ e :=
                    (μ.colLen_anti w (k + 1) (by omega)).trans_eq he_col.symm
                  constructor <;> intro h <;> omega
                · constructor <;> intro h <;> omega
          rw [hset]
          have hle_w : μ.rowLen i ≤ w := by
            by_contra! hgt
            have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt)
            rw [← he_col] at this; omega
          conv_rhs => rw [← Finset.card_range (μ.rowLen i)]
          refine Finset.card_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
            exact hk
          · rw [Finset.mem_range] at ha
            exact ⟨⟨a, by omega⟩, by simp [ha], rfl⟩
        · rw [ite_eq_right hirho]
          rw [hν_rho] at hirho
          exact (rowLen_eq_one_of_colLen_one_le (Nat.not_lt.mp hirho) (by omega)).symm
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
    exact (rowLen_eq_zero_iff.mpr (by omega)).symm

/-- `YoungDiagram.crankFlip` is an involution on `YoungDiagram`. -/
@[simp]
theorem crankFlip_crankFlip (μ : YoungDiagram) : μ.crankFlip.crankFlip = μ := by
  by_cases hcard : 2 ≤ μ.card
  · by_cases h0 : μ.onesCount = 0
    · exact crankFlip_case1a_case1b hcard h0
    · by_cases he : μ.gtOnesCount = 0
      · exact crankFlip_case1b_case1a hcard (Nat.pos_of_ne_zero h0) he
      · exact crankFlip_case2_case2 hcard (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero he)
  · rw [crankFlip_of_card_lt_two (not_le.mp hcard), crankFlip_of_card_lt_two (not_le.mp hcard)]

end YoungDiagram

namespace Nat.Partition

/-! ### Berkovich--Garvan Involution and Crank Symmetry on `Nat.Partition n` -/

/-- **Berkovich--Garvan involution** on `n.Partition` (acting as the identity when `n < 2`). -/
def crankFlip {n : ℕ} (p : n.Partition) : n.Partition :=
  (YoungDiagram.ofPartition p).crankFlip.toPartition
    (by rw [YoungDiagram.card_crankFlip, YoungDiagram.card_ofPartition])

/-- Definitional unfolding of `Nat.Partition.crankFlip`. -/
theorem crankFlip_def {n : ℕ} (p : n.Partition) :
    p.crankFlip = (YoungDiagram.ofPartition p).crankFlip.toPartition
      (by rw [YoungDiagram.card_crankFlip, YoungDiagram.card_ofPartition]) := rfl

@[simp]
theorem ofPartition_crankFlip {n : ℕ} (p : n.Partition) :
    YoungDiagram.ofPartition p.crankFlip = (YoungDiagram.ofPartition p).crankFlip := by
  rw [crankFlip_def, YoungDiagram.ofPartition_toPartition]

@[simp]
theorem crankFlip_crankFlip {n : ℕ} (p : n.Partition) : p.crankFlip.crankFlip = p := by
  apply YoungDiagram.ofPartition_injective
  simp

/-- For `2 ≤ n`, `Nat.Partition.crankFlip` negates the crank: `p.crankFlip.crank = -p.crank`. -/
theorem crank_crankFlip {n : ℕ} (hn : 2 ≤ n) (p : n.Partition) :
    p.crankFlip.crank = -p.crank := by
  rw [← crank_ofPartition, ofPartition_crankFlip,
    YoungDiagram.crank_crankFlip (by simpa using hn), crank_ofPartition]

/-- **Berkovich--Garvan involution equivalence** `n.Partition ≃ n.Partition`. -/
def crankFlipEquiv (n : ℕ) : n.Partition ≃ n.Partition where
  toFun := crankFlip
  invFun := crankFlip
  left_inv := crankFlip_crankFlip
  right_inv := crankFlip_crankFlip

@[simp]
theorem crankFlipEquiv_apply {n : ℕ} (p : n.Partition) :
    crankFlipEquiv n p = p.crankFlip := rfl

@[simp]
theorem crankFlipEquiv_symm_apply {n : ℕ} (p : n.Partition) :
    (crankFlipEquiv n).symm p = p.crankFlip := rfl

/-- For `2 ≤ n` and any `m : ℤ`, the number of partitions of `n` with crank `m` equals the
number of partitions of `n` with crank `-m`. -/
theorem card_filter_crank_eq_neg {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    #{p : n.Partition | p.crank = m} = #{p : n.Partition | p.crank = -m} := by
  refine Finset.card_bij (fun p _ ↦ p.crankFlip) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [crank_crankFlip hn, hp]
  · exact (crankFlipEquiv n).injective h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨q.crankFlip, by rw [crank_crankFlip hn, hq, neg_neg], crankFlip_crankFlip q⟩

/-- **Andrews--Garvan crank symmetry**: for all `m : ℤ` and `n : ℕ`, `C(m, n) = C(-m, n)`. -/
theorem crankCount_neg (m : ℤ) (n : ℕ) : crankCount m n = crankCount (-m) n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · simp
  · rw [crankCount_def, crankCount_def, ite_eq_left rfl, ite_eq_left rfl]
    split_ifs <;> omega
  · rw [crankCount_of_two_le hn2, crankCount_of_two_le hn2, card_filter_crank_eq_neg hn2]

/-- For `2 ≤ n` and any `j : ℤ`, the number of partitions of `n` with `j ≤ p.crank` equals the
number of partitions of `n` with `p.crank ≤ -j`. -/
theorem card_filter_le_crank_eq {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    #{p : n.Partition | j ≤ p.crank} = #{p : n.Partition | p.crank ≤ -j} := by
  refine Finset.card_bij (fun p _ ↦ p.crankFlip) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [crank_crankFlip hn]; omega
  · exact (crankFlipEquiv n).injective h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨q.crankFlip, by rw [crank_crankFlip hn]; omega, crankFlip_crankFlip q⟩

/-! ### Concrete Involution and Sharpness Witnesses -/

/-- Concrete witnesses for Berkovich--Garvan's involution (matching `(2) ↔ (1, 1)` and showing
`n = 2` vs `n = 1` sharpness). -/
theorem crankFlip_witnesses :
    let p2 : Partition 2 := indiscrete 2
    let p11 : Partition 2 := TauCeti.Nat.Partition.ones 2
    p2.crankFlip = p11 ∧ p11.crankFlip = p2 ∧
      p2.crank = 2 ∧ p11.crank = -2 ∧
      crankCount 1 1 = crankCount (-1) 1 ∧
      #{p : Partition 1 | (1 : ℤ) ≤ p.crank} ≠ #{p : Partition 1 | p.crank ≤ (-1 : ℤ)} := by
  let p2 : Partition 2 := indiscrete 2
  let p11 : Partition 2 := TauCeti.Nat.Partition.ones 2
  have hflip1 : p2.crankFlip = p11 := by
    apply YoungDiagram.ofPartition_injective
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [ofPartition_crankFlip, YoungDiagram.crankFlip_def,
      ite_eq_left (by rw [YoungDiagram.card_ofPartition])]
    have h0 : (YoungDiagram.ofPartition p2).onesCount = 0 := by
      simp [p2, onesCount_def, indiscrete_parts]
    rw [dite_eq_left h0]
    have hcol0 : (YoungDiagram.ofPartition p2).colLen 0 = 1 := by
      rw [YoungDiagram.colLen_zero_ofPartition, indiscrete_parts (by decide)]; simp
    have hr0 : (YoungDiagram.ofPartition p2).rowLen 0 = 2 := by
      rw [← largestPart_eq_rowLen_zero, largestPart_indiscrete]
    have h11_col : (YoungDiagram.ofPartition p11).colLen 0 = 2 := by
      rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts]; simp
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by rw [hr0, hcol0]; omega⟩]
      change (YoungDiagram.ofPartition p2).crankFlipCase1aRow 0 =
        (YoungDiagram.ofPartition p11).rowLen 0
      dsimp [YoungDiagram.crankFlipCase1aRow]; rw [ite_eq_right (by rw [hcol0]; omega)]
      have hle := YoungDiagram.rowLen_ofPartition_ones_le_one 2 0
      have hpos : 0 < (YoungDiagram.ofPartition p11).rowLen 0 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      dsimp only [p11] at hpos ⊢; omega
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by rw [hr0, hcol0]; omega⟩]
      change (YoungDiagram.ofPartition p2).crankFlipCase1aRow 1 =
        (YoungDiagram.ofPartition p11).rowLen 1
      dsimp [YoungDiagram.crankFlipCase1aRow]; rw [ite_eq_right (by rw [hcol0]; omega)]
      have hle := YoungDiagram.rowLen_ofPartition_ones_le_one 2 1
      have hpos : 0 < (YoungDiagram.ofPartition p11).rowLen 1 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      dsimp only [p11] at hpos ⊢; omega
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by rw [hr0, hcol0]; omega),
        YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)]
  have hflip2 : p11.crankFlip = p2 := by rw [← hflip1, crankFlip_crankFlip]
  have hne1 : #{p : Partition 1 | (1 : ℤ) ≤ p.crank} ≠ #{p : Partition 1 | p.crank ≤ (-1 : ℤ)} := by
    have hL : #{p : Partition 1 | (1 : ℤ) ≤ p.crank} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Subsingleton.elim p (indiscrete 1), crank_indiscrete] at hp
      omega
    have hR : #{p : Partition 1 | p.crank ≤ (-1 : ℤ)} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨indiscrete 1, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim p (indiscrete 1), fun h ↦ by subst h; simp⟩
    rw [hL, hR]; decide
  exact ⟨hflip1, hflip2, by simp, by simp, by simp, hne1⟩

end Nat.Partition
