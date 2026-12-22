module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Chain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Dyck Paths and Triangular FFLV Coordinates

Triangular index poset `LatticePolytope.FFLVIdx` for symplectic and type-B FFLV coordinates,
column-descending and row-ascending linear ordering (`LatticePolytope.fflvCoordEquiv`,
`LatticePolytope.fflvCoordOrderIso`), symplectic Dyck paths (`LatticePolytope.SymplecticDyckPath`),
type-B weights (`LatticePolytope.dyckWeightB`, `LatticePolytope.dyckDoubleWeightB`), path sums and
bounds (`LatticePolytope.dyckSumC`, `LatticePolytope.dyckSumB`, `LatticePolytope.dyckBoundC`,
`LatticePolytope.dyckBoundB`), and horizontal/vertical chain constructors
(`LatticePolytope.horizRun`, `LatticePolytope.vertRun`, `LatticePolytope.isChain_splice`) under
standard Lean axioms.

## Main declarations

- Triangular index and coordinate ordering: `LatticePolytope.FFLVIdx`,
  `LatticePolytope.FFLVIdx.ext`, `LatticePolytope.FFLVIdx.row_lt`,
  `LatticePolytope.FFLVIdx.rank_pos`, `LatticePolytope.FFLVIdx.col_le`,
  `LatticePolytope.FFLVIdx.subtypeEquiv`, `LatticePolytope.instFintypeFFLVIdx`,
  `LatticePolytope.FFLVIdx.isShortDiag`, `LatticePolytope.instDecidablePredIsShortDiag`,
  `LatticePolytope.instLinearOrderFFLVIdx`, `LatticePolytope.fflvIdx_le_iff`,
  `LatticePolytope.fflvIdx_lt_iff`, `LatticePolytope.fflvCoordPos`,
  `LatticePolytope.fflvCoordPos_lt`, `LatticePolytope.strictMono_fflvCoordPos`,
  `LatticePolytope.card_fflvIdx`, `LatticePolytope.fflvCoordEquiv`,
  `LatticePolytope.strictMono_fflvCoordEquiv`, `LatticePolytope.fflvCoordEquiv_lt_iff`,
  `LatticePolytope.fflvCoordOrderIso`.
- Symplectic Dyck paths, weights, sums, and bounds: `LatticePolytope.DyckStep`,
  `LatticePolytope.instDecidableRelDyckStep`, `LatticePolytope.SymplecticDyckPath`,
  `LatticePolytope.SymplecticDyckPath.startCell`, `LatticePolytope.SymplecticDyckPath.endCell`,
  `LatticePolytope.SymplecticDyckPath.startRow`, `LatticePolytope.SymplecticDyckPath.nodup`,
  `LatticePolytope.SymplecticDyckPath.coord_bounds`, `LatticePolytope.SymplecticDyckPath.finite`,
  `LatticePolytope.dyckWeightB`, `LatticePolytope.dyckDoubleWeightB`,
  `LatticePolytope.two_mul_dyckWeightB`, `LatticePolytope.dyckSumC`, `LatticePolytope.dyckSumB`,
  `LatticePolytope.dyckBoundC`, `LatticePolytope.dyckBoundB`,
  `LatticePolytope.mem_le_list_sum_map`.
- Path builders and witnesses: `LatticePolytope.isChain_dyckStep_pairwise_sumLt`,
  `LatticePolytope.isChain_dyckStep_pairwise_coordLe`, `LatticePolytope.horizRun`,
  `LatticePolytope.vertRun`, `LatticePolytope.isChain_splice`, `LatticePolytope.splice_ne_nil`,
  `LatticePolytope.splice_head`, `LatticePolytope.splice_getLast`,
  `LatticePolytope.exists_dyckPath_mem`, `LatticePolytope.fflvCoordEquiv_fin2_witness`.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace LatticePolytope

/-! ### Triangular Symplectic / Type-B Index (`FFLVIdx`) -/

section FFLVIdx

/-- Triangular symplectic and type-B coordinate index for rank `n`. Entries `(row, col)` satisfy
`row ≤ col` and `row + col ≤ 2n - 2` inside `Fin n × Fin (2n - 1)`, modeling the alphabet
`1 < 2 < ⋯ < n = \bar{n} < ⋯ < \bar{1}`. -/
structure FFLVIdx (n : ℕ) where
  /-- Row index in `{0, ..., n - 1}`. -/
  row : Fin n
  /-- Column index in `{0, ..., 2n - 2}`. -/
  col : Fin (2 * n - 1)
  /-- Upper-triangular condition `row ≤ col`. -/
  row_le_col : (row : ℕ) ≤ col
  /-- Short-diagonal boundary `row + col ≤ 2n - 2`. -/
  sum_le : (row : ℕ) + col ≤ 2 * n - 2
  deriving DecidableEq

@[ext] theorem FFLVIdx.ext {n : ℕ} {c₁ c₂ : FFLVIdx n}
    (hr : c₁.row = c₂.row) (hc : c₁.col = c₂.col) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [FFLVIdx.mk.injEq]; exact ⟨hr, hc⟩

/-- Upper bound on the row index of `c : FFLVIdx n`. -/
theorem FFLVIdx.row_lt {n : ℕ} (c : FFLVIdx n) : (c.row : ℕ) < n := c.row.isLt

/-- Positivity of rank `n` whenever `FFLVIdx n` is inhabited. -/
theorem FFLVIdx.rank_pos {n : ℕ} (c : FFLVIdx n) : 0 < n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) c.row.isLt

/-- Upper bound on the column index of `c : FFLVIdx n`. -/
theorem FFLVIdx.col_le {n : ℕ} (c : FFLVIdx n) : (c.col : ℕ) ≤ 2 * n - 2 := by
  have := c.sum_le; omega

/-- Equivalence between `FFLVIdx n` and the constrained subtype of `Fin n × Fin (2 * n - 1)`. -/
def FFLVIdx.subtypeEquiv (n : ℕ) :
    FFLVIdx n ≃ {p : Fin n × Fin (2 * n - 1) // (p.1 : ℕ) ≤ p.2 ∧ (p.1 : ℕ) + p.2 ≤ 2 * n - 2}
    where
  toFun c := ⟨(c.row, c.col), c.row_le_col, c.sum_le⟩
  invFun p := ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional characterization of `LatticePolytope.FFLVIdx.subtypeEquiv`. -/
theorem FFLVIdx.subtypeEquiv_apply {n : ℕ} (c : FFLVIdx n) :
    (FFLVIdx.subtypeEquiv n c).val = (c.row, c.col) := by rfl

/-- Finite type instance on `FFLVIdx n` induced by `FFLVIdx.subtypeEquiv`. -/
instance instFintypeFFLVIdx (n : ℕ) : Fintype (FFLVIdx n) :=
  Fintype.ofEquiv _ (FFLVIdx.subtypeEquiv n).symm

/-- Predicate identifying the short diagonal `row + col = 2n - 2` of `FFLVIdx n`. -/
def FFLVIdx.isShortDiag {n : ℕ} (c : FFLVIdx n) : Prop :=
  (c.row : ℕ) + c.col = 2 * n - 2

/-- Definitional characterization of `LatticePolytope.FFLVIdx.isShortDiag`. -/
theorem FFLVIdx.isShortDiag_def {n : ℕ} (c : FFLVIdx n) :
    c.isShortDiag = ((c.row : ℕ) + c.col = 2 * n - 2) := by rfl

@[simp, grind =] theorem FFLVIdx.isShortDiag_iff {n : ℕ} (c : FFLVIdx n) :
    c.isShortDiag ↔ (c.row : ℕ) + c.col = 2 * n - 2 := by rfl

/-- Decidability of `LatticePolytope.FFLVIdx.isShortDiag`. -/
instance instDecidablePredIsShortDiag {n : ℕ} : DecidablePred (FFLVIdx.isShortDiag (n := n)) :=
  fun c ↦ inferInstanceAs (Decidable ((c.row : ℕ) + c.col = 2 * n - 2))

/-- Column-descending, row-ascending linear order on `FFLVIdx n`. -/
instance instLinearOrderFFLVIdx (n : ℕ) : LinearOrder (FFLVIdx n) where
  le c₁ c₂ := (c₂.col : ℕ) < c₁.col ∨ (c₁.col = c₂.col ∧ (c₁.row : ℕ) ≤ c₂.row)
  lt c₁ c₂ := (c₂.col : ℕ) < c₁.col ∨ (c₁.col = c₂.col ∧ (c₁.row : ℕ) < c₂.row)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := by
    rcases hab with h₁ | ⟨hcol₁, hrow₁⟩
    · rcases hbc with h₂ | ⟨hcol₂, _⟩
      · exact Or.inl (lt_trans h₂ h₁)
      · exact Or.inl (hcol₂ ▸ h₁)
    · rcases hbc with h₂ | ⟨hcol₂, hrow₂⟩
      · exact Or.inl (hcol₁ ▸ h₂)
      · exact Or.inr ⟨hcol₁.trans hcol₂, hrow₁.trans hrow₂⟩
  lt_iff_le_not_ge _ _ := by
    constructor
    · rintro (h | ⟨hcol, hrow⟩)
      · refine ⟨Or.inl h, fun hba ↦ ?_⟩
        rcases hba with h' | ⟨hcol', _⟩
        · omega
        · exact absurd (congrArg Fin.val hcol') (by omega)
      · refine ⟨Or.inr ⟨hcol, hrow.le⟩, fun hba ↦ ?_⟩
        rcases hba with h' | ⟨_, hrow'⟩
        · exact absurd (congrArg Fin.val hcol) (by omega)
        · omega
    · rintro ⟨(h | ⟨hcol, hrow⟩), hnot⟩
      · exact Or.inl h
      · refine Or.inr ⟨hcol, lt_of_le_of_ne hrow fun hEq ↦ hnot (Or.inr ⟨hcol.symm, ?_⟩)⟩
        omega
  le_antisymm _ _ hab hba := by
    rcases hab with h₁ | ⟨hcol₁, hrow₁⟩
    · rcases hba with h₂ | ⟨hcol₂, _⟩
      · omega
      · exact absurd (congrArg Fin.val hcol₂) (by omega)
    · rcases hba with h₂ | ⟨_, hrow₂⟩
      · exact absurd (congrArg Fin.val hcol₁) (by omega)
      · exact FFLVIdx.ext (Fin.ext (le_antisymm hrow₁ hrow₂)) hcol₁
  le_total a b := by
    by_cases hcol : a.col = b.col
    · by_cases hrow : (a.row : ℕ) ≤ b.row
      · exact Or.inl (Or.inr ⟨hcol, hrow⟩)
      · exact Or.inr (Or.inr ⟨hcol.symm, by omega⟩)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hcol) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
  toDecidableLE c₁ c₂ := inferInstanceAs
    (Decidable ((c₂.col : ℕ) < c₁.col ∨ (c₁.col = c₂.col ∧ (c₁.row : ℕ) ≤ c₂.row)))
  toDecidableLT c₁ c₂ := inferInstanceAs
    (Decidable ((c₂.col : ℕ) < c₁.col ∨ (c₁.col = c₂.col ∧ (c₁.row : ℕ) < c₂.row)))
  toDecidableEq := inferInstance

/-- Characterization of `≤` in the column-descending, row-ascending order on `FFLVIdx n`. -/
theorem fflvIdx_le_iff {n : ℕ} {c₁ c₂ : FFLVIdx n} :
    c₁ ≤ c₂ ↔ c₂.col < c₁.col ∨ (c₁.col = c₂.col ∧ c₁.row ≤ c₂.row) := by
  change ((c₂.col : ℕ) < c₁.col ∨ (c₁.col = c₂.col ∧ (c₁.row : ℕ) ≤ c₂.row)) ↔ _
  exact or_congr Fin.lt_def.symm (and_congr Iff.rfl Fin.le_def.symm)

/-- Characterization of `<` in the column-descending, row-ascending order on `FFLVIdx n`. -/
theorem fflvIdx_lt_iff {n : ℕ} {c₁ c₂ : FFLVIdx n} :
    c₁ < c₂ ↔ c₂.col < c₁.col ∨ (c₁.col = c₂.col ∧ c₁.row < c₂.row) := by
  change ((c₂.col : ℕ) < c₁.col ∨ (c₁.col = c₂.col ∧ (c₁.row : ℕ) < c₂.row)) ↔ _
  exact or_congr Fin.lt_def.symm (and_congr Iff.rfl Fin.lt_def.symm)

/-- Linear position of `c : FFLVIdx n` in `{0, ..., n^2 - 1}` under the column-descending,
row-ascending ordering. -/
def fflvCoordPos {n : ℕ} (c : FFLVIdx n) : ℕ :=
  let r := 2 * n - 2 - (c.col : ℕ)
  if r < n - 1 then r * (r + 1) / 2 + (c.row : ℕ)
  else n ^ 2 - ((c.col : ℕ) + 1) * ((c.col : ℕ) + 2) / 2 + (c.row : ℕ)

/-- Definitional characterization of `LatticePolytope.fflvCoordPos`. -/
theorem fflvCoordPos_def {n : ℕ} (c : FFLVIdx n) :
    fflvCoordPos c =
      let r := 2 * n - 2 - (c.col : ℕ)
      if r < n - 1 then r * (r + 1) / 2 + (c.row : ℕ)
      else n ^ 2 - ((c.col : ℕ) + 1) * ((c.col : ℕ) + 2) / 2 + (c.row : ℕ) := by rfl

private lemma tri_mul_two (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  exact Nat.mul_div_cancel' hev

private lemma tri_succ_sub (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 := tri_mul_two (k + 1)
  have h2 := tri_mul_two k
  have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 := by
  have hmul : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have ha := tri_mul_two a
  have hb := tri_mul_two b
  omega

private lemma tri_lt_of_add_lt {r b a : ℕ} (h : r + 1 ≤ b) (ha : a < r + 1) :
    r * (r + 1) / 2 + a < b * (b + 1) / 2 := by
  have h1 := tri_mono h
  have hs := tri_succ_sub r
  have heq : (r + 1) * (r + 1 + 1) / 2 = (r + 1) * (r + 2) / 2 := rfl
  omega

/-- Every coordinate position `fflvCoordPos c` lies strictly below `n ^ 2`. -/
theorem fflvCoordPos_lt {n : ℕ} (c : FFLVIdx n) : fflvCoordPos c < n ^ 2 := by
  have hn : 0 < n := c.rank_pos
  have ha : (c.row : ℕ) < n := c.row_lt
  have hle : (c.row : ℕ) ≤ c.col := c.row_le_col
  have hsum : (c.row : ℕ) + c.col ≤ 2 * n - 2 := c.sum_le
  dsimp only [fflvCoordPos]
  split_ifs with hr
  · have htri_lt : (2 * n - 2 - (c.col : ℕ)) * (2 * n - 2 - (c.col : ℕ) + 1) / 2 +
        (c.row : ℕ) < (n - 1) * n / 2 := by
      have h1 := tri_lt_of_add_lt (by omega : 2 * n - 2 - (c.col : ℕ) + 1 ≤ n - 1)
        (by omega : (c.row : ℕ) < 2 * n - 2 - (c.col : ℕ) + 1)
      have hm : (n - 1) * (n - 1 + 1) / 2 = (n - 1) * n / 2 := by congr 2; omega
      omega
    have hle_n2 : (n - 1) * n / 2 ≤ n ^ 2 := by
      have hm1 : (n - 1) * n = (n - 1) * (n - 1 + 1) := by congr 1; omega
      have h3 := tri_mul_two (n - 1)
      have h4 : (n - 1) * n ≤ 2 * n ^ 2 := by
        cases n with
        | zero => simp
        | succ m => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; nlinarith
      omega
    omega
  · have hcol : (c.col : ℕ) ≤ n - 1 := by omega
    have htri_col : ((c.col : ℕ) + 1) * ((c.col : ℕ) + 2) / 2 ≤ n * (n + 1) / 2 := by
      have h1 := tri_mono (by omega : (c.col : ℕ) + 1 ≤ n)
      have heq : ((c.col : ℕ) + 1) * ((c.col : ℕ) + 1 + 1) / 2 =
          ((c.col : ℕ) + 1) * ((c.col : ℕ) + 2) / 2 := rfl
      omega
    have hn2 : n * (n + 1) / 2 ≤ n ^ 2 := by
      have := tri_mul_two n
      have hsq : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
      omega
    have hstep := tri_succ_sub (c.col : ℕ)
    have hpos : (c.row : ℕ) < ((c.col : ℕ) + 1) * ((c.col : ℕ) + 2) / 2 := by
      have := tri_mul_two (c.col : ℕ)
      omega
    omega

/-- `fflvCoordPos` is strictly monotone with respect to the column-descending, row-ascending
order on `FFLVIdx n`. -/
theorem strictMono_fflvCoordPos {n : ℕ} : StrictMono (fflvCoordPos (n := n)) := by
  intro c₁ c₂ hlt
  rw [fflvIdx_lt_iff] at hlt
  dsimp only [fflvCoordPos]
  rcases hlt with hcol | ⟨hcol, hrow⟩
  · have hcol_lt : (c₂.col : ℕ) < c₁.col := Fin.lt_def.mp hcol
    have h1 := c₁.row_le_col
    have h2 := c₁.sum_le
    have h3 := c₂.row_le_col
    have h4 := c₂.sum_le
    have hn : 0 < n := c₁.rank_pos
    split_ifs with hr₁ hr₂
    · have htri := tri_lt_of_add_lt
        (by omega : 2 * n - 2 - (c₁.col : ℕ) + 1 ≤ 2 * n - 2 - (c₂.col : ℕ))
        (by omega : (c₁.row : ℕ) < 2 * n - 2 - (c₁.col : ℕ) + 1)
      omega
    · have htri1 := tri_lt_of_add_lt (by omega : 2 * n - 2 - (c₁.col : ℕ) + 1 ≤ n - 1)
        (by omega : (c₁.row : ℕ) < 2 * n - 2 - (c₁.col : ℕ) + 1)
      have htri2 : ((c₂.col : ℕ) + 1) * ((c₂.col : ℕ) + 2) / 2 ≤ n * (n + 1) / 2 := by
        have h' := tri_mono (by omega : (c₂.col : ℕ) + 1 ≤ n)
        have heq : ((c₂.col : ℕ) + 1) * ((c₂.col : ℕ) + 1 + 1) / 2 =
            ((c₂.col : ℕ) + 1) * ((c₂.col : ℕ) + 2) / 2 := rfl
        omega
      have hnn : (n - 1) * (n - 1 + 1) / 2 + n * (n + 1) / 2 = n ^ 2 := by
        have ht1 := tri_mul_two (n - 1)
        have ht2 := tri_mul_two n
        have hsum : (n - 1) * (n - 1 + 1) + n * (n + 1) = 2 * n ^ 2 := by
          cases n with
          | zero => simp
          | succ m => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring
        omega
      omega
    · omega
    · have hc1 : (c₁.col : ℕ) ≤ n - 1 := by omega
      have htri_lt : ((c₂.col : ℕ) + 1) * ((c₂.col : ℕ) + 2) / 2 ≤
          (c₁.col : ℕ) * ((c₁.col : ℕ) + 1) / 2 := by
        have h' := tri_mono (by omega : (c₂.col : ℕ) + 1 ≤ c₁.col)
        have heq : ((c₂.col : ℕ) + 1) * ((c₂.col : ℕ) + 1 + 1) / 2 =
            ((c₂.col : ℕ) + 1) * ((c₂.col : ℕ) + 2) / 2 := rfl
        omega
      have hs1 := tri_succ_sub (c₁.col : ℕ)
      have htri_n : ((c₁.col : ℕ) + 1) * ((c₁.col : ℕ) + 2) / 2 ≤ n * (n + 1) / 2 := by
        have h' := tri_mono (by omega : (c₁.col : ℕ) + 1 ≤ n)
        have heq : ((c₁.col : ℕ) + 1) * ((c₁.col : ℕ) + 1 + 1) / 2 =
            ((c₁.col : ℕ) + 1) * ((c₁.col : ℕ) + 2) / 2 := rfl
        omega
      have hn2 : n * (n + 1) / 2 ≤ n ^ 2 := by
        have := tri_mul_two n
        have hsq : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
        omega
      omega
  · have hcol_val : (c₁.col : ℕ) = c₂.col := congrArg Fin.val hcol
    have hrow_lt : (c₁.row : ℕ) < c₂.row := Fin.lt_def.mp hrow
    simp only [hcol_val]
    split_ifs <;> omega

private lemma sum_range_add_pred_sq :
    ∀ n : ℕ, 0 < n →
      (∑ k ∈ Finset.range n, (k + 1)) + ∑ k ∈ Finset.range (n - 1), (k + 1) = n ^ 2
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := sum_range_add_pred_sq (m + 1) (Nat.succ_pos m)
    rw [show m + 1 - 1 = m from rfl] at ih
    rw [show m + 2 - 1 = m + 1 from rfl]
    have hring : (m + 1) ^ 2 + (m + 2) + (m + 1) = (m + 2) ^ 2 := by ring
    calc
      (∑ k ∈ Finset.range (m + 2), (k + 1)) + ∑ k ∈ Finset.range (m + 1), (k + 1)
        = (∑ k ∈ Finset.range (m + 1), (k + 1) + (m + 2)) +
            (∑ k ∈ Finset.range m, (k + 1) + (m + 1)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m)]
      _ = (m + 2) ^ 2 := by linarith

/-- The triangular index `FFLVIdx n` has cardinality `n ^ 2`. -/
theorem card_fflvIdx (n : ℕ) : Fintype.card (FFLVIdx n) = n ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (FFLVIdx 0) := ⟨fun c ↦ Fin.elim0 c.row⟩
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have e1 : FFLVIdx n ≃
        Σ b : Fin (2 * n - 1), {a : Fin n // (a : ℕ) ≤ b ∧ (a : ℕ) + b ≤ 2 * n - 2} :=
      { toFun := fun c ↦ ⟨c.col, c.row, c.row_le_col, c.sum_le⟩
        invFun := fun p ↦ ⟨p.2.val, p.1, p.2.property.1, p.2.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e1, Fintype.card_sigma]
    have hfib : ∀ b : Fin (2 * n - 1),
        Fintype.card {a : Fin n // (a : ℕ) ≤ b ∧ (a : ℕ) + b ≤ 2 * n - 2} =
          min (b : ℕ) (2 * n - 2 - b) + 1 := fun b ↦ by
      have hb_lt : (b : ℕ) < 2 * n - 1 := b.isLt
      have hmin_lt : min (b : ℕ) (2 * n - 2 - b) + 1 ≤ n := by omega
      have ef : {a : Fin n // (a : ℕ) ≤ b ∧ (a : ℕ) + b ≤ 2 * n - 2} ≃
          Fin (min (b : ℕ) (2 * n - 2 - b) + 1) :=
        { toFun := fun a ↦ ⟨a.val.val, by have := a.property.1; have := a.property.2; omega⟩
          invFun := fun k ↦ ⟨⟨k.val, by omega⟩, by dsimp; have := k.isLt; omega,
            by dsimp; have := k.isLt; omega⟩
          left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
          right_inv := fun _ ↦ Fin.ext rfl }
      rw [Fintype.card_congr ef, Fintype.card_fin]
    simp_rw [hfib]
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ min x (2 * n - 2 - x) + 1)]
    have hsplit : 2 * n - 1 = n + (n - 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hs1 : ∑ x ∈ Finset.range n, (min x (2 * n - 2 - x) + 1) =
        ∑ k ∈ Finset.range n, (k + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      omega
    have hs2 : ∑ x ∈ Finset.range (n - 1), (min (n + x) (2 * n - 2 - (n + x)) + 1) =
        ∑ k ∈ Finset.range (n - 1), (k + 1) := by
      have hrefl : ∑ x ∈ Finset.range (n - 1), (min (n + x) (2 * n - 2 - (n + x)) + 1) =
          ∑ x ∈ Finset.range (n - 1), ((n - 1 - 1 - x) + 1) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' : x < n - 1 := Finset.mem_range.mp hx
        omega
      rw [hrefl, Finset.sum_range_reflect (fun x ↦ x + 1) (n - 1)]
    rw [hs1, hs2]
    exact sum_range_add_pred_sq n hn_pos

/-- Order-preserving bijection between `FFLVIdx n` and `Fin (n ^ 2)`. -/
noncomputable def fflvCoordEquiv (n : ℕ) : FFLVIdx n ≃ Fin (n ^ 2) :=
  Equiv.ofBijective (fun c ↦ ⟨fflvCoordPos c, fflvCoordPos_lt c⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ strictMono_fflvCoordPos.injective (congrArg Fin.val h),
        by rw [card_fflvIdx, Fintype.card_fin]⟩)

@[simp, grind =] theorem fflvCoordEquiv_apply (n : ℕ) (c : FFLVIdx n) :
    (fflvCoordEquiv n c : ℕ) = fflvCoordPos c := by rfl

/-- `fflvCoordEquiv n` strictly preserves the column-descending, row-ascending order. -/
theorem strictMono_fflvCoordEquiv (n : ℕ) : StrictMono (fflvCoordEquiv n) :=
  fun _ _ h ↦ Fin.lt_def.mpr (strictMono_fflvCoordPos h)

@[simp, grind =] theorem fflvCoordEquiv_lt_iff {n : ℕ} {c₁ c₂ : FFLVIdx n} :
    fflvCoordEquiv n c₁ < fflvCoordEquiv n c₂ ↔ c₁ < c₂ :=
  (strictMono_fflvCoordEquiv n).lt_iff_lt

/-- Order isomorphism `FFLVIdx n ≃o Fin (n ^ 2)` for the column-descending, row-ascending order. -/
noncomputable def fflvCoordOrderIso (n : ℕ) : FFLVIdx n ≃o Fin (n ^ 2) :=
  (strictMono_fflvCoordEquiv n).orderIsoOfSurjective (fflvCoordEquiv n)
    (fflvCoordEquiv n).surjective

end FFLVIdx

/-! ### Symplectic Dyck Paths, Weights, and Bounds -/

section SymplecticDyckPath

/-- Step relation in `FFLVIdx n`: right `(a, b) → (a, b + 1)` or down `(a, b) → (a + 1, b)`. -/
def DyckStep {n : ℕ} (c₁ c₂ : FFLVIdx n) : Prop :=
  ((c₂.row : ℕ) = c₁.row ∧ (c₂.col : ℕ) = c₁.col + 1) ∨
    ((c₂.row : ℕ) = c₁.row + 1 ∧ (c₂.col : ℕ) = c₁.col)

/-- Definitional characterization of `LatticePolytope.DyckStep`. -/
theorem dyckStep_def {n : ℕ} (c₁ c₂ : FFLVIdx n) :
    DyckStep c₁ c₂ =
      (((c₂.row : ℕ) = c₁.row ∧ (c₂.col : ℕ) = c₁.col + 1) ∨
        ((c₂.row : ℕ) = c₁.row + 1 ∧ (c₂.col : ℕ) = c₁.col)) := by rfl

@[simp, grind =] theorem dyckStep_iff {n : ℕ} {c₁ c₂ : FFLVIdx n} :
    DyckStep c₁ c₂ ↔
      ((c₂.row : ℕ) = c₁.row ∧ (c₂.col : ℕ) = c₁.col + 1) ∨
        ((c₂.row : ℕ) = c₁.row + 1 ∧ (c₂.col : ℕ) = c₁.col) := by rfl

/-- Decidability of the Dyck step relation `LatticePolytope.DyckStep`. -/
instance instDecidableRelDyckStep {n : ℕ} : DecidableRel (DyckStep (n := n)) :=
  fun c₁ c₂ ↦ inferInstanceAs
    (Decidable (((c₂.row : ℕ) = c₁.row ∧ (c₂.col : ℕ) = c₁.col + 1) ∨
      ((c₂.row : ℕ) = c₁.row + 1 ∧ (c₂.col : ℕ) = c₁.col)))

/-- A symplectic Dyck path of rank `n`: a nonempty chain in `FFLVIdx n` stepping right or down
from a diagonal cell `(i, i)` to a cell `(j, j)` or `(j, \bar{j})`. -/
structure SymplecticDyckPath (n : ℕ) where
  /-- Ordered list of cells visited by the path. -/
  cells : List (FFLVIdx n)
  /-- Every Dyck path visits at least one cell. -/
  nonempty : cells ≠ []
  /-- The starting cell lies on the main diagonal `row = col`. -/
  start_diag : ((cells.head nonempty).row : ℕ) = (cells.head nonempty).col
  /-- Consecutive cells step right `(a, b) → (a, b + 1)` or down `(a, b) → (a + 1, b)`. -/
  isChain : cells.IsChain DyckStep
  /-- The ending cell lies on the main diagonal `row = col` or the short diagonal. -/
  end_cond : ((cells.getLast nonempty).row : ℕ) = (cells.getLast nonempty).col ∨
    (cells.getLast nonempty).isShortDiag

@[ext] theorem SymplecticDyckPath.ext {n : ℕ} {p₁ p₂ : SymplecticDyckPath n}
    (h : p₁.cells = p₂.cells) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only [SymplecticDyckPath.mk.injEq]; exact h

/-- Starting cell of a symplectic Dyck path. -/
def SymplecticDyckPath.startCell {n : ℕ} (p : SymplecticDyckPath n) : FFLVIdx n :=
  p.cells.head p.nonempty

/-- Ending cell of a symplectic Dyck path. -/
def SymplecticDyckPath.endCell {n : ℕ} (p : SymplecticDyckPath n) : FFLVIdx n :=
  p.cells.getLast p.nonempty

/-- Row index of the starting diagonal cell `(i, i)`. -/
def SymplecticDyckPath.startRow {n : ℕ} (p : SymplecticDyckPath n) : ℕ :=
  (p.startCell.row : ℕ)

/-- Definitional characterization of `SymplecticDyckPath.startCell`. -/
theorem SymplecticDyckPath.startCell_def {n : ℕ} (p : SymplecticDyckPath n) :
    p.startCell = p.cells.head p.nonempty := by rfl

/-- Definitional characterization of `SymplecticDyckPath.endCell`. -/
theorem SymplecticDyckPath.endCell_def {n : ℕ} (p : SymplecticDyckPath n) :
    p.endCell = p.cells.getLast p.nonempty := by rfl

/-- Definitional characterization of `SymplecticDyckPath.startRow`. -/
theorem SymplecticDyckPath.startRow_def {n : ℕ} (p : SymplecticDyckPath n) :
    p.startRow = (p.startCell.row : ℕ) := by rfl

/-- Along any `DyckStep` chain, the coordinate sum `row + col` strictly increases. -/
theorem isChain_dyckStep_pairwise_sumLt {n : ℕ} {l : List (FFLVIdx n)}
    (hl : l.IsChain DyckStep) :
    l.Pairwise (fun c₁ c₂ ↦ (c₁.row : ℕ) + c₁.col < (c₂.row : ℕ) + c₂.col) := by
  have htrans : IsTrans (FFLVIdx n) (fun c₁ c₂ ↦ (c₁.row : ℕ) + c₁.col < (c₂.row : ℕ) + c₂.col) :=
    ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂⟩
  refine List.isChain_iff_pairwise.mp (hl.imp fun {c₁ c₂} hc ↦ ?_)
  rcases hc with ⟨hr, hc'⟩ | ⟨hr, hc'⟩ <;> omega

/-- Along any `DyckStep` chain, both `row` and `col` are componentwise nondecreasing. -/
theorem isChain_dyckStep_pairwise_coordLe {n : ℕ} {l : List (FFLVIdx n)}
    (hl : l.IsChain DyckStep) :
    l.Pairwise (fun c₁ c₂ ↦ (c₁.row : ℕ) ≤ c₂.row ∧ (c₁.col : ℕ) ≤ c₂.col) := by
  have htrans : IsTrans (FFLVIdx n)
      (fun c₁ c₂ ↦ (c₁.row : ℕ) ≤ c₂.row ∧ (c₁.col : ℕ) ≤ c₂.col) :=
    ⟨fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩
  refine List.isChain_iff_pairwise.mp (hl.imp fun {c₁ c₂} hc ↦ ?_)
  rcases hc with ⟨hr, hc'⟩ | ⟨hr, hc'⟩ <;> omega

/-- Every symplectic Dyck path has duplicate-free cell list. -/
theorem SymplecticDyckPath.nodup {n : ℕ} (p : SymplecticDyckPath n) : p.cells.Nodup :=
  (isChain_dyckStep_pairwise_sumLt p.isChain).imp fun h heq ↦ by
    subst heq; exact Nat.lt_irrefl _ h

/-- Every cell on a symplectic Dyck path has row and column bounded below by `p.startCell` and
above by `p.endCell`. -/
theorem SymplecticDyckPath.coord_bounds {n : ℕ} (p : SymplecticDyckPath n) {c : FFLVIdx n}
    (hc : c ∈ p.cells) :
    (p.startCell.row : ℕ) ≤ c.row ∧ (p.startCell.col : ℕ) ≤ c.col ∧
      (c.row : ℕ) ≤ p.endCell.row ∧ (c.col : ℕ) ≤ p.endCell.col := by
  have hp := isChain_dyckStep_pairwise_coordLe p.isChain
  have hstart : (p.startCell.row : ℕ) ≤ c.row ∧ (p.startCell.col : ℕ) ≤ c.col := by
    cases h : p.cells with
    | nil => exact absurd h p.nonempty
    | cons x xs =>
      have hx : p.startCell = x := by simp [SymplecticDyckPath.startCell, h]
      rw [hx]
      rw [h] at hc hp
      rcases List.mem_cons.mp hc with rfl | hxs
      · exact ⟨le_rfl, le_rfl⟩
      · exact List.rel_of_pairwise_cons hp hxs
  have hend : (c.row : ℕ) ≤ p.endCell.row ∧ (c.col : ℕ) ≤ p.endCell.col := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc
    have hl' : p.cells = l₁ ++ c :: l₂ := hl
    cases l₂ with
    | nil =>
      have he : p.endCell = c := by simp [SymplecticDyckPath.endCell, hl']
      rw [he]
      exact ⟨le_rfl, le_rfl⟩
    | cons y ys =>
      have hp' := hl' ▸ hp
      have hmid := List.pairwise_append.mp hp'
      have hlast_mem : p.endCell ∈ y :: ys := by
        have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
        have he : p.endCell = (y :: ys).getLast hne := by
          simp [SymplecticDyckPath.endCell, hl', List.getLast_append_of_ne_nil]
        rw [he]
        exact List.getLast_mem hne
      exact List.rel_of_pairwise_cons hmid.2.1 hlast_mem
  exact ⟨hstart.1, hstart.2, hend.1, hend.2⟩

/-- There are finitely many symplectic Dyck paths of rank `n`. -/
theorem SymplecticDyckPath.finite (n : ℕ) : Finite (SymplecticDyckPath n) := by
  let f : SymplecticDyckPath n → Fin (Fintype.card (FFLVIdx n)) → Option (FFLVIdx n) :=
    fun p i ↦ p.cells[i.val]?
  refine Finite.of_injective f fun p₁ p₂ h ↦ SymplecticDyckPath.ext ?_
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < Fintype.card (FFLVIdx n)
  · exact congrFun h ⟨i, hi⟩
  · have h1 : p₁.cells.length ≤ i := p₁.nodup.length_le_card.trans (Nat.le_of_not_lt hi)
    have h2 : p₂.cells.length ≤ i := p₂.nodup.length_le_card.trans (Nat.le_of_not_lt hi)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- Type-B weight on `FFLVIdx n`: `1 / 2` on the short diagonal and `1` elsewhere. -/
noncomputable def dyckWeightB {n : ℕ} (c : FFLVIdx n) : ℝ :=
  if c.isShortDiag then 1 / 2 else 1

/-- Definitional characterization of `LatticePolytope.dyckWeightB`. -/
theorem dyckWeightB_def {n : ℕ} (c : FFLVIdx n) :
    dyckWeightB c = if c.isShortDiag then (1 / 2 : ℝ) else 1 := by rfl

@[simp, grind =] theorem dyckWeightB_apply {n : ℕ} (c : FFLVIdx n) :
    dyckWeightB c = if c.isShortDiag then (1 / 2 : ℝ) else 1 := by rfl

/-- Positivity of `LatticePolytope.dyckWeightB`. -/
theorem dyckWeightB_pos {n : ℕ} (c : FFLVIdx n) : 0 < dyckWeightB c := by
  rw [dyckWeightB_def]; split_ifs <;> norm_num

/-- Nonnegativity of `LatticePolytope.dyckWeightB`. -/
theorem dyckWeightB_nonneg {n : ℕ} (c : FFLVIdx n) : 0 ≤ dyckWeightB c :=
  (dyckWeightB_pos c).le

/-- Lower bound `1 / 2 ≤ dyckWeightB c`. -/
theorem half_le_dyckWeightB {n : ℕ} (c : FFLVIdx n) : (1 / 2 : ℝ) ≤ dyckWeightB c := by
  rw [dyckWeightB_def]; split_ifs <;> norm_num

/-- Upper bound `dyckWeightB c ≤ 1`. -/
theorem dyckWeightB_le_one {n : ℕ} (c : FFLVIdx n) : dyckWeightB c ≤ 1 := by
  rw [dyckWeightB_def]; split_ifs <;> norm_num

/-- Doubled integer type-B weight on `FFLVIdx n`: `1` on the short diagonal and `2` elsewhere. -/
def dyckDoubleWeightB {n : ℕ} (c : FFLVIdx n) : ℕ :=
  if c.isShortDiag then 1 else 2

/-- Definitional characterization of `LatticePolytope.dyckDoubleWeightB`. -/
theorem dyckDoubleWeightB_def {n : ℕ} (c : FFLVIdx n) :
    dyckDoubleWeightB c = if c.isShortDiag then 1 else 2 := by rfl

@[simp, grind =] theorem dyckDoubleWeightB_apply {n : ℕ} (c : FFLVIdx n) :
    dyckDoubleWeightB c = if c.isShortDiag then 1 else 2 := by rfl

/-- Relation `2 * dyckWeightB c = dyckDoubleWeightB c`. -/
theorem two_mul_dyckWeightB {n : ℕ} (c : FFLVIdx n) :
    2 * dyckWeightB c = (dyckDoubleWeightB c : ℝ) := by
  rw [dyckWeightB_def, dyckDoubleWeightB_def]
  split_ifs <;> norm_num

/-- Type-C Dyck path sum `(p.cells.map x).sum`. -/
def dyckSumC {n : ℕ} (p : SymplecticDyckPath n) (x : FFLVIdx n → ℝ) : ℝ :=
  (p.cells.map x).sum

/-- Definitional characterization of `LatticePolytope.dyckSumC`. -/
theorem dyckSumC_def {n : ℕ} (p : SymplecticDyckPath n) (x : FFLVIdx n → ℝ) :
    dyckSumC p x = (p.cells.map x).sum := by rfl

@[simp] theorem dyckSumC_zero {n : ℕ} (p : SymplecticDyckPath n) : dyckSumC p 0 = 0 := by
  simp [dyckSumC, Pi.zero_def]

/-- Additivity of `LatticePolytope.dyckSumC` in the vector argument. -/
theorem dyckSumC_add {n : ℕ} (p : SymplecticDyckPath n) (x y : FFLVIdx n → ℝ) :
    dyckSumC p (x + y) = dyckSumC p x + dyckSumC p y := by
  simp only [dyckSumC]
  induction p.cells with
  | nil => simp
  | cons a l ih => simp [Pi.add_apply, ih]; ring

/-- Homogeneity of `LatticePolytope.dyckSumC` under scalar multiplication. -/
theorem dyckSumC_smul {n : ℕ} (p : SymplecticDyckPath n) (t : ℝ) (x : FFLVIdx n → ℝ) :
    dyckSumC p (t • x) = t * dyckSumC p x := by
  simp only [dyckSumC]
  induction p.cells with
  | nil => simp
  | cons a l ih => simp [Pi.smul_apply, smul_eq_mul, ih, mul_add]

/-- Type-B Dyck path sum `(p.cells.map fun c ↦ dyckWeightB c * x c).sum`. -/
noncomputable def dyckSumB {n : ℕ} (p : SymplecticDyckPath n) (x : FFLVIdx n → ℝ) : ℝ :=
  (p.cells.map fun c ↦ dyckWeightB c * x c).sum

/-- Definitional characterization of `LatticePolytope.dyckSumB`. -/
theorem dyckSumB_def {n : ℕ} (p : SymplecticDyckPath n) (x : FFLVIdx n → ℝ) :
    dyckSumB p x = (p.cells.map fun c ↦ dyckWeightB c * x c).sum := by rfl

@[simp] theorem dyckSumB_zero {n : ℕ} (p : SymplecticDyckPath n) : dyckSumB p 0 = 0 := by
  simp [dyckSumB]

/-- Additivity of `LatticePolytope.dyckSumB` in the vector argument. -/
theorem dyckSumB_add {n : ℕ} (p : SymplecticDyckPath n) (x y : FFLVIdx n → ℝ) :
    dyckSumB p (x + y) = dyckSumB p x + dyckSumB p y := by
  simp only [dyckSumB, Pi.add_apply]
  induction p.cells with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Homogeneity of `LatticePolytope.dyckSumB` under scalar multiplication. -/
theorem dyckSumB_smul {n : ℕ} (p : SymplecticDyckPath n) (t : ℝ) (x : FFLVIdx n → ℝ) :
    dyckSumB p (t • x) = t * dyckSumB p x := by
  simp only [dyckSumB, Pi.smul_apply, smul_eq_mul]
  induction p.cells with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Any term of a nonnegative real-valued list sum is bounded above by the total list sum. -/
theorem mem_le_list_sum_map {α : Type*} {l : List α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {x : α} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hnonneg : 0 ≤ (as.map f).sum := List.sum_nonneg (by simp [hf])
      linarith
    · linarith [hf a, ih hmem]

/-- Type-C Dyck path upper bound associated to weight `μ : Fin n → ℝ`. -/
def dyckBoundC {n : ℕ} (μ : Fin n → ℝ) (p : SymplecticDyckPath n) : ℝ :=
  let i := p.startRow
  let endCell := p.endCell
  if (endCell.row : ℕ) = endCell.col then
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) ≤ endCell.row), μ k
  else
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ)), μ k

/-- Definitional characterization of `LatticePolytope.dyckBoundC`. -/
theorem dyckBoundC_def {n : ℕ} (μ : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundC μ p =
      let i := p.startRow
      let endCell := p.endCell
      if (endCell.row : ℕ) = endCell.col then
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) ≤ endCell.row), μ k
      else
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ)), μ k := by rfl

@[simp] theorem dyckBoundC_zero {n : ℕ} (p : SymplecticDyckPath n) :
    dyckBoundC 0 p = 0 := by
  simp [dyckBoundC]

/-- Additivity of `LatticePolytope.dyckBoundC` in the weight argument. -/
theorem dyckBoundC_add {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundC (μ₁ + μ₂) p = dyckBoundC μ₁ p + dyckBoundC μ₂ p := by
  simp only [dyckBoundC, Pi.add_apply]
  split_ifs <;> exact Finset.sum_add_distrib

/-- Homogeneity of `LatticePolytope.dyckBoundC` under scalar multiplication. -/
theorem dyckBoundC_smul {n : ℕ} (t : ℝ) (μ : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundC (t • μ) p = t * dyckBoundC μ p := by
  simp only [dyckBoundC, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rw [← Finset.mul_sum]

/-- Nonnegativity of `LatticePolytope.dyckBoundC` for componentwise nonnegative weights. -/
theorem dyckBoundC_nonneg {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (p : SymplecticDyckPath n) : 0 ≤ dyckBoundC μ p := by
  rw [dyckBoundC_def]
  dsimp only
  split_ifs <;> exact Finset.sum_nonneg fun k _ ↦ hμ k

/-- Absolute-value upper bound `dyckBoundC μ p ≤ ∑ k, |μ k|`. -/
theorem dyckBoundC_le_sum_abs {n : ℕ} (μ : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundC μ p ≤ ∑ k : Fin n, |μ k| := by
  rw [dyckBoundC_def]
  dsimp only
  split_ifs
  · exact (Finset.sum_le_sum fun k _ ↦ le_abs_self (μ k)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (μ k))
  · exact (Finset.sum_le_sum fun k _ ↦ le_abs_self (μ k)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (μ k))

/-- Type-B Dyck path upper bound associated to weight `lam : Fin n → ℝ`. -/
noncomputable def dyckBoundB {n : ℕ} (lam : Fin n → ℝ) (p : SymplecticDyckPath n) : ℝ :=
  let i := p.startRow
  let endCell := p.endCell
  if (endCell.row : ℕ) = endCell.col ∧ (endCell.row : ℕ) + 1 < n then
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) ≤ endCell.row), lam k
  else
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n), lam k) +
      if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h one_pos⟩ / 2 else 0

/-- Definitional characterization of `LatticePolytope.dyckBoundB`. -/
theorem dyckBoundB_def {n : ℕ} (lam : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundB lam p =
      let i := p.startRow
      let endCell := p.endCell
      if (endCell.row : ℕ) = endCell.col ∧ (endCell.row : ℕ) + 1 < n then
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) ≤ endCell.row), lam k
      else
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n), lam k) +
          if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h one_pos⟩ / 2 else 0 := by rfl

@[simp] theorem dyckBoundB_zero {n : ℕ} (p : SymplecticDyckPath n) :
    dyckBoundB 0 p = 0 := by
  simp [dyckBoundB]

/-- Additivity of `LatticePolytope.dyckBoundB` in the weight argument. -/
theorem dyckBoundB_add {n : ℕ} (lam₁ lam₂ : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundB (lam₁ + lam₂) p = dyckBoundB lam₁ p + dyckBoundB lam₂ p := by
  simp only [dyckBoundB, Pi.add_apply]
  split_ifs with hcond hn
  · exact Finset.sum_add_distrib
  · rw [Finset.sum_add_distrib]; ring
  · rw [Finset.sum_add_distrib]; ring

/-- Homogeneity of `LatticePolytope.dyckBoundB` under scalar multiplication. -/
theorem dyckBoundB_smul {n : ℕ} (t : ℝ) (lam : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundB (t • lam) p = t * dyckBoundB lam p := by
  simp only [dyckBoundB, Pi.smul_apply, smul_eq_mul]
  split_ifs with hcond hn
  · rw [← Finset.mul_sum]
  · rw [← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; ring

/-- Nonnegativity of `LatticePolytope.dyckBoundB` for componentwise nonnegative weights. -/
theorem dyckBoundB_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (p : SymplecticDyckPath n) : 0 ≤ dyckBoundB lam p := by
  rw [dyckBoundB_def]
  dsimp only
  split_ifs with hcond hn
  · exact Finset.sum_nonneg fun k _ ↦ hlam k
  · exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hlam k) (div_nonneg (hlam _) (by norm_num))
  · exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hlam k) le_rfl

/-- Absolute-value upper bound `dyckBoundB lam p ≤ ∑ k, |lam k|`. -/
theorem dyckBoundB_le_sum_abs {n : ℕ} (lam : Fin n → ℝ) (p : SymplecticDyckPath n) :
    dyckBoundB lam p ≤ ∑ k : Fin n, |lam k| := by
  rw [dyckBoundB_def]
  dsimp only
  split_ifs with hcond hn
  · exact (Finset.sum_le_sum fun k _ ↦ le_abs_self (lam k)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (lam k))
  · let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
    have hdisj : kLast ∉ Finset.univ.filter (fun k : Fin n ↦
        p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, kLast]
      omega
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
        p.startRow ≤ (k : ℕ) ∧ (k : ℕ) + 1 < n), lam k ≤
        ∑ k ∈ Finset.univ.erase kLast, |lam k| := by
      refine (Finset.sum_le_sum fun k _ ↦ le_abs_self (lam k)).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ abs_nonneg (lam k))
      intro k hk
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
      rintro rfl
      exact hdisj hk
    have h2 : lam kLast / 2 ≤ |lam kLast| := by
      linarith [le_abs_self (lam kLast), abs_nonneg (lam kLast)]
    have hsum : (∑ k ∈ Finset.univ.erase kLast, |lam k|) + |lam kLast| = ∑ k : Fin n, |lam k| :=
      Finset.sum_erase_add Finset.univ (fun k ↦ |lam k|) (Finset.mem_univ kLast)
    linarith
  · rw [add_zero]
    exact (Finset.sum_le_sum fun k _ ↦ le_abs_self (lam k)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (lam k))

/-! ### Path Builders (`horizRun`, `vertRun`, `isChain_splice`) -/

/-- Horizontal `DyckStep` segment from `(a, b₁)` to `(a, b₁ + len)` in `FFLVIdx n`. -/
def horizRun (n a b₁ : ℕ) :
    ∀ len : ℕ, a < n → a ≤ b₁ → a + (b₁ + len) ≤ 2 * n - 2 → List (FFLVIdx n)
  | 0, ha, hb₁, hsum => [⟨⟨a, ha⟩, ⟨b₁, by omega⟩, hb₁, by dsimp; omega⟩]
  | len + 1, ha, hb₁, hsum =>
    ⟨⟨a, ha⟩, ⟨b₁, by omega⟩, hb₁, by dsimp; omega⟩ ::
      horizRun n a (b₁ + 1) len ha (by omega) (by omega)

/-- Every horizontal segment `horizRun` is nonempty. -/
theorem horizRun_ne_nil (n a b₁ len : ℕ) (ha : a < n) (hb₁ : a ≤ b₁)
    (hsum : a + (b₁ + len) ≤ 2 * n - 2) : horizRun n a b₁ len ha hb₁ hsum ≠ [] := by
  cases len <;> simp [horizRun]

/-- The head cell of `horizRun n a b₁ len` is `(a, b₁)`. -/
theorem horizRun_head (n a b₁ len : ℕ) (ha : a < n) (hb₁ : a ≤ b₁)
    (hsum : a + (b₁ + len) ≤ 2 * n - 2) :
    (horizRun n a b₁ len ha hb₁ hsum).head (horizRun_ne_nil n a b₁ len ha hb₁ hsum) =
      ⟨⟨a, ha⟩, ⟨b₁, by omega⟩, hb₁, by dsimp; omega⟩ := by
  cases len <;> rfl

/-- The last cell of `horizRun n a b₁ len` has row `a` and column `b₁ + len`. -/
theorem horizRun_getLast (n a b₁ : ℕ) :
    ∀ len (ha : a < n) (hb₁ : a ≤ b₁) (hsum : a + (b₁ + len) ≤ 2 * n - 2),
      ((horizRun n a b₁ len ha hb₁ hsum).getLast (horizRun_ne_nil n a b₁ len ha hb₁ hsum)).row =
        ⟨a, ha⟩ ∧
      (((horizRun n a b₁ len ha hb₁ hsum).getLast (horizRun_ne_nil n a b₁ len ha hb₁ hsum)).col :
        ℕ) = b₁ + len
  | 0, ha, hb₁, hsum => by simp [horizRun]
  | len + 1, ha, hb₁, hsum => by
    have ih := horizRun_getLast n a (b₁ + 1) len ha (by omega) (by omega)
    have hne := horizRun_ne_nil n a (b₁ + 1) len ha (by omega) (by omega)
    simp only [horizRun, List.getLast_cons hne]
    exact ⟨ih.1, by omega⟩

/-- Every horizontal segment `horizRun` is a `DyckStep` chain. -/
theorem horizRun_isChain (n a b₁ : ℕ) :
    ∀ len (ha : a < n) (hb₁ : a ≤ b₁) (hsum : a + (b₁ + len) ≤ 2 * n - 2),
      (horizRun n a b₁ len ha hb₁ hsum).IsChain DyckStep
  | 0, _, _, _ => List.isChain_singleton _
  | len + 1, ha, hb₁, hsum => by
    have ih := horizRun_isChain n a (b₁ + 1) len ha (by omega) (by omega)
    cases len with
    | zero =>
      simp only [horizRun, List.isChain_cons_cons, List.isChain_singleton, and_true]
      left; simp
    | succ k =>
      change List.IsChain DyckStep (_ :: horizRun n a (b₁ + 1) (k + 1) _ _ _)
      refine List.IsChain.cons_cons ?_ ih
      left; simp

/-- Membership characterization for horizontal segments `horizRun`. -/
theorem mem_horizRun (n a b₁ : ℕ) :
    ∀ len (ha : a < n) (hb₁ : a ≤ b₁) (hsum : a + (b₁ + len) ≤ 2 * n - 2) (c : FFLVIdx n),
      ((c.row : ℕ) = a ∧ b₁ ≤ (c.col : ℕ) ∧ (c.col : ℕ) ≤ b₁ + len) →
        c ∈ horizRun n a b₁ len ha hb₁ hsum
  | 0, ha, hb₁, hsum, c, ⟨hrow, hc1, hc2⟩ => by
    simp only [horizRun, List.mem_singleton]
    exact FFLVIdx.ext (Fin.ext hrow) (Fin.ext (by dsimp; omega))
  | len + 1, ha, hb₁, hsum, c, ⟨hrow, hc1, hc2⟩ => by
    simp only [horizRun, List.mem_cons]
    by_cases hhead : (c.col : ℕ) = b₁
    · exact Or.inl (FFLVIdx.ext (Fin.ext hrow) (Fin.ext hhead))
    · exact Or.inr (mem_horizRun n a (b₁ + 1) len ha (by omega) (by omega) c
        ⟨hrow, by omega, by omega⟩)

/-- Vertical `DyckStep` segment from `(a₁, b)` to `(a₁ + len, b)` in `FFLVIdx n`. -/
def vertRun (n : ℕ) :
    ∀ (a₁ len b : ℕ), a₁ + len ≤ b → a₁ + len < n → (a₁ + len) + b ≤ 2 * n - 2 →
      b < 2 * n - 1 → List (FFLVIdx n)
  | a₁, 0, b, hle, hrow, hsum, hcol =>
    [⟨⟨a₁, by omega⟩, ⟨b, hcol⟩, by dsimp; omega, by dsimp; omega⟩]
  | a₁, len + 1, b, hle, hrow, hsum, hcol =>
    ⟨⟨a₁, by omega⟩, ⟨b, hcol⟩, by dsimp; omega, by dsimp; omega⟩ ::
      vertRun n (a₁ + 1) len b (by omega) (by omega) (by omega) hcol

/-- Every vertical segment `vertRun` is nonempty. -/
theorem vertRun_ne_nil (n a₁ len b : ℕ) (hle : a₁ + len ≤ b) (hrow : a₁ + len < n)
    (hsum : (a₁ + len) + b ≤ 2 * n - 2) (hcol : b < 2 * n - 1) :
    vertRun n a₁ len b hle hrow hsum hcol ≠ [] := by
  cases len <;> simp [vertRun]

/-- The head cell of `vertRun n a₁ len b` has row `a₁` and column `b`. -/
theorem vertRun_head (n a₁ len b : ℕ) (hle : a₁ + len ≤ b) (hrow : a₁ + len < n)
    (hsum : (a₁ + len) + b ≤ 2 * n - 2) (hcol : b < 2 * n - 1) :
    ((vertRun n a₁ len b hle hrow hsum hcol).head
      (vertRun_ne_nil n a₁ len b hle hrow hsum hcol)).row = ⟨a₁, by omega⟩ ∧
    (((vertRun n a₁ len b hle hrow hsum hcol).head
      (vertRun_ne_nil n a₁ len b hle hrow hsum hcol)).col : ℕ) = b := by
  cases len <;> exact ⟨rfl, rfl⟩

/-- The last cell of `vertRun n a₁ len b` has row `a₁ + len` and column `b`. -/
theorem vertRun_getLast (n : ℕ) :
    ∀ a₁ len b (hle : a₁ + len ≤ b) (hrow : a₁ + len < n)
      (hsum : (a₁ + len) + b ≤ 2 * n - 2) (hcol : b < 2 * n - 1),
      (((vertRun n a₁ len b hle hrow hsum hcol).getLast
        (vertRun_ne_nil n a₁ len b hle hrow hsum hcol)).row : ℕ) = a₁ + len ∧
      (((vertRun n a₁ len b hle hrow hsum hcol).getLast
        (vertRun_ne_nil n a₁ len b hle hrow hsum hcol)).col : ℕ) = b
  | a₁, 0, b, hle, hrow, hsum, hcol => by simp [vertRun]
  | a₁, len + 1, b, hle, hrow, hsum, hcol => by
    have ih := vertRun_getLast n (a₁ + 1) len b (by omega) (by omega) (by omega) hcol
    have hne := vertRun_ne_nil n (a₁ + 1) len b (by omega) (by omega) (by omega) hcol
    simp only [vertRun, List.getLast_cons hne]
    exact ⟨by omega, ih.2⟩

/-- Every vertical segment `vertRun` is a `DyckStep` chain. -/
theorem vertRun_isChain (n : ℕ) :
    ∀ a₁ len b (hle : a₁ + len ≤ b) (hrow : a₁ + len < n)
      (hsum : (a₁ + len) + b ≤ 2 * n - 2) (hcol : b < 2 * n - 1),
      (vertRun n a₁ len b hle hrow hsum hcol).IsChain DyckStep
  | a₁, 0, b, _, _, _, _ => List.isChain_singleton _
  | a₁, len + 1, b, hle, hrow, hsum, hcol => by
    have ih := vertRun_isChain n (a₁ + 1) len b (by omega) (by omega) (by omega) hcol
    cases len with
    | zero =>
      simp only [vertRun, List.isChain_cons_cons, List.isChain_singleton, and_true]
      right; simp
    | succ k =>
      change List.IsChain DyckStep (_ :: vertRun n (a₁ + 1) (k + 1) b _ _ _ _)
      refine List.IsChain.cons_cons ?_ ih
      right; simp

/-- Splicing two `DyckStep` chains along a shared endpoint yields a `DyckStep` chain. -/
theorem isChain_splice {n : ℕ} {l₁ l₂ : List (FFLVIdx n)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hc₁ : l₁.IsChain DyckStep) (hc₂ : l₂.IsChain DyckStep)
    (heq : l₁.getLast h₁ = l₂.head h₂) :
    (l₁ ++ l₂.tail).IsChain DyckStep := by
  cases l₂ with
  | nil => exact absurd rfl h₂
  | cons x xs =>
    simp only [List.tail_cons]
    cases xs with
    | nil => simpa using hc₁
    | cons y ys =>
      have hxy : DyckStep (l₁.getLast h₁) y := by
        rw [heq]; exact (List.isChain_cons_cons.mp hc₂).1
      have hc₂' : (y :: ys).IsChain DyckStep := (List.isChain_cons_cons.mp hc₂).2
      exact List.isChain_append.mpr ⟨hc₁, hc₂', fun a ha b hb ↦ by
        rw [List.getLast?_eq_some_getLast h₁, Option.mem_some_iff] at ha
        rw [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact hxy⟩

/-- Splicing `l₁ ++ l₂.tail` with `l₁ ≠ []` is nonempty. -/
theorem splice_ne_nil {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) : l₁ ++ l₂.tail ≠ [] :=
  List.append_ne_nil_of_left_ne_nil h₁ _

/-- The head of `l₁ ++ l₂.tail` equals the head of `l₁`. -/
theorem splice_head {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) :
    (l₁ ++ l₂.tail).head (splice_ne_nil h₁) = l₁.head h₁ :=
  List.head_append_of_ne_nil h₁

/-- The last element of `l₁ ++ l₂.tail` equals the last element of `l₂` when endpoints agree. -/
theorem splice_getLast {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁.getLast h₁ = l₂.head h₂) :
    (l₁ ++ l₂.tail).getLast (splice_ne_nil h₁) = l₂.getLast h₂ := by
  cases l₂ with
  | nil => exact absurd rfl h₂
  | cons x xs =>
    cases xs with
    | nil => simp only [List.tail_cons, List.append_nil, List.getLast_singleton]; exact heq
    | cons y ys =>
      simp only [List.tail_cons]
      rw [List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil l₁
        (List.cons_ne_nil y ys))]
      exact (List.getLast_cons (List.cons_ne_nil y ys)).symm

/-- Every coordinate `c : FFLVIdx n` lies on at least one symplectic Dyck path. -/
theorem exists_dyckPath_mem {n : ℕ} (c : FFLVIdx n) :
    ∃ p : SymplecticDyckPath n, c ∈ p.cells := by
  have ha : (c.row : ℕ) < n := c.row_lt
  have hsum : (c.row : ℕ) + ((c.row : ℕ) + (2 * n - 2 - 2 * (c.row : ℕ))) ≤ 2 * n - 2 := by omega
  let cells := horizRun n (c.row : ℕ) (c.row : ℕ) (2 * n - 2 - 2 * (c.row : ℕ)) ha le_rfl hsum
  have hne := horizRun_ne_nil n (c.row : ℕ) (c.row : ℕ) (2 * n - 2 - 2 * (c.row : ℕ)) ha le_rfl hsum
  have hhead := horizRun_head n (c.row : ℕ) (c.row : ℕ) (2 * n - 2 - 2 * (c.row : ℕ)) ha le_rfl hsum
  have hlast := horizRun_getLast n (c.row : ℕ) (c.row : ℕ) (2 * n - 2 - 2 * (c.row : ℕ))
    ha le_rfl hsum
  refine ⟨⟨cells, hne, ?_, horizRun_isChain _ _ _ _ _ _ _, Or.inr ?_⟩, ?_⟩
  · dsimp only [cells]; rw [hhead]
  · rw [FFLVIdx.isShortDiag_iff]
    dsimp only [cells]
    rw [hlast.1, hlast.2]
    dsimp only [Fin.val_mk]
    omega
  · exact mem_horizRun _ _ _ _ _ _ _ c ⟨rfl, c.row_le_col, by have := c.sum_le; omega⟩

end SymplecticDyckPath

/-! ### Concrete Rank-2 Witness -/

section Witness

/-- Rank-2 witness for `card_fflvIdx` and strict order preservation of `fflvCoordEquiv`:
`FFLVIdx 2` has cardinality `4`, and `(0, 2) < (0, 1) < (1, 1) < (0, 0)` maps to `0 < 1 < 2 < 3`. -/
theorem fflvCoordEquiv_fin2_witness :
    Fintype.card (FFLVIdx 2) = 4 ∧
      ∃ c₀ c₁ c₂ c₃ : FFLVIdx 2,
        c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧
        (fflvCoordEquiv 2 c₀ : ℕ) = 0 ∧ (fflvCoordEquiv 2 c₁ : ℕ) = 1 ∧
        (fflvCoordEquiv 2 c₂ : ℕ) = 2 ∧ (fflvCoordEquiv 2 c₃ : ℕ) = 3 := by
  let c₀ : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩
  let c₁ : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  let c₂ : FFLVIdx 2 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  let c₃ : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩
  refine ⟨card_fflvIdx 2, c₀, c₁, c₂, c₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fflvIdx_lt_iff]; left; decide
  · rw [fflvIdx_lt_iff]; right; exact ⟨rfl, by decide⟩
  · rw [fflvIdx_lt_iff]; left; decide
  · rw [fflvCoordEquiv_apply, fflvCoordPos_def]; dsimp only [c₀]; decide
  · rw [fflvCoordEquiv_apply, fflvCoordPos_def]; dsimp only [c₁]; decide
  · rw [fflvCoordEquiv_apply, fflvCoordPos_def]; dsimp only [c₂]; decide
  · rw [fflvCoordEquiv_apply, fflvCoordPos_def]; dsimp only [c₃]; decide

end Witness

end LatticePolytope
