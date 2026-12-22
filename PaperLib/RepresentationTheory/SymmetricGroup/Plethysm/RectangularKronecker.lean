module

public import PaperLib.AlgebraicGeometry.Enumerative.OliveiraCatalan
public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Box Partitions, Coproduct Formula, and Rectangular Kronecker Coefficients

Box-partition counts $p_n(a, b)$ of Young diagrams inside an $a \times b$ rectangle, the coproduct
formula for two-row Kronecker coefficients of $\mathfrak{S}_n$, the Vallejo--Macdonald formula
for rectangular Kronecker coefficients $g_{(b^a), (b^a), (a b - r, r)}$, and Sylvester's
unimodality theorem (1878) for Gaussian $q$-binomial coefficients.

## Main declarations

* `PaperLib.YoungDiagram.instDecidableFitsInBox`,
  `PaperLib.YoungDiagram.fitsInBox_iff_le_rectangle`,
  `PaperLib.YoungDiagram.boxTop_eq_rectangle`,
  `PaperLib.YoungDiagram.coe_dual_eq_rectComplement`.
* `PaperLib.YoungDiagram.BoxDiagram.transposeEquiv`,
  `PaperLib.YoungDiagram.BoxDiagram.dropFirstRow`,
  `PaperLib.YoungDiagram.BoxDiagram.consFullRow`, `PaperLib.YoungDiagram.BoxDiagram.succEquiv`.
* `PaperLib.YoungDiagram.boxPartitionFinset`, `PaperLib.YoungDiagram.boxPartitionCount`,
  `PaperLib.YoungDiagram.sum_pow_card_boxDiagram`, `PaperLib.YoungDiagram.coeff_polyQBinom`.
* `PaperLib.Nat.Partition.add`, `PaperLib.RepresentationTheory.SymmetricGroup.psumPart_add`,
  `PaperLib.RepresentationTheory.SymmetricGroup.spechtCharValue_add`.
* `PaperLib.RepresentationTheory.SymmetricGroup.factorial_smul_hsymm_eq_sum_psumPart`,
  `PaperLib.RepresentationTheory.SymmetricGroup.hsymm_eq_sum_inv_zPart_smul_psumPart`,
  `PaperLib.RepresentationTheory.SymmetricGroup.hallInner_internalKroneckerMul_schurPoly_psumPart`,
  `PaperLib.RepresentationTheory.SymmetricGroup.hallInner_internalKroneckerMul_schurPoly_hsymm_mul`.
* `PaperLib.RepresentationTheory.SymmetricGroup.schurPoly_twoRow`,
  `PaperLib.YoungDiagram.ofPartition_twoRow`,
  `PaperLib.RepresentationTheory.SymmetricGroup.intCast_spechtKroneckerCoeff_twoRow`,
  `PaperLib.RepresentationTheory.SymmetricGroup.spechtKroneckerCoeff_twoRow`.
* `PaperLib.RepresentationTheory.SymmetricGroup.natCard_lrTableau_rectangle`,
  `PaperLib.RepresentationTheory.SymmetricGroup.sum_natCard_lrTableau_rectangle_sq`,
  `PaperLib.RepresentationTheory.SymmetricGroup.diagramKroneckerCoeff_rectangle_twoRow_zero`,
  `PaperLib.RepresentationTheory.SymmetricGroup.diagramKroneckerCoeff_rectangle_twoRow`,
  `PaperLib.RepresentationTheory.SymmetricGroup.diagramKroneckerCoeff_rectangle_twoRow_nat`,
  `PaperLib.RepresentationTheory.SymmetricGroup.diagramKroneckerCoeff_rectangle_comm`.
* `PaperLib.RepresentationTheory.SymmetricGroup.boxPartitionCount_le_of_two_mul_le`,
  `PaperLib.RepresentationTheory.SymmetricGroup.boxPartitionCount_monotone_left`,
  `PaperLib.RepresentationTheory.SymmetricGroup.boxPartitionCount_antitone_right`,
  `PaperLib.RepresentationTheory.SymmetricGroup.boxPartitionCount_le_half`,
  `PaperLib.RepresentationTheory.SymmetricGroup.coeff_polyQBinom_le_of_two_mul_le`.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995
  (DOI `10.1093/oso/9780198534891.001.0001`).
- G. E. Andrews, *The Theory of Partitions*, Cambridge Univ. Press, 1984
  (DOI `10.1017/cbo9780511608650`).
- R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge Univ. Press, 1999
  (DOI `10.1017/cbo9780511609589`).
- E. Vallejo, *Plane Partitions and Characters of the Symmetric Group*, J. Algebraic Combin. 11
  (2000), 79–88 (DOI `10.1023/a:1008795704190`).
- J. J. Sylvester, *Proof of the hitherto undemonstrated fundamental theorem of invariants*,
  Philos. Mag. 5 (1878), 178–188 (DOI `10.1080/14786447808639408`).
- I. Pak and G. Panova, *Unimodality via Kronecker products*, J. Algebraic Combin. 40 (2014),
  1103–1120 (DOI `10.1007/s10801-014-0520-y`).
-/

public section
open scoped BigOperators

/-! ### Part 1: Box-partition counts and Gaussian $q$-binomial polynomials -/

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

private theorem card_bot_eq_zero : (⊥ : YoungDiagram).card = 0 := by
  change (⊥ : YoungDiagram).cells.card = 0; rw [cells_bot, Finset.card_empty]

/-- Constructive decidability of `YoungDiagram.FitsInBox a b lam`. -/
scoped instance instDecidableFitsInBox (a b : ℕ) (lam : YoungDiagram) :
    Decidable (lam.FitsInBox a b) :=
  decidable_of_iff (lam.colLen 0 ≤ a ∧ lam.rowLen 0 ≤ b) fitsInBox_iff.symm

/-- A Young diagram satisfies `FitsInBox a b` iff it is contained in `rect a b`. -/
theorem fitsInBox_iff_le_rectangle {a b : ℕ} {lam : YoungDiagram} :
    lam.FitsInBox a b ↔ lam ≤ rect a b := fitsInBox_iff.trans le_rect_iff.symm

/-- The top diagram `(_root_.YoungDiagram.BoxDiagram.boxTop a b).1` coincides with
`YoungDiagram.rect a b`. -/
theorem boxTop_eq_rectangle (a b : ℕ) :
    (_root_.YoungDiagram.BoxDiagram.boxTop a b).val = rect a b := by
  ext ⟨i, j⟩
  simp only [mem_cells, _root_.YoungDiagram.BoxDiagram.mem_boxTop_iff, mem_rect]

/-- For every `lam : BoxDiagram a b`, `lam.dual.1` equals the underlying diagram of
`YoungDiagram.rectComplement ⟨lam.1, fitsInBox_iff_le_rectangle.mp lam.2⟩`. -/
theorem coe_dual_eq_rectComplement {a b : ℕ} (lam : BoxDiagram a b) :
    lam.dual.val = (rectComplement ⟨lam.val, fitsInBox_iff_le_rectangle.mp lam.property⟩).val :=
  rowLen_injective <| funext fun i ↦ by
    by_cases hi : i < a
    · rw [_root_.YoungDiagram.BoxDiagram.rowLen_dual_of_lt lam hi,
        rowLen_rectComplement_of_lt _ hi]
    · rw [_root_.YoungDiagram.BoxDiagram.rowLen_dual_of_le lam (not_lt.mp hi),
        rowLen_rectComplement_of_le _ (not_lt.mp hi)]

/-- Transposition swaps the row and column bounds of `FitsInBox`. -/
theorem fitsInBox_transpose_iff {a b : ℕ} {lam : YoungDiagram} :
    lam.transpose.FitsInBox b a ↔ lam.FitsInBox a b := by
  rw [fitsInBox_iff, fitsInBox_iff, colLen_transpose, rowLen_transpose, and_comm]

namespace BoxDiagram

/-- Every diagram in `BoxDiagram 0 b` is the empty diagram `⊥`. -/
theorem eq_bot_of_zero_left {b : ℕ} (lam : BoxDiagram 0 b) : lam = ⟨⊥, fitsInBox_bot 0 b⟩ :=
  Subtype.ext <| rowLen_injective <| funext fun i ↦ by
    rw [rowLen_bot, rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (Nat.zero_le i))]

/-- Every diagram in `BoxDiagram a 0` is the empty diagram `⊥`. -/
theorem eq_bot_of_zero_right {a : ℕ} (lam : BoxDiagram a 0) : lam = ⟨⊥, fitsInBox_bot a 0⟩ :=
  Subtype.ext <| rowLen_injective <| funext fun i ↦ by
    rw [rowLen_bot]; exact Nat.eq_zero_of_le_zero (lam.rowLen_le i)

/-- Transposition induces an equivalence `BoxDiagram a b ≃ BoxDiagram b a`. -/
def transposeEquiv (a b : ℕ) : BoxDiagram a b ≃ BoxDiagram b a where
  toFun lam := ⟨lam.val.transpose, fitsInBox_transpose_iff.mpr lam.property⟩
  invFun lam := ⟨lam.val.transpose, fitsInBox_transpose_iff.mpr lam.property⟩
  left_inv lam := Subtype.ext lam.val.transpose_transpose
  right_inv lam := Subtype.ext lam.val.transpose_transpose

/-- Underlying diagram of `transposeEquiv a b lam` is `lam.1.transpose`. -/
@[simp, grind =] theorem coe_transposeEquiv_apply {a b : ℕ} (lam : BoxDiagram a b) :
    (transposeEquiv a b lam).val = lam.val.transpose := (rfl)

/-- Underlying diagram of `(transposeEquiv a b).symm lam` is `lam.1.transpose`. -/
@[simp, grind =] theorem coe_transposeEquiv_symm_apply {a b : ℕ} (lam : BoxDiagram b a) :
    ((transposeEquiv a b).symm lam).val = lam.val.transpose := (rfl)

private theorem antitone_drop {a b : ℕ} (lam : BoxDiagram (a + 1) b) :
    Antitone (fun i : Fin a ↦ lam.val.rowLen (i.val + 1)) :=
  fun _ _ hij ↦ lam.val.rowLen_anti _ _ (Nat.add_le_add_right hij 1)

/-- Drop row `0` of a diagram in `BoxDiagram (a + 1) b`, shifting the remaining rows up by one. -/
def dropFirstRow {a b : ℕ} (lam : BoxDiagram (a + 1) b) : BoxDiagram a b :=
  ⟨ofRowLensFin _ (antitone_drop lam), fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le _)
    · exact (rowLen_ofRowLensFin _ (antitone_drop lam) ⟨0, ha⟩).le.trans (lam.rowLen_le 1)⟩⟩

/-- Row lengths of `dropFirstRow lam`: row `i` equals row `i + 1` of `lam`. -/
@[simp, grind =] theorem rowLen_dropFirstRow {a b : ℕ} (lam : BoxDiagram (a + 1) b) (i : ℕ) :
    (dropFirstRow lam).val.rowLen i = lam.val.rowLen (i + 1) := by
  change (ofRowLensFin _ (antitone_drop lam)).rowLen i = _
  by_cases hi : i < a
  · exact rowLen_ofRowLensFin _ (antitone_drop lam) ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_drop lam) (not_lt.mp hi),
      rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (by omega))]

/-- Adding row `0`'s length to `(dropFirstRow lam).1.card` recovers `lam.1.card`. -/
theorem rowLen_zero_add_card_dropFirstRow {a b : ℕ} (lam : BoxDiagram (a + 1) b) :
    lam.val.rowLen 0 + (dropFirstRow lam).val.card = lam.val.card := by
  rw [card_eq_sum_range_rowLen lam.val lam.colLen_zero_le, Finset.sum_range_succ', add_comm,
    card_eq_sum_range_rowLen _ (dropFirstRow lam).colLen_zero_le]
  exact congrArg (· + lam.val.rowLen 0) (Finset.sum_congr rfl fun _ _ ↦ rowLen_dropFirstRow lam _)

private theorem antitone_cons {a b : ℕ} (ν : BoxDiagram a b) :
    Antitone (fun i : Fin (a + 1) ↦ if i.val = 0 then b else ν.val.rowLen (i.val - 1)) := by
  intro i j hij; dsimp only; have _ : i.val ≤ j.val := hij
  by_cases hi : i.val = 0
  · split_ifs <;> simp [ν.rowLen_le]
  · simp only [hi, show j.val ≠ 0 by omega, ↓reduceIte]
    exact ν.val.rowLen_anti (i.val - 1) (j.val - 1) (by omega)

/-- Prepend a full row of length `b` to a diagram in `BoxDiagram a b`. -/
def consFullRow {a b : ℕ} (ν : BoxDiagram a b) : BoxDiagram (a + 1) b :=
  ⟨ofRowLensFin _ (antitone_cons ν), fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
    have h0 := rowLen_ofRowLensFin _ (antitone_cons ν) ⟨0, Nat.succ_pos a⟩
    simp only [↓reduceIte] at h0; exact h0.le⟩⟩

/-- Row lengths of `consFullRow ν`: `b` at row `0`, and `ν.1.rowLen (i - 1)` below. -/
@[simp, grind =] theorem rowLen_consFullRow {a b : ℕ} (ν : BoxDiagram a b) (i : ℕ) :
    (consFullRow ν).val.rowLen i = if i = 0 then b else ν.val.rowLen (i - 1) := by
  change (ofRowLensFin _ (antitone_cons ν)).rowLen i = _
  by_cases hi : i < a + 1
  · exact rowLen_ofRowLensFin _ (antitone_cons ν) ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_cons ν) (not_lt.mp hi),
      ite_eq_right (by omega), rowLen_eq_zero_iff.mpr (ν.colLen_zero_le.trans (by omega))]

/-- Prepending a full row of length `b` increases cardinality by `b`. -/
@[simp, grind =] theorem card_consFullRow {a b : ℕ} (ν : BoxDiagram a b) :
    (consFullRow ν).val.card = b + ν.val.card := by
  rw [card_eq_sum_range_rowLen _ (consFullRow ν).colLen_zero_le, Finset.sum_range_succ',
    rowLen_consFullRow, ite_eq_left rfl, add_comm, card_eq_sum_range_rowLen ν.val ν.colLen_zero_le]
  exact congrArg (b + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Dropping the first row after `consFullRow` recovers the original diagram. -/
@[simp, grind =] theorem dropFirstRow_consFullRow {a b : ℕ} (ν : BoxDiagram a b) :
    dropFirstRow (consFullRow ν) = ν :=
  Subtype.ext <| rowLen_injective <| funext fun i ↦ by simp

/-- If row `0` of `lam` has full length `b`, then `consFullRow (dropFirstRow lam) = lam`. -/
theorem consFullRow_dropFirstRow {a b : ℕ} {lam : BoxDiagram (a + 1) b}
    (h : lam.val.rowLen 0 = b) : consFullRow (dropFirstRow lam) = lam :=
  Subtype.ext <| rowLen_injective <| funext fun i ↦ by rcases i with _ | i <;> simp [h]

/-- Row-peeling decomposition of `BoxDiagram (a + 1) (b + 1)`: either row `0` has length `≤ b`
(giving a diagram in `(a + 1) × b`), or it has length `b + 1` (peeling off row `0` yields a
diagram in `a × (b + 1)`). -/
def succEquiv (a b : ℕ) :
    BoxDiagram (a + 1) (b + 1) ≃ BoxDiagram (a + 1) b ⊕ BoxDiagram a (b + 1) where
  toFun lam :=
    if h : lam.val.rowLen 0 ≤ b then Sum.inl ⟨lam.val, fitsInBox_iff.mpr ⟨lam.colLen_zero_le, h⟩⟩
    else Sum.inr (dropFirstRow lam)
  invFun
    | Sum.inl μ =>
      ⟨μ.val, fitsInBox_iff.mpr ⟨μ.colLen_zero_le, (μ.rowLen_le 0).trans (Nat.le_succ b)⟩⟩
    | Sum.inr ν => consFullRow ν
  left_inv lam := by
    by_cases h : lam.val.rowLen 0 ≤ b
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact consFullRow_dropFirstRow (by have := lam.rowLen_le 0; omega)
  right_inv
    | Sum.inl μ => by simp only [μ.rowLen_le 0, ↓reduceDIte]
    | Sum.inr ν => by simp

/-- Forward evaluation of `succEquiv` when row `0` has length `≤ b`. -/
@[simp, grind =] theorem succEquiv_apply_of_le {a b : ℕ} {lam : BoxDiagram (a + 1) (b + 1)}
    (h : lam.val.rowLen 0 ≤ b) :
    succEquiv a b lam = Sum.inl ⟨lam.val, fitsInBox_iff.mpr ⟨lam.colLen_zero_le, h⟩⟩ :=
        dite_eq_left h

/-- Forward evaluation of `succEquiv` when row `0` has full length `b + 1` (`b < rowLen 0`). -/
@[simp, grind =] theorem succEquiv_apply_of_lt {a b : ℕ} {lam : BoxDiagram (a + 1) (b + 1)}
    (h : b < lam.val.rowLen 0) :
    succEquiv a b lam = Sum.inr (dropFirstRow lam) := dite_eq_right (Nat.not_le.mpr h)

/-- Inverse evaluation of `succEquiv` on the left summand `Sum.inl μ`. -/
theorem succEquiv_symm_inl {a b : ℕ} (μ : BoxDiagram (a + 1) b) :
    (succEquiv a b).symm (Sum.inl μ) =
      ⟨μ.val, fitsInBox_iff.mpr ⟨μ.colLen_zero_le, (μ.rowLen_le 0).trans (Nat.le_succ b)⟩⟩ := (rfl)

/-- Inverse evaluation of `succEquiv` on the right summand `Sum.inr ν`. -/
theorem succEquiv_symm_inr {a b : ℕ} (ν : BoxDiagram a (b + 1)) :
    (succEquiv a b).symm (Sum.inr ν) = consFullRow ν := (rfl)

/-- Underlying diagram of `(succEquiv a b).symm (Sum.inl μ)` equals `μ.1`. -/
@[simp, grind =] theorem coe_succEquiv_symm_inl {a b : ℕ} (μ : BoxDiagram (a + 1) b) :
    ((succEquiv a b).symm (Sum.inl μ)).val = μ.val := (rfl)

/-- Row lengths of `(succEquiv a b).symm (Sum.inl μ)` coincide with those of `μ`. -/
theorem rowLen_succEquiv_symm_inl {a b : ℕ} (μ : BoxDiagram (a + 1) b) (i : ℕ) :
    ((succEquiv a b).symm (Sum.inl μ)).val.rowLen i = μ.val.rowLen i := (rfl)

/-- Row lengths of `(succEquiv a b).symm (Sum.inr ν)` (`b + 1` at `0`, shifted `ν` below). -/
@[simp, grind =] theorem rowLen_succEquiv_symm_inr {a b : ℕ} (ν : BoxDiagram a (b + 1)) (i : ℕ) :
    ((succEquiv a b).symm (Sum.inr ν)).val.rowLen i =
      if i = 0 then b + 1 else ν.val.rowLen (i - 1) := rowLen_consFullRow ν i

/-- Prepending a full row via `(succEquiv a b).symm (Sum.inr ν)` adds `b + 1` boxes. -/
@[simp, grind =] theorem card_succEquiv_symm_inr {a b : ℕ} (ν : BoxDiagram a (b + 1)) :
    ((succEquiv a b).symm (Sum.inr ν)).val.card = b + 1 + ν.val.card := card_consFullRow ν

end BoxDiagram

/-- The finset of Young diagrams of cardinality `n` fitting inside the `a × b` rectangle. -/
def boxPartitionFinset (n a b : ℕ) : Finset (BoxDiagram a b) :=
  Finset.univ.filter fun lam : BoxDiagram a b ↦ lam.val.card = n

/-- Unfolding identity for `PaperLib.YoungDiagram.boxPartitionFinset`. -/
theorem boxPartitionFinset_def (n a b : ℕ) :
    boxPartitionFinset n a b = Finset.univ.filter fun lam : BoxDiagram a b ↦ lam.val.card = n :=
        (rfl)

/-- Membership criterion for `PaperLib.YoungDiagram.boxPartitionFinset`. -/
@[simp, grind =] theorem mem_boxPartitionFinset_iff {n a b : ℕ} {lam : BoxDiagram a b} :
    lam ∈ boxPartitionFinset n a b ↔ lam.val.card = n := by simp [boxPartitionFinset_def]

/-- The number $p_n(a, b)$ of Young diagrams of size $n$ inside an $a \times b$ rectangle. -/
def boxPartitionCount (n a b : ℕ) : ℕ := (boxPartitionFinset n a b).card

/-- Unfolding identity for `PaperLib.YoungDiagram.boxPartitionCount`. -/
theorem boxPartitionCount_def (n a b : ℕ) :
    boxPartitionCount n a b = (boxPartitionFinset n a b).card := (rfl)

/-- Expresses `boxPartitionCount n a b` as the cardinality of a filtered `Finset.univ`. -/
theorem boxPartitionCount_eq_card_filter (n a b : ℕ) :
    boxPartitionCount n a b =
      (Finset.univ.filter fun lam : BoxDiagram a b ↦ lam.val.card = n).card := (rfl)

/-- Expresses `boxPartitionCount n a b` as `Nat.card {lam : BoxDiagram a b // lam.1.card = n}`. -/
theorem boxPartitionCount_eq_natCard (n a b : ℕ) :
    boxPartitionCount n a b = Nat.card {lam : BoxDiagram a b // lam.val.card = n} := by
  rw [boxPartitionCount_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Unique empty diagram in every `a × b` rectangle: $p_0(a, b) = 1$. -/
@[simp, grind =] theorem boxPartitionCount_zero (a b : ℕ) : boxPartitionCount 0 a b = 1 := by
  rw [boxPartitionCount_def, show boxPartitionFinset 0 a b = {⟨⊥, fitsInBox_bot a b⟩} from by
    ext lam; rw [mem_boxPartitionFinset_iff, Finset.mem_singleton, Subtype.ext_iff]
    exact ⟨fun hc ↦ _root_.YoungDiagram.ext (Finset.card_eq_zero.mp hc),
      fun heq ↦ by rw [heq]; exact card_bot_eq_zero⟩, Finset.card_singleton]

/-- **Transpose symmetry**: $p_n(a, b) = p_n(b, a)$. -/
theorem boxPartitionCount_comm (n a b : ℕ) : boxPartitionCount n a b = boxPartitionCount n b a :=
  Finset.card_bij (fun lam _ ↦ BoxDiagram.transposeEquiv a b lam)
    (fun lam hlam ↦ by
      rw [mem_boxPartitionFinset_iff] at hlam ⊢
      rw [BoxDiagram.coe_transposeEquiv_apply, card_transpose, hlam])
    (fun _ _ _ _ h ↦ (BoxDiagram.transposeEquiv a b).injective h)
    (fun μ hμ ↦ ⟨(BoxDiagram.transposeEquiv a b).symm μ, by
      rw [mem_boxPartitionFinset_iff] at hμ ⊢
      rw [BoxDiagram.coe_transposeEquiv_symm_apply, card_transpose, hμ],
      (BoxDiagram.transposeEquiv a b).apply_symm_apply μ⟩)

/-- No nonempty diagram fits in `0 × b`: $p_n(0, b) = 0$ for $n > 0$. -/
@[simp] theorem boxPartitionCount_zero_left {n b : ℕ} (hn : 0 < n) :
    boxPartitionCount n 0 b = 0 := by
  rw [boxPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro lam hm; have hc := mem_boxPartitionFinset_iff.mp hm
  rw [congrArg Subtype.val (BoxDiagram.eq_bot_of_zero_left lam), card_bot_eq_zero] at hc; omega

/-- No nonempty diagram fits in `a × 0`: $p_n(a, 0) = 0$ for $n > 0$. -/
@[simp] theorem boxPartitionCount_zero_right {n a : ℕ} (hn : 0 < n) :
    boxPartitionCount n a 0 = 0 := by rw [boxPartitionCount_comm, boxPartitionCount_zero_left hn]

/-- Vanishing beyond the box size: $p_n(a, b) = 0$ for $n > a b$. -/
theorem boxPartitionCount_eq_zero_of_lt {n a b : ℕ} (h : a * b < n) :
    boxPartitionCount n a b = 0 := by
  rw [boxPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro lam hm; have := mem_boxPartitionFinset_iff.mp hm; have := lam.card_add_card_dual; omega

/-- **Complement symmetry**: $p_{a b - n}(a, b) = p_n(a, b)$ whenever $n \le a b$. -/
theorem boxPartitionCount_sub_mul (n a b : ℕ) (hn : n ≤ a * b) :
    boxPartitionCount (a * b - n) a b = boxPartitionCount n a b :=
  Finset.card_bij (fun lam _ ↦ _root_.YoungDiagram.BoxDiagram.dual lam)
    (fun lam hlam ↦ by
      rw [mem_boxPartitionFinset_iff] at hlam ⊢; have := lam.card_add_card_dual; omega)
    (fun _ _ _ _ h ↦ _root_.YoungDiagram.BoxDiagram.dual_injective h)
    (fun μ hμ ↦ ⟨_root_.YoungDiagram.BoxDiagram.dual μ, by
      rw [mem_boxPartitionFinset_iff] at hμ ⊢; have := μ.card_add_card_dual; omega,
      _root_.YoungDiagram.BoxDiagram.dual_dual μ⟩)

/-- **Row-peeling Pascal recurrence**:
$p_n(a + 1, b + 1) = p_n(a + 1, b) + p_{n - (b + 1)}(a, b + 1)$ (second term $0$ for
$n < b + 1$). -/
theorem boxPartitionCount_succ_succ_left (n a b : ℕ) :
    boxPartitionCount n (a + 1) (b + 1) =
      boxPartitionCount n (a + 1) b +
        if b + 1 ≤ n then boxPartitionCount (n - (b + 1)) a (b + 1) else 0 := by
  simp only [boxPartitionCount_eq_card_filter, Finset.card_filter]
  rw [← Equiv.sum_comp (BoxDiagram.succEquiv a b).symm, Fintype.sum_sum_type]; congr 1
  by_cases hbn : b + 1 ≤ n
  · rw [ite_eq_left hbn]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [BoxDiagram.card_succEquiv_symm_inr]; exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right hbn]; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [BoxDiagram.card_succEquiv_symm_inr, ite_eq_right (by omega)]

/-- **Column-peeling Pascal recurrence** (dual by transpose):
$p_n(a + 1, b + 1) = p_n(a, b + 1) + p_{n - (a + 1)}(a + 1, b)$ (second term $0$ for
$n < a + 1$). -/
theorem boxPartitionCount_succ_succ_right (n a b : ℕ) :
    boxPartitionCount n (a + 1) (b + 1) =
      boxPartitionCount n a (b + 1) +
        if a + 1 ≤ n then boxPartitionCount (n - (a + 1)) (a + 1) b else 0 := by
  rw [boxPartitionCount_comm n (a + 1) (b + 1), boxPartitionCount_succ_succ_left,
    boxPartitionCount_comm n (b + 1) a]
  congr 1; split_ifs <;> [exact boxPartitionCount_comm _ _ _; rfl]

/-- Total count across all sizes: $\sum_{n = 0}^{a b} p_n(a, b) = \binom{a + b}{a}$. -/
theorem sum_boxPartitionCount (a b : ℕ) :
    ∑ n ∈ Finset.range (a * b + 1), boxPartitionCount n a b = (a + b).choose a := by
  rw [← _root_.YoungDiagram.BoxDiagram.card_boxDiagram a b]
  simp_rw [boxPartitionCount_eq_card_filter]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun lam : BoxDiagram a b ↦ lam.val.card) (t := Finset.range (a * b + 1))]
  intro lam _; simp only [Finset.mem_coe, Finset.mem_range]; have := lam.card_add_card_dual; omega

private theorem sum_pow_card_eq_one_of_eq_bot {R : Type*} [Semiring R] (q : R) {a b : ℕ}
    (h : ∀ lam : BoxDiagram a b, lam = ⟨⊥, fitsInBox_bot a b⟩) :
    ∑ lam : BoxDiagram a b, q ^ lam.val.card = 1 := by
  rw [Finset.sum_eq_single (⟨⊥, fitsInBox_bot a b⟩ : BoxDiagram a b)
    (fun lam _ hne ↦ absurd (h lam) hne) (fun hm ↦ absurd (Finset.mem_univ _) hm),
    card_bot_eq_zero, pow_zero]

/-- **Gaussian $q$-binomial generating function** over any semiring `R`:
$\sum_{\lambda \in \mathcal{B}(a, b)} q^{|\lambda|} = \binom{a + b}{a}_q$. -/
theorem sum_pow_card_boxDiagram {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    ∑ lam : BoxDiagram a b, q ^ lam.val.card = QAnalogue.qBinom q (a + b) a := by
  induction h : a + b generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [sum_pow_card_eq_one_of_eq_bot q BoxDiagram.eq_bot_of_zero_left, QAnalogue.qBinom_zero_right]
  | succ s ih =>
    rcases a with _ | a
    · rw [sum_pow_card_eq_one_of_eq_bot q BoxDiagram.eq_bot_of_zero_left,
        QAnalogue.qBinom_zero_right]
    · rcases b with _ | b
      · rw [sum_pow_card_eq_one_of_eq_bot q BoxDiagram.eq_bot_of_zero_right,
          show s + 1 = a + 1 by omega, QAnalogue.qBinom_self]
      · rw [← Equiv.sum_comp (BoxDiagram.succEquiv a b).symm, Fintype.sum_sum_type]
        have h1 := ih (a + 1) b (by omega)
        have h2 : ∑ ν : BoxDiagram a (b + 1),
            q ^ ((BoxDiagram.succEquiv a b).symm (Sum.inr ν)).val.card =
            q ^ (b + 1) * QAnalogue.qBinom q s a := by
          rw [Finset.sum_congr rfl fun _ _ ↦ by rw [BoxDiagram.card_succEquiv_symm_inr, pow_add],
            ← Finset.mul_sum, ih a (b + 1) (by omega)]
        rw [show (∑ μ : BoxDiagram (a + 1) b,
            q ^ ((BoxDiagram.succEquiv a b).symm (Sum.inl μ)).val.card) =
            QAnalogue.qBinom q s (a + 1) from h1, h2, QAnalogue.qBinom_succ_succ' q s a,
          show s - a = b + 1 by omega]

/-- Polynomial specialization:
$\sum_{\lambda \in \mathcal{B}(a, b)} X^{|\lambda|} = \binom{a + b}{a}_X$ in $R[X]$. -/
theorem sum_X_pow_card_boxDiagram (R : Type*) [Semiring R] (a b : ℕ) :
    ∑ lam : BoxDiagram a b, (Polynomial.X : Polynomial R) ^ lam.val.card =
      QAnalogue.polyQBinom R (a + b) a := by
  rw [QAnalogue.polyQBinom_def]; exact sum_pow_card_boxDiagram _ a b

/-- Coefficient of $X^n$ in `QAnalogue.polyQBinom R (a + b) a` is `boxPartitionCount n a b`. -/
theorem coeff_polyQBinom_eq_boxPartitionCount {R : Type*} [Semiring R] (a b n : ℕ) :
    (QAnalogue.polyQBinom R (a + b) a).coeff n = (boxPartitionCount n a b : R) := by
  rw [← sum_X_pow_card_boxDiagram R a b, ← Polynomial.lcoeff_apply, map_sum,
    boxPartitionCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases h : lam.val.card = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- Over $\mathbb{Z}$, the $n$-th coefficient of $\binom{a + b}{a}_X$ is $p_n(a, b)$. -/
theorem coeff_polyQBinom (a b n : ℕ) :
    (QAnalogue.polyQBinom ℤ (a + b) a).coeff n = (boxPartitionCount n a b : ℤ) :=
  coeff_polyQBinom_eq_boxPartitionCount a b n

/-- Closed formula for height $1$: $p_n(1, b) = 1$ if $n \le b$ and $0$ otherwise. -/
theorem boxPartitionCount_one_left (n b : ℕ) :
    boxPartitionCount n 1 b = if n ≤ b then 1 else 0 := by
  induction b generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [boxPartitionCount_zero_right hn, ite_eq_right (by omega)]
  | succ b ih =>
    rw [boxPartitionCount_succ_succ_left, ih]
    by_cases hn : b + 1 ≤ n
    · rw [ite_eq_left hn]; rcases eq_or_lt_of_le hn with rfl | _
      · simp
      · rw [boxPartitionCount_zero_left (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
    · rw [ite_eq_right hn, add_zero, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- Closed formula for width $1$: $p_n(a, 1) = 1$ if $n \le a$ and $0$ otherwise. -/
theorem boxPartitionCount_one_right (n a : ℕ) :
    boxPartitionCount n a 1 = if n ≤ a then 1 else 0 := by
  rw [boxPartitionCount_comm, boxPartitionCount_one_left]

/-- Closed formula for height $2$: $p_n(2, b) = (\lfloor n / 2 \rfloor + 1) - (n - b)$ in
$\mathbb{N}$ (vanishing for $n > 2 b$). -/
theorem boxPartitionCount_two_left (n b : ℕ) :
    boxPartitionCount n 2 b = n / 2 + 1 - (n - b) := by
  induction b generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [boxPartitionCount_zero_right hn]; omega
  | succ b ih =>
    rw [boxPartitionCount_succ_succ_left, ih]; split_ifs with hbn
    · rw [boxPartitionCount_one_left]; split_ifs <;> omega
    · omega

/-- For $n \le b$, height-$2$ box partitions satisfy $p_n(2, b) = \lfloor n / 2 \rfloor + 1$. -/
theorem boxPartitionCount_two_left_of_le {n b : ℕ} (hn : n ≤ b) :
    boxPartitionCount n 2 b = n / 2 + 1 := by rw [boxPartitionCount_two_left]; omega

/-- Bridge between `Nat.Partition.twoRow` and `YoungDiagram.twoRowDiagram`. -/
theorem ofPartition_twoRow (n r : ℕ) (hr : 2 * r ≤ n) :
    ofPartition (Nat.Partition.twoRow n r hr) = twoRowDiagram (n - r) r :=
  rowLen_injective <| funext fun i ↦ by
    rcases i with _ | _ | i
    · rw [rowLen_ofPartition_twoRow_zero, rowLen_twoRowDiagram]; simp
    · rw [rowLen_ofPartition_twoRow_one, rowLen_twoRowDiagram]; simp; omega
    · rw [rowLen_ofPartition_twoRow_add_two, rowLen_twoRowDiagram]; simp

end PaperLib.YoungDiagram

/-! ### Part 2: Partition addition, character branching, and two-row Kronecker formula -/

namespace PaperLib.Nat.Partition
/-- Multiset union (concatenation of parts) of `ρ : p.Partition` and `τ : q.Partition`. -/
def add {p q : ℕ} (ρ : p.Partition) (τ : q.Partition) : (p + q).Partition where
  parts := ρ.parts + τ.parts
  parts_pos hi := (Multiset.mem_add.mp hi).elim (fun h ↦ ρ.parts_pos h) (fun h ↦ τ.parts_pos h)
  parts_sum := by rw [Multiset.sum_add, ρ.parts_sum, τ.parts_sum]

/-- Parts of the multiset union `PaperLib.Nat.Partition.add ρ τ`:
`(PaperLib.Nat.Partition.add ρ τ).parts = ρ.parts + τ.parts`. -/
@[simp, grind =] theorem add_parts {p q : ℕ} (ρ : p.Partition) (τ : q.Partition) :
    (add ρ τ).parts = ρ.parts + τ.parts := (rfl)
end PaperLib.Nat.Partition

namespace PaperLib.RepresentationTheory.SymmetricGroup

open MvPolynomial TauCeti PaperLib.YoungDiagram PaperLib.Nat.Partition
open _root_.YoungDiagram (ofPartition)
open scoped PaperLib.YoungDiagram

section Branching
variable {σ R : Type*} [Fintype σ]

/-- Multiplicativity of power-sum polynomials under partition union: $p_{\rho \cup \tau} =
p_\rho \cdot p_\tau$. -/
@[simp, grind =] theorem psumPart_add [CommSemiring R] {p q : ℕ}
    (ρ : p.Partition) (τ : q.Partition) :
    psumPart σ R (PaperLib.Nat.Partition.add ρ τ) = psumPart σ R ρ * psumPart σ R τ := by
  simp only [psumPart, PaperLib.Nat.Partition.add_parts, Multiset.map_add, Multiset.prod_add]

/-- Product of partition-indexed Schur polynomials expanded with Littlewood--Richardson
coefficients `Nat.card (LRTableau ...)`. -/
theorem schurPoly_mul_schurPoly_eq_sum_natCard_lrTableau [CommSemiring R] {p q : ℕ}
    (α : p.Partition) (β : q.Partition) :
    schurPoly σ R α * schurPoly σ R β =
      ∑ μ : (p + q).Partition,
        Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) •
          schurPoly σ R μ := by
  have h := diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
    (N := Fintype.card σ) (R := R) (ofPartition α) (ofPartition β)
  rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at h
  have h' := congrArg (rename (Fintype.equivFin σ).symm) h
  rw [map_mul, ← schurPoly_eq_rename, ← schurPoly_eq_rename, map_sum] at h'
  exact h'.trans <| Finset.sum_congr rfl fun _ _ ↦ by rw [map_nsmul, ← schurPoly_eq_rename]

/-- The product $h_p h_q$ lies in `symmetricHomogeneousSubmodule σ R n` whenever `p + q = n`. -/
theorem hsymm_mul_hsymm_mem_symmetricHomogeneousSubmodule [DecidableEq σ] [CommSemiring R]
    {p q n : ℕ} (hpq : p + q = n) :
    hsymm σ R p * hsymm σ R q ∈ symmetricHomogeneousSubmodule σ R n := by
  subst hpq; exact mem_symmetricHomogeneousSubmodule.mpr
    ⟨(hsymm_isSymmetric σ R p).mul (hsymm_isSymmetric σ R q),
      (isHomogeneous_hsymm p).mul (isHomogeneous_hsymm q)⟩

/-- Division-free power-sum expansion:
$p!\, h_p = \sum_{\rho \vdash p} (p! / z_\rho)\, p_\rho$ over any commutative ring `R`. -/
theorem factorial_smul_hsymm_eq_sum_psumPart [DecidableEq σ] [CommRing R] (p : ℕ) :
    p.factorial • hsymm σ R p =
      ∑ ρ : p.Partition, (p.factorial / zPart ρ : ℕ) • psumPart σ R ρ := by
  have h := sum_spechtChar_smul_psumPart (σ := σ) R (Nat.Partition.indiscrete p)
  rw [schurPoly_indiscrete] at h
  rw [← h, Finset.sum_congr rfl fun π _ ↦ by rw [spechtChar_indiscrete, one_zsmul]]
  let f : Equiv.Perm (Fin p) → p.Partition :=
    fun π ↦ (partitionEquivConjClasses p).symm (ConjClasses.mk π)
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.sum_congr rfl fun π hπ ↦
      (psumPart_eq_psumPart_partition R
        ((Equiv.symm_apply_eq _).mp (Finset.mem_filter.mp hπ).2)).symm,
    Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun π ↦ π ∈ (partitionEquivConjClasses p ρ).carrier) fun π ↦ by
        rw [ConjClasses.mem_carrier_iff_mk_eq]
        exact Equiv.symm_apply_eq (partitionEquivConjClasses p)),
    card_carrier_partitionEquivConjClasses]

/-- **Power-sum expansion of $h_p$ over $\mathbb{Q}$**:
$h_p = \sum_{\rho \vdash p} z_\rho^{-1}\, p_\rho$. -/
theorem hsymm_eq_sum_inv_zPart_smul_psumPart [DecidableEq σ] (p : ℕ) :
    hsymm σ ℚ p = ∑ ρ : p.Partition, (zPart ρ : ℚ)⁻¹ • psumPart σ ℚ ρ := by
  have hfac : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  refine smul_right_injective (MvPolynomial σ ℚ) hfac ?_; dsimp only
  rw [Nat.cast_smul_eq_nsmul, factorial_smul_hsymm_eq_sum_psumPart, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
      Nat.cast_div (zPart_dvd_factorial ρ) (Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'), div_eq_mul_inv]

/-- **Hall pairing of $*_{\mathrm{K}}$ with a power sum**:
$\langle s_\mu *_{\mathrm{K}} s_\nu,\, p_\xi \rangle = \chi^\mu_\xi\, \chi^\nu_\xi$. -/
theorem hallInner_internalKroneckerMul_schurPoly_psumPart [CommRing R] {n : ℕ}
    (h : n ≤ Fintype.card σ) (μ ν ξ : n.Partition) :
    hallInner σ R n
        (internalKroneckerMul σ R n h
          ⟨schurPoly σ R μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩
          ⟨schurPoly σ R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩)
        ⟨psumPart σ R ξ, psumPart_mem_symmetricHomogeneousSubmodule R ξ⟩ =
      (spechtCharValue μ ξ : R) * (spechtCharValue ν ξ : R) := by
  rw [internalKroneckerMul_schurPoly, map_sum, LinearMap.sum_apply]
  have hterm (κ : n.Partition) :
      hallInner σ R n ((spechtKroneckerCoeff μ ν κ : R) •
          ⟨schurPoly σ R κ, schurPoly_mem_symmetricHomogeneousSubmodule κ⟩)
        ⟨psumPart σ R ξ, psumPart_mem_symmetricHomogeneousSubmodule R ξ⟩ =
        (spechtKroneckerCoeff μ ν κ : R) * (spechtCharValue κ ξ : R) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hallInner_comm,
      show (⟨schurPoly σ R κ, schurPoly_mem_symmetricHomogeneousSubmodule κ⟩ :
          symmetricHomogeneousSubmodule σ R n) =
        schurPolyBasis σ R n ⟨κ, κ.card_parts_le.trans h⟩ from
        Subtype.ext (coe_schurPolyBasis (σ := σ) (R := R) ⟨κ, κ.card_parts_le.trans h⟩).symm,
      hallInner_psumPart_schurPolyBasis]
  rw [Finset.sum_congr rfl fun κ _ ↦ hterm κ]
  have hc := congrArg (Int.cast : ℤ → R)
    (spechtCharValue_mul_spechtCharValue_eq_sum_spechtKroneckerCoeff μ ν ξ)
  push_cast at hc; exact hc.symm

/-- **Two-row Jacobi--Trudi identity (integer-indexed form)**:
$s_{(n - r, r)} = h_{n - r} h_r - h_{n - r + 1} h_{r - 1}$ with $h_{-1} = 0$. -/
theorem schurPoly_twoRow_eq_hsymmInt [DecidableEq σ] [CommRing R] (n r : ℕ) (hr : 2 * r ≤ n) :
    schurPoly σ R (Nat.Partition.twoRow n r hr) =
      hsymm σ R (n - r) * hsymm σ R r -
        hsymm σ R (n - r + 1) * hsymmInt σ R ((r : ℤ) - 1) := by
  have hcard : (Nat.Partition.twoRow n r hr).parts.card ≤ 2 := by
    rw [← YoungDiagram.colLen_zero_ofPartition]
    exact YoungDiagram.colLen_zero_ofPartition_twoRow_le n r hr
  rw [schurPoly_eq_det_hsymmInt (Nat.Partition.twoRow n r hr) hcard, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    YoungDiagram.rowLen_ofPartition_twoRow_zero, YoungDiagram.rowLen_ofPartition_twoRow_one,
    sub_zero, add_zero, sub_add_cancel]
  rw [hsymmInt_natCast (n - r), hsymmInt_natCast r,
    show ((n - r : ℕ) : ℤ) + 1 = ((n - r + 1 : ℕ) : ℤ) by omega, hsymmInt_natCast (n - r + 1)]

/-- **Two-row Jacobi--Trudi identity**: for $1 \le r$ with $2 r \le n$,
$s_{(n - r, r)} = h_{n - r} h_r - h_{n - r + 1} h_{r - 1}$. -/
theorem schurPoly_twoRow [DecidableEq σ] [CommRing R] {n r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n) :
    schurPoly σ R (Nat.Partition.twoRow n r hr) =
      hsymm σ R (n - r) * hsymm σ R r - hsymm σ R (n - r + 1) * hsymm σ R (r - 1) := by
  rw [schurPoly_twoRow_eq_hsymmInt n r hr, show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega,
    hsymmInt_natCast (r - 1)]

end Branching

/-- **Power-sum character branching via Littlewood--Richardson coefficients**:
$\chi^\mu_{\rho \cup \tau} = \sum_{\alpha \vdash p} \sum_{\beta \vdash q}
c^\mu_{\alpha \beta}\, \chi^\alpha_\rho\, \chi^\beta_\tau$. -/
theorem spechtCharValue_add {p q : ℕ} (μ : (p + q).Partition)
    (ρ : p.Partition) (τ : q.Partition) :
    spechtCharValue μ (PaperLib.Nat.Partition.add ρ τ) =
      ∑ α : p.Partition, ∑ β : q.Partition,
        (Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) : ℤ) *
          spechtCharValue α ρ * spechtCharValue β τ := by
  have hμ : μ.parts.card ≤ Fintype.card (Fin (p + q)) := by
    simpa only [Fintype.card_fin] using μ.card_parts_le
  let x : symmetricHomogeneousSubmodule (Fin (p + q)) ℤ (p + q) :=
    ⟨psumPart (Fin (p + q)) ℤ (PaperLib.Nat.Partition.add ρ τ),
      psumPart_mem_symmetricHomogeneousSubmodule ℤ (PaperLib.Nat.Partition.add ρ τ)⟩
  have h1 : (schurPolyBasis (Fin (p + q)) ℤ (p + q)).repr x ⟨μ, hμ⟩ =
      spechtCharValue μ (PaperLib.Nat.Partition.add ρ τ) := by
    rw [← hallInner_schurPolyBasis_right]; exact hallInner_psumPart_schurPolyBasis _ ⟨μ, hμ⟩
  refine h1.symm.trans (schurPolyBasis_repr_of_coe_eq_sum (p := x)
    (c := fun ν ↦ ∑ α : p.Partition, ∑ β : q.Partition,
      (Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) : ℤ) *
        spechtCharValue α ρ * spechtCharValue β τ) ?_ ⟨μ, hμ⟩)
  change psumPart (Fin (p + q)) ℤ (PaperLib.Nat.Partition.add ρ τ) = _
  rw [psumPart_add, psumPart_eq_sum_spechtCharValue_smul_schurPoly ℤ ρ,
    psumPart_eq_sum_spechtCharValue_smul_schurPoly ℤ τ, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    schurPoly_mul_schurPoly_eq_sum_natCard_lrTableau, Finset.smul_sum, ← natCast_zsmul, smul_smul]
  calc _ = ∑ α : p.Partition, ∑ ν : (p + q).Partition, ∑ β : q.Partition,
            ((Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) : ℤ) *
              spechtCharValue α ρ * spechtCharValue β τ) • schurPoly (Fin (p + q)) ℤ ν :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_comm).trans <|
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    _ = ∑ ν : (p + q).Partition, ∑ α : p.Partition, ∑ β : q.Partition, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.sum_smul]

/-- **Coproduct-Kronecker Hall pairing identity**: for $p + q = n \le |\sigma|$ and
$\mu, \nu \vdash n$,
$\langle s_\mu *_{\mathrm{K}} s_\nu,\, h_p h_q \rangle =
\sum_{\alpha \vdash p} \sum_{\beta \vdash q} c^\mu_{\alpha \beta}\, c^\nu_{\alpha \beta}$. -/
theorem hallInner_internalKroneckerMul_schurPoly_hsymm_mul {σ : Type*} [Fintype σ]
    [DecidableEq σ] {p q n : ℕ} (hpq : p + q = n) (h : n ≤ Fintype.card σ)
    (μ ν : n.Partition) :
    hallInner σ ℚ n
        (internalKroneckerMul σ ℚ n h
          ⟨schurPoly σ ℚ μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩
          ⟨schurPoly σ ℚ ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩)
        ⟨hsymm σ ℚ p * hsymm σ ℚ q, hsymm_mul_hsymm_mem_symmetricHomogeneousSubmodule hpq⟩ =
      ∑ α : p.Partition, ∑ β : q.Partition,
        (Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) : ℚ) *
        (Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) : ℚ) := by
  subst hpq; let P := p.Partition × q.Partition
  have hmul : (⟨hsymm σ ℚ p * hsymm σ ℚ q,
      hsymm_mul_hsymm_mem_symmetricHomogeneousSubmodule rfl⟩ :
        symmetricHomogeneousSubmodule σ ℚ (p + q)) =
      ∑ x : P, ((zPart x.1 : ℚ)⁻¹ * (zPart x.2 : ℚ)⁻¹) •
        ⟨psumPart σ ℚ (PaperLib.Nat.Partition.add x.1 x.2),
          psumPart_mem_symmetricHomogeneousSubmodule ℚ _⟩ := by
    apply Subtype.ext; rw [Submodule.coe_sum, Fintype.sum_prod_type]
    change hsymm σ ℚ p * hsymm σ ℚ q = _
    rw [hsymm_eq_sum_inv_zPart_smul_psumPart p, hsymm_eq_sum_inv_zPart_smul_psumPart q,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ (Finset.mul_sum _ _ _).trans <|
      Finset.sum_congr rfl fun τ _ ↦ by
        rw [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
        change _ = _ • psumPart σ ℚ (PaperLib.Nat.Partition.add ρ τ); rw [psumPart_add]
  rw [hmul, map_sum]
  simp_rw [map_smul, smul_eq_mul, hallInner_internalKroneckerMul_schurPoly_psumPart h μ ν]
  let c (ξ : (p + q).Partition) (y : P) : ℚ :=
    (Nat.card (LRTableau (ofPartition y.1) (ofPartition ξ) (ofPartition y.2)) : ℚ)
  let w (y z x : P) : ℚ :=
    ((symmetricCharacterTable p y.1 x.1 * symmetricCharacterTable p z.1 x.1 : ℚ) / zPart x.1) *
    ((symmetricCharacterTable q y.2 x.2 * symmetricCharacterTable q z.2 x.2 : ℚ) / zPart x.2)
  have hbr (ξ : (p + q).Partition) (x : P) :
      (spechtCharValue ξ (PaperLib.Nat.Partition.add x.1 x.2) : ℚ) =
      ∑ y : P, c ξ y * (spechtCharValue y.1 x.1 : ℚ) * (spechtCharValue y.2 x.2 : ℚ) := by
    have hc := congrArg (Int.cast : ℤ → ℚ) (spechtCharValue_add ξ x.1 x.2)
    push_cast at hc; rw [hc, Fintype.sum_prod_type]
  have horth (y z : P) : ∑ x : P, w y z x = if y = z then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    have hsep : (∑ ρ : p.Partition, ∑ τ : q.Partition, w y z (ρ, τ)) =
        (∑ ρ : p.Partition,
          (symmetricCharacterTable p y.1 ρ * symmetricCharacterTable p z.1 ρ : ℚ) / zPart ρ) *
        (∑ τ : q.Partition,
          (symmetricCharacterTable q y.2 τ * symmetricCharacterTable q z.2 τ : ℚ) / zPart τ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; rw [← Finset.mul_sum]
    rw [hsep, sum_symmetricCharacterTable_mul_div_zPart,
      sum_symmetricCharacterTable_mul_div_zPart]
    rcases eq_or_ne y z with rfl | hne
    · simp
    · rw [ite_eq_right hne]; by_cases h1 : y.1 = z.1
      · simp [h1, show y.2 ≠ z.2 from fun h2 ↦ hne (Prod.ext h1 h2)]
      · simp [h1]
  have hterm (x : P) : (zPart x.1 : ℚ)⁻¹ * (zPart x.2 : ℚ)⁻¹ *
      ((spechtCharValue μ (PaperLib.Nat.Partition.add x.1 x.2) : ℚ) *
        (spechtCharValue ν (PaperLib.Nat.Partition.add x.1 x.2) : ℚ)) =
      ∑ y : P, ∑ z : P, c μ y * c ν z * w y z x := by
    rw [hbr μ x, hbr ν x, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [w, symmetricCharacterTable_apply]; ring
  calc ∑ x : P, (zPart x.1 : ℚ)⁻¹ * (zPart x.2 : ℚ)⁻¹ *
          ((spechtCharValue μ (PaperLib.Nat.Partition.add x.1 x.2) : ℚ) *
            (spechtCharValue ν (PaperLib.Nat.Partition.add x.1 x.2) : ℚ))
      = ∑ x : P, ∑ y : P, ∑ z : P, c μ y * c ν z * w y z x :=
        Finset.sum_congr rfl fun x _ ↦ hterm x
    _ = ∑ y : P, ∑ x : P, ∑ z : P, c μ y * c ν z * w y z x := Finset.sum_comm
    _ = ∑ y : P, ∑ z : P, ∑ x : P, c μ y * c ν z * w y z x :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ y : P, ∑ z : P, c μ y * c ν z * (if y = z then 1 else 0) :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
          rw [← Finset.mul_sum, horth y z]
    _ = ∑ y : P, c μ y * c ν y := Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_eq_single y (fun z _ hne ↦ by rw [ite_eq_right hne.symm, mul_zero])
            (fun hm ↦ absurd (Finset.mem_univ y) hm), ite_eq_left rfl, mul_one]
    _ = _ := Fintype.sum_prod_type _

/-- **General two-row Kronecker formula (over $\mathbb{Z}$)**: for $\mu, \nu \vdash n$ and
$1 \le r$ with $2 r \le n$,
$g_{\mu, \nu, (n - r, r)} = \sum_{\alpha \vdash n - r} \sum_{\beta \vdash r}
c^\mu_{\alpha \beta} c^\nu_{\alpha \beta} - \sum_{\alpha \vdash n - r + 1}
\sum_{\beta \vdash r - 1} c^\mu_{\alpha \beta} c^\nu_{\alpha \beta}$. -/
theorem intCast_spechtKroneckerCoeff_twoRow {n r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n)
    (μ ν : n.Partition) :
    (spechtKroneckerCoeff μ ν (Nat.Partition.twoRow n r hr) : ℤ) =
      (∑ α : (n - r).Partition, ∑ β : r.Partition,
        (Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) : ℤ) *
        (Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) : ℤ)) -
      (∑ α : (n - r + 1).Partition, ∑ β : (r - 1).Partition,
        (Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) : ℤ) *
        (Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) : ℤ)) := by
  have hσ : n ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]
  have hsub : (⟨schurPoly (Fin n) ℚ (Nat.Partition.twoRow n r hr),
      schurPoly_mem_symmetricHomogeneousSubmodule _⟩ :
        symmetricHomogeneousSubmodule (Fin n) ℚ n) =
      ⟨hsymm (Fin n) ℚ (n - r) * hsymm (Fin n) ℚ r,
        hsymm_mul_hsymm_mem_symmetricHomogeneousSubmodule (by omega)⟩ -
      ⟨hsymm (Fin n) ℚ (n - r + 1) * hsymm (Fin n) ℚ (r - 1),
        hsymm_mul_hsymm_mem_symmetricHomogeneousSubmodule (by omega)⟩ :=
    Subtype.ext (schurPoly_twoRow hr1 hr)
  refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [← hallInner_internalKroneckerMul_schurPoly (σ := Fin n) (R := ℚ) hσ μ ν _, hsub, map_sub,
    hallInner_internalKroneckerMul_schurPoly_hsymm_mul (by omega) hσ μ ν,
    hallInner_internalKroneckerMul_schurPoly_hsymm_mul (by omega) hσ μ ν]

/-- Nonnegativity of two-row Kronecker coefficients bounds the LR pairing sum at
$(n - r + 1, r - 1)$ by the LR pairing sum at $(n - r, r)$. -/
theorem sum_lrTableau_mul_le_of_twoRow {n r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n)
    (μ ν : n.Partition) :
    ∑ α : (n - r + 1).Partition, ∑ β : (r - 1).Partition,
        Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) *
        Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) ≤
      ∑ α : (n - r).Partition, ∑ β : r.Partition,
        Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) *
        Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β)) := by
  have hnn : (0 : ℤ) ≤ (spechtKroneckerCoeff μ ν (Nat.Partition.twoRow n r hr) : ℤ) :=
    Int.natCast_nonneg _
  rw [intCast_spechtKroneckerCoeff_twoRow hr1 hr μ ν, sub_nonneg] at hnn; exact_mod_cast hnn

/-- **General two-row Kronecker formula (in $\mathbb{N}$)**: valid without truncation because the
first sum dominates the second (`sum_lrTableau_mul_le_of_twoRow`). -/
theorem spechtKroneckerCoeff_twoRow {n r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n)
    (μ ν : n.Partition) :
    spechtKroneckerCoeff μ ν (Nat.Partition.twoRow n r hr) =
      (∑ α : (n - r).Partition, ∑ β : r.Partition,
        Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) *
        Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β))) -
      (∑ α : (n - r + 1).Partition, ∑ β : (r - 1).Partition,
        Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β)) *
        Nat.card (LRTableau (ofPartition α) (ofPartition ν) (ofPartition β))) := by
  zify [sum_lrTableau_mul_le_of_twoRow hr1 hr μ ν]
  simpa only [Nat.cast_sum, Nat.cast_mul] using intCast_spechtKroneckerCoeff_twoRow hr1 hr μ ν

/-! ### Part 3: Vallejo--Macdonald rectangular Kronecker formula and Sylvester unimodality -/

/-- Exact Littlewood--Richardson count for `YoungDiagram.rect a b`: $1$ if $\alpha$ fits in
the $a \times b$ box and $\beta = \alpha^\vee$, and $0$ otherwise. -/
theorem natCard_lrTableau_rectangle (α β : YoungDiagram) (a b : ℕ) :
    Nat.card (LRTableau α (YoungDiagram.rect a b) β) =
      if h : α.FitsInBox a b then
        if β = (YoungDiagram.BoxDiagram.dual ⟨α, h⟩).val then 1 else 0
      else 0 := by
  by_cases h : α.FitsInBox a b
  · rw [dite_eq_left h, ← PaperLib.YoungDiagram.boxTop_eq_rectangle a b]
    exact YoungDiagram.BoxDiagram.natCard_lrTableau_boxTop ⟨α, h⟩ β
  · rw [dite_eq_right h]
    have : IsEmpty (LRTableau α (YoungDiagram.rect a b) β) :=
      ⟨fun T ↦ h (PaperLib.YoungDiagram.fitsInBox_iff_le_rectangle.mpr T.val.le)⟩
    exact Nat.card_of_isEmpty

/-- `rectComplement` form of `natCard_lrTableau_rectangle`. -/
theorem natCard_lrTableau_rectangle_rectComplement (α β : YoungDiagram) (a b : ℕ) :
    Nat.card (LRTableau α (YoungDiagram.rect a b) β) =
      if h : α ≤ YoungDiagram.rect a b then
        if β = (YoungDiagram.rectComplement ⟨α, h⟩).val then 1 else 0
      else 0 := by
  rw [natCard_lrTableau_rectangle]
  by_cases h : α.FitsInBox a b
  · have hle : α ≤ YoungDiagram.rect a b :=
      PaperLib.YoungDiagram.fitsInBox_iff_le_rectangle.mp h
    rw [dite_eq_left h, dite_eq_left hle, PaperLib.YoungDiagram.coe_dual_eq_rectComplement ⟨α, h⟩]
  · have hnle : ¬ α ≤ YoungDiagram.rect a b :=
      fun hle ↦ h (PaperLib.YoungDiagram.fitsInBox_iff_le_rectangle.mpr hle)
    rw [dite_eq_right h, dite_eq_right hnle]

/-- Sum of squared rectangular Littlewood--Richardson coefficients:
$\sum_{\alpha \vdash p} \sum_{\beta \vdash q} (c^{(b^a)}_{\alpha \beta})^2 = p_p(a, b)$
whenever $p + q = a b$. -/
theorem sum_natCard_lrTableau_rectangle_sq (a b p q : ℕ) (hpq : p + q = a * b) :
    ∑ α : p.Partition, ∑ β : q.Partition,
        Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) *
        Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) =
      PaperLib.YoungDiagram.boxPartitionCount p a b := by
  have hinner (α : p.Partition) :
      ∑ β : q.Partition,
          Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) *
          Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) =
        if (ofPartition α).FitsInBox a b then 1 else 0 := by
    by_cases h : (ofPartition α).FitsInBox a b
    · rw [ite_eq_left h]; let x : YoungDiagram.BoxDiagram a b := ⟨ofPartition α, h⟩
      have hcard : (YoungDiagram.BoxDiagram.dual x).val.card = q := by
        have := YoungDiagram.BoxDiagram.card_add_card_dual x
        have : x.val.card = p := YoungDiagram.card_ofPartition α; omega
      let β₀ : q.Partition := (YoungDiagram.BoxDiagram.dual x).val.toPartition hcard
      have hβ₀ : ofPartition β₀ = (YoungDiagram.BoxDiagram.dual x).val :=
        YoungDiagram.ofPartition_toPartition hcard
      rw [Finset.sum_eq_single β₀ (fun β _ hne ↦ by
          rw [natCard_lrTableau_rectangle, dite_eq_left h,
            ite_eq_right fun heq ↦ hne (YoungDiagram.ofPartition_injective (heq.trans hβ₀.symm)),
            mul_zero]) (fun hm ↦ absurd (Finset.mem_univ β₀) hm),
        natCard_lrTableau_rectangle, dite_eq_left h, hβ₀, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [natCard_lrTableau_rectangle, dite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl fun α _ ↦ hinner α, ← Finset.card_filter,
    PaperLib.YoungDiagram.boxPartitionCount_def]
  refine Finset.card_bij (fun α hα ↦ ⟨ofPartition α, (Finset.mem_filter.mp hα).2⟩)
    (fun α _ ↦ PaperLib.YoungDiagram.mem_boxPartitionFinset_iff.mpr
      (YoungDiagram.card_ofPartition α))
    (fun _ _ _ _ heq ↦ YoungDiagram.ofPartition_injective (congrArg Subtype.val heq))
    (fun lam hlam ↦ ?_)
  have hc : lam.val.card = p := PaperLib.YoungDiagram.mem_boxPartitionFinset_iff.mp hlam
  exact ⟨lam.val.toPartition hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [YoungDiagram.ofPartition_toPartition]; exact lam.property⟩,
    Subtype.ext (YoungDiagram.ofPartition_toPartition hc)⟩

/-- Dual form of `sum_natCard_lrTableau_rectangle_sq`: the double sum equals $p_q(a, b)$. -/
theorem sum_natCard_lrTableau_rectangle_sq_right (a b p q : ℕ) (hpq : p + q = a * b) :
    ∑ α : p.Partition, ∑ β : q.Partition,
        Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) *
        Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) =
      PaperLib.YoungDiagram.boxPartitionCount q a b := by
  rw [sum_natCard_lrTableau_rectangle_sq a b p q hpq, show p = a * b - q by omega]
  exact PaperLib.YoungDiagram.boxPartitionCount_sub_mul q a b (by omega)

private theorem sum_intCast_lrTableau_rectangle_sq_right (a b p q : ℕ) (hpq : p + q = a * b) :
    ∑ α : p.Partition, ∑ β : q.Partition,
        (Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) : ℤ) *
        (Nat.card (LRTableau (ofPartition α) (YoungDiagram.rect a b) (ofPartition β)) : ℤ) =
      (PaperLib.YoungDiagram.boxPartitionCount q a b : ℤ) := by
  exact_mod_cast sum_natCard_lrTableau_rectangle_sq_right a b p q hpq

/-- Boundary case $r = 0$ of the rectangular Kronecker formula: $g_{(b^a), (b^a), (ab)} = 1$. -/
@[simp] theorem diagramKroneckerCoeff_rectangle_twoRow_zero (a b : ℕ) :
    diagramKroneckerCoeff (YoungDiagram.rect a b) (YoungDiagram.rect a b)
      (YoungDiagram.twoRowDiagram (a * b) 0) = 1 := by
  let rectPart := (YoungDiagram.rect a b).toPartition (YoungDiagram.card_rect a b)
  have hrect : ofPartition rectPart = YoungDiagram.rect a b :=
    YoungDiagram.ofPartition_toPartition (YoungDiagram.card_rect a b)
  have htriv : ofPartition (Nat.Partition.indiscrete (a * b)) =
      YoungDiagram.twoRowDiagram (a * b) 0 := by
    simpa only [Nat.Partition.twoRow_zero, Nat.sub_zero] using
      PaperLib.YoungDiagram.ofPartition_twoRow (a * b) 0 (Nat.zero_le (a * b))
  rw [← hrect, ← htriv, diagramKroneckerCoeff_ofPartition, spechtKroneckerCoeff_rotate_right,
    spechtKroneckerCoeff_indiscrete_left, ite_eq_left rfl]

/-- **Vallejo--Macdonald rectangular Kronecker formula**: for $1 \le r$ with $2 r \le a b$,
$g_{(b^a), (b^a), (a b - r, r)} = p_r(a, b) - p_{r - 1}(a, b)$ in $\mathbb{Z}$. -/
theorem diagramKroneckerCoeff_rectangle_twoRow {a b r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ a * b) :
    (diagramKroneckerCoeff (YoungDiagram.rect a b) (YoungDiagram.rect a b)
      (YoungDiagram.twoRowDiagram (a * b - r) r) : ℤ) =
      (PaperLib.YoungDiagram.boxPartitionCount r a b : ℤ) -
        (PaperLib.YoungDiagram.boxPartitionCount (r - 1) a b : ℤ) := by
  let rectPart := (YoungDiagram.rect a b).toPartition (YoungDiagram.card_rect a b)
  have hrect : ofPartition rectPart = YoungDiagram.rect a b :=
    YoungDiagram.ofPartition_toPartition (YoungDiagram.card_rect a b)
  rw [← hrect, ← PaperLib.YoungDiagram.ofPartition_twoRow (a * b) r hr,
    diagramKroneckerCoeff_ofPartition, intCast_spechtKroneckerCoeff_twoRow hr1 hr rectPart rectPart]
  simp_rw [hrect]
  rw [sum_intCast_lrTableau_rectangle_sq_right a b (a * b - r) r (by omega),
    sum_intCast_lrTableau_rectangle_sq_right a b (a * b - r + 1) (r - 1) (by omega)]

/-- **Sylvester's unimodality theorem (1878)**: $p_{r - 1}(a, b) \le p_r(a, b)$ for $1 \le r$
with $2 r \le a b$. -/
theorem boxPartitionCount_le_of_two_mul_le {a b r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ a * b) :
    PaperLib.YoungDiagram.boxPartitionCount (r - 1) a b ≤
      PaperLib.YoungDiagram.boxPartitionCount r a b := by
  have h := diagramKroneckerCoeff_rectangle_twoRow hr1 hr
  have : (0 : ℤ) ≤ (diagramKroneckerCoeff (YoungDiagram.rect a b)
      (YoungDiagram.rect a b) (YoungDiagram.twoRowDiagram (a * b - r) r) : ℤ) :=
    Int.natCast_nonneg _
  omega

/-- Lower-half monotonicity: if $r_1 \le r_2$ and $2 r_2 \le a b$, then
$p_{r_1}(a, b) \le p_{r_2}(a, b)$. -/
theorem boxPartitionCount_monotone_left {a b r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hr₂ : 2 * r₂ ≤ a * b) :
    PaperLib.YoungDiagram.boxPartitionCount r₁ a b ≤
      PaperLib.YoungDiagram.boxPartitionCount r₂ a b := by
  induction r₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact (ih (by omega)).trans (boxPartitionCount_le_of_two_mul_le (by omega) hr₂)

/-- Upper-half antitonicity: if $a b \le 2 r_1$ and $r_1 \le r_2$, then
$p_{r_2}(a, b) \le p_{r_1}(a, b)$. -/
theorem boxPartitionCount_antitone_right {a b r₁ r₂ : ℕ} (hr₁ : a * b ≤ 2 * r₁) (hle : r₁ ≤ r₂) :
    PaperLib.YoungDiagram.boxPartitionCount r₂ a b ≤
      PaperLib.YoungDiagram.boxPartitionCount r₁ a b := by
  by_cases h2 : r₂ ≤ a * b
  · rw [← PaperLib.YoungDiagram.boxPartitionCount_sub_mul r₂ a b h2,
      ← PaperLib.YoungDiagram.boxPartitionCount_sub_mul r₁ a b (hle.trans h2)]
    exact boxPartitionCount_monotone_left (by omega) (by omega)
  · rw [PaperLib.YoungDiagram.boxPartitionCount_eq_zero_of_lt (not_le.mp h2)]; exact Nat.zero_le _

/-- Every box-partition count $p_n(a, b)$ attains its maximum at $\lfloor a b / 2 \rfloor$. -/
theorem boxPartitionCount_le_half (n a b : ℕ) :
    PaperLib.YoungDiagram.boxPartitionCount n a b ≤
      PaperLib.YoungDiagram.boxPartitionCount (a * b / 2) a b := by
  rcases le_or_gt (2 * n) (a * b) with _ | _
  · exact boxPartitionCount_monotone_left (by omega) (by omega)
  · by_cases hn : n ≤ a * b
    · rw [← PaperLib.YoungDiagram.boxPartitionCount_sub_mul n a b hn]
      exact boxPartitionCount_monotone_left (by omega) (by omega)
    · rw [PaperLib.YoungDiagram.boxPartitionCount_eq_zero_of_lt (not_le.mp hn)]; exact Nat.zero_le _

/-- **Sylvester's unimodality for Gaussian $q$-binomial polynomials**:
$[X^{r - 1}] \binom{a + b}{a}_X \le [X^r] \binom{a + b}{a}_X$ for $1 \le r$, $2 r \le a b$. -/
theorem coeff_polyQBinom_le_of_two_mul_le {a b r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ a * b) :
    (QAnalogue.polyQBinom ℤ (a + b) a).coeff (r - 1) ≤
      (QAnalogue.polyQBinom ℤ (a + b) a).coeff r := by
  rw [PaperLib.YoungDiagram.coeff_polyQBinom, PaperLib.YoungDiagram.coeff_polyQBinom]
  exact_mod_cast boxPartitionCount_le_of_two_mul_le hr1 hr

/-- Consecutive coefficient differences of `QAnalogue.polyQBinom ℤ (a + b) a` equal rectangular
Kronecker coefficients. -/
theorem coeff_polyQBinom_sub_eq_diagramKroneckerCoeff {a b r : ℕ} (hr1 : 1 ≤ r)
    (hr : 2 * r ≤ a * b) :
    (QAnalogue.polyQBinom ℤ (a + b) a).coeff r -
        (QAnalogue.polyQBinom ℤ (a + b) a).coeff (r - 1) =
      (diagramKroneckerCoeff (YoungDiagram.rect a b) (YoungDiagram.rect a b)
        (YoungDiagram.twoRowDiagram (a * b - r) r) : ℤ) := by
  rw [PaperLib.YoungDiagram.coeff_polyQBinom, PaperLib.YoungDiagram.coeff_polyQBinom,
    diagramKroneckerCoeff_rectangle_twoRow hr1 hr]

/-- **Vallejo--Macdonald rectangular Kronecker formula (in $\mathbb{N}$)** without truncation for
$2 r \le a b$. -/
theorem diagramKroneckerCoeff_rectangle_twoRow_nat {a b r : ℕ} (hr : 2 * r ≤ a * b) :
    diagramKroneckerCoeff (YoungDiagram.rect a b) (YoungDiagram.rect a b)
      (YoungDiagram.twoRowDiagram (a * b - r) r) =
      if r = 0 then 1
      else PaperLib.YoungDiagram.boxPartitionCount r a b -
        PaperLib.YoungDiagram.boxPartitionCount (r - 1) a b := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · rw [ite_eq_right hrpos.ne']
    have := diagramKroneckerCoeff_rectangle_twoRow hrpos hr
    have := boxPartitionCount_le_of_two_mul_le hrpos hr; omega

/-- **Transposed-rectangle invariance**: $g_{(a^b), (a^b), \mu} = g_{(b^a), (b^a), \mu}$. -/
theorem diagramKroneckerCoeff_rectangle_comm (a b : ℕ) (μ : YoungDiagram) :
    diagramKroneckerCoeff (YoungDiagram.rect b a) (YoungDiagram.rect b a) μ =
      diagramKroneckerCoeff (YoungDiagram.rect a b) (YoungDiagram.rect a b) μ := by
  rw [← YoungDiagram.transpose_rect a b, diagramKroneckerCoeff_transpose_left_mid]

end PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Part 4: Concrete rectangular Kronecker and box-partition witnesses -/

namespace PaperLib.YoungDiagram
/-- Concrete box-partition count $p_4(3, 4) = 4$. -/
theorem boxPartitionCount_four_three_four : boxPartitionCount 4 3 4 = 4 := by
  rw [boxPartitionCount_succ_succ_right 4 2 3, ite_eq_left (by omega : 3 ≤ 4),
    boxPartitionCount_two_left_of_le (by omega : 4 ≤ 4), show 4 - 3 = 1 by rfl,
    boxPartitionCount_succ_succ_right 1 2 2, ite_eq_right (by omega : ¬ 3 ≤ 1),
    boxPartitionCount_two_left_of_le (by omega : 1 ≤ 3)]

/-- Concrete box-partition count $p_5(3, 4) = 4$. -/
theorem boxPartitionCount_five_three_four : boxPartitionCount 5 3 4 = 4 := by
  rw [boxPartitionCount_succ_succ_right 5 2 3, ite_eq_left (by omega : 3 ≤ 5),
    boxPartitionCount_two_left, show 5 - 3 = 2 by rfl,
    boxPartitionCount_succ_succ_right 2 2 2, ite_eq_right (by omega : ¬ 3 ≤ 2),
    boxPartitionCount_two_left_of_le (by omega : 2 ≤ 3)]

/-- Concrete box-partition count $p_6(3, 4) = 5$. -/
theorem boxPartitionCount_six_three_four : boxPartitionCount 6 3 4 = 5 := by
  rw [boxPartitionCount_succ_succ_right 6 2 3, ite_eq_left (by omega : 3 ≤ 6),
    boxPartitionCount_two_left, show 6 - 3 = 3 by rfl,
    boxPartitionCount_succ_succ_right 3 2 2, ite_eq_left (by omega : 3 ≤ 3),
    boxPartitionCount_two_left_of_le (by omega : 3 ≤ 3), show 3 - 3 = 0 by rfl,
    boxPartitionCount_zero]

/-- Concrete box-partition count $p_1(3, 2) = 1$. -/
theorem boxPartitionCount_one_three_two : boxPartitionCount 1 3 2 = 1 := by
  rw [boxPartitionCount_comm, boxPartitionCount_two_left_of_le (by omega : 1 ≤ 3)]

/-- Concrete box-partition count $p_2(3, 2) = 2$. -/
theorem boxPartitionCount_two_three_two : boxPartitionCount 2 3 2 = 2 := by
  rw [boxPartitionCount_comm, boxPartitionCount_two_left_of_le (by omega : 2 ≤ 3)]

/-- Concrete vanishing box-partition count beyond the box size: $p_7(3, 2) = 0$. -/
theorem boxPartitionCount_seven_three_two : boxPartitionCount 7 3 2 = 0 :=
  boxPartitionCount_eq_zero_of_lt (by omega)
end PaperLib.YoungDiagram

namespace PaperLib.RepresentationTheory.SymmetricGroup

open TauCeti PaperLib.YoungDiagram

/-- Exact vanishing witness: $g_{(4, 4, 4), (4, 4, 4), (7, 5)} = p_5(3, 4) - p_4(3, 4) = 0$. -/
theorem diagramKroneckerCoeff_rectangle_three_four_seven_five :
    diagramKroneckerCoeff (YoungDiagram.rect 3 4) (YoungDiagram.rect 3 4)
      (YoungDiagram.twoRowDiagram 7 5) = 0 := by
  have h := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 3) (b := 4) (r := 5) (by omega)
  norm_num [PaperLib.YoungDiagram.boxPartitionCount_five_three_four,
    PaperLib.YoungDiagram.boxPartitionCount_four_three_four] at h; exact h

/-- Positive witness: $g_{(4, 4, 4), (4, 4, 4), (6, 6)} = p_6(3, 4) - p_5(3, 4) = 1$. -/
theorem diagramKroneckerCoeff_rectangle_three_four_six_six :
    diagramKroneckerCoeff (YoungDiagram.rect 3 4) (YoungDiagram.rect 3 4)
      (YoungDiagram.twoRowDiagram 6 6) = 1 := by
  have h := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 3) (b := 4) (r := 6) (by omega)
  norm_num [PaperLib.YoungDiagram.boxPartitionCount_six_three_four,
    PaperLib.YoungDiagram.boxPartitionCount_five_three_four] at h; exact h

/-- Positive witness: $g_{(2, 2, 2), (2, 2, 2), (4, 2)} = p_2(3, 2) - p_1(3, 2) = 1$. -/
theorem diagramKroneckerCoeff_rectangle_three_two_four_two :
    diagramKroneckerCoeff (YoungDiagram.rect 3 2) (YoungDiagram.rect 3 2)
      (YoungDiagram.twoRowDiagram 4 2) = 1 := by
  have h := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 3) (b := 2) (r := 2) (by omega)
  norm_num [PaperLib.YoungDiagram.boxPartitionCount_two_three_two,
    PaperLib.YoungDiagram.boxPartitionCount_one_three_two] at h; exact h

/-- Transposed positive witness: $g_{(3, 3), (3, 3), (4, 2)} = 1$. -/
theorem diagramKroneckerCoeff_rectangle_two_three_four_two :
    diagramKroneckerCoeff (YoungDiagram.rect 2 3) (YoungDiagram.rect 2 3)
      (YoungDiagram.twoRowDiagram 4 2) = 1 := by
  rw [diagramKroneckerCoeff_rectangle_comm, diagramKroneckerCoeff_rectangle_three_two_four_two]
end PaperLib.RepresentationTheory.SymmetricGroup
