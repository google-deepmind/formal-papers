module

public import Mathlib.Data.Set.PowersetCard
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.LinearAlgebra.Basis.Flag

import TauCeti.Data.Fin.StrictMono

/-!
# Box Diagrams, Rectangular Complement Tableaux, and Grassmannian Schubert Cells

Young diagrams inside a `k × m` rectangle, complementary duality, jump-pivot bijections onto
`k`-element subsets of `Fin (k + m)`, uniqueness of Littlewood–Richardson tableaux of rectangular
complement skew shape `□_{k, m} / λ`, and the reduced-echelon Grassmannian Schubert cell paving
over an arbitrary division ring.

## Main declarations

- `YoungDiagram.FitsInBox`, `YoungDiagram.BoxDiagram`, `YoungDiagram.BoxDiagram.dual`,
  `YoungDiagram.BoxDiagram.boxTop`, `YoungDiagram.BoxDiagram.pivotEmb`,
  `YoungDiagram.BoxDiagram.pivotFinset`, `YoungDiagram.BoxDiagram.echelonFreeEntriesEquivFin`,
  `YoungDiagram.BoxDiagram.equivPowersetCard`, `YoungDiagram.BoxDiagram.card_boxDiagram`.
- `YoungDiagram.BoxDiagram.rectComplementTableau`,
  `YoungDiagram.BoxDiagram.lrTableau_boxTop_eq_rectComplementTableau`,
  `YoungDiagram.BoxDiagram.nonempty_lrTableau_boxTop_iff`,
  `YoungDiagram.BoxDiagram.natCard_lrTableau_boxTop`,
  `YoungDiagram.BoxDiagram.natCard_lrTableau_boxTop_dual`.
- `Module.Basis.grassmannianSchubertCell`, `Module.Basis.grassmannianSchubertCellEquivFun`,
  `Module.Basis.pairwiseDisjoint_grassmannianSchubertCell`,
  `Module.Basis.grassmannian_eq_iUnion_schubertCell`,
  `Module.Basis.exists_mem_and_notMem_grassmannianSchubertCell`.

## References

* Faqruddin Ali Azam, Edward Richmond, *On the generating function for intervals in Young's
  lattice*, arXiv:2107.09149 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

/-- Constructive decidable equality on `YoungDiagram` via extensionality of finite cell sets. -/
instance instDecidableEq : DecidableEq YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells = ν.cells) YoungDiagram.ext_iff.symm

/-- Constructive decidability of `YoungDiagram.InterlacedBy` by checking rows up to
`max (μ.colLen 0) (ν.colLen 0)`. -/
instance instDecidableInterlacedBy (μ ν : YoungDiagram) : Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff (∀ i < max (μ.colLen 0) (ν.colLen 0),
      μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i) <| by
    rw [interlacedBy_iff]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
    by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
    · exact h i hi
    · rw [not_lt, max_le_iff] at hi
      rw [rowLen_eq_zero_iff.mpr (hi.1.trans (Nat.le_succ i)),
        rowLen_eq_zero_iff.mpr hi.2, rowLen_eq_zero_iff.mpr hi.1]
      exact ⟨le_rfl, le_rfl⟩

/-! ### Box diagrams, complementary duality, and jump pivots -/

/-- A Young diagram fits inside the `k × m` rectangle if it has at most `k` rows
(`lam.colLen 0 ≤ k`) and at most `m` columns (`lam.rowLen 0 ≤ m`). -/
def FitsInBox (k m : ℕ) (lam : YoungDiagram) : Prop :=
  lam.colLen 0 ≤ k ∧ lam.rowLen 0 ≤ m

/-- Unfolds `YoungDiagram.FitsInBox`. -/
theorem fitsInBox_def (k m : ℕ) (lam : YoungDiagram) :
    lam.FitsInBox k m = (lam.colLen 0 ≤ k ∧ lam.rowLen 0 ≤ m) := (rfl)

/-- Characterization of `YoungDiagram.FitsInBox`: at most `k` rows and at most `m` columns. -/
@[simp, grind =] theorem fitsInBox_iff {k m : ℕ} {lam : YoungDiagram} :
    lam.FitsInBox k m ↔ lam.colLen 0 ≤ k ∧ lam.rowLen 0 ≤ m := Iff.rfl

/-- The empty Young diagram fits inside every `k × m` rectangle. -/
theorem fitsInBox_bot (k m : ℕ) : (⊥ : YoungDiagram).FitsInBox k m := by simp

/-- Positive non-vacuity witness for `YoungDiagram.FitsInBox` on `YoungDiagram`. -/
theorem exists_fitsInBox (k m : ℕ) : ∃ lam : YoungDiagram, lam.FitsInBox k m := ⟨⊥, by simp⟩

/-- Negative non-vacuity witness for `YoungDiagram.FitsInBox` on `YoungDiagram`. -/
theorem exists_not_fitsInBox (k m : ℕ) : ∃ lam : YoungDiagram, ¬ lam.FitsInBox k m := by
  refine ⟨ofRowLensFin (fun _ : Fin (k + 1) ↦ m + 1) antitone_const, ?_⟩
  rintro ⟨-, hrow⟩
  have h0 := rowLen_ofRowLensFin (fun _ : Fin (k + 1) ↦ m + 1) antitone_const ⟨0, Nat.succ_pos k⟩
  simp only at h0; omega

/-- The subtype `ℬ(k, m)` of Young diagrams fitting inside the `k × m` rectangle. -/
abbrev BoxDiagram (k m : ℕ) : Type := {lam : YoungDiagram // lam.FitsInBox k m}

namespace BoxDiagram

/-- A diagram in `BoxDiagram k m` has at most `k` rows. -/
theorem colLen_zero_le {k m : ℕ} (lam : BoxDiagram k m) : lam.val.colLen 0 ≤ k := lam.property.1

/-- Every row of a diagram in `BoxDiagram k m` has length at most `m`. -/
theorem rowLen_le {k m : ℕ} (lam : BoxDiagram k m) (i : ℕ) : lam.val.rowLen i ≤ m :=
  (lam.val.rowLen_anti 0 i (Nat.zero_le i)).trans lam.property.2

/-- Every column of a diagram in `BoxDiagram k m` has length at most `k`. -/
theorem colLen_le {k m : ℕ} (lam : BoxDiagram k m) (j : ℕ) : lam.val.colLen j ≤ k :=
  (lam.val.colLen_anti 0 j (Nat.zero_le j)).trans lam.property.1

/-- The sequence `i ↦ m - lam.1.rowLen (k - 1 - i)` on `Fin k` is antitone. -/
theorem antitone_dualRowLen {k m : ℕ} (lam : BoxDiagram k m) :
    Antitone (fun i : Fin k ↦ m - lam.val.rowLen (k - 1 - i.val)) := fun i j hij ↦ by
  have hij' : i.val ≤ j.val := hij
  exact Nat.sub_le_sub_left (lam.val.rowLen_anti (k - 1 - j.val) (k - 1 - i.val) (by omega)) m

/-- The complementary dual diagram `λ^∨ ∈ ℬ(k, m)` with row lengths
`m - lam.1.rowLen (k - 1 - i)` for `0 ≤ i < k` and `0` for `i ≥ k`. -/
def dual {k m : ℕ} (lam : BoxDiagram k m) : BoxDiagram k m :=
  ⟨ofRowLensFin (fun i : Fin k ↦ m - lam.val.rowLen (k - 1 - i.val)) (antitone_dualRowLen lam),
   ⟨colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
      · have h0 := rowLen_ofRowLensFin _ (antitone_dualRowLen lam) ⟨0, hk⟩
        simp only at h0; omega⟩⟩

/-- Unfolds `YoungDiagram.BoxDiagram.dual`. -/
theorem dual_def {k m : ℕ} (lam : BoxDiagram k m) :
    lam.dual.val = ofRowLensFin (fun i : Fin k ↦ m - lam.val.rowLen (k - 1 - i.val))
      (antitone_dualRowLen lam) := (rfl)

/-- For `i < k`, the `i`-th row length of `lam.dual` equals `m - lam.1.rowLen (k - 1 - i)`. -/
@[simp, grind =] theorem rowLen_dual_of_lt {k m : ℕ} (lam : BoxDiagram k m) {i : ℕ} (hi : i < k) :
    lam.dual.val.rowLen i = m - lam.val.rowLen (k - 1 - i) := by
  simpa [dual_def] using rowLen_ofRowLensFin _ (antitone_dualRowLen lam) ⟨i, hi⟩

/-- For `k ≤ i`, the `i`-th row length of `lam.dual` vanishes. -/
@[simp, grind =] theorem rowLen_dual_of_le {k m : ℕ} (lam : BoxDiagram k m) {i : ℕ} (hi : k ≤ i) :
    lam.dual.val.rowLen i = 0 := by
  rw [dual_def]; exact rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Complementary duality `λ ↦ λ^∨` on `BoxDiagram k m` is an involution. -/
@[simp] theorem dual_dual {k m : ℕ} (lam : BoxDiagram k m) : lam.dual.dual = lam := by
  refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < k
  · have hi' : k - 1 - i < k := by omega
    have hle := lam.rowLen_le i
    rw [rowLen_dual_of_lt _ hi, rowLen_dual_of_lt _ hi']
    have hsub : k - 1 - (k - 1 - i) = i := by omega
    rw [hsub]; omega
  · rw [rowLen_dual_of_le _ (not_lt.mp hi),
      rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (not_lt.mp hi))]

/-- Complementary duality `YoungDiagram.BoxDiagram.dual` is injective. -/
theorem dual_injective {k m : ℕ} : Function.Injective (dual (k := k) (m := m)) :=
  Function.Involutive.injective dual_dual

/-- For every `λ ∈ ℬ(k, m)`, the sizes of `λ` and `λ^∨` sum to `k * m`. -/
theorem card_add_card_dual {k m : ℕ} (lam : BoxDiagram k m) :
    lam.val.card + lam.dual.val.card = k * m := by
  rw [card_eq_sum_range_rowLen lam.val lam.colLen_zero_le, dual_def, card_ofRowLensFin,
    Fin.sum_univ_eq_sum_range (fun i ↦ m - lam.val.rowLen (k - 1 - i)) k,
    ← Finset.sum_range_reflect (fun i ↦ lam.val.rowLen i) k, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ Finset.range k,
      lam.val.rowLen (k - 1 - i) + (m - lam.val.rowLen (k - 1 - i)) = m := fun i _ ↦ by
    have hle := lam.rowLen_le (k - 1 - i); omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The full rectangular Young diagram `□_{k, m} ∈ ℬ(k, m)` with `k` rows of length `m`. -/
def boxTop (k m : ℕ) : BoxDiagram k m :=
  ⟨ofRowLensFin (fun _ : Fin k ↦ m) antitone_const,
   ⟨colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
      · simpa using (rowLen_ofRowLensFin (fun _ : Fin k ↦ m) antitone_const ⟨0, hk⟩).le⟩⟩

/-- Unfolds `YoungDiagram.BoxDiagram.boxTop`. -/
theorem boxTop_def (k m : ℕ) :
    (boxTop k m).val = ofRowLensFin (fun _ : Fin k ↦ m) antitone_const := (rfl)

/-- The `i`-th row length of `boxTop k m` is `m` for `i < k` and `0` otherwise. -/
@[simp, grind =] theorem rowLen_boxTop {k m : ℕ} (i : ℕ) :
    (boxTop k m).val.rowLen i = if i < k then m else 0 := by
  rw [boxTop_def]
  split_ifs with hi
  · exact rowLen_ofRowLensFin (fun _ : Fin k ↦ m) antitone_const ⟨i, hi⟩
  · exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)

/-- A cell `(i, j)` lies in `boxTop k m` iff `i < k` and `j < m`. -/
@[simp] theorem mem_boxTop_iff {k m i j : ℕ} : (i, j) ∈ (boxTop k m).val ↔ i < k ∧ j < m := by
  rw [mem_iff_lt_rowLen, rowLen_boxTop]; split_ifs with hi <;> omega

/-- The full `k × m` rectangle `boxTop k m` has cardinality `k * m`. -/
@[simp] theorem card_boxTop (k m : ℕ) : (boxTop k m).val.card = k * m := by
  rw [boxTop_def, card_ofRowLensFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Every diagram in `BoxDiagram k m` is contained in `boxTop k m`. -/
theorem le_boxTop {k m : ℕ} (lam : BoxDiagram k m) : lam.val ≤ (boxTop k m).val := by
  refine le_of_forall_rowLen_le fun i ↦ ?_
  rw [rowLen_boxTop]
  split_ifs with hi
  · exact lam.rowLen_le i
  · rw [rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (not_lt.mp hi))]

/-- The strictly increasing pivot map `p_λ : Fin k ↪o Fin (k + m)` sending
`i ↦ m + i - lam.1.rowLen i`. -/
def pivotEmb {k m : ℕ} (lam : BoxDiagram k m) : Fin k ↪o Fin (k + m) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨m + i.val - lam.val.rowLen i.val, by
      have hi := i.isLt; have hle := lam.rowLen_le i.val; omega⟩)
    (fun i j hij ↦ by
      rw [Fin.lt_def] at hij ⊢; simp only
      have hle₁ := lam.rowLen_le i.val; have hle₂ := lam.rowLen_le j.val
      have hanti := lam.val.rowLen_anti i.val j.val hij.le; omega)

/-- Explicit natural-number value `m + i - λ_i` of the pivot embedding `pivotEmb`. -/
@[simp, grind =] theorem coe_pivotEmb_apply {k m : ℕ} (lam : BoxDiagram k m) (i : Fin k) :
    (lam.pivotEmb i : ℕ) = m + i.val - lam.val.rowLen i.val := (rfl)

/-- The `k`-element Finset `{p_λ(0), …, p_λ(k - 1)} ⊆ Fin (k + m)` of jump pivots of `λ`. -/
def pivotFinset {k m : ℕ} (lam : BoxDiagram k m) : Finset (Fin (k + m)) :=
  Finset.univ.map lam.pivotEmb.toEmbedding

/-- Unfolds `YoungDiagram.BoxDiagram.pivotFinset`. -/
theorem pivotFinset_def {k m : ℕ} (lam : BoxDiagram k m) :
    lam.pivotFinset = Finset.univ.map lam.pivotEmb.toEmbedding := (rfl)

/-- The jump pivot finset `lam.pivotFinset` has cardinality `k`. -/
@[simp] theorem card_pivotFinset {k m : ℕ} (lam : BoxDiagram k m) :
    lam.pivotFinset.card = k := by simp [pivotFinset]

/-- Membership characterization for `lam.pivotFinset` as the range of `lam.pivotEmb`. -/
@[simp, grind =] theorem mem_pivotFinset_iff {k m : ℕ} {lam : BoxDiagram k m} {x : Fin (k + m)} :
    x ∈ lam.pivotFinset ↔ ∃ i : Fin k, lam.pivotEmb i = x := by simp [pivotFinset]

/-- Expresses `lam.pivotFinset` as `Finset.univ.image lam.pivotEmb`. -/
theorem pivotFinset_eq_image {k m : ℕ} (lam : BoxDiagram k m) :
    lam.pivotFinset = Finset.univ.image lam.pivotEmb := by
  rw [pivotFinset, Finset.map_eq_image]; rfl

/-- The number of free reduced-echelon entries for `lam.pivotFinset` is `k * m - |λ|`. -/
@[simp] theorem card_echelonFreeEntries_pivotFinset {k m : ℕ} (lam : BoxDiagram k m) :
    lam.pivotFinset.echelonFreeEntries.card = k * m - lam.val.card := by
  rw [pivotFinset_eq_image, lam.pivotEmb.strictMono.card_echelonFreeEntries_image,
    card_eq_sum_range_rowLen lam.val lam.colLen_zero_le,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ lam.val.rowLen i) k]
  have hsum : ∑ i : Fin k, ((lam.pivotEmb i : ℕ) - i.val) + ∑ i : Fin k, lam.val.rowLen i.val =
      k * m := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ((lam.pivotEmb i : ℕ) - i.val) + lam.val.rowLen i.val = m := fun i _ ↦ by
      rw [coe_pivotEmb_apply]; have hle := lam.rowLen_le i.val; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  omega

/-- Canonical lexicographic enumeration `lam.pivotFinset.echelonFreeEntries ≃ Fin (k * m - |λ|)`
ordering free reduced-echelon positions `(s, j)` lexicographically on
`Fin (k + m) × Fin (k + m)`. -/
def echelonFreeEntriesEquivFin {k m : ℕ} (lam : BoxDiagram k m) :
    lam.pivotFinset.echelonFreeEntries ≃ Fin (k * m - lam.val.card) :=
  (Equiv.subtypeEquiv toLex fun _ ↦ (Finset.mem_map' toLex.toEmbedding).symm).trans
    ((lam.pivotFinset.echelonFreeEntries.map toLex.toEmbedding).orderIsoOfFin
      ((Finset.card_map _).trans lam.card_echelonFreeEntries_pivotFinset)).toEquiv.symm

/-- Unfolds `YoungDiagram.BoxDiagram.echelonFreeEntriesEquivFin`. -/
theorem echelonFreeEntriesEquivFin_def {k m : ℕ} (lam : BoxDiagram k m) :
    lam.echelonFreeEntriesEquivFin =
      (Equiv.subtypeEquiv toLex fun _ ↦ (Finset.mem_map' toLex.toEmbedding).symm).trans
        ((lam.pivotFinset.echelonFreeEntries.map toLex.toEmbedding).orderIsoOfFin
          ((Finset.card_map _).trans lam.card_echelonFreeEntries_pivotFinset)).toEquiv.symm :=
  (rfl)

/-- `echelonFreeEntriesEquivFin` preserves and reflects the lexicographic `≤` order. -/
@[simp]
theorem echelonFreeEntriesEquivFin_le_iff {k m : ℕ} (lam : BoxDiagram k m)
    (x y : lam.pivotFinset.echelonFreeEntries) :
    lam.echelonFreeEntriesEquivFin x ≤ lam.echelonFreeEntriesEquivFin y ↔
      toLex x.val ≤ toLex y.val :=
  ((lam.pivotFinset.echelonFreeEntries.map toLex.toEmbedding).orderIsoOfFin
    ((Finset.card_map _).trans lam.card_echelonFreeEntries_pivotFinset)).symm.le_iff_le

/-- `echelonFreeEntriesEquivFin` preserves and reflects the lexicographic `<` order. -/
@[simp]
theorem echelonFreeEntriesEquivFin_lt_iff {k m : ℕ} (lam : BoxDiagram k m)
    (x y : lam.pivotFinset.echelonFreeEntries) :
    lam.echelonFreeEntriesEquivFin x < lam.echelonFreeEntriesEquivFin y ↔
      toLex x.val < toLex y.val :=
  ((lam.pivotFinset.echelonFreeEntries.map toLex.toEmbedding).orderIsoOfFin
    ((Finset.card_map _).trans lam.card_echelonFreeEntries_pivotFinset)).symm.lt_iff_lt

/-- Explicit index formula for `YoungDiagram.BoxDiagram.echelonFreeEntriesEquivFin`. -/
theorem val_echelonFreeEntriesEquivFin_apply {k m : ℕ} (lam : BoxDiagram k m)
    (x : lam.pivotFinset.echelonFreeEntries) :
    (lam.echelonFreeEntriesEquivFin x : ℕ) =
      (lam.pivotFinset.echelonFreeEntries.map toLex.toEmbedding).sort.idxOf (toLex x.val) := (rfl)

/-- Explicit order-embedding formula for `(lam.echelonFreeEntriesEquivFin).symm`. -/
theorem coe_echelonFreeEntriesEquivFin_symm_apply {k m : ℕ} (lam : BoxDiagram k m)
    (i : Fin (k * m - lam.val.card)) :
    (lam.echelonFreeEntriesEquivFin.symm i : Fin (k + m) × Fin (k + m)) =
      ofLex ((lam.pivotFinset.echelonFreeEntries.map toLex.toEmbedding).orderEmbOfFin
        ((Finset.card_map _).trans lam.card_echelonFreeEntries_pivotFinset) i) := (rfl)

private def ofPivotOrderEmb {k m : ℕ} (p : Fin k ↪o Fin (k + m)) : BoxDiagram k m :=
  ⟨ofRowLensFin (fun i : Fin k ↦ k + m - k + i.val - (p i).val) p.strictMono.antitone_sub_sub,
   ⟨colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
      · have h0 := rowLen_ofRowLensFin _ p.strictMono.antitone_sub_sub ⟨0, hk⟩
        simp only at h0; omega⟩⟩

private theorem rowLen_ofPivotOrderEmb_of_lt {k m : ℕ} (p : Fin k ↪o Fin (k + m)) {i : ℕ}
    (hi : i < k) : (ofPivotOrderEmb p).val.rowLen i = m + i - (p ⟨i, hi⟩).val := by
  have h := rowLen_ofRowLensFin
    (fun j : Fin k ↦ k + m - k + j.val - (p j).val) p.strictMono.antitone_sub_sub ⟨i, hi⟩
  change (ofPivotOrderEmb p).val.rowLen i = k + m - k + i - (p ⟨i, hi⟩).val at h
  rw [h, Nat.add_sub_cancel_left]

private theorem rowLen_ofPivotOrderEmb_of_le {k m : ℕ} (p : Fin k ↪o Fin (k + m)) {i : ℕ}
    (hi : k ≤ i) : (ofPivotOrderEmb p).val.rowLen i = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- The bijection `λ ↦ {p_λ(0), …, p_λ(k - 1)}` from `BoxDiagram k m` onto the `k`-element
subsets `Set.powersetCard (Fin (k + m)) k`. -/
def equivPowersetCard (k m : ℕ) :
    BoxDiagram k m ≃ Set.powersetCard (Fin (k + m)) k where
  toFun lam := ⟨lam.pivotFinset, Set.powersetCard.mem_iff.mpr lam.card_pivotFinset⟩
  invFun S := ofPivotOrderEmb (S.val.orderEmbOfFin (Set.powersetCard.mem_iff.mp S.property))
  left_inv lam := by
    have hp : lam.pivotFinset.orderEmbOfFin lam.card_pivotFinset = lam.pivotEmb :=
      (Finset.orderEmbOfFin_unique' lam.card_pivotFinset
        fun i ↦ mem_pivotFinset_iff.mpr ⟨i, rfl⟩).symm
    refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
    by_cases hi : i < k
    · rw [rowLen_ofPivotOrderEmb_of_lt _ hi, hp, coe_pivotEmb_apply]
      change m + i - (m + i - lam.val.rowLen i) = lam.val.rowLen i
      have hle := lam.rowLen_le i; omega
    · rw [rowLen_ofPivotOrderEmb_of_le _ (not_lt.mp hi),
        rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (not_lt.mp hi))]
  right_inv S := by
    let p : Fin k ↪o Fin (k + m) := S.val.orderEmbOfFin (Set.powersetCard.mem_iff.mp S.property)
    refine Subtype.ext ?_
    change pivotFinset (ofPivotOrderEmb p) = S.val
    rw [pivotFinset_eq_image,
      ← Finset.image_orderEmbOfFin_univ S.val (Set.powersetCard.mem_iff.mp S.property)]
    congr 1; funext i; apply Fin.ext
    rw [coe_pivotEmb_apply, rowLen_ofPivotOrderEmb_of_lt p i.isLt]
    change m + i.val - (m + i.val - (p i).val) = (p i).val
    have hi : i.val < k := i.isLt
    let j : Fin k := ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hi) Nat.one_pos⟩
    have hp' : StrictMono (fun x : Fin k ↦ (p x).val) := Fin.val_strictMono.comp p.strictMono
    have h1 : (p i).val + ((k - 1) - i.val) ≤ (p j).val :=
      hp'.add_sub_le_nat (Fin.le_def.mpr (Nat.le_sub_one_of_lt hi) : i ≤ j)
    have hlt : (p j).val < k + m := (p j).isLt
    omega

/-- The underlying finset of `equivPowersetCard k m lam` is `lam.pivotFinset`. -/
@[simp] theorem coe_equivPowersetCard_apply {k m : ℕ} (lam : BoxDiagram k m) :
    ((equivPowersetCard k m lam : Set.powersetCard (Fin (k + m)) k) : Finset (Fin (k + m))) =
      lam.pivotFinset := (rfl)

/-- The pivot finset of `(equivPowersetCard k m).symm S` recovers `S.1`. -/
@[simp] theorem pivotFinset_equivPowersetCard_symm {k m : ℕ}
    (S : Set.powersetCard (Fin (k + m)) k) :
    ((equivPowersetCard k m).symm S).pivotFinset = S.val := by
  simpa only [coe_equivPowersetCard_apply] using
    congrArg Subtype.val ((equivPowersetCard k m).apply_symm_apply S)

/-- For `i < k`, the `i`-th row length of `(equivPowersetCard k m).symm S` equals
`m + i - p_S(i)`. -/
@[simp, grind =] theorem rowLen_equivPowersetCard_symm_of_lt {k m : ℕ}
    (S : Set.powersetCard (Fin (k + m)) k) {i : ℕ} (hi : i < k) :
    ((equivPowersetCard k m).symm S).val.rowLen i =
      m + i - (S.val.orderEmbOfFin (Set.powersetCard.card_eq S) ⟨i, hi⟩ : ℕ) :=
  rowLen_ofPivotOrderEmb_of_lt _ hi

/-- For `k ≤ i`, the `i`-th row length of `(equivPowersetCard k m).symm S` vanishes. -/
@[simp, grind =] theorem rowLen_equivPowersetCard_symm_of_le {k m : ℕ}
    (S : Set.powersetCard (Fin (k + m)) k) {i : ℕ} (hi : k ≤ i) :
    ((equivPowersetCard k m).symm S).val.rowLen i = 0 :=
  rowLen_ofPivotOrderEmb_of_le _ hi

/-- The map `lam ↦ lam.pivotFinset` from `BoxDiagram k m` to finsets is injective. -/
theorem pivotFinset_injective {k m : ℕ} :
    Function.Injective (pivotFinset (k := k) (m := m)) := fun _ _ h ↦
  (equivPowersetCard k m).injective (Subtype.ext h)

/-- Finite-type instance on `BoxDiagram k m` transported along `equivPowersetCard`. -/
instance instFintype (k m : ℕ) : Fintype (BoxDiagram k m) :=
  Fintype.ofEquiv (Set.powersetCard (Fin (k + m)) k) (equivPowersetCard k m).symm

/-- The number of Young diagrams fitting inside the `k × m` rectangle is `(k + m).choose k`. -/
@[simp] theorem card_boxDiagram (k m : ℕ) : Fintype.card (BoxDiagram k m) = (k + m).choose k := by
  rw [Fintype.card_congr (equivPowersetCard k m), ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Rectangular complement tableau and uniqueness -/

private def rectComplementSkew {k m : ℕ} (lam : BoxDiagram k m) :
    TauCeti.SkewSemistandardYoungTableau lam.val (boxTop k m).val where
  entry r j := if (r, j) ∈ (boxTop k m).val ∧ (r, j) ∉ lam.val then r - lam.val.colLen j else 0
  le := lam.le_boxTop
  row_weak' {r j₁ j₂} hj h₁ h₂ := by
    have h₁' : (r, j₁) ∈ (boxTop k m).val ∧ (r, j₁) ∉ lam.val :=
      ⟨(boxTop k m).val.up_left_mem le_rfl hj.le h₂, h₁⟩
    by_cases h₂_in : (r, j₂) ∈ lam.val
    · exact absurd (lam.val.up_left_mem le_rfl hj.le h₂_in) h₁
    · rw [ite_eq_left h₁', ite_eq_left ⟨h₂, h₂_in⟩]
      exact Nat.sub_le_sub_left (lam.val.colLen_anti j₁ j₂ hj.le) r
  col_strict' {r₁ r₂ j} hr h₁ h₂ := by
    have h₁' : (r₁, j) ∈ (boxTop k m).val ∧ (r₁, j) ∉ lam.val :=
      ⟨(boxTop k m).val.up_left_mem hr.le le_rfl h₂, h₁⟩
    by_cases h₂_in : (r₂, j) ∈ lam.val
    · exact absurd (lam.val.up_left_mem hr.le le_rfl h₂_in) h₁
    · rw [ite_eq_left h₁', ite_eq_left ⟨h₂, h₂_in⟩]
      have hge : lam.val.colLen j ≤ r₁ := not_lt.mp (mem_iff_lt_colLen.not.mp h₁)
      omega
  zeros_inner' h := ite_eq_right fun h' ↦ h'.2 h
  zeros' h := ite_eq_right fun h' ↦ h h'.1

private theorem rowCount_rectComplementSkew {k m : ℕ} (lam : BoxDiagram k m) (r t : ℕ) :
    (rectComplementSkew lam).rowCount r t =
      if r < k ∧ t ≤ r then
        ((Finset.range m).filter fun j ↦ lam.val.colLen j = r - t).card
      else 0 := by
  rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def]
  by_cases hr : r < k
  · rw [rowLen_boxTop, ite_eq_left hr]
    by_cases ht : t ≤ r
    · rw [ite_eq_left ⟨hr, ht⟩]
      refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, heq⟩
        have hin : (r, j) ∉ lam.val := fun h ↦ (mem_iff_lt_rowLen.mp h).not_ge hlo
        have hcol : lam.val.colLen j ≤ r := not_lt.mp (mem_iff_lt_colLen.not.mp hin)
        change (if (r, j) ∈ (boxTop k m).val ∧
          (r, j) ∉ lam.val then r - lam.val.colLen j else 0) = t
          at heq
        rw [ite_eq_left ⟨mem_boxTop_iff.mpr ⟨hr, hhi⟩, hin⟩] at heq
        exact ⟨hhi, by omega⟩
      · rintro ⟨hhi, hcol⟩
        have hin : (r, j) ∉ lam.val := by rw [mem_iff_lt_colLen]; omega
        refine ⟨⟨not_lt.mp (mem_iff_lt_rowLen.not.mp hin), hhi⟩, ?_⟩
        change (if (r, j) ∈ (boxTop k m).val ∧
          (r, j) ∉ lam.val then r - lam.val.colLen j else 0) = t
        rw [ite_eq_left ⟨mem_boxTop_iff.mpr ⟨hr, hhi⟩, hin⟩]; omega
    · rw [ite_eq_right fun h ↦ ht h.2]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j hj heq ↦ ?_)
      rw [Finset.mem_Ico] at hj
      have hin : (r, j) ∉ lam.val := fun h ↦ (mem_iff_lt_rowLen.mp h).not_ge hj.1
      change (if (r, j) ∈ (boxTop k m).val ∧ (r, j) ∉ lam.val then r - lam.val.colLen j else 0) = t
        at heq
      rw [ite_eq_left ⟨mem_boxTop_iff.mpr ⟨hr, hj.2⟩, hin⟩] at heq; omega
  · rw [rowLen_boxTop, ite_eq_right hr, ite_eq_right fun h ↦ hr h.1]; simp

private theorem sum_range_rowCount_rectComplementSkew {k m : ℕ} (lam : BoxDiagram k m)
    (x t : ℕ) :
    ∑ r ∈ Finset.range x, (rectComplementSkew lam).rowCount r t =
      ((Finset.range m).filter fun j ↦ lam.val.colLen j + t < min x k).card := by
  have hdisj : ((Finset.range m).filter fun j ↦ lam.val.colLen j + t < min x k) =
      (Finset.range (min x k)).biUnion fun r ↦
        if t ≤ r then (Finset.range m).filter (fun j ↦ lam.val.colLen j = r - t) else ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨lam.val.colLen j + t, hlt, ?_⟩, fun ⟨r, hr, hj⟩ ↦ ?_⟩
    · rw [ite_eq_left (Nat.le_add_left t _)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by omega⟩
    · by_cases ht : t ≤ r
      · rw [ite_eq_left ht, Finset.mem_filter, Finset.mem_range] at hj; exact ⟨hj.1, by omega⟩
      · rw [ite_eq_right ht] at hj; exact absurd hj (Finset.notMem_empty j)
  rw [hdisj, Finset.card_biUnion]
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left x k))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := (lt_min_iff.mp (Finset.mem_range.mp hr)).2
      rw [rowCount_rectComplementSkew]
      by_cases ht : t ≤ r
      · rw [ite_eq_left ⟨hrk, ht⟩, ite_eq_left ht]
      · rw [ite_eq_right fun h ↦ ht h.2, ite_eq_right ht, Finset.card_empty]
    · intro r hr hnot
      have hrx := Finset.mem_range.mp hr
      have hnr := Finset.mem_range.not.mp hnot
      rw [rowCount_rectComplementSkew, ite_eq_right fun h ↦ by omega]
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj₁ hj₂
    dsimp only at hj₁ hj₂
    split_ifs at hj₁ hj₂ with ht₁ ht₂
    · rw [Finset.mem_filter] at hj₁ hj₂; omega
    · exact Finset.notMem_empty j hj₂
    · exact Finset.notMem_empty j hj₁
    · exact Finset.notMem_empty j hj₁

/-- The canonical Littlewood–Richardson tableau `T_λ ∈ LR(λ, □_{k, m}, λ^∨)` with entry
`r - λ^⊤_j` on `(r, j) ∈ □_{k, m} \ λ` and `0` outside. -/
noncomputable def rectComplementTableau {k m : ℕ} (lam : BoxDiagram k m) :
    TauCeti.LRTableau lam.val (boxTop k m).val lam.dual.val :=
  ⟨rectComplementSkew lam, by
    funext t
    rw [← (rectComplementSkew lam).sum_range_rowCount_eq_content t (boxTop k m).property.1,
      sum_range_rowCount_rectComplementSkew, min_self]
    by_cases ht : t < k
    · rw [rowLen_dual_of_lt lam ht]
      have hfilt : ((Finset.range m).filter fun j ↦ lam.val.colLen j + t < k) =
          Finset.Ico (lam.val.rowLen (k - 1 - t)) m := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨not_lt.mp fun hrow ↦ ?_, hj⟩, fun ⟨hge, hj⟩ ↦ ⟨hj, ?_⟩⟩
        · have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow); omega
        · have hnot : (k - 1 - t, j) ∉ lam.val := by rw [mem_iff_lt_rowLen]; omega
          have hcol := not_lt.mp (mem_iff_lt_colLen.not.mp hnot); omega
      rw [hfilt, Nat.card_Ico]
    · rw [rowLen_dual_of_le lam (not_lt.mp ht), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hlt; omega,
   by
    rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
    intro t x
    rw [sum_range_rowCount_rectComplementSkew, sum_range_rowCount_rectComplementSkew]
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by have := hj.2; omega⟩⟩

/-- Evaluates `rectComplementTableau` at `(r, j)`. -/
@[simp, grind =] theorem rectComplementTableau_apply {k m : ℕ} (lam : BoxDiagram k m) (r j : ℕ) :
    lam.rectComplementTableau.val r j =
      if (r, j) ∈ (boxTop k m).val ∧ (r, j) ∉ lam.val then r - lam.val.colLen j else 0 := (rfl)

private theorem col_lb_lrTableau_boxTop {k m : ℕ} (lam : BoxDiagram k m) {ν : YoungDiagram}
    (T : TauCeti.LRTableau lam.val (boxTop k m).val ν) {r j : ℕ}
    (hout : (r, j) ∈ (boxTop k m).val) (hin : (r, j) ∉ lam.val) :
    r - lam.val.colLen j ≤ T.val r j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mem_iff_lt_colLen.not.mp hin))
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have hin' : (lam.val.colLen j + d, j) ∉ lam.val := by rw [mem_iff_lt_colLen]; omega
    have hout' : (lam.val.colLen j + d, j) ∈ (boxTop k m).val :=
      (boxTop k m).val.up_left_mem (by omega) le_rfl hout
    have hlt := T.val.col_strict (Nat.lt_succ_self (lam.val.colLen j + d)) hin' hout
    exact Nat.succ_le_of_lt ((ih hout' hin').trans_lt hlt)

/-- Every Littlewood–Richardson tableau of skew shape `□_{k, m} / λ` has underlying skew tableau
equal to `rectComplementTableau`, proved by induction along the reading order. -/
theorem lrTableau_boxTop_eq_rectComplementTableau {k m : ℕ} (lam : BoxDiagram k m)
    {ν : YoungDiagram} (T : TauCeti.LRTableau lam.val (boxTop k m).val ν) :
    T.val = lam.rectComplementTableau.val := by
  have hrow_eq : ∀ r < k, ∀ d < m,
      (r, m - 1 - d) ∉ lam.val → T.val r (m - 1 - d) = r - lam.val.colLen (m - 1 - d) := by
    intro r hrk
    induction r using Nat.strong_induction_on with
    | _ r ihr =>
      intro d hdm
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
        set j := m - 1 - d with hj_def
        intro hin
        have hjm : j < m := by omega
        have hout : (r, j) ∈ (boxTop k m).val := mem_boxTop_iff.mpr ⟨hrk, hjm⟩
        have hlb := col_lb_lrTableau_boxTop lam T hout hin
        by_contra hne
        have hgt : r - lam.val.colLen j < T.val r j := lt_of_le_of_ne hlb (Ne.symm hne)
        set s := T.val r j - 1
        have hs_ge : r - lam.val.colLen j ≤ s := by omega
        have hTs : T.val r j = s + 1 := by omega
        have hjlo : lam.val.rowLen r ≤ j := not_lt.mp (mem_iff_lt_rowLen.not.mp hin)
        have hrow_top : (boxTop k m).val.rowLen r = m := by rw [rowLen_boxTop, ite_eq_left hrk]
        let q : List ℕ := (T.val.rowReadingWord r).take (m - j)
        have hq_pref : q <+: T.val.rowReadingWord r :=
          List.take_prefix (m - j) (T.val.rowReadingWord r)
        have hlat := List.isLatticeWord_iff.mp T.property.2 _
          (T.val.flatMap_range_append_prefix_readingWord_of_prefix hq_pref) s
        have hq_eq : q = ((List.range' j (m - j)).map (T.val r)).reverse := by
          change (T.val.rowReadingWord r).take (m - j) = _
          rw [TauCeti.SkewSemistandardYoungTableau.rowReadingWord_def, hrow_top,
            List.take_reverse, List.length_map, List.length_range', ← List.map_drop,
            List.drop_range']
          have h1 : lam.val.rowLen r + (m - lam.val.rowLen r - (m - j)) * 1 = j := by omega
          have h2 : m - lam.val.rowLen r - (m - lam.val.rowLen r - (m - j)) = m - j := by omega
          rw [h1, h2]
        have hright_eq : ∀ c, j < c → c < m →
            (r, c) ∉ lam.val ∧ T.val r c = r - lam.val.colLen c ∧ s + 1 ≤ r - lam.val.colLen c := by
          intro c hjc hcm
          have hin_c : (r, c) ∉ lam.val := fun hc ↦ hin (lam.val.up_left_mem le_rfl hjc.le hc)
          have hsub : m - 1 - (m - 1 - c) = c := by omega
          have heq_c := ihd (m - 1 - c) (by omega) (by omega) (by rwa [hsub])
          rw [hsub] at heq_c
          have hwk : s + 1 ≤ T.val r c := hTs ▸ T.val.row_weak hjc (mem_boxTop_iff.mpr ⟨hrk, hcm⟩)
          exact ⟨hin_c, heq_c, heq_c ▸ hwk⟩
        have hcount_above : ∀ a, s ≤ a →
            ((List.range r).flatMap T.val.rowReadingWord).count a =
              ((Finset.Ioo j m).filter fun c ↦ a + lam.val.colLen c < r).card := by
          intro a ha
          rw [T.val.count_flatMap_range_rowReadingWord]
          have hrow_cnt : ∀ r' ∈ Finset.range r,
              T.val.rowCount r' a =
                ((Finset.Ioo j m).filter fun c ↦ lam.val.colLen c + a = r').card := by
            intro r' hr'
            have hr'r : r' < r := Finset.mem_range.mp hr'
            have hr'k : r' < k := hr'r.trans hrk
            rw [TauCeti.SkewSemistandardYoungTableau.rowCount_def, rowLen_boxTop,
              ite_eq_left hr'k]
            refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
            constructor
            · rintro ⟨⟨hc_lo, hc_hi⟩, hTc⟩
              have hin' : (r', c) ∉ lam.val := fun h ↦ (mem_iff_lt_rowLen.mp h).not_ge hc_lo
              have hsub : m - 1 - (m - 1 - c) = c := by omega
              have hc_eq := ihr r' hr'r hr'k (m - 1 - c) (by omega) (by rwa [hsub])
              rw [hsub] at hc_eq
              have hcol_le : lam.val.colLen c ≤ r' := not_lt.mp (mem_iff_lt_colLen.not.mp hin')
              have hjc : j < c := not_le.mp fun hle ↦ by
                have hanti := lam.val.colLen_anti c j hle; omega
              exact ⟨⟨hjc, hc_hi⟩, by omega⟩
            · rintro ⟨⟨hjc, hc_hi⟩, hsum_eq⟩
              have hin' : (r', c) ∉ lam.val := by rw [mem_iff_lt_colLen]; omega
              have hsub : m - 1 - (m - 1 - c) = c := by omega
              have hc_eq := ihr r' hr'r hr'k (m - 1 - c) (by omega) (by rwa [hsub])
              rw [hsub] at hc_eq
              exact ⟨⟨not_lt.mp (mem_iff_lt_rowLen.not.mp hin'), hc_hi⟩, by omega⟩
          rw [Finset.sum_congr rfl hrow_cnt]
          have hbiU : (Finset.Ioo j m).filter (fun c ↦ a + lam.val.colLen c < r) =
              (Finset.range r).biUnion fun r' ↦
                (Finset.Ioo j m).filter (fun c ↦ lam.val.colLen c + a = r') := by
            ext c; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
            exact ⟨fun ⟨hc, hlt⟩ ↦ ⟨lam.val.colLen c + a, by omega, hc, rfl⟩,
              fun ⟨r', hr', hc, heq⟩ ↦ ⟨hc, by omega⟩⟩
          rw [hbiU, Finset.card_biUnion]
          intro r₁ _ r₂ _ hne_r; change Disjoint _ _; rw [Finset.disjoint_left]
          intro c hc₁ hc₂; rw [Finset.mem_filter] at hc₁ hc₂; omega
        have hq_s : q.count s = 0 := by
          rw [hq_eq, List.count_reverse, List.count_map_range', Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro c hc heq; rw [Finset.mem_Ico] at hc
          rcases eq_or_lt_of_le hc.1 with rfl | hjc
          · omega
          · have ⟨_, heq_c, hge⟩ := hright_eq c hjc (by omega); omega
        have hq_s1 : q.count (s + 1) =
            1 + ((Finset.Ioo j m).filter fun c ↦ (s + 1) + lam.val.colLen c = r).card := by
          rw [hq_eq, List.count_reverse, List.count_map_range']
          have hsplit : ((Finset.Ico j (j + (m - j))).filter fun c ↦ T.val r c = s + 1) =
              insert j ((Finset.Ioo j m).filter fun c ↦ (s + 1) + lam.val.colLen c = r) := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
            constructor
            · rintro ⟨⟨hc₁, hc₂⟩, hTc⟩
              rcases eq_or_lt_of_le hc₁ with rfl | hjc
              · exact Or.inl rfl
              · have ⟨hin_c, heq_c, _⟩ := hright_eq c hjc (by omega)
                have hcol_c := not_lt.mp (mem_iff_lt_colLen.not.mp hin_c)
                exact Or.inr ⟨⟨hjc, by omega⟩, by omega⟩
            · rintro (rfl | ⟨⟨hjc, hcm⟩, hsum⟩)
              · exact ⟨⟨le_rfl, by omega⟩, hTs⟩
              · have ⟨_, heq_c, _⟩ := hright_eq c hjc hcm
                exact ⟨⟨hjc.le, by omega⟩, by omega⟩
          rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]
        have habove_s : ((List.range r).flatMap T.val.rowReadingWord).count s =
            (Finset.Ioo j m).card := by
          rw [hcount_above s le_rfl]
          refine congrArg Finset.card (Finset.filter_true_of_mem fun c hc ↦ ?_)
          rw [Finset.mem_Ioo] at hc
          have ⟨hin_c, _, hge⟩ := hright_eq c hc.1 hc.2
          have hcol_c := not_lt.mp (mem_iff_lt_colLen.not.mp hin_c)
          omega
        have habove_s1 := hcount_above (s + 1) (Nat.le_succ s)
        have hpart : ((Finset.Ioo j m).filter fun c ↦ (s + 1) + lam.val.colLen c < r).card +
            ((Finset.Ioo j m).filter fun c ↦ (s + 1) + lam.val.colLen c = r).card =
            (Finset.Ioo j m).card := by
          rw [← Finset.card_union_of_disjoint]
          · refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
            simp only [Finset.mem_union, Finset.mem_filter]
            refine ⟨by rintro (⟨hc, -⟩ | ⟨hc, -⟩) <;> exact hc, fun hc ↦ ?_⟩
            have ⟨hin_c, _, hge⟩ :=
              hright_eq c (Finset.mem_Ioo.mp hc).1 (Finset.mem_Ioo.mp hc).2
            have hcol_c := not_lt.mp (mem_iff_lt_colLen.not.mp hin_c)
            by_cases hlt' : (s + 1) + lam.val.colLen c < r
            · exact Or.inl ⟨hc, hlt'⟩
            · exact Or.inr ⟨hc, by omega⟩
          · rw [Finset.disjoint_left]; intro c hc₁ hc₂
            rw [Finset.mem_filter] at hc₁ hc₂; omega
        change ((List.range r).flatMap T.val.rowReadingWord ++ q).count (s + 1) ≤
          ((List.range r).flatMap T.val.rowReadingWord ++ q).count s at hlat
        rw [List.count_append, List.count_append, habove_s, habove_s1, hq_s, hq_s1] at hlat
        omega
  ext r j
  rw [rectComplementTableau_apply]
  by_cases hsdiff : (r, j) ∈ (boxTop k m).val ∧ (r, j) ∉ lam.val
  · rw [ite_eq_left hsdiff]
    obtain ⟨hrk, hjm⟩ := mem_boxTop_iff.mp hsdiff.1
    have hin : (r, j) ∉ lam.val := hsdiff.2
    have hsub : m - 1 - (m - 1 - j) = j := by omega
    have h := hrow_eq r hrk (m - 1 - j) (by omega) (by rwa [hsub])
    rwa [hsub] at h
  · rw [ite_eq_right hsdiff]
    exact T.val.zeros_of_notMem_sdiff (by rw [Finset.mem_sdiff, mem_cells, mem_cells]; exact hsdiff)

/-- For `λ ∈ ℬ(k, m)` and any Young diagram `ν`, `LR(λ, □_{k, m}, ν)` is nonempty if and only if
`ν = λ^∨`. -/
theorem nonempty_lrTableau_boxTop_iff {k m : ℕ} (lam : BoxDiagram k m) {ν : YoungDiagram} :
    Nonempty (TauCeti.LRTableau lam.val (boxTop k m).val ν) ↔ ν = lam.dual.val := by
  refine ⟨fun ⟨T⟩ ↦ rowLen_injective ?_, fun h ↦ h ▸ ⟨lam.rectComplementTableau⟩⟩
  rw [← T.property.1, lrTableau_boxTop_eq_rectComplementTableau lam T,
    lam.rectComplementTableau.property.1]

/-- Every `LR(λ, □_{k, m}, ν)` has at most one element. -/
theorem subsingleton_lrTableau_boxTop {k m : ℕ} (lam : BoxDiagram k m) (ν : YoungDiagram) :
    Subsingleton (TauCeti.LRTableau lam.val (boxTop k m).val ν) :=
  ⟨fun T₁ T₂ ↦ Subtype.ext ((lrTableau_boxTop_eq_rectComplementTableau lam T₁).trans
    (lrTableau_boxTop_eq_rectComplementTableau lam T₂).symm)⟩

/-- For `λ ∈ ℬ(k, m)` and any Young diagram `ν`, `|LR(λ, □_{k, m}, ν)| = δ_{ν, λ^∨}`. -/
@[simp] theorem natCard_lrTableau_boxTop {k m : ℕ} (lam : BoxDiagram k m) (ν : YoungDiagram) :
    Nat.card (TauCeti.LRTableau lam.val (boxTop k m).val ν) = if ν =
      lam.dual.val then 1 else 0 := by
  have := subsingleton_lrTableau_boxTop lam ν
  split_ifs with h
  · subst h
    have : Unique (TauCeti.LRTableau lam.val (boxTop k m).val lam.dual.val) :=
      { default := lam.rectComplementTableau, uniq := fun T ↦ Subsingleton.elim T _ }
    exact Nat.card_unique
  · have : IsEmpty (TauCeti.LRTableau lam.val (boxTop k m).val ν) :=
      not_nonempty_iff.mp ((nonempty_lrTableau_boxTop_iff lam).not.mpr h)
    exact Nat.card_of_isEmpty

/-- For all `λ, μ ∈ ℬ(k, m)`, `|LR(λ, □_{k, m}, μ^∨)| = δ_{λ, μ}`. -/
theorem natCard_lrTableau_boxTop_dual {k m : ℕ} (lam mu : BoxDiagram k m) :
    Nat.card (TauCeti.LRTableau lam.val (boxTop k m).val mu.dual.val) =
      if lam = mu then 1 else 0 := by
  rw [natCard_lrTableau_boxTop]
  exact if_congr ⟨fun h ↦ dual_injective (Subtype.ext h.symm), fun h ↦ by rw [h]⟩ rfl rfl

end BoxDiagram

end YoungDiagram

/-! ### Grassmannian Schubert cells and cell decomposition -/

namespace Module.Basis

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {k m : ℕ}

/-- The Grassmannian Schubert cell `Ω_λ^∘(b)` attached to an ordered basis `b` of `V` indexed by
`Fin (k + m)` and `λ : YoungDiagram.BoxDiagram k m`, consisting of subspaces `W ≤ V` whose jump
pivot set `b.flagPivots W` equals `λ.pivotFinset`. -/
def grassmannianSchubertCell (b : Basis (Fin (k + m)) K V) (lam : YoungDiagram.BoxDiagram k m) :
    Set (Submodule K V) := {W | b.flagPivots W = lam.pivotFinset}

/-- Unfolds `Module.Basis.grassmannianSchubertCell`. -/
theorem grassmannianSchubertCell_def (b : Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    b.grassmannianSchubertCell lam = {W | b.flagPivots W = lam.pivotFinset} := (rfl)

/-- A subspace `W` lies in `b.grassmannianSchubertCell lam` iff
`b.flagPivots W = lam.pivotFinset`. -/
@[simp, grind =] theorem mem_grassmannianSchubertCell_iff {b : Basis (Fin (k + m)) K V}
    {lam : YoungDiagram.BoxDiagram k m} {W : Submodule K V} :
    W ∈ b.grassmannianSchubertCell lam ↔ b.flagPivots W = lam.pivotFinset := Iff.rfl

/-- Every subspace in `b.grassmannianSchubertCell lam` has `K`-dimension `k`. -/
theorem finrank_of_mem_grassmannianSchubertCell {b : Basis (Fin (k + m)) K V}
    {lam : YoungDiagram.BoxDiagram k m} {W : Submodule K V}
    (hW : W ∈ b.grassmannianSchubertCell lam) : Module.finrank K W = k := by
  rw [← b.card_flagPivots W, mem_grassmannianSchubertCell_iff.mp hW, lam.card_pivotFinset]

/-- Reduced echelon coordinate bijection `Ω_λ^∘(b) ≃ (Fin (k * m - |λ|) → K)` induced by
`Module.Basis.flagCellEquiv` along `YoungDiagram.BoxDiagram.echelonFreeEntriesEquivFin`. -/
noncomputable def grassmannianSchubertCellEquivFun (b : Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) :
    b.grassmannianSchubertCell lam ≃ (Fin (k * m - lam.val.card) → K) :=
  (b.flagCellEquiv lam.pivotFinset).trans
    (Equiv.arrowCongr lam.echelonFreeEntriesEquivFin (Equiv.refl K))

/-- Evaluates the reduced-echelon coordinate bijection `grassmannianSchubertCellEquivFun`. -/
@[simp]
theorem grassmannianSchubertCellEquivFun_apply (b : Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) (W : b.grassmannianSchubertCell lam)
    (i : Fin (k * m - lam.val.card)) :
    b.grassmannianSchubertCellEquivFun lam W i =
      b.repr (b.flagEchelon W.val (lam.echelonFreeEntriesEquivFin.symm i).val.1)
        (lam.echelonFreeEntriesEquivFin.symm i).val.2 := by
  change b.flagCellEquiv lam.pivotFinset ⟨W.val,
    W.property⟩ (lam.echelonFreeEntriesEquivFin.symm i) = _
  exact b.flagCellEquiv_apply lam.pivotFinset ⟨W.val,
    W.property⟩ (lam.echelonFreeEntriesEquivFin.symm i)

/-- Evaluates the inverse of `grassmannianSchubertCellEquivFun` as the span of echelon rows. -/
@[simp]
theorem coe_grassmannianSchubertCellEquivFun_symm_apply (b : Basis (Fin (k + m)) K V)
    (lam : YoungDiagram.BoxDiagram k m) (c : Fin (k * m - lam.val.card) → K) :
    ((b.grassmannianSchubertCellEquivFun lam).symm c : Submodule K V) =
      Submodule.span K (Set.range fun s : lam.pivotFinset ↦
        b.echelonRow lam.pivotFinset (c ∘ lam.echelonFreeEntriesEquivFin) s) := by
  change ((b.flagCellEquiv lam.pivotFinset).symm (c ∘ lam.echelonFreeEntriesEquivFin) :
    Submodule K V) = _
  exact b.coe_flagCellEquiv_symm_apply lam.pivotFinset (c ∘ lam.echelonFreeEntriesEquivFin)

/-- Grassmannian Schubert cells for distinct box partitions are pairwise disjoint. -/
theorem pairwiseDisjoint_grassmannianSchubertCell (b : Basis (Fin (k + m)) K V) :
    Pairwise fun lam mu : YoungDiagram.BoxDiagram k m ↦
      Disjoint (b.grassmannianSchubertCell lam) (b.grassmannianSchubertCell mu) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hlam hmu ↦
    hne (YoungDiagram.BoxDiagram.pivotFinset_injective
      ((mem_grassmannianSchubertCell_iff.mp hlam).symm.trans
        (mem_grassmannianSchubertCell_iff.mp hmu)))

/-- The `k`-dimensional subspaces of `V` partition into the disjoint union of the Grassmannian
Schubert cells `Ω_λ^∘(b)` over `λ ∈ ℬ(k, m)`. -/
theorem grassmannian_eq_iUnion_schubertCell (b : Basis (Fin (k + m)) K V) :
    {W : Submodule K V | Module.finrank K W = k} =
      ⋃ lam : YoungDiagram.BoxDiagram k m, b.grassmannianSchubertCell lam := by
  ext W
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_grassmannianSchubertCell_iff]
  refine ⟨fun hW ↦ ?_, fun ⟨_, hlam⟩ ↦
    finrank_of_mem_grassmannianSchubertCell (mem_grassmannianSchubertCell_iff.mpr hlam)⟩
  let S : Set.powersetCard (Fin (k + m)) k :=
    ⟨b.flagPivots W, Set.powersetCard.mem_iff.mpr ((b.card_flagPivots W).trans hW)⟩
  exact ⟨(YoungDiagram.BoxDiagram.equivPowersetCard k m).symm S,
    (YoungDiagram.BoxDiagram.pivotFinset_equivPowersetCard_symm S).symm⟩

end DivisionRing

/-- Concrete `[Nontrivial]` positive and negative membership witness for
`Module.Basis.grassmannianSchubertCell` on `Fin 2 → ℚ` with the standard basis
`Pi.basisFun ℚ (Fin 2)` and the empty diagram in `YoungDiagram.BoxDiagram 1 1`. -/
theorem exists_mem_and_notMem_grassmannianSchubertCell :
    let b : Basis (Fin (1 + 1)) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
    let lam : YoungDiagram.BoxDiagram 1 1 := ⟨⊥, YoungDiagram.fitsInBox_bot 1 1⟩
    Nontrivial (Fin 2 → ℚ) ∧
      ∃ W₁ W₂ : Submodule ℚ (Fin 2 → ℚ),
        W₁ ∈ b.grassmannianSchubertCell lam ∧ W₂ ∉ b.grassmannianSchubertCell lam := by
  let b : Basis (Fin (1 + 1)) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let lam : YoungDiagram.BoxDiagram 1 1 := ⟨⊥, YoungDiagram.fitsInBox_bot 1 1⟩
  let mu : YoungDiagram.BoxDiagram 1 1 := YoungDiagram.BoxDiagram.boxTop 1 1
  have hne : lam ≠ mu := fun h ↦ by
    have hrow := congrArg (fun d : YoungDiagram.BoxDiagram 1 1 ↦ d.val.rowLen 0) h
    simp [lam, mu] at hrow
  refine ⟨inferInstance, ((b.grassmannianSchubertCellEquivFun lam).symm 0).val,
    ((b.grassmannianSchubertCellEquivFun mu).symm 0).val,
    ((b.grassmannianSchubertCellEquivFun lam).symm 0).property, ?_⟩
  exact Set.disjoint_left.mp (b.pairwiseDisjoint_grassmannianSchubertCell hne.symm)
    ((b.grassmannianSchubertCellEquivFun mu).symm 0).property

end Module.Basis
