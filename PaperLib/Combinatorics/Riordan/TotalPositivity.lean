module

public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import PaperLib.Combinatorics.Riordan.Subgroups

/-!
# Total Positivity of Riordan Arrays and Pólya Frequency Sequences

This module develops total nonnegativity criteria for infinite matrices via leading principal
submatrices and structured row/column borderings, bridges Pólya frequency sequences of infinite
order (`IsPolyaFreq`) with Appell and shifted-Appell Riordan arrays over `ℝ`, and establishes
sufficient Pólya frequency conditions for total nonnegativity of Lagrange and general proper
Riordan arrays, together with canonical examples and counterexamples showing sharpness.

## Main declarations

- **Infinite-matrix and bordering total nonnegativity (`Matrix`)**:
  `Matrix.isTotallyNonneg_iff_forall_leadPrincipal`, `Matrix.IsTotallyNonneg.shiftRow`,
  `Matrix.IsTotallyNonnegRect.prependUnitRow`, `Matrix.IsTotallyNonnegRect.appendBottomCol`,
  `Matrix.IsTotallyNonneg.blockOne`.
- **Pólya frequency sequences and Appell / Toeplitz Riordan arrays (`Combinatorics`)**:
  `Combinatorics.isPolyaFreq_iff_isTotallyNonneg_lowerToeplitz`,
  `Combinatorics.RiordanArray.appellOf_entry`,
  `Combinatorics.RiordanArray.isTotallyNonneg_appellOf_iff`,
  `Combinatorics.RiordanArray.isTotallyNonneg_appellOf_shift_iff`.
- **Lagrange, $A$-sequence, and general Riordan total nonnegativity (`Combinatorics`)**:
  `Combinatorics.RiordanArray.isTotallyNonneg_of_lagrange_isPolyaFreq`,
  `Combinatorics.RiordanArray.isTotallyNonneg_lagrangeOf_of_isPolyaFreq`,
  `Combinatorics.RiordanArray.isTotallyNonneg_of_isPolyaFreq`,
  `Combinatorics.RiordanArray.isTotallyNonneg_of_lagrange_isPolyaFreq_aSeq`.
- **Canonical witnesses and sharpness counterexamples (`Combinatorics`)**:
  `Combinatorics.isPolyaFreq_const_one`,
  `Combinatorics.isTotallyNonneg_appellOf_invOneSubX`,
  `Combinatorics.RiordanArray.isTotallyNonneg_pascal`,
  `Combinatorics.RiordanArray.isTotallyNonneg_catalan_lagrangePart`,
  `Combinatorics.RiordanArray.isTotallyNonneg_catalan`,
  `Combinatorics.RiordanArray.not_isPolyaFreq_coeff_f_catalan_lagrangePart`,
  `Combinatorics.RiordanArray.exists_lagrange_isTotallyNonneg_not_isPolyaFreq_coeff_f`,
  `Combinatorics.not_isPolyaFreq_coeff_one_add_X_sq`.

## References

* Tian-Xiao He, Roksana Słowik, *Total Positivity of Quasi-Riordan Arrays*, arXiv:2406.07120
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators

/-! ### 1. Leading Principal Submatrices and Structured Matrix Borderings -/

namespace Matrix

/-- An `ℕ × ℕ` matrix over a partially ordered commutative ring is totally nonnegative if and only
if every `(n + 1) × (n + 1)` leading principal submatrix `A.leadPrincipal n` is totally
nonnegative. -/
theorem isTotallyNonneg_iff_forall_leadPrincipal {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix ℕ ℕ R) :
    A.IsTotallyNonneg ↔ ∀ n : ℕ, (A.leadPrincipal n).IsTotallyNonneg := by
  refine ⟨fun hA n ↦ hA.submatrix Fin.val_strictMono Fin.val_strictMono,
    fun h k rows cols hr hc ↦ ?_⟩
  let N : ℕ := Finset.univ.sup rows ⊔ Finset.univ.sup cols
  let rows' : Fin k → Fin (N + 1) := fun a ↦
    ⟨rows a, Nat.lt_succ_of_le ((Finset.le_sup (f := rows) (Finset.mem_univ a)).trans le_sup_left)⟩
  let cols' : Fin k → Fin (N + 1) := fun b ↦
    ⟨cols b, Nat.lt_succ_of_le ((Finset.le_sup (f := cols) (Finset.mem_univ b)).trans le_sup_right)⟩
  have hr' : StrictMono rows' := fun a b hab ↦ Fin.lt_def.mpr (hr hab)
  have hc' : StrictMono cols' := fun a b hab ↦ Fin.lt_def.mpr (hc hab)
  have hsub : (A.leadPrincipal N).submatrix rows' cols' = A.submatrix rows cols := rfl
  rw [← hsub]
  exact h N hr' hc'

/-- Deleting row `0` of a totally nonnegative `ℕ × ℕ` matrix preserves total nonnegativity. -/
theorem IsTotallyNonneg.shiftRow {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix ℕ ℕ R} (hA : A.IsTotallyNonneg) :
    (Matrix.of fun i j ↦ A (i + 1) j).IsTotallyNonneg :=
  hA.submatrix (fun _ _ h ↦ Nat.add_lt_add_right h 1) strictMono_id

/-- Prepending the first standard unit row `(1, 0, …, 0)` to a rectangular totally nonnegative
`Fin m × Fin n` matrix preserves rectangular total nonnegativity. -/
theorem IsTotallyNonnegRect.prependUnitRow {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {m n : ℕ} {M : Matrix (Fin m) (Fin n) R} (hM : M.IsTotallyNonnegRect) :
    (Matrix.of fun i : Fin (m + 1) ↦ fun j : Fin n ↦
      if h : i = 0 then (if j.val = 0 then 1 else 0)
      else M ⟨i.val - 1, by
        have : i.val ≠ 0 := Fin.val_ne_of_ne h
        omega⟩ j).IsTotallyNonnegRect := by
  let B : Matrix (Fin (m + 1)) (Fin n) R :=
    Matrix.of fun i j ↦
      if h : i = 0 then (if j.val = 0 then 1 else 0)
      else M ⟨i.val - 1, by
        have : i.val ≠ 0 := Fin.val_ne_of_ne h
        omega⟩ j
  rw [isTotallyNonnegRect_def]
  intro k rows cols hr hc
  cases k with
  | zero => simp [zero_le_one]
  | succ r =>
    by_cases h0 : rows 0 = 0
    · let S := B.submatrix rows cols
      change 0 ≤ S.det
      rw [Matrix.det_succ_row_zero S, Finset.sum_eq_single 0]
      · have hS00 : 0 ≤ S 0 0 := by
          dsimp only [S, B, submatrix_apply, of_apply]
          rw [dite_eq_left_of_eq_true (eq_true h0)]
          split_ifs
          · exact zero_le_one
          · exact le_rfl
        have hpos : ∀ a : Fin r, 0 < (rows a.succ).val := fun a ↦ by
          have hlt := Fin.lt_def.mp (hr (Fin.succ_pos a))
          rwa [h0, Fin.val_zero] at hlt
        let rows' : Fin r → Fin m := fun a ↦
          ⟨(rows a.succ).val - 1, by
            have := (rows a.succ).isLt
            have := hpos a
            omega⟩
        have hr' : StrictMono rows' := fun a b hab ↦ by
          change (rows a.succ).val - 1 < (rows b.succ).val - 1
          have hlt : (rows a.succ).val < (rows b.succ).val :=
            Fin.lt_def.mp (hr (Fin.succ_lt_succ_iff.mpr hab))
          have := hpos a
          omega
        have hsub : S.submatrix Fin.succ ((0 : Fin (r + 1)).succAbove) =
            M.submatrix rows' (cols ∘ Fin.succ) := by
          ext a b
          have hne : rows a.succ ≠ 0 := fun h ↦ Nat.ne_of_gt (hpos a) (congrArg Fin.val h)
          dsimp only [S, B, rows', submatrix_apply, of_apply, Function.comp_apply]
          rw [Fin.succAbove_zero, dite_eq_right_of_eq_false (eq_false hne)]
        rw [Fin.val_zero, pow_zero, one_mul, hsub]
        exact mul_nonneg hS00 (hM hr' (hc.comp Fin.strictMono_succ))
      · intro j _ hj
        have hjpos : 0 < j := Fin.pos_iff_ne_zero.mpr hj
        have hcj : (cols j).val ≠ 0 := by
          have hlt : (cols 0).val < (cols j).val := Fin.lt_def.mp (hc hjpos)
          omega
        have hS0j : S 0 j = 0 := by
          dsimp only [S, B, submatrix_apply, of_apply]
          rw [dite_eq_left_of_eq_true (eq_true h0)]
          simp only [hcj, ↓reduceIte]
        rw [hS0j, mul_zero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    · have hpos : ∀ a : Fin (r + 1), 0 < (rows a).val := fun a ↦ by
        have h0pos : 0 < (rows 0).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
        exact lt_of_lt_of_le h0pos (Fin.le_def.mp (hr.monotone (Fin.zero_le a)))
      let rows' : Fin (r + 1) → Fin m := fun a ↦
        ⟨(rows a).val - 1, by
          have := (rows a).isLt
          have := hpos a
          omega⟩
      have hr' : StrictMono rows' := fun a b hab ↦ by
        change (rows a).val - 1 < (rows b).val - 1
        have hlt : (rows a).val < (rows b).val := Fin.lt_def.mp (hr hab)
        have := hpos a
        omega
      have hsub : B.submatrix rows cols = M.submatrix rows' cols := by
        ext a b
        have hne : rows a ≠ 0 := fun h ↦ Nat.ne_of_gt (hpos a) (congrArg Fin.val h)
        dsimp only [B, rows', submatrix_apply, of_apply]
        rw [dite_eq_right_of_eq_false (eq_false hne)]
      rw [hsub]
      exact hM hr' hc

/-- Compatibility alias for `Matrix.IsTotallyNonnegRect.prependUnitRow`. -/
theorem IsTotallyNonneg.prependUnitRow {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {m n : ℕ} {M : Matrix (Fin m) (Fin n) R} (hM : M.IsTotallyNonnegRect) :
    (Matrix.of fun i : Fin (m + 1) ↦ fun j : Fin n ↦
      if h : i = 0 then (if j.val = 0 then 1 else 0)
      else M ⟨i.val - 1, by
        have : i.val ≠ 0 := Fin.val_ne_of_ne h
        omega⟩ j).IsTotallyNonnegRect :=
  hM.prependUnitRow

/-- Appending the column `(0, …, 0, c)ᵀ` with `0 ≤ c` on the right of a rectangular totally
nonnegative `Fin (m + 1) × Fin n` matrix preserves rectangular total nonnegativity. -/
theorem IsTotallyNonnegRect.appendBottomCol {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {m n : ℕ} {M : Matrix (Fin (m + 1)) (Fin n) R} (hM : M.IsTotallyNonnegRect)
    {c : R} (hc : 0 ≤ c) :
    (Matrix.of fun i : Fin (m + 1) ↦ fun j : Fin (n + 1) ↦
      if h : j.val < n then M i ⟨j.val, h⟩
      else if i.val = m then c else 0).IsTotallyNonnegRect := by
  let B : Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦
      if h : j.val < n then M i ⟨j.val, h⟩ else if i.val = m then c else 0
  rw [isTotallyNonnegRect_def]
  intro k rows col hr hcol
  cases k with
  | zero => simp [zero_le_one]
  | succ r =>
    by_cases hn : (col (Fin.last r)).val < n
    · have hlt_n : ∀ b : Fin (r + 1), (col b).val < n := fun b ↦
        lt_of_le_of_lt (Fin.le_def.mp (hcol.monotone (Fin.le_last b))) hn
      let col' : Fin (r + 1) → Fin n := fun b ↦ ⟨(col b).val, hlt_n b⟩
      have hcol' : StrictMono col' := fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hcol hab))
      have hsub : B.submatrix rows col = M.submatrix rows col' := by
        ext a b
        dsimp only [B, col', submatrix_apply, of_apply]
        rw [dite_eq_left_of_eq_true (eq_true (hlt_n b))]
      rw [hsub]
      exact hM hr hcol'
    · let S := B.submatrix rows col
      change 0 ≤ S.det
      rw [Matrix.det_succ_column S (Fin.last r), Finset.sum_eq_single (Fin.last r)]
      · have hsign : (-1 : R) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
          simp [Fin.val_last, ← two_mul, pow_mul]
        have hSlast : 0 ≤ S (Fin.last r) (Fin.last r) := by
          dsimp only [S, B, submatrix_apply, of_apply]
          rw [dite_eq_right_of_eq_false (eq_false hn)]
          split_ifs
          · exact hc
          · exact le_rfl
        have hcol_lt : ∀ b : Fin r, (col (Fin.castSucc b)).val < n := fun b ↦ by
          have h1 : (col (Fin.castSucc b)).val < (col (Fin.last r)).val :=
            Fin.lt_def.mp (hcol (Fin.castSucc_lt_last b))
          have h2 := (col (Fin.last r)).isLt
          omega
        let col' : Fin r → Fin n := fun b ↦ ⟨(col (Fin.castSucc b)).val, hcol_lt b⟩
        have hcol' : StrictMono col' := fun a b hab ↦
          Fin.lt_def.mpr (Fin.lt_def.mp (hcol (Fin.castSucc_lt_castSucc_iff.mpr hab)))
        have hsub : S.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
            M.submatrix (rows ∘ Fin.castSucc) col' := by
          ext a b
          dsimp only [S, B, col', submatrix_apply, of_apply, Function.comp_apply]
          rw [Fin.succAbove_last, dite_eq_left_of_eq_true (eq_true (hcol_lt b))]
        rw [hsign, one_mul, hsub]
        exact mul_nonneg hSlast (hM (hr.comp Fin.strictMono_castSucc) hcol')
      · intro i _ hi
        have hilt : i < Fin.last r := lt_of_le_of_ne (Fin.le_last i) hi
        have hri : (rows i).val ≠ m := by
          have h1 : (rows i).val < (rows (Fin.last r)).val := Fin.lt_def.mp (hr hilt)
          have h2 := (rows (Fin.last r)).isLt
          omega
        have hSilast : S i (Fin.last r) = 0 := by
          dsimp only [S, B, submatrix_apply, of_apply]
          rw [dite_eq_right_of_eq_false (eq_false hn)]
          simp only [hri, ↓reduceIte]
        rw [hSilast, mul_zero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ (Fin.last r)))

/-- Compatibility alias for `Matrix.IsTotallyNonnegRect.appendBottomCol`. -/
theorem IsTotallyNonneg.appendBottomCol {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {m n : ℕ} {M : Matrix (Fin (m + 1)) (Fin n) R} (hM : M.IsTotallyNonnegRect)
    {c : R} (hc : 0 ≤ c) :
    (Matrix.of fun i : Fin (m + 1) ↦ fun j : Fin (n + 1) ↦
      if h : j.val < n then M i ⟨j.val, h⟩
      else if i.val = m then c else 0).IsTotallyNonnegRect :=
  hM.appendBottomCol hc

private theorem isTotallyNonnegRect_prependZeroCol {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {m n : ℕ} {M : Matrix (Fin m) (Fin n) R} (hM : M.IsTotallyNonnegRect) :
    (Matrix.of fun i : Fin m ↦ fun j : Fin (n + 1) ↦
      if h : j = 0 then 0
      else M i ⟨j.val - 1, by
        have : j.val ≠ 0 := Fin.val_ne_of_ne h
        omega⟩).IsTotallyNonnegRect := by
  let B : Matrix (Fin m) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦
      if h : j = 0 then 0
      else M i ⟨j.val - 1, by
        have : j.val ≠ 0 := Fin.val_ne_of_ne h
        omega⟩
  rw [isTotallyNonnegRect_def]
  intro k rows cols hr hc
  cases k with
  | zero => simp [zero_le_one]
  | succ r =>
    by_cases h0 : cols 0 = 0
    · have hzero : (B.submatrix rows cols).det = 0 := by
        refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
        dsimp only [B, submatrix_apply, of_apply]
        rw [dite_eq_left_of_eq_true (eq_true h0)]
      rw [hzero]
    · have hpos : ∀ b : Fin (r + 1), 0 < (cols b).val := fun b ↦ by
        have h0pos : 0 < (cols 0).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
        exact lt_of_lt_of_le h0pos (Fin.le_def.mp (hc.monotone (Fin.zero_le b)))
      let cols' : Fin (r + 1) → Fin n := fun b ↦
        ⟨(cols b).val - 1, by
          have := (cols b).isLt
          have := hpos b
          omega⟩
      have hc' : StrictMono cols' := fun a b hab ↦ by
        change (cols a).val - 1 < (cols b).val - 1
        have hlt : (cols a).val < (cols b).val := Fin.lt_def.mp (hc hab)
        have := hpos a
        omega
      have hsub : B.submatrix rows cols = M.submatrix rows cols' := by
        ext a b
        have hne : cols b ≠ 0 := fun h ↦ Nat.ne_of_gt (hpos b) (congrArg Fin.val h)
        dsimp only [B, cols', submatrix_apply, of_apply]
        rw [dite_eq_right_of_eq_false (eq_false hne)]
      rw [hsub]
      exact hM hr hc'

/-- Direct sum `[1] ⊕ M` of the `1 × 1` identity block and a totally nonnegative `Fin n × Fin n`
matrix `M` is totally nonnegative. -/
theorem IsTotallyNonneg.blockOne {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (hM : M.IsTotallyNonneg) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      if i = 0 ∧ j = 0 then 1
      else if h : i = 0 ∨ j = 0 then 0
      else M ⟨i.val - 1, by
          have : i.val ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).1
          omega⟩
        ⟨j.val - 1, by
          have : j.val ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).2
          omega⟩).IsTotallyNonneg := by
  rw [← isTotallyNonnegRect_iff_isTotallyNonneg] at hM ⊢
  have h1 := (isTotallyNonnegRect_prependZeroCol hM).prependUnitRow
  convert h1 using 1
  ext i j
  dsimp only [of_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj
    simp
  · subst hi
    have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne hj
    simp [hj, hj0]
  · subst hj
    simp [hi]
  · have hnot : ¬ (i = 0 ∨ j = 0) := not_or.mpr ⟨hi, hj⟩
    split_ifs with hand
    · exact absurd hand.1 hi
    · rfl

end Matrix

/-! ### 2. Pólya Frequency Sequences and Appell / Shifted-Toeplitz Riordan Arrays -/

namespace Combinatorics

open scoped PowerSeries

/-- A sequence `a : ℕ → ℝ` is a Pólya frequency sequence (`PaperLib.IsPolyaFreq a`) if and only if
its infinite lower-triangular Toeplitz matrix `(i, j) ↦ if j ≤ i then a (i - j) else 0` is totally
nonnegative. -/
theorem isPolyaFreq_iff_isTotallyNonneg_lowerToeplitz (a : ℕ → ℝ) :
    PaperLib.IsPolyaFreq a ↔
      (Matrix.of fun i j : ℕ ↦ if j ≤ i then a (i - j) else 0).IsTotallyNonneg := by
  have hT : (PaperLib.Matrix.seqToeplitz a)ᵀ =
      Matrix.of fun i j : ℕ ↦ if j ≤ i then a (i - j) else 0 := by
    ext i j
    simp [PaperLib.Matrix.seqToeplitz_apply]
  rw [← hT, Matrix.isTotallyNonneg_transpose_iff, PaperLib.isPolyaFreq_iff]
  rfl

namespace RiordanArray

/-- Exact `(n, k)`-entry of an Appell Riordan array `appellOf g hg`: `coeff (n - k) g` for
`k ≤ n`, and `0` for `n < k`. -/
@[simp, grind =]
theorem appellOf_entry {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : IsUnit (PowerSeries.constantCoeff g)) (n k : ℕ) :
    (appellOf g hg).entry n k = if k ≤ n then PowerSeries.coeff (n - k) g else 0 := by
  rw [entry_def, appellOf_g, appellOf_f, mul_comm, PowerSeries.coeff_X_pow_mul']

/-- An Appell Riordan array `(g, X)` over `ℝ` is totally nonnegative if and only if the
coefficient sequence of `g` is a Pólya frequency sequence. -/
theorem isTotallyNonneg_appellOf_iff {g : ℝ⟦X⟧} (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (RiordanArray.appellOf g hg).toMatrix.IsTotallyNonneg ↔
      PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n g) := by
  rw [isPolyaFreq_iff_isTotallyNonneg_lowerToeplitz]
  have hmat : (RiordanArray.appellOf g hg).toMatrix =
      Matrix.of fun i j : ℕ ↦ if j ≤ i then PowerSeries.coeff (i - j) g else 0 := by
    ext i j
    simp [toMatrix_apply]
  rw [hmat]

/-- For `f ∈ ℝ⟦X⟧` with `f(0) = 0` and invertible linear coefficient `[X¹] f`, the shifted Appell
Riordan array `(shift f, X)` is totally nonnegative if and only if the coefficient sequence of `f`
is a Pólya frequency sequence. -/
theorem isTotallyNonneg_appellOf_shift_iff {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    (RiordanArray.appellOf (PowerSeries.shift f)
      (PowerSeries.isUnit_iff_constantCoeff.mp
        ((PowerSeries.isUnit_shift_iff f).mpr hf1))).toMatrix.IsTotallyNonneg ↔
      PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n f) := by
  rw [isTotallyNonneg_appellOf_iff]
  refine ⟨fun hsf ↦ ?_, fun hf ↦ ?_⟩
  · have hshift := hsf.shift 1
    have heq : (fun k ↦ if 1 ≤ k then PowerSeries.coeff (k - 1) (PowerSeries.shift f) else 0) =
        fun n ↦ PowerSeries.coeff n f := by
      ext k
      cases k with
      | zero => simp [hf0]
      | succ m => simp
    rwa [heq] at hshift
  · rw [PaperLib.isPolyaFreq_iff] at hf ⊢
    intro r row col hrow hcol
    have hsub :
        (PaperLib.Matrix.seqToeplitz
          (fun n ↦ PowerSeries.coeff n (PowerSeries.shift f))).submatrix row col =
        (PaperLib.Matrix.seqToeplitz (fun n ↦ PowerSeries.coeff n f)).submatrix
          row (fun j ↦ col j + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, PaperLib.Matrix.seqToeplitz_apply,
        PowerSeries.coeff_shift]
      by_cases hle : row i ≤ col j
      · have hle' : row i ≤ col j + 1 := Nat.le_succ_of_le hle
        simp only [hle, hle', ↓reduceIte]
        rw [show col j + 1 - row i = col j - row i + 1 by omega]
      · by_cases heq : row i = col j + 1
        · simp [heq, hf0]
        · have hnot : ¬ row i ≤ col j + 1 := by omega
          simp [hle, hnot]
    rw [hsub]
    exact hf r row (fun j ↦ col j + 1) hrow (fun _ _ h ↦ Nat.add_lt_add_right (hcol h) 1)

/-! ### 3. Total Nonnegativity of Lagrange, $A$-Sequence, and Proper Riordan Arrays -/

private lemma lagrange_leadPrincipal_succ_eq_blockOne_appell_shift {R : Type*} [CommRing R]
    (D : RiordanArray R) (hDg : D.g = 1) (n : ℕ) :
    D.leadPrincipal (n + 1) =
      Matrix.of fun i j : Fin (n + 2) ↦
        if i = 0 ∧ j = 0 then 1
        else if h : i = 0 ∨ j = 0 then 0
        else
          (((appellOf (PowerSeries.shift D.f)
              (PowerSeries.isUnit_iff_constantCoeff.mp D.isUnit_shift_f)).leadPrincipal n) *
            D.leadPrincipal n)
            ⟨i.val - 1, by
              have : i.val ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).1
              omega⟩
            ⟨j.val - 1, by
              have : j.val ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).2
              omega⟩ := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [leadPrincipal_apply, entry_diag, hDg]
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
      simp [hj, leadPrincipal_apply, D.entry_eq_zero_of_lt hjpos]
  · by_cases hj : j = 0
    · subst hj
      have hipos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
      have he0 : D.entry i.val 0 = 0 := by
        rw [entry_def, hDg, pow_zero, mul_one, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      simp [hi, leadPrincipal_apply, he0]
    · have hnot : ¬ (i = 0 ∨ j = 0) := not_or.mpr ⟨hi, hj⟩
      dsimp only [Matrix.of_apply]
      split_ifs with hand
      · exact absurd hand.1 hi
      simp only [leadPrincipal_apply, Matrix.mul_apply]
      obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hi)
      obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj)
      have hi'_lt : i' < n + 1 := by have := i.isLt; omega
      have hfX : D.f = PowerSeries.X * PowerSeries.shift D.f :=
        (PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f).symm
      have hpow : D.f ^ (j' + 1) = PowerSeries.X * (D.f ^ j' * PowerSeries.shift D.f) := by
        calc
          D.f ^ (j' + 1) = D.f * D.f ^ j' := pow_succ' D.f j'
          _ = (PowerSeries.X * PowerSeries.shift D.f) * D.f ^ j' := congrArg (· * D.f ^ j') hfX
          _ = PowerSeries.X * (D.f ^ j' * PowerSeries.shift D.f) := by
            rw [mul_assoc, mul_comm (PowerSeries.shift D.f)]
      have hlhs : D.entry (i' + 1) (j' + 1) =
          ∑ m ∈ Finset.range (i' + 1),
            PowerSeries.coeff (i' - m) (PowerSeries.shift D.f) * D.entry m j' := by
        rw [entry_def, hDg, one_mul, hpow, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [entry_def, hDg, one_mul, mul_comm]
      let S := appellOf (PowerSeries.shift D.f)
        (PowerSeries.isUnit_iff_constantCoeff.mp D.isUnit_shift_f)
      change D.entry i.val j.val =
        ∑ m : Fin (n + 1), S.entry (i.val - 1) m.val * D.entry m.val (j.val - 1)
      rw [hi', hj', Nat.add_sub_cancel, Nat.add_sub_cancel, hlhs,
        Fin.sum_univ_eq_sum_range (fun m ↦ S.entry i' m * D.entry m j') (n + 1)]
      symm
      have hsub : Finset.range (i' + 1) ⊆ Finset.range (n + 1) := fun m hm ↦
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) hi'_lt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hle : m ≤ i' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp [S, hle]
      · intro m _ hm2
        simp only [Finset.mem_range, not_lt] at hm2
        simp [S, Nat.not_le.mpr hm2]

/-- If `D = (1, f)` is a Lagrange Riordan array over `ℝ` whose multiplier series `f` has a Pólya
frequency coefficient sequence, then `D.toMatrix` is totally nonnegative. -/
theorem isTotallyNonneg_of_lagrange_isPolyaFreq (D : RiordanArray ℝ) (hDg : D.g = 1)
    (hf : PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n D.f)) :
    D.toMatrix.IsTotallyNonneg := by
  have hS : (appellOf (PowerSeries.shift D.f)
      (PowerSeries.isUnit_iff_constantCoeff.mp D.isUnit_shift_f)).toMatrix.IsTotallyNonneg :=
    (isTotallyNonneg_appellOf_shift_iff D.constantCoeff_f D.isUnit_coeff_one_f).mpr hf
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hS ⊢
  intro n
  induction n with
  | zero =>
    have h0 : D.toMatrix.leadPrincipal 0 = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.leadPrincipal_apply, toMatrix_apply, entry_diag, hDg]
    rw [h0]
    exact Matrix.IsTotallyNonneg.one
  | succ m ih =>
    change (D.leadPrincipal (m + 1)).IsTotallyNonneg
    rw [lagrange_leadPrincipal_succ_eq_blockOne_appell_shift D hDg m]
    exact ((hS m).mul ih).blockOne

/-- Specialization of `isTotallyNonneg_of_lagrange_isPolyaFreq` to `lagrangeOf f hf0 hf1`. -/
theorem isTotallyNonneg_lagrangeOf_of_isPolyaFreq {f : ℝ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (hf : PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n f)) :
    (lagrangeOf f hf0 hf1).toMatrix.IsTotallyNonneg :=
  isTotallyNonneg_of_lagrange_isPolyaFreq (lagrangeOf f hf0 hf1) (lagrangeOf_g f hf0 hf1) hf

/-- **Chen–Wang Criterion**: if both generating series `D.g` and `D.f` of a proper Riordan array
`D` over `ℝ` have Pólya frequency coefficient sequences, then `D.toMatrix` is totally
nonnegative. -/
theorem isTotallyNonneg_of_isPolyaFreq (D : RiordanArray ℝ)
    (hg : PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n D.g))
    (hf : PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n D.f)) :
    D.toMatrix.IsTotallyNonneg := by
  have hA : D.appellPart.toMatrix.IsTotallyNonneg := by
    rw [appellPart_def]
    exact (isTotallyNonneg_appellOf_iff D.isUnit_constantCoeff_g).mpr hg
  have hL : D.lagrangePart.toMatrix.IsTotallyNonneg :=
    isTotallyNonneg_of_lagrange_isPolyaFreq D.lagrangePart D.lagrangePart_g
      (by simpa [lagrangePart_f] using hf)
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hA hL ⊢
  intro n
  have heq : D.toMatrix.leadPrincipal n =
      D.appellPart.toMatrix.leadPrincipal n * D.lagrangePart.toMatrix.leadPrincipal n := by
    change D.leadPrincipal n = D.appellPart.leadPrincipal n * D.lagrangePart.leadPrincipal n
    conv_lhs => rw [D.eq_appellPart_mul_lagrangePart]
    exact leadPrincipal_mul D.appellPart D.lagrangePart n
  rw [heq]
  exact (hA n).mul (hL n)

private lemma lagrange_leadPrincipal_succ_eq_blockOne_aSeq {R : Type*} [CommRing R]
    (D : RiordanArray R) (hDg : D.g = 1) (n : ℕ) :
    D.leadPrincipal (n + 1) =
      Matrix.of fun i j : Fin (n + 2) ↦
        if i = 0 ∧ j = 0 then 1
        else if h : i = 0 ∨ j = 0 then 0
        else
          (D.leadPrincipal n * ((PaperLib.Matrix.seqToeplitz D.aSeq).leadPrincipal n)ᵀ)
            ⟨i.val - 1, by
              have : i.val ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).1
              omega⟩
            ⟨j.val - 1, by
              have : j.val ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).2
              omega⟩ := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [leadPrincipal_apply, entry_diag, hDg]
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
      simp [hj, leadPrincipal_apply, D.entry_eq_zero_of_lt hjpos]
  · by_cases hj : j = 0
    · subst hj
      have hipos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
      have he0 : D.entry i.val 0 = 0 := by
        rw [entry_def, hDg, pow_zero, mul_one, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      simp [hi, leadPrincipal_apply, he0]
    · have hnot : ¬ (i = 0 ∨ j = 0) := not_or.mpr ⟨hi, hj⟩
      dsimp only [Matrix.of_apply]
      split_ifs with h1
      · exact absurd h1.1 hi
      · simp only [leadPrincipal_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.leadPrincipal_apply, PaperLib.Matrix.seqToeplitz_apply]
        obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hi)
        obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj)
        have hi'_lt : i' < n + 1 := by have := i.isLt; omega
        change D.entry i.val j.val =
          ∑ m : Fin (n + 1),
            D.entry (i.val - 1) m.val * if j.val - 1 ≤
                m.val then D.aSeq (m.val - (j.val - 1)) else 0
        rw [hi', hj', Nat.add_sub_cancel, Nat.add_sub_cancel]
        by_cases hji : j' ≤ i'
        · rw [D.entry_succ_succ_eq_sum_aSeq i' j',
            Fin.sum_univ_eq_sum_range (fun m ↦
              D.entry i' m * if j' ≤ m then D.aSeq (m - j') else 0) (n + 1)]
          have hsplit :
              ∑ m ∈ Finset.range (n + 1),
                D.entry i' m * (if j' ≤ m then D.aSeq (m - j') else 0) =
              ∑ m ∈ Finset.Ico j' (i' + 1), D.entry i' m * D.aSeq (m - j') := by
            have hsub_fin : Finset.Ico j' (i' + 1) ⊆ Finset.range (n + 1) := fun m hm ↦
              Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hi'_lt)
            rw [← Finset.sum_subset hsub_fin]
            · refine Finset.sum_congr rfl fun m hm ↦ ?_
              simp [(Finset.mem_Ico.mp hm).1]
            · intro m _ hnotIco
              rw [Finset.mem_Ico, not_and_or, not_lt] at hnotIco
              rcases hnotIco with hlt | hgt
              · simp [hlt]
              · rw [D.entry_eq_zero_of_lt (Nat.lt_of_succ_le hgt), zero_mul]
          rw [hsplit, Finset.sum_Ico_eq_sum_range,
            show i' + 1 - j' = i' - j' + 1 by omega]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Nat.add_sub_cancel_left, mul_comm]
        · have hij : i' < j' := Nat.lt_of_not_ge hji
          rw [D.entry_eq_zero_of_lt (Nat.succ_lt_succ hij)]
          symm
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hjm : j' ≤ m.val
          · rw [D.entry_eq_zero_of_lt (lt_of_lt_of_le hij hjm), zero_mul]
          · simp [hjm]

/-- **Chen–Liang–Wang $A$-Sequence Criterion (Lagrange Case)**: if `D = (1, f)` is a Lagrange
Riordan array over `ℝ` whose $A$-sequence `D.aSeq` is a Pólya frequency sequence, then `D.toMatrix`
is totally nonnegative. -/
theorem isTotallyNonneg_of_lagrange_isPolyaFreq_aSeq (D : RiordanArray ℝ) (hDg : D.g = 1)
    (ha : PaperLib.IsPolyaFreq D.aSeq) :
    D.toMatrix.IsTotallyNonneg := by
  have hT : (PaperLib.Matrix.seqToeplitz D.aSeq).IsTotallyNonneg :=
    (PaperLib.isPolyaFreq_iff D.aSeq).mp ha
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hT ⊢
  intro n
  induction n with
  | zero =>
    have h0 : D.toMatrix.leadPrincipal 0 = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.leadPrincipal_apply, toMatrix_apply, entry_diag, hDg]
    rw [h0]
    exact Matrix.IsTotallyNonneg.one
  | succ m ih =>
    change (D.leadPrincipal (m + 1)).IsTotallyNonneg
    rw [lagrange_leadPrincipal_succ_eq_blockOne_aSeq D hDg m]
    exact (ih.mul (hT m).transpose).blockOne

end RiordanArray

/-! ### 4. Canonical Witnesses and Sharpness Counterexamples -/

private lemma det_lowerOnes_submatrix_nonneg :
    ∀ (k : ℕ) (rows cols : Fin k → ℕ),
      StrictMono rows → StrictMono cols →
      0 ≤ ((Matrix.of fun i j : ℕ ↦ if j ≤ i then (1 : ℝ) else 0).submatrix rows cols).det
  | 0, _, _, _, _ => by simp
  | 1, rows, cols, _, _ => by
    rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    split_ifs <;> norm_num
  | r + 2, rows, cols, hr, hc => by
    let L : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
    let S := L.submatrix rows cols
    change 0 ≤ S.det
    by_cases h00 : rows 0 < cols 0
    · have hzero : S.det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun b ↦ ?_
        have hlt : rows 0 < cols b := lt_of_lt_of_le h00 (hc.monotone (Fin.zero_le b))
        simp [S, L, Nat.not_le.mpr hlt]
      rw [hzero]
    · by_cases h10 : cols 1 ≤ rows 0
      · have hzero : S.det = 0 := by
          have h01_lt : (0 : Fin (r + 2)) < 1 := by simp
          refine Matrix.det_zero_of_column_eq (i := 0) (j := 1) (ne_of_lt h01_lt) fun a ↦ ?_
          have h0a : cols 0 ≤ rows a :=
            le_trans (le_of_lt (hc h01_lt)) (le_trans h10 (hr.monotone (Fin.zero_le a)))
          have h1a : cols 1 ≤ rows a := le_trans h10 (hr.monotone (Fin.zero_le a))
          simp [S, L, h0a, h1a]
        rw [hzero]
      · rw [Matrix.det_succ_row_zero S, Finset.sum_eq_single 0]
        · have hS00 : S 0 0 = 1 := by
            simp [S, L, Nat.le_of_not_lt h00]
          have hsub : S.submatrix Fin.succ ((0 : Fin (r + 2)).succAbove) =
              L.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by
            ext a b
            simp [S, L]
          rw [Fin.val_zero, pow_zero, one_mul, hS00, one_mul, hsub]
          exact det_lowerOnes_submatrix_nonneg (r + 1) (rows ∘ Fin.succ) (cols ∘ Fin.succ)
            (hr.comp Fin.strictMono_succ) (hc.comp Fin.strictMono_succ)
        · intro j _ hj
          have hj1 : (1 : Fin (r + 2)) ≤ j := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)
          have hlt : rows 0 < cols j :=
            lt_of_lt_of_le (Nat.lt_of_not_ge h10) (hc.monotone hj1)
          simp [S, L, Nat.not_le.mpr hlt]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ 0))

/-- The constant all-ones sequence `n ↦ (1 : ℝ)` is a Pólya frequency sequence of infinite
order. -/
theorem isPolyaFreq_const_one : PaperLib.IsPolyaFreq (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isPolyaFreq_iff_isTotallyNonneg_lowerToeplitz]
  intro k rows cols hr hc
  exact det_lowerOnes_submatrix_nonneg k rows cols hr hc

/-- The Appell Riordan array `((1 - X)⁻¹, X)` of the formal geometric series `invOneSubX ℝ` (the
all-ones infinite lower-triangular Toeplitz matrix) is totally nonnegative. -/
theorem isTotallyNonneg_appellOf_invOneSubX :
    (RiordanArray.appellOf (invOneSubX ℝ) (by simp)).toMatrix.IsTotallyNonneg := by
  rw [RiordanArray.isTotallyNonneg_appellOf_iff]
  simpa using isPolyaFreq_const_one

/-- Sharpness witness: the generating series `1 + X² ∈ ℝ⟦X⟧` (whose polynomial `1 + X²` has purely
imaginary roots `±i`) does not have a Pólya frequency coefficient sequence. -/
theorem not_isPolyaFreq_coeff_one_add_X_sq :
    ¬ PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n (1 + PowerSeries.X ^ 2 : ℝ⟦X⟧)) := by
  intro hpf
  have hlc := hpf.logConcave (k := 1) le_rfl
  simp only [Nat.sub_self, Nat.reduceAdd, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow] at hlc
  norm_num at hlc

namespace RiordanArray

/-- Pascal's Riordan array `(1 / (1 - X), X / (1 - X))` over `ℝ` is totally nonnegative. -/
theorem isTotallyNonneg_pascal : (pascal ℝ).toMatrix.IsTotallyNonneg := by
  refine isTotallyNonneg_of_isPolyaFreq (pascal ℝ) ?_ ?_
  · simpa [pascal_g] using isPolyaFreq_const_one
  · have hshift := isPolyaFreq_const_one.shift 1
    convert hshift using 1
    ext n
    cases n with
    | zero => simp [pascal_f]
    | succ m => simp [pascal_f]

/-- The Lagrange part `(1, X · C(X))` of the Catalan Riordan array over `ℝ` is totally
nonnegative, since its $A$-sequence is the constant all-ones Pólya frequency sequence. -/
theorem isTotallyNonneg_catalan_lagrangePart :
    (catalan ℝ).lagrangePart.toMatrix.IsTotallyNonneg := by
  have ha : (catalan ℝ).lagrangePart.aSeq = fun _ ↦ (1 : ℝ) := by
    ext j
    have hinv : ((catalan ℝ).lagrangePart)⁻¹.f = ((catalan ℝ)⁻¹).f := by
      simp [inv_f, lagrangePart_f]
    rw [aSeq_def, aSeries_def, lagrangePart_f, hinv, ← aSeries_def, ← aSeq_def, aSeq_catalan]
  refine isTotallyNonneg_of_lagrange_isPolyaFreq_aSeq (catalan ℝ).lagrangePart
    (catalan ℝ).lagrangePart_g ?_
  rw [ha]
  exact isPolyaFreq_const_one

/-- The Catalan Riordan array `(C(X), X · C(X))` over `ℝ` is totally nonnegative. -/
theorem isTotallyNonneg_catalan : (catalan ℝ).toMatrix.IsTotallyNonneg := by
  have hsub : (catalan ℝ).toMatrix =
      (catalan ℝ).lagrangePart.toMatrix.submatrix (fun i ↦ i + 1) (fun j ↦ j + 1) := by
    ext n k
    simp only [toMatrix_apply, Matrix.submatrix_apply, entry_def, lagrangePart_g, lagrangePart_f,
      one_mul, catalan_g, catalan_f]
    rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
  rw [hsub]
  exact isTotallyNonneg_catalan_lagrangePart.submatrix
    (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)

/-- The multiplier series `X · C(X) = X + X² + 2 X³ + 5 X⁴ + ⋯` of `(catalan ℝ).lagrangePart` does
not have a Pólya frequency coefficient sequence, because `C₀ · C₂ = 1 · 2 > 1² = C₁²` violates
log-concavity. -/
theorem not_isPolyaFreq_coeff_f_catalan_lagrangePart :
    ¬ PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n (catalan ℝ).lagrangePart.f) := by
  intro hpf
  have hlc := hpf.logConcave (k := 2) (by decide)
  have hce (m : ℕ) :
      PowerSeries.coeff (m + 1) (catalan ℝ).lagrangePart.f = (catalan ℝ).entry m 0 := by
    rw [lagrangePart_f, catalan_f, PowerSeries.coeff_succ_X_mul, entry_def, catalan_g,
      pow_zero, mul_one]
  have hc1 : PowerSeries.coeff 1 (catalan ℝ).lagrangePart.f = 1 := by
    rw [hce 0, catalan_entry_of_le ℝ (Nat.zero_le 0)]
    norm_num
  have hc2 : PowerSeries.coeff 2 (catalan ℝ).lagrangePart.f = 1 := by
    rw [hce 1, catalan_entry_of_le ℝ (Nat.zero_le 1)]
    norm_num [Nat.choose]
  have hc3 : PowerSeries.coeff 3 (catalan ℝ).lagrangePart.f = 2 := by
    rw [hce 2, catalan_entry_of_le ℝ (Nat.zero_le 2)]
    norm_num [Nat.choose]
  rw [show 2 - 1 = 1 from rfl, show 2 + 1 = 3 from rfl, hc1, hc2, hc3] at hlc
  norm_num at hlc

/-- Converse failure for `isTotallyNonneg_of_lagrange_isPolyaFreq`: there exists a totally
nonnegative Lagrange Riordan array `D = (1, f)` over `ℝ` whose multiplier series `D.f` does not
have a Pólya frequency coefficient sequence. -/
theorem exists_lagrange_isTotallyNonneg_not_isPolyaFreq_coeff_f :
    ∃ D : RiordanArray ℝ,
      D.g = 1 ∧ D.toMatrix.IsTotallyNonneg ∧
        ¬ PaperLib.IsPolyaFreq (fun n ↦ PowerSeries.coeff n D.f) :=
  ⟨(catalan ℝ).lagrangePart, (catalan ℝ).lagrangePart_g,
    isTotallyNonneg_catalan_lagrangePart, not_isPolyaFreq_coeff_f_catalan_lagrangePart⟩

end RiordanArray

end Combinatorics
