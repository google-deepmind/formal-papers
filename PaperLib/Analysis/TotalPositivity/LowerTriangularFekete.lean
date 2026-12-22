module

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower-Triangular Fekete Criterion for Total Positivity

This module establishes structural determinant identities for lower-triangular matrices, the
three-term column-deletion Plücker identity with an arbitrary deleted row, Fekete's lemma for
rectangular `n × k` real matrices assuming positivity of minors on the first `k - 1` columns, and
the lower-triangular Fekete criterion for total nonnegativity (and positivity of all admissible
minors) of order `r` for both finite `Matrix (Fin N) (Fin N) ℝ` and infinite `Matrix ℕ ℕ ℝ`.

All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.IsAdmissibleMinor`, `Matrix.isAdmissibleMinor_def`, `Matrix.isAdmissibleMinor_iff`
* `Matrix.IsLowerTriangular.det_submatrix_eq_zero_of_lt`,
  `Matrix.IsLowerTriangular.det_submatrix_eq_zero_of_not_admissible`
* `Matrix.IsLowerTriangular.det_submatrix_eq_mul_of_cut`,
  `Matrix.IsLowerTriangular.det_submatrix_eq_mul_of_lt_succ`
* `Matrix.det_submatrix_delete_three_term`
* `Matrix.det_submatrix_pos_of_fekete`
* `Matrix.IsLowerTriangular.admissible_minor_pos_of_contiguous_pos`,
  `Matrix.IsLowerTriangular.isTotallyNonnegOfOrder_of_contiguous_pos`,
  `Matrix.IsLowerTriangular.admissible_minor_pos_nat_of_contiguous_pos`,
  `Matrix.IsLowerTriangular.isTotallyNonnegOfOrder_nat_of_contiguous_pos`
* Witnesses: `Matrix.lowerTriangularPascalThree`,
  `Matrix.exists_isLowerTriangular_isTotallyNonnegOfOrder_finThree`,
  `Matrix.exists_isLowerTriangular_posEntries_not_isTotallyNonnegOfOrder_two`

## References

* Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Admissible minors and lower-triangular structural zero lemmas -/

section AdmissibleAndZero

/-- A pair of `k`-tuples of row and column indices `(rows, cols)` is **admissible** (for a
lower-triangular matrix) if `cols a ≤ rows a` for every `a : Fin k`. -/
def IsAdmissibleMinor {ι : Type*} [LE ι] {k : ℕ} (rows cols : Fin k → ι) : Prop :=
  ∀ a : Fin k, cols a ≤ rows a

/-- Definitional characterization of `Matrix.IsAdmissibleMinor`. -/
theorem isAdmissibleMinor_def {ι : Type*} [LE ι] {k : ℕ} (rows cols : Fin k → ι) :
    IsAdmissibleMinor rows cols ↔ ∀ a : Fin k, cols a ≤ rows a := Iff.rfl

/-- Characterization of `Matrix.IsAdmissibleMinor`. -/
@[simp, grind =]
theorem isAdmissibleMinor_iff {ι : Type*} [LE ι] {k : ℕ} (rows cols : Fin k → ι) :
    IsAdmissibleMinor rows cols ↔ ∀ a : Fin k, cols a ≤ rows a := Iff.rfl

/-- In a lower-triangular matrix `M`, any minor with strictly increasing row and column indices
satisfying `rows a < cols a` for some index `a` vanishes identically. -/
theorem IsLowerTriangular.det_submatrix_eq_zero_of_lt {ι R : Type*} [LinearOrder ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {k : ℕ} {rows cols : Fin k → ι}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {a : Fin k} (ha : rows a < cols a) :
    (M.submatrix rows cols).det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i : Fin k, a ≤ i ∧ σ i ≤ a := by
    by_contra hno
    push Not at hno
    have hsub : Finset.image σ (Finset.Ici a) ⊆ Finset.Ioi a := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_Ioi.mpr (hno i (Finset.mem_Ici.mp hi))
    have hle : (Finset.Ici a).card ≤ (Finset.Ioi a).card := by
      simpa [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card hsub
    have hlt : (Finset.Ioi a).card < (Finset.Ici a).card :=
      Finset.card_lt_card ⟨fun x hx ↦ Finset.mem_Ici.mpr (le_of_lt (Finset.mem_Ioi.mp hx)),
        fun h ↦ lt_irrefl a (Finset.mem_Ioi.mp (h (Finset.mem_Ici.mpr le_rfl)))⟩
    exact not_lt_of_ge hle hlt
  obtain ⟨i, hai, hσa⟩ := hex
  have hlt : rows (σ i) < cols i :=
    lt_of_le_of_lt (hrows.monotone hσa) (lt_of_lt_of_le ha (hcols.monotone hai))
  have hzero : (M.submatrix rows cols) (σ i) i = 0 := hM hlt
  have hprod : (∏ j : Fin k, (M.submatrix rows cols) (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  rw [hprod, smul_zero]

/-- In a lower-triangular matrix `M`, every non-admissible minor with strictly increasing row and
column indices vanishes. -/
theorem IsLowerTriangular.det_submatrix_eq_zero_of_not_admissible {ι R : Type*}
    [LinearOrder ι] [CommRing R] {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {k : ℕ}
    {rows cols : Fin k → ι} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hnot : ¬ IsAdmissibleMinor rows cols) :
    (M.submatrix rows cols).det = 0 := by
  rw [isAdmissibleMinor_iff] at hnot
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  exact hM.det_submatrix_eq_zero_of_lt hrows hcols ha

end AdmissibleAndZero

/-! ### 2. Zero-cut block factorization for lower-triangular minors -/

section ZeroCutFactorization

/-- If every row index in the first `a` rows is strictly smaller than every column index in the
last `b` columns, then the `(a + b) × (a + b)` minor of a lower-triangular matrix factors as the
product of the leading `a × a` and trailing `b × b` diagonal block minors. -/
theorem IsLowerTriangular.det_submatrix_eq_mul_of_cut {ι R : Type*} [LT ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {a b : ℕ} {rows cols : Fin (a + b) → ι}
    (hcut : ∀ (i : Fin a) (j : Fin b), rows (Fin.castAdd b i) < cols (Fin.natAdd a j)) :
    (M.submatrix rows cols).det =
      (M.submatrix (rows ∘ Fin.castAdd b) (cols ∘ Fin.castAdd b)).det *
        (M.submatrix (rows ∘ Fin.natAdd a) (cols ∘ Fin.natAdd a)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (M.submatrix rows cols)]
  have hblock :
      (M.submatrix rows cols).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks
          (M.submatrix (rows ∘ Fin.castAdd b) (cols ∘ Fin.castAdd b)) 0
          (M.submatrix (rows ∘ Fin.natAdd a) (cols ∘ Fin.castAdd b))
          (M.submatrix (rows ∘ Fin.natAdd a) (cols ∘ Fin.natAdd a)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [finSumFinEquiv_apply_left]
      | inr j =>
        simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          fromBlocks_apply₁₂]
        exact hM (hcut i j)
    | inr i =>
      cases y with
      | inl j => simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      | inr j => simp [finSumFinEquiv_apply_right]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂]

/-- Sharp single-inequality zero-cut factorization: for strictly increasing row and column
indices, a single strict inequality `rows l < cols (l + 1)` splits the minor into the product
of the leading `(l + 1) × (l + 1)` minor and the trailing `(m + 1) × (m + 1)` minor. -/
theorem IsLowerTriangular.det_submatrix_eq_mul_of_lt_succ {ι R : Type*} [LinearOrder ι]
    [CommRing R] {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {l m : ℕ}
    {rows cols : Fin ((l + 1) + (m + 1)) → ι} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hcut : rows ⟨l, by omega⟩ < cols ⟨l + 1, by omega⟩) :
    (M.submatrix rows cols).det =
      (M.submatrix (rows ∘ Fin.castAdd (m + 1)) (cols ∘ Fin.castAdd (m + 1))).det *
        (M.submatrix (rows ∘ Fin.natAdd (l + 1)) (cols ∘ Fin.natAdd (l + 1))).det := by
  refine hM.det_submatrix_eq_mul_of_cut fun i j ↦ ?_
  have hi : Fin.castAdd (m + 1) i ≤ (⟨l, by omega⟩ : Fin ((l + 1) + (m + 1))) := by
    change i.val ≤ l; omega
  have hj : (⟨l + 1, by omega⟩ : Fin ((l + 1) + (m + 1))) ≤ Fin.natAdd (l + 1) j := by
    change l + 1 ≤ l + 1 + j.val; omega
  exact lt_of_le_of_lt (hrows.monotone hi) (lt_of_lt_of_le hcut (hcols.monotone hj))

end ZeroCutFactorization

/-! ### 3. Three-term column-deletion Plücker identity -/

section PluckerDeletion

private lemma det_appendSingleLastCol {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.val + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma submatrix_appendSingle_dropFirstCol {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j
  simp only [submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : (Fin.last (s + 1)).succ = Fin.last (s + 2) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · have hcast : j'.castSucc.succ = j'.succ.castSucc := (Fin.succ_castSucc j').symm
    change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private lemma det_three_term_rows {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (s + 3) := q.castSucc.succ
  let M : Matrix (Fin (s + 3)) (Fin (s + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := Matrix.det_interiorCore_mul_det M
  have hcore : interiorCore M = B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ := by
    ext i j; simp only [interiorCore_apply, M, Matrix.of_apply, submatrix_apply]
    have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.succ_castSucc j).symm
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [hcast, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.val + 1 + (s + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol B p
  have hTL : M.submatrix (Fin.last (s + 2)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (s + 3)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + (s + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (s + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + 1 + (s + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (s + 3)).succAbove by
        ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.val + (s + 1))
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.val + 1 + (s + 2)) = σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 2) = q.val + (s + 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.val + 1 + (s + 1)) = -σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 1) = q.val + (s + 1) + 1 by omega, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  have hmul := congrArg (σ * ·) hDJ
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix p.succAbove id).det
      = (σ * σ) * _ := by rw [hσ_sq, one_mul]
    _ = σ * ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
          (σ * (B.submatrix p.succAbove id).det)) := by ring
    _ = σ * ((B.submatrix Fin.castSucc id).det *
          (σ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) -
        (-σ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) *
          (B.submatrix Fin.succ id).det) := hmul
    _ = (σ * σ) * ((B.submatrix Fin.castSucc id).det *
            ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
          (B.submatrix Fin.succ id).det *
            ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by ring
    _ = _ := by rw [hσ_sq, one_mul]

private lemma det_submatrix_delete_three_term_zero {ι κ R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix ι κ R) (rows : Fin (s + 2) → ι) (cols : Fin (s + 3) → κ) (q : Fin (s + 1)) :
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
          (cols ∘ Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix rows (cols ∘ Fin.succ)).det *
          (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
            (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
        (M.submatrix rows (cols ∘ Fin.castSucc)).det *
          (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
            (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
  let B : Matrix (Fin (s + 3)) (Fin (s + 2)) R := (M.submatrix rows cols)ᵀ
  have hid := det_three_term_rows B q
  have h1 : (B.submatrix q.castSucc.succ.succAbove id).det =
      (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h2 : (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det =
      (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
        (cols ∘ Fin.succ ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h3 : (B.submatrix Fin.castSucc id).det = (M.submatrix rows (cols ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h4 : ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det =
      (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
        (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h5 : (B.submatrix Fin.succ id).det = (M.submatrix rows (cols ∘ Fin.succ)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h6 : ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det =
      (M.submatrix (rows ∘ (0 : Fin (s + 2)).succAbove)
        (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [h1, h2, h3, h4, h5, h6] at hid
  rw [mul_comm]
  exact hid.trans (add_comm _ _)

private noncomputable def moveToZeroPerm {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases k k.succAbove) <| by
    rw [← Finite.injective_iff_bijective]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      exact (Fin.succAbove_ne k j' hij.symm).elim
    · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · exact (Fin.succAbove_ne k i' hij).elim
      · exact congrArg Fin.succ (k.succAbove_right_injective hij)

private lemma moveToZeroPerm_comp_zero_succAbove {n : ℕ} (k : Fin (n + 1)) :
    (moveToZeroPerm k : Fin (n + 1) → Fin (n + 1)) ∘ (0 : Fin (n + 1)).succAbove =
      k.succAbove := by
  ext i
  simp [moveToZeroPerm]

/-- Three-term positive-sign column-deletion Plücker identity over an arbitrary commutative ring
`R`: for an `(s + 2) × (s + 3)` submatrix, deleting an arbitrary row `k` and interior column
`q + 1` together with the two extreme columns `0` and `s + 2` satisfies the three-term
determinantal relation. -/
theorem det_submatrix_delete_three_term {ι κ R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix ι κ R) (rows : Fin (s + 2) → ι) (cols : Fin (s + 3) → κ)
    (k : Fin (s + 2)) (q : Fin (s + 1)) :
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix rows (cols ∘ Fin.succ)).det *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
        (M.submatrix rows (cols ∘ Fin.castSucc)).det *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
  let σ : Equiv.Perm (Fin (s + 2)) := moveToZeroPerm k
  have hcomp : (rows ∘ σ) ∘ (0 : Fin (s + 2)).succAbove = rows ∘ k.succAbove := by
    rw [Function.comp_assoc, moveToZeroPerm_comp_zero_succAbove]
  have hperm (c : Fin (s + 2) → κ) :
      (M.submatrix (rows ∘ σ) c).det =
        (Equiv.Perm.sign σ : R) * (M.submatrix rows c).det := by
    have hsub : M.submatrix (rows ∘ σ) c = (M.submatrix rows c).submatrix σ id := rfl
    rw [hsub, Matrix.det_permute]
  have hid := det_submatrix_delete_three_term_zero M (rows ∘ σ) cols q
  rw [hcomp, hperm, hperm, hperm] at hid
  set ε : R := (Equiv.Perm.sign σ : R)
  have hε_sq : ε * ε = 1 := by
    dsimp [ε]
    rw [← Int.cast_mul, ← Units.val_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hmul := congrArg (ε * ·) hid
  calc
    (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det *
        (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det
      = (ε * ε) * _ := by rw [hε_sq, one_mul]
    _ = ε * ((ε * (M.submatrix rows (cols ∘ q.castSucc.succ.succAbove)).det) *
          (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ Fin.castSucc)).det) := by ring
    _ = ε * ((ε * (M.submatrix rows (cols ∘ Fin.succ)).det) *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
          (ε * (M.submatrix rows (cols ∘ Fin.castSucc)).det) *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det) :=
          hmul
    _ = (ε * ε) * ((M.submatrix rows (cols ∘ Fin.succ)).det *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.castSucc ∘ q.succ.succAbove)).det +
          (M.submatrix rows (cols ∘ Fin.castSucc)).det *
            (M.submatrix (rows ∘ k.succAbove) (cols ∘ Fin.succ ∘ q.castSucc.succAbove)).det) := by
          ring
    _ = _ := by rw [hε_sq, one_mul]

end PluckerDeletion

/-! ### 4. Fekete's lemma for rectangular `n × k` matrices -/

section FeketeRectangular

private lemma strictMono_fin_step_le {m k : ℕ} {f : Fin (k + 1) → Fin m} (hf : StrictMono f)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) :
    (f ⟨a, by omega⟩).val + (b - a) ≤ (f ⟨b, by omega⟩).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hlt := hf (show (⟨a + d, by omega⟩ : Fin (k + 1)) < ⟨a + (d + 1), by omega⟩ by
      change a + d < a + (d + 1); omega)
    exact Nat.le_trans (Nat.succ_le_succ h1) hlt

private lemma exists_insert_strictMono {m s : ℕ} {f : Fin (s + 2) → Fin m}
    (hf : StrictMono f) (hspan : s + 1 < (f (Fin.last (s + 1))).val - (f 0).val) :
    ∃ (f' : Fin (s + 3) → Fin m) (q : Fin (s + 1)),
      StrictMono f' ∧ f' 0 = f 0 ∧ f' (Fin.last (s + 2)) = f (Fin.last (s + 1)) ∧
      f' ∘ q.castSucc.succ.succAbove = f := by
  have hgap : ∃ a : Fin (s + 1), (f a.castSucc).val + 1 < (f a.succ).val := by
    by_contra hall
    push Not at hall
    have hle : ∀ t : ℕ, (ht : t ≤ s + 1) → (f ⟨t, by omega⟩).val ≤ (f 0).val + t := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hall ⟨t, by omega⟩
        have hprev := ih (by omega)
        change (f ⟨t + 1, by omega⟩).val ≤ (f ⟨t, by omega⟩).val + 1 at hstep
        omega
    have hlast := hle (s + 1) le_rfl
    change (f (Fin.last (s + 1))).val ≤ (f 0).val + (s + 1) at hlast
    omega
  obtain ⟨q, hq⟩ := hgap
  let f' : Fin (s + 3) → Fin m := fun i ↦
    if hlt : i.val < q.val + 1 then f ⟨i.val, by omega⟩
    else if heq : i.val = q.val + 1 then ⟨(f q.castSucc).val + 1, by omega⟩
    else f ⟨i.val - 1, by omega⟩
  have hmono : StrictMono f' := fun i j hij ↦ by
    have hval : i.val < j.val := hij
    simp only [f']
    split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
    · exact hf (show (⟨i.val, _⟩ : Fin (s + 2)) < ⟨j.val, _⟩ from hval)
    · have : (f ⟨i.val, by omega⟩).val ≤ (f q.castSucc).val :=
        hf.monotone (Nat.le_of_lt_succ hi1)
      change (f ⟨i.val, by omega⟩).val < (f q.castSucc).val + 1; omega
    · exact hf (show (⟨i.val, _⟩ : Fin (s + 2)) < ⟨j.val - 1, _⟩ by change i.val < j.val - 1; omega)
    · omega
    · omega
    · have := hf.monotone (show q.succ ≤ (⟨j.val - 1, by omega⟩ : Fin (s + 2)) by
        change q.val + 1 ≤ j.val - 1; omega)
      change (f q.castSucc).val + 1 < (f ⟨j.val - 1, by omega⟩).val; omega
    · omega
    · omega
    · exact hf (show (⟨i.val - 1, _⟩ : Fin (s + 2)) < ⟨j.val - 1, _⟩ by
        change i.val - 1 < j.val - 1; omega)
  refine ⟨f', q, hmono, by simp [f'], ?_, ?_⟩
  · simp only [f', Fin.val_last]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  · ext i
    simp only [Function.comp_apply, f']
    by_cases hlt : i.castSucc < q.castSucc.succ
    · have hval : i.val < q.val + 1 := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [hval]
    · have hge : q.castSucc.succ ≤ i.castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hval : q.val + 1 ≤ i.val := hge
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]; simp

private lemma strictMono_contiguous_of_span_le {m s : ℕ} {f : Fin (s + 2) → Fin m}
    (hf : StrictMono f) (hnot : ¬ s + 1 < (f (Fin.last (s + 1))).val - (f 0).val) :
    ∀ a : Fin (s + 2), (f a).val = (f 0).val + a.val := fun a ↦ by
  have h1 := strictMono_fin_step_le hf (Nat.zero_le a.val) (by omega)
  have h2 := strictMono_fin_step_le hf (show a.val ≤ s + 1 by omega) le_rfl
  change (f 0).val + (a.val - 0) ≤ (f a).val at h1
  change (f a).val + (s + 1 - a.val) ≤ (f (Fin.last (s + 1))).val at h2
  omega

/-- Fekete's lemma for rectangular `n × k` real matrices: if every `(k - 1) × (k - 1)` minor on
the first `k - 1` columns is strictly positive and every contiguous `k × k` minor is strictly
positive, then every `k × k` minor is strictly positive. -/
theorem det_submatrix_pos_of_fekete {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hprev : ∀ ⦃rows : Fin (k - 1) → Fin n⦄, StrictMono rows →
      0 < (M.submatrix rows (fun j : Fin (k - 1) ↦ ⟨j.val, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
      0 < (M.submatrix (fun a : Fin k ↦ ⟨i₀ + a.val, by omega⟩) id).det) :
    ∀ ⦃rows : Fin k → Fin n⦄, StrictMono rows → 0 < (M.submatrix rows id).det := by
  match k with
  | 0 =>
    intro rows _
    rw [Matrix.det_isEmpty]
    exact zero_lt_one
  | 1 =>
    intro rows _
    have hi : (rows 0).val + 1 ≤ n := (rows 0).isLt
    have hmat : M.submatrix rows id =
        M.submatrix (fun a : Fin 1 ↦ ⟨(rows 0).val + a.val, by omega⟩) id := by
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      simp
    rw [hmat]
    exact hcontig hi
  | s + 2 =>
    have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin n⦄, StrictMono rows →
        (rows (Fin.last (s + 1))).val - (rows 0).val = d → 0 < (M.submatrix rows id).det := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro rows hrows hspan
        by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val
        · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono hrows hgt
          have hid := det_submatrix_delete_three_term Mᵀ id rows' (Fin.last (s + 1)) q
          have hT (r : Fin (s + 2) → Fin n) :
              (Mᵀ.submatrix id r).det = (M.submatrix r id).det := by
            rw [← Matrix.det_transpose]; rfl
          have hTprev (r : Fin (s + 1) → Fin n) :
              (Mᵀ.submatrix (id ∘ (Fin.last (s + 1)).succAbove) r).det =
                (M.submatrix r (fun j : Fin (s + 1) ↦ ⟨j.val, by omega⟩)).det := by
            rw [← Matrix.det_transpose]
            congr 1; ext i j; simp [Fin.succAbove_last]; rfl
          rw [hT, hT, hT, hTprev, hTprev, hTprev, hcomp] at hid
          have h1 : 0 < (M.submatrix (rows' ∘ Fin.succ ∘ Fin.castSucc)
              (fun j : Fin (s + 1) ↦ ⟨j.val, by omega⟩)).det :=
            hprev (hrows'.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc))
          have h2 : 0 < (M.submatrix (rows' ∘ Fin.castSucc ∘ q.succ.succAbove)
              (fun j : Fin (s + 1) ↦ ⟨j.val, by omega⟩)).det :=
            hprev (hrows'.comp (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove))
          have h3 : 0 < (M.submatrix (rows' ∘ Fin.succ ∘ q.castSucc.succAbove)
              (fun j : Fin (s + 1) ↦ ⟨j.val, by omega⟩)).det :=
            hprev (hrows'.comp (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove))
          have h4 : 0 < (M.submatrix (rows' ∘ Fin.succ) id).det := by
            have hlt_span : ((rows' ∘ Fin.succ) (Fin.last (s + 1))).val -
                ((rows' ∘ Fin.succ) 0).val < d := by
              have hgt0 : (rows 0).val < (rows' (0 : Fin (s + 2)).succ).val := by
                rw [← h0']; exact hrows' (Fin.succ_pos 0)
              have hle_last : (rows' (0 : Fin (s + 2)).succ).val ≤
                  (rows (Fin.last (s + 1))).val := by
                rw [← hlast']; exact hrows'.monotone (Fin.le_last _)
              change (rows' (Fin.last (s + 2))).val - (rows' (0 : Fin (s + 2)).succ).val < d
              rw [hlast']; omega
            exact ih _ hlt_span (hrows'.comp Fin.strictMono_succ) rfl
          have h5 : 0 < (M.submatrix (rows' ∘ Fin.castSucc) id).det := by
            have hlt_span : ((rows' ∘ Fin.castSucc) (Fin.last (s + 1))).val -
                ((rows' ∘ Fin.castSucc) 0).val < d := by
              have hlt_last :
                  (rows' (Fin.last (s + 1)).castSucc).val < (rows (Fin.last (s + 1))).val := by
                rw [← hlast']
                exact hrows' (show (Fin.last (s + 1)).castSucc < Fin.last (s + 2) by
                  change s + 1 < s + 2; omega)
              change (rows' (Fin.last (s + 1)).castSucc).val - (rows' 0).val < d
              rw [h0']; omega
            exact ih _ hlt_span (hrows'.comp Fin.strictMono_castSucc) rfl
          exact pos_of_mul_pos_left
            (hid ▸ add_pos (mul_pos h4 h2) (mul_pos h5 h3)) h1.le
        · have hrows_eq := strictMono_contiguous_of_span_le hrows hgt
          have hi : (rows 0).val + (s + 2) ≤ n := by
            have := hrows_eq (Fin.last (s + 1))
            have hlt := (rows (Fin.last (s + 1))).isLt
            simp only [Fin.val_last] at this
            omega
          have hmat : M.submatrix rows id =
              M.submatrix (fun a : Fin (s + 2) ↦ ⟨(rows 0).val + a.val, by omega⟩) id := by
            ext a b
            simp only [submatrix_apply, id_eq]
            congr 1; ext; exact hrows_eq a
          rw [hmat]
          exact hcontig hi
    intro rows hrows
    exact haux _ hrows rfl

end FeketeRectangular

/-! ### 5. Lower-triangular Fekete criterion (finite and infinite matrices) -/

section LowerTriangularFekete

private lemma strictMono_val_ge {N s : ℕ} {f : Fin s → Fin N} (hf : StrictMono f) (a : Fin s) :
    a.val ≤ (f a).val := by
  cases s with
  | zero => exact a.elim0
  | succ t =>
    have hstep := strictMono_fin_step_le hf (Nat.zero_le a.val) (by omega)
    change (f 0).val + (a.val - 0) ≤ (f a).val at hstep
    omega

private lemma admissible_minor_pos_contiguous_cols {N r s : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hprev : ∀ ⦃t : ℕ⦄, t < s → ∀ ⦃rows cols : Fin t → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det)
    (hcontig : ∀ ⦃t : ℕ⦄, 1 ≤ t → t ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + t ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin t ↦ ⟨n₀ + a.val, by omega⟩)
        (fun b : Fin t ↦ ⟨k₀ + b.val, by omega⟩)).det)
    {rows : Fin s → Fin N} (hrows : StrictMono rows) {k₀ : ℕ} (hkN : k₀ + s ≤ N)
    (hk0 : k₀ ≤ (rows ⟨0, by omega⟩).val) :
    0 < (M.submatrix rows (fun b : Fin s ↦ ⟨k₀ + b.val, by omega⟩)).det := by
  let A : Matrix (Fin (N - k₀)) (Fin s) ℝ :=
    M.submatrix (fun i : Fin (N - k₀) ↦ ⟨k₀ + i.val, by omega⟩)
      (fun j : Fin s ↦ ⟨k₀ + j.val, by omega⟩)
  have hA_prev : ∀ ⦃r' : Fin (s - 1) → Fin (N - k₀)⦄, StrictMono r' →
      0 < (A.submatrix r' (fun j : Fin (s - 1) ↦ ⟨j.val, by omega⟩)).det := by
    intro r' hr'
    let rowsM : Fin (s - 1) → Fin N := fun a ↦ ⟨k₀ + (r' a).val, by omega⟩
    let colsM : Fin (s - 1) → Fin N := fun b ↦ ⟨k₀ + b.val, by omega⟩
    have hsub : A.submatrix r' (fun j : Fin (s - 1) ↦ ⟨j.val, by omega⟩) =
        M.submatrix rowsM colsM := by
      ext a b; rfl
    rw [hsub]
    refine hprev (by omega) ?_ ?_ ?_
    · intro a b hab; exact Nat.add_lt_add_left (hr' hab) k₀
    · intro a b hab; exact Nat.add_lt_add_left hab k₀
    · intro a
      have hge := strictMono_val_ge hr' a
      change k₀ + a.val ≤ k₀ + (r' a).val
      omega
  have hA_contig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ N - k₀),
      0 < (A.submatrix (fun a : Fin s ↦ ⟨i₀ + a.val, by omega⟩) id).det := by
    intro i₀ hi
    have hsub : A.submatrix (fun a : Fin s ↦ ⟨i₀ + a.val, by omega⟩) id =
        M.submatrix (fun a : Fin s ↦ ⟨(k₀ + i₀) + a.val, by omega⟩)
          (fun b : Fin s ↦ ⟨k₀ + b.val, by omega⟩) := by
      ext a b; simp only [A, submatrix_apply, id_eq]; congr 1; ext; dsimp; omega
    rw [hsub]
    exact hcontig hs1 hsr (by omega) (by omega)
  let rowsA : Fin s → Fin (N - k₀) := fun a ↦ ⟨(rows a).val - k₀, by omega⟩
  have hrowsA : StrictMono rowsA := by
    intro a b hab
    have hlt : (rows a).val < (rows b).val := hrows hab
    have h0a : (rows ⟨0, by omega⟩).val ≤ (rows a).val := hrows.monotone (Nat.zero_le a.val)
    change (rows a).val - k₀ < (rows b).val - k₀
    omega
  have hmat : M.submatrix rows (fun b : Fin s ↦ ⟨k₀ + b.val, by omega⟩) =
      A.submatrix rowsA id := by
    ext a b
    have h0a : (rows ⟨0, by omega⟩).val ≤ (rows a).val := hrows.monotone (Nat.zero_le a.val)
    simp only [A, rowsA, submatrix_apply, id_eq]
    congr 1; ext; dsimp; omega
  rw [hmat]
  exact det_submatrix_pos_of_fekete hA_prev hA_contig hrowsA

/-- Lower-triangular Fekete criterion for strict positivity of admissible minors of a finite
`N × N` real matrix: if `M` is lower triangular and every contiguous `s × s` minor with
`1 ≤ s ≤ r` and starting column `k₀ ≤ n₀` is strictly positive, then every admissible minor of
order `s ≤ r` is strictly positive. -/
theorem IsLowerTriangular.admissible_minor_pos_of_contiguous_pos {N r : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.val, by omega⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.val, by omega⟩)).det) :
    ∀ ⦃s : ℕ⦄, s ≤ r → ∀ ⦃rows cols : Fin s → Fin N⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsr
    match s with
    | 0 =>
      intro rows cols _ _ _
      rw [Matrix.det_isEmpty]
      exact zero_lt_one
    | 1 =>
      intro rows cols _ _ hadm
      have hn : (rows 0).val + 1 ≤ N := (rows 0).isLt
      have hk : (cols 0).val ≤ (rows 0).val := hadm 0
      have hmat : M.submatrix rows cols =
          M.submatrix (fun a : Fin 1 ↦ ⟨(rows 0).val + a.val, by omega⟩)
            (fun b : Fin 1 ↦ ⟨(cols 0).val + b.val, by omega⟩) := by
        ext a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        simp
      rw [hmat]
      exact hcontig le_rfl hsr hn hk
    | t + 2 =>
      have hprev : ∀ ⦃u : ℕ⦄, u < t + 2 → ∀ ⦃rows cols : Fin u → Fin N⦄,
          StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
          0 < (M.submatrix rows cols).det :=
        fun u hu ↦ ih u hu (le_trans (le_of_lt hu) hsr)
      have haux : ∀ (d : ℕ) ⦃rows cols : Fin (t + 2) → Fin N⦄,
          StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
          (cols (Fin.last (t + 1))).val - (cols 0).val = d →
          0 < (M.submatrix rows cols).det := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro rows cols hrows hcols hadm hspan
          by_cases hcut : ∃ l : Fin (t + 1), rows l.castSucc < cols l.succ
          · obtain ⟨l, hl⟩ := hcut
            let e : Fin ((l.val + 1) + ((t - l.val) + 1)) ≃ Fin (t + 2) := finCongr (by omega)
            have hreidx : (M.submatrix rows cols).det =
                (M.submatrix (rows ∘ e) (cols ∘ e)).det := by
              rw [← Matrix.det_submatrix_equiv_self e (M.submatrix rows cols)]; rfl
            rw [hreidx]
            have hrows_e : StrictMono (rows ∘ e) := hrows.comp (fun a b hab ↦ hab)
            have hcols_e : StrictMono (cols ∘ e) := hcols.comp (fun a b hab ↦ hab)
            have hlt_e : (rows ∘ e) ⟨l.val, by omega⟩ < (cols ∘ e) ⟨l.val + 1, by omega⟩ := hl
            rw [hM.det_submatrix_eq_mul_of_lt_succ hrows_e hcols_e hlt_e]
            refine mul_pos ?_ ?_
            · exact hprev (by omega) (hrows_e.comp (Fin.strictMono_castAdd _))
                (hcols_e.comp (Fin.strictMono_castAdd _)) (fun a ↦ hadm _)
            · exact hprev (by omega) (hrows_e.comp (Fin.strictMono_natAdd _))
                (hcols_e.comp (Fin.strictMono_natAdd _)) (fun a ↦ hadm _)
          · push Not at hcut
            by_cases hgt : t + 1 < (cols (Fin.last (t + 1))).val - (cols 0).val
            · obtain ⟨cols', q, hcols', h0', hlast', hcomp⟩ :=
                exists_insert_strictMono hcols hgt
              have hcols'_succ_le : ∀ a : Fin (t + 2), cols' a.succ ≤ rows a := by
                intro a
                have hcmp : a.val < q.val ∨ a.val = q.val ∨ q.val < a.val := by omega
                rcases hcmp with hlt | heq | hgt'
                · have hidx : a.succ = (q.castSucc.succ).succAbove ⟨a.val + 1, by omega⟩ := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨a.val + 1, by omega⟩ :
                      Fin (t + 2)).castSucc < q.castSucc.succ by
                        change a.val + 1 < q.val + 1; omega)]
                    ext; simp
                  have hval : cols' a.succ = cols ⟨a.val + 1, by omega⟩ := by
                    rw [hidx, ← Function.comp_apply (f := cols'), hcomp]
                  rw [hval]
                  exact hcut ⟨a.val, by omega⟩
                · have hlt' : cols' a.succ < cols' q.succ.succ := by
                    apply hcols'
                    change a.val + 1 < q.val + 2; omega
                  have hidx : q.succ.succ = (q.castSucc.succ).succAbove q.succ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (show q.castSucc.succ ≤ q.succ.castSucc by
                      change q.val + 1 ≤ q.val + 1; omega)]
                  have hval : cols' q.succ.succ = cols q.succ := by
                    rw [hidx, ← Function.comp_apply (f := cols'), hcomp]
                  rw [hval] at hlt'
                  have ha_eq : a = q.castSucc := by ext; exact heq
                  rw [ha_eq] at hlt' ⊢
                  exact le_trans (le_of_lt hlt') (hcut q)
                · have hidx : a.succ = (q.castSucc.succ).succAbove a := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (show q.castSucc.succ ≤ a.castSucc by
                      change q.val + 1 ≤ a.val; omega)]
                  have hval : cols' a.succ = cols a := by
                    rw [hidx, ← Function.comp_apply (f := cols'), hcomp]
                  rw [hval]
                  exact hadm a
              have hcols'_cast_le : ∀ a : Fin (t + 2), cols' a.castSucc ≤ rows a := fun a ↦
                le_trans (hcols'.monotone (Fin.castSucc_le_succ a)) (hcols'_succ_le a)
              have hid := det_submatrix_delete_three_term M rows cols' 0 q
              rw [hcomp] at hid
              have hcore : 0 < (M.submatrix (rows ∘ (0 : Fin (t + 2)).succAbove)
                  (cols' ∘ Fin.succ ∘ Fin.castSucc)).det := by
                refine hprev (by omega)
                  (hrows.comp (0 : Fin (t + 2)).strictMono_succAbove)
                  (hcols'.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc)) (fun a ↦ ?_)
                exact le_trans (hcols'_succ_le a.castSucc)
                  (hrows.monotone (by change a.val ≤ a.val + 1; omega))
              have hsmall1 : 0 < (M.submatrix (rows ∘ (0 : Fin (t + 2)).succAbove)
                  (cols' ∘ Fin.castSucc ∘ q.succ.succAbove)).det := by
                refine hprev (by omega)
                  (hrows.comp (0 : Fin (t + 2)).strictMono_succAbove)
                  (hcols'.comp (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove))
                  (fun a ↦ ?_)
                have hle_idx : (q.succ.succAbove a).castSucc ≤ a.castSucc.succ := by
                  change (q.succ.succAbove a).val ≤ a.val + 1
                  by_cases hlt_a : a.castSucc < q.succ
                  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt_a]; simp
                  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt_a)]; simp
                exact le_trans (hcols'.monotone hle_idx)
                  (le_trans (hcols'_succ_le a.castSucc)
                    (hrows.monotone (by change a.val ≤ a.val + 1; omega)))
              have hsmall2 : 0 < (M.submatrix (rows ∘ (0 : Fin (t + 2)).succAbove)
                  (cols' ∘ Fin.succ ∘ q.castSucc.succAbove)).det := by
                refine hprev (by omega)
                  (hrows.comp (0 : Fin (t + 2)).strictMono_succAbove)
                  (hcols'.comp (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove))
                  (fun a ↦ ?_)
                have hsucc_eq : (q.castSucc.succAbove a).succ =
                    q.castSucc.succ.succAbove a.succ := by
                  by_cases hlt_a : a.castSucc < q.castSucc
                  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt_a,
                      Fin.succAbove_of_castSucc_lt _ _ (show a.succ.castSucc < q.castSucc.succ by
                        change a.val + 1 < q.val + 1; exact Nat.succ_lt_succ hlt_a)]
                    rfl
                  · have hge_a : q.castSucc ≤ a.castSucc := not_lt.mp hlt_a
                    rw [Fin.succAbove_of_le_castSucc _ _ hge_a,
                      Fin.succAbove_of_le_castSucc _ _ (show q.castSucc.succ ≤ a.succ.castSucc by
                        change q.val + 1 ≤ a.val + 1; exact Nat.succ_le_succ hge_a)]
                change cols' (q.castSucc.succAbove a).succ ≤ rows a.succ
                rw [hsucc_eq, ← Function.comp_apply (f := cols'), hcomp]
                exact hadm a.succ
              have hbig1 : 0 < (M.submatrix rows (cols' ∘ Fin.succ)).det := by
                have hlt_span : ((cols' ∘ Fin.succ) (Fin.last (t + 1))).val -
                    ((cols' ∘ Fin.succ) 0).val < d := by
                  have hgt0 : (cols 0).val < (cols' (0 : Fin (t + 2)).succ).val := by
                    rw [← h0']; exact hcols' (Fin.succ_pos 0)
                  have hle_last : (cols' (0 : Fin (t + 2)).succ).val ≤
                      (cols (Fin.last (t + 1))).val := by
                    rw [← hlast']; exact hcols'.monotone (Fin.le_last _)
                  change (cols' (Fin.last (t + 2))).val - (cols' (0 : Fin (t + 2)).succ).val < d
                  rw [hlast']; omega
                exact ihd _ hlt_span hrows (hcols'.comp Fin.strictMono_succ) hcols'_succ_le rfl
              have hbig2 : 0 < (M.submatrix rows (cols' ∘ Fin.castSucc)).det := by
                have hlt_span : ((cols' ∘ Fin.castSucc) (Fin.last (t + 1))).val -
                    ((cols' ∘ Fin.castSucc) 0).val < d := by
                  have hlt_last :
                      (cols' (Fin.last (t + 1)).castSucc).val < (cols (Fin.last (t + 1))).val := by
                    rw [← hlast']
                    exact hcols' (show (Fin.last (t + 1)).castSucc < Fin.last (t + 2) by
                      change t + 1 < t + 2; omega)
                  change (cols' (Fin.last (t + 1)).castSucc).val - (cols' 0).val < d
                  rw [h0']; omega
                exact ihd _ hlt_span hrows (hcols'.comp Fin.strictMono_castSucc) hcols'_cast_le rfl
              exact pos_of_mul_pos_left
                (hid ▸ add_pos (mul_pos hbig1 hsmall1) (mul_pos hbig2 hsmall2)) hcore.le
            · have hcols_eq := strictMono_contiguous_of_span_le hcols hgt
              have hkN : (cols 0).val + (t + 2) ≤ N := by
                have := hcols_eq (Fin.last (t + 1))
                have hlt := (cols (Fin.last (t + 1))).isLt
                simp only [Fin.val_last] at this
                omega
              have hmat : M.submatrix rows cols =
                  M.submatrix rows (fun b : Fin (t + 2) ↦ ⟨(cols 0).val + b.val, by omega⟩) := by
                ext a b
                simp only [submatrix_apply]
                congr 1; ext; exact hcols_eq b
              rw [hmat]
              exact admissible_minor_pos_contiguous_cols (by omega) hsr hprev hcontig hrows
                hkN (hadm 0)
      intro rows cols hrows hcols hadm
      exact haux _ hrows hcols hadm rfl

/-- Lower-triangular Fekete criterion for total nonnegativity of order `r` on a finite `N × N`
real matrix: positivity of all contiguous `s × s` minors with `1 ≤ s ≤ r` and `k₀ ≤ n₀` implies
`M.IsTotallyNonnegOfOrder r`. -/
theorem IsLowerTriangular.isTotallyNonnegOfOrder_of_contiguous_pos {N r : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ N) (hk : k₀ ≤ n₀),
      0 < (M.submatrix (fun a : Fin s ↦ ⟨n₀ + a.val, by omega⟩)
        (fun b : Fin s ↦ ⟨k₀ + b.val, by omega⟩)).det) :
    M.IsTotallyNonnegOfOrder r := by
  intro s hsr rows cols hrows hcols
  by_cases hadm : IsAdmissibleMinor rows cols
  · exact (hM.admissible_minor_pos_of_contiguous_pos hcontig hsr hrows hcols hadm).le
  · rw [hM.det_submatrix_eq_zero_of_not_admissible hrows hcols hadm]

/-- Lower-triangular Fekete criterion for strict positivity of admissible minors of an infinite
matrix `M : Matrix ℕ ℕ ℝ`. -/
theorem IsLowerTriangular.admissible_minor_pos_nat_of_contiguous_pos {r : ℕ}
    {M : Matrix ℕ ℕ ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (M.submatrix (fun a : Fin s ↦ n₀ + a.val) (fun b : Fin s ↦ k₀ + b.val)).det) :
    ∀ ⦃s : ℕ⦄, s ≤ r → ∀ ⦃rows cols : Fin s → ℕ⦄,
      StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (M.submatrix rows cols).det := by
  intro s hsr rows cols hrows hcols hadm
  match s with
  | 0 =>
    rw [Matrix.det_isEmpty]
    exact zero_lt_one
  | t + 1 =>
    let N : ℕ := rows (Fin.last t) + 1
    let MN : Matrix (Fin N) (Fin N) ℝ := M.submatrix Fin.val Fin.val
    have hMN : MN.IsLowerTriangular := fun i j hij ↦ hM hij
    have hMN_contig : ∀ ⦃u : ℕ⦄, 1 ≤ u → u ≤ r →
        ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + u ≤ N) (hk : k₀ ≤ n₀),
        0 < (MN.submatrix (fun a : Fin u ↦ ⟨n₀ + a.val, by omega⟩)
          (fun b : Fin u ↦ ⟨k₀ + b.val, by omega⟩)).det := by
      intro u hu1 hur n₀ k₀ hn hk
      exact hcontig hu1 hur hk
    let rows' : Fin (t + 1) → Fin N := fun a ↦
      ⟨rows a, Nat.lt_succ_of_le (hrows.monotone (Fin.le_last a))⟩
    let cols' : Fin (t + 1) → Fin N := fun a ↦
      ⟨cols a, Nat.lt_succ_of_le (le_trans (hadm a) (hrows.monotone (Fin.le_last a)))⟩
    have hsub : M.submatrix rows cols = MN.submatrix rows' cols' := rfl
    rw [hsub]
    exact hMN.admissible_minor_pos_of_contiguous_pos hMN_contig hsr
      (fun a b hab ↦ hrows hab) (fun a b hab ↦ hcols hab) (fun a ↦ hadm a)

/-- Lower-triangular Fekete criterion for total nonnegativity of order `r` on an infinite matrix
`M : Matrix ℕ ℕ ℝ`. -/
theorem IsLowerTriangular.isTotallyNonnegOfOrder_nat_of_contiguous_pos {r : ℕ}
    {M : Matrix ℕ ℕ ℝ} (hM : M.IsLowerTriangular)
    (hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ r → ∀ ⦃n₀ k₀ : ℕ⦄, k₀ ≤ n₀ →
      0 < (M.submatrix (fun a : Fin s ↦ n₀ + a.val) (fun b : Fin s ↦ k₀ + b.val)).det) :
    M.IsTotallyNonnegOfOrder r := by
  intro s hsr rows cols hrows hcols
  by_cases hadm : IsAdmissibleMinor rows cols
  · exact (hM.admissible_minor_pos_nat_of_contiguous_pos hcontig hsr hrows hcols hadm).le
  · rw [hM.det_submatrix_eq_zero_of_not_admissible hrows hcols hadm]

end LowerTriangularFekete

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The `3 × 3` lower-triangular Pascal matrix `[[1, 0, 0], [1, 1, 0], [1, 2, 1]]`. -/
def lowerTriangularPascalThree : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1, 1, 0; 1, 2, 1]

/-- Definitional equation for `Matrix.lowerTriangularPascalThree`. -/
theorem lowerTriangularPascalThree_def :
    lowerTriangularPascalThree = !![(1 : ℝ), 0, 0; 1, 1, 0; 1, 2, 1] := by
  rw [lowerTriangularPascalThree]

/-- Entrywise evaluation of `Matrix.lowerTriangularPascalThree`. -/
@[simp, grind =]
theorem lowerTriangularPascalThree_apply (i j : Fin 3) :
    lowerTriangularPascalThree i j = !![(1 : ℝ), 0, 0; 1, 1, 0; 1, 2, 1] i j := by
  rw [lowerTriangularPascalThree_def]

/-- Non-vacuity and sharpness witness on `Fin 3`: `Matrix.lowerTriangularPascalThree` is lower
triangular, totally nonnegative of order `3`, has strictly positive determinant on every
admissible minor of order `≤ 3`, and vanishes on a strictly increasing non-admissible `2 × 2`
minor. -/
theorem exists_isLowerTriangular_isTotallyNonnegOfOrder_finThree :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M.IsLowerTriangular ∧
      M.IsTotallyNonnegOfOrder 3 ∧
      (∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → Fin 3⦄,
        StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
        0 < (M.submatrix rows cols).det) ∧
      (∃ rows cols : Fin 2 → Fin 3,
        StrictMono rows ∧ StrictMono cols ∧ ¬ IsAdmissibleMinor rows cols ∧
        (M.submatrix rows cols).det = 0) := by
  have hM : lowerTriangularPascalThree.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> simp_all [lowerTriangularPascalThree_apply]
  have hcontig : ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ 3 →
      ∀ ⦃n₀ k₀ : ℕ⦄ (hn : n₀ + s ≤ 3) (hk : k₀ ≤ n₀),
        0 < (lowerTriangularPascalThree.submatrix (fun a : Fin s ↦ ⟨n₀ + a.val, by omega⟩)
          (fun b : Fin s ↦ ⟨k₀ + b.val, by omega⟩)).det := by
    intro s hs1 hs3 n₀ k₀ hn hk
    interval_cases s
    · rw [Matrix.det_unique]
      have hn3 : n₀ < 3 := by omega
      have hk3 : k₀ < 3 := by omega
      interval_cases n₀ <;> interval_cases k₀ <;> simp [lowerTriangularPascalThree_apply]
    · rw [Matrix.det_fin_two]
      have hn2 : n₀ ≤ 1 := by omega
      have hk2 : k₀ ≤ 1 := by omega
      interval_cases n₀ <;> interval_cases k₀ <;> simp [lowerTriangularPascalThree_apply]
    · have hn0 : n₀ = 0 := by omega
      have hk0 : k₀ = 0 := by omega
      subst hn0 hk0
      rw [Matrix.det_fin_three]
      simp [lowerTriangularPascalThree_apply]
  refine ⟨lowerTriangularPascalThree, hM,
    hM.isTotallyNonnegOfOrder_of_contiguous_pos hcontig,
    hM.admissible_minor_pos_of_contiguous_pos hcontig, ?_⟩
  refine ⟨![0, 2], ![1, 2], ?_, ?_, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro hadm
    have h0 := hadm 0
    simp at h0
  · rw [Matrix.det_fin_two]
    simp [lowerTriangularPascalThree_apply]

/-- Sharpness of the higher-order contiguous-minor hypothesis: a lower-triangular `3 × 3` matrix
with strictly positive entries on and below the diagonal need not be totally nonnegative of order
`2`. -/
theorem exists_isLowerTriangular_posEntries_not_isTotallyNonnegOfOrder_two :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      M.IsLowerTriangular ∧
      (∀ i j : Fin 3, j ≤ i → 0 < M i j) ∧
      ¬ M.IsTotallyNonnegOfOrder 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 2, 1, 1]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> simp_all [M]
  · intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [M]
  · intro htn
    have hdet := htn (k := 2) le_rfl (rows := ![1, 2]) (cols := ![0, 1])
      (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
      (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
    rw [Matrix.det_fin_two] at hdet
    norm_num [M] at hdet

end Witnesses

end Matrix
