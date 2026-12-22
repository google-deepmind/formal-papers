module

public import PaperLib.Analysis.TotalPositivity.Basic

import Mathlib.Tactic.Field

/-!
# Cauchon's Deleting Derivations Algorithm and Algebraic Invariants

Cauchon's deleting derivations algorithm on rectangular matrices (`Matrix.cauchonStep`,
`Matrix.cauchonAt`, `Matrix.cauchonMatrix`, `Matrix.cauchonOutput`), its explicit step-by-step
inverse (`Matrix.cauchonStepInv`, `Matrix.cauchonInvAt`, `Matrix.cauchonInverse`,
`Matrix.cauchonOutputEquiv`), entry-preservation and bottom-submatrix congruences, top–bottom
block decomposition and bottom-insertion invariance, and the algebraic row-level telescoping and
inverse-expansion identities.

## Main declarations

* Algorithm & inverse: `Matrix.cauchonStep`, `Matrix.cauchonStepInv`, `Matrix.cauchonRevIdx`,
  `Matrix.cauchonAt`, `Matrix.cauchonMatrix`, `Matrix.cauchonOutput`, `Matrix.cauchonInvAt`,
  `Matrix.cauchonInverse`, `Matrix.cauchonOutputEquiv`
* Step & algebraic API: `Matrix.cauchonStep_def`, `Matrix.cauchonStep_apply`,
  `Matrix.cauchonStep_zero_row`, `Matrix.cauchonStep_zero_col`, `Matrix.cauchonStep_inv`,
  `Matrix.cauchonStep_injective`, `Matrix.cauchonAt_injective`,
  `Matrix.cauchonOutput_injective`, `Matrix.cauchonAt_eq_of_ge_mul`,
  `Matrix.cauchonAt_apply_eq_cauchonOutput_of_revIdx_le`,
  `Matrix.cauchonMatrix_apply_eq_cauchonOutput_of_ge`, `Matrix.cauchonAt_submatrix_succ`,
  `Matrix.cauchonAt_submatrix_bottom_eq_cauchonOutput`,
  `Matrix.cauchonMatrix_apply_eq_rowStart_sub`,
  `Matrix.cauchonAt_rowEnd_apply_eq_rowStart_sub`, `Matrix.rowStart_apply_eq_sum_rowEnd`
* Top–bottom block decomposition & bottom insertion: `Matrix.cauchonAt_top_of_ge`,
  `Matrix.cauchonOutput_top_submatrix`, `Matrix.cauchonAt_eq_of_bottom_insert`,
  `Matrix.cauchonAt_top_submatrix_eq_of_bottom_insert`

## References

* Karel Casteels, *Scaffoldings of Totally Positive Matrices and Line Insertion*,
  arXiv:2109.06369 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Cauchon step, reverse indexing, trajectories, and explicit inversion -/

section CauchonDefs

variable {m n : ℕ} {R : Type*} [Field R]

/-- Single deleting-derivations pivot step of Cauchon's algorithm at pivot `(i, j)` on
`A : Matrix (Fin m) (Fin n) R`, subtracting `A k j * (A i j)⁻¹ * A i l` from entries `(k, l)`
strictly above and to the left of `(i, j)` (`k < i ∧ l < j`). -/
def cauchonStep (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun k l ↦ if k < i ∧ l < j then A k l - A k j * (A i j)⁻¹ * A i l else A k l

theorem cauchonStep_def (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    cauchonStep i j A =
      Matrix.of fun k l ↦ if k < i ∧ l < j then A k l - A k j * (A i j)⁻¹ * A i l else A k l :=
  rfl

@[simp, grind =]
theorem cauchonStep_apply (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R)
    (k : Fin m) (l : Fin n) :
    cauchonStep i j A k l =
      if k < i ∧ l < j then A k l - A k j * (A i j)⁻¹ * A i l else A k l := rfl

theorem cauchonStep_apply_of_lt {i : Fin m} {j : Fin n} (A : Matrix (Fin m) (Fin n) R)
    {k : Fin m} {l : Fin n} (hk : k < i) (hl : l < j) :
    cauchonStep i j A k l = A k l - A k j * (A i j)⁻¹ * A i l := by
  simp [hk, hl]

theorem cauchonStep_apply_of_le_row {i : Fin m} (j : Fin n) (A : Matrix (Fin m) (Fin n) R)
    {k : Fin m} (l : Fin n) (hk : i ≤ k) :
    cauchonStep i j A k l = A k l := by
  simp [hk.not_gt]

theorem cauchonStep_apply_of_le_col (i : Fin m) {j : Fin n} (A : Matrix (Fin m) (Fin n) R)
    (k : Fin m) {l : Fin n} (hl : j ≤ l) :
    cauchonStep i j A k l = A k l := by
  simp [hl.not_gt]

theorem cauchonStep_of_row_eq_zero {i : Fin m} (hi : i.val = 0) (j : Fin n)
    (A : Matrix (Fin m) (Fin n) R) : cauchonStep i j A = A := by
  ext k l; simp [show ¬ k < i from fun h ↦ by change k.val < i.val at h; omega]

theorem cauchonStep_of_col_eq_zero (i : Fin m) {j : Fin n} (hj : j.val = 0)
    (A : Matrix (Fin m) (Fin n) R) : cauchonStep i j A = A := by
  ext k l; simp [show ¬ l < j from fun h ↦ by change l.val < j.val at h; omega]

@[simp]
theorem cauchonStep_zero_row [NeZero m] (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    cauchonStep 0 j A = A :=
  cauchonStep_of_row_eq_zero rfl j A

@[simp]
theorem cauchonStep_zero_col [NeZero n] (i : Fin m) (A : Matrix (Fin m) (Fin n) R) :
    cauchonStep i 0 A = A :=
  cauchonStep_of_col_eq_zero i rfl A

/-- Fractional `2 × 2` determinant form of `cauchonStep` when the pivot `A i j` is nonzero. -/
theorem cauchonStep_apply_eq_div {i : Fin m} {j : Fin n} {A : Matrix (Fin m) (Fin n) R}
    (hij : A i j ≠ 0) {k : Fin m} {l : Fin n} (hk : k < i) (hl : l < j) :
    cauchonStep i j A k l = (A k l * A i j - A k j * A i l) / A i j := by
  rw [cauchonStep_apply_of_lt A hk hl]
  field_simp

/-- Inverse Cauchon step at pivot `(i, j)`, adding `B k j * (B i j)⁻¹ * B i l` back to entries
`(k, l)` with `k < i` and `l < j`. -/
def cauchonStepInv (i : Fin m) (j : Fin n) (B : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun k l ↦ if k < i ∧ l < j then B k l + B k j * (B i j)⁻¹ * B i l else B k l

theorem cauchonStepInv_def (i : Fin m) (j : Fin n) (B : Matrix (Fin m) (Fin n) R) :
    cauchonStepInv i j B =
      Matrix.of fun k l ↦ if k < i ∧ l < j then B k l + B k j * (B i j)⁻¹ * B i l else B k l :=
  rfl

@[simp, grind =]
theorem cauchonStepInv_apply (i : Fin m) (j : Fin n) (B : Matrix (Fin m) (Fin n) R)
    (k : Fin m) (l : Fin n) :
    cauchonStepInv i j B k l =
      if k < i ∧ l < j then B k l + B k j * (B i j)⁻¹ * B i l else B k l := rfl

/-- Applying `cauchonStepInv i j` after `cauchonStep i j` recovers the original matrix. -/
@[simp]
theorem cauchonStep_inv (i : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) R) :
    cauchonStepInv i j (cauchonStep i j A) = A := by
  ext k l
  by_cases h : k < i ∧ l < j <;> simp [h]

/-- Applying `cauchonStep i j` after `cauchonStepInv i j` recovers the original matrix. -/
@[simp]
theorem cauchonStep_cauchonStepInv (i : Fin m) (j : Fin n) (B : Matrix (Fin m) (Fin n) R) :
    cauchonStep i j (cauchonStepInv i j B) = B := by
  ext k l
  by_cases h : k < i ∧ l < j <;> simp [h, cauchonStepInv_apply]

/-- Fractional recovery of `A k l` from `B = cauchonStep i j A` when `A i j ≠ 0`. -/
theorem cauchonStep_inv_eq_div {i : Fin m} {j : Fin n} {A : Matrix (Fin m) (Fin n) R}
    (hij : A i j ≠ 0) {k : Fin m} {l : Fin n} (hk : k < i) (hl : l < j) :
    (cauchonStep i j A k l * cauchonStep i j A i j +
        cauchonStep i j A k j * cauchonStep i j A i l) / cauchonStep i j A i j = A k l := by
  rw [cauchonStep_apply_of_lt A hk hl, cauchonStep_apply_of_le_row j A j le_rfl,
    cauchonStep_apply_of_le_col i A k le_rfl, cauchonStep_apply_of_le_row j A l le_rfl]
  field_simp
  ring

/-- Each Cauchon pivot step `cauchonStep i j` is injective. -/
theorem cauchonStep_injective (i : Fin m) (j : Fin n) :
    Function.Injective (cauchonStep (m := m) (n := n) (R := R) i j) := by
  intro A₁ A₂ h
  have h' := congrArg (cauchonStepInv i j) h
  simpa using h'

/-- Reverse lexicographic step index `cauchonRevIdx i j = (m - 1 - i) * n + (n - 1 - j)`,
mapping `(m - 1, n - 1) ↦ 0` and `(0, 0) ↦ m * n - 1`. -/
def cauchonRevIdx {m n : ℕ} (i : Fin m) (j : Fin n) : ℕ :=
  (m - 1 - i.val) * n + (n - 1 - j.val)

theorem cauchonRevIdx_def {m n : ℕ} (i : Fin m) (j : Fin n) :
    cauchonRevIdx i j = (m - 1 - i.val) * n + (n - 1 - j.val) := rfl

theorem cauchonRevIdx_lt_mul {m n : ℕ} (i : Fin m) (j : Fin n) :
    cauchonRevIdx i j < m * n := by
  have hi : i.val < m := i.isLt
  have hj : j.val < n := j.isLt
  have h1 : (m - 1 - i.val) * n ≤ (m - 1) * n := Nat.mul_le_mul_right n (by omega)
  have h2 : (m - 1) * n + n = m * n := by
    calc (m - 1) * n + n = (m - 1 + 1) * n := by ring
      _ = m * n := by rw [Nat.sub_add_cancel (by omega)]
  dsimp [cauchonRevIdx]; omega

theorem cauchonRevIdx_div {m n : ℕ} (i : Fin m) (j : Fin n) :
    cauchonRevIdx i j / n = m - 1 - i.val := by
  have hj : n - 1 - j.val < n := by have := j.isLt; omega
  rw [cauchonRevIdx_def, Nat.add_comm, Nat.add_mul_div_right _ _ j.pos, Nat.div_eq_of_lt hj,
    Nat.zero_add]

theorem cauchonRevIdx_mod {m n : ℕ} (i : Fin m) (j : Fin n) :
    cauchonRevIdx i j % n = n - 1 - j.val := by
  have hj : n - 1 - j.val < n := by have := j.isLt; omega
  rw [cauchonRevIdx_def, mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem cauchonRevIdx_rowStart_le {m n : ℕ} (i : Fin m) (j : Fin n) :
    (m - 1 - i.val) * n ≤ cauchonRevIdx i j :=
  Nat.le_add_right _ _

theorem cauchonRevIdx_lt_rowEnd {m n : ℕ} (i : Fin m) (j : Fin n) :
    cauchonRevIdx i j < (m - 1 - i.val) * n + n := by
  have hj := j.isLt; dsimp [cauchonRevIdx]; omega

theorem cauchonRevIdx_le_iff {m n : ℕ} (i k : Fin m) (j l : Fin n) :
    cauchonRevIdx k l ≤ cauchonRevIdx i j ↔ i.val < k.val ∨ (k.val = i.val ∧ j.val ≤ l.val) := by
  have hi := i.isLt; have hk := k.isLt; have hj := j.isLt; have hl := l.isLt
  simp only [cauchonRevIdx_def]
  constructor
  · intro h
    by_cases hki : i.val < k.val
    · exact Or.inl hki
    · have hik : k.val ≤ i.val := not_lt.mp hki
      rcases lt_or_eq_of_le hik with hlt | heq
      · have hmul : (m - 1 - i.val + 1) * n ≤ (m - 1 - k.val) * n :=
          Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · refine Or.inr ⟨heq, ?_⟩
        rw [heq] at h; omega
  · rintro (hki | ⟨heq, hjl⟩)
    · have hmul : (m - 1 - k.val + 1) * n ≤ (m - 1 - i.val) * n :=
        Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [heq]; omega

theorem cauchonRevIdx_lt_iff {m n : ℕ} (i k : Fin m) (j l : Fin n) :
    cauchonRevIdx k l < cauchonRevIdx i j ↔ i.val < k.val ∨ (k.val = i.val ∧ j.val < l.val) := by
  have hi := i.isLt; have hk := k.isLt; have hj := j.isLt; have hl := l.isLt
  simp only [cauchonRevIdx_def]
  constructor
  · intro h
    by_cases hki : i.val < k.val
    · exact Or.inl hki
    · have hik : k.val ≤ i.val := not_lt.mp hki
      rcases lt_or_eq_of_le hik with hlt | heq
      · have hmul : (m - 1 - i.val + 1) * n ≤ (m - 1 - k.val) * n :=
          Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · refine Or.inr ⟨heq, ?_⟩
        rw [heq] at h; omega
  · rintro (hki | ⟨heq, hjl⟩)
    · have hmul : (m - 1 - k.val + 1) * n ≤ (m - 1 - i.val) * n :=
        Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [heq]; omega

theorem cauchonRevIdx_inj {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : cauchonRevIdx i₁ j₁ = cauchonRevIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 := cauchonRevIdx_le_iff i₂ i₁ j₂ j₁ |>.mp h.le
  have h2 := cauchonRevIdx_le_iff i₁ i₂ j₁ j₂ |>.mp h.ge
  rcases h1 with hlt1 | ⟨heq1, hle1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hle2⟩ <;>
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem cauchonAt_rowLt {m n s : ℕ} (h : s < m * n) : m - 1 - s / n < m :=
  have hq : s / n < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hq) zero_lt_one)

theorem cauchonAt_colLt {m n s : ℕ} (h : s < m * n) : n - 1 - s % n < n :=
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn zero_lt_one)

/-- State of Cauchon's deleting derivations algorithm on `X : Matrix (Fin m) (Fin n) R` after `s`
reverse-lexicographic pivot steps (frozen once `m * n ≤ s`). -/
def cauchonAt (X : Matrix (Fin m) (Fin n) R) : ℕ → Matrix (Fin m) (Fin n) R
  | 0 => X
  | s + 1 =>
    if h : s < m * n then
      cauchonStep ⟨m - 1 - s / n, cauchonAt_rowLt h⟩ ⟨n - 1 - s % n, cauchonAt_colLt h⟩
        (cauchonAt X s)
    else cauchonAt X s

@[simp]
theorem cauchonAt_zero (X : Matrix (Fin m) (Fin n) R) : cauchonAt X 0 = X := rfl

theorem cauchonAt_succ_of_lt (X : Matrix (Fin m) (Fin n) R) {s : ℕ} (h : s < m * n) :
    cauchonAt X (s + 1) =
      cauchonStep ⟨m - 1 - s / n, cauchonAt_rowLt h⟩ ⟨n - 1 - s % n, cauchonAt_colLt h⟩
        (cauchonAt X s) := by
  rw [cauchonAt]; split_ifs; rfl

theorem cauchonAt_succ_of_ge (X : Matrix (Fin m) (Fin n) R) {s : ℕ} (h : m * n ≤ s) :
    cauchonAt X (s + 1) = cauchonAt X s := by
  rw [cauchonAt]; split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge h)
  · rfl

/-- Matrix `X^{(i, j)}` immediately before applying pivot `(i, j)` in Cauchon's algorithm. -/
def cauchonMatrix (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) R :=
  cauchonAt X (cauchonRevIdx i j)

theorem cauchonMatrix_def (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    cauchonMatrix X i j = cauchonAt X (cauchonRevIdx i j) := rfl

/-- Final output matrix `T = cauchonAt X (m * n)` of Cauchon's deleting derivations algorithm. -/
def cauchonOutput (X : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  cauchonAt X (m * n)

theorem cauchonOutput_def (X : Matrix (Fin m) (Fin n) R) :
    cauchonOutput X = cauchonAt X (m * n) := rfl

theorem cauchonAt_eq_of_ge_mul (X : Matrix (Fin m) (Fin n) R) {s : ℕ} (hs : m * n ≤ s) :
    cauchonAt X s = cauchonOutput X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, cauchonAt_succ_of_ge X (by omega)]
    exact ih (by omega)

theorem cauchonAt_succ_revIdx (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    cauchonAt X (cauchonRevIdx i j + 1) = cauchonStep i j (cauchonMatrix X i j) := by
  rw [cauchonAt_succ_of_lt X (cauchonRevIdx_lt_mul i j), cauchonMatrix_def]
  congr 1
  · ext
    change m - 1 - cauchonRevIdx i j / n = i.val
    rw [cauchonRevIdx_div]; have := i.isLt; omega
  · ext
    change n - 1 - cauchonRevIdx i j % n = j.val
    rw [cauchonRevIdx_mod]; have := j.isLt; omega

theorem cauchonMatrix_last_col (X : Matrix (Fin m) (Fin n) R) (i : Fin m) {j : Fin n}
    (hj : j.val + 1 = n) :
    cauchonMatrix X i j = cauchonAt X ((m - 1 - i.val) * n) := by
  rw [cauchonMatrix_def, cauchonRevIdx_def, show n - 1 - j.val = 0 by omega, Nat.add_zero]

theorem cauchonAt_rowEnd_eq_pred (X : Matrix (Fin m) (Fin n) R) (i : Fin m) (hn : 0 < n) :
    cauchonAt X ((m - 1 - i.val) * n + n) = cauchonAt X ((m - 1 - i.val) * n + (n - 1)) := by
  have hi := i.isLt
  have hrev : cauchonRevIdx i ⟨0, hn⟩ = (m - 1 - i.val) * n + (n - 1) := by
    simp [cauchonRevIdx_def]
  have heq : (m - 1 - i.val) * n + n = cauchonRevIdx i ⟨0, hn⟩ + 1 := by omega
  rw [heq, cauchonAt_succ_revIdx, cauchonStep_of_col_eq_zero i rfl, cauchonMatrix_def, hrev]

/-- Recursive reverse-Cauchon procedure undoing the first `s` steps on `M`. -/
def cauchonInvAt : ℕ → Matrix (Fin m) (Fin n) R → Matrix (Fin m) (Fin n) R
  | 0, M => M
  | s + 1, M =>
    if h : s < m * n then
      cauchonInvAt s (cauchonStepInv
        ⟨m - 1 - s / n, cauchonAt_rowLt h⟩ ⟨n - 1 - s % n, cauchonAt_colLt h⟩ M)
    else cauchonInvAt s M

@[simp]
theorem cauchonInvAt_zero (M : Matrix (Fin m) (Fin n) R) : cauchonInvAt 0 M = M := rfl

theorem cauchonInvAt_succ_of_lt {s : ℕ} (h : s < m * n) (M : Matrix (Fin m) (Fin n) R) :
    cauchonInvAt (s + 1) M =
      cauchonInvAt s (cauchonStepInv
        ⟨m - 1 - s / n, cauchonAt_rowLt h⟩ ⟨n - 1 - s % n, cauchonAt_colLt h⟩ M) := by
  rw [cauchonInvAt]; split_ifs; rfl

theorem cauchonInvAt_succ_of_ge {s : ℕ} (h : m * n ≤ s) (M : Matrix (Fin m) (Fin n) R) :
    cauchonInvAt (s + 1) M = cauchonInvAt s M := by
  rw [cauchonInvAt]; split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge h)
  · rfl

/-- Explicit inverse of `cauchonOutput`, recovering `X` from `cauchonOutput X`. -/
def cauchonInverse (T : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  cauchonInvAt (m * n) T

theorem cauchonInvAt_cauchonAt (X : Matrix (Fin m) (Fin n) R) (s : ℕ) :
    cauchonInvAt s (cauchonAt X s) = X := by
  induction s with
  | zero => rfl
  | succ s ih =>
    by_cases h : s < m * n
    · rw [cauchonInvAt_succ_of_lt h, cauchonAt_succ_of_lt X h, cauchonStep_inv]
      exact ih
    · rw [cauchonInvAt_succ_of_ge (not_lt.mp h), cauchonAt_succ_of_ge X (not_lt.mp h)]
      exact ih

theorem cauchonAt_cauchonInvAt {s : ℕ} (hs : s ≤ m * n) (M : Matrix (Fin m) (Fin n) R) :
    cauchonAt (cauchonInvAt s M) s = M := by
  induction s generalizing M with
  | zero => rfl
  | succ s ih =>
    have h : s < m * n := by omega
    rw [cauchonInvAt_succ_of_lt h, cauchonAt_succ_of_lt _ h, ih (by omega),
      cauchonStep_cauchonStepInv]

@[simp]
theorem cauchonInverse_cauchonOutput (X : Matrix (Fin m) (Fin n) R) :
    cauchonInverse (cauchonOutput X) = X :=
  cauchonInvAt_cauchonAt X (m * n)

@[simp]
theorem cauchonOutput_cauchonInverse (T : Matrix (Fin m) (Fin n) R) :
    cauchonOutput (cauchonInverse T) = T :=
  cauchonAt_cauchonInvAt le_rfl T

/-- `cauchonAt · s` is injective for every step count `s`. -/
theorem cauchonAt_injective (s : ℕ) :
    Function.Injective (fun X : Matrix (Fin m) (Fin n) R ↦ cauchonAt X s) := by
  intro X₁ X₂ h
  have h' := congrArg (cauchonInvAt s) h
  simpa [cauchonInvAt_cauchonAt] using h'

/-- `cauchonMatrix · i j` is injective for every pivot `(i, j)`. -/
theorem cauchonMatrix_injective (i : Fin m) (j : Fin n) :
    Function.Injective (fun X : Matrix (Fin m) (Fin n) R ↦ cauchonMatrix X i j) :=
  cauchonAt_injective (cauchonRevIdx i j)

/-- `cauchonOutput` is injective on `Matrix (Fin m) (Fin n) R` over any field `R`. -/
theorem cauchonOutput_injective :
    Function.Injective (cauchonOutput (m := m) (n := n) (R := R)) :=
  cauchonAt_injective (m * n)

/-- Cauchon's deleting derivations algorithm as an explicit bijection on `Matrix (Fin m) (Fin n) R`.
-/
noncomputable def cauchonOutputEquiv :
    Matrix (Fin m) (Fin n) R ≃ Matrix (Fin m) (Fin n) R where
  toFun := cauchonOutput
  invFun := cauchonInverse
  left_inv := cauchonInverse_cauchonOutput
  right_inv := cauchonOutput_cauchonInverse

@[simp]
theorem cauchonOutputEquiv_apply (X : Matrix (Fin m) (Fin n) R) :
    cauchonOutputEquiv X = cauchonOutput X := rfl

@[simp]
theorem cauchonOutputEquiv_symm_apply (T : Matrix (Fin m) (Fin n) R) :
    cauchonOutputEquiv.symm T = cauchonInverse T := rfl

end CauchonDefs

/-! ### 2. Algebraic invariants: frozen entries, bottom congruences, and row telescoping -/

section AlgebraicAPI

variable {m n : ℕ} {R : Type*} [Field R]

private lemma cauchonStep_preserves_of_revIdx_le {i k : Fin m} {j l : Fin n}
    (hle : cauchonRevIdx k l ≤ cauchonRevIdx i j) (A : Matrix (Fin m) (Fin n) R) :
    cauchonStep i j A k l = A k l := by
  rw [cauchonRevIdx_le_iff] at hle
  rw [cauchonStep_apply]
  split_ifs with h
  · rcases hle with hlt | ⟨heq, hle⟩
    · exact absurd h.1 (not_lt_of_ge hlt.le)
    · exact absurd h.2 (not_lt_of_ge hle)
  · rfl

/-- Once `cauchonRevIdx k l ≤ s`, entry `(k, l)` never changes at any step `t ≥ s`. -/
theorem cauchonAt_apply_eq_of_revIdx_le (X : Matrix (Fin m) (Fin n) R) {k : Fin m} {l : Fin n}
    {s t : ℕ} (hs : cauchonRevIdx k l ≤ s) (hst : s ≤ t) :
    cauchonAt X t k l = cauchonAt X s k l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    by_cases hlt : s + d < m * n
    · have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
      have hq : (s + d) / n < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr : (s + d) % n < n := Nat.mod_lt (s + d) hn
      let i' : Fin m := ⟨m - 1 - (s + d) / n, cauchonAt_rowLt hlt⟩
      let j' : Fin n := ⟨n - 1 - (s + d) % n, cauchonAt_colLt hlt⟩
      have hrev : cauchonRevIdx i' j' = s + d := by
        dsimp [cauchonRevIdx, i', j']
        rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt hq),
          Nat.sub_sub_self (Nat.le_sub_one_of_lt hr), mul_comm, Nat.div_add_mod]
      rw [cauchonAt_succ_of_lt X hlt]
      have hpres := cauchonStep_preserves_of_revIdx_le (i := i') (j := j') (k := k) (l := l)
        (by rw [hrev]; omega) (cauchonAt X (s + d))
      exact hpres.trans (ih (by omega))
    · rw [cauchonAt_succ_of_ge X (not_lt.mp hlt)]
      exact ih (by omega)

/-- Entries `(k, l)` with `cauchonRevIdx k l ≤ s` already equal their final `cauchonOutput` value.
-/
theorem cauchonAt_apply_eq_cauchonOutput_of_revIdx_le (X : Matrix (Fin m) (Fin n) R)
    {k : Fin m} {l : Fin n} {s : ℕ} (hs : cauchonRevIdx k l ≤ s) :
    cauchonAt X s k l = cauchonOutput X k l := by
  by_cases hsmn : s ≤ m * n
  · exact (cauchonAt_apply_eq_of_revIdx_le X hs hsmn).symm
  · rw [cauchonAt_eq_of_ge_mul X (le_of_not_ge hsmn)]

/-- Entries in rows `> i` or in row `i` at columns `≥ j` are frozen from `cauchonMatrix X i j`
onwards and equal their `cauchonOutput` value. -/
theorem cauchonMatrix_apply_eq_cauchonOutput_of_ge (X : Matrix (Fin m) (Fin n) R)
    {i k : Fin m} {j l : Fin n} (hge : i.val < k.val ∨ (k.val = i.val ∧ j.val ≤ l.val)) :
    cauchonMatrix X i j k l = cauchonOutput X k l :=
  cauchonAt_apply_eq_cauchonOutput_of_revIdx_le X ((cauchonRevIdx_le_iff i k j l).mpr hge)

/-- From step `s` with `cauchonRevIdx i j ≤ s` onwards, every entry `(k, l)` with `i < k` or
`(k = i ∧ j ≤ l)` equals `cauchonMatrix X i j k l`. -/
theorem cauchonAt_apply_eq_cauchonMatrix_of_ge (X : Matrix (Fin m) (Fin n) R)
    {i k : Fin m} {j l : Fin n} {s : ℕ} (hs : cauchonRevIdx i j ≤ s)
    (hge : i.val < k.val ∨ (k.val = i.val ∧ j.val ≤ l.val)) :
    cauchonAt X s k l = cauchonMatrix X i j k l := by
  rw [cauchonMatrix_apply_eq_cauchonOutput_of_ge X hge]
  exact cauchonAt_apply_eq_cauchonOutput_of_revIdx_le X
    (((cauchonRevIdx_le_iff i k j l).mpr hge).trans hs)

/-- From the start of row `k` (`(m - 1 - k.1) * n`) onwards, every entry `(k, l)` is frozen across
all later steps `t ≥ s`. -/
theorem cauchonAt_apply_eq_of_rowStart_le (X : Matrix (Fin m) (Fin n) R) {k : Fin m} (l : Fin n)
    {s t : ℕ} (hs : (m - 1 - k.val) * n ≤ s) (hst : s ≤ t) :
    cauchonAt X t k l = cauchonAt X s k l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    by_cases hlt : s + d < m * n
    · rw [cauchonAt_succ_of_lt X hlt]
      have hdiv : m - 1 - k.val ≤ (s + d) / n := by
        rw [Nat.le_div_iff_mul_le l.pos]
        exact hs.trans (Nat.le_add_right _ _)
      have hrow_le : (⟨m - 1 - (s + d) / n, cauchonAt_rowLt hlt⟩ : Fin m) ≤ k := by
        change m - 1 - (s + d) / n ≤ k.val
        have := k.isLt
        omega
      rw [cauchonStep_apply_of_le_row _ _ _ hrow_le, ih (Nat.le_add_right _ _)]
    · rw [cauchonAt_succ_of_ge X (not_lt.mp hlt), ih (Nat.le_add_right _ _)]

/-- From the start of row `i` (`(m - 1 - i) * n`) onwards, every row `k ≥ i` is frozen and equals
its final `cauchonOutput` row. -/
theorem cauchonAt_apply_eq_cauchonOutput_of_row_le (X : Matrix (Fin m) (Fin n) R)
    {i k : Fin m} (l : Fin n) {s : ℕ} (hk : i ≤ k) (hs : (m - 1 - i.val) * n ≤ s) :
    cauchonAt X s k l = cauchonOutput X k l := by
  have hk_start : (m - 1 - k.val) * n ≤ s := by
    have hmul : (m - 1 - k.val) * n ≤ (m - 1 - i.val) * n :=
      Nat.mul_le_mul_right n (Nat.sub_le_sub_left hk _)
    exact hmul.trans hs
  by_cases hsmn : s ≤ m * n
  · exact (cauchonAt_apply_eq_of_rowStart_le X l hk_start hsmn).symm
  · rw [cauchonAt_eq_of_ge_mul X (le_of_not_ge hsmn)]

/-- During the processing of row `i`, once `cauchonRevIdx i l ≤ s ≤ (m - 1 - i) * n + n`,
column `l` is frozen at its value in `cauchonMatrix X i l`. -/
theorem cauchonAt_apply_eq_cauchonMatrix_of_row_interval (X : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (k : Fin m) (l : Fin n) {s : ℕ}
    (hs1 : cauchonRevIdx i l ≤ s) (hs2 : s ≤ (m - 1 - i.val) * n + n) :
    cauchonAt X s k l = cauchonMatrix X i l k l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs1
  induction d with
  | zero => rfl
  | succ d ih =>
    have hrow_end_le : (m - 1 - i.val) * n + n ≤ m * n := by
      have := i.isLt
      calc (m - 1 - i.val) * n + n = (m - 1 - i.val + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
    have hlt : cauchonRevIdx i l + d < m * n := lt_of_lt_of_le (by omega) hrow_end_le
    rw [← Nat.add_assoc, cauchonAt_succ_of_lt X hlt]
    have hn : 0 < n := l.pos
    have hq_eq : (cauchonRevIdx i l + d) / n = m - 1 - i.val := by
      have hlo : (m - 1 - i.val) * n ≤ cauchonRevIdx i l + d :=
        (cauchonRevIdx_rowStart_le i l).trans (Nat.le_add_right _ _)
      have hhi : cauchonRevIdx i l + d < (m - 1 - i.val) * n + n := by omega
      have hdiv_ge : m - 1 - i.val ≤ (cauchonRevIdx i l + d) / n := by
        rw [Nat.le_div_iff_mul_le hn]; exact hlo
      have hdiv_lt : (cauchonRevIdx i l + d) / n < m - 1 - i.val + 1 := by
        rw [Nat.div_lt_iff_lt_mul hn]; linarith
      omega
    have hr_ge : n - 1 - l.val ≤ (cauchonRevIdx i l + d) % n := by
      have hdm : (m - 1 - i.val) * n + (cauchonRevIdx i l + d) % n =
          (m - 1 - i.val) * n + (n - 1 - l.val) + d := by
        calc (m - 1 - i.val) * n + (cauchonRevIdx i l + d) % n
            = n * ((cauchonRevIdx i l + d) / n) + (cauchonRevIdx i l + d) % n := by
              rw [hq_eq, Nat.mul_comm]
          _ = cauchonRevIdx i l + d := Nat.div_add_mod _ _
          _ = (m - 1 - i.val) * n + (n - 1 - l.val) + d := rfl
      omega
    rw [cauchonStep_apply_of_le_col]
    · exact ih (Nat.le_add_right _ _) (by omega)
    · change n - 1 - (cauchonRevIdx i l + d) % n ≤ l.val; omega

/-- Compatibility of `cauchonStep` with dropping the top row `0`. -/
theorem cauchonStep_succ_submatrix_succ {i : Fin m} {j : Fin n}
    (A : Matrix (Fin (m + 1)) (Fin n) R) :
    (cauchonStep i.succ j A).submatrix Fin.succ id =
      cauchonStep i j (A.submatrix Fin.succ id) := by
  ext k l; simp [Fin.succ_lt_succ_iff]

/-- Bottom-row congruence: for `s ≤ m * n`, running `cauchonAt` on `A` and dropping row `0`
equals running `cauchonAt` on `A.submatrix Fin.succ id`. -/
theorem cauchonAt_submatrix_succ (A : Matrix (Fin (m + 1)) (Fin n) R) {s : ℕ} (hs : s ≤ m * n) :
    (cauchonAt A s).submatrix Fin.succ id = cauchonAt (A.submatrix Fin.succ id) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hlt1 : s < (m + 1) * n := by
      have : m * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ m); omega
    have hlt2 : s < m * n := by omega
    rw [cauchonAt_succ_of_lt A hlt1, cauchonAt_succ_of_lt _ hlt2]
    have hdiv : s / n < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hrow : (⟨(m + 1) - 1 - s / n, cauchonAt_rowLt hlt1⟩ : Fin (m + 1)) =
        (⟨m - 1 - s / n, cauchonAt_rowLt hlt2⟩ : Fin m).succ :=
      Fin.ext (by simp; omega)
    rw [hrow, cauchonStep_succ_submatrix_succ, ih (by omega)]

/-- General bottom-`k` congruence along trajectories: for `k ≤ m` and `s ≤ (m - k) * n`,
restricting `cauchonAt X s` to rows `≥ k` equals `cauchonAt` of the bottom `(m - k) × n`
submatrix of `X`. -/
theorem cauchonAt_submatrix_bottom {k : ℕ} (X : Matrix (Fin m) (Fin n) R) (hk : k ≤ m)
    {s : ℕ} (hs : s ≤ (m - k) * n) :
    (cauchonAt X s).submatrix (fun a : Fin (m - k) ↦ ⟨k + a.val, by omega⟩) id =
      cauchonAt (X.submatrix (fun a : Fin (m - k) ↦ ⟨k + a.val, by omega⟩) id) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hlt2 : s < (m - k) * n := by omega
    have hlt1 : s < m * n :=
      lt_of_lt_of_le hlt2 (Nat.mul_le_mul_right n (Nat.sub_le m k))
    have hdiv : s / n < m - k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rw [cauchonAt_succ_of_lt X hlt1, cauchonAt_succ_of_lt _ hlt2]
    ext a l
    simp only [submatrix_apply, id_eq, cauchonStep_apply]
    have hlt_iff : (⟨k + a.val, by omega⟩ : Fin m) < ⟨m - 1 - s / n, cauchonAt_rowLt hlt1⟩ ↔
        a < ⟨(m - k) - 1 - s / n, cauchonAt_rowLt hlt2⟩ := by
      change k + a.val < m - 1 - s / n ↔ a.val < (m - k) - 1 - s / n; omega
    have hrow_lt : k + ((m - k) - 1 - s / n) < m :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) k)
        (by have := Nat.zero_lt_of_lt hdiv; omega)
    have hrow : (⟨k + ((m - k) - 1 - s / n), hrow_lt⟩ : Fin m) =
        ⟨m - 1 - s / n, cauchonAt_rowLt hlt1⟩ := Fin.ext (by simp; omega)
    have hih : ∀ (u : Fin (m - k)) (v : Fin n),
        cauchonAt (X.submatrix (fun a : Fin (m - k) ↦ ⟨k + a.val, by omega⟩) id) s u v =
          cauchonAt X s ⟨k + u.val, by omega⟩ v := fun u v ↦
      (congrArg (fun M : Matrix (Fin (m - k)) (Fin n) R ↦ M u v) (ih (by omega))).symm
    by_cases hrow_lt_cur : a < ⟨(m - k) - 1 - s / n, cauchonAt_rowLt hlt2⟩
    · have h1 : (⟨k + a.val, by omega⟩ : Fin m) < ⟨m - 1 - s / n, cauchonAt_rowLt hlt1⟩ :=
        hlt_iff.mpr hrow_lt_cur
      by_cases hcol_lt_cur : l < ⟨n - 1 - s % n, cauchonAt_colLt hlt2⟩
      · simp only [h1, hcol_lt_cur, and_self, ↓reduceIte, hrow_lt_cur]
        simp only [hih, ← hrow]
      · simp [h1, hrow_lt_cur, hcol_lt_cur, hih]
    · have h1 : ¬ ((⟨k + a.val, by omega⟩ : Fin m) < ⟨m - 1 - s / n, cauchonAt_rowLt hlt1⟩) :=
        fun h ↦ hrow_lt_cur (hlt_iff.mp h)
      simp [h1, hrow_lt_cur, hih]

/-- General bottom-`k` congruence at the end of rows `≥ k`: restricting `cauchonAt X ((m - k) * n)`
to rows `≥ k` equals `cauchonOutput` of the bottom `(m - k) × n` submatrix of `X`. -/
theorem cauchonAt_submatrix_bottom_eq_cauchonOutput {k : ℕ} (X : Matrix (Fin m) (Fin n) R)
    (hk : k ≤ m) :
    (cauchonAt X ((m - k) * n)).submatrix (fun a : Fin (m - k) ↦ ⟨k + a.val, by omega⟩) id =
      cauchonOutput (X.submatrix (fun a : Fin (m - k) ↦ ⟨k + a.val, by omega⟩) id) :=
  cauchonAt_submatrix_bottom X hk le_rfl

private lemma cauchonAt_rowStart_add_apply_row (X : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (d : ℕ) (l : Fin n) :
    cauchonAt X ((m - 1 - i.val) * n + d) i l = cauchonAt X ((m - 1 - i.val) * n) i l :=
  cauchonAt_apply_eq_of_rowStart_le X l le_rfl (Nat.le_add_right _ _)

private lemma cauchonAt_rowStart_add_apply_lt (X : Matrix (Fin m) (Fin n) R) (i : Fin m)
    {k : Fin m} (hk : k < i) :
    ∀ (d : ℕ) (l : Fin n) (hd1 : 1 ≤ d) (hd2 : d < n),
      (∀ t : Fin n, n - 1 - d < t.val → cauchonAt X ((m - 1 - i.val) * n) i t ≠ 0) →
      l.val ≤ n - 1 - d →
      cauchonAt X ((m - 1 - i.val) * n + d) k l =
        cauchonAt X ((m - 1 - i.val) * n) k l -
          cauchonAt X ((m - 1 - i.val) * n) k ⟨n - d, by omega⟩ *
            (cauchonAt X ((m - 1 - i.val) * n) i ⟨n - d, by omega⟩)⁻¹ *
            cauchonAt X ((m - 1 - i.val) * n) i l := by
  set Z := cauchonAt X ((m - 1 - i.val) * n)
  intro d
  induction d with
  | zero => intro _ hd1; omega
  | succ d ih =>
    intro l hd1 hd2 hrow hl
    rcases eq_or_lt_of_le (by omega : 0 ≤ d) with rfl | hd_pos
    · have hrow_end_le : (m - 1 - i.val) * n + n ≤ m * n := by
        have := i.isLt
        calc (m - 1 - i.val) * n + n = (m - 1 - i.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
      have hn : 0 < n := l.pos
      have hlt : (m - 1 - i.val) * n < m * n :=
        lt_of_lt_of_le (Nat.lt_add_of_pos_right hn) hrow_end_le
      conv_lhs => rw [Nat.zero_add]
      rw [cauchonAt_succ_of_lt X hlt]
      have hdiv : (m - 1 - i.val) * n / n = m - 1 - i.val := Nat.mul_div_left _ hn
      have hmod : (m - 1 - i.val) * n % n = 0 := Nat.mul_mod_left _ _
      have hi_eq : (⟨m - 1 - ((m - 1 - i.val) * n) / n, cauchonAt_rowLt hlt⟩ : Fin m) = i :=
        Fin.ext (by change m - 1 - _ = i.val; rw [hdiv]; have := i.isLt; omega)
      have hj_eq : (⟨n - 1 - ((m - 1 - i.val) * n) % n, cauchonAt_colLt hlt⟩ : Fin n) =
          ⟨n - 1, by omega⟩ := Fin.ext (by change n - 1 - _ = n - 1; rw [hmod, Nat.sub_zero])
      rw [hi_eq, hj_eq, cauchonStep_apply_of_lt _ hk (by change l.val < n - 1; omega)]
    · have hrow_end_le : (m - 1 - i.val) * n + n ≤ m * n := by
        have := i.isLt
        calc (m - 1 - i.val) * n + n = (m - 1 - i.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
      have hlt : (m - 1 - i.val) * n + d < m * n := by omega
      have hn : 0 < n := l.pos
      have hdiv : ((m - 1 - i.val) * n + d) / n = m - 1 - i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : ((m - 1 - i.val) * n + d) % n = d := by
        rw [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      let j_prev : Fin n := ⟨n - 1 - d, by omega⟩
      have hrow_prev : ∀ t : Fin n, n - 1 - d < t.val → Z i t ≠ 0 := fun t ht ↦
        hrow t (by omega)
      have hM_l := ih l hd_pos (by omega) hrow_prev (by omega)
      have hM_jp := ih j_prev hd_pos (by omega) hrow_prev (le_refl _)
      have hZjp : Z i j_prev ≠ 0 := hrow j_prev (by dsimp [j_prev]; omega)
      conv_lhs => rw [← Nat.add_assoc]
      rw [cauchonAt_succ_of_lt X hlt]
      have hi_eq : (⟨m - 1 - ((m - 1 - i.val) * n + d) / n, cauchonAt_rowLt hlt⟩ : Fin m) = i :=
        Fin.ext (by change m - 1 - _ = i.val; rw [hdiv]; have := i.isLt; omega)
      have hj_eq : (⟨n - 1 - ((m - 1 - i.val) * n + d) % n, cauchonAt_colLt hlt⟩ : Fin n) =
          j_prev := Fin.ext (by change n - 1 - _ = j_prev.val; rw [hmod])
      rw [hi_eq, hj_eq, cauchonStep_apply_of_lt _ hk (by change l.val < n - 1 - d; omega)]
      rw [hM_l, hM_jp, cauchonAt_rowStart_add_apply_row X i d j_prev,
        cauchonAt_rowStart_add_apply_row X i d l]
      have hjp_eq : (⟨n - (d + 1), by omega⟩ : Fin n) = j_prev :=
        Fin.ext (by change n - (d + 1) = j_prev.val; dsimp [j_prev]; omega)
      rw [hjp_eq]
      change (Z k l - Z k ⟨n - d, by omega⟩ * (Z i ⟨n - d, by omega⟩)⁻¹ * Z i l) -
          (Z k j_prev - Z k ⟨n - d, by omega⟩ * (Z i ⟨n - d, by omega⟩)⁻¹ * Z i j_prev) *
            (Z i j_prev)⁻¹ * Z i l =
        Z k l - Z k j_prev * (Z i j_prev)⁻¹ * Z i l
      field_simp
      ring

/-- **Telescoping row-level formula**: letting `Z = cauchonAt X ((m - 1 - i.1) * n)` be the
matrix right before processing row `i`, if all entries of row `i` strictly right of `j'` are
nonzero in `Z`, then for every `k < i` and `l ≤ j'` (with `j'.1 + 1 < n`),
`cauchonMatrix X i j' k l = Z k l - Z k (j' + 1) * (Z i (j' + 1))⁻¹ * Z i l`. -/
theorem cauchonMatrix_apply_eq_rowStart_sub (X : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (j' : Fin n) (hj' : j'.val + 1 < n)
    (hrow : ∀ t : Fin n, j' < t → cauchonAt X ((m - 1 - i.val) * n) i t ≠ 0)
    {k : Fin m} {l : Fin n} (hk : k < i) (hl : l ≤ j') :
    cauchonMatrix X i j' k l =
      cauchonAt X ((m - 1 - i.val) * n) k l -
        cauchonAt X ((m - 1 - i.val) * n) k ⟨j'.val + 1, hj'⟩ *
          (cauchonAt X ((m - 1 - i.val) * n) i ⟨j'.val + 1, hj'⟩)⁻¹ *
          cauchonAt X ((m - 1 - i.val) * n) i l := by
  have hd1 : 1 ≤ n - 1 - j'.val := by omega
  have hd2 : n - 1 - j'.val < n := by omega
  have hrev : cauchonRevIdx i j' = (m - 1 - i.val) * n + (n - 1 - j'.val) := rfl
  have hl' : l.val ≤ n - 1 - (n - 1 - j'.val) := by
    have : l.val ≤ j'.val := hl
    omega
  rw [cauchonMatrix_def, hrev]
  have h := cauchonAt_rowStart_add_apply_lt X i hk (n - 1 - j'.val) l hd1 hd2
    (fun t ht ↦ hrow t (by change j'.val < t.val; omega)) hl'
  have hjp : (⟨n - (n - 1 - j'.val), by omega⟩ : Fin n) = ⟨j'.val + 1, hj'⟩ :=
    Fin.ext (by change n - (n - 1 - j'.val) = j'.val + 1; have := j'.isLt; omega)
  rwa [hjp] at h

/-- Value of entry `(k, l)` (`k < i`, `l.1 + 1 < n`) at the end of processing row `i`,
`s = (m - 1 - i.1) * n + n`, in terms of `Z = cauchonAt X ((m - 1 - i.1) * n)`. -/
theorem cauchonAt_rowEnd_apply_eq_rowStart_sub (X : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (hrow : ∀ t : Fin n, cauchonAt X ((m - 1 - i.val) * n) i t ≠ 0)
    {k : Fin m} {l : Fin n} (hk : k < i) (hl : l.val + 1 < n) :
    cauchonAt X ((m - 1 - i.val) * n + n) k l =
      cauchonAt X ((m - 1 - i.val) * n) k l -
        cauchonAt X ((m - 1 - i.val) * n) k ⟨l.val + 1, hl⟩ *
          (cauchonAt X ((m - 1 - i.val) * n) i ⟨l.val + 1, hl⟩)⁻¹ *
          cauchonAt X ((m - 1 - i.val) * n) i l := by
  rw [cauchonAt_apply_eq_cauchonMatrix_of_row_interval X i k l (cauchonRevIdx_lt_rowEnd i l).le
    le_rfl]
  exact cauchonMatrix_apply_eq_rowStart_sub X i l hl (fun t _ ↦ hrow t) hk le_rfl

/-- Inverse row expansion: expressing `Z k l` (`k < i`) before row `i` as a positive-pivot sum of
entries of `M = cauchonAt X ((m - 1 - i.1) * n + n)` over columns `t ≥ l`. -/
theorem rowStart_apply_eq_sum_rowEnd (X : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (hrow : ∀ t : Fin n, cauchonAt X ((m - 1 - i.val) * n) i t ≠ 0)
    {k : Fin m} (hk : k < i) (l : Fin n) :
    cauchonAt X ((m - 1 - i.val) * n) k l =
      ∑ t ∈ Finset.Ici l,
        (cauchonAt X ((m - 1 - i.val) * n) i l *
          (cauchonAt X ((m - 1 - i.val) * n) i t)⁻¹) *
          cauchonAt X ((m - 1 - i.val) * n + n) k t := by
  set Z := cauchonAt X ((m - 1 - i.val) * n)
  set M := cauchonAt X ((m - 1 - i.val) * n + n)
  have haux : ∀ d : ℕ, ∀ l : Fin n, n - 1 - l.val = d →
      Z k l = ∑ t ∈ Finset.Ici l, (Z i l * (Z i t)⁻¹) * M k t := by
    intro d
    induction d with
    | zero =>
      intro l hd
      have hIci : Finset.Ici l = {l} := by
        ext t; simp only [Finset.mem_Ici, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext (by have := t.isLt; have := l.isLt; omega), fun h ↦ h ▸ le_rfl⟩
      have hM_last : M k l = Z k l := by
        dsimp [M, Z]
        rw [cauchonAt_apply_eq_cauchonMatrix_of_row_interval X i k l
            (cauchonRevIdx_lt_rowEnd i l).le le_rfl,
          cauchonMatrix_last_col X i (by have := l.isLt; omega)]
      rw [hIci, Finset.sum_singleton, hM_last, mul_inv_cancel₀ (hrow l), one_mul]
    | succ d ih =>
      intro l hd
      have hl : l.val + 1 < n := by have := l.isLt; omega
      let l' : Fin n := ⟨l.val + 1, hl⟩
      have hIci : Finset.Ici l = insert l (Finset.Ici l') := by
        ext t; simp only [Finset.mem_Ici, Finset.mem_insert]
        constructor
        · intro htl
          rcases eq_or_lt_of_le htl with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (show l'.val ≤ t.val from hlt)
        · rintro (rfl | htl)
          · exact le_rfl
          · exact le_trans (show l.val ≤ l'.val by dsimp [l']; omega) htl
      have hl_not : l ∉ Finset.Ici l' := by
        simp only [Finset.mem_Ici]; exact not_le_of_gt (show l.val < l'.val by dsimp [l']; omega)
      have hih := ih l' (by dsimp [l']; omega)
      have hsub := cauchonAt_rowEnd_apply_eq_rowStart_sub X i hrow hk hl
      have hZl' : Z i l' ≠ 0 := hrow l'
      have hZl : Z i l ≠ 0 := hrow l
      rw [hIci, Finset.sum_insert hl_not, mul_inv_cancel₀ hZl, one_mul]
      have hsum_eq : ∑ t ∈ Finset.Ici l', (Z i l * (Z i t)⁻¹) * M k t =
          (Z i l * (Z i l')⁻¹) * ∑ t ∈ Finset.Ici l', (Z i l' * (Z i t)⁻¹) * M k t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        field_simp
      rw [hsum_eq, ← hih]
      change Z k l = M k l + Z i l * (Z i l')⁻¹ * Z k l'
      rw [show M k l = Z k l - Z k l' * (Z i l')⁻¹ * Z i l from hsub]
      ring
  exact haux (n - 1 - l.val) l rfl

/-- **Top-block decomposition**: for `r ≤ m` and `t : ℕ`, running `t` additional Cauchon steps
after `s_r = (m - r) * n` on the top `r` rows of `X` equals running `t` Cauchon steps directly
on `X_top = (cauchonAt X ((m - r) * n)).submatrix (Fin.castLE hr) id`. -/
theorem cauchonAt_top_of_ge (X : Matrix (Fin m) (Fin n) R) {r : ℕ} (hr : r ≤ m) (t : ℕ) :
    (cauchonAt X ((m - r) * n + t)).submatrix (Fin.castLE hr) id =
      cauchonAt ((cauchonAt X ((m - r) * n)).submatrix (Fin.castLE hr) id) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc]
    by_cases ht : t < r * n
    · have hmn_eq : (m - r) * n + r * n = m * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr]
      have hlt : (m - r) * n + t < m * n := by
        rw [← hmn_eq]; exact Nat.add_lt_add_left ht _
      rw [cauchonAt_succ_of_lt X hlt, cauchonAt_succ_of_lt _ ht]
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
      have hdiv_eq : ((m - r) * n + t) / n = (m - r) + t / n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.add_comm]
      have hmod_eq : ((m - r) * n + t) % n = t % n := by
        rw [mul_comm _ n, Nat.mul_add_mod]
      have ht_div : t / n < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let ir : Fin r := ⟨r - 1 - t / n, cauchonAt_rowLt ht⟩
      let jn : Fin n := ⟨n - 1 - t % n, cauchonAt_colLt ht⟩
      have hrow_eq : (⟨m - 1 - ((m - r) * n + t) / n, cauchonAt_rowLt hlt⟩ : Fin m) =
          Fin.castLE hr ir := by
        ext
        change m - 1 - ((m - r) * n + t) / n = r - 1 - t / n
        rw [hdiv_eq]
        omega
      have hcol_eq : (⟨n - 1 - ((m - r) * n + t) % n, cauchonAt_colLt hlt⟩ : Fin n) = jn := by
        ext
        change n - 1 - ((m - r) * n + t) % n = n - 1 - t % n
        rw [hmod_eq]
      have hih : ∀ (a : Fin r) (l : Fin n),
          cauchonAt X ((m - r) * n + t) (Fin.castLE hr a) l =
            cauchonAt ((cauchonAt X ((m - r) * n)).submatrix (Fin.castLE hr) id) t a l :=
        fun a l ↦ congrArg (fun M : Matrix (Fin r) (Fin n) R ↦ M a l) ih
      ext a l
      simp only [submatrix_apply, id_eq]
      rw [hrow_eq, hcol_eq]
      by_cases ha : a < ir
      · have hca : Fin.castLE hr a < Fin.castLE hr ir := ha
        by_cases hl : l < jn
        · rw [cauchonStep_apply_of_lt _ hca hl, cauchonStep_apply_of_lt _ ha hl,
            hih a l, hih a jn, hih ir jn, hih ir l]
        · have hle : jn ≤ l := le_of_not_gt hl
          rw [cauchonStep_apply_of_le_col _ _ _ hle, cauchonStep_apply_of_le_col _ _ _ hle, hih a l]
      · have hle : ir ≤ a := le_of_not_gt ha
        have hcle : Fin.castLE hr ir ≤ Fin.castLE hr a := hle
        rw [cauchonStep_apply_of_le_row _ _ _ hcle, cauchonStep_apply_of_le_row _ _ _ hle, hih a l]
    · have hge_t : r * n ≤ t := le_of_not_gt ht
      have hmn_eq : (m - r) * n + r * n = m * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr]
      have hge_s : m * n ≤ (m - r) * n + t := by
        rw [← hmn_eq]; exact Nat.add_le_add_left hge_t _
      rw [cauchonAt_succ_of_ge X hge_s, cauchonAt_succ_of_ge _ hge_t, ih]

/-- The top `r` rows of `cauchonOutput X` equal `cauchonOutput` of the top `r` rows of
`cauchonAt X ((m - r) * n)`. -/
theorem cauchonOutput_top_submatrix (X : Matrix (Fin m) (Fin n) R) {r : ℕ} (hr : r ≤ m) :
    (cauchonOutput X).submatrix (Fin.castLE hr) id =
      cauchonOutput ((cauchonAt X ((m - r) * n)).submatrix (Fin.castLE hr) id) := by
  have hmn : (m - r) * n + r * n = m * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr]
  rw [cauchonOutput_def, cauchonOutput_def, ← hmn, cauchonAt_top_of_ge X hr (r * n)]

/-- **Bottom-insertion invariance**: if `X' : Matrix (Fin (m + 1)) (Fin n) R` is obtained from
`X : Matrix (Fin m) (Fin n) R` by inserting a row at index `k ≤ m` (`X' i.castSucc = X i` for
`i < k` and `X' i.succ = X i` for `k ≤ i`), then for every step `s ≤ (m - k) * n` (in particular
at `s = (m - k) * n`, after processing rows down through `k + 1` in `X'`), the top `k` rows and
bottom `m - k` rows of `cauchonAt X' s` agree identically with those of `cauchonAt X s`. -/
theorem cauchonAt_eq_of_bottom_insert (X : Matrix (Fin m) (Fin n) R)
    (X' : Matrix (Fin (m + 1)) (Fin n) R) {k : ℕ} (hk : k ≤ m)
    (htop : ∀ (i : Fin m), i.val < k → ∀ j, X' i.castSucc j = X i j)
    (hbot : ∀ (i : Fin m), k ≤ i.val → ∀ j, X' i.succ j = X i j)
    {s : ℕ} (hs : s ≤ (m - k) * n) :
    (∀ (i : Fin m), i.val < k → ∀ j, cauchonAt X' s i.castSucc j = cauchonAt X s i j) ∧
      (∀ (i : Fin m), k ≤ i.val → ∀ j, cauchonAt X' s i.succ j = cauchonAt X s i j) := by
  induction s with
  | zero => exact ⟨htop, hbot⟩
  | succ s ih =>
    obtain ⟨ih_top, ih_bot⟩ := ih (Nat.le_of_succ_le hs)
    have hlt_k : s < (m - k) * n := hs
    have hlt_m : s < m * n := lt_of_lt_of_le hlt_k (Nat.mul_le_mul_right n (Nat.sub_le m k))
    have hlt_m1 : s < (m + 1) * n :=
      lt_of_lt_of_le hlt_m (Nat.mul_le_mul_right n (Nat.le_succ m))
    have hdiv : s / n < m - k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    let ip : Fin m := ⟨m - 1 - s / n, cauchonAt_rowLt hlt_m⟩
    let jp : Fin n := ⟨n - 1 - s % n, cauchonAt_colLt hlt_m⟩
    have hip_ge : k ≤ ip.val := by
      change k ≤ m - 1 - s / n
      have := hdiv
      omega
    have hip_eq : (⟨(m + 1) - 1 - s / n, cauchonAt_rowLt hlt_m1⟩ : Fin (m + 1)) = ip.succ :=
      Fin.ext (by change (m + 1) - 1 - s / n = (m - 1 - s / n) + 1; have := hdiv; omega)
    have hjp_eq : (⟨n - 1 - s % n, cauchonAt_colLt hlt_m1⟩ : Fin n) = jp := rfl
    rw [cauchonAt_succ_of_lt X' hlt_m1, cauchonAt_succ_of_lt X hlt_m, hip_eq, hjp_eq]
    constructor
    · intro i hi j
      have hi_lt_ip : i < ip := by change i.val < ip.val; omega
      have hic_lt_ips : i.castSucc < ip.succ := by change i.val < ip.val + 1; omega
      by_cases hj : j < jp
      · rw [cauchonStep_apply_of_lt _ hic_lt_ips hj, cauchonStep_apply_of_lt _ hi_lt_ip hj,
          ih_top i hi j, ih_top i hi jp, ih_bot ip hip_ge jp, ih_bot ip hip_ge j]
      · have hle : jp ≤ j := le_of_not_gt hj
        rw [cauchonStep_apply_of_le_col _ _ _ hle, cauchonStep_apply_of_le_col _ _ _ hle,
          ih_top i hi j]
    · intro i hi j
      have his_lt_ips : i.succ < ip.succ ↔ i < ip := Fin.succ_lt_succ_iff
      by_cases hi_lt : i < ip
      · by_cases hj : j < jp
        · rw [cauchonStep_apply_of_lt _ (his_lt_ips.mpr hi_lt) hj,
            cauchonStep_apply_of_lt _ hi_lt hj,
            ih_bot i hi j, ih_bot i hi jp, ih_bot ip hip_ge jp, ih_bot ip hip_ge j]
        · have hle : jp ≤ j := le_of_not_gt hj
          rw [cauchonStep_apply_of_le_col _ _ _ hle, cauchonStep_apply_of_le_col _ _ _ hle,
            ih_bot i hi j]
      · have hle : ip ≤ i := le_of_not_gt hi_lt
        have hsle : ip.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr hle
        rw [cauchonStep_apply_of_le_row _ _ _ hsle, cauchonStep_apply_of_le_row _ _ _ hle,
          ih_bot i hi j]

/-- Specializing `cauchonAt_eq_of_bottom_insert` to the top `r ≤ k` rows as a submatrix equality
via `Fin.castLE` (in particular for `r = k` at step `s = (m - k) * n`). -/
theorem cauchonAt_top_submatrix_eq_of_bottom_insert (X : Matrix (Fin m) (Fin n) R)
    (X' : Matrix (Fin (m + 1)) (Fin n) R) {r k : ℕ} (hr : r ≤ k) (hk : k ≤ m)
    (htop : ∀ (i : Fin m), i.val < k → ∀ j, X' i.castSucc j = X i j)
    (hbot : ∀ (i : Fin m), k ≤ i.val → ∀ j, X' i.succ j = X i j)
    {s : ℕ} (hs : s ≤ (m - k) * n) :
    (cauchonAt X' s).submatrix (Fin.castLE (hr.trans (Nat.le_succ_of_le hk))) id =
      (cauchonAt X s).submatrix (Fin.castLE (hr.trans hk)) id := by
  ext i j
  exact (cauchonAt_eq_of_bottom_insert X X' hk htop hbot hs).1
    ⟨i.val, lt_of_lt_of_le i.isLt (hr.trans hk)⟩ (lt_of_lt_of_le i.isLt hr) j

end AlgebraicAPI

end Matrix
