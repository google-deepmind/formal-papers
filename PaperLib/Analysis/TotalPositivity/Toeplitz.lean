module

public import PaperLib.Analysis.SignRegularity.Order
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower-Triangular Toeplitz Matrices and Order-2 Pólya Frequency Sequences

Infinite lower-triangular and strictly lower-triangular Toeplitz matrices
`Matrix.lowerTriangularToeplitz` and `Matrix.strictLowerTriangularToeplitz` indexed by
$\mathbb{N} \times \mathbb{N}$, their entrywise and row-shift API, the general order-$r$
row-shift equivalence between strict and weak lower-triangular Toeplitz total nonnegativity, the
Schoenberg–Edrei–Karlin order-$2$ Pólya frequency characterization
($\mathrm{PF}_2 \iff \mathrm{TN}_2$) for nonnegative internal-zero-free sequences over linearly
strictly ordered commutative rings, and concrete positive (geometric), negative (factorial), and
internal-zero sharpness witnesses over $\mathbb{R}$.

## Main declarations

- Toeplitz matrices & entry API: `Matrix.lowerTriangularToeplitz`,
  `Matrix.strictLowerTriangularToeplitz`, `Matrix.lowerTriangularToeplitz_def`,
  `Matrix.strictLowerTriangularToeplitz_def`, `Matrix.lowerTriangularToeplitz_apply`,
  `Matrix.strictLowerTriangularToeplitz_apply`, `Matrix.lowerTriangularToeplitz_apply_of_le`,
  `Matrix.lowerTriangularToeplitz_apply_of_gt`, `Matrix.strictLowerTriangularToeplitz_apply_of_lt`,
  `Matrix.strictLowerTriangularToeplitz_apply_of_ge`, `Matrix.lowerTriangularToeplitz_succ_succ`,
  `Matrix.strictLowerTriangularToeplitz_succ_succ`, `Matrix.strictLowerTriangularToeplitz_succ_row`,
  `Matrix.lowerTriangularToeplitz_zero`, `Matrix.strictLowerTriangularToeplitz_zero`.
- Row-shift equivalence & minor monotonicity:
  `Matrix.isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff`,
  `Matrix.isSignRegularOfOrderWith_strictLowerTriangularToeplitz_iff`,
  `Matrix.isLogConcaveSeq_mul_add_add_le`,
  `Matrix.isLogConcaveSeq_of_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz`.
- **Order-2 Pólya frequency characterization ($\mathrm{PF}_2 \iff \mathrm{TN}_2$)**:
  `Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff`,
  `Matrix.isSignRegularOfOrderWith_two_lowerTriangularToeplitz_iff`,
  `Matrix.isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_iff`,
  `Matrix.isSignRegularOfOrderWith_two_strictLowerTriangularToeplitz_iff`.
- **Concrete witnesses over $\mathbb{R}$**:
  `Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom`,
  `Matrix.isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_geom`,
  `Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom_half`,
  `Matrix.isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_geom_half`,
  `Matrix.not_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_factorial`,
  `Matrix.not_isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_factorial`,
  `Matrix.exists_isLogConcaveSeq_nonneg_not_isTotallyNonnegOfOrder_two`.

## References

* Levent Ali Mengütürk, *From Triangular Array Progression to Near-Log-Concave State
  Transitions*, arXiv:2608.03956 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Lower-Triangular and Strictly Lower-Triangular Toeplitz Matrices -/

section ToeplitzDefs

variable {R : Type*} [Zero R]

/-- The infinite lower-triangular Toeplitz matrix $T(a) \in R^{\mathbb{N} \times \mathbb{N}}$
associated with a sequence $a : \mathbb{N} \to R$, having $(i, j)$-entry $a_{i - j}$ when
$j \le i$ and $0$ when $i < j$. -/
def lowerTriangularToeplitz (a : ℕ → R) : Matrix ℕ ℕ R :=
  fun i j ↦ if j ≤ i then a (i - j) else 0

/-- Definitional expansion of `Matrix.lowerTriangularToeplitz`. -/
theorem lowerTriangularToeplitz_def (a : ℕ → R) :
    lowerTriangularToeplitz a = fun i j ↦ if j ≤ i then a (i - j) else 0 := rfl

/-- Entrywise evaluation of `Matrix.lowerTriangularToeplitz`. -/
theorem lowerTriangularToeplitz_apply (a : ℕ → R) (i j : ℕ) :
    lowerTriangularToeplitz a i j = if j ≤ i then a (i - j) else 0 := rfl

/-- Lower-triangular evaluation of `Matrix.lowerTriangularToeplitz` for $j \le i$. -/
@[simp, grind =]
theorem lowerTriangularToeplitz_apply_of_le (a : ℕ → R) {i j : ℕ} (h : j ≤ i) :
    lowerTriangularToeplitz a i j = a (i - j) := by
  simp [lowerTriangularToeplitz, h]

/-- Strict upper-triangular vanishing of `Matrix.lowerTriangularToeplitz` for $i < j$. -/
@[simp, grind =]
theorem lowerTriangularToeplitz_apply_of_gt (a : ℕ → R) {i j : ℕ} (h : i < j) :
    lowerTriangularToeplitz a i j = 0 := by
  simp [lowerTriangularToeplitz, not_le.mpr h]

/-- The infinite strictly lower-triangular Toeplitz matrix
$T^0(a) \in R^{\mathbb{N} \times \mathbb{N}}$ associated with $a : \mathbb{N} \to R$, having
$(i, j)$-entry $a_{i - j - 1}$ when $j < i$ and $0$ when $i \le j$. -/
def strictLowerTriangularToeplitz (a : ℕ → R) : Matrix ℕ ℕ R :=
  fun i j ↦ if j < i then a (i - j - 1) else 0

/-- Definitional expansion of `Matrix.strictLowerTriangularToeplitz`. -/
theorem strictLowerTriangularToeplitz_def (a : ℕ → R) :
    strictLowerTriangularToeplitz a = fun i j ↦ if j < i then a (i - j - 1) else 0 := rfl

/-- Entrywise evaluation of `Matrix.strictLowerTriangularToeplitz`. -/
theorem strictLowerTriangularToeplitz_apply (a : ℕ → R) (i j : ℕ) :
    strictLowerTriangularToeplitz a i j = if j < i then a (i - j - 1) else 0 := rfl

/-- Strictly lower-triangular evaluation of `Matrix.strictLowerTriangularToeplitz` for $j < i$. -/
@[simp, grind =]
theorem strictLowerTriangularToeplitz_apply_of_lt (a : ℕ → R) {i j : ℕ} (h : j < i) :
    strictLowerTriangularToeplitz a i j = a (i - j - 1) := by
  simp [strictLowerTriangularToeplitz, h]

/-- Upper-triangular and diagonal vanishing of `Matrix.strictLowerTriangularToeplitz` for
$i \le j$. -/
@[simp, grind =]
theorem strictLowerTriangularToeplitz_apply_of_ge (a : ℕ → R) {i j : ℕ} (h : i ≤ j) :
    strictLowerTriangularToeplitz a i j = 0 := by
  simp [strictLowerTriangularToeplitz, not_lt.mpr h]

/-- Row-shift identity relating `strictLowerTriangularToeplitz` and `lowerTriangularToeplitz`:
deleting row $0$ of $T^0(a)$ recovers $T(a)$. -/
@[simp, grind =]
theorem strictLowerTriangularToeplitz_succ_row (a : ℕ → R) (i j : ℕ) :
    strictLowerTriangularToeplitz a (i + 1) j = lowerTriangularToeplitz a i j := by
  dsimp [strictLowerTriangularToeplitz, lowerTriangularToeplitz]
  split_ifs with h1 h2 h2
  · congr 1; omega
  · omega
  · omega
  · rfl

/-- Toeplitz diagonal-shift invariance of `Matrix.lowerTriangularToeplitz`. -/
@[simp, grind =]
theorem lowerTriangularToeplitz_succ_succ (a : ℕ → R) (i j : ℕ) :
    lowerTriangularToeplitz a (i + 1) (j + 1) = lowerTriangularToeplitz a i j := by
  simp [lowerTriangularToeplitz]

/-- Toeplitz diagonal-shift invariance of `Matrix.strictLowerTriangularToeplitz`. -/
theorem strictLowerTriangularToeplitz_succ_succ (a : ℕ → R) (i j : ℕ) :
    strictLowerTriangularToeplitz a (i + 1) (j + 1) = strictLowerTriangularToeplitz a i j := by
  simp [strictLowerTriangularToeplitz]

@[simp, grind =]
theorem lowerTriangularToeplitz_zero : lowerTriangularToeplitz (0 : ℕ → R) = 0 := by
  ext i j; simp [lowerTriangularToeplitz]

@[simp, grind =]
theorem strictLowerTriangularToeplitz_zero : strictLowerTriangularToeplitz (0 : ℕ → R) = 0 := by
  ext i j; simp [strictLowerTriangularToeplitz]

end ToeplitzDefs

/-! ### 2. Row-Shift Equivalence and Two-Parameter Log-Concavity Inequality -/

section ShiftEquiv

variable {R : Type*} [CommRing R] [PartialOrder R] [ZeroLEOneClass R]

/-- For every order $r \in \mathbb{N}$ and sequence $a : \mathbb{N} \to R$, the strictly
lower-triangular Toeplitz matrix $T^0(a)$ is totally nonnegative of order $r$ if and only if
the lower-triangular Toeplitz matrix $T(a)$ is totally nonnegative of order $r$. -/
theorem isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff (r : ℕ) (a : ℕ → R) :
    (strictLowerTriangularToeplitz a).IsTotallyNonnegOfOrder r ↔
      (lowerTriangularToeplitz a).IsTotallyNonnegOfOrder r := by
  refine ⟨fun h k hk rows cols hrows hcols ↦ ?_, fun h k hk rows cols hrows hcols ↦ ?_⟩
  · have hsub : (lowerTriangularToeplitz a).submatrix rows cols =
        (strictLowerTriangularToeplitz a).submatrix (fun u ↦ rows u + 1) cols := by
      ext u v; simp
    rw [hsub]
    exact h hk (fun u v huv ↦ Nat.add_lt_add_right (hrows huv) 1) hcols
  · cases k with
    | zero => simp [det_isEmpty, zero_le_one]
    | succ m =>
      by_cases hr0 : rows 0 = 0
      · have hzero : ((strictLowerTriangularToeplitz a).submatrix rows cols).det = 0 := by
          refine det_eq_zero_of_row_eq_zero 0 fun v ↦ ?_
          simp [hr0]
        rw [hzero]
      · have hpos : ∀ u : Fin (m + 1), 1 ≤ rows u := fun u ↦ by
          have h0 : 1 ≤ rows 0 := Nat.pos_of_ne_zero hr0
          exact h0.trans (hrows.monotone (Fin.zero_le u))
        let rows' : Fin (m + 1) → ℕ := fun u ↦ rows u - 1
        have hrows' : StrictMono rows' := fun u v huv ↦ by
          have hu := hpos u
          have hlt := hrows huv
          dsimp [rows']; omega
        have hsub : (strictLowerTriangularToeplitz a).submatrix rows cols =
            (lowerTriangularToeplitz a).submatrix rows' cols := by
          ext u v
          have hu := hpos u
          have heq : rows u = rows' u + 1 := by dsimp [rows']; omega
          simp [heq]
        rw [hsub]
        exact h hk hrows' hcols

/-- For every order $r \in \mathbb{N}$ and sequence $a : \mathbb{N} \to R$, the strictly
lower-triangular Toeplitz matrix $T^0(a)$ is sign-regular of order $r$ with constant-$1$ pattern
if and only if $T(a)$ is. -/
theorem isSignRegularOfOrderWith_strictLowerTriangularToeplitz_iff (r : ℕ) (a : ℕ → R) :
    (strictLowerTriangularToeplitz a).IsSignRegularOfOrderWith r (fun _ ↦ 1) ↔
      (lowerTriangularToeplitz a).IsSignRegularOfOrderWith r (fun _ ↦ 1) := by
  have h1 : (fun _ : ℕ ↦ (1 : ℤˣ)) = 1 := rfl
  rw [h1, isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder,
    isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder,
    isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff]

end ShiftEquiv

section LogConcaveMinor

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma mul_add_add_le_of_fin_prefix {a : ℕ → R} (ha0 : ∀ k, 0 ≤ a k)
    (hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j)
    {n : ℕ} (hfin : IsLogConcaveFin (fun r : Fin n ↦ a r.val))
    {u d e : ℕ} (hn : u + d + e < n) :
    a u * a (u + d + e) ≤ a (u + d) * a (u + e) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    by_cases he : e = 0
    · subst he; simp [mul_comm]
    · let b : Fin n → R := fun r ↦ a r.val
      have hb0 : ∀ r, 0 ≤ b r := fun r ↦ ha0 r.val
      have hbnoz : HasNoInternalZerosFin b :=
        fun i j k hij hjk hai hak ↦ hnoz hij hjk hai hak
      have hstep := hfin.mul_sub_one_add_one_le hb0 hbnoz
        (i := u + d + 1) (j := u + d + e) (by omega) (by omega) (by omega)
      have hstep' : a (u + d) * a (u + (d + 1) + e) ≤ a (u + (d + 1)) * a (u + d + e) := by
        dsimp only [b] at hstep
        rwa [Nat.add_sub_cancel, show u + d + 1 = u + (d + 1) by omega,
          show u + d + e + 1 = u + (d + 1) + e by omega] at hstep
      rcases eq_or_lt_of_le (ha0 (u + d)) with hd0 | hdpos
      · rcases eq_or_lt_of_le (ha0 u) with hu0 | hupos
        · rw [← hu0, zero_mul]; exact mul_nonneg (ha0 _) (ha0 _)
        · rcases eq_or_lt_of_le (ha0 (u + (d + 1) + e)) with he0 | hepos
          · rw [← he0, mul_zero]; exact mul_nonneg (ha0 _) (ha0 _)
          · exfalso
            exact (hnoz (by omega : u ≤ u + d) (by omega : u + d ≤ u + (d + 1) + e)
              hupos hepos).ne hd0
      · refine le_of_mul_le_mul_left ?_ hdpos
        calc a (u + d) * (a u * a (u + (d + 1) + e))
            = a u * (a (u + d) * a (u + (d + 1) + e)) := by ring
          _ ≤ a u * (a (u + (d + 1)) * a (u + d + e)) :=
              mul_le_mul_of_nonneg_left hstep' (ha0 u)
          _ = a (u + (d + 1)) * (a u * a (u + d + e)) := by ring
          _ ≤ a (u + (d + 1)) * (a (u + d) * a (u + e)) :=
              mul_le_mul_of_nonneg_left hprev (ha0 (u + (d + 1)))
          _ = a (u + d) * (a (u + (d + 1)) * a (u + e)) := by ring

/-- **Two-step cross-multiplied minor inequality for log-concave sequences**: if
$a : \mathbb{N} \to R$ is nonnegative, has no internal zeros, and is globally log-concave over a
linearly strictly ordered commutative ring $R$, then $a_u a_{u + d + e} \le a_{u + d} a_{u + e}$
for all $u, d, e \in \mathbb{N}$. -/
theorem isLogConcaveSeq_mul_add_add_le {a : ℕ → R} (ha0 : ∀ k, 0 ≤ a k)
    (hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j)
    (hlc : IsLogConcaveSeq a) (u d e : ℕ) :
    a u * a (u + d + e) ≤ a (u + d) * a (u + e) :=
  mul_add_add_le_of_fin_prefix ha0 hnoz (hlc.isLogConcaveFin (u + d + e + 1)) (by omega)

end LogConcaveMinor

/-! ### 3. Order-2 Total Nonnegativity Characterization ($\mathrm{PF}_2 \iff \mathrm{TN}_2$) -/

section PF2Characterization

private lemma lowerTriangularToeplitz_nonneg {R : Type*} [Zero R] [Preorder R] {a : ℕ → R}
    (ha0 : ∀ k, 0 ≤ a k) (i j : ℕ) : 0 ≤ lowerTriangularToeplitz a i j := by
  by_cases h : j ≤ i
  · rw [lowerTriangularToeplitz_apply_of_le a h]; exact ha0 _
  · rw [lowerTriangularToeplitz_apply_of_gt a (not_le.mp h)]

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Any sequence $a : \mathbb{N} \to R$ whose lower-triangular Toeplitz matrix $T(a)$ is totally
nonnegative of order $2$ is globally log-concave. -/
theorem isLogConcaveSeq_of_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz {a : ℕ → R}
    (hM : (lowerTriangularToeplitz a).IsTotallyNonnegOfOrder 2) : IsLogConcaveSeq a := by
  intro n hn
  refine ⟨hn, ?_⟩
  let rows : Fin 2 → ℕ := ![n, n + 1]
  let cols : Fin 2 → ℕ := ![0, 1]
  have hrows : StrictMono rows := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [rows]
  have hcols : StrictMono cols := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [cols]
  have hdet := hM (k := 2) le_rfl hrows hcols
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, rows, cols, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  rw [lowerTriangularToeplitz_apply_of_le a (Nat.zero_le n),
    lowerTriangularToeplitz_apply_of_le a (by omega : 1 ≤ n + 1),
    lowerTriangularToeplitz_apply_of_le a hn,
    lowerTriangularToeplitz_apply_of_le a (Nat.zero_le (n + 1)),
    Nat.sub_zero, Nat.add_sub_add_right, Nat.sub_zero, sub_nonneg, ← sq] at hdet
  exact hdet

/-- **Order-2 Pólya frequency characterization for lower-triangular Toeplitz matrices**: for a
nonnegative, internal-zero-free sequence $a : \mathbb{N} \to R$ over a linearly strictly ordered
commutative ring $R$, the infinite lower-triangular Toeplitz matrix $T(a)$ is totally nonnegative
of order $2$ if and only if $a$ is globally log-concave. -/
theorem isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff {a : ℕ → R}
    (ha0 : ∀ k, 0 ≤ a k)
    (hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j) :
    (lowerTriangularToeplitz a).IsTotallyNonnegOfOrder 2 ↔ IsLogConcaveSeq a := by
  refine ⟨isLogConcaveSeq_of_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz, fun hlc ↦ ?_⟩
  intro k hk rows cols hrows hcols
  interval_cases k
  · simp [det_isEmpty, zero_le_one]
  · rw [det_fin_one]; exact lowerTriangularToeplitz_nonneg ha0 _ _
  · have hr01 : rows 0 < rows 1 := hrows (by decide : (0 : Fin 2) < 1)
    have hc01 : cols 0 < cols 1 := hcols (by decide : (0 : Fin 2) < 1)
    rw [det_fin_two]
    simp only [submatrix_apply, sub_nonneg]
    by_cases hle : cols 1 ≤ rows 0
    · have hc0_r0 : cols 0 ≤ rows 0 := hc01.le.trans hle
      have hc1_r1 : cols 1 ≤ rows 1 := hle.trans hr01.le
      have hc0_r1 : cols 0 ≤ rows 1 := hc0_r0.trans hr01.le
      rw [lowerTriangularToeplitz_apply_of_le a hle,
        lowerTriangularToeplitz_apply_of_le a hc0_r1,
        lowerTriangularToeplitz_apply_of_le a hc0_r0,
        lowerTriangularToeplitz_apply_of_le a hc1_r1]
      let u := rows 0 - cols 1
      let d := cols 1 - cols 0
      let e := rows 1 - rows 0
      have h1 : rows 1 - cols 0 = u + d + e := by omega
      have h2 : rows 0 - cols 0 = u + d := by omega
      have h3 : rows 1 - cols 1 = u + e := by omega
      rw [h1, h2, h3]
      exact mul_add_add_le_of_fin_prefix ha0 hnoz
        (hlc.isLogConcaveFin (rows 1 + 2)) (by omega)
    · have hgt : rows 0 < cols 1 := not_le.mp hle
      rw [lowerTriangularToeplitz_apply_of_gt a hgt, zero_mul]
      exact mul_nonneg (lowerTriangularToeplitz_nonneg ha0 _ _)
        (lowerTriangularToeplitz_nonneg ha0 _ _)

/-- **Order-2 sign-regularity characterization for lower-triangular Toeplitz matrices**: for a
nonnegative, internal-zero-free sequence $a : \mathbb{N} \to R$ over a linearly strictly ordered
commutative ring $R$, $T(a)$ is sign-regular of order $2$ with constant-$1$ pattern if and only
if $a$ is globally log-concave. -/
theorem isSignRegularOfOrderWith_two_lowerTriangularToeplitz_iff {a : ℕ → R}
    (ha0 : ∀ k, 0 ≤ a k)
    (hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j) :
    (lowerTriangularToeplitz a).IsSignRegularOfOrderWith 2 (fun _ ↦ 1) ↔ IsLogConcaveSeq a := by
  have h1 : (fun _ : ℕ ↦ (1 : ℤˣ)) = 1 := rfl
  rw [h1, isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder,
    isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff ha0 hnoz]

/-- **Order-2 Pólya frequency characterization for strictly lower-triangular Toeplitz matrices**:
for a nonnegative, internal-zero-free sequence $a : \mathbb{N} \to R$ over a linearly strictly
ordered commutative ring $R$, $T^0(a)$ is totally nonnegative of order $2$ if and only if $a$ is
globally log-concave. -/
theorem isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_iff {a : ℕ → R}
    (ha0 : ∀ k, 0 ≤ a k)
    (hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j) :
    (strictLowerTriangularToeplitz a).IsTotallyNonnegOfOrder 2 ↔ IsLogConcaveSeq a :=
  (isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff 2 a).trans
    (isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff ha0 hnoz)

/-- **Order-2 sign-regularity characterization for strictly lower-triangular Toeplitz
matrices**: for a nonnegative, internal-zero-free sequence $a : \mathbb{N} \to R$ over a linearly
strictly ordered commutative ring $R$, $T^0(a)$ is sign-regular of order $2$ with constant-$1$
pattern if and only if $a$ is globally log-concave. -/
theorem isSignRegularOfOrderWith_two_strictLowerTriangularToeplitz_iff {a : ℕ → R}
    (ha0 : ∀ k, 0 ≤ a k)
    (hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → 0 < a i → 0 < a k → 0 < a j) :
    (strictLowerTriangularToeplitz a).IsSignRegularOfOrderWith 2 (fun _ ↦ 1) ↔
      IsLogConcaveSeq a := by
  have h1 : (fun _ : ℕ ↦ (1 : ℤˣ)) = 1 := rfl
  rw [h1, isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder,
    isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_iff ha0 hnoz]

end PF2Characterization

/-! ### 4. Concrete Positive, Negative, and Sharpness Witnesses over $\mathbb{R}$ -/

section Witnesses

/-- Every nonnegative geometric sequence $k \mapsto c r^k$ ($c \ge 0$, $r \ge 0$) generates an
order-$2$ totally nonnegative lower-triangular Toeplitz matrix. -/
theorem isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {c r : R} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (lowerTriangularToeplitz (fun k : ℕ ↦ c * r ^ k)).IsTotallyNonnegOfOrder 2 := by
  have ha0 : ∀ k : ℕ, 0 ≤ c * r ^ k := fun k ↦ mul_nonneg hc (pow_nonneg hr k)
  have hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k →
      0 < c * r ^ i → 0 < c * r ^ k → 0 < c * r ^ j := by
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · intro i _ _ _ _ hai _; simp at hai
    · rcases eq_or_lt_of_le hr with rfl | hrpos
      · intro i j k hij hjk hai hak
        have hk0 : k = 0 := by
          by_contra hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          simp at hak
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hcpos
      · intro _ j _ _ _ _ _; exact mul_pos hcpos (pow_pos hrpos j)
  exact (isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff ha0 hnoz).mpr
    (isLogConcaveSeq_geom c r)

/-- Every nonnegative geometric sequence $k \mapsto c r^k$ ($c \ge 0$, $r \ge 0$) generates an
order-$2$ totally nonnegative strictly lower-triangular Toeplitz matrix. -/
theorem isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_geom {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {c r : R} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (strictLowerTriangularToeplitz (fun k : ℕ ↦ c * r ^ k)).IsTotallyNonnegOfOrder 2 := by
  rw [isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff]
  exact isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom hc hr

/-- Positive real witness: the geometric sequence $k \mapsto (1/2)^k$ generates an order-$2$
totally nonnegative lower-triangular Toeplitz matrix over $\mathbb{R}$. -/
theorem isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom_half :
    (lowerTriangularToeplitz (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)).IsTotallyNonnegOfOrder 2 := by
  simpa only [one_mul] using
    isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom (zero_le_one (α := ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Positive real witness: the geometric sequence $k \mapsto (1/2)^k$ generates an order-$2$
totally nonnegative strictly lower-triangular Toeplitz matrix over $\mathbb{R}$. -/
theorem isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_geom_half :
    (strictLowerTriangularToeplitz (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)).IsTotallyNonnegOfOrder 2 := by
  rw [isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff]
  exact isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_geom_half

/-- Negative real witness: the factorial sequence $k \mapsto k!$ fails order-$2$ total
nonnegativity for its lower-triangular Toeplitz matrix over $\mathbb{R}$. -/
theorem not_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_factorial :
    ¬ (lowerTriangularToeplitz (fun k : ℕ ↦ (k.factorial : ℝ))).IsTotallyNonnegOfOrder 2 := by
  have ha0 : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ) := fun k ↦ Nat.cast_nonneg k.factorial
  have hnoz : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k →
      0 < (i.factorial : ℝ) → 0 < (k.factorial : ℝ) → 0 < (j.factorial : ℝ) :=
    fun _ j _ _ _ _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j)
  rw [isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff ha0 hnoz]
  exact fun h ↦ isStrictLogConvexAt_factorial_one_witnesses.2.2.2.not_isLogConcaveAt (h 1 le_rfl)

/-- Negative real witness: the factorial sequence $k \mapsto k!$ fails order-$2$ total
nonnegativity for its strictly lower-triangular Toeplitz matrix over $\mathbb{R}$. -/
theorem not_isTotallyNonnegOfOrder_two_strictLowerTriangularToeplitz_factorial :
    ¬ (strictLowerTriangularToeplitz (fun k : ℕ ↦ (k.factorial : ℝ))).IsTotallyNonnegOfOrder 2 := by
  rw [isTotallyNonnegOfOrder_strictLowerTriangularToeplitz_iff]
  exact not_isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_factorial

/-- Sharpness witness showing internal zero-freeness is indispensable: the nonnegative sequence
$(1, 0, 0, 1, 0, 0, \dots)$ over $\mathbb{R}$ is globally log-concave, yet its lower-triangular
Toeplitz matrix fails order-$2$ total nonnegativity. -/
theorem exists_isLogConcaveSeq_nonneg_not_isTotallyNonnegOfOrder_two :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ IsLogConcaveSeq a ∧
      ¬ (lowerTriangularToeplitz a).IsTotallyNonnegOfOrder 2 := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = 3 then 1 else 0
  refine ⟨a, fun k ↦ by dsimp [a]; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [isLogConcaveSeq_iff_succ]
    intro k
    have hmul : a k * a (k + 2) = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [a]
      · rcases eq_or_ne k 3 with rfl | hk3
        · simp [a]
        · simp [a, hk0, hk3]
    rw [hmul]
    exact sq_nonneg (a (k + 1))
  · intro hTN
    let rows : Fin 2 → ℕ := ![2, 3]
    let cols : Fin 2 → ℕ := ![0, 2]
    have hrows : StrictMono rows := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [rows]
    have hcols : StrictMono cols := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [cols]
    have hdet := hTN (k := 2) le_rfl hrows hcols
    rw [det_fin_two] at hdet
    simp only [submatrix_apply, rows, cols, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    have h20 : lowerTriangularToeplitz a 2 0 = 0 := by simp [a]
    have h32 : lowerTriangularToeplitz a 3 2 = 0 := by simp [a]
    have h22 : lowerTriangularToeplitz a 2 2 = 1 := by simp [a]
    have h30 : lowerTriangularToeplitz a 3 0 = 1 := by simp [a]
    rw [h20, h32, h22, h30] at hdet
    norm_num at hdet

end Witnesses

end Matrix
