module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic

/-!
# Jacobi Wronskians, $\mathrm{SL}(2, \mathbb{C})$ Transfer Matrices, and Dirichlet Truncations

Symplectic Wronskians, one-step and $N$-step $\mathrm{SL}(2, \mathbb{C})$ transfer matrices,
finite-volume Dirichlet tridiagonal truncations, first- and second-kind Dirichlet characteristic
polynomials, constancy of the Wronskian for formal solutions, and the exact Dirichlet determinant
representation of the $(N+1)$-step transfer matrix product.

## Main declarations

- `wronskian`, `wronskian_eq_of_formalDiff_eq`: Jacobi Wronskian and symplectic Wronskian
  constancy along formal solutions of $\tau_{a,b} u = z u$.
- `transferStep`, `det_transferStep`, `transferStepSL`, `transferProd`,
  `formalDiff_eq_iff_transferStep`: one-step $\mathrm{SL}(2, \mathbb{C})$ transfer matrices,
  $N$-step transfer products, and equivalence with the formal difference equation.
- `dirichletMatrix`, `dirichletPolyP`, `dirichletPolyQ`, `transferProd_succ_eq_dirichlet`:
  finite-volume Dirichlet tridiagonal truncations, Dirichlet characteristic polynomials of the
  first and second kind, and the exact Dirichlet determinant representation of `transferProd`.

## References

* Dan S. Borgnia, Ashvin Vishwanath, Robert-Jan Slager, *Rational Approximations of
  Quasi-Periodic Problems via Projected Green's Functions*, arXiv:2109.13933 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace JacobiOperator

/-! ### Wronskians, $\mathrm{SL}(2, \mathbb{C})$ Transfer Matrices, and Dirichlet Truncations -/

/-- The Jacobi Wronskian $W_a(u, w)_n := a_n (u_n w_{n+1} - u_{n+1} w_n)$. -/
def wronskian (a : ℤ → ℝ) (u w : ℤ → ℂ) : ℤ → ℂ :=
  fun n ↦ (a n : ℂ) * (u n * w (n + 1) - u (n + 1) * w n)

/-- Definitional equality for `wronskian`. -/
lemma wronskian_def (a : ℤ → ℝ) (u w : ℤ → ℂ) :
    wronskian a u w = fun n ↦ (a n : ℂ) * (u n * w (n + 1) - u (n + 1) * w n) := by rfl

/-- Coordinate evaluation of the Jacobi Wronskian `wronskian a u w n`. -/
@[simp, grind =] lemma wronskian_apply (a : ℤ → ℝ) (u w : ℤ → ℂ) (n : ℤ) :
    wronskian a u w n = (a n : ℂ) * (u n * w (n + 1) - u (n + 1) * w n) := by rfl

/-- The one-step Jacobi transfer matrix $M_n(z; a, b) = \begin{pmatrix} (z - b_n)/a_n & -1/a_n \\
a_n & 0 \end{pmatrix}$. -/
def transferStep (a b : ℤ → ℝ) (z : ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(z - (b n : ℂ)) / (a n : ℂ), -(1 / (a n : ℂ))], ![(a n : ℂ), 0]]

/-- Definitional equality for `transferStep`. -/
lemma transferStep_def (a b : ℤ → ℝ) (z : ℂ) (n : ℤ) : transferStep a b z n =
      Matrix.of ![![(z - (b n : ℂ)) / (a n : ℂ), -(1 / (a n : ℂ))], ![(a n : ℂ), 0]] := by rfl

/-- Top-left entry `(0, 0)` of `transferStep a b z n`. -/
@[simp, grind =] lemma transferStep_apply_zero_zero (a b : ℤ → ℝ) (z : ℂ) (n : ℤ) :
    transferStep a b z n 0 0 = (z - (b n : ℂ)) / (a n : ℂ) := by rfl

/-- Top-right entry `(0, 1)` of `transferStep a b z n`. -/
@[simp, grind =] lemma transferStep_apply_zero_one (a b : ℤ → ℝ) (z : ℂ) (n : ℤ) :
    transferStep a b z n 0 1 = -(1 / (a n : ℂ)) := by rfl

/-- Bottom-left entry `(1, 0)` of `transferStep a b z n`. -/
@[simp, grind =] lemma transferStep_apply_one_zero (a b : ℤ → ℝ) (z : ℂ) (n : ℤ) :
    transferStep a b z n 1 0 = (a n : ℂ) := by rfl

/-- Bottom-right entry `(1, 1)` of `transferStep a b z n`. -/
@[simp, grind =] lemma transferStep_apply_one_one (a b : ℤ → ℝ) (z : ℂ) (n : ℤ) :
    transferStep a b z n 1 1 = 0 := by rfl

/-- The $N$-step Jacobi transfer matrix product $M^{(N)}(z; a, b)$, with $M^{(0)} = I_2$ and
$M^{(N+1)} = M_N M^{(N)}$. -/
def transferProd (a b : ℤ → ℝ) (z : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | N + 1 => transferStep a b z N * transferProd a b z N

/-- Recursive characterization of `transferProd`. -/
lemma transferProd_def (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    transferProd a b z N = Nat.rec 1 (fun k acc ↦ transferStep a b z k * acc) N := by
  induction N with
  | zero => rfl
  | succ k ih => simp [transferProd, ih]

/-- Base case `transferProd a b z 0 = 1`. -/
@[simp, grind =] lemma transferProd_zero (a b : ℤ → ℝ) (z : ℂ) :
    transferProd a b z 0 = 1 := by rfl

/-- One-step recursion `transferProd a b z (N + 1) = transferStep a b z N * transferProd a b z N`.
-/
@[simp, grind =] lemma transferProd_succ (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    transferProd a b z (N + 1) = transferStep a b z N * transferProd a b z N := by rfl

/-- The $N \times N$ finite-volume Dirichlet tridiagonal truncation on $\{m, \dots, m + N - 1\}$. -/
def dirichletMatrix (a b : ℤ → ℝ) (m N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦ if (i : ℕ) = (j : ℕ) then (b ((m : ℤ) + (i : ℕ)) : ℂ)
    else if (i : ℕ) + 1 = (j : ℕ) then (a ((m : ℤ) + (i : ℕ)) : ℂ)
    else if (j : ℕ) + 1 = (i : ℕ) then (a ((m : ℤ) + (j : ℕ)) : ℂ) else 0

/-- Definitional equality for `dirichletMatrix`. -/
lemma dirichletMatrix_def (a b : ℤ → ℝ) (m N : ℕ) : dirichletMatrix a b m N =
      Matrix.of fun (i j : Fin N) ↦ if (i : ℕ) = (j : ℕ) then (b ((m : ℤ) + (i : ℕ)) : ℂ)
        else if (i : ℕ) + 1 = (j : ℕ) then (a ((m : ℤ) + (i : ℕ)) : ℂ)
        else if (j : ℕ) + 1 = (i : ℕ) then (a ((m : ℤ) + (j : ℕ)) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of the finite-volume Dirichlet tridiagonal matrix `dirichletMatrix`. -/
@[simp, grind =] lemma dirichletMatrix_apply (a b : ℤ → ℝ) (m N : ℕ) (i j : Fin N) :
    dirichletMatrix a b m N i j = if (i : ℕ) = (j : ℕ) then (b ((m : ℤ) + (i : ℕ)) : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) then (a ((m : ℤ) + (i : ℕ)) : ℂ)
      else if (j : ℕ) + 1 = (i : ℕ) then (a ((m : ℤ) + (j : ℕ)) : ℂ) else 0 := by rfl

/-- First-kind Dirichlet characteristic polynomial $P_N(z; a, b) := \det(z I_N - J_{a,b;[0,N-1]})$.
-/
def dirichletPolyP (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b 0 N).det

/-- Definitional equality for `dirichletPolyP`. -/
lemma dirichletPolyP_def (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) : dirichletPolyP a b z N =
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b 0 N).det := by rfl

/-- Base value `dirichletPolyP a b z 0 = 1`. -/
@[simp, grind =] lemma dirichletPolyP_zero (a b : ℤ → ℝ) (z : ℂ) :
    dirichletPolyP a b z 0 = 1 := by
  simp [dirichletPolyP_def]

/-- Degree-one value `dirichletPolyP a b z 1 = z - b 0`. -/
@[simp, grind =] lemma dirichletPolyP_one (a b : ℤ → ℝ) (z : ℂ) :
    dirichletPolyP a b z 1 = z - (b 0 : ℂ) := by
  simp [dirichletPolyP_def]

/-- Second-kind Dirichlet characteristic polynomial $Q_N(z; a, b)$ ($Q_0 = 0$, $Q_1 = 1$, $Q_{N+1} =
\det(z I_N - J_{a,b;[1,N]})$). -/
def dirichletPolyQ (a b : ℤ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | N + 1 => (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b 1 N).det

/-- Definitional equality for `dirichletPolyQ`. -/
lemma dirichletPolyQ_def (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) : dirichletPolyQ a b z N = match N with
      | 0 => 0
      | k + 1 => (z • (1 : Matrix (Fin k) (Fin k) ℂ) - dirichletMatrix a b 1 k).det := by rfl

/-- Base value `dirichletPolyQ a b z 0 = 0`. -/
@[simp, grind =] lemma dirichletPolyQ_zero (a b : ℤ → ℝ) (z : ℂ) :
    dirichletPolyQ a b z 0 = 0 := by rfl

/-- Base value `dirichletPolyQ a b z 1 = 1`. -/
@[simp, grind =] lemma dirichletPolyQ_one (a b : ℤ → ℝ) (z : ℂ) :
    dirichletPolyQ a b z 1 = 1 := by
  simp [dirichletPolyQ]

/-- Determinant formula for `dirichletPolyQ a b z (N + 1)` on the shifted truncation
$\{1, \dots, N\}$. -/
lemma dirichletPolyQ_succ (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) : dirichletPolyQ a b z (N + 1) =
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b 1 N).det := by rfl

/-- When $a_n \ne 0$, the one-step transfer matrix `transferStep a b z n` has determinant $1$. -/
theorem det_transferStep {a : ℤ → ℝ} (b : ℤ → ℝ) {n : ℤ} (ha : a n ≠ 0) (z : ℂ) :
    (transferStep a b z n).det = 1 := by
  rw [Matrix.det_fin_two]; simp [Complex.ofReal_ne_zero.mpr ha]

/-- Bundled one-step Jacobi transfer matrix in $\mathrm{SL}(2, \mathbb{C})$ when $a_n \ne 0$ for all
$n \in \mathbb{Z}$. -/
def transferStepSL (a b : ℤ → ℝ) (ha : ∀ n : ℤ, a n ≠ 0) (z : ℂ) (n : ℤ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨transferStep a b z n, det_transferStep b (ha n) z⟩

/-- Definitional equality for `transferStepSL`. -/
lemma transferStepSL_def (a b : ℤ → ℝ) (ha : ∀ n : ℤ, a n ≠ 0) (z : ℂ) (n : ℤ) :
    transferStepSL a b ha z n = ⟨transferStep a b z n, det_transferStep b (ha n) z⟩ := by rfl

/-- Coercion of `transferStepSL a b ha z n` to `Matrix (Fin 2) (Fin 2) ℂ` is `transferStep`. -/
@[simp, grind =] lemma coe_transferStepSL (a b : ℤ → ℝ) (ha : ∀ n : ℤ, a n ≠ 0) (z : ℂ) (n : ℤ) :
    (transferStepSL a b ha z n : Matrix (Fin 2) (Fin 2) ℂ) = transferStep a b z n := by rfl

/-- Assuming $a_n \ne 0$ for all $n \in \mathbb{Z}$, a sequence $u \in \mathbb{C}^{\mathbb{Z}}$
satisfies $\tau_{a,b} u = z u$ if and only if its symplectic state vectors obey the one-step
transfer recurrence at every $n \in \mathbb{Z}$. -/
theorem formalDiff_eq_iff_transferStep {a : ℤ → ℝ} (b : ℤ → ℝ) (ha : ∀ n : ℤ, a n ≠ 0)
    (u : ℤ → ℂ) (z : ℂ) : (∀ n : ℤ, formalDiff a b u n = z * u n) ↔
      ∀ n : ℤ, ![u (n + 1), (a n : ℂ) * u n] =
        (transferStep a b z n).mulVec ![u n, (a (n - 1) : ℂ) * u (n - 1)] := by
  refine forall_congr' fun n ↦ ?_
  have hac : (a n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha n)
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, transferStep_apply_zero_zero, transferStep_apply_zero_one,
    transferStep_apply_one_zero, transferStep_apply_one_one, zero_mul, add_zero, formalDiff_apply,
    and_true]
  refine ⟨fun h ↦ by field_simp [hac]; linear_combination h, fun h ↦ ?_⟩
  have h' := congrArg ((a n : ℂ) * ·) h
  field_simp [hac] at h'; linear_combination h'

private lemma int_step_induction {P : ℤ → Prop} (h0 : P 0)
    (hsucc : ∀ n : ℤ, P n → P (n + 1)) (hpred : ∀ n : ℤ, P n → P (n - 1)) (n : ℤ) : P n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · induction k with
    | zero => exact h0
    | succ k ih => simpa [Nat.cast_add, Nat.cast_one] using hsucc k ih
  · induction k with
    | zero => simpa using h0
    | succ k ih =>
      simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm, add_left_comm] using
        hpred (-(k : ℤ)) ih

/-- Symplectic Wronskian constancy: for any two formal solutions $u, w \in \mathbb{C}^{\mathbb{Z}}$
of $\tau_{a,b} u = z u$ and $\tau_{a,b} w = z w$, $W_a(u, w)_n = W_a(u, w)_0$ for all $n \in
\mathbb{Z}$. -/
theorem wronskian_eq_of_formalDiff_eq {a b : ℤ → ℝ} {u w : ℤ → ℂ} {z : ℂ}
    (hu : ∀ n : ℤ, formalDiff a b u n = z * u n)
    (hw : ∀ n : ℤ, formalDiff a b w n = z * w n) (n : ℤ) :
    wronskian a u w n = wronskian a u w 0 := by
  have hstep : ∀ m : ℤ, wronskian a u w m = wronskian a u w (m - 1) := fun m ↦ by
    have hum := hu m; have hwm := hw m; simp only [formalDiff_apply] at hum hwm
    have hdiff : wronskian a u w m - wronskian a u w (m - 1) =
        u m * ((a m : ℂ) * w (m + 1) + (a (m - 1) : ℂ) * w (m - 1)) -
          w m * ((a m : ℂ) * u (m + 1) + (a (m - 1) : ℂ) * u (m - 1)) := by
      simp only [wronskian_apply, show m - 1 + 1 = m by omega]; ring
    exact sub_eq_zero.mp (by rw [hdiff]; linear_combination u m * hwm - w m * hum)
  exact int_step_induction (P := fun m ↦ wronskian a u w m = wronskian a u w 0) rfl
    (fun m hm ↦ by rw [hstep (m + 1), add_sub_cancel_right, hm])
    (fun m hm ↦ by rw [← hstep m, hm]) n

private lemma det_sub_dirichletMatrix_add_two (a b : ℤ → ℝ) (z : ℂ) (m N : ℕ) :
    (z • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) - dirichletMatrix a b m (N + 2)).det =
      (z - (b ((m : ℤ) + (N + 1 : ℕ)) : ℂ)) *
        (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - dirichletMatrix a b m (N + 1)).det -
      (a ((m : ℤ) + (N : ℕ)) : ℂ) ^ 2 *
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b m N).det := by
  let M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ := z • 1 - dirichletMatrix a b m (N + 2)
  have hsucc_last : (Fin.last N).castSucc.succAbove (Fin.last N) = Fin.last (N + 1) := by
    ext; simp [Fin.succAbove]
  have hsub_last : M.submatrix Fin.castSucc Fin.castSucc =
      z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - dirichletMatrix a b m (N + 1) := by
    ext i j; simp [M, dirichletMatrix, Matrix.one_apply, Fin.ext_iff]
  let B := M.submatrix Fin.castSucc ((Fin.last N).castSucc.succAbove)
  have hB_det : B.det = -(a ((m : ℤ) + (N : ℕ)) : ℂ) *
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b m N).det := by
    have hlast : B (Fin.last N) (Fin.last N) = -(a ((m : ℤ) + (N : ℕ)) : ℂ) := by
      simp [B, M, hsucc_last, dirichletMatrix, Fin.ext_iff]
    have hzero : ∀ i : Fin N, B i.castSucc (Fin.last N) = 0 := fun i ↦ by
      have hi : (i : ℕ) < N := i.isLt
      simp only [B, M, Matrix.submatrix_apply, hsucc_last, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, dirichletMatrix_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> try omega
      simp
    have hminor : B.submatrix Fin.castSucc Fin.castSucc =
        z • (1 : Matrix (Fin N) (Fin N) ℂ) - dirichletMatrix a b m N := by
      ext i j
      have hsucc_j : (Fin.last N).castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
        ext; simp [Fin.succAbove]
      simp [B, M, hsucc_j, dirichletMatrix, Matrix.one_apply, Fin.ext_iff]
    rw [Matrix.det_succ_column B (Fin.last N), Fin.sum_univ_castSucc]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.succAbove_last, hminor, hlast, Fin.val_last]
    rw [Even.neg_one_pow ⟨N, rfl⟩, one_mul]
  change M.det = _; rw [Matrix.det_succ_row M (Fin.last (N + 1)), Fin.sum_univ_castSucc,
    Finset.sum_eq_single (Fin.last N)]
  · have hM_last_last : M (Fin.last (N + 1)) (Fin.last (N + 1)) =
        z - (b ((m : ℤ) + (N + 1 : ℕ)) : ℂ) := by simp [M, dirichletMatrix]
    have hM_last_prev : M (Fin.last (N + 1)) (Fin.last N).castSucc =
        -(a ((m : ℤ) + (N : ℕ)) : ℂ) := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, dirichletMatrix_apply,
        Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
    simp only [Fin.succAbove_last, hsub_last, hM_last_last, hM_last_prev]
    change (-1 : ℂ) ^ ((Fin.last (N + 1) : ℕ) + ((Fin.last N).castSucc : ℕ)) *
        -(a ((m : ℤ) + (N : ℕ)) : ℂ) * B.det +
      (-1 : ℂ) ^ ((Fin.last (N + 1) : ℕ) + (Fin.last (N + 1) : ℕ)) *
        (z - (b ((m : ℤ) + (N + 1 : ℕ)) : ℂ)) *
        (z • 1 - dirichletMatrix a b m (N + 1)).det = _
    simp only [hB_det, Fin.val_last, Fin.val_castSucc]
    rw [Odd.neg_one_pow ⟨N, by ring⟩, Even.neg_one_pow ⟨N + 1, rfl⟩]; ring
  · intro j _ hj
    have hjlt : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hj)
    have hM0 : M (Fin.last (N + 1)) j.castSucc = 0 := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, dirichletMatrix_apply,
        Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
    simp [hM0]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma dirichletPolyP_succ_succ (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    dirichletPolyP a b z (N + 2) = (z - (b (N + 1 : ℕ) : ℂ)) * dirichletPolyP a b z (N + 1) -
        (a N : ℂ) ^ 2 * dirichletPolyP a b z N := by
  simpa [dirichletPolyP_def] using det_sub_dirichletMatrix_add_two a b z 0 N

private lemma dirichletPolyQ_succ_succ (a b : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    dirichletPolyQ a b z (N + 2) = (z - (b (N + 1 : ℕ) : ℂ)) * dirichletPolyQ a b z (N + 1) -
        (a N : ℂ) ^ 2 * dirichletPolyQ a b z N := by
  cases N with
  | zero => simp [dirichletPolyQ_succ]
  | succ k =>
    have h := det_sub_dirichletMatrix_add_two a b z 1 k
    have hb_idx : ((1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have ha_idx : ((1 : ℕ) : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [hb_idx, ha_idx] at h

/-- Exact Dirichlet determinant representation of the $(N+1)$-step Jacobi transfer matrix product
$M^{(N+1)}(z; a, b)$ when $a_n \ne 0$ for all $n \in \mathbb{Z}$. -/
theorem transferProd_succ_eq_dirichlet {a : ℤ → ℝ} (b : ℤ → ℝ) (ha : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (N : ℕ) : transferProd a b z (N + 1) = Matrix.of
        ![![dirichletPolyP a b z (N + 1) / ∏ k ∈ Finset.range (N + 1), (a k : ℂ),
            -(dirichletPolyQ a b z (N + 1) / ∏ k ∈ Finset.range (N + 1), (a k : ℂ))],
          ![(a N : ℂ) * (dirichletPolyP a b z N / ∏ k ∈ Finset.range N, (a k : ℂ)),
            -((a N : ℂ) * (dirichletPolyQ a b z N / ∏ k ∈ Finset.range N, (a k : ℂ)))]] := by
  have hprod_ne : ∀ m : ℕ, (∏ k ∈ Finset.range m, (a k : ℂ)) ≠ 0 := fun m ↦
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr (ha k)
  induction N with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [transferProd, transferStep]
  | succ N ih =>
    rw [transferProd_succ, ih]
    have haN1 : (a (N + 1 : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha (N + 1 : ℕ))
    have haN : (a N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha N)
    have hπN : (∏ k ∈ Finset.range N, (a k : ℂ)) ≠ 0 := hprod_ne N
    have hπN1 : ∏ k ∈ Finset.range (N + 1), (a k : ℂ) =
        (∏ k ∈ Finset.range N, (a k : ℂ)) * (a N : ℂ) := Finset.prod_range_succ _ N
    have hπN2 : ∏ k ∈ Finset.range (N + 2), (a k : ℂ) =
        (∏ k ∈ Finset.range (N + 1), (a k : ℂ)) * (a (N + 1 : ℕ) : ℂ) :=
      Finset.prod_range_succ _ (N + 1)
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_zero]
      rw [transferStep_apply_zero_zero, transferStep_apply_zero_one,
        show N + 1 + 1 = N + 2 from rfl, dirichletPolyP_succ_succ, hπN2, hπN1]
      field_simp [haN1, haN, hπN]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_zero]
      change ((z - (b (N + 1 : ℕ) : ℂ)) / (a (N + 1 : ℕ) : ℂ)) *
          -(dirichletPolyQ a b z (N + 1) / ∏ k ∈ Finset.range (N + 1), (a k : ℂ)) +
        -(1 / (a (N + 1 : ℕ) : ℂ)) *
          -((a N : ℂ) * (dirichletPolyQ a b z N / ∏ k ∈ Finset.range N, (a k : ℂ))) =
        -(dirichletPolyQ a b z (N + 2) / ∏ k ∈ Finset.range (N + 2), (a k : ℂ))
      rw [dirichletPolyQ_succ_succ, hπN2, hπN1]
      field_simp [haN1, haN, hπN]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

end JacobiOperator
