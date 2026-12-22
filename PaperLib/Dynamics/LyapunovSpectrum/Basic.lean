module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete-Time Lyapunov Sequences, Transition Matrices, and Fundamental Systems

Foundational theory of discrete-time nonautonomous linear equations
$x(n + 1) = A(n)\,x(n)$ ($n \in \mathbb{N}^+$) on $\mathbb{R}^s$ (`EuclideanSpace ℝ (Fin s)`),
covering bounded-growth Lyapunov matrix sequences, two-sided transition matrices, solution spaces,
and fundamental systems of solutions (FSS). See `PaperLib.Dynamics.LyapunovSpectrum.Spectrum` for
upper Lyapunov exponents, sublevel filtrations, normal and incompressible FSS, Gaishun's
equivalence and existence theorems, and the well-defined Lyapunov spectrum.

## Main declarations

- `Dynamics.seqSupNorm`, `Dynamics.IsLyapunovSeq`, `Dynamics.lyapBound`,
  `Dynamics.norm_le_lyapBound`, `Dynamics.norm_inv_le_lyapBound`, `Dynamics.one_le_lyapBound`:
  uniform operator-norm bounds for invertible discrete matrix sequences.
- `Dynamics.forwardProd`, `Dynamics.transitionMatrix`, `Dynamics.transitionMatrix_self`,
  `Dynamics.transitionMatrix_succ_left`, `Dynamics.transitionMatrix_mul`,
  `Dynamics.transitionMatrix_inv`, `Dynamics.isUnit_transitionMatrix`,
  `Dynamics.norm_transitionMatrix_le`: two-sided discrete transition matrix $\Phi(n, m)$ and its
  cocycle, invertibility, and exponential growth estimates.
- `Dynamics.IsLinearDiscreteSol`, `Dynamics.isLinearDiscreteSol_iff_eq_transitionMatrix`,
  `Dynamics.solOfInit`, `Dynamics.solOfInit_self`, `Dynamics.isLinearDiscreteSol_solOfInit`,
  `Dynamics.IsFSS`, `Dynamics.isFSS_iff_linearIndependent_at`, `Dynamics.IsFSS.basisAt`:
  solution space and fundamental systems of solutions.

## References

* Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, Vasilii Zaitsev,
  *Lyapunov spectra behavior for linear discrete-time systems under small perturbations*,
  arXiv:2106.14691 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator

namespace Dynamics

section SequenceBounds

/-- The supremum norm $\sup_{n \in \mathbb{N}^+} \|F(n)\|$ of a sequence indexed by `ℕ+`. -/
noncomputable def seqSupNorm {α : Type*} [NormedAddCommGroup α] (F : ℕ+ → α) : ℝ :=
  iSup (fun n : ℕ+ ↦ ‖F n‖)

/-- Definitional unfolding of `Dynamics.seqSupNorm`. -/
lemma seqSupNorm_def {α : Type*} [NormedAddCommGroup α] (F : ℕ+ → α) :
    seqSupNorm F = iSup (fun n : ℕ+ ↦ ‖F n‖) := rfl

/-- The supremum norm of any `ℕ+`-indexed sequence is nonnegative. -/
lemma seqSupNorm_nonneg {α : Type*} [NormedAddCommGroup α] (F : ℕ+ → α) : 0 ≤ seqSupNorm F :=
  Real.iSup_nonneg fun n ↦ norm_nonneg (F n)

/-- Each term's norm is bounded above by `Dynamics.seqSupNorm` when the norms are bounded. -/
lemma norm_le_seqSupNorm {α : Type*} [NormedAddCommGroup α] {F : ℕ+ → α}
    (hF : BddAbove (Set.range fun n : ℕ+ ↦ ‖F n‖)) (n : ℕ+) : ‖F n‖ ≤ seqSupNorm F :=
  le_ciSup hF n

/-- Characterization of `Dynamics.seqSupNorm F ≤ c` for bounded-norm sequences. -/
lemma seqSupNorm_le_iff {α : Type*} [NormedAddCommGroup α] {F : ℕ+ → α}
    (hF : BddAbove (Set.range fun n : ℕ+ ↦ ‖F n‖)) (c : ℝ) :
    seqSupNorm F ≤ c ↔ ∀ n : ℕ+, ‖F n‖ ≤ c :=
  ciSup_le_iff hF

/-- A sequence `A : ℕ+ → Matrix (Fin s) (Fin s) ℝ` is a Lyapunov sequence if every `A n` is
invertible and both `‖A n‖` and `‖(A n)⁻¹‖` are uniformly bounded above in the $\ell^2$ operator
norm. -/
def IsLyapunovSeq {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : Prop :=
  (∀ n : ℕ+, IsUnit (A n)) ∧ BddAbove (Set.range fun n : ℕ+ ↦ ‖A n‖) ∧
    BddAbove (Set.range fun n : ℕ+ ↦ ‖(A n)⁻¹‖)

/-- Definitional unfolding of `Dynamics.IsLyapunovSeq`. -/
lemma isLyapunovSeq_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    IsLyapunovSeq A ↔ (∀ n : ℕ+, IsUnit (A n)) ∧ BddAbove (Set.range fun n : ℕ+ ↦ ‖A n‖) ∧
      BddAbove (Set.range fun n : ℕ+ ↦ ‖(A n)⁻¹‖) := Iff.rfl

/-- The uniform operator-norm bound $\max(\sup_n \|A(n)\|, \sup_n \|A(n)^{-1}\|)$ of a matrix
sequence. -/
noncomputable def lyapBound {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  max (seqSupNorm A) (seqSupNorm fun n ↦ (A n)⁻¹)

/-- Definitional unfolding of `Dynamics.lyapBound`. -/
lemma lyapBound_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    lyapBound A = max (seqSupNorm A) (seqSupNorm fun n ↦ (A n)⁻¹) := rfl

/-- The uniform operator-norm bound `Dynamics.lyapBound` is nonnegative. -/
lemma lyapBound_nonneg {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) : 0 ≤ lyapBound A :=
  (seqSupNorm_nonneg A).trans (le_max_left _ _)

/-- For a Lyapunov sequence `A`, every matrix `A n` satisfies `‖A n‖ ≤ lyapBound A`. -/
lemma norm_le_lyapBound {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (n : ℕ+) : ‖A n‖ ≤ lyapBound A :=
  (norm_le_seqSupNorm hA.2.1 n).trans (le_max_left _ _)

/-- For a Lyapunov sequence `A`, every inverse `(A n)⁻¹` satisfies `‖(A n)⁻¹‖ ≤ lyapBound A`. -/
lemma norm_inv_le_lyapBound {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (n : ℕ+) : ‖(A n)⁻¹‖ ≤ lyapBound A :=
  (norm_le_seqSupNorm hA.2.2 n).trans (le_max_right _ _)

private lemma norm_one_matrix_eq_one (s : ℕ) [NeZero s] : ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ = 1 := by
  have hdiag : (1 : Matrix (Fin s) (Fin s) ℝ) = Matrix.diagonal (fun _ : Fin s ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal]; simp

/-- In positive dimension `s ≠ 0`, the uniform bound `lyapBound A` of a Lyapunov sequence is at
least `1`. -/
theorem one_le_lyapBound {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) : 1 ≤ lyapBound A := by
  have hmul : A 1 * (A 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (A 1) ((A 1).isUnit_iff_isUnit_det.mp (hA.1 1))
  have h1 : 1 ≤ ‖A 1‖ * ‖(A 1)⁻¹‖ := by
    calc 1 = ‖(1 : Matrix (Fin s) (Fin s) ℝ)‖ := (norm_one_matrix_eq_one s).symm
      _ = ‖A 1 * (A 1)⁻¹‖ := by rw [hmul]
      _ ≤ ‖A 1‖ * ‖(A 1)⁻¹‖ := Matrix.l2_opNorm_mul _ _
  have h2 : ‖A 1‖ * ‖(A 1)⁻¹‖ ≤ lyapBound A * lyapBound A :=
    mul_le_mul (norm_le_lyapBound hA 1) (norm_inv_le_lyapBound hA 1)
      (norm_nonneg _) (lyapBound_nonneg A)
  have hb := lyapBound_nonneg A
  nlinarith [h1.trans h2]

end SequenceBounds

section TransitionMatrix

/-- Forward product $A(m + k - 1) \cdots A(m)$ of `k` consecutive matrices starting at `m : ℕ+`. -/
def forwardProd {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+) :
    ℕ → Matrix (Fin s) (Fin s) ℝ
  | 0 => 1
  | k + 1 => A ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ * forwardProd A m k

/-- Base case `k = 0` of `Dynamics.forwardProd`. -/
@[simp]
lemma forwardProd_zero {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+) :
    forwardProd A m 0 = 1 := rfl

/-- Recursive step `k + 1` of `Dynamics.forwardProd`. -/
@[simp]
lemma forwardProd_succ {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+) (k : ℕ) :
    forwardProd A m (k + 1) =
      A ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ * forwardProd A m k := rfl

private lemma forwardProd_succ_right {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (n : ℕ+) (k : ℕ) :
    forwardProd A n (k + 1) = forwardProd A (n + 1) k * A n := by
  induction k with
  | zero =>
    have h0 : (⟨(n : ℕ) + 0, Nat.add_pos_left n.pos 0⟩ : ℕ+) = n := Subtype.ext (add_zero _)
    rw [forwardProd_succ, h0, forwardProd_zero, Matrix.mul_one, forwardProd_zero, Matrix.one_mul]
  | succ k ih =>
    have hidx : (⟨(n : ℕ) + (k + 1), Nat.add_pos_left n.pos (k + 1)⟩ : ℕ+) =
        ⟨((n + 1 : ℕ+) : ℕ) + k, Nat.add_pos_left (n + 1).pos k⟩ :=
      Subtype.ext (by simp [Nat.add_assoc, Nat.add_comm])
    rw [forwardProd_succ, ih, ← Matrix.mul_assoc, hidx, ← forwardProd_succ]

private lemma forwardProd_add {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (m : ℕ+) (a b : ℕ) :
    forwardProd A m (a + b) =
      forwardProd A ⟨(m : ℕ) + a, Nat.add_pos_left m.pos a⟩ b * forwardProd A m a := by
  let m' : ℕ+ := ⟨(m : ℕ) + a, Nat.add_pos_left m.pos a⟩
  change forwardProd A m (a + b) = forwardProd A m' b * forwardProd A m a
  induction b with
  | zero => rw [add_zero, forwardProd_zero, Matrix.one_mul]
  | succ b ih =>
    have hidx : (⟨(m : ℕ) + (a + b), Nat.add_pos_left m.pos (a + b)⟩ : ℕ+) =
        ⟨(m' : ℕ) + b, Nat.add_pos_left m'.pos b⟩ := Subtype.ext (Nat.add_assoc _ _ _).symm
    rw [← Nat.add_assoc, forwardProd_succ, ih, ← Matrix.mul_assoc, hidx, ← forwardProd_succ]

private lemma isUnit_forwardProd {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) (m : ℕ+) (k : ℕ) :
    IsUnit (forwardProd A m k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih => exact (hA _).mul ih

/-- The discrete-time transition matrix $\Phi(n, m)$ from time `m` to time `n` for
$x(k + 1) = A(k)\,x(k)$. -/
noncomputable def transitionMatrix {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (n m : ℕ+) : Matrix (Fin s) (Fin s) ℝ :=
  if m ≤ n then forwardProd A m ((n : ℕ) - m)
  else (forwardProd A n ((m : ℕ) - n))⁻¹

/-- Definitional unfolding of `Dynamics.transitionMatrix`. -/
lemma transitionMatrix_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (n m : ℕ+) :
    transitionMatrix A n m =
      if m ≤ n then forwardProd A m ((n : ℕ) - m)
      else (forwardProd A n ((m : ℕ) - n))⁻¹ := rfl

private lemma transitionMatrix_of_le {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    {n m : ℕ+} (h : m ≤ n) :
    transitionMatrix A n m = forwardProd A m ((n : ℕ) - m) := by
  rw [transitionMatrix]; split_ifs; rfl

private lemma transitionMatrix_of_lt {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    {n m : ℕ+} (h : n < m) :
    transitionMatrix A n m = (forwardProd A n ((m : ℕ) - n))⁻¹ := by
  rw [transitionMatrix]; split_ifs with h'
  · exact absurd h' (not_le.mpr h)
  · rfl

/-- The transition matrix from `m` to `m` is the identity matrix. -/
@[simp]
theorem transitionMatrix_self {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+) :
    transitionMatrix A m m = 1 := by simp [transitionMatrix]

/-- Left recurrence $\Phi(n + 1, m) = A(n)\,\Phi(n, m)$ for the transition matrix. -/
theorem transitionMatrix_succ_left {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) (n m : ℕ+) :
    transitionMatrix A (n + 1) m = A n * transitionMatrix A n m := by
  by_cases hmn : m ≤ n
  · have hmn1 : m ≤ n + 1 := le_trans hmn (by exact_mod_cast Nat.le_succ (n : ℕ))
    have hsub : ((n + 1 : ℕ+) : ℕ) - (m : ℕ) = ((n : ℕ) - (m : ℕ)) + 1 := by
      have : (m : ℕ) ≤ (n : ℕ) := hmn; change (n : ℕ) + 1 - (m : ℕ) = _; omega
    have hidx : (⟨(m : ℕ) + ((n : ℕ) - (m : ℕ)),
        Nat.add_pos_left m.pos ((n : ℕ) - m)⟩ : ℕ+) = n := Subtype.ext (Nat.add_sub_of_le hmn)
    rw [transitionMatrix_of_le A hmn1, transitionMatrix_of_le A hmn, hsub, forwardProd_succ, hidx]
  · have hlt_nm : n < m := not_le.mp hmn
    have hnm : n + 1 ≤ m := by
      have : (n : ℕ) < (m : ℕ) := hlt_nm; change (n : ℕ) + 1 ≤ (m : ℕ); omega
    have hsub : (m : ℕ) - (n : ℕ) = ((m : ℕ) - ((n + 1 : ℕ+) : ℕ)) + 1 := by
      have : (n : ℕ) + 1 ≤ (m : ℕ) := hnm; change _ = (m : ℕ) - ((n : ℕ) + 1) + 1; omega
    have hmul : A n * (A n)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (A n) ((A n).isUnit_iff_isUnit_det.mp (hA n))
    rw [transitionMatrix_of_lt A hlt_nm, hsub, forwardProd_succ_right,
      Matrix.mul_inv_rev, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp
    · rw [transitionMatrix_of_lt A hlt]

/-- Every transition matrix of an invertible matrix sequence is a unit. -/
theorem isUnit_transitionMatrix {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) (n m : ℕ+) : IsUnit (transitionMatrix A n m) := by
  rw [transitionMatrix]; split_ifs
  · exact isUnit_forwardProd hA m _
  · exact Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_forwardProd hA n _)

/-- Inversion formula $\Phi(n, m)^{-1} = \Phi(m, n)$ for the transition matrix. -/
theorem transitionMatrix_inv {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) (n m : ℕ+) :
    (transitionMatrix A n m)⁻¹ = transitionMatrix A m n := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hdet : IsUnit (forwardProd A n ((m : ℕ) - n)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_forwardProd hA n _)
    rw [transitionMatrix_of_lt A hlt, transitionMatrix_of_le A hlt.le,
      Matrix.nonsing_inv_nonsing_inv _ hdet]
  · simp
  · rw [transitionMatrix_of_le A hgt.le, transitionMatrix_of_lt A hgt]

private lemma transitionMatrix_mul_of_le_of_le {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    {n k m : ℕ+} (hmk : m ≤ k) (hkn : k ≤ n) :
    transitionMatrix A n k * transitionMatrix A k m = transitionMatrix A n m := by
  have hmn : m ≤ n := hmk.trans hkn
  have hadd : ((k : ℕ) - (m : ℕ)) + ((n : ℕ) - (k : ℕ)) = (n : ℕ) - (m : ℕ) := by
    have h1 : (m : ℕ) ≤ (k : ℕ) := hmk; have h2 : (k : ℕ) ≤ (n : ℕ) := hkn; omega
  have hidx : (⟨(m : ℕ) + ((k : ℕ) - (m : ℕ)),
      Nat.add_pos_left m.pos ((k : ℕ) - m)⟩ : ℕ+) = k := Subtype.ext (Nat.add_sub_of_le hmk)
  rw [transitionMatrix_of_le A hkn, transitionMatrix_of_le A hmk, transitionMatrix_of_le A hmn,
    ← hadd, forwardProd_add, hidx]

private lemma transitionMatrix_mul_of_min_right {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) {n k m : ℕ+} (hmn : m ≤ n) (hmk : m ≤ k) :
    transitionMatrix A n k * transitionMatrix A k m = transitionMatrix A n m := by
  rcases le_total k n with hkn | hnk
  · exact transitionMatrix_mul_of_le_of_le hmk hkn
  · have hmul := transitionMatrix_mul_of_le_of_le (A := A) hmn hnk
    have hunit : IsUnit (transitionMatrix A k n).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transitionMatrix hA k n)
    rw [← transitionMatrix_inv hA k n, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private lemma transitionMatrix_mul_of_le {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) {n k m : ℕ+} (hmn : m ≤ n) :
    transitionMatrix A n k * transitionMatrix A k m = transitionMatrix A n m := by
  rcases le_total m k with hmk | hkm
  · exact transitionMatrix_mul_of_min_right hA hmn hmk
  · have hmul := transitionMatrix_mul_of_min_right hA (hkm.trans hmn) hkm
    have hunit : IsUnit (transitionMatrix A m k).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transitionMatrix hA m k)
    rw [← transitionMatrix_inv hA m k, ← hmul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]

/-- Cocycle (Chapman–Kolmogorov) identity $\Phi(n, k)\,\Phi(k, m) = \Phi(n, m)$. -/
theorem transitionMatrix_mul {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) (n k m : ℕ+) :
    transitionMatrix A n k * transitionMatrix A k m = transitionMatrix A n m := by
  rcases le_total m n with hmn | hnm
  · exact transitionMatrix_mul_of_le hA hmn
  · have hinv := congrArg Inv.inv (transitionMatrix_mul_of_le hA (k := k) hnm)
    rwa [Matrix.mul_inv_rev, transitionMatrix_inv hA m k, transitionMatrix_inv hA k n,
      transitionMatrix_inv hA m n] at hinv

private lemma norm_forwardProd_le {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (m : ℕ+) (k : ℕ) :
    ‖forwardProd A m k‖ ≤ (lyapBound A) ^ k := by
  induction k with
  | zero => simp [norm_one_matrix_eq_one s]
  | succ k ih =>
    rw [forwardProd_succ, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (norm_le_lyapBound hA _) ih (norm_nonneg _) (lyapBound_nonneg A))

private lemma norm_forwardProd_inv_le {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (m : ℕ+) (k : ℕ) :
    ‖(forwardProd A m k)⁻¹‖ ≤ (lyapBound A) ^ k := by
  induction k generalizing m with
  | zero => simp [norm_one_matrix_eq_one s]
  | succ k ih =>
    rw [forwardProd_succ_right, Matrix.mul_inv_rev, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (norm_inv_le_lyapBound hA m) (ih (m + 1))
        (norm_nonneg _) (lyapBound_nonneg A))

/-- Exponential operator-norm bound $\|\Phi(n, m)\| \le \mathrm{lyapBound}(A)^{|n - m|}$ for the
transition matrix of a Lyapunov sequence. -/
theorem norm_transitionMatrix_le {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (n m : ℕ+) :
    ‖transitionMatrix A n m‖ ≤ (lyapBound A) ^ Int.natAbs ((n : ℤ) - (m : ℤ)) := by
  by_cases hmn : m ≤ n
  · have hsub : Int.natAbs ((n : ℤ) - (m : ℤ)) = (n : ℕ) - (m : ℕ) := by
      have : (m : ℕ) ≤ (n : ℕ) := hmn
      change Int.natAbs ((n : ℤ) - (m : ℕ)) = (n : ℕ) - (m : ℕ)
      rw [← Int.ofNat_sub this, Int.natAbs_natCast]
    rw [transitionMatrix_of_le A hmn, hsub]
    exact norm_forwardProd_le hA m ((n : ℕ) - m)
  · have hlt : n < m := not_le.mp hmn
    have hsub : Int.natAbs ((n : ℤ) - (m : ℤ)) = (m : ℕ) - (n : ℕ) := by
      have : (n : ℕ) ≤ (m : ℕ) := hlt.le
      change Int.natAbs ((n : ℕ) - (m : ℤ)) = (m : ℕ) - (n : ℕ)
      rw [← Int.neg_sub (m : ℤ) (n : ℕ), Int.natAbs_neg, ← Int.ofNat_sub this, Int.natAbs_natCast]
    rw [transitionMatrix_of_lt A hlt, hsub]
    exact norm_forwardProd_inv_le hA n ((m : ℕ) - n)

end TransitionMatrix

section SolutionsAndFSS

/-- Predicate stating that `x : ℕ+ → EuclideanSpace ℝ (Fin s)` solves the discrete-time linear
system $x(n + 1) = A(n)\,x(n)$ for all `n : ℕ+`. -/
def IsLinearDiscreteSol {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (x : ℕ+ → EuclideanSpace ℝ (Fin s)) : Prop :=
  ∀ n : ℕ+, x (n + 1) = Matrix.toEuclideanLin (A n) (x n)

/-- Definitional unfolding of `Dynamics.IsLinearDiscreteSol`. -/
lemma isLinearDiscreteSol_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (x : ℕ+ → EuclideanSpace ℝ (Fin s)) :
    IsLinearDiscreteSol A x ↔ ∀ n : ℕ+, x (n + 1) = Matrix.toEuclideanLin (A n) (x n) := Iff.rfl

/-- Sum of two solutions of $x(n + 1) = A(n)\,x(n)$ is a solution. -/
lemma isLinearDiscreteSol_add {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    {x y : ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hx : IsLinearDiscreteSol A x) (hy : IsLinearDiscreteSol A y) :
    IsLinearDiscreteSol A (x + y) := fun n ↦ by
  simp [Pi.add_apply, hx n, hy n, map_add]

/-- Scalar multiple of a solution of $x(n + 1) = A(n)\,x(n)$ is a solution. -/
lemma isLinearDiscreteSol_smul {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (c : ℝ) {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x) :
    IsLinearDiscreteSol A (c • x) := fun n ↦ by
  simp [Pi.smul_apply, hx n, map_smul]

/-- Finite sum of solutions of $x(n + 1) = A(n)\,x(n)$ is a solution. -/
lemma isLinearDiscreteSol_sum {s : ℕ} {ι : Type*} (I : Finset ι)
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} {v : ι → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hv : ∀ i ∈ I, IsLinearDiscreteSol A (v i)) :
    IsLinearDiscreteSol A (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [IsLinearDiscreteSol]
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact isLinearDiscreteSol_add (hv a (Finset.mem_insert_self a I))
      (ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))

private lemma eq_toEuclideanLin_forwardProd {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x) (m : ℕ+) (k : ℕ) :
    x ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ =
      Matrix.toEuclideanLin (forwardProd A m k) (x m) := by
  induction k with
  | zero =>
    have h0 : (⟨(m : ℕ) + 0, Nat.add_pos_left m.pos 0⟩ : ℕ+) = m := Subtype.ext (add_zero _)
    rw [h0, forwardProd_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  | succ k ih =>
    let mk : ℕ+ := ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩
    have hmk : (⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ : ℕ+) = mk := rfl
    have hsucc : (⟨(m : ℕ) + (k + 1), Nat.add_pos_left m.pos (k + 1)⟩ : ℕ+) = (mk + 1 : ℕ+) :=
      Subtype.ext rfl
    rw [hmk] at ih
    rw [hsucc, hx, ih, forwardProd_succ, hmk, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]

/-- Characterization of solutions via the transition matrix: `x` solves $x(n+1) = A(n)\,x(n)$ iff
`x n = Matrix.toEuclideanLin (transitionMatrix A n m) (x m)` for all `n, m : ℕ+`. -/
theorem isLinearDiscreteSol_iff_eq_transitionMatrix {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ k : ℕ+, IsUnit (A k))
    (x : ℕ+ → EuclideanSpace ℝ (Fin s)) :
    IsLinearDiscreteSol A x ↔
      ∀ n m : ℕ+, x n = Matrix.toEuclideanLin (transitionMatrix A n m) (x m) := by
  refine ⟨fun hx n m ↦ ?_, fun h n ↦ ?_⟩
  · by_cases hmn : m ≤ n
    · have hidx : (⟨(m : ℕ) + ((n : ℕ) - (m : ℕ)),
          Nat.add_pos_left m.pos ((n : ℕ) - m)⟩ : ℕ+) = n := Subtype.ext (Nat.add_sub_of_le hmn)
      have hfp := eq_toEuclideanLin_forwardProd hx m ((n : ℕ) - m)
      rw [hidx] at hfp; rw [transitionMatrix_of_le A hmn, hfp]
    · have hnm : n ≤ m := (not_le.mp hmn).le
      have hidx : (⟨(n : ℕ) + ((m : ℕ) - (n : ℕ)),
          Nat.add_pos_left n.pos ((m : ℕ) - n)⟩ : ℕ+) = m := Subtype.ext (Nat.add_sub_of_le hnm)
      have hfp := eq_toEuclideanLin_forwardProd hx n ((m : ℕ) - n)
      rw [hidx] at hfp
      have hm_eq : x m = Matrix.toEuclideanLin (transitionMatrix A m n) (x n) := by
        rw [transitionMatrix_of_le A hnm, hfp]
      calc x n = Matrix.toEuclideanLin (transitionMatrix A n n) (x n) := by
            simp [Matrix.toEuclideanLin]
        _ = Matrix.toEuclideanLin (transitionMatrix A n m * transitionMatrix A m n) (x n) := by
            rw [transitionMatrix_mul hA n m n]
        _ = Matrix.toEuclideanLin (transitionMatrix A n m) (x m) := by
            rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hm_eq]
  · have htr : transitionMatrix A (n + 1) n = A n := by
      rw [transitionMatrix_succ_left hA n n, transitionMatrix_self, Matrix.mul_one]
    rw [h (n + 1) n, htr]

/-- The unique solution of $x(n + 1) = A(n)\,x(n)$ taking value `v` at time `m`. -/
noncomputable def solOfInit {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+)
    (v : EuclideanSpace ℝ (Fin s)) (n : ℕ+) : EuclideanSpace ℝ (Fin s) :=
  Matrix.toEuclideanLin (transitionMatrix A n m) v

/-- Definitional unfolding of `Dynamics.solOfInit`. -/
lemma solOfInit_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+)
    (v : EuclideanSpace ℝ (Fin s)) (n : ℕ+) :
    solOfInit A m v n = Matrix.toEuclideanLin (transitionMatrix A n m) v := rfl

/-- Evaluating `Dynamics.solOfInit A m v` at the initial time `m` returns `v`. -/
@[simp]
theorem solOfInit_self {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+)
    (v : EuclideanSpace ℝ (Fin s)) :
    solOfInit A m v m = v := by
  simp [solOfInit, Matrix.toEuclideanLin]

/-- For an invertible matrix sequence `A`, `Dynamics.solOfInit A m v` is a solution. -/
theorem isLinearDiscreteSol_solOfInit {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) (m : ℕ+) (v : EuclideanSpace ℝ (Fin s)) :
    IsLinearDiscreteSol A (solOfInit A m v) := fun n ↦ by
  simp only [solOfInit, transitionMatrix_succ_left hA n m, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Additivity of `Dynamics.solOfInit` in the initial condition. -/
@[simp]
theorem solOfInit_add {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+)
    (u v : EuclideanSpace ℝ (Fin s)) :
    solOfInit A m (u + v) = solOfInit A m u + solOfInit A m v := by
  ext n i; simp [solOfInit, map_add]

/-- Homogeneity of `Dynamics.solOfInit` in the initial condition. -/
@[simp]
theorem solOfInit_smul {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin s)) :
    solOfInit A m (c • v) = c • solOfInit A m v := by
  ext n i; simp [solOfInit, map_smul]

/-- Finite-sum linearity of `Dynamics.solOfInit` in the initial condition. -/
@[simp]
theorem solOfInit_sum {s : ℕ} {ι : Type*} (I : Finset ι)
    (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (m : ℕ+) (v : ι → EuclideanSpace ℝ (Fin s)) :
    solOfInit A m (∑ i ∈ I, v i) = ∑ i ∈ I, solOfInit A m (v i) := by
  ext n i; simp [solOfInit, map_sum]

/-- Any solution `x` of an invertible discrete system equals `Dynamics.solOfInit A m (x m)`. -/
theorem eq_solOfInit_of_isLinearDiscreteSol {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ k : ℕ+, IsUnit (A k))
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x) (m : ℕ+) :
    x = solOfInit A m (x m) := by
  ext n i; rw [(isLinearDiscreteSol_iff_eq_transitionMatrix hA x).mp hx n m, solOfInit]

/-- A family `Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)` is a fundamental system of solutions
(FSS) if each `Φ i` solves $x(n + 1) = A(n)\,x(n)$ and `Φ` is linearly independent over `ℝ`. -/
def IsFSS {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) : Prop :=
  (∀ i, IsLinearDiscreteSol A (Φ i)) ∧ LinearIndependent ℝ Φ

/-- Definitional unfolding of `Dynamics.IsFSS`. -/
lemma isFSS_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) :
    IsFSS A Φ ↔ (∀ i, IsLinearDiscreteSol A (Φ i)) ∧ LinearIndependent ℝ Φ := Iff.rfl

/-- A family of `s` solutions forms an FSS iff its values at any single time `m` are linearly
independent. -/
theorem isFSS_iff_linearIndependent_at {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hsol : ∀ i, IsLinearDiscreteSol A (Φ i)) (m : ℕ+) :
    IsFSS A Φ ↔ LinearIndependent ℝ (fun i ↦ Φ i m) := by
  refine ⟨fun hΦ ↦ Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_, fun hli ↦ ⟨hsol, ?_⟩⟩
  · have hsum : ∑ i, c i • Φ i = 0 := by
      ext n j
      have hsol_eq : ∀ i, Φ i n = Matrix.toEuclideanLin (transitionMatrix A n m) (Φ i m) :=
        fun i ↦ (isLinearDiscreteSol_iff_eq_transitionMatrix hA (Φ i)).mp (hsol i) n m
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hsol_eq, ← map_smul, ← map_sum,
        hc, map_zero, PiLp.zero_apply]
    exact Fintype.linearIndependent_iff.mp hΦ.2 c hsum
  · exact Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hli c (by simpa using congrFun hc m)

/-- The basis of `EuclideanSpace ℝ (Fin s)` obtained by evaluating a fundamental system of
solutions `Φ` at time `m`. -/
noncomputable def IsFSS.basisAt {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hΦ : IsFSS A Φ) (m : ℕ+) : Module.Basis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ Φ i m)
    ((isFSS_iff_linearIndependent_at hA hΦ.1 m).mp hΦ) (by simp)

/-- Evaluation of `Dynamics.IsFSS.basisAt` at index `i` gives `Φ i m`. -/
@[simp]
lemma IsFSS.basisAt_apply {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : ∀ k : ℕ+, IsUnit (A k)) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hΦ : IsFSS A Φ) (m : ℕ+) (i : Fin s) :
    hΦ.basisAt hA m i = Φ i m := by
  simp [IsFSS.basisAt]

end SolutionsAndFSS

end Dynamics
