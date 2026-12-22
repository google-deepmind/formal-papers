module

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Orthogonal Trace Maximization, Abel Summation, and von Neumann's Trace Inequality

Real finite-dimensional matrix trace maximization inside `namespace Matrix`:
1. Orthogonal trace maximization & Procrustes optimality (`(P * Q).trace ≤ P.trace`, equality iff
   `P * Q = P`, general square polar alignment).
2. Doubly substochastic matrices (`Matrix.IsDoublySubstochastic`), Bessel overlap squares
   `((Uᵀ * V) i j) ^ 2`, Abel summation gap identity & bounds, and strict-monotonicity rigidity.
3. von Neumann trace inequality (SVD & matrix forms on `Fin m × Fin n` and general finite types),
   three-term gap identity, PSD consequence (`Xᵀ * Y` and `X * Yᵀ`), and `iff` simultaneous SVD
   characterization for simple positive spectra.
4. Concrete `Fin 2` non-vacuity, non-tautology, strict separation, and attainment witnesses.

## Main declarations

* `Matrix.sq_frobeniusNorm_sub_mul_eq`, `Matrix.sq_frobeniusNorm_sub_mul_of_transpose_mul_eq_one`,
  `Matrix.sq_frobeniusNorm_sub_mul_of_mul_transpose_eq_one`,
  `Matrix.PosSemidef.trace_mul_le_of_transpose_mul_eq_one`,
  `Matrix.PosSemidef.abs_trace_mul_le_of_transpose_mul_eq_one`,
  `Matrix.PosSemidef.trace_mul_eq_iff_mul_eq_self`, `Matrix.trace_mul_le_of_posSemidef_mul`,
  `Matrix.abs_trace_mul_le_of_posSemidef_mul`, `Matrix.trace_mul_eq_iff_of_posSemidef_mul`,
  `Matrix.frobeniusNorm_sub_mul_ge_of_posSemidef_mul`, `Matrix.exists_orthogonal_posSemidef_mul`.
* `Matrix.IsDoublySubstochastic`, `Matrix.isDoublySubstochastic_def`,
  `Matrix.isDoublySubstochastic_iff`, `Matrix.isDoublySubstochastic_transpose`,
  `Matrix.isDoublySubstochastic_zero`, `Matrix.isDoublySubstochastic_one`,
  `Matrix.isDoublySubstochastic_submatrix_equiv`, `Matrix.IsDoublySubstochastic.sum_block_le`,
  `Matrix.sum_sq_sub_proj_eq_sub_sum_sq`, `Matrix.isDoublySubstochastic_sq_transpose_mul`,
  `Matrix.sum_mul_mul_le_of_isDoublySubstochastic`,
  `Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq`,
  `Matrix.eq_one_of_sum_mul_mul_eq_of_strictAnti_pos`.
* `Matrix.trace_transpose_mul_svd_eq_sum`, `Matrix.trace_transpose_mul_svd_gap`,
  `Matrix.abs_trace_transpose_mul_svd_le`, `Matrix.abs_trace_transpose_mul_svd_le_of_eq`,
  `Matrix.abs_trace_transpose_mul_le_sum_mul_singularValues_fin`,
  `Matrix.trace_transpose_mul_le_sum_mul_singularValues_fin`,
  `Matrix.abs_trace_transpose_mul_le_sum_mul_singularValues`,
  `Matrix.trace_transpose_mul_le_sum_mul_singularValues`, `Matrix.svd_trace_eq_imp_inner_eq`,
  `Matrix.svd_trace_eq_imp_posSemidef_transpose_mul`,
  `Matrix.svd_trace_eq_imp_posSemidef_mul_transpose`,
  `Matrix.trace_transpose_mul_eq_sum_mul_singularValues_imp_posSemidef`,
  `Matrix.trace_transpose_mul_eq_of_simultaneous_svd`, `Matrix.svd_trace_eq_iff_of_strictAnti_pos`.
* `Matrix.exists_isDoublySubstochastic_fin_two`, `Matrix.exists_not_isDoublySubstochastic_fin_two`,
  `Matrix.exists_posSemidef_orthogonal_trace_lt_fin_two`,
  `Matrix.exists_vonNeumann_trace_lt_fin_two`, `Matrix.exists_vonNeumann_trace_eq_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Orthogonal Trace Maximization and Procrustes Optimality -/
section OrthogonalTraceMax
open scoped Matrix.Norms.Frobenius MatrixOrder

private lemma frobenius_norm_sq_eq_trace_real {k m : Type*} [Fintype k] [Fintype m]
    (A : Matrix k m ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq A, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- **Orthogonal Procrustes expansion**: `‖A - B * Q‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * tr(Aᵀ B Q)`. -/
theorem sq_frobeniusNorm_sub_mul_eq {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (A B : Matrix k m ℝ) {Q : Matrix m m ℝ} (hQ : Qᵀ * Q = 1) :
    ‖A - B * Q‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (Aᵀ * B * Q).trace := by
  simp_rw [frobenius_norm_sq_eq_trace_real]
  rw [show (A - B * Q)ᵀ * (A - B * Q) = Aᵀ * A - Aᵀ * B * Q - Qᵀ * Bᵀ * A + Qᵀ * (Bᵀ * B) * Q by
      rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]; abel, trace_add, trace_sub, trace_sub,
    show (Qᵀ * Bᵀ * A).trace = (Aᵀ * B * Q).trace by
      rw [← trace_transpose (Qᵀ * Bᵀ * A), transpose_mul, transpose_mul, transpose_transpose,
        transpose_transpose, Matrix.mul_assoc],
    show (Qᵀ * (Bᵀ * B) * Q).trace = (Bᵀ * B).trace by
      rw [trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.one_mul]]; ring

/-- **Frobenius–trace identity for orthogonal right perturbation** (`Qᵀ * Q = 1`). -/
theorem sq_frobeniusNorm_sub_mul_of_transpose_mul_eq_one {k m : Type*} [Fintype k] [Fintype m]
    [DecidableEq m] (R : Matrix k m ℝ) {Q : Matrix m m ℝ} (hQ : Qᵀ * Q = 1) :
    ‖R - R * Q‖ ^ 2 = 2 * ((Rᵀ * R).trace - (Rᵀ * R * Q).trace) := by
  rw [sq_frobeniusNorm_sub_mul_eq R R hQ, frobenius_norm_sq_eq_trace_real]; ring

/-- Variant of `sq_frobeniusNorm_sub_mul_of_transpose_mul_eq_one` assuming `Q * Qᵀ = 1`. -/
theorem sq_frobeniusNorm_sub_mul_of_mul_transpose_eq_one {k m : Type*} [Fintype k] [Fintype m]
    [DecidableEq m] (R : Matrix k m ℝ) {Q : Matrix m m ℝ} (hQ : Q * Qᵀ = 1) :
    ‖R - R * Q‖ ^ 2 = 2 * ((Rᵀ * R).trace - (Rᵀ * R * Q).trace) :=
  sq_frobeniusNorm_sub_mul_of_transpose_mul_eq_one R (mul_eq_one_comm.mpr hQ)

private lemma posSemidef_exists_sq_real {m : Type*} [Fintype m] {P : Matrix m m ℝ}
    (hP : P.PosSemidef) : ∃ R : Matrix m m ℝ, Rᵀ = R ∧ Rᵀ * R = P := by
  classical
  have hsym : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  exact ⟨CFC.sqrt P, hsym, by rw [hsym]; simpa only [hsym] using hP.sqrt_mul_transpose_sqrt⟩

section SquareMax
variable {m : Type*} [Fintype m] [DecidableEq m]
private lemma ortho_align_aux {A U₀ U : Matrix m m ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (hU : Uᵀ * U = 1) :
    (U₀ᵀ * U)ᵀ * (U₀ᵀ * U) = 1 ∧ A * U₀ * (U₀ᵀ * U) = A * U := by
  have hU₀r : U₀ * U₀ᵀ = 1 := mul_eq_one_comm.mp hU₀
  exact ⟨by rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U₀, hU₀r,
      Matrix.one_mul, hU], by rw [Matrix.mul_assoc, ← Matrix.mul_assoc U₀, hU₀r, Matrix.one_mul]⟩

private lemma neg_ortho {Q : Matrix m m ℝ} (hQ : Qᵀ * Q = 1) : (-Q)ᵀ * (-Q) = 1 := by
  rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hQ]

/-- **PSD orthogonal trace bound**: `(P * Q).trace ≤ P.trace` for real PSD `P`, orthogonal `Q`. -/
theorem PosSemidef.trace_mul_le_of_transpose_mul_eq_one {P Q : Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : Qᵀ * Q = 1) : (P * Q).trace ≤ P.trace := by
  obtain ⟨R, -, hR⟩ := posSemidef_exists_sq_real hP
  have hid := sq_frobeniusNorm_sub_mul_of_transpose_mul_eq_one R hQ
  rw [hR] at hid; linarith [sq_nonneg ‖R - R * Q‖]

/-- Absolute-value PSD trace bound: `|(P * Q).trace| ≤ P.trace`. -/
theorem PosSemidef.abs_trace_mul_le_of_transpose_mul_eq_one {P Q : Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : Qᵀ * Q = 1) : |(P * Q).trace| ≤ P.trace := by
  have hle := hP.trace_mul_le_of_transpose_mul_eq_one (neg_ortho hQ)
  rw [Matrix.mul_neg, trace_neg] at hle
  exact abs_le.mpr ⟨by linarith, hP.trace_mul_le_of_transpose_mul_eq_one hQ⟩

/-- **PSD orthogonal trace equality characterization**: `(P * Q).trace = P.trace ↔ P * Q = P`. -/
theorem PosSemidef.trace_mul_eq_iff_mul_eq_self {P Q : Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : Qᵀ * Q = 1) : (P * Q).trace = P.trace ↔ P * Q = P := by
  refine ⟨fun htr ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨R, -, hR⟩ := posSemidef_exists_sq_real hP
  have hid := sq_frobeniusNorm_sub_mul_of_transpose_mul_eq_one R hQ
  rw [hR, htr, sub_self, mul_zero] at hid
  rw [← hR, Matrix.mul_assoc, (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hid))).symm]

/-- **General square orthogonal trace maximization**. -/
theorem trace_mul_le_of_posSemidef_mul {A U₀ U : Matrix m m ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hP : (A * U₀).PosSemidef) (hU : Uᵀ * U = 1) :
    (A * U).trace ≤ (A * U₀).trace := by
  obtain ⟨hQ, hmul⟩ := ortho_align_aux (A := A) hU₀ hU
  simpa only [hmul] using hP.trace_mul_le_of_transpose_mul_eq_one hQ

/-- Absolute-value general orthogonal trace bound: `|(A * U).trace| ≤ (A * U₀).trace`. -/
theorem abs_trace_mul_le_of_posSemidef_mul {A U₀ U : Matrix m m ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hP : (A * U₀).PosSemidef) (hU : Uᵀ * U = 1) :
    |(A * U).trace| ≤ (A * U₀).trace := by
  have hle := trace_mul_le_of_posSemidef_mul hU₀ hP (neg_ortho hU)
  rw [Matrix.mul_neg, trace_neg] at hle
  exact abs_le.mpr ⟨by linarith, trace_mul_le_of_posSemidef_mul hU₀ hP hU⟩

/-- **General square orthogonal trace equality characterization**. -/
theorem trace_mul_eq_iff_of_posSemidef_mul {A U₀ U : Matrix m m ℝ}
    (hU₀ : U₀ᵀ * U₀ = 1) (hP : (A * U₀).PosSemidef) (hU : Uᵀ * U = 1) :
    (A * U).trace = (A * U₀).trace ↔ A * U = A * U₀ := by
  obtain ⟨hQ, hmul⟩ := ortho_align_aux (A := A) hU₀ hU
  simpa only [hmul] using hP.trace_mul_eq_iff_mul_eq_self hQ

/-- **Orthogonal Procrustes optimality**: Frobenius optimality of polar alignment `U₀`. -/
theorem frobeniusNorm_sub_mul_ge_of_posSemidef_mul {k : Type*} [Fintype k]
    (A B : Matrix k m ℝ) {U₀ U : Matrix m m ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (hP : (Aᵀ * B * U₀).PosSemidef) (hU : Uᵀ * U = 1) :
    ‖A - B * U₀‖ ≤ ‖A - B * U‖ ∧ (‖A - B * U₀‖ = ‖A - B * U‖ ↔ Aᵀ * B * U = Aᵀ * B * U₀) := by
  have h1 := sq_frobeniusNorm_sub_mul_eq A B hU₀; have h2 := sq_frobeniusNorm_sub_mul_eq A B hU
  have htr := trace_mul_le_of_posSemidef_mul hU₀ hP hU
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith), ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]
  exact ⟨fun h ↦ (trace_mul_eq_iff_of_posSemidef_mul hU₀ hP hU).mp (by linarith),
    fun h ↦ by have := (trace_mul_eq_iff_of_posSemidef_mul hU₀ hP hU).mpr h; linarith⟩

/-- Every real square matrix `A : Matrix m m ℝ` admits an orthogonal polar alignment `U₀` with
`U₀ᵀ * U₀ = 1` and `(A * U₀).PosSemidef`. -/
theorem exists_orthogonal_posSemidef_mul (A : Matrix m m ℝ) :
    ∃ U₀ : Matrix m m ℝ, U₀ᵀ * U₀ = 1 ∧ (A * U₀).PosSemidef := by
  let e := Fintype.equivFin m; let Af := A.submatrix e.symm e.symm
  obtain ⟨D, hD⟩ := exists_fullSVD Af
  have hUr : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hD.1
  have hVl : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.2.1
  let Uf := D.V * D.Uᵀ; let ds : Fin (Fintype.card m) → ℝ := fun i ↦ D.s ⟨i.val, by simp [i.isLt]⟩
  have hsig : D.sigmaMatrix = Matrix.diagonal ds := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [FullSVD.sigmaMatrix_apply, ds]
    · simp [FullSVD.sigmaMatrix_apply, show (i : ℕ) ≠ j from fun h ↦ hij (Fin.ext h),
        Matrix.diagonal_apply_ne _ hij]
  refine ⟨Uf.submatrix e e, ?_, ?_⟩
  · change Ufᵀ.submatrix e e * Uf.submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv Ufᵀ Uf e e e, show Ufᵀ * Uf = 1 by
      simp only [Uf, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Vᵀ, hVl, Matrix.one_mul, hUr], Matrix.submatrix_one_equiv]
  · rw [show A * Uf.submatrix e e = (Af * Uf).submatrix e e by
      conv_lhs => rw [show A = Af.submatrix e e by ext i j; simp [Af]]
      exact Matrix.submatrix_mul_equiv Af Uf e e e]
    refine Matrix.PosSemidef.submatrix ?_ e
    rw [show Af * Uf = D.U * Matrix.diagonal ds * D.Uᵀ by
      rw [hD.2.2.2.2, FullSVD.eval_def, hsig]; simp only [Uf, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Vᵀ, hVl, Matrix.one_mul]]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal fun i ↦ hD.2.2.1 _).mul_mul_conjTranspose_same D.U
end SquareMax
end OrthogonalTraceMax

/-! ### 2. Doubly Substochastic Matrices, Bessel Squares, and Abel Summation -/
section DoublySubstochastic

/-- A rectangular real matrix `W : Matrix α β ℝ` is *doubly substochastic* if every entry is
nonnegative and every row sum and column sum is at most `1`. -/
def IsDoublySubstochastic {α β : Type*} [Fintype α] [Fintype β] (W : Matrix α β ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j ≤ 1) ∧ (∀ j, ∑ i, W i j ≤ 1)

section API
variable {α β : Type*} [Fintype α] [Fintype β] {W : Matrix α β ℝ}
theorem isDoublySubstochastic_def (W : Matrix α β ℝ) : W.IsDoublySubstochastic ↔
    (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j ≤ 1) ∧ (∀ j, ∑ i, W i j ≤ 1) := Iff.rfl

theorem isDoublySubstochastic_iff (W : Matrix α β ℝ) : W.IsDoublySubstochastic ↔
    (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j ≤ 1) ∧ (∀ j, ∑ i, W i j ≤ 1) := Iff.rfl

theorem IsDoublySubstochastic.nonneg (hW : W.IsDoublySubstochastic) (i : α) (j : β) : 0 ≤ W i j :=
  hW.1 i j

theorem IsDoublySubstochastic.sum_row_le (hW : W.IsDoublySubstochastic) (i : α) : ∑ j, W i j ≤ 1 :=
  hW.2.1 i

theorem IsDoublySubstochastic.sum_col_le (hW : W.IsDoublySubstochastic) (j : β) : ∑ i, W i j ≤ 1 :=
  hW.2.2 j

theorem IsDoublySubstochastic.le_one (hW : W.IsDoublySubstochastic) (i : α) (j : β) : W i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hW.nonneg i k) (Finset.mem_univ j)).trans (hW.sum_row_le i)

/-- The sum of entries of a doubly substochastic matrix over `s × t` is at most
`min s.card t.card`. -/
theorem IsDoublySubstochastic.sum_block_le (hW : W.IsDoublySubstochastic)
    (s : Finset α) (t : Finset β) : ∑ i ∈ s, ∑ j ∈ t, W i j ≤ min (s.card : ℝ) (t.card : ℝ) :=
  le_min ((Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_univ_sum_of_nonneg (hW.nonneg i)).trans
      (hW.sum_row_le i)).trans_eq (by simp))
    ((Finset.sum_comm (f := fun i j ↦ W i j)).trans_le <| (Finset.sum_le_sum fun j _ ↦
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hW.nonneg i j).trans
        (hW.sum_col_le j)).trans_eq (by simp))

theorem IsDoublySubstochastic.transpose (hW : W.IsDoublySubstochastic) :
    Wᵀ.IsDoublySubstochastic := ⟨fun j i ↦ hW.1 i j, hW.2.2, hW.2.1⟩

@[simp, grind =] theorem isDoublySubstochastic_transpose (W : Matrix α β ℝ) :
    Wᵀ.IsDoublySubstochastic ↔ W.IsDoublySubstochastic :=
  ⟨fun h ↦ by simpa only [Matrix.transpose_transpose] using h.transpose,
    IsDoublySubstochastic.transpose⟩

@[simp] theorem isDoublySubstochastic_zero : (0 : Matrix α β ℝ).IsDoublySubstochastic :=
  ⟨fun _ _ ↦ le_refl 0, fun _ ↦ by simp, fun _ ↦ by simp⟩

@[simp] theorem isDoublySubstochastic_one [DecidableEq α] :
    (1 : Matrix α α ℝ).IsDoublySubstochastic :=
  ⟨fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
    fun i ↦ by simp [Matrix.one_apply], fun j ↦ by simp [Matrix.one_apply]⟩

@[simp] theorem isDoublySubstochastic_submatrix_equiv {α' β' : Type*} [Fintype α'] [Fintype β']
    (W : Matrix α β ℝ) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (W.submatrix e₁ e₂).IsDoublySubstochastic ↔ W.IsDoublySubstochastic := by
  refine ⟨fun h ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun h ↦ ⟨fun i j ↦ h.1 (e₁ i) (e₂ j), fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa using h.1 (e₁.symm i) (e₂.symm j)
  · rw [← Equiv.sum_comp e₂]; simpa using h.2.1 (e₁.symm i)
  · rw [← Equiv.sum_comp e₁]; simpa using h.2.2 (e₂.symm j)
  · exact (Equiv.sum_comp e₂ fun b ↦ W (e₁ i) b).trans_le (h.2.1 (e₁ i))
  · exact (Equiv.sum_comp e₁ fun a ↦ W a (e₂ j)).trans_le (h.2.2 (e₂ j))

private lemma sum_row_eq_one_of_block_sum (hW : W.IsDoublySubstochastic) {s : Finset α}
    {t : Finset β} (hsat : ∑ i ∈ s, ∑ j ∈ t, W i j = (s.card : ℝ)) {i : α} (hi : i ∈ s) :
    ∑ j ∈ t, W i j = 1 := by
  have hsum : ∑ a ∈ s, (1 - ∑ j ∈ t, W a j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsat, sub_self]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ by
    linarith [Finset.sum_le_univ_sum_of_nonneg (f := fun j ↦ W a j) (hW.nonneg a) (s := t),
      hW.sum_row_le a]).mp hsum i hi]
end API

private lemma transpose_mul_apply_symm {m p q : Type*} [Fintype m]
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (i : p) (j : q) : (Bᵀ * A) j i = (Aᵀ * B) i j := by
  simp only [Matrix.mul_apply, transpose_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_min_self_eq {r : ℕ} (f g : Fin r → ℝ) :
    (∑ k : Fin (min r r), f (k.castLE (min_le_left _ _)) * g (k.castLE (min_le_right _ _))) =
      ∑ i : Fin r, f i * g i :=
  Fintype.sum_equiv (Fin.castOrderIso (min_self r)).toEquiv _ _ fun _ ↦ rfl

private lemma double_sum_eq_zero_at {α β : Type*} [Fintype α] [Fintype β] {f : α → β → ℝ}
    (hnn : ∀ a b, 0 ≤ f a b) (h0 : ∑ a, ∑ b, f a b = 0) (a : α) (b : β) : f a b = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn a y).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y).mp
      h0 a (Finset.mem_univ a)) b (Finset.mem_univ b)

/-- **Bessel orthogonal projection residual identity** for orthonormal-column `V` (`Vᵀ * V = 1`). -/
theorem sum_sq_sub_proj_eq_sub_sum_sq {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (u : m → ℝ) {V : Matrix m s ℝ} (hV : Vᵀ * V = 1) :
    ∑ k : m, (u k - (V *ᵥ (Vᵀ *ᵥ u)) k) ^ 2 =
      dotProduct u u - ∑ j : s, (dotProduct u fun k ↦ V k j) ^ 2 := by
  let c : s → ℝ := Vᵀ *ᵥ u
  rw [show ∑ k : m, (u k - (V *ᵥ c) k) ^ 2 =
        dotProduct u u - 2 * dotProduct u (V *ᵥ c) + dotProduct (V *ᵥ c) (V *ᵥ c) by
      simp_rw [show ∀ k : m, (u k - (V *ᵥ c) k) ^ 2 =
          u k * u k - 2 * (u k * (V *ᵥ c) k) + (V *ᵥ c) k * (V *ᵥ c) k from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl,
    show dotProduct u (V *ᵥ c) = dotProduct c c by rw [dotProduct_mulVec, ← mulVec_transpose],
    show dotProduct (V *ᵥ c) (V *ᵥ c) = dotProduct c c by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec],
    show dotProduct c c = ∑ j : s, (dotProduct u fun k ↦ V k j) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [sq]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

private lemma sum_sq_transpose_mul_row_le_one {m p q : Type*} [Fintype m] [Fintype q]
    [DecidableEq p] [DecidableEq q] {A : Matrix m p ℝ} {B : Matrix m q ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (i : p) : ∑ j : q, ((Aᵀ * B) i j) ^ 2 ≤ 1 := by
  let u : m → ℝ := fun k ↦ A k i
  have hid := sum_sq_sub_proj_eq_sub_sum_sq u hB
  rw [show dotProduct u u = 1 by
      simpa only [u, dotProduct, Matrix.mul_apply, transpose_apply] using
        (show (Aᵀ * A) i i = 1 by rw [hA, one_apply_eq]),
    show (∑ j : q, (dotProduct u fun k ↦ B k j) ^ 2) = ∑ j : q, ((Aᵀ * B) i j) ^ 2 from rfl] at hid
  linarith [Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ _) ↦
    sq_nonneg (u k - (B *ᵥ (Bᵀ *ᵥ u)) k)]

/-- **Orthonormal-column inner product squares are doubly substochastic**. -/
theorem isDoublySubstochastic_sq_transpose_mul {m r s : Type*} [Fintype m] [Fintype r]
    [Fintype s] [DecidableEq r] [DecidableEq s] {U : Matrix m r ℝ} {V : Matrix m s ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    IsDoublySubstochastic (Matrix.of fun i j ↦ ((Uᵀ * V) i j) ^ 2) :=
  ⟨fun _ _ ↦ sq_nonneg _, fun i ↦ sum_sq_transpose_mul_row_le_one hU hV i, fun j ↦
    le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      simp only [of_apply, transpose_mul_apply_symm V U j i]))
      (sum_sq_transpose_mul_row_le_one hV hU j)⟩

/-! #### Abel Summation (Summation by Parts) -/
private def abelDiff {r : ℕ} (σ : Fin r → ℝ) (k : Fin r) : ℝ :=
  if h : k.val + 1 < r then σ k - σ ⟨k.val + 1, h⟩ else σ k

private lemma abelDiff_nonneg {r : ℕ} {σ : Fin r → ℝ} (hnn : ∀ i, 0 ≤ σ i)
    (hanti : Antitone σ) (k : Fin r) : 0 ≤ abelDiff σ k := by
  unfold abelDiff; split_ifs with h
  · exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ k.val)))
  · exact hnn k

private lemma card_filter_le_fin {r : ℕ} (p : Fin r) :
    (Finset.univ.filter (fun i : Fin r ↦ i ≤ p)).card = p.val + 1 := by
  rw [show Finset.univ.filter (· ≤ p) = Finset.univ.filter (fun i : Fin r ↦ i.val < p.val + 1) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]; rfl,
    Fin.card_filter_val_lt]; omega

private lemma sum_abelDiff_eq {r : ℕ} (σ : Fin r → ℝ) (i : Fin r) :
    (∑ k : Fin r, if i ≤ k then abelDiff σ k else 0) = σ i := by
  let f : ℕ → ℝ := fun k ↦ if h : k < r then σ ⟨k, h⟩ else 0
  have htel : ∀ n, ∑ m ∈ Finset.range n, (f (i.val + m) - f (i.val + m + 1)) =
      f i.val - f (i.val + n) :=
    fun n ↦ by induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, Nat.add_assoc]; ring
  rw [← Finset.sum_filter, show ∑ k ∈ Finset.univ.filter (i ≤ ·), abelDiff σ k =
      ∑ m ∈ Finset.range (r - i.val), (f (i.val + m) - f (i.val + m + 1)) by
    refine Finset.sum_nbij (fun k ↦ k.val - i.val) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · have : i.val ≤ k.val := (Finset.mem_filter.mp hk).2; exact Finset.mem_range.mpr (by omega)
    · have : i.val ≤ a.val := (Finset.mem_filter.mp ha).2
      have : i.val ≤ b.val := (Finset.mem_filter.mp hb).2
      dsimp at h; exact Fin.ext (by omega)
    · have hm' := Finset.mem_range.mp hm
      exact ⟨⟨i.val + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change i.val ≤ i.val + m; omega⟩, by dsimp; omega⟩
    · have hi : i.val ≤ k.val := (Finset.mem_filter.mp hk).2
      have hkeq : i.val + (k.val - i.val) = k.val := by omega
      simp only [abelDiff, f, hkeq, k.isLt, ↓reduceDIte]; split_ifs <;> simp, htel (r - i.val)]
  simp [f, i.isLt]

private lemma abel_sum_bilinear_eq {r₁ r₂ : ℕ} (σ : Fin r₁ → ℝ) (γ : Fin r₂ → ℝ)
    (W : Matrix (Fin r₁) (Fin r₂) ℝ) : ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * W i j =
      ∑ p : Fin r₁, ∑ q : Fin r₂, abelDiff σ p * abelDiff γ q *
        ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j := by
  let f : Fin r₁ → Fin r₂ → Fin r₁ → Fin r₂ → ℝ := fun i j p q ↦
    (if i ≤ p then abelDiff σ p else 0) * (if j ≤ q then abelDiff γ q else 0) * W i j
  simp_rw [show ∀ i j, σ i * γ j * W i j = ∑ p, ∑ q, f i j p q from fun i j ↦ by
    rw [← sum_abelDiff_eq σ i, ← sum_abelDiff_eq γ j, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]]
  rw [show (∑ i, ∑ j, ∑ p, ∑ q, f i j p q) = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hip : i ≤ p
  · simp only [f, hip, ite_true, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjq : j ≤ q <;> simp [hjq, mul_assoc]
  · simp [f, hip]

private lemma abel_gap_identity {r₁ r₂ : ℕ} (σ : Fin r₁ → ℝ) (γ : Fin r₂ → ℝ)
    (W : Matrix (Fin r₁) (Fin r₂) ℝ) :
    (∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) -
      ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * W i j =
      ∑ p : Fin r₁, ∑ q : Fin r₂, abelDiff σ p * abelDiff γ q * (min (p.val + 1 : ℝ) (q.val +
          1 : ℝ) -
        ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j) := by
  rw [show (∑ k : Fin (min r₁ r₂),
        σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) =
      ∑ p : Fin r₁, ∑ q : Fin r₂, abelDiff σ p * abelDiff γ q * min (p.val + 1 : ℝ) (q.val +
          1 : ℝ) by
      simp_rw [show ∀ k : Fin (min r₁ r₂),
          σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)) =
            ∑ p : Fin r₁, ∑ q : Fin r₂,
              (if k.val ≤ p.val then abelDiff σ p else 0) * (if k.val ≤
                  q.val then abelDiff γ q else 0)
        from fun k ↦ by rw [← sum_abelDiff_eq σ (k.castLE _), ← sum_abelDiff_eq γ (k.castLE _),
          Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; rfl]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [show ∀ k : Fin (min r₁ r₂),
          (if k.val ≤ p.val then abelDiff σ p else 0) * (if k.val ≤
              q.val then abelDiff γ q else 0) =
            if k.val < min (p.val + 1) (q.val +
                1) then abelDiff σ p * abelDiff γ q else 0 from fun k ↦ by
          by_cases h1 : k.val ≤ p.val <;> by_cases h2 : k.val ≤ q.val <;> simp [h1, h2],
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
      rw [min_eq_right (le_min (le_trans (min_le_left _ _) p.isLt) (le_trans
          (min_le_right _ _) q.isLt)),
        mul_comm]; push_cast [Nat.cast_min]; rfl,
    abel_sum_bilinear_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

section Abel
variable {r₁ r₂ : ℕ} {σ : Fin r₁ → ℝ} {γ : Fin r₂ → ℝ}
variable (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ)
variable {W : Matrix (Fin r₁) (Fin r₂) ℝ} (hW : W.IsDoublySubstochastic)
include hσ_nn hσ hγ_nn hγ hW in
private lemma abel_block_term_nonneg (p : Fin r₁) (q : Fin r₂) :
    0 ≤ abelDiff σ p * abelDiff γ q * (min (p.val + 1 : ℝ) (q.val + 1 : ℝ) -
      ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j) := by
  refine mul_nonneg (mul_nonneg (abelDiff_nonneg hσ_nn hσ p) (abelDiff_nonneg hγ_nn hγ q)) ?_
  have hblk := hW.sum_block_le (Finset.univ.filter (· ≤ p)) (Finset.univ.filter (· ≤ q))
  rw [card_filter_le_fin p, card_filter_le_fin q] at hblk; push_cast at hblk; linarith

include hσ_nn hσ hγ_nn hγ hW in
/-- **Abel summation bilinear inequality (rectangular form)**: for nonnegative antitone
`σ : Fin r₁ → ℝ`, `γ : Fin r₂ → ℝ`, and doubly substochastic `W`. -/
theorem sum_mul_mul_le_of_isDoublySubstochastic :
    ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * W i j ≤
      ∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)) := by
  rw [← sub_nonneg, abel_gap_identity]
  exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    abel_block_term_nonneg hσ_nn hσ hγ_nn hγ hW p q

include hσ_nn hσ hγ_nn hγ hW in
private lemma abel_eq_block_sum
    (heq : ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * W i j =
      ∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)))
    {p : Fin r₁} {q : Fin r₂} (hp : 0 < abelDiff σ p) (hq : 0 < abelDiff γ q) :
    ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j =
      min (p.val + 1 : ℝ) (q.val + 1 : ℝ) := by
  have hgap := abel_gap_identity σ γ W; rw [heq, sub_self] at hgap
  have h0 := double_sum_eq_zero_at (abel_block_term_nonneg hσ_nn hσ hγ_nn hγ hW) hgap.symm p q
  rcases mul_eq_zero.mp h0 with h | h <;> linarith [mul_pos hp hq]
end Abel

/-- **Abel summation bilinear inequality (equal-rank form)**. -/
theorem sum_mul_mul_le_of_isDoublySubstochastic_eq {r : ℕ} {σ γ : Fin r → ℝ}
    (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsDoublySubstochastic) :
    ∑ i : Fin r, ∑ j : Fin r, σ i * γ j * W i j ≤ ∑ i : Fin r, σ i * γ i :=
  (sum_mul_mul_le_of_isDoublySubstochastic hσ_nn hσ hγ_nn hγ hW).trans_eq (sum_min_self_eq σ γ)

/-- **Strict-monotonicity rigidity for Abel summation**: equality for strictly antitone positive
`σ, γ` forces `W = 1`. -/
theorem eq_one_of_sum_mul_mul_eq_of_strictAnti_pos {r : ℕ} {σ γ : Fin r → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ : StrictAnti σ) (hγ_pos : ∀ j, 0 < γ j) (hγ : StrictAnti γ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsDoublySubstochastic)
    (heq : ∑ i : Fin r, ∑ j : Fin r, σ i * γ j * W i j = ∑ i : Fin r, σ i * γ i) : W = 1 := by
  have hdiff : ∀ {f : Fin r → ℝ}, (∀ i, 0 < f i) → StrictAnti f → ∀ p, 0 < abelDiff f p :=
    fun hpos hf p ↦ by unfold abelDiff; split_ifs with h
                       · exact sub_pos.mpr (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.val)))
                       · exact hpos p
  have hblk : ∀ p : Fin r, ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ p),
      W i j = ((Finset.univ.filter (· ≤ p)).card : ℝ) := fun p ↦ by
    rw [card_filter_le_fin p]; push_cast
    simpa only [min_self] using abel_eq_block_sum (fun i ↦ (hσ_pos i).le) hσ.antitone
      (fun j ↦ (hγ_pos j).le) hγ.antitone hW (heq.trans (sum_min_self_eq σ γ).symm)
      (hdiff hσ_pos hσ p) (hdiff hγ_pos hγ p)
  have hrow : ∀ p : Fin r, ∑ j ∈ Finset.univ.filter (· ≤ p), W p j = 1 := fun p ↦
    sum_row_eq_one_of_block_sum hW (hblk p) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl⟩)
  have hcol : ∀ p : Fin r, ∑ i ∈ Finset.univ.filter (· ≤ p), W i p = 1 := fun p ↦
    sum_row_eq_one_of_block_sum hW.transpose
      ((Finset.sum_comm (f := fun j i ↦ W i j)).trans (hblk p) :
        ∑ j ∈ Finset.univ.filter (· ≤ p), ∑ i ∈ Finset.univ.filter (· ≤ p), Wᵀ j i = _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_rfl⟩)
  have hoff : ∀ {A : Matrix (Fin r) (Fin r) ℝ}, A.IsDoublySubstochastic →
      (∀ p, ∑ j ∈ Finset.univ.filter (· ≤ p), A p j = 1) → ∀ i j, i < j → A i j = 0 :=
    fun hA hs i j hij ↦ by
      have hle := (Finset.sum_le_univ_sum_of_nonneg (s := insert j (Finset.univ.filter (· ≤ i)))
        (hA.nonneg i)).trans (hA.sum_row_le i)
      rw [Finset.sum_insert (by simp [not_le.mpr hij]), hs i] at hle; linarith [hA.nonneg i j]
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Matrix.one_apply_ne hij.ne]; exact hoff hW hrow i j hij
  · rw [Matrix.one_apply_eq]
    have hs : ∑ b ∈ Finset.univ.filter (· ≤ i), W i b = W i i := Finset.sum_eq_single i
      (fun b hb hbi ↦ hoff hW.transpose hcol b i (lt_of_le_of_ne (Finset.mem_filter.mp hb).2 hbi))
      (by simp)
    linarith [hrow i]
  · rw [Matrix.one_apply_ne hji.ne']; exact hoff hW.transpose hcol j i hji
end DoublySubstochastic

/-! ### 3. von Neumann Trace Inequality and Equality Characterization -/
section VonNeumannTrace
section SVDForms
variable {m n : Type*} [Fintype m] [Fintype n] {r₁ r₂ : ℕ}

/-- **SVD bilinear trace formula**: expresses `(Xᵀ * Y).trace` for `X = U₁ * diagonal σ * V₁ᵀ`
and `Y = U₂ * diagonal γ * V₂ᵀ` via `(U₁ᵀ * U₂) i j * (V₁ᵀ * V₂) i j`. -/
theorem trace_transpose_mul_svd_eq_sum
    (U₁ : Matrix m (Fin r₁) ℝ) (V₁ : Matrix n (Fin r₁) ℝ) (σ : Fin r₁ → ℝ)
    (U₂ : Matrix m (Fin r₂) ℝ) (V₂ : Matrix n (Fin r₂) ℝ) (γ : Fin r₂ → ℝ) :
    ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).trace =
      ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * (U₁ᵀ * U₂) i j * (V₁ᵀ * V₂) i j := by
  rw [show (U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ) =
      V₁ * (Matrix.diagonal σ * (U₁ᵀ * U₂) * Matrix.diagonal γ * V₂ᵀ) by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc],
    trace_mul_comm, show Matrix.diagonal σ * (U₁ᵀ * U₂) * Matrix.diagonal γ * V₂ᵀ * V₁ =
      (Matrix.diagonal σ * (U₁ᵀ * U₂)) * (Matrix.diagonal γ * (V₂ᵀ * V₁)) by
    simp only [Matrix.mul_assoc], Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [diag_apply]; rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, transpose_mul_apply_symm V₁ V₂ i j]; ring

/-- **Exact three-term nonnegative gap identity** for the SVD trace pairing. -/
theorem trace_transpose_mul_svd_gap
    (U₁ : Matrix m (Fin r₁) ℝ) (V₁ : Matrix n (Fin r₁) ℝ) (σ : Fin r₁ → ℝ)
    (U₂ : Matrix m (Fin r₂) ℝ) (V₂ : Matrix n (Fin r₂) ℝ) (γ : Fin r₂ → ℝ) :
    (∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) -
      ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).trace =
      (1 / 2) * (∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j - (V₁ᵀ * V₂) i j) ^ 2) +
        (1 / 2) * ((∑ k : Fin (min r₁ r₂),
            σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) -
          ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j) ^ 2) +
        (1 / 2) * ((∑ k : Fin (min r₁ r₂),
            σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) -
          ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((V₁ᵀ * V₂) i j) ^ 2) := by
  rw [trace_transpose_mul_svd_eq_sum,
    show ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j - (V₁ᵀ * V₂) i j) ^ 2 =
      (∑ i, ∑ j, σ i * γ j * ((U₁ᵀ * U₂) i j) ^ 2) +
        (∑ i, ∑ j, σ i * γ j * ((V₁ᵀ * V₂) i j) ^ 2) -
        2 * ∑ i, ∑ j, σ i * γ j * (U₁ᵀ * U₂) i j * (V₁ᵀ * V₂) i j by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

section Bounds
variable {U₁ : Matrix m (Fin r₁) ℝ} {V₁ : Matrix n (Fin r₁) ℝ}
variable {U₂ : Matrix m (Fin r₂) ℝ} {V₂ : Matrix n (Fin r₂) ℝ} {σ : Fin r₁ → ℝ} {γ : Fin r₂ → ℝ}
variable (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
variable (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ)
include hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ in
private lemma svd_gap_parts :
    (0 ≤ ∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j - (V₁ᵀ * V₂) i j) ^ 2) ∧
      (∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j) ^ 2 ≤ ∑ k : Fin (min r₁ r₂),
        σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) ∧
      (∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((V₁ᵀ * V₂) i j) ^ 2 ≤ ∑ k : Fin (min r₁ r₂),
        σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hσ_nn i) (hγ_nn j)) (sq_nonneg _), ?_, ?_⟩
  · simpa only [Matrix.of_apply] using sum_mul_mul_le_of_isDoublySubstochastic hσ_nn hσ hγ_nn hγ
      (isDoublySubstochastic_sq_transpose_mul hU₁ hU₂)
  · simpa only [Matrix.of_apply] using sum_mul_mul_le_of_isDoublySubstochastic hσ_nn hσ hγ_nn hγ
      (isDoublySubstochastic_sq_transpose_mul hV₁ hV₂)

include hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ in
/-- **von Neumann trace inequality (SVD form, rectangular ranks `r₁, r₂`)**. -/
theorem abs_trace_transpose_mul_svd_le :
    |((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).trace| ≤
      ∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)) := by
  have hle : ∀ {W : Matrix m (Fin r₂) ℝ}, Wᵀ * W = 1 →
      ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (W * Matrix.diagonal γ * V₂ᵀ)).trace ≤
        ∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)) :=
    fun {W} hW ↦ by obtain ⟨h1, hA, hB⟩ := svd_gap_parts hU₁ hV₁ hW hV₂ hσ_nn hσ hγ_nn hγ
                    linarith [trace_transpose_mul_svd_gap U₁ V₁ σ W V₂ γ]
  have hneg := hle (show (-U₂)ᵀ * (-U₂) = 1 by
    rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU₂])
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hle hU₂⟩
end Bounds

/-- Equal-rank (`r₁ = r₂ = r`) SVD form of the von Neumann trace inequality. -/
theorem abs_trace_transpose_mul_svd_le_of_eq {r : ℕ}
    {U₁ : Matrix m (Fin r) ℝ} {V₁ : Matrix n (Fin r) ℝ}
    {U₂ : Matrix m (Fin r) ℝ} {V₂ : Matrix n (Fin r) ℝ}
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {σ γ : Fin r → ℝ}
    (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ) :
    |((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).trace| ≤
      ∑ i : Fin r, σ i * γ i :=
  (abs_trace_transpose_mul_svd_le hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ).trans_eq (sum_min_self_eq σ γ)
end SVDForms

/-- **von Neumann trace inequality (matrix form on `Fin m × Fin n`)**. -/
theorem abs_trace_transpose_mul_le_sum_mul_singularValues_fin {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    |(Xᵀ * Y).trace| ≤ ∑ i : Fin (min m n),
      (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i := by
  have hDX := isOrderedThinSVD_canonicalThinSVD X; have hDY := isOrderedThinSVD_canonicalThinSVD Y
  conv_lhs => rw [hDX.1.2.2.2, hDY.1.2.2.2, CompactSVD.eval_def, CompactSVD.eval_def]
  exact (abs_trace_transpose_mul_svd_le_of_eq (isOrthonormalCols_iff.mp hDX.1.1)
    (isOrthonormalCols_iff.mp hDX.1.2.1) (isOrthonormalCols_iff.mp hDY.1.1)
    (isOrthonormalCols_iff.mp hDY.1.2.1) hDX.1.2.2.1 hDX.2 hDY.1.2.2.1 hDY.2).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by rw [hDX.singularValues_eq i, hDY.singularValues_eq i])

/-- Unsigned form of the matrix von Neumann trace inequality on `Fin m × Fin n`. -/
theorem trace_transpose_mul_le_sum_mul_singularValues_fin {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) ℝ) : (Xᵀ * Y).trace ≤ ∑ i : Fin (min m n),
      (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i :=
  (le_abs_self _).trans (abs_trace_transpose_mul_le_sum_mul_singularValues_fin X Y)

open scoped InnerProductSpace in
private lemma singularValues_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (X : Matrix m n ℝ) :
    (toEuclideanLin (X.submatrix e₁ e₂)).singularValues = (toEuclideanLin X).singularValues := by
  classical
  let U := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ e₁.symm
  let V := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ e₂
  have hcomp : toEuclideanLin (X.submatrix e₁ e₂) =
      U.toLinearEquiv.toLinearMap ∘ₗ toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap := by
    ext x i; simp only [U, V, LinearMap.comp_apply, toEuclideanLin, toLpLin_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, mulVec, dotProduct, submatrix_apply]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp).trans
      (Equiv.sum_comp e₂ fun j ↦ X (e₁ i) j * x.ofLp (e₂.symm j))
  have hV_adj : V.symm.toLinearEquiv.toLinearMap =
      LinearMap.adjoint V.toLinearEquiv.toLinearMap :=
    (LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ by
      change ⟪V.symm x, y⟫_ℝ = ⟪x, V y⟫_ℝ
      simpa only [LinearIsometryEquiv.apply_symm_apply] using (V.inner_map_map (V.symm x) y).symm
  have h1 : ∀ x, ‖(U.toLinearEquiv.toLinearMap ∘ₗ
      (toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap)) x‖ =
      ‖(toEuclideanLin X ∘ₗ V.toLinearEquiv.toLinearMap) x‖ := fun _ ↦ U.norm_map _
  have h2 : ∀ y, ‖(LinearMap.adjoint V.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.adjoint (toEuclideanLin X)) y‖ =
      ‖LinearMap.adjoint (toEuclideanLin X) y‖ := fun y ↦ by
    rw [LinearMap.comp_apply, ← hV_adj]; exact V.symm.norm_map _
  rw [hcomp, LinearMap.singularValues_eq_of_norm_apply_eq h1, ← LinearMap.singularValues_adjoint,
    LinearMap.adjoint_comp, LinearMap.singularValues_eq_of_norm_apply_eq h2,
    LinearMap.singularValues_adjoint]

/-- **von Neumann trace inequality (general finite index types `m, n`)**. -/
theorem abs_trace_transpose_mul_le_sum_mul_singularValues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X Y : Matrix m n ℝ) :
    |(Xᵀ * Y).trace| ≤ ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
      (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i := by
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  let X' := X.submatrix em.symm en.symm; let Y' := Y.submatrix em.symm en.symm
  have htr : (X'ᵀ * Y').trace = (Xᵀ * Y).trace := by
    change (Xᵀ.submatrix en.symm em.symm * Y.submatrix em.symm en.symm).trace = (Xᵀ * Y).trace
    rw [Matrix.submatrix_mul_equiv Xᵀ Y en.symm em.symm en.symm, Matrix.trace]
    exact Equiv.sum_comp en.symm fun j ↦ (Xᵀ * Y) j j
  simpa only [X', Y', htr, singularValues_submatrix_equiv em.symm en.symm X,
    singularValues_submatrix_equiv em.symm en.symm Y] using
    abs_trace_transpose_mul_le_sum_mul_singularValues_fin X' Y'

/-- Unsigned von Neumann trace inequality for general finite index types `m, n`. -/
theorem trace_transpose_mul_le_sum_mul_singularValues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X Y : Matrix m n ℝ) :
    (Xᵀ * Y).trace ≤ ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
      (toEuclideanLin X).singularValues i * (toEuclideanLin Y).singularValues i :=
  (le_abs_self _).trans (abs_trace_transpose_mul_le_sum_mul_singularValues X Y)

/-! #### Equality Characterization and Positive Semidefiniteness -/
private lemma posSemidef_finset_sum {ι n : Type*} {s : Finset ι} {f : ι → Matrix n n ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  exact Finset.sum_induction f Matrix.PosSemidef (fun _ _ ↦ Matrix.PosSemidef.add)
    Matrix.PosSemidef.zero hf

private def truncCols {n : Type*} {r : ℕ} (V : Matrix n (Fin r) ℝ) (p : Fin r) :
    Matrix n (Fin r) ℝ := Matrix.of fun a i ↦ if i ≤ p then V a i else 0

private def prefixProj {n : Type*} {r : ℕ} (V : Matrix n (Fin r) ℝ) (p : Fin r) : Matrix n n ℝ :=
  truncCols V p * (truncCols V p)ᵀ

private lemma prefixProj_transpose {n : Type*} {r : ℕ} (V : Matrix n (Fin r) ℝ) (p : Fin r) :
    (prefixProj V p)ᵀ = prefixProj V p := by rw [prefixProj, transpose_mul, transpose_transpose]

private lemma prefixProj_posSemidef {n : Type*} {r : ℕ} (V : Matrix n (Fin r) ℝ)
    (p : Fin r) : (prefixProj V p).PosSemidef := by
  simpa only [prefixProj, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (truncCols V p)

private lemma truncCols_transpose_mul {n : Type*} [Fintype n] {r : ℕ} {V : Matrix n (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (p : Fin r) :
    (truncCols V p)ᵀ * truncCols V p = Matrix.diagonal (fun i ↦ if i ≤ p then (1 : ℝ) else 0) := by
  ext i j; simp only [Matrix.mul_apply, transpose_apply, truncCols, of_apply, Matrix.diagonal_apply]
  by_cases hi : i ≤ p
  · by_cases hj : j ≤ p
    · simp only [hi, hj, ite_true]
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hV i) j
    · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [hi]

private lemma svd_sym_eq_sum_prefixProj {n : Type*} {r : ℕ} (V : Matrix n (Fin r) ℝ)
    (σ : Fin r → ℝ) : V * Matrix.diagonal σ * Vᵀ = ∑ p : Fin r, abelDiff σ p • prefixProj V p := by
  ext a b; rw [Matrix.mul_apply, Matrix.sum_apply,
    show ∑ i : Fin r, (V * Matrix.diagonal σ) a i * Vᵀ i b =
      ∑ i : Fin r, (∑ p : Fin r, if i ≤ p then abelDiff σ p else 0) * (V a i * V b i) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mul_diagonal, transpose_apply, sum_abelDiff_eq]; ring]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, prefixProj, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hip : i ≤ p <;> simp [truncCols, hip]

open scoped Matrix.Norms.Frobenius in
private lemma prefixProj_mul_eq_left_of_sat {n : Type*} [Fintype n] {r₁ r₂ : ℕ}
    {V₁ : Matrix n (Fin r₁) ℝ} {V₂ : Matrix n (Fin r₂) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1) {p : Fin r₁} {q : Fin r₂}
    (hsat : ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q),
        ((V₁ᵀ * V₂) i j) ^ 2 = (p.val + 1 : ℝ)) :
    prefixProj V₁ p * prefixProj V₂ q = prefixProj V₁ p := by
  let M₁ := truncCols V₁ p; let M₂ := truncCols V₂ q; let P₂ := prefixProj V₂ q
  have hP₂T : P₂ᵀ = P₂ := prefixProj_transpose V₂ q
  have hP₂M₂ : P₂ * M₂ = M₂ := by
    rw [show P₂ * M₂ = M₂ * (M₂ᵀ * M₂) by dsimp only [P₂, M₂, prefixProj]; rw [Matrix.mul_assoc],
      truncCols_transpose_mul hV₂ q]
    ext a j; rw [Matrix.mul_diagonal]; by_cases hj : j ≤ q <;> simp [M₂, truncCols, hj]
  have hres : (M₁ - P₂ * M₁)ᵀ * (M₁ - P₂ * M₁) = M₁ᵀ * M₁ - M₁ᵀ * P₂ * M₁ := by
    rw [transpose_sub, transpose_mul, hP₂T, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P₂ P₂, show P₂ * P₂ = P₂ by
      change P₂ * (M₂ * M₂ᵀ) = M₂ * M₂ᵀ; rw [← Matrix.mul_assoc, hP₂M₂]]; abel
  have htr1 : (M₁ᵀ * M₁).trace = (p.val + 1 : ℝ) := by
    rw [truncCols_transpose_mul hV₁ p, trace_diagonal, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_filter_le_fin p]; push_cast; rfl
  have htr2 : (M₁ᵀ * P₂ * M₁).trace = (p.val + 1 : ℝ) := by
    rw [show (M₁ᵀ * P₂ * M₁).trace = ((M₁ᵀ * M₂) * (M₁ᵀ * M₂)ᵀ).trace by
      simp only [P₂, M₂, prefixProj, transpose_mul, transpose_transpose, Matrix.mul_assoc],
      Matrix.trace, ← hsat, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply, transpose_apply, ← sq, Finset.sum_filter]
    by_cases hi : i ≤ p
    · simp only [hi, ite_true]; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j ≤ q <;> simp [M₁, M₂, truncCols, hi, hj]
    · simp [M₁, truncCols, hi]
  have hM₁ : M₁ = P₂ * M₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rw [frobenius_norm_sq_eq_trace_real, hres, trace_sub, htr1, htr2, sub_self]))
  simpa only [transpose_mul, prefixProj_transpose, hP₂T] using congrArg Matrix.transpose
    (show P₂ * prefixProj V₁ p = prefixProj V₁ p by
      change P₂ * (M₁ * M₁ᵀ) = M₁ * M₁ᵀ; rw [← Matrix.mul_assoc, ← hM₁])

section SVDEquality
variable {m n : Type*} [Fintype m] [Fintype n] {r₁ r₂ : ℕ}
variable {U₁ : Matrix m (Fin r₁) ℝ} {V₁ : Matrix n (Fin r₁) ℝ}
variable {U₂ : Matrix m (Fin r₂) ℝ} {V₂ : Matrix n (Fin r₂) ℝ} {σ : Fin r₁ → ℝ} {γ : Fin r₂ → ℝ}
variable (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
variable (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ)
variable (heq : ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).trace =
  ∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)))
include hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq in
private lemma svd_trace_eq_split :
    (∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j - (V₁ᵀ * V₂) i j) ^ 2 = 0) ∧
      (∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((U₁ᵀ * U₂) i j) ^ 2 = ∑ k : Fin (min r₁ r₂),
        σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) ∧
      (∑ i : Fin r₁, ∑ j : Fin r₂, σ i * γ j * ((V₁ᵀ * V₂) i j) ^ 2 = ∑ k : Fin (min r₁ r₂),
        σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _))) := by
  have hgap := trace_transpose_mul_svd_gap U₁ V₁ σ U₂ V₂ γ; rw [heq, sub_self] at hgap
  obtain ⟨h1, hA, hB⟩ := svd_gap_parts hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ
  exact ⟨by linarith, by linarith, by linarith⟩

include hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq in
/-- **Alignment of left and right singular-vector overlaps at von Neumann equality**. -/
theorem svd_trace_eq_imp_inner_eq {i : Fin r₁} {j : Fin r₂} (hi : 0 < σ i) (hj : 0 < γ j) :
    (U₁ᵀ * U₂) i j = (V₁ᵀ * V₂) i j := by
  have h0 := double_sum_eq_zero_at
    (fun a b ↦ mul_nonneg (mul_nonneg (hσ_nn a) (hγ_nn b)) (sq_nonneg _))
    (svd_trace_eq_split hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq).1 i j
  rcases mul_eq_zero.mp h0 with h | h
  · linarith [mul_pos hi hj]
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

include hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq in
/-- **Positive semidefiniteness of `Xᵀ * Y` at von Neumann equality**. -/
theorem svd_trace_eq_imp_posSemidef_transpose_mul :
    ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).PosSemidef := by
  have hsplit := svd_trace_eq_split hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq
  have hmid : Matrix.diagonal σ * (U₁ᵀ * U₂) * Matrix.diagonal γ =
      Matrix.diagonal σ * (V₁ᵀ * V₂) * Matrix.diagonal γ := by
    ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases (hσ_nn i).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul, zero_mul, zero_mul, zero_mul]
    · rcases (hγ_nn j).eq_or_lt with h0 | hq
      · rw [← h0, mul_zero, mul_zero]
      · rw [svd_trace_eq_imp_inner_eq hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq hp hq]
  rw [show (U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ) =
      ∑ p : Fin r₁, ∑ q : Fin r₂, (abelDiff σ p * abelDiff γ q) •
        (if p.val ≤ q.val then prefixProj V₁ p else prefixProj V₂ q) by
    rw [show (U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ) =
        (V₁ * Matrix.diagonal σ * V₁ᵀ) * (V₂ * Matrix.diagonal γ * V₂ᵀ) by
      rw [show (U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ) =
          V₁ * (Matrix.diagonal σ * (U₁ᵀ * U₂) * Matrix.diagonal γ) * V₂ᵀ by
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc], hmid]
      simp only [Matrix.mul_assoc],
      svd_sym_eq_sum_prefixProj V₁ σ, svd_sym_eq_sum_prefixProj V₂ γ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [smul_mul_smul_comm]
    rcases (abelDiff_nonneg hσ_nn hσ p).eq_or_lt with hp0 | hppos
    · rw [← hp0, zero_mul, zero_smul, zero_smul]
    · rcases (abelDiff_nonneg hγ_nn hγ q).eq_or_lt with hq0 | hqpos
      · rw [← hq0, mul_zero, zero_smul, zero_smul]
      · have hsat := abel_eq_block_sum hσ_nn hσ hγ_nn hγ
          (isDoublySubstochastic_sq_transpose_mul hV₁ hV₂)
          (by simpa only [of_apply] using hsplit.2.2) hppos hqpos
        simp only [of_apply] at hsat; congr 1
        by_cases hpq : p.val ≤ q.val
        · simp only [hpq, ite_true]
          rw [min_eq_left (by exact_mod_cast Nat.succ_le_succ hpq)] at hsat
          exact prefixProj_mul_eq_left_of_sat hV₁ hV₂ hsat
        · simp only [hpq, ite_false]
          rw [min_eq_right (by exact_mod_cast Nat.succ_le_succ (le_of_not_ge hpq))] at hsat
          have hsat' : ∑ j ∈ Finset.univ.filter (· ≤ q), ∑ i ∈ Finset.univ.filter (· ≤ p),
              ((V₂ᵀ * V₁) j i) ^ 2 = (q.val + 1 : ℝ) :=
            (Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              by rw [transpose_mul_apply_symm]).trans hsat
          simpa only [transpose_mul, prefixProj_transpose] using
            congrArg Matrix.transpose (prefixProj_mul_eq_left_of_sat hV₂ hV₁ hsat')]
  refine posSemidef_finset_sum fun p _ ↦ posSemidef_finset_sum fun q _ ↦
    Matrix.PosSemidef.smul ?_ (mul_nonneg (abelDiff_nonneg hσ_nn hσ p)
      (abelDiff_nonneg hγ_nn hγ q))
  split_ifs <;> exact prefixProj_posSemidef _ _

include hU₁ hV₁ hU₂ hV₂ hσ_nn hσ hγ_nn hγ heq in
/-- **Positive semidefiniteness of `X * Yᵀ` at von Neumann equality**. -/
theorem svd_trace_eq_imp_posSemidef_mul_transpose :
    ((U₁ * Matrix.diagonal σ * V₁ᵀ) * (U₂ * Matrix.diagonal γ * V₂ᵀ)ᵀ).PosSemidef := by
  have heq' : ((V₁ * Matrix.diagonal σ * U₁ᵀ)ᵀ * (V₂ * Matrix.diagonal γ * U₂ᵀ)).trace =
      ∑ k : Fin (min r₁ r₂), σ (k.castLE (min_le_left _ _)) * γ (k.castLE (min_le_right _ _)) := by
    rw [trace_transpose_mul_svd_eq_sum] at heq ⊢
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans heq
  simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using
    svd_trace_eq_imp_posSemidef_transpose_mul hV₁ hU₁ hV₂ hU₂ hσ_nn hσ hγ_nn hγ heq'
end SVDEquality

/-- **Simultaneous SVD achieves von Neumann equality**. -/
theorem trace_transpose_mul_eq_of_simultaneous_svd {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ γ : Fin r → ℝ) :
    ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal γ * Vᵀ)).trace =
      ∑ i : Fin r, σ i * γ i := by
  rw [trace_transpose_mul_svd_eq_sum, hU, hV]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Matrix.one_apply_ne hji.symm]) (by simp)]
  simp [Matrix.one_apply_eq]

/-- **Matrix-level PSD consequence of von Neumann equality**: both `Xᵀ * Y` and `X * Yᵀ` are
positive semidefinite whenever `(Xᵀ * Y).trace = ∑ k, σₖ(X) * σₖ(Y)`. -/
theorem trace_transpose_mul_eq_sum_mul_singularValues_imp_posSemidef {m n : ℕ}
    {X Y : Matrix (Fin m) (Fin n) ℝ}
    (heq : (Xᵀ * Y).trace = ∑ k : Fin (min m n),
      (toEuclideanLin X).singularValues k * (toEuclideanLin Y).singularValues k) :
    (Xᵀ * Y).PosSemidef ∧ (X * Yᵀ).PosSemidef := by
  let DX := canonicalThinSVD X; let DY := canonicalThinSVD Y
  have hDX := isOrderedThinSVD_canonicalThinSVD X; have hDY := isOrderedThinSVD_canonicalThinSVD Y
  have hX : X = DX.U * Matrix.diagonal DX.s * DX.Vᵀ := hDX.1.2.2.2
  have hY : Y = DY.U * Matrix.diagonal DY.s * DY.Vᵀ := hDY.1.2.2.2
  have hU₁ := isOrthonormalCols_iff.mp hDX.1.1; have hV₁ := isOrthonormalCols_iff.mp hDX.1.2.1
  have hU₂ := isOrthonormalCols_iff.mp hDY.1.1; have hV₂ := isOrthonormalCols_iff.mp hDY.1.2.1
  have heq' : ((DX.U * Matrix.diagonal DX.s * DX.Vᵀ)ᵀ *
      (DY.U * Matrix.diagonal DY.s * DY.Vᵀ)).trace = ∑ k : Fin (min (min m n) (min m n)),
        DX.s (k.castLE (min_le_left _ _)) * DY.s (k.castLE (min_le_right _ _)) := by
    rw [← hX, ← hY, heq, sum_min_self_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hDX.singularValues_eq k, hDY.singularValues_eq k]
  rw [hX, hY]
  exact ⟨svd_trace_eq_imp_posSemidef_transpose_mul hU₁ hV₁ hU₂ hV₂
      hDX.1.2.2.1 hDX.2 hDY.1.2.2.1 hDY.2 heq',
    svd_trace_eq_imp_posSemidef_mul_transpose hU₁ hV₁ hU₂ hV₂
      hDX.1.2.2.1 hDX.2 hDY.1.2.2.1 hDY.2 heq'⟩

open scoped Matrix.Norms.Frobenius in
private lemma col_align_of_inner_eq {p : Type*} [Fintype p] {r : ℕ} {ε : Fin r → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) {A₁ A₂ : Matrix p (Fin r) ℝ}
    (h1 : A₁ᵀ * A₁ = 1) (h2 : A₂ᵀ * A₂ = 1) (hdot : ∀ i, (A₁ᵀ * A₂) i i = ε i) :
    A₂ = A₁ * Matrix.diagonal ε := by
  have hid := sq_frobeniusNorm_sub_mul_eq A₂ A₁
    (show (Matrix.diagonal ε)ᵀ * Matrix.diagonal ε = 1 by
      rw [diagonal_transpose, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; rcases hε i with h | h <;> simp [h]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
  rw [frobenius_norm_sq_eq_trace_real A₂, frobenius_norm_sq_eq_trace_real A₁, h1, h2] at hid
  have htr : (A₂ᵀ * A₁ * Matrix.diagonal ε).trace = (1 : Matrix (Fin r) (Fin r) ℝ).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_diagonal, one_apply_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_mul_apply_symm, hdot i]; rcases hε i with h | h <;> norm_num [h]
  rw [htr] at hid; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- **Simultaneous alignment equality characterization for simple positive spectra**:
for strictly antitone positive `σ, γ : Fin r → ℝ`, equality `(Xᵀ * Y).trace = ∑ i, σ i * γ i`
holds iff there is `ε : Fin r → ℝ` (`ε i ∈ {1, -1}`) with `U₂ = U₁ * diagonal ε` and
`V₂ = V₁ * diagonal ε`. -/
theorem svd_trace_eq_iff_of_strictAnti_pos {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    {U₁ : Matrix m (Fin r) ℝ} {V₁ : Matrix n (Fin r) ℝ}
    {U₂ : Matrix m (Fin r) ℝ} {V₂ : Matrix n (Fin r) ℝ}
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {σ γ : Fin r → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ : StrictAnti σ) (hγ_pos : ∀ j, 0 < γ j) (hγ : StrictAnti γ) :
    ((U₁ * Matrix.diagonal σ * V₁ᵀ)ᵀ * (U₂ * Matrix.diagonal γ * V₂ᵀ)).trace =
      ∑ i : Fin r, σ i * γ i ↔
      ∃ ε : Fin r → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        U₂ = U₁ * Matrix.diagonal ε ∧ V₂ = V₁ * Matrix.diagonal ε := by
  refine ⟨fun heq ↦ ?_, fun ⟨ε, hε, hU, hV⟩ ↦ ?_⟩
  · have heq' := heq.trans (sum_min_self_eq σ γ).symm
    have hW1 : Matrix.of (fun i j ↦ ((U₁ᵀ * U₂) i j) ^ 2) = 1 :=
      eq_one_of_sum_mul_mul_eq_of_strictAnti_pos hσ_pos hσ hγ_pos hγ
        (isDoublySubstochastic_sq_transpose_mul hU₁ hU₂)
        ((svd_trace_eq_split hU₁ hV₁ hU₂ hV₂ (fun i ↦ (hσ_pos i).le) hσ.antitone
          (fun j ↦ (hγ_pos j).le) hγ.antitone heq').2.1.trans (sum_min_self_eq σ γ))
    have hε : ∀ i, (U₁ᵀ * U₂) i i = 1 ∨ (U₁ᵀ * U₂) i i = -1 := fun i ↦ sq_eq_one_iff.mp <| by
      simpa only [of_apply, one_apply_eq] using congrFun (congrFun hW1 i) i
    exact ⟨fun i ↦ (U₁ᵀ * U₂) i i, hε, col_align_of_inner_eq hε hU₁ hU₂ fun _ ↦ rfl,
      col_align_of_inner_eq hε hV₁ hV₂ fun i ↦ (svd_trace_eq_imp_inner_eq hU₁ hV₁ hU₂ hV₂
        (fun a ↦ (hσ_pos a).le) hσ.antitone (fun b ↦ (hγ_pos b).le) hγ.antitone heq'
        (hσ_pos i) (hγ_pos i)).symm⟩
  · subst hU hV
    rw [show (U₁ * Matrix.diagonal ε) * Matrix.diagonal γ * (V₁ * Matrix.diagonal ε)ᵀ =
        U₁ * Matrix.diagonal γ * V₁ᵀ by
      simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal ε) (Matrix.diagonal γ),
        ← Matrix.mul_assoc (Matrix.diagonal ε * Matrix.diagonal γ),
        show Matrix.diagonal ε * Matrix.diagonal γ * Matrix.diagonal ε = Matrix.diagonal γ by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i
          rcases hε i with h | h <;> simp [h]]]
    exact trace_transpose_mul_eq_of_simultaneous_svd hU₁ hV₁ σ γ
end VonNeumannTrace

/-! ### 4. Concrete `Fin 2` Non-Vacuity, Attainment, and Sharpness Witnesses -/
section Witnesses
private lemma isOrderedThinSVD_diag_fin_two (d : Fin 2 → ℝ) (hd1 : 0 ≤ d 1) (hd0 : d 1 ≤ d 0) :
    ({ U := (1 : Matrix (Fin 2) (Fin 2) ℝ), s := d, V := (1 : Matrix (Fin 2) (Fin 2) ℝ) } :
      CompactSVD 2 2 2).IsOrderedThinSVD (Matrix.diagonal d) :=
  ⟨⟨by simp, by simp, fun i ↦ by fin_cases i <;> dsimp <;> linarith,
    by simp [CompactSVD.eval_def]⟩, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma sum_sv_eq_fin_two {X Y : Matrix (Fin 2) (Fin 2) ℝ} {D₁ D₂ : CompactSVD 2 2 2}
    (h₁ : D₁.IsOrderedThinSVD X) (h₂ : D₂.IsOrderedThinSVD Y) :
    (∑ k : Fin (min 2 2),
      (toEuclideanLin X).singularValues k * (toEuclideanLin Y).singularValues k) =
      D₁.s 0 * D₂.s 0 + D₁.s 1 * D₂.s 1 := by
  have hsum : ∀ k : Fin (min 2 2),
      (toEuclideanLin X).singularValues k * (toEuclideanLin Y).singularValues k = D₁.s k * D₂.s k :=
    fun k ↦ by rw [← h₁.singularValues_eq k, ← h₂.singularValues_eq k]
  simp_rw [hsum]; exact Fin.sum_univ_two fun k : Fin 2 ↦ D₁.s k * D₂.s k

/-- Non-vacuity witness: doubly substochastic `2 × 2` real matrix distinct from `0` and `1`. -/
theorem exists_isDoublySubstochastic_fin_two :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W.IsDoublySubstochastic ∧ W ≠ 0 ∧ W ≠ 1 :=
  ⟨Matrix.of fun _ _ ↦ (1 / 2 : ℝ),
    ⟨fun _ _ ↦ by norm_num, fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two]⟩,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num at h0,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num at h0⟩

/-- Non-tautology witness: `2 × 2` real matrix that is not doubly substochastic. -/
theorem exists_not_isDoublySubstochastic_fin_two :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ, ¬ W.IsDoublySubstochastic :=
  ⟨Matrix.of fun _ _ ↦ (1 : ℝ), fun h ↦ by
    have hrow := h.sum_row_le 0; norm_num [Fin.sum_univ_two] at hrow⟩

/-- Strict inequality witness for orthogonal trace maximization on `Fin 2`. -/
theorem exists_posSemidef_orthogonal_trace_lt_fin_two :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef ∧ Qᵀ * Q = 1 ∧ (P * Q).trace < P.trace := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (3 / 5 : ℝ) else if i = 0 ∧ j = 1 then (-4 / 5 : ℝ)
    else if i = 1 ∧ j = 0 then (4 / 5 : ℝ) else (3 / 5 : ℝ)
  refine ⟨1, Q, Matrix.PosSemidef.one, ?_, by
    simp only [Matrix.one_mul, Matrix.trace, diag_apply, Fin.sum_univ_two, Q, of_apply,
      one_apply_eq]; norm_num⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Strict inequality witness for von Neumann's trace inequality on `Fin 2`, showing that
`(Xᵀ * Y).PosSemidef` alone does not force equality (`X = diag(2, 1)`, `Y = diag(1, 2)`). -/
theorem exists_vonNeumann_trace_lt_fin_two :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, (Xᵀ * Y).PosSemidef ∧ (Xᵀ * Y).trace <
      ∑ k : Fin (min 2 2),
        (toEuclideanLin X).singularValues k * (toEuclideanLin Y).singularValues k := by
  let dX : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let dY : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let swap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hswap : swapᵀ * swap = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_two]
  have hDX := isOrderedThinSVD_diag_fin_two dX (by norm_num [dX]) (by norm_num [dX])
  have hDY : (⟨swap, dX, swap⟩ : CompactSVD 2 2 2).IsOrderedThinSVD (Matrix.diagonal dY) := by
    refine ⟨⟨isOrthonormalCols_iff.mpr hswap, isOrthonormalCols_iff.mpr hswap,
      fun i ↦ by fin_cases i <;> norm_num [dX], ?_⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [dX]⟩
    rw [CompactSVD.eval_def]; ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply]
    change Matrix.diagonal dY i j = ∑ k : Fin 2, swap i k * dX k * swap j k
    fin_cases i <;> fin_cases j <;> simp [dY, dX, swap, Fin.sum_univ_two]
  refine ⟨Matrix.diagonal dX, Matrix.diagonal dY, ?_, by
    rw [sum_sv_eq_fin_two hDX hDY]
    simp only [diagonal_transpose, diagonal_mul_diagonal, Matrix.trace, diag_apply,
      Matrix.diagonal_apply_eq, Fin.sum_univ_two]; norm_num [dX, dY]⟩
  rw [show (Matrix.diagonal dX)ᵀ * Matrix.diagonal dY = Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ))
    by ext i j; fin_cases i <;> fin_cases j <;> simp [dX, dY, Matrix.mul_apply, Fin.sum_univ_two]]
  exact Matrix.PosSemidef.diagonal fun _ ↦ by norm_num

/-- Equality attainment witness for von Neumann's trace inequality on `Fin 2`
(`X = diag(2, 1)`, `Y = diag(3, 1)`). -/
theorem exists_vonNeumann_trace_eq_fin_two :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X ≠ 0 ∧ Y ≠ 0 ∧ (Xᵀ * Y).trace =
      ∑ k : Fin (min 2 2),
        (toEuclideanLin X).singularValues k * (toEuclideanLin Y).singularValues k := by
  let dX : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let dY : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  have hDX := isOrderedThinSVD_diag_fin_two dX (by norm_num [dX]) (by norm_num [dX])
  have hDY := isOrderedThinSVD_diag_fin_two dY (by norm_num [dY]) (by norm_num [dY])
  refine ⟨Matrix.diagonal dX, Matrix.diagonal dY,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [dX] at h0,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [dY] at h0, by
      rw [sum_sv_eq_fin_two hDX hDY]
      simp only [diagonal_transpose, diagonal_mul_diagonal, Matrix.trace, diag_apply,
        Matrix.diagonal_apply_eq, Fin.sum_univ_two, dX, dY]⟩
end Witnesses
end Matrix
