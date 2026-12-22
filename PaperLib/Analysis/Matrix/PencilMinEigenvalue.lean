/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.LinearAlgebra.Matrix.BlockBorder

import PaperLib.Analysis.Matrix.CongruenceDiag

/-!
# Minimum Generalized Eigenvalue of Definite Symmetric Matrix Pencils

For a real symmetric matrix pencil `(A, B)` on a nonempty finite index type `n` with `B.PosDef`,
the generalized Rayleigh quotient `(v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)` is bounded below on `v ≠ 0` and
attains its infimum `Matrix.pencilMinEigenvalue A B` at a generalized eigenpair
`IsPencilEigenpair A B (pencilMinEigenvalue A B) v`.

## Main declarations

- `Matrix.pencilMinEigenvalue`, `Matrix.pencilMinEigenvalue_def`: infimum of the generalized
  Rayleigh quotient `(v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)` over `v ≠ 0`.
- `Matrix.PosDef.pencilMinEigenvalue_mul_le`,
  `Matrix.PosDef.le_pencilMinEigenvalue_of_forall_mul_le`: Rayleigh lower bound and
  greatest-lower-bound characterization.
- `Matrix.PosDef.exists_isPencilEigenpair_pencilMinEigenvalue`: attainment at a generalized
  eigenpair.
- `Matrix.PosDef.pencilMinEigenvalue_congr`: congruence invariance under invertible `N`.
- `Matrix.pencilMinEigenvalue_diagonal`: closed-form formula for diagonal pencils.
- `Matrix.PosDef.pencilMinEigenvalue_pos`: strict positivity when `A.PosDef` and `B.PosDef`.
- `Matrix.PosDef.pencilMinEigenvalue_blockBorder_le`: principal submatrix monotonicity for
  bordered pencils `(blockBorder A (-q) α, blockBorder B 0 1)`.
- `Matrix.pencilMinEigenvalue_fin_two_witness`,
  `Matrix.not_pencilMinEigenvalue_indefinite_witness`: non-vacuity and sharpness witnesses on
  `Fin 2`.

## References

* Van-Bong Nguyen, Thi Ngan Nguyen, *Solving the Tikhonov Regularization of the Total Least
  Squares Problem by matrix simultaneous diagonalization via congruence*, arXiv:2610.22880
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis IsPencilEigenpair isPencilEigenbasis_iff)

section Definition

variable {n : Type*} [Fintype n]

/-- Minimum generalized eigenvalue of a matrix pencil `(A, B)`, defined as the infimum of the
generalized Rayleigh quotient `(v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)` over nonzero vectors `v`. -/
def pencilMinEigenvalue (A B : Matrix n n ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)}

/-- Definitional expansion of `Matrix.pencilMinEigenvalue`. -/
theorem pencilMinEigenvalue_def (A B : Matrix n n ℝ) :
    pencilMinEigenvalue A B =
      sInf {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)} := by
  unfold pencilMinEigenvalue; rfl

end Definition

section PrivateHelpers

private lemma dotProduct_mulVec_pos_real {n : Type*} [Fintype n] {B : Matrix n n ℝ}
    (hB : B.PosDef) {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ B *ᵥ v := by
  simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv

private lemma dotProduct_mulVec_congr_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℝ) (N : Matrix n m ℝ) (w : m → ℝ) :
    (N *ᵥ w) ⬝ᵥ (A *ᵥ (N *ᵥ w)) = w ⬝ᵥ ((Nᵀ * A * N) *ᵥ w) := by
  calc (N *ᵥ w) ⬝ᵥ (A *ᵥ (N *ᵥ w))
    _ = ((Nᵀ)ᵀ *ᵥ w) ⬝ᵥ (A *ᵥ (N *ᵥ w)) := by rw [transpose_transpose]
    _ = (w ᵥ* Nᵀ) ⬝ᵥ (A *ᵥ (N *ᵥ w)) := by rw [mulVec_transpose]
    _ = w ⬝ᵥ (Nᵀ *ᵥ (A *ᵥ (N *ᵥ w))) := (dotProduct_mulVec w Nᵀ _).symm
    _ = w ⬝ᵥ ((Nᵀ * A * N) *ᵥ w) := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private lemma mulVec_ne_zero_of_isUnit_real {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℝ} (hN : IsUnit N) {w : n → ℝ} (hw : w ≠ 0) : N *ᵥ w ≠ 0 := by
  intro h0
  have hdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN
  have hw0 : w = 0 := by
    calc w = 1 *ᵥ w := (one_mulVec w).symm
      _ = (N⁻¹ * N) *ᵥ w := by rw [nonsing_inv_mul N hdet]
      _ = N⁻¹ *ᵥ (N *ᵥ w) := (mulVec_mulVec w N⁻¹ N).symm
      _ = 0 := by rw [h0, mulVec_zero]
  exact hw hw0

private lemma exists_min_rayleigh_eigenbasis {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ (V : Matrix n n ℝ) (d : n → ℝ) (j₀ : n),
      IsPencilEigenbasis A B V d ∧
        (∀ v : n → ℝ, d j₀ * (v ⬝ᵥ B *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) ∧
        IsPencilEigenpair A B (d j₀) (fun i ↦ V i j₀) := by
  obtain ⟨V, d, hVd, _⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hB hA
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hV_unit : IsUnit V := hVd.isUnit
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV_unit
  refine ⟨V, d, j₀, hVd, fun v ↦ ?_, hVd.isPencilEigenpair j₀⟩
  let w : n → ℝ := V⁻¹ *ᵥ v
  have hv_eq : v = V *ᵥ w := by
    rw [mulVec_mulVec, mul_nonsing_inv V hV_det, one_mulVec]
  obtain ⟨hVB, hVA⟩ := isPencilEigenbasis_iff.mp hVd
  rw [hv_eq, dotProduct_mulVec_congr_real A V w, dotProduct_mulVec_congr_real B V w, hVB, hVA,
    one_mulVec]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : 0 ≤ w j * w j := mul_self_nonneg (w j)
  have hle : d j₀ ≤ d j := hj₀_min j (Finset.mem_univ j)
  nlinarith

end PrivateHelpers

section Properties

variable {n : Type*} [Fintype n]

/-- **Generalized Rayleigh lower bound**: if `A` is symmetric and `B` is positive definite on a
nonempty finite index type `n`, then `pencilMinEigenvalue A B * (v ⬝ᵥ B *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v` for
every vector `v : n → ℝ`. -/
theorem PosDef.pencilMinEigenvalue_mul_le [Nonempty n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (v : n → ℝ) :
    pencilMinEigenvalue A B * (v ⬝ᵥ B *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  classical
  by_cases hv : v = 0
  · subst hv; simp
  · obtain ⟨_, d, j₀, _, hlow, _⟩ := exists_min_rayleigh_eigenbasis hA hB
    have hB_pos : 0 < v ⬝ᵥ B *ᵥ v := dotProduct_mulVec_pos_real hB hv
    have hbdd : BddBelow {r : ℝ | ∃ u : n → ℝ, u ≠ 0 ∧ r = (u ⬝ᵥ A *ᵥ u) / (u ⬝ᵥ B *ᵥ u)} := by
      refine ⟨d j₀, ?_⟩
      rintro r ⟨u, hu, rfl⟩
      exact (le_div_iff₀ (dotProduct_mulVec_pos_real hB hu)).mpr (hlow u)
    have hle : pencilMinEigenvalue A B ≤ (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v) :=
      csInf_le hbdd ⟨v, hv, rfl⟩
    exact (le_div_iff₀ hB_pos).mp hle

/-- **Greatest lower bound characterization** of `pencilMinEigenvalue A B`. -/
theorem PosDef.le_pencilMinEigenvalue_of_forall_mul_le [Nonempty n] {A B : Matrix n n ℝ}
    (hB : B.PosDef) {μ : ℝ} (hμ : ∀ v : n → ℝ, μ * (v ⬝ᵥ B *ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) :
    μ ≤ pencilMinEigenvalue A B := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let v₀ : n → ℝ := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  have hne : {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)}.Nonempty :=
    ⟨(v₀ ⬝ᵥ A *ᵥ v₀) / (v₀ ⬝ᵥ B *ᵥ v₀), v₀, hv₀, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨v, hv, rfl⟩
  exact (le_div_iff₀ (dotProduct_mulVec_pos_real hB hv)).mpr (hμ v)

/-- **Attainment of `pencilMinEigenvalue A B`**: there exists a generalized eigenpair
`IsPencilEigenpair A B (pencilMinEigenvalue A B) v`. -/
theorem PosDef.exists_isPencilEigenpair_pencilMinEigenvalue [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ v : n → ℝ, IsPencilEigenpair A B (pencilMinEigenvalue A B) v := by
  classical
  obtain ⟨V, d, j₀, _, hlow, heig⟩ := exists_min_rayleigh_eigenbasis hA hB
  have hge : d j₀ ≤ pencilMinEigenvalue A B := hB.le_pencilMinEigenvalue_of_forall_mul_le hlow
  have hB_pos : 0 < (fun i ↦ V i j₀) ⬝ᵥ B *ᵥ (fun i ↦ V i j₀) :=
    dotProduct_mulVec_pos_real hB heig.ne_zero
  have hle : pencilMinEigenvalue A B ≤ d j₀ := by
    have h1 := hB.pencilMinEigenvalue_mul_le hA (fun i ↦ V i j₀)
    rw [heig.mulVec_eq, dotProduct_smul, smul_eq_mul] at h1
    exact le_of_mul_le_mul_right h1 hB_pos
  have heq : pencilMinEigenvalue A B = d j₀ := le_antisymm hle hge
  exact ⟨fun i ↦ V i j₀, heq ▸ heig⟩

/-- **Congruence invariance** of `pencilMinEigenvalue`: for any invertible matrix `N`,
`pencilMinEigenvalue (Nᵀ * A * N) (Nᵀ * B * N) = pencilMinEigenvalue A B`. -/
theorem PosDef.pencilMinEigenvalue_congr [DecidableEq n] [Nonempty n] {A B N : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hN : IsUnit N) :
    pencilMinEigenvalue (Nᵀ * A * N) (Nᵀ * B * N) = pencilMinEigenvalue A B := by
  have hA' : (Nᵀ * A * N).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hB' : (Nᵀ * B * N).PosDef := by
    have hstar : star N = Nᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [← hstar]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hN).mpr hB
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := hB.exists_isPencilEigenpair_pencilMinEigenvalue hA
    have hdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hN
    let w : n → ℝ := N⁻¹ *ᵥ v
    have hw_ne : w ≠ 0 := mulVec_ne_zero_of_isUnit_real (isUnit_nonsing_inv_iff.mpr hN) hv.ne_zero
    have hv_eq : v = N *ᵥ w := by
      rw [mulVec_mulVec, mul_nonsing_inv N hdet, one_mulVec]
    have hB_pos : 0 < v ⬝ᵥ B *ᵥ v := by
      rw [hv_eq, dotProduct_mulVec_congr_real B N w]
      exact dotProduct_mulVec_pos_real hB' hw_ne
    have hle := hB'.pencilMinEigenvalue_mul_le hA' w
    rw [← dotProduct_mulVec_congr_real A N w, ← dotProduct_mulVec_congr_real B N w, ← hv_eq,
      hv.mulVec_eq, dotProduct_smul, smul_eq_mul] at hle
    exact le_of_mul_le_mul_right hle hB_pos
  · refine hB'.le_pencilMinEigenvalue_of_forall_mul_le (A := Nᵀ * A * N) fun w ↦ ?_
    rw [← dotProduct_mulVec_congr_real A N w, ← dotProduct_mulVec_congr_real B N w]
    exact hB.pencilMinEigenvalue_mul_le hA (N *ᵥ w)

/-- **Closed-form formula for diagonal pencils**: for `η, ξ : n → ℝ` with `∀ i, 0 < ξ i`,
`pencilMinEigenvalue (diagonal η) (diagonal ξ)` equals the minimum ratio `η i / ξ i`. -/
theorem pencilMinEigenvalue_diagonal [DecidableEq n] [Nonempty n] (η ξ : n → ℝ)
    (hξ : ∀ i, 0 < ξ i) :
    pencilMinEigenvalue (diagonal η) (diagonal ξ) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ η i / ξ i) := by
  have hB : (diagonal ξ).PosDef := posDef_diagonal_iff.mpr hξ
  have hA : (diagonal η).IsSymm := diagonal_transpose η
  set μ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ η i / ξ i)
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ η i / ξ i) Finset.univ_nonempty
    have hμ_eq : μ = η i₀ / ξ i₀ :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ i₀))
        (Finset.le_inf' _ _ fun j hj ↦ hi₀ j hj)
    let e₀ : n → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hle := hB.pencilMinEigenvalue_mul_le hA e₀
    have hqA : e₀ ⬝ᵥ diagonal η *ᵥ e₀ = η i₀ := by
      simp [e₀, dotProduct, mulVec_diagonal]
    have hqB : e₀ ⬝ᵥ diagonal ξ *ᵥ e₀ = ξ i₀ := by
      simp [e₀, dotProduct, mulVec_diagonal]
    rw [hqA, hqB] at hle
    rw [hμ_eq]
    exact (le_div_iff₀ (hξ i₀)).mpr hle
  · refine hB.le_pencilMinEigenvalue_of_forall_mul_le (A := diagonal η) fun v ↦ ?_
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : μ ≤ η i / ξ i := Finset.inf'_le _ (Finset.mem_univ i)
    have hmul : μ * ξ i ≤ η i := (le_div_iff₀ (hξ i)).mp hle
    have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
    nlinarith

/-- **Strict positivity** of `pencilMinEigenvalue A B` when both `A` and `B` are positive
definite. -/
theorem PosDef.pencilMinEigenvalue_pos [Nonempty n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : 0 < pencilMinEigenvalue A B := by
  obtain ⟨v, hv⟩ := hB.exists_isPencilEigenpair_pencilMinEigenvalue hA.isHermitian.isSymm
  rw [hv.eq_rayleigh_div_of_posDef hB]
  exact div_pos (dotProduct_mulVec_pos_real hA hv.ne_zero)
    (dotProduct_mulVec_pos_real hB hv.ne_zero)

/-- **Principal submatrix monotonicity for bordered pencils**: bordering `(A, B)` to
`(blockBorder A (-q) α, blockBorder B 0 1)` cannot increase `pencilMinEigenvalue`. -/
theorem PosDef.pencilMinEigenvalue_blockBorder_le [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.PosDef) (q : n → ℝ) (α : ℝ) :
    pencilMinEigenvalue (blockBorder A (-q) α) (blockBorder B 0 1) ≤
      pencilMinEigenvalue A B := by
  classical
  have hH_symm : (blockBorder A (-q) α).IsSymm := (isSymm_blockBorder_iff _ _ _).mpr hA
  have hM_pd : (blockBorder B 0 1).PosDef := by
    rw [posDef_blockBorder_iff]
    refine ⟨hB, ?_⟩
    simp [schurComplementScalar_def]
  obtain ⟨v, hv⟩ := hB.exists_isPencilEigenpair_pencilMinEigenvalue hA
  let vbar : n ⊕ Unit → ℝ := Sum.elim v (fun _ ↦ 0)
  have hvbar_ne : vbar ≠ 0 := fun h ↦ hv.ne_zero (funext fun i ↦ by
    simpa [vbar] using congrFun h (Sum.inl i))
  have hle := hM_pd.pencilMinEigenvalue_mul_le hH_symm vbar
  rw [dotProduct_blockBorder_mulVec, dotProduct_blockBorder_mulVec] at hle
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, zero_dotProduct] at hle
  rw [hv.eq_rayleigh_div_of_posDef hB]
  exact (le_div_iff₀ (dotProduct_mulVec_pos_real hB hv.ne_zero)).mpr hle

end Properties

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- **Non-vacuity witness on `Fin 2`**: for non-commuting positive-definite `2 × 2` matrices
`A = ![![5, 2], ![2, 2]]` and `B = ![![2, 1], ![1, 2]]`, `pencilMinEigenvalue A B` is strictly
positive and attained by an explicit generalized eigenpair. -/
theorem pencilMinEigenvalue_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧
      0 < pencilMinEigenvalue A B ∧
      ∃ v : Fin 2 → ℝ, IsPencilEigenpair A B (pencilMinEigenvalue A B) v := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 2]]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [A]))
      fun x hx ↦ ?_
    have hq : star x ⬝ᵥ A *ᵥ x = (2 * x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, A]; ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (2 * x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (2 * x 0 + x 1)]
  have hB : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [B]))
      fun x hx ↦ ?_
    have hq : star x ⬝ᵥ B *ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, B]; ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨hA, hB, hnc, hA.pencilMinEigenvalue_pos hB,
    hB.exists_isPencilEigenpair_pencilMinEigenvalue hA.isHermitian.isSymm⟩

/-- **Sharpness witness on `Fin 2`**: when `A = !![-1, 0; 0, 2]` is indefinite and `B = 1`,
`pencilMinEigenvalue A B = -1 < 0`, showing that `A.PosDef` cannot be dropped from
`Matrix.PosDef.pencilMinEigenvalue_pos`. -/
theorem not_pencilMinEigenvalue_indefinite_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    ¬ A.PosDef ∧ B.PosDef ∧ pencilMinEigenvalue A B = -1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 2]
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
  have hB : B.PosDef := posDef_diagonal_iff.mpr (fun i ↦ by fin_cases i <;> norm_num)
  have hA_not : ¬ A.PosDef := fun h ↦ by
    have hq := h.dotProduct_mulVec_pos (x := ![1, 0]) (fun h0 ↦ one_ne_zero (congrFun h0 0))
    simp [A, dotProduct, mulVec, Fin.sum_univ_two] at hq
    norm_num at hq
  have heq : pencilMinEigenvalue A B = -1 := by
    rw [pencilMinEigenvalue_diagonal _ _ (fun i ↦ by fin_cases i <;> norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by norm_num)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
  exact ⟨hA_not, hB, heq⟩

end Witnesses

end Matrix
