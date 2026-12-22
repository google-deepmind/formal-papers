module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.ScaleTelescoping
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.DecouplingInterpolation

import PaperLib.Analysis.HarmonicAnalysis.SchwartzSlicing

/-!
# Hyperplane Decoupling and Broad–Narrow Simplex Dichotomy

This module provides the two geometric and inductive inputs required by the Bourgain–Guth
broad–narrow argument for `modelQuadPhase m s`:

1. **Normal-determinant reduction and simplex perturbation**: reduces
   `|det [modelQuadNormal m s (x_0), ..., modelQuadNormal m s (x_m)]|` exactly to the Euclidean
   `m`-simplex volume `|det [x_1 - x_0, ..., x_m - x_0]|`, proves Gram–Schmidt height lower bounds
   and column-perturbation stability, and establishes the greedy `m`-simplex vs. hyperplane
   dichotomy on `K⁻¹`-grid caps.
2. **Exact `J`-invariant orthonormal splitting and hyperplane decoupling**: for any unit normal
   `v ∈ ℝ^m` and hyperplane strip `|⟪x, v⟫ - t| ≤ C_strip * L⁻¹`, decomposes `ℝ^m` isometrically
   along `span{v, J v}` and its `J`-invariant orthogonal complement `W`, and provides affine
   slicing and bounded-overlap decoupling reductions for lower-dimensional model quadratic
   hypersurfaces.

## Main declarations

* `MeasureTheory.abs_det_modelQuadNormal_eq`, `MeasureTheory.pow_le_abs_det_of_orth_dist`,
  `MeasureTheory.exists_simplex_or_hyperplane`: normal-determinant formula and greedy simplex vs.
  hyperplane dichotomy.
* `MeasureTheory.transversalScaleMult`, `MeasureTheory.transversalDetMin`,
  `MeasureTheory.transversal_of_gridCenter_det`: uniform cap-wide transversality bounds.
* `MeasureTheory.ModelQuadDecouplingDim`, `MeasureTheory.modelQuad_decoupling_of_bounded_overlap`,
  `MeasureTheory.decoupling_slice_affine`, `MeasureTheory.involution_orthonormal_diag`:
  inductive decoupling predicate, bounded-overlap reduction, affine slicing, and `J`-invariant
  orthonormal diagonalization.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Section 1: Normal Determinant Identity and Simplex Perturbation -/

section NormalDeterminant

/-- Exact determinant formula for the `(m + 1) × (m + 1)` matrix of `modelQuadNormal m s (x j)`
columns: factors out `(1 + ‖x j‖²)^{-1/2}` and reduces to the Euclidean `m`-simplex determinant
`|det [x 1 - x 0, ..., x m - x 0]|`. -/
lemma abs_det_modelQuadNormal_eq {m s : ℕ}
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin m)) :
    |(Matrix.of fun i j : Fin (m + 1) ↦ modelQuadNormal m s (x j) i).det| =
      (∏ j : Fin (m + 1), (Real.sqrt (1 + ‖x j‖ ^ 2))⁻¹) *
        |(Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det| := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ modelQuadNormal m s (x j) i
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ liftHoriz (-(modelQuadInvolution m s (x j))) 1 i
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal fun j ↦ (Real.sqrt (1 + ‖x j‖ ^ 2))⁻¹
  have hMD : M = A * D := by
    ext i j
    simp only [M, A, D, Matrix.mul_diagonal, Matrix.of_apply, modelQuadNormal_def, PiLp.smul_apply,
      smul_eq_mul, mul_comm]
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -1 else 0
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le j) hij
    simp [U, hne, hi0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U]
  have hAU_last : ∀ j : Fin (m + 1), (A * U) (Fin.last m) j = if j = 0 then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [A, U, liftHoriz_last]
      · intro k _ hk
        simp [U, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0ne : (0 : Fin (m + 1)) ≠ j := Ne.symm hj
      rw [Finset.sum_eq_add (0 : Fin (m + 1)) j h0ne]
      · simp [A, U, liftHoriz_last, h0ne, hj]
      · rintro k _ ⟨hk0, hkj⟩
        simp only [U, Matrix.of_apply, hk0, hkj, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hAU_sub : (A * U).submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
      Matrix.diagonal (fun i : Fin m ↦ -modelQuadSign m s i) *
        Matrix.of (fun i j : Fin m ↦ (x j.succ - x 0) i) := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      Matrix.diagonal_mul, Matrix.mul_apply, Matrix.of_apply]
    have h0ne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    rw [Finset.sum_eq_add (0 : Fin (m + 1)) j.succ h0ne]
    · simp only [A, U, Matrix.of_apply, liftHoriz_castSucc, PiLp.neg_apply,
        modelQuadInvolution_apply, ↓reduceIte, h0ne, mul_one, mul_neg, PiLp.sub_apply]
      ring
    · rintro k _ ⟨hk0, hkj⟩
      simp only [U, Matrix.of_apply, hk0, hkj, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAdet : |A.det| = |(Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det| := by
    have h1 : A.det = (A * U).det := by rw [Matrix.det_mul, hU_det, mul_one]
    rw [h1, Matrix.det_succ_row (A * U) (Fin.last m), Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [hAU_last 0, ↓reduceIte, mul_one]
      rw [hAU_sub, Matrix.det_mul, Matrix.det_diagonal]
      have hsign : |(-1 : ℝ) ^ ((Fin.last m : Fin (m + 1)).val + (0 : Fin (m + 1)).val)| = 1 := by
        rw [abs_pow, abs_neg, abs_one, one_pow]
      have hdiag : |∏ i : Fin m, -modelQuadSign m s i| = 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [abs_neg]
        exact abs_modelQuadSign m s i
      rw [abs_mul, abs_mul, hsign, hdiag, one_mul, one_mul]
    · intro j _ hj
      rw [hAU_last j]
      simp only [hj, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  change |M.det| = _
  rw [hMD, Matrix.det_mul, Matrix.det_diagonal, abs_mul, mul_comm, hAdet]
  congr 1
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- Elementary factorial-Hadamard bound on the determinant of an `m × m` real matrix in terms of
its column Euclidean norms. -/
lemma abs_det_le_factorial_mul_prod_norm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.det| ≤ (m.factorial : ℝ) * ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m ↦ M i j)‖ := by
  rw [Matrix.det_apply]
  have hsmul : ∀ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M (σ i) i := fun σ ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [hsmul]
  calc |∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m ↦ M i j)‖ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign_abs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign_abs, one_mul, Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 (fun i : Fin m ↦ M i j)) (σ j)
    _ = (m.factorial : ℝ) * ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m ↦ M i j)‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Column-by-column stability of the determinant on `m × m` matrices with bounded column norms. -/
lemma abs_det_sub_le_of_col_dist {m : ℕ} {R δ : ℝ} (hδ : 0 ≤ δ)
    (a b : Fin m → EuclideanSpace ℝ (Fin m))
    (ha : ∀ j, ‖a j‖ ≤ R) (hb : ∀ j, ‖b j‖ ≤ R) (hab : ∀ j, ‖a j - b j‖ ≤ δ) :
    |(Matrix.of fun i j : Fin m ↦ a j i).det - (Matrix.of fun i j : Fin m ↦ b j i).det| ≤
      (m : ℝ) * (m.factorial : ℝ) * R ^ (m - 1) * δ := by
  let H : Fin (m + 1) → Matrix (Fin m) (Fin m) ℝ := fun k ↦
    Matrix.of fun i j ↦ if (j : ℕ) < (k : ℕ) then a j i else b j i
  have hH0 : H 0 = Matrix.of fun i j ↦ b j i := by
    ext i j; simp [H]
  have hHm : H (Fin.last m) = Matrix.of fun i j ↦ a j i := by
    ext i j; simp [H, j.isLt]
  have htele : (Matrix.of fun i j : Fin m ↦ a j i).det -
        (Matrix.of fun i j : Fin m ↦ b j i).det =
      ∑ k : Fin m, ((H k.succ).det - (H k.castSucc).det) := by
    rw [← hHm, ← hH0]
    have hgen : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
        g (Fin.last n) - g 0 = ∑ k : Fin n, (g k.succ - g k.castSucc) := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ n ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hcs : ∀ k : Fin n, k.castSucc.succ = k.succ.castSucc := fun _ ↦ rfl
        simp_rw [hcs]
        rw [← ih (fun k ↦ g k.castSucc)]
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        have hcast0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
        rw [hlast, hcast0]; ring
    exact hgen m (fun k ↦ (H k).det)
  rw [htele]
  calc |∑ k : Fin m, ((H k.succ).det - (H k.castSucc).det)|
      ≤ ∑ k : Fin m, |(H k.succ).det - (H k.castSucc).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, (m.factorial : ℝ) * R ^ (m - 1) * δ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let Dk : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.of fun i j ↦
            if j = k then a k i - b k i
            else if (j : ℕ) < (k : ℕ) then a j i else b j i
        have hstep : (H k.succ).det - (H k.castSucc).det = Dk.det := by
          have h1 : H k.succ = (H k.castSucc).updateCol k (fun i ↦ a k i) := by
            ext i j
            by_cases hjk : j = k
            · subst hjk; simp [H, Matrix.updateCol_self]
            · simp only [H, Matrix.updateCol_ne hjk, Matrix.of_apply, Fin.val_succ,
                Fin.val_castSucc]
              have hiff : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by
                have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
                omega
              simp [hiff]
          have h2 : Dk = (H k.castSucc).updateCol k (fun i ↦ a k i - b k i) := by
            ext i j
            by_cases hjk : j = k
            · subst hjk; simp [Dk, Matrix.updateCol_self]
            · simp [Dk, H, hjk]
          have h3 : H k.castSucc = (H k.castSucc).updateCol k (fun i ↦ b k i) := by
            ext i j
            by_cases hjk : j = k
            · subst hjk; simp [H, Matrix.updateCol_self]
            · simp [H, Matrix.updateCol_ne hjk]
          have hcol : (fun i ↦ a k i - b k i) = (fun i ↦ a k i) + (-1 : ℝ) • (fun i ↦ b k i) := by
            ext i; simp [sub_eq_add_neg]
          rw [h1, h2, hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
          conv_lhs => rhs; rw [h3]
          ring
        rw [hstep]
        have hfact := abs_det_le_factorial_mul_prod_norm Dk
        have hprod : ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m ↦ Dk i j)‖ ≤
            R ^ (m - 1) * δ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have hk_col : ‖WithLp.toLp 2 (fun i : Fin m ↦ Dk i k)‖ ≤ δ := by
            have heq : WithLp.toLp 2 (fun i : Fin m ↦ Dk i k) = a k - b k := by
              ext i; simp [Dk]
            rw [heq]; exact hab k
          have hother : ∏ j ∈ Finset.univ.erase k, ‖WithLp.toLp 2 (fun i : Fin m ↦ Dk i j)‖ ≤
              R ^ (m - 1) := by
            calc ∏ j ∈ Finset.univ.erase k, ‖WithLp.toLp 2 (fun i : Fin m ↦ Dk i j)‖
                ≤ ∏ _j ∈ Finset.univ.erase k, R := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
                  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
                  by_cases hlt : (j : ℕ) < (k : ℕ)
                  · have heq : WithLp.toLp 2 (fun i : Fin m ↦ Dk i j) = a j := by
                      ext i; simp only [Dk, Matrix.of_apply, hjk, hlt, ↓reduceIte]
                    rw [heq]; exact ha j
                  · have heq : WithLp.toLp 2 (fun i : Fin m ↦ Dk i j) = b j := by
                      ext i; simp only [Dk, Matrix.of_apply, hjk, hlt, ↓reduceIte]
                    rw [heq]; exact hb j
              _ = R ^ (m - 1) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                    Finset.card_univ, Fintype.card_fin]
          rw [mul_comm (R ^ (m - 1)) δ]
          exact mul_le_mul hk_col hother (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hδ
        calc |Dk.det| ≤ (m.factorial : ℝ) * ∏ j : Fin m, ‖WithLp.toLp 2 (fun i : Fin m ↦ Dk i j)‖ :=
              hfact
          _ ≤ (m.factorial : ℝ) * (R ^ (m - 1) * δ) :=
              mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
          _ = (m.factorial : ℝ) * R ^ (m - 1) * δ := by ring
    _ = (m : ℝ) * (m.factorial : ℝ) * R ^ (m - 1) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Gram–Schmidt lower bound on `|det [w 0, ..., w (m - 1)]|`: if every `w k` has distance at least
`η > 0` from `span {w j | j < k}`, then `η ^ m ≤ |det [w 0, ..., w (m - 1)]|`. -/
lemma pow_le_abs_det_of_orth_dist {m : ℕ} {η : ℝ} (hη : 0 < η)
    (w : Fin m → EuclideanSpace ℝ (Fin m))
    (hdist : ∀ k : Fin m, ∀ y ∈ Submodule.span ℝ {w j | j < k}, η ≤ ‖w k - y‖) :
    η ^ m ≤ |(Matrix.of fun i j : Fin m ↦ w j i).det| := by
  let V : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ Submodule.span ℝ {w j | j < k}
  let r : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ w k - (V k).starProjection (w k)
  have hr_ge : ∀ k : Fin m, η ≤ ‖r k‖ := fun k ↦
    hdist k ((V k).starProjection (w k)) (Submodule.starProjection_apply_mem (V k) (w k))
  have hr_pos : ∀ k : Fin m, 0 < ‖r k‖ := fun k ↦ lt_of_lt_of_le hη (hr_ge k)
  have hr_orth : ∀ k : Fin m, ∀ y ∈ V k, ⟪r k, y⟫ = 0 := fun k y hy ↦ by
    have hmem := Submodule.sub_starProjection_mem_orthogonal (K := V k) (w k)
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hmem y hy
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun k ↦ ‖r k‖⁻¹ • r k
  have hu_orth : Orthonormal ℝ u := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
    · simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (hr_pos k).ne'
    · rcases lt_or_gt_of_ne hkl with hlt | hgt
      · have hwl : w k ∈ V l := Submodule.subset_span ⟨k, hlt, rfl⟩
        have hpl : (V k).starProjection (w k) ∈ V l := by
          have hsub : V k ≤ V l := Submodule.span_mono fun x hx ↦ by
            rcases hx with ⟨j, hjk, rfl⟩
            exact ⟨j, lt_trans hjk hlt, rfl⟩
          exact hsub (Submodule.starProjection_apply_mem (V k) (w k))
        have hrl : r k ∈ V l := (V l).sub_mem hwl hpl
        dsimp only [u]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hr_orth l (r k) hrl,
          mul_zero, mul_zero]
      · have hwk : w l ∈ V k := Submodule.subset_span ⟨l, hgt, rfl⟩
        have hpk : (V l).starProjection (w l) ∈ V k := by
          have hsub : V l ≤ V k := Submodule.span_mono fun x hx ↦ by
            rcases hx with ⟨j, hjl, rfl⟩
            exact ⟨j, lt_trans hjl hgt, rfl⟩
          exact hsub (Submodule.starProjection_apply_mem (V l) (w l))
        have hrk : r l ∈ V k := (V k).sub_mem hwk hpk
        dsimp only [u]
        rw [real_inner_smul_left, real_inner_smul_right, hr_orth k (r l) hrk, mul_zero, mul_zero]
  let O : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ u j i
  let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ w j i
  have hO_orth : O.transpose * O = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin m, u i k * u j k = ⟪u i, u j⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_trivial, mul_comm]
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hu_orth.1 i, one_pow]
    · simp only [hij, ↓reduceIte, hu_orth.2 hij]
  have hO_det : |O.det| = 1 := by
    have hsq : O.det * O.det = 1 := by
      have h := congrArg Matrix.det hO_orth
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have habs : |O.det| * |O.det| = 1 := by rw [← abs_mul, hsq, abs_one]
    nlinarith [abs_nonneg O.det]
  let T : Matrix (Fin m) (Fin m) ℝ := O.transpose * W
  have hT_entry : ∀ i j : Fin m, T i j = ⟪u i, w j⟫ := fun i j ↦ by
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, O, W, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
  have hT_tri : T.BlockTriangular id := by
    intro i j hij
    rw [hT_entry]
    have hwj : w j ∈ V i := Submodule.subset_span ⟨j, hij, rfl⟩
    simp only [u, real_inner_smul_left, hr_orth i (w j) hwj, mul_zero]
  have hT_diag : ∀ i : Fin m, T i i = ‖r i‖ := fun i ↦ by
    rw [hT_entry]
    have hdecomp : w i = r i + (V i).starProjection (w i) := by
      dsimp [r]; abel
    rw [hdecomp, inner_add_right]
    have h0 : ⟪u i, (V i).starProjection (w i)⟫ = 0 := by
      simp only [u, real_inner_smul_left,
        hr_orth i _ (Submodule.starProjection_apply_mem (V i) (w i)), mul_zero]
    rw [h0, add_zero]
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [(hr_pos i).ne']
  have hdet_eq : |W.det| = ∏ i : Fin m, ‖r i‖ := by
    calc |W.det| = |O.det| * |W.det| := by rw [hO_det, one_mul]
      _ = |O.transpose.det * W.det| := by rw [← abs_mul, Matrix.det_transpose]
      _ = |T.det| := by rw [← Matrix.det_mul]
      _ = |∏ i : Fin m, ‖r i‖| := by
          rw [Matrix.det_of_isUpperTriangular hT_tri]
          simp_rw [hT_diag]
      _ = ∏ i : Fin m, ‖r i‖ :=
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
  rw [hdet_eq]
  calc η ^ m = ∏ _i : Fin m, η := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin m, ‖r i‖ := Finset.prod_le_prod₀ (fun _ _ ↦ hη.le) (fun i _ ↦ hr_ge i)

end NormalDeterminant

/-! ### Section 2: Greedy Simplex vs. Hyperplane Dichotomy -/

section GreedyDichotomy

/-- **Greedy `m`-simplex vs. hyperplane dichotomy**: for any nonempty finite set `S ⊆ ℝ^m` and
separation threshold `η > 0`, either `S` contains an `(m + 1)`-tuple whose `m`-simplex determinant
is at least `η ^ m`, or `S` lies in the open `η`-neighborhood of an affine hyperplane
`{x | ⟪x, v⟫ = t}` (`‖v‖ = 1`). -/
theorem exists_simplex_or_hyperplane {m : ℕ} {η : ℝ} (hη : 0 < η)
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty) :
    (∃ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
        (∀ j, c j ∈ S) ∧
        η ^ m ≤ |(Matrix.of fun i j : Fin m ↦ (c j.succ - c 0) i).det|) ∨
      (∃ (v : EuclideanSpace ℝ (Fin m)) (t : ℝ),
        ‖v‖ = 1 ∧ ∀ x ∈ S, |⟪x, v⟫ - t| < η) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hS
  have hstep : ∀ r : ℕ, r ≤ m →
      (∃ c : Fin (r + 1) → EuclideanSpace ℝ (Fin m),
        (∀ j, c j ∈ S) ∧ c 0 = c₀ ∧
        ∀ k : Fin r, ∀ y ∈ Submodule.span ℝ {c j.succ - c₀ | j < k},
          η ≤ ‖(c k.succ - c₀) - y‖) ∨
      (∃ (v : EuclideanSpace ℝ (Fin m)) (t : ℝ),
        ‖v‖ = 1 ∧ ∀ x ∈ S, |⟪x, v⟫ - t| < η) := by
    intro r
    induction r with
    | zero =>
        intro _
        left
        refine ⟨fun _ ↦ c₀, fun _ ↦ hc₀, rfl, fun k ↦ Fin.elim0 k⟩
    | succ r ih =>
        intro hr
        rcases ih (Nat.le_of_succ_le hr) with ⟨c, hcS, hc0, hdist⟩ | hhyp
        · let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
            Submodule.span ℝ (Set.range fun j : Fin r ↦ c j.succ - c₀)
          by_cases hex : ∃ x ∈ S, ∀ y ∈ V, η ≤ ‖(x - c₀) - y‖
          · rcases hex with ⟨x, hxS, hx_dist⟩
            left
            let c' : Fin (r + 2) → EuclideanSpace ℝ (Fin m) := Fin.snoc c x
            refine ⟨c', ?_, ?_, ?_⟩
            · intro j
              refine Fin.lastCases ?_ (fun k ↦ ?_) j
              · simpa [c'] using hxS
              · simpa [c'] using hcS k
            · have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
              rw [h0]; simpa [c'] using hc0
            · intro k y hy
              refine Fin.lastCases ?_ (fun l ↦ ?_) k y hy
              · intro y hy
                have hyV : y ∈ V := by
                  refine Submodule.span_mono ?_ hy
                  rintro z ⟨j, hjl, rfl⟩
                  refine ⟨⟨j.val, hjl⟩, ?_⟩
                  have hj_eq : j.succ = (⟨j.val, hjl⟩ : Fin r).succ.castSucc := by
                    ext; simp
                  dsimp only [c']; rw [hj_eq, Fin.snoc_castSucc]
                have hlast : c' (Fin.last r).succ = x := by
                  have : (Fin.last r).succ = Fin.last (r + 1) := rfl
                  dsimp only [c']; rw [this, Fin.snoc_last]
                rw [hlast]
                exact hx_dist y hyV
              · intro y hy
                have hcast : c' l.castSucc.succ = c l.succ := by
                  have : l.castSucc.succ = l.succ.castSucc := rfl
                  dsimp only [c']; rw [this, Fin.snoc_castSucc]
                rw [hcast]
                have hy' : y ∈ Submodule.span ℝ {c j.succ - c₀ | j < l} := by
                  refine Submodule.span_mono ?_ hy
                  rintro z ⟨j, hjl, rfl⟩
                  have hjlt : j.val < l.val := hjl
                  refine ⟨⟨j.val, lt_trans hjlt l.isLt⟩, hjlt, ?_⟩
                  have hj_eq : j.succ = (⟨j.val, lt_trans hjlt l.isLt⟩ : Fin r).succ.castSucc := by
                    ext; simp
                  dsimp only [c']; rw [hj_eq, Fin.snoc_castSucc]
                exact hdist l y hy'
          · right
            have hV_dim : Module.finrank ℝ V ≤ r := by
              classical
              calc Module.finrank ℝ V
                  ≤ (Set.range (fun j : Fin r ↦ c j.succ - c₀)).toFinset.card :=
                    finrank_span_le_card _
                _ = (Finset.univ.image (fun j : Fin r ↦ c j.succ - c₀)).card := by
                    rw [Set.toFinset_range]
                _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
                _ = r := by simp
            have hVorth_pos : 0 < Module.finrank ℝ Vᗮ := by
              have hadd := Submodule.finrank_add_finrank_orthogonal V
              have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m :=
                finrank_euclideanSpace_fin
              omega
            have hVorth_ne : Vᗮ ≠ ⊥ := by
              intro hbot
              rw [hbot, finrank_bot] at hVorth_pos
              exact Nat.lt_irrefl 0 hVorth_pos
            obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVorth_ne
            have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
            let v : EuclideanSpace ℝ (Fin m) := ‖u‖⁻¹ • u
            have hv_norm : ‖v‖ = 1 := by
              simp only [v, norm_smul, norm_inv, norm_norm]
              exact inv_mul_cancel₀ hu_norm.ne'
            have hv_orth : ∀ y ∈ V, ⟪y, v⟫ = 0 := fun y hy ↦ by
              simp only [v, real_inner_smul_right, (Submodule.mem_orthogonal _ _).mp hu_mem y hy,
                mul_zero]
            refine ⟨v, ⟪c₀, v⟫, hv_norm, fun x hxS ↦ ?_⟩
            have hnot : ¬ ∀ y ∈ V, η ≤ ‖(x - c₀) - y‖ := fun h ↦ hex ⟨x, hxS, h⟩
            by_contra hge
            have hle : η ≤ |⟪x, v⟫ - ⟪c₀, v⟫| := not_lt.mp hge
            refine hnot fun y hy ↦ ?_
            have hinner : ⟪x, v⟫ - ⟪c₀, v⟫ = ⟪(x - c₀) - y, v⟫ := by
              rw [inner_sub_left, inner_sub_left, hv_orth y hy, sub_zero]
            calc η ≤ |⟪x, v⟫ - ⟪c₀, v⟫| := hle
              _ = |⟪(x - c₀) - y, v⟫| := by rw [hinner]
              _ ≤ ‖(x - c₀) - y‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ = ‖(x - c₀) - y‖ := by rw [hv_norm, mul_one]
        · exact Or.inr hhyp
  rcases hstep m le_rfl with ⟨c, hcS, hc0, hdist⟩ | hhyp
  · left
    refine ⟨c, hcS, ?_⟩
    rw [← hc0] at hdist
    exact pow_le_abs_det_of_orth_dist hη (fun j ↦ c j.succ - c 0) hdist
  · exact Or.inr hhyp

/-- Explicit subdivision multiplier `q = transversalScaleMult m L ≥ 1` ensuring that `K = q * L`
grid caps whose centers form an `L⁻¹`-separated `m`-simplex remain uniformly transversal on their
entire `K⁻¹`-cubes. -/
noncomputable def transversalScaleMult (m L : ℕ) : ℕ :=
  ⌈4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m * ((L : ℝ) ^ (m - 1))⌉₊ + 1

/-- The subdivision multiplier `transversalScaleMult m L` is strictly positive. -/
@[simp]
lemma transversalScaleMult_pos (m L : ℕ) : 0 < transversalScaleMult m L :=
  Nat.succ_pos _

/-- Uniform normal-determinant lower bound `ν = transversalDetMin m L > 0` for `K = q * L` caps
coming from an `L⁻¹`-separated `m`-simplex. -/
noncomputable def transversalDetMin (m L : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (1 + 4 * (m : ℝ))) ^ (-(m + 1 : ℕ) : ℝ) * ((L : ℝ)⁻¹) ^ m

/-- The uniform normal-determinant lower bound `transversalDetMin m L` is strictly positive
whenever `0 < L`. -/
lemma transversalDetMin_pos {m L : ℕ} (hL : 0 < L) : 0 < transversalDetMin m L := by
  dsimp only [transversalDetMin]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  positivity

/-- If `K = transversalScaleMult m L * L` and `α : Fin (m + 1) → (Fin m → Fin (2 * K))` has
centers with `m`-simplex determinant at least `(L⁻¹)^m`, then `modelQuadNormal m s (x j)` has
determinant at least `transversalDetMin m L` for ALL `x j ∈ hypersurfaceCube (gridCenter m K (α j))
K⁻¹`. -/
lemma transversal_of_gridCenter_det {m s L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    {α : Fin (m + 1) → (Fin m → Fin (2 * (transversalScaleMult m L * L)))}
    (hdet : ((L : ℝ)⁻¹) ^ m ≤
      |(Matrix.of fun i j : Fin m ↦
        (gridCenter m (transversalScaleMult m L * L) (α j.succ) -
          gridCenter m (transversalScaleMult m L * L) (α 0)) i).det|) :
    ∀ x : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
      (∀ j, x j ∈ hypersurfaceCube (gridCenter m (transversalScaleMult m L * L) (α j))
        ((transversalScaleMult m L * L : ℕ) : ℝ)⁻¹) →
      transversalDetMin m L ≤ |(Matrix.of fun i j ↦ modelQuadNormal m s (x j) i).det| := by
  intro x hx
  let q : ℕ := transversalScaleMult m L
  let K : ℕ := q * L
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (transversalScaleMult_pos m L)
  have hK_pos : 0 < K := mul_pos (transversalScaleMult_pos m L) hL_pos
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKr_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let c : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun j ↦ gridCenter m K (α j)
  have hc_norm : ∀ j, ‖c j‖ ≤ Real.sqrt (m : ℝ) := fun j ↦ by
    have huc := gridCenter_mem_unitFreqCube hK_pos (α j)
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin m, ‖c j i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin m, (1 : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hi := mem_unitFreqCube_iff_abs_le.mp huc i
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = Real.sqrt (m : ℝ) := by simp
  have hxc_dist : ∀ j, ‖x j - c j‖ ≤ (Real.sqrt (m : ℝ) / 2) * (K : ℝ)⁻¹ := fun j ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin m, ‖(x j - c j) i‖ ^ 2 ≤ (m : ℝ) * ((K : ℝ)⁻¹ / 2) ^ 2 := by
      calc ∑ i : Fin m, ‖(x j - c j) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((K : ℝ)⁻¹ / 2) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : |x j i - c j i| ≤ (K : ℝ)⁻¹ / 2 := hx j i
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (m : ℝ) * ((K : ℝ)⁻¹ / 2) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin m, ‖(x j - c j) i‖ ^ 2)
        ≤ Real.sqrt ((m : ℝ) * ((K : ℝ)⁻¹ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (m : ℝ) * ((K : ℝ)⁻¹ / 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
      _ = (Real.sqrt (m : ℝ) / 2) * (K : ℝ)⁻¹ := by ring
  have hx_norm : ∀ j, ‖x j‖ ≤ 2 * Real.sqrt (m : ℝ) := fun j ↦ by
    have hinv : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKr_ge1
    calc ‖x j‖ = ‖(x j - c j) + c j‖ := by abel_nf
      _ ≤ ‖x j - c j‖ + ‖c j‖ := norm_add_le _ _
      _ ≤ (Real.sqrt (m : ℝ) / 2) * 1 + Real.sqrt (m : ℝ) :=
          add_le_add ((hxc_dist j).trans (mul_le_mul_of_nonneg_left hinv (by positivity)))
            (hc_norm j)
      _ ≤ 2 * Real.sqrt (m : ℝ) := by linarith [Real.sqrt_nonneg (m : ℝ)]
  have hcol_x : ∀ j : Fin m, ‖x j.succ - x 0‖ ≤ 3 * Real.sqrt (m : ℝ) := fun j ↦ by
    have hinv : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKr_ge1
    have h1 : ‖x j.succ‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
      calc ‖x j.succ‖ = ‖(x j.succ - c j.succ) + c j.succ‖ := by abel_nf
        _ ≤ ‖x j.succ - c j.succ‖ + ‖c j.succ‖ := norm_add_le _ _
        _ ≤ (Real.sqrt (m : ℝ) / 2) * 1 + Real.sqrt (m : ℝ) :=
            add_le_add ((hxc_dist _).trans (mul_le_mul_of_nonneg_left hinv (by positivity)))
              (hc_norm _)
        _ = (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by ring
    have h0 : ‖x 0‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
      calc ‖x 0‖ = ‖(x 0 - c 0) + c 0‖ := by abel_nf
        _ ≤ ‖x 0 - c 0‖ + ‖c 0‖ := norm_add_le _ _
        _ ≤ (Real.sqrt (m : ℝ) / 2) * 1 + Real.sqrt (m : ℝ) :=
            add_le_add ((hxc_dist _).trans (mul_le_mul_of_nonneg_left hinv (by positivity)))
              (hc_norm _)
        _ = (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by ring
    calc ‖x j.succ - x 0‖ ≤ ‖x j.succ‖ + ‖x 0‖ := norm_sub_le _ _
      _ ≤ 3 * Real.sqrt (m : ℝ) := by linarith
  have hcol_c : ∀ j : Fin m, ‖c j.succ - c 0‖ ≤ 3 * Real.sqrt (m : ℝ) := fun j ↦ by
    calc ‖c j.succ - c 0‖ ≤ ‖c j.succ‖ + ‖c 0‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ) := add_le_add (hc_norm _) (hc_norm _)
      _ ≤ 3 * Real.sqrt (m : ℝ) := by linarith [Real.sqrt_nonneg (m : ℝ)]
  have hcol_diff : ∀ j : Fin m,
      ‖(x j.succ - x 0) - (c j.succ - c 0)‖ ≤ Real.sqrt (m : ℝ) * (K : ℝ)⁻¹ := fun j ↦ by
    have heq : (x j.succ - x 0) - (c j.succ - c 0) = (x j.succ - c j.succ) - (x 0 - c 0) := by abel
    rw [heq]
    calc ‖(x j.succ - c j.succ) - (x 0 - c 0)‖
        ≤ ‖x j.succ - c j.succ‖ + ‖x 0 - c 0‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt (m : ℝ) / 2) * (K : ℝ)⁻¹ + (Real.sqrt (m : ℝ) / 2) * (K : ℝ)⁻¹ :=
          add_le_add (hxc_dist _) (hxc_dist _)
      _ = Real.sqrt (m : ℝ) * (K : ℝ)⁻¹ := by ring
  have hpert := abs_det_sub_le_of_col_dist
    (by positivity : (0 : ℝ) ≤ Real.sqrt (m : ℝ) * (K : ℝ)⁻¹)
    (fun j : Fin m ↦ x j.succ - x 0) (fun j : Fin m ↦ c j.succ - c 0)
    hcol_x hcol_c hcol_diff
  have hpert_le : (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ (m - 1) *
        (Real.sqrt (m : ℝ) * (K : ℝ)⁻¹) ≤ (1 / 2 : ℝ) * ((L : ℝ)⁻¹) ^ m := by
    have hq_ge : 4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m *
        (L : ℝ) ^ (m - 1) ≤ (q : ℝ) := by
      have hceil := Nat.le_ceil
        (4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m * (L : ℝ) ^ (m - 1))
      have hq_cast : (q : ℝ) = (⌈4 * (m : ℝ) * (m.factorial : ℝ) *
          (3 * Real.sqrt (m : ℝ)) ^ m * (L : ℝ) ^ (m - 1)⌉₊ : ℝ) + 1 := by
        dsimp [q, transversalScaleMult]; push_cast; ring
      linarith
    have hK_eq : (K : ℝ) = (q : ℝ) * (L : ℝ) := by dsimp [K]; push_cast; ring
    have hpow_m : (3 * Real.sqrt (m : ℝ)) ^ (m - 1) * Real.sqrt (m : ℝ) ≤
        (3 * Real.sqrt (m : ℝ)) ^ m := by
      have h1 : Real.sqrt (m : ℝ) ≤ 3 * Real.sqrt (m : ℝ) := by
        linarith [Real.sqrt_nonneg (m : ℝ)]
      have hmul := mul_le_mul_of_nonneg_left h1
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (m : ℝ)) (m - 1))
      rwa [← pow_succ, Nat.sub_add_cancel hm] at hmul
    have hL_pow : (L : ℝ) ^ (m - 1) * (L : ℝ) = (L : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hK_eq, inv_pow]
    have hqL_pos : (0 : ℝ) < (q : ℝ) * (L : ℝ) := by positivity
    calc (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ (m - 1) *
            (Real.sqrt (m : ℝ) * ((q : ℝ) * (L : ℝ))⁻¹)
        = (m : ℝ) * (m.factorial : ℝ) *
            ((3 * Real.sqrt (m : ℝ)) ^ (m - 1) * Real.sqrt (m : ℝ)) *
            ((q : ℝ) * (L : ℝ))⁻¹ := by ring
      _ ≤ (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m *
            ((q : ℝ) * (L : ℝ))⁻¹ := by
          gcongr
      _ ≤ (1 / 2 : ℝ) * ((L : ℝ) ^ m)⁻¹ := by
          rw [show (1 / 2 : ℝ) * ((L : ℝ) ^ m)⁻¹ = 1 / (2 * (L : ℝ) ^ m) by ring,
            ← div_eq_mul_inv, div_le_div_iff₀ hqL_pos (by positivity)]
          have h4 : 4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m *
              (L : ℝ) ^ m ≤ (q : ℝ) * (L : ℝ) := by
            have := mul_le_mul_of_nonneg_right hq_ge hLr_pos.le
            calc 4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m * (L : ℝ) ^ m
                = 4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m *
                    ((L : ℝ) ^ (m - 1) * (L : ℝ)) := by rw [hL_pow]
              _ = (4 * (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m *
                    (L : ℝ) ^ (m - 1)) * (L : ℝ) := by ring
              _ ≤ (q : ℝ) * (L : ℝ) := this
          have hnn : 0 ≤ (m : ℝ) * (m.factorial : ℝ) * (3 * Real.sqrt (m : ℝ)) ^ m *
              (L : ℝ) ^ m := by positivity
          linarith
  have hdet_x : (1 / 2 : ℝ) * ((L : ℝ)⁻¹) ^ m ≤
      |(Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det| := by
    have hdet_c : ((L : ℝ)⁻¹) ^ m ≤
        |(Matrix.of fun i j : Fin m ↦ (c j.succ - c 0) i).det| := hdet
    have htri : |(Matrix.of fun i j : Fin m ↦ (c j.succ - c 0) i).det| -
        |(Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det| ≤
        |(Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det -
          (Matrix.of fun i j : Fin m ↦ (c j.succ - c 0) i).det| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub
        (Matrix.of fun i j : Fin m ↦ (c j.succ - c 0) i).det
        (Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det
    linarith
  have hnorm_prod : (Real.sqrt (1 + 4 * (m : ℝ))) ^ (-(m + 1 : ℕ) : ℝ) ≤
      ∏ j : Fin (m + 1), (Real.sqrt (1 + ‖x j‖ ^ 2))⁻¹ := by
    have hbase_pos : 0 < Real.sqrt (1 + 4 * (m : ℝ)) := by positivity
    calc (Real.sqrt (1 + 4 * (m : ℝ))) ^ (-(m + 1 : ℕ) : ℝ)
        = ((Real.sqrt (1 + 4 * (m : ℝ)))⁻¹) ^ (m + 1) := by
          rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast, inv_pow]
      _ = ∏ _j : Fin (m + 1), (Real.sqrt (1 + 4 * (m : ℝ)))⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin (m + 1), (Real.sqrt (1 + ‖x j‖ ^ 2))⁻¹ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
          refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
          have hxsq : ‖x j‖ ^ 2 ≤ 4 * (m : ℝ) := by
            calc ‖x j‖ ^ 2 ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hx_norm j) 2
              _ = 4 * (Real.sqrt (m : ℝ)) ^ 2 := by ring
              _ = 4 * (m : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
          linarith
  rw [abs_det_modelQuadNormal_eq]
  dsimp only [transversalDetMin]
  calc (1 / 2 : ℝ) * (Real.sqrt (1 + 4 * (m : ℝ))) ^ (-(m + 1 : ℕ) : ℝ) * ((L : ℝ)⁻¹) ^ m
      = (Real.sqrt (1 + 4 * (m : ℝ))) ^ (-(m + 1 : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * ((L : ℝ)⁻¹) ^ m) := by ring
    _ ≤ (∏ j : Fin (m + 1), (Real.sqrt (1 + ‖x j‖ ^ 2))⁻¹) *
          |(Matrix.of fun i j : Fin m ↦ (x j.succ - x 0) i).det| :=
        mul_le_mul hnorm_prod hdet_x (by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)

end GreedyDichotomy

/-! ### Section 3: Model-Quadratic Inductive Hypothesis and Hyperplane Decoupling -/

section HyperplaneDecoupling

/-- Dimension-`m` `ℓ^p(L^p)` decoupling statement for every signature `s` of `modelQuadPhase m s`
over `√δ`-packings `𝓢` and aperture-`A` Schwartz families. -/
def ModelQuadDecouplingDim (m : ℕ) : Prop :=
  ∀ (ε p A : ℝ), 0 < ε → 2 ≤ p → p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) → 1 ≤ A →
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (𝓢 : Finset (EuclideanSpace ℝ (Fin m))), IsQuadPacking m (Real.sqrt δ) 𝓢 →
        ∀ (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
          IsQuadSupported m s δ A 𝓢 f →
          (∫⁻ x, ‖∑ c ∈ 𝓢, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (∑ c ∈ 𝓢, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)

/-- The Fourier `tsupport` of a finite sum of Schwartz functions is contained in any closed set
`S` containing the Fourier `tsupport` of every summand. -/
lemma hpTsupport_fourierSumSubset {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsClosed S)
    (hg : ∀ c ∈ s, tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆ S) :
    tsupport (𝓕 ((∑ c ∈ s, g c : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ)) ⊆ S := by
  refine closure_minimal ?_ hS
  intro ξ hξ
  rw [Function.mem_support] at hξ
  have hF_sum : 𝓕 ((∑ c ∈ s, g c : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) ξ =
      ∑ c ∈ s, 𝓕 (g c : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
    have hfun : ((∑ c ∈ s, g c : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) =
        ∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ) := by
      ext x; simp
    rw [hfun]
    have hint : ∀ c ∈ s, Integrable (g c : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
      fun c _ ↦ (g c).integrable
    change (∫ x, Real.fourierChar (-⟪x, ξ⟫) •
        (∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ)) x) =
      ∑ c ∈ s, ∫ x, Real.fourierChar (-⟪x, ξ⟫) • (g c : EuclideanSpace ℝ (Fin n) → ℂ) x
    have hsmul : (fun x ↦ Real.fourierChar (-⟪x, ξ⟫) •
          (∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ)) x) =
        fun x ↦ ∑ c ∈ s, Real.fourierChar (-⟪x, ξ⟫) •
          (g c : EuclideanSpace ℝ (Fin n) → ℂ) x := by
      ext x; simp [Finset.smul_sum]
    rw [hsmul]
    refine integral_finsetSum s fun c hc ↦ ?_
    refine (hint c hc).norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ by
      rw [Circle.norm_smul])
    exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).smul (g c).continuous).aestronglyMeasurable
  rw [hF_sum] at hξ
  by_contra hnot
  apply hξ
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (hg c hc hmem)

/-- The vertical neighborhood `hypersurfaceVerticalNbhd φ δ Ω` is closed whenever `φ` is continuous
and `Ω` is closed. -/
lemma isClosed_hypersurfaceVerticalNbhd {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hφ : Continuous φ) (hΩ : IsClosed Ω) :
    IsClosed (hypersurfaceVerticalNbhd φ δ Ω) := by
  have heq : hypersurfaceVerticalNbhd φ δ Ω =
      (hypersurfaceHorizProj ⁻¹' Ω) ∩
        {ξ | |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ δ} := rfl
  rw [heq]
  have hproj : Continuous (hypersurfaceHorizProj (m := m)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
  refine (hΩ.preimage hproj).inter ?_
  refine isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 _ (Fin.last m)).sub (hφ.comp hproj)).abs

/-- Convexity `L^p` triangle bound `∫⁻ ‖∑ c ∈ s, g c x‖ₑ ^ p ≤ (#s)^(p - 1) * ∑ c ∈ s,
∫⁻ ‖g c x‖ₑ ^ p` for `1 ≤ p` and a finite family of Schwartz functions `g`. -/
lemma ennreal_lintegral_sum_rpow_le {ι : Type*} {n : ℕ} (s : Finset ι) {p : ℝ}
    (hp : 1 ≤ p) (g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫⁻ x, ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p ≤
      ENNReal.ofReal ((s.card : ℝ) ^ (p - 1)) *
        ∑ c ∈ s, ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p := by
  have hp_pos : 0 < p := by linarith
  have hpt : ∀ x, ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p ≤
      (s.card : ℝ≥0∞) ^ (p - 1) * ∑ c ∈ s, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p := by
    intro x
    calc ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p
        ≤ (∑ c ∈ s, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow (eNorm_sum_le s fun c ↦ (g c : EuclideanSpace ℝ (Fin n) → ℂ) x)
            hp_pos.le
      _ ≤ (s.card : ℝ≥0∞) ^ (p - 1) *
            ∑ c ∈ s, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p :=
          ennreal_sum_rpow_le_card_mul_sum_rpow s hp _
  calc ∫⁻ x, ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p
      ≤ ∫⁻ x, (s.card : ℝ≥0∞) ^ (p - 1) *
          ∑ c ∈ s, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p := lintegral_mono hpt
    _ = (s.card : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ x, ∑ c ∈ s, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p :=
        lintegral_const_mul _ (Finset.measurable_sum s fun c _ ↦
          (g c).continuous.eNorm.measurable.pow_const p)
    _ = ENNReal.ofReal ((s.card : ℝ) ^ (p - 1)) *
          ∑ c ∈ s, ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p := by
        rw [lintegral_finsetSum s fun c _ ↦ (g c).continuous.eNorm.measurable.pow_const p]
        congr 1
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith)]

private lemma gridCenter_injective {d M : ℕ} (hM : 0 < M) :
    Function.Injective (gridCenter d M) := by
  intro a b hab
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hab
  simp only [gridCenter_apply] at hi
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h1 : ((a i : ℝ) + 1 / 2) / (M : ℝ) = ((b i : ℝ) + 1 / 2) / (M : ℝ) := by linarith
  have h2 : (a i : ℝ) + 1 / 2 = (b i : ℝ) + 1 / 2 := (div_left_inj₀ hMr).mp h1
  have h3 : (a i : ℝ) = (b i : ℝ) := by linarith
  exact_mod_cast h3

private lemma isQuadPacking_gridCenter_image {d M : ℕ} (hM : 0 < M)
    (cells : Finset (Fin d → Fin (2 * M))) :
    IsQuadPacking d ((M : ℝ)⁻¹) (cells.image (gridCenter d M)) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨inv_pos.mpr hMr, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
    exact gridCenter_mem_cube4 hM a
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg (gridCenter d M) h)
    have hex : ∃ i : Fin d, a i ≠ b i := by
      by_contra hall
      apply hab
      funext i
      by_contra hne_i
      exact hall ⟨i, hne_i⟩
    rcases hex with ⟨i, hi⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [interior_hypersurfaceCube_eq] at hx₁ hx₂
    have h1 := hx₁ i
    have h2 := hx₂ i
    have hdist : (M : ℝ)⁻¹ ≤ |gridCenter d M a i - gridCenter d M b i| := by
      simp only [gridCenter_apply]
      have hdiff : -1 + ((a i : ℝ) + 1 / 2) / (M : ℝ) - (-1 + ((b i : ℝ) + 1 / 2) / (M : ℝ)) =
          ((a i : ℝ) - (b i : ℝ)) / (M : ℝ) := by ring
      rw [hdiff, abs_div, abs_of_pos hMr, inv_eq_one_div, div_le_div_iff_of_pos_right hMr]
      have hne_val : (a i).val ≠ (b i).val := fun h ↦ hi (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hle : ((a i).val : ℝ) + 1 ≤ ((b i).val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : ((b i).val : ℝ) + 1 ≤ ((a i).val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have htri : |gridCenter d M a i - gridCenter d M b i| ≤
        |x i - gridCenter d M a i| + |x i - gridCenter d M b i| := by
      have heq : gridCenter d M a i - gridCenter d M b i =
          -(x i - gridCenter d M a i) + (x i - gridCenter d M b i) := by ring
      rw [heq]
      have h3 := abs_add_le (-(x i - gridCenter d M a i)) (x i - gridCenter d M b i)
      rwa [abs_neg] at h3
    linarith

/-- Bounded-overlap reduction to `ModelQuadDecouplingDim d`: any family of Schwartz pieces
centered at `y τ ∈ [-1, 1]^d` whose level-`M'` grid cells each receive at most `B` indices obeys
the dimension-`d` decoupling estimate with constant multiplied by `B`. -/
theorem modelQuad_decoupling_of_bounded_overlap {d : ℕ}
    (hdim : ModelQuadDecouplingDim d) {ε p B_h B_v : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    (hp_le : p ≤ 2 * ((d : ℝ) + 2) / (d : ℝ)) (hBh : 1 ≤ B_h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (s' M' B : ℕ) (hM' : 0 < M'), 1 ≤ B →
      ∀ (s₀ : Finset ι) (y : ι → EuclideanSpace ℝ (Fin d))
      (g : ι → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)),
      (∀ τ ∈ s₀, y τ ∈ unitFreqCube d) →
      (∀ a : Fin d → Fin (2 * M'),
        (s₀.filter fun τ ↦ gridIdx d M' hM' (y τ) = a).card ≤ B) →
      (∀ τ ∈ s₀, tsupport (𝓕 (g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelQuadPhase d s') (B_v * ((M' : ℝ)⁻¹) ^ 2)
          (unitFreqCube d ∩ hypersurfaceCube (y τ) (B_h * (M' : ℝ)⁻¹))) →
      (∫⁻ x, ‖∑ τ ∈ s₀, (g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (C * (B : ℝ) * (M' : ℝ) ^ ε *
          (M' : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p))) *
          (∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hA' : 1 ≤ max (B_h + 1) B_v := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hdim (ε / 2) p (max (B_h + 1) B_v) (by positivity) hp hp_le hA'
  refine ⟨C₀, hC₀_pos, fun {ι} s' M' B hM' hB s₀ y g hy hov hsupp ↦ ?_⟩
  have hMr_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  have hMr_ge1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'
  have hBr_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set A' : ℝ := max (B_h + 1) B_v
  set δ' : ℝ := ((M' : ℝ)⁻¹) ^ 2
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_le1 : δ' ≤ 1 := by
    have hinv : (M' : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hMr_ge1
    nlinarith [inv_nonneg.mpr hMr_pos.le]
  have hsqrt_δ' : Real.sqrt δ' = (M' : ℝ)⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hMr_pos.le)
  let φ : ι → EuclideanSpace ℝ (Fin d) := fun τ ↦ gridCenter d M' (gridIdx d M' hM' (y τ))
  let cells : Finset (Fin d → Fin (2 * M')) := s₀.image (fun τ ↦ gridIdx d M' hM' (y τ))
  let 𝓢' : Finset (EuclideanSpace ℝ (Fin d)) := cells.image (gridCenter d M')
  have h𝓢'_eq : 𝓢' = s₀.image φ := by
    ext c; simp [𝓢', cells, φ]
  have hpack' : IsQuadPacking d (Real.sqrt δ') 𝓢' := by
    rw [hsqrt_δ']; exact isQuadPacking_gridCenter_image hM' cells
  let H : EuclideanSpace ℝ (Fin d) → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    fun c ↦ ∑ τ ∈ s₀.filter (fun τ ↦ φ τ = c), g τ
  have hH_supp : IsQuadSupported d s' δ' A' 𝓢' H := by
    intro c hc
    have hcl : IsClosed (hypersurfaceVerticalNbhd (modelQuadPhase d s') (A' * δ')
        (unitFreqCube d ∩ hypersurfaceCube c (A' * Real.sqrt δ'))) := by
      refine isClosed_hypersurfaceVerticalNbhd ?_ ?_
      · refine Continuous.mul continuous_const (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
        exact continuous_const.mul ((PiLp.continuous_apply 2 _ i).pow 2)
      · exact (isClosed_unitFreqCube d).inter
          (isClosed_hypersurfaceCube c (A' * Real.sqrt δ'))
    refine hpTsupport_fourierSumSubset _ g hcl fun τ hτ ↦ ?_
    rcases Finset.mem_filter.mp hτ with ⟨hτ_s₀, hφ_eq⟩
    refine (hsupp τ hτ_s₀).trans fun ξ hξ ↦ ⟨⟨hξ.1.1, ?_⟩, ?_⟩
    · intro i
      have hxc := hξ.1.2 i
      have hyc : y τ ∈ hypersurfaceCube c (M' : ℝ)⁻¹ := by
        rw [← hφ_eq]; exact mem_gridCube_gridIdx hM' (hy τ hτ_s₀)
      have hyci := hyc i
      have htri : |hypersurfaceHorizProj ξ i - c i| ≤
          |hypersurfaceHorizProj ξ i - y τ i| + |y τ i - c i| := by
        have heq : hypersurfaceHorizProj ξ i - c i =
            (hypersurfaceHorizProj ξ i - y τ i) + (y τ i - c i) := by ring
        rw [heq]; exact abs_add_le _ _
      have hBh_le : B_h + 1 ≤ A' := le_max_left _ _
      rw [hsqrt_δ']
      nlinarith [inv_pos.mpr hMr_pos]
    · have hBv_le : B_v ≤ A' := le_max_right _ _
      calc |ξ (Fin.last d) - modelQuadPhase d s' (hypersurfaceHorizProj ξ)|
          ≤ B_v * δ' := hξ.2
        _ ≤ A' * δ' := mul_le_mul_of_nonneg_right hBv_le hδ'_pos.le
  have hdec := hC₀ s' δ' hδ'_pos hδ'_le1 𝓢' hpack' H hH_supp
  have hsum_eq : ∀ x, (∑ c ∈ 𝓢', (H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x) =
      ∑ τ ∈ s₀, (g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x := fun x ↦ by
    have hH_app : ∀ c, (H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x =
        ∑ τ ∈ s₀.filter (fun τ ↦ φ τ = c), (g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x :=
      fun c ↦ by simp [H]
    simp_rw [hH_app, h𝓢'_eq]
    exact Finset.sum_fiberwise_of_maps_to (fun _ hτ ↦ Finset.mem_image_of_mem φ hτ) _
  have hbucket_card : ∀ c ∈ 𝓢', (s₀.filter fun τ ↦ φ τ = c).card ≤ B := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
    have hfilt : (s₀.filter fun τ ↦ φ τ = gridCenter d M' a) =
        (s₀.filter fun τ ↦ gridIdx d M' hM' (y τ) = a) := by
      ext τ; simp only [Finset.mem_filter, φ]
      exact and_congr_right fun _ ↦ (gridCenter_injective hM').eq_iff
    rw [hfilt]; exact hov a
  have hrhs_le : (∑ c ∈ 𝓢', ∫⁻ x, ‖(H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (B : ℝ) *
        (∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    have h1 : ∑ c ∈ 𝓢', ∫⁻ x, ‖(H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal ((B : ℝ) ^ (p - 1)) *
          ∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p := by
      calc ∑ c ∈ 𝓢', ∫⁻ x, ‖(H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p
          ≤ ∑ c ∈ 𝓢', ENNReal.ofReal (((s₀.filter fun τ ↦ φ τ = c).card : ℝ) ^ (p - 1)) *
              ∑ τ ∈ s₀.filter (fun τ ↦ φ τ = c),
                ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hHeq : ∀ x, (H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x =
                ∑ τ ∈ s₀.filter (fun τ ↦ φ τ = c),
                  (g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x := fun x ↦ by simp [H]
            simp_rw [hHeq]
            exact ennreal_lintegral_sum_rpow_le _ (by linarith) g
        _ ≤ ∑ c ∈ 𝓢', ENNReal.ofReal ((B : ℝ) ^ (p - 1)) *
              ∑ τ ∈ s₀.filter (fun τ ↦ φ τ = c),
                ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p := by
            refine Finset.sum_le_sum fun c hc ↦ mul_le_mul_left ?_ _
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Nat.cast_nonneg _)
              (by exact_mod_cast hbucket_card c hc) (by linarith))
        _ = ENNReal.ofReal ((B : ℝ) ^ (p - 1)) *
              ∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p := by
            rw [← Finset.mul_sum, h𝓢'_eq]
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (fun _ hτ ↦ Finset.mem_image_of_mem φ hτ) _
    calc (∑ c ∈ 𝓢', ∫⁻ x, ‖(H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal ((B : ℝ) ^ (p - 1)) *
            ∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = ENNReal.ofReal ((B : ℝ) ^ ((p - 1) * (1 / p))) *
            (∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity)]
      _ ≤ ENNReal.ofReal (B : ℝ) *
            (∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hexp : (p - 1) * (1 / p) ≤ 1 := by
            rw [mul_one_div, div_le_one hp_pos]; linarith
          calc (B : ℝ) ^ ((p - 1) * (1 / p)) ≤ (B : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hBr_ge1 hexp
            _ = (B : ℝ) := Real.rpow_one _
  have hpow_eq : δ' ^ (-(ε / 2)) * δ' ^ (-((d : ℝ) / 2 * (1 / 2 - 1 / p))) =
      (M' : ℝ) ^ ε * (M' : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p)) := by
    have hδ'_eq : δ' = (M' : ℝ) ^ (-2 : ℝ) := by
      dsimp [δ']
      rw [inv_pow, ← Real.rpow_natCast (M' : ℝ) 2, ← Real.rpow_neg hMr_pos.le]
      norm_num
    rw [hδ'_eq, ← Real.rpow_mul hMr_pos.le, ← Real.rpow_mul hMr_pos.le]
    congr 1 <;> [congr 1; congr 1] <;> ring
  calc (∫⁻ x, ‖∑ τ ∈ s₀, (g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
      = (∫⁻ x, ‖∑ c ∈ 𝓢', (H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
        congr 1; exact lintegral_congr fun x ↦ by rw [hsum_eq x]
    _ ≤ ENNReal.ofReal (C₀ * δ' ^ (-(ε / 2)) * δ' ^ (-((d : ℝ) / 2 * (1 / 2 - 1 / p)))) *
          (∑ c ∈ 𝓢', ∫⁻ x, ‖(H c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := hdec
    _ ≤ ENNReal.ofReal (C₀ * δ' ^ (-(ε / 2)) * δ' ^ (-((d : ℝ) / 2 * (1 / 2 - 1 / p)))) *
          (ENNReal.ofReal (B : ℝ) *
            (∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :=
        mul_le_mul_right hrhs_le _
    _ = ENNReal.ofReal (C₀ * (B : ℝ) * (M' : ℝ) ^ ε * (M' : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p))) *
          (∑ τ ∈ s₀, ∫⁻ x, ‖(g τ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        calc C₀ * δ' ^ (-(ε / 2)) * δ' ^ (-((d : ℝ) / 2 * (1 / 2 - 1 / p))) * (B : ℝ)
            = C₀ * (B : ℝ) * (δ' ^ (-(ε / 2)) * δ' ^ (-((d : ℝ) / 2 * (1 / 2 - 1 / p)))) := by ring
          _ = C₀ * (B : ℝ) * ((M' : ℝ) ^ ε * (M' : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p))) := by
              rw [hpow_eq]
          _ = C₀ * (B : ℝ) * (M' : ℝ) ^ ε * (M' : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p)) := by ring

/-- Affine-frequency coordinate slicing: combines `decoupling_schwartzFreqAffine_iff` with
`eLpNorm_sum_prod_lift` to reduce `ℓ^p(L^p)` decoupling in `ℝ^n` (where `k + l = n`) to `ℝ^k`. -/
theorem decoupling_slice_affine {ι : Type*} {k l n : ℕ} (hd : k + l = n)
    (A : EuclideanSpace ℝ (Fin (k + l)) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) {p C : ℝ} (hp : 0 < p)
    (s : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (S : ι → Set (EuclideanSpace ℝ (Fin k))) (hS : ∀ c ∈ s, IsClosed (S c))
    (hsupp : ∀ c ∈ s, ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin n) → ℂ)),
      ∃ z ∈ S c, ∃ w : EuclideanSpace ℝ (Fin l),
        A ((euclidSplitCLE k l).symm (z, w)) + b = ξ)
    (hdec : ∀ g : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (∀ c ∈ s, tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ S c) →
      (∫⁻ x, ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin k) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C *
          (∑ c ∈ s, ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin k) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :
    (∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal C *
        (∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin n) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  subst hd
  let h : ι → 𝓢(EuclideanSpace ℝ (Fin (k + l)), ℂ) :=
    fun c ↦ schwartzFreqAffine A.symm (-(A.symm b)) (f c)
  have hh_inv : ∀ c, schwartzFreqAffine A b (h c) = f c := fun c ↦ by
    ext x
    rw [schwartzFreqAffine_apply, schwartzFreqAffine_apply]
    have hadj : cleAdjoint A.symm (cleAdjoint A x) = x := by
      rw [← cleAdjoint_symm]; exact (cleAdjoint A).symm_apply_apply x
    rw [hadj, smul_smul]
    have hph : ⟪x, b⟫ + ⟪cleAdjoint A x, -(A.symm b)⟫ = 0 := by
      rw [inner_neg_right, cleAdjoint_inner_left, A.apply_symm_apply]; ring
    have he1 : 𝐞 ⟪x, b⟫ * 𝐞 ⟪cleAdjoint A x, -(A.symm b)⟫ = 1 := by
      rw [← AddChar.map_add_eq_mul, hph, AddChar.map_zero_eq_one]
    rw [he1, one_smul]
  have hh_supp : ∀ c ∈ s, tsupport (𝓕 (h c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) ⊆
      (euclidSplitCLE k l).symm '' (S c ×ˢ Set.univ) := by
    intro c hc ζ hζ
    rw [tsupport_fourier_schwartzFreqAffine] at hζ
    rcases hζ with ⟨ξ, hξ, rfl⟩
    rcases hsupp c hc ξ hξ with ⟨z, hz, w, hAw⟩
    refine ⟨(z, w), ⟨hz, trivial⟩, ?_⟩
    have h1 : A.symm ξ + -(A.symm b) = A.symm (ξ - b) := by rw [map_sub]; abel
    dsimp only
    rw [h1, ← hAw, add_sub_cancel_right, A.symm_apply_apply]
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hslice : ∀ y : EuclideanSpace ℝ (Fin l),
      eLpNorm (∑ c ∈ s, (schwartzSlice (h c) y : EuclideanSpace ℝ (Fin k) → ℂ)) q volume ≤
        ENNReal.ofReal C *
          (∑ c ∈ s, eLpNorm (schwartzSlice (h c) y : EuclideanSpace ℝ (Fin k) → ℂ) q volume ^ p) ^
            (1 / p) := fun y ↦ by
    have hcont : Continuous (∑ c ∈ s, (schwartzSlice (h c) y : EuclideanSpace ℝ (Fin k) → ℂ)) := by
      have heq : (∑ c ∈ s, (schwartzSlice (h c) y : _ → ℂ)) =
          fun x ↦ ∑ c ∈ s, (schwartzSlice (h c) y : _ → ℂ) x := by ext x; simp
      rw [heq]; exact continuous_finsetSum s fun c _ ↦ (schwartzSlice (h c) y).continuous
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hcont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    have hlhs : (∫⁻ x, ‖(∑ c ∈ s, (schwartzSlice (h c) y : _ → ℂ)) x‖ₑ ^ p) ^ (1 / p) =
        (∫⁻ x, ‖∑ c ∈ s, (schwartzSlice (h c) y : _ → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
      congr 1; exact lintegral_congr fun x ↦ by simp
    have hrhs : ∑ c ∈ s, eLpNorm (schwartzSlice (h c) y : _ → ℂ) q volume ^ p =
        ∑ c ∈ s, ∫⁻ x, ‖(schwartzSlice (h c) y : _ → ℂ) x‖ₑ ^ p := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
          (schwartzSlice (h c) y).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        ENNReal.rpow_one]
    rw [hlhs, hrhs]
    exact hdec (fun c ↦ schwartzSlice (h c) y) fun c hc ↦
      tsupport_fourier_schwartzSlice_subset (h c) y (hS c hc) (hh_supp c hc)
  have hlift := eLpNorm_sum_prod_lift hp s h hslice
  have haff := (decoupling_schwartzFreqAffine_iff A b q hp (ENNReal.ofReal C) s h).mpr hlift
  simp_rw [hh_inv] at haff
  have hcont_f : Continuous (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin (k + l)) → ℂ)) := by
    have heq : (∑ c ∈ s, (f c : _ → ℂ)) = fun x ↦ ∑ c ∈ s, (f c : _ → ℂ) x := by ext x; simp
    rw [heq]; exact continuous_finsetSum s fun c _ ↦ (f c).continuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hcont_f.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at haff
  have hlhs : (∫⁻ x, ‖(∑ c ∈ s, (f c : _ → ℂ)) x‖ₑ ^ p) ^ (1 / p) =
      (∫⁻ x, ‖∑ c ∈ s, (f c : _ → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    congr 1; exact lintegral_congr fun x ↦ by simp
  have hrhs : ∑ c ∈ s, eLpNorm (f c : _ → ℂ) q volume ^ p =
      ∑ c ∈ s, ∫⁻ x, ‖(f c : _ → ℂ) x‖ₑ ^ p := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (f c).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rwa [hlhs, hrhs] at haff

/-- Exact orthonormal diagonalization of `modelQuadInvolution m s` restricted to any invariant
subspace `W ⊆ ℝ^m` of dimension `d`: yields a signature `s' ≤ d` and a linear isometry
`e : ℝ^d →ₗᵢ ℝ^m` with range `W` intertwining `modelQuadInvolution d s'` with
`modelQuadInvolution m s`. -/
theorem involution_orthonormal_diag {m s d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (hW_inv : ∀ x ∈ W, modelQuadInvolution m s x ∈ W)
    (hd : Module.finrank ℝ W = d) :
    ∃ (s' : ℕ) (e : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)),
      s' ≤ d ∧
      LinearMap.range e.toLinearMap = W ∧
      (∀ z, modelQuadInvolution m s (e z) = e (modelQuadInvolution d s' z)) ∧
      (∀ z, modelQuadPhase m s (e z) = modelQuadPhase d s' z) := by
  let J := modelQuadInvolution m s
  let Wpos : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    W ⊓ LinearMap.ker (J.toLinearMap - LinearMap.id)
  let Wneg : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    W ⊓ LinearMap.ker (J.toLinearMap + LinearMap.id)
  have hmem_pos : ∀ x, x ∈ Wpos ↔ x ∈ W ∧ J x = x := fun x ↦ by
    simp only [Wpos, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    rfl
  have hmem_neg : ∀ x, x ∈ Wneg ↔ x ∈ W ∧ J x = -x := fun x ↦ by
    simp only [Wneg, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg]
    rfl
  have hsup : Wpos ⊔ Wneg = W := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
    have hxp : (1 / 2 : ℝ) • (x + J x) ∈ Wpos := by
      rw [hmem_pos]
      refine ⟨W.smul_mem _ (W.add_mem hx (hW_inv x hx)), ?_⟩
      rw [map_smul, map_add, modelQuadInvolution_involutive m s x, add_comm]
    have hxn : (1 / 2 : ℝ) • (x - J x) ∈ Wneg := by
      rw [hmem_neg]
      refine ⟨W.smul_mem _ (W.sub_mem hx (hW_inv x hx)), ?_⟩
      rw [map_smul, map_sub, modelQuadInvolution_involutive m s x, ← smul_neg, neg_sub]
    have hsum : (1 / 2 : ℝ) • (x + J x) + (1 / 2 : ℝ) • (x - J x) = x := by
      rw [← smul_add, show (x + J x) + (x - J x) = (2 : ℝ) • x by
        rw [two_smul]; abel, smul_smul]; norm_num
    rw [← hsum]
    exact Submodule.add_mem_sup hxp hxn
  have hinf : Wpos ⊓ Wneg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 := (hmem_pos x).mp hx.1
    have h2 := (hmem_neg x).mp hx.2
    have h3 : x + x = 0 := by
      calc x + x = J x + x := by rw [h1.2]
        _ = -x + x := by rw [h2.2]
        _ = 0 := neg_add_cancel x
    have h4 : (2 : ℝ) • x = 0 := by rw [two_smul]; exact h3
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have horth : ∀ x ∈ Wpos, ∀ y ∈ Wneg, ⟪x, y⟫ = 0 := by
    intro x hx y hy
    have h1 : ⟪x, y⟫ = -⟪x, y⟫ := calc
      ⟪x, y⟫ = ⟪J x, y⟫ := by rw [((hmem_pos x).mp hx).2]
        _ = ⟪x, J y⟫ := modelQuadInvolution_selfAdj m s x y
        _ = ⟪x, -y⟫ := by rw [((hmem_neg y).mp hy).2]
        _ = -⟪x, y⟫ := inner_neg_right x y
    linarith
  have hdim_sum : Module.finrank ℝ Wpos + Module.finrank ℝ Wneg = d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wpos Wneg
    rw [hsup, hinf, finrank_bot, add_zero, hd] at h1
    exact h1.symm
  set s' : ℕ := Module.finrank ℝ Wpos
  let bpos : OrthonormalBasis (Fin s') ℝ Wpos := stdOrthonormalBasis ℝ Wpos
  let bneg : OrthonormalBasis (Fin (Module.finrank ℝ Wneg)) ℝ Wneg := stdOrthonormalBasis ℝ Wneg
  let v : Fin d → EuclideanSpace ℝ (Fin m) := fun i ↦
    if h : i.val < s' then (bpos ⟨i.val, h⟩).val else (bneg ⟨i.val - s', by omega⟩).val
  have hv_mem : ∀ i, v i ∈ W := fun i ↦ by
    dsimp [v]
    split_ifs with h
    · exact ((hmem_pos _).mp (bpos ⟨i.val, h⟩).property).1
    · exact ((hmem_neg _).mp (bneg ⟨i.val - s', by omega⟩).property).1
  have hv_J : ∀ i, J (v i) = modelQuadSign d s' i • v i := fun i ↦ by
    dsimp [v]
    rw [modelQuadSign_def]
    split_ifs with h
    · rw [one_smul]; exact ((hmem_pos _).mp (bpos ⟨i.val, h⟩).property).2
    · rw [neg_one_smul]; exact ((hmem_neg _).mp (bneg ⟨i.val - s', by omega⟩).property).2
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [v]
    by_cases hi : i.val < s' <;> by_cases hj : j.val < s' <;> simp only [hi, hj, ↓reduceDIte]
    · have h1 := (orthonormal_iff_ite.mp bpos.orthonormal) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      have hiff : (⟨i.val, hi⟩ : Fin s') = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hiff] using h1
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hne, ↓reduceIte]
      exact horth _ (bpos ⟨i.val, hi⟩).property _ (bneg ⟨j.val - s', by omega⟩).property
    · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      rw [real_inner_comm]
      exact horth _ (bpos ⟨j.val, hj⟩).property _ (bneg ⟨i.val - s', by omega⟩).property
    · have h1 := (orthonormal_iff_ite.mp bneg.orthonormal)
        ⟨i.val - s', by omega⟩ ⟨j.val - s', by omega⟩
      have hiff : (⟨i.val - s', by omega⟩ : Fin (Module.finrank ℝ Wneg)) =
          ⟨j.val - s', by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simpa [hiff] using h1
  let eMap : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun z ↦ ∑ i : Fin d, z i • v i
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.smul_sum, smul_smul] }
  have he_norm : ∀ z, ‖eMap z‖ = ‖z‖ := fun z ↦ by
    have hsq : ‖eMap z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      simp only [eMap, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · have h1 := (orthonormal_iff_ite.mp hv_orth) i i
        simp only [↓reduceIte] at h1
        rw [h1, mul_one, Real.norm_eq_abs, sq_abs, sq]
      · intro j _ hji
        have h0 := (orthonormal_iff_ite.mp hv_orth) j i
        simp only [hji, ↓reduceIte] at h0
        rw [h0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    nlinarith [norm_nonneg (eMap z), norm_nonneg z]
  let e : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := ⟨eMap, he_norm⟩
  have hrange : LinearMap.range e.toLinearMap = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      change ∑ i : Fin d, z i • v i ∈ W
      exact W.sum_mem fun i _ ↦ W.smul_mem _ (hv_mem i)
    · rw [LinearMap.finrank_range_of_inj e.injective, finrank_euclideanSpace_fin, hd]
  have he_J : ∀ z, J (e z) = e (modelQuadInvolution d s' z) := fun z ↦ by
    change J (∑ i : Fin d, z i • v i) = ∑ i : Fin d, (modelQuadSign d s' i * z i) • v i
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hv_J i, smul_smul, mul_comm]
  refine ⟨s', e, by omega, hrange, he_J, fun z ↦ ?_⟩
  rw [modelQuadPhase_eq_half_inner, modelQuadPhase_eq_half_inner, he_J z, e.inner_map_map]

end HyperplaneDecoupling

end MeasureTheory

