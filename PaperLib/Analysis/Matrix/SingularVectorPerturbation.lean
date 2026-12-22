module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Perturbation Bounds for Simple Singular Vectors

This module develops perturbation theory for individual simple right singular vectors of finite
real matrices `A : Matrix (Fin m) (Fin n) ℝ`, building on `Matrix.spectralNorm`,
`Matrix.singularValue`, Weyl's singular value perturbation inequality
`Matrix.abs_singularValue_sub_le`, `Matrix.FullSVD`, and `TauCeti`'s singular system API (with
`InnerProductGeometry.norm_sub_le_sqrt_two_mul_sin_angle` in `namespace InnerProductGeometry` and
the matrix perturbation bounds in `namespace Matrix`).

## Main declarations

* `Matrix.singularValueGap`, `Matrix.singularValueGap_def`, `Matrix.singularValueGap_nonneg`,
  `Matrix.singularValueGap_le`, `Matrix.le_singularValueGap_iff`,
  `Matrix.singularValueGap_pos_iff`, `Matrix.singularValueGap_eq_zero_iff`: the singular value gap
  `min_{j ≠ i} |σ_i(A) - σ_j(A)|` for a matrix with `Nontrivial (Fin n)`.
* `Matrix.singularValueGap_eq_sub_of_val_eq_zero`, `Matrix.singularValueGap_eq_min_of_interior`,
  `Matrix.singularValueGap_eq_sub_of_val_eq_last`: adjacent-difference formulas for the singular
  value gap at the leading, interior, and trailing indices using monotonicity of `A.singularValue`.
* `Matrix.sin_angle_rightSingularVector_le`,
  `Matrix.sin_angle_rightSingularVector_le_of_singularValueGap`: sharp `√2`-factor `sin θ` bound
  `Real.sin (InnerProductGeometry.angle w_i w_bar_i) ≤ √2 * ‖Ahat - A‖ / (γ - ‖Ahat - A‖)` for a
  simple right singular vector under a perturbation with `spectralNorm (Ahat - A) < γ`.
* `InnerProductGeometry.norm_sub_le_sqrt_two_mul_sin_angle`,
  `Matrix.norm_sub_rightSingularVector_le`, `Matrix.exists_sign_norm_sub_rightSingularVector_le`:
  conversion from `sin θ` to Euclidean vector distance
  `‖w_i - w_bar_i‖ ≤ 2 * ‖Ahat - A‖ / (γ - ‖Ahat - A‖)` for aligned or optimally signed unit
  singular vectors.
* `Matrix.FullSVD.IsFullSVD.norm_col_V`,
  `Matrix.FullSVD.IsFullSVD.transpose_mul_self_toEuclideanLin_col_V`,
  `Matrix.FullSVD.IsFullSVD.sin_angle_col_V_le`,
  `Matrix.FullSVD.IsFullSVD.norm_sub_col_V_le`,
  `Matrix.FullSVD.IsFullSVD.exists_sign_norm_sub_col_V_le`: `FullSVD` right singular column
  corollaries.
* `Matrix.singularValueGap_pos_and_zero_fin_three`,
  `Matrix.exists_sin_angle_rightSingularVector_gt_div_fin_three`: `Fin 3` non-vacuity and
  factor-`1` counterexample witness showing that the `√2` constant cannot be improved to `1`.

## References

* Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*,
  arXiv:2303.06943 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

private lemma sin_angle_sq_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.sin (InnerProductGeometry.angle x y) ^ 2 = 1 - ⟪x, y⟫_ℝ ^ 2 := by
  rw [Real.sin_sq, InnerProductGeometry.cos_angle, hx, hy, mul_one, div_one]

namespace InnerProductGeometry

/-- **Unit-vector chord-to-sine bound**: for any two unit vectors `x, y` in a real inner product
space with nonnegative inner product `0 ≤ ⟪x, y⟫_ℝ`,
`‖x - y‖ ≤ Real.sqrt 2 * Real.sin (InnerProductGeometry.angle x y)`. -/
theorem norm_sub_le_sqrt_two_mul_sin_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hinner : 0 ≤ ⟪x, y⟫_ℝ) :
    ‖x - y‖ ≤ Real.sqrt 2 * Real.sin (InnerProductGeometry.angle x y) := by
  have hcs : ⟪x, y⟫_ℝ ≤ 1 := by
    have h := real_inner_le_norm x y
    rwa [hx, hy, mul_one] at h
  have hnorm_sq : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  have hrhs_sq : (Real.sqrt 2 * Real.sin (InnerProductGeometry.angle x y)) ^ 2 =
      2 * (1 - ⟪x, y⟫_ℝ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sin_angle_sq_of_unit hx hy]
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt 2 * Real.sin (InnerProductGeometry.angle x y)) ^ 2 := by
    rw [hnorm_sq, hrhs_sq]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (InnerProductGeometry.sin_angle_nonneg x y))).1 hsq

end InnerProductGeometry

namespace Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext k
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp M N) k).symm

private lemma adjoint_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.adjoint M.toEuclideanLin = Mᵀ.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← adjoint_toEuclideanLin, LinearMap.adjoint_inner_right]

end PrivateHelpers

/-! ### 1. Singular Value Gap -/

section SingularValueGap

variable {m n : ℕ} [Nontrivial (Fin n)]

/-- The singular value gap `\min_{j \ne i} |\sigma_i(A) - \sigma_j(A)|` separating the `i`-th
singular value of `A : Matrix (Fin m) (Fin n) ℝ` from all other singular values indexed by
`Fin n`. -/
noncomputable def singularValueGap (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (Finset.univ.erase i).inf'
    (let ⟨j, hj⟩ := exists_ne i; ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
    fun j ↦ |A.singularValue i - A.singularValue j|

/-- Definitional expansion of `Matrix.singularValueGap`. -/
theorem singularValueGap_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    A.singularValueGap i =
      (Finset.univ.erase i).inf'
        (let ⟨j, hj⟩ := exists_ne i; ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
        fun j ↦ |A.singularValue i - A.singularValue j| :=
  rfl

/-- The singular value gap is nonnegative. -/
theorem singularValueGap_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    0 ≤ A.singularValueGap i :=
  Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _

/-- The singular value gap `A.singularValueGap i` is at most
`|A.singularValue i - A.singularValue j|` for every `j ≠ i`. -/
theorem singularValueGap_le (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) {j : Fin n} (hj : j ≠ i) :
    A.singularValueGap i ≤ |A.singularValue i - A.singularValue j| :=
  Finset.inf'_le (fun k : Fin n ↦ |A.singularValue i - A.singularValue k|)
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- A real number `γ` is at most `A.singularValueGap i` if and only if
`γ ≤ |A.singularValue i - A.singularValue j|` for every `j ≠ i`. -/
theorem le_singularValueGap_iff (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (γ : ℝ) :
    γ ≤ A.singularValueGap i ↔
      ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j| := by
  rw [singularValueGap_def, Finset.le_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- The singular value gap `A.singularValueGap i` is strictly positive if and only if
`A.singularValue i` is simple among indices in `Fin n`. -/
theorem singularValueGap_pos_iff (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    0 < A.singularValueGap i ↔ ∀ j : Fin n, j ≠ i → A.singularValue i ≠ A.singularValue j := by
  rw [singularValueGap_def, Finset.lt_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, abs_pos, sub_ne_zero]

/-- The singular value gap `A.singularValueGap i` vanishes if and only if `A.singularValue i`
coincides with `A.singularValue j` for some `j ≠ i`. -/
theorem singularValueGap_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    A.singularValueGap i = 0 ↔ ∃ j : Fin n, j ≠ i ∧ A.singularValue i = A.singularValue j := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact (ne_of_gt ((A.singularValueGap_pos_iff i).2 hne)) h0
  · rintro ⟨j, hj, hEq⟩
    exact le_antisymm ((A.singularValueGap_le i hj).trans (by rw [hEq, sub_self, abs_zero]))
      (A.singularValueGap_nonneg i)

/-- At the leading index `(i : ℕ) = 0` (with `1 < n` from `[Nontrivial (Fin n)]`), the singular
value gap equals `A.singularValue 0 - A.singularValue 1`. -/
theorem singularValueGap_eq_sub_of_val_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin n}
    (hi : (i : ℕ) = 0) :
    A.singularValueGap i = A.singularValue 0 - A.singularValue 1 := by
  have hn : 1 < n := by simpa only [Fintype.card_fin] using Fintype.one_lt_card (α := Fin n)
  have hanti := A.singularValue_antitone
  refine le_antisymm ?_ ?_
  · have h1 : (⟨1, hn⟩ : Fin n) ≠ i := fun h ↦ by
      have hv : 1 = (i : ℕ) := congrArg Fin.val h
      omega
    have hle : A.singularValueGap i ≤ |A.singularValue i - A.singularValue 1| :=
      A.singularValueGap_le i (j := ⟨1, hn⟩) h1
    rw [hi, abs_of_nonneg (sub_nonneg.mpr (hanti (by omega)))] at hle
    exact hle
  · rw [le_singularValueGap_iff]
    intro j hj
    have hj1 : 1 ≤ (j : ℕ) := by
      have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext (by omega))
      omega
    have h0j : A.singularValue j ≤ A.singularValue 0 := hanti (by omega)
    have h1j : A.singularValue j ≤ A.singularValue 1 := hanti hj1
    rw [hi, abs_of_nonneg (sub_nonneg.mpr h0j)]
    linarith

/-- At an interior index `0 < (i : ℕ) < n - 1`, the singular value gap equals the minimum of the
two adjacent singular value differences `σ_{i-1}(A) - σ_i(A)` and `σ_i(A) - σ_{i+1}(A)`. -/
theorem singularValueGap_eq_min_of_interior (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin n}
    (h0 : 0 < (i : ℕ)) (h1 : (i : ℕ) < n - 1) :
    A.singularValueGap i =
      min (A.singularValue ((i : ℕ) - 1) - A.singularValue i)
        (A.singularValue i - A.singularValue ((i : ℕ) + 1)) := by
  have hanti := A.singularValue_antitone
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have hne : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have hv : (i : ℕ) - 1 = (i : ℕ) := congrArg Fin.val h
        omega
      have hle : A.singularValueGap i ≤ |A.singularValue i - A.singularValue ((i : ℕ) - 1)| :=
        A.singularValueGap_le i (j := ⟨(i : ℕ) - 1, by omega⟩) hne
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti (by omega)))] at hle
      exact hle
    · have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
        have hv : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val h
        omega
      have hle : A.singularValueGap i ≤ |A.singularValue i - A.singularValue ((i : ℕ) + 1)| :=
        A.singularValueGap_le i (j := ⟨(i : ℕ) + 1, by omega⟩) hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hanti (by omega)))] at hle
      exact hle
  · rw [le_singularValueGap_iff]
    intro j hj
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hprev : A.singularValue ((i : ℕ) - 1) ≤ A.singularValue j := hanti (by omega)
      have hi_le : A.singularValue i ≤ A.singularValue j := hanti hlt.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi_le)]
      exact (min_le_left _ _).trans (by linarith)
    · have hnext : A.singularValue j ≤ A.singularValue ((i : ℕ) + 1) := hanti (by omega)
      have hj_le : A.singularValue j ≤ A.singularValue i := hanti hgt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hj_le)]
      exact (min_le_right _ _).trans (by linarith)

/-- At the trailing index `(i : ℕ) = n - 1` (with `1 < n` from `[Nontrivial (Fin n)]`), the
singular value gap equals `A.singularValue (n - 2) - A.singularValue (n - 1)`. -/
theorem singularValueGap_eq_sub_of_val_eq_last (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin n}
    (hi : (i : ℕ) = n - 1) :
    A.singularValueGap i = A.singularValue (n - 2) - A.singularValue (n - 1) := by
  have hn : 1 < n := by simpa only [Fintype.card_fin] using Fintype.one_lt_card (α := Fin n)
  have hanti := A.singularValue_antitone
  refine le_antisymm ?_ ?_
  · have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ i := fun h ↦ by
      have hv : n - 2 = (i : ℕ) := congrArg Fin.val h
      omega
    have hle : A.singularValueGap i ≤ |A.singularValue i - A.singularValue (n - 2)| :=
      A.singularValueGap_le i (j := ⟨n - 2, by omega⟩) hne
    rw [hi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti (by omega)))] at hle
    exact hle
  · rw [le_singularValueGap_iff]
    intro j hj
    have hj_le : (j : ℕ) ≤ n - 2 := by
      have hne : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext (by omega))
      omega
    have hprev : A.singularValue (n - 2) ≤ A.singularValue j := hanti hj_le
    have hi_le : A.singularValue (n - 1) ≤ A.singularValue j := hanti (by omega)
    rw [hi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi_le)]
    linarith

end SingularValueGap

/-! ### 2. Single Simple Right Singular Vector Perturbation Bounds -/

section RightSingularVectorPerturbation

/-- Expresses `sin² θ(w_i, w_bar_i)` as the off-index Parseval sum in an orthonormal right
singular eigenbasis of `Aᵀ * A` when `A.singularValue i` is simple. -/
private lemma sin_angle_sq_eq_sum_erase_of_simple {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hv_gram : ∀ j : Fin n, (Aᵀ * A).toEuclideanLin (v j) = (A.singularValue j ^ 2) • v j)
    (i : Fin n) (hsimple : ∀ j : Fin n, j ≠ i → A.singularValue j ≠ A.singularValue i)
    {w_i w_bar_i : EuclideanSpace ℝ (Fin n)}
    (hw_norm : ‖w_i‖ = 1)
    (hw_eig : (Aᵀ * A).toEuclideanLin w_i = (A.singularValue i ^ 2) • w_i)
    (hw_bar_norm : ‖w_bar_i‖ = 1) :
    Real.sin (InnerProductGeometry.angle w_i w_bar_i) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, ⟪v j, w_bar_i⟫_ℝ ^ 2 := by
  have hw_orth : ∀ j : Fin n, j ≠ i → ⟪v j, w_i⟫_ℝ = 0 := by
    intro j hj
    have hsq_ne : A.singularValue j ^ 2 ≠ A.singularValue i ^ 2 := fun hsq ↦
      hsimple j hj ((sq_eq_sq₀ (A.singularValue_nonneg j) (A.singularValue_nonneg i)).mp hsq)
    have hsymm : ⟪(Aᵀ * A).toEuclideanLin (v j), w_i⟫_ℝ =
        ⟪v j, (Aᵀ * A).toEuclideanLin w_i⟫_ℝ := by
      rw [inner_toEuclideanLin_transpose, transpose_mul, transpose_transpose]
    rw [hv_gram j, hw_eig, inner_smul_left, inner_smul_right, conj_trivial] at hsymm
    have hdiff : (A.singularValue j ^ 2 - A.singularValue i ^ 2) * ⟪v j, w_i⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsq_ne)
  have hw_eq : w_i = ⟪v i, w_i⟫_ℝ • v i := by
    conv_lhs => rw [← v.sum_repr' w_i]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hw_orth j hj, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
  have hcoeff_sq : ⟪v i, w_i⟫_ℝ ^ 2 = 1 := by
    have h1 : ‖⟪v i, w_i⟫_ℝ • v i‖ = 1 := by rwa [← hw_eq]
    rw [norm_smul, v.norm_eq_one i, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs, h1, one_pow]
  rw [sin_angle_sq_of_unit hw_norm hw_bar_norm]
  have hinner_sq : ⟪w_i, w_bar_i⟫_ℝ ^ 2 = ⟪v i, w_bar_i⟫_ℝ ^ 2 := by
    conv_lhs => rw [hw_eq]
    rw [inner_smul_left, conj_trivial, mul_pow, hcoeff_sq, one_mul]
  have hparseval : ∑ j : Fin n, ⟪v j, w_bar_i⟫_ℝ ^ 2 = 1 := by
    have hp := v.sum_sq_norm_inner_right w_bar_i
    rw [hw_bar_norm, one_pow] at hp
    simpa only [Real.norm_eq_abs, sq_abs] using hp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hparseval
  linarith

/-- Case 1 (`Ahat.singularValue i = 0`) of the off-index Parseval sum estimate. -/
private lemma off_index_sum_sq_le_of_sv_zero {m n : ℕ} (A Ahat : Matrix (Fin m) (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hv_gram : ∀ j : Fin n, (Aᵀ * A).toEuclideanLin (v j) = (A.singularValue j ^ 2) • v j)
    (i : Fin n) {δ : ℝ} (hδ_pos : 0 < δ)
    (hgap_hat : ∀ j : Fin n, j ≠ i → δ ≤ |A.singularValue j - Ahat.singularValue i|)
    {w_bar_i : EuclideanSpace ℝ (Fin n)} (hw_bar_norm : ‖w_bar_i‖ = 1)
    (hAhat_norm_sq : ‖Ahat.toEuclideanLin w_bar_i‖ ^ 2 = Ahat.singularValue i ^ 2)
    (hσ0 : Ahat.singularValue i = 0) :
    δ ^ 2 * ∑ j ∈ Finset.univ.erase i, ⟪v j, w_bar_i⟫_ℝ ^ 2 ≤
      2 * spectralNorm (Ahat - A) ^ 2 := by
  have hAhat_zero : Ahat.toEuclideanLin w_bar_i = 0 := by
    have h0 : ‖Ahat.toEuclideanLin w_bar_i‖ ^ 2 = 0 := by rw [hAhat_norm_sq, hσ0]; norm_num
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hA_eq_negE : A.toEuclideanLin w_bar_i = -((Ahat - A).toEuclideanLin w_bar_i) := by
    simp [map_sub, hAhat_zero]
  have hA_norm_sq : ‖A.toEuclideanLin w_bar_i‖ ^ 2 ≤ spectralNorm (Ahat - A) ^ 2 := by
    rw [hA_eq_negE, norm_neg]
    have hle := norm_toEuclideanLin_le_spectralNorm (Ahat - A) w_bar_i
    rw [hw_bar_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hA_expand : ‖A.toEuclideanLin w_bar_i‖ ^ 2 =
      ∑ j : Fin n, A.singularValue j ^ 2 * ⟪v j, w_bar_i⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin]
    have hAtAw : (Aᵀ * A).toEuclideanLin w_bar_i =
        ∑ j : Fin n, (⟪v j, w_bar_i⟫_ℝ * A.singularValue j ^ 2) • v j := by
      conv_lhs => rw [← v.sum_repr' w_bar_i]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hv_gram j, smul_smul]
    rw [hAtAw, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, real_inner_comm w_bar_i (v j)]
    ring
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.univ.erase i, δ ^ 2 * ⟪v j, w_bar_i⟫_ℝ ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, A.singularValue j ^ 2 * ⟪v j, w_bar_i⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        have hge := hgap_hat j hji
        rw [hσ0, sub_zero, abs_of_nonneg (A.singularValue_nonneg j)] at hge
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hge 2) (sq_nonneg _)
    _ ≤ ∑ j : Fin n, A.singularValue j ^ 2 * ⟪v j, w_bar_i⟫_ℝ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = ‖A.toEuclideanLin w_bar_i‖ ^ 2 := hA_expand.symm
    _ ≤ spectralNorm (Ahat - A) ^ 2 := hA_norm_sq
    _ ≤ 2 * spectralNorm (Ahat - A) ^ 2 := by nlinarith [sq_nonneg (spectralNorm (Ahat - A))]

/-- Case 2 (`0 < Ahat.singularValue i`) of the off-index Parseval sum estimate. -/
private lemma off_index_sum_sq_le_of_sv_pos {m n : ℕ} (A Ahat : Matrix (Fin m) (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (u : Fin n → EuclideanSpace ℝ (Fin m))
    (hv_apply : ∀ j : Fin n, A.toEuclideanLin (v j) = A.singularValue j • u j)
    (hu_adj : ∀ j : Fin n, Aᵀ.toEuclideanLin (u j) = A.singularValue j • v j)
    (hu_bessel : ∀ z : EuclideanSpace ℝ (Fin m), ∑ j : Fin n, ⟪u j, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2)
    (i : Fin n) {δ : ℝ} (hδ_pos : 0 < δ)
    (hgap_hat : ∀ j : Fin n, j ≠ i → δ ≤ |A.singularValue j - Ahat.singularValue i|)
    {w_bar_i : EuclideanSpace ℝ (Fin n)} (hw_bar_norm : ‖w_bar_i‖ = 1)
    (hw_bar_eig : (Ahatᵀ * Ahat).toEuclideanLin w_bar_i = (Ahat.singularValue i ^ 2) • w_bar_i)
    (hAhat_norm_sq : ‖Ahat.toEuclideanLin w_bar_i‖ ^ 2 = Ahat.singularValue i ^ 2)
    (hσ_pos : 0 < Ahat.singularValue i) :
    δ ^ 2 * ∑ j ∈ Finset.univ.erase i, ⟪v j, w_bar_i⟫_ℝ ^ 2 ≤
      2 * spectralNorm (Ahat - A) ^ 2 := by
  set E : Matrix (Fin m) (Fin n) ℝ := Ahat - A
  set σhat : ℝ := Ahat.singularValue i
  let u_bar : EuclideanSpace ℝ (Fin m) := σhat⁻¹ • Ahat.toEuclideanLin w_bar_i
  have hu_bar_norm : ‖u_bar‖ = 1 := by
    have hsq : ‖u_bar‖ ^ 2 = 1 ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow,
        hAhat_norm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne'), one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hAhat_w : Ahat.toEuclideanLin w_bar_i = σhat • u_bar := by
    simp only [u_bar, smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
  have hAhatT_u : Ahatᵀ.toEuclideanLin u_bar = σhat • w_bar_i := by
    dsimp only [u_bar]
    rw [map_smul, ← mul_toEuclideanLin, hw_bar_eig, smul_smul, sq, ← mul_assoc,
      inv_mul_cancel₀ hσ_pos.ne', one_mul]
  let x : Fin n → ℝ := fun j ↦ ⟪v j, w_bar_i⟫_ℝ
  let y : Fin n → ℝ := fun j ↦ ⟪u j, u_bar⟫_ℝ
  let r : Fin n → ℝ := fun j ↦ ⟪u j, E.toEuclideanLin w_bar_i⟫_ℝ
  let s : Fin n → ℝ := fun j ↦ ⟪v j, Eᵀ.toEuclideanLin u_bar⟫_ℝ
  have hterm : ∀ j ∈ Finset.univ.erase i, δ ^ 2 * x j ^ 2 ≤ r j ^ 2 + s j ^ 2 := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have heq1 : A.singularValue j * x j - σhat * y j = -r j := by
      have h1 : A.singularValue j * x j = ⟪u j, A.toEuclideanLin w_bar_i⟫_ℝ := by
        calc A.singularValue j * x j = ⟪A.singularValue j • v j, w_bar_i⟫_ℝ := by
              rw [inner_smul_left, conj_trivial]
          _ = ⟪Aᵀ.toEuclideanLin (u j), w_bar_i⟫_ℝ := by rw [hu_adj j]
          _ = ⟪u j, A.toEuclideanLin w_bar_i⟫_ℝ := by
              rw [inner_toEuclideanLin_transpose, transpose_transpose]
      have h2 : σhat * y j = ⟪u j, Ahat.toEuclideanLin w_bar_i⟫_ℝ := by
        rw [hAhat_w, inner_smul_right]
      rw [h1, h2, ← inner_sub_right]
      have hsub : A.toEuclideanLin w_bar_i - Ahat.toEuclideanLin w_bar_i =
          -(E.toEuclideanLin w_bar_i) := by simp [E, map_sub]
      rw [hsub, inner_neg_right]
    have heq2 : A.singularValue j * y j - σhat * x j = -s j := by
      have h1 : A.singularValue j * y j = ⟪v j, Aᵀ.toEuclideanLin u_bar⟫_ℝ := by
        calc A.singularValue j * y j = ⟪A.singularValue j • u j, u_bar⟫_ℝ := by
              rw [inner_smul_left, conj_trivial]
          _ = ⟪A.toEuclideanLin (v j), u_bar⟫_ℝ := by rw [hv_apply j]
          _ = ⟪v j, Aᵀ.toEuclideanLin u_bar⟫_ℝ := inner_toEuclideanLin_transpose A (v j) u_bar
      have h2 : σhat * x j = ⟪v j, Ahatᵀ.toEuclideanLin u_bar⟫_ℝ := by
        rw [hAhatT_u, inner_smul_right]
      rw [h1, h2, ← inner_sub_right]
      have hsub : Aᵀ.toEuclideanLin u_bar - Ahatᵀ.toEuclideanLin u_bar =
          -(Eᵀ.toEuclideanLin u_bar) := by simp [E, transpose_sub, map_sub]
      rw [hsub, inner_neg_right]
    have hdiff_ge : δ ≤ |A.singularValue j - σhat| := hgap_hat j hji
    have hsum_ge : δ ≤ A.singularValue j + σhat :=
      hdiff_ge.trans (abs_le.2 ⟨by linarith [A.singularValue_nonneg j], by linarith [hσ_pos]⟩)
    have hdiff_sq : δ ^ 2 ≤ (A.singularValue j - σhat) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hδ_pos.le hdiff_ge 2
    have hsum_sq : δ ^ 2 ≤ (A.singularValue j + σhat) ^ 2 :=
      pow_le_pow_left₀ hδ_pos.le hsum_ge 2
    have hadd_eq : (A.singularValue j - σhat) * (x j + y j) = -(r j + s j) := by linarith
    have hsub_eq : (A.singularValue j + σhat) * (x j - y j) = -(r j - s j) := by linarith
    have hadd_le : δ ^ 2 * (x j + y j) ^ 2 ≤ (r j + s j) ^ 2 := by
      calc δ ^ 2 * (x j + y j) ^ 2
          ≤ (A.singularValue j - σhat) ^ 2 * (x j + y j) ^ 2 :=
            mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
        _ = ((A.singularValue j - σhat) * (x j + y j)) ^ 2 := by ring
        _ = (r j + s j) ^ 2 := by rw [hadd_eq, neg_sq]
    have hsub_le : δ ^ 2 * (x j - y j) ^ 2 ≤ (r j - s j) ^ 2 := by
      calc δ ^ 2 * (x j - y j) ^ 2
          ≤ (A.singularValue j + σhat) ^ 2 * (x j - y j) ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
        _ = ((A.singularValue j + σhat) * (x j - y j)) ^ 2 := by ring
        _ = (r j - s j) ^ 2 := by rw [hsub_eq, neg_sq]
    nlinarith [sq_nonneg (y j), sq_nonneg δ]
  have hr_bessel : ∑ j : Fin n, r j ^ 2 ≤ spectralNorm E ^ 2 := by
    refine (hu_bessel (E.toEuclideanLin w_bar_i)).trans ?_
    have hle := norm_toEuclideanLin_le_spectralNorm E w_bar_i
    rw [hw_bar_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hs_bessel : ∑ j : Fin n, s j ^ 2 ≤ spectralNorm E ^ 2 := by
    have hp := v.sum_sq_norm_inner_right (Eᵀ.toEuclideanLin u_bar)
    have hsum_eq : ∑ j : Fin n, s j ^ 2 = ‖Eᵀ.toEuclideanLin u_bar‖ ^ 2 := by
      simpa only [s, Real.norm_eq_abs, sq_abs] using hp
    rw [hsum_eq]
    have hle := norm_toEuclideanLin_le_spectralNorm Eᵀ u_bar
    rw [spectralNorm_transpose, hu_bar_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.univ.erase i, δ ^ 2 * x j ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, (r j ^ 2 + s j ^ 2) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.univ.erase i, r j ^ 2) + ∑ j ∈ Finset.univ.erase i, s j ^ 2 :=
        Finset.sum_add_distrib
    _ ≤ (∑ j : Fin n, r j ^ 2) + ∑ j : Fin n, s j ^ 2 :=
        add_le_add (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
    _ ≤ spectralNorm E ^ 2 + spectralNorm E ^ 2 := add_le_add hr_bessel hs_bessel
    _ = 2 * spectralNorm E ^ 2 := by ring

/-- **Single simple right singular vector `sin θ` perturbation theorem**: if the `i`-th singular
value of `A : Matrix (Fin m) (Fin n) ℝ` is separated from all other singular values by at least
`γ`, the perturbation satisfies `spectralNorm (Ahat - A) < γ`, and `w_i`, `w_bar_i` are unit
right singular vectors of `A` and `Ahat` for `A.singularValue i` and `Ahat.singularValue i`, then
`Real.sin (InnerProductGeometry.angle w_i w_bar_i) ≤ √2 * ‖Ahat - A‖ / (γ - ‖Ahat - A‖)`. -/
theorem sin_angle_rightSingularVector_le {m n : ℕ} (A Ahat : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) {γ : ℝ}
    (hgap : ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j|)
    (hE : spectralNorm (Ahat - A) < γ)
    {w_i w_bar_i : EuclideanSpace ℝ (Fin n)}
    (hw_norm : ‖w_i‖ = 1)
    (hw_eig : (Aᵀ * A).toEuclideanLin w_i = (A.singularValue i ^ 2) • w_i)
    (hw_bar_norm : ‖w_bar_i‖ = 1)
    (hw_bar_eig : (Ahatᵀ * Ahat).toEuclideanLin w_bar_i = (Ahat.singularValue i ^ 2) • w_bar_i) :
    Real.sin (InnerProductGeometry.angle w_i w_bar_i) ≤
      Real.sqrt 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) := by
  set E : Matrix (Fin m) (Fin n) ℝ := Ahat - A
  have hε_nn : 0 ≤ spectralNorm E := spectralNorm_nonneg E
  have hden_pos : 0 < γ - spectralNorm E := sub_pos.mpr hE
  have hγ_pos : 0 < γ := lt_of_le_of_lt hε_nn hE
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := (finCongr hdim).symm
  let v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    A.toEuclideanLin.rightSingularBasis.reindex (finCongr hdim)
  let u : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ A.toEuclideanLin.leftSingularVector (e j)
  have he_val : ∀ j : Fin n, (e j : ℕ) = (j : ℕ) := fun _ ↦ rfl
  have hv_def : ∀ j : Fin n, v j = A.toEuclideanLin.rightSingularBasis (e j) := fun j ↦ by
    simp [v, e]
  have hv_gram : ∀ j : Fin n, (Aᵀ * A).toEuclideanLin (v j) = (A.singularValue j ^ 2) • v j := by
    intro j
    rw [mul_toEuclideanLin, ← adjoint_toEuclideanLin, ← LinearMap.comp_apply, hv_def j]
    simpa only [singularValue_def, he_val j, RCLike.ofReal_real_eq_id, id_eq] using
      A.toEuclideanLin.adjoint_comp_self_rightSingularBasis (e j)
  have hv_apply : ∀ j : Fin n, A.toEuclideanLin (v j) = A.singularValue j • u j := fun j ↦ by
    rw [hv_def j]
    simpa only [singularValue_def, he_val j, u, RCLike.ofReal_real_eq_id, id_eq] using
      A.toEuclideanLin.apply_rightSingularBasis (e j)
  have hu_adj : ∀ j : Fin n, Aᵀ.toEuclideanLin (u j) = A.singularValue j • v j := fun j ↦ by
    rw [← adjoint_toEuclideanLin, hv_def j]
    simpa only [singularValue_def, he_val j, u, RCLike.ofReal_real_eq_id, id_eq] using
      A.toEuclideanLin.adjoint_leftSingularVector (e j)
  have hu_bessel : ∀ z : EuclideanSpace ℝ (Fin m), ∑ j : Fin n, ⟪u j, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z
    have hsum_eq : ∑ j : Fin n, ⟪u j, z⟫_ℝ ^ 2 =
        ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          ‖⟪A.toEuclideanLin.leftSingularVector k, z⟫_ℝ‖ ^ 2 := by
      refine Fintype.sum_equiv e _ _ fun j ↦ ?_
      simp only [u, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact A.toEuclideanLin.sum_norm_inner_leftSingularVector_sq_le z
  have hsimple : ∀ j : Fin n, j ≠ i → A.singularValue j ≠ A.singularValue i := by
    intro j hj hEq
    have hle := hgap j hj
    rw [hEq, sub_self, abs_zero] at hle
    linarith
  have hsin_sq : Real.sin (InnerProductGeometry.angle w_i w_bar_i) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, ⟪v j, w_bar_i⟫_ℝ ^ 2 :=
    sin_angle_sq_eq_sum_erase_of_simple A v hv_gram i hsimple hw_norm hw_eig hw_bar_norm
  have hweyl : |A.singularValue i - Ahat.singularValue i| ≤ spectralNorm E := by
    have h := abs_singularValue_sub_le A Ahat i
    rwa [spectralNorm_sub_rev] at h
  have hgap_hat : ∀ j : Fin n, j ≠ i →
      γ - spectralNorm E ≤ |A.singularValue j - Ahat.singularValue i| := by
    intro j hj
    have htri : |A.singularValue i - A.singularValue j| ≤
        |A.singularValue i - Ahat.singularValue i| +
          |Ahat.singularValue i - A.singularValue j| := abs_sub_le _ _ _
    have hjgap := hgap j hj
    rw [abs_sub_comm (Ahat.singularValue i)] at htri
    linarith
  have hAhat_norm_sq : ‖Ahat.toEuclideanLin w_bar_i‖ ^ 2 = Ahat.singularValue i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin,
      hw_bar_eig, inner_smul_right, real_inner_self_eq_norm_sq, hw_bar_norm, one_pow, mul_one]
  have hmain : (γ - spectralNorm E) ^ 2 * ∑ j ∈ Finset.univ.erase i, ⟪v j, w_bar_i⟫_ℝ ^ 2 ≤
      2 * spectralNorm E ^ 2 := by
    rcases (Ahat.singularValue_nonneg i).eq_or_lt with hσ0 | hσ_pos
    · exact off_index_sum_sq_le_of_sv_zero A Ahat v hv_gram i hden_pos hgap_hat
        hw_bar_norm hAhat_norm_sq hσ0.symm
    · exact off_index_sum_sq_le_of_sv_pos A Ahat v u hv_apply hu_adj hu_bessel i hden_pos
        hgap_hat hw_bar_norm hw_bar_eig hAhat_norm_sq hσ_pos
  have hsq : Real.sin (InnerProductGeometry.angle w_i w_bar_i) ^ 2 ≤
      (Real.sqrt 2 * spectralNorm E / (γ - spectralNorm E)) ^ 2 := by
    rw [hsin_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      le_div_iff₀ (sq_pos_of_pos hden_pos), mul_comm]
    exact hmain
  exact (sq_le_sq₀ (InnerProductGeometry.sin_angle_nonneg w_i w_bar_i) (by positivity)).1 hsq

/-- Specialization of `Matrix.sin_angle_rightSingularVector_le` using `A.singularValueGap i`. -/
theorem sin_angle_rightSingularVector_le_of_singularValueGap {m n : ℕ} [Nontrivial (Fin n)]
    (A Ahat : Matrix (Fin m) (Fin n) ℝ) (i : Fin n)
    (hE : spectralNorm (Ahat - A) < A.singularValueGap i)
    {w_i w_bar_i : EuclideanSpace ℝ (Fin n)}
    (hw_norm : ‖w_i‖ = 1)
    (hw_eig : (Aᵀ * A).toEuclideanLin w_i = (A.singularValue i ^ 2) • w_i)
    (hw_bar_norm : ‖w_bar_i‖ = 1)
    (hw_bar_eig : (Ahatᵀ * Ahat).toEuclideanLin w_bar_i = (Ahat.singularValue i ^ 2) • w_bar_i) :
    Real.sin (InnerProductGeometry.angle w_i w_bar_i) ≤
      Real.sqrt 2 * spectralNorm (Ahat - A) / (A.singularValueGap i - spectralNorm (Ahat - A)) :=
  sin_angle_rightSingularVector_le A Ahat i (fun _ hj ↦ A.singularValueGap_le i hj) hE
    hw_norm hw_eig hw_bar_norm hw_bar_eig

/-- **Aligned single right singular vector Euclidean distance perturbation bound**: under the
hypotheses of `Matrix.sin_angle_rightSingularVector_le` and sign alignment `0 ≤ ⟪w_i, w_bar_i⟫_ℝ`,
`‖w_i - w_bar_i‖ ≤ 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A))`. -/
theorem norm_sub_rightSingularVector_le {m n : ℕ} (A Ahat : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) {γ : ℝ}
    (hgap : ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j|)
    (hE : spectralNorm (Ahat - A) < γ)
    {w_i w_bar_i : EuclideanSpace ℝ (Fin n)}
    (hw_norm : ‖w_i‖ = 1)
    (hw_eig : (Aᵀ * A).toEuclideanLin w_i = (A.singularValue i ^ 2) • w_i)
    (hw_bar_norm : ‖w_bar_i‖ = 1)
    (hw_bar_eig : (Ahatᵀ * Ahat).toEuclideanLin w_bar_i = (Ahat.singularValue i ^ 2) • w_bar_i)
    (hinner : 0 ≤ ⟪w_i, w_bar_i⟫_ℝ) :
    ‖w_i - w_bar_i‖ ≤ 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) := by
  have hsin := sin_angle_rightSingularVector_le A Ahat i hgap hE
    hw_norm hw_eig hw_bar_norm hw_bar_eig
  calc ‖w_i - w_bar_i‖
      ≤ Real.sqrt 2 * Real.sin (InnerProductGeometry.angle w_i w_bar_i) :=
        InnerProductGeometry.norm_sub_le_sqrt_two_mul_sin_angle hw_norm hw_bar_norm hinner
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A))) :=
        mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _)
    _ = 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) := by
        rw [mul_div_assoc', ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Sign-aligned single right singular vector Euclidean distance perturbation bound**: without
a sign assumption on `⟪w_i, w_bar_i⟫_ℝ`, there exists a sign `s ∈ {1, -1}` such that
`‖w_i - s • w_bar_i‖ ≤ 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A))`. -/
theorem exists_sign_norm_sub_rightSingularVector_le {m n : ℕ} (A Ahat : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) {γ : ℝ}
    (hgap : ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j|)
    (hE : spectralNorm (Ahat - A) < γ)
    {w_i w_bar_i : EuclideanSpace ℝ (Fin n)}
    (hw_norm : ‖w_i‖ = 1)
    (hw_eig : (Aᵀ * A).toEuclideanLin w_i = (A.singularValue i ^ 2) • w_i)
    (hw_bar_norm : ‖w_bar_i‖ = 1)
    (hw_bar_eig : (Ahatᵀ * Ahat).toEuclideanLin w_bar_i = (Ahat.singularValue i ^ 2) • w_bar_i) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖w_i - s • w_bar_i‖ ≤ 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) := by
  rcases le_total 0 ⟪w_i, w_bar_i⟫_ℝ with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [one_smul] using norm_sub_rightSingularVector_le A Ahat i hgap hE
      hw_norm hw_eig hw_bar_norm hw_bar_eig hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    refine norm_sub_rightSingularVector_le A Ahat i hgap hE hw_norm hw_eig
      (by simp [hw_bar_norm])
      (by rw [map_smul, hw_bar_eig, smul_comm])
      (by rw [inner_smul_right]; linarith)

end RightSingularVectorPerturbation

/-! ### 3. `FullSVD` Right Singular Column Corollaries -/

section FullSVDCorollaries

/-- Every column `D.V.col i` of the right orthogonal factor in a full SVD has Euclidean norm `1`. -/
theorem FullSVD.IsFullSVD.norm_col_V {m n : ℕ} {D : FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : D.IsFullSVD A) (i : Fin n) :
    ‖(WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.2.1
  have hdiag : (D.Vᵀ * D.V) i i = 1 := by
    simpa only [Matrix.one_apply_eq] using congrFun (congrFun hV i) i
  have hsq : ‖(WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Real.norm_eq_abs,
      sq_abs, ← sq] using hdiag
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- Every column `D.V.col i` of a full SVD of `A` is an eigenvector of `(Aᵀ * A).toEuclideanLin`
with eigenvalue `A.singularValue i ^ 2` (including zero-padded indices `i ≥ min m n`). -/
theorem FullSVD.IsFullSVD.transpose_mul_self_toEuclideanLin_col_V {m n : ℕ} {D : FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsFullSVD A) (i : Fin n) :
    (Aᵀ * A).toEuclideanLin (WithLp.toLp 2 (D.V.col i)) =
      (A.singularValue i ^ 2) • (WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n)) := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp h.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.2.1
  have hS : D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal (fun k : Fin n ↦ A.singularValue k ^ 2) := by
    ext k l
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
      by_cases hkm : (k : ℕ) < m
      · rw [Finset.sum_eq_single ⟨(k : ℕ), hkm⟩]
        · simp only [↓reduceDIte, ← sq]
          have hsv := h.singularValues_eq ⟨(k : ℕ), Nat.lt_min.2 ⟨hkm, k.isLt⟩⟩
          rw [singularValue_def, hsv]
        · intro r _ hr
          have hne : (r : ℕ) ≠ (k : ℕ) := fun hEq ↦ hr (Fin.ext hEq)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have hzero : A.singularValue k = 0 := by
          rw [singularValue_def]
          exact A.toEuclideanLin.singularValues_of_finrank_le_right
            (by rw [finrank_euclideanSpace_fin]; omega)
        rw [hzero, zero_pow two_ne_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : (r : ℕ) ≠ (k : ℕ) := fun hEq ↦ hkm (hEq ▸ r.isLt)
        simp [hne]
    · simp only [hkl, ↓reduceIte, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
      have hkl' : (k : ℕ) ≠ (l : ℕ) := fun hEq ↦ hkl (Fin.ext hEq)
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrk : (r : ℕ) = (k : ℕ)
      · simp [hrk, hkl']
      · simp [hrk]
  have hAtA : Aᵀ * A = D.V * Matrix.diagonal (fun k : Fin n ↦ A.singularValue k ^ 2) * D.Vᵀ := by
    conv_lhs => rw [h.2.2.2.2, FullSVD.eval_def]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc D.V * (D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
        = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun k : Fin n ↦ A.singularValue k ^ 2) * D.Vᵀ := by rw [hS]
  have hVcol : D.Vᵀ *ᵥ D.V.col i = Pi.single i 1 := by
    ext k
    have hki := congrFun (congrFun hV k) i
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hki
  have hmulVec : (Aᵀ * A) *ᵥ D.V.col i = (A.singularValue i ^ 2) • D.V.col i := by
    rw [hAtA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVcol]
    have hdiag : Matrix.diagonal (fun k : Fin n ↦ A.singularValue k ^ 2) *ᵥ Pi.single i (1 : ℝ) =
        (A.singularValue i ^ 2) • Pi.single i 1 := by
      ext k
      rw [Matrix.mulVec_diagonal]
      by_cases hki : k = i
      · subst hki; simp
      · simp [Pi.single_eq_of_ne hki]
    rw [hdiag, Matrix.mulVec_smul, Matrix.mulVec_single]
    ext k
    simp [Matrix.col_apply]
  ext k
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul] using congrFun hmulVec k

/-- **`FullSVD` right singular column `sin θ` perturbation bound**: for full SVDs `D` of `A` and
`Dhat` of `Ahat`, if `A.singularValue i` is separated from all other singular values by at least
`γ > spectralNorm (Ahat - A)`, then the `i`-th columns of `D.V` and `Dhat.V` satisfy
`Real.sin (InnerProductGeometry.angle v_i v_bar_i) ≤ √2 * ‖Ahat - A‖ / (γ - ‖Ahat - A‖)`. -/
theorem FullSVD.IsFullSVD.sin_angle_col_V_le {m n : ℕ} {D Dhat : FullSVD m n}
    {A Ahat : Matrix (Fin m) (Fin n) ℝ} (hA : D.IsFullSVD A) (hAhat : Dhat.IsFullSVD Ahat)
    (i : Fin n) {γ : ℝ}
    (hgap : ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j|)
    (hE : spectralNorm (Ahat - A) < γ) :
    Real.sin (InnerProductGeometry.angle
        (WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (Dhat.V.col i) : EuclideanSpace ℝ (Fin n))) ≤
      Real.sqrt 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) :=
  sin_angle_rightSingularVector_le A Ahat i hgap hE
    (hA.norm_col_V i) (hA.transpose_mul_self_toEuclideanLin_col_V i)
    (hAhat.norm_col_V i) (hAhat.transpose_mul_self_toEuclideanLin_col_V i)

/-- **`FullSVD` right singular column Euclidean distance perturbation bound**: under the hypotheses
of `Matrix.FullSVD.IsFullSVD.sin_angle_col_V_le` and nonnegative inner product between the `i`-th
columns of `D.V` and `Dhat.V`,
`‖v_i - v_bar_i‖ ≤ 2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A))`. -/
theorem FullSVD.IsFullSVD.norm_sub_col_V_le {m n : ℕ} {D Dhat : FullSVD m n}
    {A Ahat : Matrix (Fin m) (Fin n) ℝ} (hA : D.IsFullSVD A) (hAhat : Dhat.IsFullSVD Ahat)
    (i : Fin n) {γ : ℝ}
    (hgap : ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j|)
    (hE : spectralNorm (Ahat - A) < γ)
    (hinner : 0 ≤ ⟪(WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n)),
      (WithLp.toLp 2 (Dhat.V.col i) : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    ‖(WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n)) -
        (WithLp.toLp 2 (Dhat.V.col i) : EuclideanSpace ℝ (Fin n))‖ ≤
      2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) :=
  norm_sub_rightSingularVector_le A Ahat i hgap hE
    (hA.norm_col_V i) (hA.transpose_mul_self_toEuclideanLin_col_V i)
    (hAhat.norm_col_V i) (hAhat.transpose_mul_self_toEuclideanLin_col_V i) hinner

/-- Sign-aligned `FullSVD` right singular column Euclidean distance perturbation bound. -/
theorem FullSVD.IsFullSVD.exists_sign_norm_sub_col_V_le {m n : ℕ} {D Dhat : FullSVD m n}
    {A Ahat : Matrix (Fin m) (Fin n) ℝ} (hA : D.IsFullSVD A) (hAhat : Dhat.IsFullSVD Ahat)
    (i : Fin n) {γ : ℝ}
    (hgap : ∀ j : Fin n, j ≠ i → γ ≤ |A.singularValue i - A.singularValue j|)
    (hE : spectralNorm (Ahat - A) < γ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖(WithLp.toLp 2 (D.V.col i) : EuclideanSpace ℝ (Fin n)) -
          s • (WithLp.toLp 2 (Dhat.V.col i) : EuclideanSpace ℝ (Fin n))‖ ≤
        2 * spectralNorm (Ahat - A) / (γ - spectralNorm (Ahat - A)) :=
  exists_sign_norm_sub_rightSingularVector_le A Ahat i hgap hE
    (hA.norm_col_V i) (hA.transpose_mul_self_toEuclideanLin_col_V i)
    (hAhat.norm_col_V i) (hAhat.transpose_mul_self_toEuclideanLin_col_V i)

end FullSVDCorollaries

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`Fin 3`) -/

section Witnesses

private lemma singularValue_diagonal_antitone {n : ℕ} (d : Fin n → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hanti : Antitone d) (k : Fin n) :
    (Matrix.diagonal d).singularValue k = d k := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  simpa only [singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply,
    Real.norm_eq_abs, abs_of_nonneg (hd _)] using
    Matrix.singularValues_toLin_diagonal e d (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti) k

private lemma fin_three_counterexample_alg {lam a b c : ℝ}
    (hlam_lo : (98 : ℝ) / 100 ≤ lam) (hlam_hi : lam ≤ 103 / 100)
    (hunit : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hrow0 : 4 * a + (2 / 100) * b = lam * a)
    (hrow2 : (1 / 100) * b + (1 / 10000) * c = lam * c) :
    ((1 : ℝ) / 100 / (1 - 1 / 100)) ^ 2 < a ^ 2 + c ^ 2 := by
  have ha_eq : (4 - lam) ^ 2 * a ^ 2 = (4 / 10000) * b ^ 2 := by
    have hlin : (4 - lam) * a = -((2 / 100) * b) := by linarith only [hrow0]
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hlin
    linarith only [hsq]
  have hc_eq : (lam - 1 / 10000) ^ 2 * c ^ 2 = (1 / 10000) * b ^ 2 := by
    have hlin : (lam - 1 / 10000) * c = (1 / 100) * b := by linarith only [hrow2]
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hlin
    linarith only [hsq]
  have ha_lo : (4 / 100000) * b ^ 2 ≤ a ^ 2 := by
    have hfac : (4 - lam) ^ 2 ≤ 10 := by nlinarith only [hlam_lo, hlam_hi]
    nlinarith only [ha_eq, hfac, sq_nonneg a]
  have ha_hi : a ^ 2 ≤ (1 / 10000) * b ^ 2 := by
    have hfac : 4 ≤ (4 - lam) ^ 2 := by nlinarith only [hlam_lo, hlam_hi]
    nlinarith only [ha_eq, hfac, sq_nonneg a]
  have hc_lo : (1 / 11000) * b ^ 2 ≤ c ^ 2 := by
    have hfac : (lam - 1 / 10000) ^ 2 ≤ 11 / 10 := by nlinarith only [hlam_lo, hlam_hi]
    nlinarith only [hc_eq, hfac, sq_nonneg c]
  have hc_hi : c ^ 2 ≤ (4 / 10000) * b ^ 2 := by
    have hfac : (1 / 4 : ℝ) ≤ (lam - 1 / 10000) ^ 2 := by nlinarith only [hlam_lo, hlam_hi]
    nlinarith only [hc_eq, hfac, sq_nonneg c]
  have hb_lo : (99 : ℝ) / 100 ≤ b ^ 2 := by linarith only [hunit, ha_hi, hc_hi]
  linarith only [ha_lo, hc_lo, hb_lo]

/-- Positive and negative non-vacuity witnesses for `Matrix.singularValueGap` on `Fin 3`:
`diagonal ![2, 1, 0]` has singular value gap `1` at index `1`, while `diagonal ![1, 1, 0]` has
singular value gap `0` at index `1`. -/
theorem singularValueGap_pos_and_zero_fin_three :
    (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℝ)).singularValueGap 1 = 1 ∧
    (Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ)).singularValueGap 1 = 0 := by
  have h1 : ∀ k : Fin 3, (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℝ)).singularValue k =
      (![2, 1, 0] : Fin 3 → ℝ) k := fun k ↦
    singularValue_diagonal_antitone (![2, 1, 0] : Fin 3 → ℝ)
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) k
  have h2 : ∀ k : Fin 3, (Matrix.diagonal (![1, 1, 0] : Fin 3 → ℝ)).singularValue k =
      (![1, 1, 0] : Fin 3 → ℝ) k := fun k ↦
    singularValue_diagonal_antitone (![1, 1, 0] : Fin 3 → ℝ)
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) k
  constructor
  · rw [singularValueGap_eq_min_of_interior _ (by decide) (by decide)]
    have h0 := h1 0; have h1' := h1 1; have h2' := h1 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' ⊢
    norm_num [h0, h1', h2']
  · rw [singularValueGap_eq_min_of_interior _ (by decide) (by decide)]
    have h0 := h2 0; have h1' := h2 1; have h2' := h2 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' ⊢
    norm_num [h0, h1', h2']

/-- **Sharpness / factor-`1` counterexample witness on `Fin 3 × Fin 3`**: with
`A = Matrix.diagonal ![2, 1, 0]`, `E = Matrix.of ![![0, 1/100, 0], ![0, 0, 1/100], ![0, 0, 0]]`,
`Ahat = A + E`, and gap `γ = 1`, we have `spectralNorm E = 1 / 100 < 1`,
`∀ j ≠ 1, 1 ≤ |A.singularValue 1 - A.singularValue j|`, and for `w_1 = EuclideanSpace.single 1 1`
and every unit right singular vector `w_bar_1` of `Ahat` for `Ahat.singularValue 1`,
`spectralNorm E / (1 - spectralNorm E) < Real.sin (InnerProductGeometry.angle w_1 w_bar_1)`.
Thus the constant `√2` in `Matrix.sin_angle_rightSingularVector_le` cannot be reduced to `1`. -/
theorem exists_sin_angle_rightSingularVector_gt_div_fin_three :
    ∃ (A Ahat : Matrix (Fin 3) (Fin 3) ℝ) (w_1 : EuclideanSpace ℝ (Fin 3)),
      spectralNorm (Ahat - A) = 1 / 100 ∧
      spectralNorm (Ahat - A) < 1 ∧
      (∀ j : Fin 3, j ≠ 1 → 1 ≤ |A.singularValue 1 - A.singularValue j|) ∧
      ‖w_1‖ = 1 ∧
      (Aᵀ * A).toEuclideanLin w_1 = (A.singularValue 1 ^ 2) • w_1 ∧
      (∃ w_bar_1 : EuclideanSpace ℝ (Fin 3),
        ‖w_bar_1‖ = 1 ∧
        (Ahatᵀ * Ahat).toEuclideanLin w_bar_1 = (Ahat.singularValue 1 ^ 2) • w_bar_1) ∧
      ∀ w_bar_1 : EuclideanSpace ℝ (Fin 3),
        ‖w_bar_1‖ = 1 →
        (Ahatᵀ * Ahat).toEuclideanLin w_bar_1 = (Ahat.singularValue 1 ^ 2) • w_bar_1 →
        spectralNorm (Ahat - A) / (1 - spectralNorm (Ahat - A)) <
          Real.sin (InnerProductGeometry.angle w_1 w_bar_1) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
  let E : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, (1 : ℝ) / 100, 0], ![0, 0, 1 / 100], ![0, 0, 0]]
  let Ahat : Matrix (Fin 3) (Fin 3) ℝ := A + E
  let w_1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hsub : Ahat - A = E := add_sub_cancel_left A E
  have hA_sv : ∀ k : Fin 3, A.singularValue k = (![2, 1, 0] : Fin 3 → ℝ) k := fun k ↦
    singularValue_diagonal_antitone (![2, 1, 0] : Fin 3 → ℝ)
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) k
  have hA_sv1 : A.singularValue 1 = 1 := by simpa using hA_sv 1
  have hE_norm : spectralNorm E = 1 / 100 := by
    refine le_antisymm ?_ ?_
    · refine (spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, E, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (x.ofLp 0)]
    · have h1 := norm_toEuclideanLin_le_spectralNorm E (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      have hsingle : ‖(EuclideanSpace.single (1 : Fin 3) (1 : ℝ))‖ = 1 := by simp
      have hEe1 : ‖E.toEuclideanLin (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))‖ = 1 / 100 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, E]
      rw [hsingle, mul_one, hEe1] at h1
      exact h1
  have hgap : ∀ j : Fin 3, j ≠ 1 → 1 ≤ |A.singularValue 1 - A.singularValue j| := by
    intro j hj
    fin_cases j
    · have h0 := hA_sv 0; simp only [Fin.val_zero, Matrix.cons_val_zero] at h0
      rw [hA_sv1, h0]; norm_num
    · exact absurd rfl hj
    · have h2 := hA_sv 2; simp only [Fin.val_two, Matrix.cons_val] at h2
      rw [hA_sv1, h2]; norm_num
  have hw1_norm : ‖w_1‖ = 1 := by simp [w_1]
  have hw1_eig : (Aᵀ * A).toEuclideanLin w_1 = (A.singularValue 1 ^ 2) • w_1 := by
    rw [hA_sv1]
    ext k
    fin_cases k <;>
      simp [A, w_1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.diagonal]
  have hex_bar : ∃ w_bar_1 : EuclideanSpace ℝ (Fin 3),
      ‖w_bar_1‖ = 1 ∧
      (Ahatᵀ * Ahat).toEuclideanLin w_bar_1 = (Ahat.singularValue 1 ^ 2) • w_bar_1 := by
    obtain ⟨Dhat, hDhat⟩ := exists_fullSVD Ahat
    exact ⟨WithLp.toLp 2 (Dhat.V.col 1), hDhat.norm_col_V 1,
      hDhat.transpose_mul_self_toEuclideanLin_col_V 1⟩
  refine ⟨A, Ahat, w_1, by rw [hsub, hE_norm], by rw [hsub, hE_norm]; norm_num, hgap, hw1_norm,
    hw1_eig, hex_bar, ?_⟩
  intro w_bar_1 hwbar_norm hwbar_eig
  rw [hsub, hE_norm]
  set σhat : ℝ := Ahat.singularValue 1
  set lam : ℝ := σhat ^ 2
  have hweyl : |σhat - 1| ≤ 1 / 100 := by
    have hw := abs_singularValue_sub_le Ahat A 1
    rwa [hsub, hE_norm, hA_sv1] at hw
  have hσ_lo : (99 : ℝ) / 100 ≤ σhat := by linarith [(abs_le.mp hweyl).1]
  have hσ_hi : σhat ≤ 101 / 100 := by linarith [(abs_le.mp hweyl).2]
  have hlam_lo : (98 : ℝ) / 100 ≤ lam := by dsimp only [lam]; nlinarith only [hσ_lo]
  have hlam_hi : lam ≤ 103 / 100 := by dsimp only [lam]; nlinarith only [hσ_lo, hσ_hi]
  have hunit : w_bar_1.ofLp 0 ^ 2 + w_bar_1.ofLp 1 ^ 2 + w_bar_1.ofLp 2 ^ 2 = 1 := by
    have hsq : ‖w_bar_1‖ ^ 2 = 1 := by rw [hwbar_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hrow0 : 4 * w_bar_1.ofLp 0 + (2 / 100) * w_bar_1.ofLp 1 = lam * w_bar_1.ofLp 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hwbar_eig
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Ahat, A, E, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, lam, σhat] at h0
    norm_num at h0
    linarith only [h0]
  have hrow2 : (1 / 100) * w_bar_1.ofLp 1 + (1 / 10000) * w_bar_1.ofLp 2 =
      lam * w_bar_1.ofLp 2 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hwbar_eig
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Ahat, A, E, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, lam, σhat] at h2
    norm_num at h2
    linarith only [h2]
  have hsin_sq : Real.sin (InnerProductGeometry.angle w_1 w_bar_1) ^ 2 =
      w_bar_1.ofLp 0 ^ 2 + w_bar_1.ofLp 2 ^ 2 := by
    rw [sin_angle_sq_of_unit hw1_norm hwbar_norm]
    have hinner : ⟪w_1, w_bar_1⟫_ℝ = w_bar_1.ofLp 1 := by
      simp [w_1, EuclideanSpace.inner_single_left]
    rw [hinner]
    linarith only [hunit]
  have hgt_sq : ((1 : ℝ) / 100 / (1 - 1 / 100)) ^ 2 <
      Real.sin (InnerProductGeometry.angle w_1 w_bar_1) ^ 2 := by
    rw [hsin_sq]
    exact fin_three_counterexample_alg hlam_lo hlam_hi hunit hrow0 hrow2
  exact (sq_lt_sq₀ (by norm_num) (InnerProductGeometry.sin_angle_nonneg w_1 w_bar_1)).1 hgt_sq

end Witnesses

end Matrix
