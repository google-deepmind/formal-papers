module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Canonical Angles Between Subspaces and the Davis–Kahan `sin Θ` Theorem

Canonical angles, `sin Θ` diagonal matrices, projector/cross-Gram spectral-norm identities,
unit-vector chordal bounds, Sylvester operator-interval bounds, and the Davis–Kahan `sin Θ`
perturbation theorem for real symmetric (`Matrix.IsHermitian`) matrices under standard Lean axioms
(following C. Davis and W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*, SIAM
J. Numer. Anal. 7 (1970), 1–46; G. W. Stewart and J.-g. Sun, *Matrix Perturbation Theory*,
Academic Press, 1990, Chapter V; and Y. Yu, T. Wang, and R. J. Samworth, *A useful variant of the
Davis–Kahan theorem for statisticians*, Biometrika 102 (2015), 315–323).

## Main declarations

* `Matrix.spectralNorm_eq_l2_opNorm`: bridge equating `Matrix.spectralNorm` and Mathlib's scoped
  `Matrix.Norms.L2Operator` norm `‖·‖`.
* `Matrix.canonicalAngle`, `Matrix.canonicalAngleDiag`, `Matrix.sinCanonicalAngleDiag`: canonical
  angles `arccos (σ_k(Eᵀ F))` and their diagonal matrices, symmetry, monotonicity, trigonometric
  identities, and exact spectral-norm identities connecting `sinCanonicalAngleDiag E F` with
  `(1 - F * Fᵀ) * E`, `F_perpᵀ * E`, and `E * Eᵀ - F * Fᵀ`.
* `Matrix.singularValue_zero_fin_one`, `Matrix.canonicalAngle_zero_col_eq_arccos_abs_inner`,
  `Matrix.spectralNorm_sinCanonicalAngleDiag_col`,
  `Matrix.norm_sub_le_sqrt_two_mul_sin_arccos_abs_inner`,
  `Matrix.norm_sub_le_sqrt_two_mul_spectralNorm_sinCanonicalAngleDiag`,
  `Matrix.exists_sign_norm_sub_smul_le_sqrt_two_mul_sin_arccos`: rank-one / unit-vector `sin θ`
  identities and `√2 sin θ` Euclidean chordal bounds.
* `Matrix.davisKahan_sylvester_interval_bound`, `Matrix.IsHermitian.eigenvectorBasis₀`,
  `Matrix.IsHermitian.eigenvectorInterval`, `Matrix.davisKahan_sinTheta_le`,
  `Matrix.davisKahan_sinTheta_l2_opNorm_le`, `Matrix.davisKahan_sinTheta_le_of_eigenvalues₀_gap`,
  `Matrix.davisKahan_sinTheta_le_two_mul_div`, `Matrix.davisKahan_eigenvectorBasis₀_norm_sub_le`:
  Sylvester interval core and full Davis–Kahan `sin Θ` bounds for arbitrary eigenvalue slices.
* `Matrix.davisKahan_fin_two_sharp_witness`: concrete `2 × 2` symmetric attainment witness where
  equality holds in `Matrix.davisKahan_sinTheta_le` with `sin θ = 3 / 5`.

## References

* Habib Ammari, Silvio Barandun, Bryn Davies, Erik Orvehed Hiltunen, Thea Kosche, et al.,
  *Exponentially localised interface eigenmodes in finite chains of resonators*,
  arXiv:2312.09667 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

section PrivateHelpers

open scoped Matrix.Norms.L2Operator in
private theorem spectralNorm_diagonal_eq_pi_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) : spectralNorm (diagonal d) = ‖d‖ := by
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal]

private theorem spectralNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) :
    spectralNorm (diagonal d) ≤ c := by
  rw [spectralNorm_diagonal_eq_pi_norm]
  exact (pi_norm_le_iff_of_nonneg hc).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hd i

private theorem le_spectralNorm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (i : ι) : |d i| ≤ spectralNorm (diagonal d) := by
  rw [spectralNorm_diagonal_eq_pi_norm]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm d i

open scoped Matrix.Norms.L2Operator in
private theorem spectralNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℝ) (A : Matrix n n ℝ) :
    spectralNorm ((U : Matrix n n ℝ) * A * star (U : Matrix n n ℝ)) = spectralNorm A := by
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem star_real_eq_transpose {n : Type*} (A : Matrix n n ℝ) : star A = Aᵀ := by
  ext i j; simp

private noncomputable def basisCols {m κ ι : Type*} [Fintype m] [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ m)) (f : ι → κ) : Matrix m ι ℝ :=
  Matrix.of fun i j ↦ (b (f j)).ofLp i

private theorem basisCols_isOrthonormalCols {m κ ι : Type*} [Fintype m] [Fintype κ]
    [DecidableEq ι] (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ m)) {f : ι → κ}
    (hf : Function.Injective f) : (basisCols b f).IsOrthonormalCols := by
  classical
  rw [isOrthonormalCols_iff]; ext j₁ j₂; rw [Matrix.one_apply]
  have hinner : ((basisCols b f)ᵀ * basisCols b f) j₁ j₂ = ⟪b (f j₁), b (f j₂)⟫_ℝ := by
    simp only [basisCols, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp [hinner, orthonormal_iff_ite.mp b.orthonormal, hf.eq_iff]

end PrivateHelpers

/-! ### 1. Operator-Norm Bridge, Canonical Angles, and `sin Θ` Projector Identities -/

section CanonicalAngles

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.spectralNorm` coincides with Mathlib's scoped `Matrix.Norms.L2Operator` norm `‖A‖`. -/
theorem spectralNorm_eq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : spectralNorm A = ‖A‖ :=
  spectralNorm_eq_l2OpNorm A

/-- The `k`-th canonical angle `θ_k(E, F) = arccos (σ_k(Eᵀ F))` between `E, F : Matrix m r ℝ`. -/
noncomputable def canonicalAngle {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) (k : ℕ) : ℝ :=
  Real.arccos ((Eᵀ * F).singularValue k)

/-- Definitional expansion of `Matrix.canonicalAngle`. -/
theorem canonicalAngle_def {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) (k : ℕ) :
    E.canonicalAngle F k = Real.arccos ((Eᵀ * F).singularValue k) := by rfl

/-- Canonical angles between equal-width frames are symmetric in `E` and `F`. -/
theorem canonicalAngle_comm {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) (k : ℕ) : E.canonicalAngle F k = F.canonicalAngle E k := by
  classical
  rw [canonicalAngle_def, canonicalAngle_def,
    show Fᵀ * E = (Eᵀ * F)ᵀ by simp [transpose_mul], singularValue_transpose]

/-- Every singular value of `Eᵀ * F` for orthonormal-column matrices `E, F` is at most `1`. -/
theorem IsOrthonormalCols.singularValue_transpose_mul_le_one {m r s : Type*} [Fintype m]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] {E : Matrix m r ℝ}
    {F : Matrix m s ℝ} (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) (k : ℕ) :
    (Eᵀ * F).singularValue k ≤ 1 := by
  classical
  calc (Eᵀ * F).singularValue k
      ≤ (Eᵀ * F).singularValue 0 := (Eᵀ * F).singularValue_antitone (Nat.zero_le k)
    _ = spectralNorm (Eᵀ * F) := singularValue_zero_eq_spectralNorm _
    _ ≤ spectralNorm Eᵀ * spectralNorm F := spectralNorm_mul_le Eᵀ F
    _ = spectralNorm E * spectralNorm F := by rw [spectralNorm_transpose]
    _ ≤ 1 * 1 := mul_le_mul hE.spectralNorm_le_one hF.spectralNorm_le_one
        (spectralNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every canonical angle `E.canonicalAngle F k` lies in `[0, π / 2]`. -/
theorem canonicalAngle_mem_Icc {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) (k : ℕ) : E.canonicalAngle F k ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr ((Eᵀ * F).singularValue_nonneg k)⟩

/-- For orthonormal-column frames `E, F`,
`cos (E.canonicalAngle F k) = (Eᵀ * F).singularValue k`. -/
theorem cos_canonicalAngle {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {E F : Matrix m r ℝ} (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) (k : ℕ) :
    Real.cos (E.canonicalAngle F k) = (Eᵀ * F).singularValue k := by
  rw [canonicalAngle_def]
  exact Real.cos_arccos (by linarith [(Eᵀ * F).singularValue_nonneg k])
    (hE.singularValue_transpose_mul_le_one hF k)

/-- Algebraic formula `sin (E.canonicalAngle F k) = √(1 - (Eᵀ * F).singularValue k ^ 2)`. -/
theorem sin_canonicalAngle {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) (k : ℕ) :
    Real.sin (E.canonicalAngle F k) = Real.sqrt (1 - (Eᵀ * F).singularValue k ^ 2) := by
  rw [canonicalAngle_def, Real.sin_arccos]

/-- Every sine of a canonical angle lies in `[0, 1]`. -/
theorem sin_canonicalAngle_mem_Icc {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) (k : ℕ) : Real.sin (E.canonicalAngle F k) ∈ Set.Icc 0 1 := by
  rw [sin_canonicalAngle]
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one⟩
  nlinarith [sq_nonneg ((Eᵀ * F).singularValue k)]

/-- Canonical angles `k ↦ E.canonicalAngle F k` are nondecreasing in `k`. -/
theorem monotone_canonicalAngle {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) : Monotone (E.canonicalAngle F) :=
  Real.antitone_arccos.comp (Eᵀ * F).singularValue_antitone

/-- Sines of canonical angles `k ↦ sin (E.canonicalAngle F k)` are nondecreasing in `k`. -/
theorem monotone_sin_canonicalAngle {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (E F : Matrix m r ℝ) : Monotone (fun k ↦ Real.sin (E.canonicalAngle F k)) := fun i j hij ↦ by
  dsimp only; rw [sin_canonicalAngle, sin_canonicalAngle]
  exact Real.sqrt_le_sqrt (by
    nlinarith [(Eᵀ * F).singularValue_antitone hij, (Eᵀ * F).singularValue_nonneg j])

/-- Diagonal matrix `Θ(E, F) = diag(θ_0(E, F), …, θ_{k-1}(E, F))` of canonical angles. -/
noncomputable def canonicalAngleDiag {m : Type*} [Fintype m] {k : ℕ}
    (E F : Matrix m (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ E.canonicalAngle F i.val

/-- Definitional expansion of `Matrix.canonicalAngleDiag`. -/
theorem canonicalAngleDiag_def {m : Type*} [Fintype m] {k : ℕ} (E F : Matrix m (Fin k) ℝ) :
    canonicalAngleDiag E F = Matrix.diagonal fun i ↦ E.canonicalAngle F i.val := by rfl

/-- Entrywise evaluation of `Matrix.canonicalAngleDiag`. -/
@[simp] theorem canonicalAngleDiag_apply {m : Type*} [Fintype m] {k : ℕ}
    (E F : Matrix m (Fin k) ℝ) (i j : Fin k) :
    canonicalAngleDiag E F i j = if i = j then E.canonicalAngle F i.val else 0 := by
  rw [canonicalAngleDiag_def, diagonal_apply]

/-- Symmetry of `Matrix.canonicalAngleDiag`. -/
theorem canonicalAngleDiag_comm {m : Type*} [Fintype m] {k : ℕ} (E F : Matrix m (Fin k) ℝ) :
    canonicalAngleDiag E F = canonicalAngleDiag F E := by
  ext i j; simp [canonicalAngle_comm]

/-- Diagonal matrix `sin Θ(E, F) = diag(sin θ_0(E, F), …, sin θ_{k-1}(E, F))`. -/
noncomputable def sinCanonicalAngleDiag {m : Type*} [Fintype m] {k : ℕ}
    (E F : Matrix m (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ Real.sin (E.canonicalAngle F i.val)

/-- Definitional expansion of `Matrix.sinCanonicalAngleDiag`. -/
theorem sinCanonicalAngleDiag_def {m : Type*} [Fintype m] {k : ℕ} (E F : Matrix m (Fin k) ℝ) :
    sinCanonicalAngleDiag E F =
      Matrix.diagonal fun i ↦ Real.sin (E.canonicalAngle F i.val) := by rfl

/-- Entrywise evaluation of `Matrix.sinCanonicalAngleDiag`. -/
@[simp] theorem sinCanonicalAngleDiag_apply {m : Type*} [Fintype m] {k : ℕ}
    (E F : Matrix m (Fin k) ℝ) (i j : Fin k) :
    sinCanonicalAngleDiag E F i j = if i = j then Real.sin (E.canonicalAngle F i.val) else 0 := by
  rw [sinCanonicalAngleDiag_def, diagonal_apply]

/-- Symmetry of `Matrix.sinCanonicalAngleDiag`. -/
theorem sinCanonicalAngleDiag_comm {m : Type*} [Fintype m] {k : ℕ} (E F : Matrix m (Fin k) ℝ) :
    sinCanonicalAngleDiag E F = sinCanonicalAngleDiag F E := by
  ext i j; simp [canonicalAngle_comm]

/-- The spectral norm of `sinCanonicalAngleDiag E F` never exceeds `1`. -/
theorem spectralNorm_sinCanonicalAngleDiag_le_one {m : Type*} [Fintype m] {k : ℕ}
    (E F : Matrix m (Fin k) ℝ) : spectralNorm (sinCanonicalAngleDiag E F) ≤ 1 := by
  rw [sinCanonicalAngleDiag_def]
  exact spectralNorm_diagonal_le zero_le_one fun i ↦ by
    rw [abs_of_nonneg (sin_canonicalAngle_mem_Icc E F i.val).1]
    exact (sin_canonicalAngle_mem_Icc E F i.val).2

/-- For `1 ≤ k`, `spectralNorm (sinCanonicalAngleDiag E F) = sin (E.canonicalAngle F (k - 1))`. -/
theorem spectralNorm_sinCanonicalAngleDiag_eq_sin_last {m : Type*} [Fintype m] {k : ℕ}
    (hk : 1 ≤ k) (E F : Matrix m (Fin k) ℝ) :
    spectralNorm (sinCanonicalAngleDiag E F) = Real.sin (E.canonicalAngle F (k - 1)) := by
  rw [sinCanonicalAngleDiag_def]
  have hnn : 0 ≤ Real.sin (E.canonicalAngle F (k - 1)) := (sin_canonicalAngle_mem_Icc E F _).1
  refine le_antisymm (spectralNorm_diagonal_le hnn fun i ↦ ?_) ?_
  · rw [abs_of_nonneg (sin_canonicalAngle_mem_Icc E F i.val).1]
    exact monotone_sin_canonicalAngle E F (by omega)
  · simpa [abs_of_nonneg hnn] using le_spectralNorm_diagonal
      (fun i : Fin k ↦ Real.sin (E.canonicalAngle F i.val)) ⟨k - 1, by omega⟩

/-- **Cosine–sine Gram identity**: for orthonormal-column frames `E, F : Matrix m (Fin k) ℝ`,
`spectralNorm (sinCanonicalAngleDiag E F) = spectralNorm ((1 - F * Fᵀ) * E)`. -/
theorem spectralNorm_sinCanonicalAngleDiag_eq_one_sub_proj_mul
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} {E F : Matrix m (Fin k) ℝ}
    (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) :
    spectralNorm (sinCanonicalAngleDiag E F) = spectralNorm ((1 - F * Fᵀ) * E) := by
  set M : Matrix (Fin k) (Fin k) ℝ := Eᵀ * F
  obtain ⟨U, V, hM_raw⟩ := exists_unitary_mul_diagonal_mul_unitary M
  set σ : Fin k → ℝ := fun i ↦ M.singularValue i.val
  have hM : M = (U : Matrix (Fin k) (Fin k) ℝ) * diagonal σ * (V : Matrix (Fin k) (Fin k) ℝ) :=
    hM_raw
  have hσ_le : ∀ i : Fin k, 0 ≤ 1 - σ i ^ 2 := fun i ↦ by
    nlinarith [M.singularValue_nonneg i.val, hE.singularValue_transpose_mul_le_one hF i.val]
  have hMMT : M * Mᵀ =
      (U : Matrix (Fin k) (Fin k) ℝ) * diagonal (fun i ↦ σ i ^ 2) *
        star (U : Matrix (Fin k) (Fin k) ℝ) := by
    have hMT : Mᵀ = star (V : Matrix (Fin k) (Fin k) ℝ) * diagonal σ *
        star (U : Matrix (Fin k) (Fin k) ℝ) := by
      rw [← star_real_eq_transpose, hM, star_mul, star_mul,
        star_real_eq_transpose (diagonal σ), diagonal_transpose, Matrix.mul_assoc]
    calc M * Mᵀ
        = (U : Matrix (Fin k) (Fin k) ℝ) * diagonal σ * ((V : Matrix (Fin k) (Fin k) ℝ) *
            star (V : Matrix (Fin k) (Fin k) ℝ)) * diagonal σ *
            star (U : Matrix (Fin k) (Fin k) ℝ) := by
          conv_lhs => rw [hMT, hM]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin k) (Fin k) ℝ) * (diagonal σ * diagonal σ) *
            star (U : Matrix (Fin k) (Fin k) ℝ) := by
          rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin k) (Fin k) ℝ) * diagonal (fun i ↦ σ i ^ 2) *
            star (U : Matrix (Fin k) (Fin k) ℝ) := by
          simp [diagonal_mul_diagonal, sq]
  have hone_sub : (1 : Matrix (Fin k) (Fin k) ℝ) - M * Mᵀ =
      (U : Matrix (Fin k) (Fin k) ℝ) * diagonal (fun i ↦ 1 - σ i ^ 2) *
        star (U : Matrix (Fin k) (Fin k) ℝ) := by
    have hone : (1 : Matrix (Fin k) (Fin k) ℝ) =
        (U : Matrix (Fin k) (Fin k) ℝ) * diagonal (fun _ ↦ (1 : ℝ)) *
          star (U : Matrix (Fin k) (Fin k) ℝ) := by
      rw [diagonal_one, Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]
    rw [hMMT]
    conv_lhs => rw [hone]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  have hgram : ((1 - F * Fᵀ) * E)ᵀ * ((1 - F * Fᵀ) * E) = 1 - M * Mᵀ := by
    have hP_symm : (1 - F * Fᵀ)ᵀ = 1 - F * Fᵀ := by
      rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
    have hP_idem : (1 - F * Fᵀ) * (1 - F * Fᵀ) = 1 - F * Fᵀ := by
      have hFF : F * Fᵀ * (F * Fᵀ) = F * Fᵀ := by
        calc F * Fᵀ * (F * Fᵀ) = F * (Fᵀ * F) * Fᵀ := by simp only [Matrix.mul_assoc]
          _ = F * Fᵀ := by rw [isOrthonormalCols_iff.mp hF, Matrix.mul_one]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hFF, sub_self, sub_zero]
    calc ((1 - F * Fᵀ) * E)ᵀ * ((1 - F * Fᵀ) * E)
        = Eᵀ * ((1 - F * Fᵀ)ᵀ * (1 - F * Fᵀ)) * E := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (Eᵀ * (1 - F * Fᵀ)) * E := by rw [hP_symm, hP_idem]
      _ = Eᵀ * E - (Eᵀ * F) * (Fᵀ * E) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = 1 - M * Mᵀ := by
          rw [isOrthonormalCols_iff.mp hE, show Fᵀ * E = Mᵀ by simp [M, transpose_mul]]
  have hsin_gram : (sinCanonicalAngleDiag E F)ᵀ * sinCanonicalAngleDiag E F =
      diagonal (fun i ↦ 1 - σ i ^ 2) := by
    rw [sinCanonicalAngleDiag_def, diagonal_transpose, diagonal_mul_diagonal]
    congr 1; ext i; rw [sin_canonicalAngle, ← sq, Real.sq_sqrt (hσ_le i)]
  refine (sq_eq_sq₀ (spectralNorm_nonneg _) (spectralNorm_nonneg _)).mp ?_
  rw [← spectralNorm_transpose_mul_self, ← spectralNorm_transpose_mul_self,
    hsin_gram, hgram, hone_sub, spectralNorm_unitary_conj]

/-- **Complementary cross-Gram identity**: for orthonormal-column frames `E, F` and any
orthonormal complement `F_perp` (`F * Fᵀ + F_perp * F_perpᵀ = 1`),
`spectralNorm (sinCanonicalAngleDiag E F) = spectralNorm (F_perpᵀ * E)`. -/
theorem spectralNorm_sinCanonicalAngleDiag_eq_compl_transpose_mul
    {m q : Type*} [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q] {k : ℕ}
    {E F : Matrix m (Fin k) ℝ} {F_perp : Matrix m q ℝ}
    (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) (hFp : F_perp.IsOrthonormalCols)
    (hsum : F * Fᵀ + F_perp * F_perpᵀ = 1) :
    spectralNorm (sinCanonicalAngleDiag E F) = spectralNorm (F_perpᵀ * E) := by
  rw [spectralNorm_sinCanonicalAngleDiag_eq_one_sub_proj_mul hE hF,
    ← eq_sub_of_add_eq' hsum, Matrix.mul_assoc, hFp.spectralNorm_mul_left]

/-- **Equal-rank projector-gap identity**: for orthonormal-column `E, F : Matrix m (Fin k) ℝ`,
`spectralNorm (sinCanonicalAngleDiag E F) = spectralNorm (E * Eᵀ - F * Fᵀ)`. -/
theorem spectralNorm_sinCanonicalAngleDiag_eq_proj_sub
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} {E F : Matrix m (Fin k) ℝ}
    (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) :
    spectralNorm (sinCanonicalAngleDiag E F) = spectralNorm (E * Eᵀ - F * Fᵀ) := by
  obtain ⟨F_perp, hFp, -, hsum⟩ := exists_isOrthonormalCols_compl_of_fintype hF
  rw [spectralNorm_sinCanonicalAngleDiag_eq_compl_transpose_mul hE hF hFp hsum,
    spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hE hF hFp hsum]

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.Norms.L2Operator` form of
`Matrix.spectralNorm_sinCanonicalAngleDiag_eq_one_sub_proj_mul`. -/
theorem l2_opNorm_sinCanonicalAngleDiag_eq_one_sub_proj_mul
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} {E F : Matrix m (Fin k) ℝ}
    (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) :
    ‖sinCanonicalAngleDiag E F‖ = ‖(1 - F * Fᵀ) * E‖ := by
  rw [← spectralNorm_eq_l2_opNorm, ← spectralNorm_eq_l2_opNorm,
    spectralNorm_sinCanonicalAngleDiag_eq_one_sub_proj_mul hE hF]

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.Norms.L2Operator` form of `Matrix.spectralNorm_sinCanonicalAngleDiag_eq_proj_sub`. -/
theorem l2_opNorm_sinCanonicalAngleDiag_eq_proj_sub
    {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ} {E F : Matrix m (Fin k) ℝ}
    (hE : E.IsOrthonormalCols) (hF : F.IsOrthonormalCols) :
    ‖sinCanonicalAngleDiag E F‖ = ‖E * Eᵀ - F * Fᵀ‖ := by
  rw [← spectralNorm_eq_l2_opNorm, ← spectralNorm_eq_l2_opNorm,
    spectralNorm_sinCanonicalAngleDiag_eq_proj_sub hE hF]

end CanonicalAngles

/-! ### 2. Rank-One / Single-Eigenvector Specialization -/

section RankOne

/-- The leading singular value of a `1 × 1` real matrix `A` is `|A 0 0|`. -/
theorem singularValue_zero_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A.singularValue 0 = |A 0 0| := by
  rw [singularValue_zero_eq_spectralNorm,
    show A = diagonal (fun _ : Fin 1 ↦ A 0 0) by ext i j; fin_cases i; fin_cases j; rfl]
  exact le_antisymm (spectralNorm_diagonal_le (abs_nonneg _) fun _ ↦ le_rfl)
    (le_spectralNorm_diagonal (fun _ : Fin 1 ↦ A 0 0) 0)

/-- The canonical angle between two single-column vectors `v, w` is `arccos |⟪v, w⟫_ℝ|`. -/
theorem canonicalAngle_zero_col_eq_arccos_abs_inner {m : Type*} [Fintype m]
    (v w : EuclideanSpace ℝ m) :
    canonicalAngle (Matrix.of fun i (_ : Fin 1) ↦ v i)
      (Matrix.of fun i (_ : Fin 1) ↦ w i) 0 = Real.arccos |⟪v, w⟫_ℝ| := by
  rw [canonicalAngle_def, singularValue_zero_fin_one]; congr 2
  simp only [Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- On single-column vectors `v, w`, `spectralNorm (sinCanonicalAngleDiag v w)` equals
`sin (arccos |⟪v, w⟫_ℝ|)`. -/
theorem spectralNorm_sinCanonicalAngleDiag_col {m : Type*} [Fintype m]
    (v w : EuclideanSpace ℝ m) :
    spectralNorm (sinCanonicalAngleDiag (Matrix.of fun i (_ : Fin 1) ↦ v i)
      (Matrix.of fun i (_ : Fin 1) ↦ w i)) = Real.sin (Real.arccos |⟪v, w⟫_ℝ|) := by
  rw [spectralNorm_sinCanonicalAngleDiag_eq_sin_last (le_refl 1), Nat.sub_self,
    canonicalAngle_zero_col_eq_arccos_abs_inner]

/-- **Unit-vector chordal bound (Yu–Wang–Samworth, Corollary 1)**: for unit vectors
`v, w : EuclideanSpace ℝ m` with `0 ≤ ⟪v, w⟫_ℝ`, `‖v - w‖ ≤ √2 * sin (arccos |⟪v, w⟫_ℝ|)`. -/
theorem norm_sub_le_sqrt_two_mul_sin_arccos_abs_inner {m : Type*} [Fintype m]
    {v w : EuclideanSpace ℝ m} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hinner : 0 ≤ ⟪v, w⟫_ℝ) :
    ‖v - w‖ ≤ Real.sqrt 2 * Real.sin (Real.arccos |⟪v, w⟫_ℝ|) := by
  have hle1 : ⟪v, w⟫_ℝ ≤ 1 := (real_inner_le_norm v w).trans_eq (by rw [hv, hw, one_mul])
  have hsin_nn : 0 ≤ Real.sin (Real.arccos |⟪v, w⟫_ℝ|) := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hsin_nn)).mp ?_
  rw [norm_sub_sq_real, hv, hw, one_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sin_arccos, sq_abs, Real.sq_sqrt (by nlinarith)]
  nlinarith

/-- Matrix `sinCanonicalAngleDiag` form of
`Matrix.norm_sub_le_sqrt_two_mul_sin_arccos_abs_inner`. -/
theorem norm_sub_le_sqrt_two_mul_spectralNorm_sinCanonicalAngleDiag {m : Type*} [Fintype m]
    {v w : EuclideanSpace ℝ m} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hinner : 0 ≤ ⟪v, w⟫_ℝ) :
    ‖v - w‖ ≤ Real.sqrt 2 * spectralNorm (sinCanonicalAngleDiag
      (Matrix.of fun i (_ : Fin 1) ↦ v i) (Matrix.of fun i (_ : Fin 1) ↦ w i)) := by
  rw [spectralNorm_sinCanonicalAngleDiag_col]
  exact norm_sub_le_sqrt_two_mul_sin_arccos_abs_inner hv hw hinner

/-- Sign-aligned unit-vector chordal bound: there exists `s ∈ {1, -1}` with
`‖v - s • w‖ ≤ √2 * sin (arccos |⟪v, w⟫_ℝ|)`. -/
theorem exists_sign_norm_sub_smul_le_sqrt_two_mul_sin_arccos {m : Type*} [Fintype m]
    {v w : EuclideanSpace ℝ m} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • w‖ ≤ Real.sqrt 2 * Real.sin (Real.arccos |⟪v, w⟫_ℝ|) := by
  by_cases h : 0 ≤ ⟪v, w⟫_ℝ
  · exact ⟨1, Or.inl rfl, by simpa using norm_sub_le_sqrt_two_mul_sin_arccos_abs_inner hv hw h⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hw' : ‖(-1 : ℝ) • w‖ = 1 := by simp [hw]
    have h' : 0 ≤ ⟪v, (-1 : ℝ) • w⟫_ℝ := by rw [inner_smul_right]; linarith
    have habs : |⟪v, (-1 : ℝ) • w⟫_ℝ| = |⟪v, w⟫_ℝ| := by simp
    simpa [habs] using norm_sub_le_sqrt_two_mul_sin_arccos_abs_inner hv hw' h'

end RankOne

/-! ### 3. Sylvester Interval Bound and the Davis–Kahan `sin Θ` Theorem -/

section DavisKahan

/-- **Davis–Kahan Sylvester interval bound**: if `V, F : Matrix m (Fin k) ℝ` have orthonormal
columns, `F_perp : Matrix m q ℝ` is an orthonormal complement of `F`
(`F * Fᵀ + F_perp * F_perpᵀ = 1`), `S * V = V * diagonal lamV` with `lamV i ∈ [a, b]`, and for
symmetric `Stilde`, `Stilde * F_perp = F_perp * diagonal lamPerp` with
`lamPerp j ∈ (-∞, a - δ] ∪ [b + δ, ∞)` (`δ > 0`), then
`spectralNorm (sinCanonicalAngleDiag V F) ≤ spectralNorm (S - Stilde) / δ`. -/
theorem davisKahan_sylvester_interval_bound
    {m q : Type*} [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q] {k : ℕ}
    {S Stilde : Matrix m m ℝ} (hSt : Stilde.IsHermitian)
    {V F : Matrix m (Fin k) ℝ} {F_perp : Matrix m q ℝ}
    (hV : V.IsOrthonormalCols) (hF : F.IsOrthonormalCols) (hFp : F_perp.IsOrthonormalCols)
    (hsum : F * Fᵀ + F_perp * F_perpᵀ = 1)
    {lamV : Fin k → ℝ} {lamPerp : q → ℝ}
    (hV_eig : S * V = V * diagonal lamV) (hFp_eig : Stilde * F_perp = F_perp * diagonal lamPerp)
    {a b δ : ℝ} (hδ : 0 < δ) (hlamV : ∀ i, lamV i ∈ Set.Icc a b)
    (hlamPerp : ∀ j, lamPerp j ∈ Set.Iic (a - δ) ∪ Set.Ici (b + δ)) :
    spectralNorm (sinCanonicalAngleDiag V F) ≤ spectralNorm (S - Stilde) / δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Subsingleton.elim (sinCanonicalAngleDiag V F) 0, spectralNorm_zero]
    exact div_nonneg (spectralNorm_nonneg _) hδ.le
  have hab : a ≤ b := (hlamV ⟨0, hk⟩).1.trans (hlamV ⟨0, hk⟩).2
  set c : ℝ := (a + b) / 2
  set w : ℝ := (b - a) / 2
  have hw_nn : 0 ≤ w := by dsimp [w]; linarith
  have hwd_pos : 0 < w + δ := by linarith
  have hV_c : ∀ i : Fin k, |lamV i - c| ≤ w := fun i ↦ by
    rw [abs_le]; constructor <;> dsimp [c, w] <;> linarith [(hlamV i).1, (hlamV i).2]
  have hPerp_c : ∀ j : q, w + δ ≤ |lamPerp j - c| := fun j ↦ by
    rcases hlamPerp j with hj | hj
    · have hneg : lamPerp j - c ≤ -(w + δ) := by dsimp [c, w]; linarith [Set.mem_Iic.mp hj]
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hpos : w + δ ≤ lamPerp j - c := by dsimp [c, w]; linarith [Set.mem_Ici.mp hj]
      rw [abs_of_nonneg (by linarith)]; exact hpos
  set X : Matrix q (Fin k) ℝ := F_perpᵀ * V
  set R : Matrix q (Fin k) ℝ := F_perpᵀ * (S - Stilde) * V
  have hFpT_eig : F_perpᵀ * Stilde = diagonal lamPerp * F_perpᵀ := by
    have hSt_symm : Stildeᵀ = Stilde := by simpa [star_real_eq_transpose] using hSt.eq
    simpa [transpose_mul, hSt_symm, diagonal_transpose] using congrArg transpose hFp_eig
  have hR_eq : R = X * diagonal (fun i ↦ lamV i - c) - diagonal (fun j ↦ lamPerp j - c) * X := by
    have hR1 : R = X * diagonal lamV - diagonal lamPerp * X := by
      calc F_perpᵀ * (S - Stilde) * V
          = F_perpᵀ * (S * V) - (F_perpᵀ * Stilde) * V := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = X * diagonal lamV - diagonal lamPerp * X := by
            rw [hV_eig, hFpT_eig]; simp only [X, Matrix.mul_assoc]
    rw [hR1]; ext j i; simp [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  set D₂inv : Matrix q q ℝ := diagonal (fun j ↦ (lamPerp j - c)⁻¹)
  have hD₂_mul : D₂inv * diagonal (fun j ↦ lamPerp j - c) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j
    exact inv_mul_cancel₀ fun h0 ↦ by have := hPerp_c j; rw [h0, abs_zero] at this; linarith
  have hX_eq : X = D₂inv * X * diagonal (fun i ↦ lamV i - c) - D₂inv * R := by
    have h1 := congrArg (D₂inv * ·) hR_eq
    have h2 : D₂inv * R = D₂inv * X * diagonal (fun i ↦ lamV i - c) - X := by
      rw [Matrix.mul_sub] at h1
      simpa only [← Matrix.mul_assoc, hD₂_mul, Matrix.one_mul] using h1
    calc X = (D₂inv * X * diagonal (fun i ↦ lamV i - c)) -
            (D₂inv * X * diagonal (fun i ↦ lamV i - c) - X) := by abel
      _ = D₂inv * X * diagonal (fun i ↦ lamV i - c) - D₂inv * R := by rw [h2]
  have hD₂_norm : spectralNorm D₂inv ≤ (w + δ)⁻¹ :=
    spectralNorm_diagonal_le (inv_nonneg.mpr hwd_pos.le) fun j ↦ by
      rw [abs_inv]; simpa only [one_div] using one_div_le_one_div_of_le hwd_pos (hPerp_c j)
  have hD₁_norm : spectralNorm (diagonal fun i ↦ lamV i - c) ≤ w :=
    spectralNorm_diagonal_le hw_nn hV_c
  have hR_norm : spectralNorm R ≤ spectralNorm (S - Stilde) :=
    spectralNorm_transpose_mul_mul_le hFp hV (S - Stilde)
  have hterm1 : spectralNorm (D₂inv * X * diagonal (fun i ↦ lamV i - c)) ≤
      ((w + δ)⁻¹ * spectralNorm X) * w := by
    calc spectralNorm (D₂inv * X * diagonal (fun i ↦ lamV i - c))
        ≤ spectralNorm (D₂inv * X) * spectralNorm (diagonal (fun i ↦ lamV i - c)) :=
          spectralNorm_mul_le _ _
      _ ≤ (spectralNorm D₂inv * spectralNorm X) * w :=
          mul_le_mul (spectralNorm_mul_le _ _) hD₁_norm (spectralNorm_nonneg _)
            (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
      _ ≤ ((w + δ)⁻¹ * spectralNorm X) * w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hD₂_norm (spectralNorm_nonneg _)) hw_nn
  have hterm2 : spectralNorm (D₂inv * R) ≤ (w + δ)⁻¹ * spectralNorm (S - Stilde) :=
    (spectralNorm_mul_le _ _).trans
      (mul_le_mul hD₂_norm hR_norm (spectralNorm_nonneg _) (inv_nonneg.mpr hwd_pos.le))
  have hX_le : spectralNorm X ≤
      ((w + δ)⁻¹ * spectralNorm X) * w + (w + δ)⁻¹ * spectralNorm (S - Stilde) := by
    have heq := congrArg spectralNorm hX_eq
    exact heq.le.trans ((spectralNorm_sub_le _ _).trans (add_le_add hterm1 hterm2))
  have hmul := mul_le_mul_of_nonneg_left hX_le hwd_pos.le
  have hcancel : (w + δ) * (((w + δ)⁻¹ * spectralNorm X) * w +
      (w + δ)⁻¹ * spectralNorm (S - Stilde)) =
      w * spectralNorm X + spectralNorm (S - Stilde) := by field_simp [hwd_pos.ne']
  rw [hcancel] at hmul
  rw [spectralNorm_sinCanonicalAngleDiag_eq_compl_transpose_mul hV hF hFp hsum]
  exact (le_div_iff₀ hδ).mpr (by nlinarith)

/-- The sorted orthonormal eigenvector basis of a real symmetric matrix `S`, indexed by
`Fin (Fintype.card m)` in correspondence with `hS.eigenvalues₀`. -/
noncomputable def IsHermitian.eigenvectorBasis₀ {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m) :=
  hS.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm

/-- Definitional expansion of `Matrix.IsHermitian.eigenvectorBasis₀`. -/
theorem IsHermitian.eigenvectorBasis₀_def {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) :
    hS.eigenvectorBasis₀ = hS.eigenvectorBasis.reindex
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm := by rfl

/-- Evaluation of `Matrix.IsHermitian.eigenvectorBasis₀` via `Fintype.equivOfCardEq`. -/
@[simp] theorem IsHermitian.eigenvectorBasis₀_apply {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (i : Fin (Fintype.card m)) :
    hS.eigenvectorBasis₀ i =
      hS.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)) i) := by
  rw [eigenvectorBasis₀_def, OrthonormalBasis.reindex_apply, Equiv.symm_symm]

/-- Eigenpair equation
`S *ᵥ (hS.eigenvectorBasis₀ i) = hS.eigenvalues₀ i • hS.eigenvectorBasis₀ i`. -/
theorem IsHermitian.mulVec_eigenvectorBasis₀ {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (i : Fin (Fintype.card m)) :
    S *ᵥ ⇑(hS.eigenvectorBasis₀ i) = hS.eigenvalues₀ i • ⇑(hS.eigenvectorBasis₀ i) := by
  rw [eigenvectorBasis₀_apply, hS.mulVec_eigenvectorBasis, hS.eigenvalues_apply_equivOfCardEq]

private theorem mul_basisCols_eigenvectorBasis₀ {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] {S : Matrix m m ℝ} (hS : S.IsHermitian)
    (f : ι → Fin (Fintype.card m)) :
    S * basisCols hS.eigenvectorBasis₀ f =
      basisCols hS.eigenvectorBasis₀ f * diagonal (fun j ↦ hS.eigenvalues₀ (f j)) := by
  ext i j
  have hcol := congrFun (hS.mulVec_eigenvectorBasis₀ (f j)) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
  rw [Matrix.mul_diagonal]
  simp only [basisCols, Matrix.mul_apply, of_apply]
  exact hcol.trans (mul_comm _ _)

private theorem sum_eigenvectorBasis₀_outer_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (i₁ i₂ : m) :
    (∑ k : Fin (Fintype.card m),
      (hS.eigenvectorBasis₀ k).ofLp i₁ * (hS.eigenvectorBasis₀ k).ofLp i₂) =
      (1 : Matrix m m ℝ) i₁ i₂ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  have hsum : (∑ k : Fin (Fintype.card m),
      (hS.eigenvectorBasis₀ k).ofLp i₁ * (hS.eigenvectorBasis₀ k).ofLp i₂) =
      ∑ j : m, (hS.eigenvectorBasis j).ofLp i₁ * (hS.eigenvectorBasis j).ofLp i₂ := by
    simp only [IsHermitian.eigenvectorBasis₀_apply]
    exact e.sum_comp (fun j ↦ (hS.eigenvectorBasis j).ofLp i₁ * (hS.eigenvectorBasis j).ofLp i₂)
  have hunit : (hS.eigenvectorUnitary : Matrix m m ℝ) *
      star (hS.eigenvectorUnitary : Matrix m m ℝ) = 1 := by
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self]
  have hentry := congrArg (fun M : Matrix m m ℝ ↦ M i₁ i₂) hunit
  rw [star_real_eq_transpose, Matrix.mul_apply] at hentry
  rw [hsum, ← hentry]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- The `m × (s + 1 - r)` matrix of sorted orthonormal eigenvectors `r .. s` of `S`. -/
noncomputable def IsHermitian.eigenvectorInterval {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (r s : Fin (Fintype.card m)) :
    Matrix m (Fin (s.val + 1 - r.val)) ℝ :=
  Matrix.of fun i j ↦ (hS.eigenvectorBasis₀ ⟨r.val + j.val, by omega⟩).ofLp i

/-- Definitional expansion of `Matrix.IsHermitian.eigenvectorInterval`. -/
theorem IsHermitian.eigenvectorInterval_def {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (r s : Fin (Fintype.card m)) :
    hS.eigenvectorInterval r s =
      Matrix.of fun i j ↦ (hS.eigenvectorBasis₀ ⟨r.val + j.val, by omega⟩).ofLp i := by rfl

/-- Entrywise evaluation of `Matrix.IsHermitian.eigenvectorInterval`. -/
@[simp] theorem IsHermitian.eigenvectorInterval_apply {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (r s : Fin (Fintype.card m))
    (i : m) (j : Fin (s.val + 1 - r.val)) :
    hS.eigenvectorInterval r s i j =
      (hS.eigenvectorBasis₀ ⟨r.val + j.val, by omega⟩).ofLp i := by rfl

/-- `hS.eigenvectorInterval r s` has orthonormal columns. -/
theorem IsHermitian.isOrthonormalCols_eigenvectorInterval {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (r s : Fin (Fintype.card m)) :
    (hS.eigenvectorInterval r s).IsOrthonormalCols :=
  basisCols_isOrthonormalCols hS.eigenvectorBasis₀ fun _ _ h ↦ by
    have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega)

/-- Block eigenpair equation for `hS.eigenvectorInterval r s`. -/
theorem IsHermitian.mul_eigenvectorInterval {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.IsHermitian) (r s : Fin (Fintype.card m)) :
    S * hS.eigenvectorInterval r s =
      hS.eigenvectorInterval r s *
        diagonal (fun j : Fin (s.val + 1 - r.val) ↦ hS.eigenvalues₀ ⟨r.val + j.val, by omega⟩) := by
  ext i j
  have hcol := congrFun (hS.mulVec_eigenvectorBasis₀ ⟨r.val + j.val, by omega⟩) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
  rw [Matrix.mul_diagonal, eigenvectorInterval_apply]
  simp only [Matrix.mul_apply, eigenvectorInterval_apply]
  exact hcol.trans (mul_comm _ _)

private theorem eigenvectorInterval_add_compl_mul_transpose {m : Type*} [Fintype m]
    [DecidableEq m] {S : Matrix m m ℝ} (hS : S.IsHermitian) (r s : Fin (Fintype.card m)) :
    hS.eigenvectorInterval r s * (hS.eigenvectorInterval r s)ᵀ +
      basisCols hS.eigenvectorBasis₀
        (Subtype.val : {j : Fin (Fintype.card m) // j < r ∨ s < j} → Fin (Fintype.card m)) *
      (basisCols hS.eigenvectorBasis₀
        (Subtype.val : {j : Fin (Fintype.card m) // j < r ∨ s < j} → Fin (Fintype.card m)))ᵀ =
      1 := by
  ext i₁ i₂
  let g : Fin (Fintype.card m) → ℝ := fun k ↦
    (hS.eigenvectorBasis₀ k).ofLp i₁ * (hS.eigenvectorBasis₀ k).ofLp i₂
  have h1 : (hS.eigenvectorInterval r s * (hS.eigenvectorInterval r s)ᵀ) i₁ i₂ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card m) ↦ ¬ (k < r ∨ s < k)), g k := by
    simp only [Matrix.mul_apply, transpose_apply, IsHermitian.eigenvectorInterval_apply]
    refine Finset.sum_bij (fun (j : Fin (s.val + 1 - r.val)) _ ↦ (⟨r.val +
        j.val, by omega⟩ : Fin _))
      (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)
      (fun _ _ _ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
        exact ⟨⟨k.val - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have h2 : (basisCols hS.eigenvectorBasis₀
      (Subtype.val : {j : Fin (Fintype.card m) // j < r ∨ s < j} → Fin (Fintype.card m)) *
      (basisCols hS.eigenvectorBasis₀
        (Subtype.val : {j : Fin (Fintype.card m) // j < r ∨ s < j} → Fin (Fintype.card m)))ᵀ)
        i₁ i₂ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card m) ↦ k < r ∨ s < k), g k := by
    simp only [Matrix.mul_apply, transpose_apply, basisCols, of_apply]
    exact (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans ⟨And.right,
      fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) g).symm
  rw [Matrix.add_apply, h1, h2, add_comm, Finset.sum_filter_add_sum_filter_not]
  exact sum_eigenvectorBasis₀_outer_eq_one hS i₁ i₂

/-- **Davis–Kahan `sin Θ` Theorem**: for symmetric `S, Stilde : Matrix m m ℝ`, index slice `r, s`,
and `0 < δ`, if every `hSt.eigenvalues₀ j` outside `[r, s]` lies in
`(-∞, hS.eigenvalues₀ s - δ] ∪ [hS.eigenvalues₀ r + δ, ∞)`, then
`spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval r s) (hSt.eigenvectorInterval r s)) ≤
spectralNorm (S - Stilde) / δ`. -/
theorem davisKahan_sinTheta_le {m : Type*} [Fintype m] [DecidableEq m]
    {S Stilde : Matrix m m ℝ} (hS : S.IsHermitian) (hSt : Stilde.IsHermitian)
    {r s : Fin (Fintype.card m)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j : Fin (Fintype.card m), (j < r ∨ s < j) →
      hSt.eigenvalues₀ j ≤ hS.eigenvalues₀ s - δ ∨
        hS.eigenvalues₀ r + δ ≤ hSt.eigenvalues₀ j) :
    spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval r s)
      (hSt.eigenvectorInterval r s)) ≤ spectralNorm (S - Stilde) / δ := by
  refine davisKahan_sylvester_interval_bound hSt
    (hS.isOrthonormalCols_eigenvectorInterval r s)
    (hSt.isOrthonormalCols_eigenvectorInterval r s)
    (basisCols_isOrthonormalCols hSt.eigenvectorBasis₀
      (Subtype.val_injective (p := fun j ↦ j < r ∨ s < j)))
    (eigenvectorInterval_add_compl_mul_transpose hSt r s)
    (hS.mul_eigenvectorInterval r s) (mul_basisCols_eigenvectorBasis₀ hSt Subtype.val)
    hδ (a := hS.eigenvalues₀ s) (b := hS.eigenvalues₀ r)
    (fun j ↦ ⟨hS.eigenvalues₀_antitone (by have := j.isLt; simp only [Fin.le_def]; omega),
      hS.eigenvalues₀_antitone (by have := j.isLt; simp only [Fin.le_def]; omega)⟩)
    fun j ↦ hsep j.val j.property

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.Norms.L2Operator` form of `Matrix.davisKahan_sinTheta_le`. -/
theorem davisKahan_sinTheta_l2_opNorm_le {m : Type*} [Fintype m] [DecidableEq m]
    {S Stilde : Matrix m m ℝ} (hS : S.IsHermitian) (hSt : Stilde.IsHermitian)
    {r s : Fin (Fintype.card m)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j : Fin (Fintype.card m), (j < r ∨ s < j) →
      hSt.eigenvalues₀ j ≤ hS.eigenvalues₀ s - δ ∨
        hS.eigenvalues₀ r + δ ≤ hSt.eigenvalues₀ j) :
    ‖sinCanonicalAngleDiag (hS.eigenvectorInterval r s) (hSt.eigenvectorInterval r s)‖ ≤
      ‖S - Stilde‖ / δ := by
  rw [← spectralNorm_eq_l2_opNorm, ← spectralNorm_eq_l2_opNorm]
  exact davisKahan_sinTheta_le hS hSt hδ hsep

/-- *A priori* Weyl-gap Davis–Kahan bound when `S` has eigengap `δ₀` and
`spectralNorm (S - Stilde) < δ₀`. -/
theorem davisKahan_sinTheta_le_of_eigenvalues₀_gap {m : Type*} [Fintype m] [DecidableEq m]
    {S Stilde : Matrix m m ℝ} (hS : S.IsHermitian) (hSt : Stilde.IsHermitian)
    {r s : Fin (Fintype.card m)} {δ₀ : ℝ} (hpert : spectralNorm (S - Stilde) < δ₀)
    (hgap : ∀ j : Fin (Fintype.card m), (j < r ∨ s < j) →
      hS.eigenvalues₀ j ≤ hS.eigenvalues₀ s - δ₀ ∨
        hS.eigenvalues₀ r + δ₀ ≤ hS.eigenvalues₀ j) :
    spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval r s)
      (hSt.eigenvectorInterval r s)) ≤
      spectralNorm (S - Stilde) / (δ₀ - spectralNorm (S - Stilde)) := by
  refine davisKahan_sinTheta_le hS hSt (sub_pos.mpr hpert) fun j hj ↦ ?_
  have hweyl : |hS.eigenvalues₀ j - hSt.eigenvalues₀ j| ≤ spectralNorm (S - Stilde) := by
    open scoped Matrix.Norms.L2Operator in
    simpa only [← spectralNorm_eq_l2_opNorm] using hS.abs_eigenvalues₀_sub_le_norm hSt j
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hweyl
  rcases hgap j hj with hleft | hright
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- **Population-gap Davis–Kahan bound (Yu–Wang–Samworth spectral form)**: if `S` has eigengap
`0 < δ₀` around `[r, s]`, then unconditionally
`spectralNorm (sinCanonicalAngleDiag ...) ≤ 2 * spectralNorm (S - Stilde) / δ₀`. -/
theorem davisKahan_sinTheta_le_two_mul_div {m : Type*} [Fintype m] [DecidableEq m]
    {S Stilde : Matrix m m ℝ} (hS : S.IsHermitian) (hSt : Stilde.IsHermitian)
    {r s : Fin (Fintype.card m)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hgap : ∀ j : Fin (Fintype.card m), (j < r ∨ s < j) →
      hS.eigenvalues₀ j ≤ hS.eigenvalues₀ s - δ₀ ∨
        hS.eigenvalues₀ r + δ₀ ≤ hS.eigenvalues₀ j) :
    spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval r s)
      (hSt.eigenvectorInterval r s)) ≤ 2 * spectralNorm (S - Stilde) / δ₀ := by
  by_cases hsmall : 2 * spectralNorm (S - Stilde) ≤ δ₀
  · have hpert : spectralNorm (S - Stilde) < δ₀ := by linarith [spectralNorm_nonneg (S - Stilde)]
    calc spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval r s)
            (hSt.eigenvectorInterval r s))
        ≤ spectralNorm (S - Stilde) / (δ₀ - spectralNorm (S - Stilde)) :=
          davisKahan_sinTheta_le_of_eigenvalues₀_gap hS hSt hpert hgap
      _ ≤ spectralNorm (S - Stilde) / (δ₀ / 2) :=
          div_le_div_of_nonneg_left (spectralNorm_nonneg _) (by linarith) (by linarith)
      _ = 2 * spectralNorm (S - Stilde) / δ₀ := by ring
  · push Not at hsmall
    exact (spectralNorm_sinCanonicalAngleDiag_le_one _ _).trans
      ((le_div_iff₀ hδ₀).mpr (by linarith))

/-- **Single-eigenvector Davis–Kahan Euclidean bound**: if `0 < δ`, `δ ≤ |λ_i(S) - λ_j(Stilde)|`
for all `j ≠ i`, and `0 ≤ ⟪hS.eigenvectorBasis₀ i, hSt.eigenvectorBasis₀ i⟫_ℝ`, then
`‖hS.eigenvectorBasis₀ i - hSt.eigenvectorBasis₀ i‖ ≤ √2 * spectralNorm (S - Stilde) / δ`. -/
theorem davisKahan_eigenvectorBasis₀_norm_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    {S Stilde : Matrix m m ℝ} (hS : S.IsHermitian) (hSt : Stilde.IsHermitian)
    {i : Fin (Fintype.card m)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j : Fin (Fintype.card m), j ≠ i → δ ≤ |hS.eigenvalues₀ i - hSt.eigenvalues₀ j|)
    (hinner : 0 ≤ ⟪hS.eigenvectorBasis₀ i, hSt.eigenvectorBasis₀ i⟫_ℝ) :
    ‖hS.eigenvectorBasis₀ i - hSt.eigenvectorBasis₀ i‖ ≤
      Real.sqrt 2 * spectralNorm (S - Stilde) / δ := by
  set v : EuclideanSpace ℝ m := hS.eigenvectorBasis₀ i
  set w : EuclideanSpace ℝ m := hSt.eigenvectorBasis₀ i
  let V : Matrix m (Fin 1) ℝ := basisCols hS.eigenvectorBasis₀ (fun _ ↦ i)
  let F : Matrix m (Fin 1) ℝ := basisCols hSt.eigenvectorBasis₀ (fun _ ↦ i)
  let F_perp : Matrix m {j : Fin (Fintype.card m) // j ≠ i} ℝ :=
    basisCols hSt.eigenvectorBasis₀ Subtype.val
  have hsum : F * Fᵀ + F_perp * F_perpᵀ = 1 := by
    ext i₁ i₂
    let g : Fin (Fintype.card m) → ℝ := fun k ↦
      (hSt.eigenvectorBasis₀ k).ofLp i₁ * (hSt.eigenvectorBasis₀ k).ofLp i₂
    have hF1 : (F * Fᵀ) i₁ i₂ = ∑ k ∈ Finset.univ.filter (· = i), g k := by
      have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card m) ↦ k = i) = {i} := by
        ext k; simp
      rw [hfilt, Finset.sum_singleton]
      simp [F, basisCols, g, Matrix.mul_apply]
    have hFp1 : (F_perp * F_perpᵀ) i₁ i₂ = ∑ k ∈ Finset.univ.filter (· ≠ i), g k := by
      simp only [F_perp, Matrix.mul_apply, transpose_apply, basisCols, of_apply]
      exact (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans ⟨And.right,
        fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) g).symm
    rw [Matrix.add_apply, hF1, hFp1, Finset.sum_filter_add_sum_filter_not]
    exact sum_eigenvectorBasis₀_outer_eq_one hSt i₁ i₂
  have hsin_le : spectralNorm (sinCanonicalAngleDiag V F) ≤ spectralNorm (S - Stilde) / δ := by
    refine davisKahan_sylvester_interval_bound hSt
      (basisCols_isOrthonormalCols hS.eigenvectorBasis₀ (Function.injective_of_subsingleton _))
      (basisCols_isOrthonormalCols hSt.eigenvectorBasis₀ (Function.injective_of_subsingleton _))
      (basisCols_isOrthonormalCols hSt.eigenvectorBasis₀ Subtype.val_injective)
      hsum (mul_basisCols_eigenvectorBasis₀ hS (fun _ ↦ i))
      (mul_basisCols_eigenvectorBasis₀ hSt Subtype.val)
      hδ (a := hS.eigenvalues₀ i) (b := hS.eigenvalues₀ i) (fun _ ↦ ⟨le_rfl, le_rfl⟩) fun j ↦ ?_
    have habs := hsep j.val j.property
    rcases le_or_gt (hS.eigenvalues₀ i - hSt.eigenvalues₀ j.val) 0 with hle | hgt
    · rw [abs_of_nonpos hle] at habs; exact Or.inr (Set.mem_Ici.mpr (by linarith))
    · rw [abs_of_pos hgt] at habs; exact Or.inl (Set.mem_Iic.mpr (by linarith))
  have hV_eq : V = Matrix.of fun r (_ : Fin 1) ↦ v r := rfl
  have hF_eq : F = Matrix.of fun r (_ : Fin 1) ↦ w r := rfl
  rw [hV_eq, hF_eq] at hsin_le
  calc ‖v - w‖
      ≤ Real.sqrt 2 * spectralNorm (sinCanonicalAngleDiag
          (Matrix.of fun r (_ : Fin 1) ↦ v r) (Matrix.of fun r (_ : Fin 1) ↦ w r)) :=
        norm_sub_le_sqrt_two_mul_spectralNorm_sinCanonicalAngleDiag
          (hS.eigenvectorBasis₀.orthonormal.1 i) (hSt.eigenvectorBasis₀.orthonormal.1 i) hinner
    _ ≤ Real.sqrt 2 * (spectralNorm (S - Stilde) / δ) :=
        mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * spectralNorm (S - Stilde) / δ := (mul_div_assoc _ _ _).symm

end DavisKahan

/-! ### 4. Sharp `2 × 2` Attainment Witness -/

section SharpWitness

private theorem eigenvalues₀_fin_two_of_trace_det {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (htr : A.trace = 25) (hdet : A.det = 0) :
    hA.eigenvalues₀ 0 = 25 ∧ hA.eigenvalues₀ 1 = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c := finCongr (Fintype.card_fin 2).symm
  have hsum : hA.eigenvalues₀ 0 + hA.eigenvalues₀ 1 = 25 := by
    have h1 : (25 : ℝ) = ∑ i : Fin 2, hA.eigenvalues i := by
      simpa [htr] using hA.trace_eq_sum_eigenvalues
    have h2 : (∑ i : Fin 2, hA.eigenvalues i) =
        ∑ k : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ k := by
      rw [← e.sum_comp hA.eigenvalues]
      exact Finset.sum_congr rfl fun k _ ↦ hA.eigenvalues_apply_equivOfCardEq k
    have h3 : (∑ k : Fin 2, hA.eigenvalues₀ (c k)) =
        ∑ k : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ k := c.sum_comp hA.eigenvalues₀
    have h4 := (h1.trans h2).trans h3.symm
    rw [Fin.sum_univ_two] at h4
    exact h4.symm
  have hprod : hA.eigenvalues₀ 0 * hA.eigenvalues₀ 1 = 0 := by
    have h1 : (0 : ℝ) = ∏ i : Fin 2, hA.eigenvalues i := by
      simpa [hdet] using hA.det_eq_prod_eigenvalues
    have h2 : (∏ i : Fin 2, hA.eigenvalues i) =
        ∏ k : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ k := by
      rw [← e.prod_comp hA.eigenvalues]
      exact Finset.prod_congr rfl fun k _ ↦ hA.eigenvalues_apply_equivOfCardEq k
    have h3 : (∏ k : Fin 2, hA.eigenvalues₀ (c k)) =
        ∏ k : Fin (Fintype.card (Fin 2)), hA.eigenvalues₀ k := c.prod_comp hA.eigenvalues₀
    have h4 := (h1.trans h2).trans h3.symm
    rw [Fin.prod_univ_two] at h4
    exact h4.symm
  have hanti : hA.eigenvalues₀ 1 ≤ hA.eigenvalues₀ 0 := hA.eigenvalues₀_antitone (by decide)
  rcases mul_eq_zero.mp hprod with h0 | h1
  · linarith
  · exact ⟨by linarith, h1⟩

private theorem top_proj_fin_two_of_eigenvalues₀ {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (he0 : hA.eigenvalues₀ 0 = 25) (he1 : hA.eigenvalues₀ 1 = 0) :
    hA.eigenvectorInterval 0 0 * (hA.eigenvectorInterval 0 0)ᵀ = (25 : ℝ)⁻¹ • A := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c := finCongr (Fintype.card_fin 2).symm
  have hspec := hA.spectral_theorem
  have hdiag_coe : (RCLike.ofReal ∘ hA.eigenvalues : Fin 2 → ℝ) = hA.eigenvalues := rfl
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, Unitary.coe_star,
    star_real_eq_transpose, hdiag_coe] at hspec
  have hA_eq : A = (25 : ℝ) • (hA.eigenvectorInterval 0 0 * (hA.eigenvectorInterval 0 0)ᵀ) := by
    ext i₁ i₂
    have hentry : A i₁ i₂ = ∑ j : Fin 2,
        (hA.eigenvectorBasis j).ofLp i₁ * hA.eigenvalues j *
          (hA.eigenvectorBasis j).ofLp i₂ := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i₁ i₂) hspec
      rw [Matrix.mul_apply] at h0
      exact h0.trans <| Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_diagonal, transpose_apply, IsHermitian.eigenvectorUnitary_apply,
          IsHermitian.eigenvectorUnitary_apply]
    let f : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦
      (hA.eigenvectorBasis₀ k).ofLp i₁ * hA.eigenvalues₀ k * (hA.eigenvectorBasis₀ k).ofLp i₂
    have hreindex : (∑ j : Fin 2, (hA.eigenvectorBasis j).ofLp i₁ * hA.eigenvalues j *
        (hA.eigenvectorBasis j).ofLp i₂) = ∑ k : Fin 2, f (c k) := by
      calc (∑ j : Fin 2, (hA.eigenvectorBasis j).ofLp i₁ * hA.eigenvalues j *
              (hA.eigenvectorBasis j).ofLp i₂)
          = ∑ k : Fin (Fintype.card (Fin 2)), f k := by
            rw [← e.sum_comp]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [e, f]
            rw [hA.eigenvectorBasis₀_apply k, hA.eigenvalues_apply_equivOfCardEq k]
        _ = ∑ k : Fin 2, f (c k) := (c.sum_comp f).symm
    have hrhs : (((25 : ℝ) •
          (hA.eigenvectorInterval 0 0 * (hA.eigenvectorInterval 0 0)ᵀ)) i₁ i₂) =
        25 * ((hA.eigenvectorBasis₀ 0).ofLp i₁ * (hA.eigenvectorBasis₀ 0).ofLp i₂) := by
      let z0 : Fin ((0 : Fin (Fintype.card (Fin 2))).val + 1 -
          (0 : Fin (Fintype.card (Fin 2))).val) := ⟨0, by simp⟩
      have huniv : (Finset.univ : Finset (Fin ((0 : Fin (Fintype.card (Fin 2))).val + 1 -
          (0 : Fin (Fintype.card (Fin 2))).val))) = {z0} := by
        ext j
        refine iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Fin.ext ?_))
        have hj := j.isLt; dsimp [z0] at hj ⊢; omega
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, huniv, Finset.sum_singleton,
        transpose_apply, IsHermitian.eigenvectorInterval_apply,
        IsHermitian.eigenvectorInterval_apply]
      rfl
    change A i₁ i₂ =
      ((25 : ℝ) • (hA.eigenvectorInterval 0 0 * (hA.eigenvectorInterval 0 0)ᵀ)) i₁ i₂
    rw [hentry, hreindex, Fin.sum_univ_two, hrhs]
    have hc0 : c 0 = 0 := rfl
    have hc1 : c 1 = 1 := rfl
    simp only [f, hc0, hc1, he0, he1]
    ring
  conv_rhs => rw [hA_eq]
  rw [smul_smul]; norm_num

/-- **Sharp `2 × 2` Davis–Kahan witness**: on `S = diagonal ![25, 0]` and
`Stilde = !![16, 12; 12, 9]`, both have descending eigenvalues `25` and `0`,
`spectralNorm (S - Stilde) = 15`, `sin θ = 3 / 5`, and `Matrix.davisKahan_sinTheta_le` holds
with exact equality `3 / 5 = 15 / 25`. -/
theorem davisKahan_fin_two_sharp_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![25, 0]
    let Stilde : Matrix (Fin 2) (Fin 2) ℝ := !![16, 12; 12, 9]
    ∃ (hS : S.IsHermitian) (hSt : Stilde.IsHermitian),
      hS.eigenvalues₀ 0 = 25 ∧ hS.eigenvalues₀ 1 = 0 ∧
      hSt.eigenvalues₀ 0 = 25 ∧ hSt.eigenvalues₀ 1 = 0 ∧
      spectralNorm (S - Stilde) = 15 ∧
      spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval 0 0)
        (hSt.eigenvectorInterval 0 0)) = 3 / 5 ∧
      spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval 0 0)
        (hSt.eigenvectorInterval 0 0)) =
        spectralNorm (S - Stilde) / (hS.eigenvalues₀ 0 - hSt.eigenvalues₀ 1) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![25, 0]
  let Stilde : Matrix (Fin 2) (Fin 2) ℝ := !![16, 12; 12, 9]
  have hS : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hSt : Stilde.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Stilde]
  have hSeig := eigenvalues₀_fin_two_of_trace_det hS
    (by simp [S, Matrix.trace, Fin.sum_univ_two]) (by simp [S])
  have hSteig := eigenvalues₀_fin_two_of_trace_det hSt
    (by simp [Stilde, Matrix.trace, Fin.sum_univ_two]; norm_num)
    (by simp [Stilde, Matrix.det_fin_two]; norm_num)
  have hdiff_norm : spectralNorm (S - Stilde) = 15 := by
    refine (sq_eq_sq₀ (spectralNorm_nonneg _) (by norm_num)).mp ?_
    rw [← spectralNorm_transpose_mul_self]
    have hsq : (S - Stilde)ᵀ * (S - Stilde) = (225 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, Stilde, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hnorm1 : spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← diagonal_one]
      exact le_antisymm (spectralNorm_diagonal_le zero_le_one fun _ ↦ by norm_num)
        (by simpa using le_spectralNorm_diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) 0)
    rw [hsq, spectralNorm_smul, hnorm1]; norm_num
  have hsin_eq : spectralNorm (sinCanonicalAngleDiag (hS.eigenvectorInterval 0 0)
      (hSt.eigenvectorInterval 0 0)) = 3 / 5 := by
    rw [spectralNorm_sinCanonicalAngleDiag_eq_proj_sub
      (hS.isOrthonormalCols_eigenvectorInterval 0 0)
      (hSt.isOrthonormalCols_eigenvectorInterval 0 0),
      top_proj_fin_two_of_eigenvalues₀ hS hSeig.1 hSeig.2,
      top_proj_fin_two_of_eigenvalues₀ hSt hSteig.1 hSteig.2,
      ← smul_sub, spectralNorm_smul, hdiff_norm]
    norm_num
  refine ⟨hS, hSt, hSeig.1, hSeig.2, hSteig.1, hSteig.2, hdiff_norm, hsin_eq, ?_⟩
  rw [hsin_eq, hdiff_norm, hSeig.1, hSteig.2]; norm_num

end SharpWitness

end Matrix
