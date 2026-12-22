module

public import PaperLib.Analysis.InnerProductSpace.FiniteRieszSystem

/-!
# Truncated Eigendecomposition Regularization and Variational Optimality

This module formalizes truncated eigendecomposition (TEIG) regularization for continuous linear
operators `K : H →L[ℝ] EuclideanSpace ℝ (Fin N)` on a real Hilbert space `H`, proving the Penrose
identities for the truncated diagonal pseudoinverse, the implicit Riesz-representer formula,
constrained variational optimality, and the spectral residual-norm identity.

## Main declarations

* TEIG algebra, implicit expansion, variational optimality, and residual identity
  (`thm:teig-variational-residual`):
  `ContinuousLinearMap.teigCoeff`, `ContinuousLinearMap.truncDiag`,
  `ContinuousLinearMap.truncDiagPinv`, `ContinuousLinearMap.truncDiag_mul_pinv_mul_self`,
  `ContinuousLinearMap.truncDiagPinv_mul_self_mul_pinv`,
  `ContinuousLinearMap.isHermitian_truncDiag_mul_pinv`,
  `ContinuousLinearMap.isHermitian_truncDiagPinv_mul`,
  `ContinuousLinearMap.teigCoeff_eq_eigMatrix_mul_truncDiagPinv`,
  `ContinuousLinearMap.teigCoeff_isLeastSquares_truncGram`,
  `ContinuousLinearMap.norm_spectralSqrtFactor_teigCoeff_le`,
  `ContinuousLinearMap.norm_spectralSqrtFactor_teigCoeff_eq_iff`,
  `ContinuousLinearMap.teigSol`, `ContinuousLinearMap.teigSol_eq_sum_rieszRepresenter`,
  `ContinuousLinearMap.norm_teigSol_sq`,
  `ContinuousLinearMap.norm_teigSol_eq_norm_spectralSqrtFactor`,
  `ContinuousLinearMap.norm_teigSol_sq_eq_dotProduct_gramMatrix`,
  `ContinuousLinearMap.norm_teigSol_mono`, `ContinuousLinearMap.norm_teigSol_le_moorePenrose`,
  `ContinuousLinearMap.apply_teigSol_eq_gramMatrix_mulVec`,
  `ContinuousLinearMap.norm_residual_teigSol_sq`,
  `ContinuousLinearMap.norm_residual_teigSol_antitone`,
  `ContinuousLinearMap.teigSol_full`, `ContinuousLinearMap.apply_teigSol_full`,
  `ContinuousLinearMap.norm_sub_teigSol_eq`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace Matrix

namespace ContinuousLinearMap


/-! ### Truncated eigendecomposition (TEIG), variational optimality, and residual identity -/

section TEIGAlgebra

variable {N : ℕ}

/-- Truncated eigendecomposition (TEIG) coefficient vector retaining modes `ℓ.val < κ`. -/
noncomputable def teigCoeff (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ), (⟪u ℓ, g⟫_ℝ / lam ℓ) • u ℓ

/-- Definitional unfolding of `teigCoeff`. -/
theorem teigCoeff_def (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) :
    teigCoeff lam u κ g =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ), (⟪u ℓ, g⟫_ℝ / lam ℓ) • u ℓ := rfl

/-- Truncated diagonal matrix `Λ_κ`. -/
def truncDiag (lam : Fin N → ℝ) (κ : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun ℓ : Fin N ↦ if ℓ.val < κ then lam ℓ else 0)

/-- Diagonal entry formula for `truncDiag`. -/
@[simp]
theorem truncDiag_apply_diag (lam : Fin N → ℝ) (κ : ℕ) (ℓ : Fin N) :
    truncDiag lam κ ℓ ℓ = if ℓ.val < κ then lam ℓ else 0 :=
  Matrix.diagonal_apply_eq _ _

/-- Moore–Penrose pseudoinverse `Λ_κ†` of `truncDiag lam κ`. -/
noncomputable def truncDiagPinv (lam : Fin N → ℝ) (κ : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun ℓ : Fin N ↦ if ℓ.val < κ then (lam ℓ)⁻¹ else 0)

/-- Diagonal entry formula for `truncDiagPinv`. -/
@[simp]
theorem truncDiagPinv_apply_diag (lam : Fin N → ℝ) (κ : ℕ) (ℓ : Fin N) :
    truncDiagPinv lam κ ℓ ℓ = if ℓ.val < κ then (lam ℓ)⁻¹ else 0 :=
  Matrix.diagonal_apply_eq _ _

/-- First Penrose equation for `truncDiag`: `Λ_κ * Λ_κ† * Λ_κ = Λ_κ`. -/
theorem truncDiag_mul_pinv_mul_self {lam : Fin N → ℝ} {κ : ℕ}
    (hne : ∀ ℓ : Fin N, ℓ.val < κ → lam ℓ ≠ 0) :
    truncDiag lam κ * truncDiagPinv lam κ * truncDiag lam κ = truncDiag lam κ := by
  rw [truncDiag, truncDiagPinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext ℓ
  by_cases hℓ : ℓ.val < κ
  · simp [hℓ, mul_inv_cancel₀ (hne ℓ hℓ)]
  · simp [hℓ]

/-- Second Penrose equation for `truncDiag`: `Λ_κ† * Λ_κ * Λ_κ† = Λ_κ†`. -/
theorem truncDiagPinv_mul_self_mul_pinv {lam : Fin N → ℝ} {κ : ℕ}
    (hne : ∀ ℓ : Fin N, ℓ.val < κ → lam ℓ ≠ 0) :
    truncDiagPinv lam κ * truncDiag lam κ * truncDiagPinv lam κ = truncDiagPinv lam κ := by
  rw [truncDiag, truncDiagPinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext ℓ
  by_cases hℓ : ℓ.val < κ
  · simp [hℓ, inv_mul_cancel₀ (hne ℓ hℓ)]
  · simp [hℓ]

/-- Third Penrose equation for `truncDiag`: `Λ_κ * Λ_κ†` is symmetric. -/
theorem isHermitian_truncDiag_mul_pinv (lam : Fin N → ℝ) (κ : ℕ) :
    (truncDiag lam κ * truncDiagPinv lam κ).IsHermitian := by
  rw [truncDiag, truncDiagPinv, Matrix.diagonal_mul_diagonal]
  exact Matrix.isHermitian_diagonal _

/-- Fourth Penrose equation for `truncDiag`: `Λ_κ† * Λ_κ` is symmetric. -/
theorem isHermitian_truncDiagPinv_mul (lam : Fin N → ℝ) (κ : ℕ) :
    (truncDiagPinv lam κ * truncDiag lam κ).IsHermitian := by
  rw [truncDiag, truncDiagPinv, Matrix.diagonal_mul_diagonal]
  exact Matrix.isHermitian_diagonal _

/-- Matrix form of the TEIG coefficient vector: `c^{(κ)} = U Λ_κ† Uᵀ g`. -/
theorem teigCoeff_eq_eigMatrix_mul_truncDiagPinv (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) :
    (teigCoeff lam u κ g).ofLp =
      (eigMatrix u * truncDiagPinv lam κ * (eigMatrix u)ᵀ) *ᵥ g.ofLp := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hmid : truncDiagPinv lam κ *ᵥ ((eigMatrix u)ᵀ *ᵥ g.ofLp) =
      fun ℓ : Fin N ↦ if ℓ.val < κ then ⟪u ℓ, g⟫_ℝ / lam ℓ else 0 := by
    ext ℓ; rw [truncDiagPinv, Matrix.mulVec_diagonal, transpose_eigMatrix_mulVec]
    split_ifs <;> simp [div_eq_inv_mul]
  rw [hmid]
  have hvec := eigMatrix_mulVec_eq_sum u
    (fun ℓ : Fin N ↦ if ℓ.val < κ then ⟪u ℓ, g⟫_ℝ / lam ℓ else 0)
  have hteig : teigCoeff lam u κ g =
      ∑ ℓ : Fin N, (if ℓ.val < κ then ⟪u ℓ, g⟫_ℝ / lam ℓ else 0) • u ℓ := by
    rw [teigCoeff, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> simp
  rw [hteig, ← hvec]

/-- Inner product of `u ℓ` with `teigCoeff lam u κ g`. -/
theorem inner_eigvec_teigCoeff (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) (ℓ : Fin N) :
    ⟪u ℓ, teigCoeff lam u κ g⟫_ℝ = if ℓ.val < κ then ⟪u ℓ, g⟫_ℝ / lam ℓ else 0 := by
  rw [teigCoeff, inner_sum]; simp_rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal]
  by_cases hℓ : ℓ.val < κ <;> simp [hℓ]

private lemma norm_sq_parseval (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N)) : ‖v‖ ^ 2 = ∑ ℓ : Fin N, ⟪u ℓ, v⟫_ℝ ^ 2 := by
  rw [← u.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [OrthonormalBasis.repr_apply_apply]

private lemma norm_sq_truncGram_sub (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g c : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
        (lam ℓ * ⟪u ℓ, c⟫_ℝ - ⟪u ℓ, g⟫_ℝ) ^ 2 +
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ¬ ℓ.val < κ), ⟪u ℓ, g⟫_ℝ ^ 2 := by
  rw [norm_sq_parseval u]
  have hcoord : ∀ ℓ : Fin N,
      ⟪u ℓ, WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g⟫_ℝ =
      (if ℓ.val < κ then lam ℓ * ⟪u ℓ, c⟫_ℝ else 0) - ⟪u ℓ, g⟫_ℝ := fun ℓ ↦ by
    rw [inner_sub_right]; congr 1; rw [← transpose_eigMatrix_mulVec]
    have hmul : (eigMatrix u)ᵀ *ᵥ ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) =
        truncDiag lam κ *ᵥ ((eigMatrix u)ᵀ *ᵥ c.ofLp) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        transpose_mul_eigMatrix, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    change ((eigMatrix u)ᵀ *ᵥ
      ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp)) ℓ = _
    rw [hmul, truncDiag, Matrix.mulVec_diagonal, transpose_eigMatrix_mulVec]; split_ifs <;> simp
  simp_rw [hcoord]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin N ↦ ℓ.val < κ)]
  congr 1
  · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [(Finset.mem_filter.mp hℓ).2]
  · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [(Finset.mem_filter.mp hℓ).2]

private lemma sum_truncGram_teigCoeff_eq_zero {lam : Fin N → ℝ}
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
      (lam ℓ * ⟪u ℓ, teigCoeff lam u κ g⟫_ℝ - ⟪u ℓ, g⟫_ℝ) ^ 2 = 0 :=
  Finset.sum_eq_zero fun ℓ hℓ ↦ by
    have hℓlt : ℓ.val < κ := (Finset.mem_filter.mp hℓ).2
    rw [inner_eigvec_teigCoeff, ite_eq_left hℓlt, mul_div_cancel₀ _ (hpos ℓ hℓlt).ne', sub_self,
      zero_pow (by norm_num)]

/-- Variational optimality (part 1): `teigCoeff lam u κ g` minimizes `‖G_κ c - g‖₂`. -/
theorem teigCoeff_isLeastSquares_truncGram {lam : Fin N → ℝ}
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ)
    (g c : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ
        (teigCoeff lam u κ g).ofLp) - g‖ ≤
      ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ := by
  have hsq :
      ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ
          (teigCoeff lam u κ g).ofLp) - g‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ ^ 2 := by
    rw [norm_sq_truncGram_sub, norm_sq_truncGram_sub, sum_truncGram_teigCoeff_eq_zero u hpos g,
      zero_add]
    linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ))
      (fun ℓ _ ↦ sq_nonneg (lam ℓ * ⟪u ℓ, c⟫_ℝ - ⟪u ℓ, g⟫_ℝ))]
  nlinarith [norm_nonneg (WithLp.toLp 2
      ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ (teigCoeff lam u κ g).ofLp) - g),
    norm_nonneg (WithLp.toLp 2
      ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g)]

private lemma inner_eq_of_isLeastSquares_truncGram {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) {g c : EuclideanSpace ℝ (Fin N)}
    (hmin : ∀ d : EuclideanSpace ℝ (Fin N),
      ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ ≤
        ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ d.ofLp) - g‖)
    {ℓ : Fin N} (hℓ : ℓ.val < κ) : ⟪u ℓ, c⟫_ℝ = ⟪u ℓ, g⟫_ℝ / lam ℓ := by
  have hsq :
      ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ
          (teigCoeff lam u κ g).ofLp) - g‖ ^ 2 :=
    by nlinarith [hmin (teigCoeff lam u κ g), norm_nonneg (WithLp.toLp 2
      ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g)]
  rw [norm_sq_truncGram_sub, norm_sq_truncGram_sub, sum_truncGram_teigCoeff_eq_zero u hpos g,
    zero_add] at hsq
  have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < κ),
      (lam j * ⟪u j, c⟫_ℝ - ⟪u j, g⟫_ℝ) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0
    ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩)
  exact eq_div_of_mul_eq (hpos ℓ hℓ).ne' (by linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)])

/-- Variational optimality (part 2): among least-squares minimizers of `G_κ c ≈ g`,
`teigCoeff lam u κ g` minimizes `‖L c‖₂`. -/
theorem norm_spectralSqrtFactor_teigCoeff_le {lam : Fin N → ℝ}
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) {g c : EuclideanSpace ℝ (Fin N)}
    (hmin : ∀ d : EuclideanSpace ℝ (Fin N),
      ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ ≤
        ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ d.ofLp) - g‖) :
    ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (teigCoeff lam u κ g).ofLp)‖ ≤
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c.ofLp)‖ := by
  have hsq :
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (teigCoeff lam u κ g).ofLp)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, spectralSqrtFactor_mulVec_apply]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    change (Real.sqrt (lam ℓ) * ⟪u ℓ, teigCoeff lam u κ g⟫_ℝ) ^ 2 ≤
      (Real.sqrt (lam ℓ) * ⟪u ℓ, c⟫_ℝ) ^ 2
    by_cases hℓ : ℓ.val < κ
    · rw [inner_eigvec_teigCoeff, ite_eq_left hℓ,
        inner_eq_of_isLeastSquares_truncGram (fun j _ ↦ hpos j) hmin hℓ]
    · rw [inner_eigvec_teigCoeff, ite_eq_right hℓ, mul_zero, zero_pow (by norm_num)]
      exact sq_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (teigCoeff lam u κ g).ofLp)),
    norm_nonneg (WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c.ofLp))]

/-- Uniqueness in the TEIG variational characterization. -/
theorem norm_spectralSqrtFactor_teigCoeff_eq_iff {lam : Fin N → ℝ}
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) {g c : EuclideanSpace ℝ (Fin N)}
    (hmin : ∀ d : EuclideanSpace ℝ (Fin N),
      ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ c.ofLp) - g‖ ≤
        ‖WithLp.toLp 2 ((eigMatrix u * truncDiag lam κ * (eigMatrix u)ᵀ) *ᵥ d.ofLp) - g‖) :
    ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c.ofLp)‖ =
        ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (teigCoeff lam u κ g).ofLp)‖ ↔
      c = teigCoeff lam u κ g := by
  refine ⟨fun heq ↦ ?_, fun hc ↦ hc ▸ rfl⟩
  have hsq :
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ c.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (teigCoeff lam u κ g).ofLp)‖ ^ 2 :=
    congrArg (· ^ 2) heq
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    spectralSqrtFactor_mulVec_apply] at hsq
  have hdiff : ∑ ℓ : Fin N,
      ((Real.sqrt (lam ℓ) * ⟪u ℓ, c⟫_ℝ) ^ 2 -
        (Real.sqrt (lam ℓ) * ⟪u ℓ, teigCoeff lam u κ g⟫_ℝ) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hsq
  have hnonneg : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ (Real.sqrt (lam ℓ) * ⟪u ℓ, c⟫_ℝ) ^ 2 -
        (Real.sqrt (lam ℓ) * ⟪u ℓ, teigCoeff lam u κ g⟫_ℝ) ^ 2 := fun ℓ _ ↦ by
    by_cases hℓ : ℓ.val < κ
    · rw [inner_eigvec_teigCoeff, ite_eq_left hℓ,
        inner_eq_of_isLeastSquares_truncGram (fun j _ ↦ hpos j) hmin hℓ, sub_self]
    · rw [inner_eigvec_teigCoeff, ite_eq_right hℓ, mul_zero, zero_pow (by norm_num), sub_zero]
      exact sq_nonneg _
  have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
  apply u.repr.injective; ext ℓ; simp only [OrthonormalBasis.repr_apply_apply]
  by_cases hℓ : ℓ.val < κ
  · rw [inner_eigvec_teigCoeff, ite_eq_left hℓ,
      inner_eq_of_isLeastSquares_truncGram (fun j _ ↦ hpos j) hmin hℓ]
  · have h0 := hzero_each ℓ (Finset.mem_univ ℓ)
    rw [inner_eigvec_teigCoeff, ite_eq_right hℓ, mul_zero, zero_pow (by norm_num), sub_zero] at h0
    have hinner0 : ⟪u ℓ, c⟫_ℝ = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp h0)).resolve_left (Real.sqrt_pos.mpr (hpos ℓ)).ne'
    rw [inner_eigvec_teigCoeff, ite_eq_right hℓ, hinner0]

end TEIGAlgebra

section TEIG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ}
variable (K : H →L[ℝ] EuclideanSpace ℝ (Fin N))

/-- Truncated eigendecomposition (TEIG) regularized solution in `H` retaining modes `ℓ.val < κ`. -/
noncomputable def teigSol (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) : H :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
    orthoCoeff lam u g ℓ • K.orthoRiesz lam u ℓ

/-- Definitional unfolding of `K.teigSol`. -/
theorem teigSol_def (lam : Fin N → ℝ)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) :
    K.teigSol lam u κ g =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
        orthoCoeff lam u g ℓ • K.orthoRiesz lam u ℓ := rfl

/-- Implicit Riesz expansion of `K.teigSol lam u κ g`. -/
theorem teigSol_eq_sum_rieszRepresenter {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K.teigSol lam u κ g = ∑ j : Fin N, (teigCoeff lam u κ g) j • K.rieszRepresenter j := by
  calc
    K.teigSol lam u κ g
      = ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
          ∑ j : Fin N, ((⟪u ℓ, g⟫_ℝ / lam ℓ) * u ℓ j) • K.rieszRepresenter j := by
        rw [teigSol]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓpos : 0 < lam ℓ := hpos ℓ (Finset.mem_filter.mp hℓ).2
        rw [K.orthoRiesz_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [smul_smul, orthoCoeff_apply, div_mul_div_comm, Real.mul_self_sqrt hℓpos.le,
            div_mul_eq_mul_div]
    _ = ∑ j : Fin N, ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
          ((⟪u ℓ, g⟫_ℝ / lam ℓ) * u ℓ j) • K.rieszRepresenter j := Finset.sum_comm
    _ = ∑ j : Fin N, (teigCoeff lam u κ g) j • K.rieszRepresenter j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [teigCoeff, Finset.sum_smul]

/-- Squared Hilbert-space norm of the TEIG solution. -/
theorem norm_teigSol_sq {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.teigSol lam u κ g‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ), (orthoCoeff lam u g ℓ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, teigSol, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_sum]
  have hkpos : 0 < lam k := hpos k (Finset.mem_filter.mp hk).2
  have hterm : ∀ h ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
      ⟪orthoCoeff lam u g k • K.orthoRiesz lam u k,
        orthoCoeff lam u g h • K.orthoRiesz lam u h⟫_ℝ =
      if k = h then (orthoCoeff lam u g k) ^ 2 else 0 := fun h hh ↦ by
    have hhpos : 0 < lam h := hpos h (Finset.mem_filter.mp hh).2
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      K.inner_orthoRiesz_eq hspec hkpos hhpos]
    split_ifs with hkh
    · subst hkh; ring
    · ring
  rw [Finset.sum_congr rfl hterm]; simp [hk]

/-- The Hilbert-space norm of `K.teigSol lam u κ g` equals `‖L c^{(κ)}‖₂`. -/
theorem norm_teigSol_eq_norm_spectralSqrtFactor {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hnn : ∀ ℓ : Fin N, 0 ≤ lam ℓ)
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.teigSol lam u κ g‖ =
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (teigCoeff lam u κ g).ofLp)‖ := by
  rw [K.teigSol_eq_sum_rieszRepresenter hpos g,
    K.norm_sum_rieszRepresenter_eq_norm_spectralSqrtFactor hspec hnn]

/-- The squared norm of `K.teigSol lam u κ g` equals the Gram quadratic form. -/
theorem norm_teigSol_sq_eq_dotProduct_gramMatrix {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.teigSol lam u κ g‖ ^ 2 =
      (teigCoeff lam u κ g).ofLp ⬝ᵥ (K.gramMatrix *ᵥ (teigCoeff lam u κ g).ofLp) := by
  rw [K.teigSol_eq_sum_rieszRepresenter hpos g, K.norm_sum_rieszRepresenter_sq]

/-- Monotonicity of the TEIG solution norm in `κ`. -/
theorem norm_teigSol_mono {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {κ₁ κ₂ : ℕ} (hle : κ₁ ≤ κ₂) (hpos : ∀ ℓ : Fin N, ℓ.val < κ₂ → 0 < lam ℓ)
    (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.teigSol lam u κ₁ g‖ ≤ ‖K.teigSol lam u κ₂ g‖ := by
  have hsq : ‖K.teigSol lam u κ₁ g‖ ^ 2 ≤ ‖K.teigSol lam u κ₂ g‖ ^ 2 := by
    rw [K.norm_teigSol_sq hspec (fun ℓ hℓ ↦ hpos ℓ (lt_of_lt_of_le hℓ hle)) g,
      K.norm_teigSol_sq hspec hpos g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 hle⟩) (fun _ _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (K.teigSol lam u κ₁ g), norm_nonneg (K.teigSol lam u κ₂ g)]

/-- Every TEIG solution has norm at most `‖K.moorePenrose K.isClosed_range_fin g‖`. -/
theorem norm_teigSol_le_moorePenrose {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (κ : ℕ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K.teigSol lam u κ g‖ ≤ ‖K.moorePenrose K.isClosed_range_fin g‖ := by
  have hsq : ‖K.teigSol lam u κ g‖ ^ 2 ≤ ‖K.moorePenrose K.isClosed_range_fin g‖ ^ 2 := by
    rw [K.norm_teigSol_sq hspec (fun ℓ _ ↦ hpos ℓ) g,
      K.norm_moorePenrose_eq_norm_orthoCoeff hspec hpos g, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ ℓ : Fin N, ‖(WithLp.toLp 2 (orthoCoeff lam u g)) ℓ‖ ^ 2 =
        (orthoCoeff lam u g ℓ) ^ 2 := fun ℓ ↦ by
      change ‖orthoCoeff lam u g ℓ‖ ^ 2 = (orthoCoeff lam u g ℓ) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun ℓ : Fin N ↦ ℓ.val < κ) Finset.univ) (fun _ _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (K.teigSol lam u κ g),
    norm_nonneg (K.moorePenrose K.isClosed_range_fin g)]

/-- Applying `K` to `K.teigSol lam u κ g` multiplies `teigCoeff lam u κ g` by `K.gramMatrix`. -/
theorem apply_teigSol_eq_gramMatrix_mulVec {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K (K.teigSol lam u κ g) = WithLp.toLp 2 (K.gramMatrix *ᵥ (teigCoeff lam u κ g).ofLp) := by
  rw [K.teigSol_eq_sum_rieszRepresenter hpos g, K.apply_sum_rieszRepresenter]

/-- Explicit action of `K` on the TEIG solution. -/
theorem apply_teigSol_eq_sum {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K (K.teigSol lam u κ g) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ), ⟪u ℓ, g⟫_ℝ • u ℓ := by
  rw [teigSol, map_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓpos : 0 < lam ℓ := hpos ℓ (Finset.mem_filter.mp hℓ).2
  rw [map_smul, K.apply_orthoRiesz hspec hℓpos, smul_smul, orthoCoeff_apply,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hℓpos).ne']

/-- Residual-norm identity for TEIG. -/
theorem norm_residual_teigSol_sq {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖K (K.teigSol lam u κ g) - g‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ κ ≤ ℓ.val), ⟪u ℓ, g⟫_ℝ ^ 2 := by
  rw [norm_sq_parseval u]
  have hcoord : ∀ ℓ : Fin N, ⟪u ℓ, K (K.teigSol lam u κ g) - g⟫_ℝ =
      if ℓ.val < κ then 0 else -⟪u ℓ, g⟫_ℝ := fun ℓ ↦ by
    rw [inner_sub_right, K.apply_teigSol_eq_sum hspec hpos g, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal]
    by_cases hℓ : ℓ.val < κ <;> simp [hℓ]
  simp_rw [hcoord]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin N ↦ ℓ.val < κ)]
  have h1 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < κ),
      (if ℓ.val < κ then (0 : ℝ) else -⟪u ℓ, g⟫_ℝ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by simp [(Finset.mem_filter.mp hℓ).2]
  rw [h1, zero_add, show Finset.univ.filter (fun ℓ : Fin N ↦ ¬ ℓ.val < κ) =
    Finset.univ.filter (fun ℓ : Fin N ↦ κ ≤ ℓ.val) by ext ℓ; simp [not_lt]]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [not_lt.mpr (Finset.mem_filter.mp hℓ).2]

/-- Antitonicity of the TEIG residual norm in `κ`. -/
theorem norm_residual_teigSol_antitone {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    {κ₁ κ₂ : ℕ} (hle : κ₁ ≤ κ₂) (hpos : ∀ ℓ : Fin N, ℓ.val < κ₂ → 0 < lam ℓ)
    (g : EuclideanSpace ℝ (Fin N)) :
    ‖K (K.teigSol lam u κ₂ g) - g‖ ≤ ‖K (K.teigSol lam u κ₁ g) - g‖ := by
  have hsq : ‖K (K.teigSol lam u κ₂ g) - g‖ ^ 2 ≤ ‖K (K.teigSol lam u κ₁ g) - g‖ ^ 2 := by
    rw [K.norm_residual_teigSol_sq hspec hpos g,
      K.norm_residual_teigSol_sq hspec (fun ℓ hℓ ↦ hpos ℓ (lt_of_lt_of_le hℓ hle)) g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans hle (Finset.mem_filter.mp hℓ).2⟩) (fun _ _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (K (K.teigSol lam u κ₂ g) - g),
    norm_nonneg (K (K.teigSol lam u κ₁ g) - g)]

/-- At full truncation `κ = N`, `K.teigSol lam u N g = K.moorePenrose K.isClosed_range_fin g`. -/
theorem teigSol_full {lam : Fin N → ℝ} {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K.teigSol lam u N g = K.moorePenrose K.isClosed_range_fin g := by
  rw [K.moorePenrose_eq_sum_orthoRiesz hspec hpos g, teigSol,
    show Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < N) = Finset.univ by ext ℓ; simp]

/-- At full truncation `κ = N`, `K (K.teigSol lam u N g) = g`. -/
theorem apply_teigSol_full {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hpos : ∀ ℓ : Fin N, 0 < lam ℓ) (g : EuclideanSpace ℝ (Fin N)) :
    K (K.teigSol lam u N g) = g := by
  rw [K.apply_teigSol_eq_sum hspec (fun ℓ _ ↦ hpos ℓ) g,
    show Finset.univ.filter (fun ℓ : Fin N ↦ ℓ.val < N) = Finset.univ by ext ℓ; simp]
  exact u.sum_repr' g

/-- Error-norm identity: `‖(∑ j, c j • η_j) - f^{(κ)}‖ = ‖L (c - c^{(κ)})‖₂`. -/
theorem norm_sub_teigSol_eq {lam : Fin N → ℝ}
    {u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))}
    (hspec : ∀ ℓ : Fin N, K.gramMatrix *ᵥ (u ℓ).ofLp = lam ℓ • (u ℓ).ofLp)
    (hnn : ∀ ℓ : Fin N, 0 ≤ lam ℓ)
    {κ : ℕ} (hpos : ∀ ℓ : Fin N, ℓ.val < κ → 0 < lam ℓ)
    (c : Fin N → ℝ) (g : EuclideanSpace ℝ (Fin N)) :
    ‖(∑ j : Fin N, c j • K.rieszRepresenter j) - K.teigSol lam u κ g‖ =
      ‖WithLp.toLp 2 (spectralSqrtFactor lam u *ᵥ (c - (teigCoeff lam u κ g).ofLp))‖ := by
  rw [K.teigSol_eq_sum_rieszRepresenter hpos g, ← Finset.sum_sub_distrib]
  have hsub : ∑ j : Fin N, (c j • K.rieszRepresenter j -
        (teigCoeff lam u κ g) j • K.rieszRepresenter j) =
      ∑ j : Fin N, (c - (teigCoeff lam u κ g).ofLp) j • K.rieszRepresenter j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, sub_smul]
  rw [hsub]
  exact K.norm_sum_rieszRepresenter_eq_norm_spectralSqrtFactor hspec hnn _

end TEIG


end ContinuousLinearMap
