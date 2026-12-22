module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operator Golub–Kahan Bidiagonalization on Finite-Dimensional Real Hilbert Spaces

Operator-form Golub–Kahan lower bidiagonalization (GKB) for linear maps `T : X →ₗ[ℝ] Y` between
finite-dimensional real inner product spaces, proved under standard Lean axioms:

1. **Transpose of rectangular `k × (k + 1)` upper bidiagonal matrices
   (`(Matrix.rectUpperBidiag γ δSub)ᵀ`)**: off-band vanishing, lower bidiagonality, top `k × k`
   restriction to `Matrix.lowerBidiag`, and injectivity of
   `(rectUpperBidiag γ δSub)ᵀ.toEuclideanLin` whenever every main-diagonal entry `γ j` is nonzero.
2. **Operator Golub–Kahan bidiagonalization (`LinearMap.gkbState`, `LinearMap.gkbU`,
   `LinearMap.gkbV`, `LinearMap.gkbDelta`, `LinearMap.gkbGamma`)**: 0-indexed operator-adjoint
   recurrence starting from `b : Y`, unconditional unnormalized two-term identities, and isometric
   equivariance under `eX : X' ≃ₗᵢ[ℝ] X` and `eY : Y' ≃ₗᵢ[ℝ] Y`.
3. **Orthonormality, Krylov subspaces, and finite termination (`LinearMap.gkbTerminateStep`)**:
   orthonormality of `gkbU` and `gkbV` prior to breakdown, span equalities and `OrthonormalBasis`
   constructors for the normal-operator Krylov subspaces, termination in at most
   `min (Module.finrank ℝ X) (Module.finrank ℝ Y)` steps with `gkbTerminateStep_eq_zero_iff`, and
   a concrete two-step rank-`2` witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Matrix.transpose_rectUpperBidiag_apply_of_ne`,
  `Matrix.isLowerBidiagonal_transpose_rectUpperBidiag`,
  `Matrix.transpose_rectUpperBidiag_submatrix_castSucc`,
  `Matrix.injective_mulVec_transpose_rectUpperBidiag`,
  `Matrix.injective_toEuclideanLin_transpose_rectUpperBidiag`.
* `LinearMap.gkbState`, `LinearMap.gkbU`, `LinearMap.gkbV`, `LinearMap.gkbDelta`,
  `LinearMap.gkbGamma`, `LinearMap.gkbDelta_succ_smul_gkbU_succ`,
  `LinearMap.gkbGamma_succ_smul_gkbV_succ`.
* `LinearMap.gkbDelta_comp_linearIsometryEquiv`, `LinearMap.gkbGamma_comp_linearIsometryEquiv`,
  `LinearMap.map_gkbU_comp_linearIsometryEquiv`, `LinearMap.map_gkbV_comp_linearIsometryEquiv`.
* `LinearMap.orthonormal_gkbV`, `LinearMap.orthonormal_gkbU`,
  `LinearMap.span_gkbV_eq_krylovSubspace`, `LinearMap.span_gkbU_eq_krylovSubspace`,
  `LinearMap.gkbVOrthonormalBasis`, `LinearMap.gkbUOrthonormalBasis`,
  `LinearMap.exists_gkbGamma_mul_gkbDelta_eq_zero`, `LinearMap.gkbTerminateStep`,
  `LinearMap.gkbTerminateStep_eq_zero_iff`, `LinearMap.exists_gkb_orthonormal_fin_two`.

## References

* Haibo Li, *Krylov iterative methods for linear least squares problems with linear equality
  constraints*, arXiv:2501.01655 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

/-! ### 1. Transpose of rectangular `k × (k + 1)` upper bidiagonal matrices -/

namespace Matrix

section TransposeRectUpperBidiagZero

variable {R : Type*} [Zero R] {k : ℕ}

/-- Off-band entries of `(Matrix.rectUpperBidiag γ δSub)ᵀ` vanish whenever `i ≠ j.castSucc`
and `i ≠ j.succ`. -/
theorem transpose_rectUpperBidiag_apply_of_ne (γ δSub : Fin k → R) {i : Fin (k + 1)} {j : Fin k}
    (h₁ : i ≠ j.castSucc) (h₂ : i ≠ j.succ) :
    (rectUpperBidiag γ δSub)ᵀ i j = 0 :=
  rectUpperBidiag_apply_of_ne γ δSub ⟨fun h ↦ h₁ (Fin.ext h), fun h ↦ h₂ (Fin.ext h)⟩

/-- `(Matrix.rectUpperBidiag γ δSub)ᵀ` is lower bidiagonal. -/
theorem isLowerBidiagonal_transpose_rectUpperBidiag (γ δSub : Fin k → R) :
    (rectUpperBidiag γ δSub)ᵀ.IsLowerBidiagonal :=
  isLowerBidiagonal_transpose_iff.mpr (isUpperBidiagonal_rectUpperBidiag γ δSub)

/-- Top `k`-row restriction of `(Matrix.rectUpperBidiag γ δSub)ᵀ` equals `Matrix.lowerBidiag`. -/
theorem transpose_rectUpperBidiag_submatrix_castSucc (γ δSub : Fin k → R) :
    (rectUpperBidiag γ δSub)ᵀ.submatrix Fin.castSucc id =
      lowerBidiag γ (fun r : Fin (k - 1) ↦ δSub ⟨r, by omega⟩) := by
  ext i j; simp only [submatrix_apply, transpose_apply, id_eq]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · obtain rfl : i = j := Fin.ext hij; simp
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · rw [(Fin.ext (by simp [hsub]) : i.castSucc = j.succ), rectUpperBidiag_apply_succ,
        lowerBidiag_apply_of_eq_add_one _ _ hsub]
    · rw [rectUpperBidiag_apply_of_ne _ _ ⟨hij, hsub⟩, lowerBidiag_apply_ne _ _ ⟨hij, hsub⟩]

end TransposeRectUpperBidiagZero

section TransposeRectUpperBidiagInjective

/-- Over a field, `mulVec` by `(rectUpperBidiag γ δSub)ᵀ` is injective whenever every
main-diagonal entry `γ j` is nonzero, regardless of whether any subdiagonal entry vanishes. -/
theorem injective_mulVec_transpose_rectUpperBidiag {K : Type*} [Field K] {k : ℕ}
    {γ δSub : Fin k → K} (hγ : ∀ j : Fin k, γ j ≠ 0) :
    Function.Injective (rectUpperBidiag γ δSub)ᵀ.mulVec := by
  intro x y hxy
  let L := lowerBidiag γ (fun r : Fin (k - 1) ↦ δSub ⟨r, by omega⟩)
  have hLx : L *ᵥ x = L *ᵥ y := by
    dsimp only [L]; rw [← transpose_rectUpperBidiag_submatrix_castSucc]
    ext i; simpa [mulVec, dotProduct] using congrFun hxy i.castSucc
  have hdet : IsUnit L.det :=
    (isUnit_iff_isUnit_det L).mp (isUnit_lowerBidiag_iff.mpr fun j ↦ (hγ j).isUnit)
  calc x = L⁻¹ *ᵥ (L *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    _ = L⁻¹ *ᵥ (L *ᵥ y) := by rw [hLx]
    _ = y := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- Over `𝕜` (`[RCLike 𝕜]`), `(rectUpperBidiag γ δSub)ᵀ.toEuclideanLin` is injective whenever
every main-diagonal entry `γ j` is nonzero, even if `δSub` vanishes at the last index. -/
theorem injective_toEuclideanLin_transpose_rectUpperBidiag {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {γ δSub : Fin k → 𝕜} (hγ : ∀ j : Fin k, γ j ≠ 0) :
    Function.Injective (rectUpperBidiag γ δSub)ᵀ.toEuclideanLin := fun _ _ hxy ↦
  WithLp.ofLp_injective 2 <| injective_mulVec_transpose_rectUpperBidiag hγ
    (congrArg (WithLp.ofLp (p := 2)) hxy)

end TransposeRectUpperBidiagInjective

end Matrix

/-! ### 2. Operator Golub–Kahan bidiagonalization -/

namespace LinearMap

section OperatorGKB

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma norm_smul_inv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : ‖x‖ ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx]

/-- State recursion `(u_i, v_i, δ_i, γ_i)` of 0-indexed operator Golub–Kahan lower
bidiagonalization for `T : X →ₗ[ℝ] Y` and right-hand side `b : Y`. -/
noncomputable def gkbState (T : X →ₗ[ℝ] Y) (b : Y) : ℕ → Y × X × ℝ × ℝ
  | 0 => let u₀ := ‖b‖⁻¹ • b; let s₀ := T.adjoint u₀; (u₀, ‖s₀‖⁻¹ • s₀, ‖b‖, ‖s₀‖)
  | i + 1 =>
      let st := T.gkbState b i; let r := T st.2.1 - st.2.2.2 • st.1
      let δ' := ‖r‖; let u' := δ'⁻¹ • r; let s := T.adjoint u' - δ' • st.2.1
      (u', ‖s‖⁻¹ • s, δ', ‖s‖)

/-- Definitional unfolding of `LinearMap.gkbState` at `0` and `i + 1`. -/
theorem gkbState_def (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbState b 0 = (‖b‖⁻¹ • b, ‖T.adjoint (‖b‖⁻¹ • b)‖⁻¹ • T.adjoint (‖b‖⁻¹ • b),
      ‖b‖, ‖T.adjoint (‖b‖⁻¹ • b)‖) ∧
    ∀ i : ℕ, T.gkbState b (i + 1) =
      let st := T.gkbState b i; let r := T st.2.1 - st.2.2.2 • st.1
      let δ' := ‖r‖; let u' := δ'⁻¹ • r; let s := T.adjoint u' - δ' • st.2.1
      (u', ‖s‖⁻¹ • s, δ', ‖s‖) := ⟨by rfl, fun _ ↦ by rfl⟩

@[simp] theorem gkbState_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbState b 0 = (‖b‖⁻¹ • b, ‖T.adjoint (‖b‖⁻¹ • b)‖⁻¹ • T.adjoint (‖b‖⁻¹ • b),
      ‖b‖, ‖T.adjoint (‖b‖⁻¹ • b)‖) := by rfl

@[simp] theorem gkbState_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbState b (i + 1) =
      let st := T.gkbState b i; let r := T st.2.1 - st.2.2.2 • st.1
      let δ' := ‖r‖; let u' := δ'⁻¹ • r; let s := T.adjoint u' - δ' • st.2.1
      (u', ‖s‖⁻¹ • s, δ', ‖s‖) := by rfl

/-- Left Golub–Kahan bidiagonalization vector sequence `u_i : Y` for `(T, b)`. -/
noncomputable def gkbU (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : Y := (T.gkbState b i).1

/-- Right Golub–Kahan bidiagonalization vector sequence `v_i : X` for `(T, b)`. -/
noncomputable def gkbV (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : X := (T.gkbState b i).2.1

/-- Left normalization scalar sequence `δ_i : ℝ` (`δ₀ = ‖b‖`, `δ_{i+1}` subdiagonal). -/
noncomputable def gkbDelta (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ := (T.gkbState b i).2.2.1

/-- Right normalization scalar sequence `γ_i : ℝ` (main diagonal). -/
noncomputable def gkbGamma (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ := (T.gkbState b i).2.2.2

/-- Definitional projection formula for `LinearMap.gkbU`. -/
theorem gkbU_def (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : T.gkbU b i = (T.gkbState b i).1 := by rfl

/-- Definitional projection formula for `LinearMap.gkbV`. -/
theorem gkbV_def (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : T.gkbV b i = (T.gkbState b i).2.1 := by rfl

/-- Definitional projection formula for `LinearMap.gkbDelta`. -/
theorem gkbDelta_def (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbDelta b i = (T.gkbState b i).2.2.1 := by rfl

/-- Definitional projection formula for `LinearMap.gkbGamma`. -/
theorem gkbGamma_def (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbGamma b i = (T.gkbState b i).2.2.2 := by rfl

@[simp, grind =] theorem gkbDelta_zero (T : X →ₗ[ℝ] Y) (b : Y) : T.gkbDelta b 0 = ‖b‖ := by rfl

@[simp, grind =] theorem gkbU_zero (T : X →ₗ[ℝ] Y) (b : Y) : T.gkbU b 0 = ‖b‖⁻¹ • b := by rfl

@[simp] theorem gkbGamma_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbGamma b 0 = ‖T.adjoint (‖b‖⁻¹ • b)‖ := by rfl

@[simp] theorem gkbV_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbV b 0 = ‖T.adjoint (‖b‖⁻¹ • b)‖⁻¹ • T.adjoint (‖b‖⁻¹ • b) := by rfl

@[simp] theorem gkbDelta_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbDelta b (i + 1) = ‖T (T.gkbV b i) - T.gkbGamma b i • T.gkbU b i‖ := by rfl

@[simp] theorem gkbU_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbU b (i + 1) = ‖T (T.gkbV b i) - T.gkbGamma b i • T.gkbU b i‖⁻¹ •
      (T (T.gkbV b i) - T.gkbGamma b i • T.gkbU b i) := by rfl

@[simp] theorem gkbGamma_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbGamma b (i + 1) =
      ‖T.adjoint (T.gkbU b (i + 1)) - T.gkbDelta b (i + 1) • T.gkbV b i‖ := by rfl

@[simp] theorem gkbV_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbV b (i + 1) = ‖T.adjoint (T.gkbU b (i + 1)) - T.gkbDelta b (i + 1) • T.gkbV b i‖⁻¹ •
      (T.adjoint (T.gkbU b (i + 1)) - T.gkbDelta b (i + 1) • T.gkbV b i) := by rfl

/-- Every scalar `T.gkbDelta b i` is nonnegative. -/
theorem gkbDelta_nonneg (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : 0 ≤ T.gkbDelta b i := by
  cases i <;> exact norm_nonneg _

/-- Every scalar `T.gkbGamma b i` is nonnegative. -/
theorem gkbGamma_nonneg (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : 0 ≤ T.gkbGamma b i := by
  cases i <;> exact norm_nonneg _

/-- Whenever `T.gkbDelta b i ≠ 0`, the left vector `T.gkbU b i` has unit norm. -/
theorem norm_gkbU_of_ne_zero {T : X →ₗ[ℝ] Y} {b : Y} {i : ℕ} (h : T.gkbDelta b i ≠ 0) :
    ‖T.gkbU b i‖ = 1 := by
  cases i <;> [rw [gkbU_zero]; rw [gkbU_succ]] <;> exact norm_inv_norm_smul (by simpa using h)

/-- Whenever `T.gkbGamma b i ≠ 0`, the right vector `T.gkbV b i` has unit norm. -/
theorem norm_gkbV_of_ne_zero {T : X →ₗ[ℝ] Y} {b : Y} {i : ℕ} (h : T.gkbGamma b i ≠ 0) :
    ‖T.gkbV b i‖ = 1 := by
  cases i <;> [rw [gkbV_zero]; rw [gkbV_succ]] <;> exact norm_inv_norm_smul (by simpa using h)

/-- If `T.gkbDelta b i = 0`, then `T.gkbU b i = 0`. -/
theorem gkbU_eq_zero_of_eq_zero {T : X →ₗ[ℝ] Y} {b : Y} {i : ℕ} (h : T.gkbDelta b i = 0) :
    T.gkbU b i = 0 := by
  cases i <;> [rw [gkbU_zero, ← T.gkbDelta_zero b]; rw [gkbU_succ, ← T.gkbDelta_succ b]] <;>
    rw [h, inv_zero, zero_smul]

/-- If `T.gkbGamma b i = 0`, then `T.gkbV b i = 0`. -/
theorem gkbV_eq_zero_of_eq_zero {T : X →ₗ[ℝ] Y} {b : Y} {i : ℕ} (h : T.gkbGamma b i = 0) :
    T.gkbV b i = 0 := by
  cases i <;> [rw [gkbV_zero, ← T.gkbGamma_zero b]; rw [gkbV_succ, ← T.gkbGamma_succ b]] <;>
    rw [h, inv_zero, zero_smul]

/-- Unconditional initial alignment identity `δ₀ • u₀ = b`. -/
theorem gkbDelta_zero_smul_gkbU_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbDelta b 0 • T.gkbU b 0 = b := norm_smul_inv_norm b

/-- Unconditional initial adjoint identity `γ₀ • v₀ = T.adjoint u₀`. -/
theorem gkbGamma_zero_smul_gkbV_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbGamma b 0 • T.gkbV b 0 = T.adjoint (T.gkbU b 0) :=
  norm_smul_inv_norm (T.adjoint (T.gkbU b 0))

/-- Unconditional forward Golub–Kahan recurrence `δ_{i+1} • u_{i+1} = T v_i - γ_i • u_i`, valid
even when `δ_{i+1} = 0`. -/
theorem gkbDelta_succ_smul_gkbU_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbDelta b (i + 1) • T.gkbU b (i + 1) = T (T.gkbV b i) - T.gkbGamma b i • T.gkbU b i :=
  norm_smul_inv_norm (T (T.gkbV b i) - T.gkbGamma b i • T.gkbU b i)

/-- Unconditional adjoint Golub–Kahan recurrence
`γ_{i+1} • v_{i+1} = T.adjoint u_{i+1} - δ_{i+1} • v_i`, valid even when `γ_{i+1} = 0`. -/
theorem gkbGamma_succ_smul_gkbV_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.gkbGamma b (i + 1) • T.gkbV b (i + 1) =
      T.adjoint (T.gkbU b (i + 1)) - T.gkbDelta b (i + 1) • T.gkbV b i :=
  norm_smul_inv_norm (T.adjoint (T.gkbU b (i + 1)) - T.gkbDelta b (i + 1) • T.gkbV b i)

end OperatorGKB

/-! ### 3. Isometric equivariance of operator Golub–Kahan bidiagonalization -/

section Equivariance

variable {X Y X' Y' : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [FiniteDimensional ℝ X']
  [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [FiniteDimensional ℝ Y']

private lemma adjoint_comp_linearIsometryEquiv_apply (T : X →ₗ[ℝ] Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (u' : Y') :
    (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).adjoint u' = eX.symm (T.adjoint (eY u')) := by
  refine ext_inner_left ℝ fun x' ↦ ?_
  calc ⟪x', (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).adjoint u'⟫_ℝ
      = ⟪eY.symm (T (eX x')), u'⟫_ℝ := by simp [LinearMap.adjoint_inner_right]
    _ = ⟪T (eX x'), eY u'⟫_ℝ := by simpa using (eY.inner_map_map (eY.symm (T (eX x'))) u').symm
    _ = ⟪eX x', T.adjoint (eY u')⟫_ℝ := (T.adjoint_inner_right _ _).symm
    _ = ⟪x', eX.symm (T.adjoint (eY u'))⟫_ℝ := by
          simpa using (eX.symm.inner_map_map (eX x') (T.adjoint (eY u'))).symm

private lemma gkbState_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbU (eY.symm b) i = eY.symm (T.gkbU b i) ∧
      (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbV (eY.symm b) i = eX.symm (T.gkbV b i) ∧
      (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbDelta (eY.symm b) i = T.gkbDelta b i ∧
      (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbGamma (eY.symm b) i = T.gkbGamma b i := by
  set T' := eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap with hT'; set b' := eY.symm b
  induction i with
  | zero =>
    have hδ : T'.gkbDelta b' 0 = T.gkbDelta b 0 := eY.symm.norm_map b
    have hu : T'.gkbU b' 0 = eY.symm (T.gkbU b 0) := by
      rw [gkbU_zero, gkbU_zero, eY.symm.norm_map, map_smul]
    have hs : T'.adjoint (T'.gkbU b' 0) = eX.symm (T.adjoint (T.gkbU b 0)) := by
      rw [hu, hT', adjoint_comp_linearIsometryEquiv_apply, eY.apply_symm_apply]
    have hγ : T'.gkbGamma b' 0 = T.gkbGamma b 0 := by
      rw [T'.gkbGamma_zero b', ← T'.gkbU_zero b', hs, eX.symm.norm_map,
        T.gkbGamma_zero b, ← T.gkbU_zero b]
    have hv : T'.gkbV b' 0 = eX.symm (T.gkbV b 0) := by
      rw [T'.gkbV_zero b', ← T'.gkbGamma_zero b', ← T'.gkbU_zero b', hγ, hs, ← map_smul,
        T.gkbV_zero b, ← T.gkbGamma_zero b, ← T.gkbU_zero b]
    exact ⟨hu, hv, hδ, hγ⟩
  | succ i ih =>
    rcases ih with ⟨hu, hv, hδ, hγ⟩
    have hr : T' (T'.gkbV b' i) - T'.gkbGamma b' i • T'.gkbU b' i =
        eY.symm (T (T.gkbV b i) - T.gkbGamma b i • T.gkbU b i) := by
      have hTv : T' (T'.gkbV b' i) = eY.symm (T (T.gkbV b i)) := by rw [hv, hT']; simp
      rw [hTv, hu, hγ, map_sub, map_smul]
    have hδ' : T'.gkbDelta b' (i + 1) = T.gkbDelta b (i + 1) := by
      rw [gkbDelta_succ, gkbDelta_succ, hr, eY.symm.norm_map]
    have hu' : T'.gkbU b' (i + 1) = eY.symm (T.gkbU b (i + 1)) := by
      rw [T'.gkbU_succ b' i, ← T'.gkbDelta_succ b' i, hδ', hr, ← map_smul,
        T.gkbU_succ b i, ← T.gkbDelta_succ b i]
    have hs' : T'.adjoint (T'.gkbU b' (i + 1)) - T'.gkbDelta b' (i + 1) • T'.gkbV b' i =
        eX.symm (T.adjoint (T.gkbU b (i + 1)) - T.gkbDelta b (i + 1) • T.gkbV b i) := by
      rw [hu', hT', adjoint_comp_linearIsometryEquiv_apply, eY.apply_symm_apply, hδ', hv,
        map_sub, map_smul]
    have hγ' : T'.gkbGamma b' (i + 1) = T.gkbGamma b (i + 1) := by
      rw [gkbGamma_succ, gkbGamma_succ, hs', eX.symm.norm_map]
    have hv' : T'.gkbV b' (i + 1) = eX.symm (T.gkbV b (i + 1)) := by
      rw [T'.gkbV_succ b' i, ← T'.gkbGamma_succ b' i, hγ', hs', ← map_smul,
        T.gkbV_succ b i, ← T.gkbGamma_succ b i]
    exact ⟨hu', hv', hδ', hγ'⟩

/-- Isometric invariance of `gkbDelta` under domain and codomain linear isometries. -/
theorem gkbDelta_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbDelta (eY.symm b) i = T.gkbDelta b i :=
  (gkbState_comp_linearIsometryEquiv T b eX eY i).2.2.1

/-- Isometric invariance of `gkbGamma` under domain and codomain linear isometries. -/
theorem gkbGamma_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbGamma (eY.symm b) i = T.gkbGamma b i :=
  (gkbState_comp_linearIsometryEquiv T b eX eY i).2.2.2

/-- Pullback isometric equivariance of `gkbU` under domain and codomain linear isometries. -/
theorem gkbU_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbU (eY.symm b) i = eY.symm (T.gkbU b i) :=
  (gkbState_comp_linearIsometryEquiv T b eX eY i).1

/-- Isometric equivariance of `gkbU` (`eY`-pushforward form). -/
theorem map_gkbU_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    eY ((eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbU (eY.symm b) i) = T.gkbU b i := by
  rw [gkbU_comp_linearIsometryEquiv, eY.apply_symm_apply]

/-- Pullback isometric equivariance of `gkbV` under domain and codomain linear isometries. -/
theorem gkbV_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    (eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbV (eY.symm b) i = eX.symm (T.gkbV b i) :=
  (gkbState_comp_linearIsometryEquiv T b eX eY i).2.1

/-- Isometric equivariance of `gkbV` (`eX`-pushforward form). -/
theorem map_gkbV_comp_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (eY : Y' ≃ₗᵢ[ℝ] Y) (i : ℕ) :
    eX ((eY.symm.toLinearMap ∘ₗ T ∘ₗ eX.toLinearMap).gkbV (eY.symm b) i) = T.gkbV b i := by
  rw [gkbV_comp_linearIsometryEquiv, eX.apply_symm_apply]

/-- Right-isometry invariance of `gkbDelta` for `T ∘ₗ eX.toLinearMap`. -/
@[simp, grind =] theorem gkbDelta_comp_right_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (i : ℕ) : (T ∘ₗ eX.toLinearMap).gkbDelta b i = T.gkbDelta b i :=
  gkbDelta_comp_linearIsometryEquiv T b eX (LinearIsometryEquiv.refl ℝ Y) i

/-- Right-isometry invariance of `gkbGamma` for `T ∘ₗ eX.toLinearMap`. -/
@[simp, grind =] theorem gkbGamma_comp_right_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (i : ℕ) : (T ∘ₗ eX.toLinearMap).gkbGamma b i = T.gkbGamma b i :=
  gkbGamma_comp_linearIsometryEquiv T b eX (LinearIsometryEquiv.refl ℝ Y) i

/-- Right-isometry invariance of `gkbU` for `T ∘ₗ eX.toLinearMap`. -/
@[simp, grind =] theorem gkbU_comp_right_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (i : ℕ) : (T ∘ₗ eX.toLinearMap).gkbU b i = T.gkbU b i :=
  map_gkbU_comp_linearIsometryEquiv T b eX (LinearIsometryEquiv.refl ℝ Y) i

/-- Right-isometry pullback formula for `gkbV` of `T ∘ₗ eX.toLinearMap`. -/
theorem gkbV_comp_right_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (i : ℕ) : (T ∘ₗ eX.toLinearMap).gkbV b i = eX.symm (T.gkbV b i) :=
  gkbV_comp_linearIsometryEquiv T b eX (LinearIsometryEquiv.refl ℝ Y) i

/-- Right-isometry pushforward identity `eX ((T ∘ₗ eX).gkbV b i) = T.gkbV b i`. -/
@[simp, grind =] theorem map_gkbV_comp_right_linearIsometryEquiv (T : X →ₗ[ℝ] Y) (b : Y)
    (eX : X' ≃ₗᵢ[ℝ] X) (i : ℕ) : eX ((T ∘ₗ eX.toLinearMap).gkbV b i) = T.gkbV b i :=
  map_gkbV_comp_linearIsometryEquiv T b eX (LinearIsometryEquiv.refl ℝ Y) i

end Equivariance

/-! ### 4. Orthonormality, Krylov subspaces, and finite termination -/

section KrylovAndTermination

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma gkb_inner_orth_aux (T : X →ₗ[ℝ] Y) (b : Y) :
    ∀ n : ℕ, (∀ i ≤ n, T.gkbDelta b i ≠ 0) → (∀ i < n, T.gkbGamma b i ≠ 0) →
      (∀ i j, i < j → j ≤ n → ⟪T.gkbU b i, T.gkbU b j⟫_ℝ = 0) ∧
      (∀ i j, i < j → j < n → ⟪T.gkbV b i, T.gkbV b j⟫_ℝ = 0) ∧
      (T.gkbGamma b n ≠ 0 → ∀ i < n, ⟪T.gkbV b i, T.gkbV b n⟫_ℝ = 0)
  | 0, _, _ => ⟨by omega, by omega, fun _ _ hi ↦ by omega⟩
  | n + 1, hδ, hγ => by
    have ih := gkb_inner_orth_aux T b n (fun i hi ↦ hδ i (by omega)) (fun i hi ↦ hγ i (by omega))
    have hγn : T.gkbGamma b n ≠ 0 := hγ n (Nat.lt_succ_self n)
    have hVn : ∀ i < n, ⟪T.gkbV b i, T.gkbV b n⟫_ℝ = 0 := ih.2.2 hγn
    have hB : ∀ i j, i < j → j < n + 1 → ⟪T.gkbV b i, T.gkbV b j⟫_ℝ = 0 := fun i j hij hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
      · exact ih.2.1 i j hij hjn
      · exact hVn i hij
    have hUn1 : ∀ i < n + 1, ⟪T.gkbU b i, T.gkbU b (n + 1)⟫_ℝ = 0 := fun i hi ↦ by
      have hδn1 : T.gkbDelta b (n + 1) ≠ 0 := hδ (n + 1) le_rfl
      suffices h : ⟪T.gkbU b i, T.gkbDelta b (n + 1) • T.gkbU b (n + 1)⟫_ℝ = 0 by
        rwa [real_inner_smul_right, mul_eq_zero, or_iff_right hδn1] at h
      rw [gkbDelta_succ_smul_gkbU_succ, inner_sub_right, ← T.adjoint_inner_left,
        real_inner_smul_right]
      cases i with
      | zero =>
        rw [← gkbGamma_zero_smul_gkbV_zero, real_inner_smul_left]
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_gkbV_of_ne_zero hγn,
            norm_gkbU_of_ne_zero (hδ 0 (Nat.zero_le _))]; ring
        · rw [hVn 0 hn0, ih.1 0 n hn0 le_rfl]; ring
      | succ m =>
        have hadj : T.adjoint (T.gkbU b (m + 1)) =
            T.gkbGamma b (m + 1) • T.gkbV b (m + 1) + T.gkbDelta b (m + 1) • T.gkbV b m := by
          rw [gkbGamma_succ_smul_gkbV_succ, sub_add_cancel]
        rw [hadj, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hmn | hmn
        · rw [hVn (m + 1) hmn, hVn m (by omega), ih.1 (m + 1) n hmn le_rfl]; ring
        · subst hmn
          rw [hVn m (Nat.lt_succ_self m), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            norm_gkbV_of_ne_zero hγn, norm_gkbU_of_ne_zero (hδ (m + 1) (Nat.le_succ _))]; ring
    have hA : ∀ i j, i < j → j ≤ n + 1 → ⟪T.gkbU b i, T.gkbU b j⟫_ℝ = 0 := fun i j hij hj ↦ by
      rcases Nat.le_iff_lt_or_eq.mp hj with hjn | rfl
      · exact ih.1 i j hij (by omega)
      · exact hUn1 i hij
    refine ⟨hA, hB, fun hγn1 i hi ↦ ?_⟩
    suffices h : ⟪T.gkbV b i, T.gkbGamma b (n + 1) • T.gkbV b (n + 1)⟫_ℝ = 0 by
      rwa [real_inner_smul_right, mul_eq_zero, or_iff_right hγn1] at h
    have hTv : T (T.gkbV b i) =
        T.gkbDelta b (i + 1) • T.gkbU b (i + 1) + T.gkbGamma b i • T.gkbU b i := by
      rw [gkbDelta_succ_smul_gkbU_succ, sub_add_cancel]
    rw [gkbGamma_succ_smul_gkbV_succ, inner_sub_right, T.adjoint_inner_right, hTv,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | rfl
    · rw [hUn1 (i + 1) (Nat.succ_lt_succ hin), hUn1 i (by omega), hVn i hin]; ring
    · rw [hUn1 i (Nat.lt_succ_self i), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_gkbU_of_ne_zero (hδ (i + 1) le_rfl), norm_gkbV_of_ne_zero hγn]; ring

/-- Orthonormality of the first `m` left GKB vectors under `∀ i < m, δ_i ≠ 0` and
`∀ i, i + 1 < m → γ_i ≠ 0` (covering both `m = k` and `m = k + 1` when `δ_k ≠ 0`). -/
theorem orthonormal_gkbU_of_ne_zero {T : X →ₗ[ℝ] Y} {b : Y} {m : ℕ}
    (hδ : ∀ i < m, T.gkbDelta b i ≠ 0) (hγ : ∀ i, i + 1 < m → T.gkbGamma b i ≠ 0) :
    Orthonormal ℝ (fun i : Fin m ↦ T.gkbU b i) := by
  cases m with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
  | succ n =>
    have horth := (gkb_inner_orth_aux T b n
      (fun i hi ↦ hδ i (Nat.lt_succ_of_le hi)) (fun i hi ↦ hγ i (Nat.succ_lt_succ hi))).1
    refine ⟨fun i ↦ norm_gkbU_of_ne_zero (hδ i i.isLt), fun {i j} hij ↦ ?_⟩
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · exact horth i j hlt (Nat.le_of_lt_succ j.isLt)
    · exact absurd (Fin.ext heq) hij
    · rw [real_inner_comm]; exact horth j i hgt (Nat.le_of_lt_succ i.isLt)

/-- Prior to breakdown (`∀ i < k, γ_i * δ_i ≠ 0`), `(fun i : Fin k ↦ T.gkbU b i)` is
orthonormal. -/
theorem orthonormal_gkbU {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) :
    Orthonormal ℝ (fun i : Fin k ↦ T.gkbU b i) :=
  orthonormal_gkbU_of_ne_zero (fun i hi ↦ right_ne_zero_of_mul (hnb i hi))
    (fun i hi ↦ left_ne_zero_of_mul (hnb i (by omega)))

/-- Prior to breakdown (`∀ i < k, γ_i * δ_i ≠ 0`), `(fun i : Fin k ↦ T.gkbV b i)` is
orthonormal. -/
theorem orthonormal_gkbV {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) :
    Orthonormal ℝ (fun i : Fin k ↦ T.gkbV b i) := by
  cases k with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
  | succ n =>
    have hδ : ∀ i ≤ n, T.gkbDelta b i ≠ 0 :=
      fun i hi ↦ right_ne_zero_of_mul (hnb i (Nat.lt_succ_of_le hi))
    have hγ : ∀ i ≤ n, T.gkbGamma b i ≠ 0 :=
      fun i hi ↦ left_ne_zero_of_mul (hnb i (Nat.lt_succ_of_le hi))
    have haux := gkb_inner_orth_aux T b n hδ (fun i hi ↦ hγ i (Nat.le_of_lt hi))
    have horth : ∀ i j, i < j → j ≤ n → ⟪T.gkbV b i, T.gkbV b j⟫_ℝ = 0 := fun i j hij hj ↦ by
      rcases Nat.le_iff_lt_or_eq.mp hj with hjn | rfl
      · exact haux.2.1 i j hij hjn
      · exact haux.2.2 (hγ j le_rfl) i hij
    refine ⟨fun i ↦ norm_gkbV_of_ne_zero (hγ i (Nat.le_of_lt_succ i.isLt)), fun {i j} hij ↦ ?_⟩
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · exact horth i j hlt (Nat.le_of_lt_succ j.isLt)
    · exact absurd (Fin.ext heq) hij
    · rw [real_inner_comm]; exact horth j i hgt (Nat.le_of_lt_succ i.isLt)

private lemma apply_pow_adjoint_comp_eq (T : X →ₗ[ℝ] Y) (b : Y) :
    ∀ j : ℕ, T (((T.adjoint ∘ₗ T : Module.End ℝ X) ^ j) (T.adjoint b)) =
      ((T ∘ₗ T.adjoint : Module.End ℝ Y) ^ (j + 1)) b
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ' _ j, mul_apply_eq_comp, comp_apply, apply_pow_adjoint_comp_eq T b j,
      pow_succ' _ (j + 1), mul_apply_eq_comp, comp_apply]

private lemma adjoint_apply_pow_comp_adjoint_eq (T : X →ₗ[ℝ] Y) (b : Y) :
    ∀ j : ℕ, T.adjoint (((T ∘ₗ T.adjoint : Module.End ℝ Y) ^ j) b) =
      ((T.adjoint ∘ₗ T : Module.End ℝ X) ^ j) (T.adjoint b)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ' _ j, mul_apply_eq_comp, comp_apply, adjoint_apply_pow_comp_adjoint_eq T b j,
      pow_succ' _ j, mul_apply_eq_comp, comp_apply]

private lemma map_krylovSubspace_adjoint_comp_le (T : X →ₗ[ℝ] Y) (b : Y) (m : ℕ) :
    (Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) m).map T ≤
      Module.End.krylovSubspace (T ∘ₗ T.adjoint) b (m + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; rw [Set.mem_Iio] at hj
  rw [SetLike.mem_coe, apply_pow_adjoint_comp_eq]
  exact Module.End.pow_apply_mem_krylovSubspace (T ∘ₗ T.adjoint) b (Nat.succ_lt_succ hj)

private lemma map_adjoint_krylovSubspace_comp_adjoint_le (T : X →ₗ[ℝ] Y) (b : Y) (m : ℕ) :
    (Module.End.krylovSubspace (T ∘ₗ T.adjoint) b m).map T.adjoint ≤
      Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) m := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; rw [Set.mem_Iio] at hj
  rw [SetLike.mem_coe, adjoint_apply_pow_comp_adjoint_eq]
  exact Module.End.pow_apply_mem_krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) hj

/-- Unconditional Krylov membership of `gkbU` and `gkbV`: at every index `i`, `u_i` lies in
`Module.End.krylovSubspace (T ∘ₗ T.adjoint) b (i + 1)` and `v_i` lies in
`Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) (i + 1)`. -/
theorem gkbU_and_gkbV_mem_krylovSubspace (T : X →ₗ[ℝ] Y) (b : Y) :
    ∀ i : ℕ, T.gkbU b i ∈ Module.End.krylovSubspace (T ∘ₗ T.adjoint) b (i + 1) ∧
      T.gkbV b i ∈ Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) (i + 1)
  | 0 =>
    ⟨by rw [Module.End.krylovSubspace_one, gkbU_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b),
     by rw [Module.End.krylovSubspace_one, gkbV_zero, map_smul, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (T.adjoint b))⟩
  | i + 1 => by
    rcases gkbU_and_gkbV_mem_krylovSubspace T b i with ⟨hu, hv⟩
    have hTv := map_krylovSubspace_adjoint_comp_le T b (i + 1) (Submodule.mem_map_of_mem hv)
    have hu' : T.gkbU b (i + 1) ∈ Module.End.krylovSubspace (T ∘ₗ T.adjoint) b (i + 2) := by
      rw [gkbU_succ]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hTv
        (Submodule.smul_mem _ _
          (Module.End.krylovSubspace_mono (T ∘ₗ T.adjoint) b (Nat.le_succ _) hu)))
    have hTadj := map_adjoint_krylovSubspace_comp_adjoint_le T b (i + 2)
      (Submodule.mem_map_of_mem hu')
    refine ⟨hu', ?_⟩
    rw [gkbV_succ]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hTadj
      (Submodule.smul_mem _ _
        (Module.End.krylovSubspace_mono (T.adjoint ∘ₗ T) (T.adjoint b) (Nat.le_succ _) hv)))

/-- Every right GKB vector `T.gkbV b i` belongs to `LinearMap.range T.adjoint`. -/
theorem gkbV_mem_range_adjoint (T : X →ₗ[ℝ] Y) (b : Y) :
    ∀ i : ℕ, T.gkbV b i ∈ LinearMap.range T.adjoint
  | 0 => by rw [gkbV_zero]; exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  | i + 1 => by
    rw [gkbV_succ]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (gkbV_mem_range_adjoint T b i)))

private lemma finrank_krylovSubspace_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (v : V) (k : ℕ) :
    Module.finrank ℝ (f.krylovSubspace v k) ≤ k := by
  classical
  have heq : ((fun j : ℕ ↦ (f ^ j) v) '' Set.Iio k) =
      ↑(Finset.univ.image fun i : Fin k ↦ (f ^ (i : ℕ)) v) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i, i.isLt, hx⟩⟩
  rw [Module.End.krylovSubspace_def, heq]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq (Finset.card_fin k))

/-- Prior to breakdown (`∀ i < k, γ_i * δ_i ≠ 0`), the span of `{T.gkbV b i | i < k}` equals
`Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k`. -/
theorem span_gkbV_eq_krylovSubspace {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) :
    Submodule.span ℝ (Set.range fun i : Fin k ↦ T.gkbV b i) =
      Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k := by
  have hle : Submodule.span ℝ (Set.range fun i : Fin k ↦ T.gkbV b i) ≤
      Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Module.End.krylovSubspace_mono (T.adjoint ∘ₗ T) (T.adjoint b)
      (Nat.succ_le_of_lt i.isLt) (T.gkbU_and_gkbV_mem_krylovSubspace b i).2
  have hcard :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin k ↦ T.gkbV b i)) = k := by
    rw [finrank_span_eq_card (orthonormal_gkbV hnb).linearIndependent, Fintype.card_fin]
  have hmono := Submodule.finrank_mono hle
  have hub := finrank_krylovSubspace_le (T.adjoint ∘ₗ T) (T.adjoint b) k
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Prior to breakdown (`∀ i < k, γ_i * δ_i ≠ 0`), the span of `{T.gkbU b i | i < k}` equals
`Module.End.krylovSubspace (T ∘ₗ T.adjoint) b k`. -/
theorem span_gkbU_eq_krylovSubspace {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) :
    Submodule.span ℝ (Set.range fun i : Fin k ↦ T.gkbU b i) =
      Module.End.krylovSubspace (T ∘ₗ T.adjoint) b k := by
  have hle : Submodule.span ℝ (Set.range fun i : Fin k ↦ T.gkbU b i) ≤
      Module.End.krylovSubspace (T ∘ₗ T.adjoint) b k := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Module.End.krylovSubspace_mono (T ∘ₗ T.adjoint) b
      (Nat.succ_le_of_lt i.isLt) (T.gkbU_and_gkbV_mem_krylovSubspace b i).1
  have hcard :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin k ↦ T.gkbU b i)) = k := by
    rw [finrank_span_eq_card (orthonormal_gkbU hnb).linearIndependent, Fintype.card_fin]
  have hmono := Submodule.finrank_mono hle
  have hub := finrank_krylovSubspace_le (T ∘ₗ T.adjoint) b k
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

private noncomputable def orthonormalBasisOfSpanEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Submodule ℝ E} {k : ℕ} {f : Fin k → E}
    (hf : Orthonormal ℝ f) (hW : Submodule.span ℝ (Set.range f) = W) :
    OrthonormalBasis (Fin k) ℝ W := by
  let v : Fin k → W := fun i ↦ ⟨f i, hW ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  refine OrthonormalBasis.mk (v := v) (by rwa [← W.subtypeₗᵢ.orthonormal_comp_iff]) ?_
  rintro ⟨x, hx⟩ -
  have hmap : Submodule.span ℝ (Set.range f) =
      (Submodule.span ℝ (Set.range v)).map W.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rcases Submodule.mem_map.mp (hmap ▸ hW ▸ hx) with ⟨y, hy, rfl⟩; exact hy

/-- Orthonormal basis of `Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k` given by
`T.gkbV b i` prior to breakdown. -/
noncomputable def gkbVOrthonormalBasis (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) :
    OrthonormalBasis (Fin k) ℝ (Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k) :=
  orthonormalBasisOfSpanEq (orthonormal_gkbV hnb) (T.span_gkbV_eq_krylovSubspace hnb)

@[simp, grind =] theorem coe_gkbVOrthonormalBasis_apply (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) (i : Fin k) :
    (T.gkbVOrthonormalBasis b hnb i : X) = T.gkbV b i := by
  simp [gkbVOrthonormalBasis, orthonormalBasisOfSpanEq]

/-- Orthonormal basis of `Module.End.krylovSubspace (T ∘ₗ T.adjoint) b k` given by `T.gkbU b i`
prior to breakdown. -/
noncomputable def gkbUOrthonormalBasis (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) :
    OrthonormalBasis (Fin k) ℝ (Module.End.krylovSubspace (T ∘ₗ T.adjoint) b k) :=
  orthonormalBasisOfSpanEq (orthonormal_gkbU hnb) (T.span_gkbU_eq_krylovSubspace hnb)

@[simp, grind =] theorem coe_gkbUOrthonormalBasis_apply (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) (i : Fin k) :
    (T.gkbUOrthonormalBasis b hnb i : Y) = T.gkbU b i := by
  simp [gkbUOrthonormalBasis, orthonormalBasisOfSpanEq]

/-- Operator Golub–Kahan bidiagonalization terminates in at most
`min (Module.finrank ℝ X) (Module.finrank ℝ Y)` steps. -/
theorem exists_gkbGamma_mul_gkbDelta_eq_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    ∃ k ≤ min (Module.finrank ℝ X) (Module.finrank ℝ Y),
      T.gkbGamma b k * T.gkbDelta b k = 0 := by
  set m := min (Module.finrank ℝ X) (Module.finrank ℝ Y)
  by_contra h; push Not at h
  have hnb : ∀ i < m + 1, T.gkbGamma b i * T.gkbDelta b i ≠ 0 :=
    fun i hi ↦ h i (Nat.le_of_lt_succ hi)
  have hX : m + 1 ≤ Module.finrank ℝ X := by
    simpa using (orthonormal_gkbV hnb).linearIndependent.fintype_card_le_finrank
  have hY : m + 1 ≤ Module.finrank ℝ Y := by
    simpa using (orthonormal_gkbU hnb).linearIndependent.fintype_card_le_finrank
  have hm : m + 1 ≤ m := le_min hX hY; omega

/-- The termination step `k_t = min {k : ℕ | T.gkbGamma b k * T.gkbDelta b k = 0}` of operator
Golub–Kahan bidiagonalization for `(T, b)`. -/
noncomputable def gkbTerminateStep (T : X →ₗ[ℝ] Y) (b : Y) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (let ⟨k, _, hk⟩ := T.exists_gkbGamma_mul_gkbDelta_eq_zero b; ⟨k, hk⟩)

/-- Definitional formula for `LinearMap.gkbTerminateStep`. -/
theorem gkbTerminateStep_def (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbTerminateStep b = @Nat.find _ (Classical.decPred _)
      (let ⟨k, _, hk⟩ := T.exists_gkbGamma_mul_gkbDelta_eq_zero b; ⟨k, hk⟩) := by rfl

/-- `T.gkbTerminateStep b` is the least natural number `k` where `T.gkbGamma b k * T.gkbDelta b k`
vanishes. -/
theorem isLeast_gkbTerminateStep (T : X →ₗ[ℝ] Y) (b : Y) :
    IsLeast {k : ℕ | T.gkbGamma b k * T.gkbDelta b k = 0} (T.gkbTerminateStep b) :=
  ⟨@Nat.find_spec _ (Classical.decPred _)
      (let ⟨k, _, hk⟩ := T.exists_gkbGamma_mul_gkbDelta_eq_zero b; ⟨k, hk⟩),
    fun _ hk ↦ @Nat.find_min' _ (Classical.decPred _)
      (let ⟨k, _, hk⟩ := T.exists_gkbGamma_mul_gkbDelta_eq_zero b; ⟨k, hk⟩) _ hk⟩

@[simp, grind =] theorem gkbGamma_mul_gkbDelta_gkbTerminateStep (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbGamma b (T.gkbTerminateStep b) * T.gkbDelta b (T.gkbTerminateStep b) = 0 :=
  (T.isLeast_gkbTerminateStep b).1

/-- For every `i < T.gkbTerminateStep b`, `T.gkbGamma b i * T.gkbDelta b i ≠ 0`. -/
theorem gkbGamma_mul_gkbDelta_ne_zero_of_lt_gkbTerminateStep {T : X →ₗ[ℝ] Y} {b : Y} {i : ℕ}
    (hi : i < T.gkbTerminateStep b) : T.gkbGamma b i * T.gkbDelta b i ≠ 0 :=
  @Nat.find_min _ (Classical.decPred _)
    (let ⟨k, _, hk⟩ := T.exists_gkbGamma_mul_gkbDelta_eq_zero b; ⟨k, hk⟩) _ hi

/-- Minimality of `T.gkbTerminateStep b` among indices `k` with `γ_k * δ_k = 0`. -/
theorem gkbTerminateStep_le_of_eq_zero {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hk : T.gkbGamma b k * T.gkbDelta b k = 0) : T.gkbTerminateStep b ≤ k :=
  (T.isLeast_gkbTerminateStep b).2 hk

/-- `T.gkbTerminateStep b` is bounded above by `min (Module.finrank ℝ X) (Module.finrank ℝ Y)`. -/
theorem gkbTerminateStep_le_min (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbTerminateStep b ≤ min (Module.finrank ℝ X) (Module.finrank ℝ Y) :=
  let ⟨_, hkm, hk0⟩ := T.exists_gkbGamma_mul_gkbDelta_eq_zero b
  (T.gkbTerminateStep_le_of_eq_zero hk0).trans hkm

/-- The termination step `T.gkbTerminateStep b` equals `0` if and only if `T.adjoint b = 0`. -/
@[simp, grind =] theorem gkbTerminateStep_eq_zero_iff {T : X →ₗ[ℝ] Y} {b : Y} :
    T.gkbTerminateStep b = 0 ↔ T.adjoint b = 0 := by
  have h0 : T.gkbTerminateStep b = 0 ↔ T.gkbGamma b 0 * T.gkbDelta b 0 = 0 :=
    ⟨fun h ↦ h ▸ T.gkbGamma_mul_gkbDelta_gkbTerminateStep b,
      fun h ↦ Nat.eq_zero_of_le_zero (T.gkbTerminateStep_le_of_eq_zero h)⟩
  rw [h0, gkbGamma_zero, gkbDelta_zero, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb), one_mul, norm_eq_zero]

/-- Concrete two-step operator Golub–Kahan witness on `EuclideanSpace ℝ (Fin 2)` with
`T.gkbTerminateStep b = 2` and orthonormal right and left Krylov systems of size `2`. -/
theorem exists_gkb_orthonormal_fin_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)),
      T.gkbTerminateStep b = 2 ∧ Orthonormal ℝ (fun i : Fin 2 ↦ T.gkbV b i) ∧
        Orthonormal ℝ (fun i : Fin 2 ↦ T.gkbU b i) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let T := A.toEuclideanLin; let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hadj : T.adjoint = Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnb0 : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hne1 : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hδ0 : T.gkbDelta b 0 = 1 := by rw [T.gkbDelta_zero b, hnb0]
  have hu0 : T.gkbU b 0 = b := by rw [T.gkbU_zero b, hnb0, inv_one, one_smul]
  have hadj_b : T.adjoint b = b := WithLp.ofLp_injective 2 <| by
    ext i; fin_cases i <;>
      simp [hadj, A, b, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hγ0 : T.gkbGamma b 0 = 1 := by rw [T.gkbGamma_zero b, ← T.gkbU_zero b, hu0, hadj_b, hnb0]
  have hv0 : T.gkbV b 0 = b := by
    rw [T.gkbV_zero b, ← T.gkbGamma_zero b, ← T.gkbU_zero b, hγ0, hu0, hadj_b, inv_one, one_smul]
  have hr1 : T (T.gkbV b 0) - T.gkbGamma b 0 • T.gkbU b 0 = e₁ := by
    rw [hv0, hγ0, hu0, one_smul]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [T, A, b, e₁, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hδ1 : T.gkbDelta b 1 = 1 := by rw [T.gkbDelta_succ b 0, hr1, hne1]
  have hu1 : T.gkbU b 1 = e₁ := by rw [T.gkbU_succ b 0, hr1, hne1, inv_one, one_smul]
  have hs1 : T.adjoint (T.gkbU b 1) - T.gkbDelta b 1 • T.gkbV b 0 = (2 : ℝ) • e₁ := by
    rw [hu1, hδ1, hv0, one_smul]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [hadj, A, b, e₁, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hγ1 : T.gkbGamma b 1 = 2 := by
    rw [T.gkbGamma_succ b 0, hs1, norm_smul, Real.norm_eq_abs, hne1]; norm_num
  have hv1 : T.gkbV b 1 = e₁ := by
    rw [T.gkbV_succ b 0, ← T.gkbGamma_succ b 0, hγ1, hs1, smul_smul]; norm_num
  have hr2 : T (T.gkbV b 1) - T.gkbGamma b 1 • T.gkbU b 1 = 0 := by
    rw [hv1, hγ1, hu1]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [T, A, e₁, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hδ2 : T.gkbDelta b 2 = 0 := by rw [T.gkbDelta_succ b 1, hr2, norm_zero]
  have hkt : T.gkbTerminateStep b = 2 := by
    have hle := T.gkbTerminateStep_le_of_eq_zero (k := 2) (by rw [hδ2, mul_zero])
    have hgt := T.gkbGamma_mul_gkbDelta_gkbTerminateStep b
    have h0 : T.gkbTerminateStep b ≠ 0 := fun h ↦ by rw [h, hγ0, hδ0] at hgt; norm_num at hgt
    have h1 : T.gkbTerminateStep b ≠ 1 := fun h ↦ by rw [h, hγ1, hδ1] at hgt; norm_num at hgt
    omega
  have hnb : ∀ i < 2, T.gkbGamma b i * T.gkbDelta b i ≠ 0 :=
    fun i hi ↦ T.gkbGamma_mul_gkbDelta_ne_zero_of_lt_gkbTerminateStep (hi.trans_eq hkt.symm)
  exact ⟨T, b, hkt, T.orthonormal_gkbV hnb, T.orthonormal_gkbU hnb⟩

end KrylovAndTermination

end LinearMap
