module

public import PaperLib.NumericalAnalysis.TimeIntegration.LadyWindermere
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Projector Splitting Integrator and Curvature-Independent Error Bounds

Under standard Lean axioms, this module develops the Lubich–Oseledets (2014) projector splitting
integrator (PSI) for matrix differential equations $\dot W = F(W)$ on
`Matrix (Fin m) (Fin n) ℝ` equipped with the Frobenius norm (`Matrix.Norms.Frobenius`), together
with the curvature-independent local and global error bounds of Kieri–Lubich–Walach (2016,
Theorem 2.1).

## Main declarations

* `NumericalAnalysis.IsProjectorSplittingStep`,
  `NumericalAnalysis.isProjectorSplittingStep_iff`: predicate characterizing one step of size
  `h ≥ 0` from `Y₀ = U₀ * S₀ * V₀ᵀ` to `Y₁ = U₁ * (L (t₀ + h))ᵀ` via the `K`, `S`, and `L`
  substeps.
* `NumericalAnalysis.isProjectorSplittingStep_eq_add_integral`: exact integral representation of
  `Y₁ - U₀ * S₀ * V₀ᵀ` by telescoping the `K`, `S`, and `L` factor flows.
* `NumericalAnalysis.isProjectorSplittingStep_eq_add_smul_of_const`,
  `NumericalAnalysis.isProjectorSplittingStep_eq_flowOfLipschitz_of_const`: exactness of PSI on
  constant tangent matrix fields `F ≡ A`.
* `NumericalAnalysis.norm_one_sub_mul_transpose_mul_one_sub_le_of_rank_residual`: residual density
  lemma showing that a rank-`r` normal-residual bound `‖F Y - Y.lowRankTangentProj (F Y)‖ ≤ ε`
  extends to every `U * S * Vᵀ` with orthonormal `U, V` without requiring invertibility of `S`.
* `NumericalAnalysis.norm_sub_flowOfLipschitz_isProjectorSplittingStep_le`: curvature-independent
  local error bound `‖Y₁ - Φ_h(Y₀)‖ ≤ h * ε + 6 * Λ * B * h ^ 2`.
* `NumericalAnalysis.norm_isProjectorSplittingStep_traj_sub_flowOfLipschitz_le_horizon`:
  horizon-uniform global error bound over `[0, T]` via
  `NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon`.
* `NumericalAnalysis.exists_isProjectorSplittingStep`: unconditional existence of a PSI step for
  any globally Lipschitz vector field `F` via `Matrix.canonicalThinSVD`.
* `NumericalAnalysis.exists_isProjectorSplittingStep_exact_const_witness`,
  `NumericalAnalysis.exists_isProjectorSplittingStep_residual_witness`: nontrivial `2 × 2` rank-`1`
  exactness and sharpness witnesses attaining the residual term `h * ε`.

## References

* Jonas Kusch, Steffen Schotthöfer, Alexandra Walter, *An Augmented Backward-Corrected Projector
  Splitting Integrator for Dynamical Low-Rank Training*, arXiv:2502.03006 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace NumericalAnalysis

/-! ### Private Matrix-Calculus, Frobenius-Projector, and Rank Helpers -/

section PrivateHelpers

private lemma hasDerivAt_frobenius_iff {a b : ℕ}
    (f : ℝ → Matrix (Fin a) (Fin b) ℝ) (f' : Matrix (Fin a) (Fin b) ℝ) (t : ℝ) :
    (@HasDerivAt ℝ _ (Matrix (Fin a) (Fin b) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _
      f f' t) ↔
      HasDerivAt f f' t :=
  Iff.rfl

private lemma hasDerivAt_const_matrix {a b : ℕ} (t : ℝ) (C : Matrix (Fin a) (Fin b) ℝ) :
    HasDerivAt (fun _ : ℝ ↦ C) 0 t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t (C i j)

private lemma hasDerivAt_const_add_id_smul_const {a b : ℕ} (t : ℝ)
    (C₀ C₁ : Matrix (Fin a) (Fin b) ℝ) :
    HasDerivAt (fun s : ℝ ↦ C₀ + s • C₁) C₁ t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simpa using ((hasDerivAt_id t).mul_const (C₁ i j)).const_add (C₀ i j)

private lemma hasDerivAt_mul_left {a b c : ℕ} {f : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {f' : Matrix (Fin a) (Fin b) ℝ} {t : ℝ} (C : Matrix (Fin c) (Fin a) ℝ)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ C * f s) (C * f') t := by
  have hij : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hij k j).const_mul (C i k)

private lemma hasDerivAt_mul_right {a b c : ℕ} {f : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {f' : Matrix (Fin a) (Fin b) ℝ} {t : ℝ} (C : Matrix (Fin b) (Fin c) ℝ)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ f s * C) (f' * C) t := by
  have hij : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) j
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hij i k).mul_const (C k j)

private lemma hasDerivAt_transpose {a b : ℕ} {f : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {f' : Matrix (Fin a) (Fin b) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hf j) i

private lemma continuousOn_matrix_mul {a b c : ℕ}
    {A : ℝ → Matrix (Fin a) (Fin b) ℝ} {B : ℝ → Matrix (Fin b) (Fin c) ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun t ↦ A t * B t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

private lemma continuousOn_matrix_transpose {a b : ℕ}
    {A : ℝ → Matrix (Fin a) (Fin b) ℝ} {s : Set ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun t ↦ (A t)ᵀ) s :=
  continuous_id.matrix_transpose.comp_continuousOn hA

private lemma frobenius_norm_sq_eq_trace {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_mul_left_le_of_orthog_proj {a b : ℕ}
    {P : Matrix (Fin a) (Fin a) ℝ} (hPsymm : Pᵀ = P) (hPidem : P * P = P)
    (A : Matrix (Fin a) (Fin b) ℝ) : ‖P * A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have horth : ((P * A)ᵀ * ((1 - P) * A)).trace = 0 := by
    have hmul : (P * A)ᵀ * ((1 - P) * A) = 0 := by
      calc (P * A)ᵀ * ((1 - P) * A)
          = Aᵀ * (Pᵀ * (1 - P)) * A := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Aᵀ * (P * (1 - P)) * A := by rw [hPsymm]
        _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self, Matrix.mul_zero,
            Matrix.zero_mul]
    rw [hmul, Matrix.trace_zero]
  have horth' : (((1 - P) * A)ᵀ * (P * A)).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact horth
  have hsplit : A = P * A + (1 - P) * A := by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hsq : ‖A‖ ^ 2 = ‖P * A‖ ^ 2 + ‖(1 - P) * A‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    simp only [frobenius_norm_sq_eq_trace, Matrix.transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.trace_add, horth, horth', add_zero, zero_add]
  linarith [sq_nonneg ‖(1 - P) * A‖]

private lemma frobenius_norm_one_sub_mul_left_le_of_orthog_proj {a b : ℕ}
    {P : Matrix (Fin a) (Fin a) ℝ} (hPsymm : Pᵀ = P) (hPidem : P * P = P)
    (A : Matrix (Fin a) (Fin b) ℝ) : ‖(1 - P) * A‖ ≤ ‖A‖ := by
  refine frobenius_norm_mul_left_le_of_orthog_proj ?_ ?_ A
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hPsymm]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPidem]
    abel

private lemma frobenius_norm_mul_right_le_of_orthog_proj {a b : ℕ}
    {Q : Matrix (Fin b) (Fin b) ℝ} (hQsymm : Qᵀ = Q) (hQidem : Q * Q = Q)
    (A : Matrix (Fin a) (Fin b) ℝ) : ‖A * Q‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * Q), Matrix.transpose_mul, hQsymm,
    ← Matrix.frobenius_norm_transpose A]
  exact frobenius_norm_mul_left_le_of_orthog_proj hQsymm hQidem Aᵀ

private lemma frobenius_norm_mul_isOrthonormalCols_left {a b c : ℕ}
    {U : Matrix (Fin a) (Fin b) ℝ} (hU : U.IsOrthonormalCols)
    (A : Matrix (Fin b) (Fin c) ℝ) : ‖U * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U A, Matrix.isOrthonormalCols_iff.mp hU,
    Matrix.one_mul]

private lemma frobenius_norm_mul_transpose_isOrthonormalCols_right {a b c : ℕ}
    {V : Matrix (Fin c) (Fin b) ℝ} (hV : V.IsOrthonormalCols)
    (A : Matrix (Fin a) (Fin b) ℝ) : ‖A * Vᵀ‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * Vᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    frobenius_norm_mul_isOrthonormalCols_left hV, Matrix.frobenius_norm_transpose]

private lemma frobenius_norm_transpose_mul_isOrthonormalCols_le {a b c : ℕ}
    {U : Matrix (Fin a) (Fin b) ℝ} (hU : U.IsOrthonormalCols)
    (A : Matrix (Fin a) (Fin c) ℝ) : ‖Uᵀ * A‖ ≤ ‖A‖ := by
  rw [← frobenius_norm_mul_isOrthonormalCols_left hU (Uᵀ * A), ← Matrix.mul_assoc]
  refine frobenius_norm_mul_left_le_of_orthog_proj ?_ ?_ A
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, Matrix.isOrthonormalCols_iff.mp hU,
      Matrix.one_mul]

private lemma frobenius_norm_mul_isOrthonormalCols_right_le {a b c : ℕ}
    {V : Matrix (Fin c) (Fin b) ℝ} (hV : V.IsOrthonormalCols)
    (A : Matrix (Fin a) (Fin c) ℝ) : ‖A * V‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * V), Matrix.transpose_mul,
    ← Matrix.frobenius_norm_transpose A]
  exact frobenius_norm_transpose_mul_isOrthonormalCols_le hV Aᵀ

private lemma frobenius_norm_mul_proj_left_le {a b c : ℕ} {U : Matrix (Fin a) (Fin b) ℝ}
    (hU : U.IsOrthonormalCols) (A : Matrix (Fin a) (Fin c) ℝ) :
    ‖(U * Uᵀ) * A‖ ≤ ‖A‖ := by
  rw [Matrix.mul_assoc, frobenius_norm_mul_isOrthonormalCols_left hU]
  exact frobenius_norm_transpose_mul_isOrthonormalCols_le hU A

private lemma frobenius_norm_mul_proj_right_le {a b c : ℕ} {V : Matrix (Fin c) (Fin b) ℝ}
    (hV : V.IsOrthonormalCols) (A : Matrix (Fin a) (Fin c) ℝ) :
    ‖A * (V * Vᵀ)‖ ≤ ‖A‖ := by
  rw [← Matrix.mul_assoc, frobenius_norm_mul_transpose_isOrthonormalCols_right hV]
  exact frobenius_norm_mul_isOrthonormalCols_right_le hV A

private lemma norm_sub_le_mul_of_hasDerivAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ γ' : ℝ → E} {a b B : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn γ' (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, ‖γ' t‖ ≤ B)
    {c d : ℝ} (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) (hcd : c ≤ d) :
    ‖γ d - γ c‖ ≤ B * (d - c) := by
  have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hc.1 hd.2
  have hderiv_cd : ∀ t ∈ Set.uIcc c d, HasDerivAt γ (γ' t) t := by
    rw [Set.uIcc_of_le hcd]
    exact fun t ht ↦ hderiv t (hsub ht)
  have hint_cd := (hcont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hcd
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_cd hint_cd]
  have hnorm_int : ‖∫ t in c..d, γ' t‖ ≤ ∫ _ in c..d, B := by
    refine intervalIntegral.norm_integral_le_of_norm_le hcd ?_ intervalIntegrable_const
    filter_upwards with t ht
    exact hbound t (hsub ⟨ht.1.le, ht.2⟩)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hnorm_int

private lemma continuousOn_of_hasDerivAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ γ' : ℝ → E} {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t) :
    ContinuousOn γ (Set.Icc a b) :=
  fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt

private lemma rank_mul_mul_transpose_of_isUnit {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {T : Matrix (Fin r) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hT : IsUnit T) : (U * T * Vᵀ).rank = r := by
  refine le_antisymm ?_ ?_
  · calc (U * T * Vᵀ).rank
        ≤ Vᵀ.rank := Matrix.rank_mul_le_right _ _
      _ = V.rank := Matrix.rank_transpose V
      _ = r := hV.rank_eq
  · have hT_eq : Uᵀ * (U * T * Vᵀ) * V = T := by
      calc Uᵀ * (U * T * Vᵀ) * V
          = (Uᵀ * U) * T * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = T := by
            rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.isOrthonormalCols_iff.mp hV,
              Matrix.one_mul, Matrix.mul_one]
    calc r = (Fintype.card (Fin r)) := (Fintype.card_fin r).symm
      _ = T.rank := (Matrix.rank_of_isUnit T hT).symm
      _ = (Uᵀ * (U * T * Vᵀ) * V).rank := by rw [hT_eq]
      _ ≤ (Uᵀ * (U * T * Vᵀ)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (U * T * Vᵀ).rank := Matrix.rank_mul_le_right _ _

private lemma colProj_isOrthonormalCols_eq {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) : Matrix.colProj U = U * Uᵀ := by
  apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
  change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (Matrix.colProj U) =
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (U * Uᵀ)
  rw [Matrix.toEuclideanCLM_colProj]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (LinearMap.range U.toEuclideanLin).starProjection x = (U * Uᵀ).toEuclideanLin x
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨Uᵀ.toEuclideanLin x, ?_⟩
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U Uᵀ]
    rfl
  · rintro _ ⟨w, rfl⟩
    rw [inner_sub_left, sub_eq_zero]
    have hmul : (U * Uᵀ).toEuclideanLin x = U.toEuclideanLin (Uᵀ.toEuclideanLin x) := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U Uᵀ]; rfl
    have hadj : ∀ (A : Matrix (Fin m) (Fin r) ℝ) a b,
        ⟪A.toEuclideanLin a, b⟫_ℝ = ⟪a, Aᵀ.toEuclideanLin b⟫_ℝ := fun A a b ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [real_inner_comm ((Matrix.toEuclideanLin U) w) x, hadj U w x, hmul,
      hadj U (Uᵀ.toEuclideanLin x) _]
    have hUU : Uᵀ.toEuclideanLin (U.toEuclideanLin w) = w := by
      have h1 : (Uᵀ * U).toEuclideanLin w = Uᵀ.toEuclideanLin (U.toEuclideanLin w) := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Uᵀ U]; rfl
      rw [← h1, Matrix.isOrthonormalCols_iff.mp hU, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hUU, real_inner_comm w (Uᵀ.toEuclideanLin x)]

private lemma colProj_mul_mul_transpose_of_isUnit {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {T : Matrix (Fin r) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hT : IsUnit T) : Matrix.colProj (U * T * Vᵀ) = U * Uᵀ := by
  let Tinv : Matrix (Fin r) (Fin r) ℝ := ↑(hT.unit⁻¹)
  have hTTinv : T * Tinv = 1 := Units.mul_inv hT.unit
  have hrange : LinearMap.range (U * T * Vᵀ).toEuclideanLin =
      LinearMap.range U.toEuclideanLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨(T * Vᵀ).toEuclideanLin x, ?_⟩
      rw [Matrix.mul_assoc, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U (T * Vᵀ)]
      rfl
    · rintro _ ⟨x, rfl⟩
      have hU_eq : (U * T * Vᵀ) * (V * Tinv) = U := by
        calc (U * T * Vᵀ) * (V * Tinv)
            = U * T * (Vᵀ * V) * Tinv := by simp only [Matrix.mul_assoc]
          _ = U * (T * Tinv) := by
              rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one, Matrix.mul_assoc]
          _ = U := by rw [hTTinv, Matrix.mul_one]
      refine ⟨(V * Tinv).toEuclideanLin x, ?_⟩
      conv_rhs => rw [← hU_eq]
      rw [Matrix.toEuclideanLin,
        Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (U * T * Vᵀ) (V * Tinv)]
      rfl
  rw [← colProj_isOrthonormalCols_eq hU]
  apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
  change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (Matrix.colProj (U * T * Vᵀ)) =
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) (Matrix.colProj U)
  rw [Matrix.toEuclideanCLM_colProj, Matrix.toEuclideanCLM_colProj]
  exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) ↦ S.starProjection) hrange

end PrivateHelpers

/-! ### 1. Definition and Integral Representation of Projector Splitting Steps -/

section ProjectorSplittingDef

/-- Predicate characterizing one step of size `h ≥ 0` of the Lubich–Oseledets projector splitting
integrator starting at `t₀` from the factored matrix `U₀ * S₀ * V₀ᵀ` to `Y₁`, via the `K`, `S`,
and `L` substeps for the matrix ODE `Ẇ = F(W)`. -/
def IsProjectorSplittingStep {m n r : ℕ}
    (F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ h : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (U₁ : Matrix (Fin m) (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ)
    (Y₁ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ U₁.IsOrthonormalCols ∧
    K t₀ = U₀ * S₀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (F (K t * V₀ᵀ) * V₀) t) ∧
    U₁ * S t₀ = K (t₀ + h) ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt S (-U₁ᵀ * F (U₁ * S t * V₀ᵀ) * V₀) t) ∧
    L t₀ = V₀ * (S (t₀ + h))ᵀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L ((F (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
    Y₁ = U₁ * (L (t₀ + h))ᵀ

/-- Characterization equivalence unfolding `NumericalAnalysis.IsProjectorSplittingStep`. -/
@[simp]
theorem isProjectorSplittingStep_iff {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ} :
    IsProjectorSplittingStep F t₀ h U₀ S₀ V₀ K U₁ S L Y₁ ↔
      0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ U₁.IsOrthonormalCols ∧
        K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (F (K t * V₀ᵀ) * V₀) t) ∧
        U₁ * S t₀ = K (t₀ + h) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt S (-U₁ᵀ * F (U₁ * S t * V₀ᵀ) * V₀) t) ∧
        L t₀ = V₀ * (S (t₀ + h))ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L ((F (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
        Y₁ = U₁ * (L (t₀ + h))ᵀ :=
  Iff.rfl

private lemma continuous_substep_integrands {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} (hF : Continuous F)
    {t₀ h : ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsProjectorSplittingStep F t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    ContinuousOn (fun t ↦ F (K t * V₀ᵀ) * (V₀ * V₀ᵀ)) (Set.Icc t₀ (t₀ + h)) ∧
    ContinuousOn (fun t ↦ (U₁ * U₁ᵀ) * F (U₁ * S t * V₀ᵀ) * (V₀ * V₀ᵀ))
      (Set.Icc t₀ (t₀ + h)) ∧
    ContinuousOn (fun t ↦ (U₁ * U₁ᵀ) * F (U₁ * (L t)ᵀ)) (Set.Icc t₀ (t₀ + h)) := by
  rcases isProjectorSplittingStep_iff.mp hstep with
    ⟨_, _, _, _, _, hKd, _, hSd, _, hLd, _⟩
  have hKc := continuousOn_of_hasDerivAt_Icc hKd
  have hSc := continuousOn_of_hasDerivAt_Icc hSd
  have hLc := continuousOn_of_hasDerivAt_Icc hLd
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_matrix_mul
      (hF.comp_continuousOn (continuousOn_matrix_mul hKc continuousOn_const)) continuousOn_const
  · exact continuousOn_matrix_mul (continuousOn_matrix_mul continuousOn_const
      (hF.comp_continuousOn (continuousOn_matrix_mul
        (continuousOn_matrix_mul continuousOn_const hSc) continuousOn_const))) continuousOn_const
  · exact continuousOn_matrix_mul continuousOn_const
      (hF.comp_continuousOn (continuousOn_matrix_mul continuousOn_const
        (continuousOn_matrix_transpose hLc)))

/-- **Exact telescoping integral representation** of a projector splitting step: when `F` is
continuous, `Y₁ - U₀ * S₀ * V₀ᵀ` equals the integral over `[t₀, t₀ + h]` of
`F (K t * V₀ᵀ) * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * F (U₁ * S t * V₀ᵀ) * (V₀ * V₀ᵀ) +
(U₁ * U₁ᵀ) * F (U₁ * (L t)ᵀ)`. -/
theorem isProjectorSplittingStep_eq_add_integral {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} (hF : Continuous F)
    {t₀ h : ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsProjectorSplittingStep F t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    Y₁ = U₀ * S₀ * V₀ᵀ +
      ∫ t in t₀..(t₀ + h),
        (F (K t * V₀ᵀ) * (V₀ * V₀ᵀ) -
          (U₁ * U₁ᵀ) * F (U₁ * S t * V₀ᵀ) * (V₀ * V₀ᵀ) +
          (U₁ * U₁ᵀ) * F (U₁ * (L t)ᵀ)) := by
  obtain ⟨hh, _, _, _, hK0, hKd, hS0, hSd, hL0, hLd, hY1⟩ :=
    isProjectorSplittingStep_iff.mp hstep
  have hle : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh
  obtain ⟨hc1, hc2, hc3⟩ := continuous_substep_integrands hF hstep
  have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) hle
  have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) hle
  have hi3 := hc3.intervalIntegrable_of_Icc (μ := volume) hle
  have hdK : ∀ t ∈ Set.uIcc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ K s * V₀ᵀ) (F (K t * V₀ᵀ) * (V₀ * V₀ᵀ)) t := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    simpa only [Matrix.mul_assoc] using hasDerivAt_mul_right V₀ᵀ (hKd t ht)
  have hdS : ∀ t ∈ Set.uIcc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ -(U₁ * S s * V₀ᵀ))
        ((U₁ * U₁ᵀ) * F (U₁ * S t * V₀ᵀ) * (V₀ * V₀ᵀ)) t := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have hs1 := hasDerivAt_mul_right V₀ᵀ (hasDerivAt_mul_left U₁ (hSd t ht))
    have hs2 := hs1.neg
    have hderiv_eq : -(U₁ * (-U₁ᵀ * F (U₁ * S t * V₀ᵀ) * V₀) * V₀ᵀ) =
        (U₁ * U₁ᵀ) * F (U₁ * S t * V₀ᵀ) * (V₀ * V₀ᵀ) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rwa [hderiv_eq] at hs2
  have hdL : ∀ t ∈ Set.uIcc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ U₁ * (L s)ᵀ) ((U₁ * U₁ᵀ) * F (U₁ * (L t)ᵀ)) t := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have hl1 := hasDerivAt_mul_left U₁ (hasDerivAt_transpose (hLd t ht))
    have hderiv_eq : U₁ * ((F (U₁ * (L t)ᵀ))ᵀ * U₁)ᵀ = (U₁ * U₁ᵀ) * F (U₁ * (L t)ᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rwa [hderiv_eq] at hl1
  have int1 : ∫ t in t₀..(t₀ + h), F (K t * V₀ᵀ) * (V₀ * V₀ᵀ) =
      K (t₀ + h) * V₀ᵀ - K t₀ * V₀ᵀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdK hi1
  have int2 : ∫ t in t₀..(t₀ + h), (U₁ * U₁ᵀ) * F (U₁ * S t * V₀ᵀ) * (V₀ * V₀ᵀ) =
      -(U₁ * S (t₀ + h) * V₀ᵀ) - -(U₁ * S t₀ * V₀ᵀ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdS hi2
  have int3 : ∫ t in t₀..(t₀ + h), (U₁ * U₁ᵀ) * F (U₁ * (L t)ᵀ) =
      U₁ * (L (t₀ + h))ᵀ - U₁ * (L t₀)ᵀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdL hi3
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    int1, int2, int3, hK0, ← hS0, hL0, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc U₁ (S (t₀ + h)) V₀ᵀ, ← hY1]
  abel

/-- **Lubich–Oseledets constant tangent-field exactness**: when `F ≡ A` is constant and
`(1 - U₁ * U₁ᵀ) * A * (1 - V₀ * V₀ᵀ) = 0`, the projector splitting step matches the exact Euler
shift `Y₁ = U₀ * S₀ * V₀ᵀ + h • A`. -/
theorem isProjectorSplittingStep_eq_add_smul_of_const {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsProjectorSplittingStep (fun _ ↦ A) t₀ h U₀ S₀ V₀ K U₁ S L Y₁)
    (htan : (1 - U₁ * U₁ᵀ) * A * (1 - V₀ * V₀ᵀ) = 0) :
    Y₁ = U₀ * S₀ * V₀ᵀ + h • A := by
  have hint := isProjectorSplittingStep_eq_add_integral continuous_const hstep
  have hconst : A * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * A * (V₀ * V₀ᵀ) + (U₁ * U₁ᵀ) * A = A := by
    have hexpand : (1 - U₁ * U₁ᵀ) * A * (1 - V₀ * V₀ᵀ) =
        A - (A * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * A * (V₀ * V₀ᵀ) + (U₁ * U₁ᵀ) * A) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    rw [hexpand, sub_eq_zero] at htan
    exact htan.symm
  simpa [hconst, intervalIntegral.integral_const, add_sub_cancel_left] using hint

/-- Flow form of constant tangent-field exactness: under the hypotheses of
`isProjectorSplittingStep_eq_add_smul_of_const`, `Y₁` coincides with the exact flow
`TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) h (U₀ * S₀ * V₀ᵀ)`. -/
theorem isProjectorSplittingStep_eq_flowOfLipschitz_of_const {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsProjectorSplittingStep (fun _ ↦ A) t₀ h U₀ S₀ V₀ K U₁ S L Y₁)
    (htan : (1 - U₁ * U₁ᵀ) * A * (1 - V₀ * V₀ᵀ) = 0) :
    Y₁ = TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) h (U₀ * S₀ * V₀ᵀ) := by
  rw [isProjectorSplittingStep_eq_add_smul_of_const hstep htan,
    TauCeti.flowOfLipschitz_eq_add_integral (LipschitzWith.const A) (U₀ * S₀ * V₀ᵀ) h]
  simp [intervalIntegral.integral_const]

end ProjectorSplittingDef

/-! ### 2. Residual Density Lemma and Kieri–Lubich–Walach Local / Global Error Bounds -/

section ErrorBounds

/-- **Residual density lemma**: if `F` is continuous and satisfies the normal-residual bound
`‖F Y - Y.lowRankTangentProj (F Y)‖ ≤ ε` for every matrix `Y` of exact rank `r`, then for any
orthonormal-column matrices `U, V` and every `S : Matrix (Fin r) (Fin r) ℝ` (without invertibility
assumptions on `S`), `‖(1 - U * Uᵀ) * F (U * S * Vᵀ) * (1 - V * Vᵀ)‖ ≤ ε`. -/
theorem norm_one_sub_mul_transpose_mul_one_sub_le_of_rank_residual {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} (hg : Continuous F) {ε : ℝ}
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖F Y - Y.lowRankTangentProj (F Y)‖ ≤ ε)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    ‖(1 - U * Uᵀ) * F (U * S * Vᵀ) * (1 - V * Vᵀ)‖ ≤ ε := by
  let P : Polynomial ℝ := (-S).charpoly
  have hP_ne : P ≠ 0 := (Matrix.charpoly_monic (-S)).ne_zero
  have ht_ex : ∀ k : ℕ, ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧ t ∉ P.roots := by
    intro k
    have hinf : (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))).Infinite :=
      Set.Ioo_infinite (by positivity)
    obtain ⟨t, ht1, ht2⟩ := (hinf.sdiff P.roots.toFinset.finite_toSet).nonempty
    exact ⟨t, ht1, by simpa using ht2⟩
  choose t ht_mem ht_root using ht_ex
  have hlim_t : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (ht_mem k).1.le) (fun k ↦ (ht_mem k).2.le)
  let Y : ℕ → Matrix (Fin m) (Fin n) ℝ := fun k ↦ U * (S + t k • 1) * Vᵀ
  have hbound : ∀ k : ℕ, ‖(1 - U * Uᵀ) * F (Y k) * (1 - V * Vᵀ)‖ ≤ ε := by
    intro k
    have hdet_ne : (S + t k • 1).det ≠ 0 := by
      have heval : P.eval (t k) = (S + t k • 1).det := by
        rw [Matrix.eval_charpoly]
        congr 1
        ext i j
        by_cases hij : i = j <;> simp [hij, add_comm]
      rw [← heval]
      intro h0
      exact ht_root k ((Polynomial.mem_roots hP_ne).mpr h0)
    have hunit : IsUnit (S + t k • 1) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
    have hrk : (Y k).rank = r := rank_mul_mul_transpose_of_isUnit hU hV hunit
    have hcol : (Y k).colProj = U * Uᵀ := colProj_mul_mul_transpose_of_isUnit hU hV hunit
    have hrow : (Y k).rowProj = V * Vᵀ := by
      rw [Matrix.rowProj_def, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hYt : (Y k)ᵀ = V * (S + t k • 1)ᵀ * Uᵀ := by
        simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hYt]
      have hunit_t : IsUnit (S + t k • 1)ᵀ :=
        (Matrix.isUnit_iff_isUnit_det _).mpr
          (by rw [Matrix.det_transpose]; exact hdet_ne.isUnit)
      exact colProj_mul_mul_transpose_of_isUnit hV hU hunit_t
    have hres_k := hres (Y k) hrk
    rwa [Matrix.sub_lowRankTangentProj_eq, hcol, hrow] at hres_k
  have hcont_g : Continuous (fun s : ℝ ↦
      ‖(1 - U * Uᵀ) * F (U * (S + s • 1) * Vᵀ) * (1 - V * Vᵀ)‖) := by
    have hS_cont : Continuous (fun s : ℝ ↦ U * (S + s • 1) * Vᵀ) :=
      (continuous_const.matrix_mul (continuous_const.add
        (continuous_id.smul continuous_const))).matrix_mul continuous_const
    exact ((continuous_const.matrix_mul (hg.comp hS_cont)).matrix_mul continuous_const).norm
  have htend : Tendsto (fun k ↦ ‖(1 - U * Uᵀ) * F (Y k) * (1 - V * Vᵀ)‖) atTop
      (𝓝 ‖(1 - U * Uᵀ) * F (U * S * Vᵀ) * (1 - V * Vᵀ)‖) := by
    simpa [Y, Function.comp_def] using (hcont_g.tendsto 0).comp hlim_t
  exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- **Kieri–Lubich–Walach (2016, Theorem 2.1) local error bound** for the projector splitting
integrator: for a globally `Λ`-Lipschitz field `F` with `‖F W‖ ≤ B` and rank-`r` normal residual
`‖F Y - Y.lowRankTangentProj (F Y)‖ ≤ ε`, every PSI step satisfies
`‖Y₁ - Φ_h(U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 6 * Λ * B * h ^ 2` unconditionally (with zero singular-value
gap assumptions). -/
theorem norm_sub_flowOfLipschitz_isProjectorSplittingStep_le {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Λ : NNReal}
    (hv : LipschitzWith Λ F) {B ε t₀ h : ℝ}
    (hB : ∀ W : Matrix (Fin m) (Fin n) ℝ, ‖F W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖F Y - Y.lowRankTangentProj (F Y)‖ ≤ ε)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsProjectorSplittingStep F t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    ‖Y₁ - TauCeti.flowOfLipschitz F hv h (U₀ * S₀ * V₀ᵀ)‖ ≤
      h * ε + 6 * (Λ : ℝ) * B * h ^ 2 := by
  have hF : Continuous F := hv.continuous
  obtain ⟨hh, _, hV₀, hU₁, hK0, hKd, hS0, hSd, hL0, hLd, _⟩ :=
    isProjectorSplittingStep_iff.mp hstep
  have hle : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh
  let Y₀ : Matrix (Fin m) (Fin n) ℝ := U₀ * S₀ * V₀ᵀ
  let Ystar : Matrix (Fin m) (Fin n) ℝ := U₁ * S t₀ * V₀ᵀ
  let YK : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ K t * V₀ᵀ
  let YS : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U₁ * S t * V₀ᵀ
  let YL : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U₁ * (L t)ᵀ
  let W : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ TauCeti.flowOfLipschitz F hv (t - t₀) Y₀
  have hKc := continuousOn_of_hasDerivAt_Icc hKd
  have hSc := continuousOn_of_hasDerivAt_Icc hSd
  have hLc := continuousOn_of_hasDerivAt_Icc hLd
  have hYK_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YK (F (YK t) * (V₀ * V₀ᵀ)) t := fun t ht ↦ by
    simpa only [YK, Matrix.mul_assoc] using hasDerivAt_mul_right V₀ᵀ (hKd t ht)
  have hYS_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YS (-((U₁ * U₁ᵀ) * F (YS t) * (V₀ * V₀ᵀ))) t := fun t ht ↦ by
    have hs := hasDerivAt_mul_right V₀ᵀ (hasDerivAt_mul_left U₁ (hSd t ht))
    simpa only [YS, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc] using hs
  have hYL_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YL ((U₁ * U₁ᵀ) * F (YL t)) t := fun t ht ↦ by
    have hl := hasDerivAt_mul_left U₁ (hasDerivAt_transpose (hLd t ht))
    simpa only [YL, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hl
  have hYK_bound : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖F (YK t) * (V₀ * V₀ᵀ)‖ ≤ B := fun t _ ↦
    (frobenius_norm_mul_proj_right_le hV₀ _).trans (hB _)
  have hYS_bound : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖-((U₁ * U₁ᵀ) * F (YS t) * (V₀ * V₀ᵀ))‖ ≤ B := fun t _ ↦ by
    rw [norm_neg]
    exact (frobenius_norm_mul_proj_right_le hV₀ _).trans
      ((frobenius_norm_mul_proj_left_le hU₁ _).trans (hB _))
  have hYL_bound : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖(U₁ * U₁ᵀ) * F (YL t)‖ ≤ B := fun t _ ↦
    (frobenius_norm_mul_proj_left_le hU₁ _).trans (hB _)
  obtain ⟨hc1, hc2, hc3⟩ := continuous_substep_integrands hF hstep
  have hYK_dist : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖YK t - Ystar‖ ≤ B * h := fun t ht ↦ by
    have hYq : YK (t₀ + h) = Ystar := by simp [YK, Ystar, hS0]
    rw [← hYq, norm_sub_rev]
    have hsub := norm_sub_le_mul_of_hasDerivAt_Icc hYK_deriv hc1 hYK_bound ht
      (Set.right_mem_Icc.mpr hle) ht.2
    have hB0 : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0)
    exact hsub.trans (mul_le_mul_of_nonneg_left (show t₀ + h - t ≤ h by linarith [ht.1]) hB0)
  have hYS_dist : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖YS t - Ystar‖ ≤ B * h := fun t ht ↦ by
    have hYs0 : YS t₀ = Ystar := rfl
    rw [← hYs0]
    have hsub := norm_sub_le_mul_of_hasDerivAt_Icc hYS_deriv hc2.neg hYS_bound
      (Set.left_mem_Icc.mpr hle) ht ht.1
    have hB0 : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0)
    exact hsub.trans (mul_le_mul_of_nonneg_left (show t - t₀ ≤ h by linarith [ht.2]) hB0)
  have hYL_dist : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖YL t - Ystar‖ ≤ 2 * B * h := fun t ht ↦ by
    have hYL0 : YL t₀ = YS (t₀ + h) := by
      simp [YL, YS, hL0, Matrix.transpose_mul, Matrix.mul_assoc]
    have h1 := norm_sub_le_mul_of_hasDerivAt_Icc hYL_deriv hc3 hYL_bound
      (Set.left_mem_Icc.mpr hle) ht ht.1
    have h2 := hYS_dist (t₀ + h) (Set.right_mem_Icc.mpr hle)
    have hB0 : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0)
    calc ‖YL t - Ystar‖
        = ‖(YL t - YL t₀) + (YS (t₀ + h) - Ystar)‖ := by rw [hYL0]; abel_nf
      _ ≤ ‖YL t - YL t₀‖ + ‖YS (t₀ + h) - Ystar‖ := norm_add_le _ _
      _ ≤ B * (t - t₀) + B * h := add_le_add h1 h2
      _ ≤ B * h + B * h :=
          add_le_add (mul_le_mul_of_nonneg_left (show t - t₀ ≤ h by linarith [ht.2]) hB0) le_rfl
      _ = 2 * B * h := by ring
  have hW_dist : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖W t - Ystar‖ ≤ 2 * B * h := fun t ht ↦ by
    have hW_eq : W t - Y₀ =
        ∫ τ in (0 : ℝ)..(t - t₀), F (TauCeti.flowOfLipschitz F hv τ Y₀) := by
      dsimp only [W]
      rw [TauCeti.flowOfLipschitz_eq_add_integral hv Y₀ (t - t₀), add_sub_cancel_left]
    have hW_norm : ‖W t - Y₀‖ ≤ B * h := by
      rw [hW_eq]
      have h1 : ‖∫ τ in (0 : ℝ)..(t - t₀), F (TauCeti.flowOfLipschitz F hv τ Y₀)‖ ≤
          ∫ _ in (0 : ℝ)..(t - t₀), B :=
        intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr ht.1)
          (Eventually.of_forall fun τ _ ↦ hB _) intervalIntegrable_const
      have hB0 : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0)
      have h2 : ∫ _ in (0 : ℝ)..(t - t₀), B ≤ B * h := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (show t - t₀ ≤ h by linarith [ht.2]) hB0
      exact h1.trans h2
    have hY0_star : ‖Y₀ - Ystar‖ ≤ B * h := by
      have hY0_eq : YK t₀ = Y₀ := by simp [YK, Y₀, hK0]
      rw [← hY0_eq]
      exact hYK_dist t₀ (Set.left_mem_Icc.mpr hle)
    calc ‖W t - Ystar‖
        = ‖(W t - Y₀) + (Y₀ - Ystar)‖ := by abel_nf
      _ ≤ ‖W t - Y₀‖ + ‖Y₀ - Ystar‖ := norm_add_le _ _
      _ ≤ B * h + B * h := add_le_add hW_norm hY0_star
      _ = 2 * B * h := by ring
  have hpsi_int := isProjectorSplittingStep_eq_add_integral hF hstep
  have hflow_int : TauCeti.flowOfLipschitz F hv h Y₀ = Y₀ + ∫ t in t₀..(t₀ + h), F (W t) := by
    rw [TauCeti.flowOfLipschitz_eq_add_integral hv Y₀ h]
    congr 1
    simpa [W, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right
        (fun τ ↦ F (TauCeti.flowOfLipschitz F hv τ Y₀)) t₀ (a := t₀) (b := t₀ + h)).symm
  have hi_psi := ((hc1.sub hc2).add hc3).intervalIntegrable_of_Icc (μ := volume) hle
  have hWc : Continuous W :=
    (TauCeti.flowOfLipschitz F hv).continuous (continuous_id.sub continuous_const)
      continuous_const
  have hi_W := (hF.comp hWc).continuousOn.intervalIntegrable_of_Icc (μ := volume) hle
  have hdiff_int : Y₁ - TauCeti.flowOfLipschitz F hv h Y₀ =
      ∫ t in t₀..(t₀ + h),
        ((F (YK t) * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * F (YS t) * (V₀ * V₀ᵀ) +
          (U₁ * U₁ᵀ) * F (YL t)) - F (W t)) := by
    rw [hpsi_int, hflow_int]
    dsimp only [YK, YS, YL, Y₀]
    rw [add_sub_add_left_eq_sub]
    exact (intervalIntegral.integral_sub hi_psi hi_W).symm
  have hres_star : ‖(1 - U₁ * U₁ᵀ) * F Ystar * (1 - V₀ * V₀ᵀ)‖ ≤ ε :=
    norm_one_sub_mul_transpose_mul_one_sub_le_of_rank_residual hF hres hU₁ hV₀ (S t₀)
  have hintegrand_bound : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖(F (YK t) * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * F (YS t) * (V₀ * V₀ᵀ) +
        (U₁ * U₁ᵀ) * F (YL t)) - F (W t)‖ ≤ ε + 6 * (Λ : ℝ) * B * h := by
    intro t ht
    have hsplit : (F (YK t) * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * F (YS t) * (V₀ * V₀ᵀ) +
        (U₁ * U₁ᵀ) * F (YL t)) - F (W t) =
        ((F (YK t) - F Ystar) * (V₀ * V₀ᵀ) -
          (U₁ * U₁ᵀ) * (F (YS t) - F Ystar) * (V₀ * V₀ᵀ) +
          (U₁ * U₁ᵀ) * (F (YL t) - F Ystar) - (F (W t) - F Ystar)) -
        (1 - U₁ * U₁ᵀ) * F Ystar * (1 - V₀ * V₀ᵀ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have h1 : ‖(F (YK t) - F Ystar) * (V₀ * V₀ᵀ)‖ ≤ (Λ : ℝ) * (B * h) := by
      refine (frobenius_norm_mul_proj_right_le hV₀ _).trans ?_
      exact (hv.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hYK_dist t ht) Λ.coe_nonneg)
    have h2 : ‖(U₁ * U₁ᵀ) * (F (YS t) - F Ystar) * (V₀ * V₀ᵀ)‖ ≤ (Λ : ℝ) * (B * h) := by
      refine (frobenius_norm_mul_proj_right_le hV₀ _).trans
        ((frobenius_norm_mul_proj_left_le hU₁ _).trans ?_)
      exact (hv.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hYS_dist t ht) Λ.coe_nonneg)
    have h3 : ‖(U₁ * U₁ᵀ) * (F (YL t) - F Ystar)‖ ≤ (Λ : ℝ) * (2 * B * h) := by
      refine (frobenius_norm_mul_proj_left_le hU₁ _).trans ?_
      exact (hv.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hYL_dist t ht) Λ.coe_nonneg)
    have h4 : ‖F (W t) - F Ystar‖ ≤ (Λ : ℝ) * (2 * B * h) :=
      (hv.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hW_dist t ht) Λ.coe_nonneg)
    rw [hsplit]
    calc ‖((F (YK t) - F Ystar) * (V₀ * V₀ᵀ) -
            (U₁ * U₁ᵀ) * (F (YS t) - F Ystar) * (V₀ * V₀ᵀ) +
            (U₁ * U₁ᵀ) * (F (YL t) - F Ystar) - (F (W t) - F Ystar)) -
          (1 - U₁ * U₁ᵀ) * F Ystar * (1 - V₀ * V₀ᵀ)‖
        ≤ ‖(F (YK t) - F Ystar) * (V₀ * V₀ᵀ)‖ +
            ‖(U₁ * U₁ᵀ) * (F (YS t) - F Ystar) * (V₀ * V₀ᵀ)‖ +
            ‖(U₁ * U₁ᵀ) * (F (YL t) - F Ystar)‖ + ‖F (W t) - F Ystar‖ +
            ‖(1 - U₁ * U₁ᵀ) * F Ystar * (1 - V₀ * V₀ᵀ)‖ := by
          grw [norm_sub_le, norm_sub_le, norm_add_le, norm_sub_le]
      _ ≤ (Λ : ℝ) * (B * h) + (Λ : ℝ) * (B * h) + (Λ : ℝ) * (2 * B * h) +
            (Λ : ℝ) * (2 * B * h) + ε := by linarith [h1, h2, h3, h4, hres_star]
      _ = ε + 6 * (Λ : ℝ) * B * h := by ring
  rw [hdiff_int]
  have hnorm_le : ‖∫ t in t₀..(t₀ + h),
        ((F (YK t) * (V₀ * V₀ᵀ) - (U₁ * U₁ᵀ) * F (YS t) * (V₀ * V₀ᵀ) +
          (U₁ * U₁ᵀ) * F (YL t)) - F (W t))‖ ≤
      ∫ _ in t₀..(t₀ + h), (ε + 6 * (Λ : ℝ) * B * h) :=
    intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun t ht ↦ hintegrand_bound t ⟨ht.1.le, ht.2⟩)
      intervalIntegrable_const
  have hconst_int : ∫ _ in t₀..(t₀ + h), (ε + 6 * (Λ : ℝ) * B * h) =
      h * ε + 6 * (Λ : ℝ) * B * h ^ 2 := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    ring
  exact hnorm_le.trans_eq hconst_int

/-- **Kieri–Lubich–Walach (2016) horizon-uniform global error bound** for multi-step projector
splitting trajectories over `[0, T]`, derived directly via
`NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon`. -/
theorem norm_isProjectorSplittingStep_traj_sub_flowOfLipschitz_le_horizon {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Λ : NNReal}
    (hv : LipschitzWith Λ F) {B ε T h δ : ℝ} {n_steps : ℕ}
    (hh : 0 < h) (hnT : (n_steps : ℝ) * h ≤ T) (hε : 0 ≤ ε)
    (hB : ∀ W : Matrix (Fin m) (Fin n) ℝ, ‖F W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖F Y - Y.lowRankTangentProj (F Y)‖ ≤ ε)
    {Y : ℕ → Matrix (Fin m) (Fin n) ℝ} {W₀ : Matrix (Fin m) (Fin n) ℝ}
    (hinit : ‖Y 0 - W₀‖ ≤ δ)
    (hsteps : ∀ k < n_steps, ∃ (t₀ : ℝ)
      (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
      (V₀ : Matrix (Fin n) (Fin r) ℝ) (K : ℝ → Matrix (Fin m) (Fin r) ℝ)
      (U₁ : Matrix (Fin m) (Fin r) ℝ) (S : ℝ → Matrix (Fin r) (Fin r) ℝ)
      (L : ℝ → Matrix (Fin n) (Fin r) ℝ),
      Y k = U₀ * S₀ * V₀ᵀ ∧
      IsProjectorSplittingStep F t₀ h U₀ S₀ V₀ K U₁ S L (Y (k + 1))) :
    ‖Y n_steps - TauCeti.flowOfLipschitz F hv ((n_steps : ℝ) * h) W₀‖ ≤
      (6 * (Λ : ℝ) * B * gronwallEnvelope (Λ : ℝ) T) * h +
        gronwallEnvelope (Λ : ℝ) T * ε + Real.exp ((Λ : ℝ) * T) * δ := by
  have hB0 : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0)
  have hc1 : 0 ≤ 6 * (Λ : ℝ) * B := by positivity
  have hloc : ∀ k < n_steps,
      ‖Y (k + 1) - TauCeti.flowOfLipschitz F hv h (Y k)‖ ≤
        (6 * (Λ : ℝ) * B) * h ^ 2 + 1 * h * ε + 0 := by
    intro k hk
    obtain ⟨t₀, U₀, S₀, V₀, K, U₁, S, L, hYk, hstep⟩ := hsteps k hk
    rw [hYk]
    exact (norm_sub_flowOfLipschitz_isProjectorSplittingStep_le hv hB hres hstep).trans_eq
      (by ring)
  have hglob := norm_sub_flowOfLipschitz_le_horizon hv hh hnT hc1 zero_le_one hε le_rfl hinit hloc
  refine hglob.trans_eq ?_
  ring

end ErrorBounds

/-! ### 3. Unconditional Existence and Exactness / Sharpness Witnesses -/

section ExistenceAndWitnesses

/-- **Unconditional existence of a projector splitting step**: for every globally Lipschitz matrix
field `F`, step size `h ≥ 0`, initial orthonormal factors `U₀, V₀`, and `S₀`, there exist
substep trajectories `(K, U₁, S, L, Y₁)` satisfying `IsProjectorSplittingStep`. -/
theorem exists_isProjectorSplittingStep {m n r : ℕ}
    {F : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Λ : NNReal}
    (hv : LipschitzWith Λ F) (t₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} (hU₀ : U₀.IsOrthonormalCols)
    (S₀ : Matrix (Fin r) (Fin r) ℝ)
    {V₀ : Matrix (Fin n) (Fin r) ℝ} (hV₀ : V₀.IsOrthonormalCols) :
    ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (U₁ : Matrix (Fin m) (Fin r) ℝ)
      (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ)
      (Y₁ : Matrix (Fin m) (Fin n) ℝ),
      IsProjectorSplittingStep F t₀ h U₀ S₀ V₀ K U₁ S L Y₁ := by
  let vK : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin m) (Fin r) ℝ := fun X ↦ F (X * V₀ᵀ) * V₀
  have hvK : LipschitzWith Λ vK := LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul]
    calc ‖(F (X₁ * V₀ᵀ) - F (X₂ * V₀ᵀ)) * V₀‖
        ≤ ‖F (X₁ * V₀ᵀ) - F (X₂ * V₀ᵀ)‖ := frobenius_norm_mul_isOrthonormalCols_right_le hV₀ _
      _ ≤ (Λ : ℝ) * ‖X₁ * V₀ᵀ - X₂ * V₀ᵀ‖ := hv.norm_sub_le _ _
      _ = (Λ : ℝ) * ‖X₁ - X₂‖ := by
          rw [← Matrix.sub_mul, frobenius_norm_mul_transpose_isOrthonormalCols_right hV₀]
  let K : ℝ → Matrix (Fin m) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vK hvK (t - t₀) (U₀ * S₀)
  have hK0 : K t₀ = U₀ * S₀ := by simp [K]
  have hKd : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (F (K t * V₀ᵀ) * V₀) t := fun t _ ↦ by
    simpa [K, vK] using
      (hasDerivAt_frobenius_iff _ _ _).mp
        ((TauCeti.hasDerivAt_flowOfLipschitz hvK (U₀ * S₀) (t - t₀)).comp_sub_const t t₀)
  let D := Matrix.canonicalThinSVD (K (t₀ + h))
  have hD : D.IsOrderedThinSVD (K (t₀ + h)) := Matrix.isOrderedThinSVD_canonicalThinSVD _
  have hr_le : r ≤ m := hU₀.le_of_fin
  have hmin : min m r = r := min_eq_right hr_le
  let D' := D.castRank hmin
  have hD' : D'.IsCompactSVD (K (t₀ + h)) := hD.1.castRank hmin
  let e : Fin (min m r) ≃ Fin r := finCongr hmin
  let U₁ : Matrix (Fin m) (Fin r) ℝ := D.U.submatrix id e.symm
  let S_init : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (D.s ∘ e.symm) * (D.V.submatrix id e.symm)ᵀ
  have hU₁_eq : U₁ = D'.U := rfl
  have hU₁ : U₁.IsOrthonormalCols := hU₁_eq ▸ hD'.1
  have hUS_init : U₁ * S_init = K (t₀ + h) := by
    have hev : K (t₀ + h) = D'.eval := hD'.2.2.2
    rw [hev, Matrix.CompactSVD.eval_def, Matrix.mul_assoc]
    rfl
  let vS : Matrix (Fin r) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun X ↦ -U₁ᵀ * F (U₁ * X * V₀ᵀ) * V₀
  have hvS : LipschitzWith Λ vS := LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : vS X₁ - vS X₂ = -(U₁ᵀ * ((F (U₁ * X₁ * V₀ᵀ) - F (U₁ * X₂ * V₀ᵀ)) * V₀)) := by
      simp only [vS, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hsub, norm_neg]
    calc ‖U₁ᵀ * ((F (U₁ * X₁ * V₀ᵀ) - F (U₁ * X₂ * V₀ᵀ)) * V₀)‖
        ≤ ‖(F (U₁ * X₁ * V₀ᵀ) - F (U₁ * X₂ * V₀ᵀ)) * V₀‖ :=
          frobenius_norm_transpose_mul_isOrthonormalCols_le hU₁ _
      _ ≤ ‖F (U₁ * X₁ * V₀ᵀ) - F (U₁ * X₂ * V₀ᵀ)‖ :=
          frobenius_norm_mul_isOrthonormalCols_right_le hV₀ _
      _ ≤ (Λ : ℝ) * ‖U₁ * X₁ * V₀ᵀ - U₁ * X₂ * V₀ᵀ‖ := hv.norm_sub_le _ _
      _ = (Λ : ℝ) * ‖X₁ - X₂‖ := by
          rw [show U₁ * X₁ * V₀ᵀ - U₁ * X₂ * V₀ᵀ = U₁ * ((X₁ - X₂) * V₀ᵀ) by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]]
          rw [frobenius_norm_mul_isOrthonormalCols_left hU₁,
            frobenius_norm_mul_transpose_isOrthonormalCols_right hV₀]
  let S : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vS hvS (t - t₀) S_init
  have hS0 : U₁ * S t₀ = K (t₀ + h) := by simpa [S] using hUS_init
  have hSd : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt S (-U₁ᵀ * F (U₁ * S t * V₀ᵀ) * V₀) t := fun t _ ↦ by
    simpa [S, vS] using
      (hasDerivAt_frobenius_iff _ _ _).mp
        ((TauCeti.hasDerivAt_flowOfLipschitz hvS S_init (t - t₀)).comp_sub_const t t₀)
  let vL : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ :=
    fun X ↦ (F (U₁ * Xᵀ))ᵀ * U₁
  have hvL : LipschitzWith Λ vL := LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul, ← Matrix.transpose_sub]
    calc ‖(F (U₁ * X₁ᵀ) - F (U₁ * X₂ᵀ))ᵀ * U₁‖
        ≤ ‖(F (U₁ * X₁ᵀ) - F (U₁ * X₂ᵀ))ᵀ‖ := frobenius_norm_mul_isOrthonormalCols_right_le hU₁ _
      _ = ‖F (U₁ * X₁ᵀ) - F (U₁ * X₂ᵀ)‖ := Matrix.frobenius_norm_transpose _
      _ ≤ (Λ : ℝ) * ‖U₁ * X₁ᵀ - U₁ * X₂ᵀ‖ := hv.norm_sub_le _ _
      _ = (Λ : ℝ) * ‖X₁ - X₂‖ := by
          rw [← Matrix.mul_sub, ← Matrix.transpose_sub,
            frobenius_norm_mul_isOrthonormalCols_left hU₁, Matrix.frobenius_norm_transpose]
  let L : ℝ → Matrix (Fin n) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vL hvL (t - t₀) (V₀ * (S (t₀ + h))ᵀ)
  have hL0 : L t₀ = V₀ * (S (t₀ + h))ᵀ := by simp [L]
  have hLd : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L ((F (U₁ * (L t)ᵀ))ᵀ * U₁) t := fun t _ ↦ by
    simpa [L, vL] using
      (hasDerivAt_frobenius_iff _ _ _).mp
        ((TauCeti.hasDerivAt_flowOfLipschitz hvL (V₀ * (S (t₀ + h))ᵀ) (t - t₀)).comp_sub_const
          t t₀)
  exact ⟨K, U₁, S, L, U₁ * (L (t₀ + h))ᵀ,
    isProjectorSplittingStep_iff.mpr
      ⟨hh, hU₀, hV₀, hU₁, hK0, hKd, hS0, hSd, hL0, hLd, rfl⟩⟩

/-- **Nontrivial `2 × 2` rank-`1` exactness witness** for a constant tangent matrix field
`F ≡ ![![0, 1], ![0, 0]]` at `Y₀ = ![![1, 0], ![0, 0]]`, demonstrating exact agreement between the
projector splitting step and the exact flow with `Y₁ ≠ Y₀`. -/
theorem exists_isProjectorSplittingStep_exact_const_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (t₀ h : ℝ)
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (S : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (L : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < h ∧ A ≠ 0 ∧ (U₀ * S₀ * V₀ᵀ).rank = 1 ∧
      IsProjectorSplittingStep (fun _ ↦ A) t₀ h U₀ S₀ V₀ K U₁ S L Y₁ ∧
      Y₁ ≠ U₀ * S₀ * V₀ᵀ ∧
      Y₁ = TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) h (U₀ * S₀ * V₀ᵀ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let e1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let e2 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let K : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ e1
  let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ e1 + t • e2
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := e1 * (L 1)ᵀ
  have he1 : e1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [e1, Matrix.mul_apply, Fin.sum_univ_two]
  have hAne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have hrk : (e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ).rank = 1 :=
    rank_mul_mul_transpose_of_isUnit he1 he1 isUnit_one
  have hAV : A * e1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, e1, Matrix.mul_apply, Fin.sum_univ_two]
  have hATU : Aᵀ * e1 = e2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, e1, e2, Matrix.mul_apply, Fin.sum_univ_two]
  have hstep : IsProjectorSplittingStep (fun _ ↦ A) 0 1 e1 1 e1 K e1 S L Y₁ := by
    refine isProjectorSplittingStep_iff.mpr ⟨zero_le_one, he1, he1, he1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [K]
    · intro t _; simpa [K, hAV] using hasDerivAt_const_matrix t e1
    · simp [K, S]
    · intro t _
      have h0 : -(e1ᵀ * A * e1) = 0 := by rw [Matrix.mul_assoc, hAV, Matrix.mul_zero, neg_zero]
      simpa [S, h0] using hasDerivAt_const_matrix t (1 : Matrix (Fin 1) (Fin 1) ℝ)
    · simp [L, S]
    · intro t _; simpa [L, hATU] using hasDerivAt_const_add_id_smul_const t e1 e2
    · simp [Y₁]
  have htan : (1 - e1 * e1ᵀ) * A * (1 - e1 * e1ᵀ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, e1, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecHead]
  have hflow := isProjectorSplittingStep_eq_flowOfLipschitz_of_const hstep htan
  have hY1_ne : Y₁ ≠ e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [Y₁, L, e1, e2, Matrix.mul_apply, Matrix.vecHead] at h01
  exact ⟨A, 0, 1, e1, 1, e1, K, e1, S, L, Y₁, zero_lt_one, hAne, hrk, hstep, hY1_ne, hflow⟩

/-- **Nontrivial `2 × 2` rank-`1` sharpness witness** attaining the residual term `h * ε`: for
`F ≡ ![![0, 0], ![0, 1]]` at `Y₀ = ![![1, 0], ![0, 0]]`, `ε = 1 > 0` bounds the rank-`1` normal
residual sharply while `‖Y₁ - Φ_h(Y₀)‖ = h * ε` strictly separates `Y₁` from the exact flow. -/
theorem exists_isProjectorSplittingStep_residual_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (t₀ h ε : ℝ)
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (S : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (L : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < h ∧ 0 < ε ∧ (U₀ * S₀ * V₀ᵀ).rank = 1 ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
        ‖A - Y.lowRankTangentProj A‖ ≤ ε) ∧
      IsProjectorSplittingStep (fun _ ↦ A) t₀ h U₀ S₀ V₀ K U₁ S L Y₁ ∧
      Y₁ ≠ TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) h (U₀ * S₀ * V₀ᵀ) ∧
      ‖Y₁ - TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) h (U₀ * S₀ * V₀ᵀ)‖ =
        h * ε := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  let e1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let K : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ e1
  let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ e1
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := e1 * e1ᵀ
  have he1 : e1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [e1, Matrix.mul_apply, Fin.sum_univ_two]
  have hrk : (e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ).rank = 1 :=
    rank_mul_mul_transpose_of_isUnit he1 he1 isUnit_one
  have hAnorm : ‖A‖ = 1 := by
    have hsq : ‖A‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_trace]
      simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg A) zero_le_one).mp (by simpa using hsq)
  have hres : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
      ‖A - Y.lowRankTangentProj A‖ ≤ 1 := fun Y _ ↦ by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm]
    refine (Matrix.matrixFrobNorm_sub_lowRankTangentProj_le Y A).trans ?_
    rw [Matrix.matrixFrobNorm_eq_frobenius_norm, hAnorm]
  have hAV : A * e1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, e1, Matrix.mul_apply, Fin.sum_univ_two]
  have hATU : Aᵀ * e1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, e1, Matrix.mul_apply, Fin.sum_univ_two]
  have hstep : IsProjectorSplittingStep (fun _ ↦ A) 0 1 e1 1 e1 K e1 S L Y₁ := by
    refine isProjectorSplittingStep_iff.mpr ⟨zero_le_one, he1, he1, he1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [K]
    · intro t _; simpa [K, hAV] using hasDerivAt_const_matrix t e1
    · simp [K, S]
    · intro t _
      have h0 : -(e1ᵀ * A * e1) = 0 := by rw [Matrix.mul_assoc, hAV, Matrix.mul_zero, neg_zero]
      simpa [S, h0] using hasDerivAt_const_matrix t (1 : Matrix (Fin 1) (Fin 1) ℝ)
    · simp [L, S]
    · intro t _; simpa [L, hATU] using hasDerivAt_const_matrix t e1
    · simp [Y₁, L]
  have hflow_eq :
      TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) 1
          (e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ) =
        Y₁ + (1 : ℝ) • A := by
    rw [TauCeti.flowOfLipschitz_eq_add_integral (LipschitzWith.const A) _ 1]
    simp [Y₁, intervalIntegral.integral_const]
  have hdiff : Y₁ - TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) 1
      (e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ) = -A := by
    rw [hflow_eq, one_smul]
    abel
  have hne : Y₁ ≠ TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) 1
      (e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ) := by
    intro h
    have h0 := sub_eq_zero.mpr h
    rw [hdiff, neg_eq_zero] at h0
    have h11 := congrFun (congrFun h0 1) 1
    simp [A] at h11
  have hnorm_eq :
      ‖Y₁ - TauCeti.flowOfLipschitz (fun _ ↦ A) (LipschitzWith.const A) 1
          (e1 * (1 : Matrix (Fin 1) (Fin 1) ℝ) * e1ᵀ)‖ = 1 * 1 := by
    rw [hdiff, norm_neg, hAnorm, mul_one]
  exact ⟨A, 0, 1, 1, e1, 1, e1, K, e1, S, L, Y₁,
    zero_lt_one, zero_lt_one, hrk, hres, hstep, hne, hnorm_eq⟩

end ExistenceAndWitnesses

end NumericalAnalysis
