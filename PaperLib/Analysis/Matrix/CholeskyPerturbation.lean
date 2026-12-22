module

public import PaperLib.Analysis.Matrix.CholeskyDerivative
public import PaperLib.Analysis.Matrix.Perturbation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Forward Perturbation Bounds and Sharpness for Cholesky Factorization

Building on the Fréchet differential calculus of `Matrix.symmCholesky` in
`PaperLib.Analysis.Matrix.CholeskyDerivative` and the Neumann-series inverse bounds in
`PaperLib.Analysis.Matrix.Perturbation`, this module establishes non-asymptotic forward
perturbation bounds for the Cholesky factorization over arbitrary finite index types and finite
linear orders (`[Fintype ι] [DecidableEq ι]` / `[Fintype ι] [LinearOrder ι]`, over `[RCLike 𝕜]`
for Hermitian segment/norm bounds and over `ℝ` for Cholesky factor bounds, with `Fin p` bridges
to `TauCeti.cholesky`) under standard Lean axioms, following Sun (1991) and Chang, Paige, and
Stewart (1996):

1. **Segment positive definiteness and resolvent growth**: whenever `M.PosDef`, `M_hat.IsHermitian`
   over `[RCLike 𝕜]` (or `M_hat.IsSymm` over `ℝ`), and `‖M⁻¹‖_2 * ‖M - M_hat‖_2 < 1` (in particular
   whenever `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`), every matrix `M + t • (M_hat - M)` for
   `t ∈ [0, 1]` is positive definite with `‖M + t • (M_hat - M)‖_2 ≤ ‖M‖_2 * (1 + t * ε')` and
   `‖(M + t • (M_hat - M))⁻¹‖_2 ≤ ‖M⁻¹‖_2 / (1 - t * ε')`.
2. **Global forward Cholesky perturbation bounds on `[0, 1]`**: integrating the directional
   Frobenius bound for `Matrix.choleskyFDeriv` along `[0, 1]` via the Banach-space mean value
   theorem yields, for minimal Cholesky factors `L` of `M` and `L_hat` of `M_hat`:
   - exact global bound `‖L - L_hat‖_F ≤ ((1 / √2) * √(1 + ε') / (1 - ε')) * ‖L‖_2 * ε'`,
   - first-order plus quadratic remainder bound
     `‖L - L_hat‖_F ≤ (1 / √2) * ‖L‖_2 * ε' + (3 / (2 * √2 * (1 - ε'))) * ‖L‖_2 * ε' ^ 2`,
   - clean linear corollaries `‖L - L_hat‖_F ≤ ‖L‖_2 * ε'` and `‖L - L_hat‖_F ≤ ‖L‖_F * ε'`
     whenever `ε' ≤ 1 / 5`, provided both for pre-certified `hM_hat : M_hat.PosDef` and for
     symmetric `hM_hat_symm : M_hat.IsSymm`, together with `Matrix.l2CondNumber` reformulations on
     `[Nonempty ι]` and `TauCeti.cholesky` bridges on `Fin p`.
3. **Asymptotic sharpness and threshold breakdown**: off-diagonal perturbations of `1` on any
   nontrivial finite linear order `[Nontrivial ι]` (and in particular on `Fin 2`) showing that the
   leading constant `1 / √2` cannot be improved, and a singular diagonal boundary matrix at
   `ε' = 1` on any nonempty finite index type `[Nonempty ι]` (and on `Fin 2`) where positive
   definiteness fails.

## Main declarations

- `Matrix.PosDef.posDef_segment_of_norm_inv_mul_sub_lt_one_hermitian`,
  `Matrix.PosDef.posDef_of_hermitian_frobenius_perturbation_lt_one`,
  `Matrix.PosDef.posDef_segment_of_norm_inv_mul_sub_lt_one`,
  `Matrix.PosDef.norm_toEuclideanCLM_segment_le`,
  `Matrix.PosDef.norm_toEuclideanCLM_segment_inv_le`,
  `Matrix.PosDef.posDef_of_frobenius_perturbation_lt_one`.
- `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_of_posDef`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_quadratic_of_posDef`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_quadratic`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_linear`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_frobenius_linear_of_posDef`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_frobenius_linear`.
- `Matrix.PosDef.norm_inv_mul_frobenius_sub_eq_l2CondNumber`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_of_posDef_of_l2CondNumber`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_of_l2CondNumber`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef_of_l2CondNumber`,
  `Matrix.PosDef.frobenius_norm_minimalCholesky_sub_le_linear_of_l2CondNumber`,
  `Matrix.frobenius_norm_tauCeti_cholesky_sub_le`.
- `Matrix.choleskyOffDiagPerturb`, `Matrix.choleskyPerturbation_sharp_constant`,
  `Matrix.exists_choleskyPerturbation_sharp_constant`,
  `Matrix.choleskyThresholdBreakdown`, `Matrix.choleskyPerturbation_breakdown_at_one`,
  `Matrix.exists_choleskyPerturbation_breakdown_at_one`,
  `Matrix.choleskyOffDiagPerturbFinTwo`, `Matrix.choleskyPerturbation_sharp_constant_fin_two`,
  `Matrix.choleskyThresholdBreakdownFinTwo`,
  `Matrix.choleskyPerturbation_breakdown_at_one_fin_two`.

## References

* Vladimir Druskin, Shari Moskow, Mikhail Zaslavsky, *Data generated internal solutions for the
  plasma wave equation: error bounds and numerical experiments in two dimensions*,
  arXiv:2608.04989 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace Matrix

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma norm_toEuclideanCLM_conjTranspose {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) Aᴴ‖ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ := by
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, l2_opNorm_conjTranspose]

private lemma norm_toEuclideanCLM_conjTranspose_mul_self {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (Aᴴ * A)‖ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ ^ 2 := by
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, ← star_eq_conjTranspose,
    CStarRing.norm_star_mul_self, sq]

private lemma norm_toEuclideanCLM_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) Aᵀ‖ = ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, norm_toEuclideanCLM_conjTranspose]

private lemma norm_toEuclideanCLM_add_inv_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A E : Matrix ι ι 𝕜} (hA : IsUnit A)
    (hAE : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A⁻¹‖ * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) E‖ < 1) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (A + E)⁻¹‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A⁻¹‖ /
        (1 - ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A⁻¹‖ * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) E‖) := by
  simp only [l2_opNorm_toEuclideanCLM] at hAE ⊢
  exact (isUnit_add_and_l2_opNorm_inv_le hA hAE).2

end L2OpHelpers

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp only [sq]

/-! ### 1. Segment Positive Definiteness and Norm Bounds -/

section SegmentBounds

private lemma posDef_one_add_of_isHermitian_norm_lt_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {K : Matrix ι ι 𝕜} (hK : K.IsHermitian)
    (hnorm : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ < 1) :
    (1 + K).PosDef := by
  have h1K : (1 + K).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_one, hK.eq]
  refine PosDef.of_dotProduct_mulVec_pos h1K fun x hx ↦ ?_
  let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
  have hquad : star x ⬝ᵥ ((1 + K) *ᵥ x) =
      ((‖v‖ ^ 2 : ℝ) : 𝕜) + ⟪v, toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v⟫_𝕜 := by
    rw [add_mulVec, one_mulVec, dotProduct_add, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct]
    congr 1
    · push_cast
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v, Pi.star_apply, RCLike.star_def, mul_comm, RCLike.mul_conj]
    · simp only [v, ofLp_toEuclideanCLM]
      exact dotProduct_comm _ _
  have him : RCLike.im (star x ⬝ᵥ ((1 + K) *ᵥ x)) = 0 := by
    refine RCLike.conj_eq_iff_im.mp ?_
    rw [← RCLike.star_def]
    calc
      star (star x ⬝ᵥ ((1 + K) *ᵥ x))
        = star ((1 + K) *ᵥ x) ⬝ᵥ x := (star_dotProduct ((1 + K) *ᵥ x) x).symm
      _ = (star x ᵥ* (1 + K)ᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = star x ⬝ᵥ ((1 + K) *ᵥ x) := by rw [h1K.eq, dotProduct_mulVec]
  have hre : RCLike.re (star x ⬝ᵥ ((1 + K) *ᵥ x)) =
      ‖v‖ ^ 2 + RCLike.re ⟪v, toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v⟫_𝕜 := by
    rw [hquad, map_add, RCLike.ofReal_re]
  have hcs : -RCLike.re ⟪v, toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v⟫_𝕜 ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ * ‖v‖ ^ 2 := by
    calc
      -RCLike.re ⟪v, toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v⟫_𝕜
        ≤ |RCLike.re ⟪v, toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v⟫_𝕜| := neg_le_abs _
      _ ≤ ‖⟪v, toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v⟫_𝕜‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((toEuclideanCLM (n := ι) (𝕜 := 𝕜) K).le_opNorm v)
              (norm_nonneg v)
      _ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ * ‖v‖ ^ 2 := by ring
  have hlt : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ * ‖v‖ ^ 2 < ‖v‖ ^ 2 := by
    nlinarith [sq_pos_of_pos hv_pos]
  refine RCLike.pos_iff.mpr ⟨?_, him⟩
  linarith

/-- If `M.PosDef`, `M_hat.IsHermitian` over `[RCLike 𝕜]`, and `‖M⁻¹‖_2 * ‖M - M_hat‖_2 < 1`,
then every matrix along the line segment `M + t • (M_hat - M)` for `t ∈ [0, 1]` is Hermitian
positive definite. -/
theorem PosDef.posDef_segment_of_norm_inv_mul_sub_lt_one_hermitian {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M M_hat : Matrix ι ι 𝕜} (hM : M.PosDef)
    (hM_hat : M_hat.IsHermitian)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (M + t • (M_hat - M)).PosDef := by
  let U : Matrix ι ι 𝕜 := hM.isHermitian.eigenvectorUnitary
  let d : ι → 𝕜 := RCLike.ofReal ∘ fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  let S : Matrix ι ι 𝕜 := U * diagonal d * Uᴴ
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hS_herm : S.IsHermitian := by
    rw [IsHermitian]
    simp only [S, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp only [conjTranspose_apply, diagonal_apply, d, Function.comp_apply, eq_comm]
    split_ifs with h
    · subst h; simp [RCLike.star_def, RCLike.conj_ofReal]
    · simp
  have hSS : S * S = M := by
    have hd : diagonal d * diagonal d =
        diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
      rw [diagonal_mul_diagonal]
      congr 1; ext i
      simp only [d, Function.comp_apply, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (hM.eigenvalues_pos i).le]
    calc
      S * S = U * (diagonal d * ((Uᴴ * U) * diagonal d)) * Uᴴ := by
        simp only [S, Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal d) * Uᴴ := by rw [hU_mul', Matrix.one_mul]
      _ = U * diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * Uᴴ := by rw [hd]
      _ = M := by
        simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hM.isHermitian.spectral_theorem.symm
  have hM_unit : IsUnit M := (M.isUnit_iff_isUnit_det).mpr hM.det_pos.ne'.isUnit
  have hS_unit : IsUnit S := IsUnit.of_mul_eq_one (S * M⁻¹) <| by
    rw [← Matrix.mul_assoc, hSS, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM_unit)]
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hS_inv_sq : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) S⁻¹‖ ^ 2 =
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ := by
    have hMinv : M⁻¹ = (S⁻¹)ᴴ * S⁻¹ := by
      rw [conjTranspose_nonsing_inv, hS_herm.eq, ← Matrix.mul_inv_rev, hSS]
    rw [hMinv, norm_toEuclideanCLM_conjTranspose_mul_self]
  let Δ : Matrix ι ι 𝕜 := M_hat - M
  have hΔ_herm : Δ.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, hM_hat.eq, hM.isHermitian.eq]
  let K : Matrix ι ι 𝕜 := t • (S⁻¹ * Δ * (S⁻¹)ᴴ)
  have hK_herm : K.IsHermitian := by
    rw [IsHermitian]
    simp only [K, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
      star_trivial, hΔ_herm.eq, Matrix.mul_assoc]
  have hΔ_norm : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) Δ‖ =
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖ := by
    dsimp only [Δ]; rw [← neg_sub M M_hat, map_neg, norm_neg]
  have hK_norm : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ < 1 := by
    have hle : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) K‖ ≤
        t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
          ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖) := by
      dsimp only [K]
      rw [← algebraMap_smul 𝕜 t, map_smul, norm_smul, RCLike.algebraMap_eq_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg ht.1]
      refine mul_le_mul_of_nonneg_left ?_ ht.1
      calc
        ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (S⁻¹ * Δ * (S⁻¹)ᴴ)‖
          ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (S⁻¹ * Δ)‖ *
              ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (S⁻¹)ᴴ‖ := by
              rw [map_mul]; exact norm_mul_le _ _
        _ ≤ (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) S⁻¹‖ *
              ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) Δ‖) *
              ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) S⁻¹‖ := by
              rw [norm_toEuclideanCLM_conjTranspose, map_mul]
              exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
              ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖ := by
              rw [← hS_inv_sq, hΔ_norm]; ring
    exact hle.trans_lt ((mul_le_of_le_one_left (by positivity) ht.2).trans_lt hpert)
  have h1K : (1 + K).PosDef := posDef_one_add_of_isHermitian_norm_lt_one hK_herm hK_norm
  have hseg_eq : M + t • (M_hat - M) = Sᴴ * (1 + K) * S := by
    have hΔ_cong : S * K * Sᴴ = t • Δ := by
      dsimp only [K]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc
        S * (S⁻¹ * Δ * (S⁻¹)ᴴ) * Sᴴ = (S * S⁻¹) * Δ * ((S⁻¹)ᴴ * Sᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = (S * S⁻¹) * Δ * (S * S⁻¹)ᴴ := by rw [← conjTranspose_mul]
        _ = Δ := by
          rw [mul_nonsing_inv S hS_det, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    calc
      M + t • (M_hat - M)
        = S * S + S * K * Sᴴ := by rw [hSS, hΔ_cong]
      _ = S * Sᴴ + S * K * Sᴴ := by rw [hS_herm.eq]
      _ = S * (1 + K) * Sᴴ := by
            symm
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      _ = Sᴴ * (1 + K) * S := by rw [hS_herm.eq]
  have hSinj : Function.Injective S.mulVec :=
    Function.LeftInverse.injective (g := S⁻¹.mulVec) fun v ↦ by
      rw [mulVec_mulVec, nonsing_inv_mul S hS_det, one_mulVec]
  rw [hseg_eq]
  exact h1K.conjTranspose_mul_mul_same hSinj

/-- If `M.PosDef`, `M_hat.IsSymm`, and `‖M⁻¹‖_2 * ‖M - M_hat‖_2 < 1`, then every matrix along the
line segment `M + t • (M_hat - M)` for `t ∈ [0, 1]` is symmetric positive definite. -/
theorem PosDef.posDef_segment_of_norm_inv_mul_sub_lt_one {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef)
    (hM_hat : M_hat.IsSymm)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ *
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - M_hat)‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (M + t • (M_hat - M)).PosDef :=
  hM.posDef_segment_of_norm_inv_mul_sub_lt_one_hermitian
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM_hat.eq) hpert ht

/-- Forward Euclidean operator-norm bound along the segment `M + t • (M_hat - M)`:
`‖M + t • (M_hat - M)‖_2 ≤ ‖M‖_2 * (1 + t * ε')` where `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F`. -/
theorem PosDef.norm_toEuclideanCLM_segment_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M M_hat : Matrix ι ι 𝕜} (hM : M.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M + t • (M_hat - M))‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ *
        (1 + t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖)) := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hsub_id : M_hat - M = -(M * (M⁻¹ * (M - M_hat))) := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv M hdet, Matrix.one_mul, neg_sub]
  have hsub_op : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M_hat - M)‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ *
        (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖) := by
    rw [hsub_id, map_neg, norm_neg, map_mul, map_mul]
    calc
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M *
          (toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹ *
            toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat))‖
        ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ *
            (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
              ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖) :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ *
            (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_le_frobenius_norm _) (norm_nonneg _))
              (norm_nonneg _)
  have hsmul_eq : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (t • (M_hat - M))‖ =
      t * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M_hat - M)‖ := by
    rw [← algebraMap_smul 𝕜 t, map_smul, norm_smul, RCLike.algebraMap_eq_ofReal,
      RCLike.norm_ofReal, abs_of_nonneg ht]
  calc
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M + t • (M_hat - M))‖
      ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ +
          t * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M_hat - M)‖ := by
          rw [map_add, ← hsmul_eq]; exact norm_add_le _ _
    _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ +
          t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ *
            (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsub_op ht) _
    _ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ *
          (1 + t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖)) := by ring

/-- Inverse Euclidean operator-norm bound along the segment `M + t • (M_hat - M)` for `t ∈ [0, 1]`
when `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`:
`‖(M + t • (M_hat - M))⁻¹‖_2 ≤ ‖M⁻¹‖_2 / (1 - t * ε')`. -/
theorem PosDef.norm_toEuclideanCLM_segment_inv_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {M M_hat : Matrix ι ι 𝕜} (hM : M.PosDef)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M + t • (M_hat - M))⁻¹‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ /
        (1 - t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖)) := by
  have hM_unit : IsUnit M := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hE_le : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (t • (M_hat - M))‖ ≤
      t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖) := by
    rw [← algebraMap_smul 𝕜 t, map_smul, norm_smul, RCLike.algebraMap_eq_ofReal,
      RCLike.norm_ofReal, abs_of_nonneg ht.1, ← neg_sub M M_hat, map_neg, norm_neg]
    calc
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
          (t * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖)
        = t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
            ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖) := by ring
      _ ≤ t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_le_frobenius_norm _) (norm_nonneg _))
              ht.1
  have ht_pert : t * (‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖) < 1 :=
    (mul_le_of_le_one_left (by positivity) ht.2).trans_lt hpert
  exact (norm_toEuclideanCLM_add_inv_le hM_unit (hE_le.trans_lt ht_pert)).trans <|
    div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr ht_pert) (sub_le_sub_left hE_le 1)

/-- Hermitian perturbation stability of positive definiteness over `[RCLike 𝕜]` under the
Frobenius condition `‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`. -/
theorem PosDef.posDef_of_hermitian_frobenius_perturbation_lt_one {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M M_hat : Matrix ι ι 𝕜} (hM : M.PosDef)
    (hM_hat : M_hat.IsHermitian)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖ < 1) :
    M_hat.PosDef := by
  have hop : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ *
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (M - M_hat)‖ < 1 :=
    (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_le_frobenius_norm _)
      (norm_nonneg _)).trans_lt hpert
  simpa using hM.posDef_segment_of_norm_inv_mul_sub_lt_one_hermitian hM_hat hop
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)

/-- Symmetric perturbation stability of positive definiteness under the Frobenius condition
`‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`. -/
theorem PosDef.posDef_of_frobenius_perturbation_lt_one {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef)
    (hM_hat : M_hat.IsSymm)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1) :
    M_hat.PosDef :=
  hM.posDef_of_hermitian_frobenius_perturbation_lt_one
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM_hat.eq) hpert

end SegmentBounds

/-- On a nonempty index type over `[RCLike 𝕜]`,
`‖M⁻¹‖_2 * ‖M - M_hat‖_F = M.l2CondNumber * (‖M - M_hat‖_F / ‖M‖_2)` for every positive
definite `M`. -/
theorem PosDef.norm_inv_mul_frobenius_sub_eq_l2CondNumber {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.PosDef) (M_hat : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M⁻¹‖ * ‖M - M_hat‖ =
      M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖) := by
  have hM_unit : IsUnit M := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hcond_ge_one : 1 ≤ M.l2CondNumber := one_le_l2CondNumber hM_unit
  rw [l2CondNumber_eq_norm_toEuclideanCLM_mul] at hcond_ge_one ⊢
  have hM_ne : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) M‖ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcond_ge_one; norm_num at hcond_ge_one
  field_simp

/-! ### 2. Global Forward Cholesky Perturbation Bounds -/

section ForwardPerturbation

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Global forward Cholesky perturbation bound (pre-certified positive definite target)**:
for `hM : M.PosDef`, `hM_hat : M_hat.PosDef`, and `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`,
`‖L - L_hat‖_F ≤ ((1 / √2) * √(1 + ε') / (1 - ε')) * ‖L‖_2 * ε'`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_of_posDef {M M_hat : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM_hat : M_hat.PosDef)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1) :
    let ε' := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε' := by
  classical
  intro ε'
  have hM_hat_symm : M_hat.IsSymm := by
    rw [IsSymm]
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM_hat.isHermitian
  have hε_nonneg : 0 ≤ ε' := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1ε_pos : 0 < 1 - ε' := sub_pos.mpr hpert
  have hop_pert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ *
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - M_hat)‖ < 1 :=
    (mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_le_frobenius_norm _)
      (norm_nonneg _)).trans_lt hpert
  let γ : ℝ → Matrix ι ι ℝ := fun t ↦ M + t • (M_hat - M)
  let f : ℝ → Matrix ι ι ℝ := fun t ↦ symmCholesky (γ t)
  let f' : ℝ → Matrix ι ι ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      choleskyFDeriv (hM.posDef_segment_of_norm_inv_mul_sub_lt_one hM_hat_symm hop_pert ht)
        (M_hat - M)
    else 0
  let C : ℝ := ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε'
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t ht
    have hγt : (γ t).PosDef :=
      hM.posDef_segment_of_norm_inv_mul_sub_lt_one hM_hat_symm hop_pert ht
    have hγ_deriv : HasDerivAt γ (M_hat - M) t := by
      have h0 : HasDerivAt γ ((1 : ℝ) • (M_hat - M)) t :=
        ((hasDerivAt_id t).smul_const (M_hat - M)).const_add M
      rwa [one_smul] at h0
    have hf'_eq : f' t = choleskyFDeriv hγt (M_hat - M) := by
      dsimp only [f']; split_ifs; rfl
    rw [hf'_eq]
    exact (hγt.hasFDerivAt_symmCholesky.comp_hasDerivAt t hγ_deriv).hasDerivWithinAt
  have hf'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ C := by
    intro t ht
    have hγt : (γ t).PosDef :=
      hM.posDef_segment_of_norm_inv_mul_sub_lt_one hM_hat_symm hop_pert ht
    have hf'_eq : f' t = choleskyFDeriv hγt (M_hat - M) := by
      dsimp only [f']; split_ifs; rfl
    rw [hf'_eq]
    have hseg_M : Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (γ t)‖ ≤
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
          Real.sqrt (1 + ε') := by
      have h1 : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (γ t)‖ ≤
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ * (1 + ε') :=
        (hM.norm_toEuclideanCLM_segment_le ht.1).trans <|
          mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_of_le_one_left hε_nonneg ht.2) 1) (norm_nonneg _)
      calc
        Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (γ t)‖
          ≤ Real.sqrt (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ * (1 + ε')) := Real.sqrt_le_sqrt h1
        _ = ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
              Real.sqrt (1 + ε') := by
              rw [Real.sqrt_mul (norm_nonneg _), hM.norm_toEuclideanCLM_minimalCholesky]
    have hseg_inv : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (γ t)⁻¹‖ ≤
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ / (1 - ε') :=
      (hM.norm_toEuclideanCLM_segment_inv_le hpert ht).trans <|
        div_le_div_of_nonneg_left (norm_nonneg _) h1ε_pos
          (sub_le_sub_left (mul_le_of_le_one_left hε_nonneg ht.2) 1)
    calc
      ‖choleskyFDeriv hγt (M_hat - M)‖
        ≤ (1 / Real.sqrt 2) * Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (γ t)‖ *
            ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (γ t)⁻¹‖ * ‖M - M_hat‖ := by
            rw [norm_sub_rev M M_hat]
            exact hγt.frobenius_norm_choleskyFDeriv_apply_le (M_hat - M)
      _ ≤ (1 / Real.sqrt 2) *
            (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
              Real.sqrt (1 + ε')) *
            (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ / (1 - ε')) * ‖M - M_hat‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hseg_M (by positivity)) hseg_inv
              (norm_nonneg _) (by positivity)
      _ = C := by dsimp only [C, ε']; ring
  have hmvt : ‖f 1 - f 0‖ ≤ C * ‖(1 : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hf'_bd
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hf0 : f 0 = hM.posSemidef.minimalCholesky := by
    dsimp only [f, γ]; simp only [zero_smul, add_zero, symmCholesky_of_posDef hM]
  have hf1 : f 1 = hM_hat.posSemidef.minimalCholesky := by
    have hγ1 : γ 1 = M_hat := by dsimp only [γ]; rw [one_smul, add_sub_cancel]
    dsimp only [f]; rw [hγ1, symmCholesky_of_posDef hM_hat]
  rw [hf0, hf1, norm_sub_rev, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- **Global forward Cholesky perturbation bound (Sun 1991; Chang–Paige–Stewart 1996)**:
for `M.PosDef`, `M_hat.IsSymm`, and `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`, `M_hat` is positive
definite and `‖L - L_hat‖_F ≤ ((1 / √2) * √(1 + ε') / (1 - ε')) * ‖L‖_2 * ε'`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef)
    (hM_hat_symm : M_hat.IsSymm)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1) :
    let hM_hat := hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm hpert
    let ε' := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε' :=
  hM.frobenius_norm_minimalCholesky_sub_le_of_posDef
    (hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm hpert) hpert

/-- **First-order plus quadratic remainder Cholesky perturbation bound (pre-certified target)**:
for `hM : M.PosDef`, `hM_hat : M_hat.PosDef`, and `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`,
`‖L - L_hat‖_F ≤ (1 / √2) * ‖L‖_2 * ε' + (3 / (2 * √2 * (1 - ε'))) * ‖L‖_2 * ε' ^ 2`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_quadratic_of_posDef {M M_hat : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM_hat : M_hat.PosDef)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1) :
    let ε' := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖
    let L := hM.posSemidef.minimalCholesky
    ‖L - hM_hat.posSemidef.minimalCholesky‖ ≤
      (1 / Real.sqrt 2) * ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' +
        (3 / (2 * Real.sqrt 2 * (1 - ε'))) *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' ^ 2 := by
  intro ε' L
  have hε_nonneg : 0 ≤ ε' := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1ε_pos : 0 < 1 - ε' := sub_pos.mpr hpert
  have hsqrt : 2 * Real.sqrt (1 + ε') ≤ 2 + ε' := by
    refine (sq_le_sq₀ (by positivity) (by linarith)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg ε']
  have hscalar : (1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε') ≤
      (1 / Real.sqrt 2) + (3 / (2 * Real.sqrt 2 * (1 - ε'))) * ε' := by
    have hrhs : (1 / Real.sqrt 2) + (3 / (2 * Real.sqrt 2 * (1 - ε'))) * ε' =
        (1 / Real.sqrt 2) * ((2 + ε') / (2 * (1 - ε'))) := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), h1ε_pos.ne']
      ring
    rw [hrhs, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ h1ε_pos (by positivity)]
    nlinarith [hsqrt, h1ε_pos]
  refine (hM.frobenius_norm_minimalCholesky_sub_le_of_posDef hM_hat hpert).trans ?_
  calc
    ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε'
      ≤ ((1 / Real.sqrt 2) + (3 / (2 * Real.sqrt 2 * (1 - ε'))) * ε') *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hscalar (norm_nonneg _)) hε_nonneg
    _ = (1 / Real.sqrt 2) * ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' +
          (3 / (2 * Real.sqrt 2 * (1 - ε'))) *
            ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' ^ 2 := by ring

/-- **First-order plus quadratic remainder Cholesky perturbation bound (Chang–Paige–Stewart)**:
for `M.PosDef`, `M_hat.IsSymm`, and `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F < 1`,
`‖L - L_hat‖_F ≤ (1 / √2) * ‖L‖_2 * ε' + (3 / (2 * √2 * (1 - ε'))) * ‖L‖_2 * ε' ^ 2`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_quadratic {M M_hat : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM_hat_symm : M_hat.IsSymm)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1) :
    let hM_hat := hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm hpert
    let ε' := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖
    let L := hM.posSemidef.minimalCholesky
    ‖L - hM_hat.posSemidef.minimalCholesky‖ ≤
      (1 / Real.sqrt 2) * ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' +
        (3 / (2 * Real.sqrt 2 * (1 - ε'))) *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ε' ^ 2 :=
  hM.frobenius_norm_minimalCholesky_sub_le_quadratic_of_posDef
    (hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm hpert) hpert

/-- **Clean linear Cholesky perturbation bound (`ℓ₂` factor norm, pre-certified target)**:
whenever `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F ≤ 1 / 5`, one has `‖L - L_hat‖_F ≤ ‖L‖_2 * ε'`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef {M M_hat : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM_hat : M_hat.PosDef)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5) :
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
        (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖) := by
  let ε' := ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖
  have hε_nonneg : 0 ≤ ε' := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpert_lt : ε' < 1 := hpert.trans_lt (by norm_num)
  have h1ε_pos : 0 < 1 - ε' := sub_pos.mpr hpert_lt
  have hcoeff_le_one : (1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε') ≤ 1 := by
    rw [div_le_one h1ε_pos]
    refine (sq_le_sq₀ (by positivity) h1ε_pos.le).mp ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg ε']
  refine (hM.frobenius_norm_minimalCholesky_sub_le_of_posDef hM_hat hpert_lt).trans ?_
  calc
    ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε'
      ≤ 1 * ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε' :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff_le_one (norm_nonneg _)) hε_nonneg
    _ = ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε' := by ring

/-- **Clean linear Cholesky perturbation bound (`ℓ₂` factor norm)**: whenever `M.PosDef`,
`M_hat.IsSymm`, and `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F ≤ 1 / 5`, one has
`‖L - L_hat‖_F ≤ ‖L‖_2 * ε'`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_linear {M M_hat : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM_hat_symm : M_hat.IsSymm)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5) :
    let hM_hat := hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm
      (hpert.trans_lt (by norm_num))
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
        (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖) :=
  hM.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef
    (hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm (hpert.trans_lt (by norm_num))) hpert

/-- **Clean linear Cholesky perturbation bound (Frobenius factor norm, pre-certified target)**:
whenever `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F ≤ 1 / 5`, one has `‖L - L_hat‖_F ≤ ‖L‖_F * ε'`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_frobenius_linear_of_posDef
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef) (hM_hat : M_hat.PosDef)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5) :
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ‖hM.posSemidef.minimalCholesky‖ *
        (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖) :=
  (hM.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef hM_hat hpert).trans <|
    mul_le_mul_of_nonneg_right
      (norm_toEuclideanCLM_le_frobenius_norm hM.posSemidef.minimalCholesky)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Clean linear Cholesky perturbation bound (Frobenius factor norm)**: whenever `M.PosDef`,
`M_hat.IsSymm`, and `ε' = ‖M⁻¹‖_2 * ‖M - M_hat‖_F ≤ 1 / 5`, one has
`‖L - L_hat‖_F ≤ ‖L‖_F * ε'`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_frobenius_linear {M M_hat : Matrix ι ι ℝ}
    (hM : M.PosDef) (hM_hat_symm : M_hat.IsSymm)
    (hpert : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5) :
    let hM_hat := hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm
      (hpert.trans_lt (by norm_num))
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ‖hM.posSemidef.minimalCholesky‖ *
        (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖) :=
  hM.frobenius_norm_minimalCholesky_sub_le_frobenius_linear_of_posDef
    (hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm (hpert.trans_lt (by norm_num))) hpert

/-- Condition-number form of the global forward Cholesky perturbation bound on `[Nonempty ι]`
for pre-certified `hM_hat : M_hat.PosDef`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_of_posDef_of_l2CondNumber [Nonempty ι]
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef) (hM_hat : M_hat.PosDef)
    (hpert : M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖) < 1) :
    let ε' := M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖)
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε' := by
  intro ε'
  have hpert' : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1 := by
    rwa [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat]
  simpa only [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat] using
    hM.frobenius_norm_minimalCholesky_sub_le_of_posDef hM_hat hpert'

/-- Condition-number form of the global forward Cholesky perturbation bound on `[Nonempty ι]`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_of_l2CondNumber [Nonempty ι]
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef) (hM_hat_symm : M_hat.IsSymm)
    (hpert : M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖) < 1) :
    let hpert' : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ < 1 := by
      rwa [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat]
    let hM_hat := hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm hpert'
    let ε' := M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖)
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ * ε' :=
  hM.frobenius_norm_minimalCholesky_sub_le_of_posDef_of_l2CondNumber
    (hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm
      (by rwa [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat])) hpert

/-- Condition-number form of the linear Cholesky perturbation bound (`ε' ≤ 1 / 5`) on
`[Nonempty ι]` for pre-certified `hM_hat : M_hat.PosDef`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef_of_l2CondNumber [Nonempty ι]
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef) (hM_hat : M_hat.PosDef)
    (hpert : M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖) ≤ 1 / 5) :
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
        (M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖)) := by
  have hpert' : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5 := by
    rwa [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat]
  simpa only [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat] using
    hM.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef hM_hat hpert'

/-- Condition-number form of the linear Cholesky perturbation bound (`ε' ≤ 1 / 5`) on
`[Nonempty ι]`. -/
theorem PosDef.frobenius_norm_minimalCholesky_sub_le_linear_of_l2CondNumber [Nonempty ι]
    {M M_hat : Matrix ι ι ℝ} (hM : M.PosDef) (hM_hat_symm : M_hat.IsSymm)
    (hpert : M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖) ≤ 1 / 5) :
    let hpert' : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5 := by
      rwa [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat]
    let hM_hat := hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm
      (hpert'.trans_lt (by norm_num))
    ‖hM.posSemidef.minimalCholesky - hM_hat.posSemidef.minimalCholesky‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ *
        (M.l2CondNumber * (‖M - M_hat‖ / ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖)) := by
  have hpert' : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖M - M_hat‖ ≤ 1 / 5 := by
    rwa [hM.norm_inv_mul_frobenius_sub_eq_l2CondNumber M_hat]
  exact hM.frobenius_norm_minimalCholesky_sub_le_linear_of_posDef_of_l2CondNumber
    (hM.posDef_of_frobenius_perturbation_lt_one hM_hat_symm (hpert'.trans_lt (by norm_num)))
    hpert

/-- `Fin p` bridge for `TauCeti.cholesky`: global forward perturbation bound between bundled
positive definite matrices `A, B : TauCeti.PosDefMatrix p`. -/
theorem frobenius_norm_tauCeti_cholesky_sub_le {p : ℕ} (A B : TauCeti.PosDefMatrix p)
    (hpert : ‖toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (A.val : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ *
      ‖(A.val : Matrix (Fin p) (Fin p) ℝ) - (B.val : Matrix (Fin p) (Fin p) ℝ)‖ < 1) :
    let ε' := ‖toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (A.val : Matrix (Fin p) (Fin p) ℝ)⁻¹‖ *
      ‖(A.val : Matrix (Fin p) (Fin p) ℝ) - (B.val : Matrix (Fin p) (Fin p) ℝ)‖
    ‖(TauCeti.cholesky A).val - (TauCeti.cholesky B).val‖ ≤
      ((1 / Real.sqrt 2) * Real.sqrt (1 + ε') / (1 - ε')) *
        ‖toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (TauCeti.cholesky A).val‖ * ε' := by
  intro ε'
  have hbound := A.property.frobenius_norm_minimalCholesky_sub_le_of_posDef B.property hpert
  rwa [PosSemidef.minimalCholesky_eq_tauCeti_cholesky A,
    PosSemidef.minimalCholesky_eq_tauCeti_cholesky B] at hbound

end ForwardPerturbation

/-! ### 3. Asymptotic Sharpness of `1 / √2` and Threshold Breakdown -/

section SharpnessAndBreakdown

private lemma sum_univ_eq_add_two_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ i₁ : ι} (hi : i₀ ≠ i₁) (f : ι → ℝ) :
    ∑ k : ι, f k = f i₀ + f i₁ + ∑ k ∈ (Finset.univ.erase i₀).erase i₁, f k := by
  have h₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f h₁, add_assoc]

/-- Symmetric off-diagonal rank-two perturbation `1 + δ (E_{i₀, i₁} + E_{i₁, i₀})` of the
identity matrix on `Matrix ι ι ℝ`. -/
def choleskyOffDiagPerturb {ι : Type*} [DecidableEq ι] (i₀ i₁ : ι) (δ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then δ
    else if i = j then 1
    else 0

theorem choleskyOffDiagPerturb_def {ι : Type*} [DecidableEq ι] (i₀ i₁ : ι) (δ : ℝ) :
    choleskyOffDiagPerturb i₀ i₁ δ =
      Matrix.of fun i j ↦
        if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then δ
        else if i = j then 1
        else 0 := by
  rfl

@[simp, grind =]
theorem choleskyOffDiagPerturb_apply {ι : Type*} [DecidableEq ι] (i₀ i₁ i j : ι) (δ : ℝ) :
    choleskyOffDiagPerturb i₀ i₁ δ i j =
      if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then δ
      else if i = j then 1
      else 0 := by
  rfl

/-- **Asymptotic sharpness of the leading constant `1 / √2` on any finite linear order**: for
distinct ordered indices `i₀ < i₁` in `ι` and `0 < δ < 1`, `M = 1` and
`M_hat = choleskyOffDiagPerturb i₀ i₁ δ` are positive definite with
`‖M - M_hat‖_F = √2 * δ` and
`‖L - L_hat‖_F ≥ (1 / √2) * (‖M⁻¹‖_2 * ‖M - M_hat‖_F) * ‖L‖_2`. -/
theorem choleskyPerturbation_sharp_constant {ι : Type*} [Fintype ι] [LinearOrder ι]
    {i₀ i₁ : ι} (hi : i₀ < i₁) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ hM_hat : (choleskyOffDiagPerturb i₀ i₁ δ).PosDef,
      ‖(1 : Matrix ι ι ℝ) - choleskyOffDiagPerturb i₀ i₁ δ‖ = Real.sqrt 2 * δ ∧
      (1 / Real.sqrt 2) *
          (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ *
            ‖(1 : Matrix ι ι ℝ) - choleskyOffDiagPerturb i₀ i₁ δ‖) *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
            (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).posSemidef.minimalCholesky‖ ≤
        ‖(PosDef.one : (1 : Matrix ι ι ℝ).PosDef).posSemidef.minimalCholesky -
          hM_hat.posSemidef.minimalCholesky‖ := by
  have hne : i₀ ≠ i₁ := hi.ne
  let L_hat : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦
      if i = i₁ ∧ j = i₀ then δ
      else if i = j then (if i = i₁ then Real.sqrt (1 - δ ^ 2) else 1)
      else 0
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have hL_pos : L_hat.IsPosDiagLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : i < j := by simpa using hij
      simp only [L_hat, Matrix.of_apply, hij'.ne, ↓reduceIte]
      split_ifs with h1
      · exact absurd (h1.1 ▸ h1.2 ▸ hij') (not_lt_of_gt hi)
      · rfl
    · simp only [L_hat, Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd (h1.1.symm.trans h1.2) hne.symm
      · exact Real.sqrt_pos.mpr h1δ_pos
      · exact zero_lt_one
  have hL_entry : ∀ i j : ι, L_hat i j =
      if i = i₁ ∧ j = i₀ then δ
      else if i = j then (if i = i₁ then Real.sqrt (1 - δ ^ 2) else 1)
      else 0 := fun _ _ ↦ rfl
  have hgram : L_hat * L_hatᵀ = choleskyOffDiagPerturb i₀ i₁ δ := by
    ext i j
    rw [Matrix.mul_apply, sum_univ_eq_add_two_real hne]
    simp only [Matrix.transpose_apply]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, L_hat i k * L_hat j k =
        if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then 0
        else if i = j then (if i = i₀ ∨ i = i₁ then 0 else 1)
        else 0 := by
      by_cases hij : i = j
      · subst j
        by_cases hi0 : i = i₀
        · subst i
          have h0 : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, L_hat i₀ k * L_hat i₀ k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
              simp [L_hat, hne, hk0.symm]
          simp [h0]
        · by_cases hi1 : i = i₁
          · subst i
            have h0 : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, L_hat i₁ k * L_hat i₁ k = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
                have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
                simp [L_hat, hk0, hk1.symm]
            simp [h0]
          · have hi_mem : i ∈ (Finset.univ.erase i₀).erase i₁ :=
              Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩⟩
            have hsingle : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, L_hat i k * L_hat i k = 1 := by
              rw [Finset.sum_eq_single i]
              · simp [L_hat, hi0, hi1]
              · intro k _ hki
                simp [L_hat, hi1, hki.symm]
              · intro hnot; exact absurd hi_mem hnot
            simp [hsingle, hi0, hi1]
      · have h0 : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, L_hat i k * L_hat j k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
            by_cases hik : i = k
            · subst k
              simp [L_hat, hk0, hk1, Ne.symm hij]
            · simp [L_hat, hk0, hik]
        simp [h0, hij]
    rw [htail]
    simp only [hL_entry, choleskyOffDiagPerturb_apply]
    by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;>
      by_cases hj0 : j = i₀ <;> by_cases hj1 : j = i₁
    all_goals try exact absurd (hi0.symm.trans hi1) hne
    all_goals try exact absurd (hj0.symm.trans hj1) hne
    · subst i; subst j; simp [hne]
    · subst i; subst j; simp [hne]
    · subst i; simp [hne, hj0, hj1, Ne.symm hj0]
    · subst i; subst j; simp [hne, hne.symm]
    · subst i; subst j; simp [hne.symm, Real.mul_self_sqrt h1δ_pos.le]; ring
    · subst i; simp [hne.symm, hj0, hj1, Ne.symm hj1]
    · subst j; simp [hne, hi0, hi1]
    · subst j; simp [hi0, hi1]
    · by_cases hij : i = j
      · subst j; simp [hi0, hi1]
      · simp [hi0, hi1, hj0, hj1, hij]
  have hM_hat : (choleskyOffDiagPerturb i₀ i₁ δ).PosDef := by
    rw [← hgram]; exact posDef_mul_transpose_self_of_isUnit hL_pos.isUnit
  have hfrob_sub : ‖(1 : Matrix ι ι ℝ) - choleskyOffDiagPerturb i₀ i₁ δ‖ =
      Real.sqrt 2 * δ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_sq_real, mul_pow, Real.sq_sqrt (by norm_num)]
    have hrow : ∀ i : ι, ∑ j : ι, ((1 - choleskyOffDiagPerturb i₀ i₁ δ) i j) ^ 2 =
        if i = i₀ ∨ i = i₁ then δ ^ 2 else 0 := fun i ↦ by
      rw [sum_univ_eq_add_two_real hne]
      have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
          ((1 - choleskyOffDiagPerturb i₀ i₁ δ) i k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
          simp [Matrix.sub_apply, Matrix.one_apply, choleskyOffDiagPerturb_apply, hk0, hk1]
      rw [htail, add_zero]
      by_cases hi0 : i = i₀
      · subst i; simp [Matrix.sub_apply, choleskyOffDiagPerturb_apply, hne]
      · by_cases hi1 : i = i₁
        · subst i; simp [Matrix.sub_apply, choleskyOffDiagPerturb_apply, hne.symm]
        · simp [Matrix.sub_apply, choleskyOffDiagPerturb_apply, hi0, hi1]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, sum_univ_eq_add_two_real hne]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (if k = i₀ ∨ k = i₁ then δ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        simp [hk0, hk1]
    rw [htail]
    simp [hne]; ring
  refine ⟨hM_hat, hfrob_sub, ?_⟩
  have hL1 : (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).posSemidef.minimalCholesky = 1 :=
    PosSemidef.minimalCholesky_one _
  have hL2 : hM_hat.posSemidef.minimalCholesky = L_hat :=
    hM_hat.posSemidef.minimalCholesky_eq_of_isMinimal hL_pos.isMinimalLowerTriangular hgram
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
      simp at this⟩⟩
  rw [inv_one, hL1, hL2, map_one, norm_one, hfrob_sub]
  have hlhs : (1 / Real.sqrt 2) * (1 * (Real.sqrt 2 * δ)) * 1 = δ := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [hlhs]
  refine (sq_le_sq₀ hδ0.le (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_real]
  have hrow_i1 : ∑ j : ι, ((1 - L_hat) i₁ j) ^ 2 =
      δ ^ 2 + (1 - Real.sqrt (1 - δ ^ 2)) ^ 2 := by
    rw [sum_univ_eq_add_two_real hne]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, ((1 - L_hat) i₁ k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        simp [Matrix.sub_apply, L_hat, hk0, Ne.symm hk1]
    rw [htail, add_zero]
    simp only [Matrix.sub_apply, Matrix.one_apply, L_hat, Matrix.of_apply, hne.symm,
      ↓reduceIte, and_self, and_false, zero_sub, even_two, Even.neg_pow]
  have hnonneg : ∀ i ∈ Finset.univ.erase i₁, 0 ≤ ∑ j : ι, ((1 - L_hat) i j) ^ 2 := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_ge : δ ^ 2 + (1 - Real.sqrt (1 - δ ^ 2)) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ((1 - L_hat) i j) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), hrow_i1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hnonneg)
  nlinarith [sq_nonneg (1 - Real.sqrt (1 - δ ^ 2))]

/-- **Asymptotic sharpness of `1 / √2` on any nontrivial finite linear order (`[Nontrivial ι]`)**:
for every `0 < δ < 1`, there exists a positive definite matrix `M_hat` at Frobenius distance
`√2 * δ` from `1` attaining `‖L - L_hat‖_F ≥ (1 / √2) * (‖1⁻¹‖_2 * ‖1 - M_hat‖_F) * ‖L‖_2`. -/
theorem exists_choleskyPerturbation_sharp_constant {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Nontrivial ι] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (M_hat : Matrix ι ι ℝ) (hM_hat : M_hat.PosDef),
      ‖(1 : Matrix ι ι ℝ) - M_hat‖ = Real.sqrt 2 * δ ∧
      (1 / Real.sqrt 2) *
          (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ *
            ‖(1 : Matrix ι ι ℝ) - M_hat‖) *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
            (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).posSemidef.minimalCholesky‖ ≤
        ‖(PosDef.one : (1 : Matrix ι ι ℝ).PosDef).posSemidef.minimalCholesky -
          hM_hat.posSemidef.minimalCholesky‖ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨hM_hat, h1, h2⟩ := choleskyPerturbation_sharp_constant hlt hδ0 hδ1
    exact ⟨choleskyOffDiagPerturb a b δ, hM_hat, h1, h2⟩
  · obtain ⟨hM_hat, h1, h2⟩ := choleskyPerturbation_sharp_constant hgt hδ0 hδ1
    exact ⟨choleskyOffDiagPerturb b a δ, hM_hat, h1, h2⟩

/-- Singular symmetric diagonal matrix with `0` at index `i₀` and `1` on all other diagonal
entries, at unit relative distance from `1`. -/
def choleskyThresholdBreakdown {ι : Type*} [DecidableEq ι] (i₀ : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i : ι ↦ if i = i₀ then 0 else 1

theorem choleskyThresholdBreakdown_def {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    choleskyThresholdBreakdown i₀ =
      Matrix.diagonal fun i : ι ↦ if i = i₀ then 0 else 1 := by
  rfl

@[simp, grind =]
theorem choleskyThresholdBreakdown_apply {ι : Type*} [DecidableEq ι] (i₀ i j : ι) :
    choleskyThresholdBreakdown i₀ i j =
      if i = j then (if i = i₀ then 0 else 1) else 0 := by
  rw [choleskyThresholdBreakdown_def, diagonal_apply]

/-- **Sharpness of the threshold `ε' < 1` on any finite index type**: at `M = 1` and
`M_hat = choleskyThresholdBreakdown i₀`, `M_hat` is symmetric and both the operator-norm and
Frobenius perturbation ratios equal `1`, yet `¬ M_hat.PosDef`. -/
theorem choleskyPerturbation_breakdown_at_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    (choleskyThresholdBreakdown i₀).IsSymm ∧
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ *
        ‖(1 : Matrix ι ι ℝ) - choleskyThresholdBreakdown i₀‖ = 1 ∧
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
          ((1 : Matrix ι ι ℝ) - choleskyThresholdBreakdown i₀)‖ = 1 ∧
      ¬ (choleskyThresholdBreakdown i₀).PosDef := by
  have hsymm : (choleskyThresholdBreakdown i₀).IsSymm := isSymm_diagonal _
  have hfrob : ‖(1 : Matrix ι ι ℝ) - choleskyThresholdBreakdown i₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_real, one_pow]
    have hrow : ∀ i : ι, ∑ j : ι, ((1 - choleskyThresholdBreakdown i₀) i j) ^ 2 =
        if i = i₀ then 1 else 0 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.sub_apply, Matrix.one_apply_eq, choleskyThresholdBreakdown_apply,
          ↓reduceIte]
        split_ifs <;> norm_num
      · intro j _ hji
        simp [Matrix.sub_apply, choleskyThresholdBreakdown_apply, Ne.symm hji]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
    simp
  have hop_sub : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ)
      ((1 : Matrix ι ι ℝ) - choleskyThresholdBreakdown i₀)‖ = 1 := by
    refine le_antisymm ((norm_toEuclideanCLM_le_frobenius_norm _).trans_eq hfrob) ?_
    let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hact : toEuclideanCLM (n := ι) (𝕜 := ℝ)
        ((1 : Matrix ι ι ℝ) - choleskyThresholdBreakdown i₀) e₀ = e₀ := by
      ext i
      rw [ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
      · by_cases hi : i = i₀
        · subst i
          simp [e₀, Matrix.sub_apply, choleskyThresholdBreakdown_apply]
        · simp [e₀, hi, Matrix.sub_apply, choleskyThresholdBreakdown_apply]
      · intro k _ hk0
        simp [e₀, hk0]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    have hle := (toEuclideanCLM (n := ι) (𝕜 := ℝ)
      ((1 : Matrix ι ι ℝ) - choleskyThresholdBreakdown i₀)).le_opNorm e₀
    rwa [hact, he₀, mul_one] at hle
  have hnot_pos : ¬ (choleskyThresholdBreakdown i₀).PosDef := fun hpos ↦ by
    have hdet : (choleskyThresholdBreakdown i₀).det = 0 := by
      rw [choleskyThresholdBreakdown_def, det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
    exact hpos.det_pos.ne' hdet
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
      simp at this⟩⟩
  refine ⟨hsymm, ?_, ?_, hnot_pos⟩
  · rw [inv_one, map_one, norm_one, hfrob, mul_one]
  · rw [inv_one, map_one, norm_one, hop_sub, mul_one]

/-- **Sharpness of the threshold `ε' < 1` on any nonempty finite index type (`[Nonempty ι]`)**:
there exists a symmetric matrix `M_hat` with both operator-norm and Frobenius perturbation ratios
equal to `1` such that `¬ M_hat.PosDef`. -/
theorem exists_choleskyPerturbation_breakdown_at_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ∃ M_hat : Matrix ι ι ℝ,
      M_hat.IsSymm ∧
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ *
        ‖(1 : Matrix ι ι ℝ) - M_hat‖ = 1 ∧
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) ((1 : Matrix ι ι ℝ) - M_hat)‖ = 1 ∧
      ¬ M_hat.PosDef :=
  ⟨choleskyThresholdBreakdown (Classical.arbitrary ι),
    choleskyPerturbation_breakdown_at_one (Classical.arbitrary ι)⟩

/-- Symmetric `2 × 2` perturbation `![![1, δ], ![δ, 1]]` of the identity matrix. -/
def choleskyOffDiagPerturbFinTwo (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else δ

theorem choleskyOffDiagPerturbFinTwo_def (δ : ℝ) :
    choleskyOffDiagPerturbFinTwo δ = Matrix.of fun i j ↦ if i = j then 1 else δ := by
  rfl

@[simp, grind =]
theorem choleskyOffDiagPerturbFinTwo_apply (δ : ℝ) (i j : Fin 2) :
    choleskyOffDiagPerturbFinTwo δ i j = if i = j then 1 else δ := by
  rfl

private lemma choleskyOffDiagPerturbFinTwo_eq_perturb (δ : ℝ) :
    choleskyOffDiagPerturbFinTwo δ = choleskyOffDiagPerturb (0 : Fin 2) 1 δ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Asymptotic sharpness of the leading constant `1 / √2` on `Fin 2`**: for every `0 < δ < 1`,
`M = 1` and `M_hat = choleskyOffDiagPerturbFinTwo δ` are positive definite with
`‖M - M_hat‖_F = √2 * δ` and
`‖L - L_hat‖_F ≥ (1 / √2) * (‖M⁻¹‖_2 * ‖M - M_hat‖_F) * ‖L‖_2`. -/
theorem choleskyPerturbation_sharp_constant_fin_two {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ hM_hat : (choleskyOffDiagPerturbFinTwo δ).PosDef,
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - choleskyOffDiagPerturbFinTwo δ‖ = Real.sqrt 2 * δ ∧
      (1 / Real.sqrt 2) *
          (‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ *
            ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - choleskyOffDiagPerturbFinTwo δ‖) *
          ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
            (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).posSemidef.minimalCholesky‖ ≤
        ‖(PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).posSemidef.minimalCholesky -
          hM_hat.posSemidef.minimalCholesky‖ := by
  rw [choleskyOffDiagPerturbFinTwo_eq_perturb]
  exact choleskyPerturbation_sharp_constant (by decide : (0 : Fin 2) < 1) hδ0 hδ1

/-- Singular symmetric `2 × 2` matrix `diagonal ![0, 1]` at unit relative distance from `1`. -/
def choleskyThresholdBreakdownFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 1

theorem choleskyThresholdBreakdownFinTwo_def :
    choleskyThresholdBreakdownFinTwo =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 1 := by
  rfl

@[simp, grind =]
theorem choleskyThresholdBreakdownFinTwo_apply (i j : Fin 2) :
    choleskyThresholdBreakdownFinTwo i j =
      if i = j then (if i = 0 then 0 else 1) else 0 := by
  rw [choleskyThresholdBreakdownFinTwo_def, diagonal_apply]

/-- **Sharpness of the threshold `ε' < 1` on `Fin 2`**: at `M = 1` and
`M_hat = choleskyThresholdBreakdownFinTwo`, `M_hat` is symmetric and both the operator-norm and
Frobenius perturbation ratios equal `1`, yet `¬ M_hat.PosDef`. -/
theorem choleskyPerturbation_breakdown_at_one_fin_two :
    choleskyThresholdBreakdownFinTwo.IsSymm ∧
      ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ *
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - choleskyThresholdBreakdownFinTwo‖ = 1 ∧
      ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ *
        ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) - choleskyThresholdBreakdownFinTwo)‖ = 1 ∧
      ¬ choleskyThresholdBreakdownFinTwo.PosDef :=
  choleskyPerturbation_breakdown_at_one (0 : Fin 2)

end SharpnessAndBreakdown

end Matrix
