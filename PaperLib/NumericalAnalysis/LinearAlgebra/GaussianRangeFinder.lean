module

public import PaperLib.LinearAlgebra.Matrix.PseudoinverseProj
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.LinearAlgebra.Matrix.PseudoinverseComplement
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedRangeFinder
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian Randomized Range-Finder Rank and Expectation Bounds

Almost-sure rank preservation for real Gaussian sketches, Halko–Martinsson–Tropp expected Frobenius
approximation error bounds (`p ≥ 2`), and complementary-projector aliases for
`(1 - (A * Ω).pinvProjLeft) * A` with `Ω ~ stdGaussianMatrix n (k + p)`, delegating contraction,
measurability, integrability, SVD tail reduction, and split tail bounds to
`PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedRangeFinder`:

1. **Almost-sure sketch rank**: for `l ≤ A.rank`, `A * Ω` a.s. has injective `mulVec` and rank `l`;
   for PSD `G` and `l ≤ G.rank`, `Ωᵀ * G * Ω` is a.s. positive definite and
   `((G * Ω).pinvProjLeft * G * (G * Ω).pinvProjLeft).rank = l`.
2. **Measurability & contraction**: `‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ ‖A‖` deterministically,
   giving Borel measurability and unconditional integrability of the residual and its square.
3. **HMT Frobenius expectation bounds**: for all `k : ℕ`, `2 ≤ p`,
   `𝔼[‖(I - P_{A Ω}) A‖_F ^ 2] ≤ (1 + k / (p - 1)) * ‖A - A_k‖_F ^ 2` and first-moment bound.
4. **HMT split Frobenius tail bounds**: delegates `(1 - (A * Ω).pinvProjLeft) * A` split deviation
   tail bounds to `RandomizedRangeFinder`.

## Main declarations

- `Matrix.ae_mulVec_injective_mul_stdGaussianMatrix`,
  `Matrix.PosSemidef.ae_posDef_transpose_mul_mul_stdGaussianMatrix`.
- `Matrix.frobenius_one_sub_pinvProjLeft_mul_le`,
  `Matrix.measurable_frobenius_one_sub_pinvProjLeft_mul`,
  `Matrix.integrable_frobenius_one_sub_pinvProjLeft_mul` / `_sq`.
- `Matrix.integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt` / `_le_hmt`.
- `Matrix.measureReal_frobenius_one_sub_pinvProjLeft_mul_gt_le_hmt_split` / `_le_ge_hmt_split`.

## References

* Andreas Bock, Martin S. Andersen, *Preconditioner Design via the Bregman Divergence*,
  arXiv:2304.12162 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. Almost-Sure Rank and Injectivity of Real Gaussian Sketches -/

section AlmostSureRank

/-- For any real matrix `A : Matrix (Fin m) (Fin n) ℝ` and any `l ≤ A.rank`, the sketched
matrix `A * Ω` almost surely has injective `mulVec` and rank `l` under `stdGaussianMatrix n l`. -/
theorem ae_mulVec_injective_mul_stdGaussianMatrix {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hl : l ≤ A.rank) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, Function.Injective (A * Ω).mulVec ∧ (A * Ω).rank = l := by
  by_cases hl0 : l = 0
  · subst hl0
    refine ae_of_all _ fun Ω ↦ ⟨fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i, ?_⟩
    have hle := (A * Ω).rank_le_card_width; rw [Fintype.card_fin] at hle; omega
  have hl_m : l ≤ m := hl.trans (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
  have hl_n : l ≤ n := hl.trans (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  let D := canonicalFullSVD A
  have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
  let P₁ : Matrix (Fin l) (Fin m) ℝ := (D.U.submatrix id (Fin.castLE hl_m))ᵀ
  let V₁ : Matrix (Fin n) (Fin l) ℝ := D.V.submatrix id (Fin.castLE hl_n)
  let S₁ : Matrix (Fin l) (Fin l) ℝ := Matrix.diagonal fun i : Fin l ↦
    D.s ⟨i.val, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.isLt hl_m, lt_of_lt_of_le i.isLt hl_n⟩⟩
  have hV₁ : V₁ᵀ * V₁ = 1 := by
    have hVtV := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
    ext a b; simpa [V₁, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun hVtV (Fin.castLE hl_n a)) (Fin.castLE hl_n b)
  have hS₁_unit : IsUnit S₁ := (Matrix.isUnit_iff_isUnit_det S₁).mpr <| by
    rw [Matrix.det_diagonal]; exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ((hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
        ⟨i.val, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.isLt hl_m, lt_of_lt_of_le i.isLt hl_n⟩⟩).mpr
        (lt_of_lt_of_le i.isLt hl)).ne')
  have hP₁A : P₁ * A = S₁ * V₁ᵀ := by
    have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
    have hP₁U : P₁ * D.U = Matrix.of fun (i : Fin l) (a : Fin m) ↦
        if (i : ℕ) = (a : ℕ) then 1 else 0 := by
      ext i a; simpa [P₁, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
        congrFun (congrFun hUtU (Fin.castLE hl_m i)) a
    have hP₁US : P₁ * D.U * D.sigmaMatrix = Matrix.of fun (i : Fin l) (c : Fin n) ↦
        if (i : ℕ) = (c : ℕ) then
          D.s ⟨i.val, Nat.lt_min.mpr ⟨lt_of_lt_of_le i.isLt hl_m, lt_of_lt_of_le i.isLt hl_n⟩⟩
        else 0 := by
      ext i c; rw [Matrix.mul_apply, hP₁U, Finset.sum_eq_single (Fin.castLE hl_m i)
        (fun a _ ha ↦ by simp [show (i : ℕ) ≠ (a : ℕ) from fun h ↦ ha (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Matrix.of_apply, Fin.val_castLE, ↓reduceIte, one_mul, FullSVD.sigmaMatrix_apply]
      split_ifs <;> rfl
    rw [hD.2.2.2.2, FullSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₁US]
    ext i b; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hl_n i) (fun c _ hc ↦ by
        simp [show (i : ℕ) ≠ (c : ℕ) from fun h ↦ hc (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [S₁, V₁, Matrix.diagonal_mul]
  filter_upwards [(measurePreserving_transpose_mul_stdGaussianMatrix (n := l)
    hV₁).quasiMeasurePreserving.ae (ae_posDef_mul_transpose_stdGaussianMatrix (k := l) le_rfl)]
    with Ω hΩ
  have hZ_unit : IsUnit (V₁ᵀ * Ω) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    have hdet_pos : 0 < ((V₁ᵀ * Ω) * (V₁ᵀ * Ω)ᵀ).det := hΩ.det_pos
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet_pos
    exact Ne.isUnit (fun h0 ↦ by rw [h0, sq, mul_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos)
  have hprod_unit : IsUnit (P₁ * (A * Ω)) := by
    rw [← Matrix.mul_assoc, hP₁A, Matrix.mul_assoc]; exact hS₁_unit.mul hZ_unit
  have hinj : Function.Injective (A * Ω).mulVec := fun x y hxy ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hprod_unit)
      (by simpa [Matrix.mulVec_mulVec] using congrArg (P₁ *ᵥ ·) hxy)
  exact ⟨hinj, by simpa [Fintype.card_fin] using
    ((A * Ω).rank_eq_card_iff_mulVec_injective).mpr hinj⟩

/-- For any positive semidefinite matrix `G : Matrix (Fin n) (Fin n) ℝ` and any `l ≤ G.rank`, under
`Ω ~ stdGaussianMatrix n l`, almost surely `Ωᵀ * G * Ω` is positive definite, `(G * Ω).mulVec` is
injective with `(G * Ω).rank = l`, and
`((G * Ω).pinvProjLeft * G * (G * Ω).pinvProjLeft).rank = l`. -/
theorem PosSemidef.ae_posDef_transpose_mul_mul_stdGaussianMatrix {n l : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) (hl : l ≤ G.rank) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l,
      (Ωᵀ * G * Ω).PosDef ∧ Function.Injective (G * Ω).mulVec ∧
      (G * Ω).rank = l ∧ ((G * Ω).pinvProjLeft * G * (G * Ω).pinvProjLeft).rank = l := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt G
  have hR_symm : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hR_rk : l ≤ R.rank := by
    rw [← Matrix.rank_conjTranspose_mul_self R,
      show Rᴴ * R = G from by simpa only [conjTranspose_eq_transpose_of_trivial, hR_symm] using hRR]
    exact hl
  have hsq_zero (v : Fin n → ℝ) (hv : R *ᵥ (R *ᵥ v) = 0) : R *ᵥ v = 0 := by
    have hdot : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 0 := by
      have h1 := congrArg (dotProduct v) hv
      rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm, dotProduct_zero] at h1
    by_contra hne
    have hpos := (Matrix.dotProduct_self_star_pos_iff (v := R *ᵥ v)).mpr hne
    rw [star_trivial] at hpos; linarith
  filter_upwards [ae_mulVec_injective_mul_stdGaussianMatrix R hR_rk] with Ω ⟨hRΩ_inj, _⟩
  have hΩGΩ_pd : (Ωᵀ * G * Ω).PosDef := by
    rw [show Ωᵀ * G * Ω = (R * Ω)ᵀ * (R * Ω) by
      rw [Matrix.transpose_mul, ← hRR, Matrix.mul_assoc, Matrix.mul_assoc, hR_symm,
        ← Matrix.mul_assoc Ωᵀ]]
    refine PosDef.of_dotProduct_mulVec_pos (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (R * Ω)).isHermitian) fun x hx ↦ ?_
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := (R * Ω) *ᵥ x)).mpr
      fun h0 ↦ hx (hRΩ_inj (by simpa [Matrix.mulVec_zero] using h0))
  have hGΩ_inj : Function.Injective (G * Ω).mulVec := fun x y hxy ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hΩGΩ_pd.isUnit)
      (by simpa only [Matrix.mul_assoc, Matrix.mulVec_mulVec] using congrArg (Ωᵀ *ᵥ ·) hxy)
  have hGΩ_rk : (G * Ω).rank = l := by
    simpa [Fintype.card_fin] using ((G * Ω).rank_eq_card_iff_mulVec_injective).mpr hGΩ_inj
  let P : Matrix (Fin n) (Fin n) ℝ := (G * Ω).pinvProjLeft
  have hP_GΩ : P * (G * Ω) = G * Ω := pinvProjLeft_mul (G * Ω)
  have hGΩ_P : (G * Ω)ᵀ * P = (G * Ω)ᵀ := by
    simpa [Matrix.transpose_mul] using
      congrArg Matrix.transpose (show Pᵀ * (G * Ω) = G * Ω by rw [transpose_pinvProjLeft, hP_GΩ])
  let M : Matrix (Fin l) (Fin l) ℝ := (G * Ω)ᵀ * (P * G * P) * (G * Ω)
  have hM_inj : Function.Injective M.mulVec := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]; intro x hx
    have hx1 : (G * Ω)ᵀ *ᵥ (G *ᵥ ((G * Ω) *ᵥ x)) = 0 := by
      rw [mulVecLin_apply, show M = (G * Ω)ᵀ * G * (G * Ω) from by
        calc M = ((G * Ω)ᵀ * P) * G * (P * (G * Ω)) := by simp only [M, Matrix.mul_assoc]
          _ = (G * Ω)ᵀ * G * (G * Ω) := by rw [hGΩ_P, hP_GΩ]] at hx
      simpa only [← Matrix.mulVec_mulVec] using hx
    have hx_dot : ((G * Ω) *ᵥ x) ⬝ᵥ (R *ᵥ (R *ᵥ ((G * Ω) *ᵥ x))) = 0 := by
      have h1 := congrArg (dotProduct x) hx1
      rwa [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_zero,
        show G *ᵥ ((G * Ω) *ᵥ x) = R *ᵥ (R *ᵥ ((G * Ω) *ᵥ x)) from by
          rw [← hRR, ← Matrix.mulVec_mulVec]] at h1
    have hRGΩ : R *ᵥ ((G * Ω) *ᵥ x) = 0 := by
      have hsq0 : (R *ᵥ ((G * Ω) *ᵥ x)) ⬝ᵥ (R *ᵥ ((G * Ω) *ᵥ x)) = 0 := by
        rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm] at hx_dot
      by_contra hne
      have hpos := (Matrix.dotProduct_self_star_pos_iff (v := R *ᵥ ((G * Ω) *ᵥ x))).mpr hne
      rw [star_trivial] at hpos; linarith
    have hRΩx : (R * Ω) *ᵥ x = 0 := by
      have h1 : R *ᵥ (R *ᵥ (Ω *ᵥ x)) = (G * Ω) *ᵥ x := calc
        R *ᵥ (R *ᵥ (Ω *ᵥ x)) = (R * R) *ᵥ (Ω *ᵥ x) := Matrix.mulVec_mulVec _ _ _
        _ = G *ᵥ (Ω *ᵥ x) := by rw [hRR]
        _ = (G * Ω) *ᵥ x := Matrix.mulVec_mulVec _ _ _
      have hRRR : R *ᵥ (R *ᵥ (R *ᵥ (Ω *ᵥ x))) = 0 := by rw [h1]; exact hRGΩ
      simpa only [Matrix.mulVec_mulVec] using hsq_zero _ (hsq_zero _ hRRR)
    exact hRΩ_inj (hRΩx.trans (Matrix.mulVec_zero _).symm)
  have hM_rk : M.rank = l := by
    simpa [Fintype.card_fin] using (M.rank_eq_card_iff_mulVec_injective).mpr hM_inj
  have hPGP_rk : (P * G * P).rank = l := le_antisymm
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      ((by dsimp only [P]; rw [pinvProjLeft_def]; exact Matrix.rank_mul_le_left _ _ :
        P.rank ≤ (G * Ω).rank).trans_eq hGΩ_rk)))
    (hM_rk ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  exact ⟨hΩGΩ_pd, hGΩ_inj, hGΩ_rk, hPGP_rk⟩

end AlmostSureRank

/-! ### 2. Contraction, Measurability, and Unconditional Integrability -/

section DeterministicAndMeasurability

open scoped Matrix.Norms.Frobenius in
/-- Deterministic Frobenius contraction of the complementary orthogonal range projection:
`‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ ‖A‖` for all matrices `A` and `Ω`. -/
theorem frobenius_one_sub_pinvProjLeft_mul_le {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ) :
    ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ ‖A‖ := by
  rw [pinvProjLeft_def, ← complRangeProjector_def]
  exact frobenius_complRangeProjector_mul_le A Ω

open scoped Matrix.Norms.Frobenius in
/-- Borel measurability of `Ω ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖`. -/
theorem measurable_frobenius_one_sub_pinvProjLeft_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖ := by
  simpa only [pinvProjLeft_def, ← complRangeProjector_def] using
    measurable_frobenius_complRangeProjector_mul (l := l) A

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Bochner integrability of `‖(1 - (A * Ω).pinvProjLeft) * A‖` under
`stdGaussianMatrix n l`. -/
theorem integrable_frobenius_one_sub_pinvProjLeft_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖)
      (stdGaussianMatrix n l) := by
  simpa only [pinvProjLeft_def, ← complRangeProjector_def] using
    integrable_frobenius_complRangeProjector_mul (l := l) A

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Bochner integrability of `‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2` under
`stdGaussianMatrix n l`. -/
theorem integrable_frobenius_one_sub_pinvProjLeft_mul_sq {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2)
      (stdGaussianMatrix n l) := by
  simpa only [pinvProjLeft_def, ← complRangeProjector_def] using
    integrable_frobenius_complRangeProjector_mul_sq (l := l) A

end DeterministicAndMeasurability

/-! ### 3. Halko–Martinsson–Tropp Expected Frobenius Approximation Error Bounds -/

section ExpectationBounds

open scoped Matrix.Norms.Frobenius in
private lemma continuous_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun M : Matrix m n ℝ ↦ ‖M‖) := by
  rw [show (fun M : Matrix m n ℝ ↦ ‖M‖) = fun M ↦ Real.sqrt (∑ i : m, ∑ j : n, ‖M i j‖ ^ 2)
    from funext fun M ↦ by rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp]
  fun_prop

private lemma measurable_trace_inv_sym (k : ℕ) :
    Measurable fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace := by
  have h1 : Measurable fun B : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      (B : Matrix (Fin k) (Fin k) ℝ).trace :=
    Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv

private lemma map_gramSym_k_add_p (k p : ℕ) :
    (stdGaussianMatrix k (k + p)).map (gramSym (k := k) (n := k + p)) =
      nonsingularWishartMeasure (p := k) ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have h := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rwa [show ((k + p : ℕ) : ℝ) = (k : ℝ) + p by push_cast; ring] at h

private lemma integrable_trace_inv_gramSym {k p : ℕ} (hp : 2 ≤ p) :
    Integrable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦ ((Ω₁ * Ω₁ᵀ)⁻¹).trace)
      (stdGaussianMatrix k (k + p)) := by
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let trL : SymMat →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ SymMat.subtype).toContinuousLinearMap
  have hi := trL.integrable_comp (integrable_id_inverseWishartMeasure (p := k)
    (n := (k : ℝ) + p) Matrix.PosDef.one (by linarith))
  rw [inverseWishartMeasure_def, inv_one, integrable_map_measure trL.continuous.aestronglyMeasurable
    measurable_symmetricInv.aemeasurable] at hi
  have htr_w : Integrable (fun W : SymMat ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      ((stdGaussianMatrix k (k + p)).map (gramSym (k := k) (n := k + p))) := by
    rw [map_gramSym_k_add_p k p]
    exact hi.congr (ae_of_all _ fun W ↦ by simp [trL, coe_symmetricInv])
  exact ((integrable_map_measure (measurable_trace_inv_sym k).aestronglyMeasurable
    (measurable_gramSym k (k + p)).aemeasurable).mp htr_w).congr
    (ae_of_all _ fun Ω₁ ↦ by simp [coe_gramSym])

open scoped Matrix.Norms.Frobenius in
private lemma integrable_and_integral_frobenius_mul_pinv_sq_fiber {s r k p : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ}
    (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef) :
    Integrable (fun Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ ↦ ‖T * Ω₂ * Ω₁.pinv‖ ^ 2)
      (stdGaussianMatrix r (k + p)) ∧
    ∫ Ω₂ : Matrix (Fin r) (Fin (k + p)) ℝ, ‖T * Ω₂ * Ω₁.pinv‖ ^ 2
        ∂(stdGaussianMatrix r (k + p)) = ‖T‖ ^ 2 * ((Ω₁ * Ω₁ᵀ)⁻¹).trace := by
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hS_symm : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
  have hmap := map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt T hΩ₁
  have hm {d : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
      Measurable (fun X : Matrix (Fin r) (Fin d) ℝ ↦ T * X * M) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hφ : Continuous (fun M : Matrix (Fin s) (Fin k) ℝ ↦ ‖M‖ ^ 2) :=
    (continuous_frobenius_norm (m := Fin s) (n := Fin k)).pow 2
  obtain ⟨hint_G, heq_G⟩ := integrable_and_integral_frobenius_mul_mul_sq_stdGaussianMatrix T S
  refine ⟨?_, ?_⟩
  · have hint2 : Integrable ((fun M : Matrix (Fin s) (Fin k) ℝ ↦ ‖M‖ ^ 2) ∘
        fun G : Matrix (Fin r) (Fin k) ℝ ↦ T * G * S) (stdGaussianMatrix r k) := hint_G
    rw [← integrable_map_measure hφ.aestronglyMeasurable (hm S).aemeasurable, ← hmap] at hint2
    exact (integrable_map_measure hφ.aestronglyMeasurable (hm Ω₁.pinv).aemeasurable).mp hint2
  · rw [← integral_map (hm Ω₁.pinv).aemeasurable hφ.aestronglyMeasurable, hmap,
      integral_map (hm S).aemeasurable hφ.aestronglyMeasurable]
    exact heq_G.trans (by rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hΩ₁.inv.posSemidef.nonneg])

open scoped Matrix.Norms.Frobenius in
private lemma measurable_frobenius_mul_pinv_sq {s r k p : ℕ} (T : Matrix (Fin s) (Fin r) ℝ) :
    Measurable fun q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ ↦
      ‖T * q.2 * q.1.pinv‖ ^ 2 :=
  ((continuous_frobenius_norm (m := Fin s) (n := Fin k)).pow 2).measurable.comp
    (TauCeti.measurable_matrix_mul.comp
      (((continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd).prodMk
        (Matrix.measurable_pinv_real.comp measurable_fst)))

open scoped Matrix.Norms.Frobenius in
private lemma integrable_and_integral_frobenius_mul_pinv_sq_prod {s r k p : ℕ} (hp : 2 ≤ p)
    (T : Matrix (Fin s) (Fin r) ℝ) :
    Integrable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ ↦
        ‖T * q.2 * q.1.pinv‖ ^ 2)
      ((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) ∧
    ∫ q : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ,
        ‖T * q.2 * q.1.pinv‖ ^ 2
        ∂((stdGaussianMatrix k (k + p)).prod (stdGaussianMatrix r (k + p))) =
      ‖T‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
  let μ₁ := stdGaussianMatrix k (k + p); let μ₂ := stdGaussianMatrix r (k + p)
  have hm_prod := measurable_frobenius_mul_pinv_sq (k := k) (p := p) T
  have hae_pd := ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := k + p)
    (Nat.le_add_right k p)
  have hint_prod : Integrable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ ×
      Matrix (Fin r) (Fin (k + p)) ℝ ↦ ‖T * q.2 * q.1.pinv‖ ^ 2) (μ₁.prod μ₂) := by
    refine (integrable_prod_iff hm_prod.aestronglyMeasurable).mpr
      ⟨hae_pd.mono fun _ h ↦ (integrable_and_integral_frobenius_mul_pinv_sq_fiber T h).1, ?_⟩
    refine ((integrable_trace_inv_gramSym hp).const_mul (‖T‖ ^ 2)).mono'
      (hm_prod.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [hae_pd] with Ω₁ hΩ₁
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ Ω₂, ‖‖T * Ω₂ * Ω₁.pinv‖ ^ 2‖ ∂μ₂) = ∫ Ω₂, ‖T * Ω₂ * Ω₁.pinv‖ ^ 2 ∂μ₂ from
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)),
      (integrable_and_integral_frobenius_mul_pinv_sq_fiber T hΩ₁).2]
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod _ hint_prod, integral_congr_ae (hae_pd.mono fun _ h ↦
    (integrable_and_integral_frobenius_mul_pinv_sq_fiber T h).2), integral_const_mul]
  let SymMat := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
  have hmap_int := integral_map (μ := μ₁)
    (f := fun W : SymMat ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
    (measurable_gramSym k (k + p)).aemeasurable (measurable_trace_inv_sym k).aestronglyMeasurable
  rw [map_gramSym_k_add_p k p] at hmap_int
  calc ‖T‖ ^ 2 * ∫ Ω₁, ((Ω₁ * Ω₁ᵀ)⁻¹).trace ∂μ₁
      = ‖T‖ ^ 2 * ∫ Ω₁, ((gramSym Ω₁ : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace ∂μ₁ := by
          simp only [coe_gramSym]
    _ = ‖T‖ ^ 2 * ((k : ℝ) / ((p : ℝ) - 1)) := by
          rw [← hmap_int, integral_trace_inv_nonsingularWishartMeasure_one k hp]

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp squared Frobenius expectation bound**: for all `k : ℕ`, `2 ≤ p`, and
every `A : Matrix (Fin m) (Fin n) ℝ`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`∫ Ω, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ≤ (1 + k / (p - 1)) * ‖A - A.truncatedSVD k‖ ^ 2`. -/
theorem integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ ^ 2 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  by_cases hk0 : k = 0
  · subst hk0
    simpa [truncatedSVD_zero] using integral_mono
      (integrable_frobenius_one_sub_pinvProjLeft_mul_sq A) (integrable_const (‖A‖ ^ 2)) fun Ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (frobenius_one_sub_pinvProjLeft_mul_le A Ω) 2
  by_cases hrk : A.rank ≤ k
  · have hae : ∀ᵐ Ω ∂stdGaussianMatrix n (k + p),
        ‖(1 - (A * Ω).pinvProjLeft) * A‖ = 0 := by
      simpa only [pinvProjLeft_def, ← complRangeProjector_def] using
        ae_frobenius_complRangeProjector_mul_eq_zero_of_rank_le (l := k + p)
          (Nat.le_add_right k p) A hrk
    rw [integral_eq_zero_of_ae (hae.mono fun _ hΩ ↦ by simp [hΩ])]
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg k) (by linarith)))
      (sq_nonneg _)
  · push Not at hrk
    have hkm : k < m := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_height)
    have hkn : k < n := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_width)
    obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, (Nat.add_sub_of_le hkm.le).symm⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hkn.le).symm⟩
    obtain ⟨D₂, splitFn, hmp, hD₂_frob, hpt_ae⟩ :=
      exists_svd_tail_complRangeProjector_ae_le A (Nat.le_add_right k p) hrk
    let μn := stdGaussianMatrix (k + r) (k + p)
    obtain ⟨hint_prod, heq_prod⟩ := integrable_and_integral_frobenius_mul_pinv_sq_prod hp D₂
    let f : Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ → ℝ :=
      fun q ↦ ‖D₂‖ ^ 2 + ‖D₂ * q.2 * q.1.pinv‖ ^ 2
    have hf_int : Integrable f ((stdGaussianMatrix k (k + p)).prod
        (stdGaussianMatrix r (k + p))) := (integrable_const (‖D₂‖ ^ 2)).add hint_prod
    have hpt_ae' : ∀ᵐ Ω ∂μn, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ≤ (f ∘ splitFn) Ω :=
      hpt_ae.mono fun _ hΩ ↦ by rw [pinvProjLeft_def, ← complRangeProjector_def]; exact hΩ
    calc ∫ Ω, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ∂μn
        ≤ ∫ Ω, (f ∘ splitFn) Ω ∂μn := integral_mono_ae
          (integrable_frobenius_one_sub_pinvProjLeft_mul_sq A)
          (hmp.integrable_comp_of_integrable hf_int) hpt_ae'
      _ = ‖D₂‖ ^ 2 + ∫ q, ‖D₂ * q.2 * q.1.pinv‖ ^ 2 ∂((stdGaussianMatrix k (k + p)).prod
            (stdGaussianMatrix r (k + p))) := by
          have hint_eq : ∫ Ω, (f ∘ splitFn) Ω ∂μn = ∫ q, f q ∂((stdGaussianMatrix k (k + p)).prod
              (stdGaussianMatrix r (k + p))) := by
            rw [← hmp.map_eq]; exact (integral_map hmp.measurable.aemeasurable
              (hmp.map_eq.symm ▸ hf_int.aestronglyMeasurable)).symm
          rw [hint_eq]; dsimp only [f]
          rw [integral_add (integrable_const _) hint_prod, integral_const, probReal_univ, one_smul]
      _ = (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ ^ 2 := by
          rw [heq_prod, hD₂_frob]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp expected Frobenius error bound**: for all `k : ℕ`, `2 ≤ p`, and
every `A : Matrix (Fin m) (Fin n) ℝ`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`∫ Ω, ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤ √(1 + k / (p - 1)) * ‖A - A.truncatedSVD k‖`. -/
theorem integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt {m n k p : ℕ} (hp : 2 ≤ p)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ, ‖(1 - (A * Ω).pinvProjLeft) * A‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      Real.sqrt (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hv := variance_nonneg (fun Ω : Matrix (Fin n) (Fin (k + p)) ℝ ↦
    ‖(1 - (A * Ω).pinvProjLeft) * A‖) (stdGaussianMatrix n (k + p))
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq_norm
    (measurable_frobenius_one_sub_pinvProjLeft_mul A).aestronglyMeasurable).mpr
    ((integrable_frobenius_one_sub_pinvProjLeft_mul_sq A).congr
      (ae_of_all _ fun Ω ↦ by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])))] at hv
  simp only [Pi.pow_apply] at hv
  have hsq := integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt (k := k) hp A
  have hrhs_sq : (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖ ^ 2 =
      (Real.sqrt (1 + (k : ℝ) / ((p : ℝ) - 1)) * ‖A - A.truncatedSVD k‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg zero_le_one
      (div_nonneg (Nat.cast_nonneg k) (by linarith)))]
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).mp (by linarith)

end ExpectationBounds

/-! ### 4. Halko–Martinsson–Tropp Split Frobenius Deviation Tail Bounds -/

section SplitTailBounds

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp split Frobenius deviation tail bound**: for all `k : ℕ`, `4 ≤ p`,
`1 ≤ t`, `0 ≤ u`, and every `A : Matrix (Fin m) (Fin n) ℝ`, under
`Ω ~ stdGaussianMatrix n (k + p)`,
`P(‖(1 - (A * Ω).pinvProjLeft) * A‖_F > (1 + t √(3k / (p + 1))) ‖A - A_k‖_F + u t (e √(k + p) /
(p + 1)) σ_k) ≤ 2 t ^ (-p) + exp (-u ^ 2 / 2)`. -/
theorem measureReal_frobenius_one_sub_pinvProjLeft_mul_gt_le_hmt_split
    {m n k p : ℕ} (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
              u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
                (toEuclideanLin A).singularValues k <
            ‖(1 - (A * Ω).pinvProjLeft) * A‖} ≤
      2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) := by
  simpa only [pinvProjLeft_def, ← complRangeProjector_def] using
    measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_split (k := k) hp A ht hu

open scoped Matrix.Norms.Frobenius in
/-- **Complementary high-probability Halko–Martinsson–Tropp split Frobenius bound**. -/
theorem measureReal_frobenius_one_sub_pinvProjLeft_mul_le_ge_hmt_split
    {m n k p : ℕ} (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    1 - 2 * t ^ (-(p : ℝ)) - Real.exp (-u ^ 2 / 2) ≤
      (stdGaussianMatrix n (k + p)).real {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
        ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤
          (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
            u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
              (toEuclideanLin A).singularValues k} := by
  simpa only [pinvProjLeft_def, ← complRangeProjector_def] using
    measureReal_frobenius_complRangeProjector_mul_le_ge_hmt_split (k := k) hp A ht hu

end SplitTailBounds

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
private theorem exists_gaussianRangeFinder_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ A.rank = 2 ∧ (toEuclideanLin A).singularValues 1 = 1 ∧
      ‖A - A.truncatedSVD 1‖ = 1 ∧
      (∀ᵐ Ω ∂stdGaussianMatrix 2 1,
        (Ωᵀ * A * Ω).PosDef ∧ Function.Injective (A * Ω).mulVec ∧ (A * Ω).rank = 1 ∧
        ((A * Ω).pinvProjLeft * A * (A * Ω).pinvProjLeft).rank = 1) ∧
      (∫ Ω : Matrix (Fin 2) (Fin (1 + 4)) ℝ,
          ‖(1 - (A * Ω).pinvProjLeft) * A‖ ^ 2 ∂(stdGaussianMatrix 2 (1 + 4)) ≤ 4 / 3) ∧
      (∫ Ω : Matrix (Fin 2) (Fin (1 + 4)) ℝ,
          ‖(1 - (A * Ω).pinvProjLeft) * A‖ ∂(stdGaussianMatrix 2 (1 + 4)) ≤
        Real.sqrt (4 / 3)) ∧
      (0 < 1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) - Real.exp (-(1 : ℝ) ^ 2 / 2) ∧
        1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) - Real.exp (-(1 : ℝ) ^ 2 / 2) ≤
          (stdGaussianMatrix 2 (1 + 4)).real
            {Ω : Matrix (Fin 2) (Fin (1 + 4)) ℝ |
              ‖(1 - (A * Ω).pinvProjLeft) * A‖ ≤
                1 + 2 * Real.sqrt (3 / 5) + 2 * (Real.exp 1 * Real.sqrt 5 / 5)}) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hA_psd : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let D : FullSVD 2 2 := ⟨1, ![2, 1], 1⟩
  have hD : D.IsFullSVD A := ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
    fun i ↦ by fin_cases i <;> simp [D],
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [D],
    by rw [FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
       ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, FullSVD.sigmaMatrix_apply]⟩
  have hσ1 : (toEuclideanLin A).singularValues 1 = 1 := by
    simpa [D] using (hD.singularValues_eq ⟨1, by decide⟩).symm
  have hrk : A.rank = 2 := by
    have hcard := hD.toOrderedThinSVD.card_pos_eq_rank
    rw [show D.toThin.s = D.s from rfl, show (Finset.univ.filter fun i : Fin (min 2 2) ↦
        0 < D.s i) = Finset.univ from by ext i; fin_cases i <;> simp [D],
      Finset.card_univ, Fintype.card_fin] at hcard; exact hcard.symm
  have htrunc : ‖A - A.truncatedSVD 1‖ = 1 := by
    have hsq := frobenius_norm_sub_truncatedSVD_sq A 1
    rw [show Finset.univ.filter (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
        1 ≤ (j : ℕ)) = {⟨1, by decide⟩} from by ext j; fin_cases j <;> simp,
      Finset.sum_singleton, hσ1, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (A - A.truncatedSVD 1)])
  have hprob_pos : 0 < 1 - 2 * (2 : ℝ) ^ (-(4 : ℝ)) - Real.exp (-(1 : ℝ) ^ 2 / 2) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 8 := by
      rw [Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2))
    rw [← Real.exp_neg] at hinv
    linarith [(by norm_num : Real.exp (-(1 : ℝ) ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ))).trans_le
      (hinv.trans_eq (by norm_num : (3 / 2 : ℝ)⁻¹ = 2 / 3))]
  have htail := measureReal_frobenius_one_sub_pinvProjLeft_mul_le_ge_hmt_split
    (k := 1) (p := 4) (by decide) A (t := 2) (u := 1) (by norm_num) (by norm_num)
  refine ⟨A, hA_psd, hrk, hσ1, htrunc,
    hA_psd.ae_posDef_transpose_mul_mul_stdGaussianMatrix (l := 1) (by rw [hrk]; decide),
    (integral_frobenius_one_sub_pinvProjLeft_mul_sq_le_hmt (k := 1) (p := 4)
      (by decide) A).trans_eq (by rw [htrunc]; norm_num),
    (integral_frobenius_one_sub_pinvProjLeft_mul_le_hmt (k := 1) (p := 4)
      (by decide) A).trans_eq (by rw [htrunc]; norm_num), hprob_pos, ?_⟩
  rw [htrunc, hσ1] at htail
  rwa [show (1 + (2 : ℝ) * Real.sqrt (3 * ((1 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1))) * 1 + 1 * 2 *
      (Real.exp 1 * Real.sqrt (((1 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) / (((4 : ℕ) : ℝ) + 1)) * 1 =
    1 + 2 * Real.sqrt (3 / 5) + 2 * (Real.exp 1 * Real.sqrt 5 / 5) from by push_cast; norm_num]
    at htail

end Witnesses

end Matrix

end
