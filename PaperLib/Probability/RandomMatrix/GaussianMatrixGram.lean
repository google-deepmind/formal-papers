module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
public import TauCeti.Probability.Distributions.Wishart.Agreement

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Wishart Pushforward, Spectral Concentration, and Measurable Row-Orthogonalization

Foundational results for `TauCeti.Probability.stdGaussianMatrix` (all proved under standard Lean
axioms only):
1. Gaussian-to-Wishart pushforward, almost-sure full row rank and invertibility, and squared
   singular values vs. eigenvalues of `C * Cᵀ` (including `wishartMinEigenvalue`).
2. Spectral-norm Gaussian upper tail `ℙ(‖G‖₂ ≥ √m + √n + t) ≤ exp(-t² / 2)`, integrability, and
   `O((√m + √n)^p)` moment bounds for all `p > 0`.
3. Borel-measurable row-orthogonalization `C * rowOrthoFactor hmn C = [rowOrthoLeft hmn C | 0]`.
4. Non-degenerate concrete `1 × 2` witness `!![3, 4]`.

## References

* Christian E. Häggblom, *Gaussian Critical-Threshold Instability in Real Phase Retrieval*,
  arXiv:2609.28198 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Gaussian-to-Wishart pushforward and singular values -/

section WishartPushforward

/-- The symmetric Gram matrix `C * Cᵀ` of a real `m × n` matrix in `selfAdjoint.submodule`. -/
def gaussianGram {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ⟨C * Cᵀ, by
    change Matrix.IsHermitian (C * Cᵀ)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self C⟩

/-- Underlying matrix of `gaussianGram C`. -/
@[simp]
theorem gaussianGram_coe {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    ((gaussianGram C : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
      Matrix (Fin m) (Fin m) ℝ) = C * Cᵀ := by rfl

/-- `gaussianGram` is continuous. -/
@[fun_prop]
theorem continuous_gaussianGram (m n : ℕ) : Continuous (gaussianGram (m := m) (n := n)) :=
  Continuous.subtype_mk (continuous_id.matrix_mul continuous_id.matrix_transpose) _

/-- `gaussianGram` is Borel measurable. -/
@[fun_prop]
theorem measurable_gaussianGram (m n : ℕ) : Measurable (gaussianGram (m := m) (n := n)) :=
  (continuous_gaussianGram m n).measurable

private lemma measurePreserving_cols_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving
      (fun C : Matrix (Fin m) (Fin n) ℝ ↦ fun j : Fin n ↦ WithLp.toLp 2 (fun i : Fin m ↦ C i j))
      (TauCeti.Probability.stdGaussianMatrix m n)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n
  let e : (Fin m × Fin n) ≃ (Σ _ : Fin n, Fin m) :=
    (Equiv.prodComm (Fin m) (Fin n)).trans (Equiv.sigmaEquivProd (Fin n) (Fin m)).symm
  have h2 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Σ _ : Fin n, Fin m ↦ gaussianReal 0 1) e
  have h3 := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ gaussianReal 0 1)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable
  have h4 : MeasurePreserving (fun x : Fin n → Fin m → ℝ ↦ fun j : Fin n ↦ WithLp.toLp 2 (x j))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    refine ⟨measurable_pi_iff.mpr fun j ↦ htoLp.comp (measurable_pi_apply j), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ htoLp.aemeasurable]
    congr 1; funext _; exact map_pi_eq_stdGaussian
  have h321 : MeasurePreserving
      (fun C : Matrix (Fin m) (Fin n) ℝ ↦ fun (j : Fin n) (i : Fin m) ↦ C i j)
      (TauCeti.Probability.stdGaussianMatrix m n)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    convert (h3.comp h2).comp h1 using 1
    funext C j i
    change C i j = (Equiv.piCongrLeft (fun _ ↦ ℝ) e fun p ↦ C p.1 p.2) ⟨j, i⟩
    have he : e (i, j) = ⟨j, i⟩ := rfl
    rw [← he, Equiv.piCongrLeft_apply]; simp
  exact h4.comp h321

/-- Pushing `TauCeti.Probability.stdGaussianMatrix m n` forward under `gaussianGram` produces
`TauCeti.Probability.wishartGramMeasure n 1`. -/
theorem map_gaussianGram_stdGaussianMatrix (m n : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix m n).map gaussianGram =
      TauCeti.Probability.wishartGramMeasure n (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hcomp : (gaussianGram (m := m) (n := n)) = TauCeti.Probability.wishartGram ∘
      (fun C : Matrix (Fin m) (Fin n) ℝ ↦ fun j : Fin n ↦
        WithLp.toLp 2 (fun i : Fin m ↦ C i j)) := by
    funext C; apply Subtype.ext
    rw [Function.comp_apply, TauCeti.Probability.coe_wishartGram, gaussianGram_coe]
    ext i k; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hcols := measurePreserving_cols_stdGaussianMatrix m n
  rw [hcomp, ← Measure.map_map TauCeti.Probability.measurable_wishartGram hcols.measurable,
    hcols.map_eq, TauCeti.Probability.wishartGramMeasure_eq_map_pi]
  simp [multivariateGaussian_zero_one]

/-- For `m ≤ n`, pushing `stdGaussianMatrix m n` forward under `gaussianGram` produces
`TauCeti.Probability.nonsingularWishartMeasure n 1`. -/
theorem map_gaussianGram_stdGaussianMatrix_eq_nonsingular {m n : ℕ} (hmn : m ≤ n) :
    (TauCeti.Probability.stdGaussianMatrix m n).map gaussianGram =
      TauCeti.Probability.nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [map_gaussianGram_stdGaussianMatrix,
    TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hmn]

/-- When `m ≤ n`, a standard `m × n` Gaussian matrix `C` almost surely satisfies
`(C * Cᵀ).PosDef`. -/
theorem ae_posDef_mul_transpose_stdGaussianMatrix {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ C ∂TauCeti.Probability.stdGaussianMatrix m n, (C * Cᵀ).PosDef := by
  have hae := TauCeti.Probability.ae_posDef_wishartGramMeasure (p := m) (ν := n)
    Matrix.PosDef.one hmn
  rw [← map_gaussianGram_stdGaussianMatrix m n] at hae
  exact (ae_map_iff (measurable_gaussianGram m n).aemeasurable
    (TauCeti.isOpen_posDefMatrix m).measurableSet).mp hae

/-- A square standard Gaussian matrix almost surely has unit (nonzero) determinant. -/
theorem ae_isUnit_det_stdGaussianMatrix (n : ℕ) :
    ∀ᵐ G ∂TauCeti.Probability.stdGaussianMatrix n n, IsUnit G.det := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (m := n) (n := n) le_rfl] with G hG
  have hdet : 0 < (G * Gᵀ).det := hG.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet

private lemma toEuclideanLin_comp_adjoint_eq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    C.toEuclideanLin ∘ₗ LinearMap.adjoint C.toEuclideanLin = (C * Cᴴ).toEuclideanLin := by
  have hadj : ∀ z : EuclideanSpace ℝ (Fin m),
      LinearMap.adjoint C.toEuclideanLin z = Cᴴ.toEuclideanLin z := fun z ↦ by
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [LinearMap.adjoint_inner_right]
    simp [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  ext x i; rw [LinearMap.comp_apply, hadj x]
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T₁ T₂ : E →ₗ[ℝ] E} (hT : T₁ = T₂)
    (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) {n₁ n₂ : ℕ}
    (hn₁ : Module.finrank ℝ E = n₁) (hn₂ : Module.finrank ℝ E = n₂) (k : Fin n₁) :
    h₁.eigenvalues hn₁ k = h₂.eigenvalues hn₂ (Fin.cast (hn₁.symm.trans hn₂) k) := by
  subst hT; subst hn₁; subst hn₂; rfl

/-- The `k`-th squared singular value of `C : Matrix (Fin m) (Fin n) ℝ` equals the `k`-th
decreasing eigenvalue of `C * Cᵀ`. -/
theorem singularValue_sq_eq_eigenvalues₀_mul_transpose {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m) :
    C.singularValue k ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm k) := by
  rw [Matrix.singularValue_def]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  rw [LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint C.toEuclideanLin hfin k.isLt]
  have hH := Matrix.isHermitian_mul_conjTranspose_self C
  exact isSymmetric_eigenvalues_congr (toEuclideanLin_comp_adjoint_eq C)
    C.toEuclideanLin.isSymmetric_self_comp_adjoint
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) hfin finrank_euclideanSpace k

/-- For `m + 1` rows, `C.singularValue m ^ 2 = wishartMinEigenvalue (gaussianGram C)`. -/
theorem singularValue_last_sq_eq_wishartMinEigenvalue {m n : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    C.singularValue m ^ 2 = TauCeti.Probability.wishartMinEigenvalue (gaussianGram C) := by
  rw [TauCeti.Probability.wishartMinEigenvalue_succ]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    singularValue_sq_eq_eigenvalues₀_mul_transpose C (Fin.last m)

end WishartPushforward

/-! ### Section 2: Gaussian spectral-norm tail and `L^p` moments -/

section SpectralNormConcentration

private lemma frobenius_norm_eq_euclideanSpace_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
      ‖WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)‖ := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [Real.sqrt_eq_rpow]

private lemma lipschitzWith_spectralNorm_euclidean (m n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
      Matrix.spectralNorm (Matrix.of fun i j ↦ x (i, j))) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ x (i, j)
  let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ y (i, j)
  have h1 : Matrix.spectralNorm A - Matrix.spectralNorm B ≤ Matrix.spectralNorm (A - B) := by
    have := Matrix.spectralNorm_add_le (A - B) B; rw [sub_add_cancel] at this; linarith
  have h2 : Matrix.spectralNorm B - Matrix.spectralNorm A ≤ Matrix.spectralNorm (A - B) := by
    have := Matrix.spectralNorm_add_le (B - A) A
    rw [sub_add_cancel, Matrix.spectralNorm_sub_rev] at this; linarith
  have hfrob : Matrix.spectralNorm (A - B) ≤ ‖x - y‖ := by
    have hle := Matrix.spectralNorm_le_frobenius_norm (A - B)
    rw [frobenius_norm_eq_euclideanSpace_norm (A - B)] at hle
    have hxy : WithLp.toLp 2 (fun p : Fin m × Fin n ↦ (A - B) p.1 p.2) = x - y := by
      ext ⟨i, j⟩; simp [A, B]
    rwa [hxy] at hle
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans hfrob

private lemma continuous_toEuclideanMatrix (m n : ℕ) :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      WithLp.toLp 2 (fun p : Fin m × Fin n ↦ G p.1 p.2)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin n ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp
      (continuous_apply p.1 : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦ G p.1))

private lemma continuous_spectralNorm (m n : ℕ) :
    Continuous (Matrix.spectralNorm (m := Fin m) (n := Fin n)) := by
  have hcomp : (Matrix.spectralNorm (m := Fin m) (n := Fin n)) =
      (fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
        Matrix.spectralNorm (Matrix.of fun i j ↦ x (i, j))) ∘
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2) :=
    funext fun _ ↦ congrArg Matrix.spectralNorm (Matrix.ext fun _ _ ↦ rfl)
  rw [hcomp]
  exact (lipschitzWith_spectralNorm_euclidean m n).continuous.comp
    (continuous_toEuclideanMatrix m n)

private lemma integral_spectralNorm_stdGaussianMatrix_le (m n : ℕ) :
    ∫ G, Matrix.spectralNorm G ∂TauCeti.Probability.stdGaussianMatrix m n ≤
      √(m : ℝ) + √(n : ℝ) := by
  have hgc := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hsimp : (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      ‖((1 : Matrix (Fin m) (Fin m) ℝ) * G *
        (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin.toContinuousLinearMap‖) =
      Matrix.spectralNorm :=
    funext fun G ↦ by rw [Matrix.one_mul, Matrix.mul_one, Matrix.spectralNorm_def]
  have h1 : ∀ k : ℕ,
      ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := fun k ↦ by
    rw [← Matrix.spectralNorm_def, Matrix.spectralNorm_le_iff zero_le_one]; intro x; simp
  have htr : ∀ k : ℕ, ((1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1).trace = (k : ℝ) := fun k ↦ by
    simp [Matrix.trace]
  rw [hsimp, htr n, htr m] at hgc
  linarith [mul_le_mul_of_nonneg_right (h1 m) (Real.sqrt_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_left (h1 n) (Real.sqrt_nonneg (m : ℝ))]

/-- Upper tail bound for the spectral norm of a standard real `m × n` Gaussian matrix:
`ℙ(‖G‖₂ ≥ √m + √n + t) ≤ exp(-t² / 2)` for every `t ≥ 0`. -/
theorem measureReal_spectralNorm_gt_stdGaussianMatrix_le (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
      {G | √(m : ℝ) + √(n : ℝ) + t ≤ Matrix.spectralNorm G} ≤ Real.exp (-t ^ 2 / 2) := by
  let φ : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2
  let f : EuclideanSpace ℝ (Fin m × Fin n) → ℝ :=
    fun x ↦ Matrix.spectralNorm (Matrix.of fun i j ↦ x (i, j))
  let γ := stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m n
  have hlip : LipschitzWith 1 f := lipschitzWith_spectralNorm_euclidean m n
  have hmean : ∫ y, f y ∂γ ≤ √(m : ℝ) + √(n : ℝ) := by
    dsimp only [γ]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
    exact integral_spectralNorm_stdGaussianMatrix_le m n
  have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip ht
  simp only [NNReal.coe_one, one_pow, mul_one] at hconc
  have hsub : {G : Matrix (Fin m) (Fin n) ℝ | √(m : ℝ) + √(n : ℝ) + t ≤ Matrix.spectralNorm G} ⊆
      φ ⁻¹' {x | t ≤ f x - ∫ y, f y ∂γ} := by
    intro G hG; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hG ⊢
    have hfφ : f (φ G) = Matrix.spectralNorm G :=
      congrArg Matrix.spectralNorm (Matrix.ext fun _ _ ↦ rfl)
    linarith
  have hmeas_set : MeasurableSet {x | t ≤ f x - ∫ y, f y ∂γ} :=
    measurableSet_le measurable_const (hlip.continuous.measurable.sub measurable_const)
  calc (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | √(m : ℝ) + √(n : ℝ) + t ≤ Matrix.spectralNorm G}
      ≤ (TauCeti.Probability.stdGaussianMatrix m n).real (φ ⁻¹' {x | t ≤ f x - ∫ y, f y ∂γ}) :=
        measureReal_mono hsub
    _ = γ.real {x | t ≤ f x - ∫ y, f y ∂γ} := by
        rw [Measure.real_def, Measure.real_def, hmp.measure_preimage hmeas_set.nullMeasurableSet]
    _ ≤ Real.exp (-t ^ 2 / 2) := hconc

private lemma lintegral_spectralNorm_rpow_le (m n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ G, ENNReal.ofReal (Matrix.spectralNorm G ^ p) ∂TauCeti.Probability.stdGaussianMatrix m n ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * ((√(m : ℝ) + √(n : ℝ)) ^ p +
        p * ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-u ^ 2 / 2))) := by
  let μ := TauCeti.Probability.stdGaussianMatrix m n
  let a : ℝ := √(m : ℝ) + √(n : ℝ)
  let Y : Matrix (Fin m) (Fin n) ℝ → ℝ := fun G ↦ max (Matrix.spectralNorm G - a) 0
  let K : ℝ := p * ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-u ^ 2 / 2)
  have ha : 0 ≤ a := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-u ^ 2 / 2)) (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := p - 1)
      (by linarith)).congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
  have hK_nn : 0 ≤ K := mul_nonneg hp.le (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le)
  have hY_lin : ∫⁻ G, ENNReal.ofReal (Y G ^ p) ∂μ ≤ ENNReal.ofReal K := by
    have hY_m : Measurable Y :=
      ((continuous_spectralNorm m n).measurable.sub measurable_const).max measurable_const
    have hY_nn : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
    rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul μ hY_nn hY_m.aemeasurable hp]
    calc ENNReal.ofReal p * ∫⁻ u in Set.Ioi (0 : ℝ), μ {G | u ≤ Y G} * ENNReal.ofReal (u ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (p - 1) * Real.exp (-u ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' (measurableSet_Ioi (a := (0 : ℝ)))
            (Filter.Eventually.of_forall fun u hu ↦ ?_)) zero_le
          have hset : {G | u ≤ Y G} = {G | a + u ≤ Matrix.spectralNorm G} := by
            ext G; simp only [Set.mem_ofPred_eq, Y, le_max_iff]
            exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith [Set.mem_Ioi.mp hu]),
              fun _ ↦ Or.inl (by linarith)⟩
          rw [hset, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hu) _),
            mul_comm (ENNReal.ofReal (u ^ (p - 1)))]
          gcongr; rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal
            (measureReal_spectralNorm_gt_stdGaussianMatrix_le m n (le_of_lt hu))
      _ = ENNReal.ofReal K := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
              mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul hp.le]
  have hpt : ∀ G, ENNReal.ofReal (Matrix.spectralNorm G ^ p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (Y G ^ p)) :=
    fun G ↦ by
      have hle : Matrix.spectralNorm G ≤ 2 * max a (Y G) := by
        linarith [le_max_left (Matrix.spectralNorm G - a) 0, le_max_left a (Y G),
          le_max_right a (Y G)]
      have hpow : Matrix.spectralNorm G ^ p ≤ (2 : ℝ) ^ p * (a ^ p + Y G ^ p) :=
        calc Matrix.spectralNorm G ^ p
            ≤ (2 * max a (Y G)) ^ p := Real.rpow_le_rpow (Matrix.spectralNorm_nonneg G) hle hp.le
          _ = (2 : ℝ) ^ p * (max a (Y G)) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
          _ ≤ (2 : ℝ) ^ p * (a ^ p + Y G ^ p) := by
              gcongr; rcases le_total a (Y G) with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg (le_max_right _ _ : 0 ≤ Y G) p]
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg ha p) (Real.rpow_nonneg (le_max_right _ _) p),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p)]
      exact ENNReal.ofReal_le_ofReal hpow
  calc ∫⁻ G, ENNReal.ofReal (Matrix.spectralNorm G ^ p) ∂μ
      ≤ ∫⁻ G, ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (Y G ^ p)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal (a ^ p) + ∫⁻ G, ENNReal.ofReal (Y G ^ p) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (a ^ p) + ENNReal.ofReal K) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (a ^ p + K)) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg ha p) hK_nn,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p)]

/-- For every `p > 0`, `G ↦ Matrix.spectralNorm G ^ p` is integrable under
`TauCeti.Probability.stdGaussianMatrix m n`. -/
theorem integrable_spectralNorm_rpow_stdGaussianMatrix (m n : ℕ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun G ↦ Matrix.spectralNorm G ^ p) (TauCeti.Probability.stdGaussianMatrix m n) := by
  refine ⟨((continuous_spectralNorm m n).measurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun G ↦
    Real.rpow_nonneg (Matrix.spectralNorm_nonneg G) p)]
  exact lt_of_le_of_lt (lintegral_spectralNorm_rpow_le m n hp) ENNReal.ofReal_lt_top

/-- Dimension-explicit `L^p` moment bound for the spectral norm of a standard Gaussian matrix:
for every `p > 0` there is `C > 0` such that `𝔼[‖G‖₂^p] ≤ C (√m + √n)^p` for all `m + n ≥ 1`. -/
theorem integral_spectralNorm_rpow_stdGaussianMatrix_le {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ m n : ℕ, 1 ≤ m + n →
      ∫ G, Matrix.spectralNorm G ^ p ∂TauCeti.Probability.stdGaussianMatrix m n ≤
        C * (√(m : ℝ) + √(n : ℝ)) ^ p := by
  let K : ℝ := p * ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-u ^ 2 / 2)
  have hK_nn : 0 ≤ K := mul_nonneg hp.le (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le)
  refine ⟨(2 : ℝ) ^ p * (1 + K), mul_pos (Real.rpow_pos_of_pos (by norm_num) p) (by linarith), ?_⟩
  intro m n hmn; let a : ℝ := √(m : ℝ) + √(n : ℝ)
  have ha1 : 1 ≤ a := by
    rcases (by omega : 1 ≤ m ∨ 1 ≤ n) with hm | hn
    · linarith [Real.sqrt_nonneg (n : ℝ),
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hm : (1 : ℝ) ≤ m)]
    · linarith [Real.sqrt_nonneg (m : ℝ),
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hlin := lintegral_spectralNorm_rpow_le m n hp
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_spectralNorm_rpow_stdGaussianMatrix m n hp)
    (Filter.Eventually.of_forall fun G ↦ Real.rpow_nonneg (Matrix.spectralNorm_nonneg G) p)] at hlin
  have hreal : ∫ G, Matrix.spectralNorm G ^ p ∂TauCeti.Probability.stdGaussianMatrix m n ≤
      (2 : ℝ) ^ p * (a ^ p + K) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (by norm_num) p)
      (add_nonneg (by linarith [Real.one_le_rpow ha1 hp.le]) hK_nn))).mp hlin
  have hKa : K ≤ K * a ^ p := le_mul_of_one_le_right hK_nn (Real.one_le_rpow ha1 hp.le)
  have h2 : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  nlinarith

end SpectralNormConcentration

/-! ### Section 3: Measurable row-orthogonalization (`C * Q(C) = [S(C) | 0]`) -/

section RowOrthogonalization

private def augRowMatrix {m n : ℕ} (hmn : m ≤ n) (C : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (n - m) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦
    if hk : k.val < m then C ⟨k.val, hk⟩ j
    else Pi.single (M := fun _ ↦ ℝ) (f ⟨k.val - m, by omega⟩) (1 : ℝ) j

private lemma continuous_augRowMatrix {m n : ℕ} (hmn : m ≤ n) (f : Fin (n - m) → Fin n) :
    Continuous (fun C : Matrix (Fin m) (Fin n) ℝ ↦ augRowMatrix hmn C f) := by
  refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
  dsimp [augRowMatrix]; split_ifs with hk
  · exact (continuous_apply j).comp (continuous_apply (⟨k.val, hk⟩ : Fin m))
  · exact continuous_const

private def gramSchmidtCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ (fun k : Fin n ↦ WithLp.toLp 2 (A k)) j) i

private lemma measurable_gramSchmidtCols (n : ℕ) : Measurable (gramSchmidtCols (n := n)) :=
  Matrix.measurable_iff.mpr fun i j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
      (Measurable.gramSchmidtNormed (𝕜 := ℝ) (fun k ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun r ↦ Matrix.measurable_apply (i := k) (j := r))) j)

private lemma linearIndependent_rows_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A.det ≠ 0) :
    LinearIndependent ℝ (fun k : Fin n ↦ WithLp.toLp 2 (A k)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hvec : Aᵀ *ᵥ g = 0 := by
    ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hg
  exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hvec) i

private lemma gramSchmidtCols_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A.det ≠ 0) : (gramSchmidtCols A)ᵀ * gramSchmidtCols A = 1 := by
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ)
    (linearIndependent_rows_of_det_ne_zero hdet)
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [gramSchmidtCols, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    using orthonormal_iff_ite.mp horth j k

private lemma mul_gramSchmidtCols_eq_zero_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A.det ≠ 0) {i j : Fin n} (hij : i < j) : (A * gramSchmidtCols A) i j = 0 := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (A k)
  let q : Fin n → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidtNormed ℝ v
  have hspan : v i ∈ Submodule.span ℝ (q '' Set.Iic i) := by
    rw [InnerProductSpace.span_gramSchmidtNormed (𝕜 := ℝ) v (Set.Iic i)]
    exact InnerProductSpace.mem_span_gramSchmidt ℝ v le_rfl
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ)
    (linearIndependent_rows_of_det_ne_zero hdet)
  have hinner : ⟪q j, v i⟫ = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hspan
    rintro _ ⟨k, hk, rfl⟩; exact horth.2 (ne_of_gt (lt_of_le_of_lt hk hij))
  simpa [gramSchmidtCols, Matrix.mul_apply, v, q, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, mul_comm] using hinner

private lemma exists_extend_stdBasis {n : ℕ} :
    ∀ {d m : ℕ} (hmd : m + d = n) (r : Fin m → (Fin n → ℝ)), LinearIndependent ℝ r →
      ∃ f : Fin d → Fin n, LinearIndependent ℝ (fun k : Fin n ↦
        if hk : k.val < m then r ⟨k.val, hk⟩
        else Pi.single (M := fun _ ↦ ℝ) (f ⟨k.val - m, by omega⟩) (1 : ℝ))
  | 0, m, hmd, r, hr => by
    subst hmd; refine ⟨Fin.elim0, ?_⟩; convert hr using 1; funext k; simp
  | d + 1, m, hmd, r, hr => by
    have hne_top : Submodule.span ℝ (Set.range r) ≠ ⊤ := by
      intro htop; have hcard := finrank_span_eq_card hr
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hcard; omega
    have hex : ∃ j : Fin n,
        Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) ∉ Submodule.span ℝ (Set.range r) := by
      by_contra hall; push Not at hall; apply hne_top; rw [eq_top_iff]; intro x _
      have hx : x = ∑ j : Fin n, x j • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hall j)
    obtain ⟨j₀, hj₀⟩ := hex
    let r' : Fin (m + 1) → (Fin n → ℝ) :=
      fun i ↦ if hi : i.val < m then r ⟨i.val, hi⟩ else Pi.single (M := fun _ ↦ ℝ) j₀ (1 : ℝ)
    have hr'_li : LinearIndependent ℝ r' := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsplit : ∑ i : Fin (m + 1), c i • r' i =
          (∑ i : Fin m, c (Fin.castSucc i) • r i) +
            c (Fin.last m) • Pi.single (M := fun _ ↦ ℝ) j₀ (1 : ℝ) := by
        rw [Fin.sum_univ_castSucc]; congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by simp [r', i.isLt]
        · simp [r']
      rw [hsplit] at hc
      have hclast : c (Fin.last m) = 0 := by
        by_contra hne
        have h1 : c (Fin.last m) • Pi.single (M := fun _ ↦ ℝ) j₀ (1 : ℝ) =
            -(∑ i : Fin m, c (Fin.castSucc i) • r i) := eq_neg_of_add_eq_zero_right hc
        have heq : Pi.single (M := fun _ ↦ ℝ) j₀ (1 : ℝ) =
            (-(c (Fin.last m))⁻¹) • ∑ i : Fin m, c (Fin.castSucc i) • r i := by
          rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
        exact hj₀ (heq ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
      rw [hclast, zero_smul, add_zero] at hc
      exact fun i ↦ Fin.lastCases hclast (Fintype.linearIndependent_iff.mp hr _ hc) i
    obtain ⟨f', hf'⟩ := exists_extend_stdBasis (d := d) (m := m + 1) (by omega) r' hr'_li
    refine ⟨Fin.cons j₀ f', ?_⟩; convert hf' using 1; funext k
    by_cases h1 : k.val < m
    · simp [h1, (by omega : k.val < m + 1), r']
    · by_cases h2 : k.val < m + 1
      · simp [r', (by omega : k.val = m)]
      · have hfin : (⟨k.val - m, by omega⟩ : Fin (d + 1)) =
            Fin.succ ⟨k.val - (m + 1), by omega⟩ := Fin.ext (by simp; omega)
        simp only [h1, h2, ↓reduceDIte, hfin, Fin.cons_succ]

private lemma exists_augRowMatrix_det_ne_zero {m n : ℕ} (hmn : m ≤ n)
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : (C * Cᵀ).PosDef) :
    ∃ f : Fin (n - m) → Fin n, (augRowMatrix hmn C f).det ≠ 0 := by
  have hr_li : LinearIndependent ℝ (fun i : Fin m ↦ C i) := by
    rw [Fintype.linearIndependent_iff]; intro a ha; by_contra hne
    have hpos : 0 < star a ⬝ᵥ (C * Cᵀ) *ᵥ a :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 (fun h0 ↦ hne fun i ↦ congrFun h0 i)
    have hCTa : Cᵀ *ᵥ a = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun ha j
    rw [← Matrix.mulVec_mulVec, hCTa, Matrix.mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨f, hf⟩ := exists_extend_stdBasis (n := n) (d := n - m) (m := m) (by omega) (C ·) hr_li
  refine ⟨f, ?_⟩
  have hrow : (augRowMatrix hmn C f).row = fun k : Fin n ↦
      if hk : k.val < m then C ⟨k.val, hk⟩
      else Pi.single (M := fun _ ↦ ℝ) (f ⟨k.val - m, by omega⟩) (1 : ℝ) := by
    funext k j; dsimp [augRowMatrix, Matrix.row]; split_ifs <;> rfl
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp (hrow.symm ▸ hf)))

private def selectMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ}, (Fin N → Set α) → (Fin N → α → β) → (α → β) → α → β
  | 0, _, _, d, x => d x
  | _ + 1, s, f, d, x =>
    have := Classical.decPred (· ∈ s 0)
    if x ∈ s 0 then f 0 x else selectMeasurable (fun i ↦ s i.succ) (fun i ↦ f i.succ) d x

private lemma measurable_selectMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} {s : Fin N → Set α} {f : Fin N → α → β} {d : α → β},
      (∀ i, MeasurableSet (s i)) → (∀ i, Measurable (f i)) → Measurable d →
        Measurable (selectMeasurable s f d)
  | 0, _, _, _, _, _, hd => hd
  | _ + 1, s, f, d, hs, hf, hd => by
    classical
    exact Measurable.ite (hs 0) (hf 0)
      (measurable_selectMeasurable (fun i ↦ hs i.succ) (fun i ↦ hf i.succ) hd)

private lemma selectMeasurable_spec {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} (s : Fin N → Set α) (f : Fin N → α → β) (d : α → β) (x : α),
      (∃ i, x ∈ s i ∧ selectMeasurable s f d x = f i x) ∨
        ((∀ i, x ∉ s i) ∧ selectMeasurable s f d x = d x)
  | 0, _, _, _, _ => Or.inr ⟨fun i ↦ Fin.elim0 i, rfl⟩
  | _ + 1, s, f, d, x => by
    classical
    dsimp [selectMeasurable]; by_cases hx : x ∈ s 0
    · simp only [hx, ↓reduceIte]; exact Or.inl ⟨0, hx, rfl⟩
    · simp only [hx, ↓reduceIte]
      rcases selectMeasurable_spec (fun i ↦ s i.succ) (fun i ↦ f i.succ) d x with
        ⟨i, hi, heq⟩ | ⟨hnone, heq⟩
      · exact Or.inl ⟨i.succ, hi, heq⟩
      · exact Or.inr ⟨fun j ↦ Fin.cases hx hnone j, heq⟩

private def rowAugEquiv (m n : ℕ) :
    Fin (Fintype.card (Fin (n - m) → Fin n)) ≃ (Fin (n - m) → Fin n) :=
  (Fintype.equivFin (Fin (n - m) → Fin n)).symm

private def rowOrthoSet {m n : ℕ} (hmn : m ≤ n)
    (r : Fin (Fintype.card (Fin (n - m) → Fin n))) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {C | (C * Cᵀ).PosDef ∧ (augRowMatrix hmn C (rowAugEquiv m n r)).det ≠ 0}

private def rowOrthoFn {m n : ℕ} (hmn : m ≤ n)
    (r : Fin (Fintype.card (Fin (n - m) → Fin n))) (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  gramSchmidtCols (augRowMatrix hmn C (rowAugEquiv m n r))

/-- Borel-measurable orthogonal factor `Q(C) ∈ O(n)` for `m ≤ n` that right-orthogonalizes the
rows of `C` into `[S(C) | 0]` whenever `(C * Cᵀ).PosDef`, defaulting to `1` otherwise. -/
def rowOrthoFactor {m n : ℕ} (hmn : m ≤ n) (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  selectMeasurable (rowOrthoSet hmn) (rowOrthoFn hmn) (fun _ ↦ 1) C

/-- Borel-measurable left factor `S(C)` in `C * rowOrthoFactor hmn C = [S(C) | 0]`. -/
def rowOrthoLeft {m n : ℕ} (hmn : m ≤ n) (C : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (C * rowOrthoFactor hmn C) i (Fin.castLE hmn j)

/-- `rowOrthoFactor hmn` is Borel measurable. -/
theorem measurable_rowOrthoFactor {m n : ℕ} (hmn : m ≤ n) :
    Measurable (rowOrthoFactor hmn) :=
  measurable_selectMeasurable
    (fun r ↦ ((TauCeti.isOpen_posDefMatrix m).preimage
      (continuous_gaussianGram m n)).measurableSet.inter
      (isOpen_ne.preimage
        (continuous_augRowMatrix hmn (rowAugEquiv m n r)).matrix_det).measurableSet)
    (fun r ↦ (measurable_gramSchmidtCols n).comp
      (continuous_augRowMatrix hmn (rowAugEquiv m n r)).measurable)
    measurable_const

/-- `rowOrthoLeft hmn` is Borel measurable. -/
theorem measurable_rowOrthoLeft {m n : ℕ} (hmn : m ≤ n) :
    Measurable (rowOrthoLeft hmn) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    have heq : (fun C : Matrix (Fin m) (Fin n) ℝ ↦ rowOrthoLeft hmn C i j) =
        fun C ↦ ∑ k : Fin n, C i k * rowOrthoFactor hmn C k (Fin.castLE hmn j) := by
      funext C; simp [rowOrthoLeft, Matrix.mul_apply]
    exact heq ▸ Finset.measurable_sum Finset.univ fun _ _ ↦
      Matrix.measurable_apply.mul (measurable_rowOrthoFactor hmn).eval_matrix

/-- For every `C`, `rowOrthoFactor hmn C` is orthogonal (`Qᵀ * Q = 1`). -/
theorem rowOrthoFactor_mem_orthogonalGroup {m n : ℕ} (hmn : m ≤ n)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    (rowOrthoFactor hmn C)ᵀ * rowOrthoFactor hmn C = 1 := by
  rcases selectMeasurable_spec (rowOrthoSet hmn) (rowOrthoFn hmn) (fun _ ↦ 1) C with
    ⟨r, ⟨_, hdet⟩, heq⟩ | ⟨_, heq⟩
  · change rowOrthoFactor hmn C = _ at heq; rw [heq]; exact gramSchmidtCols_transpose_mul_self hdet
  · change rowOrthoFactor hmn C = 1 at heq; rw [heq]; simp

/-- When `(C * Cᵀ).PosDef`, `C * rowOrthoFactor hmn C` has block form `[rowOrthoLeft hmn C | 0]`. -/
theorem mul_rowOrthoFactor_eq_block {m n : ℕ} (hmn : m ≤ n) {C : Matrix (Fin m) (Fin n) ℝ}
    (hC : (C * Cᵀ).PosDef) (i : Fin m) (j : Fin n) :
    (C * rowOrthoFactor hmn C) i j =
      if hj : j.val < m then rowOrthoLeft hmn C i ⟨j.val, hj⟩ else 0 := by
  split_ifs with hj
  · simp [rowOrthoLeft]
  · obtain ⟨f, hf⟩ := exists_augRowMatrix_det_ne_zero hmn hC
    let r₀ := (rowAugEquiv m n).symm f
    have hr₀ : C ∈ rowOrthoSet hmn r₀ := by simpa [rowOrthoSet, r₀] using And.intro hC hf
    rcases selectMeasurable_spec (rowOrthoSet hmn) (rowOrthoFn hmn) (fun _ ↦ 1) C with
      ⟨r, ⟨_, hdet⟩, heq⟩ | ⟨hnone, _⟩
    · change rowOrthoFactor hmn C = _ at heq; rw [heq, rowOrthoFn]
      have h0 := mul_gramSchmidtCols_eq_zero_of_lt hdet (show Fin.castLE hmn i < j by
        change i.val < j.val; omega)
      have hrow_eq : (C * gramSchmidtCols (augRowMatrix hmn C (rowAugEquiv m n r))) i j =
          (augRowMatrix hmn C (rowAugEquiv m n r) *
            gramSchmidtCols (augRowMatrix hmn C (rowAugEquiv m n r))) (Fin.castLE hmn i) j := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show augRowMatrix hmn C (rowAugEquiv m n r) (Fin.castLE hmn i) k = C i k by
          dsimp [augRowMatrix]; simp [i.isLt]]
      rw [hrow_eq, h0]
    · exact absurd hr₀ (hnone r₀)

/-- When `(C * Cᵀ).PosDef`, `rowOrthoLeft hmn C * (rowOrthoLeft hmn C)ᵀ = C * Cᵀ`. -/
theorem rowOrthoLeft_mul_transpose_eq {m n : ℕ} (hmn : m ≤ n) {C : Matrix (Fin m) (Fin n) ℝ}
    (hC : (C * Cᵀ).PosDef) : rowOrthoLeft hmn C * (rowOrthoLeft hmn C)ᵀ = C * Cᵀ := by
  have hQ' : rowOrthoFactor hmn C * (rowOrthoFactor hmn C)ᵀ = 1 :=
    mul_eq_one_comm.mp (rowOrthoFactor_mem_orthogonalGroup hmn C)
  have hCQ : (C * rowOrthoFactor hmn C) * (C * rowOrthoFactor hmn C)ᵀ = C * Cᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rowOrthoFactor hmn C),
      hQ', Matrix.one_mul]
  rw [← hCQ]; ext i k
  change ∑ j : Fin m, rowOrthoLeft hmn C i j * rowOrthoLeft hmn C k j =
    ∑ j : Fin n, (C * rowOrthoFactor hmn C) i j * (C * rowOrthoFactor hmn C) k j
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ Finset.univ.image (Fin.castLE hmn) →
      (C * rowOrthoFactor hmn C) i j * (C * rowOrthoFactor hmn C) k j = 0 := by
    intro j _ hj
    have hnotlt : ¬ j.val < m := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [mul_rowOrthoFactor_eq_block hmn hC i j, dite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
      zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
    Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hmn hab)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [rowOrthoLeft]

/-- When `(C * Cᵀ).PosDef`, `rowOrthoLeft hmn C` has unit (nonzero) determinant. -/
theorem rowOrthoLeft_isUnit_det {m n : ℕ} (hmn : m ≤ n) {C : Matrix (Fin m) (Fin n) ℝ}
    (hC : (C * Cᵀ).PosDef) : IsUnit (rowOrthoLeft hmn C).det := by
  have hdet : 0 < (C * Cᵀ).det := hC.det_pos
  rw [← rowOrthoLeft_mul_transpose_eq hmn hC, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet

end RowOrthogonalization

/-! ### Section 4: Non-degenerate concrete witness -/

section Witness

/-- Non-degenerate `1 × 2` concrete witness (`C = !![3, 4]`): verifies `gaussianGram`, positive
definiteness of `C * Cᵀ = !![25]`, orthogonality of `rowOrthoFactor`, `rowOrthoLeft` Gram
factorization, invertibility, and zero right block `(C * Q) 0 1 = 0`. -/
theorem gaussianGram_rowOrtho_fin_one_two_witness :
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![3, 4]
    let h12 : (1 : ℕ) ≤ 2 := by decide
    (gaussianGram C : Matrix (Fin 1) (Fin 1) ℝ) = !![25] ∧ (C * Cᵀ).PosDef ∧
    (rowOrthoFactor h12 C)ᵀ * rowOrthoFactor h12 C = 1 ∧
    rowOrthoLeft h12 C * (rowOrthoLeft h12 C)ᵀ = !![25] ∧
    IsUnit (rowOrthoLeft h12 C).det ∧ (C * rowOrthoFactor h12 C) 0 1 = 0 := by
  intro C h12
  have hgram : C * Cᵀ = !![25] := by
    ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hpd : (C * Cᵀ).PosDef := by
    rw [hgram, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    rw [show star x ⬝ᵥ (!![(25 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x = 25 * x 0 ^ 2 by
      simp [Matrix.mulVec, dotProduct, sq]; ring]; positivity
  refine ⟨by simpa [gaussianGram_coe] using hgram, hpd, rowOrthoFactor_mem_orthogonalGroup h12 C,
    by rw [rowOrthoLeft_mul_transpose_eq h12 hpd, hgram], rowOrthoLeft_isUnit_det h12 hpd,
    by rw [mul_rowOrthoFactor_eq_block h12 hpd 0 1]; simp⟩

end Witness

end ProbabilityTheory
