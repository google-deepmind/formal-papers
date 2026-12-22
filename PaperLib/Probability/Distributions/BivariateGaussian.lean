module

public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Correlation
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Real

/-!
# Standard Bivariate Gaussian Distribution, Cumulative Distribution Function, and Plackett Calculus

This module develops the `2 × 2` correlation matrix, joint Lebesgue density, cumulative
distribution function (on `ℝ` and extended thresholds in `EReal`), rectangle positivity and
four-corner inclusion–exclusion identities, and Tallis–Plackett first- and second-order calculus
for the standard bivariate Gaussian law `ProbabilityTheory.bivariateStdGaussian ρ`.

## Source correspondence

- overall section scope.
- `bivariateCorrMatrix`, `posSemidef_bivariateCorrMatrix_iff`,
  `posDef_bivariateCorrMatrix_iff`, `map_pair_multivariateGaussian_bivariateCorrMatrix`.
- `map_swap_bivariateStdGaussian`,
  `covariance_fst_snd_bivariateStdGaussian`, `pearsonCorr_fst_snd_bivariateStdGaussian`.
- `bivariateStdGaussianPDFReal`,
  `bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal`.
-
  `bivariateStdGaussianPDFReal_eq_multivariateGaussianPDFReal`,
  `bivariateStdGaussian_eq_withDensity_of_mem_Ioo`.
- `bivariateStdGaussianCdf`, `bivariateStdGaussianCdfEReal`.
- `bivariateStdGaussianCdf_eq_integral`,
  `bivariateStdGaussian_preimage_Ioo_pos`, `measureReal_preimage_Ico_prod_bivariateStdGaussian`.
- `hasDerivAt_bivariateStdGaussianCdf_left`,
  `hasDerivAt_bivariateStdGaussianCdf_corr`, `tendsto_bivariateStdGaussianCdf_nhdsLT_one`.
- `hasDerivAt_deriv_bivariateStdGaussianCdf_corr`,
  `hasDerivAt_deriv_bivariateStdGaussianCdf_left_right`, `contDiffOn_bivariateStdGaussianCdf`.

## References

- R. L. Plackett, *Biometrika* 41 (1954), 351–360.
- G. M. Tallis, *Biometrics* 18 (1962), 342–353.
- Y. L. Tong, *The Multivariate Normal Distribution*, Springer, 1990.
* Max Welz, Patrick Mair, Andreas Alfons, *Robust Estimation of Polychoric Correlation*,
  arXiv:2407.18835 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Polynomial Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Standard Bivariate Correlation Matrix -/

/-- The `2 × 2` standard bivariate correlation matrix with unit diagonal and off-diagonal `ρ`. -/
def bivariateCorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, ρ], ![ρ, 1]]

lemma bivariateCorrMatrix_def (ρ : ℝ) :
    bivariateCorrMatrix ρ = Matrix.of ![![1, ρ], ![ρ, 1]] := rfl

@[simp] lemma bivariateCorrMatrix_apply_zero_zero (ρ : ℝ) : bivariateCorrMatrix ρ 0 0 = 1 := rfl

@[simp] lemma bivariateCorrMatrix_apply_zero_one (ρ : ℝ) : bivariateCorrMatrix ρ 0 1 = ρ := rfl

@[simp] lemma bivariateCorrMatrix_apply_one_zero (ρ : ℝ) : bivariateCorrMatrix ρ 1 0 = ρ := rfl

@[simp] lemma bivariateCorrMatrix_apply_one_one (ρ : ℝ) : bivariateCorrMatrix ρ 1 1 = 1 := rfl

@[simp] theorem transpose_bivariateCorrMatrix (ρ : ℝ) :
    (bivariateCorrMatrix ρ)ᵀ = bivariateCorrMatrix ρ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isHermitian_bivariateCorrMatrix (ρ : ℝ) : (bivariateCorrMatrix ρ).IsHermitian := by
  simp [Matrix.IsHermitian]

@[simp] theorem det_bivariateCorrMatrix (ρ : ℝ) : (bivariateCorrMatrix ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

theorem posSemidef_bivariateCorrMatrix {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateCorrMatrix ρ).PosSemidef :=
  posSemidef_fin2_of_unitDiag hρ (by simp) (by simp) (by simp) (by simp)

/-- `bivariateCorrMatrix ρ` is positive semidefinite if and only if `ρ ∈ [-1, 1]`. -/
theorem posSemidef_bivariateCorrMatrix_iff {ρ : ℝ} :
    (bivariateCorrMatrix ρ).PosSemidef ↔ ρ ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨fun hS ↦ ?_, posSemidef_bivariateCorrMatrix⟩
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 ![1, 1]
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 ![1, -1]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at h1 h2; exact ⟨by linarith, by linarith⟩

theorem posDef_bivariateCorrMatrix {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (bivariateCorrMatrix ρ).PosDef :=
  (posSemidef_bivariateCorrMatrix (Ioo_subset_Icc_self hρ)).posDef_iff_det_ne_zero.mpr <| by
    rw [det_bivariateCorrMatrix]; nlinarith [hρ.1, hρ.2]

/-- `bivariateCorrMatrix ρ` is positive definite if and only if `ρ ∈ (-1, 1)`. -/
theorem posDef_bivariateCorrMatrix_iff {ρ : ℝ} :
    (bivariateCorrMatrix ρ).PosDef ↔ ρ ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨fun hS ↦ ?_, posDef_bivariateCorrMatrix⟩
  have hpsd := posSemidef_bivariateCorrMatrix_iff.mp hS.posSemidef
  have hdet : 0 < 1 - ρ ^ 2 := det_bivariateCorrMatrix ρ ▸ hS.det_pos
  exact ⟨lt_of_le_of_ne hpsd.1 (fun h ↦ by subst h; norm_num at hdet),
    lt_of_le_of_ne hpsd.2 (fun h ↦ by subst h; norm_num at hdet)⟩

/-- Coordinate-pair pushforward of `multivariateGaussian 0 (bivariateCorrMatrix ρ)` recovers
`bivariateStdGaussian ρ` for `ρ ∈ [-1, 1]`. -/
theorem map_pair_multivariateGaussian_bivariateCorrMatrix {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCorrMatrix ρ)).map
      (fun x ↦ (x 0, x 1)) = bivariateStdGaussian ρ :=
  map_pair_multivariateGaussian_eq_bivariateStdGaussian hρ (by simp) (by simp) (by simp) (by simp)

/-! ### 2. Symmetry, Moments, Correlation, and Lebesgue Density -/

private lemma one_sub_sq_pos_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]

private lemma measureReal_map_apply' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, ← measureReal_def]

private lemma variance_eq_one_of_map_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hm : AEMeasurable X P) (hlaw : P.map X = gaussianReal 0 1) : Var[X; P] = 1 := by
  have hv := variance_id_map hm; rw [hlaw, variance_id_gaussianReal] at hv; simpa using hv.symm

/-- Coordinate-swap invariance of `bivariateStdGaussian ρ` for `ρ ∈ [-1, 1]`. -/
theorem map_swap_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdGaussian ρ).map Prod.swap = bivariateStdGaussian ρ := by
  apply Measure.ext_of_charFunDual; ext L
  let L' : StrongDual ℝ (ℝ × ℝ) :=
    L.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hmap : charFunDual ((bivariateStdGaussian ρ).map Prod.swap) L =
      charFunDual (bivariateStdGaussian ρ) L' := by
    rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, charFunDual_bivariateStdGaussian hρ L', charFunDual_bivariateStdGaussian hρ L]
  congr 1; simp only [L', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk]; ring

/-- Covariance of the two coordinates under `bivariateStdGaussian ρ` equals `ρ` (`ρ ∈ [-1, 1]`). -/
theorem covariance_fst_snd_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cov[Prod.fst, Prod.snd; bivariateStdGaussian ρ] = ρ := by
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hid_eq : (id : ℝ → ℝ) = fun x ↦ aeval x (Polynomial.hermite 1) := by ext x; simp
  have hcov := covariance_bivariateStdGaussian_eq_tsum hid hid hρ; simp only [id_eq] at hcov
  rw [hcov, tsum_eq_single 0]
  · rw [hid_eq, gaussianHermiteCoeff_hermite 1 1]; simp
  · intro k hk; rw [hid_eq, gaussianHermiteCoeff_hermite 1 (k + 1)]; simp [hk]

/-- `HasLaw` transfer of coordinate covariance `cov[X, Y; P] = ρ`. -/
theorem HasLaw.covariance_of_bivariateStdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {ρ : ℝ} (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : cov[X, Y; P] = ρ := by
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have h1 := (hid.comp_measurePreserving
    (measurePreserving_fst_bivariateStdGaussian ρ)).aestronglyMeasurable
  have h2 := (hid.comp_measurePreserving
    (measurePreserving_snd_bivariateStdGaussian hρ)).aestronglyMeasurable
  have hmap := covariance_map_fun (μ := P) (Z := fun ω ↦ (X ω, Y ω)) (X := Prod.fst) (Y := Prod.snd)
    (by rwa [hXY.map_eq]) (by rwa [hXY.map_eq]) hXY.aemeasurable
  rw [hXY.map_eq, covariance_fst_snd_bivariateStdGaussian hρ] at hmap; exact hmap.symm

/-- `HasLaw` transfer of Pearson correlation `pearsonCorr X Y P = ρ`. -/
theorem HasLaw.pearsonCorr_of_bivariateStdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {ρ : ℝ} (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : pearsonCorr X Y P = ρ := by
  have hX : HasLaw X (gaussianReal 0 1) P := by
    simpa [Function.comp_def] using
      (HasLaw.mk measurable_fst.aemeasurable (map_fst_bivariateStdGaussian ρ)).fun_comp hXY
  have hY : HasLaw Y (gaussianReal 0 1) P := by
    simpa [Function.comp_def] using
      (HasLaw.mk measurable_snd.aemeasurable (map_snd_bivariateStdGaussian hρ)).fun_comp hXY
  rw [pearsonCorr_def, hXY.covariance_of_bivariateStdGaussian hρ,
    variance_eq_one_of_map_gaussianReal hX.aemeasurable hX.map_eq,
    variance_eq_one_of_map_gaussianReal hY.aemeasurable hY.map_eq]; simp

theorem pearsonCorr_fst_snd_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    pearsonCorr Prod.fst Prod.snd (bivariateStdGaussian ρ) = ρ :=
  HasLaw.pearsonCorr_of_bivariateStdGaussian ⟨measurable_id.aemeasurable, Measure.map_id⟩ hρ

/-- Real-valued Lebesgue density of `bivariateStdGaussian ρ` on `|ρ| < 1`, extended by `0`. -/
def bivariateStdGaussianPDFReal (ρ u v : ℝ) : ℝ :=
  if |ρ| < 1 then (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-(u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2))) else 0

lemma bivariateStdGaussianPDFReal_def (ρ u v : ℝ) :
    bivariateStdGaussianPDFReal ρ u v = if |ρ| < 1 then (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
      Real.exp (-(u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2))) else 0 := rfl

theorem bivariateStdGaussianPDFReal_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    bivariateStdGaussianPDFReal ρ u v = (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
      Real.exp (-(u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2))) := by
  simp [bivariateStdGaussianPDFReal_def, abs_lt.mpr ⟨hρ.1, hρ.2⟩]

theorem bivariateStdGaussianPDFReal_of_not_mem_Ioo {ρ : ℝ} (hρ : ρ ∉ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : bivariateStdGaussianPDFReal ρ u v = 0 := by
  simp [bivariateStdGaussianPDFReal_def, show ¬ |ρ| < 1 from fun h ↦ hρ (abs_lt.mp h)]

theorem bivariateStdGaussianPDFReal_nonneg (ρ u v : ℝ) :
    0 ≤ bivariateStdGaussianPDFReal ρ u v := by
  rw [bivariateStdGaussianPDFReal_def]; split_ifs <;> positivity

theorem bivariateStdGaussianPDFReal_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    0 < bivariateStdGaussianPDFReal ρ u v := by
  rw [bivariateStdGaussianPDFReal_of_mem_Ioo hρ]
  have hpos := one_sub_sq_pos_of_mem_Ioo hρ; positivity

theorem bivariateStdGaussianPDFReal_comm (ρ u v : ℝ) :
    bivariateStdGaussianPDFReal ρ u v = bivariateStdGaussianPDFReal ρ v u := by
  simp only [bivariateStdGaussianPDFReal_def]; split_ifs <;> [congr 2; rfl]; ring

/-- Conditional Gaussian factorization of `bivariateStdGaussianPDFReal ρ u v` for `ρ ∈ (-1, 1)`. -/
theorem bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : bivariateStdGaussianPDFReal ρ u v = gaussianPDFReal 0 1 u *
      gaussianPDFReal 0 1 ((v - ρ * u) / Real.sqrt (1 - ρ ^ 2)) / Real.sqrt (1 - ρ ^ 2) := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hρ
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / σ =
      (2 * Real.pi * σ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), div_eq_mul_inv, ← mul_inv]
  have hexp : -(u ^ 2 / 2) + -(((v - ρ * u) / σ) ^ 2 / 2) =
      -(u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  rw [bivariateStdGaussianPDFReal_of_mem_Ioo hρ, gaussianPDFReal_zero_one,
    gaussianPDFReal_zero_one, mul_mul_mul_comm, ← Real.exp_add, hexp, ← hsqrt]; ring

@[simp] theorem bivariateStdGaussianPDFReal_zero (u v : ℝ) :
    bivariateStdGaussianPDFReal 0 u v = gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 v := by
  rw [bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal ⟨by norm_num, by norm_num⟩]; simp

/-- Bridge from `bivariateStdGaussianPDFReal` to `multivariateGaussianPDFReal` (`ρ ∈ (-1, 1)`). -/
theorem bivariateStdGaussianPDFReal_eq_multivariateGaussianPDFReal {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    bivariateStdGaussianPDFReal ρ u v = TauCeti.Probability.multivariateGaussianPDFReal 0
      (bivariateCorrMatrix ρ) (WithLp.toLp 2 ![u, v]) := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hρ
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 - ρ ^ 2)⁻¹ • Matrix.of ![![1, -ρ], ![-ρ, 1]]
  have hinv : (bivariateCorrMatrix ρ)⁻¹ = B := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, bivariateCorrMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hpos.ne'] <;> ring)
  rw [bivariateStdGaussianPDFReal_of_mem_Ioo hρ,
    TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  have hcard : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
  have hdet : (bivariateCorrMatrix ρ).det ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [det_bivariateCorrMatrix, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; congr 1; ring
  have hquad : ⟪WithLp.toLp 2 ![u, v] - 0,
      (bivariateCorrMatrix ρ)⁻¹.toEuclideanLin (WithLp.toLp 2 ![u, v] - 0)⟫ =
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (1 - ρ ^ 2) := by
    rw [sub_zero, hinv]
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_two]
    field_simp [hpos.ne']; ring
  rw [hcard, hdet, hquad, mul_inv]; congr 2; field_simp [hpos.ne']

/-- Lebesgue `withDensity` presentation of `bivariateStdGaussian ρ` for `ρ ∈ (-1, 1)`. -/
theorem bivariateStdGaussian_eq_withDensity_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    bivariateStdGaussian ρ = Measure.withDensity volume
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateStdGaussianPDFReal ρ p.1 p.2)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_apply : (⇑e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = fun x ↦ (x 0, x 1) := by ext x <;> rfl
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = WithLp.toLp 2 ![p.1, p.2] := fun p ↦ by
    ext i; fin_cases i <;> rfl
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map e = volume :=
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_toLp (Fin 2)).symm).map_eq
  rw [← map_pair_multivariateGaussian_bivariateCorrMatrix (Ioo_subset_Icc_self hρ), ← he_apply,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_bivariateCorrMatrix hρ) 0,
    e.map_withDensity, hvol]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; rw [TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
  rw [he_symm, ← bivariateStdGaussianPDFReal_eq_multivariateGaussianPDFReal hρ p.1 p.2]

/-! ### 3. Standard Bivariate Gaussian CDF and Extended Rectangle Probabilities -/

/-- The standard bivariate Gaussian cumulative distribution function `P(U ≤ u, V ≤ v)`. -/
def bivariateStdGaussianCdf (ρ u v : ℝ) : ℝ := jointCdf (bivariateStdGaussian ρ) u v

lemma bivariateStdGaussianCdf_def (ρ u v : ℝ) :
    bivariateStdGaussianCdf ρ u v = jointCdf (bivariateStdGaussian ρ) u v := rfl

theorem bivariateStdGaussianCdf_nonneg (ρ u v : ℝ) : 0 ≤ bivariateStdGaussianCdf ρ u v :=
  jointCdf_nonneg (bivariateStdGaussian ρ) u v

theorem bivariateStdGaussianCdf_le_one (ρ u v : ℝ) : bivariateStdGaussianCdf ρ u v ≤ 1 :=
  jointCdf_le_one (bivariateStdGaussian ρ) u v

theorem bivariateStdGaussianCdf_comm {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : ℝ) :
    bivariateStdGaussianCdf ρ u v = bivariateStdGaussianCdf ρ v u := by
  have hswap : Prod.swap ⁻¹' (Iic u ×ˢ Iic v) = Iic v ×ˢ Iic u := by ext ⟨a, b⟩; simp [and_comm]
  rw [bivariateStdGaussianCdf_def, bivariateStdGaussianCdf_def, jointCdf_def, jointCdf_def,
    ← hswap, ← measureReal_map_apply' _ measurable_swap (measurableSet_Iic.prod measurableSet_Iic),
    map_swap_bivariateStdGaussian hρ]

@[simp] theorem bivariateStdGaussianCdf_zero (u v : ℝ) :
    bivariateStdGaussianCdf 0 u v = cdf (gaussianReal 0 1) u * cdf (gaussianReal 0 1) v := by
  rw [bivariateStdGaussianCdf_def, bivariateStdGaussian_zero, jointCdf_prod]

@[simp] theorem bivariateStdGaussianCdf_one (u v : ℝ) :
    bivariateStdGaussianCdf 1 u v = min (cdf (gaussianReal 0 1) u) (cdf (gaussianReal 0 1) v) := by
  rw [bivariateStdGaussianCdf_def, jointCdf_def, bivariateStdGaussian_def,
    measureReal_map_apply' _ (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, (1 : ℝ) * p.1 + Real.sqrt (1 - (1 : ℝ) ^ 2) * p.2)) ⁻¹'
      (Iic u ×ˢ Iic v) = Iic (min u v) ×ˢ univ := by ext ⟨a, b⟩; simp
  rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
    ← cdf_eq_real, (monotone_cdf (gaussianReal 0 1)).map_min]

@[simp] theorem bivariateStdGaussianCdf_neg_one (u v : ℝ) :
    bivariateStdGaussianCdf (-1) u v =
      max 0 (cdf (gaussianReal 0 1) u + cdf (gaussianReal 0 1) v - 1) := by
  rw [bivariateStdGaussianCdf_def, jointCdf_def, bivariateStdGaussian_def,
    measureReal_map_apply' _ (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, (-1 : ℝ) * p.1 + Real.sqrt (1 - (-1 : ℝ) ^ 2) * p.2)) ⁻¹'
      (Iic u ×ˢ Iic v) = Icc (-v) u ×ˢ univ := by ext ⟨a, b⟩; simp [neg_le, and_comm]
  rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  rcases lt_or_ge u (-v) with huv | huv
  · rw [Icc_eq_empty (not_le.mpr huv), measureReal_empty, eq_comm, max_eq_left_iff]
    have hlt := (strictMono_cdf_gaussianReal 0 one_ne_zero huv).le
    rw [cdf_gaussianReal_zero_one_neg] at hlt; linarith
  · rw [measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero huv Ioo_subset_Icc_self Subset.rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, cdf_gaussianReal_zero_one_neg]
    have hle := monotone_cdf (gaussianReal 0 1) huv
    rw [cdf_gaussianReal_zero_one_neg] at hle; rw [max_eq_right (by linarith)]; ring

private lemma measurable_bivariateStdGaussianPDFReal_uncurry (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDFReal ρ p.1 p.2) := by
  simp only [bivariateStdGaussianPDFReal_def]; split_ifs; · fun_prop
  · exact measurable_const

private lemma measureReal_prod_eq_double_integral {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (bivariateStdGaussian ρ).real (A ×ˢ B) =
      ∫ t in A, ∫ s in B, bivariateStdGaussianPDFReal ρ t s := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDFReal ρ p.1 p.2) volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity
      (bivariateStdGaussian_eq_withDensity_of_mem_Ioo hρ)
      (measurable_bivariateStdGaussianPDFReal_uncurry ρ).aemeasurable
      (ae_of_all _ fun p ↦ bivariateStdGaussianPDFReal_nonneg ρ p.1 p.2)
  have hmass : (bivariateStdGaussian ρ).real (A ×ˢ B) =
      ∫ p in A ×ˢ B, bivariateStdGaussianPDFReal ρ p.1 p.2 := by
    rw [bivariateStdGaussian_eq_withDensity_of_mem_Ioo hρ]
    exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun p ↦ bivariateStdGaussianPDFReal_nonneg ρ p.1 p.2)
      (hA.prod hB).nullMeasurableSet hint.aemeasurable.restrict
  rw [hmass, Measure.volume_eq_prod, setIntegral_prod _ hint.integrableOn]

/-- Double Lebesgue integral representation of `bivariateStdGaussianCdf` for `ρ ∈ (-1, 1)`. -/
theorem bivariateStdGaussianCdf_eq_double_integral {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : bivariateStdGaussianCdf ρ u v =
      ∫ t in Set.Iic u, ∫ s in Set.Iic v, bivariateStdGaussianPDFReal ρ t s := by
  rw [bivariateStdGaussianCdf_def, jointCdf_def]
  exact measureReal_prod_eq_double_integral hρ measurableSet_Iic measurableSet_Iic

theorem measureReal_Ioc_prod_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (a₁ a₂ b₁ b₂ : ℝ) : (bivariateStdGaussian ρ).real (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂) =
      ∫ t in Set.Ioc a₁ a₂, ∫ s in Set.Ioc b₁ b₂, bivariateStdGaussianPDFReal ρ t s :=
  measureReal_prod_eq_double_integral hρ measurableSet_Ioc measurableSet_Ioc

/-- Single-integral conditional representation of `bivariateStdGaussianCdf` for `ρ ∈ (-1, 1)`. -/
theorem bivariateStdGaussianCdf_eq_integral {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    bivariateStdGaussianCdf ρ u v = ∫ t in Set.Iic u,
      gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((v - ρ * t) / Real.sqrt (1 - ρ ^ 2)) := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hρ
  let w : ℝ≥0 := ⟨1 - ρ ^ 2, hpos.le⟩
  have hw : w ≠ 0 := fun h ↦ hpos.ne' (congrArg NNReal.toReal h)
  rw [bivariateStdGaussianCdf_eq_double_integral hρ]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  have hcond : ∀ s : ℝ, bivariateStdGaussianPDFReal ρ t s =
      gaussianPDFReal 0 1 t * gaussianPDFReal (ρ * t) w s := fun s ↦ by
    rw [bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal hρ t s,
      gaussianPDFReal_eq_gaussianPDFReal_zero_one (ρ * t) w s, show (w : ℝ) = 1 - ρ ^ 2 from rfl]
    ring
  simp_rw [hcond, integral_const_mul, integral_Iic_gaussianPDFReal (ρ * t) hw v,
    ← cdf_gaussianReal_eq (ρ * t) hw v, cdf_gaussianReal_eq_cdf_zero_one (ρ * t) hw v]; rfl

/-- Strict positivity of `bivariateStdGaussian ρ` on nonempty open extended rectangles. -/
theorem bivariateStdGaussian_preimage_Ioo_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    0 < (bivariateStdGaussian ρ).real
      ((Real.toEReal ⁻¹' Set.Ioo a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Set.Ioo b₁ b₂)) := by
  obtain ⟨x, hx⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  obtain ⟨y, hy⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  have hU : IsOpen ((Real.toEReal ⁻¹' Ioo a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Ioo b₁ b₂)) :=
    (isOpen_Ioo.preimage continuous_coe_real_ereal).prod
      (isOpen_Ioo.preimage continuous_coe_real_ereal)
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  rw [bivariateStdGaussian_eq_withDensity_of_mem_Ioo hρ, withDensity_apply _ hU.measurableSet,
    setLIntegral_pos_iff (measurable_bivariateStdGaussianPDFReal_uncurry ρ).ennreal_ofReal,
    inter_eq_self_of_subset_right fun p _ ↦ by
      simp [Function.mem_support, ENNReal.ofReal_eq_zero, not_le,
        bivariateStdGaussianPDFReal_pos hρ]]
  exact hU.measure_pos volume ⟨(x, y), hx, hy⟩

theorem bivariateStdGaussian_preimage_Ioc_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    0 < (bivariateStdGaussian ρ).real
      ((Real.toEReal ⁻¹' Set.Ioc a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Set.Ioc b₁ b₂)) :=
  (bivariateStdGaussian_preimage_Ioo_pos hρ ha hb).trans_le <| measureReal_mono <|
    prod_mono (preimage_mono Ioo_subset_Ioc_self) (preimage_mono Ioo_subset_Ioc_self)

theorem bivariateStdGaussian_preimage_Ico_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    0 < (bivariateStdGaussian ρ).real
      ((Real.toEReal ⁻¹' Set.Ico a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Set.Ico b₁ b₂)) :=
  (bivariateStdGaussian_preimage_Ioo_pos hρ ha hb).trans_le <| measureReal_mono <|
    prod_mono (preimage_mono Ioo_subset_Ico_self) (preimage_mono Ioo_subset_Ico_self)

/-- Extended-real bivariate CDF of `bivariateStdGaussian ρ` on `EReal × EReal`. -/
def bivariateStdGaussianCdfEReal (ρ : ℝ) (u v : EReal) : ℝ :=
  (bivariateStdGaussian ρ).real ((Real.toEReal ⁻¹' Set.Iic u) ×ˢ (Real.toEReal ⁻¹' Set.Iic v))

lemma bivariateStdGaussianCdfEReal_def (ρ : ℝ) (u v : EReal) :
    bivariateStdGaussianCdfEReal ρ u v = (bivariateStdGaussian ρ).real
      ((Real.toEReal ⁻¹' Set.Iic u) ×ˢ (Real.toEReal ⁻¹' Set.Iic v)) := rfl

private lemma preimage_toEReal_Iic_bot : Real.toEReal ⁻¹' Iic (⊥ : EReal) = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ (not_le_of_gt (EReal.bot_lt_coe x)) hx

@[simp] theorem bivariateStdGaussianCdfEReal_bot_left (ρ : ℝ) (v : EReal) :
    bivariateStdGaussianCdfEReal ρ ⊥ v = 0 := by
  rw [bivariateStdGaussianCdfEReal_def, preimage_toEReal_Iic_bot, empty_prod, measureReal_empty]

@[simp] theorem bivariateStdGaussianCdfEReal_bot_right (ρ : ℝ) (u : EReal) :
    bivariateStdGaussianCdfEReal ρ u ⊥ = 0 := by
  rw [bivariateStdGaussianCdfEReal_def, preimage_toEReal_Iic_bot, prod_empty, measureReal_empty]

@[simp] theorem bivariateStdGaussianCdfEReal_coe_top (ρ u : ℝ) :
    bivariateStdGaussianCdfEReal ρ u ⊤ = cdf (gaussianReal 0 1) u := by
  have hfst : Iic u ×ˢ (Real.toEReal ⁻¹' Iic (⊤ : EReal)) = Prod.fst ⁻¹' Iic u := by
    ext ⟨a, b⟩; simp
  rw [bivariateStdGaussianCdfEReal_def, EReal.preimage_coe_Iic, hfst,
    ← measureReal_map_apply' _ measurable_fst measurableSet_Iic, map_fst_bivariateStdGaussian,
    cdf_eq_real]

@[simp] theorem bivariateStdGaussianCdfEReal_top_coe {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (v : ℝ) : bivariateStdGaussianCdfEReal ρ ⊤ v = cdf (gaussianReal 0 1) v := by
  have hsnd : (Real.toEReal ⁻¹' Iic (⊤ : EReal)) ×ˢ Iic v = Prod.snd ⁻¹' Iic v := by
    ext ⟨a, b⟩; simp
  rw [bivariateStdGaussianCdfEReal_def, EReal.preimage_coe_Iic, hsnd,
    ← measureReal_map_apply' _ measurable_snd measurableSet_Iic, map_snd_bivariateStdGaussian hρ,
    cdf_eq_real]

@[simp] theorem bivariateStdGaussianCdfEReal_top_top (ρ : ℝ) :
    bivariateStdGaussianCdfEReal ρ ⊤ ⊤ = 1 := by
  have htop : Real.toEReal ⁻¹' Iic (⊤ : EReal) = univ := by ext x; simp
  rw [bivariateStdGaussianCdfEReal_def, htop, univ_prod_univ, probReal_univ]

@[simp] theorem bivariateStdGaussianCdfEReal_coe_coe (ρ u v : ℝ) :
    bivariateStdGaussianCdfEReal ρ u v = bivariateStdGaussianCdf ρ u v := by
  rw [bivariateStdGaussianCdfEReal_def, EReal.preimage_coe_Iic, EReal.preimage_coe_Iic,
    bivariateStdGaussianCdf_def, jointCdf_def]

/-- Four-corner inclusion–exclusion formula for extended `Ioc ×ˢ Ioc` rectangles. -/
theorem measureReal_preimage_Ioc_prod_bivariateStdGaussian (ρ : ℝ) {a₁ a₂ b₁ b₂ : EReal}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (bivariateStdGaussian ρ).real
        ((Real.toEReal ⁻¹' Set.Ioc a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Set.Ioc b₁ b₂)) =
      bivariateStdGaussianCdfEReal ρ a₂ b₂ - bivariateStdGaussianCdfEReal ρ a₂ b₁ -
        bivariateStdGaussianCdfEReal ρ a₁ b₂ + bivariateStdGaussianCdfEReal ρ a₁ b₁ := by
  let A₁ := Real.toEReal ⁻¹' Iic a₁; let A₂ := Real.toEReal ⁻¹' Iic a₂
  let Ad := Real.toEReal ⁻¹' Ioc a₁ a₂; let B₁ := Real.toEReal ⁻¹' Iic b₁
  let B₂ := Real.toEReal ⁻¹' Iic b₂; let Bd := Real.toEReal ⁻¹' Ioc b₁ b₂
  have hmAd : MeasurableSet Ad := measurableSet_Ioc.preimage measurable_coe_real_ereal
  have hA : A₁ ∪ Ad = A₂ := by rw [← preimage_union, Iic_union_Ioc_eq_Iic ha]
  have hB : B₁ ∪ Bd = B₂ := by rw [← preimage_union, Iic_union_Ioc_eq_Iic hb]
  have hdA : Disjoint A₁ Ad := (Iic_disjoint_Ioc le_rfl).preimage Real.toEReal
  have hdB : Disjoint B₁ Bd := (Iic_disjoint_Ioc le_rfl).preimage Real.toEReal
  have hsplit : ∀ S : Set ℝ, MeasurableSet S → (bivariateStdGaussian ρ).real (A₂ ×ˢ S) =
      (bivariateStdGaussian ρ).real (A₁ ×ˢ S) + (bivariateStdGaussian ρ).real (Ad ×ˢ S) :=
    fun S hS ↦ by
      rw [← hA, union_prod, measureReal_union (s₁ := A₁ ×ˢ S) (s₂ := Ad ×ˢ S)
        (disjoint_left.mpr fun _ h1 h2 ↦ (disjoint_left.mp hdA h1.1) h2.1) (hmAd.prod hS)]
  have hu1 := hsplit B₂ (measurableSet_Iic.preimage measurable_coe_real_ereal)
  have hu3 := hsplit B₁ (measurableSet_Iic.preimage measurable_coe_real_ereal)
  have hu2 := measureReal_union (μ := bivariateStdGaussian ρ) (s₁ := Ad ×ˢ B₁) (s₂ := Ad ×ˢ Bd)
    (disjoint_left.mpr fun _ h1 h2 ↦ (disjoint_left.mp hdB h1.2) h2.2)
    (hmAd.prod (measurableSet_Ioc.preimage measurable_coe_real_ereal))
  rw [← prod_union, hB] at hu2
  simp only [bivariateStdGaussianCdfEReal_def, A₁, A₂, Ad, B₁, B₂, Bd] at hu1 hu2 hu3 ⊢; linarith

/-- Four-corner inclusion–exclusion formula for extended `Ico ×ˢ Ico` rectangles (`ρ ∈ [-1, 1]`). -/
theorem measureReal_preimage_Ico_prod_bivariateStdGaussian {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (bivariateStdGaussian ρ).real
        ((Real.toEReal ⁻¹' Set.Ico a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Set.Ico b₁ b₂)) =
      bivariateStdGaussianCdfEReal ρ a₂ b₂ - bivariateStdGaussianCdfEReal ρ a₂ b₁ -
        bivariateStdGaussianCdfEReal ρ a₁ b₂ + bivariateStdGaussianCdfEReal ρ a₁ b₁ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hA :=
    (measurePreserving_fst_bivariateStdGaussian ρ).quasiMeasurePreserving.tendsto_ae.eventually <|
      Measure.ae_eq_preimage_Ioc (μ := gaussianReal 0 1) (preimage_mono Ioo_subset_Ico_self)
        (preimage_mono (s := Ico a₁ a₂) Ico_subset_Icc_self)
  have hB :=
    (measurePreserving_snd_bivariateStdGaussian hρ).quasiMeasurePreserving.tendsto_ae.eventually <|
      Measure.ae_eq_preimage_Ioc (μ := gaussianReal 0 1) (preimage_mono Ioo_subset_Ico_self)
        (preimage_mono (s := Ico b₁ b₂) Ico_subset_Icc_self)
  have hprod : ((Real.toEReal ⁻¹' Ico a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Ico b₁ b₂))
      =ᵐ[bivariateStdGaussian ρ] ((Real.toEReal ⁻¹' Ioc a₁ a₂) ×ˢ (Real.toEReal ⁻¹' Ioc b₁ b₂)) :=
    (hA.and hB).mono fun _ ⟨hpA, hpB⟩ ↦ and_congr hpA hpB
  rw [measureReal_congr hprod, measureReal_preimage_Ioc_prod_bivariateStdGaussian ρ ha hb]

/-! ### 4. Tallis and Plackett First- and Second-Order Calculus -/

private lemma integrable_condIntegrand (ρ v : ℝ) :
    Integrable (fun t : ℝ ↦
      gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((v - ρ * t) / Real.sqrt (1 - ρ ^ 2))) := by
  refine (integrable_gaussianPDFReal 0 1).mono' (((measurable_gaussianPDFReal 0 1).mul
      ((monotone_cdf _).measurable.comp (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 t) (cdf_nonneg _ _))]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) (cdf_le_one _ _)

/-- First partial derivative of `bivariateStdGaussianCdf` with respect to `u` (`ρ ∈ (-1, 1)`). -/
theorem hasDerivAt_bivariateStdGaussianCdf_left {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun x ↦ bivariateStdGaussianCdf ρ x v)
      (gaussianPDFReal 0 1 u * cdf (gaussianReal 0 1) ((v - ρ * u) / Real.sqrt (1 - ρ ^ 2)))
      u := by
  let g : ℝ → ℝ := fun t ↦
    gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((v - ρ * t) / Real.sqrt (1 - ρ ^ 2))
  have hg_cont : Continuous g := (contDiff_gaussianPDFReal 0 1 (n := 1)).continuous.mul
    ((contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous.comp (by fun_prop))
  have hg_int : Integrable g volume := integrable_condIntegrand ρ v
  have hfun : (fun x : ℝ ↦ bivariateStdGaussianCdf ρ x v) =
      fun x ↦ (∫ t in Iic 0, g t) + ∫ t in (0 : ℝ)..x, g t := funext fun x ↦ by
    rw [bivariateStdGaussianCdf_eq_integral hρ x v,
      sub_eq_iff_eq_add'.mp (intervalIntegral.integral_Iic_sub_Iic hg_int.integrableOn
        hg_int.integrableOn)]
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
    hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add _

/-- First partial derivative of `bivariateStdGaussianCdf` with respect to `v` (`ρ ∈ (-1, 1)`). -/
theorem hasDerivAt_bivariateStdGaussianCdf_right {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun y ↦ bivariateStdGaussianCdf ρ u y)
      (gaussianPDFReal 0 1 v * cdf (gaussianReal 0 1) ((u - ρ * v) / Real.sqrt (1 - ρ ^ 2)))
      v := by
  simp_rw [bivariateStdGaussianCdf_comm (Ioo_subset_Icc_self hρ) u]
  exact hasDerivAt_bivariateStdGaussianCdf_left hρ v u

private lemma hasDerivAt_condArg_corr {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (t v : ℝ) :
    HasDerivAt (fun s ↦ (v - s * t) / Real.sqrt (1 - s ^ 2))
      ((r * v - t) / (Real.sqrt (1 - r ^ 2)) ^ 3) r := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hr
  have hσ : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ((((hasDerivAt_id' r).mul_const t).const_sub v).div
    ((hpow.const_sub 1).sqrt hpos.ne') hσ.ne').congr_deriv ?_
  field_simp [hσ.ne']; rw [Real.sq_sqrt hpos.le]; ring

private lemma hasDerivAt_condIntegrand_corr {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (t v : ℝ) :
    HasDerivAt (fun s ↦
        gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((v - s * t) / Real.sqrt (1 - s ^ 2)))
      (gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 ((v - r * t) / Real.sqrt (1 - r ^ 2)) *
        ((r * v - t) / (Real.sqrt (1 - r ^ 2)) ^ 3)) r :=
  (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r
    (hasDerivAt_condArg_corr hr t v)).const_mul (gaussianPDFReal 0 1 t)).congr_deriv (by ring)

private lemma hasDerivAt_bivariateStdGaussianPDFReal_left {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (t v : ℝ) : HasDerivAt (fun x ↦ bivariateStdGaussianPDFReal r x v)
      (bivariateStdGaussianPDFReal r t v * ((r * v - t) / (1 - r ^ 2))) t := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hr
  rw [show (fun x : ℝ ↦ bivariateStdGaussianPDFReal r x v) =
      fun x ↦ (2 * Real.pi * Real.sqrt (1 - r ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * r * x * v + v ^ 2) / (2 * (1 - r ^ 2))) from
    funext fun x ↦ bivariateStdGaussianPDFReal_of_mem_Ioo hr x v,
    bivariateStdGaussianPDFReal_of_mem_Ioo hr t v]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hp := (hpow.fun_sub (((hasDerivAt_id' t).const_mul (2 * r)).mul_const v)).add_const (v ^ 2)
  refine (((hp.fun_neg.div_const (2 * (1 - r ^ 2))).exp).const_mul
    (2 * Real.pi * Real.sqrt (1 - r ^ 2))⁻¹).congr_deriv ?_
  field_simp [hpos.ne']; ring

private lemma tendsto_bivariateStdGaussianPDFReal_atBot {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (v : ℝ) : Tendsto (fun t ↦ bivariateStdGaussianPDFReal r t v) atBot (𝓝 0) := by
  have hpdf_bot : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) :=
    (tendsto_gaussianPDFReal_cocompact 0 1).mono_left atBot_le_cocompact
  have hlim := hpdf_bot.mul_const ((Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt (1 - r ^ 2))
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun t ↦ bivariateStdGaussianPDFReal_nonneg r t v) fun t ↦ ?_
  rw [bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal hr t v, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      ((gaussianPDFReal_le 0 1 _).trans_eq (by simp only [NNReal.coe_one, mul_one]))
      (Real.sqrt_nonneg _))
    (gaussianPDFReal_nonneg 0 1 t)

/-- **Plackett's identity** (1954): for `ρ ∈ (-1, 1)`, `∂/∂ρ Φ₂(ρ, u, v) = φ₂(ρ, u, v)`. -/
theorem hasDerivAt_bivariateStdGaussianCdf_corr {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) :
    HasDerivAt (fun r ↦ bivariateStdGaussianCdf r u v) (bivariateStdGaussianPDFReal ρ u v) ρ := by
  have habs : |ρ| < 1 := abs_lt.mpr ⟨hρ.1, hρ.2⟩
  let m : ℝ := (1 + |ρ|) / 2
  have hm_lt : m < 1 := by change (1 + |ρ|) / 2 < 1; linarith
  have hc_pos : 0 < 1 - m ^ 2 := by
    have hm0 : 0 ≤ m := by change 0 ≤ (1 + |ρ|) / 2; positivity
    nlinarith
  have hK : ∀ r ∈ Icc (-m) m, |r| ≤ m ∧ 1 - m ^ 2 ≤ 1 - r ^ 2 ∧ r ∈ Ioo (-1 : ℝ) 1 :=
    fun r hr ↦ ⟨abs_le.mpr hr, by nlinarith [hr.1, hr.2], by linarith [hr.1], by linarith [hr.2]⟩
  let F : ℝ → ℝ → ℝ := fun r t ↦
    gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((v - r * t) / Real.sqrt (1 - r ^ 2))
  let F' : ℝ → ℝ → ℝ := fun r t ↦
    gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 ((v - r * t) / Real.sqrt (1 - r ^ 2)) *
      ((r * v - t) / (Real.sqrt (1 - r ^ 2)) ^ 3)
  let C₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt (1 - m ^ 2)) ^ 3
  let bound : ℝ → ℝ := fun t ↦ C₀ * (|v| * gaussianPDFReal 0 1 t + |t| * gaussianPDFReal 0 1 t)
  have habs_int : Integrable (fun t : ℝ ↦ |t| * gaussianPDFReal 0 1 t) volume :=
    ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).mp
      (((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable
        le_rfl).norm)).congr (Eventually.of_forall fun t ↦ by simp [mul_comm])
  have hnhds : Icc (-m) m ∈ 𝓝 ρ := Icc_mem_nhds
    (by change -((1 + |ρ|) / 2) < ρ; linarith [neg_le_abs ρ])
    (by change ρ < (1 + |ρ|) / 2; linarith [le_abs_self ρ])
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iic u))
    (F := F) (F' := F') (bound := bound) hnhds
    (Eventually.of_forall fun r ↦ (integrable_condIntegrand r v).integrableOn.aestronglyMeasurable)
    (integrable_condIntegrand ρ v).integrableOn
    (((measurable_gaussianPDFReal 0 1).mul
      ((measurable_gaussianPDFReal 0 1).comp (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun t r hr ↦ by
      obtain ⟨hr_abs, hr_c, -⟩ := hK r hr
      have hlin : |r * v - t| ≤ |v| + |t| :=
        (abs_sub _ _).trans <| by rw [abs_mul]; nlinarith [abs_nonneg v, hm_lt]
      have hden_le : (Real.sqrt (1 - m ^ 2)) ^ 3 ≤ (Real.sqrt (1 - r ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hr_c) 3
      rw [Real.norm_eq_abs]; dsimp only [F', bound, C₀]
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
        abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
      have hpdf_le : gaussianPDFReal 0 1 ((v - r * t) / Real.sqrt (1 - r ^ 2)) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ := by
        simpa only [NNReal.coe_one, mul_one] using gaussianPDFReal_le 0 1 _
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hpdf_le (gaussianPDFReal_nonneg 0 1 t))
          (div_le_div₀ (add_nonneg (abs_nonneg v) (abs_nonneg t)) hlin
            (pow_pos (Real.sqrt_pos.mpr hc_pos) 3) hden_le)
          (div_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3))
          (mul_nonneg (gaussianPDFReal_nonneg 0 1 t)
            (inv_nonneg.mpr (Real.sqrt_nonneg _)))).trans_eq (by ring))
    ((((integrable_gaussianPDFReal 0 1).const_mul |v|).add habs_int).const_mul C₀).integrableOn
    (ae_of_all _ fun t r hr ↦ hasDerivAt_condIntegrand_corr (hK r hr).2.2 t v)
  have hcongr : F' ρ = fun t ↦ bivariateStdGaussianPDFReal ρ t v * ((ρ * v - t) / (1 - ρ ^ 2)) :=
    funext fun t ↦ by
      have hpos := one_sub_sq_pos_of_mem_Ioo hρ
      have hσ : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hpos
      dsimp only [F']; rw [bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal hρ t v]
      field_simp [hσ.ne', hpos.ne']; rw [Real.sq_sqrt hpos.le]
  rw [← show ∫ t in Iic u, F' ρ t = bivariateStdGaussianPDFReal ρ u v by
    rw [hcongr, MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hasDerivAt_bivariateStdGaussianPDFReal_left hρ t v) (hcongr ▸ hparam.1)
      (tendsto_bivariateStdGaussianPDFReal_atBot hρ v), sub_zero]]
  exact hparam.2.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun r hr ↦
    bivariateStdGaussianCdf_eq_integral hr u v)

/-- Strict monotonicity of `ρ ↦ bivariateStdGaussianCdf ρ u v` on `(-1, 1)`. -/
theorem strictMonoOn_bivariateStdGaussianCdf_corr (u v : ℝ) :
    StrictMonoOn (fun r ↦ bivariateStdGaussianCdf r u v) (Set.Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
    (fun r hr ↦ (hasDerivAt_bivariateStdGaussianCdf_corr hr u v).continuousAt.continuousWithinAt)
    fun r hr ↦ ?_
  rw [interior_Ioo] at hr; rw [(hasDerivAt_bivariateStdGaussianCdf_corr hr u v).deriv]
  exact bivariateStdGaussianPDFReal_pos hr u v

private lemma tendsto_bivariateStdGaussianCdf_corr_of_mem_Icc {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc (-1 : ℝ) 1) (u v : ℝ) :
    Tendsto (fun r ↦ bivariateStdGaussianCdf r u v) (𝓝 r₀)
      (𝓝 (bivariateStdGaussianCdf r₀ u v)) := by
  let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let g : ℝ → ℝ × ℝ → ℝ := fun r p ↦ r * p.1 + Real.sqrt (1 - r ^ 2) * p.2
  have hg_meas : ∀ r : ℝ, Measurable (g r) := fun r ↦ by dsimp only [g]; fun_prop
  let ind : ℝ → ℝ × ℝ → ℝ := fun r p ↦
    {q : ℝ × ℝ | q.1 ≤ u ∧ g r q ≤ v}.indicator (1 : (ℝ × ℝ) → ℝ) p
  have hind_eq : ∀ r : ℝ, bivariateStdGaussianCdf r u v = ∫ p, ind r p ∂μ₂ := fun r ↦ by
    rw [bivariateStdGaussianCdf_def, jointCdf_def, bivariateStdGaussian_def,
      measureReal_map_apply' _ (measurable_fst.prodMk (hg_meas r))
        (measurableSet_Iic.prod measurableSet_Iic)]
    dsimp only [ind]
    rw [integral_indicator_one (show MeasurableSet {q : ℝ × ℝ | q.1 ≤ u ∧ g r q ≤ v} from
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (hg_meas r) measurable_const))]; rfl
  simp_rw [hind_eq]
  have hae : ∀ᵐ p ∂μ₂, g r₀ p ≠ v := by
    have hs := map_snd_bivariateStdGaussian hr₀
    rw [bivariateStdGaussian_def,
      Measure.map_map measurable_snd (measurable_fst.prodMk (hg_meas r₀))] at hs
    change μ₂.map (g r₀) = gaussianReal 0 1 at hs
    have hv : (gaussianReal 0 1) {v} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
    rw [← hs, Measure.map_apply (hg_meas r₀) (measurableSet_singleton v)] at hv
    rwa [ae_iff, show {p : ℝ × ℝ | ¬ g r₀ p ≠ v} = g r₀ ⁻¹' {v} by ext p; simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun r ↦ (measurable_const.indicator
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (hg_meas r) measurable_const))).aestronglyMeasurable)
    (Eventually.of_forall fun r ↦ ae_of_all _ fun p ↦ by
      simp only [ind, indicator_apply, mem_ofPred_eq, Pi.one_apply]; split_ifs <;> norm_num)
    (integrable_const 1) ?_
  filter_upwards [hae] with p hp
  have hcont : ContinuousAt (fun r ↦ g r p) r₀ := by dsimp only [g]; fun_prop
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact tendsto_const_nhds.congr' ((hcont.eventually (gt_mem_nhds hlt)).mono fun r hr ↦ by
      simp only [ind, indicator_apply, mem_ofPred_eq, hlt.le, hr.le, and_true])
  · exact tendsto_const_nhds.congr' ((hcont.eventually (lt_mem_nhds hgt)).mono fun r hr ↦ by
      simp only [ind, indicator_apply, mem_ofPred_eq, not_le.mpr hgt, not_le.mpr hr,
        and_false, ite_false])

theorem continuousOn_bivariateStdGaussianCdf_corr (u v : ℝ) :
    ContinuousOn (fun r ↦ bivariateStdGaussianCdf r u v) (Set.Icc (-1 : ℝ) 1) := fun _ hr ↦
  ContinuousAt.continuousWithinAt (tendsto_bivariateStdGaussianCdf_corr_of_mem_Icc hr u v)

/-- Comonotonic upper-boundary limit `bivariateStdGaussianCdf r u v → min (Φ(u)) (Φ(v))`. -/
theorem tendsto_bivariateStdGaussianCdf_nhdsLT_one (u v : ℝ) :
    Tendsto (fun r ↦ bivariateStdGaussianCdf r u v) (𝓝[<] 1)
      (𝓝 (min (cdf (gaussianReal 0 1) u) (cdf (gaussianReal 0 1) v))) :=
  bivariateStdGaussianCdf_one u v ▸ tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_bivariateStdGaussianCdf_corr_of_mem_Icc ⟨by norm_num, le_rfl⟩ u v)

/-- Countermonotonic lower-boundary limit `r → (-1)⁺`. -/
theorem tendsto_bivariateStdGaussianCdf_nhdsGT_neg_one (u v : ℝ) :
    Tendsto (fun r ↦ bivariateStdGaussianCdf r u v) (𝓝[>] (-1))
      (𝓝 (max 0 (cdf (gaussianReal 0 1) u + cdf (gaussianReal 0 1) v - 1))) :=
  bivariateStdGaussianCdf_neg_one u v ▸ tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_bivariateStdGaussianCdf_corr_of_mem_Icc ⟨le_rfl, by norm_num⟩ u v)

/-- Correlation derivative of `bivariateStdGaussianPDFReal` for `ρ ∈ (-1, 1)`. -/
theorem hasDerivAt_bivariateStdGaussianPDFReal_corr {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun r ↦ bivariateStdGaussianPDFReal r u v)
      ((bivariateStdGaussianPDFReal ρ u v / (1 - ρ ^ 2) ^ 2) *
        ((1 - ρ ^ 2) * (ρ + u * v) - ρ * (u ^ 2 - 2 * ρ * u * v + v ^ 2))) ρ := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hρ
  have hσ : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hpos
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  have hquad : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * ρ) ρ :=
    (hpow.const_sub 1).congr_deriv (by ring)
  have hpref : HasDerivAt (fun r : ℝ ↦ (2 * Real.pi * Real.sqrt (1 - r ^ 2))⁻¹)
      ((2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ * (ρ / (1 - ρ ^ 2))) ρ := by
    refine (((hquad.sqrt hpos.ne').const_mul (2 * Real.pi)).inv (by positivity)).congr_deriv ?_
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi, hσ.ne', hpos.ne']; rw [Real.sq_sqrt hpos.le]
  have hp := ((((hasDerivAt_id' ρ).const_mul 2).mul_const u).mul_const v).const_sub (u ^ 2)
    |>.add_const (v ^ 2)
  have hexp_arg : HasDerivAt
      (fun r : ℝ ↦ -(u ^ 2 - 2 * r * u * v + v ^ 2) / (2 * (1 - r ^ 2)))
      (((1 - ρ ^ 2) * (u * v) - ρ * (u ^ 2 - 2 * ρ * u * v + v ^ 2)) / (1 - ρ ^ 2) ^ 2) ρ :=
    (hp.fun_neg.div (hquad.const_mul 2) (by positivity)).congr_deriv (by field_simp [hpos.ne'])
  refine ((hpref.mul hexp_arg.exp).congr_deriv ?_).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun r hr ↦
      bivariateStdGaussianPDFReal_of_mem_Ioo hr u v)
  rw [bivariateStdGaussianPDFReal_of_mem_Ioo hρ u v]; field_simp [hpos.ne']; ring

/-- Second pure correlation derivative `∂²Φ₂/∂ρ²` of `bivariateStdGaussianCdf` (`ρ ∈ (-1, 1)`). -/
theorem hasDerivAt_deriv_bivariateStdGaussianCdf_corr {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun r ↦ deriv (fun s ↦ bivariateStdGaussianCdf s u v) r)
      ((bivariateStdGaussianPDFReal ρ u v / (1 - ρ ^ 2) ^ 2) *
        ((1 - ρ ^ 2) * (ρ + u * v) - ρ * (u ^ 2 - 2 * ρ * u * v + v ^ 2))) ρ :=
  (hasDerivAt_bivariateStdGaussianPDFReal_corr hρ u v).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun _ hr ↦
      (hasDerivAt_bivariateStdGaussianCdf_corr hr u v).deriv)

/-- Second pure threshold derivative `∂²Φ₂/∂u²` of `bivariateStdGaussianCdf` (`ρ ∈ (-1, 1)`). -/
theorem hasDerivAt_deriv_bivariateStdGaussianCdf_left {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun x ↦ deriv (fun t ↦ bivariateStdGaussianCdf ρ t v) x)
      ((-u * gaussianPDFReal 0 1 u) *
          cdf (gaussianReal 0 1) ((v - ρ * u) / Real.sqrt (1 - ρ ^ 2)) -
        (ρ / Real.sqrt (1 - ρ ^ 2)) * gaussianPDFReal 0 1 u *
          gaussianPDFReal 0 1 ((v - ρ * u) / Real.sqrt (1 - ρ ^ 2))) u := by
  rw [show (fun x : ℝ ↦ deriv (fun t ↦ bivariateStdGaussianCdf ρ t v) x) =
      fun x ↦ gaussianPDFReal 0 1 x *
        cdf (gaussianReal 0 1) ((v - ρ * x) / Real.sqrt (1 - ρ ^ 2)) from
    funext fun x ↦ (hasDerivAt_bivariateStdGaussianCdf_left hρ x v).deriv]
  have h1 : HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
    simpa using hasDerivAt_gaussianPDFReal 0 1 u
  have hlin := (((hasDerivAt_id' u).const_mul ρ).const_sub v).div_const (Real.sqrt (1 - ρ ^ 2))
  exact (h1.mul ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp u hlin)).congr_deriv
    (by dsimp only [Function.comp_apply]; ring)

theorem hasDerivAt_deriv_bivariateStdGaussianCdf_right {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : ℝ) : HasDerivAt (fun y ↦ deriv (fun s ↦ bivariateStdGaussianCdf ρ u s) y)
      ((-v * gaussianPDFReal 0 1 v) *
          cdf (gaussianReal 0 1) ((u - ρ * v) / Real.sqrt (1 - ρ ^ 2)) -
        (ρ / Real.sqrt (1 - ρ ^ 2)) * gaussianPDFReal 0 1 v *
          gaussianPDFReal 0 1 ((u - ρ * v) / Real.sqrt (1 - ρ ^ 2))) v := by
  simp_rw [bivariateStdGaussianCdf_comm (Ioo_subset_Icc_self hρ) u]
  exact hasDerivAt_deriv_bivariateStdGaussianCdf_left hρ v u

/-- Mixed threshold-correlation derivative `∂²Φ₂/∂ρ∂u` of `bivariateStdGaussianCdf`. -/
theorem hasDerivAt_deriv_bivariateStdGaussianCdf_left_corr {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun x ↦ bivariateStdGaussianCdf r x v) u)
      (gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 ((v - ρ * u) / Real.sqrt (1 - ρ ^ 2)) *
        ((ρ * v - u) / (Real.sqrt (1 - ρ ^ 2)) ^ 3)) ρ :=
  (hasDerivAt_condIntegrand_corr hρ u v).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hρ.1 hρ.2) fun _ hr ↦
      (hasDerivAt_bivariateStdGaussianCdf_left hr u v).deriv)

theorem hasDerivAt_deriv_bivariateStdGaussianCdf_right_corr {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun y ↦ bivariateStdGaussianCdf r u y) v)
      (gaussianPDFReal 0 1 v * gaussianPDFReal 0 1 ((u - ρ * v) / Real.sqrt (1 - ρ ^ 2)) *
        ((ρ * u - v) / (Real.sqrt (1 - ρ ^ 2)) ^ 3)) ρ := by
  refine (hasDerivAt_deriv_bivariateStdGaussianCdf_left_corr hρ v u).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
  congr 1; ext y; exact bivariateStdGaussianCdf_comm (Ioo_subset_Icc_self hr) u y

/-- Mixed spatial derivative `∂²Φ₂/∂v∂u = φ₂(ρ, u, v)` of `bivariateStdGaussianCdf`. -/
theorem hasDerivAt_deriv_bivariateStdGaussianCdf_left_right {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun x ↦ bivariateStdGaussianCdf ρ x y) u)
      (bivariateStdGaussianPDFReal ρ u v) v := by
  rw [show (fun y : ℝ ↦ deriv (fun x ↦ bivariateStdGaussianCdf ρ x y) u) =
      fun y ↦ gaussianPDFReal 0 1 u *
        cdf (gaussianReal 0 1) ((y - ρ * u) / Real.sqrt (1 - ρ ^ 2)) from
    funext fun y ↦ (hasDerivAt_bivariateStdGaussianCdf_left hρ u y).deriv,
    bivariateStdGaussianPDFReal_eq_mul_gaussianPDFReal hρ u v]
  have hlin := ((hasDerivAt_id' v).sub_const (ρ * u)).div_const (Real.sqrt (1 - ρ ^ 2))
  exact (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp v hlin).const_mul
    (gaussianPDFReal 0 1 u)).congr_deriv (by ring)

/-- Joint `C²` smoothness of `(ρ, u, v) ↦ bivariateStdGaussianCdf ρ u v` on `(-1, 1) × ℝ × ℝ`. -/
theorem contDiffOn_bivariateStdGaussianCdf :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ bivariateStdGaussianCdf q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | q.1 ∈ Set.Ioo (-1 : ℝ) 1} := by
  let U : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1 : ℝ) 1}
  let f : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun q θ ↦
    (2 * Real.pi * Real.sqrt (1 - (q.1 * θ) ^ 2))⁻¹ *
      Real.exp (-(q.2.1 ^ 2 - 2 * (q.1 * θ) * q.2.1 * q.2.2 + q.2.2 ^ 2) /
        (2 * (1 - (q.1 * θ) ^ 2)))
  have hpos_prod : ∀ p ∈ U ×ˢ Icc (0 : ℝ) 1, 0 < 1 - (p.1.1 * p.2) ^ 2 := by
    rintro ⟨q, θ⟩ ⟨hq, hθ⟩
    have h1 : 0 < 1 - q.1 ^ 2 := one_sub_sq_pos_of_mem_Ioo hq
    have h2 : 0 ≤ q.1 ^ 2 * (1 - θ ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith [hθ.1, hθ.2])
    linarith [show 1 - (q.1 * θ) ^ 2 = (1 - q.1 ^ 2) + q.1 ^ 2 * (1 - θ ^ 2) by ring]
  have hf_smooth : ContDiffOn ℝ 2 f.uncurry (U ×ˢ Icc (0 : ℝ) 1) := fun p hp ↦ by
    have h1 : 0 < 1 - (p.1.1 * p.2) ^ 2 := hpos_prod p hp
    refine ContDiffAt.contDiffWithinAt ?_; dsimp only [Function.uncurry, f]
    fun_prop (disch := positivity)
  have hint_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ ∫ θ in Ioc (0 : ℝ) 1, f q θ) U :=
    hf_smooth.parametric_integral (isOpen_Ioo.preimage continuous_fst) isCompact_Icc
      Ioc_subset_Icc_self (by simp)
  have hbase : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ cdf (gaussianReal 0 1) q.2.1 * cdf (gaussianReal 0 1) q.2.2) :=
    ((contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).comp (contDiff_fst.comp contDiff_snd)).mul
      ((contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).comp (contDiff_snd.comp contDiff_snd))
  refine (hbase.contDiffOn.add (contDiff_fst.contDiffOn.mul hint_smooth)).congr fun q hq ↦ ?_
  have hcongr : ∫ θ in Ioc (0 : ℝ) 1, f q θ =
      ∫ θ in (0 : ℝ)..1, bivariateStdGaussianPDFReal (q.1 * θ) q.2.1 q.2.2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hpos := hpos_prod (q, θ) ⟨hq, Ioc_subset_Icc_self hθ⟩
    exact (bivariateStdGaussianPDFReal_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩ q.2.1 q.2.2).symm
  have huIcc : uIcc 0 q.1 ⊆ Ioo (-1 : ℝ) 1 :=
    Icc_subset_Ioo (lt_min neg_one_lt_zero hq.1) (max_lt zero_lt_one hq.2)
  have hint_eq : q.1 * ∫ θ in Ioc (0 : ℝ) 1, f q θ =
      bivariateStdGaussianCdf q.1 q.2.1 q.2.2 - bivariateStdGaussianCdf 0 q.2.1 q.2.2 := by
    rw [hcongr, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left
      (f := fun s ↦ bivariateStdGaussianPDFReal s q.2.1 q.2.2), mul_zero, mul_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_bivariateStdGaussianCdf_corr (huIcc hs) q.2.1 q.2.2)
        ((ContinuousOn.intervalIntegrable) fun s hs ↦
          (hasDerivAt_bivariateStdGaussianPDFReal_corr (huIcc hs) q.2.1
            q.2.2).continuousAt.continuousWithinAt)]
  change bivariateStdGaussianCdf q.1 q.2.1 q.2.2 =
    cdf (gaussianReal 0 1) q.2.1 * cdf (gaussianReal 0 1) q.2.2 +
      q.1 * ∫ θ in Ioc (0 : ℝ) 1, f q θ
  rw [hint_eq, bivariateStdGaussianCdf_zero]; ring

end ProbabilityTheory
