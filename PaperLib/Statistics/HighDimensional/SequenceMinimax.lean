module

public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import PaperLib.Statistics.HighDimensional.SoftThresholdRisk
public import PaperLib.Statistics.HighDimensional.SparsePacking
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian Sequence-Model Minimax Rates over $\ell_p$ Balls

This module defines the minimax squared-error estimation risk
`ProbabilityTheory.gaussianSeqMinimaxRisk` and its real-valued projection
`ProbabilityTheory.gaussianSeqMinimaxRiskReal` in the $d$-dimensional Gaussian sequence model
$Y \sim \mathcal{N}(\mu^*, \varepsilon^2 I_d)$ over Euclidean $\ell_p$
quasi-balls $B_p(R)$, bridges deterministic measurable estimators to Mathlib's Markov-kernel
minimax risk (`ProbabilityTheory.minimaxRisk`), computes the exact risk of coordinatewise soft
thresholding, and establishes matching non-asymptotic upper and lower minimax rates for both
hard sparsity ($p = 0$) and weak sparsity ($0 < p \le 1$), together with concrete benchmark and
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.gaussianSeqMinimaxRisk`, `ProbabilityTheory.gaussianSeqMinimaxRiskReal`:
  extended and real-valued minimax squared-error risk over `EuclideanSpace.lpQuasiBall p R` under
  $\mathcal{N}(\mu^*, \varepsilon^2 I_d)$.
- `ProbabilityTheory.minimaxRisk_subtype_le_gaussianSeqMinimaxRisk`: bridge from randomized
  Markov-kernel minimax risk (`ProbabilityTheory.minimaxRisk`) to deterministic measurable
  estimators in `gaussianSeqMinimaxRisk`.
- `ProbabilityTheory.integral_norm_softThreshold_sub_sq_multivariateGaussian`,
  `ProbabilityTheory.gaussianSeqMinimaxRiskReal_le_of_softThreshold_bound`: exact coordinate
  decomposition of soft-thresholding risk under $\mathcal{N}(\mu^*, \varepsilon^2 I_d)$ and
  resulting minimax upper bound.
- `ProbabilityTheory.gaussianSeqMinimaxRiskReal_zero_upper`,
  `ProbabilityTheory.gaussianSeqMinimaxRiskReal_zero_lower`: matching non-asymptotic minimax upper
  and lower rates
  $\asymp \varepsilon^2 s \log(e d / s)$ over the hard-sparsity ball $B_0(s)$ ($1 \le s \le d$).
- `ProbabilityTheory.gaussianSeqMinimaxRiskReal_lp_upper`,
  `ProbabilityTheory.gaussianSeqMinimaxRiskReal_lp_lower`: matching non-asymptotic minimax upper
  and lower rates $\asymp R^2 (\tau^2 \log(e d \tau^p))^{1 - p / 2}$ ($\tau = \varepsilon / R$)
  over weak-sparsity balls $B_p(R)$ ($0 < p \le 1$) in the sparse regime
  $d^{-2 / p} \le \tau^2 \le (1 + \log d)^{-1}$.
- `ProbabilityTheory.softThresholdGaussianRisk_zero_zero`,
  `ProbabilityTheory.softThresholdGaussianRisk_one_zero_lt_one`,
  `ProbabilityTheory.gaussianSeqMinimaxRiskReal_one_zero_one_one_bounds`: nontriviality and
  sharpness benchmark witnesses.

## References

* Reese Pathak, Cong Ma, *On the design-dependent suboptimality of the Lasso*, arXiv:2402.00382
  (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian sequence-model minimax risk and Markov-kernel bridge -/

section MinimaxRiskDefs

/-- Squared-error minimax risk in the $d$-dimensional Gaussian sequence model
$Y \sim \mathcal{N}(\mu^*, \varepsilon^2 I_d)$ over the Euclidean $\ell_p$ quasi-ball
`EuclideanSpace.lpQuasiBall p R`, over all measurable deterministic estimators
$\hat{\mu} : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def gaussianSeqMinimaxRisk (d : ℕ) (p R ε : ℝ) : ℝ≥0∞ :=
  ⨅ (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (_ : Measurable μHat),
    ⨆ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      ∫⁻ y, ENNReal.ofReal (‖μHat y - μStar‖ ^ 2)
        ∂multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `ProbabilityTheory.gaussianSeqMinimaxRisk`. -/
lemma gaussianSeqMinimaxRisk_def (d : ℕ) (p R ε : ℝ) :
    gaussianSeqMinimaxRisk d p R ε =
      ⨅ (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (_ : Measurable μHat),
        ⨆ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
          ∫⁻ y, ENNReal.ofReal (‖μHat y - μStar‖ ^ 2)
            ∂multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Real-valued minimax risk `(gaussianSeqMinimaxRisk d p R ε).toReal` in the Gaussian sequence
model. -/
noncomputable def gaussianSeqMinimaxRiskReal (d : ℕ) (p R ε : ℝ) : ℝ :=
  (gaussianSeqMinimaxRisk d p R ε).toReal

/-- Definitional unfolding of `ProbabilityTheory.gaussianSeqMinimaxRiskReal`. -/
lemma gaussianSeqMinimaxRiskReal_def (d : ℕ) (p R ε : ℝ) :
    gaussianSeqMinimaxRiskReal d p R ε = (gaussianSeqMinimaxRisk d p R ε).toReal := rfl

/-- `ProbabilityTheory.gaussianSeqMinimaxRiskReal` is nonnegative everywhere. -/
@[simp]
lemma gaussianSeqMinimaxRiskReal_nonneg (d : ℕ) (p R ε : ℝ) :
    0 ≤ gaussianSeqMinimaxRiskReal d p R ε :=
  ENNReal.toReal_nonneg

/-- Upper bound on `gaussianSeqMinimaxRisk` from any measurable estimator `μHat`. -/
theorem gaussianSeqMinimaxRisk_le_iSup (d : ℕ) (p R ε : ℝ)
    (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hμHat : Measurable μHat) :
    gaussianSeqMinimaxRisk d p R ε ≤
      ⨆ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
        ∫⁻ y, ENNReal.ofReal (‖μHat y - μStar‖ ^ 2)
          ∂multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  iInf₂_le μHat hμHat

/-- Finite-integrability upper bound on `gaussianSeqMinimaxRisk` and
`gaussianSeqMinimaxRiskReal` from a measurable estimator `μHat` with uniform real risk bound `B`. -/
theorem gaussianSeqMinimaxRiskReal_le_of_integrable {d : ℕ} {p R ε B : ℝ} (hB : 0 ≤ B)
    (μHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hμHat : Measurable μHat)
    (hint : ∀ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      Integrable (fun y ↦ ‖μHat y - μStar‖ ^ 2)
        (multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))))
    (hbound : ∀ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      (∫ y, ‖μHat y - μStar‖ ^ 2
        ∂multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤ B) :
    gaussianSeqMinimaxRisk d p R ε < ⊤ ∧ gaussianSeqMinimaxRiskReal d p R ε ≤ B := by
  have hsup_le :
      (⨆ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
        ∫⁻ y, ENNReal.ofReal (‖μHat y - μStar‖ ^ 2)
          ∂multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
        ENNReal.ofReal B := by
    refine iSup₂_le fun μStar hμStar ↦ ?_
    have heq := ofReal_integral_eq_lintegral_ofReal (hint μStar hμStar)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← heq]
    exact ENNReal.ofReal_le_ofReal (hbound μStar hμStar)
  have hrisk_le : gaussianSeqMinimaxRisk d p R ε ≤ ENNReal.ofReal B :=
    (gaussianSeqMinimaxRisk_le_iSup d p R ε μHat hμHat).trans hsup_le
  refine ⟨hrisk_le.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [gaussianSeqMinimaxRiskReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrisk_le).trans_eq (ENNReal.toReal_ofReal hB)

/-- Every deterministic measurable estimator on a subtype `Θ` of `EuclideanSpace ℝ (Fin d)`
contained in `lpQuasiBall p R` is a Markov kernel, so the Markov-kernel minimax risk over `Θ` is
bounded above by `gaussianSeqMinimaxRisk d p R ε`. -/
theorem minimaxRisk_subtype_le_gaussianSeqMinimaxRisk {d : ℕ} {p R ε : ℝ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (hΘ : Θ ⊆ EuclideanSpace.lpQuasiBall (ι := Fin d) p R) :
    let seqKernel : Kernel Θ (EuclideanSpace ℝ (Fin d)) :=
      ⟨fun θ ↦ multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)),
        measurable_multivariateGaussian.comp (measurable_subtypeVal.prodMk measurable_const)⟩
    let sqLoss : Θ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun θ y ↦ ENNReal.ofReal (‖y - θ.val‖ ^ 2)
    minimaxRisk sqLoss seqKernel ≤ gaussianSeqMinimaxRisk d p R ε := by
  intro seqKernel sqLoss
  rw [gaussianSeqMinimaxRisk_def]
  refine le_iInf₂ fun μHat hμHat ↦ ?_
  have hmk : minimaxRisk sqLoss seqKernel ≤
      ⨆ θ : Θ, estimatorRisk sqLoss seqKernel (Kernel.deterministic μHat hμHat) θ :=
    minimaxRisk_le_iSup_estimatorRisk sqLoss seqKernel (Kernel.deterministic μHat hμHat)
  refine hmk.trans (iSup_le fun θ ↦ ?_)
  have hest : estimatorRisk sqLoss seqKernel (Kernel.deterministic μHat hμHat) θ =
      ∫⁻ y, ENNReal.ofReal (‖μHat y - θ.val‖ ^ 2)
        ∂multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [estimatorRisk_def, Kernel.lintegral_comp _ _ _ (by dsimp only [sqLoss]; fun_prop)]
    have hdir : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ y, sqLoss θ y ∂(Kernel.deterministic μHat hμHat x) =
          ENNReal.ofReal (‖μHat x - θ.val‖ ^ 2) := fun x ↦ by
      rw [Kernel.deterministic_apply, lintegral_dirac' _ (by dsimp only [sqLoss]; fun_prop)]
    simp_rw [hdir]
    rfl
  rw [hest]
  exact le_iSup₂ (f := fun μStar (_ : μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R) ↦
      ∫⁻ y, ENNReal.ofReal (‖μHat y - μStar‖ ^ 2)
        ∂multivariateGaussian μStar (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
    θ.val (hΘ θ.property)

/-- Lifting an extended lower bound `ENNReal.ofReal B ≤ minimaxRisk sqLoss seqKernel` on a subset
`Θ ⊆ lpQuasiBall p R` directly to `B ≤ gaussianSeqMinimaxRiskReal d p R ε` whenever
`gaussianSeqMinimaxRisk d p R ε < ⊤`. -/
theorem le_gaussianSeqMinimaxRiskReal_of_minimaxRisk {d : ℕ} {p R ε B : ℝ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (hΘ : Θ ⊆ EuclideanSpace.lpQuasiBall (ι := Fin d) p R)
    (hfin : gaussianSeqMinimaxRisk d p R ε < ⊤)
    (hlb : ENNReal.ofReal B ≤
      minimaxRisk (fun (θ : Θ) y ↦ ENNReal.ofReal (‖y - θ.val‖ ^ 2))
        ⟨fun θ ↦ multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)),
          measurable_multivariateGaussian.comp (measurable_subtypeVal.prodMk measurable_const)⟩) :
    B ≤ gaussianSeqMinimaxRiskReal d p R ε := by
  have hle : ENNReal.ofReal B ≤ gaussianSeqMinimaxRisk d p R ε :=
    hlb.trans (minimaxRisk_subtype_le_gaussianSeqMinimaxRisk Θ hΘ)
  rcases le_total B 0 with hB0 | hB0
  · exact hB0.trans (gaussianSeqMinimaxRiskReal_nonneg d p R ε)
  · rw [gaussianSeqMinimaxRiskReal_def, ← ENNReal.toReal_ofReal hB0]
    exact ENNReal.toReal_mono hfin.ne hle

end MinimaxRiskDefs

/-! ### 2. Multivariate soft-thresholding risk decomposition -/

section MultivariateSoftThresholdRisk

/-- Marginal law of coordinate `i` under `multivariateGaussian μ (ε ^ 2 • 1)` for `0 ≤ ε`. -/
private lemma map_eval_multivariateGaussian_sq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {ε : ℝ} (i : ι) :
    (multivariateGaussian μ (ε ^ 2 • (1 : Matrix ι ι ℝ))).map (fun y ↦ y i) =
      gaussianReal (μ i) (NNReal.mk (ε ^ 2) (sq_nonneg ε)) := by
  have hS : (ε ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg ε)
  have hmp := measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := i)
  have hvar : ((ε ^ 2 • (1 : Matrix ι ι ℝ)) i i).toNNReal = NNReal.mk (ε ^ 2) (sq_nonneg ε) := by
    apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (sq_nonneg ε)]
  simpa only [hvar] using hmp.map_eq

private lemma integrable_coord_softThreshold_sub_sq {d : ℕ} (η : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (i : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (Real.softThreshold η (y i) - μ i) ^ 2)
      (multivariateGaussian μ (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hmap := map_eval_multivariateGaussian_sq_smul_one μ (ε := ε) i
  have hg : Integrable (fun u : ℝ ↦ (Real.softThreshold η u - μ i) ^ 2)
      ((multivariateGaussian μ (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun y ↦ y i)) :=
    hmap.symm ▸ integrable_sq_softThreshold_sub_gaussianReal η (μ i) (μ i)
      (NNReal.mk (ε ^ 2) (sq_nonneg ε))
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hg

/-- Squared-error integrability of `EuclideanSpace.softThreshold η y - μ` under
`multivariateGaussian μ (ε ^ 2 • 1)`. -/
theorem integrable_norm_softThreshold_sub_sq_multivariateGaussian {d : ℕ} (η : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖EuclideanSpace.softThreshold η y - μ‖ ^ 2)
      (multivariateGaussian μ (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hsum : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖EuclideanSpace.softThreshold η y - μ‖ ^ 2) =
      fun y ↦ ∑ i : Fin d, (Real.softThreshold η (y i) - μ i) ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_coord_softThreshold_sub_sq η μ ε i

/-- Exact coordinate decomposition of the multivariate Gaussian soft-thresholding risk: for
`0 < ε`,
`∫ y, ‖EuclideanSpace.softThreshold η y - μ‖ ^ 2 ∂multivariateGaussian μ (ε ^ 2 • 1)` equals
`∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk (η / ε) (μ i / ε)`. -/
theorem integral_norm_softThreshold_sub_sq_multivariateGaussian {d : ℕ} (η : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    (∫ y, ‖EuclideanSpace.softThreshold η y - μ‖ ^ 2
        ∂multivariateGaussian μ (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk (η / ε) (μ i / ε) := by
  set v : ℝ≥0 := NNReal.mk (ε ^ 2) (sq_nonneg ε)
  have hsum : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖EuclideanSpace.softThreshold η y - μ‖ ^ 2) =
      fun y ↦ ∑ i : Fin d, (Real.softThreshold η (y i) - μ i) ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hsum, integral_finsetSum Finset.univ fun i _ ↦
    integrable_coord_softThreshold_sub_sq η μ ε i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap := map_eval_multivariateGaussian_sq_smul_one μ (ε := ε) i
  rw [show (∫ y, (Real.softThreshold η (y i) - μ i) ^ 2
      ∂multivariateGaussian μ (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) =
    ∫ u, (Real.softThreshold η u - μ i) ^ 2 ∂gaussianReal (μ i) v by
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)]]
  have hv_pos : 0 < (v : ℝ) := by change 0 < ε ^ 2; positivity
  have h1 := integral_sq_softThreshold_sub_gaussianReal hv_pos η (μ i)
  have hv_coe : (v : ℝ) = ε ^ 2 := rfl
  rw [hv_coe, Real.sqrt_sq hε.le] at h1
  exact h1

/-- Uniform soft-thresholding upper bound on `gaussianSeqMinimaxRiskReal`: if every
`μStar ∈ lpQuasiBall p R` satisfies
`∑ i, ε ^ 2 * softThresholdGaussianRisk (η / ε) (μStar i / ε) ≤ B`
(with `0 < ε` and `0 ≤ B`), then `gaussianSeqMinimaxRisk d p R ε < ⊤` and
`gaussianSeqMinimaxRiskReal d p R ε ≤ B`. -/
theorem gaussianSeqMinimaxRiskReal_le_of_softThreshold_bound {d : ℕ} {p R ε B : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (η : ℝ)
    (hbound : ∀ μStar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      (∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk (η / ε) (μStar i / ε)) ≤ B) :
    gaussianSeqMinimaxRisk d p R ε < ⊤ ∧ gaussianSeqMinimaxRiskReal d p R ε ≤ B := by
  refine gaussianSeqMinimaxRiskReal_le_of_integrable hB (EuclideanSpace.softThreshold η)
    (EuclideanSpace.continuous_softThreshold η).measurable
    (fun μStar _ ↦ integrable_norm_softThreshold_sub_sq_multivariateGaussian η μStar ε) ?_
  intro μStar hμStar
  rw [integral_norm_softThreshold_sub_sq_multivariateGaussian η μStar hε]
  exact hbound μStar hμStar

end MultivariateSoftThresholdRisk

/-! ### 3. Exponential-logarithmic, packing, and Assouad/Fano reduction helpers -/

section PackingAndKLHelpers

/-- Single-coordinate KL divergence between `multivariateGaussian θ₁ (ε ^ 2 • 1)` and
`multivariateGaussian θ₂ (ε ^ 2 • 1)` for `0 < ε`:
equals `ENNReal.ofReal (‖θ₂ - θ₁‖ ^ 2 / (2 * ε ^ 2))`. -/
lemma klDiv_multivariateGaussian_sq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ₁ θ₂ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    klDiv (multivariateGaussian θ₁ (ε ^ 2 • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian θ₂ (ε ^ 2 • (1 : Matrix ι ι ℝ))) =
      ENNReal.ofReal (‖θ₂ - θ₁‖ ^ 2 / (2 * ε ^ 2)) := by
  have hS : (ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov θ₁ θ₂ hS]
  congr 1
  have hinv : (ε ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (ε ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; by_cases h : i = j
    · subst h; simp [hε.ne']
    · simp [h]
  have hlin : ((ε ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin (θ₂ - θ₁) =
      (ε ^ 2)⁻¹ • (θ₂ - θ₁) := by ext i; simp
  rw [hinv, hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hε.ne']

/-- Embedding of `Fin d → Fin 3` into `EuclideanSpace ℝ (Fin d)` via `0 ↦ 0, 1 ↦ a, 2 ↦ -a`. -/
private noncomputable def ternaryCodeVec {d : ℕ} (a : ℝ) (u : Fin d → Fin 3) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    if u j = 0 then 0 else if u j = 1 then a else -a

private lemma ternaryCodeVec_apply_abs {d : ℕ} (a : ℝ) (u : Fin d → Fin 3) (j : Fin d) :
    |ternaryCodeVec a u j| = if u j = 0 then 0 else |a| := by
  dsimp only [ternaryCodeVec]
  by_cases h0 : u j = 0
  · simp [h0]
  · by_cases h1 : u j = 1 <;> simp [h0, h1]

private lemma ternaryCodeVec_mem_lpQuasiBall_zero {d s : ℕ} (a : ℝ) {u : Fin d → Fin 3}
    (hu : u ∈ sparseVectors d s 2) :
    ternaryCodeVec a u ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s := by
  classical
  rw [EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.lpQuasiNorm_zero_eq_card_filter]
  have hsub : (Finset.univ.filter fun j : Fin d ↦ ternaryCodeVec a u j ≠ 0) ⊆
      Finset.univ.filter fun j : Fin d ↦ u j ≠ 0 := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, fun h0 ↦ hj.2 ?_⟩
    simp [ternaryCodeVec, h0]
  have hcard : (Finset.univ.filter fun j : Fin d ↦ u j ≠ 0).card = s := by
    simpa [hammingNorm] using (mem_sparseVectors.mp hu)
  exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard

private lemma ternaryCodeVec_mem_lpQuasiBall {d s : ℕ} {p R a : ℝ} (hp : 0 < p) (hR : 0 ≤ R)
    (hs : (s : ℝ) * |a| ^ p ≤ R ^ p) {u : Fin d → Fin 3} (hu : u ∈ sparseVectors d s 2) :
    ternaryCodeVec a u ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R := by
  rw [EuclideanSpace.mem_lpQuasiBall_iff_sum_rpow_le hp hR]
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ u j ≠ 0
  have hS_card : S.card = s := by
    simpa [S, hammingNorm] using (mem_sparseVectors.mp hu)
  have hsum : (∑ j : Fin d, |ternaryCodeVec a u j| ^ p) =
      ∑ j ∈ S, |ternaryCodeVec a u j| ^ p := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have h0 : u j = 0 := by simpa [S] using hjS
    simp [ternaryCodeVec_apply_abs, h0, Real.zero_rpow hp.ne']
  rw [hsum]
  calc
    (∑ j ∈ S, |ternaryCodeVec a u j| ^ p)
        = ∑ _j ∈ S, |a| ^ p := Finset.sum_congr rfl fun j hj ↦ by
            have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
            simp [ternaryCodeVec_apply_abs, hne]
    _ = (s : ℝ) * |a| ^ p := by rw [Finset.sum_const, nsmul_eq_mul, hS_card]
    _ ≤ R ^ p := hs

private lemma ternaryCodeVec_norm_sq {d s : ℕ} (a : ℝ) {u : Fin d → Fin 3}
    (hu : u ∈ sparseVectors d s 2) :
    ‖ternaryCodeVec a u‖ ^ 2 = (s : ℝ) * a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ u j ≠ 0
  have hS_card : S.card = s := by
    simpa [S, hammingNorm] using (mem_sparseVectors.mp hu)
  have hsum : (∑ j : Fin d, (ternaryCodeVec a u j) ^ 2) =
      ∑ j ∈ S, (ternaryCodeVec a u j) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have h0 : u j = 0 := by simpa [S] using hjS
    simp [ternaryCodeVec, h0]
  rw [hsum]
  calc
    (∑ j ∈ S, (ternaryCodeVec a u j) ^ 2)
        = ∑ _j ∈ S, a ^ 2 := Finset.sum_congr rfl fun j hj ↦ by
            have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
            rw [← sq_abs, ternaryCodeVec_apply_abs, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
              sq_abs]
    _ = (s : ℝ) * a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hS_card]

private lemma ternaryCodeVec_dist_sq_ge {d : ℕ} (a : ℝ) (u v : Fin d → Fin 3) :
    (hammingDist u v : ℝ) * a ^ 2 ≤ ‖ternaryCodeVec a u - ternaryCodeVec a v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  let D : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ u j ≠ v j
  have hD_card : D.card = hammingDist u v := by simp [D, hammingDist]
  have hcoord : ∀ j ∈ D, a ^ 2 ≤ (ternaryCodeVec a u j - ternaryCodeVec a v j) ^ 2 := by
    intro j hj
    have hne : u j ≠ v j := (Finset.mem_filter.mp hj).2
    have h1 : u j = 0 ∨ u j = 1 ∨ u j = 2 := by omega
    have h2 : v j = 0 ∨ v j = 1 ∨ v j = 2 := by omega
    rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · simp [ternaryCodeVec, ha, hb]
    · simp [ternaryCodeVec, ha, hb]
    · simp [ternaryCodeVec, ha, hb]
    · exact absurd (ha.trans hb.symm) hne
    · simp [ternaryCodeVec, ha, hb]; nlinarith [sq_nonneg a]
    · simp [ternaryCodeVec, ha, hb]
    · simp [ternaryCodeVec, ha, hb]; nlinarith [sq_nonneg a]
    · exact absurd (ha.trans hb.symm) hne
  calc
    (hammingDist u v : ℝ) * a ^ 2
        = ∑ _j ∈ D, a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hD_card]
    _ ≤ ∑ j ∈ D, (ternaryCodeVec a u j - ternaryCodeVec a v j) ^ 2 := Finset.sum_le_sum hcoord
    _ ≤ ∑ j : Fin d, (ternaryCodeVec a u j - ternaryCodeVec a v j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma log_eight_le_three : Real.log 8 ≤ 3 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  exact (Real.log_le_log (by norm_num) h8).trans_eq (Real.log_exp 3)

private lemma exists_ternary_packing_eight_mul {d k : ℕ} (hk1 : 1 ≤ k) (hd : 8 * k ≤ d) :
    ∃ A : Finset (Fin d → Fin 3),
      A ⊆ sparseVectors d k 2 ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → k / 2 < hammingDist u v) ∧
      8 ≤ A.card ∧
      ((k : ℝ) / 3) * Real.log (Real.exp 1 * d / k) ≤ Real.log (A.card : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hr_le : k / 2 ≤ d := by omega
  obtain ⟨A, hA_sub, hA_sep, _, hA_div⟩ :=
    exists_sparsePacking_card_ge_div (d := d) (s := k) (N := 2) (r := k / 2) hr_le (by omega)
      (by norm_num)
  have hchoose_tight : ((7 / 8 : ℝ) * ((d : ℝ) / k)) ^ (k - k / 2) ≤
      (d.choose k : ℝ) / (d.choose (k / 2) : ℝ) := by
    have hbase : (7 / 8 : ℝ) * ((d : ℝ) / k) ≤ ((d - k : ℕ) : ℝ) / k := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hk_pos]
      have hdk : 7 * (d : ℝ) ≤ 8 * ((d - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 7 * d ≤ 8 * (d - k))
      nlinarith
    exact le_trans (pow_le_pow_left₀ (by positivity) hbase (k - k / 2))
      (choose_div_choose_half_ge (by omega) hk1)
  have hpow23 : ((2 : ℝ) ^ k / ((2 : ℝ) + 1) ^ (k / 2)) =
      2 ^ (k - k / 2) * (2 / 3 : ℝ) ^ (k / 2) := by
    have hsub : k = (k - k / 2) + (k / 2) := (Nat.sub_add_cancel (Nat.div_le_self k 2)).symm
    conv_lhs => rw [hsub, pow_add]
    rw [show (2 + 1 : ℝ) = 3 by norm_num, Nat.sub_add_cancel (Nat.div_le_self k 2), div_pow,
      mul_div_assoc]
  have hprod_lb :
      ((7 / 4 : ℝ) * ((d : ℝ) / k)) ^ (k - k / 2) * (2 / 3 : ℝ) ^ (k / 2) ≤ (A.card : ℝ) := by
    have hA_div' : (d.choose k : ℝ) / (d.choose (k / 2) : ℝ) *
        ((2 : ℝ) ^ k / ((2 : ℝ) + 1) ^ (k / 2)) ≤ (A.card : ℝ) := by
      simpa using hA_div
    calc
      ((7 / 4 : ℝ) * ((d : ℝ) / k)) ^ (k - k / 2) * (2 / 3 : ℝ) ^ (k / 2)
          = ((7 / 8 : ℝ) * ((d : ℝ) / k)) ^ (k - k / 2) *
              (2 ^ (k - k / 2) * (2 / 3 : ℝ) ^ (k / 2)) := by
            rw [← mul_assoc, ← mul_pow]
            congr 2
            ring
      _ ≤ (d.choose k : ℝ) / (d.choose (k / 2) : ℝ) *
            ((2 : ℝ) ^ k / ((2 : ℝ) + 1) ^ (k / 2)) :=
          mul_le_mul hchoose_tight (le_of_eq hpow23.symm) (by positivity) (by positivity)
      _ ≤ (A.card : ℝ) := hA_div'
  have hdk_ge8 : (8 : ℝ) ≤ (d : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hd
  have hhalf_lb : ((7 / 6 : ℝ) * ((d : ℝ) / k)) ^ ((k : ℝ) / 2) ≤ (A.card : ℝ) := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hk_sub : 2 * m - (2 * m) / 2 = m := by omega
      have hk_div : (2 * m) / 2 = m := by omega
      have hcast : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
      refine le_trans ?_ hprod_lb
      rw [hk_sub, hk_div, ← mul_pow]
      refine le_of_eq ?_
      congr 1
      ring
    · have hk_sub : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
      have hk_div : (2 * m + 1) / 2 = m := by omega
      have hcast : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
      rw [hcast, Real.rpow_add (by positivity), Real.rpow_natCast]
      refine le_trans ?_ hprod_lb
      rw [hk_sub, hk_div, pow_succ, mul_right_comm, ← mul_pow]
      have hbase_eq : (7 / 4 : ℝ) * ((d : ℝ) / ↑(2 * m + 1)) * (2 / 3 : ℝ) =
          (7 / 6 : ℝ) * ((d : ℝ) / ↑(2 * m + 1)) := by ring
      rw [hbase_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [hdk_ge8]
  have hcard_ge8 : 8 ≤ A.card := by
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      have h14 : (14 : ℝ) ≤ (A.card : ℝ) := by
        have h1 : (7 / 4 : ℝ) * ((d : ℝ) / 1) ≤ (A.card : ℝ) := by
          simpa using hprod_lb
        have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      exact_mod_cast (by linarith : (8 : ℝ) ≤ (A.card : ℝ))
    · have hk2 : 2 ≤ k := by omega
      have hk2_r : (1 : ℝ) ≤ (k : ℝ) / 2 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hbase_ge9 : (28 / 3 : ℝ) ≤ (7 / 6 : ℝ) * ((d : ℝ) / k) := by linarith
      have hpow_ge : (28 / 3 : ℝ) ≤ ((7 / 6 : ℝ) * ((d : ℝ) / k)) ^ ((k : ℝ) / 2) := by
        calc
          (28 / 3 : ℝ) = ((28 / 3 : ℝ) ^ (1 : ℝ)) := (Real.rpow_one _).symm
          _ ≤ ((28 / 3 : ℝ) ^ ((k : ℝ) / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hk2_r
          _ ≤ ((7 / 6 : ℝ) * ((d : ℝ) / k)) ^ ((k : ℝ) / 2) :=
              Real.rpow_le_rpow (by norm_num) hbase_ge9 (by positivity)
      have h8_le : (8 : ℝ) ≤ (A.card : ℝ) := by linarith
      exact_mod_cast h8_le
  have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_lb : ((k : ℝ) / 3) * Real.log (Real.exp 1 * d / k) ≤ Real.log (A.card : ℝ) := by
    have hpow_cmp : (Real.exp 1 * (d : ℝ) / k) ^ 2 ≤ ((7 / 6 : ℝ) * ((d : ℝ) / k)) ^ 3 := by
      have h1 : (Real.exp 1 * (d : ℝ) / k) ^ 2 ≤ (3 * ((d : ℝ) / k)) ^ 2 := by
        rw [mul_div_assoc]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hexp_lt3.le (by positivity)) 2
      have h2 : (3 * ((d : ℝ) / k)) ^ 2 ≤ ((7 / 6 : ℝ) * ((d : ℝ) / k)) ^ 3 := by
        have hdiff : ((7 / 6 : ℝ) * ((d : ℝ) / k)) ^ 3 - (3 * ((d : ℝ) / k)) ^ 2 =
            ((d : ℝ) / k) ^ 2 * ((343 / 216 : ℝ) * ((d : ℝ) / k) - 9) := by ring
        have hpos_factor : 0 ≤ (343 / 216 : ℝ) * ((d : ℝ) / k) - 9 := by linarith
        have hmul_nn : 0 ≤ ((d : ℝ) / k) ^ 2 * ((343 / 216 : ℝ) * ((d : ℝ) / k) - 9) :=
          mul_nonneg (sq_nonneg _) hpos_factor
        linarith
      exact h1.trans h2
    have hlog_pow :
        2 * Real.log (Real.exp 1 * d / k) ≤ 3 * Real.log ((7 / 6 : ℝ) * ((d : ℝ) / k)) := by
      have h := Real.log_le_log (by positivity) hpow_cmp
      rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    have hlog_half :
        ((k : ℝ) / 2) * Real.log ((7 / 6 : ℝ) * ((d : ℝ) / k)) ≤ Real.log (A.card : ℝ) := by
      have h := Real.log_le_log (by positivity) hhalf_lb
      rwa [Real.log_rpow (by positivity)] at h
    calc
      ((k : ℝ) / 3) * Real.log (Real.exp 1 * d / k)
          = ((k : ℝ) / 6) * (2 * Real.log (Real.exp 1 * d / k)) := by ring
      _ ≤ ((k : ℝ) / 6) * (3 * Real.log ((7 / 6 : ℝ) * ((d : ℝ) / k))) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = ((k : ℝ) / 2) * Real.log ((7 / 6 : ℝ) * ((d : ℝ) / k)) := by ring
      _ ≤ Real.log (A.card : ℝ) := hlog_half
  exact ⟨A, hA_sub, hA_sep, hcard_ge8, hlog_lb⟩

private noncomputable def hypercubeEmbed {d k : ℕ} (a : ℝ) (u : Fin k → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if h : (i : ℕ) < k then if u ⟨i, h⟩ then a else 0 else 0

private lemma hypercubeEmbed_apply_castLE {d k : ℕ} (hkd : k ≤ d) (a : ℝ) (u : Fin k → Bool)
    (j : Fin k) :
    hypercubeEmbed (d := d) a u (Fin.castLE hkd j) = if u j then a else 0 := by
  simp [hypercubeEmbed, j.isLt]

private lemma hypercubeEmbed_apply_of_le {d k : ℕ} (a : ℝ) (u : Fin k → Bool) {i : Fin d}
    (hi : k ≤ (i : ℕ)) :
    hypercubeEmbed (d := d) a u i = 0 := by
  simp [hypercubeEmbed, Nat.not_lt.mpr hi]

/-- Assouad hypercube lower bound over `k` active coordinates in `EuclideanSpace ℝ (Fin d)`:
whenever every binary embedding `hypercubeEmbed a u` lies in `Θ ⊆ lpQuasiBall p R` and `a ≤ ε`,
`(1 / 16 : ℝ) * k * a ^ 2 ≤ gaussianSeqMinimaxRiskReal d p R ε`. -/
private lemma assouad_hypercube_gaussianSeq_lower {d k : ℕ} {p R ε a : ℝ}
    (hkd : k ≤ d) (hε : 0 < ε) (ha_nn : 0 ≤ a) (ha_le : a ≤ ε)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (hΘ : Θ ⊆ EuclideanSpace.lpQuasiBall (ι := Fin d) p R)
    (hfin : gaussianSeqMinimaxRisk d p R ε < ⊤)
    (hmem : ∀ u : Fin k → Bool, hypercubeEmbed (d := d) a u ∈ Θ) :
    (1 / 16 : ℝ) * (k : ℝ) * a ^ 2 ≤ gaussianSeqMinimaxRiskReal d p R ε := by
  let emb : Fin k → Fin d := Fin.castLE hkd
  have hemb_inj : Function.Injective emb := Fin.castLE_injective hkd
  let θFun : (Fin k → Bool) → EuclideanSpace ℝ (Fin d) := hypercubeEmbed (d := d) a
  let θSub : (Fin k → Bool) → Θ := fun u ↦ ⟨θFun u, hmem u⟩
  let seqKernel : Kernel Θ (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun θ ↦ multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)),
      measurable_multivariateGaussian.comp (measurable_subtypeVal.prodMk measurable_const)⟩
  let sqLoss : Θ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun θ y ↦ ENNReal.ofReal (‖y - θ.val‖ ^ 2)
  have hmk : IsMarkovKernel seqKernel := ⟨fun θ ↦ by
    change IsProbabilityMeasure (multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d)
        (Fin d) ℝ)))
    infer_instance⟩
  let ℓCoord : Fin k → Bool → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun j b y ↦ ENNReal.ofReal ((y (emb j) - if b then a else 0) ^ 2)
  have hdecomp : ∀ u y, ∑ j : Fin k, ℓCoord j (u j) y ≤ sqLoss (θSub u) y := fun u y ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hinj_sum : (∑ j : Fin k, (y (emb j) - if u j then a else 0) ^ 2) =
        ∑ i ∈ Finset.univ.image emb, (y i - θFun u i) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hemb_inj hab)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show θFun u (emb j) = if u j then a else 0 from hypercubeEmbed_apply_castLE hkd a u j]
    rw [hinj_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hmeas : ∀ j : Fin k, Measurable (ℓCoord j false) := fun j ↦ by
    dsimp only [ℓCoord]; fun_prop
  have hsep : ∀ j : Fin k, ∀ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (a ^ 2 / 4) ≤ max (ℓCoord j false y) (ℓCoord j true y) := fun j y ↦ by
    rw [← ENNReal.ofReal_max]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [ℓCoord]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rcases le_total (y (emb j)) (a / 2) with hy | hy
    · refine le_max_of_le_right ?_; nlinarith [sq_nonneg (y (emb j) - a)]
    · exact le_max_of_le_left (by nlinarith)
  have hkl : ∀ j : Fin k, ∀ u : Fin k → Bool, u j = false →
      klDiv (seqKernel (θSub u)) (seqKernel (θSub (hypercubeFlip u j))) ≤
        ENNReal.ofReal (1 / 2) := fun j u huj ↦ by
    change klDiv (multivariateGaussian (θSub u).val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian (θSub (hypercubeFlip u j)).val
          (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤ ENNReal.ofReal (1 / 2)
    rw [klDiv_multivariateGaussian_sq_smul_one _ _ hε]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖θFun (hypercubeFlip u j) - θFun u‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single (emb j)]
      · simp only [WithLp.ofLp_sub, Pi.sub_apply]
        change (θFun (hypercubeFlip u j) (emb j) - θFun u (emb j)) ^ 2 = a ^ 2
        rw [show θFun (hypercubeFlip u j) (emb j) = if hypercubeFlip u j j then a else 0 from
              hypercubeEmbed_apply_castLE hkd a (hypercubeFlip u j) j,
            show θFun u (emb j) = if u j then a else 0 from
              hypercubeEmbed_apply_castLE hkd a u j]
        simp [huj]
      · intro i _ hi
        simp only [WithLp.ofLp_sub, Pi.sub_apply]
        change (θFun (hypercubeFlip u j) i - θFun u i) ^ 2 = 0
        by_cases hik : (i : ℕ) < k
        · let m : Fin k := ⟨i.val, hik⟩
          have hm_eq : emb m = i := Fin.ext rfl
          have hmj : m ≠ j := fun h ↦ hi (hm_eq ▸ congrArg emb h)
          rw [← hm_eq,
              show θFun (hypercubeFlip u j) (emb m) = if hypercubeFlip u j m then a else 0 from
                hypercubeEmbed_apply_castLE hkd a (hypercubeFlip u j) m,
              show θFun u (emb m) = if u m then a else 0 from
                hypercubeEmbed_apply_castLE hkd a u m,
              hypercubeFlip_of_ne u hmj, sub_self, sq, mul_zero]
        · have hik' : k ≤ (i : ℕ) := Nat.not_lt.mp hik
          rw [hypercubeEmbed_apply_of_le a (hypercubeFlip u j) hik',
              hypercubeEmbed_apply_of_le a u hik', sub_self, sq, mul_zero]
      · exact fun hmem' ↦ absurd (Finset.mem_univ _) hmem'
    change ‖θFun (hypercubeFlip u j) - θFun u‖ ^ 2 / (2 * ε ^ 2) ≤ 1 / 2
    rw [hnorm, div_le_iff₀ (by positivity)]
    linarith [(sq_le_sq₀ ha_nn hε.le).mpr ha_le]
  have hass := assouad_minimaxRisk_lower_bound_of_klDiv_le (P := seqKernel) (ℓ := sqLoss)
    (θ := θSub) (L := a ^ 2 / 4) (b := 1 / 2) (by positivity) (by norm_num) hdecomp hmeas
    hsep hkl
  have hconst_eq : (k : ℝ) * (a ^ 2 / 4) / 2 * max (1 - √((1 / 2 : ℝ) / 2)) 0 =
      (1 / 16 : ℝ) * (k : ℝ) * a ^ 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num; ring
  rw [hconst_eq] at hass
  exact le_gaussianSeqMinimaxRiskReal_of_minimaxRisk Θ hΘ hfin hass

/-- Fano ternary sparse-packing lower bound over `A ⊆ sparseVectors d k 2`: whenever `8 ≤ A.card`,
every codeword embedding `ternaryCodeVec a u` (`u ∈ A`) lies in `Θ ⊆ lpQuasiBall p R`, and
`k * a ^ 2 ≤ 3 / 5 * Real.log A.card * ε ^ 2`, one has
`(11 / 240 : ℝ) * k * a ^ 2 ≤ gaussianSeqMinimaxRiskReal d p R ε`. -/
private lemma fano_ternary_gaussianSeq_lower {d k : ℕ} {p R ε a : ℝ}
    (hk_pos : 0 < k) (hε : 0 < ε) (ha_pos : 0 < a)
    (A : Finset (Fin d → Fin 3)) (hA_sub : A ⊆ sparseVectors d k 2)
    (hA_sep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → k / 2 < hammingDist u v)
    (hA_card8 : 8 ≤ A.card)
    (hkl_bound : (k : ℝ) * a ^ 2 ≤ 3 / 5 * Real.log (A.card : ℝ) * ε ^ 2)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (hΘ : Θ ⊆ EuclideanSpace.lpQuasiBall (ι := Fin d) p R)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Θ)
    (hmem : ∀ u ∈ A, ternaryCodeVec a u ∈ Θ)
    (hfin : gaussianSeqMinimaxRisk d p R ε < ⊤) :
    (11 / 240 : ℝ) * (k : ℝ) * a ^ 2 ≤ gaussianSeqMinimaxRiskReal d p R ε := by
  classical
  have hlogA_pos : 0 < Real.log (A.card : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast (by omega : 1 < A.card)
  let φ : (Fin d → Fin 3) → Θ := fun u ↦
    if hu : u ∈ A then ⟨ternaryCodeVec a u, hmem u hu⟩ else ⟨0, h0⟩
  have hφ_inj : Set.InjOn φ (A : Set (Fin d → Fin 3)) := fun u hu v hv huv ↦ by
    have hval : (φ u).val = (φ v).val := congrArg Subtype.val huv
    have heq : ternaryCodeVec a u = ternaryCodeVec a v := by
      have hu' : u ∈ A := Finset.mem_coe.mp hu
      have hv' : v ∈ A := Finset.mem_coe.mp hv
      have hφu : (φ u).val = ternaryCodeVec a u := by simp [φ, hu']
      have hφv : (φ v).val = ternaryCodeVec a v := by simp [φ, hv']
      rwa [hφu, hφv] at hval
    by_contra hne
    have hha : 0 < hammingDist u v := hammingDist_pos.mpr hne
    have hdist := ternaryCodeVec_dist_sq_ge a u v
    rw [heq, sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num] at hdist
    have hpos : 0 < (hammingDist u v : ℝ) * a ^ 2 :=
      mul_pos (by exact_mod_cast hha) (sq_pos_of_pos ha_pos)
    linarith
  let S : Finset Θ := A.image φ
  have hS_card : S.card = A.card := Finset.card_image_of_injOn hφ_inj
  have hS2 : 2 ≤ S.card := by omega
  let seqKernel : Kernel Θ (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun θ ↦ multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)),
      measurable_multivariateGaussian.comp (measurable_subtypeVal.prodMk measurable_const)⟩
  let sqLoss : Θ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun θ y ↦ ENNReal.ofReal (‖y - θ.val‖ ^ 2)
  have hmk : IsMarkovKernel seqKernel := ⟨fun θ ↦ by
    change IsProbabilityMeasure (multivariateGaussian θ.val (ε ^ 2 • (1 : Matrix (Fin d)
        (Fin d) ℝ)))
    infer_instance⟩
  let Lsep : ℝ := (k : ℝ) / 8 * a ^ 2
  have hLsep_nn : 0 ≤ Lsep := by positivity
  let δ : ℝ≥0 := NNReal.mk (Real.sqrt Lsep) (Real.sqrt_nonneg _)
  have hδ_coe : (δ : ℝ) = Real.sqrt Lsep := rfl
  have hsep : IsPairwiseLossSeparated sqLoss (ENNReal.ofReal Lsep) (S : Set Θ) := by
    have h1 : IsPairwiseLossSeparated sqLoss (ENNReal.ofReal ((δ : ℝ) ^ 2)) (S : Set Θ) := by
      refine isPairwiseLossSeparated_of_two_mul_le_dist (ψ := Subtype.val)
        (Φ := fun r : ℝ≥0 ↦ ENNReal.ofReal ((r : ℝ) ^ 2))
        (fun _ _ h ↦ ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mpr h))
        (fun θ y ↦ by
          dsimp only [sqLoss]
          rw [coe_nnDist, dist_eq_norm, norm_sub_rev])
        (δ := δ) ?_
      intro θ₁ h1 θ₂ h2 hne
      simp only [Finset.mem_coe, S, Finset.mem_image] at h1 h2
      obtain ⟨u, huA, rfl⟩ := h1
      obtain ⟨v, hvA, rfl⟩ := h2
      have huv : u ≠ v := fun h ↦ hne (congrArg φ h)
      have hhd : k / 2 < hammingDist u v := hA_sep u huA v hvA huv
      have hhd_ge : (k : ℝ) / 2 ≤ (hammingDist u v : ℝ) := by
        have : k ≤ 2 * hammingDist u v := by omega
        have : (k : ℝ) ≤ 2 * (hammingDist u v : ℝ) := by exact_mod_cast this
        linarith
      have hdist_sq : 4 * Lsep ≤ ‖ternaryCodeVec a u - ternaryCodeVec a v‖ ^ 2 := by
        have h := ternaryCodeVec_dist_sq_ge a u v
        have hL4 : 4 * Lsep = ((k : ℝ) / 2) * a ^ 2 := by dsimp [Lsep]; ring
        rw [hL4]
        exact le_trans (mul_le_mul_of_nonneg_right hhd_ge (sq_nonneg a)) h
      have hδ_sq : (2 * (δ : ℝ)) ^ 2 = 4 * Lsep := by
        rw [hδ_coe, mul_pow, Real.sq_sqrt hLsep_nn]
        norm_num
      rw [← sq_le_sq₀ (by positivity) dist_nonneg, hδ_sq, dist_eq_norm]
      have hφu : (φ u).val = ternaryCodeVec a u := by simp [φ, huA]
      have hφv : (φ v).val = ternaryCodeVec a v := by simp [φ, hvA]
      simpa only [hφu, hφv] using hdist_sq
    rwa [hδ_coe, Real.sq_sqrt hLsep_nn] at h1
  have hmeas : ∀ θ ∈ S, Measurable (sqLoss θ) := fun θ _ ↦ by dsimp only [sqLoss]; fun_prop
  let θ₀ : Θ := ⟨0, h0⟩
  set β : ℝ := 3 / 10 * Real.log (A.card : ℝ)
  have hβ_nn : 0 ≤ β := by positivity
  have hkl : ∀ θ ∈ S, klDiv (seqKernel θ) (seqKernel θ₀) ≤ ENNReal.ofReal β := by
    intro θ hθ
    simp only [S, Finset.mem_image] at hθ
    obtain ⟨u, huA, rfl⟩ := hθ
    change klDiv (multivariateGaussian (φ u).val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian θ₀.val (ε ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤ ENNReal.ofReal β
    rw [klDiv_multivariateGaussian_sq_smul_one _ _ hε]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖θ₀.val - (φ u).val‖ ^ 2 = (k : ℝ) * a ^ 2 := by
      have hφu : (φ u).val = ternaryCodeVec a u := by simp [φ, huA]
      rw [hφu]; simp only [θ₀, zero_sub, norm_neg]
      exact ternaryCodeVec_norm_sq a (hA_sub huA)
    rw [hnorm]
    refine (div_le_div_of_nonneg_right hkl_bound (by positivity)).trans_eq ?_
    dsimp only [β]; field_simp [hε.ne']; ring
  have hfano := fano_minimaxRisk_lower_bound_of_klDiv_le (P := seqKernel) (ℓ := sqLoss)
    (S := S) (L := Lsep) hS2 hLsep_nn hsep hmeas θ₀ hβ_nn hkl
  have hlog2_le : Real.log 2 / Real.log (A.card : ℝ) ≤ 1 / 3 := by
    have h2_3 : (2 : ℝ) ^ 3 ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 2 ^ 3 ≤ A.card)
    have hlog_pow := Real.log_le_log (by positivity) h2_3
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_pow
    rw [div_le_iff₀ hlogA_pos]; linarith
  have hfano_fac : 11 / 30 ≤ max (1 - (β + Real.log 2) / Real.log (S.card : ℝ)) 0 := by
    refine le_max_of_le_left ?_
    rw [hS_card, add_div, show β / Real.log (A.card : ℝ) = 3 / 10 by
      dsimp [β]; field_simp [hlogA_pos.ne']]
    linarith
  have hbound : (11 / 240 : ℝ) * (k : ℝ) * a ^ 2 ≤
      Lsep * max (1 - (β + Real.log 2) / Real.log (S.card : ℝ)) 0 := by
    calc
      (11 / 240 : ℝ) * (k : ℝ) * a ^ 2 = Lsep * (11 / 30 : ℝ) := by dsimp only [Lsep]; ring
      _ ≤ Lsep * max (1 - (β + Real.log 2) / Real.log (S.card : ℝ)) 0 :=
        mul_le_mul_of_nonneg_left hfano_fac hLsep_nn
  exact hbound.trans (le_gaussianSeqMinimaxRiskReal_of_minimaxRisk Θ hΘ hfin hfano)

end PackingAndKLHelpers

/-! ### 4. Minimax rates over hard-sparsity ($\ell_0$) and weak-sparsity ($\ell_p$) balls -/

section HardSparsityMinimax

/-- Non-asymptotic hard-sparsity upper bound in the Gaussian sequence model: for $1 \le d$,
$s \in \{1, \dots, d\}$, and $0 < \varepsilon$,
`gaussianSeqMinimaxRisk d 0 s ε < ⊤` and
`gaussianSeqMinimaxRiskReal d 0 s ε ≤ 2 * ε ^ 2 * s * Real.log (Real.exp 1 * d / s)`. -/
theorem gaussianSeqMinimaxRiskReal_zero_upper {d s : ℕ} (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {ε : ℝ} (hε : 0 < ε) :
    gaussianSeqMinimaxRisk d 0 s ε < ⊤ ∧
      gaussianSeqMinimaxRiskReal d 0 s ε ≤
        2 * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by
  classical
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hds_ge1 : (1 : ℝ) ≤ (d : ℝ) / s := (one_le_div hs_pos).mpr (by exact_mod_cast hsd)
  have hlog_ds_nn : 0 ≤ Real.log ((d : ℝ) / s) := Real.log_nonneg hds_ge1
  set lam : ℝ := Real.sqrt (2 * Real.log ((d : ℝ) / s))
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = 2 * Real.log ((d : ℝ) / s) := Real.sq_sqrt (by positivity)
  have hexp_lam : Real.exp (-lam ^ 2 / 2) = (s : ℝ) / d := by
    rw [hlam_sq, show -(2 * Real.log ((d : ℝ) / s)) / 2 = Real.log (((d : ℝ) / s)⁻¹) by
      rw [Real.log_inv]; ring, Real.exp_log (by positivity), inv_div]
  have hlog_eds : Real.log (Real.exp 1 * d / s) = 1 + Real.log ((d : ℝ) / s) := by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hB_nn : 0 ≤ 2 * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by
    rw [hlog_eds]
    positivity
  refine gaussianSeqMinimaxRiskReal_le_of_softThreshold_bound hε hB_nn (lam * ε) ?_
  intro μStar hμStar
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ μStar i ≠ 0
  have hS_le : S.card ≤ s := by
    have h := hμStar
    rw [EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.lpQuasiNorm_zero_eq_card_filter] at h
    exact_mod_cast h
  have hdiv_eq : (lam * ε) / ε = lam := mul_div_cancel_right₀ lam hε.ne'
  rw [hdiv_eq]
  have hsum_split :
      (∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε)) =
        (∑ i ∈ S, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε)) +
          ∑ i ∈ Sᶜ, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε) :=
    (Finset.sum_add_sum_compl S _).symm
  have hS_bound :
      (∑ i ∈ S, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε)) ≤
        ε ^ 2 * (s : ℝ) * (1 + 2 * Real.log ((d : ℝ) / s)) := by
    calc
      (∑ i ∈ S, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε))
          ≤ ∑ _i ∈ S, ε ^ 2 * (1 + lam ^ 2) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (softThresholdGaussianRisk_le_one_add_sq hlam_nn _) (sq_nonneg ε)
      _ = ε ^ 2 * (S.card : ℝ) * (1 + 2 * Real.log ((d : ℝ) / s)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hlam_sq]
          ring
      _ ≤ ε ^ 2 * (s : ℝ) * (1 + 2 * Real.log ((d : ℝ) / s)) := by
          have hcard_s : (S.card : ℝ) ≤ s := by exact_mod_cast hS_le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_s (sq_nonneg ε)) (by positivity)
  have hSc_bound :
      (∑ i ∈ Sᶜ, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε)) ≤
        ε ^ 2 * (s : ℝ) := by
    have hcard_c : (Sᶜ.card : ℝ) ≤ d := by
      exact_mod_cast (Finset.card_le_univ Sᶜ).trans_eq (Fintype.card_fin d)
    calc
      (∑ i ∈ Sᶜ, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε))
          = ∑ _i ∈ Sᶜ, ε ^ 2 * softThresholdGaussianRisk lam 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have h0 : μStar i = 0 := by simpa [S] using hi
              rw [h0, zero_div]
      _ ≤ ∑ _i ∈ Sᶜ, ε ^ 2 * Real.exp (-lam ^ 2 / 2) := Finset.sum_le_sum fun _ _ ↦
            mul_le_mul_of_nonneg_left
              (softThresholdGaussianRisk_zero_right_le_exp hlam_nn) (sq_nonneg ε)
      _ = ε ^ 2 * (Sᶜ.card : ℝ) * ((s : ℝ) / d) := by
            rw [Finset.sum_const, nsmul_eq_mul, hexp_lam]
            ring
      _ ≤ ε ^ 2 * (d : ℝ) * ((s : ℝ) / d) := by gcongr
      _ = ε ^ 2 * (s : ℝ) := by
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
            field_simp [hd_pos.ne']
  calc
    (∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε))
        = (∑ i ∈ S, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε)) +
            ∑ i ∈ Sᶜ, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε) := hsum_split
    _ ≤ ε ^ 2 * (s : ℝ) * (1 + 2 * Real.log ((d : ℝ) / s)) + ε ^ 2 * (s : ℝ) :=
          add_le_add hS_bound hSc_bound
    _ = 2 * ε ^ 2 * (s : ℝ) * (1 + Real.log ((d : ℝ) / s)) := by ring
    _ = 2 * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) := by rw [hlog_eds]

/-- Non-asymptotic hard-sparsity lower bound in the Gaussian sequence model: for $1 \le d$,
$s \in \{1, \dots, d\}$, and $0 < \varepsilon$,
`(3 / 500 : ℝ) * ε ^ 2 * s * Real.log (Real.exp 1 * d / s) ≤ gaussianSeqMinimaxRiskReal d 0 s ε`. -/
theorem gaussianSeqMinimaxRiskReal_zero_lower {d s : ℕ} (hd : 1 ≤ d)
    (hs : s ∈ Finset.Icc 1 d) {ε : ℝ} (hε : 0 < ε) :
    (3 / 500 : ℝ) * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤
      gaussianSeqMinimaxRiskReal d 0 s ε := by
  classical
  have hfin : gaussianSeqMinimaxRisk d 0 s ε < ⊤ :=
    (gaussianSeqMinimaxRiskReal_zero_upper hd hs hε).1
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s
  by_cases hsmall : d < 8 * s
  · have hlog_lt4 : Real.log (Real.exp 1 * d / s) ≤ 4 := by
      have hds_lt8 : (d : ℝ) / s < 8 := (div_lt_iff₀ hs_pos).mpr (by exact_mod_cast hsmall)
      have h1 : Real.log (Real.exp 1 * d / s) = 1 + Real.log ((d : ℝ) / s) := by
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h2 : Real.log ((d : ℝ) / s) ≤ Real.log 8 :=
        Real.log_le_log (by positivity) hds_lt8.le
      linarith [log_eight_le_three]
    have hmem : ∀ u : Fin s → Bool, hypercubeEmbed (d := d) ε u ∈ Θ := fun u ↦ by
      rw [EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.lpQuasiNorm_zero_eq_card_filter]
      have hsub : (Finset.univ.filter fun i : Fin d ↦ hypercubeEmbed (d := d) ε u i ≠ 0) ⊆
          Finset.univ.image (Fin.castLE hsd) := fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        by_contra himg
        have hik : s ≤ (i : ℕ) := Nat.not_lt.mp fun hlt ↦
          himg (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact hi.2 (hypercubeEmbed_apply_of_le ε u hik)
      have hcard : (Finset.univ.image (Fin.castLE hsd)).card ≤ s :=
        (Finset.card_image_le).trans_eq (by simp)
      exact_mod_cast (Finset.card_le_card hsub).trans hcard
    have hass := assouad_hypercube_gaussianSeq_lower hsd hε hε.le le_rfl Θ (Subset.refl _) hfin hmem
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 * d / s) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ (d : ℝ) / s := (one_le_div hs_pos).mpr (by exact_mod_cast hsd)
      simpa [mul_div_assoc] using one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) h1
    have hrate : (3 / 500 : ℝ) * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤
        (1 / 16 : ℝ) * (s : ℝ) * ε ^ 2 := by
      calc
        (3 / 500 : ℝ) * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s)
            ≤ (3 / 500 : ℝ) * ε ^ 2 * (s : ℝ) * 4 := by gcongr
        _ ≤ (1 / 16 : ℝ) * (s : ℝ) * ε ^ 2 := by nlinarith [sq_nonneg ε, hs_pos]
    exact hrate.trans hass
  · push Not at hsmall
    obtain ⟨A, hA_sub, hA_sep, hA_card8, hA_log⟩ := exists_ternary_packing_eight_mul hs1 hsmall
    have hlogA_pos : 0 < Real.log (A.card : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast (by omega : 1 < A.card)
    set a : ℝ := Real.sqrt (3 / 5 * Real.log (A.card : ℝ) / (s : ℝ)) * ε
    have ha_pos : 0 < a := by
      have : 0 < 3 / 5 * Real.log (A.card : ℝ) / (s : ℝ) := by positivity
      exact mul_pos (Real.sqrt_pos.mpr this) hε
    have ha_sq : a ^ 2 = (3 / 5 : ℝ) * Real.log (A.card : ℝ) / (s : ℝ) * ε ^ 2 := by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hkl_bound : (s : ℝ) * a ^ 2 ≤ 3 / 5 * Real.log (A.card : ℝ) * ε ^ 2 := by
      rw [ha_sq]
      field_simp [hs_pos.ne']
      exact le_rfl
    have hmem : ∀ u ∈ A, ternaryCodeVec a u ∈ Θ := fun u hu ↦
      ternaryCodeVec_mem_lpQuasiBall_zero a (hA_sub hu)
    have hfano := fano_ternary_gaussianSeq_lower hs1 hε ha_pos A hA_sub hA_sep hA_card8
      hkl_bound Θ (Subset.refl _) (EuclideanSpace.zero_mem_lpQuasiBall le_rfl (Nat.cast_nonneg s))
      hmem hfin
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 * d / s) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ (d : ℝ) / s := (one_le_div hs_pos).mpr (by exact_mod_cast hsd)
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      simpa [mul_div_assoc] using one_le_mul_of_one_le_of_one_le he h1
    have hfinal : (3 / 500 : ℝ) * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) ≤
        (11 / 240 : ℝ) * (s : ℝ) * a ^ 2 := by
      have hcoeff : (3 / 500 : ℝ) ≤ 11 / 1200 := by norm_num
      calc
        (3 / 500 : ℝ) * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s)
            ≤ (11 / 1200 : ℝ) * ε ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * d / s) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ε)) hs_pos.le)
                hlog_nn
        _ = (11 / 400 : ℝ) * ε ^ 2 * (((s : ℝ) / 3) * Real.log (Real.exp 1 * d / s)) := by ring
        _ ≤ (11 / 400 : ℝ) * ε ^ 2 * Real.log (A.card : ℝ) := by gcongr
        _ = (11 / 240 : ℝ) * (s : ℝ) * a ^ 2 := by
              rw [ha_sq]
              field_simp [hs_pos.ne']
              ring
    exact hfinal.trans hfano

end HardSparsityMinimax

/-! ### 5. Minimax rates over weak-sparsity ($\ell_p$, $0 < p \le 1$) balls -/

section WeakSparsityMinimax

private lemma weak_sparsity_scale_bounds {d : ℕ} (hd : 1 ≤ d) {p R ε : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hR : 0 < R) (hε : 0 < ε) (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (ε / R) ^ 2)
    (hhi : (ε / R) ^ 2 ≤ 1 / (1 + Real.log d)) :
    let τ : ℝ := ε / R
    let L : ℝ := τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)
    1 ≤ (d : ℝ) * τ ^ p ∧ (1 : ℝ) / (d : ℝ) ^ (2 / p) ≤ L ∧ L ≤ 1 ∧ 1 ≤ L ^ (-p / 2) ∧
      L ^ (-p / 2) ≤ (d : ℝ) := by
  intro τ L
  have hp0 : 0 < p := hp.1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ_pos : 0 < τ := div_pos hε hR
  have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hdtp : 1 ≤ (d : ℝ) * τ ^ p := by
    have h1 : (d : ℝ) ^ (-(2 / p)) ≤ τ ^ 2 := by
      simpa only [one_div, Real.rpow_neg hd_pos.le] using hlo
    have hpow0 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) h1 (by positivity : 0 ≤ p / 2)
    have hd_eq : ((d : ℝ) ^ (-(2 / p))) ^ (p / 2) = (d : ℝ)⁻¹ := by
      rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one]
    have hτ_eq : (τ ^ 2) ^ (p / 2) = τ ^ p := by
      rw [← Real.rpow_two τ, ← Real.rpow_mul hτ_pos.le, show (2 : ℝ) * (p / 2) = p by ring]
    have hpow : (d : ℝ)⁻¹ ≤ τ ^ p := hd_eq ▸ hτ_eq ▸ hpow0
    calc
      (1 : ℝ) = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd_pos.ne').symm
      _ ≤ (d : ℝ) * τ ^ p := mul_le_mul_of_nonneg_left hpow hd_pos.le
  have hL_ge_tau : τ ^ 2 ≤ L := by
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d * τ ^ p) := by
      have he : Real.exp 1 ≤ Real.exp 1 * ((d : ℝ) * τ ^ p) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hdtp
      rw [mul_assoc]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
    exact le_mul_of_one_le_right (sq_nonneg τ) hlog_ge1
  have hL_lo : 1 / (d : ℝ) ^ (2 / p) ≤ L := hlo.trans hL_ge_tau
  have hτ_le1 : τ ≤ 1 := by
    have hsq1 : τ ^ 2 ≤ 1 := hhi.trans ((div_le_one (by linarith)).mpr (by linarith))
    exact (sq_le_one_iff₀ hτ_pos.le).mp hsq1
  have hτp_le1 : τ ^ p ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_le1 hp0.le
  have hL_le1 : L ≤ 1 := by
    have hlog_le : Real.log (Real.exp 1 * d * τ ^ p) ≤ 1 + Real.log d := by
      calc
        Real.log (Real.exp 1 * d * τ ^ p)
            ≤ Real.log (Real.exp 1 * d * 1) :=
              Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hτp_le1 (by positivity))
        _ = 1 + Real.log d := by
            rw [mul_one, Real.log_mul (Real.exp_pos 1).ne' hd_pos.ne', Real.log_exp]
    calc
      L = τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p) := rfl
      _ ≤ τ ^ 2 * (1 + Real.log d) := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg τ)
      _ ≤ (1 / (1 + Real.log d)) * (1 + Real.log d) :=
          mul_le_mul_of_nonneg_right hhi (by linarith)
      _ = 1 := one_div_mul_cancel (by linarith)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hk_ge1 : 1 ≤ L ^ (-p / 2) := by
    have hneg : -p / 2 ≤ 0 := by linarith
    have : (1 : ℝ) = (1 : ℝ) ^ (-p / 2) := (Real.one_rpow _).symm
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos hL_pos hL_le1 hneg
  have hk_led : L ^ (-p / 2) ≤ (d : ℝ) := by
    have h1 : (d : ℝ) ^ (-(2 / p)) ≤ L := by
      simpa only [one_div, Real.rpow_neg hd_pos.le] using hL_lo
    have h2 : L ^ (-p / 2) ≤ ((d : ℝ) ^ (-(2 / p))) ^ (-p / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (-p / 2) = 1 by field_simp [hp0.ne'],
      Real.rpow_one] at h2
    exact h2
  exact ⟨hdtp, hL_lo, hL_le1, hk_ge1, hk_led⟩

/-- Non-asymptotic weak-sparsity upper bound in the Gaussian sequence model: for $1 \le d$,
$p \in (0, 1]$, $0 < R$, $0 < \varepsilon$, and $\tau = \varepsilon / R$ satisfying
$d^{-2 / p} \le \tau^2 \le (1 + \log d)^{-1}$,
`gaussianSeqMinimaxRisk d p R ε < ⊤` and `gaussianSeqMinimaxRiskReal d p R ε` is at most
`6 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2)`. -/
theorem gaussianSeqMinimaxRiskReal_lp_upper {d : ℕ} (hd : 1 ≤ d) {p R ε : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) (hε : 0 < ε)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (ε / R) ^ 2)
    (hhi : (ε / R) ^ 2 ≤ 1 / (1 + Real.log d)) :
    let τ : ℝ := ε / R
    gaussianSeqMinimaxRisk d p R ε < ⊤ ∧
      gaussianSeqMinimaxRiskReal d p R ε ≤
        6 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) := by
  intro τ
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hdtp, hL_lo, hL_le1, _, _⟩ := weak_sparsity_scale_bounds hd ⟨hp0, hp1⟩ hR hε hlo hhi
  set L : ℝ := τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  have hlog_dtp_nn : 0 ≤ Real.log ((d : ℝ) * τ ^ p) := Real.log_nonneg hdtp
  set lam : ℝ := Real.sqrt (2 * Real.log ((d : ℝ) * τ ^ p))
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = 2 * Real.log ((d : ℝ) * τ ^ p) := Real.sq_sqrt (by positivity)
  have hexp_lam : Real.exp (-lam ^ 2 / 2) = 1 / ((d : ℝ) * τ ^ p) := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hτ_pos : 0 < τ := div_pos hε hR
    rw [hlam_sq, show -(2 * Real.log ((d : ℝ) * τ ^ p)) / 2 = Real.log (((d : ℝ) * τ ^ p)⁻¹) by
      rw [Real.log_inv]; ring, Real.exp_log (by positivity), one_div]
  have hlog_edtp : Real.log (Real.exp 1 * d * τ ^ p) = 1 + Real.log ((d : ℝ) * τ ^ p) := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hτ_pos : 0 < τ := div_pos hε hR
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have h1_lam : 1 + lam ^ 2 ≤ 2 * Real.log (Real.exp 1 * d * τ ^ p) := by
    rw [hlam_sq, hlog_edtp]
    linarith
  have hB_nn : 0 ≤ 6 * R ^ 2 * L ^ (1 - p / 2) := by positivity
  refine gaussianSeqMinimaxRiskReal_le_of_softThreshold_bound hε hB_nn (lam * ε) ?_
  intro μStar hμStar
  rw [mul_div_cancel_right₀ lam hε.ne']
  set ζ : ℝ := Real.sqrt (1 + lam ^ 2) * ε
  have hζ_pos : 0 < ζ := by positivity
  have hζ_sq : ζ ^ 2 = ε ^ 2 * (1 + lam ^ 2) := by
    dsimp only [ζ]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpt : ∀ i : Fin d,
      ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε) ≤
        ε ^ 2 * Real.exp (-lam ^ 2 / 2) + min (μStar i ^ 2) (ζ ^ 2) := fun i ↦ by
    have h1 := softThresholdGaussianRisk_le_exp_add_min hlam_nn (μStar i / ε)
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have hmin_eq : ε ^ 2 * min ((μStar i / ε) ^ 2) (1 + lam ^ 2) =
        min (μStar i ^ 2) (ζ ^ 2) := by
      rw [mul_min_of_nonneg _ _ (sq_nonneg ε), hζ_sq]
      congr 1
      field_simp [hε.ne']
    linarith [hmin_eq]
  have hsum_pt :
      (∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε)) ≤
        (d : ℝ) * ε ^ 2 * Real.exp (-lam ^ 2 / 2) +
          ∑ i : Fin d, min (μStar i ^ 2) (ζ ^ 2) := by
    calc
      (∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε))
          ≤ ∑ i : Fin d, (ε ^ 2 * Real.exp (-lam ^ 2 / 2) + min (μStar i ^ 2) (ζ ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (∑ _i : Fin d, ε ^ 2 * Real.exp (-lam ^ 2 / 2)) +
            ∑ i : Fin d, min (μStar i ^ 2) (ζ ^ 2) := Finset.sum_add_distrib
      _ = (d : ℝ) * ε ^ 2 * Real.exp (-lam ^ 2 / 2) +
            ∑ i : Fin d, min (μStar i ^ 2) (ζ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hterm1 : (d : ℝ) * ε ^ 2 * Real.exp (-lam ^ 2 / 2) = R ^ 2 * τ ^ (2 - p) := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hτ_pos : 0 < τ := div_pos hε hR
    rw [hexp_lam, Real.rpow_sub hτ_pos, Real.rpow_two]
    dsimp only [τ]
    field_simp [hd_pos.ne', hR.ne', (Real.rpow_pos_of_pos hτ_pos p).ne']
  have hterm1_le : R ^ 2 * τ ^ (2 - p) ≤ R ^ 2 * L ^ (1 - p / 2) := by
    have hτ_pos : 0 < τ := div_pos hε hR
    have htau_pow : τ ^ (2 - p) = (τ ^ 2) ^ (1 - p / 2) := by
      rw [← Real.rpow_two τ, ← Real.rpow_mul hτ_pos.le]
      congr 1
      ring
    have hτ2_le_L : τ ^ 2 ≤ L := by
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d * τ ^ p) := by
        rw [mul_assoc]
        exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
          (le_mul_of_one_le_right (Real.exp_pos 1).le hdtp))
      exact le_mul_of_one_le_right (sq_nonneg τ) hlog_ge1
    rw [htau_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg τ) hτ2_le_L (by linarith)) (sq_nonneg R)
  have hterm2_le :
      (∑ i : Fin d, min (μStar i ^ 2) (ζ ^ 2)) ≤ R ^ 2 * (2 * L) ^ (1 - p / 2) := by
    have henv := EuclideanSpace.sum_min_sq_le_of_mem_lpQuasiBall ⟨hp0, hp1⟩ hR hζ_pos hμStar
    have hle_rpow : R ^ 2 * min ((ζ / R) ^ 2 * Fintype.card (Fin d)) (min ((ζ / R) ^ (2 - p)) 1) ≤
        R ^ 2 * (ζ / R) ^ (2 - p) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg R)
    have hzr_le : (ζ / R) ^ 2 ≤ 2 * L := by
      rw [div_pow, hζ_sq]
      calc
        ε ^ 2 * (1 + lam ^ 2) / R ^ 2 = τ ^ 2 * (1 + lam ^ 2) := by dsimp only [τ]; ring
        _ ≤ τ ^ 2 * (2 * Real.log (Real.exp 1 * d * τ ^ p)) :=
          mul_le_mul_of_nonneg_left h1_lam (sq_nonneg τ)
        _ = 2 * L := by dsimp [L]; ring
    have hzr_pow : (ζ / R) ^ (2 - p) ≤ (2 * L) ^ (1 - p / 2) := by
      have hpow_eq : (ζ / R) ^ (2 - p) = ((ζ / R) ^ 2) ^ (1 - p / 2) := by
        rw [← Real.rpow_two (ζ / R), ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hpow_eq]
      exact Real.rpow_le_rpow (sq_nonneg _) hzr_le (by linarith)
    exact henv.trans (hle_rpow.trans (mul_le_mul_of_nonneg_left hzr_pow (sq_nonneg R)))
  have h2pow : (2 : ℝ) ^ (1 - p / 2) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - p / 2 ≤ 1)).trans_eq
      (Real.rpow_one 2)
  calc
    (∑ i : Fin d, ε ^ 2 * softThresholdGaussianRisk lam (μStar i / ε))
        ≤ R ^ 2 * L ^ (1 - p / 2) + R ^ 2 * (2 * L) ^ (1 - p / 2) := by
          linarith [hsum_pt, hterm1, hterm1_le, hterm2_le]
    _ = R ^ 2 * L ^ (1 - p / 2) * (1 + (2 : ℝ) ^ (1 - p / 2)) := by
          rw [Real.mul_rpow (by norm_num) hL_pos.le]; ring
    _ ≤ R ^ 2 * L ^ (1 - p / 2) * 3 := by gcongr; linarith
    _ ≤ 6 * R ^ 2 * L ^ (1 - p / 2) := by
          have : 0 ≤ R ^ 2 * L ^ (1 - p / 2) := by positivity
          linarith

/-- Non-asymptotic weak-sparsity lower bound in the Gaussian sequence model: for $1 \le d$,
$p \in (0, 1]$, $0 < R$, $0 < \varepsilon$, and $\tau = \varepsilon / R$ satisfying
$d^{-2 / p} \le \tau^2 \le (1 + \log d)^{-1}$,
`(7 / 2000 : ℝ) * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2)`
is at most `gaussianSeqMinimaxRiskReal d p R ε`. -/
theorem gaussianSeqMinimaxRiskReal_lp_lower {d : ℕ} (hd : 1 ≤ d) {p R ε : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) (hε : 0 < ε)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (ε / R) ^ 2)
    (hhi : (ε / R) ^ 2 ≤ 1 / (1 + Real.log d)) :
    let τ : ℝ := ε / R
    (7 / 2000 : ℝ) * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) ≤
      gaussianSeqMinimaxRiskReal d p R ε := by
  classical
  intro τ
  obtain ⟨hp0, hp1⟩ := hp
  have hfin : gaussianSeqMinimaxRisk d p R ε < ⊤ :=
    (gaussianSeqMinimaxRiskReal_lp_upper hd ⟨hp0, hp1⟩ hR hε hlo hhi).1
  obtain ⟨hdtp, hL_lo, hL_le1, hk_ge1, hk_led⟩ :=
    weak_sparsity_scale_bounds hd ⟨hp0, hp1⟩ hR hε hlo hhi
  set L : ℝ := τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  set k : ℕ := Nat.floor (L ^ (-p / 2))
  have hk_gt_half : (1 / 2 : ℝ) * L ^ (-p / 2) < (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L ^ (-p / 2))
    have hk1_nat : 1 ≤ k := Nat.le_floor (by simpa using hk_ge1)
    have hk1_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_nat
    linarith
  have hk_le_real : (k : ℝ) ≤ L ^ (-p / 2) := Nat.floor_le (by positivity)
  have hk_mem : k ∈ Finset.Icc 1 d := by
    refine Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using hk_ge1), ?_⟩
    exact_mod_cast (hk_le_real.trans hk_led)
  obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk_mem
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  set aMax : ℝ := R * (k : ℝ) ^ (-1 / p)
  have haMax_pos : 0 < aMax := by positivity
  have hk_aMax_p : (k : ℝ) * aMax ^ p = R ^ p := by
    dsimp only [aMax]
    rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hk_pos.le,
      show (-1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one,
      mul_left_comm, mul_inv_cancel₀ hk_pos.ne', mul_one]
  have haMax_sq_ge : R ^ 2 * L ≤ aMax ^ 2 := by
    have h1 : (k : ℝ) ≤ L ^ (-p / 2) := hk_le_real
    have hneg_exp : -2 / p ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg zero_le_two hp0.le)
    have h2 : (L ^ (-p / 2)) ^ (-2 / p) ≤ (k : ℝ) ^ (-2 / p) :=
      Real.rpow_le_rpow_of_nonpos hk_pos h1 hneg_exp
    rw [← Real.rpow_mul hL_pos.le, show (-p / 2) * (-2 / p) = 1 by field_simp [hp0.ne'],
      Real.rpow_one] at h2
    have ha2 : aMax ^ 2 = R ^ 2 * (k : ℝ) ^ (-2 / p) := by
      dsimp only [aMax]
      rw [mul_pow, ← Real.rpow_two ((k : ℝ) ^ (-1 / p)), ← Real.rpow_mul hk_pos.le]
      congr 2
      ring
    rw [ha2]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg R)
  have hlog_edk_ge : Real.log (Real.exp 1 * d * τ ^ p) ≤ Real.log (Real.exp 1 * d / k) := by
    have htau_le_L : τ ^ 2 ≤ L := by
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d * τ ^ p) := by
        have he : Real.exp 1 ≤ Real.exp 1 * ((d : ℝ) * τ ^ p) :=
          le_mul_of_one_le_right (Real.exp_pos 1).le hdtp
        rw [mul_assoc]
        exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
      exact le_mul_of_one_le_right (sq_nonneg τ) hlog_ge1
    have hτp_le_k_inv : τ ^ p ≤ (k : ℝ)⁻¹ := by
      have hτ_pos : 0 < τ := div_pos hε hR
      have hpow0 := Real.rpow_le_rpow (sq_nonneg τ) htau_le_L (by positivity : 0 ≤ p / 2)
      have hpow_eq : (τ ^ 2) ^ (p / 2) = τ ^ p := by
        rw [← Real.rpow_two τ, ← Real.rpow_mul hτ_pos.le]
        congr 1
        ring
      have hpow : τ ^ p ≤ L ^ (p / 2) := hpow_eq ▸ hpow0
      have hk_inv : L ^ (p / 2) ≤ (k : ℝ)⁻¹ := by
        rw [← one_div, le_div_iff₀ hk_pos]
        calc
          L ^ (p / 2) * (k : ℝ) ≤ L ^ (p / 2) * L ^ (-p / 2) :=
            mul_le_mul_of_nonneg_left hk_le_real (by positivity)
          _ = 1 := by
            rw [← Real.rpow_add hL_pos, show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero]
      exact hpow.trans hk_inv
    refine Real.log_le_log (by positivity) ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hτp_le_k_inv (by positivity)
  have hRL_le_eps_log : R ^ 2 * L ≤ ε ^ 2 * Real.log (Real.exp 1 * d / k) := by
    calc
      R ^ 2 * L = ε ^ 2 * Real.log (Real.exp 1 * d * τ ^ p) := by
          dsimp only [L, τ]
          field_simp [hR.ne']
      _ ≤ ε ^ 2 * Real.log (Real.exp 1 * d / k) :=
          mul_le_mul_of_nonneg_left hlog_edk_ge (sq_nonneg ε)
  have hkL_ge : (1 / 2 : ℝ) * L ^ (1 - p / 2) ≤ (k : ℝ) * L := by
    have h1 : (1 / 2 : ℝ) * L ^ (-p / 2) * L ≤ (k : ℝ) * L :=
      mul_le_mul_of_nonneg_right hk_gt_half.le hL_pos.le
    have hpow : L ^ (-p / 2) * L = L ^ (1 - p / 2) := by
      have h1_r : L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      calc
        L ^ (-p / 2) * L = L ^ (-p / 2) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (-p / 2 + 1) := by rw [← Real.rpow_add hL_pos]
        _ = L ^ (1 - p / 2) := by ring_nf
    linarith [h1, hpow]
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.lpQuasiBall (ι := Fin d) p R
  by_cases hsmall : d < 8 * k
  · have hlog_lt4 : Real.log (Real.exp 1 * d / k) ≤ 4 := by
      have hdk_lt8 : (d : ℝ) / k < 8 := (div_lt_iff₀ hk_pos).mpr (by exact_mod_cast hsmall)
      have h1 : Real.log (Real.exp 1 * d / k) = 1 + Real.log ((d : ℝ) / k) := by
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h2 : Real.log ((d : ℝ) / k) ≤ Real.log 8 :=
        Real.log_le_log (by positivity) hdk_lt8.le
      linarith [log_eight_le_three]
    have hRL_le_4eps : R ^ 2 * L ≤ 4 * ε ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_lt4 (sq_nonneg ε)
      linarith
    set a : ℝ := min aMax ε
    have ha_pos : 0 < a := lt_min haMax_pos hε
    have ha_sq_ge : R ^ 2 * L / 4 ≤ a ^ 2 := by
      have hmin_sq : a ^ 2 = min (aMax ^ 2) (ε ^ 2) := by
        dsimp only [a]
        rcases le_total aMax ε with hle | hle
        · rw [min_eq_left hle, min_eq_left ((sq_le_sq₀ haMax_pos.le hε.le).mpr hle)]
        · rw [min_eq_right hle, min_eq_right ((sq_le_sq₀ hε.le haMax_pos.le).mpr hle)]
      have hRL4 : R ^ 2 * L / 4 ≤ aMax ^ 2 := by
        have : R ^ 2 * L / 4 ≤ R ^ 2 * L := by
          have : 0 ≤ R ^ 2 * L := by positivity
          linarith
        exact this.trans haMax_sq_ge
      rw [hmin_sq]
      exact le_min hRL4 (by linarith)
    have hmem : ∀ u : Fin k → Bool, hypercubeEmbed (d := d) a u ∈ Θ := fun u ↦ by
      rw [EuclideanSpace.mem_lpQuasiBall_iff_sum_rpow_le hp0 hR.le]
      let Img : Finset (Fin d) := Finset.univ.image (Fin.castLE hkd)
      have hsum : (∑ i : Fin d, |hypercubeEmbed (d := d) a u i| ^ p) =
          ∑ i ∈ Img, |hypercubeEmbed (d := d) a u i| ^ p := by
        symm
        refine Finset.sum_subset (Finset.subset_univ Img) fun i _ hi ↦ ?_
        have hik : k ≤ (i : ℕ) := Nat.not_lt.mp fun hlt ↦
          hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hypercubeEmbed_apply_of_le a u hik, abs_zero, Real.zero_rpow hp0.ne']
      rw [hsum]
      calc
        (∑ i ∈ Img, |hypercubeEmbed (d := d) a u i| ^ p)
            ≤ ∑ _i ∈ Img, a ^ p := Finset.sum_le_sum fun i _ ↦ by
                by_cases hik : (i : ℕ) < k
                · let j : Fin k := ⟨i.val, hik⟩
                  have hj_eq : Fin.castLE hkd j = i := Fin.ext rfl
                  rw [← hj_eq, hypercubeEmbed_apply_castLE hkd a u j]
                  by_cases hb : u j = true <;>
                    simp [hb, abs_of_pos ha_pos, Real.zero_rpow hp0.ne',
                      Real.rpow_nonneg ha_pos.le]
                · rw [hypercubeEmbed_apply_of_le a u (Nat.not_lt.mp hik), abs_zero,
                    Real.zero_rpow hp0.ne']
                  exact Real.rpow_nonneg ha_pos.le p
        _ = (Img.card : ℝ) * a ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * aMax ^ p := by
              have hcard : (Img.card : ℝ) ≤ k := by
                exact_mod_cast (Finset.card_image_le).trans_eq (by simp)
              exact mul_le_mul hcard
                (Real.rpow_le_rpow ha_pos.le (min_le_left _ _) hp0.le)
                (by positivity) (Nat.cast_nonneg k)
        _ = R ^ p := hk_aMax_p
    have hass := assouad_hypercube_gaussianSeq_lower hkd hε ha_pos.le (min_le_right _ _)
      Θ (Subset.refl _) hfin hmem
    have hrate : (7 / 2000 : ℝ) * R ^ 2 * L ^ (1 - p / 2) ≤ (1 / 16 : ℝ) * (k : ℝ) * a ^ 2 := by
      calc
        (7 / 2000 : ℝ) * R ^ 2 * L ^ (1 - p / 2)
            ≤ (1 / 128 : ℝ) * R ^ 2 * L ^ (1 - p / 2) := by
              have : 0 ≤ R ^ 2 * L ^ (1 - p / 2) := by positivity
              nlinarith
        _ = (1 / 64 : ℝ) * R ^ 2 * ((1 / 2 : ℝ) * L ^ (1 - p / 2)) := by ring
        _ ≤ (1 / 64 : ℝ) * R ^ 2 * ((k : ℝ) * L) :=
              mul_le_mul_of_nonneg_left hkL_ge (by positivity)
        _ = (1 / 16 : ℝ) * (k : ℝ) * (R ^ 2 * L / 4) := by ring
        _ ≤ (1 / 16 : ℝ) * (k : ℝ) * a ^ 2 :=
              mul_le_mul_of_nonneg_left ha_sq_ge (by positivity)
    exact hrate.trans hass
  · push Not at hsmall
    obtain ⟨A, hA_sub, hA_sep, hA_card8, hA_log⟩ := exists_ternary_packing_eight_mul hk1 hsmall
    have hlogA_pos : 0 < Real.log (A.card : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast (by omega : 1 < A.card)
    set b : ℝ := Real.sqrt (3 / 5 * Real.log (A.card : ℝ) / (k : ℝ)) * ε
    have hb_pos : 0 < b := by positivity
    set a : ℝ := min aMax b
    have ha_pos : 0 < a := lt_min haMax_pos hb_pos
    have ha_sq_le_b : (k : ℝ) * a ^ 2 ≤ 3 / 5 * Real.log (A.card : ℝ) * ε ^ 2 := by
      have ha_le : a ≤ b := min_le_right _ _
      have ha_sq : a ^ 2 ≤ 3 / 5 * Real.log (A.card : ℝ) / (k : ℝ) * ε ^ 2 := by
        calc
          a ^ 2 ≤ b ^ 2 := (sq_le_sq₀ ha_pos.le hb_pos.le).mpr ha_le
          _ = 3 / 5 * Real.log (A.card : ℝ) / (k : ℝ) * ε ^ 2 := by
              dsimp only [b]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc
        (k : ℝ) * a ^ 2 ≤ (k : ℝ) * (3 / 5 * Real.log (A.card : ℝ) / (k : ℝ) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left ha_sq hk_pos.le
        _ = 3 / 5 * Real.log (A.card : ℝ) * ε ^ 2 := by
          field_simp [hk_pos.ne']
    have hk_a_p : (k : ℝ) * |a| ^ p ≤ R ^ p := by
      rw [abs_of_pos ha_pos]
      calc
        (k : ℝ) * a ^ p ≤ (k : ℝ) * aMax ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le (min_le_left _ _) hp0.le)
            (Nat.cast_nonneg k)
        _ = R ^ p := hk_aMax_p
    have hmem : ∀ u ∈ A, ternaryCodeVec a u ∈ Θ := fun u hu ↦
      ternaryCodeVec_mem_lpQuasiBall hp0 hR.le hk_a_p (hA_sub hu)
    have hfano := fano_ternary_gaussianSeq_lower hk1 hε ha_pos A hA_sub hA_sep hA_card8
      ha_sq_le_b Θ (Subset.refl _) (EuclideanSpace.zero_mem_lpQuasiBall hp0.le hR.le) hmem hfin
    have hka_sq_ge : (1 / 5 : ℝ) * (k : ℝ) * (R ^ 2 * L) ≤ (k : ℝ) * a ^ 2 := by
      rcases le_total aMax b with hle | hle
      · have ha_eq : a = aMax := min_eq_left hle
        rw [ha_eq]
        have h1 : (1 / 5 : ℝ) * (k : ℝ) * (R ^ 2 * L) ≤ (k : ℝ) * (R ^ 2 * L) := by
          have : 0 ≤ (k : ℝ) * (R ^ 2 * L) := by positivity
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left haMax_sq_ge hk_pos.le)
      · have ha_eq : a = b := min_eq_right hle
        have ha_sq_eq : a ^ 2 = 3 / 5 * Real.log (A.card : ℝ) / (k : ℝ) * ε ^ 2 := by
          rw [ha_eq]
          dsimp only [b]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc
          (1 / 5 : ℝ) * (k : ℝ) * (R ^ 2 * L)
              ≤ (1 / 5 : ℝ) * (k : ℝ) * (ε ^ 2 * Real.log (Real.exp 1 * d / k)) :=
                mul_le_mul_of_nonneg_left hRL_le_eps_log (by positivity)
          _ = (3 / 5 : ℝ) * ε ^ 2 * (((k : ℝ) / 3) * Real.log (Real.exp 1 * d / k)) := by ring
          _ ≤ (3 / 5 : ℝ) * ε ^ 2 * Real.log (A.card : ℝ) := by gcongr
          _ = (k : ℝ) * a ^ 2 := by
                rw [ha_sq_eq]
                field_simp [hk_pos.ne']
    have hfinal :
        (7 / 2000 : ℝ) * R ^ 2 * L ^ (1 - p / 2) ≤ (11 / 240 : ℝ) * ((k : ℝ) * a ^ 2) := by
      calc
        (7 / 2000 : ℝ) * R ^ 2 * L ^ (1 - p / 2)
            ≤ (11 / 2400 : ℝ) * R ^ 2 * L ^ (1 - p / 2) := by
              have : 0 ≤ R ^ 2 * L ^ (1 - p / 2) := by positivity
              nlinarith
        _ = (11 / 240 : ℝ) * (1 / 5 : ℝ) * R ^ 2 * ((1 / 2 : ℝ) * L ^ (1 - p / 2)) := by ring
        _ ≤ (11 / 240 : ℝ) * (1 / 5 : ℝ) * R ^ 2 * ((k : ℝ) * L) :=
              mul_le_mul_of_nonneg_left hkL_ge (by positivity)
        _ = (11 / 240 : ℝ) * ((1 / 5 : ℝ) * (k : ℝ) * (R ^ 2 * L)) := by ring
        _ ≤ (11 / 240 : ℝ) * ((k : ℝ) * a ^ 2) :=
              mul_le_mul_of_nonneg_left hka_sq_ge (by positivity)
    exact hfinal.trans (by simpa only [mul_assoc] using hfano)

/-- Corollary of `gaussianSeqMinimaxRiskReal_lp_upper` with the numerical prefactor `1203`. -/
theorem gaussianSeqMinimaxRiskReal_lp_upper_1203 {d : ℕ} (hd : 1 ≤ d) {p R ε : ℝ}
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) (hε : 0 < ε)
    (hlo : 1 / (d : ℝ) ^ (2 / p) ≤ (ε / R) ^ 2)
    (hhi : (ε / R) ^ 2 ≤ 1 / (1 + Real.log d)) :
    let τ : ℝ := ε / R
    gaussianSeqMinimaxRiskReal d p R ε ≤
      1203 * R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) := by
  intro τ
  have hup := (gaussianSeqMinimaxRiskReal_lp_upper hd hp hR hε hlo hhi).2
  obtain ⟨_, hL_lo, _, _, _⟩ := weak_sparsity_scale_bounds hd hp hR hε hlo hhi
  have hL_pos : 0 < τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p) :=
    lt_of_lt_of_le (by positivity) hL_lo
  have hnn : 0 ≤ R ^ 2 * (τ ^ 2 * Real.log (Real.exp 1 * d * τ ^ p)) ^ (1 - p / 2) := by
    positivity
  linarith

end WeakSparsityMinimax

/-! ### 6. Concrete nontriviality and benchmark witnesses -/

section Witnesses

/-- Exact benchmark evaluation of univariate Gaussian soft-thresholding risk at
$(\lambda, \mu) = (0, 0)$: `softThresholdGaussianRisk 0 0 = 1`. -/
theorem softThresholdGaussianRisk_zero_zero : softThresholdGaussianRisk 0 0 = 1 :=
  softThresholdGaussianRisk_zero_left 0

/-- Strict shrinkage improvement at $(\lambda, \mu) = (1, 0)$:
`softThresholdGaussianRisk 1 0 < 1` (since `softThresholdGaussianRisk 1 0 ≤ exp (-1 / 2) < 1`). -/
theorem softThresholdGaussianRisk_one_zero_lt_one :
    softThresholdGaussianRisk 1 0 < 1 := by
  have h1 : softThresholdGaussianRisk 1 0 ≤ Real.exp (-(1 : ℝ) ^ 2 / 2) :=
    softThresholdGaussianRisk_zero_right_le_exp zero_le_one
  have h2 : Real.exp (-(1 : ℝ) ^ 2 / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  exact h1.trans_lt h2

/-- Nontrivial scalar Gaussian sequence-model minimax risk sandwich at
$d = 1, s = 1, \varepsilon = 1$:
`3 / 500 ≤ gaussianSeqMinimaxRiskReal 1 0 1 1 ∧ gaussianSeqMinimaxRiskReal 1 0 1 1 ≤ 2`. -/
theorem gaussianSeqMinimaxRiskReal_one_zero_one_one_bounds :
    (3 / 500 : ℝ) ≤ gaussianSeqMinimaxRiskReal 1 0 1 1 ∧
      gaussianSeqMinimaxRiskReal 1 0 1 1 ≤ 2 := by
  have hs : (1 : ℕ) ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have hlo := gaussianSeqMinimaxRiskReal_zero_lower (d := 1) (s := 1) le_rfl hs zero_lt_one
  have hhi := (gaussianSeqMinimaxRiskReal_zero_upper (d := 1) (s := 1) le_rfl hs zero_lt_one).2
  simpa using And.intro hlo hhi

end Witnesses

end ProbabilityTheory
